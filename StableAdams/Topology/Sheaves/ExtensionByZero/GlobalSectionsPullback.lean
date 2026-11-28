/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.DegreeRecursion
import Mathlib.Tactic.Linter.Style
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.FormallyUnramified
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.BaseLocal.BadLocusTopology
import StableAdams.AlgebraicGeometry.Analytification.ConnectedNeighborhood
import StableAdams.Topology.Sheaves.ExtensionByZero.Germ
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `H⁰` of pulled-back extensions by zero on connected neighbourhoods of the closed part

* **`pull_sections_eq_zero`** (generic): on a preconnected space `X`, global sections of `g^* K` vanish when `K` has
  zero stalks off an open `O`, bijective germ maps on neighbourhoods of the points of `O`, and some point of `X` maps
  outside `O`. Germs of a pulled-back section are locally germs of sections of `K` (`uStalkTop`), so the support is
  open; `section_eq_zero_of_isOpen_support` concludes.
* **`jShriek_pull_sections_eq_zero`**: for a `FrameLocSys` `Q` on `{δ ≠ 0}`, global sections of the pullback of
  `j_! j^* Q` vanish on every preconnected space with a point over `{δ = 0}`.
* **`exists_away_preconnected_over`**: every prime `Q` of a finitely generated `ℂ`-algebra lies in a principal open
  `D(f)` whose points (for the composite `ℂ`-structure) form a preconnected space with a point vanishing on `Q`
  (`exists_away_preconnected` at a complex point over `Q`).
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Topology StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.EtaleHomotopyType
  StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement


/-- **Global sections of a pulled-back sheaf vanish** on a preconnected space when the sheaf has zero stalks off an
open `O`, is a local system on `O` (bijective germ maps near every point of `O`), and some point maps outside `O`. -/
theorem pull_sections_eq_zero {X Y : TopCat.{0}} [PreconnectedSpace X] (g : X ⟶ Y) (K : OSh Y) (O : Set Y)
    (h0 : ∀ y, y ∉ O → ∀ t : TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) K.obj y, t = 0)
    (hbasis : ∀ y ∈ O, ∃ W : Opens Y, y ∈ W ∧ ∀ (y' : Y) (hy' : y' ∈ W),
      Function.Bijective (TopCat.Presheaf.germ K.obj W y' hy'))
    (x₀ : X) (hx₀ : g x₀ ∉ O) (t : ToType (((oPull g).obj K).obj.obj (op ⊤))) : t = 0 := by
  have hb : ∀ x : X, Function.Bijective (uStalkTop g K x) := fun x => by
    rw [← ConcreteCategory.isIso_iff_bijective]
    exact isIso_uStalkTop g K x
  have hzero : ∀ x : X, g x ∉ O → TopCat.Presheaf.germ ((oPull g).obj K).obj ⊤ x trivial t = 0 := fun x hx => by
    obtain ⟨σ, hσ⟩ := (hb x).2 (TopCat.Presheaf.germ ((oPull g).obj K).obj ⊤ x trivial t)
    rw [← hσ, h0 _ hx σ, map_zero]
  refine section_eq_zero_of_isOpen_support ((oPull g).obj K : TopCat.Sheaf AddCommGrpCat.{0} X) t ?_
    ⟨x₀, hzero x₀ hx₀⟩
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  have hgx : g x ∈ O := by
    by_contra h
    exact hx (hzero x h)
  obtain ⟨W, hxW, hWb⟩ := hbasis (g x) hgx
  obtain ⟨σ, hσ⟩ := (hb x).2 (TopCat.Presheaf.germ ((oPull g).obj K).obj ⊤ x trivial t)
  obtain ⟨s, hs⟩ := (hWb (g x) hxW).2 σ
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hσ
    exact hx hσ.symm
  have hpb := ConcreteCategory.congr_hom (germ_uStalkTop g K x W hxW) s
  simp only [ConcreteCategory.comp_apply] at hpb
  rw [hs, hσ] at hpb
  obtain ⟨N, hxN, iU, iV, hN⟩ := TopCat.Presheaf.germ_eq ((oPull g).obj K).obj x (show x ∈ (⊤ : Opens X) from trivial) hxW t _ hpb
  refine ⟨N, fun x' hx' => ?_, N.isOpen, hxN⟩
  show TopCat.Presheaf.germ ((oPull g).obj K).obj ⊤ x' trivial t ≠ 0
  have e1 : TopCat.Presheaf.germ ((oPull g).obj K).obj ⊤ x' trivial t =
      TopCat.Presheaf.germ ((oPull g).obj K).obj ((Opens.map g).obj W) x' (iV.le hx')
        (((oAdj g).unit.app K).hom.app (op W) s) :=
    TopCat.Presheaf.germ_ext _ N hx' iU iV hN
  have e2 := ConcreteCategory.congr_hom (germ_uStalkTop g K x' W (iV.le hx')) s
  simp only [ConcreteCategory.comp_apply] at e2
  erw [e1, ← e2]
  intro h
  have h1 : TopCat.Presheaf.germ K.obj W (g x') (iV.le hx') s = 0 :=
    (hb x').1 (h.trans (map_zero _).symm)
  have hs0 : s = 0 := (hWb (g x') (iV.le hx')).1 (h1.trans (map_zero _).symm)
  apply hσ0
  rw [← hs, hs0, map_zero]

/-- **`H⁰` of a pulled-back extension by zero of a frame local system vanishes** on preconnected spaces meeting the
preimage of `{δ = 0}`. -/
theorem jShriek_pull_sections_eq_zero {m : ℕ} (p : ℕ) (δ : MvPolynomial (Fin m) ℂ) (Q : OSh (TopCat.of (Fin m → ℂ)))
    (hQ : FrameLocSys p δ Q) {X : TopCat.{0}} [PreconnectedSpace X] (g : X ⟶ TopCat.of (Fin m → ℂ)) (x₀ : X)
    (hx₀ : g x₀ ∉ (complOpen δ : Set (Fin m → ℂ)))
    (t : ToType (((oPull g).obj (kernel (cUnit (zIncl (Bs := TopCat.of (Fin m → ℂ))
      (complOpen δ : Set (Fin m → ℂ))ᶜ) Q))).obj.obj (op ⊤))) : t = 0 := by
  obtain ⟨Bs, hBs, hbasis, hbij, -, -⟩ := hQ
  refine pull_sections_eq_zero g _ (complOpen δ : Set (Fin m → ℂ)) (fun y hy s => ?_) (fun y hy => ?_) x₀ hx₀ t
  · exact stalk_jShriek_eq_zero (zIncl (Bs := TopCat.of (Fin m → ℂ)) (complOpen δ : Set (Fin m → ℂ))ᶜ) Q
      ⟨y, hy⟩ s
  · obtain ⟨U, hU, hyU, -⟩ := hbasis y hy ⊤ trivial
    refine ⟨U, hyU, fun y' hy' => jShriek_germ_bijective U _ Q (fun z hz ⟨w, hw⟩ => w.2 (by
      have e : (w : Fin m → ℂ) = z := hw
      rw [e]
      exact (hBs hU).1 hz)) (hbij U hU) y' hy'⟩


/-- Preconnectedness of the points survives replacing the `ℂ`-algebra structure by one with the same `algebraMap`. -/
theorem preconnectedSpace_affPt_toAlgebra {D : Type} [CommRing D] [Algebra ℂ D] [PreconnectedSpace (AffPt D)]
    (φ : ℂ →+* D) (hφ : ∀ c, φ c = algebraMap ℂ D c) : @PreconnectedSpace (@AffPt D _ φ.toAlgebra) _ := by
  let e : AffPt D → @AffPt D _ φ.toAlgebra := fun χ =>
    @AlgHom.mk ℂ D ℂ _ _ _ φ.toAlgebra _ χ.toRingHom (fun c => by
      change χ (φ c) = c
      rw [hφ]
      exact χ.commutes c)
  have hsurj : Function.Surjective e := fun χ' => by
    refine ⟨AlgHom.mk (@AlgHom.toRingHom ℂ D ℂ _ _ _ φ.toAlgebra _ χ') (fun c => ?_), ?_⟩
    · change χ' (algebraMap ℂ D c) = c
      rw [← hφ]
      exact @AlgHom.commutes ℂ D ℂ _ _ _ φ.toAlgebra _ χ' c
    · rfl
  have hcont : Continuous e := by
    rw [@AffPt.continuous_iff D _ φ.toAlgebra]
    intro a
    exact AffPt.continuous_apply a
  exact ⟨by
    rw [← Set.range_eq_univ.2 hsurj]
    exact isPreconnected_range hcont⟩

/-- **Connected principal neighbourhoods of a prime.** -/
theorem exists_away_preconnected_over (R : Type) [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (Q : Ideal R) [Q.IsPrime] :
    ∃ f : R, f ∉ Q ∧
      (letI : Algebra ℂ (Localization.Away f) :=
        ((algebraMap R (Localization.Away f)).comp (algebraMap ℂ R)).toAlgebra
      PreconnectedSpace (AffPt (Localization.Away f)) ∧
        ∃ x₀ : AffPt (Localization.Away f), ∀ a ∈ Q, x₀ (algebraMap R (Localization.Away f) a) = 0) := by
  obtain ⟨M, hM, hQM⟩ := Ideal.exists_le_maximal Q (Ideal.IsPrime.ne_top inferInstance)
  obtain ⟨χ₀, hχ₀⟩ := StableAdams.EtaleHomotopyType.Artin.exists_algHom_ker_eq M
  obtain ⟨f, hf, hpc⟩ := exists_away_preconnected (R := R) χ₀
  have hfQ : f ∉ Q := fun h => hf (by
    have : f ∈ RingHom.ker (χ₀ : R →+* ℂ) := hχ₀ ▸ hQM h
    exact this)
  refine ⟨f, hfQ, ?_⟩
  have hφ : ∀ c, ((algebraMap R (Localization.Away f)).comp (algebraMap ℂ R)) c =
      algebraMap ℂ (Localization.Away f) c := fun c =>
    (IsScalarTower.algebraMap_apply ℂ R (Localization.Away f) c).symm
  refine ⟨preconnectedSpace_affPt_toAlgebra _ hφ,
    @AlgHom.mk ℂ (Localization.Away f) ℂ _ _ _ ((algebraMap R (Localization.Away f)).comp (algebraMap ℂ R)).toAlgebra _
      (AffPt.extendAway f χ₀ hf).toRingHom (fun c => by
        change AffPt.extendAway f χ₀ hf (((algebraMap R (Localization.Away f)).comp (algebraMap ℂ R)) c) = c
        rw [hφ]
        exact (AffPt.extendAway f χ₀ hf).commutes c), fun a ha => ?_⟩
  change AffPt.restrictAway f (AffPt.extendAway f χ₀ hf) a = 0
  rw [AffPt.restrictAway_extendAway]
  have : a ∈ RingHom.ker (χ₀ : R →+* ℂ) := hχ₀ ▸ hQM ha
  exact this

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
