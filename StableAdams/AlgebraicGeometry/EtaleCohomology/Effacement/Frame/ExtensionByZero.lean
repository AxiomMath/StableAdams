/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.GroupTheory.Nilpotent
public import StableAdams.Topology.Sheaves.Cohomology.PullbackHomeomorph
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.DegreeRecursion
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.ExtensionByZeroLift
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.ConstantDirectImage
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.EtaleBaseHigherVanishing
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.IsoFrameTrivialization
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.ExtensionByZeroDegreeOne
import StableAdams.Topology.Sheaves.Cohomology.GlobalClassPullbackComp
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeOne.StalkVectorSpace
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.ConstantOnCover
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `j_! j^*` of a frame local system is étale-locally killed in every positive degree

Let `R` be a `FrameLocSys` on `{δ ≠ 0} ⊆ ℂ^m` (`δ ≠ 0`), and assume `IHk p (m + 1)`.

* `specAlgHom_etale`, `specAlgHom_comap_surjective`: for `g : W ⟶ Spec A` étale (resp. surjective) with `W` affine,
  `A → Γ(W)` is étale (resp. surjective on prime spectra).
* `isIso_pull_map_of_stalk`, **`isIso_pull_kernel_ι`**: along a map landing in `{δ ≠ 0}`, the pullback of
  `j_! j^* R ↪ R` is an isomorphism.
* `pullInvIsoPush`, **`etKill_const`**: `EtKill` of the constant sheaf `(𝔽_p)^r` on `ℂ^m` in every positive degree
  (`etKill_push_rank` for `A = ℂ[x]`, along the coordinate homeomorphism).
* `exists_frame_of_locSys_surj`: `exists_frame_of_locSys`, also keeping scheme surjectivity of the cover.
* **`jShriek_kill_at_framePoint`**: if the points of an étale neighbourhood factor through the frame cover `W`, the
  coefficients `j_! j^* R` pull back to the constant sheaf, and `etKill_const` kills the class.
* **`jShriek_etKill_generic`**: around a prime `𝔮` with `δ ∉ 𝔮`, localize at `δ`, base change along the faithfully
  flat étale `ℂ[x]_δ → Γ(W)`, take a prime over `𝔮`, and apply the previous point with the actual point map.
* **`jShriek_etKill_one`**: together with `jShriek_etKill_one_boundary` (primes containing `δ`), the
  degree-one case; **`jShriek_etKill`**: hence `EtKill (j_! j^* R) (n + 1)` for all `n`
  (`jShriek_etKill_of_one`).
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian AlgebraicGeometry TensorProduct StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.EtaleHomotopyType
  StableAdams.EtaleHomotopyType.Artin

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

section glue
variable {A : Type} [CommRing A] [Algebra ℂ A] {W : Over SpecC} [IsAffine W.left] (g : W ⟶ specOver A)

/-- **`A → Γ(W)` is étale** for an étale `g : W ⟶ Spec A` with `W` affine. -/
theorem specAlgHom_etale [Etale g.left] : (specAlgHom g : A →+* ZAlg W).Etale := by
  have : IsAffine (specOver A).left := by change IsAffine (Spec _); infer_instance
  have h1 : (g.left.appTop).hom.Etale := HasRingHomProperty.appTop (P := @Etale) g.left ‹_›
  change (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ g.left.appTop).hom).Etale
  rw [CommRingCat.hom_comp]
  exact RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective (Scheme.ΓSpecIso _).symm.commRingCatIsoToRingEquiv.bijective) h1

/-- **`A → Γ(W)` is surjective on prime spectra** for a surjective `g : W ⟶ Spec A` with `W` affine. -/
theorem specAlgHom_comap_surjective [Surjective g.left] :
    Function.Surjective (PrimeSpectrum.comap (specAlgHom g : A →+* ZAlg W)) := by
  have : IsAffine (specOver A).left := by change IsAffine (Spec _); infer_instance
  have h1 := surjective_comap_appTop g.left
  change Function.Surjective (PrimeSpectrum.comap (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ g.left.appTop).hom))
  rw [CommRingCat.hom_comp, PrimeSpectrum.comap_comp]
  refine Function.Surjective.comp ?_ h1
  intro q
  refine ⟨PrimeSpectrum.comap (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom q, ?_⟩
  have hid : ((Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom).comp ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom) =
      RingHom.id _ := by
    rw [← CommRingCat.hom_comp, Iso.inv_hom_id]
    rfl
  change PrimeSpectrum.comap _ (PrimeSpectrum.comap _ q) = q
  rw [← PrimeSpectrum.comap_comp_apply, hid, PrimeSpectrum.comap_id]
end glue

section helpers

/-- **Pullback of a morphism that is bijective on the stalks along the image.** -/
theorem isIso_pull_map_of_stalk {X Y : TopCat.{0}} (g : X ⟶ Y) {G G' : OSh Y} (φ : G ⟶ G')
    (h : ∀ x : X, Function.Bijective ((stalkG (g x)).map φ)) : IsIso ((oPull g).map φ) := by
  have hs : ∀ x, IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map ((oPull g).map φ).hom) := by
    intro x
    have hu : Function.Bijective (uStalkTop g G x) := ConcreteCategory.bijective_of_isIso _
    have hu' : Function.Bijective (uStalkTop g G' x) := ConcreteCategory.bijective_of_isIso _
    have hsq : (uStalkTop g G' x) ∘ ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (g x)).map φ.hom) =
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map ((oPull g).map φ).hom) ∘ (uStalkTop g G x) := by
      funext t
      exact congrArg (fun ψ => (ConcreteCategory.hom ψ) t) (uStalkTop_naturality g φ x)
    have hb : Function.Bijective ((uStalkTop g G' x) ∘
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (g x)).map φ.hom)) := hu'.comp (h x)
    rw [hsq] at hb
    exact (ConcreteCategory.isIso_iff_bijective _).2 ((Function.Bijective.of_comp_iff _ hu).1 hb)
  exact @TopCat.Presheaf.isIso_of_stalkFunctor_map_iso _ _ _ _ _ _ _ _ _ _ _ _
    ((oPull g).obj G : TopCat.Sheaf _ X) ((oPull g).obj G' : TopCat.Sheaf _ X) ((oPull g).map φ) hs

variable {m : ℕ}

/-- The closed inclusion of `{δ = 0}` is finite-closed. -/
lemma isFiniteClosed_zIncl_compl (δ : MvPolynomial (Fin m) ℂ) :
    IsFiniteClosed (zIncl (Bs := TopCat.of (Fin m → ℂ)) (complOpen δ : Set (Fin m → ℂ))ᶜ) :=
  isFiniteClosed_of_isClosedEmbedding (IsClosed.isClosedEmbedding_subtypeVal (complOpen δ).isOpen.isClosed_compl)

/-- **Over `{δ ≠ 0}`, the pullback of `j_! j^* R` is the pullback of `R`.** -/
theorem isIso_pull_kernel_ι (δ : MvPolynomial (Fin m) ℂ) {X : TopCat.{0}} (f : X ⟶ TopCat.of (Fin m → ℂ))
    (hf : ∀ x, f x ∈ complOpen δ) (R : OSh (TopCat.of (Fin m → ℂ))) :
    IsIso ((oPull f).map (kernel.ι (cUnit (zIncl (Bs := TopCat.of (Fin m → ℂ))
      (complOpen δ : Set (Fin m → ℂ))ᶜ) R))) :=
  isIso_pull_map_of_stalk f _ fun x => stalk_kernel_ι_bijective_off _ (isFiniteClosed_zIncl_compl δ) R (f x)
    (by
      rintro ⟨y, hy⟩
      change y.1 = f x at hy
      exact y.2 (by rw [hy]; exact hf x))

/-- **Along an isomorphism of spaces, the pushforward is the pullback along the inverse.** -/
def pullInvIsoPush {X Y : TopCat.{0}} (e : X ≅ Y) : oPull e.inv ≅ oPush e.hom :=
  let E : OSh Y ≌ OSh X := CategoryTheory.Equivalence.mk (oPull e.hom) (oPull e.inv)
    ((pullIdIso Y).symm ≪≫ eqToIso (congrArg (fun f => oPull f) e.inv_hom_id.symm) ≪≫ pullCompIso e.inv e.hom)
    ((pullCompIso e.hom e.inv).symm ≪≫ eqToIso (congrArg (fun f => oPull f) e.hom_inv_id) ≪≫ pullIdIso X)
  E.toAdjunction.rightAdjointUniq (oAdj e.hom)

/-- **`EtKill` for constant sheaves of finite rank over `𝔽_p` on `ℂ^m`.** -/
theorem etKill_const {p : ℕ} [Fact p.Prime] (hIH : IHk p (m + 1)) (n r : ℕ) (M : AddCommGrpCat.{0})
    (eM : M ≃+ (Fin r → ZMod p)) :
    EtKill ((constantSheaf (Opens.grothendieckTopology (TopCat.of (Fin m → ℂ))) AddCommGrpCat.{0}).obj M)
      (n + 1) := by
  have h := etKill_push_rank hIH (MvPolynomial (Fin m) ℂ) n r M eM
  have heq : coordHom (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin m) ℂ) (MvPolynomial (Fin m) ℂ)) =
      (coordIso (m := m)).hom := by
    ext χ i
    rfl
  rw [heq] at h
  exact etKill_of_iso (((pullInvIsoPush (coordIso (m := m))).app _).symm ≪≫
    constPullIso (coordIso (m := m)).inv M) h

end helpers

section frameSurj
open Topology
/-- **Algebraic frame covers of local systems on `{δ ≠ 0}`, keeping scheme surjectivity of the cover.** -/
theorem exists_frame_of_locSys_surj {m : ℕ} (δ : MvPolynomial (Fin m) ℂ) (p : ℕ) [Fact p.Prime] (hδ : δ ≠ 0) (F : OSh (TopCat.of (Fin m → ℂ)))
    (Bs : Set (Opens (TopCat.of (Fin m → ℂ)))) (hBs : Bs ⊆ contrOpens (complOpen δ))
    (hbasis : ∀ y ∈ complOpen δ, ∀ W' : Opens (TopCat.of (Fin m → ℂ)), y ∈ W' → ∃ U ∈ Bs, y ∈ U ∧ U ≤ W')
    (hbij : ∀ U ∈ Bs, ∀ (y : Fin m → ℂ) (hy : y ∈ U), Function.Bijective (TopCat.Presheaf.germ F.obj U y hy))
    (hfin : ∀ y ∈ complOpen δ, Finite ((stalkG y).obj F))
    (htor : ∀ y ∈ complOpen δ, ∀ t : (stalkG y).obj F, p • t = 0) :
    ∃ (r : ℕ) (W : Over SpecC) (g : W ⟶ specOver (Localization.Away δ)),
      IsAffine W.left ∧ AlgebraicGeometry.IsFinite g.left ∧ Etale g.left ∧ Surjective g.left ∧
      Function.Surjective (ptFunctor.map g) ∧
      Nonempty ((oPull (ptFunctor.map g ≫ ptAwayHom δ ≫ openIncl (complOpen δ))).obj F ≅
        (constantSheaf (Opens.grothendieckTopology (ptFunctor.obj W)) AddCommGrpCat.{0}).obj
          (AddCommGrpCat.of (Fin r → ZMod p))) := by
  obtain ⟨v₀⟩ := complOpen_nonempty δ hδ
  have := hfin v₀.1 v₀.2
  obtain ⟨r, ⟨e₀⟩⟩ := exists_addEquiv_zmod_of_torsion p (htor v₀.1 v₀.2)
  let G : Type := Fin r → ZMod p
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have hBs' : ∀ U ∈ Bs, U ≤ complOpen δ ∧ (U : Set (Fin m → ℂ)).Nonempty := fun U hU => ⟨(hBs hU).1, (hBs hU).2.1⟩
  let F' : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of (Fin m → ℂ)) := F
  have hbij' : ∀ U ∈ Bs, ∀ (y : Fin m → ℂ) (hy : y ∈ U),
      Function.Bijective (fun s : ToType (F'.1.obj (op U)) => F'.presheaf.germ U y hy s) := hbij
  let L := isoFrames F' (complOpen δ) Bs hBs' hbasis (fun U => ToType (F'.1.obj (op U))) (fun _ s => s)
    (fun h s => F'.1.map (homOfLE h).op s) (fun _ _ _ _ => rfl) hbij' (fun _ _ _ => rfl) G
  have hfinY : ∀ v : complOpen δ, Finite (F'.presheaf.stalk v.1) := fun v => hfin v.1 v.2
  have hG : ∀ v : complOpen δ, Nonempty (G ≃+ F'.presheaf.stalk v.1) := fun v =>
    ⟨e₀.symm.trans (nonempty_addEquiv_of_preconnected F' (complOpen δ) Bs hBs' hbasis
      (fun U => ToType (F'.1.obj (op U))) (fun _ s => s) (fun h s => F'.1.map (homOfLE h).op s)
      (fun _ _ _ _ => rfl) hbij' (fun _ _ _ => rfl) v₀ v).some⟩
  have hfinF := finite_isoFrames_F F' (complOpen δ) Bs hBs' hbasis (fun U => ToType (F'.1.obj (op U)))
    (fun _ s => s) (fun h s => F'.1.map (homOfLE h).op s) (fun _ _ _ _ => rfl) hbij' (fun _ _ _ => rfl) G hfinY
  obtain ⟨W, g, hgf, hge, hgS, e, he⟩ := exists_alg_of_covering δ L.proj L.isCoveringMap_proj
    (isoFrames_proj_surjective F' (complOpen δ) Bs hBs' hbasis (fun U => ToType (F'.1.obj (op U)))
      (fun _ s => s) (fun h s => F'.1.map (homOfLE h).op s) (fun _ _ _ _ => rfl) hbij' (fun _ _ _ => rfl) G hG)
    (fun v => L.finite_fibre hfinF v)
  have : AlgebraicGeometry.IsFinite g.left := hgf
  have : IsAffine (specOver (Localization.Away δ)).left := by change IsAffine (Spec _); infer_instance
  have hWa : IsAffine W.left := isAffine_of_isAffineHom g.left
  have hsurj : Function.Surjective (ptFunctor.map g) := by
    intro w'
    obtain ⟨z, hz⟩ := isoFrames_proj_surjective F' (complOpen δ) Bs hBs' hbasis
      (fun U => ToType (F'.1.obj (op U))) (fun _ s => s) (fun h s => F'.1.map (homOfLE h).op s)
      (fun _ _ _ _ => rfl) hbij' (fun _ _ _ => rfl) G hG (ptAwayHomeo δ w')
    refine ⟨e.symm z, (ptAwayHomeo δ).injective ?_⟩
    rw [← he, Homeomorph.apply_symm_apply]
    exact hz
  let σ : ptFunctor.obj W ⟶ TopCat.of L.Tot := TopCat.ofHom ⟨e, e.continuous⟩
  have hv : ptFunctor.map g ≫ ptAwayHom δ = σ ≫ isoCov F' (complOpen δ) Bs hBs' hbasis
      (fun U => ToType (F'.1.obj (op U))) (fun _ s => s) (fun h s => F'.1.map (homOfLE h).op s)
      (fun _ _ _ _ => rfl) hbij' (fun _ _ _ => rfl) G := by
    ext w : 1
    exact (he w).symm
  refine ⟨r, W, g, hWa, hgf, hge, hgS, hsurj, ⟨?_⟩⟩
  exact (pullCompIso (ptFunctor.map g) (ptAwayHom δ ≫ openIncl (complOpen δ))).app F ≪≫
    (oPull (ptFunctor.map g)).mapIso ((pullCompIso (ptAwayHom δ) (openIncl (complOpen δ))).app F) ≪≫
    (oPull (ptFunctor.map g)).mapIso ((oPull (ptAwayHom δ)).mapIso (restrIso (complOpen δ) F)) ≪≫
    liftPullIso δ F' Bs hBs' hbasis (fun U => ToType (F'.1.obj (op U))) (fun _ s => s)
      (fun h s => F'.1.map (homOfLE h).op s) (fun _ _ _ _ => rfl) hbij' (fun _ _ _ => rfl) G W g σ hv

end frameSurj

section framePoint

/-- Over arbitrary spaces: relabel a class of `e'^* K` along `h` as a class `y` of `e₂^* K` (`e₂ = h ≫ e'`). If `y` dies
along `h₃`, the original class dies along `h₃ ≫ h`. -/
private lemma relabel_kill_aux {X' X₂ Y : TopCat.{0}} (h : X₂ ⟶ X') (e' : X' ⟶ Y) (e₂ : X₂ ⟶ Y) (hpt : e₂ = h ≫ e')
    (K : OSh Y) {n : ℕ} (z : Ext.{0} (topFree X') ((oPull e').obj K) n) :
    ∃ y : Ext.{0} (topFree X₂) ((oPull e₂).obj K) n, ∀ {X₃ : TopCat.{0}} (h₃ : X₃ ⟶ X₂) (h' : X₃ ⟶ X'),
      h' = h₃ ≫ h → pullTop h₃ y = 0 → pullTop h' z = 0 := by
  subst hpt
  refine ⟨(pullTop h z).comp (Ext.mk₀ ((pullCompIso h e').app K).inv) (add_zero n), ?_⟩
  rintro X₃ h₃ _ rfl hk
  rw [pullTop_comp_mk₀] at hk
  rw [← pullTop_comp_eq_zero_iff]
  exact eq_zero_of_comp_mk₀_iso' ((oPull h₃).mapIso ((pullCompIso h e').app K).symm) _ hk

/-- Elimination rule for an étale neighbourhood existential, with the final clause kept abstract. -/
private lemma exists_etale_elim {R : Type} [CommRing R] {𝔮 : Ideal R}
    {P : ∀ (R' : Type) [CommRing R'] [Algebra R R'], Prop} {C : Prop}
    (h : ∃ (R' : Type) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra.Etale R R') (Q : Ideal R') (_ : Q.IsPrime),
      Q.comap (algebraMap R R') = 𝔮 ∧ P R')
    (k : ∀ (R' : Type) [CommRing R'] [Algebra R R'] [Algebra.Etale R R'] (Q : Ideal R') [Q.IsPrime],
      Q.comap (algebraMap R R') = 𝔮 → P R' → C) : C := by
  obtain ⟨R', _, _, _, Q, _, hQc, hP⟩ := h
  exact k R' Q hQc hP

/-- Introduction rule for an étale neighbourhood existential, with the final clause kept abstract. -/
private lemma exists_etale_intro {R : Type} [CommRing R] {𝔮 : Ideal R}
    {P : ∀ (R' : Type) [CommRing R'] [Algebra R R'], Prop} (R' : Type) [CommRing R'] [Algebra R R']
    [Algebra.Etale R R'] (Q : Ideal R') [Q.IsPrime] (hQ : Q.comap (algebraMap R R') = 𝔮) (h : P R') :
    ∃ (R' : Type) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra.Etale R R') (Q : Ideal R') (_ : Q.IsPrime),
      Q.comap (algebraMap R R') = 𝔮 ∧ P R' :=
  ⟨R', _, _, ‹_›, Q, ‹_›, hQ, h⟩

/-- Over arbitrary spaces: if `ι : K ⟶ R` pulls back to an isomorphism along `σ ≫ v = e` and `v^* R` is constant,
then `e^* K` is the pullback of the constant sheaf. -/
private lemma pull_const_iso_aux {X W Y : TopCat.{0}} {K R : OSh Y} (ι : K ⟶ R) (σ : X ⟶ W) (v : W ⟶ Y)
    {e : X ⟶ Y} (hσ : σ ≫ v = e) (hK : IsIso ((oPull (σ ≫ v)).map ι)) {G : AddCommGrpCat.{0}}
    (τ : (oPull v).obj R ≅ (constantSheaf (Opens.grothendieckTopology W) AddCommGrpCat.{0}).obj G) :
    Nonempty ((oPull e).obj K ≅
      (oPull e).obj ((constantSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}).obj G)) := by
  subst hσ
  exact ⟨@asIso _ _ _ _ ((oPull (σ ≫ v)).map ι) hK ≪≫ (pullCompIso σ v).app R ≪≫ (oPull σ).mapIso τ ≪≫
    constPullIso σ G ≪≫ (constPullIso (σ ≫ v) G).symm⟩

/-- Over arbitrary spaces: a class dies along `h` as soon as its image under an isomorphism of coefficients does. -/
private lemma pullTop_eq_zero_of_comp_iso_aux {Y Y' : TopCat.{0}} (h : Y' ⟶ Y) {G G' : OSh Y} (Ψ : G ≅ G') {n : ℕ}
    (y : Ext.{0} (topFree Y) G n) (hk : pullTop h (y.comp (Ext.mk₀ Ψ.hom) (add_zero n)) = 0) : pullTop h y = 0 := by
  rw [pullTop_comp_mk₀] at hk
  exact eq_zero_of_comp_mk₀_iso' ((oPull h).mapIso Ψ) _ hk

/-- **A class of `j_! j^* R` dies on an étale neighbourhood whose points factor through the frame cover.** -/
theorem jShriek_kill_at_framePoint {m : ℕ} (p : ℕ) [Fact p.Prime] (δ : MvPolynomial (Fin m) ℂ)
    (hIH : IHk p (m + 1)) (R : OSh (TopCat.of (Fin m → ℂ))) {r : ℕ}
    {W : Over SpecC} (g : W ⟶ specOver (Localization.Away δ))
    (τ : (oPull (ptFunctor.map g ≫ ptAwayHom δ ≫ openIncl (complOpen δ))).obj R ≅
      (constantSheaf (Opens.grothendieckTopology (ptFunctor.obj W)) AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of (Fin r → ZMod p))) (n : ℕ)
    (R₂ : Type) [CommRing R₂] [Algebra (MvPolynomial (Fin m) ℂ) R₂] [Algebra.Etale (MvPolynomial (Fin m) ℂ) R₂] :
    letI : Algebra ℂ R₂ :=
      ((algebraMap (MvPolynomial (Fin m) ℂ) R₂).comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra
    haveI : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R₂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
    ∀ (y : Ext.{0} (topFree (TopCat.of (AffPt R₂))) ((oPull (etPt (m := m) (R' := R₂))).obj
        (kernel (cUnit (zIncl (Bs := TopCat.of (Fin m → ℂ)) (complOpen δ : Set (Fin m → ℂ))ᶜ) R))) (n + 1))
      (Q₂ : Ideal R₂) [Q₂.IsPrime] (σ : TopCat.of (AffPt R₂) ⟶ ptFunctor.obj W),
      σ ≫ ptFunctor.map g ≫ ptAwayHom δ ≫ openIncl (complOpen δ) = etPt (m := m) (R' := R₂) →
      ∃ (R₃ : Type) (_ : CommRing R₃) (_ : Algebra R₂ R₃) (_ : Algebra.Etale R₂ R₃) (Q₃ : Ideal R₃)
        (_ : Q₃.IsPrime), Q₃.comap (algebraMap R₂ R₃) = Q₂ ∧
        (letI : Algebra ℂ R₃ := ((algebraMap R₂ R₃).comp (algebraMap ℂ R₂)).toAlgebra
        haveI : IsScalarTower ℂ R₂ R₃ := IsScalarTower.of_algebraMap_eq fun _ => rfl
        pullTop (ptHom (IsScalarTower.toAlgHom ℂ R₂ R₃)) y = 0) := by
  intro y Q₂ _ σ hσ
  obtain ⟨Ψ⟩ := pull_const_iso_aux
    (kernel.ι (cUnit (zIncl (Bs := TopCat.of (Fin m → ℂ)) (complOpen δ : Set (Fin m → ℂ))ᶜ) R)) σ
    (ptFunctor.map g ≫ ptAwayHom δ ≫ openIncl (complOpen δ)) hσ
    (isIso_pull_kernel_ι δ (σ ≫ ptFunctor.map g ≫ ptAwayHom δ ≫ openIncl (complOpen δ))
      (fun x => ((ptAwayHom δ) (ptFunctor.map g (σ x))).2) R) τ
  refine exists_etale_elim (etKill_const hIH n r (AddCommGrpCat.of (Fin r → ZMod p)) (AddEquiv.refl _) R₂
    (y.comp (Ext.mk₀ Ψ.hom) (add_zero _)) Q₂) ?_
  intro R₃ i1 i2 i3 Q₃ hQ₃ hQ₃c hk
  exact exists_etale_intro R₃ Q₃ hQ₃c (pullTop_eq_zero_of_comp_iso_aux _ Ψ y hk)

end framePoint

section generic

-- `letI` is needed: the inlined instances are syntactically those of the statements, which the kernel compares.
set_option linter.style.haveILetI false in
/-- The frame-point kill on an arbitrary étale `R' → R₂` whose points factor through the frame cover, read on `R'`:
the class `z` on `R'` dies on an étale neighbourhood of `R'` with a prime over `Q₂ ∩ R'`. The rings are variables, so
that every instance is the one of the statements used. -/
private lemma frame_tower_kill_aux {m : ℕ} (p : ℕ) [Fact p.Prime] (δ : MvPolynomial (Fin m) ℂ)
    (hIH : IHk p (m + 1)) (R : OSh (TopCat.of (Fin m → ℂ))) {r : ℕ}
    {W : Over SpecC} (g : W ⟶ specOver (Localization.Away δ))
    (τ : (oPull (ptFunctor.map g ≫ ptAwayHom δ ≫ openIncl (complOpen δ))).obj R ≅
      (constantSheaf (Opens.grothendieckTopology (ptFunctor.obj W)) AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of (Fin r → ZMod p))) (n : ℕ)
    (R' : Type) [CommRing R'] [Algebra (MvPolynomial (Fin m) ℂ) R'] [Algebra.Etale (MvPolynomial (Fin m) ℂ) R']
    (R₂ : Type) [CommRing R₂] [Algebra R' R₂] [Algebra.Etale R' R₂] {𝔮 : Ideal R'} :
    letI : Algebra ℂ R' :=
      ((algebraMap (MvPolynomial (Fin m) ℂ) R').comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra
    haveI : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : Algebra (MvPolynomial (Fin m) ℂ) R₂ :=
      ((algebraMap R' R₂).comp (algebraMap (MvPolynomial (Fin m) ℂ) R')).toAlgebra
    letI : Algebra ℂ R₂ :=
      ((algebraMap (MvPolynomial (Fin m) ℂ) R₂).comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra
    haveI : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R₂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
    ∀ (z : Ext.{0} (topFree (TopCat.of (AffPt R'))) ((oPull (etPt (m := m) (R' := R'))).obj
        (kernel (cUnit (zIncl (Bs := TopCat.of (Fin m → ℂ)) (complOpen δ : Set (Fin m → ℂ))ᶜ) R))) (n + 1))
      (Q₂ : Ideal R₂) [Q₂.IsPrime], Q₂.comap (algebraMap R' R₂) = 𝔮 →
      ∀ (σ : TopCat.of (AffPt R₂) ⟶ ptFunctor.obj W),
      σ ≫ ptFunctor.map g ≫ ptAwayHom δ ≫ openIncl (complOpen δ) = etPt (m := m) (R' := R₂) →
      ∃ (R'' : Type) (_ : CommRing R'') (_ : Algebra R' R'') (_ : Algebra.Etale R' R'') (Q : Ideal R'')
        (_ : Q.IsPrime), Q.comap (algebraMap R' R'') = 𝔮 ∧
        (letI : Algebra ℂ R'' := ((algebraMap R' R'').comp (algebraMap ℂ R')).toAlgebra
        haveI : IsScalarTower ℂ R' R'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
        pullTop (ptHom (IsScalarTower.toAlgHom ℂ R' R'')) z = 0) := by
  intro z Q₂ _ h𝔮 σ hσ
  letI : Algebra ℂ R' :=
    ((algebraMap (MvPolynomial (Fin m) ℂ) R').comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra (MvPolynomial (Fin m) ℂ) R₂ :=
    ((algebraMap R' R₂).comp (algebraMap (MvPolynomial (Fin m) ℂ) R')).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin m) ℂ) R' R₂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Etale (MvPolynomial (Fin m) ℂ) R₂ := Algebra.Etale.comp (MvPolynomial (Fin m) ℂ) R' R₂
  letI : Algebra ℂ R₂ :=
    ((algebraMap (MvPolynomial (Fin m) ℂ) R₂).comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R₂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower ℂ R' R₂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hpt : etPt (m := m) (R' := R₂) = ptHom (IsScalarTower.toAlgHom ℂ R' R₂) ≫ etPt (m := m) (R' := R') := by
    ext χ : 1
    rfl
  obtain ⟨y, hy⟩ := relabel_kill_aux _ _ _ hpt
    (kernel (cUnit (zIncl (Bs := TopCat.of (Fin m → ℂ)) (complOpen δ : Set (Fin m → ℂ))ᶜ) R)) z
  refine exists_etale_elim (jShriek_kill_at_framePoint p δ hIH R g τ n R₂ y Q₂ σ hσ) ?_
  intro R₃ i1 i2 i3 Q₃ hQ₃ hQ₃c hk
  letI : Algebra R' R₃ := ((algebraMap R₂ R₃).comp (algebraMap R' R₂)).toAlgebra
  have : IsScalarTower R' R₂ R₃ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Etale R' R₃ := Algebra.Etale.comp R' R₂ R₃
  refine exists_etale_intro R₃ Q₃ ?_ ?_
  · change Q₃.comap ((algebraMap R₂ R₃).comp (algebraMap R' R₂)) = 𝔮
    rw [← Ideal.comap_comap, hQ₃c, h𝔮]
  · letI : Algebra ℂ R₃ := ((algebraMap R₂ R₃).comp (algebraMap ℂ R₂)).toAlgebra
    have : IsScalarTower ℂ R₂ R₃ := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsScalarTower ℂ R' R₃ := IsScalarTower.of_algebraMap_eq fun _ => rfl
    change pullTop (ptHom (IsScalarTower.toAlgHom ℂ R' R₃)) z = 0
    refine hy (ptHom (IsScalarTower.toAlgHom ℂ R₂ R₃)) _ ?_ hk
    ext χ a
    rfl

/-- **Killing of `j_! j^* R` around primes off `{δ = 0}`, in every positive degree.** -/
theorem jShriek_etKill_generic {m : ℕ} (p : ℕ) [Fact p.Prime] (δ : MvPolynomial (Fin m) ℂ)
    (hIH : IHk p (m + 1)) (hδ : δ ≠ 0) (R : OSh (TopCat.of (Fin m → ℂ))) (hR : FrameLocSys p δ R) (n : ℕ)
    (R' : Type) [CommRing R'] [Algebra (MvPolynomial (Fin m) ℂ) R'] [Algebra.Etale (MvPolynomial (Fin m) ℂ) R'] :
    letI : Algebra ℂ R' :=
      ((algebraMap (MvPolynomial (Fin m) ℂ) R').comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra
    haveI : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    ∀ (z : Ext.{0} (topFree (TopCat.of (AffPt R'))) ((oPull (etPt (m := m) (R' := R'))).obj
        (kernel (cUnit (zIncl (Bs := TopCat.of (Fin m → ℂ)) (complOpen δ : Set (Fin m → ℂ))ᶜ) R))) (n + 1))
      (𝔮 : Ideal R') [𝔮.IsPrime], algebraMap (MvPolynomial (Fin m) ℂ) R' δ ∉ 𝔮 →
      ∃ (R'' : Type) (_ : CommRing R'') (_ : Algebra R' R'') (_ : Algebra.Etale R' R'') (Q : Ideal R'')
        (_ : Q.IsPrime), Q.comap (algebraMap R' R'') = 𝔮 ∧
        (letI : Algebra ℂ R'' := ((algebraMap R' R'').comp (algebraMap ℂ R')).toAlgebra
        haveI : IsScalarTower ℂ R' R'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
        pullTop (ptHom (IsScalarTower.toAlgHom ℂ R' R'')) z = 0) := by
  let P := MvPolynomial (Fin m) ℂ
  let _ : Algebra ℂ R' := ((algebraMap P R').comp (algebraMap ℂ P)).toAlgebra
  have : IsScalarTower ℂ P R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  intro z 𝔮 _ hδ𝔮
  obtain ⟨Bs, hBs, hbasis, hbij, hfin, htor⟩ := hR
  obtain ⟨r, W, g, hWa, hgf, hge, hgS, -, ⟨τ⟩⟩ :=
    exists_frame_of_locSys_surj δ p hδ R Bs hBs hbasis hbij hfin htor
  have : IsAffine W.left := hWa
  have : Etale g.left := hge
  have : Surjective g.left := hgS
  let L := Localization.Away δ
  let δ' := algebraMap P R' δ
  let R₁ := Localization.Away δ'
  let fL : L →+* R₁ := IsLocalization.Away.map L R₁ (algebraMap P R') δ
  let _ : Algebra L R₁ := fL.toAlgebra
  have hfL : ∀ a : P, algebraMap L R₁ (algebraMap P L a) = algebraMap R' R₁ (algebraMap P R' a) := fun a =>
    IsLocalization.map_eq (M := Submonoid.powers δ) (S := L) (T := Submonoid.powers δ') (Q := R₁)
      (g := algebraMap P R') (show Submonoid.powers δ ≤ (Submonoid.powers δ').comap (algebraMap P R') by
        rintro x ⟨k, rfl⟩
        exact ⟨k, by simp [δ']⟩) a
  let Γ := ZAlg W
  let _ : Algebra L Γ := (specAlgHom g : L →+* Γ).toAlgebra
  have : Algebra.Etale L Γ := specAlgHom_etale g
  have : Module.FaithfullyFlat L Γ := Module.FaithfullyFlat.of_comap_surjective (specAlgHom_comap_surjective g)
  let R₂ := TensorProduct L R₁ Γ
  have : Algebra.Etale R₁ R₂ := inferInstance
  have : Module.FaithfullyFlat R₁ R₂ := inferInstance
  -- the prime over `𝔮`
  have hdisj : Disjoint (Submonoid.powers δ' : Set R') 𝔮 :=
    (Ideal.disjoint_powers_iff_notMem δ' (Ideal.IsPrime.isRadical ‹_›)).2 hδ𝔮
  have hQ₁ := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers δ') R₁ 𝔮 ‹_› hdisj
  have hQ₁c := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers δ') R₁ ‹_› hdisj
  obtain ⟨Q₂, hQ₂, hQ₂o⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := R₂) (𝔮.map (algebraMap R' R₁))
  -- the tower `R' → R₁ → R₂`
  let _ : Algebra R' R₂ := ((algebraMap R₁ R₂).comp (algebraMap R' R₁)).toAlgebra
  have : @IsScalarTower R' R₁ R₂ Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Etale R' R₂ := Algebra.Etale.comp R' R₁ R₂
  let _ : Algebra P R₂ := ((algebraMap R' R₂).comp (algebraMap P R')).toAlgebra
  have : @IsScalarTower P R' R₂ Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Etale P R₂ := Algebra.Etale.comp P R' R₂
  let _ : Algebra ℂ R₂ := ((algebraMap P R₂).comp (algebraMap ℂ P)).toAlgebra
  have : @IsScalarTower ℂ P R₂ Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : @IsScalarTower ℂ R' R₂ Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  -- the complex-algebra map `Γ → R₂` and the point map `σ`
  have hψ : ∀ a : P, (Algebra.TensorProduct.includeRight : Γ →ₐ[L] R₂) (specAlgHom g (algebraMap P L a)) =
      algebraMap P R₂ a := by
    intro a
    change (Algebra.TensorProduct.includeRight : Γ →ₐ[L] R₂) (algebraMap L Γ (algebraMap P L a)) = _
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply L R₁ R₂, hfL]
    rfl
  let ψ : Γ →ₐ[ℂ] R₂ :=
    { toRingHom := (Algebra.TensorProduct.includeRight : Γ →ₐ[L] R₂).toRingHom
      commutes' := fun c => by
        change (Algebra.TensorProduct.includeRight : Γ →ₐ[L] R₂) (algebraMap ℂ (ZAlg W) c) =
          algebraMap P R₂ (algebraMap ℂ P c)
        rw [← hψ, ← (specAlgHom g).commutes c, IsScalarTower.algebraMap_apply ℂ P L] }
  let σ : TopCat.of (AffPt R₂) ⟶ ptFunctor.obj W :=
    TopCat.ofHom ⟨fun χ => (ptAffHomeo W).symm (AffPt.comap ψ χ),
      (ptAffHomeo W).symm.continuous.comp (AffPt.continuous_comap ψ)⟩
  have hσ : σ ≫ ptFunctor.map g ≫ ptAwayHom δ ≫ openIncl (complOpen δ) = etPt (m := m) (R' := R₂) := by
    ext χ : 1
    funext i
    change (ptAwayHomeo δ (ptFunctor.map g (σ χ))).1 i = χ (algebraMap P R₂ (MvPolynomial.X i))
    rw [ptAwayHomeo_map_coe]
    have e1 : ptAffHomeo W (σ χ) = AffPt.comap ψ χ := Homeomorph.apply_symm_apply _ _
    rw [e1]
    exact congrArg χ (hψ _)
  -- kill `z` on `R₂`
  refine frame_tower_kill_aux p δ hIH R g τ n R' R₂ z Q₂ ?_ σ hσ
  change (Q₂.comap ((algebraMap R₁ R₂).comp (algebraMap R' R₁))) = 𝔮
  rw [← Ideal.comap_comap, show Q₂.comap (algebraMap R₁ R₂) = 𝔮.map (algebraMap R' R₁) from hQ₂o.over.symm]
  exact hQ₁c

end generic

section assembly

/-- **Degree-one killing of `j_! j^* R` for every `FrameLocSys` `R`**: the boundary primes and the primes
off `{δ = 0}` (`jShriek_etKill_generic`). -/
theorem jShriek_etKill_one {m : ℕ} (p : ℕ) [Fact p.Prime] (δ : MvPolynomial (Fin m) ℂ) (hIH : IHk p (m + 1))
    (hδ : δ ≠ 0) (R : OSh (TopCat.of (Fin m → ℂ))) (hR : FrameLocSys p δ R) :
    EtKill (kernel (cUnit (zIncl (Bs := TopCat.of (Fin m → ℂ)) (complOpen δ : Set (Fin m → ℂ))ᶜ) R)) 1 := by
  intro R' _ _ _ z 𝔮 _
  have key := (Classical.em (algebraMap (MvPolynomial (Fin m) ℂ) R' δ ∈ 𝔮)).elim
    (jShriek_etKill_one_boundary p δ hIH hδ R hR R' z 𝔮) (jShriek_etKill_generic p δ hIH hδ R hR 0 R' z 𝔮)
  exact key

/-- **`EtKill (j_! j^* R)` in every positive degree for every `FrameLocSys` `R`.** -/
theorem jShriek_etKill {m : ℕ} (p : ℕ) [Fact p.Prime] (δ : MvPolynomial (Fin m) ℂ) (hIH : IHk p (m + 1))
    (hδ : δ ≠ 0) (n : ℕ) (R : OSh (TopCat.of (Fin m → ℂ))) (hR : FrameLocSys p δ R) :
    EtKill (kernel (cUnit (zIncl (Bs := TopCat.of (Fin m → ℂ)) (complOpen δ : Set (Fin m → ℂ))ᶜ) R)) (n + 1) :=
  jShriek_etKill_of_one p δ hIH hδ (fun Q hQ => jShriek_etKill_one p δ hIH hδ Q hQ) n R hR

end assembly

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
