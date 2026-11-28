/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.GroupTheory.Nilpotent
public import StableAdams.Topology.Sheaves.ExtensionByZero.Stalk
public import StableAdams.Topology.Sheaves.Leray.R1ComponentRestriction
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeOne.FiniteEtalePullback
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeOne.LocalSystem
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.IsoFrameTrivialization
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeOne.StalkVectorSpace
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.ConstantOnCover
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Algebraic frame covers of local systems on `{δ ≠ 0}`

**`exists_frame_of_locSys`**: let `F` be an abelian sheaf on `ℂ^m` whose germ maps are bijective on a basis `Bs`
of contractible opens of `{δ ≠ 0}` (`δ ≠ 0`), with finite stalks killed by the prime `p` over `{δ ≠ 0}`. Then there
are `r`, an affine `W` and a finite étale `g : W ⟶ Spec ℂ[x]_δ` with `Pt(g)` surjective, and an isomorphism from the
pullback of `F` along `Pt(W) ⟶ {δ ≠ 0} ⊆ ℂ^m` to the constant sheaf `𝔽_p^r`.

The cover is the isomorphism-frame covering of `F|_{δ ≠ 0}` (`isoFrames`, a finite covering), algebraized by
affine Riemann existence (`exists_alg_of_covering`); the trivialization is `liftIsoConst` along the frame
lift, moved to the pullback along `ptAwayHom ≫ openIncl` by `pullCompIso` and `restrIso`.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.EtaleHomotopyType
  StableAdams.EtaleHomotopyType.Artin

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {m : ℕ} (δ : MvPolynomial (Fin m) ℂ)

/-- **Local systems on `{δ ≠ 0}` with finite `p`-torsion stalks have algebraic frame covers.** -/
theorem exists_frame_of_locSys (p : ℕ) [Fact p.Prime] (hδ : δ ≠ 0) (F : OSh (TopCat.of (Fin m → ℂ)))
    (Bs : Set (Opens (TopCat.of (Fin m → ℂ)))) (hBs : Bs ⊆ contrOpens (complOpen δ))
    (hbasis : ∀ y ∈ complOpen δ, ∀ W' : Opens (TopCat.of (Fin m → ℂ)), y ∈ W' → ∃ U ∈ Bs, y ∈ U ∧ U ≤ W')
    (hbij : ∀ U ∈ Bs, ∀ (y : Fin m → ℂ) (hy : y ∈ U), Function.Bijective (TopCat.Presheaf.germ F.obj U y hy))
    (hfin : ∀ y ∈ complOpen δ, Finite ((stalkG y).obj F))
    (htor : ∀ y ∈ complOpen δ, ∀ t : (stalkG y).obj F, p • t = 0) :
    ∃ (r : ℕ) (W : Over SpecC) (g : W ⟶ specOver (Localization.Away δ)),
      IsAffine W.left ∧ AlgebraicGeometry.IsFinite g.left ∧ Etale g.left ∧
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
  obtain ⟨W, g, hgf, hge, -, e, he⟩ := exists_alg_of_covering δ L.proj L.isCoveringMap_proj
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
  refine ⟨r, W, g, hWa, hgf, hge, hsurj, ⟨?_⟩⟩
  exact (pullCompIso (ptFunctor.map g) (ptAwayHom δ ≫ openIncl (complOpen δ))).app F ≪≫
    (oPull (ptFunctor.map g)).mapIso ((pullCompIso (ptAwayHom δ) (openIncl (complOpen δ))).app F) ≪≫
    (oPull (ptFunctor.map g)).mapIso ((oPull (ptAwayHom δ)).mapIso (restrIso (complOpen δ) F)) ≪≫
    liftPullIso δ F' Bs hBs' hbasis (fun U => ToType (F'.1.obj (op U))) (fun _ s => s)
      (fun h s => F'.1.map (homOfLE h).op s) (fun _ _ _ _ => rfl) hbij' (fun _ _ _ => rfl) G W g σ hv

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
