module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.AnalyticPoints
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.BaseChange.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.FieldPointsEquiv
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Complex points of the complex form are complex points of the `ℤ`-form

A complex point `x` of `𝒮^i_ℂ = gradedS (Spec ℂ) i` (a section of `𝒮^i_{ℂ,s} → Spec ℂ`) gives the
`ℂ`-point `x ≫ bc` of the `ℤ`-form `𝒮^i`, where `bc` is the base-change comparison map (`bcSn`, a
pullback square over `Spec ℂ → Spec ℤ`); this is `bcPt`. In the unit coordinates it is the identity:
`bcPt m s (powTopHomeo s m v) = powPt m v` (`bcPt_powTopHomeo`).
-/

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.TeichFrob

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories Opposite Topology

/-- The base map `Spec ℂ ⟶ Spec ℤ`. -/
abbrev bZ : SpecC ⟶ ZB := toZB SpecC

/-- A unit point of `U_{1,ℂ}` maps to the unit point of `U_{1,ℤ}` with the same coordinate. -/
lemma punct_bcU (a : ℂˣ) :
    ((punctHomeo 1).symm (unitsPunct a)).1 ≫ bcU bZ 1 = unitPt ℂ a := by
  set y := (punctHomeo 1).symm (unitsPunct a)
  have hy : ((punctHomeo 1 y : Fin 1 → ℂ)) = ptCoord 1 (Pt.incl (affStr 1) _ y) :=
    (analytic_affine_puncture_coordinate_models 1).2.1.choose_spec y
  rw [Homeomorph.apply_symm_apply] at hy
  refine (cancel_mono (puncturedOpens ZB 1).ι).mp (pt_ext_affA ℂ ?_)
  apply (gammaEquiv ℂ).injective
  rw [coord1_unitPt, Category.assoc, bcU_ι, coord1]
  have h0 := congrFun hy 0
  change (a : ℂ) = (Scheme.ΓSpecIso (.of ℂ)).hom
    ((y.1 ≫ (puncturedOpens SpecC 1).ι).appTop (AffineSpace.coord SpecC 0)) at h0
  rw [h0, ← Category.assoc, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    AffineSpace.map_appTop_coord]
  rfl

lemma SCompl_symm_inl (s : SimplexCategory) :
    ((SComplCoordHomeo s).symm (Sum.inl ())).1 = (StableAdams.AlgebraicPermutativeCategories.unitPt ()).1 ≫ coprod.inl := rfl

lemma SCompl_symm_inr (s : SimplexCategory) (l : SurjLab s) (w : ({0}ᶜ : Set (Fin 1 → ℂ))) :
    ((SComplCoordHomeo s).symm (Sum.inr (l, w))).1 =
      (((punctHomeo 1).symm w).1 ≫ Sigma.ι (fun _ : StableAdams.AlgebraicPermutativeCategories.Mixed s => AffU SpecC 1)
        ((mixedEquivSurj s).symm l)) ≫ coprod.inr := rfl

lemma bcSsplit_φ (s : SimplexCategory) :
    (bcSsplit bZ).φ s = coprod.map bZ (Limits.Sigma.map fun _ : StableAdams.AlgebraicPermutativeCategories.Mixed s => bcU bZ 1) := rfl

lemma compl_bc_inl (s : SimplexCategory) :
    ((StableAdams.AlgebraicPermutativeCategories.unitPt ()).1 ≫
      (coprod.inl : SpecC ⟶ SpecC ⨿ ∐ fun _ : StableAdams.AlgebraicPermutativeCategories.Mixed s => AffU SpecC 1)) ≫
      coprod.map bZ (Limits.Sigma.map fun _ : StableAdams.AlgebraicPermutativeCategories.Mixed s => bcU bZ 1) =
      toZB SpecC ≫ coprod.inl := by
  rw [Category.assoc, coprod.inl_map, ← Category.assoc]
  exact congrArg (· ≫ coprod.inl) (toZB_eq _ _)

lemma compl_bc_inr (s : SimplexCategory) (l : StableAdams.AlgebraicPermutativeCategories.Mixed s) (a : ℂˣ) :
    (((punctHomeo 1).symm (unitsPunct a)).1 ≫
      Sigma.ι (fun _ : StableAdams.AlgebraicPermutativeCategories.Mixed s => AffU SpecC 1) l ≫
      (coprod.inr : _ ⟶ SpecC ⨿ ∐ fun _ : StableAdams.AlgebraicPermutativeCategories.Mixed s => AffU SpecC 1)) ≫
      coprod.map bZ (Limits.Sigma.map fun _ : StableAdams.AlgebraicPermutativeCategories.Mixed s => bcU bZ 1) =
      (unitPt ℂ a ≫ Sigma.ι (fun _ : StableAdams.AlgebraicPermutativeCategories.Mixed s => AffU ZB 1) l) ≫ coprod.inr := by
  rw [Category.assoc, Category.assoc, coprod.inr_map, ← Category.assoc (Sigma.ι _ _),
    Limits.Sigma.ι_map, ← Category.assoc, ← Category.assoc, punct_bcU, Category.assoc]

/-- Complement coordinates: base change of the analytic complement point is `compPt`. -/
lemma compl_bc {s : SimplexCategory} (c : Comp ℂˣ s) :
    ((SComplCoordHomeo s).symm (compTop s c)).1 ≫ (bcSsplit bZ).φ s = compPt c := by
  rcases c with p | ⟨mm, a⟩
  · exact (congrArg (· ≫ (bcSsplit bZ).φ s) (SCompl_symm_inl s)).trans (compl_bc_inl s)
  · exact (congrArg (· ≫ (bcSsplit bZ).φ s)
      ((SCompl_symm_inr s (mixSurj s mm) (unitsPunct a)).trans (Category.assoc _ _ _))).trans
      (compl_bc_inr s _ a)

variable (m : ℕ)

lemma liftN_bc {s : SimplexCategory}
    (x : Fin (m + 1) → (SpecC ⟶ (sphereSplitS SpecC).obj' s))
    (h : ∀ j, x j ≫ (sphereSplitS SpecC).p s = 𝟙 SpecC) :
    SplitSimplicial.liftN (𝟙 SpecC) m x h ≫ (bcSn bZ m).φ s =
      SplitSimplicial.liftN (toZB _) m (fun j => x j ≫ (bcSsplit bZ).φ s)
        (fun _ => toZB_eq _ _) :=
  SplitSimplicial.prjN_ext m fun j => by
    rw [SplitSimplicial.liftN_prj, Category.assoc, SplitSimplicial.BC.pow_prj, ← Category.assoc,
      SplitSimplicial.liftN_prj]

/-- A complex point of `𝒮^{m+1}_ℂ` as a `ℂ`-point of the `ℤ`-form, by base change. -/
def bcPt (s : SimplexCategory) (x : (gradedS SpecC (m + 1)).ptSimp.obj (op s)) :
    SpecF ℂ ⟶ ZB ⨿ (KS.smashPow m).obj' s :=
  x.1 ≫ coprod.map bZ ((bcSn bZ m).φ s)

/-- In unit coordinates the base-change identification is the identity. -/
theorem bcPt_powTopHomeo (s : SimplexCategory) (v : Pow ℂˣ (m + 1) s) :
    bcPt m s (powTopHomeo s m v) = powPt m v := by
  rcases v with p | f
  · change ((SplitSimplicial.powPtCoord (sphereSplitS SpecC) s m).symm (Sum.inl ())).1 ≫ _ = _
    rw [SplitSimplicial.powPtCoord_symm_base, coprod.inl_map]
    exact congrArg (· ≫ coprod.inl) (toZB_eq _ _)
  · change ((SplitSimplicial.powPtCoord (sphereSplitS SpecC) s m).symm
      (Sum.inr fun j => (SComplCoordHomeo s).symm (compTop s (f j)))).1 ≫ _ = _
    rw [SplitSimplicial.powPtCoord_symm_tuple, Category.assoc, coprod.inr_map, ← Category.assoc,
      liftN_bc]
    simp only [compl_bc]
    rfl

end StableAdams.ArithmeticFractureSquare.TeichFrob

end
