module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PointModel
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.ComplexPoints.SpherePowerPoints
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The analytic point spaces `𝒮^{top}(ℂ)^i` are the unit model on `ℂ^×`

`𝒮^{top}(ℂ)^i = (gradedS (Spec ℂ) i).ptSimp` is the simplicial space of complex points of the
complex sphere scheme `𝒮^i_ℂ` (the base change of the `ℤ`-form) with the analytic topology. Using the coordinate homeomorphisms `SPowHomeo` and their
operator laws `SPow_op_base/collapse/survive`, one obtains `sphereModel i (ℂ^×_{an}) ≅ 𝒮^{top}(ℂ)^i`
as simplicial topological spaces.
-/

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.TeichFrob

open CategoryTheory AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories Opposite Topology

/-- `𝒮^{top}(ℂ)^i`: complex points of the sphere scheme with the analytic topology. -/
abbrev sphTop (i : ℕ) : SimplicialObject TopCat.{0} := (gradedS SpecC i).ptSimp

/-- `ℂ^× ≃ₜ ℂ^1 ∖ 0`. -/
def unitsPunct : ℂˣ ≃ₜ ({0}ᶜ : Set (Fin 1 → ℂ)) where
  toFun u := ⟨fun _ => (u : ℂ), fun h => u.ne_zero (congrFun h 0)⟩
  invFun v := Units.mk0 (v.1 0) fun h => v.2 (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
  left_inv u := Units.ext rfl
  right_inv v := Subtype.ext (funext fun i => by rw [Subsingleton.elim i 0]; rfl)
  continuous_toFun := (continuous_pi fun _ => Units.continuous_val).subtype_mk _
  continuous_invFun := by
    refine Units.continuous_iff.mpr ⟨(continuous_apply 0).comp continuous_subtype_val, ?_⟩
    exact ((continuous_apply 0).comp continuous_subtype_val).inv₀ fun v h =>
      v.2 (funext fun i => by rw [Subsingleton.elim i 0]; exact h)

/-- Mixed labels are the surjective labels. -/
def mixSurj (s : SimplexCategory) : Mixed s ≃ₜ SurjLab s where
  toFun m := ⟨m.a, (surjective_iff_mixed m.a).mpr m.mixed⟩
  invFun l := ⟨l.1, (surjective_iff_mixed l.1).mp l.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- Complement coordinates: `Comp ℂ^× s ≃ₜ SCompl s`. -/
def compTop (s : SimplexCategory) : Comp ℂˣ s ≃ₜ SCompl s :=
  Homeomorph.sumCongr (Homeomorph.refl _) ((mixSurj s).prodCongr unitsPunct)

theorem sComplOp_compTop {r s : SimplexCategory} (θ : r ⟶ s) (c : Comp ℂˣ s) :
    sComplOp θ (compTop s c) = Sum.map id (compTop r) (compMap θ c) := by
  classical
  rcases c with p | ⟨m, a⟩
  · rfl
  · by_cases hm : IsMixed (θ ≫ m.a)
    · have hs : Function.Surjective (θ ≫ m.a) := (surjective_iff_mixed _).mpr hm
      simp only [compMap, hm, ↓reduceDIte]
      change (if h : Function.Surjective (θ ≫ m.a) then _ else _) = _
      exact (dite_eq_left_of_eq_true (eq_true hs)).trans rfl
    · have hs : ¬ Function.Surjective (θ ≫ m.a) := fun h => hm ((surjective_iff_mixed _).mp h)
      by_cases hz : IsZeroLabel (θ ≫ m.a)
      · have h0 : ¬ (θ ≫ m.a) 0 = 1 := by
          intro h
          have := (hz 0).symm.trans h
          exact absurd this (by decide)
        simp only [compMap, hm, ↓reduceDIte, hz, ↓reduceIte]
        change (if h : Function.Surjective (θ ≫ m.a) then _ else _) = _
        exact (dite_eq_right_of_eq_false (eq_false hs)).trans
          ((ite_eq_right_of_eq_false _ _ (eq_false h0)).trans rfl)
      · have h1 : (θ ≫ m.a) 0 = 1 := isOneLabel_of_not hm hz 0
        simp only [compMap, hm, ↓reduceDIte, hz, ↓reduceIte]
        change (if h : Function.Surjective (θ ≫ m.a) then _ else _) = _
        exact (dite_eq_right_of_eq_false (eq_false hs)).trans
          ((ite_eq_left_of_eq_true _ _ (eq_true h1)).trans rfl)

/-- Coordinates of the model `Pow ℂ^× (m+1) s ≃ₜ SPowCoord s m`. -/
def powTopCoord (s : SimplexCategory) (m : ℕ) : Pow ℂˣ (m + 1) s ≃ₜ SPowCoord s m :=
  Homeomorph.sumCongr (Homeomorph.refl _) (Homeomorph.piCongrRight fun _ => compTop s)

/-- Degree `s` of the comparison for `i = m + 1`. -/
def powTopHomeo (s : SimplexCategory) (m : ℕ) :
    Pow ℂˣ (m + 1) s ≃ₜ (gradedS SpecC (m + 1)).ptSimp.obj (op s) :=
  (powTopCoord s m).trans (SPowHomeo s m).symm

theorem powTopHomeo_op {r s : SimplexCategory} (θ : r ⟶ s) (m : ℕ) (v : Pow ℂˣ (m + 1) s) :
    SPowOp θ m (powTopHomeo s m v) = powTopHomeo r m (powMap (m + 1) θ v) := by
  apply (SPowHomeo r m).injective
  change _ = SPowHomeo r m ((SPowHomeo r m).symm (powTopCoord r m (powMap (m + 1) θ v)))
  rw [Homeomorph.apply_symm_apply]
  rcases v with p | f
  · exact SPow_op_base θ m
  · change SPowHomeo r m (SPowOp θ m ((SPowHomeo s m).symm (Sum.inr fun j => compTop s (f j)))) =
      powTopCoord r m (collapse fun k => compMap θ (f k))
    rcases exists_eq_inr_or (f := fun k => compMap θ (f k)) with ⟨c, hc⟩ | ⟨k, hk⟩
    · rw [hc, collapse_inr]
      refine SPow_op_survive θ m _ (fun j => compTop r (c j)) fun j => ?_
      rw [sComplOp_compTop, congrFun hc j]
      rfl
    · rw [collapse_of_inl k ⟨⟩ hk]
      refine SPow_op_collapse θ m _ k ?_
      rw [sComplOp_compTop, hk]
      rfl

instance : Unique (Pt (𝟙 SpecC)) := inferInstance

/-- Degree `s` of the comparison `sphereModel i (ℂ^×_{an}) ≅ 𝒮^{top}(ℂ)^i`. -/
def sphTopCmpApp : (i : ℕ) → (s : SimplexCategoryᵒᵖ) →
    ((sphereModel i).obj (TopCat.of ℂˣ)).obj s ≅ (sphTop i).obj s
  | 0, _ => TopCat.isoOfHomeo (X := TopCat.of PUnit) (Y := TopCat.of (Pt (𝟙 SpecC)))
      (Homeomorph.homeomorphOfUnique _ _)
  | m + 1, s => TopCat.isoOfHomeo (X := TopCat.of (Pow ℂˣ (m + 1) s.unop))
      (Y := (gradedS SpecC (m + 1)).ptSimp.obj (op s.unop)) (powTopHomeo s.unop m)

/-- The comparison `sphereModel i (ℂ^×_{an}) ≅ 𝒮^{top}(ℂ)^i` of simplicial topological spaces. -/
def sphTopCmp (i : ℕ) : (sphereModel i).obj (TopCat.of ℂˣ) ≅ sphTop i :=
  NatIso.ofComponents (sphTopCmpApp i) (by
    intro x y α
    match i with
    | 0 => ext v; exact Subsingleton.elim (α := Pt (𝟙 SpecC)) _ _
    | m + 1 =>
      ext v
      change powTopHomeo y.unop m (powMap (m + 1) α.unop v) =
        SPowOp α.unop m (powTopHomeo x.unop m v)
      exact (powTopHomeo_op α.unop m v).symm)

lemma sphTopCmp_hom_succ (m : ℕ) (s : SimplexCategoryᵒᵖ) (v : Pow ℂˣ (m + 1) s.unop) :
    (sphTopCmp (m + 1)).hom.app s v = powTopHomeo s.unop m v := rfl

end StableAdams.ArithmeticFractureSquare.TeichFrob

end
