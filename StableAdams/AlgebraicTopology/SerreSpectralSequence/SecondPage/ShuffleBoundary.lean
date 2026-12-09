module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.RelativeSimplexProduct.Shuffle
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The full boundary of the shuffle `ι_a × z`

For a simplicial set `F` and a cycle `w` of `C_b(F)`, the boundary of the Δ-first shuffle
`ι_{n+1} × w` in `C_*(Δ[n+1] × F)` is the alternating sum of its faces:
`∂(ι_{n+1} × w) = Σᵢ (-1)ⁱ (δᵢ × 1)_*(ι_n × w)` (`d_shufΔ_of_cycle`), from the boundary formula
`d_shufGen` of the shuffle chain `θ_{p,q}`.
-/

open CategoryTheory Limits MonoidalCategory Simplicial Opposite

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace SimplicialModel

open SSet StableAdams.ArithmeticFractureSquare.SimplicialFiltration

variable (R : Type u) [CommRing R] {F : SSet.{u}}

/-- `shufGen` only depends on the degree up to the canonical identification. -/
lemma shufGen_cast {N N' : ℕ} (p q : ℕ) (h : p + q = N) (h' : p + q = N') (e : N = N') :
    ((MC R p q).XIsoOfEq e).hom.hom (shufGen R N p q h) = shufGen R N' p q h' := by
  subst e; simp

/-- `(δᵢ × 1) ∘ (ι_n × s) = (ι_{n+1} × s) ∘ (δᵢ × 1)`. -/
lemma mapΔF_mL (n : ℕ) {k : ℕ} (s : F _⦋k⦌) (i : Fin (n + 2)) :
    diagFunctor.map (biMap.{u} (SimplexCategory.δ i) (𝟙 ⦋k⦌)) ≫ mapΔF (n + 1) s =
      mapΔF n s ≫ (SSet.stdSimplex.δ i ▷ F) := by
  ext m st
  · obtain ⟨t, t'⟩ := st
    rfl
  · obtain ⟨t, t'⟩ := st
    change F.map (stdSimplex.objEquiv ((SSet.stdSimplex.map (𝟙 ⦋k⦌)).app m t')).op s =
      F.map (stdSimplex.objEquiv t').op s
    rw [CategoryTheory.Functor.map_id]
    rfl

lemma chainComplexMap_mL (n b : ℕ) {k : ℕ} (s : F _⦋k⦌) (i : Fin (n + 2))
    (y : (MC R n k).X b) :
    ((chainComplexMap (mapΔF (n + 1) s) (ModuleCat.of R R)).f b).hom (mL R n k b i y) =
      ((chainComplexMap (SSet.stdSimplex.δ i ▷ F) (ModuleCat.of R R)).f b).hom
        (((chainComplexMap (mapΔF n s) (ModuleCat.of R R)).f b).hom y) := by
  have e := congrArg (fun φ => (φ.f b).hom y)
    (congrArg (fun g => chainComplexMap g (ModuleCat.of R R)) (mapΔF_mL n s i))
  simp only [chainComplexMap_comp', HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply] at e
  exact e

lemma chainComplexMap_mR (n b : ℕ) {k : ℕ} (s : F _⦋k + 1⦌) (l : Fin (k + 2))
    (y : (MC R n k).X b) :
    ((chainComplexMap (mapΔF n s) (ModuleCat.of R R)).f b).hom (mR R n k b l y) =
      ((chainComplexMap (mapΔF n (F.δ l s)) (ModuleCat.of R R)).f b).hom y := by
  have e := congrArg (fun φ => (φ.f b).hom y)
    (congrArg (fun g => chainComplexMap g (ModuleCat.of R R)) (mapΔF_mR n s l))
  simp only [chainComplexMap_comp', HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply] at e
  exact e

/-- The face terms of the boundary of the shuffle, as a linear map of `w`. -/
noncomputable def shufFaces (n b : ℕ) :
    (F.chainComplex (ModuleCat.of R R)).X b →ₗ[R]
      (((Δ[n + 1] : SSet.{u}) ⊗ F).chainComplex (ModuleCat.of R R)).X (n + b) :=
  ∑ i : Fin (n + 2), ((-1 : R) ^ (i : ℕ)) •
    (((chainComplexMap (SSet.stdSimplex.δ i ▷ F) (ModuleCat.of R R)).f (n + b)).hom ∘ₗ
      shufΔ R n F b)

/-- The differential of `C_*(Δ[n+1] × F)` from degree `n + 1 + b` to `n + b`. -/
noncomputable abbrev dΔF (n b : ℕ) :
    (((Δ[n + 1] : SSet.{u}) ⊗ F).chainComplex (ModuleCat.of R R)).X (n + 1 + b) →ₗ[R]
      (((Δ[n + 1] : SSet.{u}) ⊗ F).chainComplex (ModuleCat.of R R)).X (n + b) :=
  ((((Δ[n + 1] : SSet.{u}) ⊗ F).chainComplex (ModuleCat.of R R)).d (n + 1 + b) (n + b)).hom

lemma dΔF_shufΔ_uchain_aux (n b : ℕ) (s : F _⦋b⦌) :
    dΔF R n b (shufΔ R (n + 1) F b (uchain R s)) =
      ((chainComplexMap (mapΔF (n + 1) s) (ModuleCat.of R R)).f (n + b)).hom
        (faceSumL R (n + b) (n + 1) b (by omega) +
          ((-1 : R) ^ (n + 1)) • faceSumR R (n + b) (n + 1) b (by omega)) := by
  rw [shufΔ_uchain, ← d_shufGen, dΔF, ← hom_comm_apply]
  congr 1
  rw [← shufGen_cast R (n + 1) b (show n + 1 + b = n + b + 1 by omega) rfl
    (show n + b + 1 = n + 1 + b by omega)]
  change ((MC R (n + 1) b).d (n + 1 + b) (n + b)).hom
      (((MC R (n + 1) b).XIsoOfEq _).hom.hom _) = _
  rw [← ModuleCat.comp_apply, HomologicalComplex.XIsoOfEq_hom_comp_d]

lemma faceSumL_push (n b : ℕ) (s : F _⦋b⦌) :
    ((chainComplexMap (mapΔF (n + 1) s) (ModuleCat.of R R)).f (n + b)).hom
        (faceSumL R (n + b) (n + 1) b (by omega)) =
      shufFaces R n b (uchain R s) := by
  simp only [faceSumL, map_sum, map_smul, shufFaces, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [chainComplexMap_mL, shufΔ_uchain]

/-- **The boundary of the shuffle with a cycle is the alternating sum of its faces.** -/
theorem d_shufΔ_of_cycle (n b : ℕ) (w : (F.chainComplex (ModuleCat.of R R)).X b)
    (hw : ((F.chainComplex (ModuleCat.of R R)).d b (b - 1)).hom w = 0) :
    dΔF R n b (shufΔ R (n + 1) F b w) = shufFaces R n b w := by
  cases b with
  | zero =>
    have key : dΔF R n 0 ∘ₗ shufΔ R (n + 1) F 0 = shufFaces R n 0 := by
      refine (uchainBasis R F 0).ext fun s => ?_
      rw [uchainBasis_apply, LinearMap.comp_apply, dΔF_shufΔ_uchain_aux, map_add, faceSumL_push]
      simp [faceSumR]
    exact LinearMap.congr_fun key w
  | succ b =>
    let T : (F.chainComplex (ModuleCat.of R R)).X (b + 1) →ₗ[R]
        (((Δ[n + 1] : SSet.{u}) ⊗ F).chainComplex (ModuleCat.of R R)).X (n + (b + 1)) :=
      ((((Δ[n + 1] : SSet.{u}) ⊗ F).chainComplex (ModuleCat.of R R)).XIsoOfEq
          (show n + 1 + b = n + (b + 1) by omega)).hom.hom ∘ₗ
        shufΔ R (n + 1) F b ∘ₗ ((F.chainComplex (ModuleCat.of R R)).d (b + 1) b).hom
    have key : dΔF R n (b + 1) ∘ₗ shufΔ R (n + 1) F (b + 1) =
        shufFaces R n (b + 1) + ((-1 : R) ^ (n + 1)) • T := by
      refine (uchainBasis R F (b + 1)).ext fun s => ?_
      rw [uchainBasis_apply, LinearMap.comp_apply, dΔF_shufΔ_uchain_aux, map_add, faceSumL_push,
        LinearMap.add_apply, LinearMap.smul_apply, map_smul]
      congr 2
      simp only [T, faceSumR, map_sum, map_smul, LinearMap.comp_apply, uchain_d]
      refine Finset.sum_congr rfl fun l _ => ?_
      congr 1
      rw [chainComplexMap_mR, shufΔ_uchain,
        ← shufGen_cast R (n + 1) b rfl (by omega) (show n + 1 + b = n + (b + 1) by omega)]
      rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
        HomologicalComplex.XIsoOfEq_hom_naturality]
    have := LinearMap.congr_fun key w
    rw [LinearMap.comp_apply] at this
    rw [this, LinearMap.add_apply, LinearMap.smul_apply]
    have hT : T w = 0 := by
      simp only [T, LinearMap.comp_apply]
      rw [show ((F.chainComplex (ModuleCat.of R R)).d (b + 1) b).hom w = 0 from hw, map_zero,
        map_zero]
    rw [hT, smul_zero, add_zero]

end SimplicialModel

end StableAdams.ArithmeticFractureSquare
