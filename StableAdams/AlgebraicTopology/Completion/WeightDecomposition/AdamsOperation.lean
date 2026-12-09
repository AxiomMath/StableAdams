module

public import StableAdams.AlgebraicTopology.Completion.NormalizedConnectivity.MultiCrossEffect
public import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Adams operations on the homology of `U G` act polynomially

Let `G` be a simplicial module over a commutative ring `R` and `ψ^j : U G ⟶ U G` the map
induced by multiplication by `j : ℕ`. In the convolution algebra of `R[U G]` (product along the
diagonal, sum along the addition) `ψ^j = (ψ^0 + π)^{*j}` with `π = ψ^1 - ψ^0`, and
`π^{*n} = add ∘ εC ∘ diag` is the `n`-fold cross effect. So if `G` is `c`-connected, the
multi-factor cross-effect estimate `GrowthGen.homologyMap_εC_eq_zero` makes the `n`-th forward
difference of `j ↦ H_m(ψ^j)` vanish at `0` for `m < n (c + 1)`, and Newton's formula gives

`H_m(ψ^j) = Σ_{k < n₀} C(j, k) • Δ^k H_m(ψ^•)(0)` whenever `m < n₀ (c + 1)`.
-/

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology MonoidalCategory
  CartesianMonoidalCategory

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Weights

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKCompleteness.GrowthGen SSet Finset
  StableAdams.ArithmeticFractureSquare.SimplicialFiltration

variable {R : Type u} [CommRing R] (G : SimplicialObject (ModuleCat.{u} R))

/-- Multiplication by `j : ℕ` on a simplicial module. -/
def mulS (j : ℕ) : G ⟶ G where
  app p := ModuleCat.ofHom (j • LinearMap.id)
  naturality _ _ θ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    change j • (G.map θ).hom x = (G.map θ).hom (j • x)
    exact (map_nsmul _ _ _).symm

@[simp] lemma mulS_apply (j : ℕ) {p : SimplexCategoryᵒᵖ} (x : G.obj p) :
    ((mulS G j).app p).hom x = j • x := rfl

/-- The Adams operation `ψ^j : U G ⟶ U G`. -/
abbrev psi (j : ℕ) : U G ⟶ U G := Umap (mulS G j)

variable (n : ℕ)

/-- The `n` copies of `G`. -/
abbrev copies : Fin n → SimplicialObject (ModuleCat.{u} R) := fun _ => G

/-- The diagonal `G ⟶ Gⁿ`. -/
def diagS : G ⟶ piS (copies G n) where
  app p := ModuleCat.ofHom (LinearMap.pi fun _ => LinearMap.id)
  naturality _ _ θ := by
    ext x : 2
    rfl

/-- The sum `Gⁿ ⟶ G`. -/
def sumS : piS (copies G n) ⟶ G where
  app p := ModuleCat.ofHom
    { toFun := fun x => ∑ i, x i
      map_add' := fun x y => by simp [Finset.sum_add_distrib]
      map_smul' := fun r x => by simp [Finset.smul_sum] }
  naturality _ _ θ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    change ∑ i, (G.map θ).hom (x i) = (G.map θ).hom (∑ i, x i)
    rw [map_sum]

@[simp] lemma sumS_apply {p : SimplexCategoryᵒᵖ} (x : (piS (copies G n)).obj p) :
    ((sumS G n).app p).hom x = ∑ i, x i := rfl

lemma diagS_zeroOn_sumS (V : Finset (Fin n)) :
    diagS G n ≫ zeroOn (copies G n) V ≫ sumS G n = mulS G (n - V.card) := by
  ext p x : 3
  change ((sumS G n).app p).hom (((zeroOn (copies G n) V).app p).hom (fun _ => x)) = _
  rw [sumS_apply, mulS_apply]
  have hz : ∀ i, (((zeroOn (copies G n) V).app p).hom (fun _ => x)) i = if i ∈ V then 0 else x :=
    fun i => zeroOn_apply _ _ _ _
  simp_rw [hz]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const]
  congr 1
  rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.compl_eq_univ_sdiff,
    Finset.card_compl, Fintype.card_fin]

/-- The diagonal `U G ⟶ U(Gⁿ) × C`. -/
abbrev diagU (C : SSet.{u}) (c₀ : U G ⟶ C) : U G ⟶ UE (copies G n) ⊗ C :=
  lift (Umap (diagS G n)) c₀

/-- The addition `U(Gⁿ) × C ⟶ U G`. -/
abbrev addU (C : SSet.{u}) : UE (copies G n) ⊗ C ⟶ U G :=
  fst _ _ ≫ Umap (sumS G n)

lemma diagU_φY_addU (C : SSet.{u}) (c₀ : U G ⟶ C) (V : Finset (Fin n)) :
    diagU G n C c₀ ≫ φY (copies G n) C V ≫ addU G n C = psi G (n - V.card) := by
  change _ = Umap (mulS G _)
  rw [← diagS_zeroOn_sumS G n V]
  simp only [φY, addU, diagU, lift_map_assoc, lift_fst_assoc]
  rfl

variable {G}

/-- **`π^{*n}` on chains**: `diag ≫ εC ≫ add = Σ_V (-1)^{|V|} ψ^{n - |V|}`. -/
lemma diag_εC_add (C : SSet.{u}) (c₀ : U G ⟶ C) :
    chainComplexMap (diagU G n C c₀) (ModuleCat.of R R) ≫ εC (copies G n) C Finset.univ ≫
        chainComplexMap (addU G n C) (ModuleCat.of R R) =
      ∑ V ∈ (Finset.univ : Finset (Fin n)).powerset,
        ((-1 : ℤ) ^ V.card) • chainComplexMap (psi G (n - V.card)) (ModuleCat.of R R) := by
  rw [εC, εS, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, χC, ← chainComplexMap_comp',
    ← chainComplexMap_comp', diagU_φY_addU]

/-- The function `j ↦ H_m(ψ^j)`. -/
abbrev hpsi (G : SimplicialObject (ModuleCat.{u} R)) (m : ℕ) (j : ℕ) :
    ((U G).chainComplex (ModuleCat.of R R)).homology m ⟶
      ((U G).chainComplex (ModuleCat.of R R)).homology m :=
  HomologicalComplex.homologyMap (chainComplexMap (psi G j) (ModuleCat.of R R)) m

lemma sum_powerset_eq_fwdDiff {M : Type*} [AddCommGroup M] (f : ℕ → M) :
    ∑ V ∈ (Finset.univ : Finset (Fin n)).powerset, ((-1 : ℤ) ^ V.card) • f (n - V.card) =
      (fwdDiff 1)^[n] f 0 := by
  rw [fwdDiff_iter_eq_sum_shift, Finset.sum_powerset_apply_card
    (fun m => ((-1 : ℤ) ^ m) • f (n - m)), Finset.card_univ, Fintype.card_fin,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega,
    Nat.choose_symm (by omega : k ≤ n), zero_add, smul_eq_mul, mul_one, mul_smul, natCast_zsmul,
    smul_comm]

variable (G)

/-- **The cross-effect estimate for Adams operations.** If `H_k(N G) = 0` for `k ≤ c`, the
`n`-th forward difference of `j ↦ H_m(ψ^j)` vanishes at `0` for `m < n (c + 1)`. -/
theorem fwdDiff_iter_hpsi_eq_zero (c : ℕ)
    (hG : ∀ k ≤ c, Subsingleton ((moore G).homology k)) (m : ℕ) (hm : m < n * (c + 1)) :
    (fwdDiff 1)^[n] (hpsi G m) 0 = 0 := by
  rw [← sum_powerset_eq_fwdDiff]
  have h0 : HomologicalComplex.homologyMap (∑ V ∈ (Finset.univ : Finset (Fin n)).powerset,
      ((-1 : ℤ) ^ V.card) • chainComplexMap (psi G (n - V.card)) (ModuleCat.of R R)) m = 0 := by
    rw [← diag_εC_add n (𝟙_ SSet.{u}) (toUnit _), HomologicalComplex.homologyMap_comp,
      HomologicalComplex.homologyMap_comp,
      homologyMap_εC_eq_zero (copies G n) (fun _ => c) Finset.univ (fun _ _ => hG) _ m
        (by simpa [Finset.sum_const] using hm), zero_comp, comp_zero]
  have h1 := (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) m).map_sum
    (fun V : Finset (Fin n) => ((-1 : ℤ) ^ V.card) • chainComplexMap (psi G (n - V.card))
      (ModuleCat.of R R)) (Finset.univ : Finset (Fin n)).powerset
  simp only [HomologicalComplex.homologyFunctor_map] at h1
  rw [← h0, h1]
  refine Finset.sum_congr rfl fun V _ => ?_
  exact ((HomologicalComplex.homologyFunctor _ _ m).map_zsmul).symm

/-- **Polynomiality of the Adams operations.** If `H_k(N G) = 0` for `k ≤ c` and
`m < n₀ (c + 1)`, then `H_m(ψ^j) = Σ_{k < n₀} C(j, k) • Δ^k H_m(ψ^•)(0)` for every `j`. -/
theorem hpsi_eq_sum_choose (c : ℕ) (hG : ∀ k ≤ c, Subsingleton ((moore G).homology k))
    (m n₀ : ℕ) (hm : m < n₀ * (c + 1)) (j : ℕ) :
    hpsi G m j = ∑ k ∈ range n₀, j.choose k • (fwdDiff 1)^[k] (hpsi G m) 0 := by
  have h := shift_eq_sum_fwdDiff_iter (h := 1) (hpsi G m) j 0
  rw [zero_add, smul_eq_mul, mul_one] at h
  rw [h]
  have hsub1 : range (j + 1) ⊆ range (j + 1 + n₀) := range_subset_range.mpr (by omega)
  have hsub2 : range n₀ ⊆ range (j + 1 + n₀) := range_subset_range.mpr (by omega)
  rw [Finset.sum_subset hsub1 fun k _ hk => by
      rw [mem_range, not_lt] at hk
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_smul],
    Finset.sum_subset hsub2 fun k _ hk => by
      rw [mem_range, not_lt] at hk
      rw [fwdDiff_iter_hpsi_eq_zero G k c hG m
        (lt_of_lt_of_le hm (Nat.mul_le_mul_right _ hk)), smul_zero]]

lemma mulS_comp (j l : ℕ) : mulS G j ≫ mulS G l = mulS G (j * l) := by
  ext p x : 3
  change l • (j • x) = (j * l) • x
  rw [smul_smul, mul_comm]

lemma mulS_one : mulS G 1 = 𝟙 G := by
  ext p x : 3
  change 1 • x = x
  rw [one_smul]

/-- `H_m(ψ^j) ≫ H_m(ψ^l) = H_m(ψ^{jl})`. -/
lemma hpsi_comp (m j l : ℕ) : hpsi G m j ≫ hpsi G m l = hpsi G m (j * l) := by
  rw [hpsi, hpsi, hpsi, ← HomologicalComplex.homologyMap_comp, ← chainComplexMap_comp']
  change HomologicalComplex.homologyMap (chainComplexMap (Umap (mulS G j ≫ mulS G l)) _) m = _
  rw [mulS_comp]

lemma hpsi_one (m : ℕ) : hpsi G m 1 = 𝟙 _ := by
  rw [hpsi]
  change HomologicalComplex.homologyMap (chainComplexMap (Umap (mulS G 1)) _) m = _
  rw [mulS_one]
  change HomologicalComplex.homologyMap (chainComplexMap (𝟙 (U G)) _) m = _
  rw [chainComplexMap_id', HomologicalComplex.homologyMap_id]

lemma psi_zero_eq_const : psi G 0 = SSet.const (X := U G) (0 : G _⦋0⦌) := by
  ext n x
  change (0 : ℕ) • x = (G.map _).hom 0
  rw [zero_smul, map_zero]

/-- **`ψ^0` kills positive-degree homology**: it factors through `Δ[0]`. -/
lemma hpsi_zero_eq_zero (m : ℕ) (hm : 0 < m) : hpsi G m 0 = 0 := by
  have hfac : psi G 0 = SSet.const (X := U G) (stdSimplex.obj₀Equiv.symm 0 : Δ[0] _⦋0⦌) ≫
      SSet.const (X := Δ[0]) (0 : G _⦋0⦌) := by
    rw [psi_zero_eq_const, SSet.const_comp]
    congr 1
    change (0 : G _⦋0⦌) = (G.map _).hom 0
    rw [map_zero]
  have hZ : Limits.IsZero (((Δ[0] : SSet.{u}).chainComplex (ModuleCat.of R R)).homology m) :=
    SSet.isZero_homology_of_hasDimensionLT (Δ[0] : SSet.{u}) (ModuleCat.of R R) m 1 (by omega)
  rw [hpsi, hfac, chainComplexMap_comp', HomologicalComplex.homologyMap_comp,
    hZ.eq_zero_of_tgt (HomologicalComplex.homologyMap _ m), Limits.zero_comp]

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Weights
