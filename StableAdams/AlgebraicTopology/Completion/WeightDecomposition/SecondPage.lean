module

public import StableAdams.AlgebraicTopology.SimplicialModule.Fibration.Untwisting
public import StableAdams.AlgebraicTopology.Completion.WeightDecomposition.TensorProduct
public import StableAdams.AlgebraicTopology.Completion.WeightDecomposition.HomologyDecomposition
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.SecondPage.Naturality
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.NormalizedHomology
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# No weight one off the axes of the second page

Let `R` be a field of characteristic zero and `φ : A ⟶ B` a degreewise surjective map of
simplicial `R`-modules with connected base `B` and connected kernel `K`. Multiplication by `2`
is a map of the fibration `U φ` to itself; let `ψ` be the induced endomorphism of the base
filtration spectral sequence. **`noTwo_E_one`**: if `a, b ≥ 1`, then `ψ` on `E²_{a, a+b}` is
annihilated by a polynomial not vanishing at `2`; in particular (`NoTwo.eq_zero_of_eigen`) every
`x ∈ E²_{a, a+b}` with `ψ x = 2 x` is zero.

Route: `E²_{a,a+b} ≅ H_a(U B; H_b(U K))` (`secondPageEquiv`) `≅ H_a(N(U B; H_b(U K)))` (untwisting,
`untwistX_naturality`) `≅ H_a(N(U B; R) ⊗ H_b(U K))` (`tensorIso`) `≅ H_a(U B) ⊗ H_b(U K)`
(`ProjectiveTensor.comparisonEquiv`), carrying `ψ` to `ψ_B ⊗ ψ_K`; both factors carry the
Eulerian weight decompositions of `Weights` without weight `0` (`a, b > 0`), so
`noTwo_tensor` applies.
-/

open CategoryTheory Limits Simplicial HomotopicalAlgebra Opposite Finset TensorProduct

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.WeightSS

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.FilteredSpectral StableAdams.ArithmeticFractureSquare.SimplicialFiltration StableAdams.ArithmeticFractureSquare.SerreSS
  StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized
  StableAdams.ArithmeticFractureSquare.ProjectiveTensor StableAdams.ArithmeticFractureSquare.BKCompleteness.Weights

local notation "UM" => StableAdams.ArithmeticFractureSquare.SimplicialModel.U

/-! ### Generic homology transports -/

section Generic

variable {R : Type u} [CommRing R]

/-- The concrete homology isomorphism of an isomorphism of complexes. -/
def hcIso {C D : ChainComplex (ModuleCat.{u} R) ℕ} (e : C ≅ D) (n : ℕ) : Hc C n ≃ₗ[R] Hc D n :=
  LinearEquiv.ofLinearMap (hcMap e.hom n) (hcMap e.inv n)
    (by rw [← hcMap_comp, e.inv_hom_id, hcMap_id])
    (by rw [← hcMap_comp, e.hom_inv_id, hcMap_id])

lemma hcIso_apply {C D : ChainComplex (ModuleCat.{u} R) ℕ} (e : C ≅ D) (n : ℕ) (x : Hc C n) :
    hcIso e n x = hcMap e.hom n x := rfl

/-- If a chain map conjugates to another along an isomorphism, so do the induced maps. -/
lemma hcMap_conj {C D : ChainComplex (ModuleCat.{u} R) ℕ} (e : C ≅ D) (f : C ⟶ C) (g : D ⟶ D)
    (h : e.hom ≫ g = f ≫ e.hom) (n : ℕ) (x : Hc C n) :
    hcMap g n (hcIso e n x) = hcIso e n (hcMap f n x) := by
  rw [hcIso_apply, hcIso_apply, ← LinearMap.comp_apply, ← hcMap_comp, h, hcMap_comp,
    LinearMap.comp_apply]

lemma Hmap_eq_hcMap {C D : ChainComplex (ModuleCat.{u} R) ℕ} (f : C ⟶ D) (n : ℕ) :
    Hmap f n = hcMap f n := by
  refine LinearMap.ext fun h => ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  rfl

/-- Naturality of the comparison in the coefficients. -/
lemma comparison_coef (C : ChainComplex (ModuleCat.{u} R) ℕ) {M M' : ModuleCat.{u} R}
    (h : M ⟶ M') (n : ℕ) (y : H C n ⊗[R] M) :
    comparison C M' n (h.hom.lTensor _ y) =
      hcMap (tensorRightCoef C h) n (comparison C M n y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]
  | tmul z m =>
    induction z using Submodule.Quotient.induction_on with
    | H z => rfl

end Generic

/-! ### Untwisting as a chain isomorphism -/

section UntwistHom

variable (R : Type u) [CommRing R] (b : ℕ) {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p]
  (M : ModuleCat.{u} R) (θ : ∀ y : Y _⦋0⦌, NH R b (fibre p y : SSet.{u}) ⟶ M) [∀ y, IsIso (θ y)]

/-- The untwisting chain map. -/
def untwistHom (hθ : EdgeCompat R b p M θ) : twistedChains R b p ⟶ Y.normalizedChainComplex M where
  f a := ModuleCat.ofHom (untwistX R b p M θ a)
  comm' i j hij := by
    obtain rfl : i = j + 1 := hij.symm
    ext1
    refine LinearMap.ext fun c => ?_
    change ((Y.normalizedChainComplex M).d (j + 1) j).hom (untwistX R b p M θ (j + 1) c) =
      untwistX R b p M θ j (((twistedChains R b p).d (j + 1) j).hom c)
    rw [twistedChains_d]
    exact (untwistX_d hθ j c).symm

instance isIso_untwistHom (hθ : EdgeCompat R b p M θ) : IsIso (untwistHom R b p M θ hθ) := by
  have : ∀ a, IsIso ((untwistHom R b p M θ hθ).f a) := fun a =>
    (LinearEquiv.ofBijective _ (untwistX_bijective R b p M θ a)).toModuleIso.isIso_hom
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The untwisting isomorphism of complexes. -/
abbrev untwistIso (hθ : EdgeCompat R b p M θ) : twistedChains R b p ≅ Y.normalizedChainComplex M :=
  asIso (untwistHom R b p M θ hθ)

end UntwistHom

/-! ### The weight decompositions of the factors -/

section Decomp

variable {R : Type u} [Field R] [CharZero R]

/-- `H_m(U G) ≅ H_m(N(U G))` (normalized), natural. -/
abbrev normEquiv (G : SimplicialObject (ModuleCat.{u} R)) (m : ℕ) :
    ((UM G).chainComplex (ModuleCat.of R R)).homology m ≃ₗ[R]
      ((UM G).normalizedChainComplex (ModuleCat.of R R)).homology m :=
  (asIso (HomologicalComplex.homologyMap
    ((UM G).toNormalizedChainComplex (ModuleCat.of R R)) m)).toLinearEquiv

omit [CharZero R] in
lemma normEquiv_naturality (G : SimplicialObject (ModuleCat.{u} R)) (m : ℕ) (f : UM G ⟶ UM G)
    (x : ((UM G).chainComplex (ModuleCat.of R R)).homology m) :
    (HomologicalComplex.homologyMap (normalizedChainComplexMap f (ModuleCat.of R R)) m).hom
        (normEquiv G m x) =
      normEquiv G m ((HomologicalComplex.homologyMap (chainComplexMap f (ModuleCat.of R R)) m).hom x) := by
  change ((HomologicalComplex.homologyMap ((UM G).toNormalizedChainComplex (ModuleCat.of R R)) m ≫
    HomologicalComplex.homologyMap (normalizedChainComplexMap f (ModuleCat.of R R)) m).hom) x =
      ((HomologicalComplex.homologyMap (chainComplexMap f (ModuleCat.of R R)) m ≫
        HomologicalComplex.homologyMap ((UM G).toNormalizedChainComplex (ModuleCat.of R R)) m).hom) x
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    toNormalizedChainComplex_normalizedChainComplexMap]

/-- The Eulerian weight decomposition of `ψ²` on `H_m(U G)`, `G` connected, `m > 0`. -/
def psiDecomp (G : SimplicialObject (ModuleCat.{u} R))
    (hG : Subsingleton ((moore G).homology 0)) (m : ℕ) (hm : 0 < m) :
    WeightDecomp (R := R) (psiEnd G m 2) where
  n := m + 1
  E := weightQ G m (m + 1)
  sum_eq := sum_weightQ G (c := 0) (m := m) (n₀ := m + 1) (fun k hk => by rwa [Nat.le_zero.mp hk]) (by omega)
  mul_eq w v hw hv := weightQ_mul_weightQ G (c := 0) (m := m) (n₀ := m + 1) (fun k hk => by rwa [Nat.le_zero.mp hk])
    (by omega) w v hw hv
  zero_eq := weightQ_zero G (c := 0) (m := m) (n₀ := m + 1) (fun k hk => by rwa [Nat.le_zero.mp hk]) (by omega) hm
  T_eq := by
    rw [psiEnd_eq_sum_weightQ G (c := 0) (m := m) (n₀ := m + 1) (fun k hk => by rwa [Nat.le_zero.mp hk]) (by omega) 2]
    push_cast
    rfl

/-- The weight decomposition of `ψ²` on normalized homology `H_m(N(U G))`. -/
def nHDecomp (G : SimplicialObject (ModuleCat.{u} R)) (hG : Subsingleton ((moore G).homology 0))
    (m : ℕ) (hm : 0 < m) :
    WeightDecomp (R := R) (HomologicalComplex.homologyMap
      (normalizedChainComplexMap (psi G 2) (ModuleCat.of R R)) m).hom :=
  (psiDecomp G hG m hm).transport (normEquiv G m) (by
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := (normEquiv G m).surjective x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact normEquiv_naturality G m (psi G 2) y)

/-- The weight decomposition of `ψ²` on concrete normalized homology `Hc(N(U G))`. -/
def hcDecomp (G : SimplicialObject (ModuleCat.{u} R)) (hG : Subsingleton ((moore G).homology 0))
    (m : ℕ) (hm : 0 < m) :
    WeightDecomp (R := R) (hcMap (normalizedChainComplexMap (psi G 2) (ModuleCat.of R R)) m) :=
  (nHDecomp G hG m hm).transport (hcEquivHomology _ m).symm (by
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := (hcEquivHomology _ m).symm.surjective x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_symm,
      LinearEquiv.apply_symm_apply]
    apply (hcEquivHomology _ m).injective
    rw [LinearEquiv.apply_symm_apply, hcEquivHomology_naturality, LinearEquiv.apply_symm_apply])

end Decomp

/-! ### The second page -/

section Main

variable {R : Type u} [Field R] [CharZero R] {A B : SimplicialObject (ModuleCat.{u} R)}
  (φ : A ⟶ B) [Fibration (Umap φ)] (hφ : ∀ n, Function.Surjective (φ.app n).hom)
  (hK : Subsingleton ((moore (kerObj φ)).homology 0))
  (hB : Subsingleton ((moore B).homology 0))

omit [CharZero R] [Fibration (Umap φ)] in
/-- The square of multiplication by `2`. -/
lemma sq_two : mulS A 2 ≫ φ = φ ≫ mulS B 2 := mulS_naturality φ 2

omit [CharZero R] [Fibration (Umap φ)] in
lemma kerMap_two : kerMap φ φ (mulS A 2) (mulS B 2) (sq_two φ) = mulS (kerObj φ) 2 := by
  ext n x : 3
  apply Subtype.ext
  rfl

/-- `ψ`, the filtered chain endomorphism of multiplication by `2`. -/
abbrev psiF : FilteredHom (baseFiltration (Umap φ) R) (baseFiltration (Umap φ) R) :=
  baseFilteredHom R (Umap φ) (Umap φ) (Umap (mulS A 2)) (Umap (mulS B 2))
    (Umap_w φ φ (mulS A 2) (mulS B 2) (sq_two φ))

/-- The coefficient endomorphism `H_b(U κ)` of `H_b(U K)`. -/
abbrev hK2 (b : ℕ) : NH R b (UM (kerObj φ)) ⟶ NH R b (UM (kerObj φ)) :=
  nH R b (Umap (kerMap φ φ (mulS A 2) (mulS B 2) (sq_two φ)))

/-- The base endomorphism of `Hc(N(U B))`. -/
abbrev TB2 (a : ℕ) : Hc (NR R (UM B)) a →ₗ[R] Hc (NR R (UM B)) a :=
  hcMap (normalizedChainComplexMap (Umap (mulS B 2)) (ModuleCat.of R R)) a

/-- The chain map `(1 ⊗ h) ≫ (N(ψ_B) ⊗ 1)` on `N(U B; R) ⊗ H_b(U K)`. -/
abbrev TBc (b : ℕ) :
    tensorRight (NR R (UM B)) (NH R b (UM (kerObj φ))) ⟶
      tensorRight (NR R (UM B)) (NH R b (UM (kerObj φ))) :=
  tensorRightCoef (NR R (UM B)) (hK2 φ b) ≫
    tensorRightMap (normalizedChainComplexMap (Umap (mulS B 2)) (ModuleCat.of R R)) _

omit [CharZero R] [Fibration (Umap φ)] in
lemma comparison_TBc (a b : ℕ) (y : Hc (NR R (UM B)) a ⊗[R] NH R b (UM (kerObj φ))) :
    comparison (NR R (UM B)) (NH R b (UM (kerObj φ))) a
        (TensorProduct.map (TB2 (B := B) a) (hK2 φ b).hom y) =
      hcMap (TBc φ b) a (comparison (NR R (UM B)) (NH R b (UM (kerObj φ))) a y) := by
  have e1 : TensorProduct.map (TB2 (B := B) a) (hK2 φ b).hom y =
      (TB2 (B := B) a).rTensor _ ((hK2 φ b).hom.lTensor _ y) := by
    rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor]
  have e2 := LinearMap.congr_fun (comparison_natural (NR R (UM B)) (NH R b (UM (kerObj φ)))
    (normalizedChainComplexMap (Umap (mulS B 2)) (ModuleCat.of R R)) a) ((hK2 φ b).hom.lTensor _ y)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Hmap_eq_hcMap, Hmap_eq_hcMap] at e2
  rw [e1, e2, comparison_coef, hcMap_comp, LinearMap.comp_apply]

/-- The chain map `nCoef h ≫ N(ψ_B)` on `N(U B; H_b(U K))`. -/
abbrev NBc (b : ℕ) :
    (UM B).normalizedChainComplex (NH R b (UM (kerObj φ))) ⟶
      (UM B).normalizedChainComplex (NH R b (UM (kerObj φ))) :=
  nCoef (UM B) (hK2 φ b) ≫ normalizedChainComplexMap (Umap (mulS B 2)) _

omit [CharZero R] [Fibration (Umap φ)] in
lemma tensor_conj (b : ℕ) :
    (tensorIso (UM B) (NH R b (UM (kerObj φ)))).symm.hom ≫ TBc φ b =
      NBc φ b ≫ (tensorIso (UM B) (NH R b (UM (kerObj φ)))).symm.hom := by
  change (tensorIso (UM B) _).inv ≫ TBc φ b = NBc φ b ≫ (tensorIso (UM B) _).inv
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  simp only [TBc, NBc, Category.assoc]
  rw [tensorIso_naturality, ← Category.assoc, tensorIso_coef, Category.assoc]

/-- The twisted chain map of `ψ`. -/
abbrev tCM (b : ℕ) : twistedChains R b (Umap φ) ⟶ twistedChains R b (Umap φ) :=
  twistedChainsMap R b (Umap φ) (Umap φ) (Umap (mulS A 2)) (Umap (mulS B 2))
    (Umap_w φ φ (mulS A 2) (mulS B 2) (sq_two φ))

include hφ hK hB in
/-- **The second page off the axes is annihilated by a polynomial not vanishing at `2`**
(a form stable under subquotients). -/
theorem noTwo_E_one (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    NoTwo ((psiF φ).Emap 1 a (a + b)) := by
  have hθ : EdgeCompat R b (Umap φ) (NH R b (UM (kerObj φ))) (θD φ hφ b) :=
    edgeCompat_of_faceCoef R b (Umap φ) _ _ (faceCoef_comp_θ (R := R) φ hφ hK b)
  have hU : (untwistIso R b (Umap φ) _ (θD φ hφ b) hθ).hom ≫ NBc φ b =
      tCM φ b ≫ (untwistIso R b (Umap φ) _ (θD φ hφ b) hθ).hom := by
    ext a' : 1
    ext1
    refine LinearMap.ext fun c => ?_
    exact (untwistX_naturality φ φ (mulS A 2) (mulS B 2) (sq_two φ) hφ hφ hK b a' c).symm
  have hC : ∀ n, Module.Projective R ((NR R (UM B)).X n) := fun n => inferInstance
  have hH : ∀ n, Module.Projective R (H (NR R (UM B)) n) := fun n => inferInstance
  -- the tensor stage
  have hKt : Umap (kerMap φ φ (mulS A 2) (mulS B 2) (sq_two φ)) = psi (kerObj φ) 2 := by
    rw [kerMap_two]
  have D' : WeightDecomp (R := R) (hK2 φ b).hom := by
    rw [hK2, hKt]
    exact nHDecomp (kerObj φ) hK b hb
  have n4 := noTwo_tensor (hcDecomp B hB a ha) D'
  have n3 : NoTwo (hcMap (TBc φ b) a) := by
    refine NoTwo.of_linearEquiv (comparisonEquiv (NH R b (UM (kerObj φ))) hC hH a).symm (fun z => ?_) n4
    obtain ⟨y, rfl⟩ := (comparisonEquiv (NH R b (UM (kerObj φ))) hC hH a).surjective z
    rw [LinearEquiv.symm_apply_apply]
    apply (comparisonEquiv (NH R b (UM (kerObj φ))) hC hH a).injective
    rw [LinearEquiv.apply_symm_apply, comparisonEquiv_apply, comparisonEquiv_apply,
      comparison_TBc]
  have n2 : NoTwo (hcMap (NBc φ b) a) :=
    NoTwo.of_linearEquiv (hcIso (tensorIso (UM B) (NH R b (UM (kerObj φ)))).symm a)
      (fun w => (hcMap_conj _ _ _ (tensor_conj φ b) a w).symm) n3
  have n1 : NoTwo (hcMap (tCM φ b) a) :=
    NoTwo.of_linearEquiv (hcIso (untwistIso R b (Umap φ) _ (θD φ hφ b) hθ) a)
      (fun t => (hcMap_conj _ _ _ hU a t).symm) n2
  exact NoTwo.of_linearEquiv (secondPageEquiv R (Umap φ) a b)
    (fun x => secondPageEquiv_naturality R (Umap φ) (Umap φ) (Umap (mulS A 2)) (Umap (mulS B 2))
      (Umap_w φ φ (mulS A 2) (mulS B 2) (sq_two φ)) a b x) n1

end Main

end StableAdams.ArithmeticFractureSquare.BKCompleteness.WeightSS
