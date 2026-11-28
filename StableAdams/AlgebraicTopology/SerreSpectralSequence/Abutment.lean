module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.EdgeMap.BottomRow
public import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.Coinvariants
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.RelativeSimplexProduct.ShuffleClosedForm
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Serre spectral sequence and Mathlib's singular homology

* **Abutment** (`abutmentEquiv`): the abutment `H_n(X; R) = Hc (N_*(Sing X; R)) n` is Mathlib's
  singular homology `((singularHomologyFunctor (ModuleCat R) n).obj R).obj X` (unnormalized
  singular chains), naturally in `X` (`abutmentEquiv_natural`); the Serre filtration is transported
  to Mathlib's singular homology (`serreFHM`), and the bottom-row edge is the map of Mathlib
  singular homology induced by `p` (`serre_bottom_row_mathlib`).
* **Left edge through the coinvariants** (`serre_left_edge_coinv`): the composite
  `H_n(p⁻¹ b₀) ⟶ E²_{0,n} ≅ H_n(p⁻¹ b₀)_{π₁(B, b₀)}` is the quotient map; hence the fibre
  inclusion `H_n(p⁻¹ b₀) ⟶ H_n(X)` factors as `H_n(p⁻¹ b₀) ↠ Coinv ⟶ H_n(X)`
  (`serre_left_edge_factor_coinv`).
-/

open CategoryTheory Limits Simplicial HomotopicalAlgebra AlgebraicTopology

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SerreSS

open SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialFiltration
  StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.FilteredSpectral StableAdams.ArithmeticFractureSquare.SerreSingularTransport
  StableAdams.ArithmeticFractureSquare.FieldDuality

variable (R : Type u) [CommRing R]

/-! ### The abutment is Mathlib's singular homology -/

section Abutment

/-- Mathlib's simplicial homology of `Sing X` with coefficients `R` (unnormalized chains), which is
Mathlib's singular homology of `X` (`mathlibH_eq`). -/
abbrev mathlibH (X : TopCat.{u}) (n : ℕ) : ModuleCat.{u} R :=
  (TopCat.toSSet.obj X).homology (ModuleCat.of R R) n

lemma mathlibH_eq (X : TopCat.{u}) (n : ℕ) :
    mathlibH R X n = ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj X :=
  rfl

lemma singularHomology_map_eq {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map f =
      SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of R R) n :=
  rfl

/-- Normalized homology is unnormalized homology (normalization quasi-isomorphism). -/
def abutmentIso (X : TopCat.{u}) (n : ℕ) : (singChains R X).homology n ≅ mathlibH R X n :=
  (asIso (HomologicalComplex.homologyMap
    ((TopCat.toSSet.obj X).toNormalizedChainComplex (ModuleCat.of R R)) n)).symm

/-- **The abutment is Mathlib's singular homology**: `Hc (N_*(Sing X; R)) n ≃ H_n(X; R)`, by
`Hc = homology` and the normalization quasi-isomorphism `C_*(Sing X) ⟶ N_*(Sing X)`. -/
def abutmentEquiv (X : TopCat.{u}) (n : ℕ) : singH R X n ≃ₗ[R] mathlibH R X n :=
  (hcEquivHomology (singChains R X) n).trans (abutmentIso R X n).toLinearEquiv

lemma homologyMap_normalized_comp_abutmentIso {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) :
    HomologicalComplex.homologyMap
        (SSet.normalizedChainComplexMap (TopCat.toSSet.map f) (ModuleCat.of R R)) n ≫
      (abutmentIso R Y n).hom =
      (abutmentIso R X n).hom ≫ SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of R R) n := by
  change _ ≫ inv _ = inv _ ≫ _
  rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq,
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    SSet.toNormalizedChainComplex_normalizedChainComplexMap]

/-- **Naturality of the abutment identification**: it carries the map induced by `N(Sing f)` to
the map of Mathlib singular homology induced by `f`. -/
theorem abutmentEquiv_natural {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) (h : singH R X n) :
    abutmentEquiv R Y n
        (hcMap (SSet.normalizedChainComplexMap (TopCat.toSSet.map f) (ModuleCat.of R R)) n h) =
      (SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of R R) n).hom
        (abutmentEquiv R X n h) := by
  simp only [abutmentEquiv, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply]
  rw [hcEquivHomology_naturality, ← ModuleCat.comp_apply,
    homologyMap_normalized_comp_abutmentIso, ModuleCat.comp_apply]

end Abutment

/-! ### The first page at a vertex -/

section VertexClass

open MonoidalCategory CartesianMonoidalCategory SSet

/-- A morphism `⦋m⦌ ⟶ ⦋k⦌` which is the identity on values transports unnormalized chains along
`XIsoOfEq`. -/
lemma XIsoOfEq_uchain (Z : SSet.{u}) {k m : ℕ} (h : k = m) (x : Z _⦋k⦌) (θ : ⦋m⦌ ⟶ ⦋k⦌)
    (hθ : ∀ i, (θ.toOrderHom i : ℕ) = i) :
    ((Z.chainComplex (ModuleCat.of R R)).XIsoOfEq h).hom.hom (uchain R x) =
      uchain R (Z.map θ.op x) := by
  subst h
  have : θ = 𝟙 _ := by
    ext i : 3
    exact Fin.ext (hθ i)
  subst this
  simp

lemma shufDegR_empty_val (k : ℕ) (i : Fin (0 + k + 1)) :
    ((shufDegR k (∅ : Finset (Fin (0 + k)))).toOrderHom i : ℕ) = i := by
  change min (cntBelow (∅ : Finset (Fin (0 + k)))ᶜ i) k = i
  have h1 := cntBelow_add_compl (∅ : Finset (Fin (0 + k))) (k := i) (by omega)
  have h2 := cntBelow_le_card (∅ : Finset (Fin (0 + k))) i
  rw [Finset.card_empty] at h2
  omega

lemma stdSimplex_zero_obj_eq {n : SimplexCategoryᵒᵖ} (t t' : (Δ[0] : SSet.{u}).obj n) : t = t' := by
  apply stdSimplex.objEquiv.injective
  ext i : 3
  exact Subsingleton.elim (α := Fin 1) _ _

/-- The unique `m`-simplex of `Δ[0]`. -/
abbrev pt0 (m : ℕ) : (Δ[0] : SSet.{u}) _⦋m⦌ :=
  stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)

/-- **The shuffle with `ι_0`**: `ι_0 × s = (pt, s)` (after reindexing `0 + k = k`). -/
lemma shufΔ_zero_uchain (F : SSet.{u}) (k : ℕ) (s : F _⦋k⦌) :
    shufΔ R 0 F k (uchain R s) = uchain R (Z := (Δ[0] : SSet.{u}) ⊗ F)
      (pt0 (0 + k), F.map (shufDegR k (∅ : Finset (Fin (0 + k)))).op s) := by
  rw [shufΔ_uchain_eq_sum, Finset.sum_eq_single_of_mem ∅ (by simp)
    (fun S hS hne => absurd (Finset.card_eq_zero.1 (Finset.mem_filter.1 hS).2) hne)]
  simp only [shufInv, Finset.notMem_empty, ite_false, Finset.sum_const_zero, pow_zero, one_smul]
  congr 2
  exact stdSimplex_zero_obj_eq _ _

variable {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p] (σ : Y _⦋0⦌)

/-- Over a vertex, the cell chain map `Δ[0] × F_σ ⟶ X` forgets the `Δ[0]` coordinate. -/
lemma cellChainMap_vertex_app {n : SimplexCategoryᵒᵖ} (t : (Δ[0] : SSet.{u}).obj n)
    (z : (fib (cellπ p σ) : SSet.{u}).obj n) :
    (cellChainMap p σ).app n (t, z) = ((fib (cellπ p σ)).ι ≫ cellX p σ).app n z := by
  have ht : t = (SSet.const (v0 0) : (fib (cellπ p σ) : SSet.{u}) ⟶ Δ[0]).app n z :=
    stdSimplex_zero_obj_eq _ _
  subst ht
  rw [← vertexIncl_zero_incl_assoc]
  rfl

/-- Unnormalized chains: `(cellChainMap)_*(ι_0 × c) = (F_σ ⟶ X)_* c`, reindexed. -/
lemma cellChainMap_shufΔ_zero (k : ℕ)
    (c : ((fib (cellπ p σ) : SSet.{u}).chainComplex (ModuleCat.of R R)).X k) :
    ((chainComplexMap (cellChainMap p σ) (ModuleCat.of R R)).f (0 + k)).hom
        (shufΔ R 0 _ k c) =
      ((X.chainComplex (ModuleCat.of R R)).XIsoOfEq (Nat.zero_add k).symm).hom.hom
        (((chainComplexMap ((fib (cellπ p σ)).ι ≫ cellX p σ) (ModuleCat.of R R)).f k).hom c) := by
  have key : ((chainComplexMap (cellChainMap p σ) (ModuleCat.of R R)).f (0 + k)).hom ∘ₗ
      shufΔ R 0 _ k =
      ((X.chainComplex (ModuleCat.of R R)).XIsoOfEq (Nat.zero_add k).symm).hom.hom ∘ₗ
        ((chainComplexMap ((fib (cellπ p σ)).ι ≫ cellX p σ) (ModuleCat.of R R)).f k).hom := by
    refine (uchainBasis R _ k).ext fun s => ?_
    simp only [LinearMap.comp_apply, uchainBasis_apply]
    rw [shufΔ_zero_uchain]
    erw [uchain_map]
    rw [uchain_map,
      XIsoOfEq_uchain R X _ _ (shufDegR k (∅ : Finset (Fin (0 + k)))) (shufDegR_empty_val k),
      cellChainMap_vertex_app, NatTrans.naturality_apply]
  exact LinearMap.congr_fun key c

/-- Normalized chains: `(cellChainMap)_*(ι_0 × c) = (F_σ ⟶ X)_* c`, reindexed. -/
lemma cellChainMap_shufN_zero (k : ℕ)
    (c : ((fib (cellπ p σ) : SSet.{u}).chainComplex (ModuleCat.of R R)).X k) :
    ((normalizedChainComplexMap (cellChainMap p σ) (ModuleCat.of R R)).f (0 + k)).hom
        (((((Δ[0] : SSet.{u}) ⊗ (fib (cellπ p σ) : SSet.{u})).toNormalizedChainComplex
          (ModuleCat.of R R)).f (0 + k)).hom (shufΔ R 0 _ k c)) =
      ((X.normalizedChainComplex (ModuleCat.of R R)).XIsoOfEq (Nat.zero_add k).symm).hom.hom
        (((normalizedChainComplexMap ((fib (cellπ p σ)).ι ≫ cellX p σ) (ModuleCat.of R R)).f
          k).hom ((((fib (cellπ p σ) : SSet.{u}).toNormalizedChainComplex (ModuleCat.of R R)).f
            k).hom c)) := by
  have e1 := congrArg (fun φ => (φ.f (0 + k)).hom (shufΔ R 0 _ k c))
    (SSet.toNormalizedChainComplex_normalizedChainComplexMap (cellChainMap p σ) (ModuleCat.of R R))
  have e2 := congrArg (fun φ => (φ.f k).hom c)
    (SSet.toNormalizedChainComplex_normalizedChainComplexMap ((fib (cellπ p σ)).ι ≫ cellX p σ)
      (ModuleCat.of R R))
  have e3 := congrArg (fun φ => φ.hom (((chainComplexMap ((fib (cellπ p σ)).ι ≫ cellX p σ)
      (ModuleCat.of R R)).f k).hom c))
    (HomologicalComplex.XIsoOfEq_hom_naturality (X.toNormalizedChainComplex (ModuleCat.of R R))
      (Nat.zero_add k).symm)
  simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply] at e1 e2 e3
  rw [e1, e2, cellChainMap_shufΔ_zero, e3]

/-- The representative `(cellChainMap)_*(ι_0 × z)` of the class `σ ⊗ [z]` at a vertex. -/
noncomputable abbrev vertexChain (b : ℕ)
    (x : ModuleCat.of R R ⟶ ((fibre p (vertex0 σ) : SSet.{u}).chainComplex (ModuleCat.of R R)).X b) :
    (X.normalizedChainComplex (ModuleCat.of R R)).X (0 + b) :=
  ((normalizedChainComplexMap (cellChainMap p σ) (ModuleCat.of R R)).f (0 + b)).hom
    (((((Δ[0] : SSet.{u}) ⊗ (fib (cellπ p σ) : SSet.{u})).toNormalizedChainComplex
      (ModuleCat.of R R)).f (0 + b)).hom (shufΔ R 0 _ b ((fibCycle p R σ b x).hom 1)))

lemma vertexMor_apply (b : ℕ)
    (x : ModuleCat.of R R ⟶ ((fibre p (vertex0 σ) : SSet.{u}).chainComplex (ModuleCat.of R R)).X b) :
    (((fibCycle p R σ b x ≫ ((fib (cellπ p σ) : SSet.{u}).toNormalizedChainComplex
      (ModuleCat.of R R)).f b ≫ relShuffleN R 0 _ b) ≫ (cellComparison R p σ).f (0 + b)) ≫
        (cellQToGr p R σ).f (0 + b)).hom 1 = Submodule.Quotient.mk
      ⟨vertexChain R p σ b x, mem_filtration_of_hasAncestorLE p R (cellChainMap p σ)
        ((0 : ℕ) : ℤ) (fun _ _ => hasAncestorLE_cell p σ _) _ _⟩ := by
  rw [← π_cellComparison_cellQToGr_f]
  change ((cellQToGr p R σ).f (0 + b)).hom (((cellComparison R p σ).f (0 + b)).hom
    ((relShuffleN R 0 _ b).hom (((fib (cellπ p σ) : SSet.{u}).toNormalizedChainComplex
      (ModuleCat.of R R)).f b |>.hom ((fibCycle p R σ b x).hom 1)))) = _
  rw [← ModuleCat.comp_apply (((fib (cellπ p σ) : SSet.{u}).toNormalizedChainComplex
      (ModuleCat.of R R)).f b), toNormalized_relShuffleN]
  rfl

lemma vertexChain_mem_Cyc (b : ℕ)
    (x : ModuleCat.of R R ⟶ ((fibre p (vertex0 σ) : SSet.{u}).chainComplex (ModuleCat.of R R)).X b)
    (hx : x ≫ ((fibre p (vertex0 σ) : SSet.{u}).chainComplex (ModuleCat.of R R)).d b (b - 1) = 0) :
    vertexChain R p σ b x ∈ Cyc (baseFiltration p R) ((0 : ℕ) : ℤ) (((0 : ℕ) : ℤ) - 1) (0 + b) :=
  mem_Cyc_of_cycle _ _ (comp_cycle R _ _ (comp_cycle R _ _ (relShuffle_fibCycle_cycle p R σ b x hx)))
    _ _ (vertexMor_apply R p σ b x)

open Classical in
/-- **`gradedHomologyEquiv` at a vertex, on classes**: the summand `[z]` at a vertex `σ` is the
class of `(cellChainMap)_*(ι_0 × z)` in `H_b(F_0/F_{-1})`. -/
lemma gradedHomologyEquiv_symm_lof_vertex (hσ : σ ∈ Y.nonDegenerate 0) (b : ℕ)
    (x : ModuleCat.of R R ⟶ ((fibre p (vertex0 σ) : SSet.{u}).chainComplex (ModuleCat.of R R)).X b)
    (hx : x ≫ ((fibre p (vertex0 σ) : SSet.{u}).chainComplex (ModuleCat.of R R)).d b (b - 1) = 0) :
    (gradedHomologyEquivRel R p 0 b).symm
      (DirectSum.lof R (Y.nonDegenerate 0) (fun σ => Coef R b p σ.1) ⟨σ, hσ⟩
        ((homClass _ b (x ≫ ((fibre p (vertex0 σ) : SSet.{u}).toNormalizedChainComplex
          (ModuleCat.of R R)).f b) (comp_cycle R _ x hx)).hom 1)) =
      hcl (baseFiltration p R) (vertexChain R p σ b x) (vertexChain_mem_Cyc R p σ b x hx) :=
  (gradedHomologyEquiv_symm_lof_homClass p R b ⟨σ, hσ⟩ x hx).trans
    (homologyEquiv_symm_homClass _ _ _ _ _ (vertexMor_apply R p σ b x) _)

omit [CommRing R] in
lemma homClass_one_eq {R : Type u} [CommRing R] (K : ChainComplex (ModuleCat.{u} R) ℕ) (b : ℕ)
    (y : ModuleCat.of R R ⟶ K.X b) (hy : y ≫ K.d b (b - 1) = 0) (hc : dO K b (y.hom 1) = 0) :
    (homClass K b y hy).hom 1 = hcEquivHomology K b (hcls (y.hom 1) hc) := by
  change (K.homologyπ b).hom ((K.liftCycles y (b - 1) (down_nat_next b) hy).hom 1) =
    (K.homologyπ b).hom ((kerToCycles K b).hom ⟨y.hom 1, hc⟩)
  congr 1
  apply iCycles_injective'
  rw [iCycles_kerToCycles, ← ModuleCat.comp_apply, HomologicalComplex.liftCycles_i]

omit [CommRing R] in
lemma hcls_congr {R : Type u} [CommRing R] {K : ChainComplex (ModuleCat.{u} R) ℕ} {b : ℕ}
    {x y : K.X b} (h : x = y) (hx : dO K b x = 0) (hy : dO K b y = 0) : hcls x hx = hcls y hy := by
  subst h; rfl

open Classical in
/-- **`gradedHomologyEquiv` at a vertex, on normalized cycles**: for a normalized cycle `c` of the
vertex fibre `p⁻¹(σ(0))`, the summand `[c]` at `σ` is the class of the fibre inclusion of `c` in
`H_b(F_0/F_{-1})` (reindexed `b = 0 + b`). -/
lemma gradedHomologyEquiv_symm_lof_vertex_cycle (hσ : σ ∈ Y.nonDegenerate 0) (b : ℕ)
    (c : ((fibre p (vertex0 σ) : SSet.{u}).normalizedChainComplex (ModuleCat.of R R)).X b)
    (hc : dO _ b c = 0)
    (hmem : ((X.normalizedChainComplex (ModuleCat.of R R)).XIsoOfEq (Nat.zero_add b).symm).hom.hom
      (((normalizedChainComplexMap (fibre p (vertex0 σ)).ι (ModuleCat.of R R)).f b).hom c) ∈
        Cyc (baseFiltration p R) ((0 : ℕ) : ℤ) (((0 : ℕ) : ℤ) - 1) (0 + b)) :
    (gradedHomologyEquivRel R p 0 b).symm
      (DirectSum.lof R (Y.nonDegenerate 0) (fun σ => Coef R b p σ.1) ⟨σ, hσ⟩
        (hcEquivHomology _ b (hcls c hc))) =
      hcl (baseFiltration p R) _ hmem := by
  let Z : SSet.{u} := (fibre p (vertex0 σ) : SSet.{u})
  let x0 := ((Z.fromNormalizedChainComplex (ModuleCat.of R R)).f b).hom c
  let x : ModuleCat.of R R ⟶ (Z.chainComplex (ModuleCat.of R R)).X b :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x0)
  have hx1 : x.hom 1 = x0 := by
    change LinearMap.toSpanSingleton R _ x0 1 = x0
    rw [LinearMap.toSpanSingleton_apply, one_smul]
  have h0 : ((Z.toNormalizedChainComplex (ModuleCat.of R R)).f b).hom x0 = c := by
    change (((Z.fromNormalizedChainComplex (ModuleCat.of R R)).f b ≫
      (Z.toNormalizedChainComplex (ModuleCat.of R R)).f b)).hom c = c
    rw [fromNormalizedChainComplex_f_toNormalizedChainComplex_f]
    rfl
  have hx : x ≫ (Z.chainComplex (ModuleCat.of R R)).d b (b - 1) = 0 := by
    ext1
    refine LinearMap.ext_ring ?_
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, hx1]
    change (((Z.fromNormalizedChainComplex (ModuleCat.of R R)).f b ≫
      (Z.chainComplex (ModuleCat.of R R)).d b (b - 1))).hom c = 0
    rw [HomologicalComplex.Hom.comm, ModuleCat.comp_apply]
    change ((Z.fromNormalizedChainComplex (ModuleCat.of R R)).f (b - 1)).hom (dO _ b c) = 0
    rw [hc, map_zero]
  have h1 : (x ≫ (Z.toNormalizedChainComplex (ModuleCat.of R R)).f b).hom 1 = c := by
    rw [ModuleCat.comp_apply, hx1, h0]
  have h2 : (homClass _ b (x ≫ (Z.toNormalizedChainComplex (ModuleCat.of R R)).f b)
      (comp_cycle R _ x hx)).hom 1 = hcEquivHomology _ b (hcls c hc) := by
    rw [homClass_one_eq _ b _ _ (by rw [h1]; exact hc)]
    exact congrArg _ (hcls_congr h1 _ _)
  rw [← h2, gradedHomologyEquiv_symm_lof_vertex R p σ hσ b x hx]
  refine hcl_congr' _ ?_ _ _
  rw [vertexChain, cellChainMap_shufN_zero]
  congr 1
  have hg : (cellFibreIso p σ).inv ≫ (fib (cellπ p σ)).ι ≫ cellX p σ = (fibre p (vertex0 σ)).ι := by
    rw [← cellFibreIso_hom_ι, Iso.inv_hom_id_assoc]
  have hf : (fibCycle p R σ b x).hom 1 =
      ((chainComplexMap (cellFibreIso p σ).inv (ModuleCat.of R R)).f b).hom x0 := by
    rw [ModuleCat.comp_apply, hx1]
  have e1 := congrArg (fun φ => (φ.f b).hom x0)
    (SSet.toNormalizedChainComplex_normalizedChainComplexMap (cellFibreIso p σ).inv
      (ModuleCat.of R R))
  have e2 := congrArg (fun φ => (φ.f b).hom c)
    (normalizedChainComplexMap_comp' (R := R) (cellFibreIso p σ).inv
      ((fib (cellπ p σ)).ι ≫ cellX p σ))
  simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply] at e1 e2
  rw [hf, ← e1, h0, ← e2, hg]

end VertexClass

/-! ### The left edge is the projection to the coinvariants -/

section LeftEdgeCoinv

open TauCeti TauCeti.LocalCoefficientSystem

variable (n : ℕ) {X B : TopCat.{u}} (p : X ⟶ B) [Fibration (TopCat.toSSet.map p)]

omit [Fibration (TopCat.toSSet.map p)] in
lemma nH_fibreIso_fibreCongr {y₁ y₂ : (TopCat.toSSet.obj B) _⦋0⦌} (h : y₁ = y₂) (b : B)
    (h₁ : TopCat.toSSetObj₀Equiv y₁ = b) (h₂ : TopCat.toSSetObj₀Equiv y₂ = b) :
    nH R n (fibreIso (p := p) y₁ b h₁).hom ≫ (fibreCongr R n (TopCat.toSSet.map p) h).hom =
      nH R n (fibreIso (p := p) y₂ b h₂).hom := by
  subst h
  simp

/-- `E²_{0,n} ⟶ H_n(p⁻¹ b₀)_{π₁}` on a representative `z ∈ Z²_{0,n}`: the coinvariant class of
the summand of `z` under the first-page identification. -/
lemma serreLeftEdgeCoinv_mkE [PathConnectedSpace B] (b₀ : B) (z : (singChains R X).X n)
    (hz : z ∈ Zr (serreFiltration R p) (1 + 1) 0 n) :
    serreLeftEdgeCoinv R n p b₀ (mkE _ z hz) =
      toCoinvX R n p b₀ (gradedHomologyEquivRel R (TopCat.toSSet.map p) 0 n
        (hcl (serreFiltration R p) (((singChains R X).XIsoOfEq (Nat.zero_add n).symm).hom.hom z)
          (mem_Zr_cast R _ (by simp) (Nat.zero_add n).symm
            (Zr_anti _ (by norm_num) _ _ hz)))) := by
  change coinvEquiv R n p b₀ (serreSecondPage R p 0 n (castE R (serreFiltration R p)
    (by simp) (Nat.zero_add n).symm (mkE _ z hz))) = _
  rw [castE_mkE R _ _ _ z hz (mem_Zr_cast R _ (by simp) (Nat.zero_add n).symm hz)]
  rfl

variable [PathConnectedSpace B] (b₀ : B)

lemma toSSetObj₀Equiv_vertex0_y₀ : TopCat.toSSetObj₀Equiv (vertex0 (y₀ b₀)) = b₀ := by
  rw [← vertex0_y₀]
  exact Equiv.apply_symm_apply _ _

omit [Fibration (TopCat.toSSet.map p)] in
/-- `ψ` is the fibre identification at the initial vertex of `y₀`. -/
lemma ψ_eq : ψ R n p b₀ =
    nH R n (fibreIso (p := p) (vertex0 (y₀ b₀)) b₀ (toSSetObj₀Equiv_vertex0_y₀ b₀)).hom :=
  nH_fibreIso_fibreCongr R n p (vertex0_y₀ b₀) b₀ _ _

/-- **The left-column edge through the coinvariants**: the composite
`H_n(p⁻¹ b₀; R) ⟶ H_n(F_0) ⟶ E²_{0,n} ≅ H_n(p⁻¹ b₀; R)_{π₁(B, b₀)}` is the quotient map
`H_n(p⁻¹ b₀) ↠ H_n(p⁻¹ b₀) / span{γ · k - k}`. -/
theorem serre_left_edge_coinv (h : singH R (fiberTop p b₀) n) :
    serreLeftEdgeCoinv R n p b₀ (HFtoE (serreFiltration R p) 1 0 n (fibreToHF0 R p b₀ n h)) =
      Submodule.Quotient.mk (hcEquivHomology _ n h) := by
  classical
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  let e := fibreIso (p := p) (vertex0 (y₀ b₀)) b₀ (toSSetObj₀Equiv_vertex0_y₀ b₀)
  let c' := ((SSet.normalizedChainComplexMap e.hom (ModuleCat.of R R)).f n).hom c
  have hc' : dO _ n c' = 0 := chainMap_map_cycle _ (LinearMap.mem_ker.mp hc)
  have hincl : ((fibreInclChains R p b₀).f n).hom c =
      ((SSet.normalizedChainComplexMap (fibre (TopCat.toSSet.map p) (vertex0 (y₀ b₀))).ι
        (ModuleCat.of R R)).f n).hom c' := by
    have e1 := congrArg (fun φ => (φ.f n).hom c)
      (normalizedChainComplexMap_comp' (R := R) e.hom
        (fibre (TopCat.toSSet.map p) (vertex0 (y₀ b₀))).ι)
    simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply] at e1
    rw [← e1, fibreIso_hom_ι]
  change serreLeftEdgeCoinv R n p b₀ (HFtoE (serreFiltration R p) 1 0 n
    (hclsF (serreFiltration R p) _ (fibre_mem_F0 R p b₀ n c) (chainMap_map_cycle _
      (LinearMap.mem_ker.mp hc)))) = _
  rw [HFtoE_hclsF, serreLeftEdgeCoinv_mkE]
  have hmem0 : ((fibreInclChains R p b₀).f n).hom c ∈ Zr (serreFiltration R p) (1 + 1) 0 n :=
    mem_Zr_of_cycle (fibre_mem_F0 R p b₀ n c) (chainMap_map_cycle _ (LinearMap.mem_ker.mp hc))
  have hmem' : ((singChains R X).XIsoOfEq (Nat.zero_add n).symm).hom.hom
      (((fibreInclChains R p b₀).f n).hom c) ∈
        Zr (serreFiltration R p) (0 + 1) ((0 : ℕ) : ℤ) (0 + n) :=
    mem_Zr_cast R _ (show (0 : ℤ) = ((0 : ℕ) : ℤ) by simp) (Nat.zero_add n).symm
      (Zr_anti (serreFiltration R p) (show 0 + 1 ≤ 1 + 1 by norm_num) 0 n hmem0)
  have hmem : ((singChains R X).XIsoOfEq (Nat.zero_add n).symm).hom.hom
      (((SSet.normalizedChainComplexMap (fibre (TopCat.toSSet.map p) (vertex0 (y₀ b₀))).ι
        (ModuleCat.of R R)).f n).hom c') ∈
        Cyc (serreFiltration R p) ((0 : ℕ) : ℤ) (((0 : ℕ) : ℤ) - 1) (0 + n) := by
    rw [← hincl]
    exact hmem'
  refine (congrArg (fun t => toCoinvX R n p b₀ (gradedHomologyEquivRel R (TopCat.toSSet.map p) 0 n
    t)) (hcl_congr' (serreFiltration R p) (congrArg _ hincl) _ hmem)).trans ?_
  rw [← gradedHomologyEquiv_symm_lof_vertex_cycle R (TopCat.toSSet.map p) (y₀ b₀)
      (mem_nonDegenerate_zero _) n c' hc' hmem, LinearEquiv.apply_symm_apply,
    ← gen_of_mem R n _ _ (mem_nonDegenerate_zero _), toCoinvX_gen]
  have hk : hcEquivHomology _ n (hcls c' hc') =
      (ψ R n p b₀) (hcEquivHomology _ n (Submodule.Quotient.mk ⟨c, hc⟩)) := by
    have h1 := hcEquivHomology_naturality (SSet.normalizedChainComplexMap e.hom (ModuleCat.of R R))
      n (Submodule.Quotient.mk ⟨c, hc⟩)
    rw [hcMap_mk] at h1
    rw [ψ_eq]
    exact h1
  rw [hk]
  obtain ⟨μ, hμ⟩ := ψ_serreTriv R n p b₀
  exact (congrArg (fun φ => (Submodule.Quotient.mk (φ.hom
    (hcEquivHomology _ n (Submodule.Quotient.mk ⟨c, hc⟩))) : Coinv R n p b₀)) hμ).trans
    (mk_loop R n p b₀ μ _)

/-- The edge map `H_n(p⁻¹ b₀)_{π₁} ≅ E²_{0,n} ↠ E^∞_{0,n} ≅ F_0 H_n(X) ⊆ H_n(X)`. -/
def coinvEdge : Coinv R n p b₀ →ₗ[R] singH R X n :=
  (serreFH R p 0 n).subtype ∘ₗ (leftEdgeEquiv (serreFiltration_firstQuadrant R p) n).toLinearMap ∘ₗ
    leftEdgeProj (serreFiltration_firstQuadrant R p) n ∘ₗ
      (serreLeftEdgeCoinv R n p b₀).symm.toLinearMap

omit [PathConnectedSpace B] in
/-- The projection `H_n(p⁻¹ b₀; R) ↠ H_n(p⁻¹ b₀; R)_{π₁(B, b₀)}` is surjective. -/
theorem coinv_proj_surjective :
    Function.Surjective ((coinvRel R n p b₀).mkQ ∘ₗ
      (hcEquivHomology (singChains R (fiberTop p b₀)) n).toLinearMap) :=
  (Submodule.mkQ_surjective _).comp (hcEquivHomology _ n).surjective

/-- **The left-column edge is induced by the fibre inclusion and passes through the monodromy
coinvariants**: `H_n(p⁻¹ b₀; R) ⟶ H_n(X; R)` is the composite
`H_n(p⁻¹ b₀) ↠ H_n(p⁻¹ b₀)_{π₁(B, b₀)} ⟶ H_n(X)` of the (surjective) projection and `coinvEdge`. -/
theorem serre_left_edge_factor_coinv :
    hcMap (fibreInclChains R p b₀) n =
      coinvEdge R n p b₀ ∘ₗ (coinvRel R n p b₀).mkQ ∘ₗ
        (hcEquivHomology (singChains R (fiberTop p b₀)) n).toLinearMap := by
  refine LinearMap.ext fun h => ?_
  simp only [coinvEdge, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.mkQ_apply]
  rw [← serre_left_edge_coinv, LinearEquiv.symm_apply_apply]
  exact (serre_left_edge R p b₀ n h).symm

end LeftEdgeCoinv

/-! ### Convergence to Mathlib's singular homology -/

section MathlibConvergence

variable {X B : TopCat.{u}} (p : X ⟶ B)

/-- The Serre filtration of Mathlib's singular homology `H_n(X; R)`. -/
def serreFHM (a : ℤ) (n : ℕ) : Submodule R (mathlibH R X n) :=
  (serreFH R p a n).map (abutmentEquiv R X n).toLinearMap

omit [CommRing R] in
lemma FilteredHom.Hmap_eq_hcMap {R : Type u} [CommRing R] {C D : ChainComplex (ModuleCat.{u} R) ℕ}
    {Fl : Filtration C} {Gl : Filtration D} (Φ : FilteredHom Fl Gl) (n : ℕ) :
    Φ.Hmap n = hcMap Φ.φ n := by
  refine LinearMap.ext fun h => ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  rfl

/-- `p_*` on the abutment is the map of Mathlib singular homology induced by `p`. -/
theorem abutmentEquiv_serreProj (n : ℕ) (h : singH R X n) :
    abutmentEquiv R B n ((serreProj R p).Hmap n h) =
      (SSet.homologyMap (TopCat.toSSet.map p) (ModuleCat.of R R) n).hom (abutmentEquiv R X n h) := by
  rw [FilteredHom.Hmap_eq_hcMap, serreProj_φ, abutmentEquiv_natural]

/-- **The bottom-row edge with Mathlib's singular homology**: for a connected fibre over a
connected base, `E²_{n,0} ≅ H_n(B; R)` and the map `p_* : H_n(X; R) ⟶ H_n(B; R)` of Mathlib
singular homology has image the permanent part of `E²_{n,0}` and kernel `F_{n-1} H_n(X; R)`. -/
theorem serre_bottom_row_mathlib [Fibration (TopCat.toSSet.map p)] [PathConnectedSpace B] (b₀ : B)
    [PathConnectedSpace (p.hom ⁻¹' {b₀})] (n : ℕ) :
    (∀ h : singH R X n, abutmentEquiv R B n ((serreProj R p).Hmap n h) =
      (SSet.homologyMap (TopCat.toSSet.map p) (ModuleCat.of R R) n).hom
        (abutmentEquiv R X n h)) ∧
    Function.Bijective ((abutmentEquiv R B n).toLinearMap ∘ₗ serreBottomRowMap R p n) ∧
    LinearMap.range (SSet.homologyMap (TopCat.toSSet.map p) (ModuleCat.of R R) n).hom =
      (permPart _ (serreFiltration_firstQuadrant R p) n).map
        ((abutmentEquiv R B n).toLinearMap ∘ₗ serreBottomRowMap R p n) ∧
    LinearMap.ker (SSet.homologyMap (TopCat.toSSet.map p) (ModuleCat.of R R) n).hom =
      serreFHM R p ((n : ℤ) - 1) n := by
  obtain ⟨-, hbij, hrange, hker⟩ := serre_bottom_row R p b₀ n
  have hM : (SSet.homologyMap (TopCat.toSSet.map p) (ModuleCat.of R R) n).hom =
      (abutmentEquiv R B n).toLinearMap ∘ₗ (serreProj R p).Hmap n ∘ₗ
        (abutmentEquiv R X n).symm.toLinearMap := by
    refine LinearMap.ext fun y => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [abutmentEquiv_serreProj, LinearEquiv.apply_symm_apply]
  refine ⟨abutmentEquiv_serreProj R p n, (abutmentEquiv R B n).bijective.comp hbij, ?_, ?_⟩
  · rw [hM, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _
      (abutmentEquiv R X n).symm.range, hrange, Submodule.map_comp]
  · rw [hM, LinearEquiv.ker_comp, LinearMap.ker_comp, hker, serreFHM,
      Submodule.comap_equiv_eq_map_symm, LinearEquiv.symm_symm]

end MathlibConvergence

end StableAdams.ArithmeticFractureSquare.SerreSS
