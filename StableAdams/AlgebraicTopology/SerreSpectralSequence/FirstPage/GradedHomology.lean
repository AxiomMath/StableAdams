module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.CellHomology
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.RelativeSimplexProduct.Shuffle
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Graded homology of the base skeletal filtration

For a Kan fibration `p : X ⟶ Y` and a commutative ring `R`, the base skeletal filtration
`F_a N(X; R)` (`StableAdams.ArithmeticFractureSquare.SimplicialFiltration.baseFiltration`) is a filtration by subcomplexes, spanned by the
nondegenerate simplices whose base simplex has ancestor dimension `≤ a`, with `F_a = 0` for
`a < 0` and `F_n N_n = N_n`; and

* `grHomologyDirectSum p R a n : H_n(F_a/F_{a-1}) ≃ ⨁_{σ ∈ Y_a^nd} H_n(N(P_σ)/N(P_{∂σ}))`, from the
  degreewise direct-sum decomposition `sumX_cellQToGr_bijective`;
* `gradedHomologyEquiv p R a b : H_{a+b}(F_a/F_{a-1}) ≃ ⨁_{σ ∈ Y_a^nd} H_b(N(p⁻¹(σ(0)); R))`;
* `firstPageGradedHomologyEquiv`: the same for the first page `E¹_{a, a+b}` of the filtered
  spectral sequence.

The isomorphism is built from the orientation `ι_a = [0, …, a]` of each base simplex (the shuffle
`z ↦ ι_a × z` of `relSimplexProdShuffleHomology`) and the inclusion of the vertex fibre through the
trivialization `incl : F_σ × Δ[a] ⟶ P_σ`, which restricts on `F_σ × {0}` to the actual inclusion
`p⁻¹(σ(0)) ⊆ X`.
`gradedHomologyEquiv_symm_lof_homClass` is the formula on classes: the class of an (unnormalized)
cycle `z` of `p⁻¹(σ(0))` goes to the class of the image of `ι_a × z` under
`Δ[a] × F_σ ≅ F_σ × Δ[a] ⟶ P_σ ⟶ X`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial
  HomotopicalAlgebra Opposite

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace SimplicialModel

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialFiltration
  StableAdams.ArithmeticFractureSquare.FilteredSpectral

variable {X Y : SSet.{u}} (p : X ⟶ Y) (R : Type u) [CommRing R]

open Classical in
/-- `H_n(F_a/F_{a-1}) ≃ ⨁_{σ ∈ Y_a^nd} H_n(N(P_σ)/N(P_{∂σ}))` (no fibration hypothesis). -/
noncomputable def grHomologyDirectSum (a n : ℕ) :
    HGr (baseFiltration p R) (a : ℤ) n ≃ₗ[R]
      DirectSum (Y.nonDegenerate a) fun σ => (cellQ p R σ.1).homology n :=
  (homologyEquiv (baseFiltration p R) (a : ℤ) ((a : ℤ) - 1) n).trans
    (sumHomologyEquiv _ _ _ (sumX_cellQToGr_bijective p R) n).symm

open Classical in
lemma grHomologyDirectSum_symm_lof (a n : ℕ) (σ : Y.nonDegenerate a)
    (h : (cellQ p R σ.1).homology n) :
    (grHomologyDirectSum p R a n).symm (DirectSum.lof R _ _ σ h) =
      (homologyEquiv (baseFiltration p R) (a : ℤ) ((a : ℤ) - 1) n).symm
        ((HomologicalComplex.homologyMap (cellQToGr p R σ.1) n).hom h) := by
  change (homologyEquiv (baseFiltration p R) (a : ℤ) ((a : ℤ) - 1) n).symm
    ((sumHomologyEquiv _ _ _ (sumX_cellQToGr_bijective p R) n) (DirectSum.lof R _ _ σ h)) = _
  rw [sumHomologyEquiv_lof]

variable [Fibration p]

open Classical in
/-- `H_{a+b}(F_a/F_{a-1}) ≃ ⨁_{σ ∈ Y_a^nd} H_b(p⁻¹(σ(0)); R)` for a Kan fibration `p`. -/
noncomputable def gradedHomologyEquiv (a b : ℕ) :
    HGr (baseFiltration p R) (a : ℤ) (a + b) ≃ₗ[R]
      DirectSum (Y.nonDegenerate a) fun σ =>
        ((fibre p (vertex0 σ.1) : SSet.{u}).normalizedChainComplex (ModuleCat.of R R)).homology b :=
  (grHomologyDirectSum p R a (a + b)).trans
    (DFinsupp.mapRange.linearEquiv fun σ => (cellHomologyIso R p σ.1 b).toLinearEquiv)

open Classical in
/-- The first page: `E¹_{a, a+b} ≃ ⨁_{σ ∈ Y_a^nd} H_b(p⁻¹(σ(0)); R)`. -/
noncomputable def firstPageGradedHomologyEquiv (a b : ℕ) :
    E (baseFiltration p R) 0 (a : ℤ) (a + b) ≃ₗ[R]
      DirectSum (Y.nonDegenerate a) fun σ =>
        ((fibre p (vertex0 σ.1) : SSet.{u}).normalizedChainComplex (ModuleCat.of R R)).homology b :=
  (firstPageEquiv (baseFiltration p R) (a : ℤ) (a + b)).trans (gradedHomologyEquiv p R a b)

open Classical in
lemma gradedHomologyEquiv_symm_lof (a b : ℕ) (σ : Y.nonDegenerate a)
    (h : ((fibre p (vertex0 σ.1) : SSet.{u}).normalizedChainComplex
      (ModuleCat.of R R)).homology b) :
    (gradedHomologyEquiv p R a b).symm (DirectSum.lof R _ _ σ h) =
      (homologyEquiv (baseFiltration p R) (a : ℤ) ((a : ℤ) - 1) (a + b)).symm
        ((HomologicalComplex.homologyMap (cellQToGr p R σ.1) (a + b)).hom
          ((cellHomologyIso R p σ.1 b).inv.hom h)) := by
  rw [gradedHomologyEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    DFinsupp.mapRange.linearEquiv_symm]
  have : (DFinsupp.mapRange.linearEquiv fun σ : Y.nonDegenerate a =>
      (cellHomologyIso R p σ.1 b).toLinearEquiv.symm) (DirectSum.lof R _ _ σ h) =
      DirectSum.lof R _ _ σ ((cellHomologyIso R p σ.1 b).inv.hom h) := by
    rw [DFinsupp.mapRange.linearEquiv_apply, DirectSum.lof_eq_of, DirectSum.lof_eq_of]
    exact DFinsupp.mapRange_single (hf := fun _ => map_zero _)
  rw [this, grHomologyDirectSum_symm_lof]

/-! ### The comparison map on chains and the vertex fibre -/

variable {a : ℕ} (σ : Y _⦋a⦌)

/-- The map `Δ[a] × F_σ ⟶ X` through which the classes are formed: swap, `incl`, `P_σ ⟶ X`. -/
noncomputable def cellChainMap : (Δ[a] : SSet.{u}) ⊗ (fib (cellπ p σ) : SSet.{u}) ⟶ X :=
  (β_ _ _).hom ≫ incl (cellπ p σ) ≫ cellX p σ

/-- At chain level the composite `N(Δ[a] × F_σ) ⟶ F_a/F_{a-1}` is induced by `cellChainMap`. -/
lemma π_cellComparison_cellQToGr_f (n : ℕ)
    (c : (((Δ[a] : SSet.{u}) ⊗ (fib (cellπ p σ) : SSet.{u})).normalizedChainComplex
      (ModuleCat.of R R)).X n) :
    (((nPairSC R (prodBd a _)).g ≫ cellComparison R p σ ≫ cellQToGr p R σ).f n).hom c =
      Submodule.Quotient.mk ⟨((normalizedChainComplexMap (cellChainMap p σ)
        (ModuleCat.of R R)).f n).hom c, mem_filtration_of_hasAncestorLE p R _ a
          (fun _ _ => hasAncestorLE_cell p σ _) n c⟩ := by
  have e : (nPairSC R (prodBd a _)).g ≫ cellComparison R p σ ≫ cellQToGr p R σ =
      normalizedChainComplexMap ((β_ _ _).hom ≫ incl (cellπ p σ)) (ModuleCat.of R R) ≫
        cellToGr p R σ := by
    rw [cellComparison, swapRel, cellInclRel, inclRel, Category.assoc, π_nPairMap_τ₃_assoc]
    change normalizedChainComplexMap (β_ _ _).hom (ModuleCat.of R R) ≫
      (nPairSC R (fibProd (cellπ p σ) ∂Δ[a]).ι).g ≫ _ ≫ _ = _
    rw [π_nPairMap_τ₃_assoc, nPairSC_g_cellQToGr, normalizedChainComplexMap_comp', Category.assoc]
  rw [e, HomologicalComplex.comp_f, ModuleCat.comp_apply, cellToGr_apply]
  congr 2
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, ← normalizedChainComplexMap_comp',
    cellChainMap, Category.assoc]

/-! ### The formula on classes -/

lemma comp_cycle {K L : ChainComplex (ModuleCat.{u} R) ℕ} (f : K ⟶ L) {i : ℕ}
    {A : ModuleCat.{u} R} (y : A ⟶ K.X i) (hy : y ≫ K.d i (i - 1) = 0) :
    (y ≫ f.f i) ≫ L.d i (i - 1) = 0 := by
  rw [Category.assoc, f.comm, reassoc_of% hy, zero_comp]

variable (b : ℕ) (x : ModuleCat.of R R ⟶
    ((fibre p (vertex0 σ) : SSet.{u}).chainComplex (ModuleCat.of R R)).X b)
  (hx : x ≫ ((fibre p (vertex0 σ) : SSet.{u}).chainComplex (ModuleCat.of R R)).d b (b - 1) = 0)

/-- The cycle `z` of `p⁻¹(σ(0))` transported to the fibre `F_σ` of `P_σ ⟶ Δ[a]`. -/
noncomputable abbrev fibCycle : ModuleCat.of R R ⟶
    ((fib (cellπ p σ) : SSet.{u}).chainComplex (ModuleCat.of R R)).X b :=
  x ≫ (chainComplexMap (cellFibreIso p σ).inv (ModuleCat.of R R)).f b

omit [Fibration p] in
include hx in
lemma fibCycle_cycle :
    fibCycle p R σ b x ≫ ((fib (cellπ p σ) : SSet.{u}).chainComplex (ModuleCat.of R R)).d b
      (b - 1) = 0 :=
  comp_cycle R _ x hx

omit [Fibration p] in
include hx in
lemma relShuffle_fibCycle_cycle :
    (fibCycle p R σ b x ≫ ((fib (cellπ p σ) : SSet.{u}).toNormalizedChainComplex
      (ModuleCat.of R R)).f b ≫ relShuffleN R a _ b) ≫ (relNormChains R a _).d (a + b) (a + b - 1) =
      0 := by
  rw [toNormalized_relShuffleN]
  exact relShuffleΔ_cycle R a _ b _ (fibCycle_cycle p R σ b x hx)

include hx in
/-- **The inverse of `cellHomologyIso` on classes**: the class of a cycle `z` of `p⁻¹(σ(0))` goes
to the class of `ι_a × z` (in `N(Δ[a] × F_σ)/N(∂Δ[a] × F_σ)`) pushed forward to
`N(P_σ)/N(P_{∂σ})`. -/
theorem homClass_cellHomologyIso_inv :
    homClass _ b (x ≫ ((fibre p (vertex0 σ) : SSet.{u}).toNormalizedChainComplex
        (ModuleCat.of R R)).f b) (comp_cycle R _ x hx) ≫ (cellHomologyIso R p σ b).inv =
      homClass (cellQ p R σ) (a + b)
        ((fibCycle p R σ b x ≫ ((fib (cellπ p σ) : SSet.{u}).toNormalizedChainComplex
          (ModuleCat.of R R)).f b ≫ relShuffleN R a _ b) ≫ (cellComparison R p σ).f (a + b))
        (comp_cycle R _ _ (relShuffle_fibCycle_cycle p R σ b x hx)) := by
  have e1 : homClass _ b (x ≫ ((fibre p (vertex0 σ) : SSet.{u}).toNormalizedChainComplex
        (ModuleCat.of R R)).f b) (comp_cycle R _ x hx) ≫ (cellFibreHomologyIso R p σ b).inv =
      homClass _ b (fibCycle p R σ b x ≫ ((fib (cellπ p σ) : SSet.{u}).toNormalizedChainComplex
        (ModuleCat.of R R)).f b) (comp_cycle R _ _ (fibCycle_cycle p R σ b x hx)) := by
    change homClass _ b _ _ ≫ HomologicalComplex.homologyMap
      (normalizedChainComplexMap (cellFibreIso p σ).inv (ModuleCat.of R R)) b = _
    rw [homClass_homologyMap]
    refine homClass_congr _ _ ?_ _
    rw [Category.assoc, Category.assoc, ← HomologicalComplex.comp_f,
      toNormalizedChainComplex_normalizedChainComplexMap, HomologicalComplex.comp_f]
  rw [cellHomologyIso, Iso.trans_inv, Iso.trans_inv, ← Category.assoc, ← Category.assoc, e1,
    homClass_normalized_relSimplexProdShuffleHomology_inv R a _ b _ (fibCycle_cycle p R σ b x hx),
    Iso.symm_inv, qisoHomologyIso_hom, homClass_homologyMap]

open Classical in
/-- **The isomorphism `gradedHomologyEquiv` on classes**: for `σ ∈ Y_a^nd` and a cycle `z` of the
vertex fibre `p⁻¹(σ(0))`, the summand `[z]` at `σ` corresponds to the class of
`(Δ[a] × F_σ ≅ F_σ × Δ[a] ⟶ P_σ ⟶ X)_*(ι_a × z)` in `H_{a+b}(F_a/F_{a-1})`. -/
theorem gradedHomologyEquiv_symm_lof_homClass (b : ℕ) (σ : Y.nonDegenerate a) (x : ModuleCat.of R R ⟶
    ((fibre p (vertex0 σ.1) : SSet.{u}).chainComplex (ModuleCat.of R R)).X b)
    (hx : x ≫ ((fibre p (vertex0 σ.1) : SSet.{u}).chainComplex (ModuleCat.of R R)).d b (b - 1) =
      0) :
    (gradedHomologyEquiv p R a b).symm (DirectSum.lof R _ _ σ
      ((homClass _ b (x ≫ ((fibre p (vertex0 σ.1) : SSet.{u}).toNormalizedChainComplex
        (ModuleCat.of R R)).f b) (comp_cycle R _ x hx)).hom 1)) =
      (homologyEquiv (baseFiltration p R) (a : ℤ) ((a : ℤ) - 1) (a + b)).symm
        ((homClass (grComplex p R a) (a + b)
          (((fibCycle p R σ.1 b x ≫ ((fib (cellπ p σ.1) : SSet.{u}).toNormalizedChainComplex
            (ModuleCat.of R R)).f b ≫ relShuffleN R a _ b) ≫ (cellComparison R p σ.1).f (a + b)) ≫
              (cellQToGr p R σ.1).f (a + b))
          (comp_cycle R _ _ (comp_cycle R _ _ (relShuffle_fibCycle_cycle p R σ.1 b x hx)))).hom
            1) := by
  rw [gradedHomologyEquiv_symm_lof]
  congr 1
  change ((homClass _ b _ (comp_cycle R _ x hx) ≫ (cellHomologyIso R p σ.1 b).inv) ≫
    HomologicalComplex.homologyMap (cellQToGr p R σ.1) (a + b)).hom 1 = _
  rw [homClass_cellHomologyIso_inv p R σ.1 b x hx, homClass_homologyMap]

end SimplicialModel

end StableAdams.ArithmeticFractureSquare
