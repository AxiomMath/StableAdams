module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.SecondPage.FaceComparison
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SerreSpectralSequence.SecondPage.RelativeHomologyClass
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The first differential is the twisted differential

For a Kan fibration `p : X ⟶ Y`, the connecting map
`δ : H_{a+b}(F_a/F_{a-1}) ⟶ H_{a+b-1}(F_{a-1}/F_{a-2})` of the base filtration (`delta`, the
first differential `d¹`) corresponds, under `gradedHomologyEquiv` in
bidegrees `(a, b)` and `(a - 1, b)`, to the twisted differential `twistedD`
(`delta_gradedHomologyEquiv_symm`).

Proof: a class `σ ⊗ [z]` is represented by the image in `X` of the shuffle
`ι_a × z` (`gradedHomologyEquiv_symm_lof_homClass`); its boundary is the signed sum of the faces
(`d_shufΔ_of_cycle`); the face `i` lies over `δᵢ σ`, in `F_{a-2}` when `δᵢ σ` is degenerate, and is
otherwise the class of the restriction of the trivialization of `P_σ` to the face, which is
identified on homology by its restriction over the initial vertex (`homologyMap_swapRel_overPairMap`),
the face coefficient `cᵢ` (`nH_faceFibreMap`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial
  HomotopicalAlgebra Opposite

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace SimplicialModel

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialFiltration
  StableAdams.ArithmeticFractureSquare.FilteredSpectral

variable (R : Type u) [CommRing R]

/-! ### Every normalized class comes from an unnormalized cycle -/

lemma exists_homClass (Z : SSet.{u}) (b : ℕ)
    (h : (Z.normalizedChainComplex (ModuleCat.of R R)).homology b) :
    ∃ (x : ModuleCat.of R R ⟶ (Z.chainComplex (ModuleCat.of R R)).X b)
      (hx : x ≫ (Z.chainComplex (ModuleCat.of R R)).d b (b - 1) = 0),
      (homClass _ b (x ≫ (Z.toNormalizedChainComplex (ModuleCat.of R R)).f b)
        (comp_cycle R _ x hx)).hom 1 = h := by
  obtain ⟨c, rfl⟩ := homologyπ_surjective' _ b h
  let y := ((Z.normalizedChainComplex (ModuleCat.of R R)).iCycles b).hom c
  have hy : ((Z.normalizedChainComplex (ModuleCat.of R R)).d b (b - 1)).hom y = 0 := by
    rw [← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]
    rfl
  let x0 := ((Z.fromNormalizedChainComplex (ModuleCat.of R R)).f b).hom y
  refine ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x0), ?_, ?_⟩
  · ext1
    refine LinearMap.ext_ring ?_
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      LinearMap.toSpanSingleton_apply, one_smul, ← SimplicialFiltration.hom_comm_apply, hy,
      map_zero]
    rfl
  · change ((Z.normalizedChainComplex (ModuleCat.of R R)).homologyπ b).hom
      (((Z.normalizedChainComplex (ModuleCat.of R R)).liftCycles _ (b - 1) (down_nat_next b)
        _).hom 1) = _
    congr 1
    apply iCycles_injective'
    rw [← ModuleCat.comp_apply, HomologicalComplex.liftCycles_i]
    change ((Z.toNormalizedChainComplex (ModuleCat.of R R)).f b).hom
      (LinearMap.toSpanSingleton R _ x0 1) = y
    rw [LinearMap.toSpanSingleton_apply, one_smul, ← ModuleCat.comp_apply,
      fromNormalizedChainComplex_f_toNormalizedChainComplex_f]
    rfl

variable {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p]

/-! ### Faces of the cell chain map -/

section Faces

variable {n : ℕ} (σ : Y _⦋n + 1⦌) (i : Fin (n + 2))

/-- The face `i` of the cell chain map `Δ[n+1] × F_σ ⟶ X` factors through the face cell. -/
lemma δ_cellChainMap :
    (SSet.stdSimplex.δ i ▷ (fib (cellπ p σ) : SSet.{u})) ≫ cellChainMap p σ =
      (β_ _ _).hom ≫ faceLift p σ i ≫ cellX p (Y.map (SimplexCategory.δ i).op σ) := by
  rw [cellChainMap, faceLift_cellX, ← Category.assoc, BraidedCategory.braiding_naturality_left,
    Category.assoc]

/-- The face map of relative chains `N(Δ[n] × F_σ)/N(∂Δ[n] × F_σ) ⟶ N(P_{δᵢσ})/N(P_{∂δᵢσ})`. -/
noncomputable abbrev faceRel :
    relNormChains R n (fib (cellπ p σ) : SSet.{u}) ⟶ cellQ p R (Y.map (SimplexCategory.δ i).op σ) :=
  swapRel R n _ ≫ overPairMap R (cellπ p _) (faceLift p σ i) (faceLift_cellπ p σ i)

lemma π_faceRel_cellQToGr_f (N : ℕ)
    (c : (((Δ[n] : SSet.{u}) ⊗ (fib (cellπ p σ) : SSet.{u})).normalizedChainComplex
      (ModuleCat.of R R)).X N) :
    (((nPairSC R (prodBd n _)).g ≫ faceRel R p σ i ≫
        cellQToGr p R (Y.map (SimplexCategory.δ i).op σ)).f N).hom c =
      Submodule.Quotient.mk ⟨((normalizedChainComplexMap ((β_ _ _).hom ≫ faceLift p σ i ≫
        cellX p (Y.map (SimplexCategory.δ i).op σ)) (ModuleCat.of R R)).f N).hom c,
        mem_filtration_of_hasAncestorLE p R _ n (fun _ _ => hasAncestorLE_cell p _ _) N c⟩ := by
  have e : (nPairSC R (prodBd n _)).g ≫ faceRel R p σ i ≫
      cellQToGr p R (Y.map (SimplexCategory.δ i).op σ) =
      normalizedChainComplexMap ((β_ _ _).hom ≫ faceLift p σ i) (ModuleCat.of R R) ≫
        cellToGr p R _ := by
    rw [faceRel, swapRel, Category.assoc, π_nPairMap_τ₃_assoc]
    change normalizedChainComplexMap (β_ _ _).hom _ ≫
      (nPairSC R ((∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).preimage (snd _ _)).ι).g ≫ _ ≫ _ = _
    rw [π_nPairMap_τ₃_assoc, nPairSC_g_cellQToGr, normalizedChainComplexMap_comp',
      Category.assoc]
  rw [e, HomologicalComplex.comp_f, ModuleCat.comp_apply, cellToGr_apply]
  congr 2
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, ← normalizedChainComplexMap_comp',
    Category.assoc]

omit [Fibration p] in
/-- Over a degenerate face, every simplex of the face cell lies in the base filtration `F_{n-1}`. -/
lemma hasAncestorLE_cell_of_degenerate {m : ℕ} (τ : Y _⦋m⦌) (hτ : τ ∉ Y.nonDegenerate m) {k : ℕ}
    (z : (Cell p τ) _⦋k⦌) : HasAncestorLE p ((m : ℤ) - 1) z.1.1 := by
  rw [hasAncestorLE_iff_mem_skeleton, cell_prop, charMap_app]
  generalize stdSimplex.objEquiv z.1.2 = t
  rw [← mem_degenerate_iff_notMem_nonDegenerate, mem_degenerate_iff] at hτ
  obtain ⟨l, hl, f, hf, y, hy⟩ := hτ
  obtain ⟨k', g, hg, v, hv⟩ := Y.exists_nonDegenerate y
  have hk : k' ≤ l := SimplexCategory.len_le_of_epi g
  refine mem_skeleton_of_eq_map (t ≫ f ≫ g) v.1 ?_ (by omega)
  rw [← hy, hv, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
    Category.assoc]

end Faces

/-! ### The face classes -/

section FaceClass

variable {n : ℕ} (σ : Y _⦋n + 1⦌) (i : Fin (n + 2)) (b : ℕ)
  (x : ModuleCat.of R R ⟶ ((fibre p (vertex0 σ) : SSet.{u}).chainComplex (ModuleCat.of R R)).X b)
  (hx : x ≫ ((fibre p (vertex0 σ) : SSet.{u}).chainComplex (ModuleCat.of R R)).d b (b - 1) = 0)

/-- The normalized chain `ι_n × z` on `Δ[n] × F_σ`. -/
noncomputable abbrev shufChainN (m : ℕ) :
    (((Δ[m] : SSet.{u}) ⊗ (fib (cellπ p σ) : SSet.{u})).normalizedChainComplex
      (ModuleCat.of R R)).X (m + b) :=
  ((((Δ[m] : SSet.{u}) ⊗ (fib (cellπ p σ) : SSet.{u})).toNormalizedChainComplex
    (ModuleCat.of R R)).f (m + b)).hom (shufΔ R m _ b ((fibCycle p R σ b x).hom 1))

/-- The face `i` of the representative: a chain of `X` in degree `n + b`. -/
noncomputable abbrev faceChain : (X.normalizedChainComplex (ModuleCat.of R R)).X (n + b) :=
  ((normalizedChainComplexMap ((β_ _ _).hom ≫ faceLift p σ i ≫
    cellX p (Y.map (SimplexCategory.δ i).op σ)) (ModuleCat.of R R)).f (n + b)).hom
      (shufChainN R p σ b x n)

/-- The face relative class as a morphism `R ⟶ (F_n/F_{n-1})_{n+b}`. -/
noncomputable abbrev faceMor : ModuleCat.of R R ⟶ (grComplex p R n).X (n + b) :=
  ((fibCycle p R σ b x ≫ ((fib (cellπ p σ) : SSet.{u}).toNormalizedChainComplex
    (ModuleCat.of R R)).f b ≫ relShuffleN R n _ b) ≫ (faceRel R p σ i).f (n + b)) ≫
      (cellQToGr p R (Y.map (SimplexCategory.δ i).op σ)).f (n + b)

omit [Fibration p] in
include hx in
lemma faceShuf_cycle :
    (fibCycle p R σ b x ≫ ((fib (cellπ p σ) : SSet.{u}).toNormalizedChainComplex
      (ModuleCat.of R R)).f b ≫ relShuffleN R n _ b) ≫
        (relNormChains R n (fib (cellπ p σ) : SSet.{u})).d (n + b) (n + b - 1) = 0 := by
  rw [toNormalized_relShuffleN]
  exact relShuffleΔ_cycle R n _ b _ (fibCycle_cycle p R σ b x hx)

include hx in
lemma faceMor_cycle : faceMor R p σ i b x ≫ (grComplex p R n).d (n + b) (n + b - 1) = 0 :=
  comp_cycle R _ _ (comp_cycle R _ _ (faceShuf_cycle R p σ b x hx))

lemma faceMor_apply : (faceMor R p σ i b x).hom 1 = Submodule.Quotient.mk
    ⟨faceChain R p σ i b x,
      mem_filtration_of_hasAncestorLE p R _ n (fun _ _ => hasAncestorLE_cell p _ _) _ _⟩ := by
  rw [← π_faceRel_cellQToGr_f]
  change ((cellQToGr p R _).f (n + b)).hom (((faceRel R p σ i).f (n + b)).hom
    ((relShuffleN R n _ b).hom (((fib (cellπ p σ) : SSet.{u}).toNormalizedChainComplex
      (ModuleCat.of R R)).f b |>.hom ((fibCycle p R σ b x).hom 1)))) = _
  rw [← ModuleCat.comp_apply (((fib (cellπ p σ) : SSet.{u}).toNormalizedChainComplex
      (ModuleCat.of R R)).f b), toNormalized_relShuffleN]
  rfl

include hx in
lemma faceChain_mem_Cyc :
    faceChain R p σ i b x ∈ Cyc (baseFiltration p R) (n : ℤ) ((n : ℤ) - 1) (n + b) :=
  mem_Cyc_of_cycle _ _ (faceMor_cycle R p σ i b x hx) _ _ (faceMor_apply R p σ i b x)

include hx in
lemma hcl_faceChain_eq_homClass :
    hcl (baseFiltration p R) (faceChain R p σ i b x) (faceChain_mem_Cyc R p σ i b x hx) =
      (homologyEquiv (baseFiltration p R) (n : ℤ) ((n : ℤ) - 1) (n + b)).symm
        ((homClass _ _ _ (faceMor_cycle R p σ i b x hx)).hom 1) :=
  (homologyEquiv_symm_homClass _ _ _ _ _ (faceMor_apply R p σ i b x) _).symm

/-- `faceCoef` with the face written `Y.map (δ i).op σ`. -/
noncomputable abbrev faceCoefMap :
    Coef R b p σ ≅ Coef R b p (Y.map (SimplexCategory.δ i).op σ) :=
  simplexTransport R b p σ (v0 (n + 1)) ((SSet.stdSimplex.map (SimplexCategory.δ i)).app _ (v0 n))
    _ _ rfl (vertex0_map σ (SimplexCategory.δ i))

lemma nH_faceFibreMap' : nH R b (faceFibreMap p σ i) = (faceCoefMap R p σ i b).hom :=
  nH_faceFibreMap R p σ i b

omit [Fibration p] in
/-- The class of the face transported into `F_σ`. -/
lemma homClass_fibCycle :
    homClass _ b (fibCycle p R σ b x ≫ ((fib (cellπ p σ) : SSet.{u}).toNormalizedChainComplex
        (ModuleCat.of R R)).f b) (comp_cycle R _ _ (fibCycle_cycle p R σ b x hx)) =
      homClass _ b (x ≫ ((fibre p (vertex0 σ) : SSet.{u}).toNormalizedChainComplex
        (ModuleCat.of R R)).f b) (comp_cycle R _ x hx) ≫ nH R b (cellFibreIso p σ).inv := by
  rw [nH, homClass_homologyMap]
  refine homClass_congr _ _ ?_ _
  rw [Category.assoc, Category.assoc, ← HomologicalComplex.comp_f,
    ← toNormalizedChainComplex_normalizedChainComplexMap, HomologicalComplex.comp_f]

/-- **The face class over a nondegenerate face** is the summand `[δᵢσ] ⊗ cᵢ[z]`. -/
theorem homClass_faceMor :
    homClass _ _ _ (faceMor_cycle R p σ i b x hx) =
      homClass _ b (x ≫ ((fibre p (vertex0 σ) : SSet.{u}).toNormalizedChainComplex
        (ModuleCat.of R R)).f b) (comp_cycle R _ x hx) ≫ (faceCoefMap R p σ i b).hom ≫
        (cellHomologyIso R p (Y.map (SimplexCategory.δ i).op σ) b).inv ≫
          HomologicalComplex.homologyMap (cellQToGr p R (Y.map (SimplexCategory.δ i).op σ))
            (n + b) := by
  rw [← homClass_homologyMap, ← homClass_homologyMap]
  have e1 := homClass_normalized_relSimplexProdShuffleHomology_inv R n
    (fib (cellπ p σ) : SSet.{u}) b (fibCycle p R σ b x) (fibCycle_cycle p R σ b x hx)
  rw [← e1, homClass_fibCycle R p σ b x hx]
  simp only [Category.assoc]
  congr 1
  rw [← nH_faceFibreMap' R p σ i b, faceRel, homologyMap_swapRel_overPairMap]
  have e2 := relSimplexProdShuffleHomology_naturality R n
    (overVertex (cellπ p (Y.map (SimplexCategory.δ i).op σ)) (faceLift p σ i)) b
  have e3 : (relSimplexProdShuffleHomology R n (fib (cellπ p σ) : SSet.{u}) b).inv ≫
      HomologicalComplex.homologyMap (relNormChainsMap R n
        (overVertex (cellπ p (Y.map (SimplexCategory.δ i).op σ)) (faceLift p σ i))) (n + b) =
      nH R b (overVertex (cellπ p (Y.map (SimplexCategory.δ i).op σ)) (faceLift p σ i)) ≫
        (relSimplexProdShuffleHomology R n _ b).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← e2, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [Category.assoc]
  rw [reassoc_of% e3, cellHomologyIso]
  simp only [Iso.trans_inv, Iso.symm_inv, qisoHomologyIso_hom, Category.assoc]
  rw [faceFibreMap, nH_comp, nH_comp]
  have e4 : nH R b (cellFibreIso p (Y.map (SimplexCategory.δ i).op σ)).hom ≫
      (cellFibreHomologyIso R p (Y.map (SimplexCategory.δ i).op σ) b).inv = 𝟙 _ := by
    change nH R b _ ≫ nH R b (cellFibreIso p _).inv = 𝟙 _
    rw [← nH_comp, Iso.hom_inv_id, nH_id]
  simp only [Category.assoc]
  rw [reassoc_of% e4]
  rfl
  · exact faceShuf_cycle R p σ b x hx
  · exact comp_cycle R _ _ (faceShuf_cycle R p σ b x hx)

include hx in
/-- **The face class**: `[face i] = gradedHomologyEquiv⁻¹([δᵢσ] ⊗ cᵢ[z])` in `H_{n+b}(F_n/F_{n-1})`,
zero when `δᵢ σ` is degenerate. -/
theorem hcl_faceChain :
    hcl (baseFiltration p R) (faceChain R p σ i b x) (faceChain_mem_Cyc R p σ i b x hx) =
      (gradedHomologyEquiv p R n b).symm (gen R b p (Y.δ i σ) ((faceCoef R b p σ i).hom
        ((homClass _ b (x ≫ ((fibre p (vertex0 σ) : SSet.{u}).toNormalizedChainComplex
          (ModuleCat.of R R)).f b) (comp_cycle R _ x hx)).hom 1))) := by
  by_cases hτ : Y.δ i σ ∈ Y.nonDegenerate n
  · rw [gen_of_mem R b p _ hτ, gradedHomologyEquiv_symm_lof, hcl_faceChain_eq_homClass R p σ i b x hx,
      homClass_faceMor R p σ i b x hx]
    rfl
  · rw [gen_of_notMem R b p _ hτ, LinearMap.zero_apply, map_zero]
    refine hcl_eq_zero_of_mem _ _ _ ?_
    exact mem_filtration_of_hasAncestorLE p R _ _
      (fun _ z => hasAncestorLE_cell_of_degenerate p _ hτ _) _ _

end FaceClass

end SimplicialModel

end StableAdams.ArithmeticFractureSquare
