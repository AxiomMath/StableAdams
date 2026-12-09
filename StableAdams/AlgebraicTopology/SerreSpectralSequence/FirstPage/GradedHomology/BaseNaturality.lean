module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.GradedHomology.PairHomotopyInvariance
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.GradedHomology
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the graded homology identification along maps of bases

For Kan fibrations `p : X ⟶ Y`, `p' : X' ⟶ Y'` and a commutative square
`φ : X ⟶ X'`, `ψ : Y ⟶ Y'`, `φ ≫ p' = p ≫ ψ`:

* `baseGrMap`: `φ` preserves the base filtrations (the ancestor dimension of `ψ(y)` is at most that
  of `y`), hence induces `F_a/F_{a-1}(X) ⟶ F_a/F_{a-1}(X')` and `baseGrHomologyMap` on
  `H_n(F_a/F_{a-1})`;
* for `σ ∈ Y_a`, `baseCellMap : P_σ ⟶ P'_{ψσ}`, `(x, t) ↦ (φ x, t)`, a map over `Δ[a]`, and
  `baseFibreMap : p⁻¹(σ(0)) ⟶ p'⁻¹(ψσ(0))`;
* `cellHomologyIso_naturality_base`: the cell computation is natural for these maps, by a
  homotopy argument for an arbitrary map of Kan fibrations over `Δ[a]`
  (`homologyMap_comparison_naturality_over`);
* `baseMapSum`: the map `⨁_{σ ∈ Y_a^nd} H_b(p⁻¹(σ(0))) ⟶ ⨁_{σ' ∈ Y'_a^nd} H_b(p'⁻¹(σ'(0)))`
  sending the summand `σ` to the summand `ψσ` by the vertex-fibre map when `ψσ` is nondegenerate,
  and to zero when `ψσ` is degenerate (then the whole cell lands in `F_{a-1}`);
* `gradedHomologyEquiv_naturality_base`: the identifications
  `H_{a+b}(F_a/F_{a-1}) ≃ ⨁_{σ ∈ Y_a^nd} H_b(p⁻¹(σ(0)))` carry `baseGrHomologyMap` to `baseMapSum`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial
  HomotopicalAlgebra Opposite

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace SimplicialModel

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialFiltration
  StableAdams.ArithmeticFractureSquare.FilteredSpectral

variable (R : Type u) [CommRing R]

/-! ### Maps of Kan fibrations over `Δ[a]` -/

section OverSimplex

variable {P P' : SSet.{u}} {a : ℕ} (q : P ⟶ Δ[a]) (q' : P' ⟶ Δ[a]) (g : P ⟶ P')
  (hg : g ≫ q' = q)

/-- The map of fibres over `0` induced by a map over `Δ[a]`. -/
noncomputable def overFibMap : (fib q : SSet.{u}) ⟶ (fib q' : SSet.{u}) :=
  liftFibre (v0 a) ((fib q).ι ≫ g) (by rw [Category.assoc, hg, fibre_ι_comp])

@[reassoc (attr := simp)]
lemma overFibMap_ι : overFibMap q q' g hg ≫ (fib q').ι = (fib q).ι ≫ g := rfl

/-- `N(P)/N(q⁻¹ ∂Δ[a]) ⟶ N(P')/N(q'⁻¹ ∂Δ[a])`. -/
noncomputable def overQMap :
    nRel R ((∂Δ[a] : (Δ[a] : SSet.{u}).Subcomplex).preimage q).ι ⟶
      nRel R ((∂Δ[a] : (Δ[a] : SSet.{u}).Subcomplex).preimage q').ι :=
  (nPairMap (R := R) ((∂Δ[a] : (Δ[a] : SSet.{u}).Subcomplex).preimage q).ι
    ((∂Δ[a] : (Δ[a] : SSet.{u}).Subcomplex).preimage q').ι
    (restrictHom g _ _ (preimage_preimage_of_comp _ _ _ hg ∂Δ[a]).ge) g
    (restrictHom_ι _ _ _ _)).τ₃

/-- The comparison map of normalized relative chains induced by a map `F × Δ[a] ⟶ P'` over
`Δ[a]`. -/
noncomputable abbrev overPairMap {F : SSet.{u}} (g' : F ⊗ Δ[a] ⟶ P') (hg' : g' ≫ q' = snd _ _) :
    nRel R (fibBd a F).ι ⟶ nRel R ((∂Δ[a] : (Δ[a] : SSet.{u}).Subcomplex).preimage q').ι :=
  (nPairMap (R := R) ((∂Δ[a] : (Δ[a] : SSet.{u}).Subcomplex).preimage (snd _ _)).ι
    ((∂Δ[a] : (Δ[a] : SSet.{u}).Subcomplex).preimage q').ι
    (restrictHom g' _ _ (preimage_preimage_of_comp g' _ _ hg' ∂Δ[a]).ge) g'
    (restrictHom_ι _ _ _ _)).τ₃

/-- `N(F × Δ[a])/N(F × ∂Δ[a]) ⟶ N(F' × Δ[a])/N(F' × ∂Δ[a])` for the fibres over `0`. -/
noncomputable def overFibQMap :
    nRel R (fibBd a (fib q : SSet.{u})).ι ⟶ nRel R (fibBd a (fib q' : SSet.{u})).ι :=
  (nPairMap (R := R) (fibBd a _).ι (fibBd a _).ι
    (restrictHom (overFibMap q q' g hg ▷ Δ[a]) _ _
      (preimage_preimage_of_comp _ _ _ (whiskerRight_snd _ _) ∂Δ[a]).ge)
    (overFibMap q q' g hg ▷ Δ[a]) (restrictHom_ι _ _ _ _)).τ₃

lemma swapRel_overFibQMap :
    swapRel R a _ ≫ overFibQMap R q q' g hg =
      relNormChainsMap R a (overFibMap q q' g hg) ≫ swapRel R a _ := by
  have e : relNormChainsMap R a (overFibMap q q' g hg) =
      (nPairMap (R := R) (prodBd a _) (prodBd a _) ((∂Δ[a] : SSet.{u}) ◁ overFibMap q q' g hg)
        ((Δ[a] : SSet.{u}) ◁ overFibMap q q' g hg) (prodBd_naturality a _).symm).τ₃ := rfl
  rw [e, swapRel, swapRel, overFibQMap, nPairMap_τ₃_comp, nPairMap_τ₃_comp]
  exact nPairMap_τ₃_congr R _ _ (BraidedCategory.braiding_naturality_right _ _).symm

variable [Fibration q] [Fibration q']

/-- `incl ≫ g`. -/
noncomputable abbrev overTriv₀ : (fib q : SSet.{u}) ⊗ Δ[a] ⟶ P' := incl q ≫ g

/-- `(overFibMap × Δ[a]) ≫ incl'`. -/
noncomputable abbrev overTriv₁ : (fib q : SSet.{u}) ⊗ Δ[a] ⟶ P' :=
  overFibMap q q' g hg ▷ Δ[a] ≫ incl q'

/-- `incl ≫ g ≫ rp' ≫ incl'`. -/
noncomputable abbrev overTriv₂ : (fib q : SSet.{u}) ⊗ Δ[a] ⟶ P' :=
  overTriv₀ q g ≫ rp q' ≫ incl q'

include hg in
omit [Fibration q'] in
lemma overTriv₀_q' : overTriv₀ q g ≫ q' = snd _ _ := by
  rw [Category.assoc, hg, incl_comp]

omit [Fibration q] in
lemma overTriv₁_q' : overTriv₁ q q' g hg ≫ q' = snd _ _ := by
  rw [Category.assoc, incl_comp, whiskerRight_snd]

include hg in
lemma overTriv₂_q' : overTriv₂ q q' g ≫ q' = snd _ _ := by
  simp only [Category.assoc, incl_comp, rp_snd, hg]

lemma vtx_overTriv₀_rp_fst :
    vtx _ a (v0 a) ≫ overTriv₀ q g ≫ rp q' ≫ fst _ _ = overFibMap q q' g hg := by
  simp only [overTriv₀, Category.assoc]
  rw [← vertexIncl_eq_vtx, vertexIncl_zero_incl_assoc, ← overFibMap_ι_assoc q q' g hg, rp_fst,
    ι_retr, Category.comp_id]

/-- The homotopy `overTriv₂ ⟶ overTriv₀` over `Δ[a]`. -/
noncomputable def overHomotopy₁ : ((fib q : SSet.{u}) ⊗ Δ[a]) ⊗ Δ[1] ⟶ P' :=
  overTriv₀ q g ▷ Δ[1] ≫ (homotopyRpIncl q').h

/-- The homotopy `overFibMap × Δ[a] ⟶ overTriv₀ ≫ rp'` over `Δ[a]`. -/
noncomputable def overContract :
    ((fib q : SSet.{u}) ⊗ Δ[a]) ⊗ Δ[1] ⟶ (fib q' : SSet.{u}) ⊗ Δ[a] :=
  lift (contractFib _ a ≫ overTriv₀ q g ≫ rp q' ≫ fst _ _) (fst _ _ ≫ snd _ _)

/-- The homotopy `overTriv₁ ⟶ overTriv₂` over `Δ[a]`. -/
noncomputable def overHomotopy₂ : ((fib q : SSet.{u}) ⊗ Δ[a]) ⊗ Δ[1] ⟶ P' :=
  overContract q q' g ≫ incl q'

lemma ι₀_overContract : ι₀ ≫ overContract q q' g = overFibMap q q' g hg ▷ Δ[a] := by
  ext : 1
  · rw [overContract, Category.assoc, lift_fst, reassoc_of% ι₀_contractFib,
      vtx_overTriv₀_rp_fst q q' g hg, whiskerRight_fst]
  · rw [overContract, Category.assoc, lift_snd, ι₀_fst_assoc, whiskerRight_snd]

include hg in
lemma ι₁_overContract : ι₁ ≫ overContract q q' g = overTriv₀ q g ≫ rp q' := by
  ext : 1
  · rw [overContract, Category.assoc, lift_fst, reassoc_of% ι₁_contractFib]
    simp only [Category.assoc]
  · rw [overContract, Category.assoc, lift_snd, ι₁_fst_assoc, Category.assoc, rp_snd,
      overTriv₀_q' q q' g hg]

variable (n : ℕ)

lemma homologyMap_overPairMap₀₂ :
    HomologicalComplex.homologyMap (overPairMap R q' _ (overTriv₀_q' q q' g hg)) n =
      HomologicalComplex.homologyMap (overPairMap R q' _ (overTriv₂_q' q q' g hg)) n :=
  (homologyMap_nPairMap_eq_of_homotopy_over R (snd _ _) q' ∂Δ[a]
    (overTriv₂_q' q q' g hg) (overTriv₀_q' q q' g hg) (overHomotopy₁ q q' g)
    (by rw [overHomotopy₁, ι₀_comp_assoc, (homotopyRpIncl q').h₀])
    (by rw [overHomotopy₁, ι₁_comp_assoc, (homotopyRpIncl q').h₁, Category.comp_id])
    (by rw [overHomotopy₁, Category.assoc, homotopyRpIncl_h_comp, whiskerRight_fst_assoc,
      overTriv₀_q' q q' g hg]) n).symm

lemma homologyMap_overPairMap₁₂ :
    HomologicalComplex.homologyMap (overPairMap R q' _ (overTriv₁_q' q q' g hg)) n =
      HomologicalComplex.homologyMap (overPairMap R q' _ (overTriv₂_q' q q' g hg)) n :=
  homologyMap_nPairMap_eq_of_homotopy_over R (snd _ _) q' ∂Δ[a]
    (overTriv₁_q' q q' g hg) (overTriv₂_q' q q' g hg) (overHomotopy₂ q q' g)
    (by rw [overHomotopy₂, reassoc_of% ι₀_overContract q q' g hg])
    (by rw [overHomotopy₂, reassoc_of% ι₁_overContract q q' g hg]
        simp only [overTriv₂, overTriv₀, Category.assoc])
    (by rw [overHomotopy₂, Category.assoc, incl_comp, overContract, lift_snd]) n

omit [Fibration q'] in
lemma inclRel_overQMap :
    inclRel R q ∂Δ[a] ≫ overQMap R q q' g hg = overPairMap R q' _ (overTriv₀_q' q q' g hg) := by
  rw [inclRel, overQMap, nPairMap_τ₃_comp]
  exact nPairMap_τ₃_congr R _ _ rfl

omit [Fibration q] in
lemma overFibQMap_inclRel :
    overFibQMap R q q' g hg ≫ inclRel R q' ∂Δ[a] =
      overPairMap R q' _ (overTriv₁_q' q q' g hg) := by
  rw [inclRel, overFibQMap, nPairMap_τ₃_comp]
  exact nPairMap_τ₃_congr R _ _ rfl

/-- **The trivialization comparisons are natural on homology** for a map of Kan fibrations over
`Δ[a]`. -/
lemma homologyMap_comparison_naturality_over :
    HomologicalComplex.homologyMap (swapRel R a _ ≫ inclRel R q ∂Δ[a]) n ≫
        HomologicalComplex.homologyMap (overQMap R q q' g hg) n =
      HomologicalComplex.homologyMap (relNormChainsMap R a (overFibMap q q' g hg)) n ≫
        HomologicalComplex.homologyMap (swapRel R a _ ≫ inclRel R q' ∂Δ[a]) n := by
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    Category.assoc, inclRel_overQMap, HomologicalComplex.homologyMap_comp,
    homologyMap_overPairMap₀₂ R q q' g hg, ← homologyMap_overPairMap₁₂ R q q' g hg,
    ← overFibQMap_inclRel,
    ← Category.assoc, ← swapRel_overFibQMap]
  simp only [HomologicalComplex.homologyMap_comp, Category.assoc]

end OverSimplex

/-! ### Maps of fibrations over a map of bases -/

variable {X X' Y Y' : SSet.{u}} (p : X ⟶ Y) (p' : X' ⟶ Y') (φ : X ⟶ X') (ψ : Y ⟶ Y')
  (hsq : φ ≫ p' = p ≫ ψ)

include hsq in
lemma app_comp_eq_base {n : SimplexCategoryᵒᵖ} (x : X.obj n) :
    p'.app n (φ.app n x) = ψ.app n (p.app n x) := by
  have := ConcreteCategory.congr_hom (NatTrans.congr_app hsq n) x
  simpa using this

omit [CommRing R] in
lemma charMap_app_base {a : ℕ} (σ : Y _⦋a⦌) :
    charMap (ψ.app _ σ) = charMap σ ≫ ψ := by
  ext n t
  change Y'.map _ (ψ.app _ σ) = ψ.app _ (Y.map _ σ)
  rw [sset_naturality_apply]

lemma vertex0_base {a : ℕ} (σ : Y _⦋a⦌) : vertex0 (ψ.app _ σ) = ψ.app _ (vertex0 σ) := by
  rw [vertex0, charMap_app_base]
  rfl

section Filtration

include hsq in
lemma hasAncestorLE_map_base (b : ℤ) {n : ℕ} (x : X _⦋n⦌) (hx : HasAncestorLE p b x) :
    HasAncestorLE p' b (φ.app _ x) := by
  obtain ⟨m, f, hf, y, hm, hy⟩ := hx
  obtain ⟨k, g, hg, z, hz⟩ := Y'.exists_nonDegenerate (ψ.app _ y.1)
  have hk : k ≤ m := SimplexCategory.len_le_of_epi g
  refine ⟨k, f ≫ g, epi_comp _ _, z, by omega, ?_⟩
  rw [app_comp_eq_base p p' φ ψ hsq, hy, sset_naturality_apply, hz, op_comp, Functor.map_comp_apply]

include hsq in
lemma map_mem_filtration_base (b : ℤ) (n : ℕ)
    (c : (X.normalizedChainComplex (ModuleCat.of R R)).X n) (hc : c ∈ filtration p R b n) :
    ((normalizedChainComplexMap φ (ModuleCat.of R R)).f n).hom c ∈ filtration p' R b n := by
  obtain ⟨d, rfl⟩ := hc
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, ← normalizedChainComplexMap_comp']
  exact mem_filtration_of_hasAncestorLE p' R _ b
    (fun m (z : (baseSkeleton p b : SSet.{u}) _⦋m⦌) => hasAncestorLE_map_base p p' φ ψ hsq b _
      ((mem_baseSkeleton_iff p b z.1).1 z.2)) n d

variable (a : ℕ)

/-- The chain map `F_a/F_{a-1}(X) ⟶ F_a/F_{a-1}(X')` induced by a map of fibrations over a map
of bases. -/
noncomputable def baseGrMap : grComplex p R a ⟶ grComplex p' R a where
  f n := ModuleCat.ofHom (Submodule.mapQ _ _
    (((normalizedChainComplexMap φ (ModuleCat.of R R)).f n).hom.restrict
      fun c hc => map_mem_filtration_base R p p' φ ψ hsq a n c hc)
    fun c hc => map_mem_filtration_base R p p' φ ψ hsq ((a : ℤ) - 1) n c.1 hc)
  comm' i j _ := by
    ext y
    obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    exact congrArg Submodule.Quotient.mk
      (Subtype.ext (hom_comm_apply (normalizedChainComplexMap φ (ModuleCat.of R R)) i j c).symm)

lemma baseGrMap_mk (n : ℕ) (c : (X.normalizedChainComplex (ModuleCat.of R R)).X n)
    (hc : c ∈ filtration p R a n) :
    ((baseGrMap R p p' φ ψ hsq a).f n).hom (Submodule.Quotient.mk ⟨c, hc⟩) =
      Submodule.Quotient.mk ⟨((normalizedChainComplexMap φ (ModuleCat.of R R)).f n).hom c,
        map_mem_filtration_base R p p' φ ψ hsq a n c hc⟩ := rfl

/-- The induced map `H_n(F_a/F_{a-1}(X)) ⟶ H_n(F_a/F_{a-1}(X'))`. -/
noncomputable def baseGrHomologyMap (n : ℕ) :
    HGr (baseFiltration p R) (a : ℤ) n →ₗ[R] HGr (baseFiltration p' R) (a : ℤ) n :=
  (homologyEquiv (baseFiltration p' R) (a : ℤ) ((a : ℤ) - 1) n).symm.toLinearMap ∘ₗ
    (HomologicalComplex.homologyMap (baseGrMap R p p' φ ψ hsq a) n).hom ∘ₗ
      (homologyEquiv (baseFiltration p R) (a : ℤ) ((a : ℤ) - 1) n).toLinearMap

end Filtration

/-! ### Cells -/

section Cells

variable {a : ℕ} (σ : Y _⦋a⦌)

/-- `P_σ ⟶ P'_{ψσ}`, `(x, t) ↦ (φ x, t)`. -/
noncomputable def baseCellMap : Cell p σ ⟶ Cell p' (ψ.app _ σ) :=
  Subcomplex.lift ((cellSub p σ).ι ≫ φ ▷ Δ[a]) (by
    rintro n _ ⟨z, rfl⟩
    change p'.app n (φ.app n z.1.1) = (charMap (ψ.app _ σ)).app n z.1.2
    rw [app_comp_eq_base p p' φ ψ hsq, charMap_app_base, NatTrans.comp_app,
      ConcreteCategory.comp_apply, ← z.2])

@[reassoc (attr := simp)]
lemma baseCellMap_cellX : baseCellMap p p' φ ψ hsq σ ≫ cellX p' _ = cellX p σ ≫ φ := rfl

@[reassoc (attr := simp)]
lemma baseCellMap_cellπ : baseCellMap p p' φ ψ hsq σ ≫ cellπ p' _ = cellπ p σ := rfl

/-- `N(P_σ)/N(P_{∂σ}) ⟶ N(P'_{ψσ})/N(P'_{∂ψσ})`. -/
noncomputable abbrev baseCellQMap : cellQ p R σ ⟶ cellQ p' R (ψ.app _ σ) :=
  overQMap R (cellπ p σ) (cellπ p' _) (baseCellMap p p' φ ψ hsq σ) (baseCellMap_cellπ p p' φ ψ hsq σ)

/-- `F_σ ⟶ F'_{ψσ}`. -/
noncomputable abbrev baseFibMap : (fib (cellπ p σ) : SSet.{u}) ⟶ (fib (cellπ p' (ψ.app _ σ)) : SSet.{u}) :=
  overFibMap (cellπ p σ) (cellπ p' _) (baseCellMap p p' φ ψ hsq σ) (baseCellMap_cellπ p p' φ ψ hsq σ)

/-- The map of vertex fibres `p⁻¹(σ(0)) ⟶ p'⁻¹(ψσ(0))` induced by `φ`. -/
noncomputable def baseFibreMap :
    (fibre p (vertex0 σ) : SSet.{u}) ⟶ (fibre p' (vertex0 (ψ.app _ σ)) : SSet.{u}) :=
  liftFibre (vertex0 (ψ.app _ σ)) ((fibre p (vertex0 σ)).ι ≫ φ) (by
    rw [Category.assoc, hsq, fibre_ι_comp_assoc, const_comp, vertex0_base])

@[reassoc (attr := simp)]
lemma baseFibreMap_ι :
    baseFibreMap p p' φ ψ hsq σ ≫ (fibre p' (vertex0 (ψ.app _ σ))).ι = (fibre p (vertex0 σ)).ι ≫ φ :=
  rfl

lemma cellFibreIso_naturality_base :
    (cellFibreIso p σ).hom ≫ baseFibreMap p p' φ ψ hsq σ =
      baseFibMap p p' φ ψ hsq σ ≫ (cellFibreIso p' (ψ.app _ σ)).hom := by
  rw [← cancel_mono (fibre p' (vertex0 (ψ.app _ σ))).ι, Category.assoc, Category.assoc,
    baseFibreMap_ι, cellFibreIso_hom_ι, cellFibreIso_hom_ι_assoc, overFibMap_ι_assoc,
    baseCellMap_cellX]

lemma cellQToGr_baseGrMap :
    cellQToGr p R σ ≫ baseGrMap R p p' φ ψ hsq a =
      baseCellQMap R p p' φ ψ hsq σ ≫ cellQToGr p' R (ψ.app _ σ) := by
  rw [← cancel_epi (nPairSC R (cellBd p σ).ι).g, nPairSC_g_cellQToGr_assoc, baseCellQMap, overQMap,
    π_nPairMap_τ₃_assoc, nPairSC_g_cellQToGr]
  ext n c
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.comp_apply,
    ModuleCat.comp_apply, cellToGr_apply, baseGrMap_mk, cellToGr_apply]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change ((normalizedChainComplexMap φ (ModuleCat.of R R)).f n).hom
      (((normalizedChainComplexMap (cellX p σ) (ModuleCat.of R R)).f n).hom c) =
    ((normalizedChainComplexMap (cellX p' _) (ModuleCat.of R R)).f n).hom
      (((normalizedChainComplexMap (baseCellMap p p' φ ψ hsq σ) (ModuleCat.of R R)).f n).hom c)
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
    ← HomologicalComplex.comp_f, ← normalizedChainComplexMap_comp',
    ← normalizedChainComplexMap_comp', baseCellMap_cellX]

include hsq in
/-- If `ψσ` is degenerate, every simplex of `P_σ` maps to a simplex of `X'` over a base simplex of
ancestor dimension `< a`. -/
lemma hasAncestorLE_of_degenerate_base (hdeg : ψ.app _ σ ∉ Y'.nonDegenerate a) {n : ℕ}
    (z : (Cell p σ) _⦋n⦌) : HasAncestorLE p' ((a : ℤ) - 1) (φ.app _ z.1.1) := by
  rw [hasAncestorLE_iff_mem_skeleton, app_comp_eq_base p p' φ ψ hsq, cell_prop, charMap_app,
    sset_naturality_apply]
  rw [← mem_degenerate_iff_notMem_nonDegenerate, mem_degenerate_iff] at hdeg
  obtain ⟨m, hm, f, hf, y, hy⟩ := hdeg
  obtain ⟨k, g, hg, v, hv⟩ := Y'.exists_nonDegenerate y
  have hk : k ≤ m := SimplexCategory.len_le_of_epi g
  refine mem_skeleton_of_eq_map ((stdSimplex.objEquiv z.1.2) ≫ f ≫ g) v.1 ?_ (by omega)
  rw [← hy, hv, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
    Category.assoc]

lemma cellQToGr_baseGrMap_eq_zero (hdeg : ψ.app _ σ ∉ Y'.nonDegenerate a) :
    cellQToGr p R σ ≫ baseGrMap R p p' φ ψ hsq a = 0 := by
  rw [← cancel_epi (nPairSC R (cellBd p σ).ι).g, nPairSC_g_cellQToGr_assoc, comp_zero]
  ext n c
  rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, cellToGr_apply, baseGrMap_mk]
  change _ = (0 : RelQ (baseFiltration p' R) _ _ n)
  rw [Submodule.Quotient.mk_eq_zero]
  change ((normalizedChainComplexMap φ (ModuleCat.of R R)).f n).hom
      (((normalizedChainComplexMap (cellX p σ) (ModuleCat.of R R)).f n).hom c) ∈
    filtration p' R ((a : ℤ) - 1) n
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, ← normalizedChainComplexMap_comp']
  exact mem_filtration_of_hasAncestorLE p' R _ _
    (fun _ z => hasAncestorLE_of_degenerate_base p p' φ ψ hsq σ hdeg z) n c

variable [Fibration p] [Fibration p']

/-- **Naturality of the cell computation along a map of bases.** -/
theorem cellHomologyIso_naturality_base (b : ℕ) :
    HomologicalComplex.homologyMap (baseCellQMap R p p' φ ψ hsq σ) (a + b) ≫
        (cellHomologyIso R p' (ψ.app _ σ) b).hom =
      (cellHomologyIso R p σ b).hom ≫ HomologicalComplex.homologyMap
        (normalizedChainComplexMap (baseFibreMap p p' φ ψ hsq σ) (ModuleCat.of R R)) b := by
  have key : HomologicalComplex.homologyMap (cellComparison R p σ) (a + b) ≫
        HomologicalComplex.homologyMap (baseCellQMap R p p' φ ψ hsq σ) (a + b) =
      HomologicalComplex.homologyMap (relNormChainsMap R a (baseFibMap p p' φ ψ hsq σ)) (a + b) ≫
        HomologicalComplex.homologyMap (cellComparison R p' (ψ.app _ σ)) (a + b) :=
    homologyMap_comparison_naturality_over R (cellπ p σ) (cellπ p' _) (baseCellMap p p' φ ψ hsq σ)
      (baseCellMap_cellπ p p' φ ψ hsq σ) (a + b)
  have k2 : HomologicalComplex.homologyMap (baseCellQMap R p p' φ ψ hsq σ) (a + b) ≫
      (qisoHomologyIso _ (quasiIso_cellComparison R p' (ψ.app _ σ)) (a + b)).inv =
      (qisoHomologyIso _ (quasiIso_cellComparison R p σ) (a + b)).inv ≫
        HomologicalComplex.homologyMap (relNormChainsMap R a (baseFibMap p p' φ ψ hsq σ)) (a + b) := by
    rw [Iso.comp_inv_eq, Category.assoc, qisoHomologyIso_hom, ← key, Iso.eq_inv_comp,
      qisoHomologyIso_hom]
  have k3 : HomologicalComplex.homologyMap
      (normalizedChainComplexMap (baseFibMap p p' φ ψ hsq σ) (ModuleCat.of R R)) b ≫
        (cellFibreHomologyIso R p' (ψ.app _ σ) b).hom =
      (cellFibreHomologyIso R p σ b).hom ≫ HomologicalComplex.homologyMap
        (normalizedChainComplexMap (baseFibreMap p p' φ ψ hsq σ) (ModuleCat.of R R)) b := by
    change _ ≫ HomologicalComplex.homologyMap (normalizedChainComplexMap
      (cellFibreIso p' (ψ.app _ σ)).hom (ModuleCat.of R R)) b =
      HomologicalComplex.homologyMap (normalizedChainComplexMap
        (cellFibreIso p σ).hom (ModuleCat.of R R)) b ≫ _
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      ← normalizedChainComplexMap_comp', ← normalizedChainComplexMap_comp',
      cellFibreIso_naturality_base]
  simp only [cellHomologyIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% k2, ← k3,
    reassoc_of% (relSimplexProdShuffleHomology_naturality R a (baseFibMap p p' φ ψ hsq σ) b)]

end Cells

/-! ### The map of direct sums and naturality -/

section Natural

variable {a : ℕ}

open Classical in
/-- **The map of direct sums induced by a map of Kan fibrations over a map of bases**: the summand
at `σ ∈ Y_a^nd` goes to the summand at `ψσ` by `H_b` of the vertex-fibre map
`p⁻¹(σ(0)) ⟶ p'⁻¹(ψσ(0))` when `ψσ` is nondegenerate, and to zero when `ψσ` is degenerate. -/
noncomputable def baseMapSum (b : ℕ) :
    (DirectSum (Y.nonDegenerate a) fun σ =>
      ((fibre p (vertex0 σ.1) : SSet.{u}).normalizedChainComplex (ModuleCat.of R R)).homology b)
      →ₗ[R] DirectSum (Y'.nonDegenerate a) fun σ' =>
        ((fibre p' (vertex0 σ'.1) : SSet.{u}).normalizedChainComplex (ModuleCat.of R R)).homology
          b :=
  DirectSum.toModule R _ _ fun σ =>
    if h : ψ.app _ σ.1 ∈ Y'.nonDegenerate a then
      DirectSum.lof R (Y'.nonDegenerate a) (fun σ' =>
        ((fibre p' (vertex0 σ'.1) : SSet.{u}).normalizedChainComplex
          (ModuleCat.of R R)).homology b) ⟨ψ.app _ σ.1, h⟩ ∘ₗ
        (HomologicalComplex.homologyMap (normalizedChainComplexMap (baseFibreMap p p' φ ψ hsq σ.1)
          (ModuleCat.of R R)) b).hom
    else 0

open Classical in
lemma baseMapSum_lof_of_nonDegenerate (b : ℕ) (σ : Y.nonDegenerate a)
    (h : ((fibre p (vertex0 σ.1) : SSet.{u}).normalizedChainComplex
      (ModuleCat.of R R)).homology b) (hnd : ψ.app _ σ.1 ∈ Y'.nonDegenerate a) :
    baseMapSum R p p' φ ψ hsq b (DirectSum.lof R _ _ σ h) =
      DirectSum.lof R (Y'.nonDegenerate a) (fun σ' =>
        ((fibre p' (vertex0 σ'.1) : SSet.{u}).normalizedChainComplex
          (ModuleCat.of R R)).homology b) ⟨ψ.app _ σ.1, hnd⟩
        ((HomologicalComplex.homologyMap (normalizedChainComplexMap (baseFibreMap p p' φ ψ hsq σ.1)
          (ModuleCat.of R R)) b).hom h) := by
  rw [baseMapSum, DirectSum.toModule_lof]
  simp only [hnd, ↓reduceDIte, LinearMap.comp_apply]

open Classical in
lemma baseMapSum_lof_of_degenerate (b : ℕ) (σ : Y.nonDegenerate a)
    (h : ((fibre p (vertex0 σ.1) : SSet.{u}).normalizedChainComplex
      (ModuleCat.of R R)).homology b) (hdeg : ψ.app _ σ.1 ∉ Y'.nonDegenerate a) :
    baseMapSum R p p' φ ψ hsq b (DirectSum.lof R _ _ σ h) = 0 := by
  rw [baseMapSum, DirectSum.toModule_lof]
  simp only [hdeg, ↓reduceDIte, LinearMap.zero_apply]

lemma baseGrHomologyMap_homologyEquiv_symm (n : ℕ) (σ : Y _⦋a⦌) (x : (cellQ p R σ).homology n) :
    baseGrHomologyMap R p p' φ ψ hsq a n
        ((homologyEquiv (baseFiltration p R) (a : ℤ) ((a : ℤ) - 1) n).symm
          ((HomologicalComplex.homologyMap (cellQToGr p R σ) n).hom x)) =
      (homologyEquiv (baseFiltration p' R) (a : ℤ) ((a : ℤ) - 1) n).symm
        ((HomologicalComplex.homologyMap (cellQToGr p R σ ≫ baseGrMap R p p' φ ψ hsq a) n).hom x) := by
  change (homologyEquiv (baseFiltration p' R) (a : ℤ) ((a : ℤ) - 1) n).symm
      ((HomologicalComplex.homologyMap (baseGrMap R p p' φ ψ hsq a) n).hom
        ((homologyEquiv (baseFiltration p R) (a : ℤ) ((a : ℤ) - 1) n)
          ((homologyEquiv (baseFiltration p R) (a : ℤ) ((a : ℤ) - 1) n).symm _))) = _
  rw [LinearEquiv.apply_symm_apply, HomologicalComplex.homologyMap_comp, ModuleCat.comp_apply]

lemma baseGrHomologyMap_cellQToGr_eq_zero (σ : Y _⦋a⦌) (hdeg : ψ.app _ σ ∉ Y'.nonDegenerate a)
    (n : ℕ) (x : (cellQ p R σ).homology n) :
    baseGrHomologyMap R p p' φ ψ hsq a n
        ((homologyEquiv (baseFiltration p R) (a : ℤ) ((a : ℤ) - 1) n).symm
          ((HomologicalComplex.homologyMap (cellQToGr p R σ) n).hom x)) = 0 := by
  rw [baseGrHomologyMap_homologyEquiv_symm, cellQToGr_baseGrMap_eq_zero R p p' φ ψ hsq σ hdeg,
    HomologicalComplex.homologyMap_zero, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]
  rfl

variable [Fibration p] [Fibration p']

open Classical in
/-- **Naturality of `gradedHomologyEquiv` along a map of bases**, on the summands. -/
theorem gradedHomologyEquiv_symm_lof_naturality_base (b : ℕ) (σ : Y.nonDegenerate a)
    (h : ((fibre p (vertex0 σ.1) : SSet.{u}).normalizedChainComplex
      (ModuleCat.of R R)).homology b) :
    baseGrHomologyMap R p p' φ ψ hsq a (a + b) ((gradedHomologyEquiv p R a b).symm
        (DirectSum.lof R _ _ σ h)) =
      (gradedHomologyEquiv p' R a b).symm (baseMapSum R p p' φ ψ hsq b (DirectSum.lof R _ _ σ h)) := by
  by_cases hnd : ψ.app _ σ.1 ∈ Y'.nonDegenerate a
  · rw [gradedHomologyEquiv_symm_lof, baseGrHomologyMap_homologyEquiv_symm,
      baseMapSum_lof_of_nonDegenerate R p p' φ ψ hsq b σ h hnd, gradedHomologyEquiv_symm_lof]
    congr 1
    rw [cellQToGr_baseGrMap, HomologicalComplex.homologyMap_comp, ModuleCat.comp_apply]
    congr 1
    have e := cellHomologyIso_naturality_base R p p' φ ψ hsq σ.1 b
    have e2 : (cellHomologyIso R p σ.1 b).inv ≫
        HomologicalComplex.homologyMap (baseCellQMap R p p' φ ψ hsq σ.1) (a + b) =
        HomologicalComplex.homologyMap (normalizedChainComplexMap (baseFibreMap p p' φ ψ hsq σ.1)
          (ModuleCat.of R R)) b ≫ (cellHomologyIso R p' (ψ.app _ σ.1) b).inv := by
      rw [Iso.eq_comp_inv, Category.assoc, e, Iso.inv_hom_id_assoc]
    rw [← ModuleCat.comp_apply, e2, ModuleCat.comp_apply]
  · rw [gradedHomologyEquiv_symm_lof (p := p) (R := R) a b σ h]
    refine (baseGrHomologyMap_cellQToGr_eq_zero R p p' φ ψ hsq σ.1 hnd _ _).trans ?_
    rw [baseMapSum_lof_of_degenerate R p p' φ ψ hsq b σ h hnd]
    exact ((gradedHomologyEquiv p' R a b).symm.map_zero).symm

open Classical in
/-- **`simplicial-fibration-graded-homology`, naturality along maps of bases**: for Kan fibrations
`p : X ⟶ Y`, `p' : X' ⟶ Y'` and a commutative square `φ ≫ p' = p ≫ ψ`, the identifications
`H_{a+b}(F_a/F_{a-1}) ≃ ⨁_{σ ∈ Y_a^nd} H_b(p⁻¹(σ(0)))` intertwine the map induced by `φ` on the
graded pieces with `baseMapSum`: the summand `σ` goes to the summand `ψσ` by the vertex-fibre map
when `ψσ` is nondegenerate, and to zero otherwise. -/
theorem gradedHomologyEquiv_naturality_base (b : ℕ) :
    (gradedHomologyEquiv p' R a b).toLinearMap ∘ₗ baseGrHomologyMap R p p' φ ψ hsq a (a + b) =
      baseMapSum R p p' φ ψ hsq b ∘ₗ (gradedHomologyEquiv p R a b).toLinearMap := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨v, rfl⟩ := (gradedHomologyEquiv p R a b).symm.surjective y
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.apply_symm_apply]
  induction v using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, LinearEquiv.map_zero, map_zero]
  | of σ h =>
    rw [← DirectSum.lof_eq_of R, gradedHomologyEquiv_symm_lof_naturality_base,
      LinearEquiv.apply_symm_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

end Natural

end SimplicialModel

end StableAdams.ArithmeticFractureSquare
