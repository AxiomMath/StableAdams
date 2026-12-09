module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.GradedHomology.BaseNaturality
public import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.TwistedChains
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The comparison on a face of a cell

* `homologyMap_overPairMap_eq_vertex`: for a Kan fibration `q' : P' ⟶ Δ[a]` and **any** map
  `ψ : F × Δ[a] ⟶ P'` over `Δ[a]`, the induced map of normalized relative chains is, on homology,
  the one of `(ψ₀ × Δ[a]) ≫ incl'`, where `ψ₀ : F ⟶ q'⁻¹(0)` is the restriction of `ψ` to
  `F × {0}` (`overVertex`): homotopies over `Δ[a]` through `ψ ≫ rp' ≫ incl'` and the contraction
  of `Δ[a]` onto `0`;
* `homologyMap_swapRel_overPairMap`: hence on homology `ψ_*` (precomposed with the swap) is
  `(ψ₀)_*` followed by the trivialization comparison of `q'`;
* for `σ ∈ Y_{n+1}` and a face `i`, `faceLift p σ i : F_σ × Δ[n] ⟶ P_{δᵢ σ}` lifts the restriction
  of the trivialization of `P_σ` to the face, and `faceFibreMap p σ i : p⁻¹(σ(0)) ⟶ p⁻¹((δᵢσ)(0))`
  is its restriction over the initial vertex;
* `nH_faceFibreMap`: **on homology `faceFibreMap p σ i` is the face coefficient `cᵢ`**, the
  transport inside `σ` from the vertex `0` to the vertex `δᵢ(0)`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial
  HomotopicalAlgebra Opposite

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace SimplicialModel

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialFiltration

variable (R : Type u) [CommRing R]

/-! ### Normalized versus unnormalized homology of maps -/

/-- Maps with the same simplicial homology have the same normalized homology. -/
lemma nH_eq_of_homologyMap_eq (b : ℕ) {Z W : SSet.{u}} {f g : Z ⟶ W}
    (h : SSet.homologyMap f (ModuleCat.of R R) b = SSet.homologyMap g (ModuleCat.of R R) b) :
    nH R b f = nH R b g := by
  have hZ : IsIso (HomologicalComplex.homologyMap (Z.toNormalizedChainComplex (ModuleCat.of R R)) b) :=
    (quasiIsoAt_iff_isIso_homologyMap _ b).1 inferInstance
  have e : ∀ k : Z ⟶ W, HomologicalComplex.homologyMap
      (Z.toNormalizedChainComplex (ModuleCat.of R R)) b ≫ nH R b k =
      SSet.homologyMap k (ModuleCat.of R R) b ≫
        HomologicalComplex.homologyMap (W.toNormalizedChainComplex (ModuleCat.of R R)) b := by
    intro k
    rw [nH, ← HomologicalComplex.homologyMap_comp, SSet.homologyMap,
      ← HomologicalComplex.homologyMap_comp, toNormalizedChainComplex_normalizedChainComplexMap]
  rw [← cancel_epi (HomologicalComplex.homologyMap
    (Z.toNormalizedChainComplex (ModuleCat.of R R)) b), e, e, h]

/-! ### Maps over `Δ[a]` from a product -/

section Over

variable {P' : SSet.{u}} {a : ℕ} (q' : P' ⟶ Δ[a]) [Fibration q'] {F : SSet.{u}}
  (ψ : F ⊗ Δ[a] ⟶ P') (hψ : ψ ≫ q' = snd _ _)

/-- The restriction `ψ₀ : F ⟶ q'⁻¹(0)` of a map over `Δ[a]` to `F × {0}`. -/
noncomputable def overVertex : F ⟶ (fib q' : SSet.{u}) :=
  vtx F a (v0 a) ≫ ψ ≫ rp q' ≫ fst _ _

include hψ in
lemma overVertex_ι : overVertex q' ψ ≫ (fib q').ι = vtx F a (v0 a) ≫ ψ := by
  have h : (vtx F a (v0 a) ≫ ψ) ≫ q' = SSet.const (v0 a) := by
    rw [Category.assoc, hψ, vtx_snd]
  have e : vtx F a (v0 a) ≫ ψ = liftFibre (v0 a) _ h ≫ (fib q').ι := (liftFibre_ι _ _ h).symm
  rw [overVertex, rp_fst, ← Category.assoc, e, Category.assoc (liftFibre _ _ h), ι_retr,
    Category.comp_id]

omit hψ in
lemma overVertex_triv_q' : (overVertex q' ψ ▷ Δ[a] ≫ incl q') ≫ q' = snd _ _ := by
  rw [Category.assoc, incl_comp, whiskerRight_snd]

include hψ in
lemma overRpIncl_q' : (ψ ≫ rp q' ≫ incl q') ≫ q' = snd _ _ := by
  simp only [Category.assoc, incl_comp, rp_snd, hψ]

/-- **A map over `Δ[a]` is determined on relative homology by its restriction over `0`.** -/
lemma homologyMap_overPairMap_eq_vertex (n : ℕ) :
    HomologicalComplex.homologyMap (overPairMap R q' ψ hψ) n =
      HomologicalComplex.homologyMap
        (overPairMap R q' (overVertex q' ψ ▷ Δ[a] ≫ incl q') (overVertex_triv_q' q' ψ)) n := by
  have h₁ := homologyMap_nPairMap_eq_of_homotopy_over R (snd _ _) q' ∂Δ[a]
    (overRpIncl_q' q' ψ hψ) hψ (ψ ▷ Δ[1] ≫ (homotopyRpIncl q').h)
    (by rw [ι₀_comp_assoc, (homotopyRpIncl q').h₀])
    (by rw [ι₁_comp_assoc, (homotopyRpIncl q').h₁, Category.comp_id])
    (by rw [Category.assoc, homotopyRpIncl_h_comp, whiskerRight_fst_assoc, hψ]) n
  have k₀ : ι₀ ≫ lift (contractFib F a ≫ ψ ≫ rp q' ≫ fst _ _) (fst _ _ ≫ snd _ _) =
      overVertex q' ψ ▷ Δ[a] := by
    ext : 1
    · rw [Category.assoc, lift_fst, reassoc_of% ι₀_contractFib, whiskerRight_fst]
      rfl
    · rw [Category.assoc, lift_snd, ι₀_fst_assoc, whiskerRight_snd]
  have k₁ : ι₁ ≫ lift (contractFib F a ≫ ψ ≫ rp q' ≫ fst _ _) (fst _ _ ≫ snd _ _) =
      ψ ≫ rp q' := by
    ext : 1
    · rw [Category.assoc, lift_fst, reassoc_of% ι₁_contractFib]
      simp only [Category.assoc]
    · rw [Category.assoc, lift_snd, ι₁_fst_assoc, Category.assoc, rp_snd, hψ]
  have h₂ := homologyMap_nPairMap_eq_of_homotopy_over R (snd _ _) q' ∂Δ[a]
    (overVertex_triv_q' q' ψ) (overRpIncl_q' q' ψ hψ)
    (lift (contractFib F a ≫ ψ ≫ rp q' ≫ fst _ _) (fst _ _ ≫ snd _ _) ≫ incl q')
    (by rw [reassoc_of% k₀]) (by rw [reassoc_of% k₁])
    (by rw [Category.assoc, incl_comp, lift_snd]) n
  exact h₁.symm.trans h₂.symm

/-- `N(F × Δ[a])/N(F × ∂Δ[a]) ⟶ N(F' × Δ[a])/N(F' × ∂Δ[a])` for any `h : F ⟶ F'`. -/
noncomputable def fibQMapGen {F F' : SSet.{u}} (h : F ⟶ F') :
    nRel R (fibBd a F).ι ⟶ nRel R (fibBd a F').ι :=
  (nPairMap (R := R) (fibBd a _).ι (fibBd a _).ι
    (restrictHom (h ▷ Δ[a]) _ _
      (preimage_preimage_of_comp _ _ _ (whiskerRight_snd _ _) ∂Δ[a]).ge)
    (h ▷ Δ[a]) (restrictHom_ι _ _ _ _)).τ₃

omit [Fibration q'] in
lemma swapRel_fibQMapGen {F F' : SSet.{u}} (h : F ⟶ F') :
    swapRel R a _ ≫ fibQMapGen R (a := a) h = relNormChainsMap R a h ≫ swapRel R a _ := by
  have e : relNormChainsMap R a h =
      (nPairMap (R := R) (prodBd a _) (prodBd a _) ((∂Δ[a] : SSet.{u}) ◁ h)
        ((Δ[a] : SSet.{u}) ◁ h) (prodBd_naturality a _).symm).τ₃ := rfl
  rw [e, swapRel, swapRel, fibQMapGen, nPairMap_τ₃_comp, nPairMap_τ₃_comp]
  exact nPairMap_τ₃_congr R _ _ (BraidedCategory.braiding_naturality_right _ _).symm

lemma fibQMapGen_inclRel {F : SSet.{u}} (h : F ⟶ (fib q' : SSet.{u})) (hh) :
    fibQMapGen R (a := a) h ≫ inclRel R q' ∂Δ[a] = overPairMap R q' (h ▷ Δ[a] ≫ incl q') hh := by
  rw [inclRel, fibQMapGen, nPairMap_τ₃_comp]
  exact nPairMap_τ₃_congr R _ _ rfl

/-- **On homology, the comparison induced by `ψ` factors through `ψ₀`**:
`H(swap ≫ ψ_*) = H((ψ₀)_*) ≫ H(swap ≫ incl'_*)`. -/
lemma homologyMap_swapRel_overPairMap (n : ℕ) :
    HomologicalComplex.homologyMap (swapRel R a F ≫ overPairMap R q' ψ hψ) n =
      HomologicalComplex.homologyMap (relNormChainsMap R a (overVertex q' ψ)) n ≫
        HomologicalComplex.homologyMap (swapRel R a _ ≫ inclRel R q' ∂Δ[a]) n := by
  rw [HomologicalComplex.homologyMap_comp, homologyMap_overPairMap_eq_vertex R q' ψ hψ,
    ← fibQMapGen_inclRel R q' _ (overVertex_triv_q' q' ψ), ← HomologicalComplex.homologyMap_comp,
    ← Category.assoc, swapRel_fibQMapGen]
  simp only [HomologicalComplex.homologyMap_comp, Category.assoc]

end Over

/-! ### The faces of a cell -/

section Face

variable {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p] {n : ℕ} (σ : Y _⦋n + 1⦌) (i : Fin (n + 2))

/-- The restriction of the trivialization of `P_σ` to the face `i`, as a map
`F_σ × Δ[n] ⟶ P_{δᵢ σ}` over `Δ[n]`: `(f, t) ↦ (incl(f, δᵢ t), t)`. -/
noncomputable def faceLift :
    (fib (cellπ p σ) : SSet.{u}) ⊗ Δ[n] ⟶ Cell p (Y.map (SimplexCategory.δ i).op σ) :=
  (cellIsPullback p (Y.map (SimplexCategory.δ i).op σ)).lift
    (((fib (cellπ p σ) : SSet.{u}) ◁ SSet.stdSimplex.δ i) ≫ incl (cellπ p σ) ≫ cellX p σ)
    (snd _ _) (by
      rw [Category.assoc, Category.assoc, cell_w, ← Category.assoc (incl _), incl_comp,
        whiskerLeft_snd_assoc]
      exact (congrArg (snd _ _ ≫ ·) (charMap_map σ (SimplexCategory.δ i))).symm)

@[reassoc (attr := simp)]
lemma faceLift_cellX : faceLift p σ i ≫ cellX p (Y.map (SimplexCategory.δ i).op σ) =
    ((fib (cellπ p σ) : SSet.{u}) ◁ SSet.stdSimplex.δ i) ≫ incl (cellπ p σ) ≫ cellX p σ :=
  (cellIsPullback p _).lift_fst _ _ _

@[reassoc (attr := simp)]
lemma faceLift_cellπ : faceLift p σ i ≫ cellπ p (Y.map (SimplexCategory.δ i).op σ) = snd _ _ :=
  (cellIsPullback p _).lift_snd _ _ _

lemma faceLift_cellPull :
    faceLift p σ i ≫ cellPull p σ (SimplexCategory.δ i) =
      ((fib (cellπ p σ) : SSet.{u}) ◁ SSet.stdSimplex.δ i) ≫ incl (cellπ p σ) := by
  refine cell_hom_ext p σ ?_ ?_
  · rw [Category.assoc, cellPull_cellX]
    exact faceLift_cellX p σ i
  · rw [Category.assoc, cellPull_cellπ, faceLift_cellπ_assoc, Category.assoc, incl_comp,
      whiskerLeft_snd]
    rfl

/-- The face map of vertex fibres `p⁻¹(σ(0)) ⟶ p⁻¹((δᵢ σ)(0))` obtained from the
trivialization of `P_σ` over the vertex `δᵢ(0)`. -/
noncomputable def faceFibreMap :
    (fibre p (vertex0 σ) : SSet.{u}) ⟶ (fibre p (vertex0 (Y.map (SimplexCategory.δ i).op σ)) : SSet.{u}) :=
  (cellFibreIso p σ).inv ≫ overVertex (cellπ p (Y.map (SimplexCategory.δ i).op σ)) (faceLift p σ i) ≫
    (cellFibreIso p (Y.map (SimplexCategory.δ i).op σ)).hom

omit [Fibration p] in
@[reassoc]
lemma cellFibreIso_hom_fibreToCellAt {m : ℕ} (τ : Y _⦋m⦌) :
    (cellFibreIso p τ).hom ≫ fibreToCellAt p τ (v0 m) (vertex0 τ) rfl = (fib (cellπ p τ)).ι := by
  refine cell_hom_ext p τ ?_ ?_
  · rw [Category.assoc, fibreToCellAt_cellX, cellFibreIso_hom_ι]
  · rw [Category.assoc, fibreToCellAt_cellπ, comp_const, fibre_ι_comp]

omit [Fibration p] in
lemma cellFibreIso_inv_ι {m : ℕ} (τ : Y _⦋m⦌) :
    (cellFibreIso p τ).inv ≫ (fib (cellπ p τ)).ι = fibreToCellAt p τ (v0 m) (vertex0 τ) rfl := by
  rw [← cellFibreIso_hom_fibreToCellAt, Iso.inv_hom_id_assoc]

lemma vtx_whiskerLeft_δ (F : SSet.{u}) :
    vtx F n (v0 n) ≫ (F ◁ SSet.stdSimplex.δ i) =
      vtx F (n + 1) ((SSet.stdSimplex.map (SimplexCategory.δ i)).app _ (v0 n)) := by
  ext : 1
  · rw [Category.assoc, whiskerLeft_fst, vtx_fst, vtx_fst]
  · rw [Category.assoc, whiskerLeft_snd, vtx_snd_assoc, vtx_snd, const_comp]
    rfl

/-- The face fibre map followed by the vertex inclusion into `P_σ`. -/
lemma faceFibreMap_fibreToCellAt :
    faceFibreMap p σ i ≫ fibreToCellAt p σ ((SSet.stdSimplex.map (SimplexCategory.δ i)).app _ (v0 n))
        (vertex0 (Y.map (SimplexCategory.δ i).op σ)) (vertex0_map σ (SimplexCategory.δ i)) =
      (cellFibreIso p σ).inv ≫ vertexIncl (cellπ p σ)
        ((SSet.stdSimplex.map (SimplexCategory.δ i)).app _ (v0 n)) ≫ incl (cellπ p σ) := by
  have e1 : (cellFibreIso p (Y.map (SimplexCategory.δ i).op σ)).hom ≫ fibreToCellAt p σ
      ((SSet.stdSimplex.map (SimplexCategory.δ i)).app _ (v0 n)) (vertex0 (Y.map (SimplexCategory.δ i).op σ))
      (vertex0_map σ (SimplexCategory.δ i)) =
      (fib (cellπ p (Y.map (SimplexCategory.δ i).op σ))).ι ≫ cellPull p σ (SimplexCategory.δ i) := by
    rw [← cellFibreIso_hom_fibreToCellAt_assoc]
    congr 1
    exact (fibreToCellAt_cellPull p σ _ (SimplexCategory.δ i) (v0 n) rfl).symm
  rw [faceFibreMap, Category.assoc, Category.assoc, e1,
    reassoc_of% overVertex_ι (cellπ p (Y.map (SimplexCategory.δ i).op σ)) (faceLift p σ i) (faceLift_cellπ p σ i),
    faceLift_cellPull, ← Category.assoc (vtx _ n _), vtx_whiskerLeft_δ, vertexIncl_eq_vtx]

/-- **On normalized homology the face fibre map is the face coefficient `cᵢ`.** -/
theorem nH_faceFibreMap (b : ℕ) : nH R b (faceFibreMap p σ i) = (faceCoef R b p σ i).hom := by
  refine eq_simplexTransport_hom R b p σ _ _ _ _ rfl (vertex0_map σ (SimplexCategory.δ i)) _ ?_
  rw [← nH_comp]
  apply nH_eq_of_homologyMap_eq
  rw [faceFibreMap_fibreToCellAt, SSet.homologyMap_comp, homologyMap_vertexIncl_incl,
    ← SSet.homologyMap_comp, cellFibreIso_inv_ι]

end Face

end SimplicialModel

end StableAdams.ArithmeticFractureSquare
