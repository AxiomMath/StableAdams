module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.CellPullback
public import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.NormalizedChains.RelativePair
import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.SimplexTrivialization.Homology
import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.RelativeSimplexProduct.Homology
import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Basic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The local system of fibre homologies of a Kan fibration

For a Kan fibration `p : X ⟶ Y`, a commutative ring `R` and `b : ℕ`, write
`H_b(F) = H_b(N(F; R))` for the normalized homology. For an `a`-simplex `σ` of `Y` with cell
pullback `P_σ = σ̂^* X` (`Cell p σ`) and a vertex `j` of `Δ[a]` with `σ̂(j) = y`, the inclusion
`ι_j : p⁻¹(y) ⟶ P_σ`, `x ↦ (x, j)`, is a homology isomorphism (simplex trivialization,
`isIso_nH_fibreToCellAt`). Hence

* `simplexTransport p R b σ j k y y' hy hy' = (ι_k)_*⁻¹ (ι_j)_* : H_b(p⁻¹ y) ≅ H_b(p⁻¹ y')`;
* `edgeTransport' p R b e y₀ y₁ h₀ h₁` for an edge `e` with `δ₁ e = y₀`, `δ₀ e = y₁`, and
  `edgeTransport p R b e : H_b(p⁻¹(δ₁ e)) ≅ H_b(p⁻¹(δ₀ e))`;
* `simplexTransport_trans`, `simplexTransport_refl`: cancellation inside one cell;
* `simplexTransport_pull`: compatibility with pulling back along `f : ⦋m⦌ ⟶ ⦋a⦌`, through the
  map of cell pullbacks `P_{f^*σ} ⟶ P_σ`;
* `edgeTransport'_degenerate`: the transport along `s₀ y` is the identity;
* `edgeTransport_comp`: for a two-simplex `τ`, `T_{δ₁ τ} = T_{δ₂ τ} ≫ T_{δ₀ τ}`;
* `simplexTransport_naturality`, `edgeTransport_naturality`: naturality in maps of Kan fibrations
  `φ : X ⟶ X'` over base maps `g : Y ⟶ Y'` (`φ ≫ p' = p ≫ g`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial
  HomotopicalAlgebra Opposite

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace SimplicialModel

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialFiltration

variable (R : Type u) [CommRing R] (b : ℕ)

/-! ### Normalized homology notation -/

/-- The normalized homology `H_b(N(Z; R))`. -/
noncomputable abbrev NH (Z : SSet.{u}) : ModuleCat.{u} R :=
  (Z.normalizedChainComplex (ModuleCat.of R R)).homology b

/-- The map induced on normalized homology. -/
noncomputable abbrev nH {Z W : SSet.{u}} (f : Z ⟶ W) : NH R b Z ⟶ NH R b W :=
  HomologicalComplex.homologyMap (normalizedChainComplexMap f (ModuleCat.of R R)) b

lemma nH_comp {Z W V : SSet.{u}} (f : Z ⟶ W) (g : W ⟶ V) :
    nH R b (f ≫ g) = nH R b f ≫ nH R b g := by
  rw [nH, normalizedChainComplexMap_comp', HomologicalComplex.homologyMap_comp]

lemma nH_id (Z : SSet.{u}) : nH R b (𝟙 Z) = 𝟙 _ := by
  have : normalizedChainComplexMap (𝟙 Z) (ModuleCat.of R R) = 𝟙 _ :=
    (normalizedChainComplexFunctorObj (ModuleCat.of R R)).map_id Z
  rw [nH, this, HomologicalComplex.homologyMap_id]

/-- A map inducing isomorphisms on simplicial homology induces isomorphisms on normalized
homology. -/
lemma isIso_nH_of_isIso_homologyMap {Z W : SSet.{u}} (f : Z ⟶ W)
    (h : ∀ n, IsIso (SSet.homologyMap f (ModuleCat.of R R) n)) : IsIso (nH R b f) := by
  have := quasiIso_normalizedChainComplexMap R f h
  exact (quasiIsoAt_iff_isIso_homologyMap _ b).1 inferInstance

lemma isIso_homologyMap_of_isIso {Z W : SSet.{u}} (f : Z ⟶ W) [IsIso f] (n : ℕ) :
    IsIso (SSet.homologyMap f (ModuleCat.of R R) n) :=
  ⟨SSet.homologyMap (inv f) (ModuleCat.of R R) n,
    by rw [← SSet.homologyMap_comp, IsIso.hom_inv_id, SSet.homologyMap_id],
    by rw [← SSet.homologyMap_comp, IsIso.inv_hom_id, SSet.homologyMap_id]⟩

/-! ### Vertex inclusions into cell pullbacks -/

section Vertex

variable {X Y : SSet.{u}} (p : X ⟶ Y)

variable {a : ℕ} (σ : Y _⦋a⦌)

/-- The inclusion `ι_j : p⁻¹(y) ⟶ P_σ`, `x ↦ (x, j)`, of the fibre over the vertex `y = σ̂(j)`. -/
noncomputable def fibreToCellAt (j : (Δ[a] : SSet.{u}) _⦋0⦌) (y : Y _⦋0⦌)
    (hy : (charMap σ).app _ j = y) : (fibre p y : SSet.{u}) ⟶ Cell p σ :=
  (cellIsPullback p σ).lift (fibre p y).ι (SSet.const j) (by
    rw [fibre_ι_comp, const_comp, hy])

variable (j : (Δ[a] : SSet.{u}) _⦋0⦌) (y : Y _⦋0⦌) (hy : (charMap σ).app _ j = y)

@[reassoc (attr := simp)]
lemma fibreToCellAt_cellX : fibreToCellAt p σ j y hy ≫ cellX p σ = (fibre p y).ι :=
  (cellIsPullback p σ).lift_fst _ _ _

@[reassoc (attr := simp)]
lemma fibreToCellAt_cellπ : fibreToCellAt p σ j y hy ≫ cellπ p σ = SSet.const j :=
  (cellIsPullback p σ).lift_snd _ _ _

/-- Two maps into `P_σ` agree when their components agree. -/
lemma cell_hom_ext {Z : SSet.{u}} {f g : Z ⟶ Cell p σ} (h₁ : f ≫ cellX p σ = g ≫ cellX p σ)
    (h₂ : f ≫ cellπ p σ = g ≫ cellπ p σ) : f = g :=
  (cellIsPullback p σ).hom_ext h₁ h₂

/-- `p⁻¹(y) ⟶ (P_σ ⟶ Δ[a])⁻¹(j)`. -/
noncomputable def fibreToCellFibreAt :
    (fibre p y : SSet.{u}) ⟶ (fibre (cellπ p σ) j : SSet.{u}) :=
  liftFibre j (fibreToCellAt p σ j y hy) (fibreToCellAt_cellπ p σ j y hy)

/-- `(P_σ ⟶ Δ[a])⁻¹(j) ⟶ p⁻¹(y)`, `(x, t) ↦ x`. -/
noncomputable def cellFibreToFibreAt :
    (fibre (cellπ p σ) j : SSet.{u}) ⟶ (fibre p y : SSet.{u}) :=
  liftFibre y ((fibre (cellπ p σ) j).ι ≫ cellX p σ) (by
    rw [Category.assoc, cell_w, fibre_ι_comp_assoc, const_comp, hy])

/-- The fibre of `P_σ ⟶ Δ[a]` over the vertex `j` is `p⁻¹(σ̂ j)`. -/
noncomputable def cellFibreIsoAt :
    (fibre p y : SSet.{u}) ≅ (fibre (cellπ p σ) j : SSet.{u}) where
  hom := fibreToCellFibreAt p σ j y hy
  inv := cellFibreToFibreAt p σ j y hy
  hom_inv_id := by
    rw [← cancel_mono (fibre p y).ι, Category.assoc, cellFibreToFibreAt, liftFibre_ι,
      fibreToCellFibreAt, liftFibre_ι_assoc, fibreToCellAt_cellX, Category.id_comp]
  inv_hom_id := by
    rw [← cancel_mono (fibre (cellπ p σ) j).ι]
    refine cell_hom_ext p σ ?_ ?_
    · rw [Category.assoc, Category.assoc, fibreToCellFibreAt, liftFibre_ι_assoc,
        fibreToCellAt_cellX, cellFibreToFibreAt, liftFibre_ι, Category.id_comp]
    · rw [Category.assoc, Category.assoc, fibreToCellFibreAt, liftFibre_ι_assoc,
        fibreToCellAt_cellπ, comp_const, Category.id_comp, fibre_ι_comp]

lemma fibreToCellAt_eq :
    fibreToCellAt p σ j y hy = (cellFibreIsoAt p σ j y hy).hom ≫ (fibre (cellπ p σ) j).ι := rfl

variable [Fibration p]

/-- **Every vertex inclusion `p⁻¹(σ̂ j) ⟶ P_σ` is a homology isomorphism.** -/
lemma isIso_homologyMap_fibreToCellAt (n : ℕ) :
    IsIso (SSet.homologyMap (fibreToCellAt p σ j y hy) (ModuleCat.of R R) n) := by
  rw [fibreToCellAt_eq, SSet.homologyMap_comp]
  have := isIso_homologyMap_of_isIso R (cellFibreIsoAt p σ j y hy).hom n
  have := isIso_homologyMap_fibre_ι (ModuleCat.of R R) n (cellπ p σ) j
  infer_instance

instance isIso_nH_fibreToCellAt : IsIso (nH R b (fibreToCellAt p σ j y hy)) :=
  isIso_nH_of_isIso_homologyMap R b _ (isIso_homologyMap_fibreToCellAt R p σ j y hy)

end Vertex

/-! ### Transport inside one simplex -/

section Transport

variable {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p] {a : ℕ} (σ : Y _⦋a⦌)

/-- **The transport inside the simplex `σ`** from the fibre over `y = σ̂ j` to the fibre over
`y' = σ̂ k`: `(ι_k)_*⁻¹ (ι_j)_*`, through the cell pullback `P_σ`. -/
noncomputable def simplexTransport (j k : (Δ[a] : SSet.{u}) _⦋0⦌) (y y' : Y _⦋0⦌)
    (hy : (charMap σ).app _ j = y) (hy' : (charMap σ).app _ k = y') :
    NH R b (fibre p y : SSet.{u}) ≅ NH R b (fibre p y' : SSet.{u}) :=
  asIso (nH R b (fibreToCellAt p σ j y hy)) ≪≫ (asIso (nH R b (fibreToCellAt p σ k y' hy'))).symm

variable (j k l : (Δ[a] : SSet.{u}) _⦋0⦌) (y y' y'' : Y _⦋0⦌)
  (hy : (charMap σ).app _ j = y) (hy' : (charMap σ).app _ k = y')
  (hy'' : (charMap σ).app _ l = y'')

@[reassoc (attr := simp)]
lemma simplexTransport_hom_nH :
    (simplexTransport R b p σ j k y y' hy hy').hom ≫ nH R b (fibreToCellAt p σ k y' hy') =
      nH R b (fibreToCellAt p σ j y hy) := by
  simp [simplexTransport]

/-- **Characterization of the transport**: the unique map `φ` with `φ ≫ (ι_k)_* = (ι_j)_*`. -/
lemma eq_simplexTransport_hom (φ : NH R b (fibre p y : SSet.{u}) ⟶ NH R b (fibre p y' : SSet.{u}))
    (h : φ ≫ nH R b (fibreToCellAt p σ k y' hy') = nH R b (fibreToCellAt p σ j y hy)) :
    φ = (simplexTransport R b p σ j k y y' hy hy').hom := by
  rw [← cancel_mono (nH R b (fibreToCellAt p σ k y' hy')), h, simplexTransport_hom_nH]

/-- **Cancellation**: `T_{kl} ∘ T_{jk} = T_{jl}`. -/
lemma simplexTransport_trans :
    simplexTransport R b p σ j k y y' hy hy' ≪≫ simplexTransport R b p σ k l y' y'' hy' hy'' =
      simplexTransport R b p σ j l y y'' hy hy'' := by
  ext1
  refine eq_simplexTransport_hom R b p σ j l y y'' hy hy'' _ ?_
  simp

/-- The identification `H_b(p⁻¹ y) ≅ H_b(p⁻¹ y')` for equal vertices `y = y'`. -/
noncomputable def fibreCongr {y₁ y₂ : Y _⦋0⦌} (h : y₁ = y₂) :
    NH R b (fibre p y₁ : SSet.{u}) ≅ NH R b (fibre p y₂ : SSet.{u}) :=
  eqToIso (by rw [h])

omit [Fibration p] in
@[simp]
lemma fibreCongr_rfl (y₁ : Y _⦋0⦌) : fibreCongr R b p (rfl : y₁ = y₁) = Iso.refl _ := rfl

omit [Fibration p] in
@[reassoc (attr := simp)]
lemma fibreCongr_trans {y₁ y₂ y₃ : Y _⦋0⦌} (h : y₁ = y₂) (h' : y₂ = y₃) :
    (fibreCongr R b p h).hom ≫ (fibreCongr R b p h').hom = (fibreCongr R b p (h.trans h')).hom := by
  subst h h'; rfl

/-- **The transport at a single vertex is the identification of the fibres.** -/
lemma simplexTransport_refl (hy₂ : (charMap σ).app _ j = y') :
    simplexTransport R b p σ j j y y' hy hy₂ = fibreCongr R b p (hy.symm.trans hy₂) := by
  subst hy hy₂
  ext1
  exact (eq_simplexTransport_hom R b p σ j j _ _ rfl rfl _ (by simp)).symm

/-- Changing the vertices and points along equalities. -/
lemma simplexTransport_congr {j' k' : (Δ[a] : SSet.{u}) _⦋0⦌} (hj : j = j') (hk : k = k')
    (hyj : (charMap σ).app _ j' = y) (hyk : (charMap σ).app _ k' = y') :
    simplexTransport R b p σ j k y y' hy hy' = simplexTransport R b p σ j' k' y y' hyj hyk := by
  subst hj hk; rfl

/-! ### Pulling back along maps of simplices -/

omit [Fibration p] in
/-- The characteristic map of `f^* σ` is `Δ[m] ⟶ Δ[a] ⟶ Y`. -/
lemma charMap_map {m : ℕ} (f : ⦋m⦌ ⟶ ⦋a⦌) :
    charMap (Y.map f.op σ) = SSet.stdSimplex.map f ≫ charMap σ := by
  ext n t
  change Y.map _ (Y.map _ σ) = Y.map _ σ
  rw [← Functor.map_comp_apply, ← op_comp]
  rfl

omit [Fibration p] in
lemma charMap_map_app {m : ℕ} (f : ⦋m⦌ ⟶ ⦋a⦌) (t : (Δ[m] : SSet.{u}) _⦋0⦌) :
    (charMap (Y.map f.op σ)).app _ t = (charMap σ).app _ ((SSet.stdSimplex.map f).app _ t) := by
  rw [charMap_map]; rfl

/-- The map of cell pullbacks `P_{f^*σ} ⟶ P_σ`, `(x, t) ↦ (x, f t)`. -/
noncomputable def cellPull {m : ℕ} (f : ⦋m⦌ ⟶ ⦋a⦌) : Cell p (Y.map f.op σ) ⟶ Cell p σ :=
  (cellIsPullback p σ).lift (cellX p _) (cellπ p _ ≫ SSet.stdSimplex.map f) (by
    rw [cell_w, charMap_map, Category.assoc])

omit [Fibration p] in
@[reassoc (attr := simp)]
lemma cellPull_cellX {m : ℕ} (f : ⦋m⦌ ⟶ ⦋a⦌) : cellPull p σ f ≫ cellX p σ = cellX p _ :=
  (cellIsPullback p σ).lift_fst _ _ _

omit [Fibration p] in
@[reassoc (attr := simp)]
lemma cellPull_cellπ {m : ℕ} (f : ⦋m⦌ ⟶ ⦋a⦌) :
    cellPull p σ f ≫ cellπ p σ = cellπ p _ ≫ SSet.stdSimplex.map f :=
  (cellIsPullback p σ).lift_snd _ _ _

omit [Fibration p] in
lemma fibreToCellAt_cellPull {m : ℕ} (f : ⦋m⦌ ⟶ ⦋a⦌) (i : (Δ[m] : SSet.{u}) _⦋0⦌)
    (hi : (charMap (Y.map f.op σ)).app _ i = y) :
    fibreToCellAt p (Y.map f.op σ) i y hi ≫ cellPull p σ f =
      fibreToCellAt p σ ((SSet.stdSimplex.map f).app _ i) y
        ((charMap_map_app σ f i).symm.trans hi) := by
  refine cell_hom_ext p σ ?_ ?_
  · simp
  · simp [const_comp]

/-- **Transport is compatible with pulling back simplices**:
`T_{f^*σ}(i, i') = T_σ(f i, f i')`. -/
lemma simplexTransport_pull {m : ℕ} (f : ⦋m⦌ ⟶ ⦋a⦌) (i i' : (Δ[m] : SSet.{u}) _⦋0⦌)
    (hi : (charMap (Y.map f.op σ)).app _ i = y) (hi' : (charMap (Y.map f.op σ)).app _ i' = y') :
    simplexTransport R b p (Y.map f.op σ) i i' y y' hi hi' =
      simplexTransport R b p σ ((SSet.stdSimplex.map f).app _ i) ((SSet.stdSimplex.map f).app _ i') y y'
        ((charMap_map_app σ f i).symm.trans hi) ((charMap_map_app σ f i').symm.trans hi') := by
  ext1
  refine eq_simplexTransport_hom R b p σ _ _ y y' _ _ _ ?_
  rw [← fibreToCellAt_cellPull (hi := hi'), nH_comp, ← fibreToCellAt_cellPull (hi := hi), nH_comp,
    simplexTransport_hom_nH_assoc]

end Transport

/-! ### Transport along edges -/

section Edge

variable {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p]

/-- The vertex `j` of `Δ[a]`. -/
noncomputable abbrev vtxAt {a : ℕ} (j : Fin (a + 1)) : (Δ[a] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm j

omit [Fibration p] in
lemma charMap_app_vtxAt {a : ℕ} (σ : Y _⦋a⦌) (j : Fin (a + 1)) :
    (charMap σ).app _ (vtxAt j) = Y.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ j).op σ := rfl

lemma const_zero_eq_δ_one : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by
  ext i; fin_cases i; rfl

lemma const_one_eq_δ_zero : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 := by
  ext i; fin_cases i; rfl

omit [Fibration p] in
lemma charMap_app_vtxAt_one (e : Y _⦋1⦌) : (charMap e).app _ (vtxAt 0) = Y.δ 1 e := by
  rw [charMap_app_vtxAt, const_zero_eq_δ_one]; rfl

omit [Fibration p] in
lemma charMap_app_vtxAt_zero (e : Y _⦋1⦌) : (charMap e).app _ (vtxAt 1) = Y.δ 0 e := by
  rw [charMap_app_vtxAt, const_one_eq_δ_zero]; rfl

/-- **The transport along an edge** `e` from `y₀ = δ₁ e` to `y₁ = δ₀ e`:
`T_e = (ι₁)_*⁻¹ (ι₀)_*` through the pullback `P_e`. -/
noncomputable def edgeTransport' (e : Y _⦋1⦌) (y₀ y₁ : Y _⦋0⦌) (h₀ : Y.δ 1 e = y₀)
    (h₁ : Y.δ 0 e = y₁) : NH R b (fibre p y₀ : SSet.{u}) ≅ NH R b (fibre p y₁ : SSet.{u}) :=
  simplexTransport R b p e (vtxAt 0) (vtxAt 1) y₀ y₁ ((charMap_app_vtxAt_one e).trans h₀)
    ((charMap_app_vtxAt_zero e).trans h₁)

/-- **The local system on edges**: `T_e : H_b(p⁻¹(δ₁ e)) ≅ H_b(p⁻¹(δ₀ e))`. -/
noncomputable abbrev edgeTransport (e : Y _⦋1⦌) :
    NH R b (fibre p (Y.δ 1 e) : SSet.{u}) ≅ NH R b (fibre p (Y.δ 0 e) : SSet.{u}) :=
  edgeTransport' R b p e _ _ rfl rfl

lemma edgeTransport'_eq (e : Y _⦋1⦌) (y₀ y₁ : Y _⦋0⦌) (h₀ : Y.δ 1 e = y₀) (h₁ : Y.δ 0 e = y₁) :
    edgeTransport' R b p e y₀ y₁ h₀ h₁ =
      fibreCongr R b p h₀.symm ≪≫ edgeTransport R b p e ≪≫ fibreCongr R b p h₁ := by
  subst h₀ h₁; ext1; simp

lemma const_zero_zero : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by
  ext i; fin_cases i; rfl

omit [Fibration p] in
lemma charMap_app_vtxAt_zero_zero (y : Y _⦋0⦌) : (charMap y).app _ (vtxAt 0) = y := by
  rw [charMap_app_vtxAt, const_zero_zero, op_id, Functor.map_id_apply]

lemma vtxAt_zero_eq (j : (Δ[0] : SSet.{u}) _⦋0⦌) : j = vtxAt 0 :=
  stdSimplex.obj₀Equiv.injective (Subsingleton.elim _ _)

omit [Fibration p] in
/-- `δ₁ s₀ y = δ₀ s₀ y`. -/
lemma δ_one_σ_zero_eq_δ_zero (y : Y _⦋0⦌) : Y.δ 1 (Y.σ 0 y) = Y.δ 0 (Y.σ 0 y) :=
  (SSet.δ_comp_σ_succ_apply 0 y).trans (SSet.δ_comp_σ_self_apply 0 y).symm

/-- **Degenerate edges**: the transport along `s₀ y` is the identity (up to the identification
of the fibres over `δ₁ s₀ y = y = δ₀ s₀ y`). -/
lemma edgeTransport'_degenerate (y y₀ y₁ : Y _⦋0⦌) (h₀ : Y.δ 1 (Y.σ 0 y) = y₀)
    (h₁ : Y.δ 0 (Y.σ 0 y) = y₁) :
    edgeTransport' R b p (Y.σ 0 y) y₀ y₁ h₀ h₁ =
      fibreCongr R b p (h₀.symm.trans ((δ_one_σ_zero_eq_δ_zero y).trans h₁)) := by
  have e₀ : (charMap y).app _ (vtxAt 0) = y₀ :=
    (charMap_app_vtxAt_zero_zero y).trans ((SSet.δ_comp_σ_succ_apply 0 y).symm.trans h₀)
  have e₁ : (charMap y).app _ (vtxAt 0) = y₁ :=
    (charMap_app_vtxAt_zero_zero y).trans ((SSet.δ_comp_σ_self_apply 0 y).symm.trans h₁)
  refine (simplexTransport_pull R b p y y₀ y₁ (SimplexCategory.σ 0) (vtxAt 0) (vtxAt 1)
    ((charMap_app_vtxAt_one _).trans h₀) ((charMap_app_vtxAt_zero _).trans h₁)).trans ?_
  rw [simplexTransport_congr R b p y _ _ y₀ y₁ _ _ (vtxAt_zero_eq _) (vtxAt_zero_eq _) e₀ e₁,
    simplexTransport_refl]

lemma map_vtxAt {m a : ℕ} (f : ⦋m⦌ ⟶ ⦋a⦌) (j : Fin (m + 1)) :
    (SSet.stdSimplex.map f).app _ (vtxAt j) = (vtxAt (f j) : (Δ[a] : SSet.{u}) _⦋0⦌) := rfl

/-- The transport along a face of a simplex is the transport inside the simplex. -/
lemma edgeTransport'_face {a : ℕ} (τ : Y _⦋a⦌) (f : ⦋1⦌ ⟶ ⦋a⦌) (y₀ y₁ : Y _⦋0⦌)
    (h₀ : Y.δ 1 (Y.map f.op τ) = y₀) (h₁ : Y.δ 0 (Y.map f.op τ) = y₁) :
    edgeTransport' R b p (Y.map f.op τ) y₀ y₁ h₀ h₁ =
      simplexTransport R b p τ (vtxAt (f 0)) (vtxAt (f 1)) y₀ y₁
        ((charMap_map_app τ f _).symm.trans ((charMap_app_vtxAt_one _).trans h₀))
        ((charMap_map_app τ f _).symm.trans ((charMap_app_vtxAt_zero _).trans h₁)) :=
  simplexTransport_pull R b p τ y₀ y₁ f (vtxAt 0) (vtxAt 1) _ _

/-- **`transport_comp`**: for a two-simplex `τ`, with vertices `y₀, y₁, y₂`,
`T_{δ₁ τ} = T_{δ₀ τ} ∘ T_{δ₂ τ}`, i.e. `T₀₂ = T₁₂ T₀₁`. -/
lemma edgeTransport_comp (τ : Y _⦋2⦌) (y₀ y₁ y₂ : Y _⦋0⦌)
    (h₂₀ : Y.δ 1 (Y.δ 2 τ) = y₀) (h₂₁ : Y.δ 0 (Y.δ 2 τ) = y₁)
    (h₀₁ : Y.δ 1 (Y.δ 0 τ) = y₁) (h₀₂ : Y.δ 0 (Y.δ 0 τ) = y₂)
    (h₁₀ : Y.δ 1 (Y.δ 1 τ) = y₀) (h₁₂ : Y.δ 0 (Y.δ 1 τ) = y₂) :
    edgeTransport' R b p (Y.δ 2 τ) y₀ y₁ h₂₀ h₂₁ ≪≫ edgeTransport' R b p (Y.δ 0 τ) y₁ y₂ h₀₁ h₀₂ =
      edgeTransport' R b p (Y.δ 1 τ) y₀ y₂ h₁₀ h₁₂ := by
  have e₂ : edgeTransport' R b p (Y.δ 2 τ) y₀ y₁ h₂₀ h₂₁ =
      simplexTransport R b p τ (vtxAt 0) (vtxAt 1) y₀ y₁ _ _ :=
    edgeTransport'_face R b p τ (SimplexCategory.δ 2) y₀ y₁ h₂₀ h₂₁
  have e₀ : edgeTransport' R b p (Y.δ 0 τ) y₁ y₂ h₀₁ h₀₂ =
      simplexTransport R b p τ (vtxAt 1) (vtxAt 2) y₁ y₂ _ _ :=
    edgeTransport'_face R b p τ (SimplexCategory.δ 0) y₁ y₂ h₀₁ h₀₂
  have e₁ : edgeTransport' R b p (Y.δ 1 τ) y₀ y₂ h₁₀ h₁₂ =
      simplexTransport R b p τ (vtxAt 0) (vtxAt 2) y₀ y₂ _ _ :=
    edgeTransport'_face R b p τ (SimplexCategory.δ 1) y₀ y₂ h₁₀ h₁₂
  rw [e₂, e₀, e₁]
  exact simplexTransport_trans R b p τ _ _ _ _ _ _ _ _ _

/-! ### Naturality in maps of Kan fibrations -/

variable {X' Y' : SSet.{u}} (p' : X' ⟶ Y') [Fibration p'] (φ : X ⟶ X') (g : Y ⟶ Y')
  (w : φ ≫ p' = p ≫ g)

/-- The map of fibres `p⁻¹ y ⟶ p'⁻¹ y'` over `g y = y'`. -/
noncomputable def fibreMapOverBase (y : Y _⦋0⦌) (y' : Y' _⦋0⦌) (h : g.app _ y = y') :
    (fibre p y : SSet.{u}) ⟶ (fibre p' y' : SSet.{u}) :=
  liftFibre y' ((fibre p y).ι ≫ φ) (by rw [Category.assoc, w, fibre_ι_comp_assoc, const_comp, h])

omit [Fibration p] [Fibration p'] in
@[reassoc (attr := simp)]
lemma fibreMapOverBase_ι (y : Y _⦋0⦌) (y' : Y' _⦋0⦌) (h : g.app _ y = y') :
    fibreMapOverBase p p' φ g w y y' h ≫ (fibre p' y').ι = (fibre p y).ι ≫ φ := rfl

omit [Fibration p] in
lemma charMap_naturality {a : ℕ} (σ : Y _⦋a⦌) : charMap (g.app _ σ) = charMap σ ≫ g := by
  ext n t
  change Y'.map _ (g.app _ σ) = g.app _ (Y.map _ σ)
  rw [sset_naturality_apply]

/-- The map of cell pullbacks `P_σ ⟶ P'_{g σ}`, `(x, t) ↦ (φ x, t)`. -/
noncomputable def cellMapOverBase {a : ℕ} (σ : Y _⦋a⦌) : Cell p σ ⟶ Cell p' (g.app _ σ) :=
  (cellIsPullback p' _).lift (cellX p σ ≫ φ) (cellπ p σ) (by
    rw [Category.assoc, w, cell_w_assoc, charMap_naturality])

omit [Fibration p] [Fibration p'] in
lemma fibreToCellAt_cellMapOverBase {a : ℕ} (σ : Y _⦋a⦌) (j : (Δ[a] : SSet.{u}) _⦋0⦌)
    (y : Y _⦋0⦌) (y' : Y' _⦋0⦌) (hy : (charMap σ).app _ j = y) (h : g.app _ y = y') :
    fibreToCellAt p σ j y hy ≫ cellMapOverBase p p' φ g w σ =
      fibreMapOverBase p p' φ g w y y' h ≫ fibreToCellAt p' (g.app _ σ) j y'
        ((congrArg (fun f => f.app _ j) (charMap_naturality g σ)).trans
          ((congrArg (g.app _) hy).trans h)) := by
  refine cell_hom_ext p' _ ?_ ?_
  · simp [cellMapOverBase]
  · simp [cellMapOverBase]

/-- **Naturality of the transports** in maps of Kan fibrations over base maps. -/
lemma simplexTransport_naturality {a : ℕ} (σ : Y _⦋a⦌) (j k : (Δ[a] : SSet.{u}) _⦋0⦌)
    (y₁ y₂ : Y _⦋0⦌) (y₁' y₂' : Y' _⦋0⦌) (hy₁ : (charMap σ).app _ j = y₁)
    (hy₂ : (charMap σ).app _ k = y₂) (hy₁' : (charMap (g.app _ σ)).app _ j = y₁')
    (hy₂' : (charMap (g.app _ σ)).app _ k = y₂') (h₁ : g.app _ y₁ = y₁')
    (h₂ : g.app _ y₂ = y₂') :
    nH R b (fibreMapOverBase p p' φ g w y₁ y₁' h₁) ≫
        (simplexTransport R b p' (g.app _ σ) j k y₁' y₂' hy₁' hy₂').hom =
      (simplexTransport R b p σ j k y₁ y₂ hy₁ hy₂).hom ≫
        nH R b (fibreMapOverBase p p' φ g w y₂ y₂' h₂) := by
  rw [← cancel_mono (nH R b (fibreToCellAt p' (g.app _ σ) k y₂' hy₂')), Category.assoc,
    Category.assoc, simplexTransport_hom_nH, ← nH_comp, ← nH_comp,
    ← fibreToCellAt_cellMapOverBase p p' φ g w σ j y₁ y₁' hy₁ h₁,
    ← fibreToCellAt_cellMapOverBase p p' φ g w σ k y₂ y₂' hy₂ h₂, nH_comp, nH_comp,
    simplexTransport_hom_nH_assoc]

/-- **Naturality of the local system** in maps of Kan fibrations over base maps:
`φ_* ∘ T_e = T_{g e} ∘ φ_*`. -/
lemma edgeTransport_naturality (e : Y _⦋1⦌) (y₀ y₁ : Y _⦋0⦌) (y₀' y₁' : Y' _⦋0⦌)
    (h₀ : Y.δ 1 e = y₀) (h₁ : Y.δ 0 e = y₁) (h₀' : Y'.δ 1 (g.app _ e) = y₀')
    (h₁' : Y'.δ 0 (g.app _ e) = y₁') (k₀ : g.app _ y₀ = y₀') (k₁ : g.app _ y₁ = y₁') :
    nH R b (fibreMapOverBase p p' φ g w y₀ y₀' k₀) ≫
        (edgeTransport' R b p' (g.app _ e) y₀' y₁' h₀' h₁').hom =
      (edgeTransport' R b p e y₀ y₁ h₀ h₁).hom ≫
        nH R b (fibreMapOverBase p p' φ g w y₁ y₁' k₁) :=
  simplexTransport_naturality R b p p' φ g w e _ _ _ _ _ _ _ _ _ _ k₀ k₁

end Edge

end SimplicialModel

end StableAdams.ArithmeticFractureSquare
