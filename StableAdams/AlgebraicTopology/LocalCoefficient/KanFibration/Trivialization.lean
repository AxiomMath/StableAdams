module

public import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.Untwist
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.SimplicialModule.Fibration.PathModule
public import StableAdams.Algebra.Homology.SpectralSequence.FilteredComplexConvergence
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
public import StableAdams.AlgebraicTopology.Hurewicz.Relative.HomologyConnectivity
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Trivialized local systems: edge compatibility, pullbacks, connected bases

* `faceCoef_zero_one`: for an edge `e`, the face coefficient `c₀` is the edge transport;
* **`edgeCompat_of_faceCoef`**: a trivialization `θ` of the coefficients that is compatible with the
  two face coefficients of every edge is compatible with the edge transports (`EdgeCompat`);
* **`edgeCompat_of_map`**: a trivialization compatible with the edge transports pulls back along a
  map of Kan fibrations (`θMap`);
* **`subsingleton_homology_of_connected`**: a Kan complex with trivial `π₀, …, π_{n-1}` has
  `H_b(−; M) = 0` for `0 < b < n` with coefficients in any module `M` (by the relative Hurewicz
  input `homConn_of_conn`, which holds for an arbitrary coefficient object);
* **`FH_eq_of_E_one_zero`**: a vanishing second page collapses one step of the homology filtration.
-/

open CategoryTheory Limits Simplicial HomotopicalAlgebra Opposite

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel
 StableAdams.ArithmeticFractureSquare.FilteredSpectral StableAdams.ArithmeticFractureSquare.SimplicialFiltration
  StableAdams.ArithmeticFractureSquare.FieldDuality

/-! ### A vanishing second page -/

/-- **A vanishing second page collapses one step of the homology filtration.** -/
theorem FH_eq_of_E_one_zero {R : Type u} [Ring R] {C : ChainComplex (ModuleCat.{u} R) ℕ}
    (Fl : Filtration C) (hF : FirstQuadrant Fl) {a : ℤ} (ha : 0 ≤ a) {n : ℕ}
    (h : ∀ e : E Fl 1 a n, e = 0) : FH Fl a n = FH Fl (a - 1) n := by
  have hE := E_eq_zero_of_le (Fl := Fl) (show 1 ≤ a.toNat + n + 1 by omega) h
  let e := convergenceEquiv Fl hF (a.toNat + n + 1) a n (by omega) (by omega)
  refine le_antisymm (fun x hx => ?_) (FH_mono (by omega) n)
  have h0 : (Submodule.Quotient.mk ⟨x, hx⟩ : SubQuot (FH Fl a n) (FH Fl (a - 1) n)) = 0 := by
    apply e.symm.injective
    rw [map_zero]
    exact hE _
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0
  exact h0

variable (R : Type u) [CommRing R] (b : ℕ)

/-! ### Edges -/

section Edge

variable {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p]

lemma vertex0_vertex (y : Y _⦋0⦌) : vertex0 y = y := charMap_app_vtxAt_zero_zero y

/-- For an edge `e`, the face coefficient `c₀` is the edge transport. -/
lemma faceCoef_zero_one (e : Y _⦋1⦌) :
    faceCoef R b p e 0 = edgeTransport' R b p e (vertex0 e) (vertex0 (Y.δ 0 e))
      ((charMap_app_vtxAt_one e).symm) ((charMap_app_vtxAt_zero e).symm.trans
        (vertex0_map e (SimplexCategory.δ 0))) :=
  simplexTransport_congr R b p e _ _ _ _ _ _ rfl rfl _ _

/-- For an edge `e`, the face coefficient `c₁` is the identification of fibres. -/
lemma faceCoef_one_one (e : Y _⦋1⦌) :
    faceCoef R b p e 1 = fibreCongr R b p (vertex0_δ_succ e 0) :=
  faceCoef_succ R b p e 0

/-- The trivialization reindexed by vertices. -/
def θv (M : ModuleCat.{u} R) (θ : ∀ τ : Y _⦋0⦌, Coef R b p τ ⟶ M) (y : Y _⦋0⦌) :
    NH R b (fibre p y : SSet.{u}) ⟶ M :=
  (fibreCongr R b p (vertex0_vertex y).symm).hom ≫ θ y

instance (M : ModuleCat.{u} R) (θ : ∀ τ : Y _⦋0⦌, Coef R b p τ ⟶ M) [∀ τ, IsIso (θ τ)]
    (y : Y _⦋0⦌) : IsIso (θv R b p M θ y) := by
  unfold θv; infer_instance

omit [Fibration p] in
lemma fibreCongr_self {y : Y _⦋0⦌} (h : y = y) : fibreCongr R b p h = Iso.refl _ := rfl

/-- **Edge compatibility from the face-coefficient compatibility on edges.** -/
theorem edgeCompat_of_faceCoef (M : ModuleCat.{u} R) (θ : ∀ τ : Y _⦋0⦌, Coef R b p τ ⟶ M)
    (hθ : ∀ σ : Y _⦋1⦌, (faceCoef R b p σ 0).hom ≫ θ (Y.δ 0 σ) =
      (faceCoef R b p σ 1).hom ≫ θ (Y.δ 1 σ)) :
    EdgeCompat R b p M (θv R b p M θ) := by
  intro e
  have h := hθ e
  rw [faceCoef_zero_one, faceCoef_one_one, edgeTransport'_eq] at h
  simp only [Iso.trans_hom, Category.assoc] at h
  have h' := (fibreCongr R b p (charMap_app_vtxAt_one e).symm).hom ≫= h
  simp only [fibreCongr_trans_assoc, fibreCongr_self, Iso.refl_hom, Category.id_comp] at h'
  unfold θv
  rw [h']

end Edge

/-! ### Pulling a trivialization back along a map of fibrations -/

section Map

variable {X Y X' Y' : SSet.{u}} (p : X ⟶ Y) [Fibration p] (p' : X' ⟶ Y') [Fibration p']
  (φ : X ⟶ X') (g : Y ⟶ Y') (w : φ ≫ p' = p ≫ g)

/-- Edge compatibility with arbitrary endpoint identifications. -/
lemma edgeCompat' (M : ModuleCat.{u} R) {θ : ∀ y : Y _⦋0⦌, NH R b (fibre p y : SSet.{u}) ⟶ M}
    (hθ : EdgeCompat R b p M θ) (e : Y _⦋1⦌) (y₀ y₁ : Y _⦋0⦌) (h₀ : Y.δ 1 e = y₀)
    (h₁ : Y.δ 0 e = y₁) : (edgeTransport' R b p e y₀ y₁ h₀ h₁).hom ≫ θ y₁ = θ y₀ := by
  subst h₀ h₁
  exact hθ e

/-- The pulled-back trivialization `y ↦ φ_* ≫ θ'_{g y}`. -/
def θMap (M : ModuleCat.{u} R) (θ' : ∀ y' : Y' _⦋0⦌, NH R b (fibre p' y' : SSet.{u}) ⟶ M)
    (y : Y _⦋0⦌) : NH R b (fibre p y : SSet.{u}) ⟶ M :=
  nH R b (fibreMapOverBase p p' φ g w y (g.app _ y) rfl) ≫ θ' (g.app _ y)

/-- **A trivialization pulls back along a map of Kan fibrations.** -/
theorem edgeCompat_of_map (M : ModuleCat.{u} R)
    (θ' : ∀ y' : Y' _⦋0⦌, NH R b (fibre p' y' : SSet.{u}) ⟶ M) (hθ' : EdgeCompat R b p' M θ') :
    EdgeCompat R b p M (θMap R b p p' φ g w M θ') := by
  intro e
  have hn := edgeTransport_naturality R b p p' φ g w e (Y.δ 1 e) (Y.δ 0 e) (g.app _ (Y.δ 1 e))
    (g.app _ (Y.δ 0 e)) rfl rfl (NatTrans.naturality_apply g _ e).symm
    (NatTrans.naturality_apply g _ e).symm rfl rfl
  unfold θMap
  rw [← Category.assoc]
  change ((edgeTransport' R b p e _ _ rfl rfl).hom ≫ _) ≫ _ = _
  rw [← hn, Category.assoc]
  congr 1
  exact edgeCompat' R b p' M hθ' _ _ _ _ _

end Map

/-! ### Homology of a connected Kan complex with module coefficients -/

/-- **A Kan complex with trivial `π_0, …, π_{n-1}` has `H_b(−; M) = 0` for `0 < b < n`**, with
coefficients in any `R`-module `M`. -/
theorem subsingleton_homology_of_connected (n : ℕ) (K : SSet.{u}) [KanComplex K]
    (k₀ : K _⦋0⦌) (h0 : Subsingleton K.π₀)
    (hk : ∀ k, k + 1 < n → ∀ v, Subsingleton (KanCx.π K (k + 1) v)) (M : ModuleCat.{u} R)
    (b : ℕ) (hb : 0 < b) (hbn : b < n) : Subsingleton ((K.chainComplex M).homology b) := by
  let f := stdSimplex.isTerminalObj₀.from K
  have hpt : ∀ (m : ℕ) (v : (Δ[0] : SSet.{u}) _⦋0⦌), Subsingleton (KanCx.π (Δ[0] : SSet.{u}) m v) :=
    fun m v => BKCompleteness.subsingleton_π_stdSimplex_zero m v
  have hc : StableAdams.ConnectiveComplexKTheory.Connectivity.Conn f n :=
    { surjective_π₀ := fun _ => ⟨π₀.mk k₀, by
        have := hpt 0 (f.app _ k₀)
        exact (Milnor.π0Equiv (f.app _ k₀)).symm.injective.subsingleton.elim _ _⟩
      injective_π₀ := fun _ _ _ _ => Subsingleton.elim _ _
      bijective_π := fun k x hkn => by
        have := hpt (k + 1) (f.app _ x)
        have := hk k hkn x
        exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨1, Subsingleton.elim _ _⟩⟩
      surjective_π := fun k x _ => by
        have := hpt (k + 1) (f.app _ x)
        exact fun _ => ⟨1, Subsingleton.elim _ _⟩ }
  obtain ⟨hiso, -⟩ := StableAdams.ConnectiveComplexKTheory.Connectivity.homConn_of_conn M f n hc
  have hz := (Δ[0] : SSet.{u}).isZero_homology_of_hasDimensionLT M b 1 hb
  have := hiso b hbn
  have e := (asIso (SSet.homologyMap f M b)).toLinearEquiv
  exact e.toEquiv.subsingleton_congr.2 (ModuleCat.subsingleton_of_isZero hz)

end StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence
