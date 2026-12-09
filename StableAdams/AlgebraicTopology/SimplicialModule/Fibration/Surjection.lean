module

public import StableAdams.AlgebraicTopology.SimplicialModule.Fibration.Fiber
public import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.TwistedChains
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.StableRange.Kernel
import StableAdams.AlgebraicTopology.SerreSpectralSequence.SecondPage.FaceComparison
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Kan fibrations underlying surjective maps of simplicial modules

For a map `φ : A ⟶ B` of simplicial `R`-modules with kernel `K = kerObj φ`:

* **`fibration_Umap_of_surjective`** (Moore): if `φ` is surjective in every simplicial degree,
  `U φ : U A ⟶ U B` is a Kan fibration (lift the target simplex, correct the horn in `K`, fill);
* `transl φ a y h : U K ⟶ (U φ)⁻¹(y)`, `k ↦ k + a`, for a vertex `a` over `y` (an isomorphism,
  `translIso`);
* `cellTr`: translations into the cell pullback `P_σ` of a simplex `σ` of `U B`, and
  `nH_cellTr_eq_of_edge`: two translations at the ends of an edge of `P_σ` induce the same map on
  normalized homology (an explicit simplicial homotopy);
* **`nH_cellTr_const`**: when `K` is connected, all the translations into `P_e` of an edge `e` of
  `U B` induce one and the same map `H_b(U K) ⟶ H_b(P_e)`;
* **`faceCoef_comp_θ`**: hence the inverses `θ_y` of the translations trivialize the local system
  of `U φ` on edges: `c₀ ≫ θ_{δ₀ e} = c₁ ≫ θ_{δ₁ e}` for the face coefficients of the twisted
  chains.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized

/-- The underlying simplicial set of a simplicial module (`SimplicialModel.U`). -/
local notation "UM" => StableAdams.ArithmeticFractureSquare.SimplicialModel.U

section Fibration

variable {R : Type u} [Ring R] {A B : SimplicialObject (ModuleCat.{u} R)} (φ : A ⟶ B)

/-- Pointwise difference of two maps into `UM A` with equal images in `UM B`, as a map into
`UM (kerObj φ)`. -/
def kerDiff {X : SSet.{u}} (f g : X ⟶ UM A) (h : f ≫ Umap φ = g ≫ Umap φ) :
    X ⟶ UM (kerObj φ) where
  app r := TypeCat.ofHom fun x => ⟨(f.app r x : A.obj r) - g.app r x, by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact congrArg (fun ψ => ψ.app r x) h⟩
  naturality r r' θ := by
    ext x
    apply Subtype.ext
    change ((f.app r' (X.map θ x) : A.obj r') - g.app r' (X.map θ x)) =
      (A.map θ).hom ((f.app r x : A.obj r) - g.app r x)
    rw [map_sub]
    congr 1
    · exact congrArg (fun ψ => ψ x) (f.naturality θ)
    · exact congrArg (fun ψ => ψ x) (g.naturality θ)

/-- Pointwise sum of a map into `UM A` and a map into `UM (kerObj φ)`. -/
def addKer {X : SSet.{u}} (f : X ⟶ UM A) (k : X ⟶ UM (kerObj φ)) : X ⟶ UM A where
  app r := TypeCat.ofHom fun x => (f.app r x : A.obj r) + (k.app r x).1
  naturality r r' θ := by
    ext x
    change (f.app r' (X.map θ x) : A.obj r') + (k.app r' (X.map θ x)).1 =
      (A.map θ).hom ((f.app r x : A.obj r) + (k.app r x).1)
    rw [map_add]
    congr 1
    · exact congrArg (fun ψ => ψ x) (f.naturality θ)
    · exact congrArg (fun ψ => (ψ x).1) (k.naturality θ)

lemma addKer_comp {X : SSet.{u}} (f : X ⟶ UM A) (k : X ⟶ UM (kerObj φ)) :
    addKer φ f k ≫ Umap φ = f ≫ Umap φ := by
  ext r x
  change (φ.app r).hom ((f.app r x : A.obj r) + (k.app r x).1) = (φ.app r).hom (f.app r x)
  rw [map_add, (k.app r x).2, add_zero]

/-- **Moore's theorem (surjective case)**: the underlying map of a degreewise surjective map of
simplicial modules is a Kan fibration. -/
theorem fibration_Umap_of_surjective (hφ : ∀ n, Function.Surjective (φ.app n).hom) :
    Fibration (Umap φ) := by
  rw [fibration_iff]
  intro X Y ι hι
  simp only [J, MorphismProperty.iSup_iff] at hι
  obtain ⟨n, ⟨i⟩⟩ := hι
  refine ⟨fun {t b} sq => ?_⟩
  obtain ⟨β, hβ⟩ := hφ _ (yonedaEquiv b)
  let yβ : Δ[n + 1] ⟶ UM A := yonedaEquiv.symm β
  have hyβ : yβ ≫ Umap φ = b := by
    apply yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hβ
  let t' := kerDiff φ t (Λ[n + 1, i].ι ≫ yβ) (by rw [sq.w, Category.assoc, hyβ])
  obtain ⟨κ, hκ⟩ := KanComplex.hornFilling t'
  refine ⟨⟨{ l := addKer φ yβ κ, fac_left := ?_, fac_right := ?_ }⟩⟩
  · ext r x
    change (yβ.app r (Λ[n + 1, i].ι.app r x) : A.obj r) +
      (κ.app r (Λ[n + 1, i].ι.app r x)).1 = t.app r x
    have := congrArg (fun ψ => (ψ.app r x).1) hκ
    change (t.app r x : A.obj r) - yβ.app r (Λ[n + 1, i].ι.app r x) =
      (κ.app r (Λ[n + 1, i].ι.app r x)).1 at this
    rw [← this]
    abel
  · rw [addKer_comp, hyβ]

end Fibration

/-! ### Translations into fibres -/

section Transl

variable {R : Type u} [Ring R] {A B : SimplicialObject (ModuleCat.{u} R)} (φ : A ⟶ B)

/-- **Translation by a vertex** `a` over `y`: `U K ⟶ (U φ)⁻¹(y)`, `k ↦ k + a`. -/
def transl (a : A _⦋0⦌) (y : (UM B) _⦋0⦌) (h : (φ.app _).hom a = y) :
    UM (kerObj φ) ⟶ (fibre (Umap φ) y : SSet.{u}) :=
  liftFibre y (addKer φ (SSet.const a) (𝟙 _)) (by
    rw [addKer_comp, const_comp]
    exact congrArg SSet.const h)

lemma transl_app_val (a : A _⦋0⦌) (y : (UM B) _⦋0⦌) (h : (φ.app _).hom a = y)
    {r : SimplexCategoryᵒᵖ} (k : (kerObj φ).obj r) :
    ((transl φ a y h).app r k).1 = BKCompleteness.degAt A r a + k.1 := rfl

/-- The inverse translation `x ↦ x - a`. -/
def translInv (a : A _⦋0⦌) (y : (UM B) _⦋0⦌) (h : (φ.app _).hom a = y) :
    (fibre (Umap φ) y : SSet.{u}) ⟶ UM (kerObj φ) :=
  kerDiff φ (fibre (Umap φ) y).ι (SSet.const a) (by
    rw [fibre_ι_comp, const_comp]
    exact (congrArg SSet.const h).symm)

/-- Translation is an isomorphism. -/
def translIso (a : A _⦋0⦌) (y : (UM B) _⦋0⦌) (h : (φ.app _).hom a = y) :
    UM (kerObj φ) ≅ (fibre (Umap φ) y : SSet.{u}) where
  hom := transl φ a y h
  inv := translInv φ a y h
  hom_inv_id := by
    ext r k
    apply Subtype.ext
    change (BKCompleteness.degAt A r a + k.1) - BKCompleteness.degAt A r a = k.1
    rw [add_sub_cancel_left]
  inv_hom_id := by
    ext r x
    apply Subtype.ext
    change BKCompleteness.degAt A r a + ((x.1 : A.obj r) - BKCompleteness.degAt A r a) = x.1
    rw [add_sub_cancel]

instance (a : A _⦋0⦌) (y : (UM B) _⦋0⦌) (h : (φ.app _).hom a = y) : IsIso (transl φ a y h) :=
  (translIso φ a y h).isIso_hom

end Transl

/-! ### Translations into cell pullbacks and their homotopies -/

section Cell

variable {R : Type u} [CommRing R] {A B : SimplicialObject (ModuleCat.{u} R)} (φ : A ⟶ B)

lemma addKer_precomp {X X' : SSet.{u}} (g : X' ⟶ X) (f : X ⟶ UM A) (k : X ⟶ UM (kerObj φ)) :
    g ≫ addKer φ f k = addKer φ (g ≫ f) (g ≫ k) := rfl

lemma yonedaEquiv_symm_comp' {X Y : SSet.{u}} {n : SimplexCategory} (x : X.obj (op n))
    (g : X ⟶ Y) : yonedaEquiv.symm x ≫ g = yonedaEquiv.symm (g.app _ x) := by
  apply yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- **Translation into the cell pullback**: `k ↦ (k + a, j)` for a vertex `(a, j)` of `P_σ`. -/
def cellTr {d : ℕ} (σ : (UM B) _⦋d⦌) (a : A _⦋0⦌) (j : (Δ[d] : SSet.{u}) _⦋0⦌)
    (h : (φ.app _).hom a = (charMap σ).app _ j) : UM (kerObj φ) ⟶ Cell (Umap φ) σ :=
  (cellIsPullback (Umap φ) σ).lift (addKer φ (SSet.const a) (𝟙 _)) (SSet.const j) (by
    rw [addKer_comp, const_comp, const_comp]
    exact congrArg SSet.const h)

lemma cellTr_congr {d : ℕ} (σ : (UM B) _⦋d⦌) {a a' : A _⦋0⦌} {j j' : (Δ[d] : SSet.{u}) _⦋0⦌}
    (ha : a = a') (hj : j = j') (h : (φ.app _).hom a = (charMap σ).app _ j)
    (h' : (φ.app _).hom a' = (charMap σ).app _ j') : cellTr φ σ a j h = cellTr φ σ a' j' h' := by
  subst ha hj; rfl

lemma transl_fibreToCellAt {d : ℕ} (σ : (UM B) _⦋d⦌) (a : A _⦋0⦌)
    (j : (Δ[d] : SSet.{u}) _⦋0⦌) (y : (UM B) _⦋0⦌) (h : (φ.app _).hom a = y)
    (hy : (charMap σ).app _ j = y) :
    transl φ a y h ≫ fibreToCellAt (Umap φ) σ j y hy = cellTr φ σ a j (h.trans hy.symm) := by
  refine cell_hom_ext (Umap φ) σ ?_ ?_
  · rw [Category.assoc, fibreToCellAt_cellX, transl, liftFibre_ι, cellTr, IsPullback.lift_fst]
  · rw [Category.assoc, fibreToCellAt_cellπ, comp_const, cellTr, IsPullback.lift_snd]

lemma mkHomotopy_aux {X Y : SSet.{u}} {f g : X ⟶ Y} (H : X ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ H = f)
    (h₁ : ι₁ ≫ H = g) (b : ℕ) : nH R b f = nH R b g := by
  let Ho : SSet.Homotopy f g :=
    { h := H
      h₀ := h₀
      h₁ := h₁
      rel := by
        ext _ ⟨⟨x, hx⟩, _⟩
        simp at hx }
  exact nH_eq_of_homologyMap_eq R b (Ho.congr_homologyMap (ModuleCat.of R R) b)

lemma vtx_zero_eq_δ_one {d : ℕ} (τ : (Δ[d] : SSet.{u}) _⦋1⦌) :
    (yonedaEquiv.symm τ).app _ (stdSimplex.obj₀Equiv.symm 0) = (Δ[d] : SSet.{u}).δ 1 τ := by
  rw [SSet.yonedaEquiv_symm_app]
  change (Δ[d] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op τ = _
  rw [const_zero_eq_δ_one]; rfl

lemma vtx_one_eq_δ_zero {d : ℕ} (τ : (Δ[d] : SSet.{u}) _⦋1⦌) :
    (yonedaEquiv.symm τ).app _ (stdSimplex.obj₀Equiv.symm 1) = (Δ[d] : SSet.{u}).δ 0 τ := by
  rw [SSet.yonedaEquiv_symm_app]
  change (Δ[d] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op τ = _
  rw [const_one_eq_δ_zero]; rfl

lemma vtxA_zero_eq_δ_one (γ : A _⦋1⦌) :
    ((SSet.yonedaEquiv.symm γ : Δ[1] ⟶ UM A)).app _ (stdSimplex.obj₀Equiv.symm 0) = (A.δ 1).hom γ := by
  rw [SSet.yonedaEquiv_symm_app]
  change (A.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).hom γ = _
  rw [const_zero_eq_δ_one]; rfl

lemma vtxA_one_eq_δ_zero (γ : A _⦋1⦌) :
    ((SSet.yonedaEquiv.symm γ : Δ[1] ⟶ UM A)).app _ (stdSimplex.obj₀Equiv.symm 1) = (A.δ 0).hom γ := by
  rw [SSet.yonedaEquiv_symm_app]
  change (A.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).hom γ = _
  rw [const_one_eq_δ_zero]; rfl

/-- **The two ends of an edge of `P_σ` give homotopic translations.** -/
theorem nH_cellTr_eq_of_edge {d : ℕ} (σ : (UM B) _⦋d⦌) (γ : A _⦋1⦌) (τ : (Δ[d] : SSet.{u}) _⦋1⦌)
    (hγ : (φ.app _).hom γ = (charMap σ).app _ τ) (b : ℕ)
    (h₀ : (φ.app _).hom ((A.δ 1).hom γ) = (charMap σ).app _ ((Δ[d] : SSet.{u}).δ 1 τ))
    (h₁ : (φ.app _).hom ((A.δ 0).hom γ) = (charMap σ).app _ ((Δ[d] : SSet.{u}).δ 0 τ)) :
    nH R b (cellTr φ σ ((A.δ 1).hom γ) ((Δ[d] : SSet.{u}).δ 1 τ) h₀) =
      nH R b (cellTr φ σ ((A.δ 0).hom γ) ((Δ[d] : SSet.{u}).δ 0 τ) h₁) := by
  let H : UM (kerObj φ) ⊗ Δ[1] ⟶ Cell (Umap φ) σ :=
    (cellIsPullback (Umap φ) σ).lift
      (addKer φ (snd _ _ ≫ (SSet.yonedaEquiv.symm γ : Δ[1] ⟶ UM A)) (fst _ _))
      (snd _ _ ≫ yonedaEquiv.symm τ) (by
        rw [addKer_comp, Category.assoc, Category.assoc, yonedaEquiv_symm_comp',
          yonedaEquiv_symm_comp']
        exact congrArg (fun x => snd _ _ ≫ yonedaEquiv.symm x) hγ)
  refine mkHomotopy_aux H ?_ ?_ b
  · refine cell_hom_ext (Umap φ) σ ?_ ?_
    · rw [Category.assoc, IsPullback.lift_fst, addKer_precomp, cellTr, IsPullback.lift_fst,
        ι₀_snd_assoc, ι₀_fst, const_comp, vtxA_zero_eq_δ_one]
    · rw [Category.assoc, IsPullback.lift_snd, ι₀_snd_assoc, cellTr, IsPullback.lift_snd,
        const_comp, vtx_zero_eq_δ_one]
  · refine cell_hom_ext (Umap φ) σ ?_ ?_
    · rw [Category.assoc, IsPullback.lift_fst, addKer_precomp, cellTr, IsPullback.lift_fst,
        ι₁_snd_assoc, ι₁_fst, const_comp, vtxA_one_eq_δ_zero]
    · rw [Category.assoc, IsPullback.lift_snd, ι₁_snd_assoc, cellTr, IsPullback.lift_snd,
        const_comp, vtx_one_eq_δ_zero]

end Cell

/-! ### All translations into an edge pullback agree on homology -/

section Theta

variable {R : Type u} [CommRing R] {A B : SimplicialObject (ModuleCat.{u} R)} (φ : A ⟶ B)
  (hφ : ∀ n, Function.Surjective (φ.app n).hom)
  (hK : Subsingleton ((moore (kerObj φ)).homology 0))

include hK in
/-- Translations by two vertices over the same vertex of `Δ[d]` agree on homology (`K`
connected). -/
theorem nH_cellTr_same_vertex {d : ℕ} (σ : (UM B) _⦋d⦌) (a a' : A _⦋0⦌)
    (j : (Δ[d] : SSet.{u}) _⦋0⦌) (h : (φ.app _).hom a = (charMap σ).app _ j)
    (h' : (φ.app _).hom a' = (charMap σ).app _ j) (b : ℕ) :
    nH R b (cellTr φ σ a j h) = nH R b (cellTr φ σ a' j h') := by
  have hmem : a' - a ∈ LinearMap.ker (φ.app (op ⦋0⦌)).hom := by
    rw [LinearMap.mem_ker, map_sub, h, h', sub_self]
  obtain ⟨v, hv1, hv0⟩ := (StableRange.subsingleton_homology_zero_iff (G := kerObj φ)).1 hK
    ⟨a' - a, hmem⟩
  have hv1' : (A.δ 1).hom v.1 = 0 := congrArg Subtype.val hv1
  have hv0' : (A.δ 0).hom v.1 = a' - a := congrArg Subtype.val hv0
  let γ : A _⦋1⦌ := (A.σ 0).hom a + v.1
  let τ : (Δ[d] : SSet.{u}) _⦋1⦌ := (Δ[d] : SSet.{u}).σ 0 j
  have hσa : ∀ i : Fin 2, (A.δ i).hom ((A.σ 0).hom a) = a := by
    intro i
    fin_cases i
    · exact SSet.δ_comp_σ_self_apply (S := UM A) 0 a
    · exact SSet.δ_comp_σ_succ_apply (S := UM A) 0 a
  have hγ : (φ.app _).hom γ = (charMap σ).app _ τ := by
    have hv : (φ.app _).hom v.1 = 0 := v.2
    rw [show γ = (A.σ 0).hom a + v.1 from rfl, map_add, hv, add_zero, show τ =
      (Δ[d] : SSet.{u}).map (SimplexCategory.σ 0).op j from rfl, sset_naturality_apply, ← h]
    exact sset_naturality_apply (Umap φ) _ a
  have e₁ : (A.δ 1).hom γ = a := by
    change (A.δ 1).hom ((A.σ 0).hom a + v.1) = a
    rw [map_add, hσa 1, hv1', add_zero]
  have e₀ : (A.δ 0).hom γ = a' := by
    change (A.δ 0).hom ((A.σ 0).hom a + v.1) = a'
    rw [map_add, hσa 0, hv0']
    abel
  have t₁ : (Δ[d] : SSet.{u}).δ 1 τ = j := SSet.δ_comp_σ_succ_apply 0 j
  have t₀ : (Δ[d] : SSet.{u}).δ 0 τ = j := SSet.δ_comp_σ_self_apply 0 j
  have key := nH_cellTr_eq_of_edge (R := R) φ σ γ τ hγ b (by rw [e₁, t₁]; exact h)
    (by rw [e₀, t₀]; exact h')
  rwa [cellTr_congr φ σ e₁ t₁ _ h, cellTr_congr φ σ e₀ t₀ _ h'] at key

lemma vertex_Δ_one_cases (j : (Δ[1] : SSet.{u}) _⦋0⦌) :
    j = stdSimplex.obj₀Equiv.symm 0 ∨ j = stdSimplex.obj₀Equiv.symm 1 := by
  obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr rfl

include hφ hK in
/-- **All translations into the pullback of an edge agree on homology.** -/
theorem nH_cellTr_const (σ : (UM B) _⦋1⦌) (a a' : A _⦋0⦌) (j j' : (Δ[1] : SSet.{u}) _⦋0⦌)
    (h : (φ.app _).hom a = (charMap σ).app _ j) (h' : (φ.app _).hom a' = (charMap σ).app _ j')
    (b : ℕ) : nH R b (cellTr φ σ a j h) = nH R b (cellTr φ σ a' j' h') := by
  obtain ⟨γ, hγ⟩ := hφ _ σ
  let τ : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  have hτ : (charMap σ).app _ τ = σ := by
    change (UM B).map (𝟙 _).op σ = σ
    rw [op_id, Functor.map_id_apply]
  have hγτ : (φ.app _).hom γ = (charMap σ).app _ τ := hγ.trans hτ.symm
  have hδ₁ : (Δ[1] : SSet.{u}).δ 1 τ = stdSimplex.obj₀Equiv.symm 0 := by
    rw [← vtx_zero_eq_δ_one]; rfl
  have hδ₀ : (Δ[1] : SSet.{u}).δ 0 τ = stdSimplex.obj₀Equiv.symm 1 := by
    rw [← vtx_one_eq_δ_zero]; rfl
  have hA : ∀ i : Fin 2, (φ.app _).hom ((A.δ i).hom γ) =
      (charMap σ).app _ ((Δ[1] : SSet.{u}).δ i τ) := by
    intro i
    rw [show (Δ[1] : SSet.{u}).δ i τ = (Δ[1] : SSet.{u}).map (SimplexCategory.δ i).op τ from rfl,
      sset_naturality_apply, hτ]
    rw [← hγ]
    exact sset_naturality_apply (Umap φ) _ γ
  have hA₁ := hA 1
  have hA₀ := hA 0
  have hedge := nH_cellTr_eq_of_edge (R := R) φ σ γ τ hγτ b hA₁ hA₀
  -- every translation agrees with the one at the initial vertex of `γ`
  have hall : ∀ (c : A _⦋0⦌) (k : (Δ[1] : SSet.{u}) _⦋0⦌)
      (hc : (φ.app _).hom c = (charMap σ).app _ k),
      nH R b (cellTr φ σ c k hc) = nH R b (cellTr φ σ _ _ hA₁) := by
    intro c k hc
    rcases vertex_Δ_one_cases k with rfl | rfl
    · rw [cellTr_congr φ σ rfl hδ₁.symm hc (hδ₁ ▸ hc)]
      exact nH_cellTr_same_vertex φ hK σ c _ _ _ _ b
    · rw [cellTr_congr φ σ rfl hδ₀.symm hc (hδ₀ ▸ hc), hedge]
      exact nH_cellTr_same_vertex φ hK σ c _ _ _ _ b
  rw [hall a j h, hall a' j' h']

variable (b : ℕ)

omit [CommRing R] in
/-- A map of simplicial sets which is an isomorphism induces isomorphisms on normalized
homology. -/
instance isIso_nH_of_isIso {R : Type u} [CommRing R] {Z W : SSet.{u}} (f : Z ⟶ W) [IsIso f] :
    IsIso (nH R b f) :=
  (quasiIsoAt_iff_isIso_homologyMap _ b).1 inferInstance

/-- The chosen lift of a vertex. -/
def liftV (y : (UM B) _⦋0⦌) : A _⦋0⦌ := (hφ _ y).choose

lemma liftV_spec (y : (UM B) _⦋0⦌) : (φ.app _).hom (liftV φ hφ y) = y := (hφ _ y).choose_spec

/-- **The trivialization** `θ_τ : H_b((U φ)⁻¹(τ(0))) ⟶ H_b(U K)`: the inverse of a
translation. -/
def θ (τ : (UM B) _⦋0⦌) : Coef R b (Umap φ) τ ⟶ NH R b (UM (kerObj φ)) :=
  inv (nH R b (transl φ (liftV φ hφ (vertex0 τ)) (vertex0 τ) (liftV_spec φ hφ _)))

instance (τ : (UM B) _⦋0⦌) : IsIso (θ φ hφ b τ (R := R)) := by
  unfold θ; infer_instance

variable [Fibration (Umap φ)]

include hK in
/-- **The trivialization is compatible with the face coefficients of the twisted chains.** -/
theorem faceCoef_comp_θ (σ : (UM B) _⦋1⦌) :
    (faceCoef R b (Umap φ) σ 0).hom ≫ θ φ hφ b ((UM B).δ 0 σ) =
      (faceCoef R b (Umap φ) σ 1).hom ≫ θ φ hφ b ((UM B).δ 1 σ) := by
  have key : ∀ i : Fin 2, (faceCoef R b (Umap φ) σ i).hom ≫ θ φ hφ b ((UM B).δ i σ) ≫
      nH R b (cellTr φ σ (liftV φ hφ (vertex0 ((UM B).δ i σ)))
        ((SSet.stdSimplex.map (SimplexCategory.δ i)).app _ (v0 0))
        ((liftV_spec φ hφ _).trans (vertex0_map σ (SimplexCategory.δ i)).symm)) =
      nH R b (fibreToCellAt (Umap φ) σ (v0 1) (vertex0 σ) rfl) := by
    intro i
    rw [← transl_fibreToCellAt φ σ _ _ (vertex0 ((UM B).δ i σ)) (liftV_spec φ hφ _)
      (vertex0_map σ (SimplexCategory.δ i)), nH_comp, θ, IsIso.inv_hom_id_assoc]
    exact simplexTransport_hom_nH R b (Umap φ) σ _ _ _ _ _ _
  have hC := nH_cellTr_const (R := R) φ hφ hK σ (liftV φ hφ (vertex0 ((UM B).δ 0 σ)))
    (liftV φ hφ (vertex0 ((UM B).δ 1 σ)))
    ((SSet.stdSimplex.map (SimplexCategory.δ 0)).app _ (v0 0))
    ((SSet.stdSimplex.map (SimplexCategory.δ 1)).app _ (v0 0))
    ((liftV_spec φ hφ _).trans (vertex0_map σ (SimplexCategory.δ 0)).symm)
    ((liftV_spec φ hφ _).trans (vertex0_map σ (SimplexCategory.δ 1)).symm) b
  have hiso : IsIso (nH R b (cellTr φ σ (liftV φ hφ (vertex0 ((UM B).δ 0 σ)))
      ((SSet.stdSimplex.map (SimplexCategory.δ 0)).app _ (v0 0))
      ((liftV_spec φ hφ _).trans (vertex0_map σ (SimplexCategory.δ 0)).symm))) := by
    rw [← transl_fibreToCellAt φ σ _ _ (vertex0 ((UM B).δ 0 σ)) (liftV_spec φ hφ _)
      (vertex0_map σ (SimplexCategory.δ 0)), nH_comp]
    have h1 := isIso_nH_of_isIso (R := R) b
      (transl φ (liftV φ hφ (vertex0 ((UM B).δ 0 σ))) _ (liftV_spec φ hφ _))
    have h2 : IsIso (nH R b (fibreToCellAt (Umap φ) σ _ _
      (vertex0_map σ (SimplexCategory.δ 0)))) := isIso_nH_fibreToCellAt R b _ _ _ _ _
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2
  have k₀ := key 0
  have k₁ := key 1
  rw [← hC] at k₁
  rw [← Category.assoc] at k₀ k₁
  exact (cancel_mono _).1 (k₀.trans k₁.symm)

end Theta

end StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence
