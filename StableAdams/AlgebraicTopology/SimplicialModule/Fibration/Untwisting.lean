module

public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Coefficients.NormalizedChainMap
public import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.Trivialization
public import StableAdams.AlgebraicTopology.SimplicialModule.Fibration.Surjection
public import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.TwistedChainsNaturality
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.Completion.StableRange.Kernel
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Untwisting linear fibrations, naturally

For a degreewise surjective map `φ : A ⟶ B` of simplicial modules with connected kernel `K`, the
inverse translations `θ_y : H_b((U φ)⁻¹ y) ≅ H_b(U K)` trivialize the local system of `U φ`
(`ProConvergence.faceCoef_comp_θ`). Here:

* `nH_transl_same`: two translations into the same fibre agree on homology (`K` connected);
* `kerMap`: the map of kernels induced by a commutative square of simplicial modules;
* **`θD_naturality`**: for a square `α ≫ φ' = φ ≫ β` of surjections with connected kernels, the
  trivializations intertwine the fibre maps with `H_b(U κ)`, `κ` the induced map of kernels;
* **`untwistX_naturality`**: hence the untwisting isomorphism of twisted chains with Mathlib's
  normalized chains carries the twisted map of the square to `N(β; H_b(U κ))`.
-/

open CategoryTheory Limits Simplicial HomotopicalAlgebra Opposite MonoidalCategory
  CartesianMonoidalCategory

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.WeightSS

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel
 StableAdams.ArithmeticFractureSquare.FilteredSpectral StableAdams.ArithmeticFractureSquare.SimplicialFiltration
  StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized

local notation "UM" => StableAdams.ArithmeticFractureSquare.SimplicialModel.U

variable {R : Type u} [CommRing R]

/-! ### Translations into one fibre agree on homology -/

section Transl

variable {A B : SimplicialObject (ModuleCat.{u} R)} (φ : A ⟶ B)
  (hK : Subsingleton ((moore (kerObj φ)).homology 0))

include hK in
/-- **Two translations into the same fibre agree on homology** when the kernel is connected. -/
theorem nH_transl_same (a a' : A _⦋0⦌) (y : (UM B) _⦋0⦌) (h : (φ.app _).hom a = y)
    (h' : (φ.app _).hom a' = y) (b : ℕ) :
    nH R b (transl φ a y h) = nH R b (transl φ a' y h') := by
  have hmem : a' - a ∈ LinearMap.ker (φ.app (op ⦋0⦌)).hom := by
    rw [LinearMap.mem_ker, map_sub, h, h', sub_self]
  obtain ⟨v, hv1, hv0⟩ := (StableRange.subsingleton_homology_zero_iff (G := kerObj φ)).1 hK
    ⟨a' - a, hmem⟩
  have hv1' : (A.δ 1).hom v.1 = 0 := congrArg Subtype.val hv1
  have hv0' : (A.δ 0).hom v.1 = a' - a := congrArg Subtype.val hv0
  let γ : A _⦋1⦌ := (A.σ 0).hom a + v.1
  have hσa : ∀ i : Fin 2, (A.δ i).hom ((A.σ 0).hom a) = a := by
    intro i
    fin_cases i
    · exact SSet.δ_comp_σ_self_apply (S := UM A) 0 a
    · exact SSet.δ_comp_σ_succ_apply (S := UM A) 0 a
  have hγ : (φ.app _).hom γ = (UM B).σ 0 y := by
    have hv : (φ.app _).hom v.1 = 0 := v.2
    rw [show γ = (A.σ 0).hom a + v.1 from rfl, map_add, hv, add_zero, ← h]
    exact sset_naturality_apply (Umap φ) _ a
  have e₁ : (A.δ 1).hom γ = a := by
    change (A.δ 1).hom ((A.σ 0).hom a + v.1) = a
    rw [map_add, hσa 1, hv1', add_zero]
  have e₀ : (A.δ 0).hom γ = a' := by
    change (A.δ 0).hom ((A.σ 0).hom a + v.1) = a'
    rw [map_add, hσa 0, hv0']
    abel
  have hy : (SSet.yonedaEquiv.symm ((UM B).σ 0 y) : Δ[1] ⟶ UM B) = SSet.const y := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change (UM B).map (SimplexCategory.σ 0).op y = (UM B).map _ y
    rw [show (SimplexCategory.σ (0 : Fin 1) : ⦋1⦌ ⟶ ⦋0⦌) = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 from
      SimplexCategory.isTerminalZero.hom_ext _ _]
  let H : UM (kerObj φ) ⊗ Δ[1] ⟶ (fibre (Umap φ) y : SSet.{u}) :=
    liftFibre y (addKer φ (snd _ _ ≫ (SSet.yonedaEquiv.symm γ : Δ[1] ⟶ UM A)) (fst _ _)) (by
      rw [addKer_comp, Category.assoc, yonedaEquiv_symm_comp']
      have hγ' : (Umap φ).app _ γ = (UM B).σ 0 y := hγ
      rw [hγ', hy, comp_const])
  refine mkHomotopy_aux H ?_ ?_ b
  · rw [← cancel_mono (fibre (Umap φ) y).ι]
    rw [Category.assoc, liftFibre_ι, transl, liftFibre_ι, addKer_precomp, ι₀_snd_assoc, ι₀_fst,
      const_comp, vtxA_zero_eq_δ_one, e₁]
  · rw [← cancel_mono (fibre (Umap φ) y).ι]
    rw [Category.assoc, liftFibre_ι, transl, liftFibre_ι, addKer_precomp, ι₁_snd_assoc, ι₁_fst,
      const_comp, vtxA_one_eq_δ_zero, e₀]

end Transl

/-! ### Squares of linear fibrations -/

section Square

variable {A B A' B' : SimplicialObject (ModuleCat.{u} R)} (φ : A ⟶ B) (φ' : A' ⟶ B')
  (α : A ⟶ A') (β : B ⟶ B') (sq : α ≫ φ' = φ ≫ β)

/-- The map of kernels induced by a commutative square. -/
def kerMap : kerObj φ ⟶ kerObj φ' :=
  kerLift φ' (kerι φ ≫ α) fun n x => by
    have := congrArg (fun f => (f.app n).hom x.1) sq
    simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply] at this
    change (φ'.app n).hom ((α.app n).hom x.1) = 0
    rw [this, x.2, map_zero]

@[simp] lemma kerMap_app_val {n : SimplexCategoryᵒᵖ} (x : (kerObj φ).obj n) :
    (((kerMap φ φ' α β sq).app n).hom x).1 = (α.app n).hom x.1 := rfl

include sq in
lemma Umap_w : Umap α ≫ Umap φ' = Umap φ ≫ Umap β := by
  change Umap (α ≫ φ') = Umap (φ ≫ β)
  rw [sq]

include sq in
lemma app_w (n : SimplexCategoryᵒᵖ) (x : A.obj n) :
    (φ'.app n).hom ((α.app n).hom x) = (β.app n).hom ((φ.app n).hom x) := by
  have := congrArg (fun f => (f.app n).hom x) sq
  simpa only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply] using this

/-- **Translation commutes with the square**: `α (k + a) = κ k + α a`. -/
lemma transl_fibreMap (a : A _⦋0⦌) (y : (UM B) _⦋0⦌) (h : (φ.app _).hom a = y) :
    transl φ a y h ≫ fibreMapOverBase (Umap φ) (Umap φ') (Umap α) (Umap β) (Umap_w φ φ' α β sq)
        y ((Umap β).app _ y) rfl =
      Umap (kerMap φ φ' α β sq) ≫ transl φ' ((α.app _).hom a) ((Umap β).app _ y)
        ((app_w φ φ' α β sq _ a).trans (congrArg (β.app _).hom h)) := by
  rw [← cancel_mono (fibre (Umap φ') ((Umap β).app _ y)).ι, Category.assoc, fibreMapOverBase_ι]
  ext r k
  change (α.app r).hom ((transl φ a y h).app r k).1 =
    ((transl φ' ((α.app _).hom a) ((Umap β).app _ y)
      ((app_w φ φ' α β sq _ a).trans (congrArg (β.app _).hom h))).app r
        (((kerMap φ φ' α β sq).app r).hom k)).1
  rw [transl_app_val, transl_app_val, map_add, kerMap_app_val, app_degAt]

variable [Fibration (Umap φ)] [Fibration (Umap φ')] (hφ : ∀ n, Function.Surjective (φ.app n).hom)
  (hφ' : ∀ n, Function.Surjective (φ'.app n).hom)
  (hK' : Subsingleton ((moore (kerObj φ')).homology 0)) (b : ℕ)

/-- The vertex-indexed trivialization. -/
abbrev θD : ∀ y : (UM B) _⦋0⦌, NH R b (fibre (Umap φ) y : SSet.{u}) ⟶ NH R b (UM (kerObj φ)) :=
  θv R b (Umap φ) (NH R b (UM (kerObj φ))) (θ φ hφ b)

omit [Fibration (Umap φ)] [Fibration (Umap φ')] in
lemma fibreCongr_inv_transl {y₁ y₂ : (UM B) _⦋0⦌} (e : y₁ = y₂) (a : A _⦋0⦌)
    (h : (φ.app _).hom a = y₂) :
    (fibreCongr R b (Umap φ) e).hom ≫ inv (nH R b (transl φ a y₂ h)) =
      inv (nH R b (transl φ a y₁ (h.trans e.symm))) := by
  subst e
  simp

omit [Fibration (Umap φ)] [Fibration (Umap φ')] in
lemma θD_eq (y : (UM B) _⦋0⦌) :
    θD φ hφ b y = inv (nH R b (transl φ (liftV φ hφ (vertex0 y)) y
      ((liftV_spec φ hφ _).trans (vertex0_vertex y)))) := by
  change (fibreCongr R b (Umap φ) (vertex0_vertex y).symm).hom ≫ inv (nH R b (transl φ _ _ _)) = _
  rw [fibreCongr_inv_transl]

omit [Fibration (Umap φ)] [Fibration (Umap φ')] in
include hK' in
/-- **The trivializations are natural** for the square, with `H_b(U κ)` on the kernels. -/
theorem θD_naturality (y : (UM B) _⦋0⦌) :
    nH R b (fibreMapOverBase (Umap φ) (Umap φ') (Umap α) (Umap β) (Umap_w φ φ' α β sq)
        y ((Umap β).app _ y) rfl) ≫ θD φ' hφ' b ((Umap β).app _ y) =
      θD φ hφ b y ≫ nH R b (Umap (kerMap φ φ' α β sq)) := by
  rw [θD_eq, θD_eq, IsIso.eq_inv_comp, ← Category.assoc, ← nH_comp, transl_fibreMap φ φ' α β sq,
    nH_comp, Category.assoc, nH_transl_same φ' hK' _ (liftV φ' hφ' (vertex0 ((Umap β).app _ y))) _ _
      ((liftV_spec φ' hφ' _).trans (vertex0_vertex _)) b, IsIso.hom_inv_id, Category.comp_id]

omit [Fibration (Umap φ)] [Fibration (Umap φ')] in
include hK' in
theorem θD_naturality' (y : (UM B) _⦋0⦌) (y' : (UM B') _⦋0⦌) (e : (Umap β).app _ y = y') :
    nH R b (fibreMapOverBase (Umap φ) (Umap φ') (Umap α) (Umap β) (Umap_w φ φ' α β sq)
        y y' e) ≫ θD φ' hφ' b y' =
      θD φ hφ b y ≫ nH R b (Umap (kerMap φ φ' α β sq)) := by
  subst e
  exact θD_naturality φ φ' α β sq hφ hφ' hK' b y

include hK' in
/-- **Untwisting is natural**: the twisted map of the square corresponds to `N(β; H_b(U κ))`. -/
theorem untwistX_naturality (a : ℕ) (c : TwC R b (Umap φ) a) :
    untwistX R b (Umap φ') _ (θD φ' hφ' b) a
        (twistedMapX R b (Umap φ) (Umap φ') (Umap α) (Umap β) (Umap_w φ φ' α β sq) a c) =
      ((nCoef (UM B) (nH R b (Umap (kerMap φ φ' α β sq))) ≫
        SSet.normalizedChainComplexMap (Umap β) _).f a).hom (untwistX R b (Umap φ) _ (θD φ hφ b) a c) := by
  classical
  induction c using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | of σ k =>
    have hgen : DirectSum.of (fun σ : (UM B).nonDegenerate a => Coef R b (Umap φ) σ.1) σ k =
        gen R b (Umap φ) σ.1 k := by
      rw [gen_of_mem R b (Umap φ) σ.1 σ.2]
      rfl
    rw [hgen, twistedMapX_gen, untwistX_gen, untwistX_gen]
    change (θD φ' hφ' b (vertex0 ((Umap β).app _ σ.1)) ≫ (UM B').ιNormalizedChainComplex _).hom
        ((coefMap R b (Umap φ) (Umap φ') (Umap α) (Umap β) (Umap_w φ φ' α β sq) σ.1).hom k) =
      ((θD φ hφ b (vertex0 σ.1) ≫ (UM B).ιNormalizedChainComplex σ.1) ≫
        (nCoef (UM B) (nH R b (Umap (kerMap φ φ' α β sq))) ≫
          SSet.normalizedChainComplexMap (Umap β) _).f a).hom k
    rw [Category.assoc, HomologicalComplex.comp_f, ι_nCoef_f_assoc,
      SSet.ι_normalizedChainComplexMap_f, ← Category.assoc, ← θD_naturality' φ φ' α β sq hφ hφ' hK' b
        (vertex0 σ.1) (vertex0 ((Umap β).app _ σ.1)) (vertex0_naturality (Umap β) σ.1)]
    rfl

end Square

end StableAdams.ArithmeticFractureSquare.BKCompleteness.WeightSS
