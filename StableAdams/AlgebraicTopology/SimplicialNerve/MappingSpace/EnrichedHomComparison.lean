module

public import StableAdams.AlgebraicTopology.SimplicialNerve.PinchedCube.ULiftRightHomKan
public import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.Naturality
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.Tactic.Extensions

@[expose] public section

/-!

# The coherent right and full mapping-space comparison

For a locally Kan simplicial category `C` (objects in `Type u`) and vertices `x, y` of `N_hc C`, with
`K = C(x, y)`: the delivered identifications `Map^R ≅ R_{S₊} K`, `Map ≅ R_W K` (under which the right
pinch is `ρ^*`) and the pinched/prism theorem give the canonical maps
`K →κ Map^R_{N_hc C}(x, y) →pinch^* Map_{N_hc C}(x, y)` as weak equivalences of Kan complexes; `κ` sends
`a : Δ[n] → K` to the mixed interval map corresponding to `ψ_n ≫ a`, and both maps are natural in
enriched functors.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification.Univ

universe u

namespace CoherentCmpU

open SSet StableAdams.GammaSpaceHomotopyTheory CoherentMapRes MappingSpace PinchedKanU CoherentMapResU PinchedU Pinched CubeNerve Binerve CoherentHorn

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable {O : Type u} [EnrichedCategory SSet.{u} O] (x y : (hcNerve.{u, u} O) _⦋0⦌)

/-- **`κ : C(x, y) → Map^R_{N_hc C}(x, y)`**: `a ↦` the mixed interval map of `ψ_n ≫ a`. -/
noncomputable def kappa : KH x y ⟶ RMap x y := psiStarU (KH x y) ≫ (rightMapIsoFixU x y).inv

lemma rightPinch_eq : rightPinch x y =
    (rightMapIsoFixU x y).hom ≫ rhoFixU (KH x y) ≫ (fullMapIsoFixU x y).inv := by
  rw [← Category.assoc, ← CoherentMapResU.coherent_mapping_space_resolution_identification_fixed, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-! ### Naturality -/

lemma RSIso_post {K K' : SSet.{u}} (φ : K ⟶ K') :
    RSpost.{u, u} φ ≫ (RSIsoU K').hom = (RSIsoU K).hom ≫ RSmapU φ := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun g => ?_)
  apply ULift.ext
  change (spIsoL U.unop.len).inv ≫ g.down ≫ φ = ((spIsoL U.unop.len).inv ≫ g.down) ≫ φ
  rw [Category.assoc]

variable {O' : Type u} [EnrichedCategory SSet.{u} O'] (H : EnrichedFunctor SSet.{u} O O')

lemma rightMapIsoFix_natural :
    rmapPost (DiscreteHc.hcMap H) x y ≫ (rightMapIsoFixU (Hv H x) (Hv H y)).hom =
      (rightMapIsoFixU x y).hom ≫ RSmapU (H.map (vo x) (vo y)) := by
  unfold rightMapIsoFixU
  rw [Iso.trans_hom, Iso.trans_hom]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (rightMapIso_natural H)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (RSIso_post (H.map (vo x) (vo y)))).trans ?_)))
  exact (Category.assoc _ _ _).symm

/-- **`κ` is natural in enriched functors.** -/
theorem kappa_natural :
    H.map (vo x) (vo y) ≫ kappa (Hv H x) (Hv H y) = kappa x y ≫ rmapPost (DiscreteHc.hcMap H) x y := by
  have e := rightMapIsoFix_natural x y H
  have e' : (rightMapIsoFixU x y).inv ≫ rmapPost (DiscreteHc.hcMap H) x y =
      RSmapU (H.map (vo x) (vo y)) ≫ (rightMapIsoFixU (Hv H x) (Hv H y)).inv := by
    exact (Iso.inv_comp_eq _).2 (((Iso.eq_comp_inv _).2 e).trans (Category.assoc _ _ _))
  unfold kappa
  rw [Category.assoc, e']
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (psiStarU_natural (H.map (vo x) (vo y)))).trans
    (Category.assoc _ _ _))

variable [SSet.KanComplex (KH x y)]

theorem kappa_weq : SSetW.IsWeakEquivalence (kappa x y) := by
  have h := psiStarU_weq (KH x y)
  rw [← KanQuillen.weakEquivalence_iff] at h ⊢
  haveI := weq_iso_inv (rightMapIsoFixU x y)
  unfold kappa
  infer_instance

theorem rightPinch_weq : SSetW.IsWeakEquivalence (rightPinch x y) := by
  have h := rhoFixU_weq (KH x y)
  rw [← KanQuillen.weakEquivalence_iff] at h ⊢
  haveI := weq_iso (rightMapIsoFixU x y)
  haveI := weq_iso_inv (fullMapIsoFixU x y)
  rw [rightPinch_eq]
  infer_instance

end CoherentCmpU

end StableAdams.SectionedFibrationClassification.Univ
