module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.Restriction
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.JInverseTwoOutOfThree
import StableAdams.AlgebraicTopology.SimplicialNerve.DiscreteSimplicialCategory
import StableAdams.AlgebraicTopology.SimplicialCategory.StandardLocalization.AugmentationWeakEquivalence
import StableAdams.AlgebraicTopology.SimplicialNerve.DwyerKanEquivalence
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectOpposite
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The source map `t_C` is a categorical equivalence, and `u_S` inverts `W`

For an ordinary category `C` (`X : Cat.{u, u}`), `R_• C = FreeResolutionCoherentNerve.FreeResSC.RC X`, the retained source
map `σ_C : N C ⟶ N_hc R_• C` (`FreeResolutionCoherentNerve.CohSrc.sigma`) and the actual unit `η` of `Q = Sing |-|`
(`SimplicialIndexBarEvaluation.SCatQ.unit`):

* `tC X = σ_C ≫ N_hc(η_{RC}) : N C ⟶ N_hc Q R_• C`, the specified map;
* `qeps_isDK`: `Q ε : Q R_• C ⥤ Q C^{disc}` is a Dwyer–Kan equivalence (`ε = epsF X` homwise weak by
  the retained extra-degeneracy contraction `FreeResolutionHammockComparison.AugW.weak_epsR_hom`, identity on objects);
* **`tC_eps`** (exact): `t_C ≫ N_hc(Q ε) = (N C ⟶ N_hc C^{disc}) ≫ N_hc(η_{C^{disc}})`;
* **`tC_t2`**: `t_C` is a categorical equivalence (`CET.T2`, actual `J`-inverse);
* `hcl X W = N_hc(Q ℓ)` with `ℓ = lFun (markR X W) : R_• C ⥤ S(C, W)`;
* **`uS_marked'`**: `u_S` sends every arrow of `W` to an equivalence edge, unconditionally
  (from `StandardLocalizationComparison.StdLocEq.uS_isEquivEdge`).
-/

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  SimplicialCategory EnrichedCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FreeResolutionClassBijection

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockInvariance.HamInv StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.SCatQ
  StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.FreeResSC StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.CohSrc StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc

variable (X : Cat.{u, u})

/-- **`t_C = N_hc(η_{RC}) σ_C : N C ⟶ N_hc Q R_• C`.** -/
def tC : nerve X ⟶ SimplicialNerve (QCat (RC X)) := sigma X ≫ nhcMap (unit (RC X))

/-- `ε : R_• C ⥤ C^{disc}` is weak on every hom simplicial set. -/
theorem epsF_weak (x y : RC X) : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((epsF X).map x y) :=
  FreeResolutionHammockComparison.AugW.weak_epsR_hom X (⊤ : MorphismProperty X) x y

open StableAdams.GammaSpaceHomotopyTheory.HammockEnrichmentDwyerKan.DK in
/-- **`Q ε` is a Dwyer–Kan equivalence.** -/
theorem qeps_isDK : IsDKEquivalence (qMap (epsF X)) :=
  isDKEquivalence_of_weak (fun a b => LocalizedFunctorJHomotopy.qo_weak' _ (epsF_weak X (ofQ a) (ofQ b)))
    fun y => ⟨toQ (C := RC X) (ofQ (C := ConstSC (X : Type u)) y), rfl⟩

/-- **`N_hc(Q ε)` is a categorical equivalence.** -/
theorem hcQeps_t2 : CET.T2 (CoherentNerveDwyerKanRecognition.hcF (qMap (epsF X))) :=
  (CoherentNerveDwyerKanRecognition.isCatEquivJ_hcMap_of_isDKEquivalence _ (qeps_isDK X)).2

/-- **The exact triangle** `N_hc(Q ε) t_C = N_hc(η_{C^{disc}}) ∘ (N C ⟶ N_hc C^{disc})`. -/
theorem tC_eps : tC X ≫ CoherentNerveDwyerKanRecognition.hcF (qMap (epsF X)) =
    MappingComplexComponents.nerveToCoherent (ConstSC (X : Type u)) ≫ CoherentNerveDwyerKanRecognition.hcF (unit (ConstSC (X : Type u))) := by
  change sigma X ≫ nhcMap (unit (RC X)) ≫ nhcMap (qMap (epsF X)) = _
  rw [← nhcMap_comp, ← unit_naturality, nhcMap_comp, ← Category.assoc]
  exact congrArg (fun t => t ≫ nhcMap (unit (ConstSC (X : Type u)))) (sigma_eps (X := X))

/-- `t_C` is a categorical
equivalence. -/
theorem tC_t2 : CET.T2 (tC X) := by
  refine HammockUniversalProperty.t2_of_comp_right (hcQeps_t2 X) ?_
  rw [tC_eps]
  exact HammockUniversalProperty.t2_comp (nerveToCoherent_t2 _) (unitDisc_t2 _)

variable (W : MorphismProperty X) [W.IsMultiplicative]

/-- `N_hc(Q ℓ) : N_hc Q R_• C ⟶ N_hc Q S(C, W)`. -/
abbrev hcl : SimplicialNerve (QCat (RC X)) ⟶ SimplicialNerve (QCat (SC X W)) :=
  CoherentNerveDwyerKanRecognition.hcF (qMap (lFun (markR X W)))

/-- **`u_S` inverts `W`**, unconditionally: every marked arrow goes to an equivalence edge of the
quasicategory `N_hc Q S(C, W)`. -/
theorem uS_marked' :
    ∀ w ∈ MarkedCoreRestriction.markN.{u, u} (A := (X : Type u)) W,
      IsEquivEdge (SSet.Edge.mk' ((uS X W).app _ w)) := by
  intro w hw
  have h := StandardLocalizationComparison.StdLocEq.uS_isEquivEdge (X := X) (W := W) (w : ComposableArrows X 1).hom hw
  refine (isEquivEdge_congr _ _ ?_).1 h
  change (uS X W).app (op ⦋1⦌) (ComposableArrows.mk₁ (w : ComposableArrows X 1).hom) =
    (uS X W).app (op ⦋1⦌) w
  congr 1
  exact ComposableArrows.mk₁_hom (w : ComposableArrows X 1)

end StableAdams.GammaSpaceHomotopyTheory.FreeResolutionClassBijection
