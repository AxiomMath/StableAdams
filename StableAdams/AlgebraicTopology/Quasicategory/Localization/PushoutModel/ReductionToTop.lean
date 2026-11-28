module

public import StableAdams.AlgebraicTopology.SimplicialCategory.StandardLocalization.TransportAlongIso
public import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.Subcomplex
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The total marking at `W = ⊤` and the total localization along `liftW`

* `markN_top_all`: for a category `Y`, the marking `markN Y ⊤` is total (every string of `Y` lifts
  to the wide subcategory `WC Y ⊤`: `liftTop`, `iW_top_surj`);
* `SMap_id_weak`: `S(𝟭)` between two total markings of a simplicial category is a homwise weak
  equivalence;
* `tLiftW X W : T(N W) ⟶ T(L')`: the total localization of `𝔖 liftW`.
-/

open CategoryTheory Limits Simplicial Opposite SimplicialCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.TotalMarkingReduction

open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.LocalizationPushoutModel StableAdams.GammaSpaceHomotopyTheory.PushoutModelStrictComparison
  StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair StableAdams.GammaSpaceHomotopyTheory.PushoutModelSubcomplex StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.SLocU
  StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.StdLocNat StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord

/-! ### Totality at `W = ⊤` -/

section Top

variable (Y : Cat.{u, u})

/-- A composable string of `Y` as one of `WC Y ⊤`. -/
def liftTop {n : ℕ} (x : (nerve Y) _⦋n⦌) : (nerve (WC Y ⊤)) _⦋n⦌ where
  obj k := (⟨x.obj k⟩ : WideSubcategory (⊤ : MorphismProperty Y))
  map f := ⟨x.map f, trivial⟩
  map_id k := by
    apply WideSubcategory.hom_ext
    exact x.map_id k
  map_comp f g := by
    apply WideSubcategory.hom_ext
    exact x.map_comp f g

lemma iW_top_surj (n : ℕ) : Function.Surjective ((iW Y ⊤).app (op ⦋n⦌)) := fun x =>
  ⟨liftTop Y x, rfl⟩

lemma markN_top_all : AllMarked (markN Y ⊤) :=
  markL_all_of_surj (iW Y ⊤) (iW_surj0 Y ⊤) (iW_top_surj Y)

end Top

/-! ### Generic identities of simplicial functors -/

section Id

variable {O P : Type*} [EnrichedCategory SSet.{u} O] [EnrichedCategory SSet.{u} P]

lemma id_comp_id :
    (EnrichedFunctor.id SSet.{u} O).comp SSet.{u} (EnrichedFunctor.id SSet.{u} O) =
      EnrichedFunctor.id SSet.{u} O :=
  EnrichedFunctor.ext _ (fun _ => rfl) fun _ _ => by
    simp [EnrichedFunctor.comp, EnrichedFunctor.id]

variable {C : Type u} [Category.{u} C] [SimplicialCategory C]

/-- `S(𝟭)` between two total markings is a homwise weak equivalence. -/
lemma SMap_id_weak {M M' : DegMarking C} (hM : AllMarked M) (hM' : AllMarked M')
    (a b : SCatM M) :
    SSetW.IsWeakEquivalence
      ((SMap (EnrichedFunctor.id SSet.{u} C) (markF_all M hM' _)).map a b) :=
  SMap_weak_of_inv _ _ (markF_all M hM' _) (markF_all M' hM _) id_comp_id id_comp_id a b

end Id

/-! ### The total localization along `liftW` -/

variable (X : Cat.{u, u}) (W : MorphismProperty X) [W.IsMultiplicative]

/-- **`T(N W) ⟶ T(L')`**, the total localization of `𝔖 liftW`. -/
abbrev tLiftW : EnrichedFunctor SSet.{u} (SCatM (tot (nerve (WC X W))))
    (SCatM (tot (LW X W : SSet.{u}))) :=
  SMap (rigS (liftW X W)) (markF_all _ (markL_id_all _) _)

end StableAdams.GammaSpaceHomotopyTheory.TotalMarkingReduction
