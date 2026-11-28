module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Assembling the Kan–Quillen model structure

The exact interface: the model structure on `SSet` whose cofibrations are the monomorphisms
(`SSet.modelCategoryQuillen` scoped instance), whose fibrations are `J.rlp` (same), and whose
weak equivalences are `SSetW.weakEquivalences` (geometric realization is a weak homotopy
equivalence).

Everything except two classical facts is proved here unconditionally (CM1, CM2, CM3, both
functorial factorizations into the correct *left/right* classes, `I.rlp ≤ W`, all-object
cofibrancy), together with `anodyneExtensions ≤ W` (`Anodyne.lean`) and `I.rlp ≤ W`
(`TrivialFibration.lean`). The single remaining classical fact is isolated as `KeyFacts`:

* `trivialFibration_of_fibration`: a Kan fibration whose realization is a weak homotopy
  equivalence has the right lifting property against all boundary inclusions.

`modelCategoryOfKeyFacts` builds the model category from it; `KeyFacts` itself is proved as
`keyFacts` in `ModelStructure.lean`.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace KanQuillen

open SSet SSet.modelCategoryQuillen

/-- The weak equivalences of the Kan–Quillen structure. -/
scoped instance categoryWithWeakEquivalences : CategoryWithWeakEquivalences SSet.{u} :=
  ⟨SSetW.weakEquivalences⟩

lemma weakEquivalences_eq : weakEquivalences SSet.{u} = SSetW.weakEquivalences := rfl

lemma weakEquivalence_iff {X Y : SSet.{u}} (f : X ⟶ Y) :
    WeakEquivalence f ↔ SSetW.IsWeakEquivalence f :=
  HomotopicalAlgebra.weakEquivalence_iff f

/-- The classical fact needed for the Kan–Quillen structure, beyond what is proved here. -/
structure KeyFacts : Prop where
  trivialFibration_of_fibration :
    ∀ {X Y : SSet.{u}} (p : X ⟶ Y), J.rlp p → SSetW.IsWeakEquivalence p → I.rlp p

instance : (weakEquivalences SSet.{u}).HasTwoOutOfThreeProperty := by
  rw [weakEquivalences_eq]; infer_instance

instance : (weakEquivalences SSet.{u}).IsStableUnderRetracts := by
  rw [weakEquivalences_eq]; infer_instance

/-- Trivial fibrations in the sense of the structure are exactly `I.rlp`, given `KeyFacts`. -/
lemma rlp_I_le_trivialFibrations : I.{u}.rlp ≤ trivialFibrations SSet.{u} :=
  fun _ _ _ hp => ⟨rlp_I_le_rlp_J _ hp, rlp_I_le_weakEquivalences _ hp⟩

lemma trivialFibrations_le_rlp_I (h : KeyFacts.{u}) : trivialFibrations SSet.{u} ≤ I.rlp :=
  fun _ _ _ hp => h.trivialFibration_of_fibration _ hp.1 hp.2

lemma anodyne_le_trivialCofibrations :
    anodyneExtensions.{u} ≤ trivialCofibrations SSet.{u} :=
  fun _ _ _ hi => ⟨anodyneExtensions_le_monomorphisms _ hi, anodyneExtensions_le_weakEquivalences _ hi⟩

instance hasFunctorialFactorization_cofibrations_rlpI :
    HasFunctorialFactorization (cofibrations SSet.{u}) I.{u}.rlp := by
  rw [cofibrations_eq]; infer_instance

/-- **CM5b**, unconditionally: functorial `(cofibration, trivial fibration)` factorizations. -/
instance hasFunctorialFactorization_cofibrations_trivialFibrations :
    HasFunctorialFactorization (cofibrations SSet.{u}) (trivialFibrations SSet.{u}) where
  nonempty_functorialFactorizationData :=
    ⟨(functorialFactorizationData (cofibrations SSet.{u}) I.{u}.rlp).ofLE le_rfl
      rlp_I_le_trivialFibrations⟩

/-- **CM5a**, unconditionally: functorial `(trivial cofibration, fibration)` factorizations. -/
instance hasFunctorialFactorization_trivialCofibrations_fibrations :
    HasFunctorialFactorization (trivialCofibrations SSet.{u}) (fibrations SSet.{u}) where
  nonempty_functorialFactorizationData :=
    ⟨(functorialFactorizationData anodyneExtensions.{u} (fibrations SSet.{u})).ofLE
      anodyne_le_trivialCofibrations le_rfl⟩

/-- **CM4b**, from `KeyFacts`. -/
lemma hasLiftingProperty_of_trivialFibration (h : KeyFacts.{u}) {A B X Y : SSet.{u}} (i : A ⟶ B)
    (p : X ⟶ Y) [Cofibration i] [Fibration p] [WeakEquivalence p] : HasLiftingProperty i p := by
  have hp : I.rlp p := trivialFibrations_le_rlp_I h _
    ⟨mem_fibrations p, (weakEquivalence_iff p).1 inferInstance⟩
  rw [← rlp_monomorphisms] at hp
  exact hp _ (monomorphisms.infer_property i)

/-- **CM4a**, from `KeyFacts`: by the retract argument, every trivial cofibration is a retract of
an anodyne extension. -/
lemma trivialCofibrations_le_anodyne (h : KeyFacts.{u}) :
    trivialCofibrations SSet.{u} ≤ anodyneExtensions := by
  intro A B i ⟨hc, hw⟩
  let F := (functorialFactorizationData anodyneExtensions.{u} (fibrations SSet.{u})).factorizationData i
  have hpw : SSetW.IsWeakEquivalence F.p :=
    SSetW.IsWeakEquivalence.of_comp_right (anodyneExtensions_le_weakEquivalences _ F.hi) (by rw [F.fac]; exact hw)
  have hpI : I.rlp F.p := h.trivialFibration_of_fibration _ (by rw [← fibrations_eq]; exact F.hp) hpw
  rw [← rlp_monomorphisms] at hpI
  have : HasLiftingProperty i F.p := hpI _ (by rw [cofibrations_eq] at hc; exact hc)
  exact of_retract (RetractArrow.ofLeftLiftingProperty F.fac) F.hi

lemma hasLiftingProperty_of_trivialCofibration (h : KeyFacts.{u}) {A B X Y : SSet.{u}}
    (i : A ⟶ B) (p : X ⟶ Y) [Cofibration i] [WeakEquivalence i] [Fibration p] :
    HasLiftingProperty i p :=
  trivialCofibrations_le_anodyne h _ ⟨mem_cofibrations i, (weakEquivalence_iff i).1 inferInstance⟩
    _ (mem_fibrations p)

/-- **The Kan–Quillen model structure, from `KeyFacts`.** Its cofibrations, fibrations and weak
equivalences are definitionally the monomorphisms, `J.rlp` and `SSetW.weakEquivalences`. -/
@[instance_reducible]
noncomputable def modelCategoryOfKeyFacts (h : KeyFacts.{u}) : ModelCategory SSet.{u} where
  cm4a i p _ _ _ := hasLiftingProperty_of_trivialCofibration h i p
  cm4b i p _ _ _ := hasLiftingProperty_of_trivialFibration h i p

end KanQuillen

end StableAdams.GammaSpaceHomotopyTheory
