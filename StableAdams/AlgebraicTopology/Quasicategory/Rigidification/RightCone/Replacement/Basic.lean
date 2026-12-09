module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.Replacement.GadgetSystem
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.DerivedUnit
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.ComparisonOfCofinality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The inner-anodyne replacement `L` and the reduction of L3b

The small object argument for the inner horn inclusions (Mathlib,
`HasSmallObjectArgument innerHornInclusions`) gives a functorial factorization of every map as an
inner anodyne extension followed by an inner fibration. Factoring `Y ⟶ ⊤_`:

* `Lq : SSet.{u} ⥤ SSet.{u}` and the unit `ℓq : 𝟭 ⟶ Lq`; `ℓq_innerAnodyne`: every `ℓq.app Y` is
  inner anodyne; `Lq_quasicategory`: every `Lq Y` is a quasicategory;
* `ρq E`: for a quasicategory `E`, a retraction of `ℓq.app E` (lift against `E ⟶ ⊤_`);
* **`right_cone_cofinal_of_repl`** and **`uE_t2_of_repl`**: right-cone cofinality, hence L3b,
  follow from the two membership statements `ReplGadget` and `ReplMapR` about `Lq` applied to the
  necklaces and right cones.
-/

open CategoryTheory Simplicial Opposite Limits MorphismProperty

namespace StableAdams.GammaSpaceHomotopyTheory.InnerAnodyneReplacement

universe u

open StableAdams.GammaSpaceHomotopyTheory.GadgetBarConstruction StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA SSet

/-- The arrow `Y ⟶ ⊤_` of a simplicial set. -/
noncomputable def toTermArr : SSet.{u} ⥤ Arrow SSet.{u} where
  obj Y := Arrow.mk (terminal.from Y)
  map f := Arrow.homMk f (𝟙 _) (terminal.hom_ext _ _)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functorial (inner anodyne, inner fibration) factorization of the small object argument. -/
noncomputable abbrev ffd : FunctorialFactorizationData
    innerHornInclusions.{u}.rlp.llp innerHornInclusions.{u}.rlp :=
  MorphismProperty.functorialFactorizationData _ _

/-- **The inner-anodyne replacement functor** `L`. -/
noncomputable def Lq : SSet.{u} ⥤ SSet.{u} := toTermArr ⋙ ffd.Z

/-- **The unit** `ℓ : 𝟭 ⟶ L`. -/
noncomputable def ℓq : 𝟭 SSet.{u} ⟶ Lq.{u} where
  app Y := ffd.i.app (toTermArr.obj Y)
  naturality _ _ f := ffd.i.naturality (toTermArr.map f)

/-- **Each unit is inner anodyne.** -/
theorem ℓq_innerAnodyne (Y : SSet.{u}) : innerAnodyneExtensions (ℓq.app Y) :=
  ffd.hi (toTermArr.obj Y)

/-- The map `L Y ⟶ ⊤_` of the factorization is an inner fibration. -/
theorem pq_innerFibration (Y : SSet.{u}) :
    InnerFibration (ffd.p.app (toTermArr.obj Y)) :=
  ⟨ffd.hp (toTermArr.obj Y)⟩

/-- **Each `L Y` is a quasicategory.** -/
instance Lq_quasicategory (Y : SSet.{u}) : Quasicategory (Lq.obj Y) :=
  (quasicategory_iff_of_isTerminal (ffd.p.app (toTermArr.obj Y)) terminalIsTerminal).2
    (pq_innerFibration Y)

/-- The lifting square defining the retraction. -/
lemma rq_sq (E : SSet.{u}) :
    CommSq (𝟙 E) (ℓq.app E) (terminal.from E) (ffd.p.app (toTermArr.obj E)) :=
  ⟨terminal.hom_ext _ _⟩

lemma ℓq_hasLift (E : SSet.{u}) [E.Quasicategory] :
    HasLiftingProperty (ℓq.app E) (terminal.from E) :=
  ℓq_innerAnodyne E _ ((quasicategory_iff_innerFibration E).1 inferInstance).mem

/-- A lift in the retraction square. -/
noncomputable def ρqLift (E : SSet.{u}) [E.Quasicategory] : (rq_sq E).LiftStruct :=
  ((ℓq_hasLift E).sq_hasLift (rq_sq E)).exists_lift.some

/-- **The retraction** `ρ_E : L E ⟶ E` of a quasicategory. -/
noncomputable def ρq (E : SSet.{u}) [E.Quasicategory] : Lq.obj E ⟶ E := (ρqLift E).l

lemma ρq_fac (E : SSet.{u}) [E.Quasicategory] : ℓq.app E ≫ ρq E = 𝟙 E := (ρqLift E).fac_left

/-! ### The two membership statements and the reduction -/

/-- **Membership I**: every iterated replacement `Lᵏ⁺¹ Yᵢ` of a necklace or right cone is a gadget. -/
def ReplGadget : Prop :=
  ∀ (i : GIdx) (k : ℕ), WContr (SH Lq.{u} ℓq (i, k + 1))

/-- **Membership II** (same record, second test, at positive level): every iterated replacement
`Lᵏ⁺¹ Yᵢ` has weakly contractible right mapping space between its endpoints. -/
def ReplMapR : Prop :=
  ∀ (i : GIdx) (k : ℕ), WContr (SM Lq.{u} ℓq (i, k + 1))

lemma replGadget_all (h : ReplGadget.{u}) : ∀ i, WContr (SH Lq.{u} ℓq i) := by
  rintro ⟨i, _ | k⟩
  · exact gadget_contr i
  · exact h i k

/-- **Right-cone cofinality from the two membership statements.** -/
theorem right_cone_cofinal_of_repl (h1 : ReplGadget.{u}) (h2 : ReplMapR.{u}) (E : SSet.{u})
    [E.Quasicategory] (x y : E _⦋0⦌) : RightConeCofinal E x y :=
  cofinal_of_system (replGadget_all h1) h2 (ρq E) (ρq_fac E)

/-- **L3b from the two membership statements.** -/
theorem uE_t2_of_repl (h1 : ReplGadget.{u}) (h2 : ReplMapR.{u}) (E : SSet.{u})
    [E.Quasicategory] : StableAdams.SectionedFibrationClassification.CET.T2 (InnerHornRigidification.uE E) :=
  uE_t2_of_cofinal E (right_cone_cofinal_of_repl h1 h2 E)

end StableAdams.GammaSpaceHomotopyTheory.InnerAnodyneReplacement
