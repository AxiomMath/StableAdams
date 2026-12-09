module

public import StableAdams.AlgebraicTopology.ModelCategory.ProjectiveCells
public import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Basic
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The projective model structure on strict diagrams `B ⥤ sSet`

On `Proj B` (a synonym for `B ⥤ sSet`): weak equivalences and fibrations are objectwise Kan–Quillen weak
equivalences and Kan fibrations; cofibrations are `Ibd.rlp.llp` for the projective boundary cells
`Ibd`, i.e. the retracts of relative projective boundary-cell maps. Trivial cofibrations are
`Jproj.rlp.llp` (retract argument), and both factorizations are functorial (small object argument).
-/

open CategoryTheory Limits Simplicial Opposite MorphismProperty HomotopicalAlgebra

namespace StableAdams.SectionedFibrationClassification

universe u

namespace ProjModel

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory CommaRect

variable (B : Type u) [SmallCategory B]

/-- **Strict diagrams with the projective structure.** -/
def Proj : Type (u + 1) := B ⥤ SSet.{u}

instance : Category (Proj B) := inferInstanceAs (Category (B ⥤ SSet.{u}))
instance : HasColimits (Proj B) := inferInstanceAs (HasColimits (B ⥤ SSet.{u}))
instance : HasFiniteLimits (Proj B) := inferInstanceAs (HasFiniteLimits (B ⥤ SSet.{u}))
instance : HasFiniteColimits (Proj B) := inferInstanceAs (HasFiniteColimits (B ⥤ SSet.{u}))

instance : CategoryWithWeakEquivalences (Proj B) := ⟨Wobj (B := B)⟩
instance : CategoryWithFibrations (Proj B) := ⟨Fobj (B := B)⟩
instance : CategoryWithCofibrations (Proj B) := ⟨(Ibd (B := B)).rlp.llp⟩

variable {B}

lemma weakEquivalences_eq : weakEquivalences (Proj B) = Wobj (B := B) := rfl
lemma fibrations_eq : fibrations (Proj B) = Fobj (B := B) := rfl
lemma cofibrations_eq : cofibrations (Proj B) = (Ibd (B := B)).rlp.llp := rfl

instance : (Wobj (B := B)).IsMultiplicative where
  id_mem X b := SSetW.isWeakEquivalence_id _
  comp_mem f g hf hg b := by
    rw [NatTrans.comp_app]
    exact (hf b).comp (hg b)

instance : (Wobj (B := B)).HasTwoOutOfThreeProperty where
  of_postcomp f g hg hfg b := SSetW.IsWeakEquivalence.of_comp_left (hg b) (by rw [← NatTrans.comp_app]; exact hfg b)
  of_precomp f g hf hfg b := SSetW.IsWeakEquivalence.of_comp_right (hf b) (by rw [← NatTrans.comp_app]; exact hfg b)

instance : (weakEquivalences (Proj B)).HasTwoOutOfThreeProperty := inferInstanceAs (Wobj (B := B)).HasTwoOutOfThreeProperty

instance : (Wobj (B := B)).IsStableUnderRetracts where
  of_retract {X Y X' Y'} {f f'} h hf b :=
    SSetW.weakEquivalences.of_retract (h.map ((evaluation B SSet.{u}).obj b)) (hf b)

instance : (Fobj (B := B)).IsStableUnderRetracts where
  of_retract {X Y X' Y'} {f f'} h hf b := J.rlp.of_retract (h.map ((evaluation B SSet.{u}).obj b)) (hf b)

instance : (weakEquivalences (Proj B)).IsStableUnderRetracts := inferInstanceAs (Wobj (B := B)).IsStableUnderRetracts
instance : (fibrations (Proj B)).IsStableUnderRetracts := inferInstanceAs (Fobj (B := B)).IsStableUnderRetracts
instance : (cofibrations (Proj B)).IsStableUnderRetracts :=
  inferInstanceAs ((Ibd (B := B)).rlp.llp).IsStableUnderRetracts

/-! ### Trivial cofibrations -/

lemma Jproj_llp_le_trivCof : (Jproj (B := B)).rlp.llp ≤ trivialCofibrations (Proj B) :=
  fun _ _ i hi => ⟨Jproj_llp_le_Ibd_llp _ hi, Jproj_llp_le_Wobj _ hi⟩

/-- **Trivial cofibrations are the `J`-cofibrations** (retract argument). -/
lemma trivCof_le_Jproj_llp : trivialCofibrations (Proj B) ≤ (Jproj (B := B)).rlp.llp := by
  intro X Y i ⟨hc, hw⟩
  let h := factorizationData (Jproj (B := B)).rlp.llp (Jproj (B := B)).rlp i
  have hpw : Wobj h.p := (Wobj (B := B)).of_precomp _ _ (Jproj_llp_le_Wobj _ h.hi) (by rw [h.fac]; exact hw)
  have hpT : (Ibd (B := B)).rlp h.p := (rlp_Ibd _).2 ((Fobj_Wobj_iff _).1 ⟨(rlp_Jproj _).1 h.hp, hpw⟩)
  have := hc _ hpT
  exact (Jproj (B := B)).rlp.llp.of_retract (RetractArrow.ofLeftLiftingProperty h.fac) h.hi

lemma trivFib_iff {X Y : Proj B} (p : X ⟶ Y) : trivialFibrations (Proj B) p ↔ (Ibd (B := B)).rlp p :=
  (Fobj_Wobj_iff (B := B) p).trans (rlp_Ibd p).symm

/-! ### Factorizations -/

/-- **Functorial `(cofibration, trivial fibration)` factorizations.** -/
instance : HasFunctorialFactorization (cofibrations (Proj B)) (trivialFibrations (Proj B)) where
  nonempty_functorialFactorizationData :=
    ⟨(functorialFactorizationData (Ibd (B := B)).rlp.llp (Ibd (B := B)).rlp).ofLE le_rfl
      (fun _ _ p hp => (trivFib_iff p).2 hp)⟩

/-- **Functorial `(trivial cofibration, fibration)` factorizations.** -/
instance : HasFunctorialFactorization (trivialCofibrations (Proj B)) (fibrations (Proj B)) where
  nonempty_functorialFactorizationData :=
    ⟨(functorialFactorizationData (Jproj (B := B)).rlp.llp (Jproj (B := B)).rlp).ofLE Jproj_llp_le_trivCof
      (fun _ _ p hp => (rlp_Jproj p).1 hp)⟩

/-! ### The model structure -/

/-- **The projective model structure on strict diagrams `B ⥤ sSet`.** -/
noncomputable instance projModel : ModelCategory (Proj B) where
  cm4a i p _ _ hp := by
    have hi : (Jproj (B := B)).rlp.llp i := trivCof_le_Jproj_llp _ ⟨Cofibration.mem, WeakEquivalence.mem⟩
    exact hi _ ((rlp_Jproj p).2 hp.mem)
  cm4b i p hi _ _ := by
    have hp : (Ibd (B := B)).rlp p := (trivFib_iff p).1 ⟨Fibration.mem, WeakEquivalence.mem⟩
    exact hi.mem _ hp

end ProjModel

end StableAdams.SectionedFibrationClassification
