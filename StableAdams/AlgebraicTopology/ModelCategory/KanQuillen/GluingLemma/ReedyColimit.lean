module

public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.ModelStructure
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibrationLifting
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.TrivialClasses
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Colimits of Reedy-cofibrant diagrams of simplicial sets are weakly invariant

For a small Reedy category `R` such that constant diagrams of Kan fibrations are Reedy fibrations
(e.g. every direct category, or a span with one direct and one inverse leg), `colim : R ⥤ sSet → sSet`
is left Quillen for the Reedy model structure (its right adjoint `const` preserves fibrations and
trivial fibrations), so by Ken Brown's factorization it sends objectwise weak equivalences between
Reedy-cofibrant diagrams to weak equivalences. A diagram is Reedy cofibrant when all its latching maps
are monomorphisms.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace StableAdams.SectionedFibrationClassification.Univ

universe u

namespace MonoGlueU

open Reedy StableAdams.GammaSpaceHomotopyTheory SSet.modelCategoryQuillen

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable {R : Type} [SmallCategory R] {W₁ W₂ : MorphismProperty R}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative] (r : ReedyStructure W₁ W₂ ℕ)

section ReedyU

attribute [local instance] hasPushouts_of_small hasPullbacks_of_small

/-- **The Reedy model structure on `R ⥤ SSet.{u}`** for a small Reedy category `R : Type`
(the generic `Reedy.reedyModelCategory`; `Reedy.reedySSetModelCategory` ties `R : Type u`). -/
noncomputable instance reedySSetModelCategoryU : ModelCategory (ReedyDiagram r SSet.{u}) :=
  reedyModelCategory r SSet.{u}

lemma reedySSet_weakEquivalence_iff {F G : ReedyDiagram r SSet.{u}} (f : F ⟶ G) :
    WeakEquivalence f ↔ ∀ x : R, SSetW.IsWeakEquivalence (f.app x) := by
  rw [HomotopicalAlgebra.weakEquivalence_iff]
  exact forall_congr' fun x => Iff.rfl

lemma reedySSet_cofibration_iff {F G : ReedyDiagram r SSet.{u}} (f : F ⟶ G) :
    Cofibration f ↔ ∀ x : R, Mono (relLatch r (F := F) (G := G) f x) := by
  rw [HomotopicalAlgebra.cofibration_iff]
  exact forall_congr' fun x => (HomotopicalAlgebra.cofibration_iff _).symm.trans
    (SSet.modelCategoryQuillen.cofibration_iff _)

end ReedyU

/-- Constant diagrams of Kan fibrations are Reedy fibrations. -/
def ConstFib : Prop :=
  ∀ ⦃E B : SSet.{u}⦄ (p : E ⟶ B), Fibration p → reedyFib r SSet.{u} ((Functor.const R).map p)

variable {r}

/-- A Reedy diagram as a functor. -/
def obj' (r : ReedyStructure W₁ W₂ ℕ) (Z : ReedyDiagram r SSet.{u}) : R ⥤ SSet.{u} := Z

/-- A map of Reedy diagrams as a natural transformation. -/
def toF (r : ReedyStructure W₁ W₂ ℕ) {X Y : ReedyDiagram r SSet.{u}} (f : X ⟶ Y) : obj'.{u} r X ⟶ obj'.{u} r Y := f

lemma const_fibration (hC : ConstFib.{u} r) {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] :
    Fibration (C := ReedyDiagram r SSet.{u}) ((Functor.const R).map p) :=
  (HomotopicalAlgebra.fibration_iff _).2 (hC p inferInstance)

/-- **`colim` preserves trivial cofibrations.** -/
theorem colim_trivialCofibration (hC : ConstFib.{u} r) {X Y : ReedyDiagram r SSet.{u}} (f : X ⟶ Y)
    [Cofibration f] [WeakEquivalence f] : WeakEquivalence (colimMap (toF.{u} r f)) := by
  have h : trivialCofibrations SSet.{u} (colimMap (toF.{u} r f)) := by
    rw [trivialCofibrations_eq_llp]
    intro E B p hp
    have : Fibration p := (HomotopicalAlgebra.fibration_iff p).2 hp
    have := const_fibration hC p
    have : HasLiftingProperty (C := ReedyDiagram r SSet.{u}) f ((Functor.const R).map p) :=
      ModelCategory.cm4a (C := ReedyDiagram r SSet.{u}) f _
    exact (colimConstAdj.hasLiftingProperty_iff (toF.{u} r f) p).2 this
  exact ((mem_trivialCofibrations_iff _).1 h).2

lemma colimMap_comp' {X Y Z : R ⥤ SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    colimMap (f ≫ g) = colimMap f ≫ colimMap g := by
  apply colimit.hom_ext
  intro j
  simp

lemma colimMap_id' (X : R ⥤ SSet.{u}) : colimMap (𝟙 X) = 𝟙 _ := by
  apply colimit.hom_ext
  intro j
  simp

/-- **Ken Brown for colimits**: objectwise weak equivalences between Reedy-cofibrant diagrams induce
weak equivalences of colimits. -/
theorem colim_weq (hC : ConstFib.{u} r) {X Y : ReedyDiagram r SSet.{u}} [IsCofibrant X] [IsCofibrant Y]
    (f : X ⟶ Y) (hf : ∀ x, SSetW.IsWeakEquivalence (f.app x)) :
    SSetW.IsWeakEquivalence (colimMap (toF.{u} r f)) := by
  haveI : WeakEquivalence f := (reedySSet_weakEquivalence_iff r f).2 hf
  obtain ⟨h⟩ : Nonempty (CofibrantBrownFactorization f) := inferInstance
  haveI : Cofibration h.i := (HomotopicalAlgebra.cofibration_iff _).2 h.hi
  have hi := colim_trivialCofibration hC h.i
  have hs := colim_trivialCofibration hC h.s
  have e1 : colimMap (toF.{u} r h.s) ≫ colimMap (toF.{u} r h.p) = 𝟙 _ :=
    (colimMap_comp' _ _).symm.trans ((congrArg (fun g => colimMap (toF.{u} r g)) h.s_p).trans (colimMap_id'.{u} _))
  haveI : WeakEquivalence (𝟙 (colimit (obj'.{u} r Y))) :=
    ((KQ.fibration_weakEquivalence_iff _).2 (MorphismProperty.rlp_of_isIso _ _)).2
  have : WeakEquivalence (colimMap (toF.{u} r h.s) ≫ colimMap (toF.{u} r h.p)) := by rw [e1]; infer_instance
  have := weakEquivalence_of_precomp (colimMap (toF.{u} r h.s)) (colimMap (toF.{u} r h.p))
  have e2 : colimMap (toF.{u} r f) = colimMap (toF.{u} r h.i) ≫ colimMap (toF.{u} r h.p) :=
    (congrArg (fun g => colimMap (toF.{u} r g)) h.fac.symm).trans (colimMap_comp' _ _)
  rw [← KanQuillen.weakEquivalence_iff, e2]
  infer_instance

/-! ### Reedy cofibrancy from latching maps -/

variable (r)

/-- Objects of the initial diagram are initial. -/
noncomputable def initial_obj_isInitial (x : R) : IsInitial ((⊥_ (R ⥤ SSet.{u})).obj x) :=
  IsInitial.isInitialObj ((evaluation R SSet.{u}).obj x) _ initialIsInitial

attribute [local instance] Reedy.hasPushouts_of_small Reedy.hasPullbacks_of_small in
/-- **A diagram whose latching maps are all monomorphisms is Reedy cofibrant.** -/
theorem isCofibrant_of_latchMap_mono (X : ReedyDiagram r SSet.{u})
    (h : ∀ x, Mono (latchMap r (X : R ⥤ SSet.{u}) x)) : IsCofibrant X := by
  rw [isCofibrant_iff, reedySSet_cofibration_iff]
  intro x
  let cc : ∀ Y : SSet.{u}, Cocone (latchDiag r (x := x) le_rfl ⋙ restr r (⊥_ (R ⥤ SSet.{u})) (r.deg x)) :=
    fun Y => { pt := Y
               ι := { app := fun a => (initial_obj_isInitial _).to Y
                      naturality := fun _ _ _ => (initial_obj_isInitial _).hom_ext _ _ } }
  have hI : IsInitial (latchF r (⊥_ (R ⥤ SSet.{u})) x) :=
    IsInitial.ofUniqueHom (fun Y => colimit.desc _ (cc Y))
      (fun Y f => colimit.hom_ext fun a => (initial_obj_isInitial _).hom_ext _ _)
  haveI : IsIso (latchMap r (⊥_ (R ⥤ SSet.{u})) x) :=
    ⟨⟨(initial_obj_isInitial x).to _, hI.hom_ext _ _, (initial_obj_isInitial x).hom_ext _ _⟩⟩
  have e := inr_relLatch r (initial.to X : (⊥_ (ReedyDiagram r SSet.{u}) : R ⥤ SSet.{u}) ⟶ X) x
  have : IsIso (pushout.inr (latchMap r (⊥_ (ReedyDiagram r SSet.{u}) : R ⥤ SSet.{u}) x)
      (latchFMap r (initial.to X : (⊥_ (ReedyDiagram r SSet.{u}) : R ⥤ SSet.{u}) ⟶ X) x)) := by
    have : IsIso (latchMap r (⊥_ (ReedyDiagram r SSet.{u}) : R ⥤ SSet.{u}) x) := by
      change IsIso (latchMap r (⊥_ (R ⥤ SSet.{u})) x); infer_instance
    infer_instance
  have hrel : relLatch r (initial.to X : (⊥_ (ReedyDiagram r SSet.{u}) : R ⥤ SSet.{u}) ⟶ X) x =
      inv (pushout.inr _ _) ≫ latchMap r (X : R ⥤ SSet.{u}) x := by
    rw [← e, IsIso.inv_hom_id_assoc]
  rw [hrel]
  infer_instance

end MonoGlueU

end StableAdams.SectionedFibrationClassification.Univ
