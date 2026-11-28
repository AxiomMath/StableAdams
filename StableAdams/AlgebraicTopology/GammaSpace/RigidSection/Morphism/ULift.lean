module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Category
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.UniverseLift
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The universe lift of Γ-spaces with rigid sections

* `ptUL`, `ptSSetUL`, `gammaUL`, `ggUL`: the universe lift of pointed types, pointed simplicial sets, Γ-spaces and
  graded Γ-spaces (`ULift`, gradings read through `down`);
* `fibUL`: the lifted grading fibre is the lift of the grading fibre;
* `rigsUL`, `rigUL`, `rigULHom`, **`rigULF : RigSObj.{0} ⥤ RigSObj.{1}`** (sections `X.sec n I ⋙ SSet.uliftFunctor`);
* **`isEquiv_rigULF_map`**: the lift preserves equivalences (`isWeakEquivalence_ulift`).
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedFibrationClassification.RigidSubset

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

/-! ### Pointed objects and Γ-spaces -/

/-- The universe lift of pointed types. -/
def ptUL : Pointed.{0} ⥤ Pointed.{1} where
  obj X := ⟨ULift.{1} X.X, ⟨X.point⟩⟩
  map f := ⟨fun x => ⟨f.toFun x.down⟩, congrArg ULift.up f.map_point⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The universe lift of pointed simplicial sets. -/
def ptSSetUL : PtSSet.{0} ⥤ PtSSet.{1} := (Functor.whiskeringRight _ _ _).obj ptUL

/-- The universe lift of a Γ-space. -/
def gammaUL (B : GammaSpace.{0}) : GammaSpace.{1} :=
  ⟨B.obj ⋙ ptSSetUL, fun K => ⟨fun x y => ULift.ext ((B.property K).elim x.down y.down)⟩⟩

/-- The universe lift of a graded Γ-space. -/
def ggUL (G : GradedGamma.{0}) : GradedGamma.{1} where
  E := gammaUL G.E
  grade n K x := G.grade n K x.down
  grade_map n _ _ θ x := G.grade_map n θ x.down
  grade_act d K x := G.grade_act d K x.down

/-- The lifted grading fibre is the lift of the grading fibre. -/
def fibUL (G : GradedGamma.{0}) (n : ℕ) (I : Vec n) : SSet.uliftFunctor.{1, 0}.obj (G.fiber n I) ≅ (ggUL G).fiber n I where
  hom := { app _ := TypeCat.ofHom fun x => ⟨⟨x.down.1⟩, x.down.2⟩, naturality := fun _ _ _ => rfl }
  inv := { app _ := TypeCat.ofHom fun x => ⟨⟨x.1.down, x.2⟩⟩, naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

theorem fibUL_act (G : GradedGamma.{0}) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) :
    SSet.uliftFunctor.{1, 0}.map (G.fiberAct d I) ≫ (fibUL G n _).hom = (fibUL G m I).hom ≫ (ggUL G).fiberAct d I := rfl

theorem mono_ulift_map {X Y : SSet.{0}} (f : X ⟶ Y) [Mono f] : Mono (SSet.uliftFunctor.{1, 0}.map f) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun K => ?_
  rw [CategoryTheory.mono_iff_injective]
  intro a b h
  have hf : Function.Injective (f.app K) := by
    have := (NatTrans.mono_iff_mono_app f).1 inferInstance K
    exact (CategoryTheory.mono_iff_injective _).1 this
  exact ULift.ext (hf (congrArg ULift.down h))

/-! ### Rigid sections -/

/-- The universe lift of rigid sections. -/
def rigsUL {G : GradedGamma.{0}} (X : RigS G) : RigS (ggUL G) where
  sec n I := X.sec n I ⋙ SSet.uliftFunctor.{1, 0}
  emb n I S := SSet.uliftFunctor.{1, 0}.map (X.emb n I S) ≫ (fibUL G n I).hom
  mono_emb n I S := by
    have := mono_ulift_map (X.emb n I S)
    exact mono_comp _ _
  emb_incl n I S T h := by
    show SSet.uliftFunctor.{1, 0}.map ((X.sec n I).map (incl h)) ≫ SSet.uliftFunctor.{1, 0}.map (X.emb n I T) ≫ _ = _
    rw [← Category.assoc, ← Functor.map_comp, X.emb_incl]
  full n I := by
    show IsIso (SSet.uliftFunctor.{1, 0}.map (X.emb n I (fullRS n)) ≫ (fibUL G n I).hom)
    infer_instance
  lift d I U := SSet.uliftFunctor.{1, 0}.map (X.lift d I U)
  lift_emb d I U := by
    rw [← Category.assoc, ← Functor.map_comp, X.lift_emb, Functor.map_comp, Category.assoc, fibUL_act, Category.assoc]
  lift_raise d I U V h := by
    show SSet.uliftFunctor.{1, 0}.map ((X.sec _ I).map (incl h)) ≫ SSet.uliftFunctor.{1, 0}.map (X.lift d I V) =
      SSet.uliftFunctor.{1, 0}.map (X.lift d I U) ≫ SSet.uliftFunctor.{1, 0}.map ((X.sec _ _).map (incl _))
    rw [← Functor.map_comp, ← Functor.map_comp, X.lift_raise]
  lift_lower d I U V h := by
    show SSet.uliftFunctor.{1, 0}.map ((X.sec _ I).map (retr h)) ≫ SSet.uliftFunctor.{1, 0}.map (X.lift d I V) =
      SSet.uliftFunctor.{1, 0}.map (X.lift d I U) ≫ SSet.uliftFunctor.{1, 0}.map ((X.sec _ _).map (retr _))
    rw [← Functor.map_comp, ← Functor.map_comp, X.lift_lower]

/-- The universe lift of a Γ-space with rigid sections. -/
def rigUL (A : RigSObj.{0}) : RigSObj.{1} := ⟨ggUL A.G, rigsUL A.X⟩

/-- The lift of a graded map. -/
def ghUL {G G' : GradedGamma.{0}} (φ : GradedHom G G') : GradedHom (ggUL G) (ggUL G') where
  f := ObjectProperty.homMk (Functor.whiskerRight φ.f.hom ptSSetUL)
  grade_f n K x := φ.grade_f n K x.down

theorem fibUL_map {G G' : GradedGamma.{0}} (φ : GradedHom G G') (n : ℕ) (I : Vec n) :
    SSet.uliftFunctor.{1, 0}.map (φ.fiberMap n I) ≫ (fibUL G' n I).hom = (fibUL G n I).hom ≫ (ghUL φ).fiberMap n I :=
  rfl

/-- The lift of a map of Γ-spaces with rigid sections. -/
def rigULHom {A B : RigSObj.{0}} (h : A ⟶ B) : rigUL A ⟶ rigUL B :=
  (show RigSHom (rigsUL A.X) (rigsUL B.X) from
  { base := ghUL (show RigSHom _ _ from h).base
    φ := fun n I S => SSet.uliftFunctor.{1, 0}.map ((show RigSHom _ _ from h).φ n I S)
    φ_emb := fun n I S => by
      show SSet.uliftFunctor.{1, 0}.map _ ≫ SSet.uliftFunctor.{1, 0}.map _ ≫ _ =
        (SSet.uliftFunctor.{1, 0}.map _ ≫ _) ≫ _
      rw [← Category.assoc, ← Functor.map_comp, (show RigSHom _ _ from h).φ_emb, Functor.map_comp, Category.assoc,
        fibUL_map, Category.assoc]
    φ_natural := fun n I S T g => by
      show SSet.uliftFunctor.{1, 0}.map _ ≫ SSet.uliftFunctor.{1, 0}.map _ =
        SSet.uliftFunctor.{1, 0}.map _ ≫ SSet.uliftFunctor.{1, 0}.map _
      rw [← Functor.map_comp, ← Functor.map_comp, (show RigSHom _ _ from h).φ_natural] })

/-- **The universe lift of Γ-spaces with rigid sections.** -/
def rigULF : RigSObj.{0} ⥤ RigSObj.{1} where
  obj := rigUL
  map h := rigULHom h
  map_id _ := RigSHom.ext (GradedHom.ext rfl)
  map_comp _ _ := RigSHom.ext (GradedHom.ext rfl)

/-- **The universe lift preserves equivalences.** -/
theorem isEquiv_rigULF_map {A B : RigSObj.{0}} (h : A ⟶ B) (hh : RigSObj.IsEquiv h) :
    RigSObj.IsEquiv (rigULF.map h) := fun n I S =>
  StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal.isWeakEquivalence_ulift _ (hh n I S)

end StableAdams.ArithmeticFractureSquare.Coherent
