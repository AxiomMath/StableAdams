module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.IteratedComparison
public import StableAdams.Topology.Homotopy.Cofibration.CompactlyGenerated
public import StableAdams.CategoryTheory.Monoidal.Permutative.Continuous
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.InternalNerve
import StableAdams.Topology.Algebra.Monoid.UnitsTopology

@[expose] public section

/-!
# The topology of May's category

For a continuous permutative category `P` and a finite pointed set `(A, a₀)`, the object
space of May's category carries the k-ification of the subspace topology from the finite
product of object coordinates `a_S` and forward comparison coordinates `i_{S,T}`. It is
compactly generated weak Hausdorff. Reindexing along pointed maps, restriction to singletons,
the ordered-tensor section `J` and the components of `γ` are continuous.
-/

open CategoryTheory MonoidalCategory TopologicalSpace

namespace StableAdams.SectionedFibrationClassification

open RigidSubset Shuffle PermCat

universe u

variable {P : ContPermCat.{u}} {A : Type} [DecidableEq A] {a₀ : A}

instance [Fintype A] : Finite (RigidSubset A a₀) :=
  Finite.of_injective RigidSubset.carrier fun _ _ h => RigidSubset.ext h

variable (P A a₀) in
/-- May objects with their topology. -/
def MayTop : Type u := MayObj P.toPermCat A a₀

open Classical in
/-- Object and comparison coordinates of a May object. -/
noncomputable def mayCoords (a : MayTop P A a₀) :
    (RigidSubset A a₀ → P.Ob) × (RigidSubset A a₀ → RigidSubset A a₀ → P.Mor) :=
  (fun S => (show MayObj P.toPermCat A a₀ from a).ob S, fun S T =>
    if h : Disj S T then (show MayObj P.toPermCat A a₀ from a).cmpVal S T h else P.ident P.unit)

lemma mayCoords_injective : Function.Injective (mayCoords (P := P) (A := A) (a₀ := a₀)) := by
  intro a b h
  have hob : ∀ S, (show MayObj P.toPermCat A a₀ from a).ob S = (show MayObj P.toPermCat A a₀ from b).ob S :=
    fun S => congrFun (congrArg Prod.fst h) S
  refine MayObj.ext' hob (fun S T hST => ArrowCat.hom_ext ?_)
  rw [ArrowCat.eqToHom_comp_comp_eqToHom_val]
  have := congrFun (congrFun (congrArg Prod.snd h) S) T
  simp only [mayCoords, hST, dite_true] at this
  exact this

noncomputable instance : TopologicalSpace (MayTop P A a₀) :=
  @compactlyGenerated.{u} (MayTop P A a₀) (induced mayCoords inferInstance)

instance : UCompactlyGeneratedSpace.{u} (MayTop P A a₀) :=
  @StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_generated (MayTop P A a₀) (induced mayCoords inferInstance)

/-- The object space of May's category is weak Hausdorff. -/
theorem isWeakHausdorff_mayTop [Fintype A] : IsWeakHausdorff (MayTop P A a₀) := by
  have hprod : IsWeakHausdorff ((RigidSubset A a₀ → P.Ob) × (RigidSubset A a₀ → RigidSubset A a₀ → P.Mor)) :=
    (isWeakHausdorff_pi₀ _ fun _ => P.whOb).prod
      (isWeakHausdorff_pi₀ _ fun _ => isWeakHausdorff_pi₀ _ fun _ => P.whMor)
  exact @IsWeakHausdorff.kification (MayTop P A a₀) (induced mayCoords inferInstance)
    (ContArrowCat.isWeakHausdorff_induced (X := MayTop P A a₀) hprod mayCoords mayCoords_injective)

lemma continuous_mayCoords : Continuous (mayCoords (P := P) (A := A) (a₀ := a₀)) :=
  @Continuous.comp (MayTop P A a₀) (MayTop P A a₀) _ _ (induced mayCoords inferInstance) _ _ _
    continuous_induced_dom
    (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_counit (MayTop P A a₀) (induced mayCoords inferInstance))

lemma continuous_ob (S : RigidSubset A a₀) :
    Continuous fun a : MayTop P A a₀ => (show MayObj P.toPermCat A a₀ from a).ob S :=
  (continuous_apply S).comp (continuous_fst.comp continuous_mayCoords)

lemma continuous_cmpVal (S T : RigidSubset A a₀) (h : Disj S T) :
    Continuous fun a : MayTop P A a₀ => (show MayObj P.toPermCat A a₀ from a).cmpVal S T h := by
  have := (continuous_apply T).comp ((continuous_apply S).comp (continuous_snd.comp
    (continuous_mayCoords (P := P) (A := A) (a₀ := a₀))))
  convert this using 1
  funext a
  simp [mayCoords, h]

/-- Maps from a compactly generated space into the object space are tested on coordinates. -/
lemma continuous_toMayTop {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    (g : T → MayTop P A a₀)
    (hob : ∀ S, Continuous fun t => (show MayObj P.toPermCat A a₀ from g t).ob S)
    (hcmp : ∀ S T' h, Continuous fun t => (show MayObj P.toPermCat A a₀ from g t).cmpVal S T' h) :
    Continuous g := by
  refine (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T (MayTop P A a₀) _
    (induced mayCoords inferInstance) _ g).1 (continuous_induced_rng.2 ?_)
  refine (continuous_pi hob).prodMk (continuous_pi fun S => continuous_pi fun T' => ?_)
  by_cases h : Disj S T'
  · convert hcmp S T' h using 1
    funext t
    simp [mayCoords, h]
  · convert (continuous_const : Continuous fun _ : T => P.ident P.unit) using 1
    funext t
    simp [h]

/-! ### Continuity of the May functors on objects -/

/-- Restriction to singletons is continuous. -/
theorem continuous_restriction_obj :
    Continuous fun a : MayTop P A a₀ => (show KSpace ({s : A // s ≠ a₀} → P.Ob) from
      fun s => (show MayObj P.toPermCat A a₀ from a).ob (single s)) :=
  (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (MayTop P A a₀) ({s : A // s ≠ a₀} → P.Ob)
    (fun a s => (show MayObj P.toPermCat A a₀ from a).ob (single s))).1
      (continuous_pi fun s => continuous_ob _)

/-- Reindexing along a map of finite pointed sets is continuous on objects. -/
theorem continuous_reindexObj [Fintype A] {B : Type} [DecidableEq B] (d : A → B) (b₀ : B) :
    Continuous fun a : MayTop P A a₀ => (show MayTop P B b₀ from
      MayObj.reindexObj d b₀ (show MayObj P.toPermCat A a₀ from a)) := by
  refine continuous_toMayTop _ (fun S => continuous_ob _) (fun S T h => ?_)
  have : (fun a : MayTop P A a₀ => (MayObj.reindexObj d b₀ (show MayObj P.toPermCat A a₀ from a)).cmpVal S T h) =
      fun a => (show MayObj P.toPermCat A a₀ from a).cmpVal _ _ (pullback_disj (a₀ := a₀) (d := d) h) := by
    funext a
    exact (ArrowCat.comp_congr P.toArrowCat (ArrowCat.eqToHom_val _) rfl _).trans
      (ArrowCat.ident_comp' P.toArrowCat _ _ _)
  rw [this]
  exact continuous_cmpVal _ _ _

variable [LinearOrder A]

/-- The ordered-tensor section `J` is continuous on objects. -/
theorem continuous_sectionObj :
    Continuous fun x : KSpace ({s : A // s ≠ a₀} → P.Ob) => (show MayTop P A a₀ from
      sectionObj (P := P.toPermCat) (show {s : A // s ≠ a₀} → P.Obj from x)) := by
  have hx : ∀ k, Continuous fun x : KSpace ({s : A // s ≠ a₀} → P.Ob) =>
      ((show {s : A // s ≠ a₀} → P.Obj from x) k : P.Ob) :=
    fun k => (continuous_apply k).comp continuous_kspace_val
  refine continuous_toMayTop _ (fun S => ContPermCat.continuous_tensorFam _ hx _) (fun S T h => ?_)
  exact ContPermCat.continuous_wordFam _ hx _ _

/-- The iterated comparisons are continuous functions of the May object. -/
theorem continuous_itVal : ∀ (l : List {s : A // s ≠ a₀}) (hl : l.Nodup),
    Continuous fun a : MayTop P A a₀ => itVal (P := P.toPermCat) (A := A) (a₀ := a₀) a l hl
  | [], hl => by
    have : (fun a : MayTop P A a₀ => itVal (P := P.toPermCat) (A := A) (a₀ := a₀) a [] hl) =
        fun a => P.ident ((show MayObj P.toPermCat A a₀ from a).ob (ofList [])) :=
      funext fun a => itVal_nil (P := P.toPermCat) (A := A) (a₀ := a₀) a hl
    rw [this]
    exact ContPermCat.continuous_ident_fam (continuous_ob _)
  | s :: l, hl => by
    have : (fun a : MayTop P A a₀ => itVal (P := P.toPermCat) (A := A) (a₀ := a₀) a (s :: l) hl) =
        fun a => P.comp ((show MayObj P.toPermCat A a₀ from a).cmpVal (single s) (ofList l)
            (disj_single_ofList (List.nodup_cons.1 hl).1))
          (P.tensorMor (P.ident ((show MayObj P.toPermCat A a₀ from a).ob (single s)))
            (itVal (P := P.toPermCat) (A := A) (a₀ := a₀) a l (List.nodup_cons.1 hl).2))
          (by rw [MayObj.tgt_cmpVal, P.src_tensor, ArrowCat.src_ident, src_itVal]) := by
      funext a; exact itVal_cons _ s l hl
    rw [this]
    exact ContPermCat.continuous_comp_fam (continuous_cmpVal _ _ _)
      (ContPermCat.continuous_tensorMor_fam (ContPermCat.continuous_ident_fam (continuous_ob _))
        (continuous_itVal l _)) _

/-- The components of May's transformation `γ` are continuous in the object. -/
theorem continuous_gammaApp (S : RigidSubset A a₀) :
    Continuous fun a : MayTop P A a₀ =>
      ((gammaApp (P := P.toPermCat) (A := A) (a₀ := a₀) a S : _ ⟶ _) : ArrowCat.Hom _ _ _).val := by
  have : (fun a : MayTop P A a₀ =>
      ((gammaApp (P := P.toPermCat) (A := A) (a₀ := a₀) a S : _ ⟶ _) : ArrowCat.Hom _ _ _).val) =
      fun a => itVal (P := P.toPermCat) (A := A) (a₀ := a₀) a (ordList S) (ordList_nodup S) :=
    funext fun a => gammaApp_val (P := P.toPermCat) (A := A) (a₀ := a₀) a S
  rw [this]
  exact continuous_itVal _ _

end StableAdams.SectionedFibrationClassification
