module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SerreFibration.FiniteMatchingObject
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.ReedyCofibrant
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.MatchingObject
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.LatchingObject
public import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
public import StableAdams.Topology.Compactness.CompactlyGenerated.KProductCoherence
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Set Topology StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Reedy
open StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.GammaSpaceHomotopyTheory.TopModel
open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.ArithmeticFractureSquare.CompactTest
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.RigidSubsetReedyRealization

variable {n : ℕ} {S : Rig n}

theorem not_identities_retr {U S : Rig n} (h : U.carrier ⊆ S.carrier)
    (hne : U.carrier ≠ S.carrier) :
    ¬ MorphismProperty.identities _ (retr h : S ⟶ U) := by
  rintro ⟨⟩
  exact hne rfl

def matchOf (U : PSub S) : MatchObj (inverse : MorphismProperty (Rig n)) S :=
  ⟨U.val, retr U.property.1, rfl,
    not_identities_retr U.property.1 (fun h => U.property.2 (by rw [h]))⟩

def matchSub (a : MatchObj (inverse : MorphismProperty (Rig n)) S) : PSub S :=
  ⟨a.tgt, ⟨a.inv ▸ a.hom.le_src, fun h => by
    have he : a.tgt = S := RigidSubset.ext (Finset.Subset.antisymm (a.inv ▸ a.hom.le_src) h)
    have hl := a.deg_lt (r := rR (n := n))
    rw [he] at hl
    exact (lt_irrefl _ hl)⟩⟩

theorem matchSub_matchOf (U : PSub S) : matchSub (matchOf U) = U := rfl

def matchArrow (U V : PSub S) (h : V.val.carrier ⊆ U.val.carrier) :
    matchOf U ⟶ matchOf V :=
  ⟨retr h, rfl, retr_comp_retr U.property.1 h⟩

instance compactTestCGWH (Y : CGWH.{u}) :
    IsGeneratedBy tests.{u} (cgwhToTop.obj Y) :=
  (isGeneratedBy_iff_uCompactlyGeneratedSpace _).2 inferInstance

variable (X : Rig n ⥤ CGWH.{u})
  [∀ U, T2Space (cgwhToTop.obj (X.obj U))]

abbrev matchDiagram (S : Rig n) :=
  matchDiag (rR (n := n)) (le_refl ((rR (n := n)).deg S)) ⋙
    StableAdams.SectionedFibrationClassification.Reedy.restr rR X ((rR (n := n)).deg S)

instance diagramCompact (U : Rig n) :
    IsGeneratedBy tests.{u} ((X ⋙ cgwhToTop).obj U) := compactTestCGWH (X.obj U)

def matchingTupleC (S : Rig n) : CGWH.{u} := by
  letI : ∀ U : PSub S, T2Space ((X ⋙ cgwhToTop).obj U.val) :=
    fun U => inferInstanceAs (T2Space (cgwhToTop.obj (X.obj U.val)))
  letI : T2Space (MS (X ⋙ cgwhToTop) S) :=
    T2Space.of_injective_continuous WithGeneratedByTopology.equiv.injective
      WithGeneratedByTopology.continuous_equiv
  exact CGWH.mk (MS (X ⋙ cgwhToTop) S) isWeakHausdorff_of_t2

def matchingTupleCone (S : Rig n) : Cone (matchDiagram X S) where
  pt := matchingTupleC X S
  π :=
    { app := fun a => homC ⟨fun x => (mt (X ⋙ cgwhToTop) x).val (matchSub a),
        (continuous_apply (matchSub a)).comp
          (continuous_subtype_val.comp WithGeneratedByTopology.continuous_equiv)⟩
      naturality := fun a b f => by
        change 𝟙 _ ≫ _ = _ ≫ X.map f.hom
        rw [Category.id_comp]
        apply cgwhToTop.map_injective
        apply ConcreteCategory.hom_ext
        intro x
        simp only [Functor.map_comp, ConcreteCategory.comp_apply, homC_apply]
        change (mt (X ⋙ cgwhToTop) x).val (matchSub b) =
          cgwhToTop.map (X.map f.hom) ((mt (X ⋙ cgwhToTop) x).val (matchSub a))
        rw [RigidSubset.eq_retr_of_inverse f.hom f.inv]
        exact ((mt (X ⋙ cgwhToTop) x).property (matchSub a) (matchSub b)
          (f.inv ▸ f.hom.le_src)).symm }

def matchingFromTuple (S : Rig n) :
    matchingTupleC X S ⟶ matchF rR X S :=
  limit.lift _ (matchingTupleCone X S)

theorem matchingFromTuple_projection (S : Rig n)
    (a : MatchObj (inverse : MorphismProperty (Rig n)) S) :
    matchingFromTuple X S ≫ limit.π (matchDiagram X S) a =
      (matchingTupleCone X S).π.app a := limit.lift_π _ _

def matchingToTuple (S : Rig n) :
    matchF rR X S ⟶ matchingTupleC X S :=
  homC (X := matchF rR X S) (Y := matchingTupleC X S)
    (show C(cgwhToTop.obj (matchF rR X S), MS (X ⋙ cgwhToTop) S) from
    ⟨fun x => WithGeneratedByTopology.equiv.symm
    (show MSet (X ⋙ cgwhToTop) S from ⟨fun U => cgwhToTop.map (limit.π (matchDiagram X S) (matchOf U)) x,
      fun U V h => by
        have he := congrArg (fun f => cgwhToTop.map f x)
          (limit.w (matchDiagram X S) (matchArrow U V h))
        exact he⟩),
    StableAdams.ArithmeticFractureSquare.CompactTest.continuous_symm_comp
      (Continuous.subtype_mk (continuous_pi fun U =>
        (cgwhToTop.map (limit.π (matchDiagram X S) (matchOf U))).hom.continuous) _)⟩)

theorem matchingToTuple_coord (S : Rig n)
    (x : cgwhToTop.obj (matchF rR X S)) (U : PSub S) :
    (mt (X ⋙ cgwhToTop) (cgwhToTop.map (matchingToTuple X S) x)).val U =
      cgwhToTop.map (limit.π (matchDiagram X S) (matchOf U)) x := by
  rw [matchingToTuple, map_homC]
  rfl

theorem matchingProjection_matchSub (S : Rig n)
    (a : MatchObj (inverse : MorphismProperty (Rig n)) S) :
    limit.π (matchDiagram X S) (matchOf (matchSub a)) =
      limit.π (matchDiagram X S) a := by
  cases a with
  | mk T f hf hn =>
    change RigidSubset.Hom S T at f
    cases f with
    | mk c hc hS hT =>
      cases hf
      rfl

def matchingTupleIso (S : Rig n) : matchF rR X S ≅ matchingTupleC X S where
  hom := matchingToTuple X S
  inv := matchingFromTuple X S
  hom_inv_id := by
    apply limit.hom_ext
    intro a
    rw [Category.assoc, matchingFromTuple_projection, Category.id_comp]
    apply cgwhToTop.map_injective
    apply ConcreteCategory.hom_ext
    intro x
    simp only [Functor.map_comp, ConcreteCategory.comp_apply]
    change cgwhToTop.map (homC _) (cgwhToTop.map (matchingToTuple X S) x) = _
    rw [homC_apply]
    change (mt (X ⋙ cgwhToTop) (cgwhToTop.map (matchingToTuple X S) x)).val (matchSub a) = _
    rw [matchingToTuple_coord, matchingProjection_matchSub]
    rfl
  inv_hom_id := by
    apply cgwhToTop.map_injective
    apply ConcreteCategory.hom_ext
    intro x
    apply (WithGeneratedByTopology.equiv (X := tests.{u}) (Y := MSet (X ⋙ cgwhToTop) S)).injective
    apply Subtype.ext
    funext U
    change (mt (X ⋙ cgwhToTop)
      (cgwhToTop.map (matchingToTuple X S) (cgwhToTop.map (matchingFromTuple X S) x))).val U =
        (mt (X ⋙ cgwhToTop) x).val U
    rw [matchingToTuple_coord]
    have he := congrArg (fun f => cgwhToTop.map f x)
      (matchingFromTuple_projection X S (matchOf U))
    simp only [Functor.map_comp, ConcreteCategory.comp_apply, matchingTupleCone, homC_apply] at he
    exact he

def matchingTupleHomeo (S : Rig n) :
    cgwhToTop.obj (matchF rR X S) ≃ₜ MS (X ⋙ cgwhToTop) S :=
  TopCat.homeoOfIso (cgwhToTop.mapIso (matchingTupleIso X S))

theorem matchingTupleHomeo_map (S : Rig n) (x : cgwhToTop.obj (X.obj S)) :
    matchingTupleHomeo X S (cgwhToTop.map (matchMap rR X S) x) =
      mS (X ⋙ cgwhToTop) S x := by
  apply (WithGeneratedByTopology.equiv (X := tests.{u}) (Y := MSet (X ⋙ cgwhToTop) S)).injective
  apply Subtype.ext
  funext U
  change (mt (X ⋙ cgwhToTop)
    (cgwhToTop.map (matchingToTuple X S) (cgwhToTop.map (matchMap rR X S) x))).val U = _
  rw [matchingToTuple_coord]
  exact congrArg (fun f => cgwhToTop.map f x) (matchMap_matchπ rR X S (matchOf U))

end StableAdams.RigidSubsetReedyRealization
