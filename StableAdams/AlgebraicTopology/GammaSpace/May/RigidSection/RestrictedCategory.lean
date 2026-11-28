module

public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.Coordinates
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification

@[expose] public section

/-!
# The restricted rigid internal category `𝓜_I^{±,S}(A)` (target closure, identities, composition)

For continuous fixed-smash action data `P` (no separation, HEP or inversion hypotheses), a grade `I`
and a pointed subset `S`:

* **`rigidMor_tgt_fixed`**: *target closure* — the target of an arrow with `S`-rigid source is
  `S`-rigid. This uses only that labels fix basepoints (`P.act_pt`, through `actSp_insert`), so the
  extra hypothesis of `rigidMor_tgt` is redundant.
* `KArrowCat.fullSubSp A s`: the full internal subcategory of a k-space internal category on a set
  of objects, with the **literal subspace topologies** on objects and on both-endpoint arrows,
  provided those subspaces are compactly generated.
* **`rigidK P I S`**: the full internal subcategory of `enrK P I` on the `r_S`-fixed
  objects. Its objects and arrows are compactly generated because they are homeomorphic to the
  k-ified literal products `V_I(S) × H_I^±` and `(V_I(S) × H_I^±) × (M^I × H_I^±)`
  (`rigidObHomeo`, `rigidMorHomeo` and target closure).
* `rigidK_ident_coord`, `rigidK_comp_coord`, `rigidK_tgt_coord`: identities are `((v, h), 1)`,
  composition multiplies labels (all `g_t`, including omitted singleton slots, and `k`), and the
  target is the restricted action `(v g, h k)`.

The topology is the inverse-pair one; no forward inversion is used or claimed.
-/

noncomputable section

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.InversePair StableAdams.SectionedFibrationClassification.FixedSmashData StableAdams.SectionedFibrationClassification.KBar Topology

universe u

namespace StableAdams.ConnectiveComplexKTheory.ForwardMay

/-! ### Full internal subcategories of k-space internal categories -/

namespace KSub

variable (A : KArrowCat.{u}) (s : Set A.Ob)

/-- Arrows with both endpoints in `s`. -/
def subMorK : Set A.Mor := {f | A.src f ∈ s ∧ A.tgt f ∈ s}

theorem ident_memK (a : s) : A.ident a.1 ∈ subMorK A s :=
  ⟨by rw [A.src_ident]; exact a.2, by rw [A.tgt_ident]; exact a.2⟩

theorem comp_memK (f g : subMorK A s) (h : A.tgt f.1 = A.src g.1) :
    A.comp f.1 g.1 h ∈ subMorK A s :=
  ⟨by rw [A.src_comp]; exact f.2.1, by rw [A.tgt_comp]; exact g.2.2⟩

/-- **The full internal subcategory on `s`, with literal subspace topologies.** -/
def fullSubSp (hs : UCompactlyGeneratedSpace.{u} s) (hm : UCompactlyGeneratedSpace.{u} (subMorK A s)) :
    KArrowCat.{u} where
  Ob := s
  Mor := subMorK A s
  src f := ⟨A.src f.1, f.2.1⟩
  tgt f := ⟨A.tgt f.1, f.2.2⟩
  ident a := ⟨A.ident a.1, ident_memK A s a⟩
  comp f g h := ⟨A.comp f.1 g.1 (congrArg Subtype.val h), comp_memK A s f g (congrArg Subtype.val h)⟩
  src_ident a := Subtype.ext (A.src_ident _)
  tgt_ident a := Subtype.ext (A.tgt_ident _)
  src_comp f g h := Subtype.ext (A.src_comp _ _ _)
  tgt_comp f g h := Subtype.ext (A.tgt_comp _ _ _)
  ident_comp f := Subtype.ext (A.ident_comp _)
  comp_ident f := Subtype.ext (A.comp_ident _)
  assoc f g k h₁ h₂ := Subtype.ext (A.assoc _ _ _ _ _)
  cgOb := hs
  cgMor := hm
  continuous_src := (A.continuous_src.comp continuous_subtype_val).subtype_mk _
  continuous_tgt := (A.continuous_tgt.comp continuous_subtype_val).subtype_mk _
  continuous_ident := (A.continuous_ident.comp continuous_subtype_val).subtype_mk _
  continuous_comp := by
    let Dom := {p : subMorK A s × subMorK A s //
      (⟨A.tgt p.1.1, p.1.2.2⟩ : s) = ⟨A.src p.2.1, p.2.2.1⟩}
    let APB := {q : A.Mor × A.Mor // A.tgt q.1 = A.src q.2}
    let ι : Dom → APB := fun p => ⟨(p.1.1.1, p.1.2.1), congrArg Subtype.val p.2⟩
    have hι0 : Continuous ι := by
      refine Continuous.subtype_mk ?_ _
      exact (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
    have hι := StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous.{u, u} ⟨ι, hι0⟩
    have hF : @Continuous Dom A.Mor (TopologicalSpace.compactlyGenerated.{u} Dom) _
        (fun p => A.comp (ι p).1.1 (ι p).1.2 (ι p).2) :=
      @Continuous.comp Dom APB A.Mor (TopologicalSpace.compactlyGenerated.{u} Dom)
        (TopologicalSpace.compactlyGenerated.{u} APB) _ ι (fun q => A.comp q.1.1 q.1.2 q.2)
        A.continuous_comp hι
    exact @Continuous.subtype_mk A.Mor Dom _ (TopologicalSpace.compactlyGenerated.{u} Dom) _ _ hF _

end KSub

open KSub

variable {P : FixedSmashData.{u}} {A : Type} [DecidableEq A] [LinearOrder A] [Fintype A] {a₀ : A}
  {I : NatGrade A a₀}

/-! ### Target closure -/

/-- **Target closure**: an arrow with `S`-rigid source has `S`-rigid target. -/
theorem rigidMor_tgt_fixed (S : RigidSubset A a₀) (f : EnrMor P I)
    (hf : resetEnr S (enrSrc f) = enrSrc f) : resetEnr S (enrTgt f) = enrTgt f := by
  rw [fixed_iff_coords]
  have hs : (show ObCoordT P I from toSp (enrSrc f)) =
      (insertPt S (restrictS S (show ObCoordT P I from toSp (enrSrc f)).1),
        (show ObCoordT P I from toSp (enrSrc f)).2) :=
    Prod.ext (insertPt_restrictS S ((fixed_iff_coords S _).1 hf)).symm rfl
  have h := (toSp_enrTgt (P := P) (I := I) f).trans ((congrArg (fun c => actSp c
    (show ObCoordT P I × LabCoordT P I from toMorSp f).2) hs).trans (actSp_insert S
      ((restrictS S (show ObCoordT P I from toSp (enrSrc f)).1, (show ObCoordT P I from toSp (enrSrc f)).2) :
        RigidObCoord P I S) _))
  change resetSp S (show ObCoordT P I from toSp (enrTgt f)) = (show ObCoordT P I from toSp (enrTgt f))
  rw [h]
  exact resetSp_insert S _

/-! ### The restricted internal category -/

variable (P I) in
/-- The `r_S`-fixed objects. -/
def rigidObSet (S : RigidSubset A a₀) : Set (enrK P I).Ob := {a | resetEnr S a = a}

/-- Both-endpoint rigid arrows are exactly source-rigid arrows. -/
theorem subMorK_rigid (S : RigidSubset A a₀) :
    subMorK (enrK P I) (rigidObSet P I S) = {f : EnrMor P I | resetEnr S (enrSrc f) = enrSrc f} :=
  Set.ext fun f => ⟨fun h => h.1, fun h => ⟨h, rigidMor_tgt_fixed S f h⟩⟩

variable (P I) in
/-- Both-endpoint rigid arrows are homeomorphic to the literal arrow coordinate product. -/
def rigidMorHomeo₂ (S : RigidSubset A a₀) :
    subMorK (enrK P I) (rigidObSet P I S) ≃ₜ KSpace (RigidMorCoord P I S) :=
  (Homeomorph.setCongr (subMorK_rigid S)).trans (rigidMorHomeo P I S)

theorem cg_of_homeo {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [UCompactlyGeneratedSpace.{u} Y] (e : X ≃ₜ Y) : UCompactlyGeneratedSpace.{u} X :=
  uCompactlyGeneratedSpace_of_coinduced e.symm.continuous e.symm.coinduced_eq.symm

variable (P I) in
/-- **The restricted rigid internal category `𝓜_I^{±,S}(A)`**: the full internal subcategory of
`enrK P I` on the `r_S`-fixed objects, literal subspace topologies. -/
def rigidK (S : RigidSubset A a₀) : KArrowCat.{u} :=
  fullSubSp (enrK P I) (rigidObSet P I S) (cg_of_homeo (rigidObHomeo P I S))
    (cg_of_homeo (rigidMorHomeo₂ P I S))

theorem rigidK_ob (S : RigidSubset A a₀) : (rigidK P I S).Ob = rigidObSet P I S := rfl

theorem rigidK_mor (S : RigidSubset A a₀) :
    (rigidK P I S).Mor = subMorK (enrK P I) (rigidObSet P I S) := rfl

/-! ### Coordinates of the restricted category -/

/-- The source in coordinates. -/
theorem rigidK_src_coord (S : RigidSubset A a₀) (f : (rigidK P I S).Mor) :
    (show RigidMorCoord P I S from rigidMorHomeo₂ P I S f).1 =
      (show RigidObCoord P I S from rigidObHomeo P I S ((rigidK P I S).src f)) := rfl

/-- **The target in coordinates is the restricted action** `(v g, h k)`. -/
theorem rigidK_tgt_coord (S : RigidSubset A a₀) (f : (rigidK P I S).Mor) :
    (show RigidObCoord P I S from rigidObHomeo P I S ((rigidK P I S).tgt f)) =
      rigidAct S (show RigidMorCoord P I S from rigidMorHomeo₂ P I S f).1
        (show RigidMorCoord P I S from rigidMorHomeo₂ P I S f).2 :=
  rigidMor_tgt S ⟨f.1, f.2.1⟩ f.2.2

omit [Fintype A] in
theorem toMorSp_ident (a : EnrOb P I) :
    (show ObCoordT P I × LabCoordT P I from toMorSp ((enrK P I).ident a)) =
      ((show ObCoordT P I from toSp a), ((fun _ => 1, fun _ => 1) : LabCoordT P I)) :=
  (coordFunctor P I).morMap_ident a

omit [Fintype A] in
theorem toMorSp_comp (f g : EnrMor P I) (h : (enrK P I).tgt f = (enrK P I).src g) :
    (show ObCoordT P I × LabCoordT P I from toMorSp ((enrK P I).comp f g h)) =
      ((show ObCoordT P I × LabCoordT P I from toMorSp f).1,
        ((fun t => (show ObCoordT P I × LabCoordT P I from toMorSp f).2.1 t *
            (show ObCoordT P I × LabCoordT P I from toMorSp g).2.1 t,
          fun T => (show ObCoordT P I × LabCoordT P I from toMorSp f).2.2 T *
            (show ObCoordT P I × LabCoordT P I from toMorSp g).2.2 T) : LabCoordT P I)) :=
  (coordFunctor P I).morMap_comp f g h

/-- **Identities in coordinates**: `((v, h), (1, 1))`. -/
theorem rigidK_ident_coord (S : RigidSubset A a₀) (a : (rigidK P I S).Ob) :
    (show RigidMorCoord P I S from rigidMorHomeo₂ P I S ((rigidK P I S).ident a)) =
      ((show RigidObCoord P I S from rigidObHomeo P I S a), ((fun _ => 1, fun _ => 1) : LabCoordT P I)) := by
  have h := toMorSp_ident (P := P) (I := I) a.1
  refine Prod.ext ?_ ?_
  · exact rigidK_src_coord S _
  · change (show ObCoordT P I × LabCoordT P I from toMorSp ((enrK P I).ident a.1)).2 = _
    rw [h]

/-- **Composition in coordinates**: source of the first arrow, labels multiplied slotwise (every
singleton slot, including those outside `S`, and every higher subset). -/
theorem rigidK_comp_coord (S : RigidSubset A a₀) (f g : (rigidK P I S).Mor)
    (h : (rigidK P I S).tgt f = (rigidK P I S).src g) :
    (show RigidMorCoord P I S from rigidMorHomeo₂ P I S ((rigidK P I S).comp f g h)) =
      ((show RigidMorCoord P I S from rigidMorHomeo₂ P I S f).1,
        ((fun t => (show RigidMorCoord P I S from rigidMorHomeo₂ P I S f).2.1 t *
            (show RigidMorCoord P I S from rigidMorHomeo₂ P I S g).2.1 t,
          fun T => (show RigidMorCoord P I S from rigidMorHomeo₂ P I S f).2.2 T *
            (show RigidMorCoord P I S from rigidMorHomeo₂ P I S g).2.2 T) : LabCoordT P I)) := by
  have e := toMorSp_comp (P := P) (I := I) f.1 g.1 (congrArg Subtype.val h)
  refine Prod.ext ?_ ?_
  · exact rigidK_src_coord S _
  · change (show ObCoordT P I × LabCoordT P I from toMorSp ((enrK P I).comp f.1 g.1 (congrArg Subtype.val h))).2 = _
    rw [e]; rfl

end StableAdams.ConnectiveComplexKTheory.ForwardMay
