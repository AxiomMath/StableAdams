module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.ToFixedSmashData
public import StableAdams.AlgebraicTopology.GammaSpace.May.Functoriality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# May functoriality preserves rigid objects of the forward model

A graded strict continuous permutative functor `Φ : GradedContPermFunctor P Q` between graded
categories with constant symmetry and pointed labels, whose components satisfy the explicitly listed
fixed-smash compatibilities (`FixedCompat`: continuity, basepoints, actions, tensors and the chosen
constant symmetry labels), gives a map of the fixed-smash action data
`FixedCompat.toHom : FixedSmashHom (toFixedSmash hCP hptP) (toFixedSmash hCQ hptQ)` whose action on
coherent records is exactly `Φ.F.mayMap` (`pushObj_eq`, `pushArr_eq`). Hence, by
`InversePair.pushFwd_resetFwd`, it sends the objects fixed by a forward reset `r_S` to objects fixed
by `r_S` (`FixedCompat.mayMap_fixed`).
-/

noncomputable section

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.SectionedFibrationClassification.InversePair StableAdams.SectionedFibrationClassification.RigidSubset
  CategoryTheory StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.ForwardMay

variable {P Q : GradedTPC.{0}} (hCP : P.ConstantSymmetry) (hptP : PointedLabels P)
  (hCQ : Q.ConstantSymmetry) (hptQ : PointedLabels Q)

/-- The fixed-smash compatibilities of the graded components of a graded functor. -/
structure FixedCompat (Φ : GradedContPermFunctor P Q) : Prop where
  continuous_fX : ∀ i, Continuous (Φ.fX i)
  continuous_fG : ∀ i, Continuous (Φ.fG i)
  fX_pt : ∀ i, Φ.fX i (P.pt i) = Q.pt i
  fX_act : ∀ i x g, Φ.fX i (P.act i x g) = Q.act i (Φ.fX i x) (Φ.fG i g)
  fX_tX : ∀ i j x y, Φ.fX (i + j) (P.tX i j x y) = Q.tX i j (Φ.fX i x) (Φ.fX j y)
  fG_tG : ∀ i j g h, Φ.fG (i + j) (P.tG i j g h) = Q.tG i j (Φ.fG i g) (Φ.fG j h)
  fG_s : ∀ i j, Φ.fG (i + j) ((Classical.choose hCP) i j : P.G _) = ((Classical.choose hCQ) i j : Q.G _)

namespace FixedCompat

variable {hCP hptP hCQ hptQ} {Φ : GradedContPermFunctor P Q} (hΦ : FixedCompat hCP hCQ Φ)

/-- The induced map of the fixed-smash action data. -/
def toHom : FixedSmashHom (toFixedSmash hCP hptP) (toFixedSmash hCQ hptQ) where
  fV := Φ.fX
  fM := Φ.fG
  continuous_fV := hΦ.continuous_fX
  continuous_fM := hΦ.continuous_fG
  fV_pt := hΦ.fX_pt
  fV_act := hΦ.fX_act
  fV_tV := hΦ.fX_tX
  fM_tM := hΦ.fG_tG
  fM_s := hΦ.fG_s

theorem obMap_eq (x : P.Ob) : (hΦ.toHom (hptP := hptP) (hptQ := hptQ)).obMap x = Φ.F.obMap x :=
  Q.obEquiv.injective (((hΦ.toHom (hptP := hptP) (hptQ := hptQ)).obEquiv_obMap x).trans
    (Φ.obEquiv_obMap x).symm)

theorem morMap_eq (m : P.Mor) : (hΦ.toHom (hptP := hptP) (hptQ := hptQ)).morMap m = Φ.F.morMap m :=
  Q.morEquiv.injective (((hΦ.toHom (hptP := hptP) (hptQ := hptQ)).morEquiv_morMap m).trans
    (Φ.morEquiv_morMap m).symm)

variable {A : Type} [DecidableEq A] {a₀ : A}

/-- **The pushforward of records is the May functoriality of `F`** on objects. -/
theorem pushObj_eq (a : MayObj P.toPermCat A a₀) :
    (hΦ.toHom (hptP := hptP) (hptQ := hptQ)).toStrict.pushObj a = Φ.F.toStrictPerm.pushObj a :=
  StableAdams.SectionedFibrationClassification.MayObj.ext_val (fun S => hΦ.obMap_eq _) fun S T h => hΦ.morMap_eq _

theorem pushArr_eq (f : MayArr P.toPermCat A a₀) :
    (hΦ.toHom (hptP := hptP) (hptQ := hptQ)).toStrict.pushArr f = Φ.F.toStrictPerm.pushArr f :=
  MayArr.ext_cv (hΦ.pushObj_eq _) (hΦ.pushObj_eq _) fun S => hΦ.morMap_eq _

variable {J : NatGrade A a₀}

/-- **`F.mayMap` preserves rigid (fixed-record) objects.** -/
theorem mayMap_fixed (S : RigidSubset A a₀) (a : FwdOb (toFixedSmash hCP hptP) J)
    (ha : resetFwd S a = a) :
    resetFwd S (pushFwd (hΦ.toHom (hptP := hptP) (hptQ := hptQ)) a) =
      pushFwd (hΦ.toHom (hptP := hptP) (hptQ := hptQ)) a :=
  (pushFwd_resetFwd _ S a).symm.trans (congrArg _ ha)

end FixedCompat

end StableAdams.ConnectiveComplexKTheory.ForwardMay
