module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.ProMorphism
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.IsHypercover
public import StableAdams.CategoryTheory.Sites.Hypercover.Relative.TruncatedHomotopy
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Truncated Čech refinement

Fix `n`. The hypothesis `TruncCechRefine Ω X n` says: for every étale hypercovering `K` of `X`
(in the `IsPHyper (etSurj X)` form) there is a rigid cover `A` of `X` and a map of
`n`-truncated simplicial objects over `X` from the truncated Čech nerve of `∐ₓ Aₓ → X` to the
truncation of `K`. It is an independently meaningful statement about `X` (truncated cofinality of
Čech nerves among hypercoverings), expected for instance when every finite subset of `X` lies in
an affine open (Artin); it is **not** assumed here as an axiom and is not proved in this file.

The namespace `TruncComparison` relates this hypothesis to `hypPro Ω X` and `midPro Ω X` after
applying, levelwise, `n`-truncation followed by the quotient by truncated homotopy
(`toHTr n : SSet ⥤ hTr n`, and `PM n` on pro-objects):

* `toHTr_cechType_map`, `toHTr_hyperType_map`, `toHTr_toCech`, `midF_map`, `hypF_map`: the images
  under `toHTr n` of the transition maps of the rigid Čech type and of the rigid hypercover type,
  and of the comparison `RigidHypercover.toCech`, are the classes of `π₀` of truncated maps of
  simplicial objects over `X` (`cechOverHom`, `RigidHypercover.toCechOver`);
* `cA`, `cg`: for a pointed rigid hypercovering `R`, the rigid cover and the truncated map from its
  truncated Čech nerve to the truncation of `R` given by the hypothesis;
* `tilde`, `ε`, `tilde_counit`: transposes under the coskeleton adjunction.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial
open StableAdams.EtaleHomotopyType.PathPullback StableAdams.EtaleHomotopyType.HomRestriction

namespace StableAdams.EtaleHomotopyType

variable (Ω : Type u) [Field Ω] (X : Scheme.{u}) (n : ℕ)

/-- **Truncated Čech refinement** of `X` in degrees `≤ n`. -/
def TruncCechRefine : Prop :=
  ∀ K : SimplicialObject (Over X), IsPHyper (etSurj X) K →
    ∃ A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X,
      Nonempty ((SimplicialObject.truncation n).obj (cechOver (Arrow.mk A.totalMap)) ⟶
        (SimplicialObject.truncation n).obj K)

namespace TruncComparison

variable {Ω X n}

/-- Connected components, as a functor on `Sch/X`. -/
abbrev ρ : Over X ⥤ Type u := Over.forget X ⋙ StableAdams.AlgebraicPermutativeCategories.pi0

/-- `π₀` of a map of truncated simplicial objects over `X`. -/
abbrev piT {V W : SimplicialObject.Truncated (Over X) n} (g : V ⟶ W) :
    (V ⋙ ρ : SSet.Truncated n) ⟶ (W ⋙ ρ : SSet.Truncated n) :=
  Functor.whiskerRight g ρ

/-- The quotient functor. -/
abbrev Q : SSet.Truncated.{u} n ⥤ hTr.{u} n := CategoryTheory.Quotient.functor (tRel n)

/-- The truncated Čech nerve over `X` of a rigid cover. -/
abbrev Ct (B : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X) : SimplicialObject.Truncated (Over X) n :=
  (SimplicialObject.truncation n).obj (cechOver (Arrow.mk B.totalMap))

/-- The transpose of a truncated map into the coskeleton. -/
abbrev tilde {V K : SimplicialObject (Over X)}
    (u : (SimplicialObject.truncation n).obj V ⟶ (SimplicialObject.truncation n).obj K) :
    V ⟶ (SimplicialObject.cosk n).obj K :=
  (SimplicialObject.coskAdj n).homEquiv _ _ u

/-- The counit `tr_n cosk_n K ⟶ tr_n K`. -/
abbrev ε (K : SimplicialObject (Over X)) :
    (SimplicialObject.truncation n).obj ((SimplicialObject.cosk n).obj K) ⟶
      (SimplicialObject.truncation n).obj K :=
  (SimplicialObject.coskAdj n).counit.app _

lemma tilde_counit {V K : SimplicialObject (Over X)}
    (u : (SimplicialObject.truncation n).obj V ⟶ (SimplicialObject.truncation n).obj K) :
    (SimplicialObject.truncation n).map (tilde u) ≫ ε K = u := by
  rw [tilde, ← Adjunction.homEquiv_counit, Equiv.symm_apply_apply]

variable (hΩ₀ : ∀ z : X, Nonempty (X.residueField z ⟶ CommRingCat.of Ω))

/-- The map of Čech nerves over `X` induced by a map of rigid covers. -/
def cechOverHom {B B' : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X} (p : B' ⟶ B) :
    cechOver (Arrow.mk B'.totalMap) ⟶ cechOver (Arrow.mk B.totalMap) where
  app m := Over.homMk ((Arrow.mapCechNerve (RigidCover.arrowHom p)).app m) (by
    change WidePullback.lift _ _ _ ≫ WidePullback.base _ = WidePullback.base _
    rw [WidePullback.lift_base]
    exact Category.comp_id _)
  naturality _ _ φ := Over.OverMorphism.ext ((Arrow.mapCechNerve (RigidCover.arrowHom p)).naturality φ)

lemma toHTr_cechType_map {B B' : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X} (p : B' ⟶ B) :
    (toHTr n).map ((RigidCover.cechType Ω X).map p) =
      Q.map (piT ((SimplicialObject.truncation n).map (cechOverHom (B := B) (B' := B') p))) :=
  rfl

lemma toHTr_hyperType_map {R R' : RigidHypercover Ω X} (b : R ⟶ R') :
    (toHTr n).map ((RigidHypercover.hyperType Ω X).map b) =
      Q.map (piT ((SimplicialObject.truncation n).map b.f)) :=
  rfl

lemma toHTr_toCech (R : RigidHypercover Ω X) :
    (toHTr n).map ((RigidHypercover.toCech Ω X).app R) =
      Q.map (piT ((SimplicialObject.truncation n).map R.toCechOver)) :=
  rfl

section inverse

variable [IsLocallyNoetherian X] [IsSepClosed Ω] (hT : TruncCechRefine Ω X n)

variable (n) in
/-- The levelwise image functor on pro-objects. -/
abbrev PM : Pro.Obj.{u + 1, u} SSet.{u} ⥤ Pro.Obj.{u + 1, u} (hTr.{u} n) := Pro.map (toHTr n)

/-- The rigid cover supplied by the hypothesis for `R`. -/
def cA (R : PointedRigidHypercover Ω X) : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X :=
  (hT R.obj.W (R.obj.isPHyper hΩ₀)).choose

/-- The truncated map supplied by the hypothesis for `R`. -/
def cg (R : PointedRigidHypercover Ω X) :
    Ct (n := n) (cA hΩ₀ hT R) ⟶ (SimplicialObject.truncation n).obj R.obj.W :=
  (hT R.obj.W (R.obj.isPHyper hΩ₀)).choose_spec.some

/-- The index of `midPro` carrying the germ of the inverse at `R`. -/
abbrev cS (R : PointedRigidHypercover Ω X) : PointedRigidHypercover Ω X :=
  RigidWithBase.withBaseP (cA hΩ₀ hT R)

/-- Transport along `(withBase B).A₀ = B`. -/
def cE (B : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X) : Ct (n := n) (RigidWithBase.withBase B).A₀ ⟶ Ct B :=
  eqToHom (by rw [RigidWithBase.withBase_A₀])

lemma midF_map {S S' : PointedRigidHypercover Ω X} (s : S ⟶ S') :
    ((PM n).obj (midPro Ω X)).F.map s =
      Q.map (piT ((SimplicialObject.truncation n).map
        (cechOverHom (B := S'.obj.A₀) (B' := S.obj.A₀) ((RigidWithBase.cover₀P Ω X).map s)))) :=
  rfl

lemma hypF_map {R R' : PointedRigidHypercover Ω X} (b : R ⟶ R') :
    ((PM n).obj (hypPro Ω X)).F.map b = Q.map (piT ((SimplicialObject.truncation n).map b.hom.f)) :=
  rfl

end inverse

end TruncComparison

end StableAdams.EtaleHomotopyType
