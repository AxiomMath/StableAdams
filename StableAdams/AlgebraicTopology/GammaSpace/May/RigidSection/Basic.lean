module

public import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.FullSubcategory
public import StableAdams.AlgebraicTopology.SphericalFibration.NormalizerComparison.HigherLabelGroups
public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.CategoryTopology
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rigid sections of the forward May category and their coordinate action

For a graded topological permutative category `P`, `n`, a rank `I` and a pointed subset `S`:

* `rigidMay P n I S`: the full subcategory of the forward May category
  `mayContPermCat P (Fin (n + 1)) 0` on objects of rank `I` whose singleton objects
  `a_{{0,t}}` are the basepoint for `t ∉ S`, with k-ified subspace topologies — the rigid section
  `𝒜_I^S`;
* `gCoord P n I S`: the action of `G_I = G^I ×_k G_I^+` on the `S`-rigid part of
  `X^I ×_k G_I^+` by `(x, h) · (g, k) = (x g, h k)` (`GradedTPC.tgtC`).  It requires the
  labels to fix the basepoints (`PointedLabels`), which holds for the matrix examples.
-/

noncomputable section

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.GradedTPC Topology

namespace StableAdams.ConnectiveComplexKTheory.Graded

variable (P : GradedTPC.{0}) (n : ℕ)

/-- The forward May category `𝒜(𝐧)` as a continuous internal category. -/
abbrev mayCat : ContArrowCat.{0} :=
  (mayContPermCat P.toContPermCat (Fin (n + 1)) 0).toContArrowCat

variable (I : JJ n → ℕ) (S : RigidSubset (Fin (n + 1)) 0)

/-- **`S`-rigid May objects of rank `I`**: singleton objects outside `S` are basepoints. -/
def RigidOb (a : MayTop P.toContPermCat (Fin (n + 1)) 0) : Prop :=
  P.rank n a = I ∧ ∀ t : JJ n, t.1 ∉ S.carrier →
    P.obEquiv ((show MayObj P.toPermCat (Fin (n + 1)) 0 from a).ob (single t)) = ⟨I t, P.pt (I t)⟩

/-- The object set of the rigid section. -/
def rigidSet : Set (mayCat P n).Ob := {a | RigidOb P n I S a}

/-- **The rigid section `𝒜_I^S(𝐧)`** of the forward May category. -/
abbrev rigidMay : ContArrowCat.{0} := fullSub (mayCat P n) (rigidSet P n I S)

/-- Labels fix basepoints. -/
def PointedLabels : Prop := ∀ i (g : P.G i), P.act i (P.pt i) g = P.pt i

/-- The coordinate object space `X^I ×_k G_I^+`. -/
abbrev YP : Type := KProd (KPi fun t : JJ n => P.X (I t)) (GPlus P.G (extGrade I))

/-- The label monoid `G_I = G^I ×_k G_I^+`. -/
abbrev MP : Type := KProd (KPi fun t : JJ n => P.G (I t)) (GPlus P.G (extGrade I))

/-- The singleton coordinates. -/
def yx (y : YP P n I) : ∀ t : JJ n, P.X (I t) := (show _ × _ from y).1

/-- The higher coordinates. -/
def yh (y : YP P n I) : ∀ T : HigherSubsets n, UnitsV (P.G (gradeSum (extGrade I) T.1)) :=
  (show _ × _ from y).2

/-- The `S`-rigidity condition on coordinates. -/
def RigidY (y : YP P n I) : Prop := ∀ t : JJ n, t.1 ∉ S.carrier → yx P n I y t = P.pt (I t)

/-- The `S`-rigid coordinate object space, k-ified. -/
abbrev YS : Type := KSpace {y : YP P n I // RigidY P n I S y}

theorem rigidY_tgtC (hpt : PointedLabels P) (y : YP P n I) (hy : RigidY P n I S y) (m : MP P n I) :
    RigidY P n I S (P.tgtC I (show P.MorPiece I from (y, m))) := fun t ht => by
  change P.act (I t) (yx P n I y t) _ = _
  rw [hy t ht, hpt]

/-- The coordinate action `(x, h) · (g, k) = (x g, h k)`. -/
def gAct (hpt : PointedLabels P) (y : YS P n I S) (m : MP P n I) : YS P n I S :=
  (⟨P.tgtC I (show P.MorPiece I from ((show {y // RigidY P n I S y} from y).1, m)),
    rigidY_tgtC P n I S hpt _ (show {y // RigidY P n I S y} from y).2 m⟩ :
      {y : YP P n I // RigidY P n I S y})

theorem gAct_val (hpt : PointedLabels P) (y : YS P n I S) (m : MP P n I) :
    (show {y // RigidY P n I S y} from gAct P n I S hpt y m).1 =
      P.tgtC I (show P.MorPiece I from ((show {y // RigidY P n I S y} from y).1, m)) := rfl

theorem continuous_gAct (hpt : PointedLabels P) :
    Continuous fun p : KSpace (YS P n I S × MP P n I) =>
      gAct P n I S hpt (show YS P n I S × MP P n I from p).1 (show YS P n I S × MP P n I from p).2 := by
  -- the coordinates `KSpace (YS × M) → MorPiece I`
  have h0 : Continuous fun p : YS P n I S × MP P n I =>
      ((show {y // RigidY P n I S y} from p.1).1, p.2) :=
    (continuous_subtype_val.comp ((continuous_kspace_val (Y := {y : YP P n I // RigidY P n I S y})).comp
      continuous_fst)).prodMk continuous_snd
  have h1 := StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous.{0, 0} ⟨_, h0⟩
  have h2 : Continuous fun p : KSpace (YS P n I S × MP P n I) =>
      P.tgtC I (show P.MorPiece I from ((show {y // RigidY P n I S y} from
        (show YS P n I S × MP P n I from p).1).1, (show YS P n I S × MP P n I from p).2)) :=
    (P.continuous_tgtC I).comp h1
  have h3 : Continuous fun p : KSpace (YS P n I S × MP P n I) =>
      (⟨P.tgtC I (show P.MorPiece I from ((show {y // RigidY P n I S y} from
        (show YS P n I S × MP P n I from p).1).1, (show YS P n I S × MP P n I from p).2)),
        rigidY_tgtC P n I S hpt _ (show {y // RigidY P n I S y} from
          (show YS P n I S × MP P n I from p).1).2 _⟩ : {y : YP P n I // RigidY P n I S y}) :=
    h2.subtype_mk _
  exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (YS P n I S × MP P n I))
    {y : YP P n I // RigidY P n I S y} _).1 h3

/-- **The coordinate rigid action** of `G_I` on the `S`-rigid part of `X^I ×_k G_I^+`. -/
def gCoord (hpt : PointedLabels P) (hWY : IsWeakHausdorff (YP P n I))
    (hWM : IsWeakHausdorff (MP P n I)) : ContRightAction (YS P n I S) (MP P n I) where
  act := gAct P n I S hpt
  act_one y := by
    apply Subtype.ext
    rw [gAct_val]
    refine Prod.ext (funext fun t => P.act_one _ _) (funext fun T => mul_one _)
  act_mul y g h := by
    apply Subtype.ext
    rw [gAct_val, gAct_val, gAct_val]
    refine Prod.ext (funext fun t => P.act_mul _ _ _ _) (funext fun T => (mul_assoc _ _ _).symm)
  cgX := inferInstance
  cgG := inferInstance
  whX := isWeakHausdorff_kspace (isWeakHausdorff_subtype hWY {y | RigidY P n I S y})
  whG := hWM
  continuous_mul := kContinuous_mul_kprod (kContinuous_mul_kpi fun t => P.continuous_mul (I t))
    (kContinuous_mul_kpi fun T => kContinuous_mul_unitsV _ (P.continuous_mul _))
  continuous_act := continuous_gAct P n I S hpt

end StableAdams.ConnectiveComplexKTheory.Graded
