module

public import StableAdams.Topology.Algebra.Monoid.UnitsTopology
public import StableAdams.CategoryTheory.Monoidal.Permutative.Continuous
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Graded topological permutative categories

A graded topological permutative category (definition `TPC`) is a permutative category `𝒜`
whose object space is `∐_i Xⁱ` (pointed spaces with nondegenerate basepoints, `X⁰ = ∗`) and whose
arrow space is `∐_i Xⁱ ×_k G_i` for topological monoids `G_i` with nondegenerate units and
`G₀` trivial; source and target are projection and the right action, identities have label `1`
and composition multiplies labels. The tensor is given by pointed maps `Xⁱ × Xʲ → X^{i+j}` and
continuous homomorphisms `G_i × G_j → G_{i+j}`, `∗` is a strict unit and the tensor collapses
`∗_i × Xʲ` and `Xⁱ × ∗_j` to the basepoint for `i, j > 0`; the symmetry is given by a lift
`σ(x, y) = (x ⊗ y, s(x, y))`.

We record this as a continuous permutative category together with homeomorphisms
`Ob 𝒜 ≃ₜ ∐ Xⁱ`, `Mor 𝒜 ≃ₜ ∐ Xⁱ ×_k G_i` under which all structure maps are the displayed graded
formulas; the permutative axioms (strict associativity, unit, naturality of `σ` and its three
relations) are those of `𝒜`.
-/

open CategoryTheory TopologicalSpace

namespace StableAdams.SectionedFibrationClassification

universe u

/-- A graded topological permutative category. -/
structure GradedTPC extends ContPermCat.{u} where
  /-- the object spaces `Xⁱ` -/
  X : ℕ → Type u
  /-- the label monoids `G_i` -/
  G : ℕ → Type u
  [monG : ∀ i, Monoid (G i)]
  [topX : ∀ i, TopologicalSpace (X i)]
  [topG : ∀ i, TopologicalSpace (G i)]
  /-- the basepoints `∗_i` -/
  pt : ∀ i, X i
  hep_pt : ∀ i, HasHEPk ({pt i} : Set (X i))
  hep_one : ∀ i, HasHEPk ({1} : Set (G i))
  subsingleton_X_zero : Subsingleton (X 0)
  subsingleton_G_zero : Subsingleton (G 0)
  continuous_mul : ∀ i, KContinuous₂ (fun g h : G i => g * h)
  /-- the right actions `Xⁱ × G_i → Xⁱ` -/
  act : ∀ i, X i → G i → X i
  act_one : ∀ i x, act i x 1 = x
  act_mul : ∀ i x g h, act i x (g * h) = act i (act i x g) h
  continuous_act : ∀ i, Continuous fun p : KSpace (X i × G i) =>
    act i (show X i × G i from p).1 (show X i × G i from p).2
  /-- `Ob 𝒜 = ∐ Xⁱ` -/
  obEquiv : Ob ≃ₜ Σ i, X i
  /-- `Mor 𝒜 = ∐ Xⁱ ×_k G_i` -/
  morEquiv : Mor ≃ₜ Σ i, KSpace (X i × G i)
  src_eq : ∀ m, obEquiv (src m) =
    ⟨(morEquiv m).1, (show X _ × G _ from (morEquiv m).2).1⟩
  tgt_eq : ∀ m, obEquiv (tgt m) =
    ⟨(morEquiv m).1, act _ (show X _ × G _ from (morEquiv m).2).1
      (show X _ × G _ from (morEquiv m).2).2⟩
  ident_eq : ∀ a, morEquiv (ident a) =
    ⟨(obEquiv a).1, show KSpace (X _ × G _) from ((obEquiv a).2, 1)⟩
  comp_eq : ∀ f g (h : tgt f = src g) (e : (morEquiv g).1 = (morEquiv f).1),
    morEquiv (comp f g h) = ⟨(morEquiv f).1, show KSpace (X _ × G _) from
      ((show X _ × G _ from (morEquiv f).2).1,
        (show X _ × G _ from (morEquiv f).2).2 * e ▸ (show X _ × G _ from (morEquiv g).2).2)⟩
  /-- the tensor of objects `Xⁱ × Xʲ → X^{i+j}` -/
  tX : ∀ i j, X i → X j → X (i + j)
  /-- the tensor of labels `G_i × G_j → G_{i+j}` -/
  tG : ∀ i j, G i → G j → G (i + j)
  tG_one : ∀ i j, tG i j 1 1 = 1
  tG_mul : ∀ i j (g g' : G i) (h h' : G j), tG i j (g * g') (h * h') = tG i j g h * tG i j g' h'
  continuous_tX : ∀ i j, Continuous fun p : KSpace (X i × X j) =>
    tX i j (show X i × X j from p).1 (show X i × X j from p).2
  continuous_tG : ∀ i j, Continuous fun p : KSpace (G i × G j) =>
    tG i j (show G i × G j from p).1 (show G i × G j from p).2
  collapse_left : ∀ i j (y : X j), 0 < i → 0 < j → tX i j (pt i) y = pt (i + j)
  collapse_right : ∀ i j (x : X i), 0 < i → 0 < j → tX i j x (pt j) = pt (i + j)
  unit_eq : obEquiv unit = ⟨0, pt 0⟩
  tensorOb_eq : ∀ a b, obEquiv (tensorOb a b) =
    ⟨(obEquiv a).1 + (obEquiv b).1, tX _ _ (obEquiv a).2 (obEquiv b).2⟩
  tensorMor_eq : ∀ f g, morEquiv (tensorMor f g) =
    ⟨(morEquiv f).1 + (morEquiv g).1, show KSpace (X _ × G _) from
      (tX _ _ (show X _ × G _ from (morEquiv f).2).1 (show X _ × G _ from (morEquiv g).2).1,
        tG _ _ (show X _ × G _ from (morEquiv f).2).2 (show X _ × G _ from (morEquiv g).2).2)⟩
  /-- the symmetry labels `s(x, y) ∈ G_{i+j}` -/
  sig : ∀ i j, X i → X j → G (i + j)
  continuous_sig : ∀ i j, Continuous fun p : KSpace (X i × X j) =>
    sig i j (show X i × X j from p).1 (show X i × X j from p).2
  sym_eq : ∀ a b, morEquiv (sym a b) =
    ⟨(obEquiv a).1 + (obEquiv b).1, show KSpace (X _ × G _) from
      (tX _ _ (obEquiv a).2 (obEquiv b).2, sig _ _ (obEquiv a).2 (obEquiv b).2)⟩

namespace GradedTPC

variable (P : GradedTPC.{u})

attribute [instance] GradedTPC.monG GradedTPC.topX GradedTPC.topG

/-- The grade of an object. -/
def grade (a : P.Ob) : ℕ := (P.obEquiv a).1

/-- The grade of an arrow. -/
def morGrade (m : P.Mor) : ℕ := (P.morEquiv m).1

/-- The object coordinate of an arrow (its source point). -/
def morPt (m : P.Mor) : P.X (P.morGrade m) := (show P.X _ × P.G _ from (P.morEquiv m).2).1

/-- The label of an arrow. -/
def label (m : P.Mor) : P.G (P.morGrade m) := (show P.X _ × P.G _ from (P.morEquiv m).2).2

lemma grade_src (m : P.Mor) : P.grade (P.src m) = P.morGrade m := congrArg Sigma.fst (P.src_eq m)

lemma grade_tgt (m : P.Mor) : P.grade (P.tgt m) = P.morGrade m := congrArg Sigma.fst (P.tgt_eq m)

lemma grade_unit : P.grade P.unit = 0 := congrArg Sigma.fst P.unit_eq

lemma grade_tensorOb (a b : P.Ob) : P.grade (P.tensorOb a b) = P.grade a + P.grade b :=
  congrArg Sigma.fst (P.tensorOb_eq a b)

/-- Symmetry labels are constant on grades (`gradewise-constant-symmetry`): for each `i, j` a
fixed unit `s_{i,j} ∈ G_{i+j}ˣ` is the label of every `σ(x, y)` with `x ∈ Xⁱ`, `y ∈ Xʲ`. -/
def ConstantSymmetry : Prop :=
  ∃ s : ∀ i j, (P.G (i + j))ˣ, ∀ i j (x : P.X i) (y : P.X j), P.sig i j x y = (s i j : P.G (i + j))

lemma morEquiv_ident' (a : P.Ob) {i : ℕ} {x : P.X i} (h : P.obEquiv a = ⟨i, x⟩) :
    P.morEquiv (P.ident a) = ⟨i, show KSpace (P.X i × P.G i) from (x, 1)⟩ := by
  rw [P.ident_eq, h]

lemma morEquiv_comp' (f g : P.Mor) (hfg : P.tgt f = P.src g) {i : ℕ} {x y : P.X i} {a b : P.G i}
    (hf : P.morEquiv f = ⟨i, show KSpace (P.X i × P.G i) from (x, a)⟩)
    (hg : P.morEquiv g = ⟨i, show KSpace (P.X i × P.G i) from (y, b)⟩) :
    P.morEquiv (P.comp f g hfg) = ⟨i, show KSpace (P.X i × P.G i) from (x, a * b)⟩ := by
  rw [P.comp_eq f g hfg (by rw [hf, hg])]
  generalize_proofs e
  revert e
  rw [hf, hg]
  intro e
  rfl

lemma obEquiv_src' (m : P.Mor) {i : ℕ} {x : P.X i} {a : P.G i}
    (hm : P.morEquiv m = ⟨i, show KSpace (P.X i × P.G i) from (x, a)⟩) :
    P.obEquiv (P.src m) = ⟨i, x⟩ := by rw [P.src_eq, hm]

lemma obEquiv_tgt' (m : P.Mor) {i : ℕ} {x : P.X i} {a : P.G i}
    (hm : P.morEquiv m = ⟨i, show KSpace (P.X i × P.G i) from (x, a)⟩) :
    P.obEquiv (P.tgt m) = ⟨i, P.act i x a⟩ := by rw [P.tgt_eq, hm]

/-- The arrow with coordinates `(i, x, g)`. -/
def mkMor (i : ℕ) (x : P.X i) (g : P.G i) : P.Mor :=
  P.morEquiv.symm ⟨i, show KSpace (P.X i × P.G i) from (x, g)⟩

lemma morEquiv_mkMor (i : ℕ) (x : P.X i) (g : P.G i) :
    P.morEquiv (P.mkMor i x g) = ⟨i, show KSpace (P.X i × P.G i) from (x, g)⟩ :=
  P.morEquiv.apply_symm_apply _

/-- Every arrow has coordinates. -/
lemma exists_coords (m : P.Mor) :
    ∃ (i : ℕ) (x : P.X i) (a : P.G i), P.morEquiv m = ⟨i, show KSpace (P.X i × P.G i) from (x, a)⟩ :=
  ⟨(P.morEquiv m).1, (show P.X _ × P.G _ from (P.morEquiv m).2).1,
    (show P.X _ × P.G _ from (P.morEquiv m).2).2, rfl⟩

end GradedTPC

end StableAdams.SectionedFibrationClassification
