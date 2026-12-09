module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.RankEquality
public import StableAdams.Topology.Algebra.Monoid.UnitsTopology
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-!
# Graded topological permutative data

A `GradedTopData` records, on Hausdorff compactly generated graded spaces `Xⁱ` and
topological groups `G_i`, exactly the pointwise form of the axioms of a graded algebraic permutative
category (`StableAdams.AlgebraicPermutativeCategories.GradedPermCat`): right actions, tensors on objects and labels, the symmetry
lift, strict units and associativity (rank equalities transported along `▸`), the basepoint collapse
for positive ranks, and the four symmetry relations; together with continuity out of the k-ified
products, basepoint and unit closed HEP, and trivial rank zero.

`GradedTopData.toGradedTPC` assembles from it the graded topological
permutative category with object space `∐ Xⁱ` and arrow space `∐ Xⁱ ×_k G_i`.
-/

open StableAdams.SectionedFibrationClassification

namespace StableAdams.AlgebraicPermutativeCategories

/-- Pointwise graded topological permutative data. -/
structure GradedTopData where
  X : ℕ → Type
  G : ℕ → Type
  [grpG : ∀ i, Group (G i)]
  [topX : ∀ i, TopologicalSpace (X i)]
  [topG : ∀ i, TopologicalSpace (G i)]
  cgX : ∀ i, UCompactlyGeneratedSpace.{0} (X i)
  cgG : ∀ i, UCompactlyGeneratedSpace.{0} (G i)
  t2X : ∀ i, T2Space (X i)
  t2G : ∀ i, T2Space (G i)
  pt : ∀ i, X i
  hep_pt : ∀ i, HasHEPk ({pt i} : Set (X i))
  hep_one : ∀ i, HasHEPk ({1} : Set (G i))
  subsingleton_X_zero : Subsingleton (X 0)
  subsingleton_G_zero : Subsingleton (G 0)
  continuous_mul : ∀ i, KContinuous₂ (fun g h : G i => g * h)
  continuous_inv : ∀ i, Continuous fun g : G i => g⁻¹
  act : ∀ i, X i → G i → X i
  act_one : ∀ i x, act i x 1 = x
  act_mul : ∀ i x g h, act i x (g * h) = act i (act i x g) h
  continuous_act : ∀ i, Continuous fun p : KSpace (X i × G i) =>
    act i (show X i × G i from p).1 (show X i × G i from p).2
  tX : ∀ i j, X i → X j → X (i + j)
  tG : ∀ i j, G i → G j → G (i + j)
  sig : ∀ i j, X i → X j → G (i + j)
  continuous_tX : ∀ i j, Continuous fun p : KSpace (X i × X j) =>
    tX i j (show X i × X j from p).1 (show X i × X j from p).2
  continuous_tG : ∀ i j, Continuous fun p : KSpace (G i × G j) =>
    tG i j (show G i × G j from p).1 (show G i × G j from p).2
  continuous_sig : ∀ i j, Continuous fun p : KSpace (X i × X j) =>
    sig i j (show X i × X j from p).1 (show X i × X j from p).2
  tG_one : ∀ i j, tG i j 1 1 = 1
  tG_mul : ∀ i j (g g' : G i) (h h' : G j), tG i j (g * g') (h * h') = tG i j g h * tG i j g' h'
  tX_act : ∀ i j (x : X i) (y : X j) (g : G i) (h : G j),
    tX i j (act i x g) (act j y h) = act (i + j) (tX i j x y) (tG i j g h)
  collapse_left : ∀ i j (y : X j), 0 < i → 0 < j → tX i j (pt i) y = pt (i + j)
  collapse_right : ∀ i j (x : X i), 0 < i → 0 < j → tX i j x (pt j) = pt (i + j)
  tX_unit_left : ∀ j (u : X 0) (y : X j), tX 0 j u y = (Nat.zero_add j).symm ▸ y
  tX_unit_right : ∀ i (x : X i) (u : X 0), tX i 0 x u = x
  tG_unit_left : ∀ j (u : G 0) (h : G j), tG 0 j u h = (Nat.zero_add j).symm ▸ h
  tG_unit_right : ∀ i (g : G i) (u : G 0), tG i 0 g u = g
  tX_assoc : ∀ i j k (x : X i) (y : X j) (z : X k),
    (Nat.add_assoc i j k ▸ tX (i + j) k (tX i j x y) z : X (i + (j + k))) = tX i (j + k) x (tX j k y z)
  tG_assoc : ∀ i j k (g : G i) (h : G j) (l : G k),
    (Nat.add_assoc i j k ▸ tG (i + j) k (tG i j g h) l : G (i + (j + k))) = tG i (j + k) g (tG j k h l)
  sig_tgt : ∀ i j (x : X i) (y : X j),
    act (i + j) (tX i j x y) (sig i j x y) = (Nat.add_comm j i ▸ tX j i y x : X (i + j))
  sig_natural : ∀ i j (x : X i) (y : X j) (g : G i) (h : G j),
    tG i j g h * sig i j (act i x g) (act j y h) = sig i j x y * (Nat.add_comm j i ▸ tG j i h g : G (i + j))
  sig_unit_left : ∀ j (u : X 0) (y : X j), sig 0 j u y = 1
  sig_unit_right : ∀ i (x : X i) (u : X 0), sig i 0 x u = 1
  sig_sig : ∀ i j (x : X i) (y : X j), sig i j x y * (Nat.add_comm j i ▸ sig j i y x : G (i + j)) = 1
  hexagon : ∀ i j k (x : X i) (y : X j) (z : X k),
    (Nat.add_assoc i j k ▸ sig (i + j) k (tX i j x y) z : G (i + (j + k))) =
      tG i (j + k) 1 (sig j k y z) * (rankHex i j k ▸ tG (i + k) j (sig i k x z) 1 : G (i + (j + k)))

attribute [instance] GradedTopData.grpG GradedTopData.topX GradedTopData.topG

end StableAdams.AlgebraicPermutativeCategories
