module

public import StableAdams.AlgebraicTopology.HomotopyLimit.Cofinality.ParallelPair.IntegerRay
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.CostructuredArrow
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory CategoryTheory.Limits Quiver

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray

abbrev Iterates := CategoryTheory.SingleObj (Multiplicative ℕ)

private abbrev star : Iterates := CategoryTheory.SingleObj.star _

/-- The two arrows of the coequalizer diagram represent the identity and the
positive generator of the additive monoid of natural numbers. -/
def parallelPairToIterates : WalkingParallelPair ⥤ Iterates :=
  parallelPair (X := star) (Y := star) (Multiplicative.ofAdd (0 : ℕ)) (Multiplicative.ofAdd (1 : ℕ))

private instance : parallelPairToIterates.Faithful where
  map_injective {X Y} {f g} h := by
    change WalkingParallelPairHom X Y at f g
    cases f <;> cases g <;> first
    | rfl
    | change Multiplicative.ofAdd (0 : ℕ) = Multiplicative.ofAdd (1 : ℕ) at h
      exact (Nat.zero_ne_one (congrArg Multiplicative.toAdd h)).elim
    | change Multiplicative.ofAdd (1 : ℕ) = Multiplicative.ofAdd (0 : ℕ) at h
      exact (Nat.one_ne_zero (congrArg Multiplicative.toAdd h)).elim

private abbrev Comma (z : Iterates) := StructuredArrow z parallelPairToIterates

private def coord (i : WalkingParallelPair) (a : ℕ) : Vertex :=
  match i with
  | .zero => ⟨2 * a + 1⟩
  | .one => ⟨2 * a⟩

private def vertexOf {z : Iterates} (x : Comma z) : Vertex :=
  coord x.right (Multiplicative.toAdd x.hom)

private abbrev label (z : Iterates) (i : WalkingParallelPair) (a : ℕ) : Comma z :=
  StructuredArrow.mk (S := z) (T := parallelPairToIterates) (Y := i) (Multiplicative.ofAdd a)

private def objectAt (z : Iterates) (a : Vertex) : Comma z :=
  if a.index % 2 = 1 then label z .zero (a.index / 2)
  else label z .one (a.index / 2)

private theorem vertexOf_objectAt (z : Iterates) (a : Vertex) : vertexOf (objectAt z a) = a := by
  unfold objectAt
  split
  · rename_i h
    apply Vertex.ext
    change 2 * (a.index / 2) + 1 = a.index
    omega
  · rename_i h
    apply Vertex.ext
    change 2 * (a.index / 2) = a.index
    omega

private theorem objectAt_vertexOf {z : Iterates} (x : Comma z) : objectAt z (vertexOf x) = x := by
  have h (i : WalkingParallelPair) (a : ℕ) :
      objectAt z (vertexOf (label z i a)) = label z i a := by
    cases i with
    | zero =>
      change (if (2*a+1)%2 = 1 then label z .zero ((2*a+1)/2)
        else label z .one ((2*a+1)/2)) = label z .zero a
      rw [ite_eq_left (by omega), show (2*a+1)/2 = a by omega]
    | one =>
      change (if (2*a)%2 = 1 then label z .zero ((2*a)/2)
        else label z .one ((2*a)/2)) = label z .one a
      rw [ite_eq_right (by omega), show (2*a)/2 = a by omega]
  have hx : label z x.right (Multiplicative.toAdd x.hom) = x := (StructuredArrow.eq_mk x).symm
  simpa only [hx] using h x.right (Multiplicative.toAdd x.hom)

private def edgeToArrow (z : Iterates) {a b : Vertex} (e : a ⟶ b) : objectAt z a ⟶ objectAt z b := by
  obtain ⟨ha, hab⟩ := e.down
  dsimp [toLine] at ha hab
  unfold objectAt
  rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  by_cases h : b.index = a.index + 1
  · refine StructuredArrow.homMk WalkingParallelPairHom.right ?_
    change (Multiplicative.ofAdd (1 + a.index / 2) : Multiplicative ℕ) =
      Multiplicative.ofAdd (b.index / 2)
    congr 1
    omega
  · refine StructuredArrow.homMk WalkingParallelPairHom.left ?_
    change (Multiplicative.ofAdd (0 + a.index / 2) : Multiplicative ℕ) =
      Multiplicative.ofAdd (b.index / 2)
    congr 1
    omega

private def rayToComma (z : Iterates) : Paths Vertex ⥤ Comma z :=
  Paths.lift { obj := objectAt z, map := edgeToArrow z }

private theorem commaArrow_eq {z : Iterates} {x y : Comma z} (f g : x ⟶ y) : f = g := by
  apply StructuredArrow.hom_ext
  apply parallelPairToIterates.map_injective
  have h := congrArg Multiplicative.toAdd ((StructuredArrow.w f).trans (StructuredArrow.w g).symm)
  change (parallelPairToIterates.map f.right).toAdd + x.hom.toAdd =
    (parallelPairToIterates.map g.right).toAdd + x.hom.toAdd at h
  exact congrArg Multiplicative.ofAdd (Nat.add_right_cancel h)

private theorem ray_noLoop {a : Vertex} (e : a ⟶ a) : False := integerRay_isTree.no_loops a e

private theorem ray_noLengthTwo {a b c : Vertex} (e : a ⟶ b) (f : b ⟶ c) : False := by
  obtain ⟨ha, hab⟩ := e.down
  have hb := f.down.1
  omega

private theorem rayPath_eq {a b : Vertex} (p q : Path a b) : p = q := by
  cases p with
  | nil =>
    cases q with
    | nil => rfl
    | cons r f =>
      cases r with
      | nil => exact (ray_noLoop f).elim
      | cons r e => exact (ray_noLengthTwo e f).elim
  | cons r e =>
    cases r with
    | cons r f => exact (ray_noLengthTwo f e).elim
    | nil =>
      cases q with
      | nil => exact (ray_noLoop e).elim
      | cons s f =>
        cases s with
        | nil =>
          have hef := integerRay_isTree.no_parallel _ _ e f
          exact congrArg (fun h => Path.nil.cons h) hef
        | cons s g => exact (ray_noLengthTwo g f).elim

private def arrowPath {z : Iterates} {i j : WalkingParallelPair} (a b : ℕ)
    (f : i ⟶ j) (h : (label z i a).hom ≫ parallelPairToIterates.map f = (label z j b).hom) :
    Path (coord i a) (coord j b) := by
  change WalkingParallelPairHom i j at f
  cases f with
  | id i =>
    change (Multiplicative.ofAdd (0 + a) : Multiplicative ℕ) = Multiplicative.ofAdd b at h
    have hab : a = b := (zero_add a).symm.trans (congrArg Multiplicative.toAdd h)
    subst b
    exact Path.nil
  | left =>
    change (Multiplicative.ofAdd (0 + a) : Multiplicative ℕ) = Multiplicative.ofAdd b at h
    have hab : a = b := (zero_add a).symm.trans (congrArg Multiplicative.toAdd h)
    refine Path.nil.cons ⟨?_⟩
    dsimp [coord, toLine]
    omega
  | right =>
    change (Multiplicative.ofAdd (1 + a) : Multiplicative ℕ) = Multiplicative.ofAdd b at h
    have hab : 1 + a = b := congrArg Multiplicative.toAdd h
    refine Path.nil.cons ⟨?_⟩
    dsimp [coord, toLine]
    omega

private instance (z : Iterates) : (rayToComma z).Faithful where
  map_injective {X Y} {f g} _ := rayPath_eq (a := X) (b := Y) f g

private instance (z : Iterates) : (rayToComma z).Full where
  map_surjective {a b} f := by
    let x := objectAt z a
    let y := objectAt z b
    change x ⟶ y at f
    have p : Path (vertexOf x) (vertexOf y) :=
      arrowPath (Multiplicative.toAdd x.hom) (Multiplicative.toAdd y.hom) f.right (StructuredArrow.w f)
    rw [vertexOf_objectAt z a, vertexOf_objectAt z b] at p
    exact ⟨p, commaArrow_eq _ _⟩

private instance (z : Iterates) : (rayToComma z).EssSurj where
  mem_essImage x := ⟨vertexOf x, ⟨eqToIso (objectAt_vertexOf x)⟩⟩

private instance (z : Iterates) : (rayToComma z).IsEquivalence where

/-- The homotopy-finality fibre of the two-arrow presentation is the
path category of the alternating nonnegative ray. -/
def parallelPairCommaEquivalence (z : Iterates) : Paths Vertex ≌ Comma z :=
  (rayToComma z).asEquivalence

theorem parallelPairComma_contractible (z : Iterates) :
    StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA.WContr (nerve (Comma z)) :=
  (StableAdams.GammaSpaceHomotopyTheory.GadgetBarConstruction.weak_iff_of_weak_source _
    (StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA.nerveMap_weak_of_equivalence (parallelPairCommaEquivalence z))).1
      integerRay_contractible

open StableAdams.GammaSpaceHomotopyTheory

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
