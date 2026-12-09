/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Relative.Basic
import all TauCeti.AlgebraicTopology.Homotopy.Relative.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The based pairs of a triad and the excision inclusion

Let `A B ⊆ X` with intersection `C = A ∩ B` and a point `c ∈ C`. The source based pair is
`(A, A ∩ B, c)`, presented as `TopPair.ofInclusion (A ∩ B ⊆ A)`, and the target based pair is
`(X, B, c)`, presented as `TopPair.ofSubset B`. The inclusion `A ↪ X`, restricted to
`A ∩ B ↪ B`, is a morphism of based pairs `inclHom`. This is the map whose effect on the cubical relative
homotopy sets `RelHomotopyGroup (Fin j)` (classical `π_{j+1}`) is the subject of homotopy excision.

* `srcPair A B c`, `tgtPair A B c`, `inclHom A B c`;
* `inclHom_fst_apply`, `inclHom_snd_apply`, `inclHom_basepoint`: the component formulas and the
  basepoint equation;
* `inclHom_relGenLoop_apply`: on relative cubes, `inclHom` is postcomposition with `A ↪ X`.
-/

noncomputable section

open CategoryTheory TauCeti
open scoped unitInterval Topology Topology.Homotopy

universe u

namespace StableAdams.PLocalPicardGroup.HomotopyExcision

variable {X : Type u} [TopologicalSpace X] (A B : Set X)

/-- The source based pair `(A, A ∩ B, c)`. -/
def srcPair (c : ↥(A ∩ B)) : BasedTopPair.{u} :=
  ⟨TopPair.ofInclusion (X := TopCat.of X) (Set.inter_subset_left : A ∩ B ⊆ A), c⟩

/-- The target based pair `(X, B, c)`. -/
def tgtPair (c : ↥(A ∩ B)) : BasedTopPair.{u} :=
  ⟨TopPair.ofSubset (X := TopCat.of X) B, ⟨c.1, c.2.2⟩⟩

/-- The ambient component `A ↪ X` of the excision inclusion. -/
def inclFst : TopCat.of ↥A ⟶ TopCat.of X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The subspace component `A ∩ B ↪ B` of the excision inclusion. -/
def inclSnd : TopCat.of ↥(A ∩ B) ⟶ TopCat.of ↥B :=
  TopCat.ofHom ⟨fun x => ⟨x.1, x.2.2⟩, by fun_prop⟩

/-- The excision inclusion of pairs `(A, A ∩ B) ⟶ (X, B)`. -/
def inclPairHom : TopPair.ofInclusion (X := TopCat.of X) (Set.inter_subset_left : A ∩ B ⊆ A) ⟶
    TopPair.ofSubset (X := TopCat.of X) B :=
  TopPair.ofHom (inclFst A) (inclSnd A B) (by ext; rfl)

/-- **The excision inclusion of based pairs** `(A, A ∩ B, c) ⟶ (X, B, c)`. -/
def inclHom (c : ↥(A ∩ B)) : srcPair A B c ⟶ tgtPair A B c :=
  ⟨inclPairHom A B, rfl⟩

variable {A B}

@[simp]
theorem inclHom_fst_apply (c : ↥(A ∩ B)) (x : ↥A) :
    TopPair.Hom.fst (inclHom A B c).toTopPairHom x = (x : X) := rfl

@[simp]
theorem inclHom_snd_apply (c : ↥(A ∩ B)) (x : ↥(A ∩ B)) :
    (TopPair.Hom.snd (inclHom A B c).toTopPairHom x).1 = x.1 := rfl

/-- The excision inclusion preserves the basepoint. -/
theorem inclHom_basepoint (c : ↥(A ∩ B)) :
    TopPair.Hom.snd (inclHom A B c).toTopPairHom (srcPair A B c).basepoint =
      (tgtPair A B c).basepoint := rfl

@[simp]
theorem srcPair_map_basepoint (c : ↥(A ∩ B)) :
    (srcPair A B c).pair.map (srcPair A B c).basepoint = (⟨c.1, c.2.1⟩ : ↥A) := rfl

@[simp]
theorem tgtPair_map_basepoint (c : ↥(A ∩ B)) :
    (tgtPair A B c).pair.map (tgtPair A B c).basepoint = (c : X) := rfl

theorem mem_range_srcPair_map (c : ↥(A ∩ B)) (a : ↥A) :
    a ∈ Set.range (srcPair A B c).pair.map ↔ (a : X) ∈ B := by
  constructor
  · rintro ⟨x, rfl⟩
    exact x.2.2
  · intro h
    exact ⟨⟨a.1, a.2, h⟩, rfl⟩

theorem mem_range_tgtPair_map (c : ↥(A ∩ B)) (x : X) :
    x ∈ Set.range (tgtPair A B c).pair.map ↔ x ∈ B := by
  constructor
  · rintro ⟨y, rfl⟩
    exact y.2
  · intro h
    exact ⟨⟨x, h⟩, rfl⟩

/-- On relative cubes the excision inclusion is postcomposition with `A ↪ X`. -/
@[simp]
theorem inclHom_relGenLoop_apply {N : Type*} (c : ↥(A ∩ B)) (p : RelGenLoop N (srcPair A B c))
    (y : I × (I^N)) : RelGenLoop.map (inclHom A B c) p y = ((show ↥A from p y) : X) := (rfl)

end StableAdams.PLocalPicardGroup.HomotopyExcision
