module

public import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.NestedPairInclusions
public import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.Representatives

@[expose] public section

/-!
# Nested triple: pointed-set arrows

The specified representative maps `i_d, q_d`, the quotient maps
`I_d, Q_d`, the top cube `t_n`, its reinterpretation `δ_n`, the connecting map
`Δ_n = jStar ∘ bd`, all whole-homotopy constructions, and the five-term arrow list.
-/

open scoped unitInterval Topology Topology.Homotopy StableAdams.CubicalRelativeHomotopy

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Nested

open StableAdams.CubicalRelativeHomotopy StableAdams.NestedSubtype StableAdams.NestedPairInclusions



/-! ### The pointed arrows -/

section Triple

variable {X : Type u} [TopologicalSpace X] (A B : Set X) (h : B ⊆ A) (b : B)

/-- `B_A = {z ∈ A | z.val ∈ B}`. -/
abbrev BA : Set A := {z : A | z.val ∈ B}

/-- `a = ⟨b.val, h b.property⟩`. -/
abbrev aPt : A := ⟨b.val, h b.property⟩

/-- `b_A = ⟨a, b.property⟩`. -/
abbrev bA : BA A B := nest A B h b

omit [TopologicalSpace X] in
theorem bA_val : ((bA A B h b : BA A B) : A) = aPt A B h b := rfl

/-- `i_d = RelGenLoop.map ι`. -/
abbrev iRep (d : ℕ) : RelGenLoop d A (BA A B) (bA A B h b) → RelGenLoop d X B b :=
  RelGenLoop.map (iota A B h b)

/-- `q_d = RelGenLoop.map q`. -/
abbrev qRep (d : ℕ) : RelGenLoop d X B b → RelGenLoop d X A (aPt A B h b) :=
  RelGenLoop.map (q A B h b)

/-- `I_d = RelHomotopyGroup.map ι`, `Q_d = RelHomotopyGroup.map q`. -/
abbrev Imap (d : ℕ) : π_rel d A (BA A B) (bA A B h b) → π_rel d X B b :=
  RelHomotopyGroup.map (iota A B h b)

abbrev Qmap (d : ℕ) : π_rel d X B b → π_rel d X A (aPt A B h b) :=
  RelHomotopyGroup.map (q A B h b)

/-- The top cube `t_n(p) = bdGen p : Ω^n(A, a)`. -/
abbrev topCube {n : ℕ} (p : RelGenLoop (n + 1) X A (aPt A B h b)) :
    Ω^ (Fin n) A (aPt A B h b) :=
  RelHomotopyGroup.bdGen p

/-- Its reinterpretation `δ_n(p)` as a relative `n`-cube of `L` (identical continuous cube). -/
abbrev deltaRep {n : ℕ} (p : RelGenLoop (n + 1) X A (aPt A B h b)) :
    RelGenLoop n A (BA A B) (bA A B h b) :=
  RelHomotopyGroup.jStarGen (A := BA A B) (a := bA A B h b) (topCube A B h b p)

/-- `Δ_n = jStar n A B_A b_A ∘ bd n X A a`, through literally `HomotopyGroup (Fin n) A a`. -/
abbrev Delta (n : ℕ) : π_rel (n + 1) X A (aPt A B h b) → π_rel n A (BA A B) (bA A B h b) :=
  RelHomotopyGroup.jStar n A (BA A B) (bA A B h b) ∘ RelHomotopyGroup.bd n X A (aPt A B h b)

end Triple

end StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Nested
