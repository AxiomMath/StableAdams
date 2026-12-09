module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ZeroSectionNaturality
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Basic
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Limits
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.LatchingObject
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.EmptyMatching
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The functorial Reedy replacement with rigid sections: exact statement

Kitchloo, Lemma 6.1. The statement concerns a functor
`R : RigSObj ⥤ RigSObj` on the category of Γ-spaces with rigid sections (`StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections`) and a
natural transformation `η : 𝟭 ⟶ R`. **`IsRigidReedyReplacement R η`** records its nine clauses with the actual
classes; none of them is an input to the construction:

1. the base `(R E)^{0}` (`RigS.zeroGamma`, the zero-section Γ-space) is fibrant in the actual strict
   Bousfield–Friedlander model on `StableAdams.GammaSpaceHomotopyTheory.GammaSpace` (`StableAdams.SectionedFibrationClassification.BFGamma.BFFib` of its map to the terminal
   Γ-space), and `η^{0} = RigSHom.zeroNat η` is a BF cofibration and a BF weak map (`BFCof`, `BFWeak`);
2. for every `n` and `I`, the rigid-subset diagram `S ↦ (R E)_I^S` on `𝓕(𝐧)` with its actual Reedy structure
   (`RigidSubset.reedyStructure`: degree `|S∖{0}|`, inverse maps the retractions, direct maps the inclusions) is Reedy
   fibrant (`Reedy.reedyFib`), and `η` restricted to it is a Reedy cofibration and a Reedy weak equivalence
   (`Reedy.reedyCof`, `Reedy.reedyW`);
3. every projection `π_I^S : (R E)_I^S → (R B)_I = (R E)_I^{0}` (the actual rigid retraction) is a Kan fibration,
   and every `η_I^S : E_I^S → (R E)_I^S` is a cofibration and a weak equivalence of simplicial sets.

The grade decomposition, the rigid inclusion/retraction identities, all Γ maps (lifts), permutations, the rank-zero
grades and the empty case are part of the type `RigSObj` of `R E` and of the morphism type of `η`.

Also: `secNat` (the rigid-section maps as a natural transformation), the zero object `{0}` of `𝓕(𝐧)` with empty
latching/matching index categories (`isEmpty_matchObj_zero`, `isEmpty_latchObj_zero`), and consequences at `{0}`
(`kan_zero_of_reedyFib`).
-/

open CategoryTheory Limits HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory Reedy.hasPushouts_of_small Reedy.hasPullbacks_of_small

/-- The actual rigid-subset Reedy structure on `𝓕(𝐧)`. -/
abbrev rsReedy (n : ℕ) := RigidSubset.reedyStructure (A := Fin (n + 1)) (a₀ := (0 : Fin (n + 1)))

/-- The rigid-section maps of a morphism of Γ-spaces with rigid sections, as a natural transformation. -/
def secNat {A B : RigSObj.{u}} (h : A ⟶ B) (n : ℕ) (I : Vec n) : A.X.sec n I ⟶ B.X.sec n I where
  app S := (show RigSHom A.X B.X from h).φ n I S
  naturality _ _ g := (show RigSHom A.X B.X from h).φ_natural n I g

/-- The rigid projection `π_I^S : E_I^S → E_I^{0}`. -/
abbrev projZero (A : RigSObj.{u}) (n : ℕ) (I : Vec n) (S : RS n) :
    (A.X.sec n I).obj S ⟶ (A.X.sec n I).obj (zeroRS n) :=
  (A.X.sec n I).map (retr (zeroRS_le n S))

/-- **The exact statement of Kitchloo, Lemma 6.1.** -/
structure IsRigidReedyReplacement (R : RigSObj.{u} ⥤ RigSObj.{u}) (η : 𝟭 RigSObj.{u} ⟶ R) : Prop where
  base_fibrant : ∀ A, BFGamma.BFFib (terminal.from (R.obj A).X.zeroGamma)
  base_cof : ∀ A, BFGamma.BFCof (RigSHom.zeroNat (show RigSHom A.X (R.obj A).X from η.app A))
  base_weak : ∀ A, BFGamma.BFWeak (RigSHom.zeroNat (show RigSHom A.X (R.obj A).X from η.app A))
  reedy_fibrant : ∀ (A : RigSObj.{u}) (n : ℕ) (I : Vec n),
    Reedy.reedyFib (r := rsReedy n) (C := SSet.{u}) (terminal.from ((R.obj A).X.sec n I))
  reedy_cof : ∀ (A : RigSObj.{u}) (n : ℕ) (I : Vec n), Reedy.reedyCof (r := rsReedy n) (C := SSet.{u}) (secNat (η.app A) n I)
  reedy_weak : ∀ (A : RigSObj.{u}) (n : ℕ) (I : Vec n), Reedy.reedyW (C := SSet.{u}) (secNat (η.app A) n I)
  proj_fib : ∀ (A : RigSObj.{u}) (n : ℕ) (I : Vec n) (S : RS n), fibrations SSet.{u} (projZero (R.obj A) n I S)
  eta_cof : ∀ (A : RigSObj.{u}) (n : ℕ) (I : Vec n) (S : RS n),
    cofibrations SSet.{u} ((show RigSHom A.X (R.obj A).X from η.app A).φ n I S)
  eta_weak : ∀ (A : RigSObj.{u}) (n : ℕ) (I : Vec n) (S : RS n),
    weakEquivalences SSet.{u} ((show RigSHom A.X (R.obj A).X from η.app A).φ n I S)

/-! ### The zero object `{0}` of `𝓕(𝐧)` -/

theorem deg_zeroRS (n : ℕ) : RigidSubset.deg (zeroRS n) = 0 := by
  simp [RigidSubset.deg, zeroRS]

/-- The matching index of `{0}` is empty: there is no nonidentity retraction out of `{0}`. -/
instance isEmpty_matchObj_zero (n : ℕ) :
    IsEmpty (Reedy.MatchObj (inverse : MorphismProperty (RS n)) (zeroRS n)) :=
  ⟨fun b => by
    have h : RigidSubset.deg b.tgt < RigidSubset.deg (zeroRS n) := (rsReedy n).lt₁ b.hom b.inv b.ne
    rw [deg_zeroRS] at h
    exact Nat.not_lt_zero _ h⟩

/-- The latching index of `{0}` is empty: there is no nonidentity inclusion into `{0}`. -/
instance isEmpty_latchObj_zero (n : ℕ) :
    IsEmpty (Reedy.LatchObj (direct : MorphismProperty (RS n)) (zeroRS n)) :=
  ⟨fun a => by
    have h : RigidSubset.deg a.src < RigidSubset.deg (zeroRS n) := (rsReedy n).lt₂ a.hom a.dir a.ne
    rw [deg_zeroRS] at h
    exact Nat.not_lt_zero _ h⟩

/-- **At `{0}`, Reedy fibrancy is the Kan condition** for `E_I^{0}` (universe `0`, the actual models). -/
theorem kan_zero_of_reedyFib (n : ℕ) (F : RS n ⥤ SSet.{u})
    (h : Reedy.reedyFib (r := rsReedy n) (C := SSet.{u}) (terminal.from F)) :
    SSet.modelCategoryQuillen.J.rlp ((terminal.from F).app (zeroRS n)) := by
  have h0 := h (zeroRS n)
  refine (KanLimU.J_rlp_relMatch_iff_of_isEmpty (r := rsReedy n) (terminal.from F)).1 ?_
  exact (SSet.modelCategoryQuillen.fibration_iff _).1 ((fibration_iff _).2 h0)

end StableAdams.ArithmeticFractureSquare.RigidReedyU
