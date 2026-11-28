module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.BackwardInsertion.InverseZigzags
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The ambient backward identity insertion is an equivalence up to natural zigzags

The inverse
`R : 𝒲_q(- +^i - +^j -; X, Y) ⥤ 𝒲_q(- +^(i+j) -; X, Y)` reads every hammock as an ordinary
marked input diagram (the positive columns kept as level-`q` arrows), factors the central `w`
functorially, takes the canonical strong cotensor prefix and the retained successive tensor
completions of the suffix. Then
`R ⋙ I ⟵ L ⟶ 1` and `I ⋙ R ⟵ R_* ⟶ R_s ⟵ 1` (`amb_big`, `amb_small`), hence `N I` and `N R` are
inverse up to finite zigzags of actual simplicial homotopies and `N I` is weak
(`DegreewiseStandardLocalization.BwdIns.weak_of_natZigzag_inverse`).
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite Simplicial
  MorphismProperty

universe v u v' u'

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Amb

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD
  StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Input StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Input.In StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Pref StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Chain
  StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Cons StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.NR StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Read StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.ReadIns
  StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Zig StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.BwdIns

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  (D : SimplicialModelData M) {q i j : ℕ} {X Y : McfS M} {𝒞 : Type u'} [Category.{v'} 𝒞]

/-- The ambient readings: the positive columns themselves, at level `q`. -/
def ρA (G : 𝒞 ⥤ BB q i j X Y) : RD G q q where
  π₁ := Push.id q
  π₂ := Push.id q
  inj₁ _ _ h := h
  inj₂ _ _ h := h
  fP c l h := fc (G.obj c) (l + 1) (by change _ < i + j + 3; omega)
    (mpm2_s_P _ (by omega) (by omega) _)
  fS c l h := fc (G.obj c) (i + 2 + l) (by change _ < i + j + 3; omega)
    (mpm2_s_S _ (by omega) (by omega) _)
  hP _ _ _ := rfl
  hS _ _ _ := rfl

variable (q i j X Y) in
/-- **The ambient inverse** `R`. -/
def Ramb : BB q i j X Y ⥤ SS q i j X Y :=
  Rf D (ρA (𝟭 (BB q i j X Y))) (canonFP D _)

/-- **`R ⋙ I ⟵ L ⟶ 1`.** -/
theorem amb_big : NatZigzag (Ramb D q i j X Y ⋙ Iins q i j X Y) (𝟭 _) :=
  Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨big2 D (ρA (𝟭 (BB q i j X Y)))⟩))
    (Relation.EqvGen.rel _ _ ⟨big1 D (ρA (𝟭 (BB q i j X Y)))⟩)

lemma iins_ramb : Iins q i j X Y ⋙ Ramb D q i j X Y =
    Rf D (ρA (𝟭 (SS q i j X Y) ⋙ Iins q i j X Y)) (canonFP D _) := rfl

/-- **`I ⋙ R ⟵ R_* ⟶ R_s ⟵ 1`.** -/
theorem amb_small : NatZigzag (Iins q i j X Y ⋙ Ramb D q i j X Y) (𝟭 _) := by
  rw [iins_ramb]
  have hJ : Iins q i j X Y = insQ q i j X Y := Iins_eq_insF q i j X Y
  exact Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨sm1 D (𝟭 _) hJ (ρA _)⟩))
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨sm2 D (𝟭 _) hJ (ρA _)⟩)
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨sm3 D (𝟭 _) hJ (ρA _)⟩)))

end StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Amb
