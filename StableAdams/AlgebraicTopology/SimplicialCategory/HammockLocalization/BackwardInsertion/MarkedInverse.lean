module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.BackwardInsertion.MarkedInsertion
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The marked-only inverse `R_m` and its zigzags

The inverse
`R_m` of the marked-only insertion `IinsM` is the construction at `K = Δ[0]` regarded as constant
`q`-simplices (`Rm`), and `R_m ⋙ I_m ⟵ L_m ⟶ 1`, `I_m ⋙ R_m ⟵ R_{*,m} ⟶ R_{s,m} ⟵ 1` inside
the marked-only categories (`mk_big`, `mk_small`).
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite Simplicial
  MorphismProperty

universe v u v' u'

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.MarkedZ

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD
  StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Input StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Input.In StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Pref StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Chain
  StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Cons StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.NR StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Read StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.ReadIns
 StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Zig StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.BwdIns StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Marked
open StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.MixedConv (markedOnly WqMarked)
open StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.REnd (Wc)

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  (D : SimplicialModelData M) {q i j : ℕ} {X Y : McfS M}

variable (q i j X Y) in
/-- The marked-only big hammocks. -/
abbrev BBm := WqMarked (Wc M) q (mpm2 i j) (toDeg q X) (toDeg q Y)

variable (q i j X Y) in
/-- The marked-only small hammocks. -/
abbrev SSm := WqMarked (Wc M) q (mpm (i + j)) (toDeg q X) (toDeg q Y)

variable (q i j X Y) in
/-- The inclusion of the marked-only big hammocks. -/
abbrev ιB : BBm q i j X Y ⥤ BB q i j X Y := (markedOnly (Wc M) q _ _ _).ι

variable (q i j X Y) in
/-- The inclusion of the marked-only small hammocks. -/
abbrev ιS : SSm q i j X Y ⥤ SS q i j X Y := (markedOnly (Wc M) q _ _ _).ι

variable (q i j X Y) in
/-- The marked reading of the marked-only big hammocks. -/
abbrev ρB : RD (ιB q i j X Y) 0 0 := ρM (ιB q i j X Y) (fun c => c.property)

variable (q i j X Y) in
/-- **The marked-only inverse** `R_m`. -/
def Rm : BBm q i j X Y ⥤ SSm q i j X Y :=
  ObjectProperty.lift _ (Rf D (ρB q i j X Y) (canonFP D _))
    (rf_marked D (ιB q i j X Y) (fun c => c.property) _)

/-- The intermediate functor `L_m`. -/
def Lm : BBm q i j X Y ⥤ BBm q i j X Y :=
  ObjectProperty.lift _ (Lf D (ρB q i j X Y)) (lf_marked D (ιB q i j X Y) (fun c => c.property))

/-- **`R_m ⋙ I_m ⟵ L_m ⟶ 1`.** -/
theorem mk_big : NatZigzag (Rm D q i j X Y ⋙ IinsM q i j X Y) (𝟭 _) :=
  Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
      ⟨liftNat (F₁ := Lm D) (F₂ := Rm D q i j X Y ⋙ IinsM q i j X Y)
        (big2 D (ρB q i j X Y))⟩))
    (Relation.EqvGen.rel _ _ ⟨liftNat (F₁ := Lm D) (F₂ := 𝟭 _) (big1 D (ρB q i j X Y))⟩)

variable (q i j X Y) in
/-- The marked reading of the inserted marked-only small hammocks. -/
abbrev ρS : RD (ιS q i j X Y ⋙ Iins q i j X Y) 0 0 :=
  ρM (ιS q i j X Y ⋙ Iins q i j X Y) (fun c => Iins_markedOnly q i j X Y c.obj c.property)

lemma hJ : Iins q i j X Y = insQ q i j X Y := Iins_eq_insF q i j X Y

/-- `R_{*,m}`. -/
def Rstm : SSm q i j X Y ⥤ SSm q i j X Y :=
  ObjectProperty.lift _ (Rf D (ρS q i j X Y) (commonP D _ hJ _))
    (rf_marked D _ (fun c => Iins_markedOnly q i j X Y c.obj c.property) _)

/-- `R_{s,m}`. -/
def Rsm : SSm q i j X Y ⥤ SSm q i j X Y :=
  ObjectProperty.lift _ (Rf D (ρS q i j X Y) (splitP D _ hJ _))
    (rf_marked D _ (fun c => Iins_markedOnly q i j X Y c.obj c.property) _)

/-- **`I_m ⋙ R_m ⟵ R_{*,m} ⟶ R_{s,m} ⟵ 1`.** -/
theorem mk_small : NatZigzag (IinsM q i j X Y ⋙ Rm D q i j X Y) (𝟭 _) :=
  Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
      ⟨liftNat (F₁ := Rstm D) (F₂ := IinsM q i j X Y ⋙ Rm D q i j X Y)
        (sm1 D (ιS q i j X Y) hJ (ρS q i j X Y))⟩))
    (Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.rel _ _ ⟨liftNat (F₁ := Rstm D) (F₂ := Rsm D)
        (sm2 D (ιS q i j X Y) hJ (ρS q i j X Y))⟩)
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
        ⟨liftNat (F₁ := 𝟭 _) (F₂ := Rsm D) (sm3 D (ιS q i j X Y) hJ (ρS q i j X Y))⟩)))

end StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.MarkedZ
