module

public import StableAdams.AlgebraicTopology.GammaSpace.OperatorCategory.BarEquivalence
public import StableAdams.AlgebraicTopology.GammaSpace.OperatorCategory.NormalizedBar
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory SSet

namespace StableAdams.PicardGammaSpace.GammaNormalize

noncomputable section
universe u
open StableAdams.GammaSpaceHomotopyTheory.UniversePolymorphicOperatorBar.Collapse

variable (X : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ SSet.{u})

def zeroSub (n : StableAdams.GammaSpaceHomotopyTheory.FinPt) : (X.obj n).Subcomplex :=
  Subcomplex.range (X.map (StableAdams.GammaSpaceHomotopyTheory.FinPt.fromZero n))

theorem zeroSub_map {m n : StableAdams.GammaSpaceHomotopyTheory.FinPt} (f : m ⟶ n) :
    zeroSub X m ≤ (zeroSub X n).preimage (X.map f) := by
  rintro U _ ⟨x, rfl⟩
  refine ⟨x, ?_⟩
  change (X.map (StableAdams.GammaSpaceHomotopyTheory.FinPt.fromZero n)).app U x =
    ((X.map (StableAdams.GammaSpaceHomotopyTheory.FinPt.fromZero m) ≫ X.map f).app U x)
  rw [← X.map_comp, StableAdams.GammaSpaceHomotopyTheory.FinPt.hom_zero_ext
    (StableAdams.GammaSpaceHomotopyTheory.FinPt.fromZero m ≫ f) (StableAdams.GammaSpaceHomotopyTheory.FinPt.fromZero n)]

def normalizeFunctor : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ PtSSet.{u} where
  obj n := CollPt (zeroSub X n)
  map f := StableAdams.GammaSpaceHomotopyTheory.UniversePolymorphicOperatorBar.OpBar.collMapPt (X.map f) (zeroSub_map X f)
  map_id n := NatTrans.ext (funext fun U => Pointed.Hom.ext (funext fun x => by
    induction x using Quotient.inductionOn with
    | h x =>
      cases x with
      | none => rfl
      | some z =>
        change Quotient.mk _ (some ((X.map (𝟙 n)).app U z)) = Quotient.mk _ (some z)
        rw [X.map_id]
        rfl))
  map_comp f g := NatTrans.ext (funext fun U => Pointed.Hom.ext (funext fun x => by
    induction x using Quotient.inductionOn with
    | h x =>
      cases x with
      | none => rfl
      | some z =>
        change Quotient.mk _ (some ((X.map (f ≫ g)).app U z)) =
          Quotient.mk _ (some ((X.map g).app U ((X.map f).app U z)))
        rw [X.map_comp]
        rfl))

theorem zeroSub_zero (U : SimplexCategoryᵒᵖ) (z : (X.obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0)).obj U) :
    z ∈ (zeroSub X (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0)).obj U := by
  refine ⟨z, ?_⟩
  rw [StableAdams.GammaSpaceHomotopyTheory.FinPt.hom_zero_ext (StableAdams.GammaSpaceHomotopyTheory.FinPt.fromZero (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0))
    (𝟙 (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0)), X.map_id]
  rfl

theorem normalize_reduced : StableAdams.GammaSpaceHomotopyTheory.IsReduced (normalizeFunctor X) := by
  intro U
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.inductionOn with
  | h a =>
    induction b using Quotient.inductionOn with
    | h b =>
      apply Quotient.sound
      refine Or.inr ⟨?_, ?_⟩
      · cases a with
        | none => trivial
        | some z => exact zeroSub_zero X U z
      · cases b with
        | none => trivial
        | some z => exact zeroSub_zero X U z

def normalize : GammaSpace.{u} := ⟨normalizeFunctor X, normalize_reduced X⟩

def quotientMap : X ⟶ normalizeFunctor X ⋙ PtSSet.toSSet where
  app n := coll (zeroSub X n)
  naturality _m _n f := (coll_collMap (X.map f) (zeroSub_map X f)).symm

theorem fromZero_injective (n : StableAdams.GammaSpaceHomotopyTheory.FinPt) (U : SimplexCategoryᵒᵖ) :
    Function.Injective ((X.map (StableAdams.GammaSpaceHomotopyTheory.FinPt.fromZero n)).app U) := by
  intro a b h
  have h' := congrArg ((X.map (StableAdams.GammaSpaceHomotopyTheory.FinPt.toZero n)).app U) h
  change ((X.map (StableAdams.GammaSpaceHomotopyTheory.FinPt.fromZero n) ≫ X.map (StableAdams.GammaSpaceHomotopyTheory.FinPt.toZero n)).app U a) =
    ((X.map (StableAdams.GammaSpaceHomotopyTheory.FinPt.fromZero n) ≫ X.map (StableAdams.GammaSpaceHomotopyTheory.FinPt.toZero n)).app U b) at h'
  rw [← X.map_comp, StableAdams.GammaSpaceHomotopyTheory.FinPt.hom_zero_ext
      (StableAdams.GammaSpaceHomotopyTheory.FinPt.fromZero n ≫ StableAdams.GammaSpaceHomotopyTheory.FinPt.toZero n)
      (𝟙 (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0)), X.map_id] at h'
  exact h'

theorem quotientMap_weak
    (h0 : SignedWordHammockDiagram.ThmA.WContr (X.obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0))) (n : StableAdams.GammaSpaceHomotopyTheory.FinPt) :
    SSetW.IsWeakEquivalence ((quotientMap X).app n) :=
  coll_weak _ (StableAdams.GammaSpaceHomotopyTheory.UniversePolymorphicOperatorBar.OpBar.contr_range _ (fromZero_injective X n) h0)

end
end StableAdams.PicardGammaSpace.GammaNormalize
