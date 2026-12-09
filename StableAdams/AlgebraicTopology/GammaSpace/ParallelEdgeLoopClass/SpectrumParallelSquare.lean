module

public import StableAdams.AlgebraicTopology.GammaSpace.ParallelEdgeLoopClass.Basic
public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.GammaSpace.ParallelEdgeLoopClass.Conjugation
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.MappingTorusLoopClass
open StableAdams.EvenPicardSpectrum.MayRectification

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.GammaBinary

private theorem cut_conj_comp {C : Type*} [Category C] {A B A' B' : C}
    (u : A ≅ B) (v : A' ≅ B') (c : B ≅ B')
    (a : A ⟶ A') (e : A ⟶ B) (f : A' ⟶ B')
    (h₀ : u.hom ≫ c.hom = a ≫ v.hom) (h₁ : e ≫ c.hom = a ≫ f) :
    c.inv ≫ (u.inv ≫ e) ≫ c.hom = v.inv ≫ f := by
  have hh : u.inv ≫ a = c.hom ≫ v.inv := by
    apply (cancel_mono v.hom).mp
    calc
      (u.inv ≫ a) ≫ v.hom = u.inv ≫ (a ≫ v.hom) := Category.assoc _ _ _
      _ = u.inv ≫ (u.hom ≫ c.hom) := congrArg (u.inv ≫ ·) h₀.symm
      _ = c.hom := u.inv_hom_id_assoc _
      _ = (c.hom ≫ v.inv) ≫ v.hom := by
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  calc
    c.inv ≫ (u.inv ≫ e) ≫ c.hom = c.inv ≫ u.inv ≫ (e ≫ c.hom) := by
      simp only [Category.assoc]
    _ = c.inv ≫ u.inv ≫ (a ≫ f) := congrArg (fun m ↦ c.inv ≫ u.inv ≫ m) h₁
    _ = c.inv ≫ ((u.inv ≫ a) ≫ f) := by simp only [Category.assoc]
    _ = c.inv ≫ ((c.hom ≫ v.inv) ≫ f) := congrArg (fun m ↦ c.inv ≫ (m ≫ f)) hh
    _ = v.inv ≫ f := by simp only [Category.assoc, Iso.inv_hom_id_assoc]

private abbrev edgeClass {K : SSet.{1}} {a b : K _⦋0⦌} (e : K.Edge a b) :
    FundamentalGroupoid.mk (vertex a) ⟶ FundamentalGroupoid.mk (vertex b) :=
  ⟦realizedEdge e⟧

theorem stableCutTrace_parallelSquares (E : Spectrum.{1})
    {a b a' b' : (PtSSet.toSSet.obj (E.E 0)) _⦋0⦌}
    (e₀ e₁ : (PtSSet.toSSet.obj (E.E 0)).Edge a b)
    (f₀ f₁ : (PtSSet.toSSet.obj (E.E 0)).Edge a' b')
    (r : (PtSSet.toSSet.obj (E.E 0)).Edge a a')
    (s : (PtSSet.toSSet.obj (E.E 0)).Edge b b')
    (h₀ : edgeClass e₀ ≫ edgeClass s = edgeClass r ≫ edgeClass f₀)
    (h₁ : edgeClass e₁ ≫ edgeClass s = edgeClass r ≫ edgeClass f₁) :
    stableTrace E (positiveEdgeCut e₀ e₁) = stableTrace E (positiveEdgeCut f₀ f₁) := by
  let u : FundamentalGroupoid.mk (vertex a) ≅ FundamentalGroupoid.mk (vertex b) :=
    (Groupoid.isoEquivHom _ _).symm (edgeClass e₀)
  let v : FundamentalGroupoid.mk (vertex a') ≅ FundamentalGroupoid.mk (vertex b') :=
    (Groupoid.isoEquivHom _ _).symm (edgeClass f₀)
  let c : FundamentalGroupoid.mk (vertex b) ≅ FundamentalGroupoid.mk (vertex b') :=
    (Groupoid.isoEquivHom _ _).symm (edgeClass s)
  apply stableTrace_conjugateClass E (realizedEdge s)
  apply End.ext
  change c.inv ≫ (u.inv ≫ edgeClass e₁) ≫ c.hom = v.inv ≫ edgeClass f₁
  exact cut_conj_comp u v c (edgeClass r) (edgeClass e₁) (edgeClass f₁) h₀ h₁

end StableAdams.PLocalStableAdamsConjecture.GammaBinary
