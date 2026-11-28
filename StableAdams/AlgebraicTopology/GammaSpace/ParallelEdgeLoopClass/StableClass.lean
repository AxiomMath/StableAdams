module

public import StableAdams.AlgebraicTopology.GammaSpace.ParallelEdgeLoopClass.Basic
public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.Special.Multiplication
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Functor
import Mathlib.CategoryTheory.Shift.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Naturality
import StableAdams.AlgebraicTopology.GammaSpace.BinaryFold.AssociatedSpectrum
import StableAdams.AlgebraicTopology.GammaSpace.ParallelEdgeLoopClass.Conjugation
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.MappingTorusLoopClass
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.PicardFundamentalGroup StableAdams.EvenPicardSpectrum.MayRectification

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.GammaBinary

private abbrev U := PtSSet.toSSet.{1}

def gammaCutTrace (B : GammaSpace.{1}) {a b : (U.obj (B.obj.obj (FinPt.of 1))) _⦋0⦌}
    (e₀ e₁ : (U.obj (B.obj.obj (FinPt.of 1))).Edge a b) : B.nabla.stableHomotopyGroup 1 :=
  let k := U.map B.nablaZeroIso.inv
  stableTrace B.nabla (positiveEdgeCut (e₀.map k) (e₁.map k))

private theorem assocInverseSquare {C : Type*} [Category C] {A B A' B' : C}
    (i : A ≅ A') (j : B ≅ B') (f : A ⟶ B) (g : A' ⟶ B')
    (h : f ≫ j.hom = i.hom ≫ g) : i.inv ≫ f = g ≫ j.inv := by
  apply (cancel_mono j.hom).mp
  simp only [Category.assoc, h, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

private theorem stableTrace_cast_point (E : Spectrum.{1}) {x y : realizedZero E}
    (p : Path x x) (h : y = x) : stableTrace E (p.cast h h) = stableTrace E p := by
  subst y
  rfl

private theorem edge_map_comp {K L M : SSet.{1}} {a b : K _⦋0⦌}
    (e : K.Edge a b) (i : K ⟶ L) (j : L ⟶ M) :
    (e.map i).map j = e.map (i ≫ j) := by
  apply SSet.Edge.ext
  rfl

private theorem stableCutTrace_map_comp {E F : Spectrum.{1}} (f : E ⟶ F)
    {K : SSet.{1}} {a b : K _⦋0⦌}
    (i : K ⟶ U.obj (E.E 0)) (e₀ e₁ : K.Edge a b) :
    stableHomotopyGroupMap f 1 (stableTrace E (positiveEdgeCut (e₀.map i) (e₁.map i))) =
      stableTrace F (positiveEdgeCut (e₀.map (i ≫ U.map (f.f 0)))
        (e₁.map (i ≫ U.map (f.f 0)))) := by
  let m := U.map (f.f 0)
  let P := positiveEdgeCut (e₀.map i) (e₁.map i)
  have hp := positiveEdgeCut_map m (e₀.map i) (e₁.map i)
  refine (stableTrace_map f P).trans ?_
  refine (stableTrace_cast_point F _ (vertex_app m (i.app _ b)).symm).symm.trans ?_
  exact (congrArg (fun p ↦ stableTrace F p) hp).trans
    (by rw [edge_map_comp, edge_map_comp])

private theorem gammaCutTrace_map_square {A B : GammaSpace.{1}} (f : A.nabla ⟶ B.nabla)
    (g : A.obj.obj (FinPt.of 1) ⟶ B.obj.obj (FinPt.of 1))
    (h : f.f 0 ≫ B.nablaZeroIso.hom = A.nablaZeroIso.hom ≫ g) :
    (U.map A.nablaZeroIso.inv : U.obj (A.obj.obj (FinPt.of 1)) ⟶ U.obj (A.nabla.E 0)) ≫
      U.map (f.f 0) = U.map g ≫ U.map B.nablaZeroIso.inv := by
  let u : A.obj.obj (FinPt.of 1) ⟶ A.nabla.E 0 := A.nablaZeroIso.inv
  let v : B.obj.obj (FinPt.of 1) ⟶ B.nabla.E 0 := B.nablaZeroIso.inv
  have hs : u ≫ f.f 0 = g ≫ v :=
    assocInverseSquare A.nablaZeroIso B.nablaZeroIso (f.f 0) g h
  exact (U.map_comp u (f.f 0)).symm.trans
    ((congrArg (fun k : A.obj.obj (FinPt.of 1) ⟶ B.nabla.E 0 ↦ U.map k) hs).trans
      (U.map_comp g v))

theorem gammaCutTrace_map {A B : GammaSpace.{1}} (f : A.nabla ⟶ B.nabla)
    (g : A.obj.obj (FinPt.of 1) ⟶ B.obj.obj (FinPt.of 1))
    (h : f.f 0 ≫ B.nablaZeroIso.hom = A.nablaZeroIso.hom ≫ g)
    {a b : (U.obj (A.obj.obj (FinPt.of 1))) _⦋0⦌}
    (e₀ e₁ : (U.obj (A.obj.obj (FinPt.of 1))).Edge a b) :
    stableHomotopyGroupMap f 1 (gammaCutTrace A e₀ e₁) =
      gammaCutTrace B (e₀.map (U.map g)) (e₁.map (U.map g)) := by
  let i : U.obj (A.obj.obj (FinPt.of 1)) ⟶ U.obj (A.nabla.E 0) :=
    U.map A.nablaZeroIso.inv
  let j : U.obj (B.obj.obj (FinPt.of 1)) ⟶ U.obj (B.nabla.E 0) :=
    U.map B.nablaZeroIso.inv
  let r := U.map g
  let read (k : U.obj (A.obj.obj (FinPt.of 1)) ⟶ U.obj (B.nabla.E 0)) :=
    stableTrace B.nabla (positiveEdgeCut (e₀.map k) (e₁.map k))
  have hmap := stableCutTrace_map_comp f i e₀ e₁
  have hs := congrArg read (gammaCutTrace_map_square f g h)
  have ht : read (r ≫ j) = gammaCutTrace B (e₀.map r) (e₁.map r) := by
    change read (r ≫ j) =
      stableTrace B.nabla (positiveEdgeCut ((e₀.map r).map j) ((e₁.map r).map j))
    rw [edge_map_comp, edge_map_comp]
  exact hmap.trans (hs.trans ht)

theorem gammaCutTrace_same (B : GammaSpace.{1})
    {a b : (U.obj (B.obj.obj (FinPt.of 1))) _⦋0⦌}
    (e : (U.obj (B.obj.obj (FinPt.of 1))).Edge a b) :
    gammaCutTrace B e e = 0 := by
  let k := U.map B.nablaZeroIso.inv
  let p := positiveEdgeCut (e.map k) (e.map k)
  let x := vertex (k.app (op ⦋0⦌) b)
  have h : FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl x)
      (FundamentalGroup.fromPath ⟦p⟧) = FundamentalGroup.fromPath ⟦Path.refl x⟧ := by
    rw [positiveEdgeCut_same, map_one]
    rfl
  exact (stableTrace_conjugateClass B.nabla (Path.refl x) p (Path.refl x) h).trans
    (stableTrace_refl_any B.nabla x)

theorem gammaCutTrace_fold_eq_second (B : GammaSpace.{1}) (hB : B.IsSpecial)
    {a b : (U.obj (B.obj.obj (FinPt.of 2))) _⦋0⦌}
    (e₀ e₁ : (U.obj (B.obj.obj (FinPt.of 2))).Edge a b)
    (h₀ : gammaCutTrace B (e₀.map (U.map (B.obj.map (FinPt.proj 2 0))))
      (e₁.map (U.map (B.obj.map (FinPt.proj 2 0)))) = 0) :
    gammaCutTrace B (e₀.map (U.map (B.obj.map (FinPt.fold 2))))
        (e₁.map (U.map (B.obj.map (FinPt.fold 2)))) =
      gammaCutTrace B (e₀.map (U.map (B.obj.map (FinPt.proj 2 1))))
        (e₁.map (U.map (B.obj.map (FinPt.proj 2 1)))) := by
  have h := (gammaCutTrace_map (coordSpectrum B 0) _ (coordSpectrum_zero B 0) e₀ e₁).trans h₀
  exact (gammaCutTrace_map (foldSpectrum B) _ (foldSpectrum_zero B) e₀ e₁).symm.trans
    ((stableFold_eq_right B hB 1 (gammaCutTrace (doubleGamma B) e₀ e₁) h).trans
      (gammaCutTrace_map (coordSpectrum B 1) _ (coordSpectrum_zero B 1) e₀ e₁))

def gammaQZeroUnit (B : GammaSpace.{1}) :
    U.obj (B.obj.obj (FinPt.of 1)) ⟶ U.obj ((Spectrum.qFunctor.obj B.nabla).E 0) :=
  U.map B.nablaZeroIso.inv ≫ U.map ((Spectrum.qUnitNat.app B.nabla).f 0)

theorem gammaQCutTrace (B : GammaSpace.{1}) {a b : (U.obj (B.obj.obj (FinPt.of 1))) _⦋0⦌}
    (e₀ e₁ : (U.obj (B.obj.obj (FinPt.of 1))).Edge a b) :
    stableHomotopyGroupMap (Spectrum.qUnitNat.app B.nabla) 1 (gammaCutTrace B e₀ e₁) =
      stableTrace (Spectrum.qFunctor.obj B.nabla)
        (positiveEdgeCut (e₀.map (gammaQZeroUnit B)) (e₁.map (gammaQZeroUnit B))) := by
  let v := Spectrum.qUnitNat.app B.nabla
  let k := U.map B.nablaZeroIso.inv
  let f := U.map (v.f 0)
  let P := positiveEdgeCut (e₀.map k) (e₁.map k)
  refine (stableTrace_map v P).trans ?_
  refine (stableTrace_cast_point (Spectrum.qFunctor.obj B.nabla) _
    (vertex_app f (k.app _ b)).symm).symm.trans ?_
  exact congrArg (fun p ↦ stableTrace (Spectrum.qFunctor.obj B.nabla) p)
    (positiveEdgeCut_map f (e₀.map k) (e₁.map k))

end StableAdams.PLocalStableAdamsConjecture.GammaBinary
