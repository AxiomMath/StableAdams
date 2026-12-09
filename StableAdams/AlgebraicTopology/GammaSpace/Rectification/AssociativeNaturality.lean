module

public import StableAdams.AlgebraicTopology.GammaSpace.Rectification.Associative
public import StableAdams.AlgebraicTopology.GammaSpace.Rectification.BarRealization
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the associative rectification

For a map `f : B ⟶ B'` of Γ-spaces (`GammaSpace.{u}`):

* `ABmap f = Ψ (XB f) : A_B ⟶ A_B'` and `WBmap f = diag B(D, D, XB f)`;
* the zigzag `XB ← WB → R A` is natural (`epsB_natural`, `chiB_natural`, the naturality
  of `epsD` and `chi`), and so are the level-`𝟏` maps (`zL_natural`, `zR_natural`);
* the bar map is natural: `bLs_natural` (into `∇(f)₁`).

Universe-general: the label universe is an arbitrary `u`.
-/

noncomputable section

open CategoryTheory MonoidalCategory Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PiSegal StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Coend StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralFreeAlgebraMonad.FreeEU StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.FreeE StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PowerDiag StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Rect StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.BEOp hiding EDiagram ofGamma isReduced_ofGamma
open StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.BEOp

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification

open StableAdams.GammaSpaceHomotopyTheory.AssociativeRectification

/-! ### The bar construction is natural in algebra maps -/

section BarNat

variable {C C' : Tmonad.{u}.Algebra} (h : C ⟶ C')

/-- The induced map of rows `Cⁿ → C'ⁿ`. -/
abbrev rowMapS (X : FinPt) : rowS C X ⟶ rowS C' X :=
  toSSet.map ((powerDiagram.map h).f.hom.app ⟨X⟩)

end BarNat

/-! ### The zigzag is natural in the Γ-space -/

variable {B B' : GammaSpace.{u}} (f : B ⟶ B')

/-- `A_f = Ψ (XB f)`. -/
def ABmap : AB B ⟶ AB B' := Psi.map (XBmap f)

/-- `diag B(D, D, XB f)`. -/
def WBmap : WB B ⟶ WB B' := Bdiag.map (XBmap f)

theorem epsB_natural : WBmap f ≫ epsB B' = epsB B ≫ XBmap f := epsD.naturality (XBmap f)

theorem chiB_natural : WBmap f ≫ chiB B' = chiB B ≫ powerDiagram.map (ABmap f) :=
  chi.naturality (XBmap f)

theorem zL_natural : toSSet.map ((WBmap f).f.hom.app (P 1)) ≫ zL B' =
    zL B ≫ toSSet.map (f.hom.app (FinPt.of 1)) := by
  exact (toSSet.map_comp _ _).symm.trans ((congrArg
    (fun φ : WB B ⟶ XB B' => toSSet.map (φ.f.hom.app (P 1))) (epsB_natural f)).trans
    (toSSet.map_comp _ _))

theorem zR_natural : toSSet.map ((WBmap f).f.hom.app (P 1)) ≫ zR B' =
    zR B ≫ toSSet.map (ABmap f).f := by
  have h := congrArg (fun φ : WB B ⟶ powerDiagram.obj (AB B') => toSSet.map (φ.f.hom.app (P 1)))
    (chiB_natural f)
  ext ⟨⟨q⟩⟩ w
  exact congrFun (congrArg (fun φ => (φ.app (op ⦋q⦌) w : Fin 1 → (AB B').A.obj (op ⦋q⦌))) h) 0

/-- The circle restriction of `XB f` is `circle ⋙ f ⋙ U`. -/
lemma XBmap_circRes_comp :
    StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (circResMap (XBmap f)) ≫ (diagCircResXBIso B').hom ≫
        toSSet.map (SegalSpectrification.nablaOneIsoSegalBar B').inv =
      (diagCircResXBIso B).hom ≫ toSSet.map (SegalSpectrification.nablaOneIsoSegalBar B).inv ≫
        toSSet.map (B.nablaLevelMap f 1) := by
  ext K x
  have h1 := congrArg (fun φ => Pointed.Hom.toFun (NatTrans.app φ K) x)
    (f.hom.naturality (SegalSpectrification.circleSmashOneIso.inv.app K ≫
      StableAdams.GammaSpaceHomotopyTheory.sphereOneIso.inv.app K))
  simp only [NatTrans.comp_app, Functor.map_comp, Pointed.Hom.comp_toFun'] at h1
  exact h1.symm

theorem bLs_natural :
    StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (circResMap (WBmap f)) ≫ bLs B' =
      bLs B ≫ toSSet.map (B.nablaLevelMap f 1) := by
  have e : circResMap (WBmap f) ≫ circResMap (epsB B') = circResMap (epsB B) ≫
      circResMap (XBmap f) :=
    congrArg circResFunctor.map (epsB_natural f)
  rw [bLs, bLs, ← Category.assoc, ← Functor.map_comp, e, Functor.map_comp, Category.assoc,
    XBmap_circRes_comp]
  simp only [Category.assoc]

end StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification
