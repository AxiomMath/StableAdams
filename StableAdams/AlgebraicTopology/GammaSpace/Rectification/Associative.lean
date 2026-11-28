module

public import StableAdams.AlgebraicTopology.GammaSpace.Rectification.CircleRestriction
public import StableAdams.AlgebraicTopology.GammaSpace.Rectification.BarComparison
public import StableAdams.AlgebraicTopology.GammaSpace.Rectification.Augmentation
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The associative rectification of a special Γ-space: constructions

For a Γ-space `B` (at `GammaSpace.{u}`, any universe `u`):

* `XB B`: `B` restricted along `ξ : 𝒟 → ℱ`, a reduced `𝒟`-diagram (`D`-algebra); special iff `B` is;
* `AB B = Ψ (XB B)`: its monadic rectification, a reduced Barratt–Eccles algebra;
* `MB B = |AB B|`: the strict associative topological monoid;
* `WB B = diag B(D, D, XB B)` with the natural zigzag `XB B ← WB B → R (AB B)`
  (`epsB`, `chiB`: `epsD`, `chi`);
* level `𝟏`: `zL B : WB(𝟏) → B(𝟏)`, `zR B : WB(𝟏) → U (AB B)`, and `zL0 B : WB(𝟏) → ∇(B)₀`
  (through `nablaZeroIso`);
* level `𝟐`: the identity label of `E(2)` on the fold `𝟐 → 𝟏` is carried by `zR` to the strict
  multiplication (`zR_fold`) and by `zL` to `B(fold)` (`zLm_labAct`);
* bar level: `bLs B : diag (WB B)|_Δ → ∇(B)₁` and `bR B : |diag (WB B)|_Δ| → B (MB B)`.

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

variable (B : GammaSpace.{u})

/-- **The rectifying Barratt–Eccles algebra** `A_B = Ψ (XB B) = diag B(TL, D, XB B)`. -/
def AB : Tmonad.{u}.Algebra := Psi.obj (XB B)

/-- The middle of the zigzag, `diag B(D, D, XB B)`. -/
def WB : Dmonad.{u}.Algebra := Bdiag.obj (XB B)

/-- The left map of the zigzag `XB B ← WB B` (the augmentation `ε`). -/
def epsB : WB B ⟶ XB B := epsD.app (XB B)

/-- The right map of the zigzag `WB B → R (AB B)` (the comparison `χ`). -/
def chiB : WB B ⟶ powerDiagram.obj (AB B) := chi.app (XB B)

/-- The left map at level `𝐦`. -/
def zLm (m : FinPt) : toSSet.obj ((WB B).A.obj.obj ⟨m⟩) ⟶ toSSet.obj (B.obj.obj m) :=
  toSSet.map ((epsB B).f.hom.app ⟨m⟩)

/-- **The left map at level `𝟏`**, `WB(𝟏) → B(𝟏)`. -/
abbrev zL : toSSet.obj ((WB B).A.obj.obj (P 1)) ⟶ toSSet.obj (B.obj.obj (FinPt.of 1)) :=
  zLm B (FinPt.of 1)

/-- **The right map at level `𝟏`**, `WB(𝟏) → (R A_B)(𝟏) = A_B¹ ≅ A_B`. -/
def zR : toSSet.obj ((WB B).A.obj.obj (P 1)) ⟶ U (AB B) :=
  toSSet.map ((chiB B).f.hom.app (P 1)) ≫ (powOneIso (AB B).A).hom

theorem zL_weak : SSetW.IsWeakEquivalence (zL B) := epsD_weak (XB B) (P 1)

theorem zR_weak (hB : B.IsSpecial) : SSetW.IsWeakEquivalence (zR B) := by
  have : IsIso (powOneIso (AB B).A).hom := Iso.isIso_hom _
  exact (chi_weak (XB B) ((isSpecialPi_XB_iff B).2 hB) (P 1)).comp
    (SSetW.isWeakEquivalence_of_isIso (powOneIso (AB B).A).hom)

/-! ### Level `𝟐`: compatibility with the multiplications -/

/-- **The left map commutes with every identity-labelled operator**, which acts on `B` by the
based map itself. -/
theorem zLm_labAct {m n : FinPt} (α : m ⟶ n) :
    labAct (WB B) α ≫ zLm B n = zLm B m ≫ toSSet.map (B.obj.map α) := by
  exact (labAct_hom (epsB B) α).trans
    (congrArg (toSSet.map ((epsB B).f.hom.app ⟨m⟩) ≫ ·) (labAct_XB B α))

lemma zR_labAct_app {m : FinPt} (α : m ⟶ FinPt.of 1) (q : ℕ)
    (w : (WB B).A.obj.obj ⟨m⟩ |>.obj (op ⦋q⦌)) :
    (zR B).app (op ⦋q⦌) ((labAct (WB B) α).app (op ⦋q⦌) w) =
      ((labAct (powerDiagram.obj (AB B)) α).app (op ⦋q⦌)
        ((toSSet.map ((chiB B).f.hom.app ⟨m⟩)).app (op ⦋q⦌) w) : Fin 1 → _) 0 := by
  have h := congrArg (fun φ => φ.app (op ⦋q⦌) w) (labAct_hom (chiB B) α)
  exact congrFun h 0

/-- **The coherent multiplication of `B` is transported to the strict multiplication**: the
identity-labelled fold `𝟐 → 𝟏` of the middle diagram, followed by `zR`, is the strict
multiplication of `A_B` applied to the two Segal coordinates (the identity-labelled projections
`ρ₀, ρ₁ : 𝟐 → 𝟏`) followed by `zR`. -/
theorem zR_fold :
    labAct (WB B) (FinPt.fold 2) ≫ zR B =
      CartesianMonoidalCategory.lift (labAct (WB B) (FinPt.proj 2 0) ≫ zR B)
        (labAct (WB B) (FinPt.proj 2 1) ≫ zR B) ≫ muHom (AB B) := by
  ext ⟨⟨q⟩⟩ w
  change (zR B).app (op ⦋q⦌) ((labAct (WB B) (FinPt.fold 2)).app (op ⦋q⦌) w) =
    mul ((zR B).app (op ⦋q⦌) ((labAct (WB B) (FinPt.proj 2 0)).app (op ⦋q⦌) w))
      ((zR B).app (op ⦋q⦌) ((labAct (WB B) (FinPt.proj 2 1)).app (op ⦋q⦌) w))
  have h0 := zR_labAct_app B (FinPt.fold 2) q w
  have h1 := zR_labAct_app B (FinPt.proj 2 0) q w
  have h2 := zR_labAct_app B (FinPt.proj 2 1) q w
  exact h0.trans ((labAct_fold_two (AB B) q _).trans (congrArg₂ mul
    ((labAct_proj_two (AB B) q _ 0).symm.trans h1.symm)
    ((labAct_proj_two (AB B) q _ 1).symm.trans h2.symm)))

/-! ### The bar level -/

/-- **The left bar map** `diag (WB B)|_Δ → diag (XB B)|_Δ = segalBar B ≅ ∇(B)₁`. -/
def bLs : StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj (circRes (WB B)) ⟶ toSSet.obj (B.nablaLevel 1) :=
  StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (circResMap (epsB B)) ≫ (diagCircResXBIso B).hom ≫
    toSSet.map (SegalSpectrification.nablaOneIsoSegalBar B).inv

theorem bLs_weak : SSetW.IsWeakEquivalence (bLs B) :=
  (diag_circRes_weak _ (epsD_weak (XB B))).comp
    ((SSetW.isWeakEquivalence_of_isIso _).comp (SSetW.isWeakEquivalence_of_isIso _))

end StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification
