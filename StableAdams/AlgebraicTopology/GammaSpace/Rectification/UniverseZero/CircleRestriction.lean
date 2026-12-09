module

public import StableAdams.AlgebraicTopology.GammaSpace.OperatorCategory.IdentityLabelled
public import StableAdams.AlgebraicTopology.GammaSpace.Rectification.UniverseZero.AssociativeMultiplication
public import StableAdams.AlgebraicTopology.GammaSpace.CoendMonad.UniverseZero.Algebra
public import StableAdams.AlgebraicTopology.GammaSpace.FreeAlgebraMonad.UniverseZero.PowerDiagram
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Identity-labelled actions on `𝒟`-algebras

For a `D`-algebra `Y` (a reduced `𝒟`-diagram) and a based map
`α : 𝐦 → 𝐧`, `labAct Y α : Y(𝐦) → Y(𝐧)` is the simplicial action of the identity-labelled
operator `idLab α`.

* `labAct_hom`: `D`-algebra maps commute with every `labAct`;
* `labAct_XB`: on the restriction `XB B` of a Γ-space `B` it is the action of the based map;
* `labAct_powerDiagram`: on a power diagram `R C` it is the list product of each fiber, in the
  reference (increasing) order; `labAct_fold_two` (identity label of `E(2)` on the fold
  `𝟐 → 𝟏`) is the strict multiplication `mul`.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.AssociativeRectification

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.BEOp StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.PiSegal StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.Coend
 StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.FreeE StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution.PowerDiag StableAdams.GammaSpaceHomotopyTheory.PtSSet FinPt
  StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.BarrattEccles

/-! ### The identity-labelled action -/

/-- The action of the identity-labelled operator `idLab α` on a `D`-algebra. -/
def labAct (Y : Dmonad.Algebra) {m n : FinPt} (α : m ⟶ n) :
    toSSet.obj (Y.A.obj.obj ⟨m⟩) ⟶ toSSet.obj (Y.A.obj.obj ⟨n⟩) where
  app k := TypeCat.ofHom fun x => algAct Y k.unop.len (idLab _ α) x
  naturality k l θ := by
    obtain ⟨⟨k⟩⟩ := k
    obtain ⟨⟨l⟩⟩ := l
    obtain ⟨θ⟩ := θ
    ext x
    exact algAct_natural Y θ (idLab k α) x

lemma labAct_app (Y : Dmonad.Algebra) {m n : FinPt} (α : m ⟶ n) (q : ℕ)
    (x : (Y.A.obj.obj ⟨m⟩).obj (op ⦋q⦌)) :
    (labAct Y α).app (op ⦋q⦌) x = algAct Y q (idLab q α) x := rfl

/-- **`D`-algebra maps commute with the identity-labelled actions.** -/
theorem labAct_hom {Y Y' : Dmonad.Algebra} (f : Y ⟶ Y') {m n : FinPt} (α : m ⟶ n) :
    labAct Y α ≫ toSSet.map (f.f.hom.app ⟨n⟩) = toSSet.map (f.f.hom.app ⟨m⟩) ≫ labAct Y' α := by
  ext ⟨⟨q⟩⟩ x
  exact (algToE.map f).comm q (idLab q α) x

/-! ### The Γ-space side -/

/-- **A Γ-space as a reduced `𝒟`-diagram** (restriction along `ξ : 𝒟 → ℱ`), as a `D`-algebra. -/
def XB (B : GammaSpace.{0}) : Dmonad.Algebra := eToAlg.obj ⟨ofGamma B, isReduced_ofGamma B⟩

lemma XB_obj (B : GammaSpace.{0}) (m : FinPt) : (XB B).A.obj.obj ⟨m⟩ = B.obj.obj m := rfl

/-- **On the restriction of a Γ-space, the identity-labelled action is the action of `α`.** -/
theorem labAct_XB (B : GammaSpace.{0}) {m n : FinPt} (α : m ⟶ n) :
    labAct (XB B) α = toSSet.map (B.obj.map α) := by
  ext ⟨⟨q⟩⟩ x
  rfl

/-! ### The power-diagram side -/

/-- **On a power diagram, the identity-labelled action is the list product of each fiber**, in
the reference (increasing) order. -/
theorem labAct_powerDiagram (C : Tmonad.Algebra) {m n : FinPt} (α : m ⟶ n) (q : ℕ)
    (z : Fin m.n → C.A.obj (op ⦋q⦌)) (j : Fin n.n) :
    (labAct (powerDiagram.obj C) α).app (op ⦋q⦌) z j =
      lp C (op ⦋q⦌) ((fibL α j).map (zE z)) := by
  change (C.a.app (op ⦋q⦌)).toFun (mk (fibRep (idLab q α) z j)) = _
  change (C.a.app (op ⦋q⦌)).toFun (mk ⟨r α j, identityList (r α j) (op ⦋q⦌),
    fun p => zE z (refE α j p)⟩) = _
  rw [lp_eq_ofFn]
  congr 1
  change List.ofFn (zE z ∘ (fibL α j).get) = _
  rw [← List.map_ofFn, List.ofFn_get]

lemma fibL_fold_two : fibL (FinPt.fold 2) 0 = [1, 2] := by decide

lemma fibL_proj_two_zero : fibL (FinPt.proj 2 0) 0 = [1] := by decide

lemma fibL_proj_two_one : fibL (FinPt.proj 2 1) 0 = [2] := by decide

/-- **The identity label of `E(2)` on the fold `𝟐 → 𝟏` acts on `R C` by the strict
multiplication.** -/
theorem labAct_fold_two (C : Tmonad.Algebra) (q : ℕ) (z : Fin 2 → C.A.obj (op ⦋q⦌)) :
    (labAct (powerDiagram.obj C) (FinPt.fold 2)).app (op ⦋q⦌) z 0 = mul (z 0) (z 1) := by
  rw [labAct_powerDiagram, fibL_fold_two]
  rfl

theorem labAct_proj_two (C : Tmonad.Algebra) (q : ℕ) (z : Fin 2 → C.A.obj (op ⦋q⦌)) (i : Fin 2) :
    (labAct (powerDiagram.obj C) (FinPt.proj 2 i)).app (op ⦋q⦌) z 0 = z i := by
  rw [labAct_powerDiagram]
  fin_cases i
  · change lp C (op ⦋q⦌) ((fibL (FinPt.proj 2 0) 0).map (zE z)) = z 0
    rw [fibL_proj_two_zero]; exact lp_singleton _
  · change lp C (op ⦋q⦌) ((fibL (FinPt.proj 2 1) 0).map (zE z)) = z 1
    rw [fibL_proj_two_one]; exact lp_singleton _

end StableAdams.GammaSpaceHomotopyTheory.AssociativeRectification
