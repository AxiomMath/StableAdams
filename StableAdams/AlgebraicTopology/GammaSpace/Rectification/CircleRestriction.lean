module

public import StableAdams.AlgebraicTopology.GammaSpace.OperatorCategory.IdentityLabelled
public import StableAdams.AlgebraicTopology.GammaSpace.Rectification.AssociativeMultiplication
public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.LevelOneSegalBar
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.Diagonal
public import StableAdams.AlgebraicTopology.GammaSpace.CoendMonad.Algebra
public import StableAdams.AlgebraicTopology.GammaSpace.FreeAlgebraMonad.PowerDiagram
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Identity-labelled actions on `𝒟`-algebras and the restriction along the circle

For a `D`-algebra `Y` (a reduced `𝒟`-diagram) and a based map
`α : 𝐦 → 𝐧`, `labAct Y α : Y(𝐦) → Y(𝐧)` is the simplicial action of the identity-labelled
operator `idLab α`.

* `labAct_hom`: `D`-algebra maps commute with every `labAct`;
* `labAct_XB`: on the restriction `XB B` of a Γ-space `B` it is the action of the based map;
* `labAct_powerDiagram`: on a power diagram `R C` it is the list product of each fiber, in the
  reference (increasing) order; `labAct_fold_two` (identity label of `E(2)` on the fold
  `𝟐 → 𝟏`) is the strict multiplication `mul`;
* `circRes Y`: the bisimplicial set `[p] ↦ Y(C_p)` along `circLab : Δᵒᵖ → 𝒟`
  (functorial in `Y`, `circResFunctor`), levelwise weak on objectwise weak maps
  (`circRes_weak`).

Universe-general: the label universe is an arbitrary `u`.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory

noncomputable section

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification

open StableAdams.GammaSpaceHomotopyTheory.AssociativeRectification

open StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PiSegal StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Coend StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralFreeAlgebraMonad.FreeEU StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.FreeE StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PowerDiag StableAdams.GammaSpaceHomotopyTheory.PtSSet FinPt StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.BarrattEccles
open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.BEOp hiding EDiagram ofGamma isReduced_ofGamma
open StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.BEOp

/-! ### The identity-labelled action -/

/-- The action of the identity-labelled operator `idLab α` on a `D`-algebra. -/
def labAct (Y : Dmonad.{u}.Algebra) {m n : FinPt} (α : m ⟶ n) :
    toSSet.obj (Y.A.obj.obj ⟨m⟩) ⟶ toSSet.obj (Y.A.obj.obj ⟨n⟩) where
  app k := TypeCat.ofHom fun x => algAct Y k.unop.len (idLab _ α) x
  naturality k l θ := by
    obtain ⟨⟨k⟩⟩ := k
    obtain ⟨⟨l⟩⟩ := l
    obtain ⟨θ⟩ := θ
    ext x
    exact algAct_natural Y θ (idLab k α) x

lemma labAct_app (Y : Dmonad.{u}.Algebra) {m n : FinPt} (α : m ⟶ n) (q : ℕ)
    (x : (Y.A.obj.obj ⟨m⟩).obj (op ⦋q⦌)) :
    (labAct Y α).app (op ⦋q⦌) x = algAct Y q (idLab q α) x := rfl

/-- **`D`-algebra maps commute with the identity-labelled actions.** -/
theorem labAct_hom {Y Y' : Dmonad.{u}.Algebra} (f : Y ⟶ Y') {m n : FinPt} (α : m ⟶ n) :
    labAct Y α ≫ toSSet.map (f.f.hom.app ⟨n⟩) = toSSet.map (f.f.hom.app ⟨m⟩) ≫ labAct Y' α := by
  ext ⟨⟨q⟩⟩ x
  exact (algToE.map f).comm q (idLab q α) x

lemma labAct_id (Y : Dmonad.{u}.Algebra) (m : FinPt) : labAct Y (𝟙 m) = 𝟙 _ := by
  ext ⟨⟨q⟩⟩ x
  exact algAct_id Y q x

lemma labAct_comp (Y : Dmonad.{u}.Algebra) {k m n : FinPt} (α : k ⟶ m) (β : m ⟶ n)
    (hα : SuppMono α) : labAct Y (α ≫ β) = labAct Y α ≫ labAct Y β := by
  ext ⟨⟨q⟩⟩ x
  change algAct Y q (idLab q (α ≫ β)) x = algAct Y q (idLab q β) (algAct Y q (idLab q α) x)
  exact (congrArg (fun d => algAct Y q d x) (idLab_comp q α β hα)).symm.trans
    (algAct_comp Y q _ _ x)

/-! ### The Γ-space side -/

/-- **A Γ-space as a reduced `𝒟`-diagram** (restriction along `ξ : 𝒟 → ℱ`), as a `D`-algebra. -/
def XB (B : GammaSpace.{u}) : Dmonad.{u}.Algebra := eToAlg.obj ⟨ofGamma B, isReduced_ofGamma B⟩

lemma XB_obj (B : GammaSpace.{u}) (m : FinPt) : (XB B).A.obj.obj ⟨m⟩ = B.obj.obj m := rfl

/-- **On the restriction of a Γ-space, the identity-labelled action is the action of `α`.** -/
theorem labAct_XB (B : GammaSpace.{u}) {m n : FinPt} (α : m ⟶ n) :
    labAct (XB B) α = toSSet.map (B.obj.map α) := by
  ext ⟨⟨q⟩⟩ x
  rfl

/-- **The specialness of the restricted diagram is the specialness of the Γ-space.** -/
theorem isSpecialPi_XB_iff (B : GammaSpace.{u}) : IsSpecialPi (XB B).A ↔ B.IsSpecial := by
  constructor
  · intro h n
    have := h (P n)
    exact this
  · intro h n
    have := h n.obj.n
    exact this

/-- `XB` on maps of Γ-spaces. -/
def XBmap {B B' : GammaSpace.{u}} (f : B ⟶ B') : XB B ⟶ XB B' :=
  eToAlg.map (⟨fun n => f.hom.app n, fun q d x => by
    exact congrFun (congrArg Pointed.Hom.toFun (NatTrans.congr_app (f.hom.naturality d.α) _)) x⟩ :
      EHom (ofGamma B) (ofGamma B'))

lemma XBmap_app {B B' : GammaSpace.{u}} (f : B ⟶ B') (m : FinPt) :
    (XBmap f).f.hom.app ⟨m⟩ = f.hom.app m := rfl

/-! ### The power-diagram side -/

/-- **On a power diagram, the identity-labelled action is the list product of each fiber**, in
the reference (increasing) order. -/
theorem labAct_powerDiagram (C : Tmonad.{u}.Algebra) {m n : FinPt} (α : m ⟶ n) (q : ℕ)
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
theorem labAct_fold_two (C : Tmonad.{u}.Algebra) (q : ℕ) (z : Fin 2 → C.A.obj (op ⦋q⦌)) :
    (labAct (powerDiagram.obj C) (FinPt.fold 2)).app (op ⦋q⦌) z 0 = mul (z 0) (z 1) := by
  rw [labAct_powerDiagram, fibL_fold_two]
  rfl

theorem labAct_proj_two (C : Tmonad.{u}.Algebra) (q : ℕ) (z : Fin 2 → C.A.obj (op ⦋q⦌)) (i : Fin 2) :
    (labAct (powerDiagram.obj C) (FinPt.proj 2 i)).app (op ⦋q⦌) z 0 = z i := by
  rw [labAct_powerDiagram]
  fin_cases i
  · change lp C (op ⦋q⦌) ((fibL (FinPt.proj 2 0) 0).map (zE z)) = z 0
    rw [fibL_proj_two_zero]; exact lp_singleton _
  · change lp C (op ⦋q⦌) ((fibL (FinPt.proj 2 1) 0).map (zE z)) = z 1
    rw [fibL_proj_two_one]; exact lp_singleton _

/-! ### Restriction along the circle -/

/-- **The bisimplicial set `[p] ↦ Y(C_p)`** of a `D`-algebra, restricted along the
identity-labelled circle operators `circLab : Δᵒᵖ → 𝒟`. -/
def circRes (Y : Dmonad.{u}.Algebra) : StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.BisSet.{u} where
  obj p := toSSet.obj (Y.A.obj.obj ⟨circle.obj p⟩)
  map θ := labAct Y (circle.map θ)
  map_id p := by
    rw [circle.map_id]
    exact labAct_id Y _
  map_comp θ ψ := by
    rw [circle.map_comp]
    exact labAct_comp Y _ _ (suppMono_circle θ)

/-- `circRes` on `D`-algebra maps. -/
def circResMap {Y Y' : Dmonad.{u}.Algebra} (f : Y ⟶ Y') : circRes Y ⟶ circRes Y' where
  app p := toSSet.map (f.f.hom.app ⟨circle.obj p⟩)
  naturality _ _ θ := labAct_hom f (circle.map θ)

/-- **The circle restriction functor** `D-Alg ⥤ bisSet`. -/
def circResFunctor : Dmonad.{u}.Algebra ⥤ StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.BisSet.{u} where
  obj := circRes
  map := circResMap
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **Objectwise weak maps restrict to levelwise weak maps.** -/
theorem circRes_weak {Y Y' : Dmonad.{u}.Algebra} (f : Y ⟶ Y') (hf : DiagWeak f.f) (p) :
    SSetW.IsWeakEquivalence ((circResMap f).app p) :=
  hf ⟨circle.obj p⟩

/-- **The diagonal of an objectwise weak map is weak.** -/
theorem diag_circRes_weak {Y Y' : Dmonad.{u}.Algebra} (f : Y ⟶ Y') (hf : DiagWeak f.f) :
    SSetW.IsWeakEquivalence (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (circResMap f)) :=
  Diagonal.diag_weakEquivalence_of_levelwise _ (circRes_weak f hf)

/-- **The circle restriction of a Γ-space is `circle ⋙ B ⋙ U`.** -/
def circResXBIso (B : GammaSpace.{u}) : circRes (XB B) ≅ circle ⋙ B.obj ⋙ toSSet :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun θ => by
    ext ⟨⟨q⟩⟩ x
    rfl

/-- Its diagonal is Segal's bar construction `segalBar B = ∇(B)₁`. -/
def diagCircResXBIso (B : GammaSpace.{u}) :
    StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj (circRes (XB B)) ≅ toSSet.obj (SegalSpectrification.segalBar B) :=
  StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.mapIso (circResXBIso B) ≪≫
    NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

end StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification
