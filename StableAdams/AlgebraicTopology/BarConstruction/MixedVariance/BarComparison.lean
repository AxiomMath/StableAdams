module

public import StableAdams.AlgebraicTopology.BarConstruction.MixedVariance.Basic
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSidedGrothendieck.NerveBarComparison
public import StableAdams.AlgebraicTopology.BarConstruction.Simplicial.WeakInvariance
public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.Opposite
public import StableAdams.AlgebraicTopology.BarConstruction.Simplicial.ElementsNerve
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The bar comparison zigzag for `Z(K)`

For small `S`, `T` and
`K : Sᵒᵖ × T ⥤ Type`, the maps of a zigzag between `N Z(K)` and `𝖻(Sᵒᵖ × T, K)`:

`N Z(K) → N ∫_T H ← N 𝒬(*, T, H) ← diag E(*, H) ≅ 𝖻(T, N H) ← 𝖻(T, J H) ≅ 𝖻(T, J E)`
`→ 𝖻(T, N E) ≅ diag E(*, E) → N 𝒬(*, T, E) → N ∫_T E ← N ∫_{Sᵒᵖ × T} K ≅ 𝖻(Sᵒᵖ × T, K)`

(`zig₁, …, zig₁₂`): the equivalence `Z(K) ≃ ∫_T H` (`MixedZ.ZG`); the
covariant case `F = *` of the two-sided theorem (`TwoSidedNerveBarComparison.chi`, with `𝒬(*, T, G) ≃ ∫_T G`,
`OperadicCoendMonad.toGrothendieck`, and `E(*, G) ≅ 𝖡(T, N G)`, `dropBar`); the natural opposite-nerve
zigzag `N E_t ← J E_t ≅ J E_tᵒᵖ → N H_t` (`SkeletalCoendPresentation.OpNerveU`) under the bar over `T` (objectwise
bar invariance); the equivalence `∫_{Sᵒᵖ × T} K ≃ ∫_T E` (`MixedZ.EG`) and
`N(∫ K) ≅ 𝖻(Sᵒᵖ × T, K)` (`ElBar.elToBar`).

Instead of identifying the diagonal of the iterated bar
`𝖻(T, 𝖻(Sᵒᵖ, K(-, t)))` with the product-index bar, the `E`-side is closed by the two-sided theorem
for `E` and the product element category.
-/

open CategoryTheory Opposite Simplicial

universe w

namespace StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.MixedBar

open StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.MixedZ StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv.Bar StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.TwoSided
  StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.TwoSided StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.OpNerveU

/-! ### The point category -/

/-- The terminal category `*`. -/
def pt : Cat.{w, w} := Cat.of (Discrete PUnit.{w + 1})

instance : Unique pt.{w} := ⟨⟨⟨PUnit.unit⟩⟩, fun ⟨⟨⟩⟩ => rfl⟩

instance : Quiver.IsThin pt.{w} := fun _ _ =>
  ⟨fun f g => by rcases f with ⟨⟨⟨⟩⟩⟩; rcases g with ⟨⟨⟨⟩⟩⟩; rfl⟩

lemma pt_chain_eq {m : ℕ} (c c' : ComposableArrows pt.{w} m) : c = c' :=
  CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _) fun _ _ _ => Subsingleton.elim _ _

/-! ### The covariant two-sided bar is the one-sided bar -/

variable {T : Type w} [SmallCategory T] (G : T ⥤ Cat.{w, w})

/-- **`E(*, G) ⟶ 𝖡(T, N G)`**, forgetting the trivial `*`-chain. -/
def dropBar : bar (constF (W := T) pt.{w}) G ⟶ StrictSequentialSpectrumModel.RoofConv.Bar.bar (G ⋙ nerveFunctor) where
  app _ :=
    { app := fun _ => TypeCat.ofHom fun e => ⟨e.1, e.2.2⟩
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

instance isIso_dropBar : IsIso (dropBar G) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ (dropBar G) fun n => ?_
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ ((dropBar G).app n) fun m => ?_
  rw [isIso_iff_bijective]
  refine Function.bijective_iff_has_inverse.2
    ⟨fun x => ⟨x.1, (Functor.const _).obj (⟨PUnit.unit⟩ : Discrete PUnit.{w + 1}), x.2⟩,
      fun e => ?_, fun _ => rfl⟩
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (pt_chain_eq _ _) rfl))

/-! ### The bar of an isomorphism -/

lemma barMap_comp {I : Type w} [SmallCategory I] {F₁ F₂ F₃ : I ⥤ SSet.{w}} (α : F₁ ⟶ F₂)
    (β : F₂ ⟶ F₃) :
    SignedWordHammockDiagram.BarCof.barMap (α ≫ β) = SignedWordHammockDiagram.BarCof.barMap α ≫ SignedWordHammockDiagram.BarCof.barMap β := by
  ext n m x; rfl

lemma barMap_id {I : Type w} [SmallCategory I] (F₁ : I ⥤ SSet.{w}) :
    SignedWordHammockDiagram.BarCof.barMap (𝟙 F₁) = 𝟙 _ := by
  ext n m x; rfl

instance barMap_isIso {I : Type w} [SmallCategory I] {F₁ F₂ : I ⥤ SSet.{w}} (α : F₁ ⟶ F₂)
    [IsIso α] : IsIso (SignedWordHammockDiagram.BarCof.barMap α) :=
  ⟨⟨SignedWordHammockDiagram.BarCof.barMap (inv α), by rw [← barMap_comp, IsIso.hom_inv_id, barMap_id],
    by rw [← barMap_comp, IsIso.inv_hom_id, barMap_id]⟩⟩

/-! ### The zigzag -/

section Zigzag

variable {S : Type w} [SmallCategory S] (K : Sᵒᵖ × T ⥤ Type w)

/-- `N Z(K) → N ∫_T H`. -/
abbrev zig₁ := nerveMap (ZG (K := K))
/-- `N 𝒬(*, T, H) → N ∫_T H`. -/
abbrev zig₂ := nerveMap (toGrothendieck pt.{w} (Hfun K))
/-- `diag E(*, H) → N 𝒬(*, T, H)` (covariant two-sided theorem). -/
abbrev zig₃ := TwoSidedNerveBarComparison.TwoSidedBar.chi (constF (W := T) pt.{w}) (Hfun K)
/-- `diag E(*, H) ≅ 𝖻(T, N H)`. -/
abbrev zig₄ := Bisimplicial.diag.map (dropBar (Hfun K))
/-- `𝖻(T, J H) → 𝖻(T, N H)`. -/
abbrev zig₅ := Bisimplicial.diag.map (SignedWordHammockDiagram.BarCof.barMap (Functor.whiskerLeft (Hfun K) evNat))
/-- `𝖻(T, J E) ≅ 𝖻(T, J H)`. -/
abbrev zig₆ := Bisimplicial.diag.map (SignedWordHammockDiagram.BarCof.barMap (Functor.whiskerLeft (Ecov K) revNat))
/-- `𝖻(T, J E) → 𝖻(T, N E)`. -/
abbrev zig₇ := Bisimplicial.diag.map (SignedWordHammockDiagram.BarCof.barMap (Functor.whiskerLeft (Ecov K) evNat))
/-- `diag E(*, E) ≅ 𝖻(T, N E)`. -/
abbrev zig₈ := Bisimplicial.diag.map (dropBar (Ecov K))
/-- `diag E(*, E) → N 𝒬(*, T, E)`. -/
abbrev zig₉ := TwoSidedNerveBarComparison.TwoSidedBar.chi (constF (W := T) pt.{w}) (Ecov K)
/-- `N 𝒬(*, T, E) → N ∫_T E`. -/
abbrev zig₁₀ := nerveMap (toGrothendieck pt.{w} (Ecov K))
/-- `N ∫_{Sᵒᵖ × T} K → N ∫_T E`. -/
abbrev zig₁₁ := nerveMap (EG K)
/-- `N ∫_{Sᵒᵖ × T} K ≅ 𝖻(Sᵒᵖ × T, K)`. -/
abbrev zig₁₂ := ElBar.elToBar K

end Zigzag

end StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.MixedBar
