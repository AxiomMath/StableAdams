module

public import StableAdams.AlgebraicTopology.BarConstruction.MixedVariance.Functoriality
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.StructuredArrow
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The natural zigzag `N Z(K) ~ 𝖻(Sᵒᵖ × T, K)`

The zigzag of weak maps, natural in
`(S, T, K)` (changes of `S, T` with compatible coefficient maps, the category `MData`):

`N Z(K) → N 𝒬(*, T, H) ← diag E(*, H) → 𝖻(T, N H) ← 𝖻(T, J H) ← 𝖻(T, J E) → 𝖻(T, N E)`
`← diag E(*, E) → N 𝒬(*, T, E) ← N ∫_{Sᵒᵖ × T} K → 𝖻(Sᵒᵖ × T, K)`

with nodes `n₁, …, n₁₁ : MData ⥤ SSet` and maps `z₁, …, z₁₀` natural transformations
(`mixed_zigzag_natural_weak`): every component is a weak equivalence, `z₃, z₅, z₇, z₁₀`
isomorphisms. The functors `ZQ : Z(K) ⥤ 𝒬(*, T, H)` and `EQ : ∫ K ⥤ 𝒬(*, T, E)` are the
Grothendieck identifications (`ZQ ⋙ toGrothendieck = ZG`, `EQ ⋙ toGrothendieck = EG`).
-/

open CategoryTheory Opposite Simplicial

universe w

namespace StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.MixedData

open StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv.Bar StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.MixedZ StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.MixedBar
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.TwoSided StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.TwoSided StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.TwoSided
  StableAdams.GammaSpaceHomotopyTheory.TwoSidedNerveBarComparison.TwoSidedBar StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.OpNerveU

/-! ### `Z(K)` and `∫ K` as two-sided Grothendieck constructions -/

section Q

variable {S T : Type w} [SmallCategory S] [SmallCategory T] (K : Sᵒᵖ × T ⥤ Type w)

/-- **`Z(K) ⥤ 𝒬(*, T, H)`**, `(s, t, x) ↦ (*, t, (s, x))`. -/
def ZQ : ZObj K ⥤ Obj (constF (W := T) pt.{w}) (Hfun K) where
  obj P := ⟨P.t, ⟨PUnit.unit⟩, (zgObj P).fiber⟩
  map f := ⟨(f : ZHom _ _).b, 𝟙 _, zgFiber f⟩
  map_id P := (toGrothendieck pt.{w} (Hfun K)).map_injective (by
    erw [(toGrothendieck pt.{w} (Hfun K)).map_id]
    exact (ZG (K := K)).map_id P)
  map_comp f g := (toGrothendieck pt.{w} (Hfun K)).map_injective (by
    erw [(toGrothendieck pt.{w} (Hfun K)).map_comp]
    exact (ZG (K := K)).map_comp f g)

lemma ZQ_toGrothendieck : ZQ K ⋙ toGrothendieck pt.{w} (Hfun K) = ZG (K := K) := rfl

instance : (ZQ K).IsEquivalence := by
  have : (ZQ K ⋙ toGrothendieck pt.{w} (Hfun K)).IsEquivalence := by
    rw [ZQ_toGrothendieck]; infer_instance
  exact Functor.isEquivalence_of_comp_right _ (toGrothendieck pt.{w} (Hfun K))

/-- **`∫_{Sᵒᵖ × T} K ⥤ 𝒬(*, T, E)`**, `((s, t), x) ↦ (*, t, (s, x))`. -/
def EQ : K.Elements ⥤ Obj (constF (W := T) pt.{w}) (Ecov K) where
  obj P := ⟨P.1.2, ⟨PUnit.unit⟩, ((EG K).obj P).fiber⟩
  map f := ⟨f.1.2, 𝟙 _, ((EG K).map f).fiber⟩
  map_id P := (toGrothendieck pt.{w} (Ecov K)).map_injective (by
    erw [(toGrothendieck pt.{w} (Ecov K)).map_id]
    exact (EG K).map_id P)
  map_comp f g := (toGrothendieck pt.{w} (Ecov K)).map_injective (by
    erw [(toGrothendieck pt.{w} (Ecov K)).map_comp]
    exact (EG K).map_comp f g)

lemma EQ_toGrothendieck : EQ K ⋙ toGrothendieck pt.{w} (Ecov K) = EG K := rfl

instance : (EQ K).IsEquivalence := by
  have : (EQ K ⋙ toGrothendieck pt.{w} (Ecov K)).IsEquivalence := by
    rw [EQ_toGrothendieck]; infer_instance
  exact Functor.isEquivalence_of_comp_right _ (toGrothendieck pt.{w} (Ecov K))

end Q

/-! ### Naturality of the identifications -/

lemma heq_eqToHom_comp_H {S T : Type w} [SmallCategory S] [SmallCategory T]
    {K : Sᵒᵖ × T ⥤ Type w} {t : T} {X Y Z : (Hfun K).obj t} (h : X = Y) (m : Y ⟶ Z) :
    ((eqToHom h ≫ m).unop).1 ≍ (m.unop).1 := by
  subst h; erw [eqToHom_refl, Category.id_comp]

lemma heq_eqToHom_comp_E {S T : Type w} [SmallCategory S] [SmallCategory T]
    {K : Sᵒᵖ × T ⥤ Type w} {t : T} {X Y Z : (Ecov K).obj t} (h : X = Y) (m : Y ⟶ Z) :
    (eqToHom h ≫ m).1 ≍ m.1 := by
  subst h; erw [eqToHom_refl, Category.id_comp]

variable {D D' : MData.{w}}

lemma ZQ_natural (f : D ⟶ D') :
    Zmap f ⋙ ZQ D'.K = ZQ D.K ⋙ qMap (G' := Hfun D'.K) (f : MData.Hom D D').v (ptNat f.v)
      (Functor.whiskerRight (EcovMap f) Cat.opFunctor) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun P Q g => ?_
  change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
  erw [Category.id_comp, Category.comp_id]
  apply (toGrothendieck pt.{w} (Hfun D'.K)).map_injective
  refine groth_ext _ _ rfl ?_
  dsimp only [fv, toGrothendieck, Functor.comp_map, qMap, ZQ, Zmap]
  refine eq_of_heq (HEq.symm ((heq_eqToHom_comp_H (K := D'.K) _ _).trans ?_))
  exact HEq.rfl

lemma EQ_natural (f : D ⟶ D') :
    elMap ((f : MData.Hom D D').u.op.prod f.v) f.φ ⋙ EQ D'.K =
      EQ D.K ⋙ qMap (f : MData.Hom D D').v (ptNat f.v) (EcovMap f) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun P Q g => ?_
  change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
  erw [Category.id_comp, Category.comp_id]
  apply (toGrothendieck pt.{w} (Ecov D'.K)).map_injective
  refine groth_ext' _ _ rfl ?_
  dsimp only [ev', toGrothendieck, Functor.comp_map, qMap, EQ, elMap]
  refine eq_of_heq (HEq.symm ((heq_eqToHom_comp_E (K := D'.K) _ _).trans ?_))
  exact HEq.rfl

/-! ### The nodes -/

/-- `N Z(K)`. -/
def n₁ : MData.{w} ⥤ SSet.{w} := Zfun ⋙ nerveFunctor
/-- `N 𝒬(*, T, H)`. -/
def n₂ : MData.{w} ⥤ SSet.{w} := HT ⋙ nerveQFunctor
/-- `diag E(*, H)`. -/
def n₃ : MData.{w} ⥤ SSet.{w} := HT ⋙ barFunctor
/-- `𝖻(T, N H)`. -/
def n₄ : MData.{w} ⥤ SSet.{w} := HC ⋙ barP nerveFunctor
/-- `𝖻(T, J H)`. -/
def n₅ : MData.{w} ⥤ SSet.{w} := HC ⋙ barP Jfun
/-- `𝖻(T, J E)`. -/
def n₆ : MData.{w} ⥤ SSet.{w} := EC ⋙ barP Jfun
/-- `𝖻(T, N E)`. -/
def n₇ : MData.{w} ⥤ SSet.{w} := EC ⋙ barP nerveFunctor
/-- `diag E(*, E)`. -/
def n₈ : MData.{w} ⥤ SSet.{w} := ET ⋙ barFunctor
/-- `N 𝒬(*, T, E)`. -/
def n₉ : MData.{w} ⥤ SSet.{w} := ET ⋙ nerveQFunctor
/-- `N ∫_{Sᵒᵖ × T} K`. -/
def n₁₀ : MData.{w} ⥤ SSet.{w} := ElFun ⋙ nerveFunctor
/-- `𝖻(Sᵒᵖ × T, K)`. -/
def n₁₁ : MData.{w} ⥤ SSet.{w} := PFun

/-! ### The maps -/

/-- `N Z(K) → N 𝒬(*, T, H)`. -/
def z₁ : n₁.{w} ⟶ n₂.{w} where
  app D := nerveMap (ZQ D.K)
  naturality D D' f := by
    exact congrArg nerveMap (ZQ_natural f)

/-- `diag E(*, H) → N 𝒬(*, T, H)` (the covariant two-sided theorem). -/
def z₂ : n₃.{w} ⟶ n₂.{w} := Functor.whiskerLeft HT chiNat

/-- `diag E(*, H) ≅ 𝖻(T, N H)`. -/
def z₃ : n₃.{w} ⟶ n₄.{w} where
  app D := Bisimplicial.diag.map (dropBar (Hfun D.K))
  naturality _ _ _ := by ext; rfl

/-- `𝖻(T, J H) → 𝖻(T, N H)`. -/
def z₄ : n₅.{w} ⟶ n₄.{w} := Functor.whiskerLeft HC (barNat evNat)

/-- `𝖻(T, J E) ≅ 𝖻(T, J H)`. -/
def z₅ : n₆.{w} ⟶ n₅.{w} := Functor.whiskerLeft EC (barNat revNat)

/-- `𝖻(T, J E) → 𝖻(T, N E)`. -/
def z₆ : n₆.{w} ⟶ n₇.{w} := Functor.whiskerLeft EC (barNat evNat)

/-- `diag E(*, E) ≅ 𝖻(T, N E)`. -/
def z₇ : n₈.{w} ⟶ n₇.{w} where
  app D := Bisimplicial.diag.map (dropBar (Ecov D.K))
  naturality _ _ _ := by ext; rfl

/-- `diag E(*, E) → N 𝒬(*, T, E)`. -/
def z₈ : n₈.{w} ⟶ n₉.{w} := Functor.whiskerLeft ET chiNat

/-- `N ∫_{Sᵒᵖ × T} K → N 𝒬(*, T, E)`. -/
def z₉ : n₁₀.{w} ⟶ n₉.{w} where
  app D := nerveMap (EQ D.K)
  naturality D D' f := by
    exact congrArg nerveMap (EQ_natural f)

/-- `N ∫_{Sᵒᵖ × T} K ≅ 𝖻(Sᵒᵖ × T, K)`. -/
def z₁₀ : n₁₀.{w} ⟶ n₁₁.{w} where
  app D := MonadicBarRectification.ElBar.elToBar D.K
  naturality _ _ _ := by ext; rfl

/-! ### Weakness -/

/-- **The natural zigzag between `N Z(K)` and `𝖻(Sᵒᵖ × T, K)` consists of weak maps**, natural in
`(S, T, K)` (the `zᵢ` are natural transformations of functors `MData ⥤ SSet`); `z₃, z₅, z₇, z₁₀`
are isomorphisms. -/
theorem mixed_zigzag_natural_weak (D : MData.{w}) :
    SSetW.IsWeakEquivalence (z₁.app D) ∧ SSetW.IsWeakEquivalence (z₂.app D) ∧
    SSetW.IsWeakEquivalence (z₃.app D) ∧ SSetW.IsWeakEquivalence (z₄.app D) ∧
    SSetW.IsWeakEquivalence (z₅.app D) ∧ SSetW.IsWeakEquivalence (z₆.app D) ∧
    SSetW.IsWeakEquivalence (z₇.app D) ∧ SSetW.IsWeakEquivalence (z₈.app D) ∧
    SSetW.IsWeakEquivalence (z₉.app D) ∧ SSetW.IsWeakEquivalence (z₁₀.app D) ∧
    IsIso (z₃.app D) ∧ IsIso (z₅.app D) ∧ IsIso (z₇.app D) ∧ IsIso (z₁₀.app D) := by
  have h₅ : IsIso (z₅.app D) := by
    change IsIso (Bisimplicial.diag.map
      (SignedWordHammockDiagram.BarCof.barMap (Functor.whiskerLeft (Ecov D.K) revNat)))
    infer_instance
  have h₃ : IsIso (z₃.app D) := by
    change IsIso (Bisimplicial.diag.map (dropBar (Hfun D.K))); infer_instance
  have h₇ : IsIso (z₇.app D) := by
    change IsIso (Bisimplicial.diag.map (dropBar (Ecov D.K))); infer_instance
  have h₁₀ : IsIso (z₁₀.app D) := by
    change IsIso (MonadicBarRectification.ElBar.elToBar D.K); infer_instance
  exact ⟨SignedWordHammockDiagram.ThmA.nerveMap_weak_of_equivalence (ZQ D.K).asEquivalence,
    chi_weak _ _, SSetW.isWeakEquivalence_of_isIso _,
    SignedWordHammockDiagram.BarCof.real_weak _ fun _ => SkeletalCoendPresentation.IndexBarU.ev_weak _,
    SSetW.isWeakEquivalence_of_isIso _,
    SignedWordHammockDiagram.BarCof.real_weak _ fun _ => SkeletalCoendPresentation.IndexBarU.ev_weak _,
    SSetW.isWeakEquivalence_of_isIso _, chi_weak _ _,
    SignedWordHammockDiagram.ThmA.nerveMap_weak_of_equivalence (EQ D.K).asEquivalence,
    SSetW.isWeakEquivalence_of_isIso _, h₃, h₅, h₇, h₁₀⟩

/-! ### Simplicial families of data -/

/-- **Simplicial families**: for `X : Δᵒᵖ ⥤ MData` (a simplicial family of `(S, T, K)` with
compatible changes), the levelwise zigzag is a zigzag of maps of bisimplicial sets
(`Functor.whiskerLeft X zᵢ`) and its diagonal consists of weak maps. -/
theorem mixed_family_diag_weak (X : SimplexCategoryᵒᵖ ⥤ MData.{w}) :
    SSetW.IsWeakEquivalence (Bisimplicial.diag.map (Functor.whiskerLeft X z₁)) ∧
    SSetW.IsWeakEquivalence (Bisimplicial.diag.map (Functor.whiskerLeft X z₂)) ∧
    SSetW.IsWeakEquivalence (Bisimplicial.diag.map (Functor.whiskerLeft X z₃)) ∧
    SSetW.IsWeakEquivalence (Bisimplicial.diag.map (Functor.whiskerLeft X z₄)) ∧
    SSetW.IsWeakEquivalence (Bisimplicial.diag.map (Functor.whiskerLeft X z₅)) ∧
    SSetW.IsWeakEquivalence (Bisimplicial.diag.map (Functor.whiskerLeft X z₆)) ∧
    SSetW.IsWeakEquivalence (Bisimplicial.diag.map (Functor.whiskerLeft X z₇)) ∧
    SSetW.IsWeakEquivalence (Bisimplicial.diag.map (Functor.whiskerLeft X z₈)) ∧
    SSetW.IsWeakEquivalence (Bisimplicial.diag.map (Functor.whiskerLeft X z₉)) ∧
    SSetW.IsWeakEquivalence (Bisimplicial.diag.map (Functor.whiskerLeft X z₁₀)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    refine Diagonal.diag_weakEquivalence_of_levelwise _ fun k => ?_
  exacts [(mixed_zigzag_natural_weak (X.obj k)).1, (mixed_zigzag_natural_weak (X.obj k)).2.1,
    (mixed_zigzag_natural_weak (X.obj k)).2.2.1, (mixed_zigzag_natural_weak (X.obj k)).2.2.2.1,
    (mixed_zigzag_natural_weak (X.obj k)).2.2.2.2.1,
    (mixed_zigzag_natural_weak (X.obj k)).2.2.2.2.2.1,
    (mixed_zigzag_natural_weak (X.obj k)).2.2.2.2.2.2.1,
    (mixed_zigzag_natural_weak (X.obj k)).2.2.2.2.2.2.2.1,
    (mixed_zigzag_natural_weak (X.obj k)).2.2.2.2.2.2.2.2.1,
    (mixed_zigzag_natural_weak (X.obj k)).2.2.2.2.2.2.2.2.2.1]

end StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.MixedData
