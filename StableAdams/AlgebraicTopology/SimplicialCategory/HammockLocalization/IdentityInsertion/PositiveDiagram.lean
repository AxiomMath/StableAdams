module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.IdentityInsertion.PaddedDiagram
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.SignedWord.Reedy
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.SignedWord.ProperColimit
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Deleting negative positions; the diagrams `E` and `D'`

Let `A` delete negative positions
and let `B` add a negative position at each end. Thus `E(w) = λ(BAw)` and `D'(w) = λ(Bw)`. The
natural inclusion of positive positions induces `ξ : E → D'`.

* `Af : Π ⥤ Π`, `w ↦ +^{#positives of w}`, with the natural inclusion `incA w : Af w ⟶ w` of the
  positive positions;
* `Ed = Af ⋙ Bf ⋙ λ`, `Dp = Bf ⋙ λ` and `xi : Ed ⟶ Dp`;
* `isProper_Dp`, `isProper_Ed`: **both diagrams are proper** (`isProper_comp`: precomposition of a
  proper diagram with a word functor preserving injections and image intersections).
-/

open CategoryTheory Limits

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.NR

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.SignedWord

/-! ### The positive positions -/

/-- The positive positions of a word. -/
def posF (w : SWord) : Finset (Fin w.n) := Finset.univ.filter fun i => w.s i = true

/-- The number of positive positions. -/
abbrev npos (w : SWord) : ℕ := (posF w).card

/-- The all-positive word `+^k`. -/
def pp (k : ℕ) : SWord := ⟨k, fun _ => true⟩

/-- **`A w = +^{#positives}`.** -/
abbrev Aw (w : SWord) : SWord := pp (npos w)

/-- The `k`-th positive position. -/
def emb (w : SWord) : Fin (npos w) ↪o Fin w.n := (posF w).orderEmbOfFin rfl

lemma mem_posF {w : SWord} {p : Fin w.n} : p ∈ posF w ↔ w.s p = true := by simp [posF]

lemma emb_pos (w : SWord) (k : Fin (npos w)) : w.s (emb w k) = true :=
  mem_posF.1 ((posF w).orderEmbOfFin_mem rfl k)

/-- **The inclusion of the positive positions** `A w ⟶ w`. -/
def incA (w : SWordCat) : (Aw w : SWordCat) ⟶ w where
  f := emb w
  mono := (emb w).monotone
  sign k := emb_pos w k

lemma incA_injective (w : SWordCat) : Function.Injective (incA w).f := (emb w).injective

lemma range_incA (w : SWordCat) (p : Fin w.n) (h : w.s p = true) : p ∈ Set.range (incA w).f := by
  have := (posF w).range_orderEmbOfFin rfl
  change p ∈ Set.range ((posF w).orderEmbOfFin rfl)
  rw [this]; exact mem_posF.2 h

/-- The image of a positive position under a word map is positive. -/
lemma map_pos {a b : SWordCat} (α : a ⟶ b) (k : Fin (npos a)) : α.f (emb a k) ∈ posF b :=
  mem_posF.2 ((α.sign _).trans (emb_pos a k))

/-- **`A` on word maps.** -/
noncomputable def Am {a b : SWordCat} (α : a ⟶ b) : (Aw a : SWordCat) ⟶ Aw b where
  f k := ((posF b).orderIsoOfFin rfl).symm ⟨α.f (emb a k), map_pos α k⟩
  mono k k' h := by
    apply ((posF b).orderIsoOfFin rfl).symm.monotone
    exact Subtype.mk_le_mk.2 (α.mono ((emb a).monotone h))
  sign _ := rfl

lemma emb_Am {a b : SWordCat} (α : a ⟶ b) (k : Fin (npos a)) :
    emb b ((Am α).f k) = α.f (emb a k) := by
  change ((posF b).orderEmbOfFin rfl) (((posF b).orderIsoOfFin rfl).symm _) = _
  rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

/-- **The inclusion is natural.** -/
lemma Am_inc {a b : SWordCat} (α : a ⟶ b) : Am α ≫ incA b = incA a ≫ α := by
  apply SWord.Hom.ext; funext k; exact emb_Am α k

lemma incA_cancel {w : SWordCat} {u : SWordCat} {f g : u ⟶ (Aw w : SWordCat)}
    (h : f ≫ incA w = g ≫ incA w) : f = g := by
  apply SWord.Hom.ext; funext k
  exact incA_injective w (congrFun (congrArg SWord.Hom.f h) k)

/-- **The functor `A : Π ⥤ Π` deleting negative positions.** -/
noncomputable def Af : SWordCat ⥤ SWordCat where
  obj w := Aw w
  map α := Am α
  map_id w := incA_cancel (by rw [Am_inc]; rfl)
  map_comp α β := incA_cancel (by
    rw [Am_inc]
    change incA _ ≫ α ≫ β = (Am α ≫ Am β) ≫ incA _
    rw [Category.assoc, Am_inc, ← Category.assoc (Am α), Am_inc, Category.assoc])

/-! ### The diagrams -/

variable {C : Type u} [Category.{v} C] (W : MorphismProperty C) [W.IsMultiplicative] (x y : C)

/-- **`E(w) = λ(B A w)`.** -/
noncomputable abbrev Ed : SWordCat ⥤ SSet.{max u v} := Af ⋙ Bf ⋙ A W x y

/-- **`ξ : E ⟶ D'`**, induced by the inclusion of positive positions. -/
noncomputable def xi : Ed W x y ⟶ Dp W x y where
  app w := (A W x y).map (Bm (incA w))
  naturality w w' α := by
    change (A W x y).map (Bm (Am α)) ≫ (A W x y).map (Bm (incA w')) =
      (A W x y).map (Bm (incA w)) ≫ (A W x y).map (Bm α)
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    exact (Bf.map_comp _ _).symm.trans ((congrArg Bf.map (Am_inc α)).trans (Bf.map_comp _ _))

end StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.NR

namespace StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.NR

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.SignedWord

/-! ### Properness -/

section Proper

/-- The range of an injection agrees with that of the inclusion of its image. -/
lemma range_eq_img (P : SWordCat ⥤ SSet.{u}) {a b : SWordCat} (β : a ⟶ b)
    (hβ : Function.Injective β.f) (q : SimplexCategoryᵒᵖ) :
    Set.range ((P.map β).app q) = Set.range ((P.map (subwordIncl b (img β))).app q) := by
  apply le_antisymm
  · -- `β` factors through the inclusion of its image
    let δ : a ⟶ (subword b (img β) : SWordCat) :=
      { f := fun k => ((img β).orderIsoOfFin rfl).symm ⟨β.f k, mem_img β k⟩
        mono := fun k k' h => ((img β).orderIsoOfFin rfl).symm.monotone (Subtype.mk_le_mk.2 (β.mono h))
        sign := fun k => by
          rw [← β.sign k]
          change b.s ((img β).orderEmbOfFin rfl _) = _
          rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply] }
    have hδ : δ ≫ subwordIncl b (img β) = β := by
      apply SWord.Hom.ext; funext k
      change ((img β).orderEmbOfFin rfl) (((img β).orderIsoOfFin rfl).symm _) = _
      rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    rintro _ ⟨z, rfl⟩
    refine ⟨(P.map δ).app q z, ?_⟩
    have e := congrArg (fun f => (P.map f).app q z) hδ
    simp only [Functor.map_comp, NatTrans.comp_app] at e
    exact e
  · obtain ⟨β', hβ', -⟩ := exists_lift_subword β hβ (img β) le_rfl
    rintro _ ⟨z, rfl⟩
    refine ⟨(P.map β').app q z, ?_⟩
    have e := congrArg (fun f => (P.map f).app q z) hβ'
    simp only [Functor.map_comp, NatTrans.comp_app] at e
    exact e

/-- **Precomposition with a word functor preserving injections and image intersections preserves
properness.** -/
theorem isProper_comp {P : SWordCat ⥤ SSet.{u}} (hP : IsProper P) (G : SWordCat ⥤ SWordCat)
    (hinj : ∀ {a b : SWordCat} (α : a ⟶ b), Function.Injective α.f → Function.Injective (G.map α).f)
    (himg : ∀ {a₁ a₂ b : SWordCat} (α₁ : a₁ ⟶ b) (α₂ : a₂ ⟶ b), Function.Injective α₁.f →
      Function.Injective α₂.f →
        img (G.map α₁) ∩ img (G.map α₂) = img (G.map (subwordIncl b (img α₁ ∩ img α₂)))) :
    IsProper (G ⋙ P) := by
  refine ⟨fun α hα => hP.1 _ (hinj α hα), fun α₁ α₂ h₁ h₂ q => ?_⟩
  change Set.range ((P.map (G.map α₁)).app q) ∩ Set.range ((P.map (G.map α₂)).app q) =
    Set.range ((P.map (G.map _)).app q)
  rw [hP.2 _ _ (hinj α₁ h₁) (hinj α₂ h₂) q]
  change Set.range ((P.map (subwordIncl _ (img (G.map α₁) ∩ img (G.map α₂)))).app q) = _
  rw [himg α₁ α₂ h₁ h₂, ← range_eq_img P _ (hinj _ (subwordIncl_injective _ _)) q]

end Proper

end StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.NR
