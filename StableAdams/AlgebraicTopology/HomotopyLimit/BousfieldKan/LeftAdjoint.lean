module

public import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.RestrictionHomotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.PathObject
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Measurability.Init
public import StableAdams.AlgebraicTopology.HomotopyLimit.Weighted.OverNerveLifting
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree

@[expose] public section

/-!
# Homotopy cofinality of restriction along a left adjoint

Let `G : J' ⥤ J` be a functor between thin categories with a right adjoint `R`, given by the
unit `η : 𝟭 ⟶ G ⋙ R` and counit `ε : R ⋙ G ⟶ 𝟭`. Equivalently, every comma category `G/j` has
a terminal object `R j`, so its nerve is contractible. Then, for **every** diagram
`F : J ⥤ SSet.{w}`, restriction `holimRestrict G F : holim_J F ⟶ holim_{J'} (G ⋙ F)` is a
simplicial homotopy equivalence, hence a weak equivalence (`holimRestrict_isWeakEquivalence`). The
inverse is `restrictInv`, `holimRestrict R (G ⋙ F) ≫ holim(F ε)`, and the homotopies
(`restrict_inv_homotopy`, `inv_restrict_homotopy`) are the natural-transformation
homotopies of `HoLim.Homotopy` for `ε` and for `η`. No fibrancy of `F` is needed.

This is homotopy cofinality (BK XI.9.2) under the hypothesis that the comma categories have
terminal objects. It is strictly stronger than initiality of `G`: for an initial functor the
commas are only connected, and nothing here asserts that connectedness suffices.

`isWeakEquivalence_of_homotopyEquiv` converts a simplicial homotopy equivalence into a weak
equivalence of `StableAdams.GammaSpaceHomotopyTheory.SSetW`, given that anodyne extensions are weak equivalences
(`StableAdams.GammaSpaceHomotopyTheory.KanQuillen.anodyneExtensions_le_weakEquivalences`).
-/

noncomputable section

universe w v₁ u₁ t

open CategoryTheory Limits MonoidalCategory Opposite Simplicial SSet StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType

namespace HoLim

/-! ### Simplicial homotopies from maps out of `X ⊗ Δ[1]` -/

/-- A simplicial homotopy from a map `X ⊗ Δ[1] ⟶ Y` with prescribed ends. -/
def mkHomotopy {X Y : SSet.{t}} {f g : X ⟶ Y} (H : X ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ H = f)
    (h₁ : ι₁ ≫ H = g) : SSet.Homotopy f g where
  h := H
  h₀ := h₀
  h₁ := h₁
  rel := Lift.hom_ext_of_empty (fun _ x => by
    obtain ⟨⟨_, hx⟩, _⟩ := x
    exact hx) _ _

/-- Postcomposition of a homotopy. -/
def Homotopy.postcomp' {X Y Z : SSet.{t}} {f g : X ⟶ Y} (H : SSet.Homotopy f g) (k : Y ⟶ Z) :
    SSet.Homotopy (f ≫ k) (g ≫ k) :=
  mkHomotopy (H.h ≫ k) (by rw [← Category.assoc, H.h₀]) (by rw [← Category.assoc, H.h₁])

/-! ### The natural-transformation homotopy as a simplicial homotopy -/

section Nat

variable {J J' : Type u₁} [Category.{v₁} J] [Category.{v₁} J'] [Quiver.IsThin J]
  {G G₂ : J' ⥤ J} (θ : G ⟶ G₂) (F : J ⥤ SSet.{w})

lemma objEquiv_const_app (n : SimplexCategoryᵒᵖ) (k : Fin 2) {X : SSet.{t}} (x : X.obj n) :
    stdSimplex.objEquiv ((SSet.const (stdSimplex.obj₀Equiv.{t}.symm k) : X ⟶ Δ[1]).app n x) =
      SimplexCategory.const n.unop ⦋1⦌ k := by
  ext i
  rfl

lemma ι₀_homotopy : ι₀ ≫ homotopy θ F =
    holimRestrict G F ≫ (holim J').map (Functor.whiskerRight θ F) := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun η => ?_)
  change homotopyVal θ F η (stdSimplex.objEquiv
    ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : (holim J).obj F ⟶ Δ[1]).app n η)) = _
  rw [objEquiv_const_app]
  exact homotopyVal_zero θ F (n := n.unop) η

lemma ι₁_homotopy : ι₁ ≫ homotopy θ F = holimRestrict G₂ F := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun η => ?_)
  change homotopyVal θ F η (stdSimplex.objEquiv
    ((SSet.const (stdSimplex.obj₀Equiv.symm 1) : (holim J).obj F ⟶ Δ[1]).app n η)) = _
  rw [objEquiv_const_app]
  exact homotopyVal_one θ F (n := n.unop) η

/-- **The homotopy induced by a natural transformation of index functors**, as a simplicial
homotopy `res G ≫ holim(F θ) ≃ res G₂`. -/
def natHomotopy :
    SSet.Homotopy (holimRestrict G F ≫ (holim J').map (Functor.whiskerRight θ F))
      (holimRestrict G₂ F) :=
  mkHomotopy (homotopy θ F) (ι₀_homotopy θ F) (ι₁_homotopy θ F)

end Nat

/-! ### Restriction along a left adjoint -/

section Adjoint

variable {J J' : Type u₁} [Category.{v₁} J] [Category.{v₁} J'] [Quiver.IsThin J]
  [Quiver.IsThin J'] (G : J' ⥤ J) (R : J ⥤ J') (η : 𝟭 J' ⟶ G ⋙ R) (ε : R ⋙ G ⟶ 𝟭 J)
  (F : J ⥤ SSet.{w})

/-- The homotopy inverse of restriction along a left adjoint. -/
def restrictInv : (holim J').obj (G ⋙ F) ⟶ (holim J).obj F :=
  holimRestrict R (G ⋙ F) ≫ (holim J).map (Functor.whiskerRight ε F)

/-- **Restriction along a left adjoint, then the inverse, is homotopic to the identity.** -/
def restrict_inv_homotopy :
    SSet.Homotopy (holimRestrict G F ≫ restrictInv G R ε F) (𝟙 _) := by
  have e : holimRestrict G F ≫ restrictInv G R ε F =
      holimRestrict (R ⋙ G) F ≫ (holim J).map (Functor.whiskerRight ε F) := by
    rw [restrictInv, ← Category.assoc, ← holimRestrict_comp]
  rw [e, ← holimRestrict_id F]
  exact natHomotopy ε F

omit [Quiver.IsThin J'] in
lemma whisker_unit_counit :
    Functor.whiskerRight η (G ⋙ F) ≫ Functor.whiskerLeft G (Functor.whiskerRight ε F) = 𝟙 _ := by
  refine NatTrans.ext (funext fun a => ?_)
  change F.map (G.map (η.app a)) ≫ F.map (ε.app (G.obj a)) = 𝟙 _
  rw [← F.map_comp, Subsingleton.elim (G.map (η.app a) ≫ ε.app (G.obj a)) (𝟙 _), F.map_id]

/-- **The inverse, then restriction along a left adjoint, is homotopic to the identity.** -/
def inv_restrict_homotopy :
    SSet.Homotopy (𝟙 _) (restrictInv G R ε F ≫ holimRestrict G F) := by
  have H := Homotopy.postcomp' (natHomotopy η (G ⋙ F))
    ((holim J').map (Functor.whiskerLeft G (Functor.whiskerRight ε F)))
  have e₀ : (holimRestrict (𝟭 J') (G ⋙ F) ≫ (holim J').map (Functor.whiskerRight η (G ⋙ F))) ≫
      (holim J').map (Functor.whiskerLeft G (Functor.whiskerRight ε F)) = 𝟙 _ := by
    rw [holimRestrict_id, Category.id_comp, ← CategoryTheory.Functor.map_comp,
      whisker_unit_counit, CategoryTheory.Functor.map_id]
    rfl
  have e₁ : holimRestrict (G ⋙ R) (G ⋙ F) ≫
      (holim J').map (Functor.whiskerLeft G (Functor.whiskerRight ε F)) =
        restrictInv G R ε F ≫ holimRestrict G F := by
    rw [restrictInv, Category.assoc, ← holimRestrict_naturality, ← Category.assoc,
      ← holimRestrict_comp]
  rw [e₀, e₁] at H
  exact H

end Adjoint

/-! ### From homotopy equivalences to weak equivalences -/

section Weak

/-- The vertex inclusion `ι₀ : X ⟶ X ⊗ Δ[1]` factors as an isomorphism followed by the
whiskered horn inclusion `X ◁ Λ[1, 0]`. -/
lemma ι₀_eq {X : SSet.{t}} :
    (ι₀ : X ⟶ X ⊗ Δ[1]) = CartesianMonoidalCategory.lift (𝟙 X)
      ((PathObj.isTerminalV.{t} 0).from X) ≫ (X ◁ (PathObj.V.{t} 0).ι) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
    obtain ⟨⟨d⟩⟩ := n
    refine SSet.stdSimplex.ext _ _ fun i => ?_
    have h := (PathObj.mem_V_iff 0 (((PathObj.isTerminalV.{t} 0).from X).app _ x).1).1
      (((PathObj.isTerminalV.{t} 0).from X).app _ x).2 i
    exact h.symm

lemma ι₁_eq {X : SSet.{t}} :
    (ι₁ : X ⟶ X ⊗ Δ[1]) = CartesianMonoidalCategory.lift (𝟙 X)
      ((PathObj.isTerminalV.{t} 1).from X) ≫ (X ◁ (PathObj.V.{t} 1).ι) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
    obtain ⟨⟨d⟩⟩ := n
    refine SSet.stdSimplex.ext _ _ fun i => ?_
    have h := (PathObj.mem_V_iff 1 (((PathObj.isTerminalV.{t} 1).from X).app _ x).1).1
      (((PathObj.isTerminalV.{t} 1).from X).app _ x).2 i
    exact h.symm

lemma isIso_lift_terminal {X T : SSet.{t}} (hT : IsTerminal T) :
    IsIso (CartesianMonoidalCategory.lift (𝟙 X) (hT.from X)) :=
  ⟨⟨CartesianMonoidalCategory.fst _ _, by simp, by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact hT.hom_ext _ _⟩⟩

variable (hA : SSet.anodyneExtensions.{t} ≤ SSetW.weakEquivalences)
include hA

lemma isWeakEquivalence_ι (k : Fin 2) {X : SSet.{t}} :
    SSetW.IsWeakEquivalence (CartesianMonoidalCategory.lift (𝟙 X)
      ((PathObj.isTerminalV.{t} k).from X) ≫ (X ◁ (PathObj.V.{t} k).ι)) := by
  have := isIso_lift_terminal (X := X) (PathObj.isTerminalV.{t} k)
  refine (SSetW.isWeakEquivalence_of_isIso _).comp (hA _ ?_)
  exact anodyneExtensions.whiskerLeft (anodyneExtensions.horn_ι k) X

/-- Homotopic maps are simultaneously weak equivalences. -/
lemma isWeakEquivalence_of_homotopy {X Y : SSet.{t}} {f g : X ⟶ Y} (H : SSet.Homotopy f g)
    (hf : SSetW.IsWeakEquivalence f) : SSetW.IsWeakEquivalence g := by
  have h₀ := isWeakEquivalence_ι hA 0 (X := X)
  have h₁ := isWeakEquivalence_ι hA 1 (X := X)
  rw [← ι₀_eq] at h₀
  rw [← ι₁_eq] at h₁
  have hH : SSetW.IsWeakEquivalence H.h :=
    SSetW.IsWeakEquivalence.of_comp_right h₀ (by rw [H.h₀]; exact hf)
  rw [← H.h₁]
  exact h₁.comp hH

lemma isWeakEquivalence_of_homotopy' {X Y : SSet.{t}} {f g : X ⟶ Y} (H : SSet.Homotopy f g)
    (hg : SSetW.IsWeakEquivalence g) : SSetW.IsWeakEquivalence f := by
  have h₀ := isWeakEquivalence_ι hA 0 (X := X)
  have h₁ := isWeakEquivalence_ι hA 1 (X := X)
  rw [← ι₀_eq] at h₀
  rw [← ι₁_eq] at h₁
  have hH : SSetW.IsWeakEquivalence H.h :=
    SSetW.IsWeakEquivalence.of_comp_right h₁ (by rw [H.h₁]; exact hg)
  rw [← H.h₀]
  exact h₀.comp hH

/-- **A simplicial homotopy equivalence is a weak equivalence.** -/
lemma isWeakEquivalence_of_homotopyEquiv {X Y : SSet.{t}} (f : X ⟶ Y) (g : Y ⟶ X)
    (H₁ : SSet.Homotopy (f ≫ g) (𝟙 X)) (H₂ : SSet.Homotopy (𝟙 Y) (g ≫ f)) :
    SSetW.IsWeakEquivalence f := by
  have hgf := isWeakEquivalence_of_homotopy' hA H₁ (SSetW.isWeakEquivalence_id X)
  have hfg := isWeakEquivalence_of_homotopy hA H₂ (SSetW.isWeakEquivalence_id Y)
  unfold SSetW.IsWeakEquivalence at hgf hfg ⊢
  rw [CategoryTheory.Functor.map_comp, TopCat.hom_comp] at hgf hfg
  exact IsWeakHomotopyEquivalence.of_comp_of_comp hgf hfg

end Weak

/-- **Weak cofinality.** Restriction along a left adjoint between thin categories is a weak
equivalence, given that anodyne extensions are weak equivalences. -/
theorem holimRestrict_isWeakEquivalence {J J' : Type u₁} [Category.{v₁} J] [Category.{v₁} J']
    [Quiver.IsThin J] [Quiver.IsThin J'] (G : J' ⥤ J) (R : J ⥤ J') (η : 𝟭 J' ⟶ G ⋙ R)
    (ε : R ⋙ G ⟶ 𝟭 J) (F : J ⥤ SSet.{w})
    (hA : SSet.anodyneExtensions.{max u₁ v₁ w} ≤ SSetW.weakEquivalences) :
    SSetW.IsWeakEquivalence (holimRestrict G F) :=
  isWeakEquivalence_of_homotopyEquiv hA _ _ (restrict_inv_homotopy G R ε F)
    (inv_restrict_homotopy G R η ε F)

end HoLim

end StableAdams.EtaleHomotopyType
