module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.FiberCriterion
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.Sites.LocalSite
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.HomotopyExtension
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.HomotopyExtensionAtOne
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The path fibration of a Kan complex

For a Kan complex `X` and a vertex `x`, the space of paths starting at `x`,
`P = {γ ∈ X^{Δ[1]} | γ(0) = x}` (`pathSpace X x`, the fibre of evaluation at `0` on the
internal hom `(ihom Δ[1]).obj X`), with the evaluation at `1`, `pathEnd X x : P ⟶ X`, is a Kan
fibration (`fibration_pathEnd`) with based at the constant path (`pathBase`), and `P ⟶ Δ[0]` is a
trivial fibration (`rlp_I_pathSpace`). Both lifting properties are reduced, through the
exponential adjunction, to homotopy extension along anodyne extensions.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Simplicial HomotopicalAlgebra Opposite

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace KanQuillen

open SSet SSet.modelCategoryQuillen

namespace Milnor

/-! ### Homotopy extension with both ends prescribed -/

section HEP₂

variable {L : SSet.{u}} {A : L.Subcomplex}

lemma mem_horn₁₁_of_boundary {n : SimplexCategoryᵒᵖ} {s : (Δ[1] : SSet.{u}).obj n}
    (hs : s ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj n)
    (h0 : s ∉ (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).obj n) :
    s ∈ (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).obj n := by
  induction n using Opposite.rec with | op n => ?_
  induction n using SimplexCategory.rec with | _ n => ?_
  rw [mem_horn₁₁]
  rw [mem_horn₁₀] at h0
  push Not at h0
  obtain ⟨k, hk⟩ := h0
  have hk1 : stdSimplex.asOrderHom s k = 1 := (by decide : ∀ x : Fin 2, x ≠ 0 → x = 1) _ hk
  intro k'
  by_contra hk'
  have hk'0 : stdSimplex.asOrderHom s k' = 0 := (by decide : ∀ x : Fin 2, x ≠ 1 → x = 0) _ hk'
  apply hs
  intro a
  rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) a with rfl | rfl
  · exact ⟨k', hk'0⟩
  · exact ⟨k, hk1⟩

lemma not_mem_horn₁₀_of_mem_horn₁₁ {n : SimplexCategoryᵒᵖ} {s : (Δ[1] : SSet.{u}).obj n}
    (hs : s ∈ (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).obj n) :
    s ∉ (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).obj n := by
  induction n using Opposite.rec with | op n => ?_
  induction n using SimplexCategory.rec with | _ n => ?_
  rw [mem_horn₁₀]
  rw [mem_horn₁₁] at hs
  intro h
  exact absurd ((hs 0).symm.trans (h 0)) (by decide)

open Classical in
/-- The map on `L × ∂Δ[1] ∪ A × Δ[1]` given by `f₀`, `f₁` and `hE`. -/
noncomputable def hepDesc₂ {X : SSet.{u}} (hE : (A : SSet.{u}) ⊗ Δ[1] ⟶ X) (f₀ f₁ : L ⟶ X)
    (h₀ : A.ι ≫ f₀ = ι₀ ≫ hE) (h₁ : A.ι ≫ f₁ = ι₁ ≫ hE) :
    ((A.unionProd ∂Δ[1] : (L ⊗ Δ[1]).Subcomplex) : SSet.{u}) ⟶ X where
  app n := TypeCat.ofHom fun z =>
    if h : z.1.1 ∈ A.obj n then hE.app n (⟨z.1.1, h⟩, z.1.2)
    else if z.1.2 ∈ (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).obj n then f₀.app n z.1.1
    else f₁.app n z.1.1
  naturality n m θ := by
    ext z
    change (if h : (L.map θ z.1.1) ∈ A.obj m then hE.app m (⟨L.map θ z.1.1, h⟩, _) else
      if (Δ[1] : SSet.{u}).map θ z.1.2 ∈ (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).obj m then
        f₀.app m (L.map θ z.1.1) else f₁.app m (L.map θ z.1.1)) =
      X.map θ (if h : z.1.1 ∈ A.obj n then hE.app n (⟨z.1.1, h⟩, z.1.2) else
        if z.1.2 ∈ (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).obj n then f₀.app n z.1.1
        else f₁.app n z.1.1)
    by_cases hz : z.1.1 ∈ A.obj n
    · have hz' : L.map θ z.1.1 ∈ A.obj m := A.map θ hz
      simp only [dite_eq_left hz', dite_eq_left hz]
      exact ConcreteCategory.congr_hom (hE.naturality θ)
        (show ((A : SSet.{u}) ⊗ Δ[1]).obj n from (⟨z.1.1, hz⟩, z.1.2))
    · simp only [dite_eq_right hz]
      have hb : z.1.2 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj n := by
        rcases (Subcomplex.mem_unionProd_iff _ _ _).1 z.2 with h | h
        · exact h
        · exact absurd h hz
      by_cases h0 : z.1.2 ∈ (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).obj n
      · have h0' : (ConcreteCategory.hom ((Δ[1] : SSet.{u}).map θ)) z.1.2 ∈
            (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).obj m := Λ[1, 0].map θ h0
        simp only [ite_eq_left h0, ite_eq_left h0']
        by_cases hz' : L.map θ z.1.1 ∈ A.obj m
        · simp only [dite_eq_left hz']
          have e := eq_ι₀_of_mem_horn (X := (A : SSet.{u}))
            (⟨L.map θ z.1.1, hz'⟩, (Δ[1] : SSet.{u}).map θ z.1.2) h0'
          change hE.app m (⟨L.map θ z.1.1, hz'⟩, (Δ[1] : SSet.{u}).map θ z.1.2) = _
          rw [e]
          have := ConcreteCategory.congr_hom (NatTrans.congr_app h₀ m) ⟨L.map θ z.1.1, hz'⟩
          refine this.symm.trans ?_
          exact ConcreteCategory.congr_hom (f₀.naturality θ) z.1.1
        · simp only [dite_eq_right hz']
          exact ConcreteCategory.congr_hom (f₀.naturality θ) z.1.1
      · have h1 := mem_horn₁₁_of_boundary hb h0
        have h1' : (ConcreteCategory.hom ((Δ[1] : SSet.{u}).map θ)) z.1.2 ∈
            (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).obj m := Λ[1, 1].map θ h1
        have h0' := not_mem_horn₁₀_of_mem_horn₁₁ h1'
        simp only [ite_eq_right h0, ite_eq_right h0']
        by_cases hz' : L.map θ z.1.1 ∈ A.obj m
        · simp only [dite_eq_left hz']
          have e := eq_ι₁_of_mem_horn (X := (A : SSet.{u}))
            (⟨L.map θ z.1.1, hz'⟩, (Δ[1] : SSet.{u}).map θ z.1.2) h1'
          change hE.app m (⟨L.map θ z.1.1, hz'⟩, (Δ[1] : SSet.{u}).map θ z.1.2) = _
          rw [e]
          have := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ m) ⟨L.map θ z.1.1, hz'⟩
          refine this.symm.trans ?_
          exact ConcreteCategory.congr_hom (f₁.naturality θ) z.1.1
        · simp only [dite_eq_right hz']
          exact ConcreteCategory.congr_hom (f₁.naturality θ) z.1.1

open Classical in
lemma hepDesc₂_app {X : SSet.{u}} (hE : (A : SSet.{u}) ⊗ Δ[1] ⟶ X) (f₀ f₁ : L ⟶ X)
    (h₀ : A.ι ≫ f₀ = ι₀ ≫ hE) (h₁ : A.ι ≫ f₁ = ι₁ ≫ hE) (n : SimplexCategoryᵒᵖ)
    (z : ((A.unionProd ∂Δ[1] : (L ⊗ Δ[1]).Subcomplex) : SSet.{u}).obj n) :
    (hepDesc₂ hE f₀ f₁ h₀ h₁).app n z =
      if h : z.1.1 ∈ A.obj n then hE.app n (⟨z.1.1, h⟩, z.1.2)
      else if z.1.2 ∈ (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).obj n then f₀.app n z.1.1
      else f₁.app n z.1.1 := rfl

open Classical in
/-- **Homotopy extension with both ends prescribed**, into a Kan complex, along an anodyne
subcomplex inclusion. -/
theorem homotopy_extension₂ {X : SSet.{u}} [KanComplex X] (hA : anodyneExtensions A.ι)
    (hE : (A : SSet.{u}) ⊗ Δ[1] ⟶ X) (f₀ f₁ : L ⟶ X)
    (h₀ : A.ι ≫ f₀ = ι₀ ≫ hE) (h₁ : A.ι ≫ f₁ = ι₁ ≫ hE) :
    ∃ ψ : L ⊗ Δ[1] ⟶ X, ι₀ ≫ ψ = f₀ ∧ ι₁ ≫ ψ = f₁ ∧ A.ι ▷ _ ≫ ψ = hE := by
  have hU : anodyneExtensions (A.unionProd ∂Δ[1]).ι := anodyneExtensions_unionProd_ι' _ _ hA
  have := hU _ (mem_fibrations (terminal.from X))
  have sq : CommSq (hepDesc₂ hE f₀ f₁ h₀ h₁) (A.unionProd ∂Δ[1]).ι (terminal.from X)
      (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  have mem₀ : ∀ {n} (l : L.obj n), ι₀.app n l ∈ (A.unionProd ∂Δ[1]).obj n := fun {n} l => by
    induction n using Opposite.rec with | op n => ?_
    exact (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl (horn_le_boundary' _ _ ((mem_horn₁₀ _).2 fun k => rfl)))
  have mem₁ : ∀ {n} (l : L.obj n), ι₁.app n l ∈ (A.unionProd ∂Δ[1]).obj n := fun {n} l => by
    induction n using Opposite.rec with | op n => ?_
    exact (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl (horn_le_boundary' _ _ ((mem_horn₁₁ _).2 fun k => rfl)))
  refine ⟨sq.lift, ?_, ?_, ?_⟩
  · ext n l
    have := ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left n) ⟨_, mem₀ l⟩
    refine this.trans ?_
    induction n using Opposite.rec with | op n => ?_
    have h0 : (ι₀.app (op n) l).2 ∈ (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).obj (op n) := by
      induction n using SimplexCategory.rec with | _ n => ?_
      exact (mem_horn₁₀ _).2 fun k => rfl
    refine (hepDesc₂_app hE f₀ f₁ h₀ h₁ _ _).trans ?_
    split_ifs with h
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ _) ⟨l, h⟩).symm
    all_goals rfl
  · ext n l
    have := ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left n) ⟨_, mem₁ l⟩
    refine this.trans ?_
    induction n using Opposite.rec with | op n => ?_
    have h1 : (ι₁.app (op n) l).2 ∈ (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op n) := by
      induction n using SimplexCategory.rec with | _ n => ?_
      exact (mem_horn₁₁ _).2 fun k => rfl
    have h0 := not_mem_horn₁₀_of_mem_horn₁₁ h1
    refine (hepDesc₂_app hE f₀ f₁ h₀ h₁ _ _).trans ?_
    split_ifs with h
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) ⟨l, h⟩).symm
    all_goals rfl
  · ext n ⟨a, s⟩
    have hm : (A.ι ▷ Δ[1]).app n (a, s) ∈ (A.unionProd ∂Δ[1]).obj n :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr a.2)
    have := ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left n) ⟨_, hm⟩
    refine this.trans ?_
    refine (hepDesc₂_app hE f₀ f₁ h₀ h₁ _ _).trans ?_
    split_ifs with h
    · rfl
    all_goals exact absurd a.2 h

end HEP₂

/-! ### Exponential transposition -/

section Transpose

variable {X Y Y' : SSet.{u}}

/-- A map into the path object, as a homotopy. -/
noncomputable def tr (g : Y ⟶ (ihom Δ[1]).obj X) : Y ⊗ Δ[1] ⟶ X :=
  (β_ Y Δ[1]).hom ≫ uncurry g

/-- A homotopy, as a map into the path object. -/
noncomputable def untr (F : Y ⊗ Δ[1] ⟶ X) : Y ⟶ (ihom Δ[1]).obj X :=
  curry ((β_ Δ[1] Y).hom ≫ F)

@[simp] lemma tr_untr (F : Y ⊗ Δ[1] ⟶ X) : tr (untr F) = F := by
  rw [tr, untr, uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]

@[simp] lemma untr_tr (g : Y ⟶ (ihom Δ[1]).obj X) : untr (tr g) = g := by
  rw [tr, untr, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp, curry_uncurry]

lemma tr_injective : Function.Injective (tr : (Y ⟶ (ihom Δ[1]).obj X) → _) :=
  fun a b h => by rw [← untr_tr a, h, untr_tr]

lemma tr_comp (h : Y' ⟶ Y) (g : Y ⟶ (ihom Δ[1]).obj X) : tr (h ≫ g) = h ▷ Δ[1] ≫ tr g := by
  rw [tr, tr, uncurry_natural_left, BraidedCategory.braiding_naturality_left_assoc]

variable (X) in
/-- Evaluation of paths at the vertex `i`. -/
noncomputable def ev₀ : (ihom Δ[1]).obj X ⟶ X := ι₀ ≫ tr (𝟙 _)

variable (X) in
/-- Evaluation of paths at the vertex `1`. -/
noncomputable def ev₁ : (ihom Δ[1]).obj X ⟶ X := ι₁ ≫ tr (𝟙 _)

lemma comp_ev₀ (g : Y ⟶ (ihom Δ[1]).obj X) : g ≫ ev₀ X = ι₀ ≫ tr g := by
  rw [ev₀, ← ι₀_comp_assoc, ← tr_comp, Category.comp_id]

lemma comp_ev₁ (g : Y ⟶ (ihom Δ[1]).obj X) : g ≫ ev₁ X = ι₁ ≫ tr g := by
  rw [ev₁, ← ι₁_comp_assoc, ← tr_comp, Category.comp_id]

variable (X) in
/-- Constant paths. -/
noncomputable def constPath : X ⟶ (ihom Δ[1]).obj X := untr (CartesianMonoidalCategory.fst X Δ[1])

@[simp] lemma constPath_ev₀ : constPath X ≫ ev₀ X = 𝟙 X := by
  rw [comp_ev₀, constPath, tr_untr, ι₀_fst]

@[simp] lemma constPath_ev₁ : constPath X ≫ ev₁ X = 𝟙 X := by
  rw [comp_ev₁, constPath, tr_untr, ι₁_fst]

end Transpose

/-! ### The path fibration -/

lemma rlp_I_of_boundary {E B : SSet.{u}} {p : E ⟶ B}
    (h : ∀ n, HasLiftingProperty (∂Δ[n]).ι p) : I.rlp p := by
  rintro _ _ _ ⟨n⟩
  exact h n

lemma fibration_of_horn {E B : SSet.{u}} {p : E ⟶ B}
    (h : ∀ (n : ℕ) (i : Fin (n + 2)), HasLiftingProperty Λ[n + 1, i].ι p) : Fibration p := by
  rw [modelCategoryQuillen.fibration_iff]
  intro _ _ _ hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  exact h n i

variable (X : SSet.{u}) (x : X _⦋0⦌)

/-- The paths starting at `x`. -/
noncomputable abbrev pathSpace : (ihom Δ[1]).obj X |>.Subcomplex := fibre (ev₀ X) x

/-- The end point of a path. -/
noncomputable def pathEnd : (pathSpace X x : SSet.{u}) ⟶ X := (pathSpace X x).ι ≫ ev₁ X

lemma const_app_zero {Z W : SSet.{u}} (w : W _⦋0⦌) (z : Z _⦋0⦌) :
    (SSet.const w : Z ⟶ W).app _ z = w := by
  rw [SSet.const_app, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]
  rfl

lemma ev₀_constPath_app : (ev₀ X).app _ ((constPath X).app _ x) = x := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (constPath_ev₀ (X := X)) (op ⦋0⦌)) x
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
  exact h

lemma ev₁_constPath_app : (ev₁ X).app _ ((constPath X).app _ x) = x := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (constPath_ev₁ (X := X)) (op ⦋0⦌)) x
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
  exact h

/-- The constant path at `x`. -/
noncomputable def pathBase : (pathSpace X x : SSet.{u}) _⦋0⦌ :=
  ⟨(constPath X).app _ x, (mem_fibre_iff x _).2 (by rw [ev₀_constPath_app, const_app_zero])⟩

lemma pathEnd_app_pathBase : (pathEnd X x).app _ (pathBase X x) = x :=
  ev₁_constPath_app X x

variable {X x}

lemma tr_pathSpace_ι {Y : SSet.{u}} (g : Y ⟶ (pathSpace X x : SSet.{u})) :
    ι₀ ≫ tr (g ≫ (pathSpace X x).ι) = SSet.const x := by
  rw [← comp_ev₀, Category.assoc, fibre_ι_comp, comp_const]

/-- The map into the path space defined by a homotopy starting at the constant map. -/
noncomputable def toPathSpace {Y : SSet.{u}} (ψ : Y ⊗ Δ[1] ⟶ X) (hψ : ι₀ ≫ ψ = SSet.const x) :
    Y ⟶ (pathSpace X x : SSet.{u}) :=
  liftFibre x (untr ψ) (by rw [comp_ev₀, tr_untr, hψ])

@[simp] lemma toPathSpace_ι {Y : SSet.{u}} (ψ : Y ⊗ Δ[1] ⟶ X) (hψ : ι₀ ≫ ψ = SSet.const x) :
    toPathSpace ψ hψ ≫ (pathSpace X x).ι = untr ψ := rfl

lemma toPathSpace_pathEnd {Y : SSet.{u}} (ψ : Y ⊗ Δ[1] ⟶ X) (hψ : ι₀ ≫ ψ = SSet.const x) :
    toPathSpace ψ hψ ≫ pathEnd X x = ι₁ ≫ ψ := by
  rw [pathEnd, ← Category.assoc, toPathSpace_ι, comp_ev₁, tr_untr]

lemma comp_toPathSpace {Y Y' : SSet.{u}} (h : Y' ⟶ Y) (ψ : Y ⊗ Δ[1] ⟶ X)
    (hψ : ι₀ ≫ ψ = SSet.const x) (g : Y' ⟶ (pathSpace X x : SSet.{u}))
    (hg : h ▷ Δ[1] ≫ ψ = tr (g ≫ (pathSpace X x).ι)) :
    h ≫ toPathSpace ψ hψ = g := by
  rw [← cancel_mono (pathSpace X x).ι, Category.assoc, toPathSpace_ι]
  apply tr_injective
  rw [tr_comp, tr_untr, hg]

variable [KanComplex X]

/-- **The path space is contractible**: `P ⟶ Δ[0]` is a trivial fibration. -/
theorem rlp_I_pathSpace (q : (pathSpace X x : SSet.{u}) ⟶ Δ[0]) : I.rlp q := by
  refine rlp_I_of_boundary fun n => ⟨fun {t b} sq => ?_⟩
  obtain ⟨ψ, hψ₀, hψA, -⟩ := homotopy_extension₀ (A := ∂Δ[n]) (terminal.from X)
    (tr (t ≫ (pathSpace X x).ι)) (SSet.const x) (by rw [tr_pathSpace_ι, comp_const])
    (terminal.from _) (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  exact ⟨⟨{ l := toPathSpace ψ hψ₀
            fac_left := comp_toPathSpace _ _ _ _ hψA
            fac_right := stdSimplex.isTerminalObj₀.hom_ext _ _ }⟩⟩

instance kanComplex_pathSpace : KanComplex (pathSpace X x : SSet.{u}) :=
  kanComplex_of_rlp_I (rlp_I_pathSpace (stdSimplex.isTerminalObj₀.from _))

/-- **The path fibration** `P ⟶ X` is a Kan fibration. -/
instance fibration_pathEnd : Fibration (pathEnd X x) := by
  refine fibration_of_horn fun n i => ⟨fun {t b} sq => ?_⟩
  obtain ⟨ψ, hψ₀, hψ₁, hψA⟩ := homotopy_extension₂ (A := Λ[n + 1, i])
    (anodyneExtensions.horn_ι i) (tr (t ≫ (pathSpace X x).ι)) (SSet.const x) b
    (by rw [tr_pathSpace_ι, comp_const])
    (by rw [← sq.w, ← comp_ev₁, Category.assoc]; rfl)
  exact ⟨⟨{ l := toPathSpace ψ hψ₀
            fac_left := comp_toPathSpace _ _ _ _ hψA
            fac_right := by rw [toPathSpace_pathEnd, hψ₁] }⟩⟩

lemma subsingleton_π_pathSpace (n : ℕ) (e : (pathSpace X x : SSet.{u}) _⦋0⦌) :
    Subsingleton (KanCx.π (pathSpace X x : SSet.{u}) n e) :=
  subsingleton_π_of_rlp_I (rlp_I_pathSpace (stdSimplex.isTerminalObj₀.from _)) n e

end Milnor

end KanQuillen

end StableAdams.GammaSpaceHomotopyTheory
