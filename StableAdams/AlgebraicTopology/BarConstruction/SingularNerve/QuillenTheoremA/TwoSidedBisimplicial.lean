module

public import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.SimplexFamilies
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SingularCubicalEquiv
public import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.RationalHomology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The two-sided singular bisimplicial set of an internal functor

For a continuous internal functor `Φ : A → B`, a point of **`WPt Φ p j`** is a triple `(σ, τ, u)`: a string
`σ = (b₀ → ⋯ → b_p)` in `B`, a string `τ = (a₀ → ⋯ → a_j)` in `A`, and an arrow `u : b_p → Φ a₀`, with the
subspace topology of `Level_p B × Level_j A × Mor B`.

* `wOut θ` (outer operators, on `σ`): restrict `σ` and precompose `u` with the tail arrow `b_{θ(p')} → b_p`;
* `wIn θ` (inner operators, on `τ`): restrict `τ` and postcompose `u` with `Φ(a₀ → a_{θ(0)})`;
* **`twoSided Φ : BisimpSet`**: `(p, j) ↦ C(Δ^j, WPt Φ p j)`; the inner operators also pull back along `Δ^θ`.
  Its diagonal is the singular two-sided bar of Theorem A.
-/

noncomputable section

open CategoryTheory Simplicial Opposite StableAdams.SectionedFibrationClassification

namespace StableAdams.ConnectiveComplexKTheory.HomologicalFibre

variable {A B : ContArrowCat.{0}} (Φ : ContArrowFunctor A B)

/-! ### Arrows of strings -/

section Arr

variable {C : ContArrowCat.{0}}

theorem arr_comp {n : ℕ} (F : C.Level n) {i j k : Fin (n + 1)} (h₁ : i ≤ j) (h₂ : j ≤ k) (h) :
    C.comp (ContArrowCat.arr F i j h₁) (ContArrowCat.arr F j k h₂) h = ContArrowCat.arr F i k (h₁.trans h₂) := by
  unfold ContArrowCat.arr
  rw [show homOfLE (h₁.trans h₂) = homOfLE h₁ ≫ homOfLE h₂ from Subsingleton.elim _ _, F.map_comp]
  rfl

theorem arr_self {n : ℕ} (F : C.Level n) (i : Fin (n + 1)) (h : i ≤ i) :
    ContArrowCat.arr F i i h = C.ident (F.obj i) := by
  unfold ContArrowCat.arr
  rw [show homOfLE h = 𝟙 i from Subsingleton.elim _ _, F.map_id]
  rfl

theorem arr_levelMap {m n : ℕ} (θ : SimplexCategory.mk m ⟶ SimplexCategory.mk n) (F : C.Level n)
    {i j : Fin (m + 1)} (h : i ≤ j) :
    ContArrowCat.arr (C.levelMap θ F) i j h = ContArrowCat.arr F (θ.toOrderHom i) (θ.toOrderHom j)
      (θ.toOrderHom.monotone h) := by
  unfold ContArrowCat.arr
  exact congrArg (fun φ => ((F.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).val)
    (Subsingleton.elim (α := (θ.toOrderHom i : Fin (n + 1)) ⟶ θ.toOrderHom j) _ _)

theorem src_arr {n : ℕ} (F : C.Level n) {i j : Fin (n + 1)} (h : i ≤ j) :
    C.src (ContArrowCat.arr F i j h) = F.obj i := (F.map (homOfLE h)).src_eq

theorem tgt_arr {n : ℕ} (F : C.Level n) {i j : Fin (n + 1)} (h : i ≤ j) :
    C.tgt (ContArrowCat.arr F i j h) = F.obj j := (F.map (homOfLE h)).tgt_eq

end Arr

/-! ### Points of the two-sided construction -/

/-- **A point of the two-sided construction**: `σ` in `B`, `τ` in `A`, `u : σ_p → Φ τ₀`. -/
@[ext]
structure WPt (p j : ℕ) where
  σ : B.Level p
  τ : A.Level j
  u : B.Mor
  hs : B.src u = (σ.obj (Fin.last p) : B.Ob)
  ht : B.tgt u = Φ.obMap (τ.obj 0 : A.Ob)

variable {Φ}

/-- The coordinates of a point. -/
def WPt.coord {p j : ℕ} (w : WPt Φ p j) : B.Level p × A.Level j × B.Mor := (w.σ, w.τ, w.u)

instance (p j : ℕ) : TopologicalSpace (WPt Φ p j) := TopologicalSpace.induced WPt.coord inferInstance

theorem continuous_coord (p j : ℕ) : Continuous (WPt.coord (Φ := Φ) (p := p) (j := j)) :=
  continuous_induced_dom

theorem continuous_wσ (p j : ℕ) : Continuous fun w : WPt Φ p j => w.σ := continuous_fst.comp (continuous_coord p j)

theorem continuous_wτ (p j : ℕ) : Continuous fun w : WPt Φ p j => w.τ :=
  continuous_fst.comp (continuous_snd.comp (continuous_coord p j))

theorem continuous_wu (p j : ℕ) : Continuous fun w : WPt Φ p j => w.u :=
  continuous_snd.comp (continuous_snd.comp (continuous_coord p j))

theorem continuous_wpt {T : Type} [TopologicalSpace T] {p j : ℕ} {f : T → WPt Φ p j}
    (h1 : Continuous fun t => (f t).σ) (h2 : Continuous fun t => (f t).τ) (h3 : Continuous fun t => (f t).u) :
    Continuous f :=
  continuous_induced_rng.2 (h1.prodMk (h2.prodMk h3))

/-! ### The operators -/

/-- **Outer operators**: restrict `σ`, precompose `u` with the tail arrow. -/
def wOut {p p' j : ℕ} (θ : SimplexCategory.mk p' ⟶ SimplexCategory.mk p) (w : WPt Φ p j) : WPt Φ p' j where
  σ := B.levelMap θ w.σ
  τ := w.τ
  u := B.comp (ContArrowCat.arr w.σ (θ.toOrderHom (Fin.last p')) (Fin.last p) (Fin.le_last _)) w.u
    ((tgt_arr _ _).trans w.hs.symm)
  hs := (B.src_comp _ _ _).trans (src_arr _ _)
  ht := (B.tgt_comp _ _ _).trans w.ht

/-- **Inner operators**: restrict `τ`, postcompose `u` with `Φ(a₀ → a_{θ 0})`. -/
def wIn {p j j' : ℕ} (θ : SimplexCategory.mk j' ⟶ SimplexCategory.mk j) (w : WPt Φ p j) : WPt Φ p j' where
  σ := w.σ
  τ := A.levelMap θ w.τ
  u := B.comp w.u (Φ.morMap (ContArrowCat.arr w.τ 0 (θ.toOrderHom 0) (Fin.zero_le _)))
    (w.ht.trans ((Φ.src_morMap _).trans (congrArg Φ.obMap (src_arr _ _))).symm)
  hs := (B.src_comp _ _ _).trans w.hs
  ht := (B.tgt_comp _ _ _).trans ((Φ.tgt_morMap _).trans (congrArg Φ.obMap (tgt_arr _ _)))

theorem continuous_wOut {p p' j : ℕ} (θ : SimplexCategory.mk p' ⟶ SimplexCategory.mk p) {T : Type}
    [TopologicalSpace T] [UCompactlyGeneratedSpace.{0} T] {f : T → WPt Φ p j} (hf : Continuous f) :
    Continuous fun t => wOut θ (f t) :=
  continuous_wpt ((B.continuous_levelMap θ).comp ((continuous_wσ p j).comp hf)) ((continuous_wτ p j).comp hf)
    (ContArrowCat.continuous_comp_fam
      ((ContArrowCat.continuous_arr _ _ _ _ (Nat.add_sub_cancel' (Fin.le_last _)).symm).comp
        ((continuous_wσ p j).comp hf))
      ((continuous_wu p j).comp hf) _)

theorem continuous_wIn {p j j' : ℕ} (θ : SimplexCategory.mk j' ⟶ SimplexCategory.mk j) {T : Type}
    [TopologicalSpace T] [UCompactlyGeneratedSpace.{0} T] {f : T → WPt Φ p j} (hf : Continuous f) :
    Continuous fun t => wIn θ (f t) :=
  continuous_wpt ((continuous_wσ p j).comp hf) ((A.continuous_levelMap θ).comp ((continuous_wτ p j).comp hf))
    (ContArrowCat.continuous_comp_fam ((continuous_wu p j).comp hf)
      (Φ.continuous_morMap.comp ((ContArrowCat.continuous_arr _ _ _ _
        (Nat.add_sub_cancel' (Fin.zero_le _)).symm).comp ((continuous_wτ p j).comp hf))) _)

/-! ### The simplicial identities -/

section Laws

variable {C : ContArrowCat.{0}}

theorem comp_assoc' (f g k : C.Mor) (h₁ : C.tgt f = C.src g) (h₂) (h₃ : C.tgt g = C.src k) (h₄) :
    C.comp (C.comp f g h₁) k h₂ = C.comp f (C.comp g k h₃) h₄ :=
  C.assoc f g k h₁ h₃

theorem comp_congr' {f f' g g' : C.Mor} (hf : f = f') (hg : g = g') (h h') : C.comp f g h = C.comp f' g' h' := by
  subst hf; subst hg; rfl

theorem arr_eq_ident {n : ℕ} (F : C.Level n) {i j : Fin (n + 1)} (h : i ≤ j) (e : i = j) :
    ContArrowCat.arr F i j h = C.ident (F.obj j) := by
  subst e; exact arr_self F i h

end Laws

theorem wOut_id {p j : ℕ} (w : WPt Φ p j) : wOut (𝟙 (SimplexCategory.mk p)) w = w :=
  WPt.ext rfl rfl ((comp_congr' (arr_eq_ident w.σ _ rfl) rfl _ ((B.tgt_ident _).trans w.hs.symm)).trans
    (ident_comp' _ _ w.hs _))

theorem wOut_comp {p p' p'' j : ℕ} (θ : SimplexCategory.mk p' ⟶ SimplexCategory.mk p)
    (θ' : SimplexCategory.mk p'' ⟶ SimplexCategory.mk p') (w : WPt Φ p j) :
    wOut (θ' ≫ θ) w = wOut θ' (wOut θ w) := by
  refine WPt.ext rfl rfl ?_
  have e1 : ContArrowCat.arr w.σ ((θ' ≫ θ).toOrderHom (Fin.last p'')) (Fin.last p) (Fin.le_last _) =
      B.comp (ContArrowCat.arr (B.levelMap θ w.σ) (θ'.toOrderHom (Fin.last p'')) (Fin.last p') (Fin.le_last _))
        (ContArrowCat.arr w.σ (θ.toOrderHom (Fin.last p')) (Fin.last p) (Fin.le_last _))
        ((tgt_arr (B.levelMap θ w.σ) (Fin.le_last (θ'.toOrderHom (Fin.last p'')))).trans
          (src_arr w.σ (Fin.le_last (θ.toOrderHom (Fin.last p')))).symm) :=
    ((comp_congr' (arr_levelMap θ w.σ (Fin.le_last (θ'.toOrderHom (Fin.last p'')))) rfl _
      ((tgt_arr w.σ (θ.toOrderHom.monotone (Fin.le_last (θ'.toOrderHom (Fin.last p''))))).trans
        (src_arr w.σ (Fin.le_last (θ.toOrderHom (Fin.last p')))).symm)).trans
      (arr_comp w.σ _ _ _)).symm
  exact (comp_congr' e1 rfl _ ((B.tgt_comp _ _ _).trans ((tgt_arr _ _).trans w.hs.symm))).trans
    (comp_assoc' _ _ _ _ _ _ _)

theorem wIn_id {p j : ℕ} (w : WPt Φ p j) : wIn (𝟙 (SimplexCategory.mk j)) w = w :=
  WPt.ext rfl rfl ((comp_congr' rfl ((congrArg Φ.morMap (arr_eq_ident w.τ _ rfl)).trans (Φ.morMap_ident _)) _
    (w.ht.trans (B.src_ident _).symm)).trans (comp_ident' _ _ w.ht _))

theorem wIn_comp {p j j' j'' : ℕ} (θ : SimplexCategory.mk j' ⟶ SimplexCategory.mk j)
    (θ' : SimplexCategory.mk j'' ⟶ SimplexCategory.mk j') (w : WPt Φ p j) :
    wIn (θ' ≫ θ) w = wIn θ' (wIn θ w) := by
  refine WPt.ext rfl rfl ?_
  have hc : B.tgt (Φ.morMap (ContArrowCat.arr w.τ 0 (θ.toOrderHom 0) (Fin.zero_le _))) =
      B.src (Φ.morMap (ContArrowCat.arr (A.levelMap θ w.τ) 0 (θ'.toOrderHom 0) (Fin.zero_le _))) := by
    rw [Φ.tgt_morMap, Φ.src_morMap, tgt_arr, src_arr]; rfl
  have e1 : Φ.morMap (ContArrowCat.arr w.τ 0 ((θ' ≫ θ).toOrderHom 0) (Fin.zero_le _)) =
      B.comp (Φ.morMap (ContArrowCat.arr w.τ 0 (θ.toOrderHom 0) (Fin.zero_le _)))
        (Φ.morMap (ContArrowCat.arr (A.levelMap θ w.τ) 0 (θ'.toOrderHom 0) (Fin.zero_le _))) hc := by
    have hA : A.tgt (ContArrowCat.arr w.τ 0 (θ.toOrderHom 0) (Fin.zero_le _)) =
        A.src (ContArrowCat.arr (A.levelMap θ w.τ) 0 (θ'.toOrderHom 0) (Fin.zero_le _)) :=
      (tgt_arr w.τ (Fin.zero_le (θ.toOrderHom 0))).trans (src_arr (A.levelMap θ w.τ) (Fin.zero_le _)).symm
    rw [← Φ.morMap_comp _ _ hA]
    congr 1
    exact ((comp_congr' rfl (arr_levelMap θ w.τ (Fin.zero_le (θ'.toOrderHom 0))) _
      ((tgt_arr w.τ (Fin.zero_le (θ.toOrderHom 0))).trans
        (src_arr w.τ (θ.toOrderHom.monotone (Fin.zero_le (θ'.toOrderHom 0)))).symm)).trans
      (arr_comp w.τ _ _ _)).symm
  exact (comp_congr' rfl e1 _ ((w.ht.trans ((Φ.src_morMap _).trans (congrArg Φ.obMap (src_arr _ _))).symm).trans
    (B.src_comp _ _ _).symm)).trans (comp_assoc' _ _ _ _ _ _ _).symm

theorem wIn_wOut {p p' j j' : ℕ} (θ : SimplexCategory.mk j' ⟶ SimplexCategory.mk j)
    (φ : SimplexCategory.mk p' ⟶ SimplexCategory.mk p) (w : WPt Φ p j) :
    wIn θ (wOut φ w) = wOut φ (wIn θ w) :=
  WPt.ext rfl rfl (comp_assoc' _ _ _ _ _ _ _)

/-! ### The bisimplicial set -/

variable (Φ) in
/-- The simplicial set of inner simplices at outer level `p`. -/
def twoSidedCol (p : ℕ) : SSet.{0} where
  obj Δ := C(Tk Δ, WPt Φ p Δ.unop.len)
  map θ := TypeCat.ofHom fun f =>
    ⟨fun t => wIn θ.unop (f (dlm θ t)), continuous_wIn θ.unop (f.continuous.comp (dlm θ).continuous)⟩
  map_id Δ := by
    refine ConcreteCategory.hom_ext _ _ fun (f : C(Tk Δ, WPt Φ p Δ.unop.len)) => ContinuousMap.ext fun t => ?_
    change wIn (𝟙 _) (f (dlm (𝟙 Δ) t)) = f t
    rw [dlm_id, wIn_id]; rfl
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun (f : C(Tk _, WPt Φ p _)) => ContinuousMap.ext fun t => ?_
    change wIn (θ'.unop ≫ θ.unop) (f (dlm (θ ≫ θ') t)) = wIn θ'.unop (wIn θ.unop (f (dlm θ (dlm θ' t))))
    rw [dlm_comp, wIn_comp]; rfl

theorem twoSidedCol_map_apply (p : ℕ) {Δ Δ' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ') (f : C(Tk Δ, WPt Φ p Δ.unop.len))
    (t : Tk Δ') : (show C(Tk Δ', WPt Φ p Δ'.unop.len) from (twoSidedCol Φ p).map θ f) t = wIn θ.unop (f (dlm θ t)) :=
  rfl

theorem col_ext (p : ℕ) {Δ : SimplexCategoryᵒᵖ} {f g : (twoSidedCol Φ p).obj Δ}
    (h : ∀ t, (show C(Tk Δ, WPt Φ p Δ.unop.len) from f) t = (show C(Tk Δ, WPt Φ p Δ.unop.len) from g) t) :
    f = g :=
  ContinuousMap.ext h

variable (Φ) in
/-- The outer operators. -/
def twoSidedColMap {p p' : ℕ} (φ : SimplexCategory.mk p' ⟶ SimplexCategory.mk p) :
    twoSidedCol Φ p ⟶ twoSidedCol Φ p' where
  app Δ := TypeCat.ofHom fun (f : C(Tk Δ, WPt Φ p Δ.unop.len)) =>
    (⟨fun t => wOut φ (f t), continuous_wOut φ f.continuous⟩ : C(Tk Δ, WPt Φ p' Δ.unop.len))
  naturality Δ Δ' θ :=
    ConcreteCategory.hom_ext _ _ fun f => col_ext p' fun t => (wIn_wOut _ _ _).symm

variable (Φ) in
/-- **The singular two-sided bisimplicial set** `(p, j) ↦ C(Δ^j, WPt Φ p j)`. -/
def twoSided : BisimpSet where
  obj P := twoSidedCol Φ P.unop.len
  map φ := twoSidedColMap Φ φ.unop
  map_id P := NatTrans.ext (funext fun Δ =>
    ConcreteCategory.hom_ext _ _ fun f => col_ext _ fun t => wOut_id _)
  map_comp {P Q R} φ φ' := NatTrans.ext (funext fun Δ =>
    ConcreteCategory.hom_ext _ _ fun f => col_ext _ fun t =>
      wOut_comp φ.unop φ'.unop ((show C(Tk Δ, WPt Φ P.unop.len Δ.unop.len) from f) t))

end StableAdams.ConnectiveComplexKTheory.HomologicalFibre
