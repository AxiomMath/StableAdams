module

public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.PosetResolution.ChainPoset
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Appending an arrow to a chain, and extending face selections
-/

open CategoryTheory

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace ChainPoset

variable {D : Type u} [SmallCategory D]

/-! ### Heterogeneous-equality toolkit for arrows of chains -/

lemma heq_eqToHom_comp {x x' y : D} (p : x' = x) (g : x ⟶ y) : eqToHom p ≫ g ≍ g := by
  subst p; simp

lemma heq_comp_eqToHom {x y y' : D} (g : x ⟶ y) (q : y = y') : g ≫ eqToHom q ≍ g := by
  subst q; simp

lemma heq_comp {x x' y y' z z' : D} {f : x ⟶ y} {f' : x' ⟶ y'} {g : y ⟶ z} {g' : y' ⟶ z'}
    (hx : x = x') (hy : y = y') (hz : z = z') (hf : f ≍ f') (hg : g ≍ g') :
    f ≫ g ≍ f' ≫ g' := by
  subst hx hy hz
  rw [eq_of_heq hf, eq_of_heq hg]

lemma heq_map_homOfLE {k : ℕ} (X : ComposableArrows D k) {a b a' b' : Fin (k + 1)} (h : a ≤ b)
    (h' : a' ≤ b') (ha : a = a') (hb : b = b') :
    X.map (homOfLE h) ≍ X.map (homOfLE h') := by
  subst ha hb; rfl

lemma heq_face {k l : ℕ} {X : ComposableArrows D k} {Y : ComposableArrows D l}
    {δ : Fin (k + 1) → Fin (l + 1)} {hδ : StrictMono δ} (e : X = hδ.monotone.functor ⋙ Y)
    {a b : Fin (k + 1)} (h : a ≤ b) :
    X.map (homOfLE h) ≍ Y.map (homOfLE (hδ.monotone h)) := by
  subst e; rfl

/-- `ComposableArrows.ext` in heterogeneous form. -/
lemma composableArrows_ext_heq {n : ℕ} {F G : ComposableArrows D n} (h : ∀ i, F.obj i = G.obj i)
    (w : ∀ (i : ℕ) (hi : i < n), F.map' i (i + 1) ≍ G.map' i (i + 1)) : F = G :=
  ComposableArrows.ext h fun i hi => (conj_eqToHom_iff_heq _ _ (h _) (h _)).2 (w i hi)

lemma face_obj {k l : ℕ} {X : ComposableArrows D k} {Y : ComposableArrows D l}
    {δ : Fin (k + 1) → Fin (l + 1)} {hδ : StrictMono δ} (e : X = hδ.monotone.functor ⋙ Y)
    (a : Fin (k + 1)) : X.obj a = Y.obj (δ a) :=
  Functor.congr_obj e a

/-- The tail is the arrow of the larger chain, heterogeneously. -/
lemma tail_heq {σ τ : Chain D} (δ : Fin (σ.len + 1) → Fin (τ.len + 1)) (hδ : StrictMono δ)
    (e : σ.arrows = hδ.monotone.functor ⋙ τ.arrows) :
    tail δ hδ e ≍ τ.arrows.map (homOfLE (Fin.le_last (δ (Fin.last _)))) :=
  heq_eqToHom_comp _ _

/-! ### Appending -/

section Append

variable {m : ℕ} (X : ComposableArrows D m)

/-- The objects of `X` followed by `d`. -/
def appendObj (d : D) (i : Fin (m + 1 + 1)) : D :=
  if h : (i : ℕ) < m + 1 then X.obj ⟨i, h⟩ else d

lemma appendObj_of_lt (d : D) (i : Fin (m + 1 + 1)) (h : (i : ℕ) < m + 1) :
    appendObj X d i = X.obj ⟨i, h⟩ := by
  simp [appendObj, h]

lemma appendObj_of_not_lt (d : D) (i : Fin (m + 1 + 1)) (h : ¬ (i : ℕ) < m + 1) :
    appendObj X d i = d := by
  simp [appendObj, h]

lemma appendObj_castSucc (d : D) (i : Fin (m + 1)) : appendObj X d i.castSucc = X.obj i :=
  appendObj_of_lt X d _ i.2

lemma appendObj_last (d : D) : appendObj X d (Fin.last (m + 1)) = d :=
  appendObj_of_not_lt X d _ (by simp)

variable {X} {d : D} (f : X.obj (Fin.last m) ⟶ d)

/-- The successive arrows of `X` followed by `f`. -/
def appendMapSucc (i : Fin (m + 1)) : appendObj X d i.castSucc ⟶ appendObj X d i.succ :=
  if h : (i : ℕ) < m then
    eqToHom (appendObj_castSucc X d i) ≫
      X.map (homOfLE (show i ≤ ⟨i + 1, by omega⟩ by rw [Fin.le_def]; simp)) ≫
      eqToHom (appendObj_of_lt X d i.succ (by simp; omega)).symm
  else
    eqToHom ((appendObj_castSucc X d i).trans (congrArg X.obj (Fin.ext (by simp; omega)))) ≫ f ≫
      eqToHom (appendObj_of_not_lt X d i.succ (by simp; omega)).symm

lemma appendMapSucc_heq_of_lt (i : Fin (m + 1)) (h : (i : ℕ) < m) :
    appendMapSucc f i ≍ X.map (homOfLE (show i ≤ ⟨i + 1, by omega⟩ by rw [Fin.le_def]; simp)) := by
  rw [appendMapSucc]; simp only [h, ↓reduceDIte]
  exact (heq_eqToHom_comp _ _).trans (heq_comp_eqToHom _ _)

lemma appendMapSucc_heq_of_not_lt (i : Fin (m + 1)) (h : ¬ (i : ℕ) < m) :
    appendMapSucc f i ≍ f := by
  rw [appendMapSucc]; simp only [h, ↓reduceDIte]
  exact (heq_eqToHom_comp _ _).trans (heq_comp_eqToHom _ _)

/-- The chain `X` followed by `f`. -/
noncomputable def appendArrows : ComposableArrows D (m + 1) :=
  ComposableArrows.mkOfObjOfMapSucc (appendObj X d) (appendMapSucc f)

@[simp] lemma appendArrows_obj (i : Fin (m + 1 + 1)) :
    (appendArrows f).obj i = appendObj X d i := rfl

lemma appendArrows_map'_succ (i : ℕ) (hi : i < m + 1) :
    (appendArrows f).map' i (i + 1) = appendMapSucc f ⟨i, hi⟩ :=
  ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ i hi

lemma appendArrows_map'_heq_of_lt (i : ℕ) (hi : i < m) :
    (appendArrows f).map' i (i + 1) ≍ X.map' i (i + 1) :=
  (heq_of_eq (appendArrows_map'_succ f i (by omega))).trans
    (appendMapSucc_heq_of_lt f ⟨i, by omega⟩ hi)

lemma appendArrows_map'_heq_last : (appendArrows f).map' m (m + 1) ≍ f :=
  (heq_of_eq (appendArrows_map'_succ f m (by omega))).trans
    (appendMapSucc_heq_of_not_lt f ⟨m, by omega⟩ (lt_irrefl m))

/-- The old chain is the face `castSucc` of the appended chain. -/
lemma arrows_eq_castSucc_append :
    X = Fin.strictMono_castSucc.monotone.functor ⋙ appendArrows f :=
  composableArrows_ext_heq (fun i => (appendObj_castSucc X d i).symm)
    (fun i hi => (appendArrows_map'_heq_of_lt f i hi).symm)

/-- The tail of the appended chain from an old vertex. -/
lemma appendArrows_map_castSucc_last_heq (a : Fin (m + 1)) :
    (appendArrows f).map (homOfLE (Fin.castSucc_lt_last a).le) ≍
      X.map (homOfLE (Fin.le_last a)) ≫ f := by
  rw [← map_homOfLE_comp _ (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last a))
    (Fin.castSucc_lt_last (Fin.last m)).le]
  exact heq_comp (appendObj_castSucc X d a) (appendObj_castSucc X d _) (appendObj_last X d)
    (heq_face (hδ := Fin.strictMono_castSucc) (arrows_eq_castSucc_append f) (Fin.le_last a)).symm
    (appendArrows_map'_heq_last f)

end Append

lemma nonId_of_heq {x y x' y' : D} {g : x ⟶ y} {g' : x' ⟶ y'} (hx : x = x') (hy : y = y')
    (h : g ≍ g') (hg' : NonId g') : NonId g := by
  subst hx hy
  rw [eq_of_heq h]
  exact hg'

/-- **Appending a nonidentity arrow** `f : ℓσ ⟶ d` to a chain `σ`. -/
noncomputable def Chain.append (σ : Chain D) {d : D} (f : σ.top ⟶ d) (hf : NonId f) :
    Chain D where
  len := σ.len + 1
  arrows := appendArrows f
  nonId i := by
    change NonId ((appendArrows f).map' i (i + 1))
    by_cases h : (i : ℕ) < σ.len
    · exact nonId_of_heq (appendObj_castSucc _ _ ⟨i, by omega⟩)
        (appendObj_of_lt _ _ _ (by simp; omega)) (appendArrows_map'_heq_of_lt f i h)
        (σ.nonId ⟨i, h⟩)
    · obtain rfl : i = Fin.last _ := Fin.ext (by simp; omega)
      exact nonId_of_heq (appendObj_castSucc _ _ (Fin.last _)) (appendObj_last _ _)
        (appendArrows_map'_heq_last f) hf

@[simp] lemma Chain.append_len (σ : Chain D) {d : D} (f : σ.top ⟶ d) (hf : NonId f) :
    (σ.append f hf).len = σ.len + 1 := rfl

lemma Chain.append_arrows (σ : Chain D) {d : D} (f : σ.top ⟶ d) (hf : NonId f) :
    (σ.append f hf).arrows = appendArrows f := rfl

lemma Chain.append_top (σ : Chain D) {d : D} (f : σ.top ⟶ d) (hf : NonId f) :
    (σ.append f hf).top = d :=
  appendObj_last _ _

/-- A chain is a face of any chain obtained by appending to it. -/
lemma Chain.le_append (σ : Chain D) {d : D} (f : σ.top ⟶ d) (hf : NonId f) :
    σ ≤ σ.append f hf :=
  ⟨_, Fin.strictMono_castSucc, arrows_eq_castSucc_append f⟩

/-- Extension of a face selection by one more selected vertex `j`. -/
def extendFace {m n : ℕ} (δ : Fin (m + 1) → Fin (n + 1)) (j : Fin (n + 1))
    (i : Fin (m + 1 + 1)) : Fin (n + 1) :=
  if h : (i : ℕ) < m + 1 then δ ⟨i, h⟩ else j

lemma extendFace_of_lt {m n : ℕ} (δ : Fin (m + 1) → Fin (n + 1)) (j : Fin (n + 1))
    (i : Fin (m + 1 + 1)) (h : (i : ℕ) < m + 1) : extendFace δ j i = δ ⟨i, h⟩ := by
  simp [extendFace, h]

lemma extendFace_castSucc {m n : ℕ} (δ : Fin (m + 1) → Fin (n + 1)) (j : Fin (n + 1))
    (a : Fin (m + 1)) : extendFace δ j a.castSucc = δ a :=
  extendFace_of_lt δ j _ a.2

lemma extendFace_last {m n : ℕ} (δ : Fin (m + 1) → Fin (n + 1)) (j : Fin (n + 1)) :
    extendFace δ j (Fin.last _) = j := by
  simp [extendFace]

lemma strictMono_extendFace {m n : ℕ} {δ : Fin (m + 1) → Fin (n + 1)} (hδ : StrictMono δ)
    {j : Fin (n + 1)} (hj : δ (Fin.last _) < j) : StrictMono (extendFace δ j) := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  rw [extendFace_castSucc]
  by_cases hi : (i : ℕ) < m
  · have : i.succ = (⟨i + 1, by omega⟩ : Fin (m + 1)).castSucc := Fin.ext (by simp)
    rw [this, extendFace_castSucc]
    exact hδ (by rw [Fin.lt_def]; simp)
  · have : i.succ = Fin.last _ := Fin.ext (by simp; omega)
    rw [this, extendFace_last]
    exact lt_of_le_of_lt (hδ.monotone (Fin.le_last i)) hj

/-- **Extending a face selection over an appended arrow.** If `σ ≤ ρ` via `δ`, and the appended
arrow `g : ℓσ ⟶ d` is the arrow of `ρ` from `δ(last)` to a later vertex `j` with object `d`, then
`σ` with `g` appended is a face of `ρ`, selected by `δ` extended by `j`. -/
lemma append_le {σ ρ : Chain D} {d : D} (g : σ.top ⟶ d) (hg : NonId g)
    (δ : Fin (σ.len + 1) → Fin (ρ.len + 1)) (hδ : StrictMono δ)
    (e : σ.arrows = hδ.monotone.functor ⋙ ρ.arrows)
    (j : Fin (ρ.len + 1)) (hj : δ (Fin.last _) < j) (hd : ρ.arrows.obj j = d)
    (hgj : g ≍ ρ.arrows.map (homOfLE hj.le)) :
    σ.append g hg ≤ ρ := by
  have hobj : ∀ i : Fin (σ.len + 1 + 1),
      appendObj σ.arrows d i = ρ.arrows.obj (extendFace δ j i) := by
    intro i
    induction i using Fin.lastCases with
    | last => rw [appendObj_last, extendFace_last, hd]
    | cast a => rw [appendObj_castSucc, extendFace_castSucc]; exact face_obj (hδ := hδ) e a
  refine ⟨extendFace δ j, strictMono_extendFace hδ hj, composableArrows_ext_heq hobj
    (fun i hi => ?_)⟩
  change (appendArrows g).map' i (i + 1) ≍ ρ.arrows.map (homOfLE _)
  simp only [Chain.append_len] at hi
  by_cases h : i < σ.len
  · refine (appendArrows_map'_heq_of_lt g i h).trans ((heq_face (hδ := hδ) e _).trans
      (heq_map_homOfLE _ _ _ ?_ ?_))
    · exact (extendFace_of_lt δ j ⟨i, by omega⟩ (by simp; omega)).symm
    · exact (extendFace_of_lt δ j ⟨i + 1, by omega⟩ (by simp; omega)).symm
  · obtain rfl : i = σ.len := by omega
    refine (appendArrows_map'_heq_last g).trans (hgj.trans (heq_map_homOfLE _ _ _ ?_ ?_))
    · exact (extendFace_of_lt δ j ⟨σ.len, by omega⟩ (by simp)).symm
    · exact (extendFace_last δ j).symm

end ChainPoset

end StableAdams.ArithmeticFractureSquare
