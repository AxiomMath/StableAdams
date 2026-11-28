module

public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.StructuredArrow
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.BarConstruction.Simplicial.SimplexCategoryBar
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.PushoutGluing
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.RightMappingSpace
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Categories with a free length, and the length filtration of their nerves

A **free length** on a category `C` is a function `len` on morphisms, additive under composition,
vanishing only on identities, with unique splitting: every `f` with `k ≤ len f` splits as
`g ≫ h` with `len g = k`, and two splittings with the same first length agree. Path categories
(free categories on quivers) carry one, as do the degreewise categories of a rigidification
(normal-form length).

* `FreeLen C`; `len_ar_le`: inside a simplex `σ` of `N C`, the length of `σ(i ≤ j)` is bounded by
  the total length of `σ`;
* `Fl L m ⊆ N C`: the simplices of total length `≤ m` (a subcomplex);
* `qFace k ⊆ Δ[k + 2]`: the union of the two outer faces, **`qFace_wcontr`**: it is weakly
  contractible (gluing of `Δ[k + 1] ⊔_{Δ[k]} Δ[k + 1]`).
-/

open CategoryTheory Limits Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FreeLengthFiltration

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA

/-- **A free length** on a category. -/
structure FreeLen (C : Type u) [Category.{u} C] where
  /-- The length of a morphism. -/
  len : ∀ {x y : C}, (x ⟶ y) → ℕ
  len_comp : ∀ {x y z : C} (f : x ⟶ y) (g : y ⟶ z), len (f ≫ g) = len f + len g
  eq_id : ∀ {x y : C} (f : x ⟶ y), len f = 0 → x = y ∧ HEq f (𝟙 x)
  split : ∀ {x z : C} (f : x ⟶ z) (k : ℕ), k ≤ len f →
    ∃ (y : C) (g : x ⟶ y) (h : y ⟶ z), g ≫ h = f ∧ len g = k
  uniq : ∀ {x y y' z : C} (g : x ⟶ y) (h : y ⟶ z) (g' : x ⟶ y') (h' : y' ⟶ z),
    g ≫ h = g' ≫ h' → len g = len g' → y = y' ∧ HEq g g' ∧ HEq h h'

variable {C : Type u} [Category.{u} C] (L : FreeLen C)

namespace FreeLen

lemma len_id (x : C) : L.len (𝟙 x) = 0 := by
  have h := L.len_comp (𝟙 x) (𝟙 x)
  rw [Category.comp_id] at h
  omega

/-- Uniqueness of splittings, up to equal endpoints. -/
lemma uniqH {x x' y y' z z' : C} (g : x ⟶ y) (h : y ⟶ z) (g' : x' ⟶ y') (h' : y' ⟶ z')
    (hx : x = x') (hz : z = z') (e : HEq (g ≫ h) (g' ≫ h')) (hl : L.len g = L.len g') :
    y = y' ∧ HEq g g' ∧ HEq h h' := by
  subst hx hz
  exact L.uniq g h g' h' (eq_of_heq e) hl

lemma len_heq {x x' y y' : C} {f : x ⟶ y} {f' : x' ⟶ y'} (hx : x = x') (hy : y = y')
    (e : HEq f f') : L.len f = L.len f' := by
  subst hx hy; rw [eq_of_heq e]

end FreeLen

/-! ### Arrows inside a simplex -/

section Arrows

variable {n : ℕ} (σ : ComposableArrows C n)

/-- The arrow `σ(i ≤ j)`. -/
abbrev ar (i j : Fin (n + 1)) (h : i ≤ j) : σ.obj i ⟶ σ.obj j := σ.map (homOfLE h)

lemma ar_comp (i j k : Fin (n + 1)) (hij : i ≤ j) (hjk : j ≤ k) :
    ar σ i k (hij.trans hjk) = ar σ i j hij ≫ ar σ j k hjk := by
  rw [ar, ar, ar, ← σ.map_comp]; rfl

lemma ar_self (i : Fin (n + 1)) : ar σ i i le_rfl = 𝟙 _ := by
  rw [ar, ← σ.map_id]; rfl

lemma len_ar_add (i j k : Fin (n + 1)) (hij : i ≤ j) (hjk : j ≤ k) :
    L.len (ar σ i k (hij.trans hjk)) = L.len (ar σ i j hij) + L.len (ar σ j k hjk) := by
  rw [ar_comp, L.len_comp]

/-- The total length of a simplex. -/
def tl : ℕ := L.len (ar σ 0 (Fin.last n) (Fin.zero_le _))

lemma len_ar_le (i j : Fin (n + 1)) (h : i ≤ j) : L.len (ar σ i j h) ≤ tl L σ := by
  have h1 := len_ar_add L σ 0 i (Fin.last n) (Fin.zero_le _) (Fin.le_last _)
  have h2 := len_ar_add L σ i j (Fin.last n) h (Fin.le_last _)
  unfold tl
  omega

end Arrows

/-- `(N C)(θ) σ` on arrows. -/
lemma ar_nerveMap {n n' : ℕ} (σ : ComposableArrows C n) (θ : ⦋n'⦌ ⟶ ⦋n⦌) (i j : Fin (n' + 1))
    (h : i ≤ j) :
    ar ((nerve C).map θ.op σ) i j h = ar σ (θ.toOrderHom i) (θ.toOrderHom j)
      (θ.toOrderHom.monotone h) :=
  congrArg σ.map (Subsingleton.elim _ _)

lemma tl_nerveMap {n n' : ℕ} (σ : ComposableArrows C n) (θ : ⦋n'⦌ ⟶ ⦋n⦌) :
    tl L ((nerve C).map θ.op σ) = L.len (ar σ (θ.toOrderHom 0) (θ.toOrderHom (Fin.last n'))
      (θ.toOrderHom.monotone (Fin.zero_le _))) := by
  unfold tl; rw [ar_nerveMap]; rfl

/-! ### The length filtration -/

/-- **The simplices of total length `≤ m`.** -/
def Fl (m : ℕ) : (nerve C).Subcomplex where
  obj U := {σ | tl L (n := U.unop.len) σ ≤ m}
  map {U V} θ σ hσ := by
    obtain ⟨U⟩ := U
    obtain ⟨V⟩ := V
    induction U using SimplexCategory.rec with | _ n => ?_
    induction V using SimplexCategory.rec with | _ n' => ?_
    refine le_trans (le_of_eq ?_) ((len_ar_le L σ (θ.unop.toOrderHom 0)
      (θ.unop.toOrderHom (Fin.last n')) (θ.unop.toOrderHom.monotone (Fin.zero_le _))).trans hσ)
    exact tl_nerveMap L σ θ.unop

lemma mem_Fl {m n : ℕ} (σ : (nerve C) _⦋n⦌) : σ ∈ (Fl L m).obj (op ⦋n⦌) ↔ tl L σ ≤ m :=
  Iff.rfl

lemma Fl_mono : Monotone (Fl L) := fun _ _ h _ _ hσ => le_trans hσ h

/-! ### The union of the two outer faces is weakly contractible -/

/-- The union of the two outer faces of `Δ[k + 2]`. -/
abbrev qFace (k : ℕ) : (Δ[k + 2] : SSet.{u}).Subcomplex :=
  SSet.stdSimplex.face {0}ᶜ ⊔ SSet.stdSimplex.face {Fin.last (k + 2)}ᶜ

lemma wcontr_of_iso {A B : SSet.{u}} (e : A ≅ B) (h : WContr A) : WContr B := by
  unfold WContr at *
  have : toPt B = e.inv ≫ toPt A := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [this]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp h

lemma toPt_ext {A : SSet.{u}} (f g : A ⟶ Δ[0]) : f = g :=
  SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- **The union of the two outer faces of `Δ[k + 2]` is weakly contractible.** -/
theorem qFace_wcontr (k : ℕ) : WContr (qFace.{u} k : SSet.{u}) := by
  have hlt : (0 : Fin (k + 3)) < Fin.last (k + 2) := Fin.last_pos
  have hint : SSet.stdSimplex.face.{u} ({0}ᶜ : Finset (Fin (k + 3))) ⊓
      SSet.stdSimplex.face {Fin.last (k + 2)}ᶜ = SSet.stdSimplex.face {0, Fin.last (k + 2)}ᶜ := by
    rw [SSet.stdSimplex.face_inter_face]
    congr 1
    ext v
    simp
  let sq : SSet.Subcomplex.BicartSq (SSet.stdSimplex.face.{u} ({0, Fin.last (k + 2)}ᶜ))
      (SSet.stdSimplex.face {0}ᶜ) (SSet.stdSimplex.face {Fin.last (k + 2)}ᶜ) (qFace k) :=
    { sup_eq := rfl
      inf_eq := hint }
  have hpo := sq.isPushout
  have hpt : IsPushout (𝟙 (Δ[0] : SSet.{u})) (𝟙 _) (𝟙 _) (𝟙 _) :=
    IsPushout.of_horiz_isIso ⟨rfl⟩
  have wA : WContr (SSet.stdSimplex.face.{u} ({0}ᶜ : Finset (Fin (k + 3))) : SSet.{u}) :=
    wcontr_of_iso (SSet.stdSimplex.faceSingletonComplIso 0) (GadgetBarConstruction.wcontr_std _)
  have wB : WContr (SSet.stdSimplex.face.{u} ({Fin.last (k + 2)}ᶜ : Finset (Fin (k + 3))) :
      SSet.{u}) :=
    wcontr_of_iso (SSet.stdSimplex.faceSingletonComplIso _) (GadgetBarConstruction.wcontr_std _)
  have wC : WContr (SSet.stdSimplex.face.{u} ({0, Fin.last (k + 2)}ᶜ : Finset (Fin (k + 3))) :
      SSet.{u}) :=
    wcontr_of_iso (SSet.stdSimplex.facePairComplIso 0 (Fin.last (k + 2)) hlt) (GadgetBarConstruction.wcontr_std _)
  exact SimplicialModelFunctionComplex.isWeakEquivalence_of_isPushout hpo hpt (toPt _) (toPt _) (toPt _) (toPt _)
    (toPt_ext _ _) (toPt_ext _ _) (toPt_ext _ _) (toPt_ext _ _) wC wA wB

/-- `θ ∈ qFace` iff `θ` misses `0` or misses the last vertex. -/
lemma mem_qFace {k d : ℕ} (θ : (Δ[k + 2] : SSet.{u}) _⦋d⦌) :
    θ ∈ (qFace.{u} k).obj _ ↔ θ 0 ≠ 0 ∨ θ (Fin.last d) ≠ Fin.last (k + 2) := by
  change θ ∈ (SSet.stdSimplex.face _).obj _ ∨ θ ∈ (SSet.stdSimplex.face _).obj _ ↔ _
  rw [SSet.stdSimplex.mem_face_iff, SSet.stdSimplex.mem_face_iff]
  simp only [Finset.mem_compl, Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · exact Or.inl (h 0)
    · exact Or.inr (h _)
  · rintro (h | h)
    · refine Or.inl fun i hi => h ?_
      have : θ 0 ≤ θ i := SSet.stdSimplex.monotone_apply θ (Fin.zero_le i)
      rw [hi] at this
      exact le_antisymm this (Fin.zero_le _)
    · refine Or.inr fun i hi => h ?_
      have : θ i ≤ θ (Fin.last d) := SSet.stdSimplex.monotone_apply θ (Fin.le_last i)
      rw [hi] at this
      exact le_antisymm (Fin.le_last _) this

end StableAdams.GammaSpaceHomotopyTheory.FreeLengthFiltration
