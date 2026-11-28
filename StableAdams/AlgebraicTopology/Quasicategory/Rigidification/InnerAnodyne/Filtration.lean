module

public import StableAdams.AlgebraicTopology.SimplicialSet.AnodyneExtensions.ClosureProperties
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.InnerAnodyne.CubeProduct
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.HomMapMono
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.InnerAnodyne.ClosureProperties
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.InnerAnodyne.HornCollapse
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The filtration by number of cube factors; cell attachments are homwise anodyne

For cell data `D` of `f : A ⟶ B` and vertices `x, y` of `A`, `Fj x y j ⊆ 𝔖B(f x, f y)` is the
union of the images of `π β` over the lists of cells of length `≤ j`. Then

* `Fj` is monotone with union everything (`cover_all`), and `Fj 0` is the image of `𝔖A(x, y)`;
* each step `Fj j ⊆ Fj (j + 1)` is anodyne: it attaches the anodyne extensions
  `Qr β ⊆ Pr β` (`|β| = j + 1`) along `π β` (`anod_attach`, with `collapse`, the mark count and
  `π_inj`);
* **`homAnod_of_cellData`**: `𝔖 f` is anodyne on every hom; hence
  **`homAnod_of_innerAnodyne`**: **`𝔖` sends every inner anodyne extension to a map which is an
  anodyne extension (in particular a weak equivalence) on every hom**.
-/

open CategoryTheory Limits Simplicial Opposite MonoidalCategory

namespace StableAdams.GammaSpaceHomotopyTheory.HomwiseAnodyneRigidification

universe u

open SSet StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory StableAdams.GammaSpaceHomotopyTheory.NecklaceBarConstruction

namespace CellData

variable {A B : SSet.{u}} {f : A ⟶ B} (D : CellData f) (x y : A _⦋0⦌)

/-- **The filtration** by the number of cube factors. -/
noncomputable def Fj (j : ℕ) : (HB (f.app _ x) (f.app _ y)).Subcomplex :=
  ⨆ β : {β : List D.I // β.length ≤ j}, Subcomplex.range (D.π x y β.1)

lemma mem_Fj (j : ℕ) {U : SimplexCategoryᵒᵖ} (z : (HB (f.app _ x) (f.app _ y)).obj U) :
    z ∈ (D.Fj x y j).obj U ↔ ∃ (β : List D.I) (_ : β.length ≤ j) (t : (D.Pr x y β).obj U),
      (D.π x y β).app U t = z := by
  unfold Fj
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion, Subfunctor.range_obj, Set.mem_range]
  constructor
  · rintro ⟨⟨β, hβ⟩, t, ht⟩
    exact ⟨β, hβ, t, ht⟩
  · rintro ⟨β, hβ, t, ht⟩
    exact ⟨⟨β, hβ⟩, t, ht⟩

lemma Fj_mono : Monotone (D.Fj x y) := fun j j' h U z hz => by
  obtain ⟨β, hβ, t, ht⟩ := (D.mem_Fj x y j z).1 hz
  exact (D.mem_Fj x y j' z).2 ⟨β, hβ.trans h, t, ht⟩

lemma Fj_top : ⨆ j, D.Fj x y j = ⊤ := by
  ext U z
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion, Subfunctor.top_obj, Set.top_eq_univ,
    Set.mem_univ, iff_true]
  obtain ⟨q, rfl⟩ := simplex_cases U
  obtain ⟨β, t, ht⟩ := D.cover_all x y z
  exact ⟨β.length, (D.mem_Fj x y _ z).2 ⟨β, le_rfl, t, ht⟩⟩

lemma Fj_zero : D.Fj x y 0 = Subcomplex.range ((rigMap f).map (Rig.mk x) (Rig.mk y)) := by
  ext U z
  rw [mem_Fj]
  constructor
  · rintro ⟨β, hβ, t, rfl⟩
    obtain rfl : β = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hβ)
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨[], le_rfl, t, rfl⟩

/-- The cells of length `j + 1`. -/
abbrev Lj (j : ℕ) : Type u := {β : List D.I // β.length = j + 1}

lemma attachData (j : ℕ) :
    AttachData (D.Fj x y j) (D.Fj x y (j + 1)) (fun β : D.Lj j => D.Pr x y β.1)
      (fun β => D.Qr x y β.1) (fun β => D.π x y β.1) where
  sub β U p hp := by
    obtain ⟨q, rfl⟩ := simplex_cases U
    obtain ⟨β', hβ', t', ht'⟩ := D.collapse β.1 x y p hp
    exact (D.mem_Fj x y j _).2 ⟨β', by have := β.2; omega, t', ht'⟩
  pre β U p hp := by
    obtain ⟨q, rfl⟩ := simplex_cases U
    by_contra hq
    obtain ⟨β', hβ', t', ht'⟩ := (D.mem_Fj x y j _).1 hp
    have h1 := D.cnt_π_eq β.1 x y p hq
    have h2 := D.cnt_π_le β' x y t'
    rw [ht', h1, β.2] at h2
    omega
  cover U z := by
    rw [mem_Fj, mem_Fj]
    constructor
    · rintro ⟨β, hβ, t, ht⟩
      rcases Nat.lt_or_ge β.length (j + 1) with h | h
      · exact Or.inl ⟨β, by omega, t, ht⟩
      · exact Or.inr ⟨⟨β, by omega⟩, t, ht⟩
    · rintro (⟨β, hβ, t, ht⟩ | ⟨β, t, ht⟩)
      · exact ⟨β, by omega, t, ht⟩
      · exact ⟨β.1, β.2.le, t, ht⟩
  inj β β' U p p' hp hp' h := by
    obtain ⟨q, rfl⟩ := simplex_cases U
    obtain ⟨e, he⟩ := D.π_inj β.1 β'.1 x y p p' hp hp' h
    obtain ⟨β, hβ⟩ := β
    obtain ⟨β', hβ'⟩ := β'
    simp only at e
    subst e
    exact ⟨rfl, he⟩

lemma Fj_step (j : ℕ) : anodyneExtensions (Subcomplex.homOfLE (D.Fj_mono x y (Nat.le_succ j))) :=
  anod_attach _ (D.attachData x y j) (fun β => by
    obtain ⟨β, hβ⟩ := β
    cases β with
    | nil => exact absurd hβ (by simp)
    | cons i β => exact D.Qr_anod x y i β)

include D in
/-- **`𝔖` of an inner-horn cell attachment is anodyne on every hom.** -/
theorem homAnod_of_cellData : HomAnod f := by
  intro x y
  have := D.mono
  have h := anod_chain (D.Fj x y) (D.Fj_mono x y) (D.Fj_top x y) (D.Fj_step x y)
  rw [D.Fj_zero x y] at h
  have := rigMap_hom_mono f x y
  exact (anod_iff_range _).2 h

end CellData

/-- **Pushouts of coproducts of inner horn inclusions are homwise anodyne under `𝔖`.** -/
theorem homAnod_of_cells {A B : SSet.{u}} (f : A ⟶ B)
    (hf : (MorphismProperty.coproducts.{u} innerHornInclusions.{u}).pushouts f) : HomAnod f :=
  CellData.homAnod_of_cellData (cellData_of_mem hf)

/-- **`𝔖` sends inner anodyne extensions to homwise anodyne maps.** -/
theorem homAnod_of_innerAnodyne {A B : SSet.{u}} (f : A ⟶ B) (hf : innerAnodyneExtensions f) :
    HomAnod f :=
  homAnod_of_innerAnodyne_of_cells (fun f hf => homAnod_of_cells f hf) f hf

/-- **Rigidification inner-horn acyclicity, homwise form**: for an inner anodyne extension
`f : A ⟶ B`, every hom map `𝔖A(a, b) ⟶ 𝔖B(f a, f b)` is an anodyne extension. -/
theorem rig_hom_anodyne_of_innerAnodyne {A B : SSet.{u}} (f : A ⟶ B)
    (hf : innerAnodyneExtensions f) (a b : A _⦋0⦌) :
    anodyneExtensions ((rigMap f).map (Rig.mk a) (Rig.mk b)) :=
  homAnod_of_innerAnodyne f hf a b

/-- **Weak-equivalence form.** -/
theorem rig_hom_weak_of_innerAnodyne {A B : SSet.{u}} (f : A ⟶ B)
    (hf : innerAnodyneExtensions f) (a b : A _⦋0⦌) :
    SSetW.IsWeakEquivalence ((rigMap f).map (Rig.mk a) (Rig.mk b)) :=
  KanQuillen.anodyneExtensions_le_weakEquivalences _ (rig_hom_anodyne_of_innerAnodyne f hf a b)

end StableAdams.GammaSpaceHomotopyTheory.HomwiseAnodyneRigidification
