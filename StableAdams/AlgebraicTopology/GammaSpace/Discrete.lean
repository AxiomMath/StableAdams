module

public import StableAdams.AlgebraicTopology.GammaSpace.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The discrete Γ-space of a commutative monoid, and the Γ-space `𝒩`

For a commutative monoid `M`, the Γ-space `H M` has `H M (𝐧) = Mⁿ` (as a constant pointed
simplicial set, based at `0`), and a based map `d : 𝐦 → 𝐧` acts by summing over fibers:
`d(i)ₛ = ∑_{t ∈ d⁻¹(s)} iₜ`, the empty sum being `0`. We model `Mⁿ` as maps
`Fin (n+1) → M` vanishing at the basepoint. `H M` is special: its Segal maps are isomorphisms.

The case `M = ℕ` is the Γ-space `𝒩`.
-/

open CategoryTheory Opposite Finset

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace MonoidGamma

variable (M : Type u) [AddCommMonoid M]

/-- `Mⁿ`, as functions on `𝐧` vanishing at the basepoint. -/
abbrev Vec (X : FinPt) : Type u := {a : X.Elt → M // a 0 = 0}

variable {M}

/-- Pushforward along a based map: sum over the fibers of nonbase elements. -/
def push {X Y : FinPt} (f : X ⟶ Y) (a : Vec M X) : Vec M Y :=
  ⟨fun s => if s = 0 then 0 else ∑ t ∈ univ.filter (fun t => f.toFun t = s), a.1 t, by simp⟩

lemma push_apply_ne {X Y : FinPt} (f : X ⟶ Y) (a : Vec M X) {s : Y.Elt} (hs : s ≠ 0) :
    (push f a).1 s = ∑ t ∈ univ.filter (fun t => f.toFun t = s), a.1 t := by
  simp [push, hs]

lemma push_id {X : FinPt} (a : Vec M X) : push (𝟙 X) a = a := by
  apply Subtype.ext
  funext s
  by_cases hs : s = 0
  · simp [push, hs, a.2]
  · rw [push_apply_ne _ _ hs]
    simp only [FinPt.id_toFun, id]
    rw [Finset.filter_eq' univ s]
    simp

lemma push_comp {X Y Z : FinPt} (f : X ⟶ Y) (g : Y ⟶ Z) (a : Vec M X) :
    push (f ≫ g) a = push g (push f a) := by
  apply Subtype.ext
  funext s
  by_cases hs : s = 0
  · simp [push, hs]
  · rw [push_apply_ne _ _ hs, push_apply_ne _ _ hs]
    have : ∀ u ∈ univ.filter (fun u => g.toFun u = s),
        (push f a).1 u = ∑ t ∈ univ.filter (fun t => f.toFun t = u), a.1 t := by
      intro u hu
      have hu0 : u ≠ 0 := by
        rintro rfl
        simp only [mem_filter, mem_univ, true_and, FinPt.Hom.map_zero] at hu
        exact hs hu.symm
      exact push_apply_ne _ _ hu0
    rw [Finset.sum_congr rfl this]
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun t => (f ≫ g).toFun t = s))
      (t := univ.filter (fun u => g.toFun u = s)) (g := f.toFun)]
    · refine Finset.sum_congr rfl fun u hu => ?_
      congr 1
      ext t
      simp only [mem_filter, mem_univ, true_and, FinPt.comp_toFun, Function.comp_apply]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h
        simp only [mem_filter, mem_univ, true_and] at hu
        exact ⟨by rw [h]; exact hu, h⟩
    · intro t ht
      simpa using ht

variable (M)

/-- The discrete pointed set `Mⁿ`. -/
def ptVec (X : FinPt) : Pointed.{u} := ⟨Vec M X, ⟨fun _ => 0, rfl⟩⟩

/-- `𝐧 ↦ Mⁿ` as a functor to pointed sets. -/
def pointedFunctor : FinPt ⥤ Pointed.{u} where
  obj X := ptVec M X
  map f := ⟨push f, by
    apply Subtype.ext; funext s
    by_cases hs : s = 0
    · simp [push, hs]; rfl
    · simp [push, hs, ptVec]⟩
  map_id X := Pointed.Hom.ext (funext push_id)
  map_comp f g := Pointed.Hom.ext (funext (push_comp f g))

/-- The discrete Γ-space `H M`: `𝐧 ↦ Mⁿ`, constant in the simplicial direction. -/
def gammaSpace : GammaSpace.{u} where
  obj := pointedFunctor M ⋙ Functor.const SimplexCategoryᵒᵖ
  property K := ⟨fun a b => Subtype.ext (funext fun s => by
    rw [Subsingleton.elim s 0, a.2, b.2])⟩

/-- The Segal map of `H M` sends `a ∈ Mⁿ` to its components. -/
lemma segalMap_apply (n : ℕ) (K : SimplexCategoryᵒᵖ) (a : Vec M (FinPt.of n)) (i : Fin n) :
    ((gammaSpace M).segalMap n).app K a i = push (FinPt.proj n i) a := rfl

lemma push_proj_one (n : ℕ) (i : Fin n) (a : Vec M (FinPt.of n)) :
    (push (FinPt.proj n i) a).1 1 = a.1 i.succ := by
  rw [push_apply_ne _ _ (by simp)]
  rw [Finset.sum_eq_single_of_mem i.succ (by simp [FinPt.proj])]
  intro t _ hti
  simp only [mem_filter, mem_univ, true_and, FinPt.proj] at *
  simp_all

lemma vec_one_ext {a b : Vec M (FinPt.of 1)} (h : a.1 1 = b.1 1) : a = b := by
  apply Subtype.ext
  funext s
  rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨j, rfl⟩
  · rw [a.2, b.2]
  · rw [Subsingleton.elim j 0]; exact h

/-- The components map `Mⁿ → (M¹)ⁿ` is bijective. -/
lemma components_bijective (n : ℕ) :
    Function.Bijective (fun (a : Vec M (FinPt.of n)) (i : Fin n) => push (FinPt.proj n i) a) := by
  constructor
  · intro a b hab
    apply Subtype.ext
    funext s
    rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨i, rfl⟩
    · rw [a.2, b.2]
    · have h := congrArg (fun v : Vec M (FinPt.of 1) => v.1 1) (congrFun hab i)
      simp only at h
      rwa [push_proj_one, push_proj_one] at h
  · intro w
    refine ⟨⟨fun s => if h : s = 0 then 0 else (w (s.pred h)).1 1, by simp⟩, ?_⟩
    funext i
    apply vec_one_ext
    rw [push_proj_one]
    simp only [Fin.succ_ne_zero, ↓reduceDIte, Fin.pred_succ]

/-- The Segal maps of `H M` are bijective at every simplicial level. -/
lemma segalMap_bijective (n : ℕ) (K : SimplexCategoryᵒᵖ) :
    Function.Bijective (((gammaSpace M).segalMap n).app K) :=
  components_bijective M n

lemma isIso_segalMap (n : ℕ) : IsIso ((gammaSpace M).segalMap n) := by
  have : ∀ K, IsIso (((gammaSpace M).segalMap n).app K) := fun K =>
    (isIso_iff_bijective _).2 (segalMap_bijective M n K)
  exact NatIso.isIso_of_isIso_app _

/-- The discrete Γ-space of a commutative monoid is special. -/
theorem isSpecial : (gammaSpace M).IsSpecial := fun n => by
  have := isIso_segalMap M n
  exact SSetW.isWeakEquivalence_of_isIso _

end MonoidGamma

/-- The Γ-space `𝒩`: `𝒩(𝐧) = ℕⁿ` with based maps acting by summing over fibers. -/
abbrev natGammaSpace : GammaSpace.{0} := MonoidGamma.gammaSpace ℕ

/-- `𝒩` is special. -/
theorem natGammaSpace_isSpecial : natGammaSpace.IsSpecial := MonoidGamma.isSpecial ℕ

end StableAdams.GammaSpaceHomotopyTheory
