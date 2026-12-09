module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Topology.Category.TopCat.Basic

@[expose] public section

/-!
# A recognition principle for pushouts in `TopCat`

A commutative square `i ≫ Φ = α ≫ j` (`i : S ⟶ T`, `α : S ⟶ E`, `Φ : T ⟶ F`, `j : E ⟶ F`) in
`TopCat` is a pushout when `j` and `Φ` are jointly surjective, `j` is injective, the only
identifications made by `Φ` are among points of `range i`, `Φ d = j e` forces `d = i s`,
`α s = e`, and `F` carries the final topology (a set is closed when its preimages under `j`
and `Φ` are closed). `isPushout_of_closed`.
-/

open CategoryTheory Limits Set

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.HighCellRelativeExcision

namespace PushoutCrit

variable {S T E F : TopCat.{u}} (i : S ⟶ T) (α : S ⟶ E) (Φ : T ⟶ F) (j : E ⟶ F)
  (w : i ≫ Φ = α ≫ j)
  (hsurj : ∀ z, z ∈ range j ∨ z ∈ range Φ) (hj : Function.Injective j)
  (hΦ : ∀ d d', Φ d = Φ d' → d = d' ∨ (d ∈ range i ∧ d' ∈ range i))
  (hΦj : ∀ d e, Φ d = j e → ∃ s, i s = d ∧ α s = e)
  (hcl : ∀ Z : Set F, IsClosed (j ⁻¹' Z) → IsClosed (Φ ⁻¹' Z) → IsClosed Z)

open Classical in
/-- The set-level descent map. -/
def descFun (s : PushoutCocone i α) (z : F) : s.pt :=
  if h : z ∈ range j then s.inr (Classical.choose h)
  else s.inl (Classical.choose ((hsurj z).resolve_left h))

include hj in
theorem descFun_j (s : PushoutCocone i α) (e : E) : descFun i α Φ j hsurj s (j e) = s.inr e := by
  have h : j e ∈ range j := ⟨e, rfl⟩
  simp only [descFun, dite_eq_left h]
  rw [hj (Classical.choose_spec h)]

include w hj hΦ hΦj in
theorem descFun_Φ (s : PushoutCocone i α) (d : T) : descFun i α Φ j hsurj s (Φ d) = s.inl d := by
  have wpt : ∀ x, Φ (i x) = j (α x) := fun x => ConcreteCategory.congr_hom w x
  have cond : ∀ x, s.inl (i x) = s.inr (α x) := fun x => ConcreteCategory.congr_hom s.condition x
  by_cases h : Φ d ∈ range j
  · obtain ⟨e, he⟩ := h
    rw [← he, descFun_j i α Φ j hsurj hj]
    obtain ⟨x, rfl, rfl⟩ := hΦj d e he.symm
    exact (cond x).symm
  · simp only [descFun, dite_eq_right h]
    have hc := Classical.choose_spec ((hsurj (Φ d)).resolve_left h)
    rcases hΦ _ _ hc with h' | ⟨-, ⟨x, rfl⟩⟩
    · rw [h']
    · exact absurd ⟨α x, (wpt x).symm⟩ h

include w hj hΦ hΦj hcl in
theorem continuous_descFun (s : PushoutCocone i α) : Continuous (descFun i α Φ j hsurj s) := by
  refine continuous_iff_isClosed.2 fun Z hZ => hcl _ ?_ ?_
  · have : j ⁻¹' (descFun i α Φ j hsurj s ⁻¹' Z) = s.inr ⁻¹' Z := by
      ext e; simp [descFun_j i α Φ j hsurj hj]
    rw [this]; exact hZ.preimage (s.inr).hom.continuous
  · have : Φ ⁻¹' (descFun i α Φ j hsurj s ⁻¹' Z) = s.inl ⁻¹' Z := by
      ext d; simp [descFun_Φ i α Φ j w hsurj hj hΦ hΦj]
    rw [this]; exact hZ.preimage (s.inl).hom.continuous

end PushoutCrit

open PushoutCrit in
/-- **Recognition of pushouts in `TopCat`.** -/
theorem isPushout_of_closed {S T E F : TopCat.{u}} (i : S ⟶ T) (α : S ⟶ E) (Φ : T ⟶ F)
    (j : E ⟶ F) (w : i ≫ Φ = α ≫ j)
    (hsurj : ∀ z, z ∈ range j ∨ z ∈ range Φ) (hj : Function.Injective j)
    (hΦ : ∀ d d', Φ d = Φ d' → d = d' ∨ (d ∈ range i ∧ d' ∈ range i))
    (hΦj : ∀ d e, Φ d = j e → ∃ s, i s = d ∧ α s = e)
    (hcl : ∀ Z : Set F, IsClosed (j ⁻¹' Z) → IsClosed (Φ ⁻¹' Z) → IsClosed Z) :
    IsPushout i α Φ j := by
  refine IsPushout.of_isColimit (c := PushoutCocone.mk Φ j w)
    (PushoutCocone.IsColimit.mk w
      (fun s => TopCat.ofHom ⟨descFun i α Φ j hsurj s,
        continuous_descFun i α Φ j w hsurj hj hΦ hΦj hcl s⟩) ?_ ?_ ?_)
  · intro s; ext d; exact descFun_Φ i α Φ j w hsurj hj hΦ hΦj s d
  · intro s; ext e; exact descFun_j i α Φ j hsurj hj s e
  · intro s m h1 h2
    ext z
    rcases hsurj z with ⟨e, rfl⟩ | ⟨d, rfl⟩
    · have := ConcreteCategory.congr_hom h2 e
      simp only [ConcreteCategory.comp_apply] at this
      rw [this]; exact (descFun_j i α Φ j hsurj hj s e).symm
    · have := ConcreteCategory.congr_hom h1 d
      simp only [ConcreteCategory.comp_apply] at this
      rw [this]; exact (descFun_Φ i α Φ j w hsurj hj hΦ hΦj s d).symm

end StableAdams.GammaSpaceHomotopyTheory.HighCellRelativeExcision
