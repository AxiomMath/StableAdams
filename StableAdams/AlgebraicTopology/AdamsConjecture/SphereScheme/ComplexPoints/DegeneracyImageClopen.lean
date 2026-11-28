module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.DegreewiseSmash

@[expose] public section

/-!
# Degeneracy images of the split interval cones and their smash products are clopen

For the split pointed simplicial interval cone `C(f)_s = * ⊔ A ⊔ (Lab s × U)` and a surjective
simplicial operator `θ` (a degeneracy), the image of `C(f)(θ)` is the clopen union of summands
`* ⊔ A ⊔ (θ^* Lab × U)` (`range_coneMapFun`, `isClopen_range_coneMapFun`). For a finite family, the image of
the operator of the degreewise `k`-product smash `coneSmash f` is clopen (`isClopen_range_dMap`): its preimage
in the `k`-product is the saturated clopen set "every coordinate in the cone image, or in the fat wedge".
-/

open CategoryTheory Opposite Topology Set StableAdams.ArithmeticFractureSquare.CompactTest

universe u

namespace StableAdams.AlgebraicPermutativeCategories

namespace Proper

open StableAdams.SimplicialSpaceRealization

section cone

variable {U A : Type u} [TopologicalSpace U] [TopologicalSpace A] (f : C(U, A))
  {s s' : SimplexCategory} (θ : s' ⟶ s)

/-- The summand predicate of the image of a surjective operator. -/
def coneImg : ConePt (U := U) (A := A) s' → Prop
  | .inl _ => True
  | .inr (.inl _) => True
  | .inr (.inr (a', _)) => ∃ a : Lab s, θ ≫ a.1 = a'.1

theorem range_coneMapFun (hθ : Function.Surjective θ.toOrderHom) :
    range (coneMapFun f θ) = {p | coneImg θ p} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    rcases q with _ | a | ⟨a, x⟩
    · trivial
    · trivial
    · have hs : Function.Surjective (θ ≫ a.1) := by
        intro y
        obtain ⟨i, hi⟩ := a.2 y
        obtain ⟨i', hi'⟩ := hθ i
        refine ⟨i', ?_⟩
        change ConcreteCategory.hom a.1 (θ.toOrderHom i') = y
        rw [hi', hi]
      change coneImg θ (if h : Function.Surjective (θ ≫ a.1) then _ else _)
      rw [dite_eq_left hs]
      exact ⟨a, rfl⟩
  · intro hp
    rcases p with u | a | ⟨a', x⟩
    · exact ⟨.inl u, rfl⟩
    · exact ⟨.inr (.inl a), rfl⟩
    · obtain ⟨a, ha⟩ := hp
      have hs : Function.Surjective (θ ≫ a.1) := by
        rw [ha]; exact a'.2
      refine ⟨.inr (.inr (a, x)), ?_⟩
      change (if h : Function.Surjective (θ ≫ a.1) then _ else _) = _
      rw [dite_eq_left hs]
      congr 3
      exact Subtype.ext ha

/-- The summand predicate is locally constant. -/
theorem isClopen_coneImg : IsClopen {p : ConePt (U := U) (A := A) s' | coneImg θ p} := by
  classical
  let χ : ConePt (U := U) (A := A) s' → Bool := fun p => decide (coneImg θ p)
  have hχ : Continuous χ := by
    refine continuous_sum_dom.2 ⟨(continuous_const (y := true)).congr fun _ => ?_,
      continuous_sum_dom.2 ⟨(continuous_const (y := true)).congr fun _ => ?_, ?_⟩⟩
    · exact (decide_eq_true (p := coneImg θ (Sum.inl _)) trivial).symm
    · exact (decide_eq_true (p := coneImg θ (Sum.inr (Sum.inl _))) trivial).symm
    · exact continuous_prod_of_discrete_left.2 fun a =>
        (continuous_const (y := decide (∃ b : Lab s, θ ≫ b.1 = a.1))).congr fun _ => rfl
  have := (isClopen_discrete ({true} : Set Bool)).preimage hχ
  convert this using 1
  ext p
  simp [χ]

theorem isClopen_range_coneMapFun (hθ : Function.Surjective θ.toOrderHom) :
    IsClopen (range (coneMapFun f θ)) := by
  rw [range_coneMapFun f θ hθ]
  exact isClopen_coneImg θ

end cone

section smash

variable {ι : Type} [Fintype ι] {U A : ι → Type u} [∀ j, TopologicalSpace (U j)] [∀ j, TopologicalSpace (A j)]
  (f : ∀ j, C(U j, A j)) {s s' : SimplexCategory} (θ : s' ⟶ s)

/-- The saturated set in the `k`-product. -/
def smashImgSet : Set (kify.{u} (∀ j, CP (U := U) (A := A) j s')) :=
  {p | (∀ j, WithGeneratedByTopology.equiv p j ∈ range (coneMapFun (f j) θ)) ∨
    p ∈ fatWedge (fun j => CP (U := U) (A := A) j s') fun _ => Sum.inl ()}

theorem isClopen_smashImgSet (hθ : Function.Surjective θ.toOrderHom) : IsClopen (smashImgSet f θ) := by
  have hI : IsClopen {p : kify.{u} (∀ j, CP (U := U) (A := A) j s') |
      ∀ j, WithGeneratedByTopology.equiv p j ∈ range (coneMapFun (f j) θ)} := by
    rw [ofPred_forall]
    exact isClopen_iInter_of_finite fun j =>
      (isClopen_range_coneMapFun (f j) θ hθ).preimage (continuous_kifyPi_apply (X := fun j => CP (U := U) (A := A) j s') j)
  have hW : IsClopen (fatWedge (fun j => CP (U := U) (A := A) j s') fun _ => Sum.inl ()) := by
    have : fatWedge (fun j => CP (U := U) (A := A) j s') (fun _ => Sum.inl ()) =
        ⋃ j, (fun p : kify.{u} (∀ j, CP (U := U) (A := A) j s') => WithGeneratedByTopology.equiv p j) ⁻¹'
          {Sum.inl ()} := by
      ext p; simp [fatWedge]
    rw [this]
    refine isClopen_iUnion_of_finite fun j => IsClopen.preimage ?_
      (continuous_kifyPi_apply (X := fun j => CP (U := U) (A := A) j s') j)
    have hc : Continuous fun q : CP (U := U) (A := A) j s' => q.isLeft :=
      continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩
    convert (isClopen_discrete ({true} : Set Bool)).preimage hc using 1
    ext q; rcases q with _ | _ <;> simp
  exact hI.union hW

/-- **The image of a surjective operator of the degreewise smash is clopen.** -/
theorem isClopen_range_dMap (hθ : Function.Surjective θ.toOrderHom) :
    IsClopen (range (dMap (U := U) (A := A) f θ)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : Subsingleton (DPt (U := U) (A := A) s') := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨x, rfl⟩ := smashOf_surjective x
      obtain ⟨y, rfl⟩ := smashOf_surjective y
      rw [Subsingleton.elim x y]
    have hne : (range (dMap (U := U) (A := A) f θ)).Nonempty :=
      ⟨_, ⟨smashOf (fun j => isEmptyElim j), rfl⟩⟩
    rw [show range (dMap (U := U) (A := A) f θ) = univ from
      eq_univ_of_forall fun z => by obtain ⟨w, hw⟩ := hne; exact Subsingleton.elim w z ▸ hw]
    exact isClopen_univ
  · have hpre : StableAdams.SimplicialSpaceRealization.smashMk ⁻¹' range (dMap (U := U) (A := A) f θ) = smashImgSet f θ := by
      ext p
      simp only [mem_preimage, mem_range, smashImgSet, mem_ofPred_eq]
      constructor
      · rintro ⟨d, hd⟩
        obtain ⟨x, rfl⟩ := smashOf_surjective d
        rw [dMap_smashOf] at hd
        rcases (smashMk_eq_iff (b := fun _ => Sum.inl ())).1 hd.symm with h | h
        · left
          intro j
          refine ⟨x j, ?_⟩
          rw [h]
          simp
        · exact Or.inr h.1
      · rintro (h | h)
        · choose x hx using h
          refine ⟨smashOf x, ?_⟩
          rw [dMap_smashOf]
          change StableAdams.SimplicialSpaceRealization.smashMk _ = StableAdams.SimplicialSpaceRealization.smashMk p
          congr 1
          apply WithGeneratedByTopology.equiv.injective
          funext j
          simp [hx j]
        · refine ⟨smashBase _ _, ?_⟩
          change StableAdams.SimplicialSpaceRealization.smashMk _ = StableAdams.SimplicialSpaceRealization.smashMk p
          refine (smashMk_eq_iff (b := fun _ => Sum.inl ())).2 (Or.inr ⟨⟨Classical.arbitrary ι, ?_⟩, h⟩)
          exact rfl
    have hq := isQuotientMap_smashMk (X := fun j => CP (U := U) (A := A) j s') (b := fun _ => Sum.inl ())
    constructor
    · rw [← isOpen_compl_iff, ← hq.isOpen_preimage, preimage_compl, hpre, isOpen_compl_iff]
      exact (isClopen_smashImgSet f θ hθ).isClosed
    · rw [← hq.isOpen_preimage, hpre]
      exact (isClopen_smashImgSet f θ hθ).isOpen

end smash

end Proper

end StableAdams.AlgebraicPermutativeCategories
