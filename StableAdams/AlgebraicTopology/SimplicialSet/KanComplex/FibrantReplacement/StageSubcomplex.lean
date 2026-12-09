module

public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.FibrantReplacement.Stage
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Free Kan filling: the subcomplex calculus of one stage

For a subcomplex `B ⊆ Y`, `stSub B ⊆ St Y` consists of the old simplices in `B` and the new pairs `(l, t)` whose
label lands in `B`. For a monomorphism `g`, the image of `St g` is `stSub (range g)`. `stSub` preserves binary
intersections and directed unions (a horn is finite, so a label landing in a directed union lands in one member).
-/

open CategoryTheory Limits Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace KanFill

open SSet

lemma mem_iSup_obj {X : SSet.{u}} {ι : Type*} (B : ι → X.Subcomplex) {U : SimplexCategoryᵒᵖ} (x : X.obj U) :
    x ∈ (⨆ k, B k).obj U ↔ ∃ k, x ∈ (B k).obj U := by
  rw [Subfunctor.iSup_obj, Set.mem_iUnion]

/-- A map from a finite simplicial set whose image lies in a directed union lands in one member. -/
lemma range_le_of_directed {K Y : SSet.{u}} [K.Finite] (a : K ⟶ Y) {ι : Type*} [Nonempty ι]
    (B : ι → Y.Subcomplex) (hB : Directed (· ≤ ·) B) (h : Subcomplex.range a ≤ ⨆ k, B k) :
    ∃ k, Subcomplex.range a ≤ B k := by
  have hx : ∀ x : (Σ p : ℕ, K.nonDegenerate p), ∃ k, a.app _ x.2.1 ∈ (B k).obj _ := fun x =>
    (mem_iSup_obj B _).1 (h _ ⟨x.2.1, rfl⟩)
  choose kf hkf using hx
  have : Finite (Σ p : ℕ, K.nonDegenerate p) :=
    Finite.of_injective (fun x : (Σ p : ℕ, K.nonDegenerate p) => (SSet.N.mk _ x.2.2 : K.N)) (fun x y h => by
      rw [SSet.N.ext_iff, SSet.S.ext_iff'] at h
      obtain ⟨p, x, hx⟩ := x
      obtain ⟨q, y, hy⟩ := y
      obtain ⟨h₁, h₂⟩ := h
      change p = q at h₁
      subst h₁
      have h₃ : x = y := h₂
      subst h₃
      rfl)
  obtain ⟨k, hk⟩ := hB.finite_le kf
  refine ⟨k, ?_⟩
  rintro U _ ⟨z, rfl⟩
  have hz : z ∈ (⨆ x : (Σ p : ℕ, K.nonDegenerate p), Subcomplex.ofSimplex x.2.1).obj U := by
    rw [Subcomplex.iSup_ofSimplex_nonDegenerate_eq_top K]
    trivial
  obtain ⟨x, hx⟩ := (mem_iSup_obj _ _).1 hz
  obtain ⟨f, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx
  rw [NatTrans.naturality_apply]
  exact (B k).map f.op (hk x _ (hkf x))

variable {Y : SSet.{u}}

/-- **The stage of a subcomplex.** -/
noncomputable def stSub (B : Y.Subcomplex) : (St Y).Subcomplex where
  obj U := {x | Sum.elim (fun y => y ∈ B.obj U) (fun x : NewS Y U => Subcomplex.range x.1.a ≤ B) x}
  map {U V} θ := by
    rintro (y | ⟨l, t, ht⟩) hx
    · exact B.map θ hx
    · change Subcomplex.range l.a ≤ B at hx
      change Sum.elim _ _ (val l ((Δ[l.n + 1] : SSet.{u}).map θ t))
      by_cases hs : (Δ[l.n + 1] : SSet.{u}).map θ t ∈ (horn.{u} (l.n + 1) l.i).obj V
      · rw [val_of_mem l hs]
        exact hx _ ⟨_, rfl⟩
      · rw [val_of_not_mem l hs]
        exact hx

lemma mem_stSub_inl (B : Y.Subcomplex) {U : SimplexCategoryᵒᵖ} (y : Y.obj U) :
    (Sum.inl y : (St Y).obj U) ∈ (stSub B).obj U ↔ y ∈ B.obj U := Iff.rfl

lemma mem_stSub_inr (B : Y.Subcomplex) {U : SimplexCategoryᵒᵖ} (x : NewS Y U) :
    (Sum.inr x : (St Y).obj U) ∈ (stSub B).obj U ↔ Subcomplex.range x.1.a ≤ B := Iff.rfl

lemma stSub_mono {B B' : Y.Subcomplex} (h : B ≤ B') : stSub B ≤ stSub B' := by
  rintro U (y | x) hx
  · exact h _ hx
  · exact le_trans hx h

/-- **One stage preserves binary intersections.** -/
lemma stSub_inf (B₁ B₂ : Y.Subcomplex) : stSub (B₁ ⊓ B₂) = stSub B₁ ⊓ stSub B₂ := by
  ext U (y | x)
  · exact Iff.rfl
  · change Subcomplex.range x.1.a ≤ B₁ ⊓ B₂ ↔ Subcomplex.range x.1.a ≤ B₁ ∧ Subcomplex.range x.1.a ≤ B₂
    exact le_inf_iff

/-- **One stage preserves directed unions.** -/
lemma stSub_iSup {ι : Type*} [Nonempty ι] (B : ι → Y.Subcomplex) (hB : Directed (· ≤ ·) B) :
    stSub (⨆ k, B k) = ⨆ k, stSub (B k) := by
  ext U (y | x)
  · exact (mem_iSup_obj B y).trans (mem_iSup_obj (fun k => stSub (B k)) (Sum.inl y : (St Y).obj U)).symm
  · refine Iff.trans ?_ (mem_iSup_obj (fun k => stSub (B k)) (Sum.inr x : (St Y).obj U)).symm
    change Subcomplex.range x.1.a ≤ ⨆ k, B k ↔ ∃ k, Subcomplex.range x.1.a ≤ B k
    constructor
    · intro h
      exact range_le_of_directed x.1.a B hB h
    · rintro ⟨k, hk⟩
      exact le_trans hk (le_iSup B k)

/-- **The image of a stage map along a monomorphism.** -/
lemma range_stF {Y' : SSet.{u}} (g : Y' ⟶ Y) [Mono g] : Subcomplex.range (stF g) = stSub (Subcomplex.range g) := by
  ext U (y | ⟨l, t, ht⟩)
  · constructor
    · rintro ⟨(y' | x'), hy'⟩
      · exact ⟨y', Sum.inl_injective hy'⟩
      · exact absurd hy' Sum.inr_ne_inl
    · rintro ⟨y', rfl⟩
      exact ⟨Sum.inl y', rfl⟩
  · constructor
    · rintro ⟨(y' | ⟨l', t', ht'⟩), hy'⟩
      · exact absurd hy' Sum.inl_ne_inr
      · obtain ⟨rfl⟩ := Sum.inr_injective hy'
        change Subcomplex.range (l'.a ≫ g) ≤ _
        rintro V _ ⟨s, rfl⟩
        exact ⟨_, rfl⟩
    · intro h
      have h' : Subcomplex.range l.a ≤ Subcomplex.range g := h
      let a' : (Λ[l.n + 1, l.i] : SSet.{u}) ⟶ Y' := Subcomplex.lift l.a h' ≫ inv (Subcomplex.toRange g)
      have ha' : a' ≫ g = l.a := by
        simp only [a', Category.assoc]
        change _ ≫ inv _ ≫ (Subcomplex.toRange g ≫ (Subcomplex.range g).ι) = _
        rw [IsIso.inv_hom_id_assoc, Subcomplex.lift_ι]
      refine ⟨Sum.inr ⟨⟨l.n, l.i, a'⟩, t, ht⟩, ?_⟩
      obtain ⟨n, i, a⟩ := l
      change (Sum.inr ⟨⟨n, i, a' ≫ g⟩, t, ht⟩ : (St Y).obj U) = Sum.inr ⟨⟨n, i, a⟩, t, ht⟩
      rw [ha']

/-- **A stage map along a monomorphism is a monomorphism.** -/
instance stF_mono {Y' : SSet.{u}} (g : Y' ⟶ Y) [Mono g] : Mono (stF g) := by
  rw [NatTrans.mono_iff_mono_app]
  intro U
  rw [mono_iff_injective]
  have hg : Function.Injective (g.app U) := (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app g).1 inferInstance U)
  rintro (y | ⟨l, t, ht⟩) (y' | ⟨l', t', ht'⟩) h
  · exact congrArg Sum.inl (hg (Sum.inl_injective h))
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · have h' := Sum.inr_injective h
    obtain ⟨hl, htt⟩ := Sigma.mk.inj_iff.1 h'
    obtain ⟨n, i, a⟩ := l
    obtain ⟨n', i', a'⟩ := l'
    simp only [Lab.map, Lab.mk.injEq] at hl
    obtain ⟨rfl, hi, ha⟩ := hl
    rw [heq_eq_eq] at hi
    subst hi
    rw [heq_eq_eq, cancel_mono] at ha
    subst ha
    have := congrArg Subtype.val (eq_of_heq htt)
    simp only at this
    subst this
    rfl

end KanFill

end StableAdams.SectionedFibrationClassification
