module

public import StableAdams.Topology.Covering.PuncturedPlane.SlitPlane
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.FieldCohomology
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SmallSimplices.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.SingularHomology.MayerVietoris.CohomologyVanishing
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SmallSimplices.CechDescent
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Singular simplices in an open set, and the cohomology of punctured planes

* `inclU`, `range_inclU`: the singular simplices of `T` lying in `U ⊆ T` are the image of `Sing U`, i.e. the
  small-simplex subcomplex `smallSub {U}`; **`singSubIso`**: `Sing U ≅ smallSub {U}`;
* `smallSub_pair`, `smallSub_inf`: `smallSub {U, V} = smallSub {U} ⊔ smallSub {V}`, and the intersection is
  `smallSub {U ∩ V}`;
* **`constCoh_pair_eq_zero`**: if `T = U ∪ V` with `U`, `V` open, `H^{m+1}(U) = H^{m+1}(V) = 0` and
  `H^m(U ∩ V) = 0`, then `H^{m+1}(T) = 0` in `ConstCoh` (small-simplex theorem `isWeak_smallSub` and
  `constCoh_sup_eq_zero`).
-/

noncomputable section

open CategoryTheory Limits Simplicial Set Topology StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SmallSimplices

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {T : TopCat.{0}} (U : Set T)

/-- The inclusion of a subset. -/
def inclU : TopCat.of U ⟶ T := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

instance mono_singInclU : Mono (TopCat.toSSet.map (inclU U)) := by
  have : ∀ n, Mono ((TopCat.toSSet.map (inclU U)).app n) := fun n =>
    (CategoryTheory.mono_iff_injective _).2 fun σ τ h => by
      apply ((TopCat.of U).toSSetObjEquiv n).injective
      ext x
      have := congrArg (fun s => T.toSSetObjEquiv n s x) h
      exact this
  exact NatTrans.mono_of_mono_app _

lemma mem_range_inclU_iff {n : SimplexCategoryᵒᵖ} (σ : (TopCat.toSSet.obj T).obj n) :
    σ ∈ (SSet.Subcomplex.range (TopCat.toSSet.map (inclU U))).obj n ↔ ∀ x, T.toSSetObjEquiv n σ x ∈ U := by
  constructor
  · rintro ⟨τ, rfl⟩ x
    exact ((TopCat.of U).toSSetObjEquiv n τ x).2
  · intro h
    let g : C(Convexity.StdSimplex ℝ (Fin (n.unop.len + 1)), TopCat.of U) :=
      ⟨fun x => ⟨T.toSSetObjEquiv n σ x, h x⟩, (T.toSSetObjEquiv n σ).continuous.subtype_mk _⟩
    refine ⟨((TopCat.of U).toSSetObjEquiv n).symm g, ?_⟩
    apply (T.toSSetObjEquiv n).injective
    ext x
    show (((TopCat.of U).toSSetObjEquiv n (((TopCat.of U).toSSetObjEquiv n).symm g)) x : T) = _
    rw [Equiv.apply_symm_apply]
    rfl

/-- **The singular simplices in `U` are the image of `Sing U`.** -/
theorem range_inclU : SSet.Subcomplex.range (TopCat.toSSet.map (inclU U)) = smallSub ({U} : Set (Set T)) := by
  ext n σ
  rw [mem_range_inclU_iff]
  constructor
  · intro h; exact ⟨U, rfl, h⟩
  · rintro ⟨V, hV, h⟩; rw [Set.mem_singleton_iff] at hV; subst hV; exact h

/-- **`Sing U ≅ smallSub {U}`.** -/
def singSubIso : TopCat.toSSet.obj (TopCat.of U) ≅ (smallSub ({U} : Set (Set T)) : SSet.{0}) :=
  asIso (SSet.Subcomplex.toRange (TopCat.toSSet.map (inclU U))) ≪≫ SSet.Subcomplex.eqToIso (range_inclU U)

variable {k : Type} [Field k]

/-- Cohomology vanishing transfers from `Sing U` to `smallSub {U}`. -/
theorem constCoh_smallSub_eq_zero {m : ℕ}
    (h : ∀ c : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of U)) m, c = 0) :
    ∀ c : ConstCoh.H k (smallSub ({U} : Set (Set T)) : SSet.{0}) m, c = 0 := fun c =>
  (ConstCoh.Hmap_bijective_of_isIso k (singSubIso U).hom m).1 (by rw [h (ConstCoh.Hmap k _ m c), map_zero])

lemma smallSub_pair (V : Set T) :
    smallSub ({U, V} : Set (Set T)) = smallSub ({U} : Set (Set T)) ⊔ smallSub ({V} : Set (Set T)) := by
  ext n σ
  constructor
  · rintro ⟨W, hW, h⟩
    rcases hW with rfl | rfl
    · exact Or.inl ⟨W, rfl, h⟩
    · exact Or.inr ⟨W, rfl, h⟩
  · rintro (⟨W, hW, h⟩ | ⟨W, hW, h⟩)
    · rw [Set.mem_singleton_iff] at hW; subst hW; exact ⟨W, Or.inl rfl, h⟩
    · rw [Set.mem_singleton_iff] at hW; subst hW; exact ⟨W, Or.inr rfl, h⟩

lemma smallSub_inf (V : Set T) :
    smallSub ({U} : Set (Set T)) ⊓ smallSub ({V} : Set (Set T)) = smallSub ({U ∩ V} : Set (Set T)) := by
  ext n σ
  constructor
  · rintro ⟨⟨W, hW, h⟩, ⟨W', hW', h'⟩⟩
    rw [Set.mem_singleton_iff] at hW hW'; subst hW; subst hW'
    exact ⟨_, rfl, fun x => ⟨h x, h' x⟩⟩
  · rintro ⟨W, hW, h⟩
    rw [Set.mem_singleton_iff] at hW; subst hW
    exact ⟨⟨U, rfl, fun x => (h x).1⟩, ⟨V, rfl, fun x => (h x).2⟩⟩

/-- **Mayer–Vietoris vanishing for a two-set open cover of a space.** -/
theorem constCoh_pair_eq_zero (V : Set T) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (m : ℕ)
    (h1 : ∀ c : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of U)) (m + 1), c = 0)
    (h2 : ∀ c : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of V)) (m + 1), c = 0)
    (h3 : ∀ c : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of (U ∩ V : Set T))) m, c = 0) :
    ∀ c : ConstCoh.H k (TopCat.toSSet.obj T) (m + 1), c = 0 := by
  intro c
  have hw := isWeak_smallSub T ({U, V} : Set (Set T)) (by
    rintro W (rfl | rfl); exacts [hU, hV]) (by
    rw [sUnion_insert, sUnion_singleton, hUV])
  have hsup : ∀ c : ConstCoh.H k (smallSub ({U, V} : Set (Set T)) : SSet.{0}) (m + 1), c = 0 := by
    rw [smallSub_pair]
    refine constCoh_sup_eq_zero _ _ m (constCoh_smallSub_eq_zero U h1) (constCoh_smallSub_eq_zero V h2) ?_
    rw [smallSub_inf]
    exact constCoh_smallSub_eq_zero (U ∩ V) h3
  exact (ConstCoh.Hmap_bijective_of_isWeakEquivalence k _ hw (m + 1)).1
    (by rw [hsup (ConstCoh.Hmap k _ _ c), map_zero])

/-! ### Punctured planes -/

section punctured

variable {n : ℕ} (a : Fin n → ℂ)

/-- The punctured plane `ℂ ∖ {aⱼ}`. -/
abbrev Punct : Set ℂ := {z | ∀ j, z ≠ a j}

lemma ne_of_mem_slitDown {z : ℂ} (hz : z ∈ slitDown a) (j : Fin n) : z ≠ a j := by
  rintro rfl; exact hz j ⟨rfl, le_rfl⟩

lemma ne_of_mem_slitUp {z : ℂ} (hz : z ∈ slitUp a) (j : Fin n) : z ≠ a j := by
  rintro rfl; exact hz j ⟨rfl, le_rfl⟩

/-- The side pattern of a point with respect to the vertical lines. -/
def sidePat (z : ℂ) : Fin n → Bool := fun j => decide ((a j).re < z.re)

lemma sidePat_segment {z w u : ℂ} (h : sidePat a z = sidePat a w) (hu : u ∈ segment ℝ z w) :
    sidePat a u = sidePat a z := by
  funext j
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hu
  have hj := congrFun h j
  simp only [sidePat, decide_eq_decide] at hj ⊢
  have hre : (s • z + t • w).re = s * z.re + t * w.re := by
    simp [Complex.add_re, Complex.real_smul]
  rw [hre]
  have e3 : s * (a j).re + t * (a j).re = (a j).re := by rw [← add_mul, hst, one_mul]
  constructor
  · intro hu
    by_contra hz
    have hw : ¬ (a j).re < w.re := fun hw => hz (hj.2 hw)
    push Not at hz hw
    have h1 := mul_le_mul_of_nonneg_left hz hs
    have h2 := mul_le_mul_of_nonneg_left hw ht
    linarith
  · intro hz
    have hw := hj.1 hz
    have h2 := mul_le_mul_of_nonneg_left hw.le ht
    rcases eq_or_lt_of_le hs with h0 | h0
    · subst h0
      have : t = 1 := by linarith
      subst this; linarith
    · have h1 := mul_lt_mul_of_pos_left hz h0
      linarith

/-- The pieces of the intersection with a given side pattern are convex. -/
theorem convex_slitPiece (d : Fin n → Bool) :
    Convex ℝ (Set.ofPred fun z : ℂ => z ∈ slitDown a ∩ slitUp a ∧ sidePat a z = d) := by
  intro z hz w hw s t hs ht hst
  have hu : s • z + t • w ∈ segment ℝ z w := ⟨s, t, hs, ht, hst, rfl⟩
  have hz' := (mem_inter_slit z).1 hz.1
  have hw' := (mem_inter_slit w).1 hw.1
  have hside : ∀ j, z.re < (a j).re ↔ w.re < (a j).re := by
    intro j
    have hj := congrFun (hz.2.trans hw.2.symm) j
    simp only [sidePat, decide_eq_decide] at hj
    constructor
    · intro h
      rcases lt_or_gt_of_ne (hw' j) with h1 | h1
      · exact h1
      · exact absurd (hj.2 h1) (not_lt.2 h.le)
    · intro h
      rcases lt_or_gt_of_ne (hz' j) with h1 | h1
      · exact h1
      · exact absurd (hj.1 h1) (not_lt.2 h.le)
  refine ⟨segment_subset_inter_slit hz.1 hw.1 hside hu, ?_⟩
  rw [sidePat_segment a (hz.2.trans hw.2.symm) hu]
  exact hz.2

variable (k : Type) [Field k]

end punctured

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
