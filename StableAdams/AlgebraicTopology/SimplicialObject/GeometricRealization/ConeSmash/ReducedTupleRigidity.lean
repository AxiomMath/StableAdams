module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.GeneratorReduction
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.MappingConeNormalForm
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.ForwardInjective
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rigidity of reduced cone tuples, basepoint coordinates allowed

For a family of cone points `y : ∀ j, C(fⱼ)_q` over **any** index type (possibly empty) and a
simplex point `t`, `IsRed y t` asks for positive weights and that every positive vertex is the
threshold of an interval coordinate; basepoint coordinates are allowed.

* `isRed_collapse`: the collapse of a face onto the support is reduced;
* **`rigidF`**: two reduced tuples with coordinatewise equal interval images
  `fwd(yⱼ, t) = fwd(y'ⱼ, t')` are equal as generators (same degree, tuple and weights).
-/

noncomputable section

open CategoryTheory Opposite Topology StableAdams.ArithmeticFractureSquare.CompactTest unitInterval

universe u

namespace StableAdams.SimplicialSpaceRealization

variable {ι : Type} {U A : ι → Type u} [∀ j, TopologicalSpace (U j)]
  [∀ j, TopologicalSpace (A j)] {f : ∀ j, C(U j, A j)}

/-- Reduced tuples (basepoint coordinates allowed). -/
structure IsRed {s : SimplexCategory} (x : ∀ j, CP (U := U) (A := A) j s) (t : Δ.{u} s) : Prop where
  pos : ∀ i, 0 < coord t i
  jumps : ∀ v : Fin (s.len + 1), v ≠ 0 → ∃ j a u, x j = Sum.inr (Sum.inr (a, u)) ∧ thr a.1 = v

theorem isRed_collapse {s : SimplexCategory} (x : ∀ j, CP (U := U) (A := A) j s) (t : Δ.{u} s)
    (hpos : ∀ i, 0 < coord t i) : IsRed (collapsePt x) (simplexMap (collapse x) t) where
  pos v := by
    obtain ⟨i, hi⟩ := collapse_surjective x v
    rw [coord_simplexMap]
    exact lt_of_lt_of_le (hpos i) (Finset.single_le_sum (f := fun i => coord t i)
      (fun i _ => coord_nonneg t i) (by simpa using hi))
  jumps v hv := by
    have hv' : (v : ℕ) ≠ 0 := fun h => hv (Fin.ext h)
    obtain ⟨k, hk, hkv⟩ := exists_mem_cnt_eq (thrSet x) (zero_notMem_thrSet x)
      (Nat.one_le_iff_ne_zero.2 hv') (Nat.lt_succ_iff.1 v.2)
    obtain ⟨j, a, u, hj, rfl⟩ := mem_thrSet.1 hk
    have key : ∀ (p : CP (U := U) (A := A) j s) (hp : ∀ a' u', p = Sum.inr (Sum.inr (a', u')) →
        thr a'.1 ∈ thrSet x), p = Sum.inr (Sum.inr (a, u)) →
        ∃ L : Lab (SimplexCategory.mk (thrSet x).card), collapseOne x p hp = Sum.inr (Sum.inr (L, u)) ∧
          L.1 = thrLab (collapse x (thr a.1)) := by
      intro p hp h
      subst h
      exact ⟨_, rfl, rfl⟩
    obtain ⟨L, hL, hLv⟩ := key (x j) _ hj
    refine ⟨j, L, u, hL, ?_⟩
    rw [hLv, thr_thrLab]
    · exact Fin.ext (by rw [collapse_apply, hkv])
    · intro h
      have := congrArg Fin.val h
      rw [collapse_apply, hkv] at this
      exact hv' this

theorem collapsePt_eq_inl_iff {s : SimplexCategory} (x : ∀ j, CP (U := U) (A := A) j s) (j : ι) :
    collapsePt x j = Sum.inl () ↔ x j = Sum.inl () := by
  constructor
  · intro h
    by_contra h'
    exact collapseOne_ne_inl x (x j) _ h' h
  · intro h
    have key : ∀ (p : CP (U := U) (A := A) j s) (hp : ∀ a' u', p = Sum.inr (Sum.inr (a', u')) →
        thr a'.1 ∈ thrSet x), p = Sum.inl () → collapseOne x p hp = Sum.inl () := by
      intro p hp h
      subst h
      rfl
    exact key (x j) _ h

theorem fwdFun_ne_baseF {s : SimplexCategory} (j : ι) (p : CP (U := U) (A := A) j s)
    (t : Δ.{u} s) (hp : p ≠ Sum.inl ()) (hpos : ∀ i, 0 < coord t i) :
    fwdFun (f j) s (p, t) ≠ mcBase := by
  rcases p with _ | a | ⟨a, u⟩
  · exact absurd rfl hp
  · exact (mcBase_ne_mcA a).symm
  · exact (mcBase_ne_mcU (tau_interior t hpos a).1 (tau_interior t hpos a).2).symm

theorem fwdFun_eq_base_iff {s : SimplexCategory} (j : ι) (p : CP (U := U) (A := A) j s)
    (t : Δ.{u} s) (hpos : ∀ i, 0 < coord t i) :
    fwdFun (f j) s (p, t) = mcBase ↔ p = Sum.inl () := by
  constructor
  · intro h; by_contra hp; exact fwdFun_ne_baseF j p t hp hpos h
  · rintro rfl; rfl

theorem thrSet_of_isRed {s : SimplexCategory} {y : ∀ j, CP (U := U) (A := A) j s}
    {t : Δ.{u} s} (hr : IsRed y t) : thrSet y = Finset.univ.erase 0 := by
  ext k
  rw [mem_thrSet, Finset.mem_erase]
  constructor
  · rintro ⟨j, a, u, -, rfl⟩
    exact ⟨thr_ne_zero a.1 a.2, Finset.mem_univ _⟩
  · rintro ⟨hk, -⟩
    exact hr.jumps k hk

/-- The value set of a tuple. -/
def valSetF {s : SimplexCategory} (y : ∀ j, CP (U := U) (A := A) j s) (t : Δ.{u} s) : Finset ℝ :=
  (thrSet y).image (tail t)

theorem card_valSetF {s : SimplexCategory} {y : ∀ j, CP (U := U) (A := A) j s} {t : Δ.{u} s}
    (hr : IsRed y t) : (valSetF y t).card = s.len := by
  have hinj : Function.Injective (tail t) :=
    (show StrictAnti (tail t) from fun a b h => tail_strictAnti t hr.pos h).injective
  rw [valSetF, thrSet_of_isRed hr, Finset.card_image_of_injective _ hinj,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  simp

theorem mem_valSetF_iff {q : SimplexCategory} {y : ∀ j, CP (U := U) (A := A) j q} {t : Δ.{u} q}
    (r : ℝ) : r ∈ valSetF y t ↔ ∃ j L u, y j = Sum.inr (Sum.inr (L, u)) ∧ (tau L.1 t : ℝ) = r := by
  simp only [valSetF, Finset.mem_image, mem_thrSet]
  constructor
  · rintro ⟨k, ⟨j, L, u, hj, rfl⟩, rfl⟩
    exact ⟨j, L, u, hj, tau_eq_tail L.1 L.2 t⟩
  · rintro ⟨j, L, u, hj, rfl⟩
    exact ⟨thr L.1, ⟨j, L, u, hj, rfl⟩, (tau_eq_tail L.1 L.2 t).symm⟩

theorem coord_matchF {q q' : SimplexCategory} {y : ∀ j, CP (U := U) (A := A) j q} {t : Δ.{u} q}
    {y' : ∀ j, CP (U := U) (A := A) j q'} {t' : Δ.{u} q'} (hr : IsRed y t)
    (hr' : IsRed y' t') (j : ι)
    (h : fwdFun (f j) q (y j, t) = fwdFun (f j) q' (y' j, t')) :
    (y j = Sum.inl () ∧ y' j = Sum.inl ()) ∨
    (∃ a, y j = Sum.inr (Sum.inl a) ∧ y' j = Sum.inr (Sum.inl a)) ∨
      ∃ L u L', y j = Sum.inr (Sum.inr (L, u)) ∧ y' j = Sum.inr (Sum.inr (L', u)) ∧
        tau L.1 t = tau L'.1 t' := by
  by_cases hb : y j = Sum.inl ()
  · refine Or.inl ⟨hb, ?_⟩
    rw [← fwdFun_eq_base_iff (f := f) j _ t' hr'.pos, ← h, hb]; rfl
  have hb' : y' j ≠ Sum.inl () := by
    intro hb'
    apply hb
    rw [← fwdFun_eq_base_iff (f := f) j _ t hr.pos, h, hb']; rfl
  right
  rcases hyj : y j with ⟨⟨⟩⟩ | a | ⟨L, u⟩ <;> rcases hyj' : y' j with ⟨⟨⟩⟩ | a' | ⟨L', u'⟩ <;>
    rw [hyj, hyj'] at h
  all_goals first | exact absurd hyj hb | exact absurd hyj' hb' | skip
  · exact Or.inl ⟨a, rfl, by rw [mcA_injective h]⟩
  · exact absurd h (mcA_ne_mcU (tau_interior t' hr'.pos L').1 (tau_interior t' hr'.pos L').2)
  · exact absurd h.symm (mcA_ne_mcU (tau_interior t hr.pos L).1 (tau_interior t hr.pos L).2)
  · obtain ⟨rfl, hτ⟩ := mcU_eq_mcU (tau_interior t hr.pos L).1 (tau_interior t hr.pos L).2
      (tau_interior t' hr'.pos L').1 (tau_interior t' hr'.pos L').2 h
    exact Or.inr ⟨L, u, L', rfl, rfl, hτ⟩

/-- **Rigidity of reduced tuples**: equal coordinatewise images force equal generators. -/
theorem rigidF {q q' : SimplexCategory} {y : ∀ j, CP (U := U) (A := A) j q} {t : Δ.{u} q}
    {y' : ∀ j, CP (U := U) (A := A) j q'} {t' : Δ.{u} q'} (hr : IsRed y t)
    (hr' : IsRed y' t') (h : ∀ j, fwdFun (f j) q (y j, t) = fwdFun (f j) q' (y' j, t')) :
    (⟨q, y, t⟩ : Σ q : SimplexCategory, (∀ j, CP (U := U) (A := A) j q) × Δ.{u} q) = ⟨q', y', t'⟩ := by
  classical
  have hm := fun j => coord_matchF hr hr' j (h j)
  have hV : valSetF y t = valSetF y' t' := by
    ext r
    rw [mem_valSetF_iff, mem_valSetF_iff]
    constructor
    · rintro ⟨j, L, u, hj, rfl⟩
      rcases hm j with ⟨ha, -⟩ | ⟨a, ha, -⟩ | ⟨L₁, u₁, L', h1, h2, hτ⟩
      · rw [hj] at ha; cases ha
      · rw [hj] at ha; cases ha
      · rw [hj] at h1
        obtain ⟨rfl, rfl⟩ : L = L₁ ∧ u = u₁ := by cases h1; exact ⟨rfl, rfl⟩
        exact ⟨j, L', u, h2, by rw [hτ]⟩
    · rintro ⟨j, L', u, hj, rfl⟩
      rcases hm j with ⟨-, ha⟩ | ⟨a, -, ha⟩ | ⟨L, u₁, L₁, h1, h2, hτ⟩
      · rw [hj] at ha; cases ha
      · rw [hj] at ha; cases ha
      · rw [hj] at h2
        obtain ⟨rfl, rfl⟩ : L' = L₁ ∧ u = u₁ := by cases h2; exact ⟨rfl, rfl⟩
        exact ⟨j, L, u, h1, by rw [hτ]⟩
  have hlen : q.len = q'.len := by rw [← card_valSetF hr, ← card_valSetF hr', hV]
  obtain rfl : q = q' := SimplexCategory.ext hlen
  have hF : StrictAnti fun k : Fin q.len => tail t k.succ := fun a b hab =>
    tail_strictAnti t hr.pos (Fin.succ_lt_succ_iff.2 hab)
  have hG : StrictAnti fun k : Fin q.len => tail t' k.succ := fun a b hab =>
    tail_strictAnti t' hr'.pos (Fin.succ_lt_succ_iff.2 hab)
  have himg : Finset.univ.image (fun k : Fin q.len => tail t k.succ) =
      Finset.univ.image (fun k : Fin q.len => tail t' k.succ) := by
    rw [image_tail_succ, image_tail_succ]
    have e1 := hV
    rw [valSetF, valSetF, thrSet_of_isRed hr, thrSet_of_isRed hr'] at e1
    exact e1
  have hFG := strictAnti_eq_of_image_eq hF hG himg
  have htail : ∀ k : Fin (q.len + 1), tail t k = tail t' k := by
    intro k
    by_cases hk : k = 0
    · rw [hk, tail_zero, tail_zero]
    · obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.2 hk
      exact congrFun hFG k'
  have hinj : Function.Injective (tail t) :=
    (show StrictAnti (tail t) from fun a b h => tail_strictAnti t hr.pos h).injective
  have ht : t = t' := by
    apply Δ_ext
    intro i
    by_cases hi : (i : ℕ) < q.len
    · rw [← tail_sub_tail_succ t i hi, ← tail_sub_tail_succ t' i hi, htail, htail]
    · have : i = Fin.last q.len := Fin.ext (by simp only [Fin.val_last]; have := i.2; omega)
      rw [this, ← tail_last, ← tail_last, htail]
  subst ht
  have hy : y = y' := by
    funext j
    rcases hm j with ⟨ha, ha'⟩ | ⟨a, ha, ha'⟩ | ⟨L, u, L', h1, h2, hτ⟩
    · rw [ha, ha']
    · rw [ha, ha']
    · rw [h1, h2]
      have hthr : thr L.1 = thr L'.1 := by
        apply hinj
        rw [← tau_eq_tail L.1 L.2 t, ← tau_eq_tail L'.1 L'.2 t, hτ]
      have : L = L' := Subtype.ext (by rw [eq_thrLab L.1 L.2, eq_thrLab L'.1 L'.2, hthr])
      rw [this]
  rw [hy]

end StableAdams.SimplicialSpaceRealization
