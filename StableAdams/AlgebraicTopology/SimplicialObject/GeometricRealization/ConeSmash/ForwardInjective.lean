module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.GeneratorReduction
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.MappingConeNormalForm
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Reduction and rigidity: injectivity of the forward comparison

* `mk_eq_base`: generators with a basepoint coordinate are the basepoint class `baseQ`;
* `reduce`: every generator is `baseQ` or a reduced generator;
* **`rigid`**: reduced generators with the same forward image are equal;
* **`smashFwd_injective`**.
-/

noncomputable section

open CategoryTheory Opposite Topology StableAdams.ArithmeticFractureSquare.CompactTest unitInterval

universe u

namespace StableAdams.SimplicialSpaceRealization

variable {ι : Type} [Nonempty ι] {U A : ι → Type u} [∀ j, TopologicalSpace (U j)]
  [∀ j, TopologicalSpace (A j)] (f : ∀ j, C(U j, A j))

/-- The basepoint class. -/
def baseQ : Q (coneSmash f) :=
  mk (Z := coneSmash f) (SimplexCategory.mk 0) (smashBase _ _) pt0

theorem mk_base (s : SimplexCategory) (t : Δ.{u} s) :
    mk (Z := coneSmash f) s (smashBase _ _) t = baseQ f := by
  have := mk_rel (Z := coneSmash f) (SimplexCategory.const s (SimplexCategory.mk 0) 0)
    (smashBase _ _) t
  rw [show simplexMap (SimplexCategory.const s (SimplexCategory.mk 0) 0) t = pt0 from
    Subsingleton.elim _ _] at this
  exact this

theorem mk_eq_base (s : SimplexCategory) (x : ∀ j, CP (U := U) (A := A) j s) (t : Δ.{u} s)
    {j : ι} (hj : x j = Sum.inl ()) : mk (Z := coneSmash f) s (smashOf x) t = baseQ f := by
  rw [smashOf_of_mem (j := j) hj]
  exact mk_base f s t

/-- **Reduction.** -/
theorem reduce (s : SimplexCategory) (x : ∀ j, CP (U := U) (A := A) j s) (t : Δ.{u} s) :
    mk (Z := coneSmash f) s (smashOf x) t = baseQ f ∨
      ∃ (q : SimplexCategory) (y : ∀ j, CP (U := U) (A := A) j q) (t' : Δ.{u} q), IsReduced y t' ∧
        mk (Z := coneSmash f) s (smashOf x) t = mk (Z := coneSmash f) q (smashOf y) t' := by
  classical
  obtain ⟨s', δ, t', hδ, hpos⟩ := exists_face s t
  have h1 : mk (Z := coneSmash f) s (smashOf x) t =
      mk (Z := coneSmash f) s' (smashOf fun j => coneMapFun (f j) δ (x j)) t' := by
    have := mk_rel (Z := coneSmash f) δ (smashOf x) t'
    rw [hδ] at this
    exact this.symm
  rw [h1]
  set x' := fun j => coneMapFun (f j) δ (x j)
  by_cases hb : ∃ j, x' j = Sum.inl ()
  · obtain ⟨j, hj⟩ := hb
    exact Or.inl (mk_eq_base f s' x' t' hj)
  · push Not at hb
    refine Or.inr ⟨_, collapsePt x', simplexMap (collapse x') t', isReduced_collapse x' t' hb hpos, ?_⟩
    have h2 : x' = fun j => coneMapFun (f j) (collapse x') (collapsePt x' j) :=
      funext fun j => (coneMapFun_collapsePt f x' j).symm
    conv_lhs => rw [h2]
    exact mk_rel (Z := coneSmash f) (collapse x') (smashOf (collapsePt x')) t'

/-! ### Values of reduced generators -/

theorem tail_pos {s : SimplexCategory} (t : Δ.{u} s) (hpos : ∀ i, 0 < coord t i)
    (k : Fin (s.len + 1)) : 0 < tail t k :=
  lt_of_lt_of_le (hpos k) (Finset.single_le_sum (f := fun i => coord t i)
    (fun i _ => coord_nonneg t i) (by simp))

theorem tail_lt_one {s : SimplexCategory} (t : Δ.{u} s) (hpos : ∀ i, 0 < coord t i)
    {k : Fin (s.len + 1)} (hk : k ≠ 0) : tail t k < 1 := by
  rw [← tail_zero t]
  exact tail_strictAnti t hpos (Fin.pos_iff_ne_zero.2 hk)

theorem tau_interior {s : SimplexCategory} (t : Δ.{u} s) (hpos : ∀ i, 0 < coord t i) (a : Lab s) :
    tau a.1 t ≠ 0 ∧ tau a.1 t ≠ 1 := by
  have h := tau_eq_tail a.1 a.2 t
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · have := tail_pos t hpos (thr a.1)
    rw [← h, h0] at this; simp at this
  · have := tail_lt_one t hpos (thr_ne_zero a.1 a.2)
    rw [← h, h1] at this; simp at this

theorem fwdFun_ne_base {s : SimplexCategory} (j : ι) (p : CP (U := U) (A := A) j s)
    (t : Δ.{u} s) (hp : p ≠ Sum.inl ()) (hpos : ∀ i, 0 < coord t i) :
    fwdFun (f j) s (p, t) ≠ mcBase := by
  rcases p with _ | a | ⟨a, u⟩
  · exact absurd rfl hp
  · exact (mcBase_ne_mcA a).symm
  · exact (mcBase_ne_mcU (tau_interior t hpos a).1 (tau_interior t hpos a).2).symm

theorem thrSet_of_isReduced {s : SimplexCategory} {y : ∀ j, CP (U := U) (A := A) j s}
    {t : Δ.{u} s} (hr : IsReduced y t) : thrSet y = Finset.univ.erase 0 := by
  ext k
  rw [mem_thrSet, Finset.mem_erase]
  constructor
  · rintro ⟨j, a, u, -, rfl⟩
    exact ⟨thr_ne_zero a.1 a.2, Finset.mem_univ _⟩
  · rintro ⟨hk, -⟩
    exact hr.jumps k hk

/-- The value set of a generator. -/
def valSet {s : SimplexCategory} (y : ∀ j, CP (U := U) (A := A) j s) (t : Δ.{u} s) : Finset ℝ :=
  (thrSet y).image (tail t)

theorem card_valSet {s : SimplexCategory} {y : ∀ j, CP (U := U) (A := A) j s} {t : Δ.{u} s}
    (hr : IsReduced y t) : (valSet y t).card = s.len := by
  have hinj : Function.Injective (tail t) :=
    (show StrictAnti (tail t) from fun a b h => tail_strictAnti t hr.pos h).injective
  rw [valSet, thrSet_of_isReduced hr, Finset.card_image_of_injective _ hinj,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  simp

/-- Two strictly antitone functions with the same image are equal. -/
theorem strictAnti_eq_of_image_eq {m : ℕ} {F G : Fin m → ℝ} (hF : StrictAnti F) (hG : StrictAnti G)
    (h : Finset.univ.image F = Finset.univ.image G) : F = G := by
  classical
  have hc : (Finset.univ.image F).card = m := by
    rw [Finset.card_image_of_injective _ hF.injective]; simp
  have hFm : StrictMono (F ∘ Fin.rev) := fun a b hab => hF (Fin.rev_lt_rev.2 hab)
  have hGm : StrictMono (G ∘ Fin.rev) := fun a b hab => hG (Fin.rev_lt_rev.2 hab)
  have e1 := Finset.orderEmbOfFin_unique hc (f := F ∘ Fin.rev) (fun x => by simp) hFm
  have e2 := Finset.orderEmbOfFin_unique hc (f := G ∘ Fin.rev) (fun x => by rw [h]; simp) hGm
  funext i
  have := congrFun (e1.trans e2.symm) i.rev
  simpa using this

/-! ### Rigidity -/

section Rigidity

variable {f}

theorem coord_match {q q' : SimplexCategory} {y : ∀ j, CP (U := U) (A := A) j q} {t : Δ.{u} q}
    {y' : ∀ j, CP (U := U) (A := A) j q'} {t' : Δ.{u} q'} (hr : IsReduced y t)
    (hr' : IsReduced y' t') (j : ι)
    (h : fwdFun (f j) q (y j, t) = fwdFun (f j) q' (y' j, t')) :
    (∃ a, y j = Sum.inr (Sum.inl a) ∧ y' j = Sum.inr (Sum.inl a)) ∨
      ∃ L u L', y j = Sum.inr (Sum.inr (L, u)) ∧ y' j = Sum.inr (Sum.inr (L', u)) ∧
        tau L.1 t = tau L'.1 t' := by
  have hb := hr.noBase j
  have hb' := hr'.noBase j
  rcases hyj : y j with ⟨⟨⟩⟩ | a | ⟨L, u⟩ <;> rcases hyj' : y' j with ⟨⟨⟩⟩ | a' | ⟨L', u'⟩ <;>
    rw [hyj, hyj'] at h
  all_goals first | exact absurd hyj hb | exact absurd hyj' hb' | skip
  · exact Or.inl ⟨a, rfl, by rw [mcA_injective h]⟩
  · exact absurd h (mcA_ne_mcU (tau_interior t' hr'.pos L').1 (tau_interior t' hr'.pos L').2)
  · exact absurd h.symm (mcA_ne_mcU (tau_interior t hr.pos L).1 (tau_interior t hr.pos L).2)
  · obtain ⟨rfl, hτ⟩ := mcU_eq_mcU (tau_interior t hr.pos L).1 (tau_interior t hr.pos L).2
      (tau_interior t' hr'.pos L').1 (tau_interior t' hr'.pos L').2 h
    exact Or.inr ⟨L, u, L', rfl, rfl, hτ⟩

theorem mem_valSet_iff {q : SimplexCategory} {y : ∀ j, CP (U := U) (A := A) j q} {t : Δ.{u} q}
    (r : ℝ) : r ∈ valSet y t ↔ ∃ j L u, y j = Sum.inr (Sum.inr (L, u)) ∧ (tau L.1 t : ℝ) = r := by
  simp only [valSet, Finset.mem_image, mem_thrSet]
  constructor
  · rintro ⟨k, ⟨j, L, u, hj, rfl⟩, rfl⟩
    exact ⟨j, L, u, hj, tau_eq_tail L.1 L.2 t⟩
  · rintro ⟨j, L, u, hj, rfl⟩
    exact ⟨thr L.1, ⟨j, L, u, hj, rfl⟩, (tau_eq_tail L.1 L.2 t).symm⟩

theorem image_tail_succ {q : SimplexCategory} (t : Δ.{u} q) :
    Finset.univ.image (fun k : Fin q.len => tail t k.succ) = (Finset.univ.erase 0).image (tail t) := by
  ext r
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k.succ, ⟨Fin.succ_ne_zero k, trivial⟩, rfl⟩
  · rintro ⟨k, ⟨hk, -⟩, rfl⟩
    obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.2 hk
    exact ⟨k', rfl⟩

/-- **Rigidity of reduced generators.** -/
theorem rigid {q q' : SimplexCategory} {y : ∀ j, CP (U := U) (A := A) j q} {t : Δ.{u} q}
    {y' : ∀ j, CP (U := U) (A := A) j q'} {t' : Δ.{u} q'} (hr : IsReduced y t)
    (hr' : IsReduced y' t') (h : ∀ j, fwdFun (f j) q (y j, t) = fwdFun (f j) q' (y' j, t')) :
    mk (Z := coneSmash f) q (smashOf y) t = mk (Z := coneSmash f) q' (smashOf y') t' := by
  classical
  have hm := fun j => coord_match hr hr' j (h j)
  -- equal value sets
  have hV : valSet y t = valSet y' t' := by
    ext r
    rw [mem_valSet_iff, mem_valSet_iff]
    constructor
    · rintro ⟨j, L, u, hj, rfl⟩
      rcases hm j with ⟨a, ha, -⟩ | ⟨L₁, u₁, L', h1, h2, hτ⟩
      · rw [hj] at ha; cases ha
      · rw [hj] at h1
        obtain ⟨rfl, rfl⟩ : L = L₁ ∧ u = u₁ := by cases h1; exact ⟨rfl, rfl⟩
        exact ⟨j, L', u, h2, by rw [hτ]⟩
    · rintro ⟨j, L', u, hj, rfl⟩
      rcases hm j with ⟨a, -, ha⟩ | ⟨L, u₁, L₁, h1, h2, hτ⟩
      · rw [hj] at ha; cases ha
      · rw [hj] at h2
        obtain ⟨rfl, rfl⟩ : L' = L₁ ∧ u = u₁ := by cases h2; exact ⟨rfl, rfl⟩
        exact ⟨j, L, u, h1, by rw [hτ]⟩
  -- equal degrees
  have hlen : q.len = q'.len := by rw [← card_valSet hr, ← card_valSet hr', hV]
  obtain rfl : q = q' := SimplexCategory.ext hlen
  -- equal tails
  have hF : StrictAnti fun k : Fin q.len => tail t k.succ := fun a b hab =>
    tail_strictAnti t hr.pos (Fin.succ_lt_succ_iff.2 hab)
  have hG : StrictAnti fun k : Fin q.len => tail t' k.succ := fun a b hab =>
    tail_strictAnti t' hr'.pos (Fin.succ_lt_succ_iff.2 hab)
  have himg : Finset.univ.image (fun k : Fin q.len => tail t k.succ) =
      Finset.univ.image (fun k : Fin q.len => tail t' k.succ) := by
    rw [image_tail_succ, image_tail_succ]
    have e1 := hV
    rw [valSet, valSet, thrSet_of_isReduced hr, thrSet_of_isReduced hr'] at e1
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
  -- equal weights
  have ht : t = t' := by
    apply Δ_ext
    intro i
    by_cases hi : (i : ℕ) < q.len
    · rw [← tail_sub_tail_succ t i hi, ← tail_sub_tail_succ t' i hi, htail, htail]
    · have : i = Fin.last q.len := Fin.ext (by simp only [Fin.val_last]; have := i.2; omega)
      rw [this, ← tail_last, ← tail_last, htail]
  subst ht
  -- equal coordinates
  have hy : y = y' := by
    funext j
    rcases hm j with ⟨a, ha, ha'⟩ | ⟨L, u, L', h1, h2, hτ⟩
    · rw [ha, ha']
    · rw [h1, h2]
      have hthr : thr L.1 = thr L'.1 := by
        apply hinj
        rw [← tau_eq_tail L.1 L.2 t, ← tau_eq_tail L'.1 L'.2 t, hτ]
      have : L = L' := Subtype.ext (by rw [eq_thrLab L.1 L.2, eq_thrLab L'.1 L'.2, hthr])
      rw [this]
  rw [hy]

end Rigidity

/-! ### Injectivity of the forward map -/

theorem smashFwd_baseQ : smashFwd f (baseQ f) = smashBase _ _ := rfl

theorem smashFwd_reduced_ne_base {q : SimplexCategory} {y : ∀ j, CP (U := U) (A := A) j q}
    {t : Δ.{u} q} (hr : IsReduced y t) :
    smashFwd f (mk (Z := coneSmash f) q (smashOf y) t) ≠ smashBase _ _ := by
  rw [smashFwd_mk, Ne, smashOf_eq_base_iff]
  rintro ⟨j, hj⟩
  exact fwdFun_ne_base f j (y j) t (hr.noBase j) hr.pos hj

/-- **The forward comparison is injective.** -/
theorem smashFwd_injective : Function.Injective (smashFwd f) := by
  intro p p' hpp'
  obtain ⟨s, d, t, rfl⟩ := mk_surjective p
  obtain ⟨s', d', t', rfl⟩ := mk_surjective p'
  obtain ⟨x, rfl⟩ := smashOf_surjective d
  obtain ⟨x', rfl⟩ := smashOf_surjective d'
  rcases reduce f s x t with h1 | ⟨q, y, ty, hr, h1⟩ <;>
    rcases reduce f s' x' t' with h2 | ⟨q', y', ty', hr', h2⟩
  · exact h1.trans h2.symm
  · rw [h1, h2, smashFwd_baseQ] at hpp'
    exact absurd hpp'.symm (smashFwd_reduced_ne_base f hr')
  · rw [h1, h2, smashFwd_baseQ] at hpp'
    exact absurd hpp' (smashFwd_reduced_ne_base f hr)
  · rw [h1, h2]
    rw [h1, h2, smashFwd_mk, smashFwd_mk, smashOf_eq_iff] at hpp'
    rcases hpp' with hpp' | ⟨⟨j, hj⟩, -⟩
    · exact rigid hr hr' fun j => congrFun hpp' j
    · exact absurd hj (fwdFun_ne_base f j (y j) ty (hr.noBase j) hr.pos)

end StableAdams.SimplicialSpaceRealization
