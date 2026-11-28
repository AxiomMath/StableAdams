module

public import StableAdams.Topology.FiberBundle.Join.FiniteRepresentative
public import StableAdams.Topology.FiberBundle.Join.WeakJoin
public import StableAdams.Topology.FiberBundle.Join.Milnor
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `E^J D ≃ₜ E^M D` for a discrete group `D`

Here `E^J D` is the weak topological join `EJ D`, and `E^M D` is
`StableAdams.ArithmeticFractureSquare.CircleJoin.EM D`, the local coordinate model of the
Milnor join with its face topology.

The coordinate rule: `t_{i,d}` is the weight at index `i` when the active label there is `d`
(`emF`, `toEM_mk_apply`). Continuity in both directions is tested on the defining pieces of the two
final topologies: on a piece `D^F × Δ^F` (`D^F` discrete) the forward map has fixed finite support
and continuous coordinates, and on a closed face `Δ^N → E^M D` the inverse is the chart of the
piece over `{0, …, N}`.
-/

open Set Topology MulOpposite
open scoped Classical

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.TopJoin

open StableAdams.ArithmeticFractureSquare.CircleJoin (EM)

variable {D : Type u}

/-! ### The coordinate rule on representatives -/

/-- `t_{i,d}` of a representative: its weight at `i` if `i` is in the support with label `d`. -/
def emF (p : Rep univ D) (k : ℕ × D) : ℝ :=
  if h : k.1 ∈ p.1.1 then (if p.2.1 ⟨k.1, h⟩ = k.2 then wt p k.1 else 0) else 0

theorem emF_nonneg (p : Rep univ D) (k : ℕ × D) : 0 ≤ emF p k := by
  unfold emF; split_ifs
  exacts [wt_nonneg p _, le_rfl, le_rfl]

theorem emF_of_ne_zero {p : Rep univ D} {i : ℕ} {d : D} (h : emF p (i, d) ≠ 0) :
    ∃ hi : i ∈ p.1.1, p.2.1 ⟨i, hi⟩ = d ∧ emF p (i, d) = wt p i := by
  unfold emF at h ⊢
  split_ifs at h ⊢ with h1 h2
  · exact ⟨h1, h2, rfl⟩
  · exact absurd rfl h
  · exact absurd rfl h

theorem emF_lab (p : Rep univ D) {i : ℕ} (hi : i ∈ p.1.1) : emF p (i, p.2.1 ⟨i, hi⟩) = wt p i := by
  unfold emF; rw [dite_eq_left hi, ite_eq_left rfl]

theorem emF_of_wt_eq_zero {p : Rep univ D} {i : ℕ} (hw : wt p i = 0) (d : D) : emF p (i, d) = 0 := by
  unfold emF; split_ifs <;> simp_all

theorem emF_eq_of_rel {p q : Rep univ D} (h : Rel p q) : emF p = emF q := by
  funext ⟨i, d⟩
  by_cases hp : 0 < wt p i
  · have hq : 0 < wt q i := by rwa [← h.1]
    have hip := mem_of_wt_pos p hp
    have hiq := mem_of_wt_pos q hq
    have hl := h.2 i hip hiq hp
    show emF p (i, d) = emF q (i, d)
    unfold emF
    rw [dite_eq_left hip, dite_eq_left hiq, hl, h.1]
  · have hw : wt p i = 0 := le_antisymm (not_lt.1 hp) (wt_nonneg p i)
    rw [emF_of_wt_eq_zero hw, emF_of_wt_eq_zero ((congrFun h.1 i).symm.trans hw)]

/-- The finite labelled support `{(i, g_i)}` of a representative. -/
def emSupp (p : Rep univ D) : Finset (ℕ × D) :=
  p.1.1.attach.image fun i : p.1.1 => ((i : ℕ), p.2.1 i)

theorem mem_emSupp_of_ne_zero {p : Rep univ D} {k : ℕ × D} (h : emF p k ≠ 0) : k ∈ emSupp p := by
  obtain ⟨i, d⟩ := k
  obtain ⟨hi, hd, -⟩ := emF_of_ne_zero h
  exact Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_attach _ _, by rw [hd]⟩

/-- The coordinates of a representative as a finite-support function. -/
def emFs (p : Rep univ D) : (ℕ × D) →₀ ℝ :=
  Finsupp.onFinset (emSupp p) (emF p) fun _ h => mem_emSupp_of_ne_zero h

@[simp] theorem emFs_apply (p : Rep univ D) (k : ℕ × D) : emFs p k = emF p k := rfl

theorem emFs_sum (p : Rep univ D) : (emFs p).sum (fun _ a => a) = 1 := by
  rw [emFs, Finsupp.onFinset_sum _ (fun _ => rfl), emSupp,
    Finset.sum_image (fun a _ b _ h => Subtype.ext (congrArg Prod.fst h))]
  rw [Finset.sum_congr rfl fun (i : p.1.1) _ => emF_lab p i.2]
  rw [Finset.sum_attach p.1.1 (fun i => wt p i), sum_wt]

theorem emFs_mem (p : Rep univ D) :
    (∀ k, 0 ≤ emFs p k) ∧ (emFs p).sum (fun _ a => a) = 1 ∧
      ∀ i d d', emFs p (i, d) ≠ 0 → emFs p (i, d') ≠ 0 → d = d' := by
  refine ⟨fun k => emF_nonneg p k, emFs_sum p, fun i d d' h h' => ?_⟩
  obtain ⟨hi, hd, -⟩ := emF_of_ne_zero h
  obtain ⟨hi', hd', -⟩ := emF_of_ne_zero h'
  exact hd.symm.trans hd'

/-- The point of `E^M D` of a representative. -/
def toEMRep (p : Rep univ D) : EM D := ⟨emFs p, emFs_mem p⟩

/-- **The coordinate map** `E^J D → E^M D`. -/
def toEM : EJ D → EM D :=
  Quot.lift toEMRep fun _ _ h => Subtype.ext (Finsupp.ext fun k => congrFun (emF_eq_of_rel h.rel) k)

@[simp] theorem toEM_mk_apply (p : Rep univ D) (k : ℕ × D) : (toEM (mk p)).1 k = emF p k := rfl

/-- On the `Fin`-indexed charts, `toEM` is the closed face. -/
theorem toEM_mk_finRep (N : ℕ) (ℓ : Fin (N + 1) → D) (x : stdSimplex ℝ (Fin (N + 1))) :
    toEM (mk (finRep N ℓ x)) = CircleJoin.face N ℓ x := by
  apply Subtype.ext
  ext ⟨i, d⟩
  rw [CircleJoin.face_val, CircleJoin.faceF_apply]
  show emF (finRep N ℓ x) (i, d) = _
  unfold emF
  by_cases h : i < N + 1
  · have hm : i ∈ (finRep N ℓ x).1.1 := Finset.mem_range.2 h
    rw [dite_eq_left hm, dite_eq_left h, wt_finRep, dite_eq_left h]
    rfl
  · rw [dite_eq_right (show i ∉ (finRep N ℓ x).1.1 from fun hm => h (Finset.mem_range.1 hm)),
      dite_eq_right h]

theorem toEM_injective : Function.Injective (toEM : EJ D → EM D) := by
  intro z w hzw
  obtain ⟨p, rfl⟩ := mk_surjective z
  obtain ⟨q, rfl⟩ := mk_surjective w
  have hc : ∀ k, emF p k = emF q k := fun k => congrArg (fun t : EM D => t.1 k) hzw
  -- positive weight at `i` in `p` forces the same weight and label in `q`
  have key : ∀ {p q : Rep univ D}, (∀ k, emF p k = emF q k) → ∀ i (hp : 0 < wt p i),
      ∃ hq : i ∈ q.1.1, q.2.1 ⟨i, hq⟩ = p.2.1 ⟨i, mem_of_wt_pos p hp⟩ ∧ wt q i = wt p i := by
    intro p q hc i hp
    have h1 := emF_lab p (mem_of_wt_pos p hp)
    have hne : emF q (i, p.2.1 ⟨i, mem_of_wt_pos p hp⟩) ≠ 0 := by
      rw [← hc, h1]; exact hp.ne'
    obtain ⟨hq, hl, hw⟩ := emF_of_ne_zero hne
    exact ⟨hq, hl, by rw [← hw, ← hc, h1]⟩
  refine mk_eq_mk_iff.2 ⟨funext fun i => ?_, fun i hp hq hw => ?_⟩
  · by_cases hp : 0 < wt p i
    · exact ((key hc i hp).2.2).symm
    · by_cases hq : 0 < wt q i
      · exact (key (fun k => (hc k).symm) i hq).2.2
      · exact (le_antisymm (not_lt.1 hp) (wt_nonneg p i)).trans
          (le_antisymm (not_lt.1 hq) (wt_nonneg q i)).symm
  · exact (key hc i hw).2.1.symm

section Group

variable [Group D]

attribute [local instance] CircleJoin.inhabitedOfGroup

theorem exists_eq_mk_finRep (t : EM D) :
    ∃ N ℓ x, t = toEM (mk (finRep N ℓ x)) := by
  obtain ⟨N, ℓ, x, rfl⟩ := CircleJoin.exists_face t
  exact ⟨N, ℓ, x, (toEM_mk_finRep N ℓ x).symm⟩

theorem toEM_surjective : Function.Surjective (toEM : EJ D → EM D) := fun t => by
  obtain ⟨N, ℓ, x, h⟩ := exists_eq_mk_finRep t
  exact ⟨_, h.symm⟩

theorem toEM_bijective : Function.Bijective (toEM : EJ D → EM D) :=
  ⟨toEM_injective, toEM_surjective⟩

variable (D) in
/-- The point bijection `E^J D ≃ E^M D`. -/
def toEMEquiv : EJ D ≃ EM D := Equiv.ofBijective toEM toEM_bijective

variable [TopologicalSpace D] [DiscreteTopology D]

omit [Group D] in
theorem continuous_toEM : Continuous (toEM : EJ D → EM D) := by
  refine continuous_iff_pieces.2 fun F => ?_
  refine continuous_prod_of_discrete_left.2 fun ℓ => ?_
  refine CircleJoin.continuous_of_coord (F.1.attach.image fun i : F.1 => ((i : ℕ), ℓ i))
    (fun x k hk => ?_) (fun k => ?_)
  · by_contra hne
    exact hk (mem_emSupp_of_ne_zero (p := ⟨F, (ℓ, x)⟩) hne)
  · obtain ⟨i, d⟩ := k
    show Continuous fun x : stdSimplex ℝ F.1 => emF (⟨F, (ℓ, x)⟩ : Rep univ D) (i, d)
    by_cases hi : i ∈ F.1
    · by_cases hd : ℓ ⟨i, hi⟩ = d
      · have : (fun x : stdSimplex ℝ F.1 => emF (⟨F, (ℓ, x)⟩ : Rep univ D) (i, d)) =
            fun x => x.1 ⟨i, hi⟩ := by
          funext x
          unfold emF
          rw [dite_eq_left hi, ite_eq_left hd]
          exact wt_of_mem _ hi
        rw [this]
        exact (continuous_apply _).comp continuous_subtype_val
      · have : (fun x : stdSimplex ℝ F.1 => emF (⟨F, (ℓ, x)⟩ : Rep univ D) (i, d)) = fun _ => 0 := by
          funext x
          unfold emF
          rw [dite_eq_left hi, ite_eq_right hd]
        rw [this]
        exact continuous_const
    · have : (fun x : stdSimplex ℝ F.1 => emF (⟨F, (ℓ, x)⟩ : Rep univ D) (i, d)) = fun _ => 0 := by
        funext x
        unfold emF
        rw [dite_eq_right hi]
      rw [this]
      exact continuous_const

variable (D) in
/-- **The comparison homeomorphism** `E^J D ≃ₜ E^M D` (local coordinate model). -/
def ejEquivEM : EJ D ≃ₜ EM D where
  toEquiv := toEMEquiv D
  continuous_toFun := continuous_toEM
  continuous_invFun := by
    refine CircleJoin.continuous_of_face fun N ℓ => ?_
    show Continuous ((toEMEquiv D).symm ∘ CircleJoin.face N ℓ)
    have : (toEMEquiv D).symm ∘ CircleJoin.face N ℓ = fun x => (mk (finRep N ℓ x) : EJ D) := by
      funext x
      rw [Function.comp_apply, Equiv.symm_apply_eq]
      exact (toEM_mk_finRep N ℓ x).symm
    rw [this]
    exact (continuous_mk_finRep N).comp (Continuous.prodMk continuous_const continuous_id)

@[simp] theorem ejEquivEM_apply (z : EJ D) : ejEquivEM D z = toEM z := rfl

end Group

section GroupEquations

variable [Group D] [TopologicalSpace D]

/-- The converted right actions correspond: `e · h ↦ x · h = h⁻¹ • x`. -/
theorem toEM_rightAct (z : EJ D) (h : D) : toEM (rightAct z h) = op h • toEM z := by
  obtain ⟨p, rfl⟩ := mk_surjective z
  apply Subtype.ext
  ext ⟨i, d⟩
  rw [CircleJoin.op_smul_eq, CircleJoin.em_smul_apply, inv_inv, rightAct_mk, toEM_mk_apply,
    toEM_mk_apply]
  unfold emF
  by_cases hi : i ∈ p.1.1
  · rw [dite_eq_left (show i ∈ (smulRep h p).1.1 from hi), dite_eq_left hi]
    change (if h⁻¹ * p.2.1 ⟨i, hi⟩ = d then wt p i else 0) = _
    simp only [inv_mul_eq_iff_eq_mul]
  · rw [dite_eq_right (show i ∉ (smulRep h p).1.1 from hi), dite_eq_right hi]

end GroupEquations

end StableAdams.ArithmeticFractureSquare.TopJoin
