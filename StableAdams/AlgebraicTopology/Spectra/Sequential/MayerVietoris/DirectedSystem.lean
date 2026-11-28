module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.StageExactSegment
import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.StageTransition
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The corrected suspended excision directed system

For an actual levelwise pushout square of strict sequential pointed simplicial spectra
`A → B` (levelwise monomorphic), `A → C`, `B → D`, `C → D`, and `q : ℤ`:

* `Vq q = {(n, m) : n ≥ max(0, 4 - q), n ≤ m, m ≥ 2n + q + 6}` lies in both triangular tails
  `T_q`, `T_{q-1}` (`Vq_sub_T`), is directed (`Vq_directed`) and cofinal in `ℕ × ℕ`, hence in
  `T_q` and `T_{q-1}` (`Vq_cofinal`); the indices met when going from `(n, m)` to a comparable
  `(n', m')` by first raising `m` and then `n` are all valid (`Vq_route`), and raising `m` keeps
  validity (`Vq_mstep`);
* at a valid stage, `k = m - n ≥ 3` and `d = q + m = t + 3` with `d + 1 < 2k - 2` (`Vq_stage`),
  `G_q(E)_{n,m} = triObj E n (t+1) k`, `G_{q-1}(E)_{n,m} = triObj E n t k` (`triG_eq`);
* the corrected boundary `δ_{n,m} = (-1)^m ∂ e_d⁻¹ j_D` (`deltaC`, with `m = n + k`) and the
  original inclusion-induced maps form the exact segment
  `G_q(A) → G_q(B) ⊕ G_q(C) → G_q(D) → G_{q-1}(A) → G_{q-1}(B) ⊕ G_{q-1}(C)` (`deltaC_exact`);
* the corrected boundaries commute with both generating transitions: with `S_abs` (`m ↦ m + 1`,
  `deltaC_sStep`; the raw boundary anticommutes and the factor `(-1)^m` corrects it) and with the
  structure maps (`n ↦ n + 1` at fixed `m`, `deltaC_sigmaStep`);
* the commutativity `fi ≫ fg' = fg ≫ fi'` of the square of spectra follows from the levelwise
  pushout squares (`hw_of_level`).

The transitions of `T_q` between arbitrary comparable valid indices are composites
of the two generating steps along the valid route of `Vq_route` (`triTrans`); the
compatibility for such composites follows by composing the generating squares, which is stated
here only for the generating steps.
-/

open CategoryTheory Limits Set Topology
open scoped unitInterval Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision

open StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.Susp StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram
  StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionColimit StableAdams.GammaSpaceHomotopyTheory.ReducedCylinderCWStructure.MV

/-! ### The valid region -/

/-- **`V_q = {(n, m) : n ≥ max(0, 4 - q), n ≤ m, m ≥ 2n + q + 6}`.** -/
def Vq (q : ℤ) : Set (ℕ × ℕ) :=
  {p | 4 - q ≤ (p.1 : ℤ) ∧ p.1 ≤ p.2 ∧ 2 * (p.1 : ℤ) + q + 6 ≤ p.2}

theorem Vq_sub_T {q : ℤ} {p : ℕ × ℕ} (hp : p ∈ Vq q) :
    (triN q ≤ p.1 ∧ p.1 ≤ p.2) ∧ (triN (q - 1) ≤ p.1 ∧ p.1 ≤ p.2) := by
  obtain ⟨h1, h2, h3⟩ := hp
  unfold triN
  omega

theorem Vq_directed {q : ℤ} {p p' : ℕ × ℕ} (hp : p ∈ Vq q) (hp' : p' ∈ Vq q) :
    ∃ p'' ∈ Vq q, (p.1 ≤ p''.1 ∧ p.2 ≤ p''.2) ∧ (p'.1 ≤ p''.1 ∧ p'.2 ≤ p''.2) := by
  obtain ⟨h1, h2, h3⟩ := hp
  obtain ⟨h1', h2', h3'⟩ := hp'
  refine ⟨(max p.1 p'.1, max (max p.2 p'.2) (2 * max p.1 p'.1 + (q + 6).toNat)), ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [Nat.cast_max] <;> omega
  · constructor <;> omega
  · constructor <;> omega

/-- `V_q` is cofinal in `ℕ × ℕ` (so in `T_q` and in `T_{q-1}`). -/
theorem Vq_cofinal (q : ℤ) (p : ℕ × ℕ) : ∃ p'' ∈ Vq q, p.1 ≤ p''.1 ∧ p.2 ≤ p''.2 := by
  refine ⟨(max p.1 (4 - q).toNat, max p.2 (2 * max p.1 (4 - q).toNat + (q + 6).toNat)), ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [Nat.cast_max] <;> omega
  · omega
  · omega

theorem Vq_mstep {q : ℤ} {n m : ℕ} (hp : (n, m) ∈ Vq q) : (n, m + 1) ∈ Vq q := by
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨h1, ?_, ?_⟩ <;> simp only at * <;> push_cast <;> omega

/-- **The route between comparable valid indices stays valid**: first raising `m`, then `n`. -/
theorem Vq_route {q : ℤ} {n m n' m' : ℕ} (hp : (n, m) ∈ Vq q) (hp' : (n', m') ∈ Vq q)
    (_hn : n ≤ n') (_hm : m ≤ m') :
    (∀ m'', m ≤ m'' → m'' ≤ m' → (n, m'') ∈ Vq q) ∧
      (∀ n'', n ≤ n'' → n'' ≤ n' → (n'', m') ∈ Vq q) := by
  obtain ⟨h1, h2, h3⟩ := hp
  obtain ⟨h1', h2', h3'⟩ := hp'
  simp only at *
  refine ⟨fun m'' h4 h5 => ⟨h1, ?_, ?_⟩, fun n'' h4 h5 => ⟨?_, ?_, ?_⟩⟩ <;> simp only <;> omega

/-- The stage numerics: `k = m - n ≥ 3`, `q + m = t + 3`, `t + 4 < 2k - 2`. -/
theorem Vq_stage {q : ℤ} {n m : ℕ} (hp : (n, m) ∈ Vq q) :
    3 ≤ m - n ∧ ((q + m).toNat - 3 : ℕ) + 4 < 2 * (m - n) - 2 ∧
      (((q + m).toNat - 3 : ℕ) : ℤ) + 3 = q + m ∧
      triDeg q m = (q + m).toNat - 3 + 1 ∧ triDeg (q - 1) m = (q + m).toNat - 3 := by
  obtain ⟨h1, h2, h3⟩ := hp
  simp only at *
  unfold triDeg
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **The triangular groups at a valid stage.** -/
theorem triG_eq (E : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}) {q : ℤ} {n m : ℕ} (hp : (n, m) ∈ Vq q) :
    triG E q n m = triObj E n ((q + m).toNat - 3 + 1) (m - n) ∧
      triG E (q - 1) n m = triObj E n ((q + m).toNat - 3) (m - n) := by
  obtain ⟨-, -, -, h4, h5⟩ := Vq_stage hp
  exact ⟨by rw [triG, h4], by rw [triG, h5]⟩

/-! ### The corrected boundary -/

variable {A B C D : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}} (fi : A ⟶ B) (fg : A ⟶ C) (fi' : C ⟶ D)
  (fg' : B ⟶ D) [hm : ∀ n, Mono (PtSSet.toSSet.map (fi.f n))]
  (h : ∀ n, IsPushout (fg.f n) (fi.f n) (fi'.f n) (fg'.f n)) (hw : fi ≫ fg' = fg ≫ fi')

/-- **The corrected boundary** `δ_{n,m} = (-1)^m ∂ e_d⁻¹ j_D`, `m = n + k`, `d = t + 3`. -/
def deltaC (n t k : ℕ) (hk : 3 ≤ k) (ht : t + 4 < 2 * k - 2) :
    triObj D n (t + 1) k →+ triObj A n t k :=
  ((-1 : ℤ) ^ (n + k)) • stDelta fi fg fi' fg' hw n t k
    (stage_hyps fi fg fi' fg' h hw n t k hk ht).1

theorem neg_one_pow_cases (m : ℕ) : (-1 : ℤ) ^ m = 1 ∨ (-1 : ℤ) ^ m = -1 := by
  rcases Nat.even_or_odd m with he | ho
  · exact Or.inl he.neg_one_pow
  · exact Or.inr ho.neg_one_pow

/-- **The exact segment with the corrected boundary.** -/
theorem deltaC_exact (n t k : ℕ) (hk : 3 ≤ k) (ht : t + 4 < 2 * k - 2) :
    Function.Exact (stPhi fi fg n (t + 1) k) (stPsi fi' fg' n (t + 1) k) ∧
    Function.Exact (stPsi fi' fg' n (t + 1) k) (deltaC fi fg fi' fg' h hw n t k hk ht) ∧
    Function.Exact (deltaC fi fg fi' fg' h hw n t k hk ht) (stPhi fi fg n t k) := by
  obtain ⟨he, he'⟩ := stage_hyps fi fg fi' fg' h hw n t k hk ht
  obtain ⟨E1, E2, E3⟩ := stage_exact fi fg fi' fg' h hw n t k he he'
  obtain ⟨N2, N3⟩ := stage_exact_neg fi fg fi' fg' h hw n t k he he'
  refine ⟨E1, ?_⟩
  unfold deltaC
  rcases neg_one_pow_cases (n + k) with h1 | h1 <;> rw [h1]
  · rw [one_smul]; exact ⟨E2, E3⟩
  · rw [neg_smul, one_smul]; exact ⟨N2, N3⟩

/-- **The corrected boundary commutes with `S_abs`** (`m ↦ m + 1` at fixed `n`). -/
theorem deltaC_sStep (n t k : ℕ) (hk : 3 ≤ k) (ht : t + 4 < 2 * k - 2)
    (hk₁ : 3 ≤ k + 1) (ht₁ : t + 1 + 4 < 2 * (k + 1) - 2) (z : triObj D n (t + 1) k) :
    deltaC fi fg fi' fg' h hw n (t + 1) (k + 1) hk₁ ht₁ (sStep D n (t + 1) k z) =
      sStep A n t k (deltaC fi fg fi' fg' h hw n t k hk ht z) := by
  unfold deltaC
  rw [AddMonoidHom.smul_apply, AddMonoidHom.smul_apply,
    stDelta_sStep fi fg fi' fg' hw n t k (stage_hyps fi fg fi' fg' h hw n t k hk ht).1 _ z,
    map_zsmul, ← Nat.add_assoc, pow_succ, mul_comm, mul_smul, neg_one_smul, smul_neg, neg_neg]

/-- **The corrected boundary commutes with the structure maps** (`n ↦ n + 1` at fixed `m`). -/
theorem deltaC_sigmaStep (n t k : ℕ) (hk : 3 ≤ k + 1) (ht : t + 4 < 2 * (k + 1) - 2)
    (hk₁ : 3 ≤ k) (ht₁ : t + 4 < 2 * k - 2) (z : triObj D n (t + 1) (k + 1)) :
    deltaC fi fg fi' fg' h hw (n + 1) t k hk₁ ht₁ (sigmaStep D n (t + 1) k z) =
      sigmaStep A n t k (deltaC fi fg fi' fg' h hw n t (k + 1) hk ht z) := by
  unfold deltaC
  rw [AddMonoidHom.smul_apply, AddMonoidHom.smul_apply,
    stDelta_sigmaStep fi fg fi' fg' hw n t k (stage_hyps fi fg fi' fg' h hw n t (k + 1) hk ht).1 _ z,
    map_zsmul,
    show n + 1 + k = n + (k + 1) by omega]

/-! ### Commutativity of the square -/

end StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision

namespace StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision

/-- The commutativity of the square of spectra follows from the levelwise pushout squares. -/
theorem hw_of_level {A B C D : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}} {fi : A ⟶ B} {fg : A ⟶ C} {fi' : C ⟶ D}
    {fg' : B ⟶ D} (h : ∀ n, IsPushout (fg.f n) (fi.f n) (fi'.f n) (fg'.f n)) :
    fi ≫ fg' = fg ≫ fi' :=
  StableAdams.GammaSpaceHomotopyTheory.Spectrum.hom_ext fun n => (h n).w.symm

end StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision
