module

public import StableAdams.Topology.Grassmannian.Schubert.CellOfProjection
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Schubert CW structure on the projection Grassmannians

On the actual `StableAdams.ConnectiveComplexKTheory.KGeom.Grass n N ⊆ Matrix (Fin N) (Fin N) ℂ` (rank-`n` self-adjoint
idempotents, subspace topology):

* `grassCW n N : CWComplex (Grass n N)`: a finite CW structure (`finite_grassCW`) whose cells of
  dimension `m` are the Schubert cells `SCell n N` of dimension `m` (`cell_grassCW`), with
  characteristic maps `phiC n N` (`map_grassCW`);
* `incS`: the cells of `Grass n N` as cells of `Grass n (N + 1)`;
* `aGSub n N : Subcomplex (Grass n (N + 1))`: the subcomplex with carrier the image `imAG n N` of
  `aG` and cells the range of `incS`.
-/

noncomputable section

open Matrix Metric Set Topology Topology.RelCWComplex StableAdams.ConnectiveComplexKTheory.KGeom

namespace StableAdams.SectionedFibrationClassification.Schubert

local notation "Mat" N => Matrix (Fin N) (Fin N) ℂ

/-- **The Schubert cell system on the actual Grassmannian.** -/
def grassSys (n N : ℕ) : CellSys (Grass n N) (SCell n N) where
  dim := dim n N
  φ := phiC n N
  cont c := (continuous_phiC n N c).continuousOn
  mem c _ hx := phiC_mem c hx
  σ P := sig n N P.1 P.2
  self c x hx h := sig_phiC n N c x hx h
  bdry c x hx h := dim_sig_lt n N c x hx h
  inj c := phiC_injOn n N c
  surj P := exists_phiC_eq n N P.1 P.2

/-- **The Schubert CW structure on `Grass n N`.** -/
@[instance_reducible]
def grassCW (n N : ℕ) : CWComplex (Grass n N) := (grassSys n N).cwComplex

theorem finite_grassCW (n N : ℕ) :
    letI := grassCW n N
    RelCWComplex.Finite (Grass n N) :=
  (grassSys n N).finite_cwComplex

/-- The cells of dimension `m` are the Schubert cells of dimension `m`. -/
theorem cell_grassCW (n N m : ℕ) :
    letI := grassCW n N
    RelCWComplex.cell (Grass n N) m = {c : SCell n N // dim n N c = m} := rfl

/-- The characteristic map of a Schubert cell. -/
theorem map_grassCW (n N : ℕ) (c : SCell n N) :
    letI := grassCW n N
    (RelCWComplex.map (C := Grass n N) (dim n N c) (⟨c, rfl⟩ : {c' : SCell n N // dim n N c' = dim n N c}) :
      (Fin (dim n N c) → ℝ) → Mat N) = phiC n N c := rfl

/-! ### The ambient map `aG` is a subcomplex inclusion -/

/-- The cell of `Grass n (N + 1)` carrying the old cell `c`. -/
def incS : (n N : ℕ) → SCell n N → SCell n (N + 1)
  | 0, N, _ => pt0 (N + 1)
  | _ + 1, _, c => Sum.inl c

theorem AA_zero {N : ℕ} : AA (0 : Mat N) = 0 := by
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;> simp

/-- The image of `aG` in the ambient matrices. -/
def imAG (n N : ℕ) : Set (Mat (N + 1)) := {P | ∃ Q ∈ Grass n N, AA Q = P}

theorem imAG_subset (n N : ℕ) : imAG n N ⊆ Grass n (N + 1) := by
  rintro _ ⟨Q, hQ, rfl⟩; exact aG_mem hQ

theorem mem_imAG_iff (n N : ℕ) (P : Mat (N + 1)) (h : P ∈ Grass n (N + 1)) :
    P ∈ imAG n N ↔ sig n (N + 1) P h ∈ Set.range (incS n N) := by
  cases n with
  | zero =>
    have hP := (grass_zero (N + 1) P).1 h
    exact ⟨fun _ => ⟨pt0 N, Subsingleton.elim _ _⟩,
      fun _ => ⟨0, (grass_zero N 0).2 rfl, by rw [hP, AA_zero]⟩⟩
  | succ n =>
    have pP := proj_of_mem h
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      rw [sig_pos h (cor_AA Q)]
      exact ⟨_, rfl⟩
    · rintro ⟨c, hc⟩
      by_cases h0 : cor P = 0
      · exact ⟨tl P, tl_mem h h0, (eq_AA_tl pP h0).symm⟩
      · rw [sig_neg h h0] at hc
        exact absurd hc Sum.inl_ne_inr

theorem phiC_incS_mem (n N : ℕ) (c : SCell n N) {x : Fin (dim n (N + 1) (incS n N c)) → ℝ}
    (hx : x ∈ closedBall 0 1) : phiC n (N + 1) (incS n N c) x ∈ imAG n N := by
  cases n with
  | zero => exact ⟨0, (grass_zero N 0).2 rfl, by rw [phiC_zero, AA_zero]⟩
  | succ n => exact ⟨phiC (n + 1) N c x, phiC_mem c hx, rfl⟩

/-- **The image of `aG` is a subcomplex of `Grass n (N + 1)`**, with cells the range of `incS`. -/
def aGSub (n N : ℕ) :
    letI := grassCW n (N + 1)
    Subcomplex (Grass n (N + 1)) :=
  (grassSys n (N + 1)).subcomplex (Set.range (incS n N)) (imAG n N) (imAG_subset n N)
    (fun P => mem_imAG_iff n N P.1 P.2)
    (by rintro _ ⟨c, rfl⟩ _ ⟨x, hx, rfl⟩; exact phiC_incS_mem n N c hx)

end StableAdams.SectionedFibrationClassification.Schubert
