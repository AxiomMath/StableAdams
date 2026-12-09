module

public import StableAdams.Topology.Grassmannian.PaddedUnion
public import StableAdams.Topology.Grassmannian.Finite
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Grassmannian.SerreFibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The infinite frames `F∞(n)` and the infinite Grassmannian `G∞(n)`

* `padF N V : ℕ → Fin n → ℂ` and `padG N P : ℕ → ℕ → ℂ` pad a finite frame/projection by zeros;
  `padF_aF`, `padG_aG`: the ambient maps `aF V = [V; 0]`, `aG P = diag(P, 0)` do not change the padding;
* `Finf n = ⋃_N F(n,N)`, `Ginf n = ⋃_N G(n,N)` with the final topology of the stages (`Union.Un`); the ambient
  maps are closed embeddings (`isClosedEmbedding_aF`, `isClosedEmbedding_aG`, from closedness of `Frame` and
  `Grass` — the latter through `rank = trace` — and continuous left inverses), so every stage
  `stgF N`, `stgG N` is a closed embedding, a map from a compact space factors continuously through a stage
  (`exists_liftF_of_compact`, `exists_liftG_of_compact`), both unions are Hausdorff and compactly generated;
* `qInf : Finf n → Ginf n`, `V ↦ V Vᴴ` (`qInf_stg`), continuous;
* `actInf : Finf n → U(n) → Finf n`, `V ↦ V u` (`actInf_stg`), continuous on `Finf n × U(n)`, with
  `qInf_actInf`; the CGWH right action `frameAction n : ContRightAction (Finf n) (UG (Fin n))`;
* **`exists_liftInf_simplex`**: every continuous `Δᵖ → G∞(n)` lifts through `qInf` (through a stage, by
  `exists_lift_simplex`).
-/

noncomputable section

open Matrix Set Function Topology StableAdams.SectionedFibrationClassification
open scoped ComplexOrder

namespace StableAdams.ConnectiveComplexKTheory.KGeom

variable {n N : ℕ}

/-! ### Closedness of the finite stages -/

theorem isClosed_frame (n N : ℕ) : IsClosed (Frame n N) :=
  isClosed_eq (continuous_id.matrix_conjTranspose.matrix_mul continuous_id) continuous_const

theorem grass_eq (n N : ℕ) :
    Grass n N = {P : Matrix (Fin N) (Fin N) ℂ | P * P = P ∧ Pᴴ = P ∧ P.trace = (n : ℂ)} := by
  ext P
  constructor
  · rintro ⟨hp, hr⟩
    refine ⟨hp.isIdempotentElem.eq, by rw [← star_eq_conjTranspose]; exact hp.isSelfAdjoint.star_eq, ?_⟩
    rw [← rank_eq_trace hp.isIdempotentElem, hr]
  · rintro ⟨h1, h2, h3⟩
    have hp : IsStarProjection P := isStarProjection_iff'.mpr ⟨h1, by rw [star_eq_conjTranspose, h2]⟩
    refine ⟨hp, ?_⟩
    have := rank_eq_trace hp.isIdempotentElem
    rw [h3] at this
    exact_mod_cast this

theorem isClosed_grass (n N : ℕ) : IsClosed (Grass n N) := by
  rw [grass_eq]
  have h1 : IsClosed {P : Matrix (Fin N) (Fin N) ℂ | P * P = P} :=
    isClosed_eq (continuous_id.matrix_mul continuous_id) continuous_id
  have h2 : IsClosed {P : Matrix (Fin N) (Fin N) ℂ | Pᴴ = P} :=
    isClosed_eq continuous_id.matrix_conjTranspose continuous_id
  have h3 : IsClosed {P : Matrix (Fin N) (Fin N) ℂ | P.trace = (n : ℂ)} :=
    isClosed_eq continuous_id.matrix_trace continuous_const
  have : {P : Matrix (Fin N) (Fin N) ℂ | P * P = P ∧ Pᴴ = P ∧ P.trace = (n : ℂ)} =
      {P | P * P = P} ∩ ({P | Pᴴ = P} ∩ {P | P.trace = (n : ℂ)}) := rfl
  rw [this]
  exact h1.inter (h2.inter h3)

/-- A map of subspaces whose composite with the inclusion is a closed embedding is a closed embedding. -/
theorem isClosedEmbedding_of_val {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {A : Set α}
    {B : Set β} (g : A → B) (hg : Continuous g) (h : IsClosedEmbedding (Subtype.val ∘ g)) : IsClosedEmbedding g := by
  refine ⟨⟨IsInducing.of_comp hg continuous_subtype_val h.isInducing, fun x y hxy => h.injective (by
    simp only [Function.comp_apply, hxy])⟩, ?_⟩
  have : range g = Subtype.val ⁻¹' range (Subtype.val ∘ g) := by
    ext b
    simp only [mem_range, mem_preimage, Function.comp_apply]
    exact ⟨fun ⟨a, ha⟩ => ⟨a, by rw [ha]⟩, fun ⟨a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩
  rw [this]
  exact h.isClosed_range.preimage continuous_subtype_val

/-- Dropping the last row. -/
def dropRow {m k : ℕ} (A : Matrix (Fin (m + 1)) (Fin k) ℂ) : Matrix (Fin m) (Fin k) ℂ := A.submatrix Fin.castSucc id

/-- Dropping the last column. -/
def dropCol {m k : ℕ} (A : Matrix (Fin m) (Fin (k + 1)) ℂ) : Matrix (Fin m) (Fin k) ℂ := A.submatrix id Fin.castSucc

theorem dropRow_appRow {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ) : dropRow (appRow A) = A := by
  ext i j; simp [dropRow]

theorem dropCol_appCol {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ) : dropCol (appCol A) = A := by
  ext i j; simp [dropCol]

theorem isClosedEmbedding_appRow {m k : ℕ} : IsClosedEmbedding (appRow : Matrix (Fin m) (Fin k) ℂ → _) :=
  Function.LeftInverse.isClosedEmbedding (f := dropRow) dropRow_appRow
    (continuous_id.matrix_submatrix _ _) continuous_appRow

theorem isClosedEmbedding_appCol {m k : ℕ} : IsClosedEmbedding (appCol : Matrix (Fin m) (Fin k) ℂ → _) :=
  Function.LeftInverse.isClosedEmbedding (f := dropCol) dropCol_appCol
    (continuous_id.matrix_submatrix _ _) continuous_appCol

theorem isClosedEmbedding_aF : IsClosedEmbedding (aF : Frame n N → Frame n (N + 1)) :=
  isClosedEmbedding_of_val _ continuous_aF
    (isClosedEmbedding_appRow.comp (isClosed_frame n N).isClosedEmbedding_subtypeVal)

theorem isClosedEmbedding_aG : IsClosedEmbedding (aG : Grass n N → Grass n (N + 1)) :=
  isClosedEmbedding_of_val _ continuous_aG
    ((isClosedEmbedding_appRow.comp isClosedEmbedding_appCol).comp
      (isClosed_grass n N).isClosedEmbedding_subtypeVal)

/-! ### Padding -/

/-- Padding a frame by zero rows. -/
def padF (n N : ℕ) (V : Frame n N) : ℕ → Fin n → ℂ := fun i a => if h : i < N then V.1 ⟨i, h⟩ a else 0

/-- Padding a projection by zero rows and columns. -/
def padG (n N : ℕ) (P : Grass n N) : ℕ → ℕ → ℂ := fun i j =>
  if h : i < N then (if h' : j < N then P.1 ⟨i, h⟩ ⟨j, h'⟩ else 0) else 0

theorem padF_aF (V : Frame n N) : padF n (N + 1) (aF V) = padF n N V := by
  funext i a
  by_cases hi : i < N
  · have h1 : i < N + 1 := by omega
    simp only [padF, h1, hi, ↓reduceDIte]
    exact appRow_castSucc V.1 ⟨i, hi⟩ a
  · by_cases h1 : i < N + 1
    · have : (⟨i, h1⟩ : Fin (N + 1)) = Fin.last N := Fin.ext (by simp; omega)
      simp only [padF, h1, hi, ↓reduceDIte]
      rw [this]; exact appRow_last V.1 a
    · simp only [padF, h1, hi, ↓reduceDIte]

theorem padG_aG (P : Grass n N) : padG n (N + 1) (aG P) = padG n N P := by
  funext i j
  have key : ∀ (x : Fin (N + 1)) (y : Fin (N + 1)), appRow (appCol P.1) x y =
      if h : x.1 < N then (if h' : y.1 < N then P.1 ⟨x.1, h⟩ ⟨y.1, h'⟩ else 0) else 0 := by
    intro x y
    refine Fin.lastCases ?_ (fun x => ?_) x
    · simp
    · refine Fin.lastCases ?_ (fun y => ?_) y
      · simp
      · simp
  by_cases hi : i < N + 1
  · by_cases hj : j < N + 1
    · simp only [padG, hi, hj, ↓reduceDIte]
      change appRow (appCol P.1) ⟨i, hi⟩ ⟨j, hj⟩ = _
      rw [key]
    · simp only [padG, hi, hj, ↓reduceDIte, show ¬ j < N by omega]
      split_ifs <;> rfl
  · simp only [padG, hi, ↓reduceDIte, show ¬ i < N by omega]

theorem padF_injective (n N : ℕ) : Injective (padF n N) := fun V W h => by
  apply Subtype.ext
  ext i a
  have := congrFun (congrFun h i.1) a
  simpa [padF, i.2] using this

theorem padG_injective (n N : ℕ) : Injective (padG n N) := fun P Q h => by
  apply Subtype.ext
  ext i j
  have := congrFun (congrFun h i.1) j.1
  simpa [padG, i.2, j.2] using this

theorem continuous_padF (n N : ℕ) : Continuous (padF n N) := by
  refine continuous_pi fun i => continuous_pi fun a => ?_
  unfold padF
  split_ifs
  · exact (continuous_subtype_val.matrix_elem _ _)
  · exact continuous_const

theorem continuous_padG (n N : ℕ) : Continuous (padG n N) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  unfold padG
  split_ifs
  · exact (continuous_subtype_val.matrix_elem _ _)
  · exact continuous_const
  · exact continuous_const

/-! ### The unions -/

/-- **The infinite frames `F∞(n)`.** -/
abbrev Finf (n : ℕ) : Type := Union.Un (padF n)

/-- **The infinite Grassmannian `G∞(n)`.** -/
abbrev Ginf (n : ℕ) : Type := Union.Un (padG n)

/-- The stage `F(n,N) → F∞(n)`. -/
abbrev stgF (n N : ℕ) : Frame n N → Finf n := Union.stg (padF n) N

/-- The stage `G(n,N) → G∞(n)`. -/
abbrev stgG (n N : ℕ) : Grass n N → Ginf n := Union.stg (padG n) N

theorem stgF_aF (V : Frame n N) : stgF n (N + 1) (aF V) = stgF n N V := Subtype.ext (padF_aF V)

theorem stgG_aG (P : Grass n N) : stgG n (N + 1) (aG P) = stgG n N P := Subtype.ext (padG_aG P)

theorem isClosedEmbedding_stgG (n N : ℕ) : IsClosedEmbedding (stgG n N) :=
  Union.isClosedEmbedding_stg (X := fun N => ↥(Grass n N)) (fun N => (aG : Grass n N → Grass n (N + 1)))
    (fun N P => padG_aG P) (padG_injective n) (fun N => isClosedEmbedding_aG) N

instance (n : ℕ) : T2Space (Finf n) := Union.t2_Un _ (continuous_padF n)

instance (n : ℕ) : T2Space (Ginf n) := Union.t2_Un _ (continuous_padG n)

instance (m k : ℕ) : FirstCountableTopology (Matrix (Fin m) (Fin k) ℂ) :=
  inferInstanceAs (FirstCountableTopology (Fin m → Fin k → ℂ))

instance (n N : ℕ) : UCompactlyGeneratedSpace.{0} (Frame n N) := inferInstance

instance (n N : ℕ) : UCompactlyGeneratedSpace.{0} (Grass n N) := inferInstance

instance (n : ℕ) : UCompactlyGeneratedSpace.{0} (Finf n) := Union.uCompactlyGenerated_Un _

instance (n : ℕ) : UCompactlyGeneratedSpace.{0} (Ginf n) := Union.uCompactlyGenerated_Un _

/-- **A map from a compact space to `F∞(n)` factors through a stage.** -/
theorem exists_liftF_of_compact {K : Type*} [TopologicalSpace K] [CompactSpace K] (f : C(K, Finf n)) :
    ∃ (N : ℕ) (g : C(K, Frame n N)), ∀ k, stgF n N (g k) = f k :=
  Union.exists_lift_of_compact (X := fun N => ↥(Frame n N)) (fun N => (aF : Frame n N → Frame n (N + 1)))
    (fun N V => padF_aF V) (padF_injective n) (fun _ => inferInstance) (fun N => isClosedEmbedding_aF) f

/-- **A map from a compact space to `G∞(n)` factors through a stage.** -/
theorem exists_liftG_of_compact {K : Type*} [TopologicalSpace K] [CompactSpace K] (f : C(K, Ginf n)) :
    ∃ (N : ℕ) (g : C(K, Grass n N)), ∀ k, stgG n N (g k) = f k :=
  Union.exists_lift_of_compact (X := fun N => ↥(Grass n N)) (fun N => (aG : Grass n N → Grass n (N + 1)))
    (fun N P => padG_aG P) (padG_injective n) (fun _ => inferInstance) (fun N => isClosedEmbedding_aG) f

/-! ### The projection `q∞` -/

/-- `V ↦ V Vᴴ` on padded functions. -/
def qFun (V : ℕ → Fin n → ℂ) : ℕ → ℕ → ℂ := fun i j => ∑ a, V i a * star (V j a)

theorem qFun_padF (V : Frame n N) : qFun (padF n N V) = padG n N (q V) := by
  funext i j
  by_cases hi : i < N
  · by_cases hj : j < N
    · simp only [qFun, padF, padG, hi, hj, ↓reduceDIte]
      change _ = (V.1 * V.1ᴴ) ⟨i, hi⟩ ⟨j, hj⟩
      simp [Matrix.mul_apply, conjTranspose_apply]
    · simp [qFun, padF, padG, hi, hj]
  · simp [qFun, padF, padG, hi]

/-- **The projection `q∞ : F∞(n) → G∞(n)`.** -/
def qInf (V : Finf n) : Ginf n :=
  ⟨qFun V.1, by
    obtain ⟨N, W, h⟩ := V.2
    exact ⟨N, q W, by rw [← h, qFun_padF]⟩⟩

theorem qInf_stg (V : Frame n N) : qInf (stgF n N V) = stgG n N (q V) := Subtype.ext (qFun_padF V)

theorem continuous_qInf : Continuous (qInf : Finf n → Ginf n) :=
  Union.continuous_of_stg _ fun N => by
    have : qInf ∘ stgF n N = stgG n N ∘ q := funext qInf_stg
    rw [this]
    exact (Union.continuous_stg _ N).comp continuous_q

/-! ### The action of `U(n)` -/

/-- `V ↦ V u` on padded functions. -/
def actFun (V : ℕ → Fin n → ℂ) (u : Matrix (Fin n) (Fin n) ℂ) : ℕ → Fin n → ℂ := fun i a => ∑ b, V i b * u b a

theorem actFun_padF (V : Frame n N) (u : UG (Fin n)) :
    actFun (padF n N V) (u : Matrix (Fin n) (Fin n) ℂ) = padF n N (act V u) := by
  funext i a
  by_cases hi : i < N
  · simp only [actFun, padF, hi, ↓reduceDIte]
    change _ = (V.1 * (u : Matrix (Fin n) (Fin n) ℂ)) ⟨i, hi⟩ a
    simp [Matrix.mul_apply]
  · simp [actFun, padF, hi]

/-- **The right action of `U(n)` on `F∞(n)`.** -/
def actInf (V : Finf n) (u : UG (Fin n)) : Finf n :=
  ⟨actFun V.1 (u : Matrix (Fin n) (Fin n) ℂ), by
    obtain ⟨N, W, h⟩ := V.2
    exact ⟨N, act W u, by rw [← h, actFun_padF]⟩⟩

theorem actInf_stg (V : Frame n N) (u : UG (Fin n)) : actInf (stgF n N V) u = stgF n N (act V u) :=
  Subtype.ext (actFun_padF V u)

theorem actInf_one (V : Finf n) : actInf V 1 = V := by
  obtain ⟨N, W, rfl⟩ := Union.exists_stg _ V
  rw [actInf_stg, act_one]

theorem actInf_mul (V : Finf n) (u v : UG (Fin n)) : actInf V (u * v) = actInf (actInf V u) v := by
  obtain ⟨N, W, rfl⟩ := Union.exists_stg _ V
  rw [actInf_stg, actInf_stg, actInf_stg, act_mul]

theorem qInf_actInf (V : Finf n) (u : UG (Fin n)) : qInf (actInf V u) = qInf V := by
  obtain ⟨N, W, rfl⟩ := Union.exists_stg _ V
  rw [actInf_stg, qInf_stg, qInf_stg, q_act]

theorem continuous_actInf : Continuous fun p : Finf n × UG (Fin n) => actInf p.1 p.2 :=
  Union.continuous_of_stg_prod' _ fun N => by
    have : (fun p : Frame n N × UG (Fin n) => actInf (stgF n N p.1) p.2) = stgF n N ∘ fun p => act p.1 p.2 :=
      funext fun p => actInf_stg p.1 p.2
    rw [this]
    exact (Union.continuous_stg _ N).comp continuous_act

/-- **The CGWH frame action** of `U(n)` on `F∞(n)`. -/
def frameAction (n : ℕ) : ContRightAction (Finf n) (UG (Fin n)) where
  act := actInf
  act_one := actInf_one
  act_mul := actInf_mul
  cgX := inferInstance
  cgG := inferInstance
  whX := isWeakHausdorff_of_t2 _
  whG := isWeakHausdorff_of_t2 _
  continuous_mul := (continuous_fst.mul continuous_snd).comp (continuous_kspace_val (Y := UG (Fin n) × UG (Fin n)))
  continuous_act := continuous_actInf.comp continuous_kspace_val

/-! ### Lifting simplices through `q∞` -/

/-- **Every continuous `Δᵖ → G∞(n)` lifts through `q∞`.** -/
theorem exists_liftInf_simplex {p : ℕ} (f : C(stdSimplex ℝ (Fin (p + 1)), Ginf n)) :
    ∃ L : C(stdSimplex ℝ (Fin (p + 1)), Finf n), ∀ x, qInf (L x) = f x := by
  obtain ⟨N, g, hg⟩ := exists_liftG_of_compact f
  obtain ⟨L, hL⟩ := exists_lift_simplex g
  refine ⟨⟨fun x => stgF n N (L x), (Union.continuous_stg _ N).comp L.continuous⟩, fun x => ?_⟩
  change qInf (stgF n N (L x)) = f x
  rw [qInf_stg, ← hg x]
  exact congrArg (stgG n N) (congrFun (congrArg DFunLike.coe hL) x)

end StableAdams.ConnectiveComplexKTheory.KGeom
