module

public import StableAdams.Topology.Grassmannian.Infinite
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Prepend-unit stabilization, `BU_st` and the virtual-rank telescope

* `preFun A = diag(1, A)` on padded functions; **`sInf : G∞(n) → G∞(n+1)`** and `sFinf : F∞(n) → F∞(n+1)`, the
  prepend-unit stabilizations (stagewise the finite `sG`, `sF`: `sInf_stg`, `sFinf_stg`), continuous and injective,
  compatible with the projection (`qInf_sFinf`) and with the actions along `sU` (`actInf_sFinf`);
* `padS k : G∞(k) → (ℤ → ℤ → ℂ)`, placing a rank-`k` projection on the indices `≥ -k` and the identity below, so that
  `padS (k+1) ∘ sInf = padS k` (`padS_sInf`); **`BUst := ⋃ₖ G∞(k)`** along prepending a unit line;
* **the virtual-rank telescope `T`**: the union over stages `k` of `∐ₙ G∞(n)`, the stage-`k` copy of `G∞(n)` in
  virtual rank `n - k`, glued along `⟨n, P⟩ ↦ ⟨n+1, sInf P⟩`; its virtual rank `vrank : T → ℤ` (continuous);
* **`lineHomeo : T ≃ₜ T`**, adding a line, with `vrank (lineHomeo z) = vrank z + 1`;
* **`telescopeHomeo : T ≃ₜ ℤ × BUst`**, with first coordinate the virtual rank.
-/

noncomputable section

open Function Topology Matrix

namespace StableAdams.ConnectiveComplexKTheory.KGeom

variable {n N : ℕ}

/-! ### Prepend-unit stabilization on `G∞` and `F∞` -/

/-- `diag(1, A)` on padded square functions. -/
def preFun (A : ℕ → ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | i + 1, j + 1 => A i j

theorem preFun_padG (P : Grass n N) : preFun (padG n N P) = padG (n + 1) (N + 1) (sG P) := by
  funext i j
  rcases i with _ | i <;> rcases j with _ | j <;> simp only [preFun, padG] <;> split_ifs <;>
    first | rfl | (exfalso; omega)

theorem preFun_injective : Injective preFun := fun _ _ h =>
  funext fun i => funext fun j => congrFun (congrFun h (i + 1)) (j + 1)

/-- **The prepend-unit stabilization `G∞(n) → G∞(n+1)`.** -/
def sInf (P : Ginf n) : Ginf (n + 1) :=
  ⟨preFun P.1, by
    obtain ⟨N, Q, h⟩ := P.2
    exact ⟨N + 1, sG Q, by rw [← h, preFun_padG]⟩⟩

theorem sInf_stg (P : Grass n N) : sInf (stgG n N P) = stgG (n + 1) (N + 1) (sG P) := Subtype.ext (preFun_padG P)

theorem continuous_sInf : Continuous (sInf : Ginf n → Ginf (n + 1)) :=
  Union.continuous_of_stg _ fun N => by
    have : sInf ∘ stgG n N = stgG (n + 1) (N + 1) ∘ sG := funext sInf_stg
    rw [this]
    exact (Union.continuous_stg _ (N + 1)).comp continuous_sG

theorem sInf_injective : Injective (sInf : Ginf n → Ginf (n + 1)) := fun _ _ h =>
  Subtype.ext (preFun_injective (congrArg Subtype.val h))

/-- `diag(1, V)` on padded frames. -/
def preFunF (V : ℕ → Fin n → ℂ) : ℕ → Fin (n + 1) → ℂ
  | 0, a => Fin.cases (motive := fun _ => ℂ) 1 (fun _ => 0) a
  | i + 1, a => Fin.cases (motive := fun _ => ℂ) 0 (fun a' => V i a') a

theorem preFunF_padF (V : Frame n N) : preFunF (padF n N V) = padF (n + 1) (N + 1) (sF V) := by
  funext i a
  rcases i with _ | i
  · refine Fin.cases ?_ (fun a => ?_) a <;> simp only [preFunF, padF, Nat.succ_pos, ↓reduceDIte] <;> rfl
  · refine Fin.cases ?_ (fun a => ?_) a
    · simp only [preFunF, padF]
      split_ifs <;> rfl
    · simp only [preFunF, padF]
      split_ifs <;> first | rfl | (exfalso; omega)

/-- **The prepend-unit stabilization `F∞(n) → F∞(n+1)`.** -/
def sFinf (V : Finf n) : Finf (n + 1) :=
  ⟨preFunF V.1, by
    obtain ⟨N, W, h⟩ := V.2
    exact ⟨N + 1, sF W, by rw [← h, preFunF_padF]⟩⟩

theorem sFinf_stg (V : Frame n N) : sFinf (stgF n N V) = stgF (n + 1) (N + 1) (sF V) :=
  Subtype.ext (preFunF_padF V)

theorem continuous_sFinf : Continuous (sFinf : Finf n → Finf (n + 1)) :=
  Union.continuous_of_stg _ fun N => by
    have : sFinf ∘ stgF n N = stgF (n + 1) (N + 1) ∘ sF := funext sFinf_stg
    rw [this]
    exact (Union.continuous_stg _ (N + 1)).comp continuous_sF

/-- The stabilizations commute with the projection. -/
theorem qInf_sFinf (V : Finf n) : qInf (sFinf V) = sInf (qInf V) := by
  obtain ⟨N, W, rfl⟩ := Union.exists_stg _ V
  rw [sFinf_stg, qInf_stg, qInf_stg, sInf_stg, q_sF]

/-- The frame stabilization is equivariant along `sU`. -/
theorem actInf_sFinf (V : Finf n) (u : UG (Fin n)) : sFinf (actInf V u) = actInf (sFinf V) (sU n u) := by
  obtain ⟨N, W, rfl⟩ := Union.exists_stg _ V
  rw [actInf_stg, sFinf_stg, sFinf_stg, actInf_stg, sF_act]

/-! ### `BU_st` -/

/-- A rank-`k` projection placed on the indices `≥ -k`, with the identity below. -/
def padS (k : ℕ) (P : Ginf k) : ℤ → ℤ → ℂ := fun i j =>
  if 0 ≤ i + k ∧ 0 ≤ j + k then P.1 (i + k).toNat (j + k).toNat else if i = j then 1 else 0

theorem padS_sInf {k : ℕ} (P : Ginf k) : padS (k + 1) (sInf P) = padS k P := by
  funext i j
  simp only [padS]
  by_cases hi : 0 ≤ i + k <;> by_cases hj : 0 ≤ j + k
  · have e1 : (i + ((k + 1 : ℕ) : ℤ)).toNat = (i + k).toNat + 1 := by omega
    have e2 : (j + ((k + 1 : ℕ) : ℤ)).toNat = (j + k).toNat + 1 := by omega
    rw [ite_eq_left (by omega), ite_eq_left ⟨hi, hj⟩, e1, e2]
    rfl
  · by_cases hj' : j + k = -1
    · have e1 : (i + ((k + 1 : ℕ) : ℤ)).toNat = (i + k).toNat + 1 := by omega
      have e2 : (j + ((k + 1 : ℕ) : ℤ)).toNat = 0 := by omega
      rw [ite_eq_left (by omega), ite_eq_right (show ¬(0 ≤ i + k ∧ 0 ≤ j + k) by tauto), e1, e2, ite_eq_right (by omega)]
      rfl
    · rw [ite_eq_right (show ¬(0 ≤ i + ((k + 1 : ℕ) : ℤ) ∧ 0 ≤ j + ((k + 1 : ℕ) : ℤ)) by omega),
        ite_eq_right (show ¬(0 ≤ i + k ∧ 0 ≤ j + k) by tauto)]
  · by_cases hi' : i + k = -1
    · have e1 : (i + ((k + 1 : ℕ) : ℤ)).toNat = 0 := by omega
      have e2 : (j + ((k + 1 : ℕ) : ℤ)).toNat = (j + k).toNat + 1 := by omega
      rw [ite_eq_left (by omega), ite_eq_right (show ¬(0 ≤ i + k ∧ 0 ≤ j + k) by tauto), e1, e2, ite_eq_right (by omega)]
      rfl
    · rw [ite_eq_right (show ¬(0 ≤ i + ((k + 1 : ℕ) : ℤ) ∧ 0 ≤ j + ((k + 1 : ℕ) : ℤ)) by omega),
        ite_eq_right (show ¬(0 ≤ i + k ∧ 0 ≤ j + k) by tauto)]
  · by_cases h2 : 0 ≤ i + ((k + 1 : ℕ) : ℤ) ∧ 0 ≤ j + ((k + 1 : ℕ) : ℤ)
    · have e1 : (i + ((k + 1 : ℕ) : ℤ)).toNat = 0 := by omega
      have e2 : (j + ((k + 1 : ℕ) : ℤ)).toNat = 0 := by omega
      rw [ite_eq_left h2, ite_eq_right (show ¬(0 ≤ i + k ∧ 0 ≤ j + k) by tauto), e1, e2, ite_eq_left (show i = j by omega)]
      rfl
    · rw [ite_eq_right h2, ite_eq_right (show ¬(0 ≤ i + k ∧ 0 ≤ j + k) by tauto)]

theorem padS_injective (k : ℕ) : Injective (padS k) := fun P Q h => by
  apply Subtype.ext
  funext a b
  have := congrFun (congrFun h ((a : ℤ) - k)) ((b : ℤ) - k)
  simp only [padS, sub_add_cancel, Int.toNat_natCast, Nat.cast_nonneg, and_self, ↓reduceIte] at this
  exact this

/-- **The stable Grassmannian `BU_st = ⋃ₖ G∞(k)`**, along prepending a unit line. -/
abbrev BUst : Type := Union.Un padS

/-- The stage map `G∞(k) → BU_st`. -/
abbrev stgS (k : ℕ) : Ginf k → BUst := Union.stg padS k

/-- Iterated stabilization `G∞(k) → G∞(k + j)`. -/
abbrev sIt (k j : ℕ) : Ginf k → Ginf (k + j) := Union.aIt (X := Ginf) (fun _ => sInf) k j

theorem padS_sIt (k j : ℕ) (P : Ginf k) : padS (k + j) (sIt k j P) = padS k P :=
  Union.pad_aIt (pad := padS) (fun _ => sInf) (fun _ P => padS_sInf P) k j P

theorem continuous_sIt (k : ℕ) : ∀ j, Continuous (sIt k j)
  | 0 => continuous_id
  | j + 1 => continuous_sInf.comp (continuous_sIt k j)

/-! ### The virtual-rank telescope -/

/-- The stage-`k` copy of `∐ₙ G∞(n)`, in virtual rank `n - k`. -/
def padT (k : ℕ) (p : Σ n, Ginf n) : ℤ × (ℤ → ℤ → ℂ) := ((p.1 : ℤ) - k, padS p.1 p.2)

/-- Adding a line on `∐ₙ G∞(n)`. -/
def shiftT (p : Σ n, Ginf n) : Σ n, Ginf n := ⟨p.1 + 1, sInf p.2⟩

theorem padT_shiftT (k : ℕ) (p : Σ n, Ginf n) : padT (k + 1) (shiftT p) = padT k p := by
  refine Prod.ext ?_ (padS_sInf p.2)
  change ((p.1 + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) = (p.1 : ℤ) - k
  push_cast
  ring

theorem padT_injective (k : ℕ) : Injective (padT k) := fun p q h => by
  obtain ⟨a, P⟩ := p
  obtain ⟨b, Q⟩ := q
  have hab : a = b := by
    have := congrArg Prod.fst h
    simp only [padT] at this
    omega
  subst hab
  exact Sigma.ext rfl (heq_of_eq (padS_injective a (congrArg Prod.snd h)))

/-- **The virtual-rank telescope.** -/
abbrev Tel : Type := Union.Un padT

/-- The stage map. -/
abbrev stgT (k : ℕ) : (Σ n, Ginf n) → Tel := Union.stg padT k

/-- **The virtual rank.** -/
def vrank (z : Tel) : ℤ := z.1.1

theorem vrank_stgT (k : ℕ) (p : Σ n, Ginf n) : vrank (stgT k p) = (p.1 : ℤ) - k := rfl

theorem continuous_vrank : Continuous vrank :=
  Union.continuous_of_stg _ fun k => continuous_sigma fun n =>
    (continuous_const (y := ((n : ℤ) - k))).congr fun _ => rfl

theorem stgT_shiftT (k : ℕ) (p : Σ n, Ginf n) : stgT (k + 1) (shiftT p) = stgT k p :=
  Subtype.ext (padT_shiftT k p)

theorem continuous_shiftT : Continuous shiftT :=
  continuous_sigma fun _ => continuous_sigmaMk.comp continuous_sInf

/-- Adding a line, on the ambient type. -/
def lineFun (z : ℤ × (ℤ → ℤ → ℂ)) : ℤ × (ℤ → ℤ → ℂ) := (z.1 + 1, z.2)

/-- Removing a line, on the ambient type. -/
def unlineFun (z : ℤ × (ℤ → ℤ → ℂ)) : ℤ × (ℤ → ℤ → ℂ) := (z.1 - 1, z.2)

theorem lineFun_padT (k : ℕ) (p : Σ n, Ginf n) : lineFun (padT k p) = padT k (shiftT p) := by
  refine Prod.ext ?_ (padS_sInf p.2).symm
  change ((p.1 : ℤ) - k) + 1 = ((p.1 + 1 : ℕ) : ℤ) - k
  push_cast
  ring

theorem unlineFun_padT (k : ℕ) (p : Σ n, Ginf n) : unlineFun (padT k p) = padT (k + 1) p := by
  refine Prod.ext ?_ rfl
  change ((p.1 : ℤ) - k) - 1 = (p.1 : ℤ) - ((k + 1 : ℕ) : ℤ)
  push_cast
  ring

/-- Adding a line on the telescope. -/
def lineT (z : Tel) : Tel :=
  ⟨lineFun z.1, by
    obtain ⟨k, p, h⟩ := z.2
    exact ⟨k, shiftT p, by rw [← h, lineFun_padT]⟩⟩

/-- Removing a line on the telescope. -/
def unlineT (z : Tel) : Tel :=
  ⟨unlineFun z.1, by
    obtain ⟨k, p, h⟩ := z.2
    exact ⟨k + 1, p, by rw [← h, unlineFun_padT]⟩⟩

theorem lineT_stgT (k : ℕ) (p : Σ n, Ginf n) : lineT (stgT k p) = stgT k (shiftT p) :=
  Subtype.ext (lineFun_padT k p)

theorem unlineT_stgT (k : ℕ) (p : Σ n, Ginf n) : unlineT (stgT k p) = stgT (k + 1) p :=
  Subtype.ext (unlineFun_padT k p)

/-- **Adding a line is a self-homeomorphism of the telescope.** -/
def lineHomeo : Tel ≃ₜ Tel where
  toFun := lineT
  invFun := unlineT
  left_inv z := Subtype.ext (Prod.ext (by simp [lineT, unlineT, lineFun, unlineFun]) rfl)
  right_inv z := Subtype.ext (Prod.ext (by simp [lineT, unlineT, lineFun, unlineFun]) rfl)
  continuous_toFun := Union.continuous_of_stg _ fun k => by
    have : lineT ∘ stgT k = stgT k ∘ shiftT := funext (lineT_stgT k)
    rw [this]
    exact (Union.continuous_stg _ k).comp continuous_shiftT
  continuous_invFun := Union.continuous_of_stg _ fun k => by
    have : unlineT ∘ stgT k = stgT (k + 1) := funext (unlineT_stgT k)
    rw [this]
    exact Union.continuous_stg _ (k + 1)

/-- **Adding a line raises the virtual rank by one.** -/
theorem vrank_lineHomeo (z : Tel) : vrank (lineHomeo z) = vrank z + 1 := rfl

/-! ### `T ≃ₜ ℤ × BU_st` -/

/-- The underlying stable projection of a telescope point. -/
def toStable (z : Tel) : BUst :=
  ⟨z.1.2, by
    obtain ⟨k, p, h⟩ := z.2
    exact ⟨p.1, p.2, by rw [← h]; rfl⟩⟩

theorem toStable_stgT (k : ℕ) (p : Σ n, Ginf n) : toStable (stgT k p) = stgS p.1 p.2 := rfl

theorem continuous_toStable : Continuous toStable :=
  Union.continuous_of_stg _ fun _ => continuous_sigma fun n =>
    (Union.continuous_stg padS n).congr fun _ => rfl

/-- The telescope point of virtual rank `d` over a stable projection. -/
def ofStable (d : ℤ) (w : BUst) : Tel :=
  ⟨(d, w.1), by
    obtain ⟨m, P, h⟩ := w.2
    refine ⟨(m + (d - m).toNat - d).toNat, ⟨m + (d - m).toNat, sIt m (d - m).toNat P⟩, ?_⟩
    refine Prod.ext ?_ ((padS_sIt m _ P).trans h)
    change ((m + (d - m).toNat : ℕ) : ℤ) - ((m + (d - m).toNat - d).toNat : ℤ) = d
    omega⟩

theorem ofStable_stgS (d : ℤ) (m : ℕ) (P : Ginf m) :
    ofStable d (stgS m P) = stgT (m + (d - m).toNat - d).toNat ⟨m + (d - m).toNat, sIt m (d - m).toNat P⟩ := by
  refine Subtype.ext (Prod.ext ?_ (padS_sIt m _ P).symm)
  change d = ((m + (d - m).toNat : ℕ) : ℤ) - ((m + (d - m).toNat - d).toNat : ℤ)
  omega

theorem continuous_ofStable (d : ℤ) : Continuous (ofStable d) :=
  Union.continuous_of_stg _ fun m => by
    have : ofStable d ∘ stgS m = stgT (m + (d - m).toNat - d).toNat ∘
        (fun P => (⟨m + (d - m).toNat, sIt m (d - m).toNat P⟩ : Σ n, Ginf n)) := funext (ofStable_stgS d m)
    rw [this]
    exact (Union.continuous_stg _ _).comp (continuous_sigmaMk.comp (continuous_sIt m _))

end StableAdams.ConnectiveComplexKTheory.KGeom
