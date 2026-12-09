module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialNerve.PinchedCube.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Join.Faces
public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.ConeComplex
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Global coordinates on `Δ[n + 1] ⋆ K` and the cube maps of a simplex of `Map^R`

A cube point of `(Δ[1])^M` for any coordinate set `M` is read off a global assignment of `I`-simplices
to the vertices (`gc`). The assignment `glo (zp z a) w` puts the cube coordinates `z` of `Qⁿ` on the
initial vertices `1, …, n`, `a` on the vertex `n + 1` (the coordinate `t_P`) and `w` on the suffix
vertices. For a simplex `σ` of `Map^R_{Q_d}(u, v)`:

* `ΓF σ : Qⁿ → C(A, P)` is the interval map of `σ` from `0` to `n + 1`;
* `ΓG σ t B : (I × Qⁿ) × I^B → C(A, d_t)` is the interval map of `σ` from `0` to the suffix vertex
  `t` with coordinates the initial block, `t_P` and the suffix face `B`.

Both are constant on the positive relations of `Qⁿ` (`ΓF_rel`, `ΓG_rel`): on `t_j = 1` the interval
factors through the initial vertex `j`, where it is an identity, and forgets the earlier coordinates.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace SufComma

universe v u

open SSet CubeNerve Binerve SufCone Pinched OrdJoin

/-! ### Global assignments -/

section Global

variable {U : SimplexCategoryᵒᵖ}

/-- The cube point of `(Δ[1])^M` read off a global assignment. -/
abbrev gc {N : ℕ} (γ : Fin (N + 1) → (Δ[1] : SSet.{v}).obj U) (M : Finset (Fin (N + 1))) : (Cb.{v} M).obj U :=
  mkC fun k => γ k.1.down

/-- The assignment on `Δ[n + 1] ⋆ K` with prefix values `zp` and suffix values `w`. -/
def glo {n m : ℕ} (zp : Fin (n + 1 + 1) → (Δ[1] : SSet.{v}).obj U) (w : Fin (m + 1) → (Δ[1] : SSet.{v}).obj U)
    (k : Fin (n + 1 + 1 + m + 1)) : (Δ[1] : SSet.{v}).obj U :=
  if h : k.val < n + 1 + 1 then zp ⟨k.val, h⟩ else w ⟨k.val - (n + 1 + 1), by omega⟩

lemma glo_pv {n m : ℕ} (zp : Fin (n + 1 + 1) → (Δ[1] : SSet.{v}).obj U) (w : Fin (m + 1) → (Δ[1] : SSet.{v}).obj U)
    (i : Fin (n + 1 + 1)) : glo zp w (pv m i) = zp i := by
  unfold glo
  rw [dite_eq_left (by simp [pv, OrdJoin.pre]; omega)]
  rfl

lemma glo_sv {n m : ℕ} (zp : Fin (n + 1 + 1) → (Δ[1] : SSet.{v}).obj U) (w : Fin (m + 1) → (Δ[1] : SSet.{v}).obj U)
    (j : Fin (m + 1)) : glo zp w (sv (n + 1) j) = w j := by
  unfold glo
  rw [dite_eq_right (by simp [sv, OrdJoin.suf]; omega)]
  congr 1
  exact Fin.ext (by simp [sv, OrdJoin.suf])

lemma glo_map {n m : ℕ} {V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (zp : Fin (n + 1 + 1) → (Δ[1] : SSet.{v}).obj U)
    (w : Fin (m + 1) → (Δ[1] : SSet.{v}).obj U) (k : Fin (n + 1 + 1 + m + 1)) :
    (Δ[1] : SSet.{v}).map θ (glo zp w k) = glo (fun i => (Δ[1] : SSet.{v}).map θ (zp i)) (fun j => (Δ[1] : SSet.{v}).map θ (w j)) k := by
  unfold glo
  split_ifs <;> rfl

/-- The prefix values: `1` at `0`, `z` on `1, …, n`, `a` at `n + 1`. -/
def zp {n : ℕ} (z : (cube.{v} n).obj U) (a : (Δ[1] : SSet.{v}).obj U) : Fin (n + 1 + 1) → (Δ[1] : SSet.{v}).obj U :=
  Fin.lastCases a (Fin.cases (CubeNerve.cst 1 U) (fun i => (z : Fin n → (Δ[1] : SSet.{v}).obj U) i))

lemma zp_last {n : ℕ} (z : (cube.{v} n).obj U) (a : (Δ[1] : SSet.{v}).obj U) : zp z a (Fin.last _) = a :=
  Fin.lastCases_last

lemma zp_zero {n : ℕ} (z : (cube.{v} n).obj U) (a : (Δ[1] : SSet.{v}).obj U) : zp z a 0 = CubeNerve.cst 1 U := by
  rw [show (0 : Fin (n + 1 + 1)) = (0 : Fin (n + 1)).castSucc from rfl]
  unfold zp
  rw [Fin.lastCases_castSucc]
  rfl

lemma zp_pos {n : ℕ} (z : (cube.{v} n).obj U) (a : (Δ[1] : SSet.{v}).obj U) (i : Fin n) :
    zp z a i.succ.castSucc = z i := by
  unfold zp
  rw [Fin.lastCases_castSucc]
  rfl

lemma zp_map {n : ℕ} {V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (z : (cube.{v} n).obj U) (a : (Δ[1] : SSet.{v}).obj U)
    (i : Fin (n + 1 + 1)) : (Δ[1] : SSet.{v}).map θ (zp z a i) = zp ((cube.{v} n).map θ z) ((Δ[1] : SSet.{v}).map θ a) i := by
  induction i using Fin.lastCases with
  | last => rw [zp_last, zp_last]
  | cast i =>
    induction i using Fin.cases with
    | zero => rw [show ((0 : Fin (n + 1)).castSucc) = (0 : Fin (n + 1 + 1)) from rfl, zp_zero, zp_zero]; rfl
    | succ i => rw [zp_pos, zp_pos]; rfl

/-- The suffix values of a cube point of `(Δ[1])^B`, extended by `0`. -/
def wext {m : ℕ} {B : Finset (Fin (m + 1))} (c : (Cb.{v} B).obj U) (j : Fin (m + 1)) : (Δ[1] : SSet.{v}).obj U :=
  if hj : j ∈ B then cv c (crd j hj) else CubeNerve.cst 0 U

lemma wext_mem {m : ℕ} {B : Finset (Fin (m + 1))} (c : (Cb.{v} B).obj U) {j : Fin (m + 1)} (hj : j ∈ B) :
    wext c j = cv c (crd j hj) := dite_eq_left hj

lemma wext_map {m : ℕ} {B : Finset (Fin (m + 1))} {V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (c : (Cb.{v} B).obj U)
    (j : Fin (m + 1)) : (Δ[1] : SSet.{v}).map θ (wext c j) = wext ((Cb.{v} B).map θ c) j := by
  unfold wext
  split_ifs <;> rfl

end Global

/-! ### The coordinate sets -/

section Sets

universe w

variable {m n : ℕ} {K : (Δ[m] : SSet.{w}).Subcomplex}

open scoped Classical in
/-- The coordinates `1, …, n, n + 1` and the suffix face `B` of the interval `[0, t]`. -/
noncomputable def Mg (n : ℕ) (B : Finset (Fin (m + 1))) : Finset (Fin (n + 1 + 1 + m + 1)) :=
  Finset.univ.filter fun k => pv m (0 : Fin (n + 1 + 1)) < k ∧ ∀ j, k = sv (n + 1) j → j ∈ B

lemma mem_Mg {B : Finset (Fin (m + 1))} {k : Fin (n + 1 + 1 + m + 1)} :
    k ∈ Mg n B ↔ pv m (0 : Fin (n + 1 + 1)) < k ∧ ∀ j, k = sv (n + 1) j → j ∈ B := by
  classical
  simp [Mg]

lemma pv_mem_Mg {B : Finset (Fin (m + 1))} {i : Fin (n + 1 + 1)} (hi : i ≠ 0) : pv m i ∈ Mg n B :=
  mem_Mg.2 ⟨pv_lt_pv.2 (Fin.pos_iff_ne_zero.2 hi), fun j e => absurd e (pv_ne_sv i j)⟩

lemma sv_mem_Mg {B : Finset (Fin (m + 1))} {j : Fin (m + 1)} : sv (n + 1) j ∈ Mg n B ↔ j ∈ B :=
  ⟨fun h => (mem_Mg.1 h).2 j rfl, fun h => mem_Mg.2 ⟨pv_lt_sv _ _, fun j' e => sv_inj.1 e ▸ h⟩⟩

lemma sfP_Mg (B : Finset (Fin (m + 1))) : sfP (Mg n B) = B := by
  ext j; rw [mem_sfP, sv_mem_Mg]

lemma iadm_Mg {t : Fin (m + 1)} {B : Finset (Fin (m + 1))} (hB : Adm K t B) :
    IAdm (join (⊤ : (Δ[n + 1] : SSet.{w}).Subcomplex) K) (pv m 0) (sv (n + 1) t) (Mg n B) where
  le := (pv_lt_sv _ _).le
  btw k hk := by
    refine ⟨(mem_Mg.1 hk).1, ?_⟩
    rcases vcases (m := m) k with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact pv_lt_sv _ _
    · exact sv_lt_sv.2 (hB.lt j ((mem_Mg.1 hk).2 j rfl))
  face := by
    refine face_join_of' ?_
    rw [sfP_insert_pv, sfP_insert_sv, sfP_Mg]
    exact hB.face

open scoped Classical in
/-- The coordinates `1, …, n` of the interval `[0, n + 1]`. -/
noncomputable def Mp (n m : ℕ) : Finset (Fin (n + 1 + 1 + m + 1)) :=
  Finset.univ.filter fun k => pv m (0 : Fin (n + 1 + 1)) < k ∧ k < pv m (Fin.last (n + 1))

lemma mem_Mp {k : Fin (n + 1 + 1 + m + 1)} :
    k ∈ Mp n m ↔ pv m (0 : Fin (n + 1 + 1)) < k ∧ k < pv m (Fin.last (n + 1)) := by
  classical
  simp [Mp]

lemma sfP_Mp : sfP (Mp n m) = ∅ := by
  ext j
  rw [mem_sfP, mem_Mp]
  simp only [Finset.notMem_empty, iff_false, not_and]
  exact fun _ h => absurd h (not_lt.2 (pv_lt_sv _ _).le)

lemma iadm_Mp : IAdm (join (⊤ : (Δ[n + 1] : SSet.{w}).Subcomplex) K) (pv m 0) (pv m (Fin.last (n + 1))) (Mp n m) where
  le := pv_le_pv.2 (Fin.zero_le _)
  btw k hk := mem_Mp.1 hk
  face := by
    refine face_join_of' ?_
    rw [sfP_insert_pv, sfP_insert_pv, sfP_Mp, stdSimplex.face_empty]
    exact bot_le

end Sets

/-! ### The assembled cube points -/

section Asm

variable {m n : ℕ}

/-- **The cube point of the interval `[0, t]`**: `((a, z), c) ↦ (z, a, c)` in global coordinates. -/
noncomputable def asmG (B : Finset (Fin (m + 1))) : ((Δ[1] : SSet.{v}) ⊗ cube.{v} n) ⊗ Cb.{v} B ⟶ Cb.{v} (Mg n B) where
  app U := ↾fun azc => gc (glo (zp azc.1.2 azc.1.1) (wext azc.2)) (Mg n B)
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun azc => funext fun k => by
    obtain ⟨⟨a, z⟩, c⟩ := azc
    change glo (zp ((cube.{v} n).map θ z) ((Δ[1] : SSet.{v}).map θ a)) (wext ((Cb.{v} B).map θ c)) k.1.down =
      (Δ[1] : SSet.{v}).map θ (glo (zp z a) (wext c) k.1.down)
    rw [glo_map]
    congr 1
    · funext i; exact (zp_map θ z a i).symm
    · funext j; exact (wext_map θ c j).symm

lemma asmG_app (B : Finset (Fin (m + 1))) {U : SimplexCategoryᵒᵖ} (a : (Δ[1] : SSet.{v}).obj U)
    (z : (cube.{v} n).obj U) (c : (Cb.{v} B).obj U) :
    (asmG B).app U (((a, z), c) : (((Δ[1] : SSet.{v}) ⊗ cube.{v} n) ⊗ Cb.{v} B : SSet.{v}).obj U) =
      gc (glo (zp z a) (wext c)) (Mg n B) := rfl

/-- **The cube point of the interval `[0, n + 1]`.** -/
noncomputable def asmF : cube.{v} n ⟶ Cb.{v} (Mp n m) where
  app U := ↾fun z => gc (glo (zp z (CubeNerve.cst 0 U)) (fun _ => CubeNerve.cst 0 U)) (Mp n m)
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun z => funext fun k => by
    change glo (zp ((cube.{v} n).map θ z) (CubeNerve.cst 0 V)) (fun _ => CubeNerve.cst 0 V) k.1.down =
      (Δ[1] : SSet.{v}).map θ (glo (zp z (CubeNerve.cst 0 U)) (fun _ => CubeNerve.cst 0 U) k.1.down)
    rw [glo_map]
    congr 1
    funext i; exact (zp_map θ z (CubeNerve.cst 0 U) i).symm

lemma asmF_app {U : SimplexCategoryᵒᵖ} (z : (cube.{v} n).obj U) :
    (asmF (m := m)).app U z = gc (glo (zp z (CubeNerve.cst 0 U)) (fun _ => CubeNerve.cst 0 U)) (Mp n m) := rfl

end Asm

end SufComma

end StableAdams.SectionedFibrationClassification
