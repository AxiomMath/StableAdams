module

public import StableAdams.AlgebraicTopology.KTheory.VectorBundle.ClopenSplitting
public import StableAdams.AlgebraicTopology.KTheory.VectorBundle.TelescopeComparison
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.KTheory.Telescope.StageLifting
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The group completion of locally-constant-rank classes is `[X, T]` for every compact `X`

The classes of `VectC` have a single global rank. Here the classes have locally constant rank and
**no connectivity or nonemptiness hypothesis is needed**.

For a compact space `X`:

* `telClassS k v`: the class of `x ↦ stgT k (g x)` for `v = [g]` (the virtual class `v − k[ℂ]`), with
  `telClassS_line : telClassS (k+1) ([ℂ] + v) = telClassS k v`;
* `cplKS`, `cplWS`: chosen complements (`exists_complementS'`);
* **`telCmpKS : KZeroS X → TCls X`**, `[a] − [b] ↦ telClassS (cplKS b) (a + cplWS b)`, well defined, with
  **`telCmpKS_of`**: on classes it is the stage-zero map;
* **`telCmpKS_surjective`** (`exists_liftTel`, no single-rank reduction), **`telCmpKS_injective`**
  (`stageS_eq`), **`kzeroTelEquivS : KZeroS X ≃ TCls X`**;
* **`tvrank_telCmpKS`**: the virtual rank of the image is the locally constant virtual rank
  `rankKS`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Set Function Topology
open scoped unitInterval

namespace StableAdams.ConnectiveComplexKTheory.KGeom

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

/-- **The virtual class `v − k[ℂ]` of a class of locally constant rank.** -/
def telClassS (k : ℕ) : VectS X → TCls X :=
  Quotient.map ((stgTCs k).comp ·) fun _ _ h => ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl _) h

theorem telClassS_mk (k : ℕ) (g : C(X, MS)) : telClassS k (⟦g⟧ : VectS X) = ⟦(stgTCs k).comp g⟧ := rfl

theorem telClassS_line (k : ℕ) (v : VectS X) : telClassS (k + 1) (vlineS + v) = telClassS k v := by
  induction v using Quotient.inductionOn with | h g => ?_
  rw [← vclassS_shift g, telClassS_mk, telClassS_mk]
  exact congrArg _ (ContinuousMap.ext fun x => stgT_shiftT k (g x))

theorem telClassS_lines (k j : ℕ) (u : VectS X) : telClassS (k + j) (j • vlineS + u) = telClassS k u := by
  induction j with
  | zero => rw [zero_nsmul, zero_add, Nat.add_zero]
  | succ j ih =>
    rw [succ_nsmul', add_assoc, ← Nat.add_assoc, telClassS_line, ih]

/-- The rank of a chosen trivializing complement. -/
def cplKS (v : VectS X) : ℕ := (exists_complementS' v).choose

/-- A chosen complement. -/
def cplWS (v : VectS X) : VectS X := (exists_complementS' v).choose_spec.choose

theorem cplS_spec (v : VectS X) : v + cplWS v = cplKS v • vlineS :=
  (exists_complementS' v).choose_spec.choose_spec

/-- The comparison on representatives. -/
def telCmp0S (a : VectS X) (b : (⊤ : AddSubmonoid (VectS X))) : TCls X := telClassS (cplKS b.1) (a + cplWS b.1)

theorem telCmp0S_wd {a c : VectS X} {b d : (⊤ : AddSubmonoid (VectS X))}
    (h : AddLocalization.r ⊤ (a, b) (c, d)) : telCmp0S a b = telCmp0S c d := by
  obtain ⟨e, he⟩ := AddLocalization.r_iff_exists.1 h
  change e.1 + (d.1 + a) = e.1 + (b.1 + c) at he
  unfold telCmp0S
  have h1 := telClassS_lines (cplKS b.1) (cplKS d.1 + cplKS e.1) (a + cplWS b.1)
  have h2 := telClassS_lines (cplKS d.1) (cplKS b.1 + cplKS e.1) (c + cplWS d.1)
  rw [← h1, ← h2, show cplKS d.1 + (cplKS b.1 + cplKS e.1) = cplKS b.1 + (cplKS d.1 + cplKS e.1) by omega]
  congr 1
  rw [add_nsmul, add_nsmul, ← cplS_spec d.1, ← cplS_spec e.1, ← cplS_spec b.1]
  calc d.1 + cplWS d.1 + (e.1 + cplWS e.1) + (a + cplWS b.1)
      = e.1 + (d.1 + a) + (cplWS d.1 + cplWS e.1 + cplWS b.1) := by abel
    _ = e.1 + (b.1 + c) + (cplWS d.1 + cplWS e.1 + cplWS b.1) := by rw [he]
    _ = b.1 + cplWS b.1 + (e.1 + cplWS e.1) + (c + cplWS d.1) := by abel

/-- **The comparison of the group completion with homotopy classes into the telescope.** -/
def telCmpKS (x : KZeroS X) : TCls X := AddLocalization.liftOn x telCmp0S telCmp0S_wd

theorem telCmpKS_mk (a : VectS X) (b : (⊤ : AddSubmonoid (VectS X))) :
    telCmpKS (AddLocalization.mk a b) = telClassS (cplKS b.1) (a + cplWS b.1) := rfl

/-- **On classes the comparison is the stage-zero map.** -/
theorem telCmpKS_of (v : VectS X) : telCmpKS (Algebra.GrothendieckAddGroup.of v) = telClassS 0 v := by
  change telCmpKS (AddLocalization.mk v 0) = _
  rw [telCmpKS_mk]
  have h := cplS_spec (0 : VectS X)
  rw [zero_add] at h
  change telClassS (cplKS (0 : VectS X)) (v + cplWS 0) = _
  rw [h, add_comm, ← telClassS_lines 0 (cplKS (0 : VectS X)) v, Nat.zero_add]

theorem telCmpKS_mk_lines (v : VectS X) (M : ℕ) :
    telCmpKS (AddLocalization.mk v ⟨M • vlineS, AddSubmonoid.mem_top _⟩) = telClassS M v := by
  rw [telCmpKS_mk]
  have hs := cplS_spec (M • (vlineS : VectS X))
  change telClassS (cplKS (M • vlineS)) (v + cplWS (M • vlineS)) = _
  rw [← telClassS_lines (cplKS (M • vlineS)) M (v + cplWS (M • vlineS)),
    show M • vlineS + (v + cplWS (M • vlineS)) = cplKS (M • vlineS) • vlineS + v by rw [← hs]; abel,
    Nat.add_comm, telClassS_lines]

/-- **Surjectivity, over every compact space.** -/
theorem telCmpKS_surjective : Surjective (telCmpKS (X := X)) := by
  intro c
  induction c using Quotient.inductionOn with | h F => ?_
  obtain ⟨M, g, hg⟩ := exists_liftTel F
  refine ⟨AddLocalization.mk ⟦g⟧ ⟨M • vlineS, AddSubmonoid.mem_top _⟩, ?_⟩
  rw [telCmpKS_mk_lines, telClassS_mk]
  exact congrArg _ (ContinuousMap.ext hg)

/-- **Homotopic stage representatives are stably equal.** -/
theorem stageS_eq {g g' : C(X, MS)} {k k' : ℕ} (h : ((stgTCs k).comp g).Homotopic ((stgTCs k').comp g')) :
    ∃ j j' : ℕ, k + j = k' + j' ∧ j • vlineS + (⟦g⟧ : VectS X) = j' • vlineS + ⟦g'⟧ := by
  obtain ⟨H⟩ := h
  obtain ⟨M, Gl, hGl⟩ := exists_liftTel H.toContinuousMap
  let G' : C(I × X, MS) := (shItC (k + k')).comp Gl
  have hG' : ∀ p, stgT (M + (k + k')) (G' p) = H p := fun p => (stgT_shIt M (Gl p) (k + k')).trans (hGl p)
  have e0 : ∀ x, G' (0, x) = (shItC (M + k')).comp g x := fun x => by
    apply stgT_injective (M + (k + k'))
    rw [hG', H.apply_zero]
    have := stgT_shIt k (g x) (M + k')
    rw [show k + (M + k') = M + (k + k') by omega] at this
    exact this.symm
  have e1 : ∀ x, G' (1, x) = (shItC (M + k)).comp g' x := fun x => by
    apply stgT_injective (M + (k + k'))
    rw [hG', H.apply_one]
    have := stgT_shIt k' (g' x) (M + k)
    rw [show k' + (M + k) = M + (k + k') by omega] at this
    exact this.symm
  have hs : (⟦(shItC (M + k')).comp g⟧ : VectS X) = ⟦(shItC (M + k)).comp g'⟧ :=
    Quotient.sound ⟨⟨G', e0, e1⟩⟩
  rw [vclassS_shIt, vclassS_shIt] at hs
  exact ⟨M + k', M + k, by omega, hs⟩

theorem mkKS_eq (a : VectS X) (b : (⊤ : AddSubmonoid (VectS X))) :
    AddLocalization.mk a b = Algebra.GrothendieckAddGroup.of a - Algebra.GrothendieckAddGroup.of b.1 := by
  change _ = AddLocalization.mk a 0 - AddLocalization.mk b.1 0
  rw [Algebra.GrothendieckAddGroup.mk_sub_mk]
  congr 1
  · simp
  · exact Subtype.ext (zero_add _).symm

/-- **Injectivity, over every compact space.** -/
theorem telCmpKS_injective : Injective (telCmpKS (X := X)) := by
  intro x y hxy
  induction x using AddLocalization.ind with | H p => ?_
  induction y using AddLocalization.ind with | H q => ?_
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  rw [telCmpKS_mk, telCmpKS_mk] at hxy
  have hb := cplS_spec b.1
  have hd := cplS_spec d.1
  generalize hv : a + cplWS b.1 = v at hxy
  generalize hv' : c + cplWS d.1 = v' at hxy
  induction v using Quotient.inductionOn with | h f => ?_
  induction v' using Quotient.inductionOn with | h f' => ?_
  have hh : ((stgTCs (cplKS b.1)).comp f).Homotopic ((stgTCs (cplKS d.1)).comp f') := Quotient.exact hxy
  obtain ⟨j, j', hj, he⟩ := stageS_eq hh
  rw [← hv, ← hv'] at he
  rw [mkKS_eq, mkKS_eq]
  set O := Algebra.GrothendieckAddGroup.of (M := VectS X)
  have hO := congrArg O he
  have hbO := congrArg O hb
  have hdO := congrArg O hd
  simp only [map_add, map_nsmul] at hO hbO hdO
  rw [sub_eq_sub_iff_add_eq_add]
  apply add_right_cancel (b := O (cplWS b.1) + O (cplWS d.1) + j • O vlineS)
  calc O a + O d.1 + (O (cplWS b.1) + O (cplWS d.1) + j • O vlineS)
      = (j • O vlineS + (O a + O (cplWS b.1))) + (O d.1 + O (cplWS d.1)) := by abel
    _ = (j' • O vlineS + (O c + O (cplWS d.1))) + cplKS d.1 • O vlineS := by rw [hO, hdO]
    _ = O c + O (cplWS d.1) + (cplKS d.1 + j') • O vlineS := by rw [add_nsmul]; abel
    _ = O c + O (cplWS d.1) + (cplKS b.1 + j) • O vlineS := by rw [hj]
    _ = O c + O (cplWS d.1) + (O b.1 + O (cplWS b.1)) + j • O vlineS := by rw [add_nsmul, ← hbO]; abel
    _ = O c + O b.1 + (O (cplWS b.1) + O (cplWS d.1) + j • O vlineS) := by abel

/-- **`KZeroS X ≃ [X, T]` for every compact `X`** (empty and disconnected bases included). -/
def kzeroTelEquivS : KZeroS X ≃ TCls X := Equiv.ofBijective _ ⟨telCmpKS_injective, telCmpKS_surjective⟩

theorem kzeroTelEquivS_apply (x : KZeroS X) : kzeroTelEquivS x = telCmpKS x := rfl

/-! ### Locally constant virtual rank -/

theorem tvrank_telClassS (k : ℕ) (v : VectS X) : tvrank (telClassS k v) = fun x => (rankS v x : ℤ) - k := by
  induction v using Quotient.inductionOn with | h g => ?_
  funext x
  exact vrank_stgT k (g x)

theorem rankKS_mk (a : VectS X) (b : (⊤ : AddSubmonoid (VectS X))) (x : X) :
    rankKS (AddLocalization.mk a b) x = (rankS a x : ℤ) - rankS b.1 x := by
  rw [mkKS_eq, map_sub, Pi.sub_apply, rankKS_of, rankKS_of]

theorem rankS_line (x : X) : rankS (vlineS : VectS X) x = 1 := rfl

/-- **The comparison carries the locally constant virtual rank to the virtual rank of the telescope.** -/
theorem tvrank_telCmpKS (x : KZeroS X) : tvrank (telCmpKS x) = rankKS x := by
  induction x using AddLocalization.ind with | H y => ?_
  obtain ⟨a, b⟩ := y
  rw [telCmpKS_mk, tvrank_telClassS]
  funext z
  rw [rankKS_mk]
  have h := congrArg (fun v : VectS X => (rankS v z : ℤ)) (cplS_spec b.1)
  simp only [map_add, map_nsmul, Pi.add_apply, Pi.smul_apply, rankS_line, smul_eq_mul, mul_one] at h
  simp only [map_add, Pi.add_apply]
  push_cast at h ⊢
  omega

end StableAdams.ConnectiveComplexKTheory.KGeom
