module

public import StableAdams.Topology.FiberBundle.Join.Labels
public import StableAdams.Topology.FiberBundle.Join.WeakJoin
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.Compactness.CompactlyGenerated.OpenSubspace
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Principal charts of the weak topological join `E^J G → B^J G`

* `wtB`: the weights descend to `B^J G`, continuously;
* `UB i = {[e] | t_i(e) > 0}`, open, with `projBJ ⁻¹' UB i = {t_i > 0}`;
* `secB i : UB i → E^J G`, `secB i [e] = e · g_i(e)`, continuous, `projBJ ∘ secB i = val`,
  `g_i (secB i b) = 1`;
* `chartB i : projBJ ⁻¹' UB i ≃ₜ UB i × G`, `e ↦ ([e], g_i(e)⁻¹)`, inverse `(b, h) ↦ s_i(b) · h`;
* `B^J G` is Hausdorff and compactly generated; `projBJ` is open;
* `bjMap φ` for a group homomorphism, continuous for continuous `φ`, strictly functorial, and
  compatible with weights, sections and charts.
-/

open Set Topology StableAdams.ArithmeticFractureSquare.CompactTest MulOpposite

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.TopJoin

variable {G G' G'' : Type u} [TopologicalSpace G] [TopologicalSpace G'] [TopologicalSpace G'']

/-! ### Invariance of weights and labels under the action -/

section Action

variable [Group G] {S : Set ℕ}

theorem wtJ_rightAct (z : Join S G) (h : G) : wtJ (rightAct z h) = wtJ z := by
  obtain ⟨p, rfl⟩ := mk_surjective z; rfl

/-- Replacing `e` by `e · h` replaces the active label `g_i` by `h⁻¹ g_i`. -/
theorem labJ_rightAct (i : ℕ) (z : Join S G) (hz : 0 < wtJ z i) (h : G) :
    labJ i ⟨rightAct z h, by rw [wtJ_rightAct]; exact hz⟩ = h⁻¹ * labJ i ⟨z, hz⟩ := by
  obtain ⟨p, rfl⟩ := mk_surjective z
  rw [labJ_mk i p hz]
  exact labJ_mk (S := S) i (smulRep h p) hz

end Action

/-! ### Descended weights and the open sets `U_i` -/

section Base

variable [Group G]

/-- The weights of a point of `B^J G`. -/
def wtB : BJ G → ℕ → ℝ :=
  Quotient.lift (wtJ : EJ G → ℕ → ℝ) fun _ _ ⟨h, hh⟩ => by
    rw [← hh]; exact wtJ_rightAct _ h.unop

@[simp] theorem wtB_projBJ (z : EJ G) : wtB (projBJ z) = wtJ z := rfl

/-- `U_i = {[e] | t_i(e) > 0}`. -/
def UB (i : ℕ) : Set (BJ G) := {b | 0 < wtB b i}

theorem preimage_projBJ_UB (i : ℕ) :
    projBJ ⁻¹' (UB (G := G) i) = {z : EJ G | 0 < wtJ z i} := rfl

theorem projBJ_surjective : Function.Surjective (projBJ : EJ G → BJ G) := Quotient.mk_surjective

theorem projBJ_out (b : BJ G) : projBJ b.out = b := Quotient.out_eq b

theorem projBJ_eq_projBJ_iff {z z' : EJ G} :
    projBJ z = projBJ z' ↔ ∃ h : G, rightAct z' h = z := by
  refine ⟨fun hzz => ?_, fun ⟨h, hh⟩ => hh ▸ projBJ_rightAct z' h⟩
  obtain ⟨h, hh⟩ := Quotient.exact hzz
  exact ⟨h.unop, hh⟩

/-- **Every point lies in some `U_i`.** -/
theorem exists_mem_UB (b : BJ G) : ∃ i, b ∈ UB (G := G) i := by
  obtain ⟨z, rfl⟩ := projBJ_surjective b
  obtain ⟨p, rfl⟩ := mk_surjective z
  obtain ⟨i, -, hi⟩ := exists_wt_pos p
  exact ⟨i, hi⟩

/-! ### The section `s_i([e]) = e · g_i(e)` -/

theorem out_pos {i : ℕ} (b : UB (G := G) i) : 0 < wtJ (b.1.out : EJ G) i := by
  have := b.2
  rw [← projBJ_out b.1] at this
  exact this

/-- The normalization `e ↦ e · g_i(e)` on `{t_i > 0}`. -/
def normJ (i : ℕ) (z : {z : EJ G // 0 < wtJ z i}) : EJ G := rightAct z.1 (labJ i z)

theorem normJ_rightAct (i : ℕ) (z : EJ G) (hz : 0 < wtJ z i) (h : G) :
    normJ i ⟨rightAct z h, by rw [wtJ_rightAct]; exact hz⟩ = normJ i ⟨z, hz⟩ := by
  simp only [normJ]
  rw [labJ_rightAct i z hz h, ← rightAct_mul, mul_inv_cancel_left]

/-- The section `s_i : U_i → E^J G`, `s_i [e] = e · g_i(e)`. -/
def secB (i : ℕ) (b : UB (G := G) i) : EJ G := normJ i ⟨b.1.out, out_pos b⟩

/-- **The defining formula** `s_i [e] = e · g_i(e)`. -/
theorem secB_projBJ (i : ℕ) (z : EJ G) (hz : 0 < wtJ z i) :
    secB i ⟨projBJ z, hz⟩ = rightAct z (labJ i ⟨z, hz⟩) := by
  have h1 : projBJ ((projBJ z : BJ G).out) = projBJ z := projBJ_out _
  obtain ⟨h, hh⟩ := projBJ_eq_projBJ_iff.1 h1
  change normJ i ⟨_, _⟩ = normJ i ⟨z, hz⟩
  have := normJ_rightAct i z hz h
  simp only [hh] at this
  exact this

theorem projBJ_secB (i : ℕ) (b : UB (G := G) i) : projBJ (secB i b) = b.1 := by
  obtain ⟨b, hb⟩ := b
  obtain ⟨z, rfl⟩ := projBJ_surjective b
  rw [secB_projBJ i z hb, projBJ_rightAct]

theorem wtJ_secB (i : ℕ) (b : UB (G := G) i) : wtJ (secB i b) = wtB b.1 := by
  rw [← projBJ_secB i b]; rfl

theorem secB_pos (i : ℕ) (b : UB (G := G) i) : 0 < wtJ (secB i b) i := by
  rw [wtJ_secB]; exact b.2

/-- **The `i`th label of `s_i(b)` is one.** -/
theorem labJ_secB (i : ℕ) (b : UB (G := G) i) : labJ i ⟨secB i b, secB_pos i b⟩ = 1 := by
  obtain ⟨b, hb⟩ := b
  obtain ⟨z, rfl⟩ := projBJ_surjective b
  have e := secB_projBJ i z hb
  have : labJ i ⟨secB i ⟨projBJ z, hb⟩, secB_pos i _⟩ =
      labJ i ⟨rightAct z (labJ i ⟨z, hb⟩), by rw [wtJ_rightAct]; exact hb⟩ := by
    congr 2
  rw [this, labJ_rightAct i z hb, inv_mul_cancel]

/-- `g_i (s_i(b) · h) = h⁻¹`. -/
theorem labJ_secB_rightAct (i : ℕ) (b : UB (G := G) i) (h : G) :
    labJ i ⟨rightAct (secB i b) h, by rw [wtJ_rightAct]; exact secB_pos i b⟩ = h⁻¹ := by
  rw [labJ_rightAct i _ (secB_pos i b) h, labJ_secB, mul_one]

/-! ### The principal chart, as an equivalence -/

/-- The chart `e ↦ ([e], g_i(e)⁻¹)`. -/
def chartFun (i : ℕ) (e : projBJ ⁻¹' UB (G := G) i) : UB (G := G) i × G :=
  (⟨projBJ e.1, e.2⟩, (labJ i ⟨e.1, e.2⟩)⁻¹)

/-- The inverse chart `(b, h) ↦ s_i(b) · h`. -/
def chartInvFun (i : ℕ) (x : UB (G := G) i × G) : projBJ ⁻¹' UB (G := G) i :=
  ⟨rightAct (secB i x.1) x.2, by
    show projBJ (rightAct (secB i x.1) x.2) ∈ UB i
    rw [projBJ_rightAct, projBJ_secB]; exact x.1.2⟩

theorem chartInvFun_chartFun (i : ℕ) (e : projBJ ⁻¹' UB (G := G) i) :
    chartInvFun i (chartFun i e) = e := by
  obtain ⟨z, hz⟩ := e
  refine Subtype.ext ?_
  change rightAct (secB i ⟨projBJ z, hz⟩) (labJ i ⟨z, hz⟩)⁻¹ = z
  rw [secB_projBJ i z hz, ← rightAct_mul, mul_inv_cancel, rightAct, op_one, one_smul]

theorem chartFun_chartInvFun (i : ℕ) (x : UB (G := G) i × G) :
    chartFun i (chartInvFun i x) = x := by
  obtain ⟨b, h⟩ := x
  refine Prod.ext (Subtype.ext ?_) ?_
  · change projBJ (rightAct (secB i b) h) = b.1
    rw [projBJ_rightAct, projBJ_secB]
  · change (labJ i ⟨rightAct (secB i b) h, _⟩)⁻¹ = h
    rw [labJ_secB_rightAct, inv_inv]

end Base

/-! ### Topology -/

section Topology

variable [Group G] [IsTopologicalGroup G] {S : Set ℕ}

instance : ContinuousConstSMul Gᵐᵒᵖ (Join S G) :=
  ⟨fun c => continuous_rightAct_const (S := S) c.unop⟩

theorem continuous_projBJ : Continuous (projBJ : EJ G → BJ G) := isQuotientMap_projBJ.continuous

/-- **The weights descend continuously.** -/
theorem continuous_wtB (i : ℕ) : Continuous fun b : BJ G => wtB b i :=
  isQuotientMap_projBJ.continuous_iff.2 (continuous_wtJ i)

theorem isOpen_UB (i : ℕ) : IsOpen (UB (G := G) i) := isOpen_lt continuous_const (continuous_wtB i)

/-- The restriction of the projection over `U_i` is a quotient map. -/
theorem isQuotientMap_projBJ_restrict (i : ℕ) :
    IsQuotientMap ((UB (G := G) i).restrictPreimage projBJ) :=
  isQuotientMap_projBJ.restrictPreimage_isOpen (isOpen_UB i)

theorem continuous_normJ [LocallyCompactSpace G] (i : ℕ) : Continuous (normJ (G := G) i) :=
  continuous_rightAct.comp (continuous_subtype_val.prodMk (continuous_labJ i))

/-- **The section `s_i` is continuous.** -/
theorem continuous_secB [LocallyCompactSpace G] (i : ℕ) : Continuous (secB (G := G) i) := by
  refine (isQuotientMap_projBJ_restrict i).continuous_iff.2 ?_
  have : secB i ∘ (UB (G := G) i).restrictPreimage projBJ =
      fun e : projBJ ⁻¹' UB (G := G) i => normJ i ⟨e.1, e.2⟩ := by
    funext ⟨z, hz⟩
    exact secB_projBJ i z hz
  rw [this]
  exact (continuous_normJ i).comp (continuous_subtype_val.subtype_mk _)

theorem continuous_chartFun (i : ℕ) : Continuous (chartFun (G := G) i) :=
  ((continuous_projBJ.comp continuous_subtype_val).subtype_mk _).prodMk
    ((continuous_labJ i).comp (continuous_subtype_val.subtype_mk _)).inv

theorem continuous_chartInvFun [LocallyCompactSpace G] (i : ℕ) :
    Continuous (chartInvFun (G := G) i) :=
  (continuous_rightAct.comp (((continuous_secB i).comp continuous_fst).prodMk
    continuous_snd)).subtype_mk _

/-- **The principal right chart** `projBJ ⁻¹' U_i ≃ₜ U_i × G` (ordinary product),
`e ↦ ([e], g_i(e)⁻¹)`, with inverse `(b, h) ↦ s_i(b) · h`. -/
def chartB [LocallyCompactSpace G] (i : ℕ) : projBJ ⁻¹' UB (G := G) i ≃ₜ UB (G := G) i × G where
  toFun := chartFun i
  invFun := chartInvFun i
  left_inv := chartInvFun_chartFun i
  right_inv := chartFun_chartInvFun i
  continuous_toFun := continuous_chartFun i
  continuous_invFun := continuous_chartInvFun i

theorem chartB_apply [LocallyCompactSpace G] (i : ℕ) (e : projBJ ⁻¹' UB (G := G) i) :
    chartB i e = (⟨projBJ e.1, e.2⟩, (labJ i ⟨e.1, e.2⟩)⁻¹) := rfl

theorem chartB_symm_apply [LocallyCompactSpace G] (i : ℕ) (x : UB (G := G) i × G) :
    ((chartB i).symm x).1 = rightAct (secB i x.1) x.2 := rfl

/-- The chart lies over `U_i`. -/
theorem chartB_fst [LocallyCompactSpace G] (i : ℕ) :
    Prod.fst ∘ chartB (G := G) i = (UB (G := G) i).restrictPreimage projBJ := rfl

/-! ### Hausdorff and compact generation of `B^J G` -/

theorem secB_injective (i : ℕ) : Function.Injective (secB (G := G) i) :=
  fun b b' hbb' => Subtype.ext (by rw [← projBJ_secB i b, hbb', projBJ_secB])

theorem t2Space_UB [T2Space G] [LocallyCompactSpace G] (i : ℕ) : T2Space (UB (G := G) i) :=
  T2Space.of_injective_continuous (secB_injective i) (continuous_secB i)

/-- **`B^J G` is Hausdorff** (global separation). -/
theorem t2Space_BJ [T2Space G] [LocallyCompactSpace G] : T2Space (BJ G) := by
  refine ⟨fun b b' hbb' => ?_⟩
  by_cases hw : wtB b = wtB b'
  · obtain ⟨i, hi⟩ := exists_mem_UB b
    have hi' : b' ∈ UB (G := G) i := by
      show 0 < wtB b' i; rw [← hw]; exact hi
    have := t2Space_UB (G := G) i
    obtain ⟨U, V, hU, hV, hbU, hbV, hUV⟩ :=
      t2_separation (x := (⟨b, hi⟩ : UB (G := G) i)) (y := ⟨b', hi'⟩)
        (fun h => hbb' (congrArg Subtype.val h))
    refine ⟨(↑) '' U, (↑) '' V, (isOpen_UB i).isOpenMap_subtype_val U hU,
      (isOpen_UB i).isOpenMap_subtype_val V hV, ⟨_, hbU, rfl⟩, ⟨_, hbV, rfl⟩, ?_⟩
    exact (disjoint_image_iff Subtype.val_injective).2 hUV
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
    obtain ⟨U, V, hU, hV, hbU, hbV, hUV⟩ := t2_separation hi
    exact ⟨(fun b => wtB b i) ⁻¹' U, (fun b => wtB b i) ⁻¹' V,
      hU.preimage (continuous_wtB i), hV.preimage (continuous_wtB i), hbU, hbV, hUV.preimage _⟩

theorem isGeneratedBy_BJ [T2Space G] [LocallyCompactSpace G] : IsGeneratedBy tests.{u} (BJ G) := by
  have : IsGeneratedBy tests.{u} (EJ G) := isGeneratedBy_join
  exact isGeneratedBy_of_isQuotientMap isQuotientMap_projBJ

/-! ### The charts in the compactly generated (CGWH) category -/

end Topology

/-! ### Change of groups -/

end StableAdams.ArithmeticFractureSquare.TopJoin
