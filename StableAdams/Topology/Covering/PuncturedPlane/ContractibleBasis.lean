module

public import StableAdams.Topology.Homotopy.SerreFibration.FiberCohomologyLocalSystem
public import StableAdams.Topology.Covering.PuncturedPlane.Cohomology
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The punctured line as a base: contractible basis, slit pieces and side-pattern pieces

For finitely many points `aⱼ` with distinct real parts, `ℂ ∖ {aⱼ}`:

* `isOpen_Punct`, `preconnected_Punct`: is open and (path) connected (Mathlib, rank `2 > 1`);
* `slitD`, `slitU`: the downward/upward slit planes, contractible basic sets covering it;
* `sidePiece d`: the pieces of their intersection with fixed side pattern `d`, convex hence contractible.
-/

noncomputable section

open Set Topology

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {n : ℕ} (a : Fin n → ℂ)

lemma Punct_eq_compl : Punct a = (Set.range a)ᶜ := by
  ext z; simp [Punct, eq_comm]

lemma isOpen_Punct : IsOpen (Punct a) := by
  rw [Punct_eq_compl]; exact (Set.finite_range a).isClosed.isOpen_compl

lemma isPathConnected_Punct : IsPathConnected (Punct a) := by
  rw [Punct_eq_compl]
  exact (Set.finite_range a).countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)

instance preconnected_Punct : PreconnectedSpace (Punct a) :=
  Subtype.preconnectedSpace (isPathConnected_Punct a).isConnected.isPreconnected

/-- The downward slit plane, inside the punctured line. -/
def slitD : Set (Punct a) := (Subtype.val : Punct a → ℂ) ⁻¹' slitDown a

/-- The upward slit plane, inside the punctured line. -/
def slitU : Set (Punct a) := (Subtype.val : Punct a → ℂ) ⁻¹' slitUp a

lemma slitDown_sub : slitDown a ⊆ Punct a := fun _ hz j => ne_of_mem_slitDown a hz j

lemma slitUp_sub : slitUp a ⊆ Punct a := fun _ hz j => ne_of_mem_slitUp a hz j

lemma slitD_mem : slitD a ∈ contrBasis (Punct a) := by
  refine ⟨(isOpen_slitDown a).preimage continuous_subtype_val, ?_, ?_⟩
  · have := contractible_slitDown a
    obtain ⟨z⟩ := (inferInstance : Nonempty (slitDown a))
    exact ⟨⟨z.1, slitDown_sub a z.2⟩, z.2⟩
  · have := contractible_slitDown a
    let e : slitD a ≃ₜ slitDown a :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun z => ⟨⟨z.1, slitDown_sub a z.2⟩, z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _) }
    exact e.contractibleSpace

lemma slitU_mem : slitU a ∈ contrBasis (Punct a) := by
  refine ⟨(isOpen_slitUp a).preimage continuous_subtype_val, ?_, ?_⟩
  · have := contractible_slitUp a
    obtain ⟨z⟩ := (inferInstance : Nonempty (slitUp a))
    exact ⟨⟨z.1, slitUp_sub a z.2⟩, z.2⟩
  · have := contractible_slitUp a
    let e : slitU a ≃ₜ slitUp a :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun z => ⟨⟨z.1, slitUp_sub a z.2⟩, z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _) }
    exact e.contractibleSpace

lemma slit_cover (hre : Function.Injective fun j => (a j).re) : slitD a ∪ slitU a = univ := by
  refine eq_univ_of_forall fun y => ?_
  have : y.1 ∈ slitDown a ∪ slitUp a := by rw [slitDown_union_slitUp hre]; exact y.2
  exact this

/-- The side pattern pieces of the overlap. -/
def sidePiece (d : Fin n → Bool) : Set (Punct a) :=
  (Subtype.val : Punct a → ℂ) ⁻¹' {z | z ∈ slitDown a ∩ slitUp a ∧ sidePat a z = d}

lemma isOpen_sidePiece (d : Fin n → Bool) : IsOpen (sidePiece a d) := by
  have heq : {z : ℂ | z ∈ slitDown a ∩ slitUp a ∧ sidePat a z = d} =
      (slitDown a ∩ slitUp a) ∩ ⋂ j, {z : ℂ | (decide ((a j).re < z.re)) = d j} := by
    ext z; simp [sidePat, funext_iff]; tauto
  refine IsOpen.preimage continuous_subtype_val ?_
  rw [heq]
  refine isOpen_iff_forall_mem_open.2 fun z hz => ?_
  have hre := (mem_inter_slit z).1 hz.1
  refine ⟨(slitDown a ∩ slitUp a) ∩ ⋂ j, if d j then {w : ℂ | (a j).re < w.re} else {w : ℂ | w.re < (a j).re},
    fun w hw => ⟨hw.1, mem_iInter.2 fun j => ?_⟩, ?_, ⟨hz.1, mem_iInter.2 fun j => ?_⟩⟩
  · have hj := mem_iInter.1 hw.2 j
    cases hd : d j <;> simp only [hd] at hj ⊢ <;> simp at hj ⊢
    · exact le_of_lt hj
    · exact hj
  · refine ((isOpen_slitDown a).inter (isOpen_slitUp a)).inter (isOpen_iInter_of_finite fun j => ?_)
    cases d j
    · exact isOpen_lt Complex.continuous_re continuous_const
    · exact isOpen_lt continuous_const Complex.continuous_re
  · have hj := mem_iInter.1 hz.2 j
    cases hd : d j <;> simp only [hd, mem_ofPred_eq, decide_eq_true_eq, decide_eq_false_iff_not, not_lt] at hj ⊢
    · exact lt_of_le_of_ne hj (hre j)
    · exact hj

lemma sidePiece_sub_slit (d : Fin n → Bool) : sidePiece a d ⊆ slitD a ∩ slitU a := fun _ hz => hz.1

lemma sidePiece_disjoint (d d' : {d : Fin n → Bool // (sidePiece a d).Nonempty}) (h : d ≠ d') :
    Disjoint (sidePiece a d.1) (sidePiece a d'.1) :=
  Set.disjoint_left.2 fun _ hz hz' => h (Subtype.ext (hz.2.symm.trans hz'.2))

/-- The side pattern of a point of the overlap. -/
def sideOf (v : (slitD a ∩ slitU a : Set (Punct a))) : {d : Fin n → Bool // (sidePiece a d).Nonempty} :=
  ⟨sidePat a v.1.1, v.1, ⟨v.2.1, v.2.2⟩, rfl⟩

lemma mem_sideOf (v : (slitD a ∩ slitU a : Set (Punct a))) : v.1 ∈ sidePiece a (sideOf a v).1 :=
  ⟨⟨v.2.1, v.2.2⟩, rfl⟩

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
