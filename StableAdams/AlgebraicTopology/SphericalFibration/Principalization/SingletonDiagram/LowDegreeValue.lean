module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.MatchingObject
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.SingletonTuples
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Low-degree values from `K`-coordinates

For `U ⊆ S` of rigid degree `≤ 1` and a point `z ∈ K(S)`:

* `oneCoord`: the coordinate `j` with `U = {0, j}` (degree `1`);
* `lowVal U z ∈ E(U)`: `E({0} ⟶ U)(b)` in degree `0`, `E({0, j} ⟶ U)(z_j)` in degree `1`;
* `lowVal_retr`: compatibility with retractions between such `U`; `lowVal_mt`: for a matching tuple
  `e` with `q_S e = z`, `lowVal U z = e_U`; `lowVal_rSet`: for `x ∈ E(S)`,
  `lowVal U (r_S x) = E(S ⟶ U) x`; `lowVal_zero`, `lowVal_sing`; `continuous_lowVal`.
-/

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

variable {n : ℕ} {E : Rig n ⥤ TopCat.{u}}

theorem carrier_eq_zero {U : Rig n} (h : RigidSubset.deg U = 0) : U.carrier = (zero n).carrier := by
  unfold RigidSubset.deg at h
  rw [Finset.card_eq_zero] at h
  ext x
  constructor
  · intro hx
    by_contra hx0
    have : x ∈ U.carrier.erase 0 := Finset.mem_erase.2 ⟨by simpa [zero] using hx0, hx⟩
    rw [h] at this; exact Finset.notMem_empty _ this
  · intro hx; rw [show x = 0 by simpa [zero] using hx]; exact U.base_mem

theorem exists_one {U : Rig n} (h : RigidSubset.deg U = 1) :
    ∃ a, a ≠ 0 ∧ U.carrier = {0, a} := by
  unfold RigidSubset.deg at h
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
  have haU : a ∈ U.carrier.erase 0 := by rw [ha]; exact Finset.mem_singleton_self a
  refine ⟨a, (Finset.mem_erase.1 haU).1, ?_⟩
  rw [← Finset.insert_erase U.base_mem, ha]

/-- The coordinate of a degree-one subset. -/
def oneCoord {S U : Rig n} (hU : U.carrier ⊆ S.carrier) (h : RigidSubset.deg U = 1) : Crd S :=
  ⟨(exists_one h).choose.pred (exists_one h).choose_spec.1, by
    rw [Fin.succ_pred]
    exact hU ((Finset.ext_iff.1 (exists_one h).choose_spec.2 _).2
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩

theorem sing_oneCoord {S U : Rig n} (hU : U.carrier ⊆ S.carrier) (h : RigidSubset.deg U = 1) :
    (sing (oneCoord hU h).1).carrier = U.carrier := by
  refine Eq.trans ?_ (exists_one h).choose_spec.2.symm
  simp [sing, oneCoord]

theorem deg_sing (i : Fin n) : RigidSubset.deg (sing i) = 1 := by
  unfold RigidSubset.deg sing
  rw [Finset.erase_insert_eq_erase, Finset.erase_eq_of_notMem
    (fun h => Fin.succ_ne_zero i (Finset.mem_singleton.1 h).symm)]
  rfl

theorem oneCoord_sing {S : Rig n} (j : Crd S) :
    oneCoord (sing_subset j) (deg_sing j.1) = j := by
  apply Subtype.ext
  have h := sing_oneCoord (sing_subset j) (deg_sing j.1)
  have hj : (oneCoord (sing_subset j) (deg_sing j.1)).1.succ ∈ (sing j.1).carrier := by
    rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have := crd_sing_eq ⟨(oneCoord (sing_subset j) (deg_sing j.1)).1, hj⟩
  exact this

/-- **Low-degree values.** -/
def lowVal {S : Rig n} (U : Rig n) (hU : U.carrier ⊆ S.carrier) (z : KSet E S) : E.obj U :=
  if h : RigidSubset.deg U = 1 then
    E.map (RigidSubset.incl (sing_oneCoord hU h).le) (z.1.2 (oneCoord hU h))
  else E.map (incl0 U) z.1.1

theorem continuous_lowVal {S : Rig n} (U : Rig n) (hU : U.carrier ⊆ S.carrier) :
    Continuous (lowVal (E := E) U hU) := by
  unfold lowVal
  split_ifs
  · exact (E.map _).hom.continuous.comp ((continuous_apply _).comp (continuous_snd.comp
      continuous_subtype_val))
  · exact (E.map _).hom.continuous.comp (continuous_fst.comp continuous_subtype_val)

theorem incl_comp_retr_eq {A U V : Rig n} (h₁ : A.carrier ⊆ U.carrier) (h₂ : V.carrier ⊆ U.carrier)
    (h₃ : A.carrier ∩ V.carrier = (zero n).carrier) :
    (RigidSubset.incl h₁ : A ⟶ U) ≫ RigidSubset.retr h₂ = retr0 A ≫ incl0 V :=
  RigidSubset.hom_ext (by
    simp only [RigidSubset.comp_supp, RigidSubset.incl, RigidSubset.retr, retr0, incl0, h₃]
    simp [zero])

/-- The base point of a degree-`≤ 1` value. -/
theorem pr_lowVal {S : Rig n} (U : Rig n) (hU : U.carrier ⊆ S.carrier) (z : KSet E S) :
    pr E U (lowVal U hU z) = z.1.1 := by
  unfold lowVal
  split_ifs
  · rw [pr_map]; exact z.2 _
  · exact pr_sec E U z.1.1

theorem deg_le_of_subset {U V : Rig n} (h : V.carrier ⊆ U.carrier) :
    RigidSubset.deg V ≤ RigidSubset.deg U :=
  Finset.card_le_card (Finset.erase_subset_erase _ h)

theorem eq_of_subset_deg {U V : Rig n} (h : V.carrier ⊆ U.carrier)
    (hd : RigidSubset.deg U ≤ RigidSubset.deg V) : V = U := by
  by_contra hne
  have hss : V.carrier ⊂ U.carrier := ⟨h, fun h' => hne (RigidSubset.ext (Finset.Subset.antisymm h h'))⟩
  have := RigidSubset.deg_lt_of_ssubset hss
  omega

theorem retr_self {U : Rig n} (h : U.carrier ⊆ U.carrier) : (RigidSubset.retr h : U ⟶ U) = 𝟙 U :=
  RigidSubset.hom_ext rfl

theorem incl_self {U : Rig n} (h : U.carrier ⊆ U.carrier) : (RigidSubset.incl h : U ⟶ U) = 𝟙 U :=
  RigidSubset.hom_ext rfl

theorem map_incl_coord {S : Rig n} (z : KSet E S) {c j : Crd S} (hc : c = j)
    (h' : (sing c.1).carrier ⊆ (sing j.1).carrier) :
    E.map (RigidSubset.incl h') (z.1.2 c) = z.1.2 j := by
  subst hc
  rw [incl_self, E.map_id]; rfl

/-- `lowVal` at `{0}`. -/
theorem lowVal_zero {S : Rig n} (z : KSet E S) : lowVal (zero n) (zero_subset S) z = z.1.1 := by
  unfold lowVal
  rw [dite_eq_right (by unfold RigidSubset.deg zero; simp)]
  show E.map (incl0 (zero n)) z.1.1 = z.1.1
  rw [show incl0 (zero n) = 𝟙 _ from RigidSubset.hom_ext rfl, E.map_id]; rfl

/-- `lowVal` at `{0, j}`. -/
theorem lowVal_sing {S : Rig n} (z : KSet E S) (j : Crd S) :
    lowVal (sing j.1) (sing_subset j) z = z.1.2 j := by
  unfold lowVal
  rw [dite_eq_left (deg_sing j.1)]
  exact map_incl_coord z (oneCoord_sing j) _

/-- **Compatibility with retractions.** -/
theorem lowVal_retr {S U V : Rig n} (hU : U.carrier ⊆ S.carrier) (hV : V.carrier ⊆ S.carrier)
    (hVU : V.carrier ⊆ U.carrier) (hd : RigidSubset.deg U ≤ 1) (z : KSet E S) :
    E.map (RigidSubset.retr hVU) (lowVal U hU z) = lowVal V hV z := by
  by_cases hdV : RigidSubset.deg U ≤ RigidSubset.deg V
  · obtain rfl := eq_of_subset_deg hVU hdV
    rw [retr_self, E.map_id]; rfl
  · have hV0 : RigidSubset.deg V = 0 := by have := deg_le_of_subset hVU; omega
    have hU1 : RigidSubset.deg U = 1 := by omega
    have hV0' := carrier_eq_zero hV0
    have hlv : lowVal V hV z = E.map (incl0 V) z.1.1 := by
      unfold lowVal; rw [dite_eq_right (by omega)]
    rw [hlv]
    unfold lowVal
    rw [dite_eq_left hU1, ← ConcreteCategory.comp_apply, ← E.map_comp,
      incl_comp_retr_eq _ _ (by rw [hV0', sing_oneCoord hU hU1]; simp [zero, U.base_mem]),
      E.map_comp, ConcreteCategory.comp_apply]
    show E.map (incl0 V) (pr E _ (z.1.2 _)) = _
    rw [z.2]

/-- **`lowVal` on the comparison `r_S`.** -/
theorem lowVal_rSet {S U : Rig n} (hU : U.carrier ⊆ S.carrier) (hd : RigidSubset.deg U ≤ 1)
    (x : E.obj S) :
    lowVal U hU (rSet E S x) = E.map (RigidSubset.retr hU) x := by
  unfold lowVal
  split_ifs with h
  · show E.map _ (E.map (retrS S _) x) = _
    rw [← ConcreteCategory.comp_apply, ← E.map_comp]
    refine congrArg (fun f => (E.map f) x) (RigidSubset.hom_ext ?_)
    show (sing (oneCoord hU h).1).carrier ∩ (sing (oneCoord hU h).1).carrier = U.carrier
    rw [Finset.inter_self]; exact sing_oneCoord hU h
  · show E.map (incl0 U) (E.map (retr0 S) x) = _
    rw [← ConcreteCategory.comp_apply, ← E.map_comp]
    have h0 : RigidSubset.deg U = 0 := by omega
    refine congrArg (fun f => (E.map f) x) (RigidSubset.hom_ext ?_)
    show (zero n).carrier ∩ (zero n).carrier = U.carrier
    rw [Finset.inter_self, carrier_eq_zero h0]

/-- **`lowVal` on matching tuples.** -/
theorem lowVal_mt {S : Rig n} (hS : 2 ≤ RigidSubset.deg S) (e : MSet E S) (U : PSub S)
    (hd : RigidSubset.deg U.1 ≤ 1) : lowVal U.1 U.2.1 (qSet hS e) = e.1 U := by
  unfold lowVal
  split_ifs with h
  · have hs : (sing (oneCoord U.2.1 h).1).carrier ⊂ S.carrier := sing_ssubset hS _
    have hc := e.2 U ⟨_, hs⟩ (sing_oneCoord U.2.1 h).le
    show E.map _ (e.1 ⟨_, hs⟩) = _
    rw [← hc, ← ConcreteCategory.comp_apply, ← E.map_comp,
      show (RigidSubset.retr (sing_oneCoord U.2.1 h).le ≫ RigidSubset.incl (sing_oneCoord U.2.1 h).le :
        U.1 ⟶ U.1) = 𝟙 _ from RigidSubset.hom_ext (by
          simp only [RigidSubset.comp_supp, RigidSubset.retr, RigidSubset.incl, Finset.inter_self]
          exact sing_oneCoord U.2.1 h), E.map_id]
    rfl
  · have h0 : RigidSubset.deg U.1 = 0 := by omega
    have hc := e.2 U ⟨zero n, zero_ssubset (by omega)⟩ (zero_subset _)
    show E.map (incl0 U.1) (e.1 ⟨zero n, _⟩) = _
    rw [← hc, ← ConcreteCategory.comp_apply, ← E.map_comp,
      show (RigidSubset.retr (zero_subset U.1) ≫ incl0 U.1 : U.1 ⟶ U.1) = 𝟙 _ from
        RigidSubset.hom_ext (by
          show (zero n).carrier ∩ (zero n).carrier = U.1.carrier
          rw [Finset.inter_self, carrier_eq_zero h0]), E.map_id]
    rfl

end StableAdams.ConnectiveComplexKTheory.Principalization
