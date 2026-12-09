module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.LowDegreeValue
public import StableAdams.Topology.Homotopy.SerreFibration.TrivialFibration
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubicalPredicate
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Higher matching maps are trivial Serre fibrations
(`rigid-singleton-product-relative-matching`, the induction)

* **`qS_hasRLPSet`**: if `m_U` has the right lifting property against every disk boundary for all
  `U ⊊ S` of degree `≥ 2`, then so does `q_S : M_S E → K(S)`. The lift is built by adding the proper
  subsets in increasing degree: degrees `≤ 1` are determined by the `K(S)`-coordinates (`lowVal`); at
  each `U` of degree `≥ 2` all proper subsets are already present and the extension is a lifting problem
  against `m_U`.
* **`mS_hasRLPSet`**: for a Reedy-fibrant `E` with every `r_S` a weak equivalence, every matching map in
  degree `≥ 2` is trivial Serre: `r_S = q_S m_S` and `q_S` weak force `m_S` weak, and Reedy fibrancy gives
  the Serre property (strong induction on degree, disk-boundary criterion).
-/

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre
open scoped unitInterval

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

variable {n : ℕ} {E : Rig n ⥤ TopCat.{u}} [∀ S, IsGeneratedBy tests.{u} (E.obj S)]

/-- A proper subset of a proper subset. -/
def PSub.lift {S : Rig n} (U : PSub S) (V : PSub U.1) : PSub S := ⟨V.1, V.2.trans U.2⟩

section Q

variable {S : Rig n} (h2 : 2 ≤ RigidSubset.deg S) {r : ℕ}
  (g : C(cubeBoundary r, MS E S)) (h : C(Cube r, Kobj E S))

/-- The inductive invariant: values on all proper subsets, compatible and boundary-correct up to
degree `k`, determined by `K(S)` in degrees `≤ 1`. -/
def Good (k : ℕ) (w : ∀ U : PSub S, C(Cube r, E.obj U.1)) : Prop :=
  (∀ U : PSub S, RigidSubset.deg U.1 ≤ 1 → ∀ t, w U t = lowVal U.1 U.2.1 (kt (h t))) ∧
  (∀ (U V : PSub S) (hVU : V.1.carrier ⊆ U.1.carrier), RigidSubset.deg U.1 ≤ k →
    ∀ t, E.map (RigidSubset.retr hVU) (w U t) = w V t) ∧
  (∀ U : PSub S, RigidSubset.deg U.1 ≤ k → ∀ s : cubeBoundary r, w U s = (mt E (g s)).1 U)

include h2 in
theorem good_one (hgh : ∀ s : cubeBoundary r, h (s : Cube r) = qS h2 (g s)) :
    Good g h 1 (fun U => ⟨fun t => lowVal U.1 U.2.1 (kt (h t)),
      (continuous_lowVal U.1 U.2.1).comp (show Continuous fun t => kt (h t) from
        WithGeneratedByTopology.continuous_equiv.comp h.continuous)⟩) := by
  refine ⟨fun U _ t => rfl, fun U V hVU hU t => lowVal_retr _ _ _ hU _, fun U hU s => ?_⟩
  show lowVal U.1 U.2.1 (kt (h s)) = _
  rw [hgh s]
  exact lowVal_mt h2 _ U hU

/-- The matching data at `U` from the values on its proper subsets. -/
def mData {k : ℕ} (w : ∀ U : PSub S, C(Cube r, E.obj U.1)) (hw : Good g h k w) (U : PSub S)
    (hU : RigidSubset.deg U.1 = k + 1) : C(Cube r, MS E U.1) :=
  ⟨fun t => WithGeneratedByTopology.equiv.symm ⟨fun V : PSub U.1 => w (U.lift V) t, fun V V' hVV' => by
      have : RigidSubset.deg V.1 ≤ k := by
        have := RigidSubset.deg_lt_of_ssubset V.2; omega
      exact hw.2.1 (U.lift V) (U.lift V') hVV' this t⟩,
    (StableAdams.ArithmeticFractureSquare.Serre.continuous_kify_iff _).2 (Continuous.subtype_mk
      (continuous_pi fun V => (w (U.lift V)).continuous) _)⟩

theorem good_succ {k : ℕ} (hk : 1 ≤ k) (w : ∀ U : PSub S, C(Cube r, E.obj U.1)) (hw : Good g h k w)
    (hlow : ∀ U : PSub S, 2 ≤ RigidSubset.deg U.1 → ∀ r, HasRLPSet (cubeBoundary r) (mS E U.1)) :
    ∃ w', Good g h (k + 1) w' := by
  classical
  have hlift : ∀ (U : PSub S) (hU : RigidSubset.deg U.1 = k + 1), ∃ ℓ : C(Cube r, E.obj U.1),
      (∀ s : cubeBoundary r, ℓ s = (mt E (g s)).1 U) ∧ (mS E U.1).comp ℓ = mData g h w hw U hU := by
    intro U hU
    have := hlow U (by omega) r ⟨fun s => (mt E (g s)).1 U, ((continuous_apply U).comp
      (continuous_subtype_val.comp WithGeneratedByTopology.continuous_equiv)).comp g.continuous⟩
      (mData g h w hw U hU) fun s => by
        show WithGeneratedByTopology.equiv.symm _ = WithGeneratedByTopology.equiv.symm _
        congr 1
        apply Subtype.ext
        funext V
        have hV : RigidSubset.deg V.1 ≤ k := by
          have := RigidSubset.deg_lt_of_ssubset V.2; omega
        show w (U.lift V) s = E.map _ ((mt E (g s)).1 U)
        rw [hw.2.2 (U.lift V) hV s]
        exact ((mt E (g s)).2 U (U.lift V) V.2.1).symm
    obtain ⟨ℓ, hℓ1, hℓ2⟩ := this
    exact ⟨ℓ, hℓ1, hℓ2⟩
  choose ℓ hℓ1 hℓ2 using hlift
  let w' : ∀ U : PSub S, C(Cube r, E.obj U.1) := fun U =>
    if hU : RigidSubset.deg U.1 = k + 1 then ℓ U hU else w U
  have hw'low : ∀ U : PSub S, RigidSubset.deg U.1 ≤ k → w' U = w U := fun U hU => by
    simp only [w']; rw [dite_eq_right (by omega)]
  refine ⟨w', ⟨fun U hU t => ?_, fun U V hVU hU t => ?_, fun U hU s => ?_⟩⟩
  · rw [hw'low U (by omega)]; exact hw.1 U hU t
  · by_cases hUk : RigidSubset.deg U.1 = k + 1
    · by_cases hVU' : V.1 = U.1
      · obtain ⟨V1, hV1⟩ := V
        obtain ⟨U1, hU1⟩ := U
        simp only at hVU'
        subst hVU'
        rw [retr_self, E.map_id]; rfl
      · have hss : V.1.carrier ⊂ U.1.carrier := ⟨hVU, fun h' => hVU' (RigidSubset.ext
          (Finset.Subset.antisymm hVU h'))⟩
        have hVd : RigidSubset.deg V.1 ≤ k := by
          have := RigidSubset.deg_lt_of_ssubset hss; omega
        rw [hw'low V hVd]
        simp only [w']; rw [dite_eq_left hUk]
        have := congrArg (fun z => (mt E z).1 ⟨V.1, hss⟩) (DFunLike.congr_fun (hℓ2 U hUk) t)
        exact this
    · have hUd : RigidSubset.deg U.1 ≤ k := by omega
      rw [hw'low U hUd, hw'low V ((deg_le_of_subset hVU).trans hUd)]
      exact hw.2.1 U V hVU hUd t
  · by_cases hUk : RigidSubset.deg U.1 = k + 1
    · simp only [w']; rw [dite_eq_left hUk]; exact hℓ1 U hUk s
    · rw [hw'low U (by omega)]; exact hw.2.2 U (by omega) s

/-- **`q_S` has the right lifting property against every disk boundary.** -/
theorem qS_hasRLPSet
    (hlow : ∀ U : PSub S, 2 ≤ RigidSubset.deg U.1 → ∀ r, HasRLPSet (cubeBoundary r) (mS E U.1))
    (r : ℕ) : HasRLPSet (cubeBoundary r) (qS (E := E) h2) := by
  intro g h hgh
  have hall : ∀ k, 1 ≤ k → ∃ w, Good g h k w := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨_, good_one h2 g h hgh⟩
    | succ k hk ih =>
      obtain ⟨w, hw⟩ := ih
      exact good_succ g h hk w hw hlow
  obtain ⟨w, hw⟩ := hall (RigidSubset.deg S) (by omega)
  have hdeg : ∀ U : PSub S, RigidSubset.deg U.1 ≤ RigidSubset.deg S := fun U =>
    (RigidSubset.deg_lt_of_ssubset U.2).le
  let l : C(Cube r, MS E S) :=
    ⟨fun t => WithGeneratedByTopology.equiv.symm ⟨fun U => w U t,
      fun U V hVU => hw.2.1 U V hVU (hdeg U) t⟩,
      (StableAdams.ArithmeticFractureSquare.Serre.continuous_kify_iff _).2 (Continuous.subtype_mk
        (continuous_pi fun U => (w U).continuous) _)⟩
  refine ⟨l, fun s => ?_, ?_⟩
  · show WithGeneratedByTopology.equiv.symm _ = g s
    apply (WithGeneratedByTopology.equiv (X := tests.{u}) (Y := MSet E S)).injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (funext fun U => hw.2.2 U (hdeg U) s)
  · ext t
    apply (WithGeneratedByTopology.equiv (X := tests.{u}) (Y := KSet E S)).injective
    show qSet h2 _ = kt (h t)
    apply Subtype.ext
    refine Prod.ext ?_ (funext fun j => ?_)
    · show w ⟨zero n, _⟩ t = _
      rw [hw.1 _ (by unfold RigidSubset.deg zero; simp) t]
      exact lowVal_zero _
    · show w ⟨sing j.1, _⟩ t = _
      rw [hw.1 _ (deg_sing j.1).le t]
      exact lowVal_sing _ j

end Q

/-- **Every higher matching map is a trivial Serre fibration.** -/
theorem mS_hasRLPSet (hR : IsReedyFibrant E) (hrw : ∀ S, IsCubicalWeakEquivalence (rmap E S)) :
    ∀ S : Rig n, 2 ≤ RigidSubset.deg S → ∀ r, HasRLPSet (cubeBoundary r) (mS E S) := by
  suffices h : ∀ d, ∀ S : Rig n, RigidSubset.deg S = d → 2 ≤ d → ∀ r,
      HasRLPSet (cubeBoundary r) (mS E S) from fun S hS r => h _ S rfl hS r
  intro d
  induction d using Nat.strong_induction_on with
  | _ d IH =>
  intro S hd h2 r
  have hlow : ∀ U : PSub S, 2 ≤ RigidSubset.deg U.1 → ∀ r, HasRLPSet (cubeBoundary r) (mS E U.1) :=
    fun U hU r => IH _ (hd ▸ RigidSubset.deg_lt_of_ssubset U.2) U.1 rfl hU r
  have hqW := ((hasRLPSet_cubeBoundary_iff _).1 (qS_hasRLPSet (hd ▸ h2) hlow)).2
  have hmW : IsCubicalWeakEquivalence (mS E S) := by
    rw [← StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isWeakHomotopyEquivalence_iff_isCubical] at hqW ⊢
    have hr := (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isWeakHomotopyEquivalence_iff_isCubical _).2 (hrw S)
    rw [← qS_comp_mS (hd ▸ h2)] at hr
    exact hqW.of_comp_left hr
  exact (hasRLPSet_cubeBoundary_iff _).2 ⟨hR S, hmW⟩ r

end StableAdams.ConnectiveComplexKTheory.Principalization
