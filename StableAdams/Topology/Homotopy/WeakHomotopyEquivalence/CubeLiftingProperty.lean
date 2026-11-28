module

public import StableAdams.Topology.Homotopy.SerreFibration.TrivialFibration
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.CWComplex.Whitehead.WeakEquivalenceLifting

@[expose] public section

/-!
# Weak equivalences and the cube lifting property

The classical predicate is `StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence` (bijective on path components and
on every positive cubical homotopy group at every basepoint).

* `isWeak_iff_cubical`: it agrees with the predicate
  `StableAdams.ArithmeticFractureSquare.Serre.IsCubicalWeakEquivalence` (explicit transport through the `π₀`/`π_{Fin 0}`
  comparison; the positive groups use literally the same induced maps);
* **`CLP`**, the constant-track relative cube lifting property: a map is a weak equivalence iff
  for every `k`, every `g : I^k → Y` and `a : ∂I^k → X` with `f a = g|∂` extend to
  `h : I^k → X` with `h|∂ = a` and a homotopy `f h ≃ g` rel `∂I^k` (`clp_of_isWeak`,
  **`isWeak_of_clp`**).

These statements concern weak equivalences only; no homotopy inverse is produced.
-/

noncomputable section

open scoped unitInterval Topology Topology.Homotopy
open Set StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels

universe u v w

namespace StableAdams.SimplicialSpaceRealization

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### The two predicates -/

theorem homotopyGroupMap_eq_sffc (N : Type*) (f : C(X, Y)) (x : X) :
    StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap N f x = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := N) f rfl := by
  funext q
  induction q using Quotient.inductionOn
  rfl

theorem zeroth_conj (f : C(X, Y)) (x : X) :
    (homotopyGroupEquivZerothHomotopyOfIsEmpty (Fin 0) (f x)) ∘
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin 0) f (rfl : f x = f x) =
      StableAdams.GammaSpaceHomotopyTheory.zerothMap f ∘ (homotopyGroupEquivZerothHomotopyOfIsEmpty (Fin 0) x) := by
  funext q
  induction q using Quotient.inductionOn
  rfl

theorem bijective_fin0_iff (f : C(X, Y)) (x : X) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin 0) f (rfl : f x = f x)) ↔
      Function.Bijective (StableAdams.GammaSpaceHomotopyTheory.zerothMap f) := by
  rw [← (homotopyGroupEquivZerothHomotopyOfIsEmpty (Fin 0) (f x)).bijective.of_comp_iff',
    zeroth_conj]
  exact Function.Bijective.of_comp_iff _ (homotopyGroupEquivZerothHomotopyOfIsEmpty (Fin 0) x).bijective

theorem bijective_zerothMap_iff (f : C(X, Y)) :
    Function.Bijective (StableAdams.GammaSpaceHomotopyTheory.zerothMap f) ↔
      (∀ b, ∃ e, Joined (f e) b) ∧ ∀ e e', Joined (f e) (f e') → Joined e e' := by
  constructor
  · rintro ⟨hi, hs⟩
    refine ⟨fun b => ?_, fun e e' h => ?_⟩
    · obtain ⟨c, hc⟩ := hs (ZerothHomotopy.mk b)
      induction c using ZerothHomotopy.rec with
      | mk e => exact ⟨e, Quotient.exact hc⟩
    · exact Quotient.exact (hi (show StableAdams.GammaSpaceHomotopyTheory.zerothMap f (.mk e) = StableAdams.GammaSpaceHomotopyTheory.zerothMap f (.mk e')
        from Quotient.sound h))
  · rintro ⟨hs, hi⟩
    refine ⟨fun c c' h => ?_, fun c => ?_⟩
    · induction c using ZerothHomotopy.rec with
      | mk e =>
        induction c' using ZerothHomotopy.rec with
        | mk e' => exact Quotient.sound (hi e e' (Quotient.exact h))
    · induction c using ZerothHomotopy.rec with
      | mk b =>
        obtain ⟨e, he⟩ := hs b
        exact ⟨.mk e, Quotient.sound he⟩

/-- **The two weak-equivalence predicates agree.** -/
theorem isWeak_iff_cubical (f : C(X, Y)) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence f ↔ IsCubicalWeakEquivalence f := by
  constructor
  · rintro ⟨h0, hn⟩
    obtain ⟨hs, hi⟩ := (bijective_zerothMap_iff f).1 h0
    refine ⟨hs, hi, fun n e => ?_⟩
    cases n with
    | zero => exact (bijective_fin0_iff f e).2 h0
    | succ n => rw [← homotopyGroupMap_eq_sffc]; exact hn n e
  · rintro ⟨hs, hi, hn⟩
    refine ⟨(bijective_zerothMap_iff f).2 ⟨hs, hi⟩, fun n x => ?_⟩
    rw [homotopyGroupMap_eq_sffc]
    exact hn (n + 1) x

/-! ### The constant-track relative cube lifting property -/

/-- **Constant-track relative cube lifting.** -/
def CLP (f : C(X, Y)) : Prop :=
  ∀ (k : ℕ) (g : C(Cube k, Y)) (a : C(cubeBoundary k, X)), (∀ s, f (a s) = g s) →
    ∃ (h : C(Cube k, X)) (_ : ContinuousMap.HomotopyRel (f.comp h) g (cubeBoundary k)),
      ∀ s : cubeBoundary k, h s = a s

/-- Weak equivalences have the constant-track relative cube lifting property. -/
theorem clp_of_isWeak {f : C(X, Y)} (hf : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence f) : CLP f := by
  intro k g a hga
  have hR := hasRLPSet_cubeBoundary_endpoint ((isWeak_iff_cubical f).1 hf) k
  let G : C(cubeBoundary k, mappingPath f) :=
    ⟨fun s => ⟨(a s, ContinuousMap.const I (f (a s))), rfl⟩, by fun_prop⟩
  obtain ⟨l, hl, hpl⟩ := hR G g fun s => (hga s).symm
  have hend : ∀ y, (l y).1.2 1 = g y := fun y => DFunLike.congr_fun hpl y
  refine ⟨(mappingPathPr f).comp l,
    { toFun := fun q => (l q.2).1.2 q.1
      continuous_toFun := by fun_prop
      map_zero_left := fun y => (l y).2
      map_one_left := fun y => hend y
      prop' := fun t y hy => ?_ }, fun s => ?_⟩
  · change (l y).1.2 t = f ((l y).1.1)
    have := hl ⟨y, hy⟩
    rw [show l y = G ⟨y, hy⟩ from this]
    rfl
  · change (l s).1.1 = a s
    rw [show l s = G s from hl s]
    rfl

/-- `I^1` as a path parameter. -/
def cube1 (t : I) : Cube 1 := fun _ => t

theorem continuous_cube1 : Continuous cube1 := continuous_pi fun _ => continuous_id

theorem cube1_mem_bdry_iff (t : I) : cube1 t ∈ cubeBoundary 1 ↔ t = 0 ∨ t = 1 := by
  simp [cubeBoundary, cube1]

theorem clp_surj {f : C(X, Y)} (hf : CLP f) (y : Y) : ∃ x, Joined (f x) y := by
  obtain ⟨h, H, -⟩ := hf 0 (ContinuousMap.const _ y) ⟨fun s => isEmptyElim s, by fun_prop⟩
    fun s => isEmptyElim s
  exact ⟨h cube0, ⟨⟨⟨fun t => H (t, cube0), by fun_prop⟩, H.apply_zero cube0, H.apply_one cube0⟩⟩⟩

theorem mem_bdry_one {s : Cube 1} (hs : s ∈ cubeBoundary 1) : s 0 = 0 ∨ s 0 = 1 := by
  obtain ⟨i, hi⟩ := hs
  rwa [Subsingleton.elim i 0] at hi

theorem clp_inj {f : C(X, Y)} (hf : CLP f) (x x' : X) (hxx : Joined (f x) (f x')) : Joined x x' := by
  obtain ⟨γ⟩ := hxx
  have h0 : IsOpen {s : cubeBoundary 1 | (s : Cube 1) 0 = 0} := by
    have : {s : cubeBoundary 1 | (s : Cube 1) 0 = 0} =
        {s : cubeBoundary 1 | ((s : Cube 1) 0 : ℝ) < 1 / 2} := by
      ext s
      simp only [mem_ofPred_eq]
      rcases mem_bdry_one s.2 with h | h <;> rw [h] <;> norm_num
    rw [this]
    exact isOpen_lt (continuous_subtype_val.comp ((continuous_apply 0).comp continuous_subtype_val))
      continuous_const
  have h1 : IsOpen {s : cubeBoundary 1 | ¬ (s : Cube 1) 0 = 0} := by
    have : {s : cubeBoundary 1 | ¬ (s : Cube 1) 0 = 0} =
        {s : cubeBoundary 1 | (1 / 2 : ℝ) < ((s : Cube 1) 0 : ℝ)} := by
      ext s
      simp only [mem_ofPred_eq]
      rcases mem_bdry_one s.2 with h | h <;> rw [h] <;> norm_num
    rw [this]
    exact isOpen_lt continuous_const
      (continuous_subtype_val.comp ((continuous_apply 0).comp continuous_subtype_val))
  classical
  let a : C(cubeBoundary 1, X) := ⟨fun s => if (s : Cube 1) 0 = 0 then x else x', by
    refine continuous_def.2 fun U _ => ?_
    by_cases hx : x ∈ U <;> by_cases hx' : x' ∈ U
    · convert isOpen_univ; ext s; simp only [mem_preimage, mem_univ, iff_true]; split_ifs <;> assumption
    · convert h0 using 1; ext s; simp only [mem_preimage, mem_ofPred_eq]; split_ifs with h <;> simp_all
    · convert h1 using 1; ext s; simp only [mem_preimage, mem_ofPred_eq]; split_ifs with h <;> simp_all
    · convert isOpen_empty; ext s; simp only [mem_preimage, mem_empty_iff_false, iff_false]
      split_ifs <;> assumption⟩
  have hga : ∀ s, f (a s) = (γ.toContinuousMap.comp ⟨fun c : Cube 1 => c 0, by fun_prop⟩) s := by
    intro s
    change f (if (s : Cube 1) 0 = 0 then x else x') = γ ((s : Cube 1) 0)
    rcases mem_bdry_one s.2 with hi | hi
    · rw [ite_eq_left hi, hi, γ.source]
    · rw [ite_eq_right (by rw [hi]; exact zero_ne_one.symm), hi, γ.target]
  obtain ⟨h, -, hh⟩ := hf 1 _ a hga
  refine ⟨⟨⟨fun t => h (cube1 t), h.continuous.comp continuous_cube1⟩, ?_, ?_⟩⟩
  · have := hh ⟨cube1 0, (cube1_mem_bdry_iff 0).2 (Or.inl rfl)⟩
    simpa [a, cube1] using this
  · have := hh ⟨cube1 1, (cube1_mem_bdry_iff 1).2 (Or.inr rfl)⟩
    simpa [a, cube1] using this

theorem clp_pi_surj {f : C(X, Y)} (hf : CLP f) (m : ℕ) (x : X) :
    Function.Surjective (StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap (Fin (m + 1)) f x) := by
  intro q
  induction q using Quotient.inductionOn with
  | h γ =>
    obtain ⟨h, H, hh⟩ := hf (m + 1) (γ : C(Cube (m + 1), Y))
      (ContinuousMap.const _ x) fun s => (GenLoop.boundary γ s.1 s.2).symm
    let h' : Ω^ (Fin (m + 1)) X x := ⟨h, fun s hs => hh ⟨s, hs⟩⟩
    exact ⟨Quotient.mk _ h', Quotient.sound ⟨H⟩⟩

theorem clp_pi_inj {f : C(X, Y)} (hf : CLP f) (m : ℕ) (x : X) :
    Function.Injective (StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap (Fin (m + 1)) f x) := by
  intro q q' hq
  induction q using Quotient.inductionOn with
  | h α =>
  induction q' using Quotient.inductionOn with
  | h β =>
  obtain ⟨K⟩ := Quotient.exact hq
  classical
  let e := ins (m := m + 1)
  let pr : C(cubeBoundary (m + 2), Cube (m + 1) × I) :=
    ⟨fun s => e.symm s.1, e.symm.continuous.comp continuous_subtype_val⟩
  let P0 : Set (cubeBoundary (m + 2)) := {s | (pr s).2 = 0}
  let P1 : Set (cubeBoundary (m + 2)) := {s | (pr s).2 = 1}
  let P2 : Set (cubeBoundary (m + 2)) := {s | (pr s).1 ∈ cubeBoundary (m + 1)}
  let afun : cubeBoundary (m + 2) → X := fun s =>
    if (pr s).2 = 0 then α.1 (pr s).1 else if (pr s).2 = 1 then β.1 (pr s).1 else x
  have hcov : ∀ s : cubeBoundary (m + 2), (pr s).2 = 0 ∨ (pr s).2 = 1 ∨
      (pr s).1 ∈ cubeBoundary (m + 1) := by
    intro s
    have := s.2
    rw [← e.apply_symm_apply s.1] at this
    exact (ins_mem_cubeBoundary_iff _ _).1 this
  have hbd : ∀ (γ : Ω^ (Fin (m + 1)) X x) (y : Cube (m + 1)), y ∈ cubeBoundary (m + 1) → γ.1 y = x :=
    fun γ y hy => GenLoop.boundary γ y hy
  have hP2 : ∀ s ∈ P2, afun s = x := by
    intro s hs
    simp only [afun]
    split_ifs
    · exact hbd α _ hs
    · exact hbd β _ hs
    · rfl
  have hc0 : ContinuousOn afun P0 :=
    ContinuousOn.congr (f := fun s => α.1 (pr s).1)
      (α.1.continuous.comp (continuous_fst.comp pr.continuous)).continuousOn fun s hs => by
        simp only [afun, ite_eq_left (show (pr s).2 = 0 from hs)]
  have hc1 : ContinuousOn afun P1 :=
    ContinuousOn.congr (f := fun s => β.1 (pr s).1)
      (β.1.continuous.comp (continuous_fst.comp pr.continuous)).continuousOn fun s hs => by
        have hs' : (pr s).2 = 1 := hs
        have h0 : ¬ (pr s).2 = 0 := by rw [hs']; exact zero_ne_one.symm
        simp only [afun, ite_eq_right h0, ite_eq_left hs']
  have hc2 : ContinuousOn afun P2 := continuousOn_const.congr fun s hs => hP2 s hs
  have hcl0 : IsClosed P0 := isClosed_eq (continuous_snd.comp pr.continuous) continuous_const
  have hcl1 : IsClosed P1 := isClosed_eq (continuous_snd.comp pr.continuous) continuous_const
  have hcl2 : IsClosed P2 := (isClosed_cubeBoundary _).preimage (continuous_fst.comp pr.continuous)
  have hcont : Continuous afun := by
    have hu : P0 ∪ P1 ∪ P2 = univ := eq_univ_of_forall fun s => by
      rcases hcov s with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    rw [← continuousOn_univ, ← hu]
    exact (hc0.union_of_isClosed hc1 hcl0 hcl1).union_of_isClosed hc2 (hcl0.union hcl1) hcl2
  let a : C(cubeBoundary (m + 2), X) := ⟨afun, hcont⟩
  let g : C(Cube (m + 2), Y) := ⟨fun y => K ((e.symm y).2, (e.symm y).1),
    K.continuous.comp ((continuous_snd.comp e.symm.continuous).prodMk (continuous_fst.comp e.symm.continuous))⟩
  have hga : ∀ s, f (a s) = g s := by
    intro s
    change f (afun s) = K ((pr s).2, (pr s).1)
    by_cases h0 : (pr s).2 = 0
    · simp only [afun, ite_eq_left h0, h0]
      exact (K.apply_zero _).symm
    · by_cases h1 : (pr s).2 = 1
      · simp only [afun, ite_eq_right h0, ite_eq_left h1, h1]
        exact (K.apply_one _).symm
      · have h2 : (pr s).1 ∈ cubeBoundary (m + 1) := ((hcov s).resolve_left h0).resolve_left h1
        rw [hP2 s h2, K.eq_fst _ h2]
        change f x = f (α.1 (pr s).1)
        rw [hbd α _ h2]
  obtain ⟨h, -, hh⟩ := hf (m + 2) g a hga
  have hin : ∀ y t, y ∈ cubeBoundary (m + 1) ∨ t = 0 ∨ t = 1 → e (y, t) ∈ cubeBoundary (m + 2) :=
    fun y t hyt => (ins_mem_cubeBoundary_iff y t).2 (by tauto)
  have hval : ∀ y t (hyt : e (y, t) ∈ cubeBoundary (m + 2)), h (e (y, t)) = afun ⟨_, hyt⟩ :=
    fun y t hyt => hh ⟨_, hyt⟩
  have hpr : ∀ y t (hyt : e (y, t) ∈ cubeBoundary (m + 2)), pr ⟨e (y, t), hyt⟩ = (y, t) :=
    fun y t hyt => e.symm_apply_apply _
  have h10 : ¬ ((1 : I) = 0) := fun h => by
    have := congrArg Subtype.val h; norm_num at this
  refine Quotient.sound ⟨{
    toFun := fun q => h (e (q.2, q.1))
    continuous_toFun := by fun_prop
    map_zero_left := fun y => ?_
    map_one_left := fun y => ?_
    prop' := fun t y hy => ?_ }⟩
  · change h (e (y, 0)) = α.1 y
    rw [hval y 0 (hin y 0 (Or.inr (Or.inl rfl)))]
    simp only [afun, hpr, ite_eq_left]
  · change h (e (y, 1)) = β.1 y
    rw [hval y 1 (hin y 1 (Or.inr (Or.inr rfl)))]
    simp only [afun, hpr, ite_eq_right h10, ite_eq_left]
  · change h (e (y, t)) = α.1 y
    have hm := hin y t (Or.inl hy)
    rw [hval y t hm, hP2 _ (show (pr ⟨e (y, t), hm⟩).1 ∈ cubeBoundary (m + 1) by rw [hpr]; exact hy),
      hbd α y hy]

/-- **The constant-track relative cube lifting property characterizes weak equivalences.** -/
theorem isWeak_of_clp {f : C(X, Y)} (hf : CLP f) : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence f :=
  ⟨(bijective_zerothMap_iff f).2 ⟨clp_surj hf, clp_inj hf⟩,
    fun m x => ⟨clp_pi_inj hf m x, clp_pi_surj hf m x⟩⟩

end StableAdams.SimplicialSpaceRealization
