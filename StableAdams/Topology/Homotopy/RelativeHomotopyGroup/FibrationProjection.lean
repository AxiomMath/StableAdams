module

public import StableAdams.Topology.Homotopy.SerreFibration.HomotopySequence
public import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.GroupStructure
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.GCD

@[expose] public section

open scoped unitInterval Topology Topology.Homotopy
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.GammaSpaceHomotopyTheory.Whitehead

noncomputable section

universe u v

namespace StableAdams.FiberQuotientStableEquivalence

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
  (p : C(E, B)) {b : B} (e : fiber p b)

def projectLoop {n : ℕ} (a : RelGenLoop n E (fiber p b) e) : Ω^ (Fin n) B b :=
  ⟨p.comp a.val, fun z hz ↦ a.property.1 z hz⟩

@[simp]
theorem projectLoop_apply {n : ℕ} (a : RelGenLoop n E (fiber p b) e) (z : I^Fin n) :
    projectLoop p e a z = p (a.val z) := rfl

theorem projectLoop_homotopic {n : ℕ} {a a' : RelGenLoop n E (fiber p b) e}
    (h : RelGenLoop.Homotopic a a') :
    GenLoop.Homotopic (projectLoop p e a) (projectLoop p e a') := by
  obtain ⟨H⟩ := h
  refine ⟨⟨⟨fun sz ↦ p (H sz), p.continuous.comp H.continuous⟩, ?_, ?_⟩, ?_⟩
  · intro z
    exact congrArg p (H.map_zero_left z)
  · intro z
    exact congrArg p (H.map_one_left z)
  · intro s z hz
    exact ((H.prop s).1 z hz).trans (a.property.1 z hz).symm

def project {n : ℕ} : RelHomotopyGroup n E (fiber p b) e → HomotopyGroup (Fin n) B b :=
  Quotient.map (projectLoop p e) (fun {_ _} h ↦ projectLoop_homotopic p e h)

@[simp]
theorem project_mk {n : ℕ} (a : RelGenLoop n E (fiber p b) e) :
    project p e ⟦a⟧ = ⟦projectLoop p e a⟧ := rfl

theorem ins_mem_whitehead_jar {n : ℕ} (x : Cube n) (t : I) :
    ins (x, t) ∈ StableAdams.GammaSpaceHomotopyTheory.Whitehead.Cube.boundaryJar (n + 1) ↔
      t = 0 ∨ x ∈ cubeBoundary n := by
  rw [StableAdams.GammaSpaceHomotopyTheory.Whitehead.Cube.mem_boundaryJar_iff_splitAtLast]
  rw [StableAdams.GammaSpaceHomotopyTheory.Whitehead.Cube.splitAtLast_fst_eq, ins_apply_last]
  have hx : (StableAdams.GammaSpaceHomotopyTheory.Whitehead.Cube.splitAtLast (ins (x, t))).snd = x := by
    funext i
    rw [StableAdams.GammaSpaceHomotopyTheory.Whitehead.Cube.splitAtLast_snd_apply_eq, ins_apply_castSucc]
  rw [hx]
  rfl

def loopOfLift {n : ℕ} (β : Ω^ (Fin (n + 1)) B b)
    {L : C(Cube n × I, E)}
    (hL : IsFibLift p e.1 β (fun _ ↦ e.1) L) :
    RelGenLoop (n + 1) E (fiber p b) e :=
  ⟨L.comp ⟨StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm, StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm.continuous⟩, by
    constructor
    · intro z hz
      change p (L (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm z)) = b
      rw [hL.2.2, ins_sp]
      exact GenLoop.boundary β z hz
    · intro z hz
      obtain ⟨q, rfl⟩ := StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm.symm.surjective z
      change L (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm (ins q)) = e.1
      rw [sp_ins]
      rcases (ins_mem_whitehead_jar q.1 q.2).mp hz with ht | hx
      · change L (q.1, q.2) = e.1
        rw [ht]
        exact hL.1 q.1
      · exact hL.2.1 q.1 hx q.2⟩

theorem projectLoop_loopOfLift {n : ℕ} (β : Ω^ (Fin (n + 1)) B b)
    {L : C(Cube n × I, E)} (hL : IsFibLift p e.1 β (fun _ ↦ e.1) L) :
    projectLoop p e (loopOfLift p e β hL) = β := by
  apply GenLoop.ext
  intro z
  change p (L (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm z)) = β z
  rw [hL.2.2, ins_sp]

theorem project_surjective (hp : IsSerreFibration p) (n : ℕ) :
    Function.Surjective (project p e (n := n + 1)) := by
  intro β
  induction β using Quotient.inductionOn with
  | h β =>
    obtain ⟨L, hL⟩ := exists_isFibLift hp e β GenLoop.const
    have hL' : IsFibLift p e.1 β (fun _ ↦ e.1) L := hL
    refine ⟨⟦loopOfLift p e β hL'⟧, ?_⟩
    rw [project_mk, projectLoop_loopOfLift]

theorem projectLoop_homotopic_reflect (hp : IsSerreFibration p) {n : ℕ}
    {a a' : RelGenLoop (n + 1) E (fiber p b) e}
    (h : GenLoop.Homotopic (projectLoop p e a) (projectLoop p e a')) :
    RelGenLoop.Homotopic a a' := by
  obtain ⟨H⟩ := h
  have hHb : ∀ s, ∀ z ∈ cubeBoundary (n + 1), H (s, z) = b := by
    intro s z hz
    rw [H.eq_fst s hz]
    exact a.property.1 z hz
  have ha0 : ∀ y, a.val (ins (y, 0)) = e.1 := by
    intro y
    exact a.property.2 _ ((ins_mem_whitehead_jar y 0).mpr (Or.inl rfl))
  have ha'0 : ∀ y, a'.val (ins (y, 0)) = e.1 := by
    intro y
    exact a'.property.2 _ ((ins_mem_whitehead_jar y 0).mpr (Or.inl rfl))
  have has : ∀ y ∈ cubeBoundary n, ∀ t, a.val (ins (y, t)) = e.1 := by
    intro y hy t
    exact a.property.2 _ ((ins_mem_whitehead_jar y t).mpr (Or.inr hy))
  have ha's : ∀ y ∈ cubeBoundary n, ∀ t, a'.val (ins (y, t)) = e.1 := by
    intro y hy t
    exact a'.property.2 _ ((ins_mem_whitehead_jar y t).mpr (Or.inr hy))
  obtain ⟨M, hMbot, hM0, hM1, hMside, hpM⟩ := lift_square hp e.1
    (ContinuousMap.const _ e.1) (a.val.comp ⟨ins, ins.continuous⟩) (a'.val.comp ⟨ins, ins.continuous⟩)
    ⟨fun q ↦ H (q.1.2, ins (q.1.1, q.2)), H.continuous.comp
      ((continuous_snd.comp continuous_fst).prodMk
        (ins.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))⟩
    (fun _ _ _ ↦ rfl) has ha's ha0 ha'0
    (fun q ↦ by
      change H (q.2, ins (q.1, 0)) = p e.1
      rw [hHb _ _ (ins_mem_boundary_zero _), e.2])
    (fun y t ↦ by
      change H (0, ins (y, t)) = p (a.val (ins (y, t)))
      rw [H.apply_zero]; rfl)
    (fun y t ↦ by
      change H (1, ins (y, t)) = p (a'.val (ins (y, t)))
      rw [H.apply_one]; rfl)
    (fun y hy s t ↦ by
      change H (s, ins (y, t)) = p e.1
      rw [hHb _ _ (ins_mem_boundary_of hy t), e.2])
  let sp : C(Cube (n + 1), Cube n × I) :=
    ⟨StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm, StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm.continuous⟩
  refine ⟨⟨⟨fun sz ↦ M (((sp sz.2).1, sz.1), (sp sz.2).2), ?_⟩, ?_, ?_⟩, ?_⟩
  · exact M.continuous.comp
      (((continuous_fst.comp (sp.continuous.comp continuous_snd)).prodMk continuous_fst).prodMk
        (continuous_snd.comp (sp.continuous.comp continuous_snd)))
  · intro z
    change M (((sp z).1, 0), (sp z).2) = a.val z
    rw [hM0]
    exact congrArg a.val (ins_sp z)
  · intro z
    change M (((sp z).1, 1), (sp z).2) = a'.val z
    rw [hM1]
    exact congrArg a'.val (ins_sp z)
  · intro s
    constructor
    · intro z hz
      change p (M (((sp z).1, s), (sp z).2)) = b
      rw [hpM]
      change H (s, ins (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm z)) = b
      rw [ins_sp]
      exact hHb s z hz
    · intro z hz
      change M (((sp z).1, s), (sp z).2) = e.1
      obtain ⟨q, rfl⟩ := StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm.symm.surjective z
      change M (((StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm (ins q)).1, s),
        (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm (ins q)).2) = e.1
      rw [sp_ins]
      rcases (ins_mem_whitehead_jar q.1 q.2).mp hz with ht | hx
      · rw [ht]
        exact hMbot (q.1, s)
      · exact hMside q.1 hx s q.2

theorem project_injective (hp : IsSerreFibration p) (n : ℕ) :
    Function.Injective (project p e (n := n + 1)) := by
  intro a a'
  induction a using Quotient.inductionOn with
  | h a =>
    induction a' using Quotient.inductionOn with
    | h a' =>
      intro h
      exact Quotient.sound (projectLoop_homotopic_reflect p e hp (Quotient.exact h))

theorem project_bijective (hp : IsSerreFibration p) (n : ℕ) :
    Function.Bijective (project p e (n := n + 1)) :=
  ⟨project_injective p e hp n, project_surjective p e hp n⟩

@[simp]
theorem projectLoop_const {n : ℕ} :
    projectLoop p e (RelGenLoop.const : RelGenLoop n E (fiber p b) e) = GenLoop.const := by
  apply GenLoop.ext
  intro z
  exact e.2

theorem projectLoop_transAt {n : ℕ} (i : Fin n)
    (a a' : RelGenLoop (n + 1) E (fiber p b) e) :
    projectLoop p e (StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup.RelGenLoop.transAt i a a') =
      GenLoop.transAt i.castSucc (projectLoop p e a) (projectLoop p e a') := by
  apply GenLoop.ext
  intro z
  rw [projectLoop_apply, StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup.RelGenLoop.transAt_apply]
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  split_ifs <;> rfl

def projectHom (n : ℕ) :
    RelHomotopyGroup (n + 2) E (fiber p b) e →* HomotopyGroup (Fin (n + 2)) B b where
  toFun := project p e
  map_one' := by
    rw [StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup.RelHomotopyGroup.one_def, project_mk, projectLoop_const]
    exact HomotopyGroup.one_def.symm
  map_mul' x y := by
    refine Quotient.inductionOn₂ x y ?_
    intro a a'
    simp only [StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup.RelHomotopyGroup.mul_spec
      (k := (0 : Fin (n + 1))), project_mk, projectLoop_transAt,
      HomotopyGroup.mul_spec (i := (0 : Fin (n + 1)).castSucc)]
    rfl

def projectMulEquiv (hp : IsSerreFibration p) (n : ℕ) :
    RelHomotopyGroup (n + 2) E (fiber p b) e ≃* HomotopyGroup (Fin (n + 2)) B b :=
  MulEquiv.ofBijective (projectHom p e n) (project_bijective p e hp (n + 1))

end StableAdams.FiberQuotientStableEquivalence
