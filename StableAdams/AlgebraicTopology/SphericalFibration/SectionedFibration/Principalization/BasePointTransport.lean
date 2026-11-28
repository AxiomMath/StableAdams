module

public import StableAdams.Topology.Homotopy.SerreFibration.PathInvariance
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.Topology.CWComplex.HomotopyExtension.RelCWComplex
import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.RelativeCWLifting
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open Set Topology StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest
open StableAdams.ConnectiveComplexKTheory.Principalization
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.RigidSubsetReedyRealization

variable {K E B : Type u} [TopologicalSpace K] [T2Space K]
  [CWComplex (univ : Set K)] [TopologicalSpace E] [TopologicalSpace B]

theorem pointed_transport_family (p : C(E, B)) (hp : IsSerreFibration p)
    (s : C(B, E)) (hs : p.comp s = ContinuousMap.id B)
    (k₀ : K) (pt : CWComplex.Subcomplex (univ : Set K)) (hpt : (pt : Set K) = {k₀})
    (β : C(I, B)) (f₀ : C(K, fiber p (β 0)))
    (hf₀ : (f₀ k₀).val = s (β 0)) :
    ∃ F : C(K × I, E),
      (∀ x, F (x, 0) = (f₀ x).val) ∧
      (∀ t, F (k₀, t) = s (β t)) ∧
      ∀ q, p (F q) = β q.2 := by
  classical
  letI := StableAdams.ArithmeticFractureSquare.CWHEP.relCWComplexOfSubcomplex pt
  let G : K × I → E := fun q => if q.2 = 0 then (f₀ q.1).val else s (β q.2)
  have hG₀ : ContinuousOn G {q | q.2 = 0} :=
    (continuous_subtype_val.comp (f₀.continuous.comp continuous_fst)).continuousOn.congr
      (fun q hq => by simp only [G, show q.2 = 0 from hq, ite_true, Function.comp_apply])
  have hGpt : ContinuousOn G {q | q.1 = k₀} := by
    refine (s.continuous.comp (β.continuous.comp continuous_snd)).continuousOn.congr ?_
    intro q hq
    dsimp [G]
    split_ifs with ht
    · rw [show q.1 = k₀ from hq, hf₀, ht]
    · rfl
  have hGc := hG₀.union_of_isClosed hGpt
    (isClosed_eq continuous_snd continuous_const) (isClosed_eq continuous_fst continuous_const)
  let A := {q : ↥(univ : Set K) × (Cube 0 × I) | q.2.2 = 0 ∨ (q.1 : K) ∈ (pt : Set K)}
  let a : C(A, K × I) := ⟨fun q => (q.val.1.val, q.val.2.2), by fun_prop⟩
  have ha : ∀ q : A, a q ∈ ({q : K × I | q.2 = 0} ∪ {q | q.1 = k₀}) := by
    rintro ⟨q, hq | hq⟩
    · exact Or.inl hq
    · refine Or.inr ?_
      change (q.1 : K) = k₀
      simpa only [hpt, mem_singleton_iff] using hq
  let gA : C(A, E) := ⟨G ∘ a, hGc.comp_continuous a.continuous ha⟩
  let hB : C(↥(univ : Set K) × (Cube 0 × I), B) := ⟨fun q => β q.2.2, by fun_prop⟩
  obtain ⟨L, hL, hpL⟩ := cw_domain_relative_serre_homotopy_lifting
    (C := (univ : Set K)) (D := (pt : Set K)) p hp 0 gA hB (fun q => by
      change β q.val.2.2 = p (G (q.val.1.val, q.val.2.2))
      dsimp [G]
      split_ifs with ht
      · rw [ht]; exact (f₀ q.val.1.val).property.symm
      · exact (DFunLike.congr_fun hs (β q.val.2.2)).symm)
  let F : C(K × I, E) :=
    ⟨fun q => L (⟨q.1, mem_univ _⟩, (fun i => Fin.elim0 i, q.2)), by fun_prop⟩
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x
    have e := hL ⟨(⟨x, mem_univ _⟩, (fun i => Fin.elim0 i, 0)), Or.inl rfl⟩
    exact e.trans (by simp [gA, G, a])
  · intro t
    have e := hL ⟨(⟨k₀, mem_univ _⟩, (fun i => Fin.elim0 i, t)),
      Or.inr (by rw [hpt]; rfl)⟩
    refine e.trans ?_
    change (if t = 0 then (f₀ k₀).val else s (β t)) = s (β t)
    split_ifs with ht
    · rw [hf₀, ht]
    · rfl
  · intro q
    exact DFunLike.congr_fun hpL (⟨q.1, mem_univ _⟩, (fun i => Fin.elim0 i, q.2))

theorem pointed_transport_weak (p : C(E, B)) (hp : IsSerreFibration p)
    (s : C(B, E)) (hs : p.comp s = ContinuousMap.id B)
    (k₀ : K) (pt : CWComplex.Subcomplex (univ : Set K)) (hpt : (pt : Set K) = {k₀})
    (β : C(I, B)) (f₀ : C(K, fiber p (β 0)))
    (hf₀ : (f₀ k₀).val = s (β 0)) (hw : IsCubicalWeakEquivalence f₀) :
    ∃ (F : C(K × I, E)) (hF : ∀ q, p (F q) = β q.2),
      (∀ x, F (x, 0) = (f₀ x).val) ∧
      (∀ t, F (k₀, t) = s (β t)) ∧
      ∀ t, IsCubicalWeakEquivalence (famAt β F hF t) := by
  obtain ⟨F, h₀, hpt', hF⟩ := pointed_transport_family p hp s hs k₀ pt hpt β f₀ hf₀
  have hinit : famAt β F hF 0 = f₀ := ContinuousMap.ext fun x => Subtype.ext (h₀ x)
  exact ⟨F, hF, h₀, hpt', fun t => fibreFamily_weak hp β F hF (hinit.symm ▸ hw) t⟩

end StableAdams.RigidSubsetReedyRealization
