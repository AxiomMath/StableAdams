module

public import StableAdams.Topology.Homotopy.Pointed.HomotopyEquiv
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Basic
import StableAdams.Topology.CWComplex.Whitehead.Triad
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubicalPredicate
import StableAdams.Topology.Homotopy.SerreFibration.PathInvariance
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.PointedFiberTransport
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Set Topology StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.SectionedSmashFibration.SectionedGammaSpace
open StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh
open scoped unitInterval
noncomputable section
universe u

namespace StableAdams.RigidSubsetReedyRealization

variable {K : Type u} [TopologicalSpace K] [T2Space K] [CWComplex (univ : Set K)]
  (k₀ : K) (ptK : CWComplex.Subcomplex (univ : Set K))
  (hptK : (ptK : Set K) = {k₀})

include ptK hptK

theorem lift_pointed_weak {A B : PSpace.{u}} (f : C(A.X, B.X))
    (hf₀ : f A.pt = B.pt) (hf : IsCubicalWeakEquivalence f)
    (g : C(K, B.X)) (hg₀ : g k₀ = B.pt) (hg : IsCubicalWeakEquivalence g) :
    ∃ h : C(K, A.X), h k₀ = A.pt ∧ IsCubicalWeakEquivalence h := by
  let g' : C((univ : Set K), B.X) := g.comp (uH K)
  obtain ⟨h, H, hpt, _⟩ := stage_lift_top f hf ptK g'
    (fun _ => A.pt) (fun _ => B.pt)
    continuous_const.continuousOn continuous_const.continuousOn
    (fun _ _ => hf₀.symm)
    (fun x hx => by
      have hx₀ : (x : K) = k₀ := by simpa only [hptK, mem_singleton_iff] using hx
      change B.pt = g x
      rw [hx₀, hg₀])
  let h' : C(K, A.X) := h.comp (uH K).symm
  refine ⟨h', ?_, ?_⟩
  · exact hpt ⟨k₀, mem_univ _⟩ (by rw [hptK]; rfl)
  · have hc : (f.comp h').Homotopic g :=
      ⟨{ toFun := fun q => H (q.1, (uH K).symm q.2)
         continuous_toFun := H.continuous.comp
           (continuous_fst.prodMk ((uH K).symm.continuous.comp continuous_snd))
         map_zero_left x := H.apply_zero _
         map_one_left x := H.apply_one _ }⟩
    have hfg : IsCubicalWeakEquivalence (f.comp h') :=
      StableAdams.SectionedFibrationInvariance.cweak_of_homotopic hc.symm hg
    exact cweak_of_comp_left hf hfg

theorem pointed_weak_representative {A B : PSpace.{u}}
    (hAB : PointedWeaklyEquivalent A B) :
    (∃ f : C(K, A.X), f k₀ = A.pt ∧ IsCubicalWeakEquivalence f) ↔
      (∃ f : C(K, B.X), f k₀ = B.pt ∧ IsCubicalWeakEquivalence f) := by
  induction hAB with
  | rel A B h =>
      obtain ⟨f, hf₀, hf⟩ := h
      constructor
      · rintro ⟨g, hg₀, hg⟩
        refine ⟨f.comp g, by simp [hg₀, hf₀], ?_⟩
        rw [← StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isWeakHomotopyEquivalence_iff_isCubical] at hf hg ⊢
        exact hf.comp hg
      · rintro ⟨g, hg₀, hg⟩
        exact lift_pointed_weak k₀ ptK hptK f hf₀ hf g hg₀ hg
  | refl A => rfl
  | symm A B _ ih => exact ih.symm
  | trans A B C _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem pointed_equivalence_of_weak_type {C : Type u}
    [TopologicalSpace C] [T2Space C] [CWComplex (univ : Set C)]
    (c₀ : C) (ptC : CWComplex.Subcomplex (univ : Set C))
    (hptC : (ptC : Set C) = {c₀})
    (h : PointedWeaklyEquivalent ⟨K, k₀⟩ ⟨C, c₀⟩) :
    ∃ f : C(K, C), IsPtdHE f k₀ c₀ := by
  have hi : ∃ f : C(K, K), f k₀ = k₀ ∧ IsCubicalWeakEquivalence f :=
    ⟨ContinuousMap.id _, rfl, (IsPtdHE.id k₀).isCubicalWeakEquivalence⟩
  obtain ⟨f, hf₀, hf⟩ := (pointed_weak_representative k₀ ptK hptK h).1 hi
  exact ⟨f, isPtdHE_of_weak_cw k₀ ptK hptK c₀ ptC hptC f hf₀ hf⟩

end StableAdams.RigidSubsetReedyRealization
