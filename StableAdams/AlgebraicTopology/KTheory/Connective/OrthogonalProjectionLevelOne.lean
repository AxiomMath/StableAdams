module

public import StableAdams.AlgebraicTopology.KTheory.Connective.OrthogonalProjectionRank
public import StableAdams.AlgebraicTopology.KTheory.Connective.LevelOne.UnitaryBarCoproduct
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.ContinuousMap.Sigma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Level one of the orthogonal-projection Γ-space is `∐ₙ G∞(n)`

* **`orthOneHomeo : Orth 𝟏 ≃ₜ Σ n, G∞(n)`**, `(0, P) ↦ (rank P, P)`, with first coordinate the coherent rank
  (`orthOneHomeo_fst`): the underlying space of the geometric direct-sum object is the actual infinite classifier
  `M = ∐ₙ G∞(n)`;
* `sigmaSing Y : ∐ₙ Sing Yₙ ⟶ Sing (Σ n, Yₙ)`, an isomorphism (`isIso_sigmaSing`; a simplex is connected, Mathlib's
  `ContinuousMap.exists_lift_sigma`);
* **`orthOneIso : orthGamma(𝟏) ≅ ∐ₙ Sing G∞(n)`**.
-/

noncomputable section

open CategoryTheory Opposite Simplicial Topology StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-! ### `Sing` of a disjoint union -/

section SigmaSing

variable (Y : ℕ → TopCat.{0})

/-- `∐ₙ Sing Yₙ ⟶ Sing (Σ n, Yₙ)`. -/
def sigmaSing : sigmaSSet (fun n => TopCat.toSSet.obj (Y n)) ⟶ TopCat.toSSet.obj (TopCat.of (Σ n, Y n)) where
  app K := TypeCat.ofHom fun p =>
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.sigmaMk (X := fun n => (Y n : Type)) p.1))).app K p.2
  naturality K L θ := by
    ext ⟨n, x⟩
    exact (NatTrans.naturality_apply (TopCat.toSSet.map (TopCat.ofHom
      (ContinuousMap.sigmaMk (X := fun n => (Y n : Type)) n))) θ x).symm

theorem sigmaSing_equiv (K : SimplexCategoryᵒᵖ) (n : ℕ) (x : (TopCat.toSSet.obj (Y n)).obj K) :
    (TopCat.of (Σ n, Y n)).toSSetObjEquiv K ((sigmaSing Y).app K ⟨n, x⟩) =
      (ContinuousMap.sigmaMk n).comp ((Y n).toSSetObjEquiv K x) := rfl

instance isIso_sigmaSing : IsIso (sigmaSing Y) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro K
  induction K using Opposite.rec with | op K =>
  induction K using SimplexCategory.rec with | _ m =>
  rw [isIso_iff_bijective]
  constructor
  · rintro ⟨n, x⟩ ⟨n', x'⟩ h
    have h' := congrArg ((TopCat.of (Σ n, Y n)).toSSetObjEquiv _) h
    rw [sigmaSing_equiv, sigmaSing_equiv] at h'
    have := ContinuousMap.isEmbedding_sigmaMk_comp (X := Convexity.StdSimplex ℝ (Fin (m + 1))) (Y := fun n => Y n)
      |>.injective (a₁ := ⟨n, (Y n).toSSetObjEquiv _ x⟩) (a₂ := ⟨n', (Y n').toSSetObjEquiv _ x'⟩) h'
    obtain ⟨rfl, hx⟩ := Sigma.mk.inj this
    exact Sigma.ext rfl (heq_of_eq (((Y n).toSSetObjEquiv _).injective (eq_of_heq hx)))
  · intro σ
    obtain ⟨i, g, hg⟩ := ContinuousMap.exists_lift_sigma ((TopCat.of (Σ n, Y n)).toSSetObjEquiv _ σ)
    refine ⟨⟨i, ((Y i).toSSetObjEquiv _).symm g⟩, ?_⟩
    apply ((TopCat.of (Σ n, Y n)).toSSetObjEquiv _).injective
    rw [sigmaSing_equiv, Equiv.apply_symm_apply, hg]

/-- **`∐ₙ Sing Yₙ ≅ Sing (Σ n, Yₙ)`.** -/
def sigmaSingIso : sigmaSSet (fun n => TopCat.toSSet.obj (Y n)) ≅ TopCat.toSSet.obj (TopCat.of (Σ n, Y n)) :=
  asIso (sigmaSing Y)

end SigmaSing

/-! ### `Orth 𝟏 ≃ₜ Σ n, G∞(n)` -/

theorem sigma_ginf_ext {a b : ℕ} (x : ℕ → ℕ → ℂ) (ha : ∃ N P, padG a N P = x) (hb : ∃ N P, padG b N P = x)
    (h : a = b) : (⟨a, ⟨x, ha⟩⟩ : Σ n, Ginf n) = ⟨b, ⟨x, hb⟩⟩ := by
  subst h; rfl

theorem orth_one_mem (z : Orth (FinPt.of 1)) : ∃ N P, padG (rkO z 1) N P = z.1 1 := by
  obtain ⟨N, A, h⟩ := z.2
  have hz : z = stgO _ N A := Subtype.ext h.symm
  refine ⟨N, ⟨A.1 1, A.2.2.1 1, by rw [hz, rkO_stg]⟩, ?_⟩
  rw [← h]
  rfl

/-- The forward map `(0, P) ↦ (rank P, P)`. -/
def orthOneFwd (z : Orth (FinPt.of 1)) : Σ n, Ginf n := ⟨rkO z 1, ⟨z.1 1, orth_one_mem z⟩⟩

/-- The tuple `(0, P)` on a stage. -/
def oneStage {n N : ℕ} (P : Grass n N) : OrthStage (FinPt.of 1) N :=
  ⟨fun s => if s = 0 then 0 else P.1, by simp, fun s => by
    by_cases hs : s = 0
    · simpa [hs] using IsStarProjection.zero (Matrix (Fin N) (Fin N) ℂ)
    · simpa [hs] using P.2.1, fun s t hst => by
    by_cases hs : s = 0
    · simp [hs]
    · have ht : t = 0 := by
        apply Fin.ext; have := s.2; have := t.2
        have h1 : s.1 ≠ 0 := fun h => hs (Fin.ext h)
        have h2 : s.1 ≠ t.1 := fun h => hst (Fin.ext h)
        change s.1 < 2 at *; change t.1 < 2 at *; simp; omega
      simp [ht]⟩

theorem padO_oneStage {n N : ℕ} (P : Grass n N) :
    padO (FinPt.of 1) N (oneStage P) = fun s => if s = 0 then 0 else padG n N P := by
  funext s
  by_cases hs : s = 0
  · simp only [padO, oneStage, hs, ↓reduceIte]; exact (padHom N).map_zero
  · simp only [padO, oneStage, hs, ↓reduceIte]; rfl

/-- The inverse map `(n, P) ↦ (0, P)`. -/
def orthOneBwd (p : Σ n, Ginf n) : Orth (FinPt.of 1) :=
  ⟨fun s => if s = 0 then 0 else p.2.1, by
    obtain ⟨N, P, h⟩ := p.2.2
    exact ⟨N, oneStage P, by rw [padO_oneStage, h]⟩⟩

theorem orthOneBwd_stg {n N : ℕ} (P : Grass n N) :
    orthOneBwd ⟨n, stgG n N P⟩ = stgO (FinPt.of 1) N (oneStage P) :=
  Subtype.ext (padO_oneStage P).symm

theorem fin2_cases (s : (FinPt.of 1).Elt) : s = 0 ∨ s = 1 := by
  rcases Fin.eq_zero_or_eq_succ s with h | ⟨j, rfl⟩
  · exact Or.inl h
  · exact Or.inr (by rw [Subsingleton.elim j 0]; rfl)

theorem orthOneBwd_fwd (z : Orth (FinPt.of 1)) : orthOneBwd (orthOneFwd z) = z := by
  apply Subtype.ext
  funext s
  rcases fin2_cases s with rfl | rfl
  · exact (toVec z).2.symm
  · rfl

theorem orthOneFwd_bwd (p : Σ n, Ginf n) : orthOneFwd (orthOneBwd p) = p := by
  obtain ⟨n, P⟩ := p
  obtain ⟨N, P', rfl⟩ := Union.exists_stg _ P
  have hr : rkO (orthOneBwd ⟨n, stgG n N P'⟩) 1 = n := by
    rw [orthOneBwd_stg, rkO_stg]; exact P'.2.2
  exact sigma_ginf_ext _ _ _ hr

theorem continuous_orthOneBwd : Continuous orthOneBwd :=
  continuous_sigma fun n => Union.continuous_of_stg _ fun N => by
    have : (fun P => orthOneBwd ⟨n, P⟩) ∘ stgG n N = stgO (FinPt.of 1) N ∘ oneStage := funext orthOneBwd_stg
    rw [this]
    refine (Union.continuous_stg _ N).comp (Continuous.subtype_mk (continuous_pi fun s => ?_) _)
    by_cases hs : s = 0
    · simp only [hs, ↓reduceIte]; exact continuous_const
    · simp only [hs, ↓reduceIte]; exact continuous_subtype_val

theorem continuous_orthOneFwd : Continuous orthOneFwd := by
  refine Union.continuous_of_stg _ fun N => continuous_iff_continuousAt.2 fun A₀ => ?_
  set r := (A₀.1 1).rank
  set S : Set (OrthStage (FinPt.of 1) N) := {A | (A.1 1).rank = r}
  have hS : IsOpen S := (isOpen_discrete {r}).preimage (continuous_rankStage N 1)
  have hcont : ContinuousOn (orthOneFwd ∘ stgO (FinPt.of 1) N) S := by
    rw [continuousOn_iff_continuous_domRestrict]
    let k : S → Grass r N := fun A => ⟨A.1.1 1, A.1.2.2.1 1, A.2⟩
    have hk : Continuous k := ((continuous_apply 1).comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    have hc : Continuous fun A : S => (⟨r, stgG r N (k A)⟩ : Σ n, Ginf n) :=
      continuous_sigmaMk.comp ((Union.continuous_stg (padG r) N).comp hk)
    exact hc.congr fun A => (sigma_ginf_ext _ _ _ ((rkO_stg A.1 1).trans A.2)).symm
  exact hcont.continuousAt (hS.mem_nhds rfl)

/-- **`Orth 𝟏 ≃ₜ Σ n, G∞(n)`**. -/
def orthOneHomeo : Orth (FinPt.of 1) ≃ₜ Σ n, Ginf n where
  toFun := orthOneFwd
  invFun := orthOneBwd
  left_inv := orthOneBwd_fwd
  right_inv := orthOneFwd_bwd
  continuous_toFun := continuous_orthOneFwd
  continuous_invFun := continuous_orthOneBwd

/-- **The first coordinate is the coherent rank.** -/
theorem orthOneHomeo_fst (z : Orth (FinPt.of 1)) : (orthOneHomeo z).1 = rkO z 1 := rfl

/-! ### `orthGamma(𝟏) ≅ ∐ₙ Sing G∞(n)` -/

/-- The underlying simplicial set of `orthGamma(𝟏)` is `Sing (Orth 𝟏)`. -/
def orthOneSing : PtSSet.toSSet.obj (orthGamma.obj.obj (FinPt.of 1)) ≅ TopCat.toSSet.obj (TopCat.of (Orth (FinPt.of 1))) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

/-- **`orthGamma(𝟏) ≅ ∐ₙ Sing G∞(n)`**. -/
def orthOneIso :
    PtSSet.toSSet.obj (orthGamma.obj.obj (FinPt.of 1)) ≅ sigmaSSet (fun n => TopCat.toSSet.obj (TopCat.of (Ginf n))) :=
  orthOneSing ≪≫ TopCat.toSSet.mapIso (TopCat.isoOfHomeo orthOneHomeo) ≪≫
    (sigmaSingIso (fun n => TopCat.of (Ginf n))).symm

end StableAdams.ConnectiveComplexKTheory.KGeom
