module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SingularCubicalEquiv
public import StableAdams.AlgebraicTopology.KTheory.BU.HomotopyGroupColimit
public import StableAdams.AlgebraicTopology.KTheory.BU.UnitaryStabilization
import StableAdams.AlgebraicTopology.Hurewicz.Relative.HomologyConnectivity
import StableAdams.AlgebraicTopology.KTheory.BU.PathConnected
import StableAdams.AlgebraicTopology.KTheory.BU.HomotopyStableRange
import StableAdams.AlgebraicTopology.KTheory.BU.FrameFibrationConnectingMap
import StableAdams.AlgebraicTopology.KTheory.BU.HomologyStableRange
import StableAdams.AlgebraicTopology.KTheory.Connective.OrthogonalProjectionPi0
import StableAdams.Topology.Algebra.UnitaryGroup.HomotopyGroup.Pi2
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The sharp homological stable range for `G∞(n) → BU_st`

The unitary stabilization `sU : U(n) → U(n+1)` is surjective on `π_{2n}` (`surjective_pi_sU`). Through the
connecting maps of `q∞` this gives one more surjective degree for the classifier maps, and hence one more homology
degree:

* `surjective_pi_sInf_iff_fibre`, `surjective_pi_sInf_iff_sU`: the surjective counterparts of `bijective_pi_sInf_iff_fibre` and `bijective_pi_sInf_iff_sU`
  (`s∞` is surjective on `π_{k+1}` at `q∞ V` iff `sU` is surjective on `π_k` at `1`);
* **`surjective_pi_sInf`**: `s∞ : G∞(n) → G∞(n+1)` is surjective on `π_{k+1}` for `k < 2n + 1`;
* `surjective_pi_sIt`: the same for every iterated stabilization `G∞(n) → G∞(n+j)`;
* **`surjective_pi_stgS`**: the stage map `G∞(n) → BU_st` is surjective on `π_{k+1}` for `k < 2n + 1` (the
  surjectivity half of `bijective_pi_stgS_stable`, which uses only surjectivity of the iterated stabilizations);
* **`stgS_homology_stable_sharp`**: the stage map is an isomorphism on `H_k(-; R)` for `k ≤ 2n` and
  an epimorphism on `H_{2n+1}`, for every commutative ring `R` (relative Hurewicz).
-/

noncomputable section

open CategoryTheory Simplicial Set Function Topology StableAdams.ArithmeticFractureSquare.Serre StableAdams.GammaSpaceHomotopyTheory
open scoped unitInterval

namespace StableAdams.ConnectiveComplexKTheory.KGeom

theorem surjective_pi_iff_of_eq {N X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A B : C(X, Y)}
    (h : A = B) (x : X) :
    Surjective (StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap N A x) ↔ Surjective (StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap N B x) := by
  subst h; rfl

/-- **Classifier stabilization on `π_{k+1}` is surjective iff frame-fibre stabilization on `π_k` is.** -/
theorem surjective_pi_sInf_iff_fibre {n : ℕ} {b : Ginf n} (e : fiber (qInfC n) b) (k : ℕ) :
    Surjective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (k + 1)) (x := b) (sInfGC n) rfl) ↔
      Surjective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin k) (x := e)
        (fiberMapOver (sFinfC n) (sInfGC n) (qInf_sFinf_square n) b) rfl) := by
  have hsq : fibBoundary isSerreFibration_qInf (fiberMapOver (sFinfC n) (sInfGC n) (qInf_sFinf_square n) b e) k ∘
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (k + 1)) (x := b) (sInfGC n) rfl =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin k) (x := e) (fiberMapOver (sFinfC n) (sInfGC n) (qInf_sFinf_square n) b) rfl ∘
        fibBoundary isSerreFibration_qInf e k :=
    funext fun g => fibBoundary_stab e k g
  rw [← Surjective.of_comp_iff' (bijective_fibBoundary_qInf (n + 1) k _) _, hsq]
  exact Surjective.of_comp_iff _ (bijective_fibBoundary_qInf n k e).surjective

/-- **Classifier stabilization on `π_{k+1}` is surjective iff `sU` on `π_k` is.** -/
theorem surjective_pi_sInf_iff_sU {n : ℕ} (V : Finf n) (k : ℕ) :
    Surjective (StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap (Fin (k + 1)) (sInfGC n) (qInfC n V)) ↔
      Surjective (StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap (Fin k) (sUC n) 1) := by
  have h1 := surjective_pi_sInf_iff_fibre (orbitHomeo V 1) k
  rw [sffc_map_eq, sffc_map_eq] at h1
  rw [h1, ← Surjective.of_comp_iff _ (bijective_pi_homeo (N := Fin k) (orbitHomeo V) 1).surjective]
  have hc := (StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap_comp (Fin k)
    (fiberMapOver (sFinfC n) (sInfGC n) (qInf_sFinf_square n) (qInfC n V))
    (orbitHomeo V : C(UG (Fin n), fiber (qInfC n) (qInfC n V))) 1).symm
  have hd := StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap_comp (Fin k)
    (stabFibreHomeo V : C(UG (Fin (n + 1)), fiber (qInfC (n + 1)) (sInfGC n (qInfC n V)))) (sUC n) 1
  refine (Iff.of_eq (congrArg Surjective hc)).trans
    ((surjective_pi_iff_of_eq (fiberMapOver_comp_orbit V) 1).trans ?_)
  rw [hd]
  exact Surjective.of_comp_iff' (bijective_pi_homeo (stabFibreHomeo V) _) _

/-- **`s∞ : G∞(n) → G∞(n+1)` is surjective on `π_{k+1}` for `k < 2n + 1`.** -/
theorem surjective_pi_sInf (n k : ℕ) (hk : k < 2 * n + 1) (b : Ginf n) :
    Surjective (StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap (Fin (k + 1)) (sInfGC n) b) := by
  obtain ⟨V, rfl⟩ := qInf_surjective (n := n) b
  exact (surjective_pi_sInf_iff_sU V k).2 (surjective_pi_sU n k hk 1)

/-- **Iterated stabilization is surjective on `π_{k+1}` for `k < 2n + 1`.** -/
theorem surjective_pi_sIt (n k : ℕ) (hk : k < 2 * n + 1) (j : ℕ) (y : Ginf n) :
    Surjective (StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap (Fin (k + 1)) (sItC n j) y) := by
  induction j with
  | zero =>
    rw [surjective_pi_iff_of_eq (show sItC n 0 = ContinuousMap.id _ from rfl), StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap_id]
    exact surjective_id
  | succ j ih =>
    rw [surjective_pi_iff_of_eq (sItC_succ n j), StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap_comp]
    exact (surjective_pi_sInf (n + j) k (by omega) _).comp ih

/-- **The stage map `G∞(n) → BU_st` is surjective on `π_{k+1}` for `k < 2n + 1`.** -/
theorem surjective_pi_stgS (n k : ℕ) (hk : k < 2 * n + 1) (y : Ginf n) :
    Surjective (StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap (Fin (k + 1)) (stgSC n) y) := by
  intro a
  induction a using Quotient.inductionOn with | h γ => ?_
  let F : C((I^ Fin (k + 1)) ⊕ Unit, BUst) :=
    ⟨Sum.elim (fun t => γ t) fun _ => stgS n y, γ.1.continuous.sumElim continuous_const⟩
  obtain ⟨j, g, hg⟩ := exists_lift_stage_ge F n
  have hy : g (Sum.inr ()) = sIt n j y :=
    stgS_injective (n + j) ((hg (Sum.inr ())).trans (stgS_sIt n j y).symm)
  let δ : GenLoop (Fin (k + 1)) (Ginf (n + j)) (sIt n j y) :=
    ⟨g.comp ⟨Sum.inl, continuous_inl⟩, fun t ht => by
      rw [← hy]
      apply stgS_injective (n + j)
      refine (hg (Sum.inl t)).trans ?_
      change γ t = stgS (n + j) (g (Sum.inr ()))
      rw [GenLoop.boundary γ t ht, hg (Sum.inr ())]
      rfl⟩
  obtain ⟨b, hb⟩ := surjective_pi_sIt n k hk j y (Quotient.mk _ δ)
  refine ⟨b, ?_⟩
  induction b using Quotient.inductionOn with | h β => ?_
  rw [StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap_mk] at hb ⊢
  obtain ⟨H⟩ := Quotient.exact hb
  refine Quotient.sound ⟨(H.compContinuousMap (stgSC (n + j))).cast ?_ ?_⟩
  · exact ContinuousMap.ext fun t => stgS_sIt n j (β t)
  · exact ContinuousMap.ext fun t => hg (Sum.inl t)

/-- Topological surjectivity on `π_j` gives simplicial surjectivity on the singular complexes. -/
theorem surjective_kanPi_of_surjective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (t : X)
    (j : ℕ) (hf : Surjective (StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap (Fin j) f t)) :
    Surjective (KanCx.mapπ (n := j) (TopCat.toSSet.map (TopCat.ofHom f))
      (rfl : (TopCat.toSSet.map (TopCat.ofHom f)).app _ (SingularCube.y0 (T := TopCat.of X) t) =
        (TopCat.toSSet.map (TopCat.ofHom f)).app _ (SingularCube.y0 (T := TopCat.of X) t))) := by
  have hsq : (SingularCube.singularCubicalEquiv (T := TopCat.of Y) (t := f t) (n := j)) ∘
      KanCx.mapπ (n := j) (TopCat.toSSet.map (TopCat.ofHom f)) rfl =
      StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap (Fin j) f t ∘ SingularCube.singularCubicalEquiv (T := TopCat.of X) (t := t) (n := j) :=
    funext fun a => SingularCube.singularCubicalEquiv_naturality (TopCat.ofHom f) a
  have h := hf.comp (SingularCube.singularCubicalEquiv (T := TopCat.of X) (t := t) (n := j)).surjective
  rw [← hsq] at h
  exact (Surjective.of_comp_iff' (SingularCube.singularCubicalEquiv (T := TopCat.of Y) (t := f t) (n := j)).bijective
    _).1 h

/-- **Sharp homological stable range of the stage map `G∞(n) → BU_st`.** -/
theorem stgS_homology_stable_sharp (R : Type) [CommRing R] (n : ℕ) :
    (∀ k < 2 * n + 1,
        IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (stgSC n))) (ModuleCat.of R R) k)) ∧
      Epi (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (stgSC n))) (ModuleCat.of R R) (2 * n + 1)) := by
  have hpc : ∀ x : (TopCat.toSSet.obj (TopCat.of (Ginf n))) _⦋0⦌, ∃ t : Ginf n,
      x = SingularCube.y0 (T := TopCat.of (Ginf n)) t :=
    fun x => ⟨TopCat.toSSetObj₀Equiv x, (Equiv.symm_apply_apply _ x).symm⟩
  have h0 : Subsingleton (TopCat.toSSet.obj (TopCat.of BUst)).π₀ := subsingleton_singPi0 BUst
  have h0' : Subsingleton (TopCat.toSSet.obj (TopCat.of (Ginf n))).π₀ := subsingleton_singPi0 (Ginf n)
  obtain ⟨g⟩ : Nonempty (Ginf n) := inferInstance
  refine Connectivity.piToHomologyConnectivity_explicit R (2 * n + 1)
    (TopCat.toSSet.map (TopCat.ofHom (stgSC n)))
    (fun c => ⟨SSet.π₀.mk (SingularCube.y0 (T := TopCat.of (Ginf n)) g), Subsingleton.elim _ _⟩)
    (fun _ a b _ => Subsingleton.elim a b) (fun k x hk => ?_) (fun k x hk => ?_)
  · obtain ⟨t, rfl⟩ := hpc x
    exact bijective_kanPi_of_bijective (stgSC n) t (k + 1) (bijective_pi_stgS_stable n k (by omega) t)
  · obtain ⟨t, rfl⟩ := hpc x
    exact surjective_kanPi_of_surjective (stgSC n) t (k + 1) (surjective_pi_stgS n k (by omega) t)

end StableAdams.ConnectiveComplexKTheory.KGeom
