module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.StableGroups.TriangularStageClass
import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.StableGroups.ConeClassStableBoundary
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Set Simplicial Topology StableAdams.GammaSpaceHomotopyTheory
open scoped unitInterval Topology.Homotopy

set_option backward.isDefEq.respectTransparency false

universe u
noncomputable section
namespace StableAdams.SequentialMappingCone.OrderedStableSuspension
open SequentialCone StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup
  StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionColimit Spectrum

variable (E : Spectrum.{u}) (q : ℤ)

theorem originalIndex (n d : ℕ) (h : (d : ℤ) + 2 = q + n) :
    stableN0 q + (n - stableN0 q) = n ∧ stableS0 q + (n - stableN0 q) = d := by
  unfold stableS0 stableN0
  omega

theorem originalObjEq (n d : ℕ) (h : (d : ℤ) + 2 = q + n) :
    stObj E n d = (E.stableDiagram q).obj (n - stableN0 q) := by
  rw [stableDiagram_obj_eq, (originalIndex q n d h).1, (originalIndex q n d h).2]

def stageClass (n d : ℕ) (h : (d : ℤ) + 2 = q + n) :
    stObj E n d ⟶ E.stableHomotopyGroup q :=
  eqToHom (originalObjEq E q n d h) ≫ colimit.ι (E.stableDiagram q) (n - stableN0 q)

theorem stageClass_at (n d j : ℕ) (hn : n = stableN0 q + j)
    (hd : d = stableS0 q + j) (h : (d : ℤ) + 2 = q + n)
    (e : stObj E n d = (E.stableDiagram q).obj j) :
    stageClass E q n d h = eqToHom e ≫ colimit.ι (E.stableDiagram q) j := by
  have hj : n - stableN0 q = j := by omega
  unfold stageClass
  generalize he : originalObjEq E q n d h = ee
  subst j
  rfl

theorem original_step_cast (n d j : ℕ) (hn : n = stableN0 q + j)
    (hd : d = stableS0 q + j)
    (e₀ : stObj E n d = (E.stableDiagram q).obj j)
    (e₁ : stObj E (n + 1) (d + 1) = (E.stableDiagram q).obj (j + 1)) :
    stStep E n d ≫ eqToHom e₁ = eqToHom e₀ ≫
      (E.stableDiagram q).map (homOfLE (Nat.le_succ j)) := by
  subst n d
  rw [stableDiagram_map_succ]
  simp only [stableDiagram, stObj, triObj,
    eqToHom_refl, Category.comp_id, Category.id_comp]
  rfl

theorem stageClass_step (n d : ℕ) (h : (d : ℤ) + 2 = q + n) :
    stStep E n d ≫ stageClass E q (n + 1) (d + 1) (by omega) =
      stageClass E q n d h := by
  let j := n - stableN0 q
  have hn : n = stableN0 q + j := (originalIndex q n d h).1.symm
  have hd : d = stableS0 q + j := (originalIndex q n d h).2.symm
  have hn₁ : n + 1 = stableN0 q + (j + 1) := by omega
  have hd₁ : d + 1 = stableS0 q + (j + 1) := by omega
  have e₀ : stObj E n d = (E.stableDiagram q).obj j := by
    rw [stableDiagram_obj_eq, ← hn, ← hd]
  have e₁ : stObj E (n + 1) (d + 1) = (E.stableDiagram q).obj (j + 1) := by
    rw [stableDiagram_obj_eq, ← hn₁, ← hd₁]
  rw [stageClass_at E q (n + 1) (d + 1) (j + 1) hn₁ hd₁ _ e₁,
    stageClass_at E q n d j hn hd h e₀, ← Category.assoc,
    original_step_cast E q n d j hn hd e₀ e₁, Category.assoc, colimit.w]

theorem stageClass_eq_tri (n d : ℕ) (h : (d : ℤ) + 2 = q + n)
    (hn : triN q ≤ n) (hd : triDeg q n = d) :
    stageClass E q n d h = typedTriClass E q n n d 0 hn le_rfl hd (Nat.sub_self _) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have en : triN q + j = stableN0 q + (k0 q + j) := by
    rw [← Nat.add_assoc, stableN0_add_k0]
  have ed : d = stableS0 q + (k0 q + j) := by
    have := originalIndex q (triN q + j) d h
    omega
  have e : stObj E (triN q + j) d = (E.stableDiagram q).obj (k0 q + j) := by
    rw [stableDiagram_obj_eq, ← en, ← ed]
  rw [typedTriClass_diagonal E q j d hd e, stageClass_at E q _ d _ en ed h e]

end StableAdams.SequentialMappingCone.OrderedStableSuspension
