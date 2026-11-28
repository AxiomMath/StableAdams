module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.LevelTransport.ArrowMap
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.Level.Category
import StableAdams.AlgebraicTopology.GammaSpace.May.Category.SingularNerveProductEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The level transport as a continuous functor `𝒯_{≤k} → 𝒰`

* **`lowSet k`**, **`lowCat k := fullSub telCat (lowSet k)`**: the full internal subcategory of `𝒯` on the objects
  `(m, n)` with `n ≤ k` (k-ified subspace topologies);
* **`lowArrOf k`**: the underlying telescope arrow of an arrow of `lowCat k` (continuous);
* **`transportF k : ContArrowFunctor (lowCat k) 𝒰`**: objects `(m, n) ↦ m + (k − n)`, arrows by `transportArr k`. Source/target compatibility uses `M = m + (N − n)` and `n ≤ N ≤ k`; identities and composition are
  `transportArr_sId`, `transportArr_comp`;
* **`levelInLow k`**: level `k` sits inside `lowCat k`, and **`stageL_transportF`**: stage `k` followed by this
  inclusion and the transport is the identity functor of `𝒰`.
-/

noncomputable section

open CategoryTheory Topology StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.KGeom

variable (k : ℕ)

/-- Objects of `𝒯` with second index at most `k`. -/
def lowSet : Set telCat.Ob := {a | (show ℕ × ℕ from a).2 ≤ k}

/-- **The part of `𝒯` below level `k`**, as a full internal subcategory. -/
abbrev lowCat : ContArrowCat.{0} := fullSub telCat (lowSet k)

/-- The underlying telescope arrow of an arrow of `lowCat k`. -/
def lowArrOf (F : (lowCat k).Mor) : TelArrSub :=
  ⟨(show telMor from (show subMor telCat (lowSet k) from F).1).1,
    (show telMor from (show subMor telCat (lowSet k) from F).1).2⟩

theorem continuous_lowArrOf : Continuous (lowArrOf k) := by
  have h1 : Continuous fun F : (lowCat k).Mor => (show subMor telCat (lowSet k) from F) :=
    continuous_kspace_val
  have h2 : Continuous fun g : subMor telCat (lowSet k) => (g.1 : telCat.Mor) := continuous_subtype_val
  have h3 : Continuous fun g : telCat.Mor => (show telMor from g) := continuous_kspace_val
  have h4 : Continuous fun g : telMor => (g.1 : SMor) := continuous_subtype_val
  exact (h4.comp (h3.comp (h2.comp h1))).subtype_mk _

/-- The underlying pair of an object of `lowCat k`. -/
def lowObOf (a : (lowCat k).Ob) : ℕ × ℕ := ((show lowSet k from a).1 : ℕ × ℕ)

theorem continuous_lowObOf : Continuous (lowObOf k) := by
  have h1 : Continuous fun a : (lowCat k).Ob => (show lowSet k from a) := continuous_kspace_val
  have h2 : Continuous fun a : lowSet k => ((a.1 : ℕ × ℕ)) := continuous_subtype_val
  exact h2.comp h1

theorem lowObOf_le (a : (lowCat k).Ob) : (lowObOf k a).2 ≤ k := (show lowSet k from a).2

theorem lowArr_src (F : (lowCat k).Mor) :
    lowObOf k ((lowCat k).src F) = ((lowArrOf k F).1.m, (lowArrOf k F).1.n) := rfl

theorem lowArr_tgt (F : (lowCat k).Mor) :
    lowObOf k ((lowCat k).tgt F) = ((lowArrOf k F).1.M, (lowArrOf k F).1.N) := rfl

theorem lowArr_N_le (F : (lowCat k).Mor) : (lowArrOf k F).1.N ≤ k := by
  have := lowObOf_le k ((lowCat k).tgt F); rwa [lowArr_tgt] at this

/-- **The level transport as a continuous functor `𝒯_{≤k} → 𝒰`.** -/
def transportF : ContArrowFunctor (lowCat k) uContPermCat.toContArrowCat where
  obMap a := (lowObOf k a).1 + (k - (lowObOf k a).2)
  morMap F := transportArr k (lowArrOf k F)
  continuous_obMap := (continuous_of_discreteTopology (f := fun d : ℕ × ℕ => d.1 + (k - d.2))).comp
    (continuous_lowObOf k)
  continuous_morMap := (continuous_transportArr k).comp (continuous_lowArrOf k)
  src_morMap F := by
    change (lowArrOf k F).1.M + (k - (lowArrOf k F).1.N) =
      (lowObOf k ((lowCat k).src F)).1 + (k - (lowObOf k ((lowCat k).src F)).2)
    rw [lowArr_src]
    have hM := telArr_M_split (lowArrOf k F).1 (lowArrOf k F).2
    have hn := telArr_n_le (lowArrOf k F).1 (lowArrOf k F).2
    have hN := lowArr_N_le k F
    change (lowArrOf k F).1.M + (k - (lowArrOf k F).1.N) = (lowArrOf k F).1.m + (k - (lowArrOf k F).1.n)
    omega
  tgt_morMap F := by
    change (lowArrOf k F).1.M + (k - (lowArrOf k F).1.N) =
      (lowObOf k ((lowCat k).tgt F)).1 + (k - (lowObOf k ((lowCat k).tgt F)).2)
    rw [lowArr_tgt]
  morMap_ident a := by
    change transportArr k ⟨sId (lowObOf k a), rfl⟩ = mkU _ 1
    rw [transportArr_sId]
  morMap_comp F G h := by
    have hFG : ((lowArrOf k F).1.M, (lowArrOf k F).1.N) = ((lowArrOf k G).1.m, (lowArrOf k G).1.n) := by
      rw [← lowArr_tgt, ← lowArr_src]; exact congrArg (lowObOf k) h
    have hs : (transportArr k (lowArrOf k F)).1 = (transportArr k (lowArrOf k G)).1 := by
      have h1 := congrArg Prod.fst hFG
      have h2 := congrArg Prod.snd hFG
      have hM := telArr_M_split (lowArrOf k G).1 (lowArrOf k G).2
      have hN := lowArr_N_le k G
      have hn := telArr_n_le (lowArrOf k G).1 (lowArrOf k G).2
      change (lowArrOf k F).1.M + (k - (lowArrOf k F).1.N) = (lowArrOf k G).1.M + (k - (lowArrOf k G).1.N)
      simp only at h1 h2
      omega
    change transportArr k ⟨sComp (lowArrOf k F).1 (lowArrOf k G).1 hFG,
      sComp_beta _ _ hFG (lowArrOf k F).2 (lowArrOf k G).2⟩ = _
    exact transportArr_comp k (lowArrOf k F).1 (lowArrOf k G).1 hFG (lowArrOf k F).2 (lowArrOf k G).2
      (lowArr_N_le k G) hs

theorem transportF_obMap (a : (lowCat k).Ob) :
    (transportF k).obMap a = (lowObOf k a).1 + (k - (lowObOf k a).2) := rfl

theorem transportF_morMap (F : (lowCat k).Mor) : (transportF k).morMap F = transportArr k (lowArrOf k F) := rfl

/-! ### Level `k` inside `lowCat k` -/

theorem levelSet_sub_low : levelSet k ⊆ lowSet k := fun _ (h : _ = k) => le_of_eq h

/-- **Level `k` is a full subcategory of `lowCat k`.** -/
def levelInLow : ContArrowFunctor (levelCat k) (lowCat k) where
  obMap a := (⟨(show levelSet k from a).1, levelSet_sub_low k (show levelSet k from a).2⟩ : lowSet k)
  morMap F := (⟨(show subMor telCat (levelSet k) from F).1,
    levelSet_sub_low k (show subMor telCat (levelSet k) from F).2.1,
    levelSet_sub_low k (show subMor telCat (levelSet k) from F).2.2⟩ : subMor telCat (lowSet k))
  continuous_obMap := by
    have := (levelCat k).cgOb
    have h1 : Continuous fun a : (levelCat k).Ob => (show levelSet k from a) := continuous_kspace_val
    exact continuous_toKSpace_of ((continuous_subtype_val.comp h1).subtype_mk _)
  continuous_morMap := by
    have := (levelCat k).cgMor
    have h1 : Continuous fun F : (levelCat k).Mor => (show subMor telCat (levelSet k) from F) :=
      continuous_kspace_val
    exact continuous_toKSpace_of ((continuous_subtype_val.comp h1).subtype_mk _)
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

/-- **Stage `k`, then the transport, is the identity of `𝒰`.** -/
theorem stageL_transportF : ((stageL k).comp (levelInLow k)).comp (transportF k) = ContArrowFunctor.id _ := by
  refine ContArrowFunctor.ext' (funext fun n => ?_) (funext fun u => ?_)
  · change (show ℕ from n) + 0 + (k - (0 + k)) = (show ℕ from n)
    rw [Nat.zero_add, Nat.sub_self, Nat.add_zero]
  · change transportArr k ⟨(stageF k).morMap u, stageF_mem k u⟩ = u
    refine morExtU (by change u.1 + 0 + (k - (0 + k)) = u.1; omega) ?_
    rw [valU_transportArr]
    change ctV (shiftV (stageArr k u) k) = _
    rw [shiftV_level _ (stageArr_mem k (show UMor from u)), stageArr_alpha k (show UMor from u), ctV_ctV]

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
