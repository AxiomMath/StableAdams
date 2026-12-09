module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.LevelTransport.Functor
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.InverseImageLift
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.HomologyComparison
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.ComplementaryBlock
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Stabilization to level `k` is a continuous natural transformation on `𝒯_{≤k}`

For an object `a = (m, n)` of `𝒯` with `n ≤ k`, the iterated stabilization `stabArr a (k − n) : (m, n) → (m + (k − n), k)`
is an arrow of `𝒯` (**`stabArr_mem`**). These arrows form

* **`stabToLevel k : (𝒯_{≤k} ⊂ 𝒯) ⇒ transportF k ⋙ stageT k`**, a continuous natural transformation of functors
  `lowCat k → 𝒯`. Its naturality is the matrix identity **`stab_natural`**: for every arrow `f : (m, n) → (M, N)`
  of `𝒯` with `N ≤ k`,
  `f ≫ stab_{(M,N)} = stab_{(m,n)} ≫ stage_k(transportArr k f)`.
  Both sides have `α = f.α`, `β = id` and `φ = diag(f.φ, id_{k−N})` placed on the last `k − N` new lines; the
  ambient coordinates are matched by the explicit index `m + (l − n)`, which equals `M + (l − N)` when `l ≥ N`;
* **`stabToLevelHomotopy k`**: the resulting homotopy on `B_sing(𝒯_{≤k})`, between the inclusion and the transport
  to level `k`.

Supporting entry formulas: `uc_alpha`, `uc_beta`, `uc_phi` (the `c`-fold line arrow has `φ = id_c`), the field
formulas of `stabArr`, `mmV_idV_apply` and `mmV_sel_apply`.
-/

noncomputable section

open CategoryTheory Topology StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.KGeom

/-! ### Entry formulas -/

theorem mmV_idV_apply (N c : ℕ) (A : ℕ → ℕ → ℂ) (i l : ℕ) :
    mmV N A (idV c) i l = if l < c ∧ l < N then A i l else 0 := by
  rw [mmV_entry]
  by_cases hl : l < N
  · rw [Finset.sum_eq_single l (fun s _ hs => by
        simp only [idV]; rw [ite_eq_right (fun h => hs h.1), mul_zero])
      (fun h => absurd (Finset.mem_range.2 hl) h)]
    by_cases hc : l < c <;> simp [idV, hc, hl]
  · rw [Finset.sum_eq_zero fun s hs => by
      have := Finset.mem_range.1 hs
      simp only [idV]; rw [ite_eq_right (fun h => by obtain ⟨h1, _⟩ := h; omega), mul_zero]]
    rw [ite_eq_right (fun h => hl h.2)]

theorem sel_apply (m n c s l : ℕ) :
    blk2 m n 0 (idV c) s l = if s = m + (l - n) ∧ n ≤ l ∧ l < n + c then 1 else 0 := by
  simp only [blk2, idV, Pi.zero_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem mmV_sel_apply (N m n c : ℕ) (A : ℕ → ℕ → ℂ) (i l : ℕ) :
    mmV N A (blk2 m n 0 (idV c)) i l = if n ≤ l ∧ l < n + c ∧ m + (l - n) < N then A i (m + (l - n)) else 0 := by
  rw [mmV_entry]
  simp only [sel_apply, mul_ite, mul_one, mul_zero]
  by_cases hP : n ≤ l ∧ l < n + c
  · have e : ∀ s, (s = m + (l - n) ∧ n ≤ l ∧ l < n + c) ↔ s = m + (l - n) := fun s => ⟨fun h => h.1, fun h => ⟨h, hP⟩⟩
    simp only [e, Finset.sum_ite_eq', Finset.mem_range]
    by_cases hN : m + (l - n) < N
    · rw [ite_eq_left hN, ite_eq_left ⟨hP.1, hP.2, hN⟩]
    · rw [ite_eq_right hN, ite_eq_right (fun h => hN h.2.2)]
  · rw [Finset.sum_eq_zero fun s _ => ite_eq_right (fun h => hP h.2), ite_eq_right (fun h => hP ⟨h.1, h.2.1⟩)]

/-! ### The iterated line arrow and stabilization -/

theorem uc_alpha (c : ℕ) : ∀ i l, (uc c).α i l = 0 := fun i l =>
  colS (uc c).sα i l (by rw [(uc_fields c).1]; exact Nat.zero_le l)

theorem uc_beta (c : ℕ) : ∀ i l, (uc c).β i l = 0 := fun i l =>
  colS (uc c).sβ i l (by rw [(uc_fields c).2.1]; exact Nat.zero_le l)

theorem uc_phi (c : ℕ) : (uc c).φ = idV c := by
  induction c with
  | zero => exact idV_zero_eq.symm
  | succ c ih =>
    rw [uc_succ]
    change blk2 (uc c).M (uc c).N (uc c).φ (idV 1) = idV (c + 1)
    rw [(uc_fields c).2.2.1, (uc_fields c).2.2.2, ih, ← idV_add_eq_blk2]

variable (a : ℕ × ℕ) (c : ℕ)

theorem stabArr_m : (stabArr a c).m = a.1 := by
  change a.1 + (uc c).m = a.1; rw [(uc_fields c).1, Nat.add_zero]

theorem stabArr_n : (stabArr a c).n = a.2 := by
  change a.2 + (uc c).n = a.2; rw [(uc_fields c).2.1, Nat.add_zero]

theorem stabArr_M : (stabArr a c).M = a.1 + c := by
  change a.1 + (uc c).M = _; rw [(uc_fields c).2.2.1]

theorem stabArr_N : (stabArr a c).N = a.2 + c := by
  change a.2 + (uc c).N = _; rw [(uc_fields c).2.2.2]

theorem stabArr_alpha : (stabArr a c).α = idV a.1 := by
  change blk2 a.1 a.1 (idV a.1) (uc c).α = _
  exact blk2_zero_right (RS_idV _) _ (uc_alpha c)

theorem stabArr_beta : (stabArr a c).β = idV (stabArr a c).n := by
  rw [stabArr_n]
  change blk2 a.2 a.2 (idV a.2) (uc c).β = _
  exact blk2_zero_right (RS_idV _) _ (uc_beta c)

theorem stabArr_phi : (stabArr a c).φ = blk2 a.1 a.2 0 (idV c) := by
  change blk2 a.1 a.2 0 (uc c).φ = _
  rw [uc_phi]

/-- **Iterated stabilization arrows lie in `𝒯`.** -/
theorem stabArr_mem : stabArr a c ∈ telMor := stabArr_beta a c

theorem stageArr_phi (k : ℕ) (u : UMor) : (stageArr k u).φ = 0 := by
  change blk2 u.1 0 (0 : ℕ → ℕ → ℂ) 0 = 0
  funext i l; simp [blk2]

/-! ### Naturality -/

/-- **The stabilization square.** For an arrow `f : (m, n) → (M, N)` of `𝒯` with `N ≤ k`,
`f ≫ stab_{(M,N)} = stab_{(m,n)} ≫ stage_k(transportArr k f)` in `S⁻¹𝒰`. -/
theorem stab_natural (f : SMor) (hf : f.β = idV f.n) (k : ℕ) (hk : f.N ≤ k)
    (h1 : (f.M, f.N) = ((stabArr (f.M, f.N) (k - f.N)).m, (stabArr (f.M, f.N) (k - f.N)).n))
    (h2 : ((stabArr (f.m, f.n) (k - f.n)).M, (stabArr (f.m, f.n) (k - f.n)).N) =
      ((stageArr k (transportArr k ⟨f, hf⟩)).m, (stageArr k (transportArr k ⟨f, hf⟩)).n)) :
    sComp f (stabArr (f.M, f.N) (k - f.N)) h1 =
      sComp (stabArr (f.m, f.n) (k - f.n)) (stageArr k (transportArr k ⟨f, hf⟩)) h2 := by
  have hM := telArr_M_split f hf
  have hn := telArr_n_le f hf
  have hαr : ∀ i l, f.M ≤ i → f.α i l = 0 := rowS f.sα
  have hαc : ∀ i l, f.m ≤ l → f.α i l = 0 := colS f.sα
  have hφr : ∀ i l, f.M ≤ i → f.φ i l = 0 := rowS f.sφ
  have hφc : ∀ i l, f.N ≤ l → f.φ i l = 0 := colS f.sφ
  have hφl : ∀ i l, l < f.n → f.φ i l = 0 := telArr_phi_low f hf
  refine SMor.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (stabArr_m (f.m, f.n) (k - f.n)).symm
  · exact (stabArr_n (f.m, f.n) (k - f.n)).symm
  · change (stabArr (f.M, f.N) (k - f.N)).M = f.M + (k - f.N) + 0
    rw [stabArr_M]; rfl
  · change (stabArr (f.M, f.N) (k - f.N)).N = 0 + k
    rw [stabArr_N]; change f.N + (k - f.N) = 0 + k; omega
  · change mmV (stabArr (f.M, f.N) (k - f.N)).m (stabArr (f.M, f.N) (k - f.N)).α f.α =
      mmV (f.M + (k - f.N) + 0) (stageArr k (transportArr k ⟨f, hf⟩)).α (stabArr (f.m, f.n) (k - f.n)).α
    rw [stabArr_alpha, stabArr_alpha, stabArr_m, stageArr_alpha, valU_transportArr, ctV_ctV,
      mmV_idV_left hαr le_rfl]
    funext i l
    rw [mmV_idV_apply]
    change f.α i l = if l < f.m ∧ l < f.M + (k - f.N) + 0 then
      blk2 f.M f.M (telUnitV f) (idV (k - f.N)) i l else 0
    simp only [blk2, telUnitV]
    split_ifs <;> first | rfl | (exfalso; omega) | exact hαr i l (by omega) | exact hαc i l (by omega)
  · rw [sComp_beta f _ h1 hf (stabArr_beta _ _), sComp_beta _ _ h2 (stabArr_beta _ _) (stageArr_mem k _).1]
    exact congrArg idV (stabArr_n (f.m, f.n) (k - f.n)).symm
  · change compφ f (stabArr (f.M, f.N) (k - f.N)) =
      compφ (stabArr (f.m, f.n) (k - f.n)) (stageArr k (transportArr k ⟨f, hf⟩))
    unfold compφ
    rw [stabArr_alpha, stabArr_beta, stabArr_phi, stabArr_m, stabArr_n, ctV_idV,
      mmV_idV_left hφr le_rfl, mmV_idV_right hφc le_rfl, stageArr_phi, (stageArr_mem k _).1, ctV_idV,
      stageArr_alpha, valU_transportArr, ctV_ctV, stabArr_phi, add_zero]
    funext i l
    rw [Pi.add_apply, mmV_idV_apply, mmV_sel_apply]
    change f.φ i l + blk2 f.M f.N 0 (idV (k - f.N)) i l =
      if l < 0 + k ∧ l < 0 + k then
        (if f.n ≤ l ∧ l < f.n + (k - f.n) ∧ f.m + (l - f.n) < f.M + (k - f.N) + 0 then
          blk2 f.M f.M (telUnitV f) (idV (k - f.N)) i (f.m + (l - f.n)) else 0) else 0
    simp only [blk2, telUnitV, idV, Pi.zero_apply]
    split_ifs <;>
      first
        | (exfalso; omega)
        | rfl
        | (simp only [add_zero]; done)
        | (rw [hφr i l (by omega)] <;> simp)
        | (rw [hφc i l (by omega)] <;> simp)
        | (rw [hφl i l (by omega)] <;> simp)
        | (congr 1; omega)
        | (rw [add_zero]; congr 1; omega)

/-! ### The stabilization transformation -/

variable (k : ℕ)

/-- The stabilization arrow of a pair to level `k`, as an arrow of `𝒯`. -/
def stabLv (d : ℕ × ℕ) : telCat.Mor := (⟨stabArr d (k - d.2), stabArr_mem d (k - d.2)⟩ : telMor)

/-- **Stabilization to level `k`**: `(𝒯_{≤k} ⊂ 𝒯) ⇒ transportF k ⋙ stageT k`. -/
def stabToLevel : ContArrowFunctor.ContNatTrans (subValF telCat (lowSet k)) ((transportF k).comp (stageT k)) where
  app a := stabLv k (lowObOf k a)
  continuous_app := (continuous_of_discreteTopology (f := stabLv k)).comp (continuous_lowObOf k)
  src_app a := by
    change (((stabArr (lowObOf k a) (k - (lowObOf k a).2)).m, (stabArr (lowObOf k a) (k - (lowObOf k a).2)).n) :
      ℕ × ℕ) = lowObOf k a
    rw [stabArr_m, stabArr_n]
  tgt_app a := by
    change (((stabArr (lowObOf k a) (k - (lowObOf k a).2)).M, (stabArr (lowObOf k a) (k - (lowObOf k a).2)).N) :
      ℕ × ℕ) = ((lowObOf k a).1 + (k - (lowObOf k a).2) + 0, 0 + k)
    rw [stabArr_M, stabArr_N]
    have := lowObOf_le k a
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  naturality F := by
    apply Subtype.ext
    have hM := telArr_M_split (lowArrOf k F).1 (lowArrOf k F).2
    have hN := lowArr_N_le k F
    have hn := telArr_n_le (lowArrOf k F).1 (lowArrOf k F).2
    exact stab_natural (lowArrOf k F).1 (lowArrOf k F).2 k hN (by rw [stabArr_m, stabArr_n])
      (by
        rw [stabArr_M, stabArr_N]
        change (_, _) = ((lowArrOf k F).1.M + (k - (lowArrOf k F).1.N) + 0, 0 + k)
        exact Prod.ext (by dsimp only; omega) (by dsimp only; omega))

theorem stabToLevel_app (a : (lowCat k).Ob) :
    (show telMor from (stabToLevel k).app a).1 = stabArr (lowObOf k a) (k - (lowObOf k a).2) := rfl

/-- **The stabilization homotopy** on `B_sing(𝒯_{≤k})`: the inclusion into `B_sing 𝒯` is homotopic to the transport
to `𝒰` followed by stage `k`. -/
noncomputable def stabToLevelHomotopy :
    SSet.Homotopy (subValF telCat (lowSet k)).singNerveMap ((transportF k).comp (stageT k)).singNerveMap :=
  (stabToLevel k).singHomotopy

/-- **On homology, the inclusion of `𝒯_{≤k}` factors through stage `k`.** -/
theorem lowInc_homology (q : ℕ) :
    SSet.homologyMap (subValF telCat (lowSet k)).singNerveMap (ModuleCat.of ℤ ℤ) q =
      SSet.homologyMap (transportF k).singNerveMap (ModuleCat.of ℤ ℤ) q ≫
        SSet.homologyMap (stageT k).singNerveMap (ModuleCat.of ℤ ℤ) q := by
  rw [SSet.Homotopy.congr_homologyMap (stabToLevelHomotopy k), ContArrowFunctor.singNerveMap_comp,
    SSet.homologyMap_comp]

/-- Homology of `B_sing(𝒯_{≤k})`. -/
abbrev HLow (q : ℕ) : ModuleCat ℤ := (lowCat k).singNerve.homology (ModuleCat.of ℤ ℤ) q

/-- `H_q` of the inclusion `𝒯_{≤k} ⊂ 𝒯`. -/
def lowIncH (q : ℕ) : HLow k q →ₗ[ℤ] HTc q :=
  (SSet.homologyMap (subValF telCat (lowSet k)).singNerveMap (ModuleCat.of ℤ ℤ) q).hom

/-- `H_q` of the transport `𝒯_{≤k} → 𝒰`. -/
def transportH (q : ℕ) : HLow k q →ₗ[ℤ] HU q :=
  (SSet.homologyMap (transportF k).singNerveMap (ModuleCat.of ℤ ℤ) q).hom

theorem lowIncH_eq (q : ℕ) : lowIncH k q = tLeg q k ∘ₗ transportH k q :=
  congrArg ModuleCat.Hom.hom (lowInc_homology k q)

/-- **Every class supported on `𝒯_{≤k}` lies in the image of the stage-`k` leg.** -/
theorem mem_range_tLeg_of_low (q : ℕ) (y : HLow k q) : ∃ x, tLeg q k x = lowIncH k q y :=
  ⟨transportH k q y, by rw [lowIncH_eq, LinearMap.comp_apply]⟩

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
