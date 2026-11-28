module

public import StableAdams.Topology.Homotopy.HomotopyGroup.SphereTranspositionReflection
public import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coordinate permutations of the native sphere act on suspension-type classes by the sign

On `C_t^{∧ι}`:

* `BH f g`: based homotopy relative to the base point; it is an equivalence relation and is compatible with
  composition (`BH.comp`);
* `reflC_bh_reflC`: all coordinate reflections are based homotopic;
* `reindexC π₀`: the actual coordinate permutation `powReindex π₀`, with `reindexC (π₀ * ρ) = reindexC π₀ ∘ reindexC ρ`;
* **`reindexC_bh_sign`**: `reindexC π₀` is based homotopic to the identity if `sign π₀ = 1` and to `reflC k`
  (any `k`) otherwise;
* **`leftMap_reindex_eq_zpow`**: on a class `p` of `C_t^{∧ι} ∧ B` for which the reflection of target
  coordinate `k` equals the reflection of a source coordinate, `[π₀ ∧ 1 ∘ p] = [p] ^ sign π₀`.
-/

open CategoryTheory Topology unitInterval
open scoped Topology.Homotopy

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.ReflPerm

open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.PtCGWH StableAdams.SectionedFibrationClassification.TopSp
open StableAdams.ConnectiveComplexKTheory.SymStab.SphereRot StableAdams.ConnectiveComplexKTheory.SymStab.SmashRot
open StableAdams.ConnectiveComplexKTheory.SymStab.ReflSwap

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Based homotopy of self-maps of `C_t^{∧ι}`, relative to the base point. -/
def BH (f g : C(powObj Cir ι, powObj Cir ι)) : Prop :=
  f.HomotopicRel g {(powObj Cir ι).pt}

lemma BH.refl (f : C(powObj Cir ι, powObj Cir ι)) : BH f f := ContinuousMap.HomotopicRel.refl f

lemma BH.symm {f g : C(powObj Cir ι, powObj Cir ι)} (h : BH f g) : BH g f :=
  ContinuousMap.HomotopicRel.symm h

lemma BH.trans {f g h : C(powObj Cir ι, powObj Cir ι)} (h₁ : BH f g) (h₂ : BH g h) : BH f h :=
  ContinuousMap.HomotopicRel.trans h₁ h₂

/-- Composition of based homotopies. -/
lemma BH.comp {f f' g g' : C(powObj Cir ι, powObj Cir ι)} (hg0 : g (powObj Cir ι).pt = (powObj Cir ι).pt)
    (hf : BH f f') (hg : BH g g') : BH (f.comp g) (f'.comp g') := by
  obtain ⟨H⟩ := hf
  obtain ⟨G⟩ := hg
  refine ⟨{ toFun := fun p => H (p.1, G p)
            continuous_toFun := H.continuous.comp (continuous_fst.prodMk G.continuous)
            map_zero_left := fun x => by
              change H (0, G (0, x)) = f (g x)
              rw [ContinuousMap.HomotopyWith.apply_zero, ContinuousMap.HomotopyWith.apply_zero]
            map_one_left := fun x => by
              change H (1, G (1, x)) = f' (g' x)
              rw [ContinuousMap.HomotopyWith.apply_one, ContinuousMap.HomotopyWith.apply_one]
            prop' := fun t x hx => ?_ }⟩
  obtain rfl := Set.mem_singleton_iff.mp hx
  change H (t, G (t, _)) = f (g _)
  rw [ContinuousMap.HomotopyRel.eq_fst G t (Set.mem_singleton _), hg0,
    ContinuousMap.HomotopyRel.eq_fst H t (Set.mem_singleton _)]

/-- The actual coordinate permutation `powReindex π₀`. -/
def reindexC (π₀ : Equiv.Perm ι) : C(powObj Cir ι, powObj Cir ι) := PtCGWH.Hom.toFun (powReindex Cir π₀)

lemma reindexC_pt (π₀ : Equiv.Perm ι) : reindexC π₀ (powObj Cir ι).pt = (powObj Cir ι).pt := map_pt' _

lemma reindexC_cubeQ (π₀ : Equiv.Perm ι) (y : ι → I) : reindexC π₀ (cubeQ y) = cubeQ (y ∘ π₀.symm) :=
  reindex_cubeQ π₀ y

lemma reindexC_mul (π₀ ρ : Equiv.Perm ι) : reindexC (π₀ * ρ) = (reindexC π₀).comp (reindexC ρ) := by
  ext z
  obtain ⟨y, rfl⟩ := cubeQ_surjective z
  change reindexC (π₀ * ρ) (cubeQ y) = reindexC π₀ (reindexC ρ (cubeQ y))
  rw [reindexC_cubeQ, reindexC_cubeQ, reindexC_cubeQ]
  rfl

lemma reindexC_one : reindexC (1 : Equiv.Perm ι) = ContinuousMap.id _ := by
  ext z
  obtain ⟨y, rfl⟩ := cubeQ_surjective z
  change reindexC 1 (cubeQ y) = cubeQ y
  rw [reindexC_cubeQ]; rfl

lemma reindexC_swap (i j : ι) : reindexC (Equiv.swap i j) = swapC i j := rfl

lemma reflC_comp_reflC (k : ι) : (reflC k).comp (reflC k) = ContinuousMap.id (powObj Cir ι) := by
  ext z
  obtain ⟨y, rfl⟩ := cubeQ_surjective z
  change reflQ k (reflQ k (cubeQ y)) = cubeQ y
  rw [reflQ_cubeQ, reflQ_cubeQ]
  congr 1
  funext m
  by_cases h : m = k
  · subst h; simp [reflY]
  · simp [reflY, Function.update_of_ne h]

/-- All coordinate reflections are based homotopic. -/
lemma reflC_bh_reflC (a k : ι) : BH (reflC a) (reflC k) := by
  by_cases h : a = k
  · subst h; exact BH.refl _
  · have h1 : BH (reflC a) (swapC a k) := ⟨reflRotHom a k h⟩
    have h2 : BH (reflC k) (swapC k a) := ⟨reflRotHom k a (Ne.symm h)⟩
    rw [show swapC k a = swapC a k by rw [swapC, swapC, Equiv.swap_comm]] at h2
    exact h1.trans h2.symm

/-- The sign class of a permutation: the identity or a reflection. -/
def signMap (k : ι) (π₀ : Equiv.Perm ι) : C(powObj Cir ι, powObj Cir ι) :=
  if Equiv.Perm.sign π₀ = 1 then ContinuousMap.id _ else reflC k

lemma int_units_cases (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

/-- **A coordinate permutation is based homotopic to the identity or to a reflection, by its sign.** -/
theorem reindexC_bh_sign (k : ι) (π₀ : Equiv.Perm ι) : BH (reindexC π₀) (signMap k π₀) := by
  induction π₀ using Equiv.Perm.swap_induction_on with
  | one =>
    rw [reindexC_one, signMap, ite_eq_left Equiv.Perm.sign_one]
    exact BH.refl _
  | swap_mul f a b hab ih =>
    have e : reindexC (Equiv.swap a b * f) = (swapC a b).comp (reindexC f) := reindexC_mul _ _
    rw [e]
    have hs : BH (swapC a b) (reflC k) :=
      BH.trans (BH.symm (show BH (reflC a) (swapC a b) from ⟨reflRotHom a b hab⟩))
        (reflC_bh_reflC a k)
    have hc := BH.comp (reindexC_pt f) hs ih
    refine hc.trans ?_
    rw [signMap, signMap, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab]
    rcases int_units_cases (Equiv.Perm.sign f) with h | h
    · rw [h, ite_eq_left rfl, ite_eq_right (by decide)]
      exact BH.refl _
    · rw [h, ite_eq_right (by decide), ite_eq_left (by decide), reflC_comp_reflC]
      exact BH.refl _

variable {B₀ : Type} [TopologicalSpace B₀] (c₀ : B₀)

omit [DecidableEq ι] [Nonempty ι] in
lemma leftMap_congr {f g : C(powObj Cir ι, powObj Cir ι)} (h : f = g)
    (hf : f (powObj Cir ι).pt = (powObj Cir ι).pt) (hg : g (powObj Cir ι).pt = (powObj Cir ι).pt) :
    leftMap c₀ f hf = leftMap c₀ g hg := by
  subst h; rfl

/-- **Coordinate permutations act on reflection-symmetric classes by the sign.** -/
theorem leftMap_reindex_eq_zpow {N : Type*} [DecidableEq N] [Nonempty N] (k : ι) (s : N)
    (π₀ : Equiv.Perm ι) (p : Ω^ N (TopSmash (powObj Cir ι).pt c₀) (smashBase _ c₀))
    (hp : ∀ t, leftMap c₀ (reflC k) (reflC_pt k) (p t) =
      p (fun m => if m = s then unitInterval.symm (t s) else t m)) :
    CubeSwap.cls (basedLoopMap (leftMap c₀ (reindexC π₀) (reindexC_pt π₀)) (leftMap_base c₀ _ _) p) =
      CubeSwap.cls p ^ ((Equiv.Perm.sign π₀ : ℤˣ) : ℤ) := by
  obtain ⟨H⟩ := reindexC_bh_sign k π₀
  have hsg : signMap k π₀ (powObj Cir ι).pt = (powObj Cir ι).pt := by
    unfold signMap; split_ifs
    · rfl
    · exact reflC_pt k
  have h1 := basedLoopMap_homotopic (leftMap_base c₀ (reindexC π₀) (reindexC_pt π₀))
    (leftMap_base c₀ (signMap k π₀) hsg) (homotopyLeft c₀ (reindexC_pt π₀) hsg H) p
  change CubeSwap.cls _ = _ at h1
  rw [h1]
  rcases int_units_cases (Equiv.Perm.sign π₀) with h | h
  · have hm : signMap k π₀ = ContinuousMap.id _ := by rw [signMap, ite_eq_left h]
    rw [h, Units.val_one, zpow_one]
    have : basedLoopMap (leftMap c₀ (signMap k π₀) hsg) (leftMap_base c₀ _ hsg) p = p := by
      apply GenLoop.ext; intro t
      change leftMap c₀ (signMap k π₀) hsg (p t) = p t
      rw [leftMap_congr c₀ hm hsg rfl]
      generalize p t = w
      induction w using Quot.ind with | mk z => rfl
    rw [this]; rfl
  · have hm : signMap k π₀ = reflC k := by rw [signMap, ite_eq_right (by rw [h]; decide)]
    rw [h, Units.val_neg, Units.val_one, zpow_neg_one]
    have : basedLoopMap (leftMap c₀ (signMap k π₀) hsg) (leftMap_base c₀ _ hsg) p =
        basedLoopMap (leftMap c₀ (reflC k) (reflC_pt k)) (leftMap_base c₀ _ _) p := by
      apply GenLoop.ext; intro t
      change leftMap c₀ (signMap k π₀) hsg (p t) = leftMap c₀ (reflC k) (reflC_pt k) (p t)
      rw [leftMap_congr c₀ hm hsg (reflC_pt k)]
    rw [this]
    exact leftMap_refl_eq_inv k c₀ s p hp

end StableAdams.ConnectiveComplexKTheory.SymStab.ReflPerm
