module

public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.SerreFibration.FiberwiseComparison
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.TopologicalSource
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy invariance of the mapping-path homotopy pullback, with no connectivity hypotheses

For a map of cospans `(a, b, c) : (r : Y → B ← C : l) → (r' : Y' → B' ← C' : l')` whose three components are cubical
weak equivalences, the induced map of mapping-path homotopy pullbacks `hoPbMap a b c` is a cubical weak
equivalence (**`isCubicalWeakEquivalence_hoPbMap`**). No simple connectivity, path connectivity or nonemptiness is
assumed (the normalizer sections are not simply connected).

* `isCubicalWeakEquivalence_hoPbMap_base`: the case `c = 𝟙`, `l' = b ∘ l`, fibrewise over the identity of `C` (the
  fibres are the path fibres of the left legs, `isCubicalWeakEquivalence_mappingPathFiberMap`);
* `hoSwap`, `hoSwap_hoSwap`: the swap `Y ×^h_B C ≅ C ×^h_B Y` reversing the path;
* `isCubicalWeakEquivalence_hoPbMap_right`: the case `a = 𝟙`, `b = 𝟙`, through the swap.
-/

open CategoryTheory StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.ArithmeticFracture
open scoped unitInterval

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc

section Generic

variable {Y B C Y' B' C' : Type*} [TopologicalSpace Y] [TopologicalSpace B] [TopologicalSpace C]
  [TopologicalSpace Y'] [TopologicalSpace B'] [TopologicalSpace C']

/-- **Change of the left leg and of the base, fibrewise over the right corner.** -/
theorem isCubicalWeakEquivalence_hoPbMap_base {r : C(Y, B)} {l : C(C, B)} {r' : C(Y', B')}
    (a : C(Y, Y')) (b : C(B, B')) (h1 : r'.comp a = b.comp r)
    (ha : IsCubicalWeakEquivalence a) (hb : IsCubicalWeakEquivalence b) :
    IsCubicalWeakEquivalence (hoPbMap (l' := b.comp l) a b (ContinuousMap.id C) h1 rfl) := by
  have hF : (hoFst r' (b.comp l)).comp (hoPbMap (l' := b.comp l) a b (ContinuousMap.id C) h1 rfl) = hoFst r l := rfl
  refine isCubicalWeakEquivalence_of_fiberMap (isSerreFibration_hoFst r l)
    (isSerreFibration_hoFst r' (b.comp l)) _ hF fun z => ?_
  have e : fiberMap (hoPbMap (l' := b.comp l) a b (ContinuousMap.id C) h1 rfl) hF z =
      (⟨(pullbackFiberHomeomorph (b.comp l) (endpointMap r') z).symm,
          (pullbackFiberHomeomorph (b.comp l) (endpointMap r') z).symm.continuous⟩ :
          C(fiber (endpointMap r') (b (l z)), fiber (hoFst r' (b.comp l)) z)).comp
        ((mappingPathFiberMap a b h1 (l z)).comp
          (⟨pullbackFiberHomeomorph l (endpointMap r) z, (pullbackFiberHomeomorph l (endpointMap r) z).continuous⟩ :
            C(fiber (hoFst r l) z, fiber (endpointMap r) (l z)))) :=
    ContinuousMap.ext fun x => Subtype.ext (Subtype.ext (Prod.ext x.2 rfl))
  rw [e]
  exact (isCubicalWeakEquivalence_homeomorph _).comp
    ((isCubicalWeakEquivalence_mappingPathFiberMap a b h1 ha hb (l z)).comp
      (isCubicalWeakEquivalence_homeomorph _))

/-- The same, for any right leg equal to `b ∘ l`. -/
theorem isCubicalWeakEquivalence_hoPbMap_base' {r : C(Y, B)} {l : C(C, B)} {r' : C(Y', B')} {l₂ : C(C, B')}
    (a : C(Y, Y')) (b : C(B, B')) (h1 : r'.comp a = b.comp r) (h2 : l₂.comp (ContinuousMap.id C) = b.comp l)
    (ha : IsCubicalWeakEquivalence a) (hb : IsCubicalWeakEquivalence b) :
    IsCubicalWeakEquivalence (hoPbMap (l' := l₂) a b (ContinuousMap.id C) h1 h2) := by
  have h : l₂ = b.comp l := h2
  subst h
  exact isCubicalWeakEquivalence_hoPbMap_base a b h1 ha hb

/-- The reversal of paths in `I`. -/
abbrev revI : C(I, I) := ⟨unitInterval.symm, unitInterval.continuous_symm⟩

/-- **The swap** `Y ×^h_B C → C ×^h_B Y`, `(c, y, γ) ↦ (y, c, γ⁻¹)`. -/
def hoSwap (r : C(Y, B)) (l : C(C, B)) : C(hoPullback r l, hoPullback l r) where
  toFun z := ⟨(z.1.2.1.1, ⟨(z.1.1, z.1.2.1.2.comp revI), by
      change z.1.2.1.2 (unitInterval.symm 0) = l z.1.1
      rw [unitInterval.symm_zero]; exact z.2.symm⟩), by
      change r z.1.2.1.1 = z.1.2.1.2 (unitInterval.symm 1)
      rw [unitInterval.symm_one]; exact z.1.2.2.symm⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine ((continuous_fst.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))).prodMk ?_
    refine Continuous.subtype_mk ?_ _
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      ((ContinuousMap.continuous_precomp revI).comp
        (continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))))

theorem hoSwap_hoSwap (r : C(Y, B)) (l : C(C, B)) : (hoSwap l r).comp (hoSwap r l) = ContinuousMap.id _ :=
  ContinuousMap.ext fun z => Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext rfl
    (ContinuousMap.ext fun s => congrArg z.1.2.1.2 (unitInterval.symm_symm s)))))

/-- The swap as a homeomorphism. -/
def hoSwapHomeo (r : C(Y, B)) (l : C(C, B)) : hoPullback r l ≃ₜ hoPullback l r where
  toFun := hoSwap r l
  invFun := hoSwap l r
  left_inv z := DFunLike.congr_fun (hoSwap_hoSwap r l) z
  right_inv z := DFunLike.congr_fun (hoSwap_hoSwap l r) z
  continuous_toFun := (hoSwap r l).continuous
  continuous_invFun := (hoSwap l r).continuous

/-- **Change of the right leg alone.** -/
theorem isCubicalWeakEquivalence_hoPbMap_right {r : C(Y, B)} {l' : C(C', B)} (c : C(C, C'))
    (hc : IsCubicalWeakEquivalence c) :
    IsCubicalWeakEquivalence (hoPbMap (r := r) (l := l'.comp c) (r' := r) (l' := l') (ContinuousMap.id Y)
      (ContinuousMap.id B) c rfl rfl) := by
  have e : (hoSwap r l').comp (hoPbMap (r := r) (l := l'.comp c) (r' := r) (l' := l') (ContinuousMap.id Y)
      (ContinuousMap.id B) c rfl rfl) =
      (hoPbMap (r := l'.comp c) (l := r) (r' := l') (l' := r) c (ContinuousMap.id B) (ContinuousMap.id Y) rfl rfl).comp
        (hoSwap r (l'.comp c)) := rfl
  have h1 := isCubicalWeakEquivalence_hoPbMap_left (r := l'.comp c) (l := r) (r' := l') c (ContinuousMap.id B)
    (ContinuousMap.id Y) rfl rfl rfl rfl hc
  have h2 : IsCubicalWeakEquivalence ((hoSwap r l').comp (hoPbMap (r := r) (l := l'.comp c) (r' := r) (l' := l')
      (ContinuousMap.id Y) (ContinuousMap.id B) c rfl rfl)) := by
    rw [e]
    exact h1.comp (isCubicalWeakEquivalence_homeomorph (hoSwapHomeo r (l'.comp c)))
  exact (isCubicalWeakEquivalence_homeomorph (hoSwapHomeo r l')).of_comp h2

/-- **Homotopy invariance of the mapping-path homotopy pullback**: a map of cospans with three cubical weak
equivalences induces a cubical weak equivalence of homotopy pullbacks. -/
theorem isCubicalWeakEquivalence_hoPbMap {r : C(Y, B)} {l : C(C, B)} {r' : C(Y', B')} {l' : C(C', B')}
    (a : C(Y, Y')) (b : C(B, B')) (c : C(C, C')) (h1 : r'.comp a = b.comp r) (h2 : l'.comp c = b.comp l)
    (ha : IsCubicalWeakEquivalence a) (hb : IsCubicalWeakEquivalence b) (hc : IsCubicalWeakEquivalence c) :
    IsCubicalWeakEquivalence (hoPbMap a b c h1 h2) := by
  have e : hoPbMap a b c h1 h2 =
      (hoPbMap (r := r') (l := l'.comp c) (r' := r') (l' := l') (ContinuousMap.id Y') (ContinuousMap.id B') c
        rfl rfl).comp (hoPbMap (r := r) (l := l) (r' := r') (l' := l'.comp c) a b (ContinuousMap.id C) h1 h2) :=
    ContinuousMap.ext fun _ => Subtype.ext (Prod.ext rfl (Subtype.ext rfl))
  rw [e]
  exact (isCubicalWeakEquivalence_hoPbMap_right c hc).comp (isCubicalWeakEquivalence_hoPbMap_base' a b h1 h2 ha hb)

end Generic

/-! ### Fracture squares along equivalences of arrows -/

end StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
