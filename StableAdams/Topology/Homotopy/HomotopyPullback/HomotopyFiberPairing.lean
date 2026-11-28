module

public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.FiberSequence.Comparison
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.Localization.ProductHomotopyFiber
import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.RowLadderCospan
import StableAdams.Topology.Homotopy.HomotopyPullback.HomotopyFiberMap
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pairings of induced homotopy-fibre maps and their transport

For a strict square family sharing a source arrow `f : X → Y` — arrows `f' r : X' r → Y' r` and strict maps of
arrows `(a r, b r) : f → f' r` — the **pairing** `hofibPair a b … : hofib(f) → ∏_r hofib(f' r)` of the induced maps of
homotopy fibres. This is the shape of the product fibre map of a projection into a finite product of bundles.

* **`weq_hofibPair_cube_iff`**: given a second such family `(c r, d r) : g → g' r` and comparison maps of arrows
  `f → g`, `f' r → g' r` with weak components forming strictly commuting cubes, one pairing is weak iff the other is
  (`hofibMap_cube`, `weq_hofibMap_of_weq`, the product of weak equivalences `weq_piMap`, two-out-of-three);
* `weq_hofibPair_congr_pt`, `weq_hofibPair_congr_maps`: the pairing depends on base points and maps only through
  equations.
-/

open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels
open scoped unitInterval Topology

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber

universe uι u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈

section Pair

variable {ι : Type uι} {X : Type u₁} {Y : Type u₂} {X' : ι → Type u₃} {Y' : ι → Type u₄} {Z : Type u₅}
  {W : Type u₆} {Z' : ι → Type u₇} {W' : ι → Type u₈}
  [TopologicalSpace X] [TopologicalSpace Y] [∀ r, TopologicalSpace (X' r)] [∀ r, TopologicalSpace (Y' r)]
  [TopologicalSpace Z] [TopologicalSpace W] [∀ r, TopologicalSpace (Z' r)] [∀ r, TopologicalSpace (W' r)]
  {f : C(X, Y)} {f' : ∀ r, C(X' r, Y' r)} {g : C(Z, W)} {g' : ∀ r, C(Z' r, W' r)}

/-- **The pairing of induced homotopy-fibre maps** `hofib(f) → ∏_r hofib(f' r)`. -/
def hofibPair (a : ∀ r, C(X, X' r)) (b : ∀ r, C(Y, Y' r)) (hsq : ∀ r, (f' r).comp (a r) = (b r).comp f)
    {y₀ : Y} {y₀' : ∀ r, Y' r} (hb : ∀ r, b r y₀ = y₀' r) :
    C(pathFiber f y₀, ∀ r, pathFiber (f' r) (y₀' r)) :=
  ContinuousMap.pi fun r => hofibMap (a r) (b r) (hsq r) (hb r)

theorem hofibPair_apply (a : ∀ r, C(X, X' r)) (b : ∀ r, C(Y, Y' r)) (hsq : ∀ r, (f' r).comp (a r) = (b r).comp f)
    {y₀ : Y} {y₀' : ∀ r, Y' r} (hb : ∀ r, b r y₀ = y₀' r) (q : pathFiber f y₀) (r : ι) :
    hofibPair a b hsq hb q r = hofibMap (a r) (b r) (hsq r) (hb r) q := rfl

variable (a : ∀ r, C(X, X' r)) (b : ∀ r, C(Y, Y' r)) (hsq : ∀ r, (f' r).comp (a r) = (b r).comp f)
  (c : ∀ r, C(Z, Z' r)) (d : ∀ r, C(W, W' r)) (hsq₂ : ∀ r, (g' r).comp (c r) = (d r).comp g)
  (αX : C(X, Z)) (αY : C(Y, W)) (hα : g.comp αX = αY.comp f)
  (αX' : ∀ r, C(X' r, Z' r)) (αY' : ∀ r, C(Y' r, W' r)) (hα' : ∀ r, (g' r).comp (αX' r) = (αY' r).comp (f' r))
  (hcX : ∀ r, (αX' r).comp (a r) = (c r).comp αX) (hcY : ∀ r, (αY' r).comp (b r) = (d r).comp αY)
  {y₀ : Y} {y₀' : ∀ r, Y' r} {w₀ : W} {w₀' : ∀ r, W' r} (hb : ∀ r, b r y₀ = y₀' r) (hd : ∀ r, d r w₀ = w₀' r)
  (hαb : αY y₀ = w₀) (hαb' : ∀ r, αY' r (y₀' r) = w₀' r)

include hα hα' hcX hcY hαb hαb' in
/-- **Transport of the weakness of a pairing of fibre maps along weak comparison cubes.** -/
theorem weq_hofibPair_cube_iff (hX : IsCubicalWeakEquivalence αX) (hY : IsCubicalWeakEquivalence αY)
    (hX' : ∀ r, IsCubicalWeakEquivalence (αX' r)) (hY' : ∀ r, IsCubicalWeakEquivalence (αY' r)) :
    IsCubicalWeakEquivalence (hofibPair a b hsq hb) ↔ IsCubicalWeakEquivalence (hofibPair c d hsq₂ hd) := by
  have h1 := weq_hofibMap_of_weq αX αY hα hαb hX hY
  have h2 := RigidGLSphereBundle.weq_piMap (fun r => hofibMap (αX' r) (αY' r) (hα' r) (hαb' r))
    fun r => weq_hofibMap_of_weq (αX' r) (αY' r) (hα' r) (hαb' r) (hX' r) (hY' r)
  have e : (StableAdams.ArithmeticFractureSquare.Serre.piMap fun r => hofibMap (αX' r) (αY' r) (hα' r) (hαb' r)).comp
      (hofibPair a b hsq hb) = (hofibPair c d hsq₂ hd).comp (hofibMap αX αY hα hαb) :=
    ContinuousMap.ext fun q => funext fun r => DFunLike.congr_fun
      (hofibMap_cube (a r) (b r) (hsq r) (c r) (d r) (hsq₂ r) αX αY hα (αX' r) (αY' r) (hα' r) (hcX r) (hcY r)
        (hb r) (hd r) hαb (hαb' r)) q
  constructor
  · intro h
    have h3 := h2.comp h
    rw [e] at h3
    exact StableAdams.ArithmeticFractureSquare.ModP.Et.isCubicalWeakEquivalence_of_comp_right h1 h3
  · intro h
    have h3 := h.comp h1
    rw [← e] at h3
    exact IsCubicalWeakEquivalence.of_comp h2 h3

/-- The pairing depends on the base points only through equations. -/
theorem weq_hofibPair_congr_pt {z₀ : Y} {z₀' : ∀ r, Y' r} (h : y₀ = z₀) (h' : ∀ r, y₀' r = z₀' r)
    (hb' : ∀ r, b r z₀ = z₀' r) :
    IsCubicalWeakEquivalence (hofibPair a b hsq hb) ↔ IsCubicalWeakEquivalence (hofibPair a b hsq hb') := by
  obtain rfl : y₀' = z₀' := funext h'
  subst h
  rfl

/-- The pairing depends on the maps of the squares only through equations. -/
theorem weq_hofibPair_congr_maps {f₂ : C(X, Y)} {f₂' : ∀ r, C(X' r, Y' r)} {a₂ : ∀ r, C(X, X' r)}
    {b₂ : ∀ r, C(Y, Y' r)} (hf : f = f₂) (hf' : ∀ r, f' r = f₂' r) (ha : ∀ r, a r = a₂ r) (hbb : ∀ r, b r = b₂ r)
    (hsq' : ∀ r, (f₂' r).comp (a₂ r) = (b₂ r).comp f₂) (hb' : ∀ r, b₂ r y₀ = y₀' r) :
    IsCubicalWeakEquivalence (hofibPair a b hsq hb) ↔ IsCubicalWeakEquivalence (hofibPair a₂ b₂ hsq' hb') := by
  obtain rfl : f' = f₂' := funext hf'
  obtain rfl : a = a₂ := funext ha
  obtain rfl : b = b₂ := funext hbb
  subst hf
  rfl

end Pair

end StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber
