module

public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.FiberSequence.Comparison
import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.RowLadderCospan
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Transporting weakness of an induced homotopy-fibre map along weak comparison faces

* `weq_hofibMap_of_weq`: a strict square whose two components are weak induces a weak map of homotopy fibres
  (`Serre.isCubicalWeakEquivalence_pathFiberMap`, any basepoint equation);
* `hofibMap_cube`, **`weq_hofibMap_cube_iff`**: for a strictly commuting cube — two maps of arrows `(a, b) : f → f'`
  and `(c, d) : g → g'`, and comparison maps of arrows `f → g`, `f' → g'` with weak components — the induced map of
  homotopy fibres of `(a, b)` is weak iff that of `(c, d)` is. This is the engine that moves the actual fibre-map
  criterion along each leg of the pointed `P_p`/strict-localization zigzag.
-/

open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ReducedLocalization StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.ArithmeticFractureSquare.PathModels
open scoped unitInterval Topology

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber

universe u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈

section Cube

variable {X : Type u₁} {Y : Type u₂} {X' : Type u₃} {Y' : Type u₄} {Z : Type u₅} {W : Type u₆}
  {Z' : Type u₇} {W' : Type u₈}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
  [TopologicalSpace Z] [TopologicalSpace W] [TopologicalSpace Z'] [TopologicalSpace W']
  {f : C(X, Y)} {f' : C(X', Y')} {g : C(Z, W)} {g' : C(Z', W')}

/-- **Weak components induce a weak map of homotopy fibres.** -/
theorem weq_hofibMap_of_weq (a : C(X, X')) (b : C(Y, Y')) (hsq : f'.comp a = b.comp f) {y₀ : Y} {y₀' : Y'}
    (hb : b y₀ = y₀') (ha : IsCubicalWeakEquivalence a) (hbw : IsCubicalWeakEquivalence b) :
    IsCubicalWeakEquivalence (hofibMap a b hsq hb) := by
  subst hb
  rw [hofibMap_rfl]
  exact isCubicalWeakEquivalence_pathFiberMap a b hsq ha hbw y₀

variable (a : C(X, X')) (b : C(Y, Y')) (hsq : f'.comp a = b.comp f) (c : C(Z, Z')) (d : C(W, W'))
  (hsq₂ : g'.comp c = d.comp g) (αX : C(X, Z)) (αY : C(Y, W)) (hα : g.comp αX = αY.comp f)
  (αX' : C(X', Z')) (αY' : C(Y', W')) (hα' : g'.comp αX' = αY'.comp f')
  (hcX : αX'.comp a = c.comp αX) (hcY : αY'.comp b = d.comp αY)
  {y₀ : Y} {y₀' : Y'} {w₀ : W} {w₀' : W'} (hb : b y₀ = y₀') (hd : d w₀ = w₀') (hαb : αY y₀ = w₀)
  (hαb' : αY' y₀' = w₀')

include hcX hcY in
/-- The commuting cube of induced maps of homotopy fibres. -/
theorem hofibMap_cube :
    (hofibMap αX' αY' hα' hαb').comp (hofibMap a b hsq hb) =
      (hofibMap c d hsq₂ hd).comp (hofibMap αX αY hα hαb) :=
  ContinuousMap.ext fun q => Subtype.ext (Prod.ext (DFunLike.congr_fun hcX q.1.1)
    (ContinuousMap.ext fun t => DFunLike.congr_fun hcY (q.1.2 t)))

include hα hα' hcX hcY hαb hαb' in
/-- **Transport of the fibre-map criterion along weak comparison faces.** -/
theorem weq_hofibMap_cube_iff (hX : IsCubicalWeakEquivalence αX) (hY : IsCubicalWeakEquivalence αY)
    (hX' : IsCubicalWeakEquivalence αX') (hY' : IsCubicalWeakEquivalence αY') :
    IsCubicalWeakEquivalence (hofibMap a b hsq hb) ↔ IsCubicalWeakEquivalence (hofibMap c d hsq₂ hd) := by
  have h1 := weq_hofibMap_of_weq αX αY hα hαb hX hY
  have h2 := weq_hofibMap_of_weq αX' αY' hα' hαb' hX' hY'
  have e := hofibMap_cube a b hsq c d hsq₂ αX αY hα αX' αY' hα' hcX hcY hb hd hαb hαb'
  constructor
  · intro h
    have h3 := h2.comp h
    rw [e] at h3
    exact StableAdams.ArithmeticFractureSquare.ModP.Et.isCubicalWeakEquivalence_of_comp_right h1 h3
  · intro h
    have h3 := h.comp h1
    rw [← e] at h3
    exact IsCubicalWeakEquivalence.of_comp h2 h3

end Cube

end StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber
