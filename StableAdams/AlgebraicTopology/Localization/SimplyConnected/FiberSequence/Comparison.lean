module

public import StableAdams.Topology.Homotopy.MappingPathSpace.Fibration
public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.Functor
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The comparison map `c : L_S F → hofib(L_S p)`

* `hofibMap`: the map of path fibers `P(f; y₀) → P(f'; y₀')`, `(x, γ) ↦ (a x, b ∘ γ)`, of a strictly
  commuting square together with an equation `b y₀ = y₀'` of basepoints (`Serre.pathFiberMap` is
  the case `y₀' = b y₀`).
* `fiberComparison j p hpj : F → hofib(p) = P(p; b₀)`, `z ↦ (j z, const_{b₀})`, for pointed
  maps with `p ∘ j = 0` (strictly); it is natural for strict maps of such diagrams.
* `lsComp_eq_zero`: since `L_S` is a functor preserving zero maps, `L_S p ∘ L_S j = 0`.
* `comparison S j p hpj : L_S F → hofib(L_S p)`, `z ↦ (L_S j z, const)`, the map `c`; it is
  natural for strict maps of fibration diagrams (`comparison_natural`).
-/

open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ReducedLocalization StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.ArithmeticFractureSquare.PathModels
open scoped unitInterval Topology

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber

/-! ### Maps of path fibers -/

section PathFiberMap

variable {X : Type*} {Y : Type*} {X' : Type*} {Y' : Type*} {X'' : Type*} {Y'' : Type*}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
  [TopologicalSpace X''] [TopologicalSpace Y'']
  {f : C(X, Y)} {f' : C(X', Y')} {f'' : C(X'', Y'')}

/-- The map of path fibers `P(f; y₀) → P(f'; y₀')`, `(x, γ) ↦ (a x, b ∘ γ)`, induced by a strictly
commuting square `f' a = b f` and an equation of basepoints `b y₀ = y₀'`. -/
def hofibMap (a : C(X, X')) (b : C(Y, Y')) (hsq : f'.comp a = b.comp f) {y₀ : Y} {y₀' : Y'}
    (hb : b y₀ = y₀') : C(pathFiber f y₀, pathFiber f' y₀') :=
  ⟨fun q => ⟨(a q.1.1, b.comp q.1.2), mappingPathMap_mem a b hsq q.1 q.2.1,
      (congrArg b q.2.2).trans hb⟩,
    ((a.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((ContinuousMap.continuous_postcomp b).comp
        (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩

@[simp]
theorem hofibMap_apply (a : C(X, X')) (b : C(Y, Y')) (hsq : f'.comp a = b.comp f) {y₀ : Y}
    {y₀' : Y'} (hb : b y₀ = y₀') (q : pathFiber f y₀) :
    (hofibMap a b hsq hb q : X' × C(I, Y')) = (a q.1.1, b.comp q.1.2) := rfl

/-- `Serre.pathFiberMap` is the case `y₀' = b y₀`. -/
theorem hofibMap_rfl (a : C(X, X')) (b : C(Y, Y')) (hsq : f'.comp a = b.comp f) (y₀ : Y) :
    hofibMap a b hsq (rfl : b y₀ = b y₀) = Serre.pathFiberMap a b hsq y₀ := rfl

end PathFiberMap

/-! ### The comparison for a strict zero composite -/

section Comparison

variable {F E B : PtSp.{u}} (j : PtHom F E) (p : PtHom E B)

/-- The pointwise form of the strict zero identity `p j = 0`. -/
theorem map_map_eq_base (hpj : PtHom.comp p j = PtHom.zero F B) (z : F.carrier) :
    p.toFun (j.toFun z) = B.base :=
  congrArg (fun g : PtHom F B => g.toFun z) hpj

/-- **The comparison with the homotopy fiber** `F → hofib(p) = P(p; b₀)`,
`z ↦ (j z, const_{b₀})`, for a strict zero composite `p j = 0`. -/
def fiberComparison (hpj : PtHom.comp p j = PtHom.zero F B) :
    C(F.carrier, pathFiber p.toFun B.base) :=
  ⟨fun z => ⟨(j.toFun z, ContinuousMap.const I B.base), (map_map_eq_base j p hpj z).symm, rfl⟩,
    (j.toFun.continuous.prodMk continuous_const).subtype_mk _⟩

@[simp]
theorem fiberComparison_apply (hpj : PtHom.comp p j = PtHom.zero F B) (z : F.carrier) :
    (fiberComparison j p hpj z : E.carrier × C(I, B.carrier)) =
      (j.toFun z, ContinuousMap.const I B.base) := rfl

variable {F' E' B' : PtSp.{u}} (j' : PtHom F' E') (p' : PtHom E' B')

/-- **Naturality of the comparison** for a strict map `(f_F, f_E, f_B)` of diagrams with strict
zero composites. -/
theorem fiberComparison_natural (hpj : PtHom.comp p j = PtHom.zero F B)
    (hpj' : PtHom.comp p' j' = PtHom.zero F' B') (fF : PtHom F F') (fE : PtHom E E')
    (fB : PtHom B B') (hj : PtHom.comp j' fF = PtHom.comp fE j)
    (hp : PtHom.comp p' fE = PtHom.comp fB p) :
    (hofibMap fE.toFun fB.toFun (congrArg PtHom.toFun hp) fB.map_base).comp
        (fiberComparison j p hpj) =
      (fiberComparison j' p' hpj').comp fF.toFun := by
  refine ContinuousMap.ext fun z => Subtype.ext (Prod.ext ?_ ?_)
  · exact (congrArg (fun g : PtHom F E' => g.toFun z) hj).symm
  · exact ContinuousMap.ext fun _ => fB.map_base

/-! ### Applying the strict localization -/

variable (S : Submonoid ℤ)

/-- **`L_S p ∘ L_S j = 0`**: `L_S` is a functor and preserves zero maps. -/
theorem lsComp_eq_zero (hpj : PtHom.comp p j = PtHom.zero F B) :
    PtHom.comp (lsHom.{u} S p) (lsHom.{u} S j) = PtHom.zero (lsPt.{u} S F) (lsPt.{u} S B) := by
  refine PtHom.ext ?_
  change (lsMap.{u} S p).comp (lsMap.{u} S j) = ContinuousMap.const _ (lsBase.{u} S B)
  rw [← lsMap_comp, hpj, lsMap_zero]

/-- **The comparison** `c : L_S F → hofib(L_S p)`, `z ↦ (L_S j(z), constant path)`. -/
def comparison (hpj : PtHom.comp p j = PtHom.zero F B) :
    C(LS.{u} S F, pathFiber (lsMap.{u} S p) (lsBase.{u} S B)) :=
  fiberComparison (lsHom.{u} S j) (lsHom.{u} S p) (lsComp_eq_zero j p S hpj)

/-- **The formula** `c(z) = (L_S j(z), constant path)`. -/
@[simp]
theorem comparison_apply (hpj : PtHom.comp p j = PtHom.zero F B) (z : LS.{u} S F) :
    (comparison j p S hpj z : LS.{u} S E × C(I, LS.{u} S B)) =
      (lsMap.{u} S j z, ContinuousMap.const I (lsBase.{u} S B)) := rfl

/-- The map `hofib(L_S p) → hofib(L_S p')` induced by a strict map of fibration diagrams. -/
def lsHofibMap (fE : PtHom E E') (fB : PtHom B B') (hp : PtHom.comp p' fE = PtHom.comp fB p) :
    C(pathFiber (lsMap.{u} S p) (lsBase.{u} S B), pathFiber (lsMap.{u} S p') (lsBase.{u} S B')) :=
  hofibMap (lsMap.{u} S fE) (lsMap.{u} S fB)
    ((lsMap_comp.{u} S p' fE).symm.trans ((congrArg (lsMap.{u} S) hp).trans (lsMap_comp.{u} S fB p)))
    (lsMap_base.{u} S fB)

/-- **Naturality of `c`** for strict maps of fibration diagrams. -/
theorem comparison_natural (hpj : PtHom.comp p j = PtHom.zero F B)
    (hpj' : PtHom.comp p' j' = PtHom.zero F' B') (fF : PtHom F F') (fE : PtHom E E')
    (fB : PtHom B B') (hj : PtHom.comp j' fF = PtHom.comp fE j)
    (hp : PtHom.comp p' fE = PtHom.comp fB p) :
    (lsHofibMap p p' S fE fB hp).comp (comparison j p S hpj) =
      (comparison j' p' S hpj').comp (lsMap.{u} S fF) := by
  have hj' : PtHom.comp (lsHom.{u} S j') (lsHom.{u} S fF) =
      PtHom.comp (lsHom.{u} S fE) (lsHom.{u} S j) := PtHom.ext (by
    change (lsMap.{u} S j').comp (lsMap.{u} S fF) = (lsMap.{u} S fE).comp (lsMap.{u} S j)
    rw [← lsMap_comp, ← lsMap_comp, hj])
  have hp' : PtHom.comp (lsHom.{u} S p') (lsHom.{u} S fE) =
      PtHom.comp (lsHom.{u} S fB) (lsHom.{u} S p) := PtHom.ext (by
    change (lsMap.{u} S p').comp (lsMap.{u} S fE) = (lsMap.{u} S fB).comp (lsMap.{u} S p)
    rw [← lsMap_comp, ← lsMap_comp, hp])
  exact fiberComparison_natural (lsHom.{u} S j) (lsHom.{u} S p) (lsHom.{u} S j')
    (lsHom.{u} S p') _ _ (lsHom.{u} S fF) (lsHom.{u} S fE) (lsHom.{u} S fB) hj' hp'

variable {F'' E'' B'' : PtSp.{u}} (p'' : PtHom E'' B'')

end Comparison

end StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber
