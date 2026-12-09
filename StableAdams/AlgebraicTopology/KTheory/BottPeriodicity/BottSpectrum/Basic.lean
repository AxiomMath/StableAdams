module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottMap.CircleSmashToProjectiveLine
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottMap.Smash
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottMap.Singular
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The levels and structure maps of a periodic Bott spectrum

* `lsSimplex`, **`loopSigma m`**: for a continuous `m : I × X → Y` with `m(0, x) = m(1, x) = y₀` and
  `m(t, x₀) = y₀`, the pointed map of `StableAdams.GammaSpaceHomotopyTheory.PtSSet`,
  `S¹ ∧ Sing(X, x₀) ⟶ Sing(Y, y₀)`, `a ∧ σ ↦ (u ↦ m(ε_a u, σ u))` (edge coordinates of the
  simplicial circle; naturality from `edge_nat_or`);
* `loopT`, `cLoop`, `SLp`: the space `ΩT` of loops at `tb` and its singular complex pointed at the
  constant loop;
* `evLoop` (evaluation `I × ΩT → T`) and `bottLoop βp` (`(s, x) ↦ (t ↦ βp(sqC(t, s), x))`, for a
  Bott map `βp : ℂP¹ × T → T` with `βp(P0, x) = tb`);
* `sigEven : S¹ ∧ Sing T ⟶ Sing ΩT`, the map `loopSigma (bottLoop βp)` for `βp` constant on the
  wedge, and `sigOdd : S¹ ∧ Sing ΩT ⟶ Sing T`, the map `loopSigma evLoop`;
* `omE`: the levels `E_{2j} = Sing T`, `E_{2j+1} = Sing ΩT`.
-/

noncomputable section

open CategoryTheory Matrix Set Topology StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.GammaSpaceHomotopyTheory unitInterval
open StableAdams.ArithmeticFractureSquare.ClassicalAdams

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

/-! ### Structure maps from continuous data -/

section LoopSigma

variable {X Y : TopCat.{0}} {x0 : X} {y0 : Y} (m : C(I × X, Y))

/-- The singular simplex `u ↦ m(ε_a u, σ u)`. -/
def lsSimplex {K : SimplexCategoryᵒᵖ} (a : Fin (K.unop.len + 1)) (w : C(Dlt K, X)) : C(Dlt K, Y) :=
  m.comp ((LoopComparison.edgeCoord a).prodMk w)

variable (hm0 : ∀ x, m (0, x) = y0) (hm1 : ∀ x, m (1, x) = y0) (hmb : ∀ t, m (t, x0) = y0)

include hm1 in
theorem lsSimplex_zero {K : SimplexCategoryᵒᵖ} (w : C(Dlt K, X)) :
    lsSimplex m (0 : Fin (K.unop.len + 1)) w = ContinuousMap.const _ y0 :=
  ContinuousMap.ext fun t => by
    change m (LoopComparison.edgeCoord 0 t, w t) = y0
    rw [LoopComparison.edgeCoord_zero, hm1]

include hmb in
theorem lsSimplex_base {K : SimplexCategoryᵒᵖ} (a : Fin (K.unop.len + 1)) :
    lsSimplex m a (ContinuousMap.const _ x0) = ContinuousMap.const _ y0 :=
  ContinuousMap.ext fun _ => hmb _

include hm0 hm1 in
theorem lsSimplex_nat {k l : ℕ} (θ : Fin (l + 1) →o Fin (k + 1)) (a : Fin (k + 1)) (w : C(stdSimplex ℝ (Fin (k + 1)), X))
    (t : stdSimplex ℝ (Fin (l + 1))) :
    m (LoopComparison.edgeCoord (Circle.act θ a) t, w (stdSimplex.map θ t)) =
      m (LoopComparison.edgeCoord a (stdSimplex.map θ t), w (stdSimplex.map θ t)) := by
  rcases edge_nat_or θ a t with h | ⟨h1, h0⟩
  · rw [h]
  · rw [h1, h0, hm1, hm0]

include hm0 hm1 hmb in
/-- **The pointed structure map `S¹ ∧ Sing(X, x₀) ⟶ Sing(Y, y₀)` of continuous data.** -/
def loopSigma : PtSSet.smash ptCircle.{0} (ptSing X x0) ⟶ ptSing Y y0 where
  app K := PointedSmash.lift (X := ptCircle.{0}.obj K) (Y := (ptSing X x0).obj K) (Z := (ptSing Y y0).obj K)
    (fun a x => (Y.toSSetObjEquivSet K).symm (lsSimplex m a.down (X.toSSetObjEquivSet K x)))
    (fun x => congrArg (Y.toSSetObjEquivSet K).symm (lsSimplex_zero m hm1 _))
    (fun a => by
      change (Y.toSSetObjEquivSet K).symm (lsSimplex m a.down
        (X.toSSetObjEquivSet K ((X.toSSetObjEquivSet K).symm (ContinuousMap.const _ x0)))) = _
      rw [Equiv.apply_symm_apply]
      exact congrArg _ (lsSimplex_base m hmb a.down))
  naturality K L θ := PointedSmash.hom_ext fun a x => by
    obtain ⟨w, rfl⟩ := (X.toSSetObjEquivSet K).symm.surjective x
    change (Y.toSSetObjEquivSet L).symm (lsSimplex m (Circle.act θ.unop.toOrderHom a.down)
        (X.toSSetObjEquivSet L ((TopCat.toSSet.obj X).map θ ((X.toSSetObjEquivSet K).symm w)))) =
      (TopCat.toSSet.obj Y).map θ ((Y.toSSetObjEquivSet K).symm
        (lsSimplex m a.down (X.toSSetObjEquivSet K ((X.toSSetObjEquivSet K).symm w))))
    rw [show θ = θ.unop.op from rfl, TopCat.toSSetObjEquivSet_symm_naturality, TopCat.toSSetObjEquivSet_symm_naturality,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    congr 1
    exact ContinuousMap.ext fun t => lsSimplex_nat m hm0 hm1 θ.unop.toOrderHom a.down w t

theorem loopSigma_mk (K : SimplexCategoryᵒᵖ) (a : ptCircle.{0}.obj K) (x : (ptSing X x0).obj K) :
    ((loopSigma m hm0 hm1 hmb).app K).toFun (PointedSmash.mk a x) =
      (Y.toSSetObjEquivSet K).symm (lsSimplex m a.down (X.toSSetObjEquivSet K x)) := rfl

end LoopSigma

/-! ### The loop space of the telescope -/

/-- Loops in `T` at `tb`. -/
def loopT : Set C(I, Tel) := {γ | γ 0 = tb ∧ γ 1 = tb}

/-- The constant loop. -/
def cLoop : loopT := ⟨ContinuousMap.const I tb, rfl, rfl⟩

/-- `Sing ΩT`, pointed at the constant loop. -/
abbrev SLp : PtSSet.{0} := ptSing (TopCat.of loopT) cLoop

/-- Evaluation `I × ΩT → T`. -/
def evLoop : C(I × TopCat.of loopT, TopCat.of Tel) :=
  ⟨fun p => p.2.1 p.1, continuous_eval.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)⟩

theorem evLoop_zero (γ : TopCat.of loopT) : evLoop (0, γ) = tb := γ.2.1
theorem evLoop_one (γ : TopCat.of loopT) : evLoop (1, γ) = tb := γ.2.2
theorem evLoop_base (t : I) : evLoop (t, cLoop) = tb := rfl

section BottLoop

variable (βp : C(Grass 1 2 × Tel, Tel)) (hP : ∀ x, βp (P0, x) = tb) (hT : ∀ y, βp (y, tb) = tb)

/-- The double-loop data of the Bott map, as a map into `C(I, T)`. -/
def bottLoopC : C(I × Tel, C(I, Tel)) :=
  (⟨fun q : (I × Tel) × I => βp (sqC (q.2, q.1.1), q.1.2),
    βp.continuous.comp ((sqC.continuous.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).prodMk
      (continuous_snd.comp continuous_fst))⟩ : C((I × Tel) × I, Tel)).curry

include hP in
theorem bottLoopC_mem (p : I × Tel) : bottLoopC βp p ∈ loopT :=
  ⟨by
    change βp (sqC (0, p.1), p.2) = tb
    rw [sqC_bd _ (Or.inl rfl), hP], by
    change βp (sqC (1, p.1), p.2) = tb
    rw [sqC_bd _ (Or.inr (Or.inl rfl)), hP]⟩

/-- **The Bott loop map** `(s, x) ↦ (t ↦ βp(sqC(t, s), x))`. -/
def bottLoop : C(I × TopCat.of Tel, TopCat.of loopT) :=
  ⟨fun p => ⟨bottLoopC βp p, bottLoopC_mem βp hP p⟩, (bottLoopC βp).continuous.subtype_mk _⟩

include hP in
theorem bottLoop_zero (x : TopCat.of Tel) : bottLoop βp hP (0, x) = cLoop :=
  Subtype.ext (ContinuousMap.ext fun t => by
    change βp (sqC (t, 0), x) = tb
    rw [sqC_bd _ (Or.inr (Or.inr (Or.inl rfl))), hP])

include hP in
theorem bottLoop_one (x : TopCat.of Tel) : bottLoop βp hP (1, x) = cLoop :=
  Subtype.ext (ContinuousMap.ext fun t => by
    change βp (sqC (t, 1), x) = tb
    rw [sqC_bd _ (Or.inr (Or.inr (Or.inr rfl))), hP])

include hT in
theorem bottLoop_base (s : I) : bottLoop βp hP (s, tb) = cLoop :=
  Subtype.ext (ContinuousMap.ext fun _ => hT _)

/-- The even structure map `S¹ ∧ Sing T ⟶ Sing ΩT`. -/
def sigEven : PtSSet.smash ptCircle.{0} STp ⟶ SLp :=
  loopSigma (bottLoop βp hP) (bottLoop_zero βp hP) (bottLoop_one βp hP) (bottLoop_base βp hP hT)

/-- The odd structure map `S¹ ∧ Sing ΩT ⟶ Sing T`. -/
def sigOdd : PtSSet.smash ptCircle.{0} SLp ⟶ STp :=
  loopSigma evLoop evLoop_zero evLoop_one evLoop_base

/-! ### The spectrum -/

/-- The levels. -/
def omE : ℕ → PtSSet.{0}
  | 0 => STp
  | 1 => SLp
  | n + 2 => omE n

end BottLoop

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
