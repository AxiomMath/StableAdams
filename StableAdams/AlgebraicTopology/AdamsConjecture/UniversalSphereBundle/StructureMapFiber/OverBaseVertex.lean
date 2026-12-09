module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.StructureMapFiber.FiberMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.SphereFiber.RealizedFiber
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.HomotopyCartesianDescent
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Vertex fibres of maps of rigid quotients: trivializations and the generic comparison

At the actual base vertex `y₀` (base map `φ = yonedaEquiv.symm y₀ : Δ[0] ⟶ B_I`), the strict pullback of the actual
rigid quotient is `QF ⊗ Δ[0]` (`isPullback_quotTriv`). Hence:

* `toZero_ext`, `fst_lift_const`, `quotTriv_eq_fst`: `quotTriv = fst ≫ quotIncl` over a vertex;
* `yon_comp`: `yonedaEquiv.symm y ≫ b = yonedaEquiv.symm (b y)`;
* **`weq_fibMap_of_qf`** (generic): if the strict quotient fibre map `q : QF ⟶ QF'` is weak and the trivializations
  intertwine `q` with `v`, the vertex fibre `fibMap v` is weak;
* `weq_qf_of_real`: a strict quotient fibre map whose realization is a cubical weak equivalence is weak;
* `triv_square`: a fibre square `quotIncl ≫ v = q ≫ quotIncl` of a map `v` of rigid quotients gives
  the intertwining `quotTriv ≫ v = (q ▷ Δ[0]) ≫ quotTriv` of the vertex trivializations;
* `pb_target`: for a base map `b` with `b y = y'`, the trivialization `quotTriv` at `y'` is a
  pullback of the quotient projection along `yonedaEquiv.symm y ≫ b`.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory StableAdams.ConnectiveComplexKTheory StableAdams.ArithmeticFractureSquare.Serre

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

theorem toZero_ext {X : SSet.{0}} (f g : X ⟶ Δ[0]) : f = g := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
  induction k using Opposite.rec with | op k =>
  obtain ⟨j⟩ := k
  exact SSet.stdSimplex.objEquiv.injective (Untwist.hom_zero_eq _ _)

theorem fst_lift_const (X : SSet.{0}) :
    CartesianMonoidalCategory.fst X Δ[0] ≫ CartesianMonoidalCategory.lift (𝟙 X) (SSet.const Untwist.v0) = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id, Category.id_comp]
  · exact toZero_ext _ _

theorem quotTriv_eq_fst {n : ℕ} (I : Fin n → ℕ) (A : Finset (Fin n)) (y : BB I _⦋0⦌) :
    quotTriv I A y = CartesianMonoidalCategory.fst _ _ ≫ quotIncl I A y := by
  rw [quotIncl, ← Category.assoc, fst_lift_const, Category.id_comp]

theorem yon_comp {B B' : SSet.{0}} (y : B _⦋0⦌) (b : B ⟶ B') :
    SSet.yonedaEquiv.symm y ≫ b = SSet.yonedaEquiv.symm (b.app _ y) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- **Generic**: a weak strict-fibre map intertwined by vertex trivializations gives a weak vertex fibre. -/
theorem weq_fibMap_of_qf {F F' Q Q' B B' : SSet.{0}} {πQ : Q ⟶ B} {πQ' : Q' ⟶ B'} {tX : F ⊗ Δ[0] ⟶ Q}
    {tY : F' ⊗ Δ[0] ⟶ Q'} {q : F ⟶ F'} {v : Q ⟶ Q'} {b : B ⟶ B'} (hv : v ≫ πQ' = πQ ≫ b) {φ : Δ[0] ⟶ B}
    (hX : IsPullback tX (CartesianMonoidalCategory.snd _ _) πQ φ)
    (hY : IsPullback tY (CartesianMonoidalCategory.snd _ _) πQ' (φ ≫ b))
    (hT : tX ≫ v = (q ▷ Δ[0]) ≫ tY) (wq : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence q) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (fibMap πQ πQ' v b hv φ) := by
  have e : hX.isoPullback.hom ≫ fibMap πQ πQ' v b hv φ = (q ▷ Δ[0]) ≫ hY.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, IsPullback.isoPullback_hom_fst, fibMap, pullback.lift_fst,
        IsPullback.isoPullback_hom_fst_assoc, hT]
    · rw [Category.assoc, Category.assoc, IsPullback.isoPullback_hom_snd, fibMap, pullback.lift_snd,
        IsPullback.isoPullback_hom_snd, CartesianMonoidalCategory.whiskerRight_snd]
  have wqw : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (q ▷ Δ[0]) := by
    have h1 : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((q ▷ Δ[0]) ≫ CartesianMonoidalCategory.fst _ _) := by
      rw [CartesianMonoidalCategory.whiskerRight_fst]
      exact (StableAdams.GammaSpaceHomotopyTheory.ConstantPositiveRunCompletion.isWeakEquivalence_fst_stdSimplex F 0).comp wq
    exact StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left (StableAdams.GammaSpaceHomotopyTheory.ConstantPositiveRunCompletion.isWeakEquivalence_fst_stdSimplex F' 0) h1
  have h2 : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (hX.isoPullback.hom ≫ fibMap πQ πQ' v b hv φ) := by
    rw [e]
    exact wqw.comp (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _)
  exact StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_right (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _) h2

theorem weq_qf_of_real {F F' : SSet.{0}} {q : F ⟶ F'} (h : IsCubicalWeakEquivalence (SSet.toTop.map q).hom) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence q :=
  (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_iff _).1 h

/-- Intertwining of the vertex trivializations from a fibre square. -/
theorem triv_square {n k : ℕ} {I : Fin n → ℕ} {J : Fin k → ℕ} {A : Finset (Fin n)} {A₁ : Finset (Fin k)}
    {y : BB I _⦋0⦌} {y' : BB J _⦋0⦌} {v : rigidQuot I A ⟶ rigidQuot J A₁} {q : quotFibre I A ⟶ quotFibre J A₁}
    (h : quotIncl I A y ≫ v = q ≫ quotIncl J A₁ y') :
    quotTriv I A y ≫ v = (q ▷ Δ[0]) ≫ quotTriv J A₁ y' := by
  rw [quotTriv_eq_fst, quotTriv_eq_fst, Category.assoc, h, ← Category.assoc,
    ← CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]

theorem pb_target {n k : ℕ} {I : Fin n → ℕ} {J : Fin k → ℕ} (A₁ : Finset (Fin k)) {y : BB I _⦋0⦌}
    {y' : BB J _⦋0⦌} {b : BB I ⟶ BB J} (hb : b.app _ y = y') :
    IsPullback (quotTriv J A₁ y') (CartesianMonoidalCategory.snd _ _) (quotProj J A₁)
      (SSet.yonedaEquiv.symm y ≫ b) := by
  rw [yon_comp, hb]
  exact isPullback_quotTriv J A₁ y'

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
