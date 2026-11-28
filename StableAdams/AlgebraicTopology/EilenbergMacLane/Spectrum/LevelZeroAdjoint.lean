module

public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.NormalizedMooreComplex
public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.RealizedStructureMap
public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.Suspension.PrismMap
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.IsOmegaSpectrum
import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.SuspensionMapBijective
import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.LevelZeroAdjointInt
import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.LoopModuleHomology
import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.Suspension.ShufflePrism
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The level-zero adjoint of `HM`

For an arbitrary abelian group `M`: the component invariant `clsM` of vertices of `Ωₛ HM₁` is
constant along edges (`clsM_edge`), the curried structure map is bijective on `π₀`
(**`bijective_mapπ₀_curry_zero_M`**), and the realized adjoint `|HM₀| → Ω|HM₁|` is a weak homotopy
equivalence (**`isWeakHomotopyEquivalence_realAdjoint_HM_zero`**).
-/

noncomputable section

open CategoryTheory Opposite Simplicial

namespace StableAdams.ConnectiveComplexKTheory.HZ

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ArithmeticFractureSquare.SimplicialModel PtSSet

variable {M : Type} [AddCommGroup M]

/-- The coordinate of a `1`-simplex of `HZ₁`. -/
def coord1M : Vec M ((sphere 1).obj (op ⦋1⦌)) →+ M where
  toFun v := v.1 1
  map_zero' := rfl
  map_add' _ _ := rfl

/-- **The component invariant of a vertex of `Ωₛ HZ₁`.** -/
def clsM (φ : MapFam ptCircle (LK M 1) ⦋0⦌) : M := coord1M (pVal (M := M) (N := 1) φ 0)

theorem faceSumM (y : Vec M ((sphere 1).obj (op ⦋2⦌))) :
    coord1M (push ((sphere 1).map (SimplexCategory.δ (0 : Fin 3)).op) y) -
      coord1M (push ((sphere 1).map (SimplexCategory.δ (1 : Fin 3)).op) y) +
      coord1M (push ((sphere 1).map (SimplexCategory.δ (2 : Fin 3)).op) y) = 0 := by
  have h0 := push_two_one_of (M := M)
    (d := ((sphere 1).map (SimplexCategory.δ (0 : Fin 3)).op : FinPt.of 2 ⟶ FinPt.of 1)) y 0 1 (by decide) (by decide)
  have h1 := push_two_one_of (M := M)
    (d := ((sphere 1).map (SimplexCategory.δ (1 : Fin 3)).op : FinPt.of 2 ⟶ FinPt.of 1)) y 1 1 (by decide) (by decide)
  have h2 := push_two_one_of (M := M)
    (d := ((sphere 1).map (SimplexCategory.δ (2 : Fin 3)).op : FinPt.of 2 ⟶ FinPt.of 1)) y 1 0 (by decide) (by decide)
  rw [show coord1M (push ((sphere 1).map (SimplexCategory.δ (0 : Fin 3)).op) y) = _ from h0,
    show coord1M (push ((sphere 1).map (SimplexCategory.δ (1 : Fin 3)).op) y) = _ from h1,
    show coord1M (push ((sphere 1).map (SimplexCategory.δ (2 : Fin 3)).op) y) = _ from h2]
  simp

theorem faceSumM' (y : Vec M ((sphere 1).obj (op ⦋2⦌))) :
    ∑ l : Fin (0 + 3), ((-1 : ℤ) ^ (l : ℕ)) • coord1M (push ((sphere 1).map (SimplexCategory.δ l).op) y) = 0 := by
  have h := faceSumM y
  change ∑ l : Fin 3, ((-1 : ℤ) ^ (l : ℕ)) • coord1M (push ((sphere 1).map (SimplexCategory.δ l).op) y) = 0
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_smul]
  rw [← h]
  abel

/-- **`clsM` is constant along edges.** -/
theorem clsM_edge (e : MapFam ptCircle (LK M 1) ⦋0 + 1⦌) :
    clsM (MapFam.restrict (SimplexCategory.δ 1) e) = clsM (MapFam.restrict (SimplexCategory.δ 0) e) := by
  have h := psi_comm (M := M) (N := 1) 0 e
  simp only [psiFun_sum, psiFun_zsmul] at h
  simp only [psiFun_zero_eq] at h
  have hl := congrArg coord1M h
  simp only [map_sum, map_zsmul] at hl
  rw [faceSumM'] at hl
  change (0 : M) = ((-1 : ℤ) ^ 0) • ∑ x : Fin 2, ((-1 : ℤ) ^ (x : ℕ)) •
    coord1M (pVal (MapFam.restrict (SimplexCategory.δ x) e) 0) at hl
  rw [Fin.sum_univ_two] at hl
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul] at hl
  change coord1M _ = coord1M _
  exact (add_neg_eq_zero.1 hl.symm).symm

/-- The vertex of `HZ₀` with value `m`. -/
def vtxM (m : M) : Vec M ((sphere 0).obj (op ⦋0⦌)) := ⟨![0, m], rfl⟩

theorem vecOneExtM {X : FinPt} (hX : X = FinPt.of 1) {v w : Vec M X} (h : v.1 (hX ▸ (1 : Fin 2)) = w.1 (hX ▸ 1)) :
    v = w := by
  subst hX
  refine Subtype.ext (funext fun s => ?_)
  fin_cases s
  · exact v.2.trans w.2.symm
  · exact h

/-- **The value of `curry σ₀` on a vertex.** -/
theorem clsM_curry (a : Vec M ((sphere 0).obj (op ⦋0⦌))) : clsM (curryHom M 0 (op ⦋0⦌) a) = a.1 1 := by
  have e1 : pVal (M := M) (N := 1) (curryHom M 0 (op ⦋0⦌) a) 0 = incl1 (M := M) (FinPt.of 1) a :=
    congrArg (push (FinPt.smashLeft cOne one1 (FinPt.of 1))) (push_id a)
  have h := congrArg (fun v : Vec M (FinPt.of 1) => v.1 1) (unitFun_incl1 (M := M) (FinPt.of 1) a)
  exact (congrArg coord1M e1).trans h

/-- **A vertex of `Ωₛ HZ₁` is determined by its value on the generator.** -/
theorem vertexM_ext {φ ψ : MapFam ptCircle (LK M 1) ⦋0⦌} (h : pVal φ 0 = pVal ψ 0) : φ = ψ := by
  apply famFun_injective
  funext k α c
  obtain ⟨⟨n⟩⟩ := k
  obtain ⟨j⟩ := c
  by_cases hj : j = 0
  · subst hj
    change asVec ((φ.app _ α).toFun (ptCircle.obj _).point) = asVec ((ψ.app _ α).toFun (ptCircle.obj _).point)
    rw [(φ.app _ α).map_point, (ψ.app _ α).map_point]
  · have key : ∀ χ : MapFam ptCircle (LK M 1) ⦋0⦌, famFun χ (op ⦋n⦌) α ⟨j⟩ =
        push ((sphere 1).map (genHom n j).op) (pVal χ 0) := by
      intro χ
      have hn := χ.nat (genHom n j).op (SimplexCategory.σ 0) (cpt 0 0)
      have hα : α = (genHom n j).op.unop ≫ SimplexCategory.σ 0 :=
        (SimplexCategory.eq_const_to_zero _).trans (SimplexCategory.eq_const_to_zero _).symm
      have hc : (ptCircle.map (genHom n j).op).toFun (cpt 0 0) = ⟨j⟩ := by
        change ULift.up ((circle.map (genHom n j).op).toFun (cpt 0 0).down) = _
        rw [circle_genHom]
      exact (app_congr χ hα hc.symm).trans hn
    rw [key φ, key ψ, h]

/-- **Every vertex of `Ωₛ HZ₁` is `curry σ₀` of a vertex.** -/
theorem curry_clsM (φ : MapFam ptCircle (LK M 1) ⦋0⦌) : curryHom M 0 (op ⦋0⦌) (vtxM (clsM φ)) = φ := by
  apply vertexM_ext
  apply vecOneExtM (X := (sphere 1).obj (op ⦋1⦌)) rfl
  have h := clsM_curry (vtxM (clsM φ))
  exact h

theorem clsM_eqvGen {x y : (U (loopModule M 1)) _⦋0⦌} (h : Relation.EqvGen SSet.π₀Rel x y) : clsM x = clsM y := by
  induction h with
  | rel x y hr =>
    obtain ⟨e⟩ := hr
    have h := clsM_edge e.edge
    rw [show MapFam.restrict (SimplexCategory.δ 1) e.edge = x from e.src_eq,
      show MapFam.restrict (SimplexCategory.δ 0) e.edge = y from e.tgt_eq] at h
    exact h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **`curry σ₀` is bijective on `π₀`.** -/
theorem bijective_mapπ₀_curry_zero_M : Function.Bijective (SSet.mapπ₀ (Umap (curryMod M 0))) := by
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · induction x with | mk a => ?_
    induction y with | mk b => ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hxy
    have hc := clsM_eqvGen ((SSet.π₀.mk_eq_mk_iff _ _).1 hxy)
    have h1 : clsM (curryHom M 0 (op ⦋0⦌) a) = clsM (curryHom M 0 (op ⦋0⦌) b) := hc
    have h2 := (clsM_curry (a : Vec M ((sphere 0).obj (op ⦋0⦌)))).symm.trans (h1.trans (clsM_curry b))
    exact congrArg SSet.π₀.mk (vecOneExtM (X := (sphere 0).obj (op ⦋0⦌)) rfl h2)
  · induction y with | mk φ => ?_
    let φ' : MapFam ptCircle (LK M 1) ⦋0⦌ := φ
    exact ⟨SSet.π₀.mk (vtxM (clsM φ')), (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk (curry_clsM φ'))⟩

theorem subsingleton_moore_level_zero_M (k : ℕ) : Subsingleton ((moore (levelModule M 0)).homology (k + 1)) :=
  ModuleCat.subsingleton_of_isZero (isZero_moore_homology_level M 0 (k + 1) (by omega))

theorem subsingleton_moore_loop_one_M (k : ℕ) : Subsingleton ((moore (loopModule M 1)).homology (k + 1)) := by
  have hB : Subsingleton (HomotopyGroup (Fin (k + 2)) (SSet.toTop.obj (PtSSet.toSSet.obj (LK M 1)))
      (PtSSet.realBase (LK M 1))) := subsingleton_pi_level_of_ne M 1 (k + 2) (by omega) (by omega)
  have h1 : Subsingleton (HomotopyGroup (Fin (k + 1)) (SSet.toTop.obj (PtSSet.toSSet.obj (PtSSet.loop (LK M 1))))
      (PtSSet.realBase (PtSSet.loop (LK M 1)))) := (loopEvalMulEquiv (LK M 1) k).injective.subsingleton
  rw [realBase_eq_vertex] at h1
  have h1' : Subsingleton (HomotopyGroup (Fin (k + 1)) (SSet.toTop.obj (U (loopModule M 1)))
      (RealizationPiZero.vertex (zeroV (loopModule M 1)))) := h1
  have h2 : Subsingleton (KanCx.π (U (loopModule M 1)) (k + 1) (zeroV (loopModule M 1))) :=
    (vertexPiEquiv (U (loopModule M 1)) (zeroV (loopModule M 1)) (k + 1)).injective.subsingleton
  exact (homotopyEquiv (loopModule M 1) k).symm.injective.subsingleton

/-- **The actual level-zero realized adjoint `|HZ₀| → Ω|HZ₁|` is a weak homotopy equivalence.** -/
theorem isWeakHomotopyEquivalence_realAdjoint_HM_zero :
    IsWeakHomotopyEquivalence ((gammaSpace M).nabla.realAdjoint 0) := by
  rw [OmegaSpectrumReplacement.realAdjoint_eq_kanLoopEval_comp]
  have : SSet.KanComplex (PtSSet.toSSet.obj ((gammaSpace M).nabla.E (0 + 1))) := kanComplex_level M 1
  refine IsWeakHomotopyEquivalence.comp (TwoSidedNerveBarComparison.isWeakHomotopyEquivalence_kanLoopEval _) ?_
  refine ⟨?_, fun k x => ?_⟩
  · have hb : Function.Bijective (SSet.mapπ₀ (PtSSet.toSSet.map (PtSSet.curryEquiv ((gammaSpace M).nabla.σ 0)))) :=
      bijective_mapπ₀_curry_zero_M
    rw [StableAdams.GammaSpaceHomotopyTheory.mapπ₀_eq_comp] at hb
    exact (Function.Bijective.of_comp_iff _ (StableAdams.GammaSpaceHomotopyTheory.piZeroRealizationEquiv _).symm.bijective).1
      ((Function.Bijective.of_comp_iff' (StableAdams.GammaSpaceHomotopyTheory.piZeroRealizationEquiv _).bijective _).1 hb)
  · have hA := subsingleton_hg_module (levelModule M 0) k (subsingleton_moore_level_zero_M k) x
    have hB := subsingleton_hg_module (loopModule M 1) k (subsingleton_moore_loop_one_M k)
      ((SSet.toTop.map (PtSSet.toSSet.map (PtSSet.curryEquiv ((gammaSpace M).nabla.σ 0)))).hom x)
    exact @bijective_of_subsingleton _ _ ⟨Quotient.mk _ GenLoop.const⟩ hA hB _

end StableAdams.ConnectiveComplexKTheory.HZ
