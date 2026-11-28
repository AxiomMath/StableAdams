module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

@[expose] public section



namespace StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi

noncomputable section

theorem pin_sphere_zero_mulEquiv_int
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Nonempty
      (HomotopyGroup.Pi 1
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) x ≃*
        Multiplicative ℤ) := by
  let period : ℝ := 2 * Real.pi
  let deckGroup := AddSubgroup.zmultiples period
  let generator : deckGroup :=
    ⟨period, AddSubgroup.mem_zmultiples period⟩
  have hperiod : period ≠ 0 := by
    dsimp [period]
    positivity
  have hgenerator : Function.Bijective
      (zmultiplesHom deckGroup generator) := by
    constructor
    · intro m n hmn
      have h := congrArg Subtype.val hmn
      have hcast : (m : ℝ) = (n : ℝ) :=
        mul_right_cancel₀ hperiod <| by
          simpa [generator, period, zsmul_eq_mul] using h
      exact Int.cast_injective hcast
    · intro y
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp y.property
      refine ⟨n, Subtype.ext ?_⟩
      simpa [generator, period] using hn
  let deckEquiv : ℤ ≃+ deckGroup :=
    AddEquiv.ofBijective (zmultiplesHom deckGroup generator) hgenerator
  let ambientEquiv : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.isometryOfOrthonormal (EuclideanSpace.basisFun (Fin 2) ℝ)
  let circleEquiv : Circle ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ambientEquiv.toHomeomorph.subtype fun z => by
      constructor
      · intro hz
        change z ∈ Metric.sphere (0 : ℂ) 1 at hz
        rw [mem_sphere_zero_iff_norm]
        change ‖ambientEquiv z‖ = 1
        rw [ambientEquiv.norm_map]
        exact mem_sphere_zero_iff_norm.mp hz
      · intro hz
        change z ∈ Metric.sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm]
        rw [mem_sphere_zero_iff_norm] at hz
        change ‖ambientEquiv z‖ = 1 at hz
        simpa only [ambientEquiv.norm_map] using hz
  let cover : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    circleEquiv ∘ Circle.exp
  have hcover : IsAddQuotientCoveringMap cover deckGroup := by
    exact Circle.isAddQuotientCoveringMap_exp.homeomorph_comp circleEquiv
  obtain ⟨z, hz⟩ := circleEquiv.surjective x
  obtain ⟨t, ht⟩ := Circle.exp_surjective z
  let basepoint : cover ⁻¹' ({x} : Set
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
    ⟨t, by simp [cover, ht, hz]⟩
  exact ⟨
    HomotopyGroup.pi1MulEquivFundamentalGroup.trans <|
      (hcover.fundamentalGroupEquiv basepoint).trans <|
        (MulOpposite.opMulEquiv.symm.trans
          deckEquiv.toMultiplicative.symm)⟩

end

end StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi
