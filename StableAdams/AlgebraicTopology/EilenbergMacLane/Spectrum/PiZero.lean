module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.LevelZeroStableClass
public import StableAdams.AlgebraicTopology.KTheory.Connective.Rank
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.LevelHomology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The zeroth-space identification `M ≃+ π₀^{seq}(HM)`

* `vertexClass_natural`: vertex classes are natural in additive maps of coefficients;
* `vertexClass_zero`: the base vertex has class `0`;
* **`vertexClass_add`**: vertex classes are additive. The proof uses only naturality in the coefficients: the projections
  `M × M → M` detect classes of `H(M × M)`, and addition `M × M → M` induces a homomorphism;
* **`vertexAddEquiv M : M ≃+ π₀^{seq}(HM)`**, the conventional identification `m ↦ [m]`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial

namespace StableAdams.ConnectiveComplexKTheory.HZ

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum PtSSet

/-- **Naturality of vertex classes in the coefficients.** -/
theorem vertexClass_natural {M M' : Type} [AddCommGroup M] [AddCommGroup M'] (φ : M →+ M') (m : M) :
    (stableHomotopyGroupMap (GammaSpace.nablaMap (KGeom.gammaMonoidMap φ)) 0).hom (vertexClass M m) = vertexClass M' (φ m) := by
  unfold vertexClass
  refine (stableHomotopyGroupMap_nablaMap_vertex _ _).trans ?_
  congr 3
  exact vecOneExtM (X := (sphere 0).obj (op ⦋0⦌)) rfl rfl

/-- **The base vertex has class zero.** -/
theorem vertexClass_zero (M : Type) [AddCommGroup M] : vertexClass M 0 = 0 := by
  let E := (MonoidGamma.gammaSpace M).nabla
  have hv : RealizationPiZero.vertex (K := toSSet.obj (E.E 0)) (vtxM (0 : M)) = E.rb 0 := by
    rw [show E.rb 0 = realBase (E.E 0) from rfl, realBase_eq_vertex]
    congr 1
    exact vecOneExtM (X := (sphere 0).obj (op ⦋0⦌)) rfl rfl
  have h0 : E.suspMap 0 0 (pt0 (E.rb 0)) = Quotient.mk _ GenLoop.const :=
    congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun y => E.realStruct_base 0 _))
  have h1 : E.suspMap 1 1 (Quotient.mk _ GenLoop.const) = Quotient.mk _ GenLoop.const :=
    congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun y => E.realStruct_base 1 _))
  unfold vertexClass zeroClass
  rw [hv, h0, h1, ← HomotopyGroup.one_def]
  exact map_zero (colimit.ι ((MonoidGamma.gammaSpace M).nabla.stableDiagram 0) 0).hom

/-- **Vertex classes are additive.** -/
theorem vertexClass_add (M : Type) [AddCommGroup M] (a b : M) :
    vertexClass M (a + b) = vertexClass M a + vertexClass M b := by
  let p₁ := AddMonoidHom.fst M M
  let p₂ := AddMonoidHom.snd M M
  have hJ : ∀ x y : (MonoidGamma.gammaSpace (M × M)).nabla.stableHomotopyGroup 0,
      (stableHomotopyGroupMap (GammaSpace.nablaMap (KGeom.gammaMonoidMap p₁)) 0).hom x =
        (stableHomotopyGroupMap (GammaSpace.nablaMap (KGeom.gammaMonoidMap p₁)) 0).hom y →
      (stableHomotopyGroupMap (GammaSpace.nablaMap (KGeom.gammaMonoidMap p₂)) 0).hom x =
        (stableHomotopyGroupMap (GammaSpace.nablaMap (KGeom.gammaMonoidMap p₂)) 0).hom y → x = y := by
    intro x y h1 h2
    obtain ⟨u, rfl⟩ := (bijective_vertexClass (M × M)).2 x
    obtain ⟨w, rfl⟩ := (bijective_vertexClass (M × M)).2 y
    rw [vertexClass_natural, vertexClass_natural] at h1 h2
    exact congrArg _ (Prod.ext ((bijective_vertexClass M).1 h1) ((bijective_vertexClass M).1 h2))
  have key : vertexClass (M × M) (a, b) = vertexClass (M × M) (a, 0) + vertexClass (M × M) (0, b) := by
    apply hJ
    · rw [map_add, vertexClass_natural, vertexClass_natural, vertexClass_natural]
      change vertexClass M a = vertexClass M a + vertexClass M 0
      rw [vertexClass_zero, add_zero]
    · rw [map_add, vertexClass_natural, vertexClass_natural, vertexClass_natural]
      change vertexClass M b = vertexClass M 0 + vertexClass M b
      rw [vertexClass_zero, zero_add]
  have h := congrArg (stableHomotopyGroupMap (GammaSpace.nablaMap (KGeom.gammaMonoidMap (p₁ + p₂))) 0).hom key
  rw [map_add, vertexClass_natural, vertexClass_natural, vertexClass_natural] at h
  simpa [p₁, p₂] using h

/-- **The conventional identification `M ≃+ π₀^{seq}(HM)`, `m ↦ [m]`.** -/
def vertexAddEquiv (M : Type) [AddCommGroup M] : M ≃+ (MonoidGamma.gammaSpace M).nabla.stableHomotopyGroup 0 :=
  AddEquiv.ofBijective (AddMonoidHom.mk' (vertexClass M) (vertexClass_add M)) (bijective_vertexClass M)

theorem vertexAddEquiv_apply (M : Type) [AddCommGroup M] (m : M) : vertexAddEquiv M m = vertexClass M m := rfl

end StableAdams.ConnectiveComplexKTheory.HZ
