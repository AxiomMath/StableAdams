module

public import StableAdams.AlgebraicTopology.BarConstruction.Principal.SerreFibration
public import StableAdams.AlgebraicTopology.BarConstruction.Principal.Naturality
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap

@[expose] public section

/-!
# Principal-bar augmentation

Let `H` be a CGWH group (in particular `T` or a discrete group, `cgwhGroup_of_locallyCompact`)
and `P : E → B` a locally trivial principal right `H`-bundle in the CGWH model
(`PrincipalBundle`). The augmentation `a : |B(E, H, *)| → B` has, over every principal chart
`U`, a homeomorphism `a⁻¹(U) ≃ₜ U ×ₖ V_H` over `U` with fiber `V_H = |B(H, H, *)|`; `V_H` is nonempty
and contractible; `a` is an ordinary Serre fibration and a cubical weak homotopy equivalence; and
`a` is natural in equivariant maps of principal bundles, including a change of group. No
numerability is assumed.

Here `|X|` is the quotient of `Σ n, X_n × Δ^n` by the simplicial identifications (`Real`), which,
the levels being `k`-spaces, is a `k`-space. Weak Hausdorffness of `|X|` is not asserted.
-/

open Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.Bar

/-- Locally compact Hausdorff topological monoids (the circle `T`, discrete groups) satisfy the
CGWH hypotheses of `ContRightAction`: compactly generated, weak Hausdorff, multiplication
continuous out of the `k`-product. -/
theorem cgwhGroup_of_locallyCompact (H : Type u) [TopologicalSpace H] [Monoid H] [ContinuousMul H]
    [LocallyCompactSpace H] [T2Space H] :
    UCompactlyGeneratedSpace.{u} H ∧ IsWeakHausdorff H ∧ KContinuous₂ fun g h : H => g * h :=
  ⟨(isGeneratedBy_iff_uCompactlyGeneratedSpace H).1 (isGeneratedBy_of_locallyCompact H),
    fun _ f => (isCompact_range f.continuous).isClosed,
    continuous_mul.comp continuous_kspace_val⟩

namespace PrincipalBundle

variable {E B H : Type u} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace H] [Group H]

theorem barChart_symm_ι (P : PrincipalBundle E B H) (c : PrincipalChart P.π P.α) (b : c.U) {n : ℕ}
    (F : BarLev P.Hmul n) (t : Simp.{u} n) :
    ((P.barChart c).symm (WithGeneratedByTopology.equiv.symm (b, Real.ι n F t)) : P.Tot) =
      Real.ι n (mkLev P.α (P.α.act (c.sec b) (vx F 0)) (barLabels F)) t := rfl

end PrincipalBundle

end StableAdams.ArithmeticFractureSquare.Bar
