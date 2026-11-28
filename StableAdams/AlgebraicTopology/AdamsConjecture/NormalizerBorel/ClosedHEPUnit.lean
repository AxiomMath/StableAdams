module

public import StableAdams.AlgebraicTopology.AdamsConjecture.NormalizerBorel.Normalizer
public import StableAdams.Topology.Homotopy.Cofibration.NDRPair
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Separation.CompletelyRegular
import StableAdams.AlgebraicTopology.BarConstruction.Proper.UnitNDR
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The groups of the Borel constructions: Hausdorff, locally compact, closed HEP unit

`IsBorelGroup H` collects the properties required of a group `H` of the Borel constructions: `H` is
a Hausdorff locally compact topological group, its unit inclusion `{1} ⊂ H` carries NDR data
(`StableAdams.ArithmeticFractureSquare.NDR.NDRPair`) and is a closed HEP inclusion
(`StableAdams.ArithmeticFractureSquare.NDR.IsClosedHEP`), and the compactly generated (`k`-ified,
`kProd`) product `H ×ₖ H` carries the ordinary product topology. NDR data for the unit of a
Hausdorff locally compact topological group suffice (`isBorelGroup_of_ndr`, with
`kProd_isHomeomorph`); this gives `isBorelGroup_discrete` for discrete groups and
`isBorelGroup_circle` for the analytic circle `T = Circle`.

Models.
* The analytic group `ℂˣ` carries Mathlib's units topology, which is the subspace topology from
  `ℂ` (`units_isEmbedding_val`); `polarHomeomorph` is the polar decomposition `ℂˣ ≃ₜ T × (0, ∞)`.
* `N ⋊ Σ_n`, for `N = G^n = (Fin n → G)`, is
  `Wreath n G := (Fin n → G) ⋊[wreathAction n G] Perm (Fin n)` with `ρ_σ(a)_i = a_{σ⁻¹ i}` and
  `(h, σ)(k, τ) = (h ρ_σ(k), στ)` (`wreath_mul_left`, `wreath_mul_right`). It is the library's
  `StableAdams.ArithmeticFractureSquare.Normalizer` for commutative coefficients
  (`wreathAction_eq_permAction`, definitional), generalized to noncommutative groups. Its topology
  is the one induced by `(left, right)`, i.e. `N × Σ_n` (`wreathHomeomorphProd`); it is a
  topological group when `G` is, and Hausdorff or locally compact when `G` is.
-/

open unitInterval Set Topology StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.PathModels

noncomputable section

universe u w

namespace StableAdams.ArithmeticFractureSquare.BorelGroups

/-! ### The analytic group `ℂˣ`: polar decomposition and the positive-real factor -/

section Units

/-- The open half-line `(0, ∞)`. -/
abbrev Pos : Type := {r : ℝ // 0 < r}

/-- The analytic unit topology of `ℂˣ` is the subspace topology of `ℂ`. -/
theorem units_isEmbedding_val : IsEmbedding (Units.val : ℂˣ → ℂ) := Units.isEmbedding_val₀

/-- `ℂˣ` is homeomorphic to the open subspace `ℂ ∖ {0}`; in particular it is locally compact. -/
theorem units_locallyCompact_of_open : LocallyCompactSpace ℂˣ := by
  have : LocallyCompactSpace {z : ℂ // z ≠ 0} :=
    (isOpen_ne : IsOpen {z : ℂ | z ≠ 0}).isOpenEmbedding_subtypeVal.locallyCompactSpace
  exact (unitsHomeomorphNeZero (G₀ := ℂ)).isOpenEmbedding.locallyCompactSpace

theorem norm_units_pos (z : ℂˣ) : 0 < ‖(z : ℂ)‖ := norm_pos_iff.2 z.ne_zero

/-- The angular part `z / |z|` of a unit. -/
def polarAngle (z : ℂˣ) : Circle :=
  ⟨(z : ℂ) / ‖(z : ℂ)‖, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_units_pos z).ne']) ⟩

theorem continuous_polarAngle : Continuous polarAngle :=
  Continuous.subtype_mk (Units.continuous_val.div (Complex.continuous_ofReal.comp
    (continuous_norm.comp Units.continuous_val)) fun z =>
      Complex.ofReal_ne_zero.2 (norm_units_pos z).ne') _

/-- **The polar homeomorphism** `ℂˣ ≃ₜ T × (0, ∞)`, `z ↦ (z / |z|, |z|)`, carrying `1` to `(1, 1)`.
No homomorphism property is used. -/
def polarHomeomorph : ℂˣ ≃ₜ Circle × Pos where
  toFun z := (polarAngle z, ⟨‖(z : ℂ)‖, norm_units_pos z⟩)
  invFun p := Units.mk0 (((p.2 : ℝ) : ℂ) * (p.1 : ℂ))
    (mul_ne_zero (by exact_mod_cast p.2.2.ne') (Circle.coe_ne_zero _))
  left_inv z := by
    apply Units.ext
    simp only [Units.val_mk0, polarAngle]
    change ((‖(z : ℂ)‖ : ℝ) : ℂ) * ((z : ℂ) / ‖(z : ℂ)‖) = z
    have : ((‖(z : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_units_pos z).ne'
    field_simp
  right_inv p := by
    obtain ⟨w, r, hr⟩ := p
    have hn : ‖((r : ℂ) * (w : ℂ))‖ = r := by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le]
    refine Prod.ext ?_ (Subtype.ext ?_)
    · apply Circle.ext
      change ((r : ℂ) * (w : ℂ)) / ((‖((r : ℂ) * (w : ℂ))‖ : ℝ) : ℂ) = w
      rw [hn]
      have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      field_simp
    · exact hn
  continuous_toFun := continuous_polarAngle.prodMk
    (Continuous.subtype_mk (continuous_norm.comp Units.continuous_val) _)
  continuous_invFun := by
    rw [units_isEmbedding_val.continuous_iff]
    change Continuous fun p : Circle × Pos => ((p.2 : ℝ) : ℂ) * (p.1 : ℂ)
    fun_prop

end Units

/-! ### `N = G^n` and the permutation wreath product `N ⋊ Σ_n` -/

section Wreath

variable (n : ℕ) (G : Type u) [Group G]

/-- `Σ_n` permuting coordinates, `ρ_σ(a)_i = a_{σ⁻¹ i}` (any group of coefficients). -/
def wreathAction : Equiv.Perm (Fin n) →* MulAut (Fin n → G) where
  toFun s :=
    { toFun := fun t => t ∘ s.symm
      invFun := fun t => t ∘ s
      left_inv := fun t => by ext; simp
      right_inv := fun t => by ext; simp
      map_mul' := fun _ _ => rfl }
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

@[simp] theorem wreathAction_apply (s : Equiv.Perm (Fin n)) (t : Fin n → G) (k : Fin n) :
    wreathAction n G s t k = t (s.symm k) := rfl

/-- For commutative coefficients this is (definitionally) the library's `permAction`, so
`Wreath n A` is the library's `Normalizer n A`. -/
theorem wreathAction_eq_permAction (A : Type u) [CommGroup A] :
    wreathAction n A = StableAdams.ArithmeticFractureSquare.permAction n A := rfl

/-- `N ⋊ Σ_n` with `N = G^n`. -/
abbrev Wreath : Type u := (Fin n → G) ⋊[wreathAction n G] Equiv.Perm (Fin n)

variable {n G}

/-- The record's multiplication `(h, σ)(k, τ) = (h ρ_σ(k), στ)`. -/
theorem wreath_mul_left (x y : Wreath n G) (i : Fin n) :
    (x * y).left i = x.left i * y.left (x.right.symm i) := rfl

theorem wreath_mul_right (x y : Wreath n G) : (x * y).right = x.right * y.right := rfl

variable [TopologicalSpace G]

/-- The topology of `N ⋊ Σ_n`: induced by `(left, right)` from `N × Σ_n`. -/
instance : TopologicalSpace (Wreath n G) :=
  TopologicalSpace.induced (fun x : Wreath n G => (x.left, x.right)) inferInstance

/-- The identity `N ⋊ Σ_n ≃ₜ N × Σ_n`. -/
def wreathHomeomorphProd : Wreath n G ≃ₜ (Fin n → G) × Equiv.Perm (Fin n) where
  toFun x := (x.left, x.right)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

theorem continuous_wreathAction_uncurry :
    Continuous fun p : Equiv.Perm (Fin n) × (Fin n → G) => wreathAction n G p.1 p.2 := by
  refine continuous_prod_of_discrete_left.mpr fun s => ?_
  exact continuous_pi fun k => continuous_apply ( s.symm k)

instance [IsTopologicalGroup G] : IsTopologicalGroup (Wreath n G) := by
  have h0 : Continuous fun x : Wreath n G => (x.left, x.right) := continuous_induced_dom
  have hl : Continuous fun x : Wreath n G => x.left := continuous_fst.comp h0
  have hr : Continuous fun x : Wreath n G => x.right := continuous_snd.comp h0
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · refine continuous_induced_rng.mpr (Continuous.prodMk ?_ ?_)
    · change Continuous fun p : Wreath n G × Wreath n G =>
        p.1.left * wreathAction n G p.1.right p.2.left
      exact (hl.comp continuous_fst).mul (continuous_wreathAction_uncurry.comp
        ((hr.comp continuous_fst).prodMk (hl.comp continuous_snd)))
    · change Continuous fun p : Wreath n G × Wreath n G => p.1.right * p.2.right
      exact (continuous_of_discreteTopology (f := fun p : Equiv.Perm (Fin n) ×
        Equiv.Perm (Fin n) => p.1 * p.2)).comp ((hr.comp continuous_fst).prodMk
          (hr.comp continuous_snd))
  · refine continuous_induced_rng.mpr (Continuous.prodMk ?_ ?_)
    · change Continuous fun x : Wreath n G => wreathAction n G x.right⁻¹ x.left⁻¹
      exact continuous_wreathAction_uncurry.comp
        (((continuous_of_discreteTopology (f := fun s : Equiv.Perm (Fin n) => s⁻¹)).comp
          hr).prodMk hl.inv)
    · change Continuous fun x : Wreath n G => x.right⁻¹
      exact (continuous_of_discreteTopology (f := fun s : Equiv.Perm (Fin n) => s⁻¹)).comp hr

instance [T2Space G] : T2Space (Wreath n G) := wreathHomeomorphProd.isEmbedding.t2Space

instance [LocallyCompactSpace G] : LocallyCompactSpace (Wreath n G) :=
  wreathHomeomorphProd.isOpenEmbedding.locallyCompactSpace

end Wreath

/-! ### The package -/

/-- The properties required of the groups of the Borel constructions: Hausdorff, locally compact,
topological group, regular NDR data and closed HEP (for targets in universe `w`) for the unit
inclusion, and the `k`-ified (CGWH) product `H ×ₖ H` has the ordinary product topology (the
identity `kProd H H → H × H` is a homeomorphism). -/
structure IsBorelGroup.{w', v} (H : Type v) [TopologicalSpace H] [Group H] : Prop where
  t2 : T2Space H
  locallyCompact : LocallyCompactSpace H
  topologicalGroup : IsTopologicalGroup H
  ndr_one : Nonempty (NDRPair ({1} : Set H))
  closedHEP_one : IsClosedHEP.{w'} ({1} : Set H)
  kProd_eq_prod : IsHomeomorph (WithGeneratedByTopology.equiv : kProd.{v} H H → H × H)

/-- The ordinary product topology agrees with the `k`-ified product topology for locally compact
Hausdorff factors (the library's `k`-product criterion, `kProdHomeomorphProd`). -/
theorem kProd_isHomeomorph {H₁ H₂ : Type u} [TopologicalSpace H₁] [TopologicalSpace H₂]
    [LocallyCompactSpace H₁] [T2Space H₁] [LocallyCompactSpace H₂] [T2Space H₂] :
    IsHomeomorph (WithGeneratedByTopology.equiv : kProd.{u} H₁ H₂ → H₁ × H₂) := by
  have := isGeneratedBy_of_locallyCompact H₁
  exact (kProdHomeomorphProd (X := H₁) H₂).isHomeomorph

theorem isBorelGroup_of_ndr {H : Type u} [TopologicalSpace H] [Group H] [T2Space H]
    [LocallyCompactSpace H] [IsTopologicalGroup H] (D : NDRPair ({1} : Set H)) :
    IsBorelGroup.{w} H :=
  ⟨inferInstance, inferInstance, inferInstance, ⟨D⟩, D.isClosedHEP, kProd_isHomeomorph⟩

theorem isBorelGroup_discrete (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G] :
    IsBorelGroup.{w} G :=
  isBorelGroup_of_ndr (StableAdams.ArithmeticFractureSquare.Bar.ndrUnitDiscrete G)

theorem isBorelGroup_circle : IsBorelGroup.{w} Circle :=
  isBorelGroup_of_ndr StableAdams.ArithmeticFractureSquare.Bar.ndrUnitCircle

end StableAdams.ArithmeticFractureSquare.BorelGroups
