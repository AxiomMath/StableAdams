module

public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.WeakEquivalence
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realization–singular unit induces a quasi-isomorphism on chains

For every simplicial set `K` and
every commutative ring `R` (in particular every field `k`), the chain map
`C_*(K; R) ⟶ C_*(R_b L_b K; R)` induced by the unit `η_K : K ⟶ TopCat.toSSet.obj |K|` of Mathlib's
adjunction `sSetTopAdj : SSet.toTop ⊣ TopCat.toSSet` is a quasi-isomorphism, naturally in `K`.
On a generator `x ∈ K_n` it sends `x` to the singular simplex given by the characteristic map
`Δ^n_top ≅ |Δ[n]| ⟶ |K|` of `x`. No Kan or finiteness hypothesis on `K` is used.

`C_*(-; R)` is Mathlib's unnormalized `SSet.chainComplex _ (ModuleCat.of R R)`; the target is the
singular chain complex of `|K|` in the baseline simplex model `TopCat.toSSet`.

Proof: the unit is a weak equivalence of the selected Kan–Quillen model
(`StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakEquivalence_unit`, stated for exactly `sSetTopAdj.unit.app K`), and
weak equivalences induce quasi-isomorphisms
(`simplicial_weak_equivalences_induce_homology_isomorphisms`).
-/

open CategoryTheory Simplicial Opposite

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace SimplicialModel

open SSet

/-- The characteristic map of a simplex `x ∈ K_n`, as a continuous map out of the standard
topological simplex `Δ^n_top = stdSimplex ℝ (Fin (n + 1))`: the composite
`Δ^n_top ≅ |Δ[n]| ⟶ |K|` of the inverse of Mathlib's identification `toTopHomeo` with the
realization of the representing map `yonedaEquiv.symm x : Δ[n] ⟶ K`. -/
noncomputable def characteristicMap (K : SSet.{u}) {n : ℕ} (x : K _⦋n⦌) :
    C(Convexity.StdSimplex ℝ (Fin (n + 1)), |K|) :=
  (SSet.toTop.map (SSet.yonedaEquiv.symm x)).hom.comp
    ⟨(SimplexCategory.toTopHomeo ⦋n⦌).symm, (SimplexCategory.toTopHomeo ⦋n⦌).symm.continuous⟩

/-- The characteristic singular simplex of `x ∈ K_n`, an `n`-simplex of `TopCat.toSSet.obj |K|`. -/
noncomputable def characteristicSimplex (K : SSet.{u}) {n : ℕ} (x : K _⦋n⦌) :
    (TopCat.toSSet.obj |K|) _⦋n⦌ :=
  (TopCat.toSSetObjEquiv |K| (op ⦋n⦌)).symm (characteristicMap K x)

/-- **The unit formula**: the unit of `sSetTopAdj` sends `x ∈ K_n` to its characteristic
singular simplex. -/
theorem sSetTopAdj_unit_app_app_eq_characteristicSimplex (K : SSet.{u}) {n : ℕ} (x : K _⦋n⦌) :
    (sSetTopAdj.unit.app K).app (op ⦋n⦌) x = characteristicSimplex K x := by
  apply ((TopCat.toSSetObjEquiv _ (op ⦋n⦌))).injective
  rw [characteristicSimplex, Equiv.apply_symm_apply]
  ext t
  have h := sSetTopAdj_unit_app_app_down K (op ⦋n⦌) x
  change ConcreteCategory.hom ((sSetTopAdj.unit.app K).app (op ⦋n⦌) x).down (ULift.up t) = _
  rw [h]
  rfl

/-- The unit formula, in terms of the underlying continuous maps. -/
theorem toSSetObjEquiv_sSetTopAdj_unit_app_app (K : SSet.{u}) {n : ℕ} (x : K _⦋n⦌) :
    TopCat.toSSetObjEquiv _ (op ⦋n⦌) ((sSetTopAdj.unit.app K).app (op ⦋n⦌) x) =
      characteristicMap K x := by
  rw [sSetTopAdj_unit_app_app_eq_characteristicSimplex, characteristicSimplex,
    Equiv.apply_symm_apply]

variable (R : Type u) [CommRing R]

/-- **The generator formula**: on the generator of `C_n(K; R)` indexed by `x ∈ K_n`, the chain map
induced by the unit is the generator indexed by the characteristic singular simplex of `x`. -/
theorem ι_chainComplexMap_unit_f (K : SSet.{u}) {n : ℕ} (x : K _⦋n⦌) :
    K.ιChainComplex (R := ModuleCat.of R R) x ≫
        (chainComplexMap (sSetTopAdj.unit.app K) (ModuleCat.of R R)).f n =
      (TopCat.toSSet.obj |K|).ιChainComplex (characteristicSimplex K x) := by
  rw [ι_chainComplexMap_f, sSetTopAdj_unit_app_app_eq_characteristicSimplex]
  rfl

/-- **The unit induces a quasi-isomorphism** `C_*(K; R) ⟶ C_*(Sing |K|; R)` for every simplicial
set `K` and commutative ring `R`. -/
theorem quasiIso_chainComplexMap_unit (K : SSet.{u}) :
    QuasiIso (chainComplexMap (sSetTopAdj.unit.app K) (ModuleCat.of R R)) :=
  simplicial_weak_equivalences_induce_homology_isomorphisms R (sSetTopAdj.unit.app K)
    (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakEquivalence_unit K)

/-- The induced maps on homology are isomorphisms in every degree. -/
theorem isIso_homologyMap_unit (K : SSet.{u}) (i : ℕ) :
    IsIso (SSet.homologyMap (sSetTopAdj.unit.app K) (ModuleCat.of R R) i) := by
  have := quasiIso_chainComplexMap_unit R K
  exact (quasiIsoAt_iff_isIso_homologyMap _ i).1 inferInstance

/-- **Naturality in `K`**: for `f : K ⟶ L` the square of chain maps
`C(K) ⟶ C(Sing |K|)`, `C(L) ⟶ C(Sing |L|)` with vertical maps `C(f)`, `C(Sing |f|)` commutes. -/
theorem chainComplexMap_unit_naturality {K L : SSet.{u}} (f : K ⟶ L) :
    chainComplexMap f (ModuleCat.of R R) ≫
        chainComplexMap (sSetTopAdj.unit.app L) (ModuleCat.of R R) =
      chainComplexMap (sSetTopAdj.unit.app K) (ModuleCat.of R R) ≫
        chainComplexMap (TopCat.toSSet.map (SSet.toTop.map f)) (ModuleCat.of R R) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  exact sSetTopAdj.unit.naturality f

end SimplicialModel

end StableAdams.ArithmeticFractureSquare
