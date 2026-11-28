module

public import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.CircleQuotient
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import StableAdams.AlgebraicTopology.GammaSpace.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.Homeomorph
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.UniformSpace.Uniformizable
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.Basic
import StableAdams.AlgebraicTopology.GammaSpace.Special.Realization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realized structure maps and the Ω-spectrum condition

* A product of a compactly generated space with a compact Hausdorff space is compactly generated;
  hence for `M` with compact Hausdorff realization (e.g. `Δ[1]`) the coordinate map
  `|K × M| → |K| × |M|` is an honest homeomorphism into the ordinary product.
* For a simplicial spectrum `E`, the realized structure map `|Eₙ| × |Δ¹| → |Eₙ₊₁|` (through the
  quotient `Δ[1] → Δ[1]/∂Δ[1] = Σ`) is continuous and sends both ends of the interval to the
  basepoint; its adjoint is the realized structure map `αₙ : |Eₙ| → Ω|Eₙ₊₁|` into the based loop
  space (Mathlib's `Path b b`, the model of `Map_*(I/∂I, -)`).
* `E` is an `Ω`-spectrum when every `αₙ` is a weak homotopy equivalence.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Topology

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

/-- The product of a compactly generated space and a compact Hausdorff space is compactly
generated. -/
theorem uCompactlyGeneratedSpace_prod_of_compact {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [UCompactlyGeneratedSpace.{u} X] [CompactSpace Y] [T2Space Y] :
    UCompactlyGeneratedSpace.{u} (X × Y) := by
  refine uCompactlyGeneratedSpace_of_continuous_maps fun {Z} _ g hg => ?_
  let π : (Σ (i : (S : CompHaus.{u}) × C(S, X)), i.fst) → X := fun ⟨⟨_, i⟩, s⟩ ↦ i s
  have hπ : IsQuotientMap π := by
    refine (isQuotientMap_iff _).2 ⟨⟨?_⟩, fun x => ?_⟩
    · exact eq_compactlyGenerated
    · exact ⟨⟨⟨CompHaus.of (ULift.{u} PUnit), ContinuousMap.const _ x⟩, ⟨PUnit.unit⟩⟩, rfl⟩
  refine hπ.continuous_lift_prod_left (g := g) ?_
  have e : (fun p : (Σ (i : (S : CompHaus.{u}) × C(S, X)), i.fst) × Y => g (π p.1, p.2)) =
      (fun c : Σ (i : (S : CompHaus.{u}) × C(S, X)), i.fst × Y => g (c.1.2 c.2.1, c.2.2)) ∘
        Homeomorph.sigmaProdDistrib := by
    funext ⟨⟨i, s⟩, y⟩
    rfl
  rw [e]
  refine Continuous.comp (continuous_sigma fun i => ?_) Homeomorph.sigmaProdDistrib.continuous
  have := hg (CompHaus.of (i.1 × Y)) ⟨fun p => (i.2 p.1, p.2),
    (i.2.continuous.comp continuous_fst).prodMk continuous_snd⟩
  exact this

namespace ProdSimplex

open RealizationPiZero

variable (K M : SSet.{u})

/-- When `|M|` is compact Hausdorff, `|K × M| ≃ₜ |K| × |M|` (ordinary product). -/
noncomputable def productHomeoOfCompact [CompactSpace |M|] [T2Space |M|] :
    |K ⊗ M| ≃ₜ |K| × |M| where
  toEquiv := coordEquiv K M
  continuous_toFun := by
    have e : ⇑(coordEquiv K M) = coord K M := funext (coordEquiv_apply K M)
    change Continuous ⇑(coordEquiv K M)
    rw [e]
    exact continuous_coord K M
  continuous_invFun := by
    haveI := uCompactlyGeneratedSpace_prod_of_compact (X := |K|) (Y := |M|)
    refine continuous_from_uCompactlyGeneratedSpace _ fun S h => ?_
    let h₁ : C(S, |K|) := ⟨fun s => (h s).1, (continuous_fst.comp h.continuous)⟩
    let h₂ : C(S, |M|) := ⟨fun s => (h s).2, (continuous_snd.comp h.continuous)⟩
    exact (continuous_coordEquiv_symm_prodMap K M S h₁ h₂).comp
      (continuous_id.prodMk continuous_id : Continuous fun s : S => (s, s))

lemma productHomeoOfCompact_symm_apply [CompactSpace |M|] [T2Space |M|] (p : |K| × |M|) :
    (productHomeoOfCompact K M).symm p = (coordEquiv K M).symm p := rfl

end ProdSimplex

instance compactSpace_stdSimplexReal (n : ℕ) : CompactSpace |(Δ[n] : SSet.{u})| :=
  (RealizationPiZero.stdSimplexHomeo n).compactSpace

/-! ### Basepoints -/

namespace PtSSet

/-- The basepoint `Δ[0] → X` of a pointed simplicial set. -/
def basepoint (X : PtSSet.{u}) : (Δ[0] : SSet.{u}) ⟶ toSSet.obj X where
  app K := TypeCat.ofHom fun _ => (X.obj K).point
  naturality K L θ := by
    ext x
    exact ((X.map θ).map_point).symm

/-- The basepoint of `|X|`. -/
noncomputable def realBase (X : PtSSet.{u}) : |toSSet.obj X| :=
  SSet.toTop.map (basepoint X) (RealizationPiZero.stdSimplexHomeo 0 default)

/-- The map to the point `A → Δ[0]`. -/
def toStdZero (A : SSet.{u}) : A ⟶ (Δ[0] : SSet.{u}) where
  app K := TypeCat.ofHom fun _ => SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
  naturality K L θ := by
    ext x
    apply SSet.stdSimplex.objEquiv.injective
    ext i
    exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)

lemma toTop_map_const_eq_realBase {X : PtSSet.{u}} {A : SSet.{u}} (f : A ⟶ toSSet.obj X)
    (hf : ∀ K a, f.app K a = (X.obj K).point) (z : |A|) :
    SSet.toTop.map f z = realBase X := by
  have : f = toStdZero A ≫ basepoint X := by
    ext K a
    exact hf K a
  subst this
  rw [Functor.map_comp, ConcreteCategory.comp_apply, realBase]
  congr 1
  exact Subsingleton.elim _ _

end PtSSet

/-! ### Realized structure maps -/

namespace Spectrum

open RealizationPiZero ProdSimplex PtSSet

variable (E : Spectrum.{u})

/-- The level map of `Eₙ × Δ[1] → Eₙ₊₁`. -/
def structApp (n : ℕ) (K : SimplexCategoryᵒᵖ) (p : (E.E n).obj K × (Δ[1] : SSet.{u}).obj K) :
    (E.E (n + 1)).obj K :=
  ((E.σ n).app K).toFun (PointedSmash.mk (CircleQuotient.quot.app K p.2) p.1)

lemma structApp_naturality (n : ℕ) {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L)
    (p : (E.E n).obj K × (Δ[1] : SSet.{u}).obj K) :
    E.structApp n L (((E.E n).map θ).toFun p.1, (Δ[1] : SSet.{u}).map θ p.2) =
      ((E.E (n + 1)).map θ).toFun (E.structApp n K p) := by
  have hq : CircleQuotient.quot.{u}.app L ((Δ[1] : SSet.{u}).map θ p.2) =
      (ptCircle.{u}.map θ).toFun (CircleQuotient.quot.{u}.app K p.2) := by
    have := ConcreteCategory.congr_hom (CircleQuotient.quot.{u}.naturality θ) p.2
    exact this
  unfold structApp
  rw [← StableAdams.GammaSpaceHomotopyTheory.PtSSet.app_naturality_toFun (E.σ n) θ, hq]
  rfl

/-- The simplicial map `Eₙ × Δ[1] → Eₙ₊₁`, `(e, a) ↦ σ([a] ∧ e)`. -/
def structSimplicial (n : ℕ) :
    toSSet.obj (E.E n) ⊗ (Δ[1] : SSet.{u}) ⟶ toSSet.obj (E.E (n + 1)) where
  app K := TypeCat.ofHom (E.structApp n K)
  naturality K L θ := ConcreteCategory.hom_ext _ _ fun p => E.structApp_naturality n θ p

/-- The interval as `|Δ[1]|`. -/
noncomputable def intervalHomeo : unitInterval ≃ₜ |(Δ[1] : SSet.{u})| :=
  stdSimplexHomeomorphUnitInterval.symm.trans (stdSimplexHomeo 1)

/-- The realized structure map `|Eₙ| × I → |Eₙ₊₁|`. -/
noncomputable def realStruct (n : ℕ) : C(|toSSet.obj (E.E n)| × unitInterval,
    |toSSet.obj (E.E (n + 1))|) :=
  ⟨fun p => SSet.toTop.map (E.structSimplicial n)
      ((productHomeoOfCompact _ _).symm (p.1, intervalHomeo p.2)),
    (SSet.toTop.map _).hom.continuous.comp ((productHomeoOfCompact _ _).symm.continuous.comp
      (continuous_fst.prodMk (intervalHomeo.continuous.comp continuous_snd)))⟩

lemma realStruct_endpoint (n : ℕ) (e : |toSSet.obj (E.E n)|) (i : Fin 2) (t : unitInterval)
    (ht : intervalHomeo t = simplex ((CircleQuotient.vertex.{u} i).app _
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) (default : stdSimplex ℝ (Fin 1))) :
    E.realStruct n (e, t) = realBase (E.E (n + 1)) := by
  obtain ⟨m, x, s, rfl⟩ := exists_simplex e
  change SSet.toTop.map (E.structSimplicial n) ((coordEquiv _ _).symm (simplex x s,
    intervalHomeo t)) = _
  rw [ht, coordEquiv_symm_simplex, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  have hv : SSet.yonedaEquiv.symm ((CircleQuotient.vertex.{u} i).app _
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) = CircleQuotient.vertex i := by
    rw [← SSet.yonedaEquiv_symm_comp]
    have : SSet.yonedaEquiv.symm (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) :
        (Δ[0] : SSet.{u}) _⦋0⦌) = 𝟙 _ := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      rfl
    rw [this, Category.id_comp]
  rw [hv]
  apply toTop_map_const_eq_realBase
  rintro K ⟨a, b⟩
  change ((E.σ n).app K).toFun (PointedSmash.mk (CircleQuotient.quot.app K
    ((CircleQuotient.vertex i).app K b)) _) = (E.E (n + 1) |>.obj K).point
  rw [CircleQuotient.vertex_comp_quot]
  exact (congrArg ((E.σ n).app K).toFun (PointedSmash.mk_point_left _)).trans
    ((E.σ n).app K).map_point

lemma simplex_vertex_eq (i : Fin 2) :
    simplex ((CircleQuotient.vertex.{u} i).app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))
      (default : stdSimplex ℝ (Fin 1)) =
      stdSimplexHomeo 1 (stdSimplex.vertex ((SimplexCategory.δ i).toOrderHom 0)) := by
  rw [simplex_stdSimplex]
  congr 1
  rw [show (default : stdSimplex ℝ (Fin 1)) = stdSimplex.vertex 0 from Subsingleton.elim _ _,
    stdSimplex.map_vertex]
  rfl

lemma intervalHomeo_zero : intervalHomeo.{u} 0 =
    simplex ((CircleQuotient.vertex.{u} 1).app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))
      (default : stdSimplex ℝ (Fin 1)) := by
  rw [simplex_vertex_eq]
  change stdSimplexHomeo 1 (stdSimplexHomeomorphUnitInterval.symm 0) = _
  congr 1
  rw [Homeomorph.symm_apply_eq]
  exact stdSimplexHomeomorphUnitInterval_zero.symm

lemma intervalHomeo_one : intervalHomeo.{u} 1 =
    simplex ((CircleQuotient.vertex.{u} 0).app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))
      (default : stdSimplex ℝ (Fin 1)) := by
  rw [simplex_vertex_eq]
  change stdSimplexHomeo 1 (stdSimplexHomeomorphUnitInterval.symm 1) = _
  congr 1
  rw [Homeomorph.symm_apply_eq]
  exact stdSimplexHomeomorphUnitInterval_one.symm

/-- The based loop of `|Eₙ₊₁|` attached to a point of `|Eₙ|`. -/
noncomputable def realLoop (n : ℕ) (e : |toSSet.obj (E.E n)|) :
    Path (realBase (E.E (n + 1))) (realBase (E.E (n + 1))) where
  toFun t := E.realStruct n (e, t)
  continuous_toFun := (E.realStruct n).continuous.comp (continuous_const.prodMk continuous_id)
  source' := E.realStruct_endpoint n e 1 0 intervalHomeo_zero
  target' := E.realStruct_endpoint n e 0 1 intervalHomeo_one

/-- The adjoint `αₙ : |Eₙ| → Ω|Eₙ₊₁|` of the realized structure map. -/
noncomputable def realAdjoint (n : ℕ) :
    C(|toSSet.obj (E.E n)|, Path (realBase (E.E (n + 1))) (realBase (E.E (n + 1)))) where
  toFun := E.realLoop n
  continuous_toFun := Path.continuous_uncurry_iff.1 (E.realStruct n).continuous

/-- A simplicial spectrum is an `Ω`-spectrum when every realized adjoint structure map
`|Eₙ| → Ω|Eₙ₊₁|` is a weak homotopy equivalence. -/
def IsOmegaSpectrum : Prop := ∀ n, IsWeakHomotopyEquivalence (E.realAdjoint n)

/-- The levelwise Kan `Ω`-spectrum condition. -/
def IsKanOmegaSpectrum : Prop :=
  E.IsOmegaSpectrum ∧ ∀ n, SSet.KanComplex (toSSet.obj (E.E n))

end Spectrum

end StableAdams.GammaSpaceHomotopyTheory
