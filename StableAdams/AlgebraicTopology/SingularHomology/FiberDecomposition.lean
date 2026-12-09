module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.VirtualRankHomology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Singular simplices split along locally constant maps

For a continuous map `f : X → D` to a discrete space:

* `fibreInclC f d`: the inclusion of the fibre `f⁻¹{d}`;
* `singFibre_bijective`: every singular simplex of `X` lies in exactly one fibre, i.e. in each
  degree the simplices of the `Sing(f⁻¹{d})` map bijectively onto those of `Sing X`;
* `joined_telFibre`: for the telescope and its virtual rank, two points of the same virtual rank
  are joined by a path inside their virtual-rank component.
-/

open CategoryTheory Limits Simplicial HomologicalComplex

namespace StableAdams.ConnectiveComplexKTheory.KGeom

variable {X D : Type} [TopologicalSpace X] [TopologicalSpace D] [DiscreteTopology D] (f : C(X, D))

/-- The fibre of `f` over `d`. -/
abbrev Fibre (d : D) : Type := {x : X // f x = d}

/-- **The inclusion of a fibre.** -/
def fibreInclC (d : D) : C(Fibre f d, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- `Sing` of the fibre inclusion. -/
noncomputable abbrev singFibreIncl (d : D) :
    TopCat.toSSet.obj (TopCat.of (Fibre f d)) ⟶ TopCat.toSSet.obj (TopCat.of X) :=
  TopCat.toSSet.map (TopCat.ofHom (fibreInclC f d))

/-- **Every singular simplex lies in exactly one fibre.** -/
theorem singFibre_bijective (K : SimplexCategoryᵒᵖ) :
    Function.Bijective fun x : Σ d, (TopCat.toSSet.obj (TopCat.of (Fibre f d))).obj K =>
      (singFibreIncl f x.1).app K x.2 := by
  obtain ⟨t₀⟩ : Nonempty (stdSimplex ℝ (Fin (K.unop.len + 1))) := inferInstance
  constructor
  · rintro ⟨d, σ⟩ ⟨d', τ⟩ h
    have h' := congrArg (fun z => ((TopCat.of X).toSSetObjEquivSet _ z)) h
    have hpt : ∀ t, ((TopCat.of (Fibre f d)).toSSetObjEquivSet _ σ t).1 =
        ((TopCat.of (Fibre f d')).toSSetObjEquivSet _ τ t).1 := fun t => DFunLike.congr_fun h' t
    obtain rfl : d = d' := by
      rw [← ((TopCat.of (Fibre f d)).toSSetObjEquivSet _ σ t₀).2, ← ((TopCat.of (Fibre f d')).toSSetObjEquivSet _ τ t₀).2,
        hpt t₀]
    have : (TopCat.of (Fibre f d)).toSSetObjEquivSet _ σ = (TopCat.of (Fibre f d)).toSSetObjEquivSet _ τ :=
      ContinuousMap.ext fun t => Subtype.ext (hpt t)
    exact Sigma.ext rfl (heq_of_eq (((TopCat.of (Fibre f d)).toSSetObjEquivSet _).injective this))
  · intro σ
    let g := (TopCat.of X).toSSetObjEquivSet _ σ
    have hc : ∀ t, f (g t) = f (g t₀) := fun t =>
      PreconnectedSpace.constant inferInstance (f.continuous.comp g.continuous)
    let g' : C(stdSimplex ℝ (Fin (K.unop.len + 1)), Fibre f (f (g t₀))) :=
      ⟨fun t => ⟨g t, hc t⟩, g.continuous.subtype_mk _⟩
    refine ⟨⟨f (g t₀), ((TopCat.of (Fibre f (f (g t₀)))).toSSetObjEquivSet _).symm g'⟩, ?_⟩
    apply ((TopCat.of X).toSSetObjEquivSet _).injective
    exact ContinuousMap.ext fun t => rfl

/-! ### Each virtual-rank component of the telescope is path connected -/

/-- **Points of the same virtual rank are joined inside the virtual-rank component.** -/
theorem joined_telFibre {z : ℤ} (x y : Fibre vrankC z) : Joined x y := by
  obtain ⟨γ⟩ := joined_of_vrank_eq (x.2.trans y.2.symm)
  have hc : ∀ t, vrankC (γ t) = z := fun t => by
    have := PreconnectedSpace.constant inferInstance (continuous_vrank.comp γ.continuous) (x := t) (y := 0)
    simp only [Function.comp_apply, Path.source] at this
    exact this.trans x.2
  exact ⟨{ toFun := fun t => ⟨γ t, hc t⟩
           continuous_toFun := γ.continuous.subtype_mk _
           source' := Subtype.ext γ.source
           target' := Subtype.ext γ.target }⟩

end StableAdams.ConnectiveComplexKTheory.KGeom
