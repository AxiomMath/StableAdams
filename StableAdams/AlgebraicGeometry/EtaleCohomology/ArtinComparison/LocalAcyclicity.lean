module

public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.AffineSpace
public import StableAdams.AlgebraicGeometry.Analytification.SimplicialScheme.SingularBisimplicialSet
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.StdSimplexSetModel
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.FieldCohomology
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Descent.Realization
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Columns
import StableAdams.AlgebraicTopology.ProHomotopy.RealizationLemma.CochainToProCohomology
import StableAdams.AlgebraicTopology.ProHomotopy.RealizationLemma.Transport
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Foundations for analytic local acyclicity

Singular cohomology `ConstCoh.H k (Sing T)` of topological spaces (universe `0`, field `k`).

* `eq_zero_of_fibres`: for a continuous map `κ : T ⟶ D` to a discrete space, a positive-degree
  class vanishing on every fibre `κ⁻¹{d}` vanishes. Every singular simplex lies in one fibre (the
  topological simplex is connected), and the primitives on the fibres glue;
* `H_succ_eq_zero_of_contractible`: positive-degree singular cohomology of a contractible space
  vanishes (`Sing` of a weak homotopy equivalence and `Sing(pt) ≅ const pt`);
* the analytic space of `𝔸^n_ℂ` is contractible (an instance).
-/

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry Simplicial StableAdams.AlgebraicPermutativeCategories TopCat

namespace StableAdams.EtaleHomotopyType

namespace Artin

open SheafCech ConstCoh

variable (k : Type) [Field k]

/-! ### Fibres over a discrete space -/

section fibres

variable {T : TopCat.{0}} {D : Type} [TopologicalSpace D] [DiscreteTopology D] (κ : C(T, D))

/-- The fibre `κ⁻¹{d}`. -/
abbrev fibre (d : D) : TopCat.{0} := TopCat.of (κ ⁻¹' {d})

/-- The inclusion of a fibre. -/
abbrev fibreIncl (d : D) : fibre κ d ⟶ T := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

instance (n : ℕ) : PreconnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
  Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (n + 1))).isPreconnected

lemma simplex_const {n : ℕ} (x : (toSSet.obj T) _⦋n⦌) (z : stdSimplex ℝ (Fin (n + 1))) :
    κ (T.toSSetObjEquivSet _ x z) = κ (T.toSSetObjEquivSet _ x (stdSimplex.vertex 0)) :=
  PreconnectedSpace.constant inferInstance (κ.continuous.comp (T.toSSetObjEquivSet _ x).continuous)

/-- The fibre containing a simplex. -/
abbrev dOf {n : ℕ} (x : (toSSet.obj T) _⦋n⦌) : D :=
  κ (T.toSSetObjEquivSet _ x (stdSimplex.vertex 0))

/-- A simplex as a simplex of its fibre. -/
def liftF {n : ℕ} (x : (toSSet.obj T) _⦋n⦌) (d : D) (h : dOf κ x = d) :
    (toSSet.obj (fibre κ d)) _⦋n⦌ :=
  ((fibre κ d).toSSetObjEquivSet _).symm
    ⟨fun z => ⟨T.toSSetObjEquivSet _ x z, (simplex_const κ x z).trans h⟩,
      (T.toSSetObjEquivSet _ x).continuous.subtype_mk _⟩

lemma incl_liftF {n : ℕ} (x : (toSSet.obj T) _⦋n⦌) (d : D) (h : dOf κ x = d) :
    (toSSet.map (fibreIncl κ d)).app _ (liftF κ x d h) = x := by
  apply (T.toSSetObjEquivSet _).injective
  ext z
  rfl

lemma dOf_δ {m : ℕ} (x : (toSSet.obj T) _⦋m + 1⦌) (i : Fin (m + 2)) :
    dOf κ ((toSSet.obj T).δ i x) = dOf κ x := by
  change κ (T.toSSetObjEquivSet _ ((toSSet.obj T).δ i x) (stdSimplex.vertex 0)) = _
  rw [toSSetObjEquivSet_δ_apply]
  exact simplex_const κ x _

lemma liftF_δ {m : ℕ} (x : (toSSet.obj T) _⦋m + 1⦌) (i : Fin (m + 2)) (d : D) (h : dOf κ x = d)
    (h' : dOf κ ((toSSet.obj T).δ i x) = d) :
    liftF κ ((toSSet.obj T).δ i x) d h' = (toSSet.obj (fibre κ d)).δ i (liftF κ x d h) := by
  apply ((fibre κ d).toSSetObjEquivSet _).injective
  ext z
  rw [toSSetObjEquivSet_δ_apply]
  exact toSSetObjEquivSet_δ_apply x i z

omit [Field k] in
lemma liftF_congr {n : ℕ} (ζ : ∀ d : D, (toSSet.obj (fibre κ d)) _⦋n⦌ → k)
    (x : (toSSet.obj T) _⦋n⦌) (d₁ d₂ : D) (h₁ : dOf κ x = d₁) (h₂ : dOf κ x = d₂) :
    ζ d₁ (liftF κ x d₁ h₁) = ζ d₂ (liftF κ x d₂ h₂) := by
  subst h₁
  subst h₂
  rfl

/-- **A positive-degree singular class vanishing on every fibre of a map to a discrete space
vanishes.** -/
theorem eq_zero_of_fibres {m : ℕ} (c : H k (toSSet.obj T) (m + 1))
    (h : ∀ d : D, Hmap k (toSSet.map (fibreIncl κ d)) (m + 1) c = 0) : c = 0 := by
  obtain ⟨φ, rfl⟩ := cls_surj c
  have hz : ∀ d : D, ∃ ζ : (toSSet.obj (fibre κ d)) _⦋m⦌ → k,
      precompK k ((toSSet.map (fibreIncl κ d)).app _) φ.1 = simpD k _ m ζ := fun d => by
    have := h d
    rw [Hmap_cls, cls_eq_zero_iff] at this
    exact this
  choose ζ hζ using hz
  rw [cls_eq_zero_iff]
  refine ⟨fun τ => ζ (dOf κ τ) (liftF κ τ _ rfl), funext fun σ => ?_⟩
  have e := congrFun (hζ (dOf κ σ)) (liftF κ σ _ rfl)
  change φ.1 ((toSSet.map (fibreIncl κ _)).app _ (liftF κ σ _ rfl)) = _ at e
  rw [incl_liftF] at e
  rw [e, Diag.simpD_apply', Diag.simpD_apply']
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [liftF_congr k κ ζ ((toSSet.obj T).δ i σ) _ (dOf κ σ) rfl (dOf_δ κ σ i)]
  rw [liftF_δ κ σ i (dOf κ σ) rfl]

end fibres

/-! ### Contractible spaces -/

section contractible

/-- `Sing` of a point is the constant simplicial set on a point. -/
def singPointIso : (Functor.const SimplexCategoryᵒᵖ).obj PUnit.{1} ≅ toSSet.obj (TopCat.of PUnit) :=
  NatIso.ofComponents (fun n => Equiv.toIso
    { toFun := fun _ => ((TopCat.of PUnit).toSSetObjEquiv n).symm (ContinuousMap.const _ PUnit.unit)
      invFun := fun _ => PUnit.unit
      left_inv := fun _ => rfl
      right_inv := fun x => by
        apply ((TopCat.of PUnit).toSSetObjEquiv n).injective
        ext z })
    (fun {n n'} θ => by
      ext x
      apply ((TopCat.of PUnit).toSSetObjEquiv n').injective
      ext z)

lemma H_succ_point_eq_zero {m : ℕ} (c : H k (toSSet.obj (TopCat.of PUnit)) (m + 1)) : c = 0 := by
  have h0 : Hmap k singPointIso.hom (m + 1) c = 0 := constH_succ_eq_zero k _ m _
  have := Hmap_hom_inv_apply (k := k) singPointIso.symm (m + 1) c
  rw [Iso.symm_hom, Iso.symm_inv, h0, map_zero] at this
  exact this.symm

/-- **Positive-degree singular cohomology of a contractible space vanishes.** -/
theorem H_succ_eq_zero_of_contractible (T : TopCat.{0}) [ContractibleSpace T] {m : ℕ}
    (c : H k (toSSet.obj T) (m + 1)) : c = 0 := by
  let e : ContinuousMap.HomotopyEquiv T Unit := (ContractibleSpace.hequiv_unit T).some
  let f : T ⟶ TopCat.of PUnit := TopCat.ofHom e.toFun
  have hf : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence f.hom :=
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homotopyEquiv e
  obtain ⟨c₀, rfl⟩ := (Hmap_bijective_of_isWeakEquivalence k _
    (AnalyticMiddle.sing_weq f hf) (m + 1)).2 c
  rw [H_succ_point_eq_zero k c₀, map_zero]

end contractible

/-! ### Contractibility of affine space -/

instance (n : ℕ) : ContractibleSpace (ptFunctor.obj (Over.mk (affStr n))) := by
  have : ContractibleSpace (Set.univ : Set (Fin n → ℂ)) :=
    (convex_univ : Convex ℝ (Set.univ : Set (Fin n → ℂ))).contractibleSpace Set.univ_nonempty
  have : ContractibleSpace (Fin n → ℂ) := (Homeomorph.Set.univ (Fin n → ℂ)).symm.contractibleSpace
  exact (affPtCoordHomeomorph n).contractibleSpace

end Artin

end StableAdams.EtaleHomotopyType
