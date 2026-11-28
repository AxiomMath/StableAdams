module

public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.KeyFacts
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.MilnorUnit
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SingularCubicalEquiv
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.PiZero
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Kan–Quillen model structure, unconditionally

* `keyFacts`: a Kan fibration whose realization is a weak homotopy equivalence is a trivial
  fibration. Proof: `Sing |p|` is a Kan fibration (Quillen) between Kan complexes and a `KanW`,
  hence a trivial fibration (key lemma); so its fibres are contractible; by the fibre comparison
  `Sing |fibre p y| ≅ fibre (Sing |p|) (η y)` and Milnor's theorem for the Kan complex
  `fibre p y`, each fibre of `p` is `KanW`-contractible, and the fibre criterion applies.
* `modelCategory`: the Kan–Quillen model structure on `SSet`.
* `isWeakHomotopyEquivalence_counit`, `isWeakEquivalence_unit`: the realization–singular
  adjunction has weakly invertible counit and unit.
-/

open CategoryTheory Limits MonoidalCategory Simplicial HomotopicalAlgebra Opposite

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace KanQuillen

open SSet SSet.modelCategoryQuillen RealizationPiZero Milnor

/-- **The key fact**: a Kan fibration which is a weak equivalence is a trivial fibration. -/
theorem keyFacts : KeyFacts.{u} where
  trivialFibration_of_fibration {X Y} p hJ hW := by
    have : Fibration p := (modelCategoryQuillen.fibration_iff p).2 hJ
    have hK : KanW (TopCat.toSSet.map (SSet.toTop.map p)) := (kanW_sing_iff _).2 hW
    have hI := rlp_I_of_kanW hK
    refine rlp_I_of_fibre_kanW fun y => ?_
    let y' := (sSetTopAdj.unit.app Y).app _ y
    have hG := rlp_I_fibre hI y' (stdSimplex.isTerminalObj₀.from _)
    let e := fibreIso p y y' rfl
    have hGπ : ∀ n g, Subsingleton (KanCx.π (fibre (TopCat.toSSet.map (SSet.toTop.map p)) y' :
        SSet.{u}) n g) := fun n g => subsingleton_π_of_rlp_I hG n g
    have hSπ : ∀ n z, Subsingleton (KanCx.π ((SSet.toTop ⋙ TopCat.toSSet).obj
        (fibre p y : SSet.{u})) n z) :=
      fun n z => (bijective_mapπ_of_iso e (n := n) (x := z) rfl).1.subsingleton
    have hU := kanW_unit (fibre p y : SSet.{u})
    let z₀ := e.inv.app _ (nonempty_of_rlp_I hG).some
    have : Subsingleton ((SSet.toTop ⋙ TopCat.toSSet).obj (fibre p y : SSet.{u})).π₀ :=
      @Equiv.subsingleton _ _ (π0Equiv z₀).symm (hSπ 0 z₀)
    have h₀ : Subsingleton (fibre p y : SSet.{u}).π₀ := hU.1.1.subsingleton
    obtain ⟨a, -⟩ := hU.1.2 (π₀.mk z₀)
    obtain ⟨f₀, -⟩ := π₀.mk_surjective a
    exact kanW_toPt f₀ h₀ fun n f => (hU.2 n f).1.subsingleton

/-- **The Kan–Quillen model structure** on simplicial sets: cofibrations the monomorphisms,
fibrations the Kan fibrations, weak equivalences the maps with weakly invertible realization. -/
@[instance_reducible]
noncomputable def modelCategory : ModelCategory SSet.{u} := modelCategoryOfKeyFacts keyFacts

/-! ### The unit and counit -/

lemma bijective_of_comp_right {A B C : Type*} {f : A → B} {g : B → C}
    (hgf : Function.Bijective (g ∘ f)) (hf : Function.Bijective f) : Function.Bijective g :=
  (Function.Bijective.of_comp_iff g hf).1 hgf

/-- **The counit `|Sing Y| ⟶ Y` is a weak homotopy equivalence.** -/
theorem isWeakHomotopyEquivalence_counit (Y : TopCat.{u}) :
    IsWeakHomotopyEquivalence (sSetTopAdj.counit.app Y).hom := by
  let ε := sSetTopAdj.counit.app Y
  let g := TopCat.toSSet.map ε
  let η := sSetTopAdj.unit.app (TopCat.toSSet.obj Y)
  have tri : η ≫ g = 𝟙 _ := sSetTopAdj.right_triangle_components Y
  have hU := kanW_unit (TopCat.toSSet.obj Y)
  refine ⟨?_, fun n z => ?_⟩
  · have h0 : Function.Bijective (SSet.mapπ₀ g) := by
      refine bijective_of_comp_right (f := SSet.mapπ₀ η) ?_ hU.1
      have : SSet.mapπ₀ g ∘ SSet.mapπ₀ η = id := by
        funext a
        rw [Function.comp_apply, ← SSet.mapπ₀_comp_apply, tri, SSet.mapπ₀_id_apply, id]
      rw [this]
      exact Function.bijective_id
    exact (bijective_iff_of_conj (singularPiZeroEquiv _) (singularPiZeroEquiv Y)
      (singularPiZeroEquiv_naturality ε)).1 h0
  · obtain ⟨s, hs⟩ := exists_joined_vertex z
    refine bijective_homotopyGroupMap_of_path _ _ hs.somePath.symm ?_
    -- at a vertex in the image of the unit
    have hw : Function.Bijective (KanCx.mapπ (n := n + 1) g
        (rfl : _ = g.app _ (η.app _ s))) := by
      refine bijective_of_comp_right (f := KanCx.mapπ (n := n + 1) η
        (rfl : _ = η.app _ s)) ?_ (hU.2 n s)
      have hcomp : KanCx.mapπ (n := n + 1) g (rfl : _ = g.app _ (η.app _ s)) ∘
          KanCx.mapπ (n := n + 1) η (rfl : _ = η.app _ s) =
          KanCx.mapπ (n := n + 1) (X := TopCat.toSSet.obj Y) (η ≫ g) rfl :=
        funext fun a => mapπ_comp_apply η g rfl rfl _ a
      rw [hcomp]
      exact bijective_mapπ_of_eq_id (X := TopCat.toSSet.obj Y) (η ≫ g) tri rfl
    have hb := bijective_mapπ_of_basepoint (n := n + 1) g
      ((TopCat.toSSetObj₀Equiv (X := SSet.toTop.obj (TopCat.toSSet.obj Y))).symm_apply_apply
        (η.app _ s)).symm hw
    rw [bijective_mapπ_iff_of_eq _ _ (SingularCube.y0_map ε)] at hb
    exact (bijective_iff_of_conj SingularCube.singularCubicalEquiv
      SingularCube.singularCubicalEquiv (SingularCube.singularCubicalEquiv_naturality ε)).1 hb

/-- **The unit `K ⟶ Sing |K|` is a weak equivalence** for every simplicial set. -/
theorem isWeakEquivalence_unit (K : SSet.{u}) : SSetW.IsWeakEquivalence (sSetTopAdj.unit.app K) := by
  have tri := sSetTopAdj.left_triangle_components K
  have h : IsWeakHomotopyEquivalence
      ((sSetTopAdj.counit.app (SSet.toTop.obj K)).hom.comp (SSet.toTop.map (sSetTopAdj.unit.app K)).hom) := by
    rw [← TopCat.hom_comp]
    erw [tri]
    exact IsWeakHomotopyEquivalence.id
  exact IsWeakHomotopyEquivalence.of_comp_left (isWeakHomotopyEquivalence_counit _) h

end KanQuillen

end StableAdams.GammaSpaceHomotopyTheory
