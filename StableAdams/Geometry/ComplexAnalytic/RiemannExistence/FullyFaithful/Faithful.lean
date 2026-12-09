module

public import StableAdams.AlgebraicGeometry.Analytification.SimplicialScheme.SingularBisimplicialSet
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Complex points detect morphisms into étale covers

* **`eq_of_comp_point_eq`**: let `X` be locally of finite type over `ℂ`, and `G : Y ⟶ S` formally
  unramified, locally of finite type and separated. Two morphisms `U V : X ⟶ Y` over `S` that agree
  on every complex point of `X` are equal. No reducedness of `X` is assumed. The diagonal of `G`
  is an open and closed immersion, so the equalizer `i` of `U` and `V` is an open and closed
  immersion into `X`. It contains every closed point (closed points are complex points,
  `pointOfClosedPoint`), and `X` is Jacobson, so `i` is surjective and hence an isomorphism.
* **`eq_of_ptFunctor_map_eq`**: for `W₁ W₂ Z : Over Spec ℂ`, `W₁` locally of finite type, and
  `g : W₂ ⟶ Z` étale and separated, two morphisms `u v : W₁ ⟶ W₂` over `Z` with
  `ptFunctor.map u = ptFunctor.map v` are equal. This is faithfulness of the analytic point
  functor on étale covers; it is the uniqueness half of Riemann existence.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories Topology

namespace StableAdams.EtaleHomotopyType

namespace Artin

/-- **Complex points detect morphisms into unramified separated schemes.** -/
theorem eq_of_comp_point_eq {X Y S : Scheme.{0}} (s : X ⟶ SpecC) [LocallyOfFiniteType s]
    (G : Y ⟶ S) [FormallyUnramified G] [LocallyOfFiniteType G] [IsSeparated G]
    {U V : X ⟶ Y} (hUV : U ≫ G = V ≫ G)
    (h : ∀ p : SpecC ⟶ X, p ≫ s = 𝟙 _ → p ≫ U = p ≫ V) : U = V := by
  let l : X ⟶ pullback G G := pullback.lift U V hUV
  let D : Y ⟶ pullback G G := pullback.diagonal G
  let i : pullback D l ⟶ X := pullback.snd D l
  have hlU : l ≫ pullback.fst G G = U := pullback.lift_fst _ _ _
  have hlV : l ≫ pullback.snd G G = V := pullback.lift_snd _ _ _
  have hDf : D ≫ pullback.fst G G = 𝟙 Y := pullback.diagonal_fst G
  have hDs : D ≫ pullback.snd G G = 𝟙 Y := pullback.diagonal_snd G
  have hiso : IsIso i := by
    rw [isIso_iff_isOpenImmersion_and_surjective]
    refine ⟨inferInstance, ⟨?_⟩⟩
    have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace s
    have hop : IsOpen (Set.range i) := i.isOpenEmbedding.isOpen_range
    have hpt : closedPoints X ⊆ Set.range i := fun x hx => by
      let p := pointOfClosedPoint s x hx
      have hp : p ≫ s = 𝟙 _ := pointOfClosedPoint_comp s x hx
      have e : (p ≫ U) ≫ D = p ≫ l := by
        apply pullback.hom_ext
        · simp only [Category.assoc, hDf, hlU, Category.comp_id]
        · simp only [Category.assoc, hDs, hlV, Category.comp_id]
          exact h p hp
      let q : SpecC ⟶ pullback D l := pullback.lift (p ≫ U) p e
      refine ⟨q default, ?_⟩
      change (q ≫ i) default = x
      rw [pullback.lift_snd]
      exact pointOfClosedPoint_apply s x hx _
    intro x
    by_contra hx
    obtain ⟨y, hyC, hyc⟩ := nonempty_inter_closedPoints (Z := (Set.range i)ᶜ) ⟨x, hx⟩
      hop.isClosed_compl.isLocallyClosed
    exact hyC (hpt hyc)
  have hc : pullback.fst D l ≫ D = i ≫ l := pullback.condition
  have h1 : i ≫ U = pullback.fst D l := by
    have := congrArg (· ≫ pullback.fst G G) hc
    simp only [Category.assoc, hDf, hlU, Category.comp_id] at this
    exact this.symm
  have h2 : i ≫ V = pullback.fst D l := by
    have := congrArg (· ≫ pullback.snd G G) hc
    simp only [Category.assoc, hDs, hlV, Category.comp_id] at this
    exact this.symm
  exact (cancel_epi i).1 (h1.trans h2.symm)

/-- **The analytic point functor is faithful on étale separated covers.** -/
theorem eq_of_ptFunctor_map_eq {W₁ W₂ Z : Over SpecC} [LocallyOfFiniteType W₁.hom]
    (g : W₂ ⟶ Z) [Etale g.left] [IsSeparated g.left] {u v : W₁ ⟶ W₂} (huv : u ≫ g = v ≫ g)
    (h : ∀ x, ptFunctor.map u x = ptFunctor.map v x) : u = v := by
  ext1
  have huv' : u.left ≫ g.left = v.left ≫ g.left := by
    simpa only [Over.comp_left] using congrArg Over.Hom.left huv
  refine eq_of_comp_point_eq W₁.hom g.left huv' fun p hp => ?_
  exact congrArg Subtype.val (h ⟨p, hp⟩)

end Artin

end StableAdams.EtaleHomotopyType
