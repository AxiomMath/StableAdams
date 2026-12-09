module

import all Mathlib.CategoryTheory.Iso
import all TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Comparison
import all TauCeti.Topology.Homotopy.GenLoop.Map
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import StableAdams.Topology.Homotopy.SerreFibration.HomotopySequence
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.EdgeMap.BottomRow
public import StableAdams.Topology.CWComplex.Whitehead.WeakEquivalenceLifting
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.EdgeMap.MappingPathHomology
public import StableAdams.Topology.Homotopy.MappingPathSpace.Fibration
public import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.KanFibration
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Abutment
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
public import StableAdams.AlgebraicTopology.Hurewicz.Relative.HomologyConnectivity
public import StableAdams.AlgebraicTopology.Hurewicz.Whitehead.AcyclicFiber
public import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.Basic
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The homology Whitehead theorem for simply connected spaces

**`bijective_homotopyGroupMap_of_homology`**: a continuous map `f : X → Y` between path-connected spaces with
trivial `π₁` at every point which induces isomorphisms on integral singular homology in every degree induces
bijections on all homotopy groups `π_n(X, x) → π_n(Y, f x)`.

Proof: replace `f` by the mapping-path fibration `p : M_f → Y` (`M_f ≃ X`); its fibre `F` is path connected
(`mappingPathFiber_simple`); `p` is a homology isomorphism, so by the Serre spectral sequence
(`fibre_homology_subsingleton`, strong induction) `H̃_*(F; ℤ) = 0`; by the homotopy sequence `π₁ F` is the image
of `π₂ Y`, on which `p_*` is onto (Hurewicz in degree 2); then the Hurewicz isomorphism kills every
`π_{k+2}(F)`; the homotopy sequence gives the bijections for `p`, and `M_f → X` is a weak equivalence.
-/

noncomputable section

open CategoryTheory StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.SerreSS
  StableAdams.ArithmeticFractureSquare.SerreSingularTransport HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.ArithmeticFractureSquare.FilteredSpectral

namespace StableAdams.ConnectiveComplexKTheory.HZ.Whitehead

instance factFGInt : Fact (AddGroup.FG ℤ) := ⟨(SerreFiniteGeneration.fg_iff_moduleFinite).2 inferInstance⟩

theorem sffcMap_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {x : X} {y : Y}
    (h : f x = y) (N : Type*) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := N) f h = HomotopyGroup.map f h := by
  funext a
  induction a using Quotient.inductionOn with | h p => exact rfl

/-- **Hurewicz bijectivity.** -/
theorem bijective_map_of_isIso_homology (k : ℕ) {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (g : C(A, B)) {a : A} {b : B} (hg : g a = b)
    (hA : ∀ j < k + 2, Subsingleton (HomotopyGroup (Fin j) A a))
    (hB : ∀ j < k + 2, Subsingleton (HomotopyGroup (Fin j) B b))
    (hH : IsIso (HomologicalComplex.homologyMap
      ((TauCeti.singularChains ℤ).map (TopCat.ofHom g)) (k + 2))) :
    Function.Bijective (HomotopyGroup.map (N := Fin (k + 2)) g hg) := by
  let eA := HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv (n := k) hA
  let eB := HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv (n := k) hB
  have hHb := (ConcreteCategory.isIso_iff_bijective _).1 hH
  have hnat := HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv_naturality hA hB g hg
  have hfac : HomotopyGroup.map (N := Fin (k + 2)) g hg =
      fun α => Additive.toMul (eB.symm (HomologicalComplex.homologyMap
        ((TauCeti.singularChains ℤ).map (TopCat.ofHom g)) (k + 2) (eA (Additive.ofMul α)))) := by
    funext α
    change _ = Additive.toMul (eB.symm (HomologicalComplex.homologyMap
        ((TauCeti.singularChains ℤ).map (TopCat.ofHom g)) (k + 2) (eA (Additive.ofMul α))))
    rw [hnat (Additive.ofMul α), AddEquiv.symm_apply_apply]
    rfl
  rw [hfac]
  exact Additive.toMul.bijective.comp (eB.symm.bijective.comp (hHb.comp (eA.bijective.comp Additive.ofMul.bijective)))

/-- A space whose `π_{k+2}` is the subsingleton when all lower groups and `H_{k+2}` vanish. -/
theorem subsingleton_pi_of_homology (k : ℕ) {A : Type} [TopologicalSpace A] {a : A}
    (hA : ∀ j < k + 2, Subsingleton (HomotopyGroup (Fin j) A a))
    (hH : Subsingleton (((TauCeti.singularChains ℤ).obj (TopCat.of A)).homology (k + 2))) :
    Subsingleton (HomotopyGroup (Fin (k + 2)) A a) := by
  have e := HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv (n := k) hA
  have : Subsingleton (Additive (HomotopyGroup (Fin (k + 2)) A a)) := e.injective.subsingleton
  exact Additive.ofMul.injective.subsingleton


/-- A path-connected space with trivial `π₁` at one point is simply connected. -/
theorem simplyConnected_of {Z : Type} [TopologicalSpace Z] [PathConnectedSpace Z] (z : Z)
    (h : Subsingleton (HomotopyGroup (Fin 1) Z z)) : SimplyConnectedSpace Z := by
  have hA : Subsingleton (FundamentalGroup Z z) :=
    (HomotopyGroup.pi1EquivFundamentalGroup (X := Z) (x := z)).symm.subsingleton
  have hE : Subsingleton (FundamentalGroupoid.mk z ⟶ FundamentalGroupoid.mk z) :=
    (End.homEquiv (X := FundamentalGroupoid.mk z)).symm.subsingleton
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨inferInstance, fun x γ => ?_⟩
  let d : FundamentalGroupoid.mk z ⟶ FundamentalGroupoid.mk x :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath z x)
  have h1 : d ≫ (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x) ≫
      inv d = 𝟙 (FundamentalGroupoid.mk z) := hE.elim _ _
  have h2 : @Eq (FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x)
      (Path.Homotopic.Quotient.mk γ) (𝟙 (FundamentalGroupoid.mk x)) := by
    rw [← cancel_epi d, ← cancel_mono (inv d)]
    simpa using h1
  exact Quotient.exact h2

/-- The constant section `X → M_f` is a homotopy equivalence. -/
def constHomotopyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    ContinuousMap.HomotopyEquiv X (mappingPath f) where
  toFun := mappingPathConst f
  invFun := mappingPathPr f
  left_inv := by rw [mappingPathPr_comp_const]
  right_inv := ⟨mappingPathConstPrHomotopy f⟩

theorem pi0_subsingleton {A : Type} [TopologicalSpace A] [PathConnectedSpace A] (a : A) :
    Subsingleton (HomotopyGroup (Fin 0) A a) :=
  (HomotopyGroup.pi0EquivZerothHomotopy).injective.subsingleton

section Main

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X] [PathConnectedSpace Y]
  (f : C(X, Y)) (hX1 : ∀ x : X, Subsingleton (HomotopyGroup (Fin 1) X x))
  (hY1 : ∀ y : Y, Subsingleton (HomotopyGroup (Fin 1) Y y))
  (hH : ∀ n, IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℤ ℤ) n))

/-- The endpoint fibration in `TopCat`. -/
abbrev endP : TopCat.of (mappingPath f) ⟶ TopCat.of Y := TopCat.ofHom (endpointMap f)

instance : Fibration (TopCat.toSSet.map (endP f)) :=
  isKanFibration_toSSet_map (endP f) (isSerreFibration_endpointMap f)

include hH in
theorem isIso_homology_endP (n : ℕ) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map (endP f)) (ModuleCat.of ℤ ℤ) n) := by
  have hc : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence
      (TopCat.ofHom (mappingPathConst f) : TopCat.of X ⟶ TopCat.of (mappingPath f)).hom :=
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homotopyEquiv (constHomotopyEquiv f)
  have hHc : IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (mappingPathConst f) :
      TopCat.of X ⟶ TopCat.of (mappingPath f))) (ModuleCat.of ℤ ℤ) n) :=
    Connectivity.isIso_homologyMap_of_kanW _ _ ((StableAdams.GammaSpaceHomotopyTheory.kanW_sing_iff _).2 hc) n
  have hcomp : (TopCat.ofHom (mappingPathConst f) : TopCat.of X ⟶ TopCat.of (mappingPath f)) ≫ endP f =
      TopCat.ofHom f := by
    ext z; rfl
  have := hH n
  rw [← hcomp, Functor.map_comp, SSet.homologyMap_comp] at this
  exact IsIso.of_isIso_comp_left (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (mappingPathConst f) :
      TopCat.of X ⟶ TopCat.of (mappingPath f))) (ModuleCat.of ℤ ℤ) n) _

include hH in
theorem bijective_Hmap_endP (n : ℕ) : Function.Bijective ((serreProj ℤ (endP f)).Hmap n) := by
  have hM := (ConcreteCategory.isIso_iff_bijective _).1 (isIso_homology_endP f hH n)
  have : ⇑((serreProj ℤ (endP f)).Hmap n) = (abutmentEquiv ℤ (TopCat.of Y) n).symm ∘
      (SSet.homologyMap (TopCat.toSSet.map (endP f)) (ModuleCat.of ℤ ℤ) n).hom ∘
        (abutmentEquiv ℤ (TopCat.of (mappingPath f)) n) := by
    funext h
    simp only [Function.comp_apply]
    rw [← abutmentEquiv_serreProj, LinearEquiv.symm_apply_apply]
  rw [this]
  exact (abutmentEquiv ℤ _ n).symm.bijective.comp (hM.comp (abutmentEquiv ℤ _ n).bijective)

include hX1 hY1 hH in
/-- **The homotopy fibre is acyclic.** -/
theorem fibre_acyclic (y₀ : Y) (m : ℕ) (hm : 0 < m) :
    Subsingleton (singH ℤ (fiberTop (endP f) y₀) m) := by
  have : SimplyConnectedSpace Y := simplyConnected_of y₀ (hY1 y₀)
  have : PathConnectedSpace (fiberTop (endP f) y₀) := (mappingPathFiber_simple f hX1 hY1 y₀).1
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    exact fibre_homology_subsingleton ℤ (endP f) y₀ m hm (fun i hi hi' => ih i hi' hi)
      (bijective_Hmap_endP f hH m).1 (bijective_Hmap_endP f hH (m + 1)).2

include hX1 hY1 hH in
/-- **`p_*` is onto on `π₂`** (Hurewicz in degree two on the simply connected ends). -/
theorem surjective_pi2_endP (y₀ : Y) (e : fiber (endpointMap f) y₀) :
    Function.Surjective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin 2) (endpointMap f) (fiber_spec e)) := by
  have : PathConnectedSpace (mappingPath f) := pathConnectedSpace_mappingPath f
  rw [sffcMap_eq]
  refine (bijective_map_of_isIso_homology 0 (endpointMap f) (fiber_spec e) (fun j hj => ?_) (fun j hj => ?_)
    (isIso_homology_endP f hH 2)).2
  · rcases j with _ | _ | j
    · exact pi0_subsingleton _
    · exact subsingleton_pi1_mappingPath f hX1 e.1
    · omega
  · rcases j with _ | _ | j
    · exact pi0_subsingleton _
    · exact hY1 y₀
    · omega

include hX1 hY1 hH in
/-- **The homotopy fibre is weakly contractible.** -/
theorem fibre_pi_subsingleton (y₀ : Y) :
    ∀ (j : ℕ) (e : fiber (endpointMap f) y₀), Subsingleton (HomotopyGroup (Fin j) (fiber (endpointMap f) y₀) e) := by
  have hFc : PathConnectedSpace (fiber (endpointMap f) y₀) := (mappingPathFiber_simple f hX1 hY1 y₀).1
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro e
    rcases j with _ | _ | k
    · exact pi0_subsingleton e
    · -- `π₁ F` is the image of the boundary, killed by surjectivity of `p_*` on `π₂`
      obtain ⟨-, h2, h3, -, -⟩ := mappingPath_homotopy_sequence f y₀ e
      have hsurjB : Function.Surjective (fibBoundary (isSerreFibration_endpointMap f) e 1) := by
        intro c
        have hc : c ∈ StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin 1) (fiberIncl (endpointMap f) y₀)
            (rfl : fiberIncl (endpointMap f) y₀ e = e.1) ⁻¹'
              {(⟦GenLoop.const⟧ : HomotopyGroup (Fin 1) (mappingPath f) e.1)} :=
          (subsingleton_pi1_mappingPath f hX1 e.1).elim _ _
        rw [← h3 1] at hc
        exact hc
      have htriv : ∀ g, fibBoundary (isSerreFibration_endpointMap f) e 1 g =
          (⟦GenLoop.const⟧ : HomotopyGroup (Fin 1) (fiber (endpointMap f) y₀) e) := by
        intro g
        have hg : g ∈ Set.range (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (1 + 1)) (endpointMap f) (fiber_spec e)) :=
          surjective_pi2_endP f hX1 hY1 hH y₀ e g
        rw [h2 1] at hg
        exact hg
      refine ⟨fun a b => ?_⟩
      obtain ⟨g, rfl⟩ := hsurjB a
      obtain ⟨g', rfl⟩ := hsurjB b
      rw [htriv, htriv]
    · -- Hurewicz
      have hA : ∀ i < k + 2, Subsingleton (HomotopyGroup (Fin i) (fiber (endpointMap f) y₀) e) :=
        fun i hi => ih i hi e
      have hS : Subsingleton (singH ℤ (fiberTop (endP f) y₀) (k + 2)) := fibre_acyclic f hX1 hY1 hH y₀ (k + 2) (by omega)
      have hM : Subsingleton (mathlibH ℤ (fiberTop (endP f) y₀) (k + 2)) :=
        (abutmentEquiv ℤ (fiberTop (endP f) y₀) (k + 2)).symm.injective.subsingleton
      exact subsingleton_pi_of_homology k hA hM

include hX1 hY1 hH in
/-- **`p_*` is bijective on every homotopy group.** -/
theorem bijective_pi_endP (y₀ : Y) (e : fiber (endpointMap f) y₀) (j : ℕ) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) (endpointMap f) (fiber_spec e)) := by
  have : PathConnectedSpace (mappingPath f) := pathConnectedSpace_mappingPath f
  obtain ⟨h1, h2, -, -, -⟩ := mappingPath_homotopy_sequence f y₀ e
  have hF := fibre_pi_subsingleton f hX1 hY1 hH y₀
  rcases j with _ | n
  · have := pi0_subsingleton e.1
    have := pi0_subsingleton y₀
    refine ⟨fun a b _ => Subsingleton.elim a b, fun c => ⟨⟦GenLoop.const⟧, Subsingleton.elim _ _⟩⟩
  · refine ⟨?_, ?_⟩
    · rw [sffcMap_eq]
      change Function.Injective (HomotopyGroup.mapHom (N := Fin (n + 1)) (endpointMap f) (fiber_spec e))
      rw [injective_iff_map_eq_one]
      intro a ha
      have hmem : a ∈ StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (n + 1)) (endpointMap f) (fiber_spec e) ⁻¹'
          {(⟦GenLoop.const⟧ : HomotopyGroup (Fin (n + 1)) Y y₀)} := by
        change StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map _ _ a = _
        rw [sffcMap_eq, HomotopyGroup.mk_const_eq_one]
        exact ha
      rw [← h1 (n + 1)] at hmem
      obtain ⟨b, rfl⟩ := hmem
      have := hF (n + 1) e
      rw [Subsingleton.elim b 1, sffcMap_eq, ← HomotopyGroup.mapHom_apply, map_one]
      rfl
    · intro c
      have hc : c ∈ fibBoundary (isSerreFibration_endpointMap f) e n ⁻¹'
          {(⟦GenLoop.const⟧ : HomotopyGroup (Fin n) (fiber (endpointMap f) y₀) e)} :=
        (hF n e).elim _ _
      rw [← h2 n] at hc
      exact hc

end Main

/-- **The homology Whitehead theorem for simply connected spaces.** -/
theorem bijective_homotopyGroupMap_of_homology {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y] (f : C(X, Y))
    (hX1 : ∀ x : X, Subsingleton (HomotopyGroup (Fin 1) X x))
    (hY1 : ∀ y : Y, Subsingleton (HomotopyGroup (Fin 1) Y y))
    (hH : ∀ n, IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℤ ℤ) n))
    (n : ℕ) (x : X) : Function.Bijective (HomotopyGroup.map (N := Fin n) f (rfl : f x = f x)) := by
  let e : fiber (endpointMap f) (f x) := ⟨mappingPathConst f x, rfl⟩
  have hc := (isCubicalWeakEquivalence_mappingPathConst f).2.2 n x
  have hp := bijective_pi_endP f hX1 hY1 hH (f x) e n
  have hcomp := homotopyGroupMap_comp (endpointMap f) (mappingPathConst f) n x
  rw [← sffcMap_eq]
  change Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) ((endpointMap f).comp (mappingPathConst f))
    (rfl : ((endpointMap f).comp (mappingPathConst f)) x = ((endpointMap f).comp (mappingPathConst f)) x))
  rw [hcomp]
  exact hp.comp hc

end StableAdams.ConnectiveComplexKTheory.HZ.Whitehead

namespace StableAdams.ConnectiveComplexKTheory.HZ.Whitehead

/-- **The homology Whitehead theorem, arbitrary based form.** -/
theorem bijective_homotopyGroupMap_of_homology' {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y] (f : C(X, Y))
    (hX1 : ∀ x : X, Subsingleton (HomotopyGroup (Fin 1) X x))
    (hY1 : ∀ y : Y, Subsingleton (HomotopyGroup (Fin 1) Y y))
    (hH : ∀ n, IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℤ ℤ) n))
    (n : ℕ) {x : X} {y : Y} (hf : f x = y) : Function.Bijective (HomotopyGroup.map (N := Fin n) f hf) := by
  subst hf
  exact bijective_homotopyGroupMap_of_homology f hX1 hY1 hH n x

end StableAdams.ConnectiveComplexKTheory.HZ.Whitehead
