module

public import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.MapHom
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Isomorphisms of homotopy groups from deformations, and the pair five lemma

Generic supporting results on the public cube model:

* `homotopyGroup_map_eq_of_homotopyRel`: based maps homotopic relative to the basepoint induce
  the same map on every `π_N`;
* `homotopyGroup_map_bijective_of_deformation`: an embedding `f : X → Y` whose image is a
  deformation retract of `Y` relative to the image (`H₀ = id`, `H₁ ∈ range f`, `H₁` fixes the
  image, `H_t` fixes the basepoint) induces bijections on all `π_N`;
* `relMapHom_bijective_of_five`: the five lemma for the pair sequence: a based map of pairs is
  bijective on `π_rel (n + 2)` when it is bijective on `π_(n+2)` of the ambient spaces, injective
  on `π_(n+1)` of the ambient spaces, surjective on `π_(n+2)` of the subspaces and bijective on
  `π_(n+1)` of the subspaces.
-/

open scoped unitInterval Topology Topology.Homotopy

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.TwoCellRelativeExcision

open StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup

section Abs

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y} {N : Type*}

/-- Homotopic maps relative to the basepoint induce the same map on homotopy classes. -/
theorem homotopyGroup_map_eq_of_homotopyRel {f g : C(X, Y)} (hf : f x = y) (hg : g x = y)
    (H : ContinuousMap.HomotopyRel f g {x}) (a : HomotopyGroup N X x) :
    HomotopyGroup.map f hf a = HomotopyGroup.map g hg a := by
  induction a using Quotient.inductionOn with
  | h p =>
    rw [HomotopyGroup.map_mk, HomotopyGroup.map_mk]
    apply Quotient.sound
    refine ⟨{ toHomotopy := H.toHomotopy.compContinuousMap p.1, prop' := ?_ }⟩
    intro t z hz
    change H (t, p z) = f (p z)
    rw [_root_.GenLoop.boundary p z hz]
    exact H.eq_fst t rfl

/-- **Deformation retracts.** An embedding onto a deformation retract (relative to the image)
induces bijections on all homotopy groups. -/
theorem homotopyGroup_map_bijective_of_deformation {f : C(X, Y)} (hemb : Topology.IsEmbedding f)
    (hf : f x = y) (H : C(Y × I, Y)) (h0 : ∀ z, H (z, 0) = z) (h1 : ∀ z, H (z, 1) ∈ Set.range f)
    (hfix : ∀ x', H (f x', 1) = f x') (hbase : ∀ t, H (y, t) = y) :
    Function.Bijective (HomotopyGroup.map (N := N) f hf) := by
  let e := hemb.toHomeomorph
  let ρ : C(Y, Set.range f) := ⟨fun z => ⟨H (z, 1), h1 z⟩,
    (H.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  let r : C(Y, X) := (⟨e.symm, e.symm.continuous⟩ : C(Set.range f, X)).comp ρ
  have hfr : ∀ z, f (r z) = H (z, 1) := by
    intro z
    have := congrArg Subtype.val (e.apply_symm_apply (ρ z))
    exact this
  have hrf : r.comp f = ContinuousMap.id X := by
    ext x'
    apply hemb.injective
    change f (r (f x')) = f x'
    rw [hfr, hfix]
  have hr : r y = x := by
    apply hemb.injective
    rw [hfr, hbase, hf]
  -- the homotopy `f ∘ r ≃ id` relative to `y`
  let G : ContinuousMap.HomotopyRel (f.comp r) (ContinuousMap.id Y) {y} :=
    { toFun := fun p => H (p.2, σ p.1)
      continuous_toFun := H.continuous.comp (continuous_snd.prodMk
        (unitInterval.continuous_symm.comp continuous_fst))
      map_zero_left := fun z => by
        change H (z, σ 0) = f (r z)
        rw [unitInterval.symm_zero, hfr]
      map_one_left := fun z => by
        change H (z, σ 1) = z
        rw [unitInterval.symm_one, h0]
      prop' := fun t z hz => by
        rw [Set.mem_singleton_iff.1 hz]
        change H (y, σ t) = f (r y)
        rw [hbase, hr, hf] }
  have hfry : (f.comp r) y = y := by rw [ContinuousMap.comp_apply, hr, hf]
  refine ⟨fun a b hab => ?_, fun b => ⟨HomotopyGroup.map r hr b, ?_⟩⟩
  · have ha := HomotopyGroup.map_map_of_comp_eq_id (N := N) r f hf hr hrf a
    have hb := HomotopyGroup.map_map_of_comp_eq_id (N := N) r f hf hr hrf b
    rw [← ha, ← hb, hab]
  · rw [HomotopyGroup.map_comp_apply]
    exact (homotopyGroup_map_eq_of_homotopyRel _ rfl G b).trans (HomotopyGroup.map_id_apply b)

end Abs

section Five

variable {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Set X} {B : Set Y} {a : A} {b : B}

/-- **The five lemma for the pair sequence.** -/
theorem relMapHom_bijective_of_five (n : ℕ) (g : BasedPairMap A B a b)
    (hX2 : Function.Bijective (HomotopyGroup.mapHom (N := Fin (n + 2)) g.toContinuousMap
      g.map_basepoint'))
    (hX1 : Function.Injective (HomotopyGroup.mapHom (N := Fin (n + 1)) g.toContinuousMap
      g.map_basepoint'))
    (hA2 : Function.Surjective (HomotopyGroup.mapHom (N := Fin (n + 2)) g.subspaceMap
      g.subspaceMap_basepoint))
    (hA1 : Function.Bijective (HomotopyGroup.mapHom (N := Fin (n + 1)) g.subspaceMap
      g.subspaceMap_basepoint)) :
    Function.Bijective (RelHomotopyGroup.mapHom n g) := by
  set m := RelHomotopyGroup.mapHom n g
  set gX2 := HomotopyGroup.mapHom (N := Fin (n + 2)) g.toContinuousMap g.map_basepoint'
  set gX1 := HomotopyGroup.mapHom (N := Fin (n + 1)) g.toContinuousMap g.map_basepoint'
  set gA2 := HomotopyGroup.mapHom (N := Fin (n + 2)) g.subspaceMap g.subspaceMap_basepoint
  set gA1 := HomotopyGroup.mapHom (N := Fin (n + 1)) g.subspaceMap g.subspaceMap_basepoint
  have sqj : ∀ z, m (RelHomotopyGroup.jStarHom n X A a z) =
      RelHomotopyGroup.jStarHom n Y B b (gX2 z) := fun z =>
    DFunLike.congr_fun (RelHomotopyGroup.mapHom_comp_jStarHom n g) z
  have sqb : ∀ z, RelHomotopyGroup.bdHom n Y B b (m z) =
      gA1 (RelHomotopyGroup.bdHom n X A a z) := fun z =>
    DFunLike.congr_fun (RelHomotopyGroup.bdHom_comp_mapHom n g) z
  have sqi1 : ∀ z, gX1 (RelHomotopyGroup.iStarHom n X A a z) =
      RelHomotopyGroup.iStarHom n Y B b (gA1 z) := fun z =>
    DFunLike.congr_fun (RelHomotopyGroup.mapHom_comp_iStarHom n g) z
  have sqi2 : ∀ z, gX2 (RelHomotopyGroup.iStarHom (n + 1) X A a z) =
      RelHomotopyGroup.iStarHom (n + 1) Y B b (gA2 z) := fun z =>
    DFunLike.congr_fun (RelHomotopyGroup.mapHom_comp_iStarHom (n + 1) g) z
  have eij := RelHomotopyGroup.mulExact_iStarHom_jStarHom n X A a
  have ejb := RelHomotopyGroup.mulExact_jStarHom_bdHom n X A a
  have ebi := RelHomotopyGroup.mulExact_bdHom_iStarHom n X A a
  have eij' := RelHomotopyGroup.mulExact_iStarHom_jStarHom n Y B b
  have ejb' := RelHomotopyGroup.mulExact_jStarHom_bdHom n Y B b
  have ebi' := RelHomotopyGroup.mulExact_bdHom_iStarHom n Y B b
  constructor
  · rw [injective_iff_map_eq_one]
    intro x hx
    have h1 : RelHomotopyGroup.bdHom n X A a x = 1 := by
      apply hA1.1
      rw [← sqb, hx, map_one, map_one]
    obtain ⟨z, rfl⟩ := (ejb x).1 h1
    have h2 : RelHomotopyGroup.jStarHom n Y B b (gX2 z) = 1 := by rw [← sqj, hx]
    obtain ⟨w', hw'⟩ := (eij' _).1 h2
    obtain ⟨w, rfl⟩ := hA2 w'
    have h3 : z = RelHomotopyGroup.iStarHom (n + 1) X A a w := by
      apply hX2.1
      rw [sqi2, hw']
    rw [h3]
    exact (eij _).2 ⟨w, rfl⟩
  · intro x'
    obtain ⟨w, hw⟩ := hA1.2 (RelHomotopyGroup.bdHom n Y B b x')
    have h1 : RelHomotopyGroup.iStarHom n X A a w = 1 := by
      apply hX1
      rw [sqi1, hw, map_one]
      exact (ebi' _).2 ⟨x', rfl⟩
    obtain ⟨x, hx⟩ := (ebi w).1 h1
    have h2 : RelHomotopyGroup.bdHom n Y B b (x' * (m x)⁻¹) = 1 := by
      rw [map_mul, map_inv, sqb, hx, hw, mul_inv_cancel]
    obtain ⟨y', hy'⟩ := (ejb' _).1 h2
    obtain ⟨z, rfl⟩ := hX2.2 y'
    refine ⟨RelHomotopyGroup.jStarHom n X A a z * x, ?_⟩
    rw [map_mul, sqj, hy', inv_mul_cancel_right]

end Five

end StableAdams.GammaSpaceHomotopyTheory.TwoCellRelativeExcision
