module

public import Mathlib.Algebra.Category.Grp.Colimits
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
public import StableAdams.Topology.Homotopy.HomotopyGroup.LoopMapWeakEquivalence
public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.LevelZeroAdjoint
import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.OmegaSpectrum
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Stable classes of level-zero components

For a spectrum `E`, **`zeroClass E a`** is the stable class in `π₀^{seq}(E)` of a component `a ∈ π₀(|E₀|)`: the colimit
leg at level `2` of the actual double suspension `suspMap 1 1 (suspMap 0 0 a)`. **`stableHomotopyGroupMap_zeroClass`**: it is natural
in maps of spectra.

* `suspMap_zero_pt0`: `suspMap 0 0` is the `π₀` part of the realized adjoint, so it is bijective when that adjoint is
  weak (`bijective_suspMap_zero_of_weak`), and **`bijective_suspMap_HM_all`**: every actual suspension map of `HM` is
  bijective;
* **`vertexClass M m`**, the stable class of the vertex `m` of `HM₀`; **`bijective_vertexClass`**: `M ≃ π₀^{seq}(HM)`
  (the zeroth-space identification);
* `stableHomotopyGroupMap_nablaMap_vertex`: a map of Γ-spaces sends the stable class of a vertex of
  level `0` to the stable class of its image.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial

namespace StableAdams.ConnectiveComplexKTheory.HZ

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum PtSSet

/-- **The stable class of a level-zero component.** -/
def zeroClass (E : Spectrum.{0}) (a : HomotopyGroup (Fin 0) (SSet.toTop.obj (toSSet.obj (E.E 0))) (E.rb 0)) :
    E.stableHomotopyGroup 0 :=
  (colimit.ι (E.stableDiagram 0) 0).hom (Additive.ofMul (E.suspMap 1 1 (E.suspMap 0 0 a)))

theorem suspMap_naturality {E E' : Spectrum.{0}} (f : E ⟶ E') (n r : ℕ)
    (a : HomotopyGroup (Fin r) (SSet.toTop.obj (toSSet.obj (E.E n))) (E.rb n)) :
    E'.suspMap n r (basedHomotopyGroupMap (realMap f n).f (realMap f n).map_pt a) =
      basedHomotopyGroupMap (realMap f (n + 1)).f (realMap f (n + 1)).map_pt (E.suspMap n r a) := by
  induction a using Quotient.inductionOn with
  | h p => exact congrArg (Quotient.mk _) (suspLoop_naturality f n r p)

/-- **Naturality of the stable class of a component.** -/
theorem stableHomotopyGroupMap_zeroClass {E E' : Spectrum.{0}} (f : E ⟶ E')
    (a : HomotopyGroup (Fin 0) (SSet.toTop.obj (toSSet.obj (E.E 0))) (E.rb 0)) :
    (stableHomotopyGroupMap f 0).hom (zeroClass E a) =
      zeroClass E' (basedHomotopyGroupMap (realMap f 0).f (realMap f 0).map_pt a) := by
  have h := congrArg (fun φ => AddCommGrpCat.Hom.hom φ (Additive.ofMul (E.suspMap 1 1 (E.suspMap 0 0 a))))
    (ι_colimMap (stableDiagramMap f 0) 0)
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp] at h
  refine h.trans ?_
  change (colimit.ι (E'.stableDiagram 0) 0).hom (Additive.ofMul (basedHomotopyGroupMap (realMap f 2).f
    (realMap f 2).map_pt (E.suspMap 1 1 (E.suspMap 0 0 a)))) = _
  unfold zeroClass
  rw [suspMap_naturality]
  exact congrArg (fun z => (colimit.ι (E'.stableDiagram 0) 0).hom (Additive.ofMul z))
    (suspMap_naturality f 1 1 (E.suspMap 0 0 a)).symm

/-- A point as a class in `π₀`. -/
def pt0 {X : Type} [TopologicalSpace X] {x₀ : X} (v : X) : HomotopyGroup (Fin 0) X x₀ :=
  Quotient.mk _ ⟨ContinuousMap.const _ v, fun _ ⟨i, _⟩ => i.elim0⟩

theorem based_pt0 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (g : C(X, Y)) {x₀ : X} {y₀ : Y}
    (hg : g x₀ = y₀) (v : X) : basedHomotopyGroupMap g hg (pt0 (x₀ := x₀) v) = pt0 (g v) :=
  congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun _ => rfl))

theorem pt0_surjective {X : Type} [TopologicalSpace X] {x₀ : X} :
    Function.Surjective (pt0 (X := X) (x₀ := x₀)) := by
  intro a
  induction a using Quotient.inductionOn with
  | h p => exact ⟨p (fun i => i.elim0), congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun y =>
      congrArg p.1 (Subsingleton.elim _ _)))⟩

/-- **`suspMap 0 0` is the `π₀` part of the realized adjoint, through the loop–`π₁` identification.** -/
theorem suspMap_zero_pt0 (E : Spectrum.{0}) (v : SSet.toTop.obj (toSSet.obj (E.E 0))) :
    E.suspMap 0 0 (pt0 v) = RelativeCategoryHammocks.LoopWeak.unitFinEquiv _ (RelativeCategoryHammocks.LoopWeak.pathComponentsEquiv _
      (ZerothHomotopy.mk (E.realAdjoint 0 v))) := by
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  apply ContinuousMap.ext
  intro y
  rfl

/-- **For a realized adjoint that is weak at level zero, `suspMap 0 0` is bijective.** -/
theorem bijective_suspMap_zero_of_weak (E : Spectrum.{0}) (h : IsWeakHomotopyEquivalence (E.realAdjoint 0)) :
    Function.Bijective (E.suspMap 0 0) := by
  have e : E.suspMap 0 0 = (RelativeCategoryHammocks.LoopWeak.unitFinEquiv _ ∘ RelativeCategoryHammocks.LoopWeak.pathComponentsEquiv _) ∘
      zerothMap (E.realAdjoint 0) ∘ HomotopyGroup.pi0EquivZerothHomotopy := by
    funext a
    obtain ⟨v, rfl⟩ := pt0_surjective a
    rw [suspMap_zero_pt0]
    rfl
  rw [e]
  exact ((RelativeCategoryHammocks.LoopWeak.unitFinEquiv _).bijective.comp (RelativeCategoryHammocks.LoopWeak.pathComponentsEquiv _).bijective).comp
    (h.1.comp HomotopyGroup.pi0EquivZerothHomotopy.bijective)

/-- **Every actual suspension map of `HM` is bijective**, including `π₀(|HM₀|) → π₁(|HM₁|)`. -/
theorem bijective_suspMap_HM_all (M : Type) [AddCommGroup M] (n r : ℕ) :
    Function.Bijective ((MonoidGamma.gammaSpace M).nabla.suspMap n r) := by
  by_cases h : n = 0 ∧ r = 0
  · obtain ⟨rfl, rfl⟩ := h
    exact bijective_suspMap_zero_of_weak _ isWeakHomotopyEquivalence_realAdjoint_HM_zero
  · exact bijective_suspMap_HM M n r (by tauto)

/-- `zeroClass` is bijective for an `Ω`-type spectrum with bijective low transitions. -/
theorem bijective_zeroClass (E : Spectrum.{0}) (h0 : Function.Bijective (E.suspMap 0 0))
    (h1 : Function.Bijective (E.suspMap 1 1)) (hι : Function.Bijective (colimit.ι (E.stableDiagram 0) 0)) :
    Function.Bijective (zeroClass E) :=
  hι.comp (Additive.ofMul.bijective.comp (h1.comp h0))

/-- **The stable class of the vertex `m` of `HM₀`.** -/
def vertexClass (M : Type) [AddCommGroup M] (m : M) : (MonoidGamma.gammaSpace M).nabla.stableHomotopyGroup 0 :=
  zeroClass _ (pt0 (RealizationPiZero.vertex (K := toSSet.obj ((MonoidGamma.gammaSpace M).nabla.E 0)) (vtxM m)))

/-- **Naturality of vertex classes under maps of Γ-spaces.** -/
theorem stableHomotopyGroupMap_nablaMap_vertex {B B' : GammaSpace.{0}} (φ : B ⟶ B')
    (v : (toSSet.obj (B.nablaLevel 0)) _⦋0⦌) :
    (stableHomotopyGroupMap (GammaSpace.nablaMap φ) 0).hom (zeroClass B.nabla (pt0 (RealizationPiZero.vertex v))) =
      zeroClass B'.nabla (pt0 (RealizationPiZero.vertex ((GammaSpace.nablaLevelMap φ 0).app _ v))) := by
  rw [stableHomotopyGroupMap_zeroClass]
  exact congrArg (zeroClass B'.nabla) ((based_pt0 _ _ _).trans
    (congrArg pt0 (RealizationPiZero.vertex_naturality (toSSet.map (GammaSpace.nablaLevelMap φ 0)) v).symm))

theorem pi0Equiv_pt0 {X : Type} [TopologicalSpace X] {x₀ : X} (v : X) :
    HomotopyGroup.pi0EquivZerothHomotopy (pt0 (x₀ := x₀) v) = ZerothHomotopy.mk v := rfl

/-- The vertices of `HM₀` are its components: every edge is constant (`S⁰` is constant). -/
theorem eq_of_eqvGen_level_zero (M : Type) [AddCommGroup M]
    {x y : (toSSet.obj ((MonoidGamma.gammaSpace M).nabla.E 0)) _⦋0⦌}
    (h : Relation.EqvGen SSet.π₀Rel x y) : x = y := by
  induction h with
  | rel x y hr =>
    obtain ⟨e⟩ := hr
    have h1 : x = MonoidGamma.push (𝟙 _) (e.edge : MonoidGamma.Vec M ((sphere 0).obj (op ⦋1⦌))) := e.src_eq.symm
    have h2 : y = MonoidGamma.push (𝟙 _) (e.edge : MonoidGamma.Vec M ((sphere 0).obj (op ⦋1⦌))) := e.tgt_eq.symm
    exact h1.trans h2.symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **The vertex classes are a bijection `M ≃ π₀^{seq}(HM)`** (the conventional zeroth-space identification). -/
theorem bijective_vertexClass (M : Type) [AddCommGroup M] : Function.Bijective (vertexClass M) := by
  let K := toSSet.obj ((MonoidGamma.gammaSpace M).nabla.E 0)
  have hpt : Function.Bijective fun m : M =>
      (pt0 (x₀ := (MonoidGamma.gammaSpace M).nabla.rb 0) (RealizationPiZero.vertex (K := K) (vtxM m))) := by
    refine ⟨fun m m' h => ?_, fun a => ?_⟩
    · have h1 := congrArg HomotopyGroup.pi0EquivZerothHomotopy h
      rw [pi0Equiv_pt0, pi0Equiv_pt0] at h1
      have h1' : (piZeroRealizationEquiv K).symm (SSet.π₀.mk (vtxM m : K _⦋0⦌)) =
          (piZeroRealizationEquiv K).symm (SSet.π₀.mk (vtxM m' : K _⦋0⦌)) := h1
      have h2 := (piZeroRealizationEquiv K).symm.injective h1'
      have h3 := eq_of_eqvGen_level_zero M ((SSet.π₀.mk_eq_mk_iff _ _).1 h2)
      have h4 := congrArg (fun v : MonoidGamma.Vec M (FinPt.of 1) => v.1 1) h3
      exact h4
    · obtain ⟨p, rfl⟩ := pt0_surjective a
      obtain ⟨x, hx⟩ := RealizationPiZero.exists_joined_vertex p
      refine ⟨(x : MonoidGamma.Vec M (FinPt.of 1)).1 1, HomotopyGroup.pi0EquivZerothHomotopy.injective ?_⟩
      rw [pi0Equiv_pt0, pi0Equiv_pt0]
      have hv : vtxM ((x : MonoidGamma.Vec M (FinPt.of 1)).1 1) = x := vecOneExtM (X := (sphere 0).obj (op ⦋0⦌)) rfl rfl
      rw [hv]
      exact Quotient.sound (s := pathSetoid _) hx.symm
  exact (bijective_zeroClass _ (bijective_suspMap_HM_all M 0 0) (bijective_suspMap_HM_all M 1 1)
    (bijective_colimit_ι_HM M 0)).comp hpt

end StableAdams.ConnectiveComplexKTheory.HZ
