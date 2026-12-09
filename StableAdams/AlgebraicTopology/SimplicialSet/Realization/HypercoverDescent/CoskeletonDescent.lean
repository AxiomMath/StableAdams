module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HypercoverDescent.CoskeletonTower
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HypercoverDescent.CechNerve
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SmallSimplices.CechDescent
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.ProductCoproduct
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Hypercover descent

Let `ε : Y ⟶ const T` be a hypercovering by local-section maps (`Cosk.IsHypercover`).

* `singAug_comp`: `singAug (g ≫ ε') = diag Sing g ≫ singAug ε'`;
* `vtxMap`: the vertex map `cosk ε 0 ⟶ Č(ε₀)` to the concrete Čech nerve, a levelwise homeomorphism;
* **`isWeak_singAug_cosk`**: for every `k`, the singular augmentation of the `k`-coskeleton
  `diag Sing (cosk ε k) ⟶ Sing T` is a weak equivalence (bounded hypercover descent: Čech descent at
  `k = 0`, then the step lemma along the tower);
* `RealizationConnectivity`: the classical statement that a map of simplicial sets bijective in
  degrees `≤ N` induces bijections on `π₀` (for `N ≥ 1`) and on `π_{j+1}` for `j + 2 ≤ N` of
  realizations. It is not proved here: it is in no base, and is requested as
  `etale-realization-connectivity`;
* **`isWeak_singAug_of_hypercover`**: under `RealizationConnectivity`, `singAug ε` is a weak
  equivalence for every hypercovering by local-section maps (unbounded).
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial Set Topology

namespace StableAdams.EtaleHomotopyType

namespace HyperDescent

open StableAdams.SimplicialSpaceRealization StableAdams.GammaSpaceHomotopyTheory.Bisimplicial SingDescent Cosk ConcreteCech StepLemma

variable {Y : SimplexCategoryᵒᵖ ⥤ TopCat.{u}} {T : TopCat.{u}}
  (ε : Y ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T)

/-- **Composition of singular augmentations.** -/
lemma singAug_comp {Z : SimplexCategoryᵒᵖ ⥤ TopCat.{u}} (g : Y ⟶ Z)
    (ε' : Z ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T) :
    singAug (g ≫ ε') = diag.map (Functor.whiskerRight g TopCat.toSSet) ≫ singAug ε' := by
  ext k x
  change (TopCat.toSSet.map (g.app k ≫ ε'.app k)).app k x = _
  rw [Functor.map_comp]
  rfl

/-- The augmentation at level `0`, as a continuous map. -/
abbrev p0 : C(Lv Y 0, T) := (ε.app (op ⦋0⦌)).hom

/-- **The vertex map** to the concrete Čech nerve of `ε₀`. -/
def vtxMap : cosk ε 0 ⟶ cechObj (p0 ε) where
  app m := TopCat.ofHom ⟨fun y => ⟨fun i => y.1 ⟨0, SimplexCategory.const _ _ i⟩,
      fun _ => y.2.2 _ _⟩,
    Continuous.subtype_mk (show Continuous (fun y : Fam ε 0 m.unop.len =>
      fun i : Fin (m.unop.len + 1) => y.1 ⟨0, SimplexCategory.const _ _ i⟩) from
      continuous_pi fun _ => (continuous_apply _).comp continuous_subtype_val) _⟩
  naturality _ _ _ := rfl

/-- The augmentation of the concrete Čech nerve of `ε₀`. -/
abbrev cechHom : cechObj (p0 ε) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T := (cechAug (p0 ε)).hom

lemma vtxMap_aug : vtxMap ε ≫ cechHom ε = aug ε 0 := by
  ext m y
  rfl

/-- The inverse of the vertex map. -/
def vtxInvAmb {q : ℕ} (f : Lev (p0 ε) q) : Amb (Y := Y) 0 q := fun p =>
  match p with
  | ⟨⟨0, _⟩, θ⟩ => f.1 (θ.toOrderHom 0)

lemma vtxInvAmb_mem {q : ℕ} (f : Lev (p0 ε) q) : vtxInvAmb ε f ∈ Fam ε 0 q := by
  refine ⟨fun j j' α θ => ?_, fun θ θ' => ?_⟩
  · obtain ⟨j, hj⟩ := j
    obtain ⟨j', hj'⟩ := j'
    obtain rfl : j = 0 := by omega
    obtain rfl : j' = 0 := by omega
    have hα : α = 𝟙 _ := Subsingleton.elim _ _
    subst hα
    change Y.map (𝟙 _).op (f.1 (θ.toOrderHom 0)) = f.1 ((𝟙 _ ≫ θ).toOrderHom 0)
    rw [op_id, CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  · exact lev_eq (p0 ε) f.2 _ _

/-- **The vertex map is a levelwise homeomorphism.** -/
def vtxHomeo (q : ℕ) : (cosk ε 0).obj (op ⦋q⦌) ≃ₜ (cechObj (p0 ε)).obj (op ⦋q⦌) where
  toFun := (vtxMap ε).app _
  invFun f := ⟨vtxInvAmb ε f, vtxInvAmb_mem ε f⟩
  left_inv y := by
    apply Subtype.ext
    funext p
    obtain ⟨⟨j, h⟩, θ⟩ := p
    obtain rfl : j = 0 := by omega
    have e : SimplexCategory.const ⦋0⦌ ⦋q⦌ (θ.toOrderHom 0) = θ := by
      ext x : 3
      obtain rfl : x = 0 := Subsingleton.elim _ _
      rfl
    show y.1 ⟨⟨0, h⟩, SimplexCategory.const _ _ (θ.toOrderHom 0)⟩ = y.1 ⟨⟨0, h⟩, θ⟩
    rw [e]
  right_inv f := rfl
  continuous_toFun := ((vtxMap ε).app _).hom.continuous
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun p => ?_) _
    obtain ⟨⟨j, h⟩, θ⟩ := p
    obtain rfl : j = 0 := by omega
    exact (continuous_apply _).comp continuous_subtype_val

/-- Levelwise homeomorphisms induce isomorphisms on `diag Sing`. -/
lemma isWeak_diag_of_homeo {Z Z' : SimplexCategoryᵒᵖ ⥤ TopCat.{u}} (g : Z ⟶ Z')
    (hg' : ∀ q : ℕ, ∃ e : Z.obj (op ⦋q⦌) ≃ₜ Z'.obj (op ⦋q⦌), ⇑e = g.app _) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (diag.map (Functor.whiskerRight g TopCat.toSSet)) := by
  have : IsIso (diag.map (Functor.whiskerRight g TopCat.toSSet)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    induction n using Opposite.rec with | op n => ?_
    obtain ⟨q⟩ := n
    obtain ⟨e, he⟩ := hg' q
    rw [isIso_iff_bijective]
    change Function.Bijective ((TopCat.toSSet.map (g.app (op ⦋q⦌))).app (op ⦋q⦌))
    have : TopCat.toSSet.map (g.app (op ⦋q⦌)) = TopCat.toSSet.map (TopCat.isoOfHomeo e).hom := by
      congr 1
      ext x
      exact (congrFun he x).symm
    rw [this]
    exact (isIso_iff_bijective _).1 inferInstance
  exact isWeak_of_homeomorph (TopCat.homeoOfIso (asIso (SSet.toTop.map _)))

variable {ε} (hY : IsHypercover ε)

include hY in
/-- **Bounded hypercover descent**: every coskeleton of a hypercovering descends. -/
theorem isWeak_singAug_cosk : ∀ k : ℕ, StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (singAug (aug ε k)) := by
  intro k
  induction k with
  | zero =>
    rw [← vtxMap_aug, singAug_comp]
    have h1 := isWeak_diag_of_homeo (vtxMap ε) (fun q => ⟨vtxHomeo ε q, rfl⟩)
    have h2 : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (singAug (cechHom ε)) :=
      SmallSimplices.isWeak_singAug_cechAug (p0 ε) hY.base
    change StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (SSet.toTop.map _).hom
    rw [Functor.map_comp, TopCat.hom_comp]
    exact StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.comp h2 h1
  | succ k ih =>
    rw [← res_aug, singAug_comp]
    change StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (SSet.toTop.map _).hom
    rw [Functor.map_comp, TopCat.hom_comp]
    exact StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.comp ih (isWeak_diag_res k hY)

/-! ### Unbounded hypercoverings -/

/-- **Realization connectivity** (classical; requested as `etale-realization-connectivity`): a map
of simplicial sets which is bijective in degrees `≤ N` induces a bijection on `π₀` of realizations
when `N ≥ 1`, and on every `π_{j+1}` with `j + 2 ≤ N`. -/
def RealizationConnectivity : Prop :=
  ∀ (K L : SSet.{u}) (f : K ⟶ L) (N : ℕ), (∀ n ≤ N, Function.Bijective (f.app (op ⦋n⦌))) →
    (1 ≤ N → Function.Bijective (StableAdams.GammaSpaceHomotopyTheory.zerothMap (SSet.toTop.map f).hom)) ∧
    ∀ j : ℕ, j + 2 ≤ N → ∀ x, Function.Bijective
      (StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap (Fin (j + 1)) (SSet.toTop.map f).hom x)

variable (ε) in
/-- The diagonal of the unit `Y ⟶ cosk ε N` is bijective in degrees `≤ N`. -/
lemma bijective_diag_η (N n : ℕ) (hn : n ≤ N) :
    Function.Bijective ((diag.map (Functor.whiskerRight (η ε N) TopCat.toSSet)).app (op ⦋n⦌)) := by
  change Function.Bijective ((TopCat.toSSet.map ((η ε N).app (op ⦋n⦌))).app (op ⦋n⦌))
  have : TopCat.toSSet.map ((η ε N).app (op ⦋n⦌)) =
      TopCat.toSSet.map (TopCat.isoOfHomeo (evHomeo ε hn).symm).hom := by
    congr 1
  rw [this]
  exact (isIso_iff_bijective _).1 inferInstance

include hY in
/-- **Hypercover descent** (unbounded), from realization connectivity. -/
theorem isWeak_singAug_of_hypercover (hRC : RealizationConnectivity.{u}) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (singAug ε) := by
  have hfac : ∀ N, (SSet.toTop.map (singAug ε)).hom = (SSet.toTop.map (singAug (aug ε N))).hom.comp
      (SSet.toTop.map (diag.map (Functor.whiskerRight (η ε N) TopCat.toSSet))).hom := by
    intro N
    conv_lhs => rw [← η_aug ε N, singAug_comp]
    rw [Functor.map_comp, TopCat.hom_comp]
  refine ⟨?_, fun n x => ?_⟩
  · rw [hfac 1, StableAdams.GammaSpaceHomotopyTheory.zerothMap_comp]
    exact (isWeak_singAug_cosk hY 1).1.comp
      ((hRC _ _ _ 1 fun m hm => bijective_diag_η ε 1 m hm).1 le_rfl)
  · rw [hfac (n + 2), StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap_comp]
    exact ((isWeak_singAug_cosk hY (n + 2)).2 n _).comp
      ((hRC _ _ _ (n + 2) fun m hm => bijective_diag_η ε (n + 2) m hm).2 n le_rfl x)

end HyperDescent

end StableAdams.EtaleHomotopyType
