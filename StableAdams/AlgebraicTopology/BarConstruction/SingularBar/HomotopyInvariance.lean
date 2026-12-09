module

public import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.CGWHMonoidProduct
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.SingularNerve
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.RealizedHomotopy
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.SimplicialHomotopy
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Singular bar comparison along a homotopy equivalence of groups

The singular bar is `StableAdams.ArithmeticFractureSquare.Bar.Bsing C = diag Sing N_• C`:
the one-object bar `B_sing H = diag R_b N_•(*, H)` is
`StableAdams.ArithmeticFractureSquare.Bar.BsingMon H` with actual bar map
`StableAdams.ArithmeticFractureSquare.Bar.barMap f`.

* `isWeakEquivalence_barMap`: for a continuous homomorphism `f : H → G` of CGWH monoids (in
  particular of CGWH groups) whose underlying map has a continuous homotopy inverse `g` (only a
  continuous map, not a homomorphism), `B_sing f` is a Kan–Quillen weak equivalence.
* `BsingMap_comp`: the singular bar maps of continuous internal functors compose strictly.

Proof: in bar degree `q` the level map is identified, through the injective
coordinate maps whose singular complexes are isomorphisms (singular simplices out of the compact
Hausdorff `Δⁿ_top` into a `k`-product are tuples of continuous coordinates), with the ordinary
product map `1_X × f^q × 1_Y` (`coordMap`, here with `X = Y = *`). The coordinatewise homotopies
built from the two inverse homotopies of `f` and `g` give, through the singular cylinder
construction
(`StableAdams.ArithmeticFractureSquare.SingRealHomotopy.cylMap`), simplicial homotopy inverses, so each degree is a weak
equivalence by `StableAdams.SectionedFibrationClassification.simplicial_homotopy_equivalence_weak`; the homotopies are never
required to commute with bar faces. The bisimplicial diagonal theorem
(`StableAdams.GammaSpaceHomotopyTheory.Diagonal.diag_weakEquivalence_of_levelwise`) finishes.
-/

open CategoryTheory Simplicial TopologicalSpace Opposite StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.SingularBarInvariance

open StableAdams.ArithmeticFractureSquare.Bar

/-! ### Singular complexes of homotopy equivalences and of coordinate identifications -/

/-- **Sing of a homotopy equivalence** (ordinary homotopies, arbitrary spaces) is a Kan–Quillen
weak equivalence, through the singular cylinder construction. -/
theorem isWeakEquivalence_toSSet_map_of_homotopic {P Q : TopCat.{u}} (f : P ⟶ Q) (g : Q ⟶ P)
    (h₁ : ContinuousMap.Homotopic (f ≫ g).hom (𝟙 P : P ⟶ P).hom)
    (h₂ : ContinuousMap.Homotopic (g ≫ f).hom (𝟙 Q : Q ⟶ Q).hom) :
    SSetW.IsWeakEquivalence (TopCat.toSSet.map f) := by
  let H₁ := h₁.some
  let H₂ := h₂.some
  let e₁ : SSet.Homotopy (TopCat.toSSet.map f ≫ TopCat.toSSet.map g) (𝟙 _) :=
    { h := SingRealHomotopy.cylMap H₁
      h₀ := by
        rw [SingRealHomotopy.ι₀_cylMap, Functor.map_comp]
        rfl
      h₁ := by
        rw [SingRealHomotopy.ι₁_cylMap, CategoryTheory.Functor.map_id]
        rfl
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }
  let e₂ : SSet.Homotopy (TopCat.toSSet.map g ≫ TopCat.toSSet.map f) (𝟙 _) :=
    { h := SingRealHomotopy.cylMap H₂
      h₀ := by
        rw [SingRealHomotopy.ι₀_cylMap, Functor.map_comp]
        rfl
      h₁ := by
        rw [SingRealHomotopy.ι₁_cylMap, CategoryTheory.Functor.map_id]
        rfl
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }
  exact (simplicial_homotopy_equivalence_weak _ _ (SimpWeak.SimpHomotopic.of_homotopy e₁)
    (SimpWeak.SimpHomotopic.of_homotopy e₂)).1

lemma toSSetObjEquiv_map_app {X Y : TopCat.{u}} (f : X ⟶ Y) (Δ : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj X).obj Δ) :
    TopCat.toSSetObjEquiv Y Δ ((TopCat.toSSet.map f).app Δ σ) =
      f.hom.comp (TopCat.toSSetObjEquiv X Δ σ) :=
  rfl

/-- **Sing sees a coordinate identification as an isomorphism.** If `e : L → P` is continuous
and bijective, and its inverse `d` is continuous along every singular simplex of `P`, then
`Sing e` is an isomorphism. -/
theorem isIso_toSSet_map_of_simplexLift {L P : TopCat.{u}} (e : L ⟶ P) (d : P → L)
    (hde : ∀ x, d (e x) = x) (hed : ∀ p, e (d p) = p)
    (hd : ∀ (k : ℕ) (τ : C(stdSimplex ℝ (Fin (k + 1)), P)), Continuous (d ∘ τ)) :
    IsIso (TopCat.toSSet.map e) := by
  have hb : ∀ n, Function.Bijective ((TopCat.toSSet.map e).app n) := by
    intro n
    constructor
    · intro σ τ h
      apply (TopCat.toSSetObjEquiv L n).injective
      have h' := congrArg (fun x => ⇑(TopCat.toSSetObjEquiv P n x)) h
      simp only [toSSetObjEquiv_map_app] at h'
      refine ContinuousMap.ext fun t => ?_
      have := congrArg d (congrFun h' t)
      simpa only [ContinuousMap.comp_apply, hde] using this
    · intro σ
      let τ := TopCat.toSSetObjEquivSet P n σ
      refine ⟨(TopCat.toSSetObjEquivSet L n).symm ⟨d ∘ τ, hd _ τ⟩, ?_⟩
      apply (TopCat.toSSetObjEquivSet P n).injective
      rw [TopCat.toSSetObjEquivSet_toSSet_map, Equiv.apply_symm_apply]
      exact ContinuousMap.ext fun t => hed _
  have : ∀ n, IsIso ((TopCat.toSSet.map e).app n) := fun n =>
    (isIso_iff_bijective _).2 (hb n)
  exact NatIso.isIso_of_isIso_app _

/-- **Degreewise criterion.** A continuous map `φ : L → M` which, through coordinate
identifications as in `isIso_toSSet_map_of_simplexLift`, becomes a homotopy equivalence
`f₀ : P → Q` of ordinary spaces induces a Kan–Quillen weak equivalence of singular complexes. -/
theorem isWeakEquivalence_toSSet_map_of_coords {L M P Q : TopCat.{u}} (φ : L ⟶ M)
    (eL : L ⟶ P) (dL : P → L) (hdeL : ∀ x, dL (eL x) = x) (hedL : ∀ p, eL (dL p) = p)
    (hdL : ∀ (k : ℕ) (τ : C(stdSimplex ℝ (Fin (k + 1)), P)), Continuous (dL ∘ τ))
    (eM : M ⟶ Q) (dM : Q → M) (hdeM : ∀ x, dM (eM x) = x) (hedM : ∀ p, eM (dM p) = p)
    (hdM : ∀ (k : ℕ) (τ : C(stdSimplex ℝ (Fin (k + 1)), Q)), Continuous (dM ∘ τ))
    (f₀ : P ⟶ Q) (g₀ : Q ⟶ P) (hsq : ∀ x, eM (φ x) = f₀ (eL x))
    (h₁ : ContinuousMap.Homotopic (f₀ ≫ g₀).hom (𝟙 P : P ⟶ P).hom)
    (h₂ : ContinuousMap.Homotopic (g₀ ≫ f₀).hom (𝟙 Q : Q ⟶ Q).hom) :
    SSetW.IsWeakEquivalence (TopCat.toSSet.map φ) := by
  have := isIso_toSSet_map_of_simplexLift eL dL hdeL hedL hdL
  have := isIso_toSSet_map_of_simplexLift eM dM hdeM hedM hdM
  have hf₀ := isWeakEquivalence_toSSet_map_of_homotopic f₀ g₀ h₁ h₂
  have hsq' : φ ≫ eM = eL ≫ f₀ := by ext x; exact hsq x
  have e : TopCat.toSSet.map φ =
      TopCat.toSSet.map eL ≫ TopCat.toSSet.map f₀ ≫ inv (TopCat.toSSet.map eM) := by
    rw [← Functor.map_comp_assoc, ← hsq', Functor.map_comp, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  rw [e]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp
    (hf₀.comp (SSetW.isWeakEquivalence_of_isIso _))

/-! ### The singular bar of an internal functor, degreewise -/

/-- **Diagonal step.** The singular bar map of a continuous internal functor is a Kan–Quillen weak
equivalence as soon as `Sing` of each nerve-level map is. -/
theorem isWeakEquivalence_BsingMap_of_levelwise {A B : ContArrowCat.{u}} (Φ : ContArrowFunctor A B)
    (h : ∀ n : ℕ, SSetW.IsWeakEquivalence (TopCat.toSSet.map
      (TopCat.ofHom ⟨Φ.levelMap n, Φ.continuous_levelMap n⟩ :
        TopCat.of (A.Level n) ⟶ TopCat.of (B.Level n)))) :
    SSetW.IsWeakEquivalence (BsingMap Φ) :=
  Diagonal.diag_weakEquivalence_of_levelwise (Functor.whiskerRight Φ.nerveMap TopCat.toSSet)
    fun m => h m.unop.len

/-! ### Coordinatewise maps and homotopies `1_X × a^q × 1_Y` -/

/-- The coordinatewise map `1_X × a^q × 1_Y` on an ordinary product. -/
def coordMap (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] {Z W : Type u}
    [TopologicalSpace Z] [TopologicalSpace W] (n : ℕ) (a : C(Z, W)) :
    C(X × (Fin n → Z) × Y, X × (Fin n → W) × Y) :=
  ⟨fun p => (p.1, fun i => a (p.2.1 i), p.2.2),
    continuous_fst.prodMk ((continuous_pi fun i => a.continuous.comp
      ((continuous_apply i).comp (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd))⟩

/-- The coordinatewise homotopy: the same homotopy in every group coordinate, the `X`, `Y`
coordinates fixed. -/
def coordHomotopy (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] {Z : Type u}
    [TopologicalSpace Z] (n : ℕ) {a : C(Z, Z)} (K : ContinuousMap.Homotopy a (ContinuousMap.id Z)) :
    ContinuousMap.Homotopy (coordMap X Y n a) (ContinuousMap.id _) where
  toFun q := (q.2.1, fun i => K (q.1, q.2.2.1 i), q.2.2.2)
  continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
    ((continuous_pi fun i => K.continuous.comp (continuous_fst.prodMk
      ((continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))))).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  map_zero_left p := by simp [coordMap]
  map_one_left p := by simp

theorem coordMap_comp (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] {Z W V : Type u}
    [TopologicalSpace Z] [TopologicalSpace W] [TopologicalSpace V] (n : ℕ) (a : C(Z, W))
    (b : C(W, V)) : (coordMap X Y n b).comp (coordMap X Y n a) = coordMap X Y n (b.comp a) := rfl

theorem coordMap_homotopic (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] {Z W : Type u}
    [TopologicalSpace Z] [TopologicalSpace W] (n : ℕ) (a : C(Z, W)) (b : C(W, Z))
    (h : (b.comp a).Homotopic (ContinuousMap.id Z)) :
    ((TopCat.ofHom (coordMap X Y n a) : TopCat.of _ ⟶ TopCat.of _) ≫
      TopCat.ofHom (coordMap X Y n b)).hom.Homotopic (𝟙 (TopCat.of (X × (Fin n → Z) × Y)) :
        TopCat.of (X × (Fin n → Z) × Y) ⟶ TopCat.of (X × (Fin n → Z) × Y)).hom :=
  ⟨coordHomotopy X Y n h.some⟩

/-- A continuous map from a standard simplex into an ordinary product is continuous into its
`k`-ification. -/
theorem continuous_simplex_kspace {P : Type u} [TopologicalSpace P] (k : ℕ)
    (τ : C(stdSimplex ℝ (Fin (k + 1)), P)) :
    Continuous fun t => (show StableAdams.SectionedFibrationClassification.KSpace P from τ t) :=
  (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff.{0, u, u} _ P τ).1 τ.continuous

/-! ### The one-object bar `B_sing H = diag R_b N_•(*, H)` -/

namespace OneObject

variable (H : CGWHMon.{u}) (n : ℕ)

/-- Coordinates `(*, h₁, …, h_q, *)` of a level of `N_•(*, H)`. -/
def coordE : TopCat.of (H.cat.Level n) ⟶
    TopCat.of (PUnit.{u + 1} × (Fin n → H.G) × PUnit.{u + 1}) :=
  TopCat.ofHom ⟨fun F => (PUnit.unit, (H.action.ofLevel F).2, PUnit.unit),
    continuous_const.prodMk ((continuous_snd.comp (continuous_kspace_val.comp
      H.action.continuous_ofLevel)).prodMk continuous_const)⟩

/-- The inverse coordinate identification. -/
def coordD (p : PUnit.{u + 1} × (Fin n → H.G) × PUnit.{u + 1}) : H.cat.Level n :=
  H.action.toLevel (PUnit.unit, p.2.1)

theorem coordD_E (F : H.cat.Level n) : coordD H n (coordE H n F) = F := by
  have := H.action.toLevel_ofLevel F
  exact this

theorem coordE_D (p : PUnit.{u + 1} × (Fin n → H.G) × PUnit.{u + 1}) :
    coordE H n (coordD H n p) = p := by
  have h := H.action.ofLevel_toLevel (PUnit.unit, p.2.1)
  change ((PUnit.unit, (H.action.ofLevel (H.action.toLevel (PUnit.unit, p.2.1))).2, PUnit.unit) :
    PUnit.{u + 1} × (Fin n → H.G) × PUnit.{u + 1}) = p
  rw [h]

theorem continuous_coordD (k : ℕ)
    (τ : C(stdSimplex ℝ (Fin (k + 1)), PUnit.{u + 1} × (Fin n → H.G) × PUnit.{u + 1})) :
    Continuous (coordD H n ∘ τ) := by
  have h := continuous_simplex_kspace k
    ⟨fun t => ((PUnit.unit, (τ t).2.1) : PUnit.{u + 1} × (Fin n → H.G)),
      continuous_const.prodMk (continuous_fst.comp (continuous_snd.comp τ.continuous))⟩
  exact H.action.continuous_toLevel.comp h

end OneObject

/-- **Singular bar comparison, group-only form.** Let `f : H → G` be a continuous homomorphism of
CGWH monoids (in particular of CGWH topological groups) whose underlying map of spaces has a
continuous homotopy inverse `g` (only a continuous map; it is not required to be a
homomorphism). Then the actual bar map `B_sing f : diag R_b N_•(*, H) → diag R_b N_•(*, G)` is a
Kan–Quillen weak equivalence. -/
theorem isWeakEquivalence_barMap {H G : CGWHMon.{u}} (f : CGWHMon.Hom H G)
    (hf : ∃ g : C(G.G, H.G), (g.comp ⟨f.toHom, f.cont⟩).Homotopic (ContinuousMap.id H.G) ∧
      ((⟨f.toHom, f.cont⟩ : C(H.G, G.G)).comp g).Homotopic (ContinuousMap.id G.G)) :
    SSetW.IsWeakEquivalence (barMap f) := by
  obtain ⟨g, hgf, hfg⟩ := hf
  refine isWeakEquivalence_BsingMap_of_levelwise _ fun n => ?_
  exact isWeakEquivalence_toSSet_map_of_coords _
    (OneObject.coordE H n) (OneObject.coordD H n) (OneObject.coordD_E H n) (OneObject.coordE_D H n)
    (OneObject.continuous_coordD H n)
    (OneObject.coordE G n) (OneObject.coordD G n) (OneObject.coordD_E G n) (OneObject.coordE_D G n)
    (OneObject.continuous_coordD G n)
    (TopCat.ofHom (coordMap _ _ n ⟨f.toHom, f.cont⟩)) (TopCat.ofHom (coordMap _ _ n g))
    (fun _ => rfl) (coordMap_homotopic _ _ n _ _ hgf) (coordMap_homotopic _ _ n _ _ hfg)

/-! ### Functoriality of singular bar maps -/

theorem BsingMap_comp {A B E : ContArrowCat.{u}} (Φ : ContArrowFunctor A B)
    (Ψ : ContArrowFunctor B E) : BsingMap (Φ.comp Ψ) = BsingMap Φ ≫ BsingMap Ψ := rfl

end StableAdams.ArithmeticFractureSquare.SingularBarInvariance
