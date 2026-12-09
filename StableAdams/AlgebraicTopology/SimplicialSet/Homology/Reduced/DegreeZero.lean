module

public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Reduced.DegreeOneCocycle
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.ReduceModChar
import StableAdams.Algebra.Homology.ChainComplex.HomologyZero
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Reduced `H₀` and connected components

* `tfun_d₀`: on test functions the differential `ZT(X₁) → ZT(X₀)` is `g ↦ g ∘ d₀ - g ∘ d₁`;
* **`isIso_redHomology_zero`**: `H̃₀(f; R)` is an isomorphism when pointed degree-`0` cocycles (functions on vertices,
  zero at the base point, equal at the ends of every edge) extend uniquely along `f₀`;
* **`isIso_redHomology_zero_of_bijective_π₀`**: in particular when `f` is bijective on connected components
  (`SSet.π₀`).
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology HomologicalComplex

universe u

namespace StableAdams.ConnectiveComplexKTheory.HZ

open StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaConnectivity

variable {R : ModuleCat.{u} ℤ}

/-- The face maps `X₁ → X₀` on elements. -/
abbrev face₀ (X : PtSSet.{u}) (i : Fin 2) : X.obj (op ⦋1⦌) → X.obj (op ⦋0⦌) :=
  (X.map (SimplexCategory.δ i).op).toFun

theorem redChains_d_one_zero (X : PtSSet.{u}) :
    (redChains R X).d 1 0 = (ZT R).map (X.map (SimplexCategory.δ (0 : Fin 2)).op) -
      (ZT R).map (X.map (SimplexCategory.δ (1 : Fin 2)).op) := by
  rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, ← sub_eq_add_neg]
  rfl

theorem tfun_d₀ (X : PtSSet.{u}) {T : ModuleCat.{u} ℤ} (k : (ZT R).obj (X.obj (op ⦋0⦌)) ⟶ T) :
    tfun ((redChains R X).d 1 0 ≫ k) = fun e => tfun k (face₀ X 0 e) - tfun k (face₀ X 1 e) := by
  rw [redChains_d_one_zero, Preadditive.sub_comp, tfun_sub, tfun_map, tfun_map]
  rfl

/-- Pointed degree-`0` cocycles. -/
def IsPtCocycle₀ (X : PtSSet.{u}) {T : ModuleCat.{u} ℤ} (g : X.obj (op ⦋0⦌) → (R ⟶ T)) : Prop :=
  g (X.obj (op ⦋0⦌)).point = 0 ∧ ∀ e, g (face₀ X 0 e) = g (face₀ X 1 e)

theorem d₀_comp_eq_zero_iff (X : PtSSet.{u}) {T : ModuleCat.{u} ℤ} (k : (ZT R).obj (X.obj (op ⦋0⦌)) ⟶ T) :
    (redChains R X).d 1 0 ≫ k = 0 ↔ IsPtCocycle₀ X (tfun k) := by
  constructor
  · intro h
    refine ⟨tfun_point k, fun e => ?_⟩
    have := congrFun (tfun_d₀ X k) e
    rw [h, tfun_zero] at this
    exact (sub_eq_zero.1 this.symm)
  · intro h
    apply tfun_injective
    rw [tfun_d₀, tfun_zero]
    funext e
    exact sub_eq_zero.2 (h.2 e)

/-- **`H̃₀(f)` is an isomorphism when pointed `0`-cocycles extend uniquely.** -/
theorem isIso_redHomology_zero {X Y : PtSSet.{u}} (f : X ⟶ Y)
    (h : ∀ (T : ModuleCat.{u} ℤ) (g : X.obj (op ⦋0⦌) → (R ⟶ T)), IsPtCocycle₀ X g →
      ∃! g' : Y.obj (op ⦋0⦌) → (R ⟶ T), IsPtCocycle₀ Y g' ∧ (fun x => g' ((f.app (op ⦋0⦌)).toFun x)) = g) :
    IsIso (homologyMap (redChainsMap R f) 0) := by
  refine isIso_homologyMap_zero _ fun T k hk => ?_
  have hφ : (redChainsMap R f).f 0 = (ZT R).map (f.app (op ⦋0⦌)) := rfl
  obtain ⟨g', ⟨hg'c, hg'f⟩, hg'u⟩ := h T (tfun k) ((d₀_comp_eq_zero_iff X k).1 hk)
  obtain ⟨l, hl⟩ := exists_tfun g' hg'c.1
  refine ⟨l, ⟨(d₀_comp_eq_zero_iff Y l).2 (hl ▸ hg'c), ?_⟩, ?_⟩
  · apply tfun_injective
    rw [hφ, tfun_map, hl]
    exact hg'f
  · rintro l' ⟨hl'0, hl'1⟩
    apply tfun_injective
    rw [hl]
    refine hg'u _ ⟨(d₀_comp_eq_zero_iff Y l').1 hl'0, ?_⟩
    rw [← hl'1, hφ, tfun_map]

theorem IsPtCocycle₀.eq_of_π₀ {X : PtSSet.{u}} {T : ModuleCat.{u} ℤ} {g : X.obj (op ⦋0⦌) → (R ⟶ T)}
    (hg : IsPtCocycle₀ X g) {x y : X.obj (op ⦋0⦌)}
    (h : SSet.π₀.mk (X := PtSSet.toSSet.obj X) x = SSet.π₀.mk y) : g x = g y := by
  have h' := (SSet.π₀.mk_eq_mk_iff (X := PtSSet.toSSet.obj X) x y).1 h
  clear h
  induction h' with
  | rel a b hab =>
    obtain ⟨e⟩ := hab
    have h1 : face₀ X 1 e.edge = a := e.src_eq
    have h0 : face₀ X 0 e.edge = b := e.tgt_eq
    have := (hg.2 e.edge).symm
    rwa [h1, h0] at this
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **Bijectivity on connected components gives an isomorphism on `H̃₀`.** -/
theorem isIso_redHomology_zero_of_bijective_π₀ {X Y : PtSSet.{u}} (f : X ⟶ Y)
    (hf : Function.Bijective (SSet.mapπ₀ (PtSSet.toSSet.map f))) :
    IsIso (homologyMap (redChainsMap R f) 0) := by
  refine isIso_redHomology_zero f fun T g hg => ?_
  let e := Equiv.ofBijective _ hf
  let gbar : (PtSSet.toSSet.obj X).π₀ → (R ⟶ T) :=
    SSet.π₀.lift g fun x₀ x₁ ed => hg.eq_of_π₀ (SSet.π₀.sound ed)
  have hmk : ∀ x, SSet.mapπ₀ (PtSSet.toSSet.map f) (SSet.π₀.mk x) = SSet.π₀.mk ((f.app (op ⦋0⦌)).toFun x) :=
    fun x => rfl
  refine ⟨fun y => gbar (e.symm (SSet.π₀.mk y)), ⟨⟨?_, fun ed => ?_⟩, funext fun x => ?_⟩, ?_⟩
  · have : (Y.obj (op ⦋0⦌)).point = (f.app (op ⦋0⦌)).toFun (X.obj (op ⦋0⦌)).point :=
      ((f.app (op ⦋0⦌)).map_point).symm
    simp only
    rw [this]
    change gbar (e.symm (e (SSet.π₀.mk (X := PtSSet.toSSet.obj X) (X.obj (op ⦋0⦌)).point))) = 0
    rw [e.symm_apply_apply]
    exact hg.1
  · simp only
    congr 2
    exact (SSet.π₀.sound (SSet.Edge.mk' (X := PtSSet.toSSet.obj Y) ed)).symm
  · change gbar (e.symm (e (SSet.π₀.mk (X := PtSSet.toSSet.obj X) x))) = g x
    rw [e.symm_apply_apply]
    rfl
  · rintro g'' ⟨hc, he⟩
    funext y
    obtain ⟨c, hc'⟩ := e.surjective (SSet.π₀.mk y)
    induction c using SSet.π₀.rec with | mk x => ?_
    have hy : SSet.π₀.mk (X := PtSSet.toSSet.obj Y) ((f.app (op ⦋0⦌)).toFun x) = SSet.π₀.mk y := hc'
    rw [← hc.eq_of_π₀ hy, ← hc']
    simp only [Equiv.symm_apply_apply]
    exact congrFun he x

end StableAdams.ConnectiveComplexKTheory.HZ
