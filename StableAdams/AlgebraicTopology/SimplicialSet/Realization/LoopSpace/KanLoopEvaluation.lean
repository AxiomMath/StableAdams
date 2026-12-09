module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.LoopSpace.SingularLoopIso
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Circle
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Finite
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Homeomorph
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Unit
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.KanComplex
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.KanComplex
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized Kan loop evaluation is a weak equivalence

The setting is the Mathlib baseline
realization/singular adjunction (the model of
`LoopComparison.singLoopIso`).

* `loopEv K : C ∧ Ωₛ K ⟶ K`, `[c, φ] ↦ φ(id)(c)`: the simplicial evaluation, the uncurrying of
  the identity of `Ωₛ K = M(C, K)`;
* `evalSimplicial K : Ωₛ K × Δ[1] ⟶ K`, `(φ, a) ↦ φ(id)(q a)`, its composite with the circle
  quotient `q : Δ[1] → C`;
* `kanLoopEval K : |Ωₛ K| → Ω |K|`, `e_K(z)(τ) = |evalSimplicial K| (z, τ)` read through the
  realized product homeomorphism `|Ωₛ K × Δ[1]| ≃ₜ |Ωₛ K| × I` (`kanLoopEval_apply`);
* `isWeakHomotopyEquivalence_kanLoopEval`: for Kan `K`, `e_K` is a weak homotopy equivalence;
* `kanLoopEval_adjoint_factorization`: the adjoint of `e_K` composed with the loop comparison
  `ν` is `Ωₛ η_K`, i.e. `η_{Ωₛ K} ≫ Sing e_K ≫ ν = Ωₛ η_K` — the unit/counit description of
  the proof;
* `iterSingLoopIso`: the iterated comparison `Sing Ωⁱ W ≅ Ωₛⁱ Sing W`, built by repeating `ν`
  with the new loop coordinate outermost, with its recursion equation and naturality.
-/

open CategoryTheory Limits Opposite Simplicial Topology MonoidalCategory HomotopicalAlgebra

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.TwoSidedNerveBarComparison

open RealizationPiZero ProdSimplex PtSSet PtTop LoopComparison Spectrum

variable (K : PtSSet.{u})

/-- The based constant map. -/
def zeroMap (A B : PtSSet.{u}) : A ⟶ B where
  app k := ⟨fun _ => (B.obj k).point, rfl⟩
  naturality k l θ := Pointed.Hom.ext (funext fun _ => ((B.map θ).map_point).symm)

/-- **The simplicial evaluation** `C ∧ Ωₛ K → K`, `[c, φ] ↦ φ(id)(c)`. -/
def loopEv : PtSSet.smash ptCircle (PtSSet.loop K) ⟶ K := PtSSet.uncurry (𝟙 _)

/-- The auxiliary two-level spectrum `(Ωₛ K, K, K, …)` with first structure map the evaluation
(the later structure maps are constant and are never used). -/
def evalSpectrum : Spectrum.{u} where
  E n := match n with
    | 0 => PtSSet.loop K
    | _ + 1 => K
  σ n := match n with
    | 0 => loopEv K
    | _ + 1 => zeroMap _ _

/-- The simplicial map `Ωₛ K × Δ[1] → K`, `(φ, a) ↦ φ(id)(q a)`. -/
def evalSimplicial : toSSet.obj (PtSSet.loop K) ⊗ (Δ[1] : SSet.{u}) ⟶ toSSet.obj K :=
  (evalSpectrum K).structSimplicial 0

lemma evalSimplicial_app (k : SimplexCategoryᵒᵖ)
    (p : (toSSet.obj (PtSSet.loop K)).obj k × (Δ[1] : SSet.{u}).obj k) :
    (evalSimplicial K).app k p = (p.1.app k (𝟙 _)).toFun (CircleQuotient.quot.app k p.2) := rfl

/-- **The realized evaluation comparison** `e_K : |Ωₛ K| → Ω |K|`. -/
noncomputable def kanLoopEval :
    C(|toSSet.obj (PtSSet.loop K)|, Path (realBase K) (realBase K)) :=
  (evalSpectrum K).realAdjoint 0

/-- The defining formula: `e_K(z)(τ)` is the realized evaluation at `(z, τ)`. -/
lemma kanLoopEval_apply (z : |toSSet.obj (PtSSet.loop K)|) (τ : unitInterval) :
    kanLoopEval K z τ = SSet.toTop.map (evalSimplicial K)
      ((productHomeoOfCompact _ _).symm (z, intervalHomeo τ)) := rfl

/-- `e_K` as a based map `(|Ωₛ K|, *) → Ω (|K|, *)`. -/
noncomputable def kanLoopEvalHom :
    (evalSpectrum K).realPt 0 ⟶ PtTop.loop ((evalSpectrum K).realPt 1) :=
  (evalSpectrum K).alphaHom 0

/-- The pointed unit `K → Sing |K|`. -/
noncomputable abbrev unitK : K ⟶ PtTop.sing ((evalSpectrum K).realPt 1) :=
  (evalSpectrum K).unitPt 1

lemma toSSet_map_unitK : toSSet.map (unitK K) = sSetTopAdj.unit.app (toSSet.obj K) := rfl

/-- **The unit/counit factorization**: `η_{Ωₛ K} ≫ Sing e_K ≫ ν = Ωₛ η_K`. -/
theorem kanLoopEval_adjoint_factorization :
    (evalSpectrum K).unitPt 0 ≫ singMap (kanLoopEvalHom K) ≫
        nu ((evalSpectrum K).realPt 1) =
      PtSSet.mapObjMap (unitK K) := by
  have sq := (evalSpectrum K).unit_square 0
  have h1 : PtSSet.curryEquiv ((evalSpectrum K).σ 0) = 𝟙 (PtSSet.loop K) :=
    PtSSet.curryEquiv.apply_symm_apply (𝟙 (PtSSet.loop K))
  refine sq.symm.trans ?_
  erw [h1, Category.id_comp]
  rfl

/-- **For a Kan complex `K`, the realized evaluation `e_K : |Ωₛ K| → Ω |K|` is a weak homotopy
equivalence.** -/
theorem isWeakHomotopyEquivalence_kanLoopEval [SSet.KanComplex (toSSet.obj K)] :
    IsWeakHomotopyEquivalence (kanLoopEval K) := by
  let W : PtTop.{u} := (evalSpectrum K).realPt 1
  have : SSet.KanComplex (toSSet.obj (PtTop.sing W)) :=
    inferInstanceAs (SSet.KanComplex (TopCat.toSSet.obj W.X))
  -- `Ωₛ η_K` is a weak equivalence
  have hΩ : SSetW.IsWeakEquivalence (toSSet.map (PtSSet.mapObjMap (A := ptCircle) (unitK K))) :=
    PuncturedCellRetraction.isWeakEquivalence_mapObjMap ptCircle (unitK K)
      (KanQuillen.isWeakEquivalence_unit (toSSet.obj K))
  rw [← kanLoopEval_adjoint_factorization] at hΩ
  replace hΩ : SSetW.IsWeakEquivalence (toSSet.map ((evalSpectrum K).unitPt 0) ≫
      toSSet.map (singMap (kanLoopEvalHom K)) ≫ toSSet.map (nu W)) := by
    have e := (Functor.map_comp toSSet ((evalSpectrum K).unitPt 0)
      (singMap (kanLoopEvalHom K) ≫ nu W)).trans
      (congrArg (toSSet.map ((evalSpectrum K).unitPt 0) ≫ ·)
        (Functor.map_comp toSSet (singMap (kanLoopEvalHom K)) (nu W)))
    exact e ▸ hΩ
  have : IsIso (toSSet.map (nu W)) := Functor.map_isIso _ _
  have h2 : SSetW.IsWeakEquivalence (toSSet.map ((evalSpectrum K).unitPt 0) ≫
      toSSet.map (singMap (kanLoopEvalHom K))) :=
    SSetW.IsWeakEquivalence.of_comp_left (SSetW.isWeakEquivalence_of_isIso _)
      (by simpa only [Category.assoc] using hΩ)
  have h3 : SSetW.IsWeakEquivalence (toSSet.map (singMap (kanLoopEvalHom K))) :=
    SSetW.IsWeakEquivalence.of_comp_right
      (KanQuillen.isWeakEquivalence_unit (toSSet.obj (PtSSet.loop K))) h2
  -- realize and use the counit
  let g : ((evalSpectrum K).realPt 0).X ⟶ (PtTop.loop W).X := TopCat.ofHom (kanLoopEvalHom K).f
  have h3' : SSetW.IsWeakEquivalence (TopCat.toSSet.map g) := h3
  have hnat := sSetTopAdj.counit.naturality g
  have hε₁ := KanQuillen.isWeakHomotopyEquivalence_counit ((evalSpectrum K).realPt 0).X
  have hε₂ := KanQuillen.isWeakHomotopyEquivalence_counit (PtTop.loop W).X
  have hc : IsWeakHomotopyEquivalence
      (SSet.toTop.map (TopCat.toSSet.map g) ≫ sSetTopAdj.counit.app (PtTop.loop W).X).hom := by
    rw [TopCat.hom_comp]
    exact hε₂.comp h3'
  erw [hnat] at hc
  rw [TopCat.hom_comp] at hc
  exact IsWeakHomotopyEquivalence.of_comp_right hε₁ hc


/-! ### Adjointness to the realized evaluation through the circle and smash homeomorphisms -/

/-- `evalSimplicial` is the evaluation precomposed with the symmetry, the circle quotient and the
smash quotient. -/
lemma evalSimplicial_eq :
    evalSimplicial K = (β_ _ _).hom ≫ (CircleQuotient.quot ⊗ₘ 𝟙 _) ≫
      PtSSet.smashQuot ptCircle (PtSSet.loop K) ≫ toSSet.map (loopEv K) := rfl

/-- **`e_K` is adjoint to the realized simplicial evaluation** `|ev| : |C ∧ Ωₛ K| → |K|` after
the smash homeomorphism `|C ∧ Ωₛ K| ≃ₜ |C| ∧ |Ωₛ K|` and the circle homeomorphism
`|C| ≃ₜ I/∂I`: `e_K(z)(τ) = |ev| [⟨τ⟩, z]`. -/
theorem kanLoopEval_eq_realized_ev (z : |toSSet.obj (PtSSet.loop K)|) (τ : unitInterval) :
    kanLoopEval K z τ = SSet.toTop.map (toSSet.map (loopEv K))
      ((PtSSet.realizationSmashHomeo ptCircle (PtSSet.loop K)).symm
        (TopSmash.mk (show KSpace (_ × _) from
          (CircleRealization.circleHomeo.symm (Quot.mk _ τ), z)))) := by
  rw [kanLoopEval_apply, productHomeoOfCompact_symm_apply]
  set a := (coordEquiv (toSSet.obj (PtSSet.loop K)) (Δ[1] : SSet.{u})).symm (z, intervalHomeo τ)
  have ha : coord _ _ a = (z, intervalHomeo τ) := by
    rw [← coordEquiv_apply, Equiv.apply_symm_apply]
  have hb : (cgwhProductHomeo (toSSet.obj ptCircle) (toSSet.obj (PtSSet.loop K))).symm
      (show KSpace (_ × _) from (CircleRealization.circleHomeo.symm (Quot.mk _ τ), z)) =
      SSet.toTop.map (CircleQuotient.quot ⊗ₘ 𝟙 _) (SSet.toTop.map (β_ _ _).hom a) := by
    rw [Homeomorph.symm_apply_eq]
    apply (show Function.Injective (fun x : KSpace (|toSSet.obj ptCircle| ×
      |toSSet.obj (PtSSet.loop K)|) => (show _ × _ from x)) from fun _ _ h => h)
    change ((CircleRealization.circleHomeo.symm (Quot.mk _ τ), z) :
        |toSSet.obj ptCircle| × |toSSet.obj (PtSSet.loop K)|) = _
    rw [cgwhProductHomeo_naturality, cgwhProductHomeo_apply, coord_braiding, ha,
      CategoryTheory.Functor.map_id]
    rfl
  change _ = SSet.toTop.map (toSSet.map (loopEv K)) (SSet.toTop.map
    (PtSSet.smashQuot ptCircle (PtSSet.loop K))
    ((cgwhProductHomeo _ _).symm (show KSpace (_ × _) from
      (CircleRealization.circleHomeo.symm (Quot.mk _ τ), z))))
  rw [hb, evalSimplicial_eq]
  simp only [Functor.map_comp, ConcreteCategory.comp_apply]

/-! ### Iterates -/

/-- Iterated postcomposition `Ωₛⁱ f`. -/
def iterLoopMap {A B : PtSSet.{u}} (f : A ⟶ B) :
    (i : ℕ) → (PtSSet.iterLoop i A ⟶ PtSSet.iterLoop i B) := fun i => match i with
  | 0 => f
  | i + 1 => PtSSet.mapObjMap (iterLoopMap f i)

lemma sing_iterLoop_succ (W : PtTop.{u}) (i : ℕ) :
    PtTop.sing ((iterLoopFunctor (i + 1)).obj W) =
      PtTop.sing (PtTop.loop ((iterLoopFunctor i).obj W)) := by
  rw [iterLoopFunctor_succ']
  rfl

/-- **The iterated loop comparison** `Sing Ωⁱ W ≅ Ωₛⁱ Sing W`, obtained by repeating `ν` with
the new loop coordinate outermost on both sides (`Ωⁱ⁺¹ = Ω ∘ Ωⁱ`, `Ωₛⁱ⁺¹ = Ωₛ ∘ Ωₛⁱ`); no loop
coordinates are permuted. -/
noncomputable def iterSingLoopIso (W : PtTop.{u}) :
    (i : ℕ) → PtTop.sing ((iterLoopFunctor i).obj W) ≅ PtSSet.iterLoop i (PtTop.sing W) :=
  fun i => match i with
  | 0 => Iso.refl _
  | i + 1 => eqToIso (sing_iterLoop_succ W i) ≪≫ singLoopIso ((iterLoopFunctor i).obj W) ≪≫
      (PtSSet.mapFunctor ptCircle).mapIso (iterSingLoopIso W i)

lemma iterSingLoopIso_zero (W : PtTop.{u}) : iterSingLoopIso W 0 = Iso.refl _ := rfl

/-- The recursion equation: the `(i+1)`-st comparison is `ν` followed by `Ωₛ` of the `i`-th. -/
lemma iterSingLoopIso_succ_hom (W : PtTop.{u}) (i : ℕ) :
    (iterSingLoopIso W (i + 1)).hom = eqToHom (sing_iterLoop_succ W i) ≫
      nu ((iterLoopFunctor i).obj W) ≫ PtSSet.mapObjMap (iterSingLoopIso W i).hom := rfl

lemma singMap_congr_eqToHom {F G : PtTop.{u} ⥤ PtTop.{u}} (h : F = G) {Y Y' : PtTop.{u}}
    (f : Y ⟶ Y') :
    singMap (F.map f) ≫ eqToHom (congrArg (fun H : PtTop.{u} ⥤ PtTop.{u} => sing (H.obj Y')) h) =
      eqToHom (congrArg (fun H : PtTop.{u} ⥤ PtTop.{u} => sing (H.obj Y)) h) ≫
        singMap (G.map f) := by
  subst h
  simp

/-- **Naturality of the iterated comparison** in based maps `g : W ⟶ W'`. -/
theorem iterSingLoopIso_naturality {W W' : PtTop.{u}} (g : W ⟶ W') (i : ℕ) :
    singMap ((iterLoopFunctor i).map g) ≫ (iterSingLoopIso W' i).hom =
      (iterSingLoopIso W i).hom ≫ iterLoopMap (singMap g) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterSingLoopIso_succ_hom, iterSingLoopIso_succ_hom]
    have key := singMap_congr_eqToHom (iterLoopFunctor_succ'.{u} i) g
    have nat := nu_naturality ((iterLoopFunctor i).map g)
    have h2 : PtSSet.mapObjMap (A := ptCircle) (singMap ((iterLoopFunctor i).map g)) ≫
        PtSSet.mapObjMap (iterSingLoopIso W' i).hom =
        PtSSet.mapObjMap (iterSingLoopIso W i).hom ≫
          PtSSet.mapObjMap (iterLoopMap (singMap g) i) :=
      congrArg (PtSSet.mapObjMap (A := ptCircle)) ih
    let eW := eqToHom (congrArg (fun H : PtTop.{u} ⥤ PtTop.{u} => sing (H.obj W))
      (iterLoopFunctor_succ'.{u} i))
    refine Eq.trans (Category.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (· ≫ nu ((iterLoopFunctor i).obj W') ≫
      PtSSet.mapObjMap (iterSingLoopIso W' i).hom) key) ?_
    refine Eq.trans (Category.assoc _ _ _) ?_
    refine Eq.trans (congrArg (eW ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ PtSSet.mapObjMap (iterSingLoopIso W' i).hom) nat))) ?_
    refine Eq.trans (congrArg (eW ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (nu ((iterLoopFunctor i).obj W) ≫ ·) h2))) ?_
    exact ((Category.assoc _ _ _).trans (congrArg (eW ≫ ·) (Category.assoc _ _ _))).symm

end StableAdams.GammaSpaceHomotopyTheory.TwoSidedNerveBarComparison
