module

public import StableAdams.AlgebraicTopology.Quasicategory.Core.RestrictionLifting
public import StableAdams.AlgebraicTopology.Quasicategory.ClassificationDiagram.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.MappingComplex.SliceEnrichment
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.FiberCriterion
import StableAdams.AlgebraicTopology.Quasicategory.Core.KanComplex
import StableAdams.AlgebraicTopology.Quasicategory.Core.RestrictionFibration
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.KanInverseLimit
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Strict vertex-string fibers of functor cores

For a quasicategory `X`, `r ≥ 0` and a string `x₀, …, x_r` of vertices, the **strict string fiber**
is the actual pullback of the core restriction `core(X^{Δ[r]}) → core(X^{V_r})` (to the vertex set
`V_r ⊆ Δ[r]`, which is all of `Δ[0]` when `r = 0`) along the point `x : Δ[0] → core(X^{V_r})`.
Postcomposition with a `J`-inverse map induces a weak map of these fibers: the core restriction is a
Kan fibration and the one-fibration pullback comparison applies.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace JEqv

universe u

open SSet QCat StableAdams.SectionedFibrationClassification.Core SliceEnrich CoreRes FaceFill OrdJoin

/-! ### Maps out of the vertex set -/

/-- The vertex of a (constant) simplex of `V_r`. -/
def vertOf {r : ℕ} {U : SimplexCategoryᵒᵖ} (s : ((MarkedY.V.{u} r : (Δ[r] : SSet.{u}).Subcomplex) : SSet.{u}).obj U) :
    Fin (r + 1) := (stdSimplex.objEquiv s.1).toOrderHom 0

/-- **Simplices of `V_r` are constant.** -/
lemma vertOf_const {r : ℕ} {U : SimplexCategoryᵒᵖ}
    (s : ((MarkedY.V.{u} r : (Δ[r] : SSet.{u}).Subcomplex) : SSet.{u}).obj U) (t : Fin (U.unop.len + 1)) :
    (stdSimplex.objEquiv s.1).toOrderHom t = vertOf s := by
  obtain ⟨W, ⟨i, rfl⟩, hW⟩ := s.2
  have h1 : (stdSimplex.objEquiv s.1).toOrderHom t ∈ ({i} : Finset (Fin (r + 1))) :=
    hW (Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩)
  have h2 : (stdSimplex.objEquiv s.1).toOrderHom 0 ∈ ({i} : Finset (Fin (r + 1))) :=
    hW (Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩)
  rw [Finset.mem_singleton] at h1 h2
  exact h1.trans h2.symm

lemma vertOf_map {r : ℕ} {U U' : SimplexCategoryᵒᵖ} (θ : U ⟶ U')
    (s : ((MarkedY.V.{u} r : (Δ[r] : SSet.{u}).Subcomplex) : SSet.{u}).obj U) :
    vertOf (((MarkedY.V.{u} r : (Δ[r] : SSet.{u}).Subcomplex) : SSet.{u}).map θ s) = vertOf s :=
  vertOf_const s (θ.unop.toOrderHom 0)

/-- **The family on the vertex set**: `(s, t) ↦ φ_{vertex(s)}(t)`. -/
def famV {r : ℕ} {T X : SSet.{u}} (φ : Fin (r + 1) → (T ⟶ X)) :
    ((MarkedY.V.{u} r : (Δ[r] : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ T ⟶ X where
  app U := ↾fun z => (φ (vertOf z.1)).app U z.2
  naturality U U' θ := ConcreteCategory.hom_ext _ _ fun z => by
    change (φ (vertOf (((MarkedY.V.{u} r : (Δ[r] : SSet.{u}).Subcomplex) : SSet.{u}).map θ z.1))).app U' (T.map θ z.2) =
      X.map θ ((φ (vertOf z.1)).app U z.2)
    rw [vertOf_map]
    exact NatTrans.naturality_apply (φ (vertOf z.1)) θ z.2

lemma famV_comp {r : ℕ} {T X Y : SSet.{u}} (φ : Fin (r + 1) → (T ⟶ X)) (q : X ⟶ Y) :
    famV φ ≫ q = famV (fun j => φ j ≫ q) := rfl

lemma comp_famV {r : ℕ} {T T' X : SSet.{u}} (φ : Fin (r + 1) → (T ⟶ X)) (h : T' ⟶ T) :
    (_ ◁ h) ≫ famV φ = famV (fun j => h ≫ φ j) := rfl

variable (X : SSet.{u}) [X.Quasicategory]

/-- The vertex-string family `V_r × Δ[0] → X` as a vertex of `X^{V_r}`. -/
def vfam {r : ℕ} (x : Fin (r + 1) → X _⦋0⦌) :
    (Fun ((MarkedY.V.{u} r : (Δ[r] : SSet.{u}).Subcomplex) : SSet.{u}) X) _⦋0⦌ :=
  famV (T := Δ[0]) (fun j => SSet.const (x j))

/-- The vertex-string vertex of `core(X^{V_r})`. -/
def vvert {r : ℕ} (x : Fin (r + 1) → X _⦋0⦌) :
    (FCore ((MarkedY.V.{u} r : (Δ[r] : SSet.{u}).Subcomplex) : SSet.{u}) X) _⦋0⦌ :=
  ⟨vfam X x, vertex_mem_core _⟩

/-- **The vertex-string point** `x : Δ[0] → core(X^{V_r})`. -/
noncomputable def vpt {r : ℕ} (x : Fin (r + 1) → X _⦋0⦌) :
    (Δ[0] : SSet.{u}) ⟶ FCore ((MarkedY.V.{u} r : (Δ[r] : SSet.{u}).Subcomplex) : SSet.{u}) X :=
  SSet.yonedaEquiv.symm (vvert X x)

/-- **The strict string fiber** of `core(X^{Δ[r]}) → core(X^{V_r})` over the vertex string `x`. -/
noncomputable abbrev StrFib {r : ℕ} (x : Fin (r + 1) → X _⦋0⦌) : SSet.{u} :=
  pullback (vpt X x) (cr X (MarkedY.V.{u} r).ι)

variable {X} {Y : SSet.{u}} [Y.Quasicategory] (f : X ⟶ Y)

omit [X.Quasicategory] in
lemma ysc {K : SSet.{u}} {n : SimplexCategory} (k : K.obj (op n)) (φ : K ⟶ X) :
    SSet.yonedaEquiv.symm k ≫ φ = SSet.yonedaEquiv.symm (φ.app _ k) :=
  SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply])

lemma vpt_post {r : ℕ} (x : Fin (r + 1) → X _⦋0⦌) :
    vpt X x ≫ coreMap (postMap _ f) = 𝟙 _ ≫ vpt Y (fun j => f.app _ (x j)) := by
  rw [Category.id_comp]
  unfold vpt
  rw [ysc]
  congr 1
  apply Subtype.ext
  change famV (T := Δ[0]) (fun j => SSet.const (x j)) ≫ f = famV (T := Δ[0]) (fun j => SSet.const (f.app _ (x j)))
  rw [famV_comp]
  congr 1
  funext j
  exact SSet.const_comp _ _

/-- Core restriction commutes with postcomposition. -/
lemma cr_post {A B : SSet.{u}} (i : A ⟶ B) :
    cr X i ≫ coreMap (postMap A f) = coreMap (postMap B f) ≫ cr Y i := by
  rw [← cancel_mono (core (Fun A Y)).ι]
  simp only [Category.assoc, coreMap_ι]
  rw [← Category.assoc (coreMap _), coreMap_ι, ← Category.assoc (coreMap _), coreMap_ι, Category.assoc,
    Category.assoc]
  congr 1

/-- **The induced map of strict string fibers.** -/
noncomputable def strFibMap {r : ℕ} (x : Fin (r + 1) → X _⦋0⦌) :
    StrFib X x ⟶ StrFib Y (fun j => f.app _ (x j)) :=
  pullback.map _ _ _ _ (𝟙 _) (coreMap (postMap _ f)) (coreMap (postMap _ f)) (vpt_post f x) (cr_post f _)

lemma strFibMap_snd {r : ℕ} (x : Fin (r + 1) → X _⦋0⦌) :
    strFibMap f x ≫ pullback.snd _ _ = pullback.snd _ _ ≫ coreMap (postMap _ f) := by
  rw [strFibMap, pullback.lift_snd]

/-- **Weak maps of functor cores give weak maps of strict string fibers.** -/
theorem strFibMap_weak {r : ℕ} (x : Fin (r + 1) → X _⦋0⦌)
    (hΔ : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (coreMap (postMap (Δ[r] : SSet.{u}) f)))
    (hV : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
      (coreMap (postMap ((MarkedY.V.{u} r : (Δ[r] : SSet.{u}).Subcomplex) : SSet.{u}) f))) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (strFibMap f x) := by
  have : KanComplex (FCore (Δ[r] : SSet.{u}) X) := core_kanComplex
  have : KanComplex (FCore (Δ[r] : SSet.{u}) Y) := core_kanComplex
  have : KanComplex (FCore ((MarkedY.V.{u} r : (Δ[r] : SSet.{u}).Subcomplex) : SSet.{u}) X) := core_kanComplex
  have : KanComplex (FCore ((MarkedY.V.{u} r : (Δ[r] : SSet.{u}).Subcomplex) : SSet.{u}) Y) := core_kanComplex
  have := cr_fibration X (MarkedY.V.{u} r).ι
  have := cr_fibration Y (MarkedY.V.{u} r).ι
  exact kan_inverse_limits_and_fibrant_pullback_comparison.2.2.2 _ _ _ _ _ _ _ (vpt_post f x) (cr_post f _)
    (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _) hV hΔ

end JEqv

end StableAdams.SectionedFibrationClassification
