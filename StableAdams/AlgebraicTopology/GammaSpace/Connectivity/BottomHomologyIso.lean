module

public import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.ReducedHomology
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import StableAdams.Algebra.Homology.EilenbergZilber.DiagonalQuasiIso
import StableAdams.Algebra.Homology.TotalComplex.EdgeIso
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Γ-maps inducing isomorphisms on the bottom reduced homology of all levels

For a Γ-map `φ : B ⟶ B'`:

* `gammaShiftHom φ a : B⟨a⟩ ⟶ B'⟨a⟩`, `nablaBisMap φ n`, `nablaBisZMap R φ n`: the induced maps of the shifted
  Γ-spaces and of the bisimplicial objects with diagonal `∇(B)ₙ₊₁`;
* `redChainsMap R f`: reduced chains of a pointed simplicial map;
* **`isIso_redHomology_nablaLevelMap`**: let `P` be a class of Γ-maps closed under every shift `φ ↦ φ⟨a⟩`.
  If every map in `P` induces an isomorphism `H̃₁(∇(B)₁; R) ≅ H̃₁(∇(B')₁; R)`, then every map in `P` induces
  isomorphisms `H̃ₙ(∇(B)ₙ; R) ≅ H̃ₙ(∇(B')ₙ; R)` for all `n ≥ 1`.

The step `n → n + 1` passes through the bisimplicial object `a ↦ ZT(∇(B⟨a⟩)ₙ)`: its diagonal is `ZT(∇(B)ₙ₊₁)`
(`nablaBisZDiagIso`), the shuffle map is a natural quasi-isomorphism, row `0` is zero, and the edge
isomorphism (`isIso_homologyMap_total_of_rows`) applies to the rows `≥ 1`, which are the reduced chains of the
shifted levels (vanishing below `n` by `isZero_redHomology_nablaLevel`).
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology HomologicalComplex

universe u

namespace StableAdams.ConnectiveComplexKTheory.HZ

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.FinPt StableAdams.ConnectiveComplexKTheory.GammaConnectivity SimplicialSerreSpectralSequence.EilenbergZilber
  SimplicialSerreSpectralSequence.EilenbergZilber.BisimplicialObject HomologicalComplex₂

variable {B B' : GammaSpace.{u}}

/-- `φ⟨a⟩ : B⟨a⟩ ⟶ B'⟨a⟩`. -/
def gammaShiftHom (φ : B ⟶ B') (a : SimplexCategoryᵒᵖ) : gammaShift B a ⟶ gammaShift B' a :=
  ObjectProperty.homMk (Functor.whiskerLeft (smashLeftFun (circle.obj a)) φ.hom)

/-- The map `nablaBis B n ⟶ nablaBis B' n`. -/
def nablaBisMap (φ : B ⟶ B') (n : ℕ) : nablaBis B n ⟶ nablaBis B' n where
  app a := GammaSpace.nablaLevelMap (gammaShiftHom φ a) n
  naturality a a' θ := by
    refine NatTrans.ext (funext fun K => ?_)
    change (B.obj.map (smashHom (circle.map θ) (𝟙 _))).app K ≫ (φ.hom.app _).app K =
      (φ.hom.app _).app K ≫ (B'.obj.map (smashHom (circle.map θ) (𝟙 _))).app K
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, φ.hom.naturality]

/-- The map of bisimplicial abelian groups `nablaBisZ R B n ⟶ nablaBisZ R B' n`. -/
def nablaBisZMap (R : ModuleCat.{u} ℤ) (φ : B ⟶ B') (n : ℕ) : nablaBisZ R B n ⟶ nablaBisZ R B' n :=
  Functor.whiskerRight ((CategoryTheory.flipFunctor _ _ _).map (nablaBisMap φ n)) ((Functor.whiskeringRight _ _ _).obj (ZT R))

/-- Reduced chains of a map of pointed simplicial sets. -/
abbrev redChainsMap (R : ModuleCat.{u} ℤ) {X Y : PtSSet.{u}} (f : X ⟶ Y) : redChains R X ⟶ redChains R Y :=
  (alternatingFaceMapComplex _).map (Functor.whiskerRight f (ZT R))

theorem diag_nablaBisZMap_square (R : ModuleCat.{u} ℤ) (φ : B ⟶ B') (n : ℕ) :
    diag.map (nablaBisZMap R φ n) ≫ (nablaBisZDiagIso R B' n).hom =
      (nablaBisZDiagIso R B n).hom ≫ Functor.whiskerRight (GammaSpace.nablaLevelMap φ (n + 1)) (ZT R) := by
  refine NatTrans.ext (funext fun k => ?_)
  dsimp only [NatTrans.comp_app, nablaBisZDiagIso, NatIso.ofComponents_hom_app, Iso.refl_hom]
  first | rfl | (erw [Category.comp_id, Category.id_comp]; rfl)

/-- **The inductive step**: isomorphisms on `H̃_m` of all shifts `φ⟨q + 1⟩` give an isomorphism on `H̃_{m+1}(∇(φ)_{m+1})`. -/
theorem isIso_redHomology_nablaLevelMap_step (R : ModuleCat.{u} ℤ) (m : ℕ) {B B' : GammaSpace.{u}} (φ : B ⟶ B')
    (hrow : ∀ q : ℕ, IsIso (homologyMap (redChainsMap R
      (GammaSpace.nablaLevelMap (gammaShiftHom φ (op ⦋q + 1⦌)) m)) m)) :
    IsIso (homologyMap (redChainsMap R (GammaSpace.nablaLevelMap φ (m + 1))) (m + 1)) := by
    let Φ := nablaBisZMap R φ m
    -- Step 1: rows of the double complex.
    have hrowsK : ∀ (C : GammaSpace.{u}) p q, p < m →
        IsZero ((bicRow (rowsSucc (doubleComplex (nablaBisZ R C m))) q).homology p) :=
      fun C p q hp => by
        change IsZero ((bicRow (doubleComplex (nablaBisZ R C m)) (q + 1)).homology p)
        refine IsZero.of_iso ?_ ((homologyFunctor _ _ p).mapIso (rowIso (nablaBisZ R C m) (q + 1)))
        exact isZero_redHomology_nablaLevel R m (gammaShift C (op ⦋q + 1⦌)) p hp
    have hrowmap : ∀ q, IsIso (homologyMap (((eval _ (ComplexShape.down ℕ) q).mapHomologicalComplex _).map
        (rowsSuccHom (((alternatingFaceMapComplex _).mapHomologicalComplex _).map
          ((alternatingFaceMapComplex (SimplicialObject _)).map Φ)))) m) := fun q => by
      have e := rowIso_naturality Φ (q + 1)
      have hq := hrow q
      have : IsIso (homologyMap ((alternatingFaceMapComplex _).map (outerRowMap Φ (q + 1))) m) := hq
      change IsIso (homologyMap (((eval _ (ComplexShape.down ℕ) (q + 1)).mapHomologicalComplex _).map
          (((alternatingFaceMapComplex _).mapHomologicalComplex _).map
            ((alternatingFaceMapComplex (SimplicialObject _)).map Φ))) m)
      exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
        ((homologyFunctor _ _ m).mapArrow.mapIso e)).2 this
    have hedge := isIso_homologyMap_total_of_rows m _ (hrowsK B) (hrowsK B') hrowmap
    -- Step 2: row 0 is zero.
    have hzero : ∀ (C : GammaSpace.{u}) p, IsZero (((doubleComplex (nablaBisZ R C m)).X p).X 0) :=
      fun C p => @isZero_ZT_of_subsingleton R (((nablaBis C m).obj (op ⦋0⦌)).obj (op ⦋p⦌))
        (nablaBis_zero_subsingleton C m (op ⦋p⦌))
    have htot := isIso_homologyMap_total_succ_of_rowZero m _ (hzero B) (hzero B') hedge
    have hF₁ : IsIso (homologyMap (F₁.map Φ) (m + 1)) := htot
    -- Step 3: the shuffle quasi-isomorphism.
    have hF₂ : IsIso (homologyMap (F₂.map Φ) (m + 1)) := by
      have hsq := congrArg (fun f => homologyMap f (m + 1)) (shuffleMap_naturality Φ)
      simp only [homologyMap_comp] at hsq
      have : IsIso (homologyMap (shuffleMap _) (m + 1) ≫ homologyMap (F₂.map Φ) (m + 1)) := by
        rw [← hsq]; infer_instance
      exact IsIso.of_isIso_comp_left (homologyMap (shuffleMap _) (m + 1)) _
    -- Step 4: the diagonal.
    have hsq := congrArg (fun f => homologyMap ((alternatingFaceMapComplex _).map f) (m + 1))
      (diag_nablaBisZMap_square R φ m)
    simp only [Functor.map_comp, homologyMap_comp] at hsq
    have : IsIso (homologyMap ((alternatingFaceMapComplex _).map (nablaBisZDiagIso R B m).hom) (m + 1) ≫
        homologyMap (redChainsMap R (GammaSpace.nablaLevelMap φ (m + 1))) (m + 1)) := by
      rw [← hsq]
      have : IsIso (homologyMap (F₂.map Φ) (m + 1)) := hF₂
      change IsIso (homologyMap (F₂.map Φ) (m + 1) ≫ _)
      infer_instance
    have hiso : IsIso (homologyMap ((alternatingFaceMapComplex _).map (nablaBisZDiagIso R B m).hom)
        (m + 1)) := by infer_instance
    exact IsIso.of_isIso_comp_left (homologyMap ((alternatingFaceMapComplex _).map
      (nablaBisZDiagIso R B m).hom) (m + 1)) _


/-- **Bottom reduced homology isomorphisms on every level.** -/
theorem isIso_redHomology_nablaLevelMap (R : ModuleCat.{u} ℤ)
    (P : ∀ {B B' : GammaSpace.{u}}, (B ⟶ B') → Prop)
    (hP : ∀ {B B' : GammaSpace.{u}} (φ : B ⟶ B') (a : SimplexCategoryᵒᵖ), P φ → P (gammaShiftHom φ a))
    (h1 : ∀ {B B' : GammaSpace.{u}} (φ : B ⟶ B'), P φ →
      IsIso (homologyMap (redChainsMap R (GammaSpace.nablaLevelMap φ 1)) 1)) :
    ∀ n : ℕ, ∀ {B B' : GammaSpace.{u}} (φ : B ⟶ B'), P φ →
      IsIso (homologyMap (redChainsMap R (GammaSpace.nablaLevelMap φ (n + 1))) (n + 1)) := by
  intro n
  induction n with
  | zero => exact h1
  | succ n ih =>
    intro B B' φ hφ
    exact isIso_redHomology_nablaLevelMap_step R (n + 1) φ fun q => ih _ (hP φ _ hφ)

/-- **The same, starting from the bottom reduced homology `H̃₀` of the zeroth level.** -/
theorem isIso_redHomology_nablaLevelMap_of_zero (R : ModuleCat.{u} ℤ)
    (P : ∀ {B B' : GammaSpace.{u}}, (B ⟶ B') → Prop)
    (hP : ∀ {B B' : GammaSpace.{u}} (φ : B ⟶ B') (a : SimplexCategoryᵒᵖ), P φ → P (gammaShiftHom φ a))
    (h0 : ∀ {B B' : GammaSpace.{u}} (φ : B ⟶ B'), P φ →
      IsIso (homologyMap (redChainsMap R (GammaSpace.nablaLevelMap φ 0)) 0)) :
    ∀ n : ℕ, ∀ {B B' : GammaSpace.{u}} (φ : B ⟶ B'), P φ →
      IsIso (homologyMap (redChainsMap R (GammaSpace.nablaLevelMap φ n)) n) := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    intro B B' φ hφ
    exact isIso_redHomology_nablaLevelMap_step R n φ fun q => ih _ (hP φ _ hφ)

end StableAdams.ConnectiveComplexKTheory.HZ
