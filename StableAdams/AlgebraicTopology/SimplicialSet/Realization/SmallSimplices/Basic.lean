module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HypercoverDescent.SingularAugmentation
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Bisimplicial.DiagonalWeakEquivalence
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.ProductCoproduct
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Small singular simplices and the reduction of singular Čech descent

For a space `T` and a family `𝒱` of subsets:

* `smallSub 𝒱 : (Sing T).Subcomplex`, the singular simplices with image in some member of `𝒱`;
* for a simplicial space `Z` with augmentation `ε : Z ⟶ const T`, `smallBis ε 𝒱` is the
  sub-bisimplicial set of `Sing Z` of simplices whose image in `T` is `𝒱`-small, with inclusion
  `smallι ε 𝒱 : smallBis ε 𝒱 ⟶ singBis Z` and column augmentation
  `ψ ε 𝒱 : smallBis ε 𝒱 ⟶ const (smallSub 𝒱)`;
* **`isWeak_singAug_of_small`**: `singAug ε` is a weak equivalence if
  (1) `diag (ψ ε 𝒱)` is one,
  (2) every row inclusion `smallι` is one (small simplices in each `Z_m`), and
  (3) `smallSub 𝒱 ⟶ Sing T` is one (small simplices in `T`).
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

namespace SmallSimplices

open StableAdams.SimplicialSpaceRealization StableAdams.GammaSpaceHomotopyTheory.Bisimplicial SingDescent

/-- The singular-simplex face formula. -/
lemma equiv_map (T : TopCat.{u}) {n n' : SimplexCategoryᵒᵖ} (θ : n ⟶ n')
    (σ : (TopCat.toSSet.obj T).obj n) (x : Convexity.StdSimplex ℝ (Fin (n'.unop.len + 1))) :
    T.toSSetObjEquiv n' ((TopCat.toSSet.obj T).map θ σ) x =
      T.toSSetObjEquiv n σ (Convexity.StdSimplex.map θ.unop.toOrderHom x) := rfl

/-- Singular simplices of a composite. -/
lemma equiv_comp {T T' : TopCat.{u}} (f : T ⟶ T') {n : SimplexCategoryᵒᵖ}
    (σ : (TopCat.toSSet.obj T).obj n) (x : Convexity.StdSimplex ℝ (Fin (n.unop.len + 1))) :
    T'.toSSetObjEquiv n ((TopCat.toSSet.map f).app n σ) x = f (T.toSSetObjEquiv n σ x) := rfl

variable {T : TopCat.{u}} (𝒱 : Set (Set T))

/-- A singular simplex is `𝒱`-small if its image lies in a member of `𝒱`. -/
def Small {n : SimplexCategoryᵒᵖ} (σ : (TopCat.toSSet.obj T).obj n) : Prop :=
  ∃ V ∈ 𝒱, ∀ x, T.toSSetObjEquiv n σ x ∈ V

lemma small_map {n n' : SimplexCategoryᵒᵖ} (θ : n ⟶ n') {σ : (TopCat.toSSet.obj T).obj n}
    (h : Small 𝒱 σ) : Small 𝒱 ((TopCat.toSSet.obj T).map θ σ) := by
  obtain ⟨V, hV, hσ⟩ := h
  exact ⟨V, hV, fun x => hσ _⟩

/-- **The subcomplex of `𝒱`-small singular simplices.** -/
def smallSub : (TopCat.toSSet.obj T).Subcomplex where
  obj _ := {σ | Small 𝒱 σ}
  map θ _ h := small_map 𝒱 θ h

variable {Z : SimplexCategoryᵒᵖ ⥤ TopCat.{u}} (ε : Z ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T)

/-- The row subcomplex of simplices with small image. -/
def rowSub (m : SimplexCategoryᵒᵖ) : (TopCat.toSSet.obj (Z.obj m)).Subcomplex where
  obj n := {σ | Small 𝒱 ((TopCat.toSSet.map (ε.app m)).app n σ)}
  map θ σ h := by
    obtain ⟨V, hV, hσ⟩ := h
    exact ⟨V, hV, fun x => hσ _⟩

lemma ε_comp {m m' : SimplexCategoryᵒᵖ} (α : m ⟶ m') : Z.map α ≫ ε.app m' = ε.app m :=
  (ε.naturality α).trans (Category.comp_id _)

lemma rowSub_map {m m' : SimplexCategoryᵒᵖ} (α : m ⟶ m') {n : SimplexCategoryᵒᵖ}
    {σ : (TopCat.toSSet.obj (Z.obj m)).obj n} (h : σ ∈ (rowSub 𝒱 ε m).obj n) :
    (TopCat.toSSet.map (Z.map α)).app n σ ∈ (rowSub 𝒱 ε m').obj n := by
  change Small 𝒱 ((TopCat.toSSet.map (ε.app m')).app n ((TopCat.toSSet.map (Z.map α)).app n σ))
  rw [← NatTrans.comp_app_apply, ← Functor.map_comp, ε_comp]
  exact h

/-- **The small sub-bisimplicial set.** -/
def smallBis : BisSet.{u} where
  obj m := (rowSub 𝒱 ε m).toSSet
  map {m m'} α :=
    { app := fun n => ↾fun σ => ⟨(TopCat.toSSet.map (Z.map α)).app n σ.1, rowSub_map 𝒱 ε α σ.2⟩
      naturality := fun n n' θ => by
        ext σ
        refine Subtype.ext ?_
        exact NatTrans.naturality_apply (TopCat.toSSet.map (Z.map α)) θ σ.1 }
  map_id m := by
    ext n σ
    apply Subtype.ext
    change (TopCat.toSSet.map (Z.map (𝟙 m))).app n σ.1 = σ.1
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    rfl
  map_comp {m m' m''} α β := by
    ext n σ
    apply Subtype.ext
    change (TopCat.toSSet.map (Z.map (α ≫ β))).app n σ.1 =
      (TopCat.toSSet.map (Z.map β)).app n ((TopCat.toSSet.map (Z.map α)).app n σ.1)
    rw [Functor.map_comp, Functor.map_comp]
    rfl

/-- The inclusion `smallBis ⟶ Sing Z`. -/
def smallι : smallBis 𝒱 ε ⟶ Z ⋙ TopCat.toSSet where
  app m := (rowSub 𝒱 ε m).ι
  naturality _ _ _ := rfl

/-- The column augmentation to the constant small simplices of `T`. -/
def ψ : smallBis 𝒱 ε ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (smallSub 𝒱).toSSet where
  app m :=
    { app := fun n => ↾fun σ => ⟨(TopCat.toSSet.map (ε.app m)).app n σ.1, σ.2⟩
      naturality := fun n n' θ => by
        ext σ
        refine Subtype.ext ?_
        exact NatTrans.naturality_apply (TopCat.toSSet.map (ε.app m)) θ σ.1 }
  naturality {m m'} α := by
    ext n σ
    apply Subtype.ext
    change (TopCat.toSSet.map (ε.app m')).app n ((TopCat.toSSet.map (Z.map α)).app n σ.1) =
      (TopCat.toSSet.map (ε.app m)).app n σ.1
    rw [← NatTrans.comp_app_apply, ← Functor.map_comp, ε_comp]

/-- `diag` of the constant bisimplicial set. -/
def diagConst (K : SSet.{u}) : diag.obj ((Functor.const SimplexCategoryᵒᵖ).obj K) ≅ K :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {k k'} θ => by
    ext x
    rfl)

/-- **The comparison square.** -/
lemma square : diag.map (smallι 𝒱 ε) ≫ singAug ε =
    diag.map (ψ 𝒱 ε) ≫ (diagConst _).hom ≫ (smallSub 𝒱).ι := by
  ext k σ
  rfl

/-- **Singular-form descent from the column map and small simplices.** -/
theorem isWeak_singAug_of_small (hcol : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (diag.map (ψ 𝒱 ε)))
    (hrow : ∀ m, StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (rowSub 𝒱 ε m).ι)
    (hT : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (smallSub 𝒱).ι) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (singAug ε) := by
  have hι : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (diag.map (smallι 𝒱 ε)) :=
    DiagonalWE.isWeak_diag_of_rowwise _ hrow
  have hR : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (diag.map (ψ 𝒱 ε) ≫ (diagConst _).hom ≫
      (smallSub 𝒱).ι) := by
    have hT' : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (SSet.toTop.map (smallSub 𝒱).ι).hom := hT
    have hcol' : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (SSet.toTop.map (diag.map (ψ 𝒱 ε))).hom := hcol
    have hiso : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (SSet.toTop.map (diagConst (smallSub 𝒱).toSSet).hom).hom :=
      StableAdams.SimplicialSpaceRealization.isWeak_of_homeomorph (TopCat.homeoOfIso (SSet.toTop.mapIso (diagConst _)))
    change StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (SSet.toTop.map _).hom
    rw [Functor.map_comp, Functor.map_comp, TopCat.hom_comp, TopCat.hom_comp]
    exact StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.comp (StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.comp hT' hiso) hcol'
  rw [← square] at hR
  change StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (SSet.toTop.map _).hom at hR
  rw [Functor.map_comp, TopCat.hom_comp] at hR
  exact StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_comp_right hι hR

end SmallSimplices

end StableAdams.EtaleHomotopyType
