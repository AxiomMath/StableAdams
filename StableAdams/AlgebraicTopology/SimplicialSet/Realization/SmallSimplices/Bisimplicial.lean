module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SmallSimplices.Basic
import Mathlib.SetTheory.ZFC.PSet
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Bisimplicial.DiagonalWeakEquivalence
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SmallSimplices.CechDescent
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Small sub-bisimplicial sets for compatible families of covers

Let `Z : Δᵒᵖ ⥤ TopCat` and let `𝒲 m` be a family of subsets of each level `Z_m`, compatible with
the simplicial operators (`IsCompat`: every operator maps a member into a member).

* `bsm 𝒲 : BisSet`, with rows the small subcomplexes `smallSub (𝒲 m) ⊆ Sing Z_m`, and its inclusion
  `bsmι 𝒲 : bsm 𝒲 ⟶ Z ⋙ Sing`;
* `isWeak_diag_bsmι`: if every `𝒲 m` is an open cover, `diag (bsmι 𝒲)` is a weak equivalence (rows
  by the small-simplex theorem, then the diagonal lemma);
* `bsmMap g`: for `g : Z ⟶ Z'` carrying members into members, the induced map of small
  sub-bisimplicial sets, compatible with the inclusions.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial Set

namespace StableAdams.EtaleHomotopyType

namespace SmallSimplices

open StableAdams.SimplicialSpaceRealization StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

variable {Z Z' : SimplexCategoryᵒᵖ ⥤ TopCat.{u}}

/-- Compatibility of a family of covers with the simplicial operators. -/
def IsCompat (𝒲 : ∀ m : SimplexCategoryᵒᵖ, Set (Set (Z.obj m))) : Prop :=
  ∀ {m m' : SimplexCategoryᵒᵖ} (α : m ⟶ m'), ∀ W ∈ 𝒲 m, ∃ W' ∈ 𝒲 m', Z.map α '' W ⊆ W'

variable (𝒲 : ∀ m : SimplexCategoryᵒᵖ, Set (Set (Z.obj m))) (h𝒲 : IsCompat 𝒲)

include h𝒲 in
lemma small_map_level {m m' : SimplexCategoryᵒᵖ} (α : m ⟶ m') {n : SimplexCategoryᵒᵖ}
    {σ : (TopCat.toSSet.obj (Z.obj m)).obj n} (hσ : Small (𝒲 m) σ) :
    Small (𝒲 m') ((TopCat.toSSet.map (Z.map α)).app n σ) := by
  obtain ⟨W, hW, h⟩ := hσ
  obtain ⟨W', hW', hsub⟩ := h𝒲 α W hW
  exact ⟨W', hW', fun x => hsub ⟨_, h x, rfl⟩⟩

/-- **The small sub-bisimplicial set.** -/
def bsm : BisSet.{u} where
  obj m := (smallSub (𝒲 m)).toSSet
  map {m m'} α := SSet.Subcomplex.lift ((smallSub (𝒲 m)).ι ≫ TopCat.toSSet.map (Z.map α)) (by
    rintro n _ ⟨σ, rfl⟩
    exact small_map_level 𝒲 h𝒲 α σ.2)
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

/-- The inclusion `bsm 𝒲 ⟶ Sing Z`. -/
def bsmι : bsm 𝒲 h𝒲 ⟶ Z ⋙ TopCat.toSSet where
  app m := (smallSub (𝒲 m)).ι
  naturality _ _ _ := rfl

/-- **The small sub-bisimplicial set is weakly equivalent to `Sing Z` on diagonals.** -/
theorem isWeak_diag_bsmι (hopen : ∀ m, ∀ W ∈ 𝒲 m, IsOpen W) (hcov : ∀ m, ⋃₀ 𝒲 m = univ) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (diag.map (bsmι 𝒲 h𝒲)) :=
  DiagonalWE.isWeak_diag_of_rowwise _ fun m =>
    isWeak_smallSub (Z.obj m) (𝒲 m) (hopen m) (hcov m)

variable {𝒲} (𝒲' : ∀ m : SimplexCategoryᵒᵖ, Set (Set (Z'.obj m))) (h𝒲' : IsCompat 𝒲')
  (g : Z ⟶ Z') (hg : ∀ m, ∀ W ∈ 𝒲 m, ∃ W' ∈ 𝒲' m, g.app m '' W ⊆ W')

include hg in
lemma small_g {m : SimplexCategoryᵒᵖ} {n : SimplexCategoryᵒᵖ}
    {σ : (TopCat.toSSet.obj (Z.obj m)).obj n} (hσ : Small (𝒲 m) σ) :
    Small (𝒲' m) ((TopCat.toSSet.map (g.app m)).app n σ) := by
  obtain ⟨W, hW, h⟩ := hσ
  obtain ⟨W', hW', hsub⟩ := hg m W hW
  exact ⟨W', hW', fun x => hsub ⟨_, h x, rfl⟩⟩

/-- **The induced map of small sub-bisimplicial sets.** -/
def bsmMap : bsm 𝒲 h𝒲 ⟶ bsm 𝒲' h𝒲' where
  app m := SSet.Subcomplex.lift ((smallSub (𝒲 m)).ι ≫ TopCat.toSSet.map (g.app m)) (by
    rintro n _ ⟨σ, rfl⟩
    exact small_g 𝒲' g hg σ.2)
  naturality {m m'} α := by
    ext n σ
    apply Subtype.ext
    change (TopCat.toSSet.map (g.app m')).app n ((TopCat.toSSet.map (Z.map α)).app n σ.1) =
      (TopCat.toSSet.map (Z'.map α)).app n ((TopCat.toSSet.map (g.app m)).app n σ.1)
    rw [← NatTrans.comp_app_apply, ← Functor.map_comp, ← NatTrans.comp_app_apply,
      ← Functor.map_comp, g.naturality]

lemma bsmMap_ι : bsmMap h𝒲 𝒲' h𝒲' g hg ≫ bsmι 𝒲' h𝒲' =
    bsmι 𝒲 h𝒲 ≫ Functor.whiskerRight g TopCat.toSSet := rfl

/-- **Diagonal descent from the small map.** If the small map is a weak equivalence on diagonals,
so is `diag Sing g` (for open covers). -/
theorem isWeak_diag_sing_of_bsm (hopen : ∀ m, ∀ W ∈ 𝒲 m, IsOpen W) (hcov : ∀ m, ⋃₀ 𝒲 m = univ)
    (hopen' : ∀ m, ∀ W ∈ 𝒲' m, IsOpen W) (hcov' : ∀ m, ⋃₀ 𝒲' m = univ)
    (h : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (diag.map (bsmMap h𝒲 𝒲' h𝒲' g hg))) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (diag.map (Functor.whiskerRight g TopCat.toSSet)) := by
  have h1 := isWeak_diag_bsmι 𝒲 h𝒲 hopen hcov
  have h2 := isWeak_diag_bsmι 𝒲' h𝒲' hopen' hcov'
  have sq := congrArg (fun φ => (SSet.toTop.map (diag.map φ)).hom) (bsmMap_ι h𝒲 𝒲' h𝒲' g hg)
  simp only [Functor.map_comp, TopCat.hom_comp] at sq
  have hL : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence ((SSet.toTop.map (diag.map (bsmι 𝒲' h𝒲'))).hom.comp
      (SSet.toTop.map (diag.map (bsmMap h𝒲 𝒲' h𝒲' g hg))).hom) :=
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.comp h2 h
  rw [sq] at hL
  exact StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_comp_right h1 hL

end SmallSimplices

end StableAdams.EtaleHomotopyType
