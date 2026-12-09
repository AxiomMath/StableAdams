module

public import StableAdams.Topology.CWComplex.Abstract.SequentialAttachment
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SingularCubicalEquiv
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Singular chains and homology of sequential unions

Generic part (`HomologyColimit`). In an abelian category `C` with exact colimits of shape `J`,
the homology functor `ShortComplex.homologyFunctor C` and every homology functor
`HomologicalComplex.homologyFunctor C c n` preserve colimits of shape `J`
(`preservesColimitsOfShape_homologyFunctor`). The proof applies `homologyMap_mapNatTrans` to the
natural transformations `evaluation j ⟶ colim` of exact functors on the short complex of functors.
`ModuleCat R` has exact sequential colimits (AB5, transported along `ℕ ≌ AsSmall ℕ`).

Singular part. For a sequence of spaces `F : ℕ ⥤ TopCat` with a cocone `c` (the stages
`F j ⟶ X = c.pt`) whose legs are injective and such that every continuous singular simplex of `X`
factors continuously through a stage, and any commutative ring `R`:
* in each degree, the singular chain modules `C_n(F j; R) ⟶ C_n(X; R)` induced by the inclusions
  form a colimit cocone (`isColimitChainsDeg`), hence so do the singular chain complexes
  (`isColimitChains`);
* in each degree, the singular homology modules `H_n(F j; R) ⟶ H_n(X; R)` form a colimit cocone
  (`isColimitHomology`); in particular `colim_j H_n(F j; R) ≅ H_n(X; R)` compatibly with the
  inclusions.
No field or flatness hypothesis on `R` is used.

Localization unions. Both closed weak-final union models satisfy the hypotheses by the retained
compact-smallness theorem: the ordinary sequential colimit `CWHEP.Colim f` of closed embeddings
with closed new points (in particular of categorical CW attachment steps, `CWCat.IsCatAttachStep`)
and the weak union `Telescope.Union S` of closed inclusions of Hausdorff stages.
-/

open CategoryTheory Limits Simplicial Opposite

universe u

namespace StableAdams.ArithmeticFractureSquare.SeqUnion

/-! ### Generic: homology commutes with exact colimits -/

section HomologyColimit

variable {C : Type*} [Category C] [Abelian C] {J : Type*} [Category J]
  [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]

/-- The colimit insertion `evaluation j ⟶ colim`, a natural transformation of exact functors. -/
@[simps]
noncomputable def evalToColim (j : J) : (evaluation J C).obj j ⟶ colim where
  app F := colimit.ι F j
  naturality _ _ φ := by simp

/-- **Homology of short complexes commutes with colimits of shape `J`**, for the canonical
colimit cocone. -/
noncomputable def isColimitHomologyMapCocone (S : J ⥤ ShortComplex C) :
    IsColimit ((ShortComplex.homologyFunctor C).mapCocone (ShortComplex.colimitCocone S)) := by
  let T := (ShortComplex.functorEquivalence J C).inverse.obj S
  let φ : ∀ j, (S.obj j).homology ≅ T.homology.obj j := fun j =>
    T.mapHomologyIso ((evaluation J C).obj j)
  let Φ : S ⋙ ShortComplex.homologyFunctor C ≅ T.homology :=
    NatIso.ofComponents φ (fun {j j'} f => by
      have h := T.homologyMap_mapNatTrans ((evaluation J C).map f)
      change ShortComplex.homologyMap (S.map f) = _ at h
      change ShortComplex.homologyMap (S.map f) ≫ (φ j').hom = (φ j).hom ≫ T.homology.map f
      rw [← Iso.eq_comp_inv, Category.assoc]
      exact h)
  let ψ := T.mapHomologyIso (colim : (J ⥤ C) ⥤ C)
  have h0 : IsColimit ((Cocone.precompose Φ.hom).obj (colimit.cocone T.homology)) :=
    (IsColimit.precomposeHomEquiv Φ _).symm (colimit.isColimit _)
  refine IsColimit.ofIsoColimit h0 (Cocone.ext ψ.symm (fun j => ?_))
  have h := T.homologyMap_mapNatTrans (evalToColim j)
  change ShortComplex.homologyMap ((ShortComplex.colimitCocone S).ι.app j) = _ at h
  change (Φ.hom.app j ≫ colimit.ι T.homology j) ≫ ψ.inv =
    ShortComplex.homologyMap ((ShortComplex.colimitCocone S).ι.app j)
  rw [h, Category.assoc]
  rfl

/-- Homology of short complexes preserves colimits of shape `J`. -/
noncomputable instance preservesColimitsOfShape_shortComplexHomology :
    PreservesColimitsOfShape J (ShortComplex.homologyFunctor C) :=
  ⟨fun {S} => preservesColimit_of_preserves_colimit_cocone
    (ShortComplex.isColimitColimitCocone S) (isColimitHomologyMapCocone S)⟩

variable {ι : Type*} (c : ComplexShape ι)

/-- The short complex functor `K ↦ K.sc n` preserves colimits (computed degreewise). -/
noncomputable instance preservesColimitsOfShape_shortComplexFunctor (n : ι) :
    PreservesColimitsOfShape J (HomologicalComplex.shortComplexFunctor C c n) :=
  ⟨fun {_} => ⟨fun {_} hs => ⟨ShortComplex.isColimitOfIsColimitπ _
    (isColimitOfPreserves (HomologicalComplex.eval C c (c.prev n)) hs)
    (isColimitOfPreserves (HomologicalComplex.eval C c n) hs)
    (isColimitOfPreserves (HomologicalComplex.eval C c (c.next n)) hs)⟩⟩⟩

/-- **Homology commutes with exact colimits**: `H_n` preserves colimits of shape `J`. -/
noncomputable instance preservesColimitsOfShape_homologyFunctor (n : ι) :
    PreservesColimitsOfShape J (HomologicalComplex.homologyFunctor C c n) :=
  preservesColimitsOfShape_of_natIso (HomologicalComplex.homologyFunctorIso C c n).symm

end HomologyColimit

/-- `ModuleCat R` has exact sequential colimits (AB5 transported along `ℕ ≌ AsSmall ℕ`). -/
instance hasExactColimitsOfShape_nat (R : Type u) [Ring R] :
    HasExactColimitsOfShape ℕ (ModuleCat.{u} R) := by
  have : IsFiltered (AsSmall.{u} ℕ) := IsFiltered.of_equivalence AsSmall.equiv
  exact HasExactColimitsOfShape.of_domain_equivalence (C := ModuleCat.{u} R)
    (AsSmall.equiv.{0, 0, u} (C := ℕ)).symm

/-! ### Singular chains of a sequential union -/

section Singular

open StableAdams.ArithmeticFractureSquare.SingularCounitTriad

variable (R : Type u) [CommRing R]

/-- Singular chains with coefficients in `R`: `X ↦ C_*(Sing X; R)`. -/
noncomputable abbrev chainsF : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} R) ℕ :=
  TopCat.toSSet ⋙ (SSet.chainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)

/-- The chain map induced by a continuous map is the map of singular simplicial sets. -/
lemma chainsF_map {X Y : TopCat.{u}} (g : X ⟶ Y) :
    (chainsF R).map g = SSet.chainComplexMap (TopCat.toSSet.map g) (ModuleCat.of R R) := rfl

variable {R}

/-- An injective continuous map is injective on singular simplices. -/
theorem injective_toSSet_map {A B : TopCat.{u}} (g : A ⟶ B) (hg : Function.Injective g)
    (n : SimplexCategoryᵒᵖ) : Function.Injective ((TopCat.toSSet.map g).app n) := by
  intro τ τ' h
  apply (A.toSSetObjEquiv n).injective
  have h' := congrArg (B.toSSetObjEquiv n) h
  rw [toSSetObjEquiv_map, toSSetObjEquiv_map] at h'
  ext t
  exact hg (congrArg (fun k : C(_, B) => k t) h')

lemma toSSet_map_app_comp {A B D : TopCat.{u}} (f : A ⟶ B) (g : B ⟶ D) (n : SimplexCategoryᵒᵖ)
    (z : (TopCat.toSSet.obj A).obj n) :
    (TopCat.toSSet.map g).app n ((TopCat.toSSet.map f).app n z) =
      (TopCat.toSSet.map (f ≫ g)).app n z := by
  rw [Functor.map_comp]
  rfl

/-- The structure model `Convexity.StdSimplex ℝ M` of the standard simplex on a finite type is
homeomorphic to the set model `stdSimplex ℝ M`. -/
private noncomputable def toStdSimplexSet (M : Type*) [Fintype M] :
    Convexity.StdSimplex ℝ M ≃ₜ stdSimplex ℝ M where
  toFun w := ⟨w.weights, fun i ↦ w.weights_nonneg i, w.total_of_fintype⟩
  invFun x :=
    { weights := Finsupp.equivFunOnFinite.symm x.1
      nonneg := fun i ↦ by simpa using x.2.1 i
      total := by simpa [Finsupp.sum_fintype] using x.2.2 }
  left_inv w := by ext; simp
  right_inv x := by ext; simp
  continuous_toFun :=
    Continuous.subtype_mk (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ M).continuous _
  continuous_invFun := by
    rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ M).continuous_iff]
    exact continuous_subtype_val.congr fun x ↦ by ext; simp

variable {F : ℕ ⥤ TopCat.{u}} (c : Cocone F)

/-- The simplex form of the factorization hypothesis. -/
theorem exists_simplex
    (hfac : ∀ (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 1)), c.pt)),
      ∃ (j : ℕ) (τ : C(stdSimplex ℝ (Fin (n + 1)), F.obj j)), (c.ι.app j).hom.comp τ = σ)
    (n : ℕ) (σ : (TopCat.toSSet.obj c.pt) _⦋n⦌) :
    ∃ (j : ℕ) (τ : (TopCat.toSSet.obj (F.obj j)) _⦋n⦌),
      (TopCat.toSSet.map (c.ι.app j)).app _ τ = σ := by
  obtain ⟨j, τ, hτ⟩ := hfac n ((c.pt.toSSetObjEquiv _ σ).comp
    ⟨_, (toStdSimplexSet (Fin (n + 1))).symm.continuous⟩)
  refine ⟨j, ((F.obj j).toSSetObjEquiv _).symm
    (τ.comp ⟨_, (toStdSimplexSet (Fin (n + 1))).continuous⟩), ?_⟩
  apply (c.pt.toSSetObjEquiv _).injective
  rw [toSSetObjEquiv_map, Equiv.apply_symm_apply, ← ContinuousMap.comp_assoc, hτ]
  exact ContinuousMap.ext fun w =>
    congrArg (c.pt.toSSetObjEquiv _ σ) ((toStdSimplexSet (Fin (n + 1))).symm_apply_apply w)

/-- Two stage simplices with the same image in `X` give the same element of any cocone. -/
theorem ι_comp_eq_of_eq (hinj : ∀ j, Function.Injective (c.ι.app j)) {n : ℕ}
    (t : Cocone (F ⋙ chainsF R ⋙ HomologicalComplex.eval _ _ n)) {j j' : ℕ}
    (x : (TopCat.toSSet.obj (F.obj j)) _⦋n⦌) (x' : (TopCat.toSSet.obj (F.obj j')) _⦋n⦌)
    (h : (TopCat.toSSet.map (c.ι.app j)).app _ x = (TopCat.toSSet.map (c.ι.app j')).app _ x') :
    (TopCat.toSSet.obj (F.obj j)).ιChainComplex (R := ModuleCat.of R R) x ≫ t.ι.app j =
      (TopCat.toSSet.obj (F.obj j')).ιChainComplex (R := ModuleCat.of R R) x' ≫ t.ι.app j' := by
  have hj : j ≤ max j j' := le_max_left _ _
  have hj' : j' ≤ max j j' := le_max_right _ _
  rw [← t.w (homOfLE hj), ← t.w (homOfLE hj')]
  change _ ≫ ((chainsF R).map (F.map (homOfLE hj))).f n ≫ _ =
    _ ≫ ((chainsF R).map (F.map (homOfLE hj'))).f n ≫ _
  rw [chainsF_map, chainsF_map, SSet.ι_chainComplexMap_f_assoc, SSet.ι_chainComplexMap_f_assoc]
  congr 2
  apply injective_toSSet_map (c.ι.app (max j j')) (hinj _)
  rw [toSSet_map_app_comp, toSSet_map_app_comp, c.w, c.w]
  exact h

/-- A chosen stage through which a simplex factors. -/
noncomputable def stageOf
    (hfac : ∀ (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 1)), c.pt)),
      ∃ (j : ℕ) (τ : C(stdSimplex ℝ (Fin (n + 1)), F.obj j)), (c.ι.app j).hom.comp τ = σ)
    {n : ℕ} (σ : (TopCat.toSSet.obj c.pt) _⦋n⦌) : ℕ :=
  Classical.choose (exists_simplex c hfac n σ)

/-- A chosen lift of a simplex to `stageOf`. -/
noncomputable def liftOf
    (hfac : ∀ (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 1)), c.pt)),
      ∃ (j : ℕ) (τ : C(stdSimplex ℝ (Fin (n + 1)), F.obj j)), (c.ι.app j).hom.comp τ = σ)
    {n : ℕ} (σ : (TopCat.toSSet.obj c.pt) _⦋n⦌) :
    (TopCat.toSSet.obj (F.obj (stageOf c hfac σ))) _⦋n⦌ :=
  Classical.choose (Classical.choose_spec (exists_simplex c hfac n σ))

lemma map_liftOf
    (hfac : ∀ (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 1)), c.pt)),
      ∃ (j : ℕ) (τ : C(stdSimplex ℝ (Fin (n + 1)), F.obj j)), (c.ι.app j).hom.comp τ = σ)
    {n : ℕ} (σ : (TopCat.toSSet.obj c.pt) _⦋n⦌) :
    (TopCat.toSSet.map (c.ι.app (stageOf c hfac σ))).app _ (liftOf c hfac σ) = σ :=
  Classical.choose_spec (Classical.choose_spec (exists_simplex c hfac n σ))

/-- The descended map `C_n(X; R) ⟶ t`, `[σ] ↦ t_j[τ]` for a chosen lift `τ` of `σ`. -/
noncomputable def chainsDesc
    (hfac : ∀ (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 1)), c.pt)),
      ∃ (j : ℕ) (τ : C(stdSimplex ℝ (Fin (n + 1)), F.obj j)), (c.ι.app j).hom.comp τ = σ)
    (n : ℕ) (t : Cocone (F ⋙ chainsF R ⋙ HomologicalComplex.eval _ _ n)) :
    ((chainsF R).obj c.pt).X n ⟶ t.pt :=
  Cofan.IsColimit.desc
    ((TopCat.toSSet.obj c.pt).isColimitChainComplexXCofan (ModuleCat.of R R) n)
    (fun σ => (TopCat.toSSet.obj (F.obj (stageOf c hfac σ))).ιChainComplex
      (R := ModuleCat.of R R) (liftOf c hfac σ) ≫ t.ι.app (stageOf c hfac σ))

lemma ι_chainsDesc
    (hfac : ∀ (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 1)), c.pt)),
      ∃ (j : ℕ) (τ : C(stdSimplex ℝ (Fin (n + 1)), F.obj j)), (c.ι.app j).hom.comp τ = σ)
    (n : ℕ) (t : Cocone (F ⋙ chainsF R ⋙ HomologicalComplex.eval _ _ n))
    (σ : (TopCat.toSSet.obj c.pt) _⦋n⦌) :
    (TopCat.toSSet.obj c.pt).ιChainComplex (R := ModuleCat.of R R) σ ≫ chainsDesc c hfac n t =
      (TopCat.toSSet.obj (F.obj (stageOf c hfac σ))).ιChainComplex
        (R := ModuleCat.of R R) (liftOf c hfac σ) ≫ t.ι.app (stageOf c hfac σ) :=
  Cofan.IsColimit.fac _ _ σ

/-- **Degreewise, singular chains of `X` are the colimit of the chains of the stages**, along
the maps induced by the inclusions. -/
noncomputable def isColimitChainsDeg (hinj : ∀ j, Function.Injective (c.ι.app j))
    (hfac : ∀ (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 1)), c.pt)),
      ∃ (j : ℕ) (τ : C(stdSimplex ℝ (Fin (n + 1)), F.obj j)), (c.ι.app j).hom.comp τ = σ)
    (n : ℕ) :
    IsColimit ((HomologicalComplex.eval _ _ n).mapCocone ((chainsF R).mapCocone c)) where
  desc t := chainsDesc c hfac n t
  fac t j := by
    apply SSet.chainComplex_hom_ext
    intro x
    change _ ≫ ((chainsF R).map (c.ι.app j)).f n ≫ chainsDesc c hfac n t = _
    rw [chainsF_map, SSet.ι_chainComplexMap_f_assoc]
    erw [ι_chainsDesc]
    exact ι_comp_eq_of_eq c hinj t _ _ (map_liftOf c hfac _)
  uniq t m hm := by
    apply SSet.chainComplex_hom_ext
    intro σ
    change _ ≫ m = _ ≫ chainsDesc c hfac n t
    rw [ι_chainsDesc]
    have h1 := hm (stageOf c hfac σ)
    change ((chainsF R).map (c.ι.app (stageOf c hfac σ))).f n ≫ m = _ at h1
    rw [← h1, chainsF_map, SSet.ι_chainComplexMap_f_assoc, map_liftOf]
    rfl

/-- **Singular chain complexes of `X` are the colimit of those of the stages.** -/
noncomputable def isColimitChains (hinj : ∀ j, Function.Injective (c.ι.app j))
    (hfac : ∀ (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 1)), c.pt)),
      ∃ (j : ℕ) (τ : C(stdSimplex ℝ (Fin (n + 1)), F.obj j)), (c.ι.app j).hom.comp τ = σ) :
    IsColimit ((chainsF R).mapCocone c) :=
  HomologicalComplex.isColimitOfEval _ _ (fun n => isColimitChainsDeg c hinj hfac n)

/-- **Singular homology of `X` is the colimit of the homology of the stages**, in every degree,
along the maps induced by the inclusions. -/
noncomputable def isColimitHomology (hinj : ∀ j, Function.Injective (c.ι.app j))
    (hfac : ∀ (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 1)), c.pt)),
      ∃ (j : ℕ) (τ : C(stdSimplex ℝ (Fin (n + 1)), F.obj j)), (c.ι.app j).hom.comp τ = σ)
    (n : ℕ) :
    IsColimit ((HomologicalComplex.homologyFunctor _ _ n).mapCocone ((chainsF R).mapCocone c)) :=
  isColimitOfPreserves _ (isColimitChains c hinj hfac)

/-- The identification `colim_j H_n(X_j; R) ≅ H_n(X; R)`. -/
noncomputable def homologyColimitIso (hinj : ∀ j, Function.Injective (c.ι.app j))
    (hfac : ∀ (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 1)), c.pt)),
      ∃ (j : ℕ) (τ : C(stdSimplex ℝ (Fin (n + 1)), F.obj j)), (c.ι.app j).hom.comp τ = σ)
    (n : ℕ) :
    colimit (F ⋙ chainsF R ⋙ HomologicalComplex.homologyFunctor _ _ n) ≅
      ((chainsF R).obj c.pt).homology n :=
  (colimit.isColimit _).coconePointUniqueUpToIso (isColimitHomology c hinj hfac n)

@[reassoc (attr := simp)]
lemma ι_homologyColimitIso_hom (hinj : ∀ j, Function.Injective (c.ι.app j))
    (hfac : ∀ (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 1)), c.pt)),
      ∃ (j : ℕ) (τ : C(stdSimplex ℝ (Fin (n + 1)), F.obj j)), (c.ι.app j).hom.comp τ = σ)
    (n : ℕ) (j : ℕ) :
    colimit.ι (F ⋙ chainsF R ⋙ HomologicalComplex.homologyFunctor _ _ n) j ≫
        (homologyColimitIso c hinj hfac n).hom =
      HomologicalComplex.homologyMap ((chainsF R).map (c.ι.app j)) n :=
  IsColimit.comp_coconePointUniqueUpToIso_hom _ _ _

end Singular

/-! ### The closed weak-final unions of the localization construction -/

section Localization

open StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.ArithmeticFractureSquare.Telescope Topology

section Colim

variable {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)] (f : ∀ n, C(X n, X (n + 1)))

/-- The stages `X_0 → X_1 → ⋯` of a sequence as a functor `ℕ ⥤ TopCat`. -/
noncomputable abbrev seqFunctor : ℕ ⥤ TopCat.{u} :=
  Functor.ofSequence (X := fun n => TopCat.of (X n)) (fun n => TopCat.ofHom (f n))

/-- The ordinary sequential colimit `Colim f` (weak final topology) with its stage maps, as a
cocone in `TopCat`. -/
noncomputable def colimCocone : Cocone (seqFunctor f) where
  pt := TopCat.of (Colim f)
  ι := NatTrans.ofSequence (fun n => TopCat.ofHom (stage f n)) (fun n => by
    rw [Functor.ofSequence_map_homOfLE_succ]
    ext z
    exact stage_succ f n z)

@[simp]
lemma colimCocone_ι_app (n : ℕ) : (colimCocone f).ι.app n = TopCat.ofHom (stage f n) := rfl

/-- **The colimit of closed embeddings with closed new points satisfies the hypotheses**: the
stage maps are injective and every singular simplex factors continuously through a stage (the
retained compact-smallness theorem `colim_exists_factor`). -/
theorem colimCocone_hyps (hf : ∀ n, IsClosedEmbedding (f n))
    (hnew : ∀ n (z : X (n + 1)), z ∉ Set.range (f n) → IsClosed ({z} : Set (X (n + 1)))) :
    (∀ j, Function.Injective ((colimCocone f).ι.app j)) ∧
      (∀ (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 1)), (colimCocone f).pt)),
        ∃ (j : ℕ) (τ : C(stdSimplex ℝ (Fin (n + 1)), (seqFunctor f).obj j)), ((colimCocone f).ι.app j).hom.comp τ = σ) :=
  ⟨fun j => stage_injective f (fun n => (hf n).injective) j,
    fun _ σ => colim_exists_factor f hf hnew σ⟩

/-- Sequences of categorical CW attachment steps satisfy the hypotheses. -/
theorem colimCocone_hyps_of_isCatAttachStep (hstep : ∀ n, CWCat.IsCatAttachStep (f n)) :
    (∀ j, Function.Injective ((colimCocone f).ι.app j)) ∧
      (∀ (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 1)), (colimCocone f).pt)),
        ∃ (j : ℕ) (τ : C(stdSimplex ℝ (Fin (n + 1)), (seqFunctor f).obj j)), ((colimCocone f).ι.app j).hom.comp τ = σ) :=
  colimCocone_hyps f (fun n => (hstep n).props.1) (fun n => (hstep n).props.2.1)

end Colim

section Union

variable {Y : Type u} (S : ℕ → Set Y) [∀ n, TopologicalSpace (S n)] (hS : Monotone S)
  (hemb : ∀ n, IsClosedEmbedding (Set.inclusion (hS (Nat.le_succ n))))

/-- The stages `S 0 ⊆ S 1 ⊆ ⋯` as a functor `ℕ ⥤ TopCat`. -/
noncomputable abbrev unionFunctor : ℕ ⥤ TopCat.{u} :=
  Functor.ofSequence (X := fun n => TopCat.of (S n))
    (fun n => TopCat.ofHom ⟨Set.inclusion (hS (Nat.le_succ n)), (hemb n).continuous⟩)

/-- The weak union `Telescope.Union S` (weak final topology) with its inclusions, as a cocone in
`TopCat`. -/
noncomputable def unionCocone : Cocone (unionFunctor S hS hemb) where
  pt := TopCat.of (Telescope.Union S)
  ι := NatTrans.ofSequence (fun n => TopCat.ofHom ⟨toUnionOf S n, continuous_toUnionOf S n⟩)
    (fun n => by
      rw [Functor.ofSequence_map_homOfLE_succ]
      rfl)

@[simp]
lemma unionCocone_ι_app (n : ℕ) :
    (unionCocone S hS hemb).ι.app n = TopCat.ofHom ⟨toUnionOf S n, continuous_toUnionOf S n⟩ :=
  rfl

/-- **The weak union of closed inclusions of Hausdorff stages satisfies the hypotheses**, by the
retained compact-smallness theorem `compact_sequential_attachment_smallness`. -/
theorem unionCocone_hyps [∀ n, T2Space (S n)] :
    (∀ j, Function.Injective ((unionCocone S hS hemb).ι.app j)) ∧
      (∀ (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 1)), (unionCocone S hS hemb).pt)),
        ∃ (j : ℕ) (τ : C(stdSimplex ℝ (Fin (n + 1)), (unionFunctor S hS hemb).obj j)), ((unionCocone S hS hemb).ι.app j).hom.comp τ = σ) := by
  refine ⟨fun j => toUnionOf_injective S j, fun n σ => ?_⟩
  obtain ⟨j, h, hh⟩ := (compact_sequential_attachment_smallness S hS hemb).2 _ σ
  exact ⟨j, h, ContinuousMap.ext fun z => congrFun hh z⟩

end Union

end Localization

/-! ### Package -/

section Package

open StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.ArithmeticFractureSquare.Telescope Topology

/-- The conclusions for one cocone of stages. -/
theorem sequential_union_conclusions (R : Type u) [CommRing R] {F : ℕ ⥤ TopCat.{u}}
    (c : Cocone F) (hinj : ∀ j, Function.Injective (c.ι.app j))
    (hfac : ∀ (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 1)), c.pt)),
      ∃ (j : ℕ) (τ : C(stdSimplex ℝ (Fin (n + 1)), F.obj j)), (c.ι.app j).hom.comp τ = σ) :
    (∀ n : ℕ,
      Nonempty (IsColimit ((HomologicalComplex.eval _ _ n).mapCocone ((chainsF R).mapCocone c)))) ∧
    Nonempty (IsColimit ((chainsF R).mapCocone c)) ∧
    (∀ n : ℕ, Nonempty (IsColimit
      ((HomologicalComplex.homologyFunctor _ _ n).mapCocone ((chainsF R).mapCocone c)))) ∧
    (∀ n : ℕ, ∃ e : colimit (F ⋙ chainsF R ⋙ HomologicalComplex.homologyFunctor _ _ n) ≅
        ((chainsF R).obj c.pt).homology n, ∀ j : ℕ,
      colimit.ι (F ⋙ chainsF R ⋙ HomologicalComplex.homologyFunctor _ _ n) j ≫ e.hom =
        HomologicalComplex.homologyMap ((chainsF R).map (c.ι.app j)) n) :=
  ⟨fun n => ⟨isColimitChainsDeg c hinj hfac n⟩, ⟨isColimitChains c hinj hfac⟩,
    fun n => ⟨isColimitHomology c hinj hfac n⟩,
    fun n => ⟨homologyColimitIso c hinj hfac n, ι_homologyColimitIso_hom c hinj hfac n⟩⟩

/-- **Singular chains of sequential unions.** Let `R` be any commutative ring (no field or
flatness hypothesis); singular chains `C_*(X; R)` are Mathlib's chains of `Sing X` with
coefficients `R` (`chainsF R`), and a map of spaces acts by the map of singular simplicial sets.

1. Let `F : ℕ ⥤ TopCat` be a sequence of stages `X_0 → X_1 → ⋯` with a cocone `c` to
   `X = c.pt` whose legs `X_j → X` are injective (e.g. embedded stages), and assume every
   continuous singular simplex `Δ^n → X` factors continuously through a stage. Then, along the
   chain maps induced by the inclusions (`(chainsF R).map (c.ι.app j)`, the map of singular
   simplicial sets):
   * in every degree `n`, `C_n(X; R)` is the colimit (direct limit) of the `C_n(X_j; R)`;
   * `C_*(X; R)` is the colimit of the chain complexes `C_*(X_j; R)`;
   * in every degree `n`, `H_n(X; R)` is the colimit of the `H_n(X_j; R)`, i.e. the canonical map
     `colim_j H_n(X_j; R) ⟶ H_n(X; R)` induced by the inclusions is an isomorphism.
2. **The closed weak-final unions of the localization construction satisfy the hypotheses**, by
   the retained compact-smallness theorem:
   * the ordinary sequential colimit `Colim f` (weak final topology) of closed embeddings whose
     new points are closed, in particular of categorical CW attachment steps;
   * the weak union `Telescope.Union S` of closed inclusions of Hausdorff stages;
   hence for both the conclusions of 1 hold. -/
theorem singular_chains_sequential_union (R : Type u) [CommRing R] :
    -- 1. the general statement
    (∀ (F : ℕ ⥤ TopCat.{u}) (c : Cocone F), (∀ j, Function.Injective (c.ι.app j)) →
      (∀ (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 1)), c.pt)),
        ∃ (j : ℕ) (τ : C(stdSimplex ℝ (Fin (n + 1)), F.obj j)), (c.ι.app j).hom.comp τ = σ) →
      (∀ j : ℕ, ((chainsF R).mapCocone c).ι.app j =
        SSet.chainComplexMap (TopCat.toSSet.map (c.ι.app j)) (ModuleCat.of R R)) ∧
      (∀ n : ℕ, Nonempty
        (IsColimit ((HomologicalComplex.eval _ _ n).mapCocone ((chainsF R).mapCocone c)))) ∧
      Nonempty (IsColimit ((chainsF R).mapCocone c)) ∧
      (∀ n : ℕ, Nonempty (IsColimit
        ((HomologicalComplex.homologyFunctor _ _ n).mapCocone ((chainsF R).mapCocone c)))) ∧
      (∀ n : ℕ, ∃ e : colimit (F ⋙ chainsF R ⋙ HomologicalComplex.homologyFunctor _ _ n) ≅
          ((chainsF R).obj c.pt).homology n, ∀ j : ℕ,
        colimit.ι (F ⋙ chainsF R ⋙ HomologicalComplex.homologyFunctor _ _ n) j ≫ e.hom =
          HomologicalComplex.homologyMap ((chainsF R).map (c.ι.app j)) n)) ∧
    -- 2a. the ordinary sequential colimit of closed embeddings with closed new points
    (∀ (X : ℕ → Type u) [∀ n, TopologicalSpace (X n)] (f : ∀ n, C(X n, X (n + 1))),
      (∀ n, IsClosedEmbedding (f n)) →
      (∀ n (z : X (n + 1)), z ∉ Set.range (f n) → IsClosed ({z} : Set (X (n + 1)))) →
      (∀ j, Function.Injective ((colimCocone f).ι.app j)) ∧
      (∀ (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 1)), (colimCocone f).pt)),
        ∃ (j : ℕ) (τ : C(stdSimplex ℝ (Fin (n + 1)), (seqFunctor f).obj j)),
          ((colimCocone f).ι.app j).hom.comp τ = σ) ∧
      (∀ n : ℕ, Nonempty (IsColimit ((HomologicalComplex.homologyFunctor _ _ n).mapCocone
        ((chainsF R).mapCocone (colimCocone f)))))) ∧
    -- 2b. sequences of categorical CW attachment steps
    (∀ (X : ℕ → Type u) [∀ n, TopologicalSpace (X n)] (f : ∀ n, C(X n, X (n + 1))),
      (∀ n, CWCat.IsCatAttachStep (f n)) →
      Nonempty (IsColimit ((chainsF R).mapCocone (colimCocone f))) ∧
      (∀ n : ℕ, Nonempty (IsColimit ((HomologicalComplex.homologyFunctor _ _ n).mapCocone
        ((chainsF R).mapCocone (colimCocone f)))))) ∧
    -- 2c. the weak union of closed inclusions of Hausdorff stages
    (∀ (Y : Type u) (S : ℕ → Set Y) [∀ n, TopologicalSpace (S n)] [∀ n, T2Space (S n)]
      (hS : Monotone S) (hemb : ∀ n, IsClosedEmbedding (Set.inclusion (hS (Nat.le_succ n)))),
      (∀ j, Function.Injective ((unionCocone S hS hemb).ι.app j)) ∧
      (∀ (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 1)), (unionCocone S hS hemb).pt)),
        ∃ (j : ℕ) (τ : C(stdSimplex ℝ (Fin (n + 1)), (unionFunctor S hS hemb).obj j)),
          ((unionCocone S hS hemb).ι.app j).hom.comp τ = σ) ∧
      Nonempty (IsColimit ((chainsF R).mapCocone (unionCocone S hS hemb))) ∧
      (∀ n : ℕ, Nonempty (IsColimit ((HomologicalComplex.homologyFunctor _ _ n).mapCocone
        ((chainsF R).mapCocone (unionCocone S hS hemb)))))) := by
  refine ⟨fun F c hinj hfac => ⟨fun _ => rfl, sequential_union_conclusions R c hinj hfac⟩,
    fun X _ f hf hnew => ?_, fun X _ f hstep => ?_, fun Y S _ _ hS hemb => ?_⟩
  · obtain ⟨h1, h2⟩ := colimCocone_hyps f hf hnew
    exact ⟨h1, h2, (sequential_union_conclusions R _ h1 h2).2.2.1⟩
  · obtain ⟨h1, h2⟩ := colimCocone_hyps_of_isCatAttachStep f hstep
    exact ⟨(sequential_union_conclusions R _ h1 h2).2.1,
      (sequential_union_conclusions R _ h1 h2).2.2.1⟩
  · obtain ⟨h1, h2⟩ := unionCocone_hyps S hS hemb
    exact ⟨h1, h2, (sequential_union_conclusions R _ h1 h2).2.1,
      (sequential_union_conclusions R _ h1 h2).2.2.1⟩

end Package

end StableAdams.ArithmeticFractureSquare.SeqUnion
