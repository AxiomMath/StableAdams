module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.ContinuousProductEquiv
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.SingularNerve
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification

@[expose] public section

/-!
# Finite products of singular internal nerves

For a CGWH internal category `C` and a finite index type `ι`, the k-product internal category
`C.pi ι` (`StableAdams.SectionedFibrationClassification.ContArrowCat.pi`, objects and arrows `k(∏ᵢ C₀)`, `k(∏ᵢ C₁)`) has:

* `piProj C i`: the projection to the `i`-th factor, a continuous internal functor;
* `piLevel F`: the string of the product category assembled from a family of strings, with
  `piProj_levelMap_piLevel` and `piLevel_piProj` (mutually inverse on strings);
* `piSSet ι X`: the `ι`-fold product simplicial set `K ↦ ι → X_K`;
* **`piSingMap C ι`**: `B_sing(C^ι) → (B_sing C)^ι`, `σ ↦ (B_sing(prᵢ) σ)ᵢ`, and **`isIso_piSingMap`**: it is an
  isomorphism. A singular simplex `Δ → k(∏ᵢ N_q C)` is the same as a family of singular simplices, since the standard
  simplex is compactly generated (the k-product mapping property).
-/

open CategoryTheory Opposite StableAdams.SectionedFibrationClassification

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

variable (C : ContArrowCat.{u}) (ι : Type) [Finite ι]

/-- **The projection** `C^ι → C` to the `i`-th factor. -/
def piProj (i : ι) : ContArrowFunctor (C.pi ι) C where
  obMap a := (show ι → C.Ob from a) i
  morMap f := (show ι → C.Mor from f) i
  continuous_obMap := continuous_kpi_apply i
  continuous_morMap := continuous_kpi_apply i
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

variable {C ι}

/-- The vertices of the product string. -/
def piObj {k : ℕ} (F : ι → C.Level k) (j : Fin (k + 1)) : (C.pi ι).Obj :=
  (show (C.pi ι).Ob from fun i => ((F i).obj j : C.Ob) : (C.pi ι).Obj)

/-- The consecutive arrows of the product string. -/
def piArr {k : ℕ} (F : ι → C.Level k) (j : Fin k) :
    @Quiver.Hom (C.pi ι).Obj _ (piObj F j.castSucc) (piObj F j.succ) :=
  ⟨show (C.pi ι).Mor from fun i =>
      (((F i).map (homOfLE (Fin.castSucc_le_succ j)) : _ ⟶ _) : ArrowCat.Hom _ _ _).val,
    funext fun i => (((F i).map (homOfLE (Fin.castSucc_le_succ j)) : _ ⟶ _) : ArrowCat.Hom _ _ _).src_eq,
    funext fun i => (((F i).map (homOfLE (Fin.castSucc_le_succ j)) : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq⟩

/-- **The product string** of a family of strings. -/
def piLevel {k : ℕ} (F : ι → C.Level k) : (C.pi ι).Level k :=
  ComposableArrows.mkOfObjOfMapSucc (piObj F) (piArr F)

theorem piLevel_obj {k : ℕ} (F : ι → C.Level k) (j : Fin (k + 1)) :
    ((piLevel F).obj j : (C.pi ι).Ob) = (show (C.pi ι).Ob from fun i => ((F i).obj j : C.Ob)) := rfl

theorem piLevel_map' {k : ℕ} (F : ι → C.Level k) (j : Fin k) :
    (((piLevel F).map' j (j + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).val =
      (show (C.pi ι).Mor from fun i => (((F i).map' j (j + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).val) := by
  unfold piLevel
  exact congrArg (fun f => ((f : _ ⟶ _) : ArrowCat.Hom _ _ _).val)
    (ComposableArrows.mkOfObjOfMapSucc_map_succ _ (piArr F) j j.2)

theorem piProj_levelMap_piLevel {k : ℕ} (F : ι → C.Level k) (i : ι) :
    (piProj C ι i).levelMap k (piLevel F) = F i := by
  apply ContArrowCat.coords_injective
  refine Prod.ext (funext fun j => rfl) (funext fun j => ?_)
  change (show ι → C.Mor from (((piLevel F).map' j (j + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).val) i = _
  rw [piLevel_map' F j]
  rfl

theorem piLevel_piProj {k : ℕ} (G : (C.pi ι).Level k) :
    piLevel (fun i => (piProj C ι i).levelMap k G) = G := by
  apply ContArrowCat.coords_injective
  refine Prod.ext (funext fun j => rfl) (funext fun j => ?_)
  change (((piLevel _).map' j (j + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).val = _
  rw [piLevel_map' _ j]
  rfl

theorem continuous_piLevel {T : Type*} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T] {k : ℕ}
    {F : T → ι → C.Level k} (hF : ∀ i, Continuous fun t => F t i) : Continuous fun t => piLevel (F t) := by
  refine (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T ((C.pi ι).Level k) _
    (TopologicalSpace.induced ((C.pi ι).coords k) inferInstance) _ _).1 (continuous_induced_rng.2 ?_)
  refine (continuous_pi fun j => ?_).prodMk (continuous_pi fun j => ?_)
  · exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T (∀ i : ι, C.Ob) _).1
      (continuous_pi fun i => (ContArrowCat.continuous_obj j).comp (hF i))
  · have : (fun t => (((piLevel (F t)).map' j (j + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).val) =
        fun t => (show (C.pi ι).Mor from fun i => (((F t i).map' j (j + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).val) :=
      funext fun t => piLevel_map' _ j
    change Continuous fun t => (((piLevel (F t)).map' j (j + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).val
    rw [this]
    exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T (∀ i : ι, C.Mor) _).1
      (continuous_pi fun i => (ContArrowCat.continuous_arr_succ (A := C) j j.2).comp (hF i))

variable (ι) in
/-- The `ι`-fold product simplicial set. -/
def piSSet (X : SSet.{u}) : SSet.{u} where
  obj K := ι → X.obj K
  map θ := TypeCat.ofHom fun x i => X.map θ (x i)
  map_id K := by ext; simp
  map_comp f g := by ext; simp

variable (C ι) in
/-- **The product map** `B_sing(C^ι) → (B_sing C)^ι`. -/
def piSingMap : (C.pi ι).singNerve ⟶ piSSet ι C.singNerve where
  app K := TypeCat.ofHom fun σ i => (piProj C ι i).singNerveMap.app K σ
  naturality K L θ := by
    ext σ
    funext i
    exact congrFun (congrArg (fun f => (ConcreteCategory.hom f : _ → _))
      ((piProj C ι i).singNerveMap.naturality θ)) σ

theorem piSingMap_app (K : SimplexCategoryᵒᵖ) (σ : (C.pi ι).singNerve.obj K) (i : ι) :
    (piSingMap C ι).app K σ i = (piProj C ι i).singNerveMap.app K σ := rfl

/-- **`B_sing(C^ι) ≅ (B_sing C)^ι`.** -/
theorem isIso_piSingMap : IsIso (piSingMap C ι) := by
  have : ∀ K, IsIso ((piSingMap C ι).app K) := fun K => by
    rw [isIso_iff_bijective]
    let E := TopCat.toSSetObjEquiv ((C.pi ι).internalNerve.obj K) K
    let E' := TopCat.toSSetObjEquiv (C.internalNerve.obj K) K
    have happ : ∀ σ i, E' ((piSingMap C ι).app K σ i) =
        (TopCat.ofHom ⟨(piProj C ι i).levelMap K.unop.len, (piProj C ι i).continuous_levelMap _⟩ :
          (C.pi ι).internalNerve.obj K ⟶ C.internalNerve.obj K).hom.comp (E σ) := fun σ i => rfl
    constructor
    · intro σ σ' h
      apply E.injective
      ext w
      rw [← piLevel_piProj ((E σ) w), ← piLevel_piProj ((E σ') w)]
      congr 1
      funext i
      have := congrArg (fun f => E' (f i)) h
      simp only [happ] at this
      exact DFunLike.congr_fun this w
    · intro τ
      have : FirstCountableTopology (Convexity.StdSimplex ℝ (Fin (K.unop.len + 1))) :=
        (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).firstCountableTopology
      refine ⟨E.symm ⟨fun w => piLevel fun i => (E' (τ i)) w, continuous_piLevel fun i => (E' (τ i)).continuous⟩, ?_⟩
      funext i
      apply E'.injective
      refine (happ _ i).trans ?_
      rw [Equiv.apply_symm_apply]
      ext w
      exact piProj_levelMap_piLevel _ i
  exact NatIso.isIso_of_isIso_app _

end StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
