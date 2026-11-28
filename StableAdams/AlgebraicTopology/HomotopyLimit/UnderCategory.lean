module

public import StableAdams.AlgebraicTopology.SimplicialSet.AnodyneExtensions.NerveInitialVertex
public import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.MappingComplexOver
public import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.InitialVertexEvaluation
public import StableAdams.AlgebraicTopology.Quasicategory.RelativeNerve.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibrationLifting
import StableAdams.AlgebraicTopology.Quasicategory.Slice.ProductCone
import StableAdams.AlgebraicTopology.Quasicategory.RelativeNerve.LeftHornLifting
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy limits over under-categories by mapping into the relative nerve

For a diagram `Y : B ⥤ sSet` and `a : B`, put `E a = N(Under a)` over `N B` and
`MS Y a = Map_{NB}(N(Under a), R_B Y)` (mapping complex into the relative nerve; for objectwise Kan `Y` the
relative nerve is a left fibration, `proj_leftFibration`). This is a functor of `a` (restriction along
`N(Under.map g)`, `MS`) and of `Y` (postcomposition, `MSpost`).

* **`cst`**: the constant section `y ↦ (a → b(max J))_* y` (`cstSimp`, `cstG`), natural in `a` and `Y`
  (`cstNat`, `cst_natural`, `cst_post`).
* **`cst_weq`**: for objectwise Kan `Y`, `cst` is a weak equivalence, because evaluation at the initial vertex
  `1_a` is a trivial fibration (`ev_weq`, from `NerveInit.vtx_leftAnodyne` and
  `MapOverL.res_rlp_mono_left`) and `cst` followed by it is the strict-fibre identification (`cst_ev_isIso`, via
  `RelNerve.fiber_isPullback` and `ContrFiber.fib_isPullback`). `cst` is mono (`cst_mono`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite MorphismProperty

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.Holim

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve StableAdams.SectionedFibrationClassification.MapOver

variable {B : Type u} [SmallCategory B] (Y : B ⥤ SSet.{u})

/-- The nerve of the under-category of `a`. -/
abbrev E (a : B) : SSet.{u} := nerve (Under a)

/-- Its projection to `N B`. -/
abbrev ce (a : B) : E a ⟶ nerve B := nerveMap (Under.forget a)

/-- The structure map `a → b(k)` of a chain under `a`. -/
def uh {a : B} {p : ℕ} (σ : ComposableArrows (Under a) p) (k : Fin (p + 1)) : a ⟶ (σ ⋙ Under.forget a).obj k :=
  (σ.obj k).hom

theorem uh_comp {a : B} {p : ℕ} (σ : ComposableArrows (Under a) p) {k l : Fin (p + 1)} (f : k ⟶ l) :
    uh σ k ≫ (σ ⋙ Under.forget a).map f = uh σ l := Under.w (σ.map f)

/-- **The constant simplices** of `R_B Y` over a chain under `a`: `y_J = Y(a → b(max J)) y`. -/
def cstSimp {a : B} {p : ℕ} (σ : ComposableArrows (Under a) p) (y : (Y.obj a) _⦋p⦌) : Simp Y p where
  b := σ ⋙ Under.forget a
  y J hJ := (stdSimplex.face J).ι ≫ SSet.yonedaEquiv.symm y ≫ Y.map (uh σ (J.max' hJ))
  compat I J hI hJ h := by
    rw [← Category.assoc, Subcomplex.homOfLE_ι, Category.assoc, Category.assoc, ← Y.map_comp]
    rw [uh_comp]

theorem uh_eqToHom {a : B} {p : ℕ} (σ : ComposableArrows (Under a) p) {k k' : Fin (p + 1)} (e : k = k') :
    Y.map (uh σ k) ≫ eqToHom (congrArg (fun k => Y.obj ((σ ⋙ Under.forget a).obj k)) e) = Y.map (uh σ k') := by
  subst e
  exact Category.comp_id _

/-- **The constant section** `N(Under a) × Y(a) → R_B Y`. -/
def cstG (a : B) : E a ⊗ Y.obj a ⟶ RN Y where
  app U := ↾fun xy => cstSimp Y (p := U.unop.len) xy.1 xy.2
  naturality U V θ := by
    ext xy
    refine Simp.ext' rfl fun J hJ => ?_
    change (stdSimplex.face J).ι ≫ SSet.yonedaEquiv.symm ((Y.obj a).map θ xy.2) ≫ Y.map (uh _ _) =
      (restr θ.unop J ≫ ((stdSimplex.face _).ι ≫ SSet.yonedaEquiv.symm xy.2 ≫ Y.map (uh _ _)) ≫ eqToHom _) ≫
        eqToHom _
    simp only [Category.assoc, restr, Subcomplex.lift_ι_assoc, yonedaEquiv_symm_naturality_left_assoc]
    congr 2
    refine (uh_eqToHom Y xy.1 (max'_image_eq θ.unop J hJ)).symm.trans ?_
    congr 1

theorem cstG_proj (a : B) : cstG Y a ≫ proj Y = fst _ _ ≫ ce a := rfl

/-- **The constant map** `Y(a) → Map_{NB}(N(Under a), R_B Y)`. -/
def cst (a : B) : Y.obj a ⟶ MapS (proj Y) (E a) (ce a) :=
  (MapOverL.homEquiv (proj Y) (E a) (ce a) (Y.obj a)).symm ⟨cstG Y a, cstG_proj Y a⟩

/-- The initial vertex `1_a` of `N(Under a)`. -/
abbrev v0 (a : B) : (Δ[0] : SSet.{u}) ⟶ E a := NerveInit.vtx (Under.mk (𝟙 a))

/-- **Evaluation at the initial vertex**, followed by the identification with the strict fibre. -/
def ev (a : B) : MapS (proj Y) (E a) (ce a) ⟶ (ContrFiber.fib (proj Y) (yonedaEquiv (v0 a ≫ ce a)) : SSet.{u}) :=
  res (proj Y) (v0 a) (ce a) ≫ (MapOverL.mapSZeroIso (proj Y) (v0 a ≫ ce a)).hom

theorem ev_weq [∀ b, KanComplex (Y.obj b)] (a : B) : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (ev Y a) :=
  (KQ.trivialFibration_of_rlp_mono _ (MorphismProperty.comp_mem _ _ _
    (MapOverL.res_rlp_mono_left (proj Y) (proj_leftFibration (Y := Y)) (v0 a)
      (NerveInit.vtx_leftAnodyne Under.mkIdInitial) (ce a))
    (MorphismProperty.rlp_of_isIso _ _))).2

theorem v0_ce (a : B) : SSet.yonedaEquiv.symm (SSet.yonedaEquiv (v0 a ≫ ce a)) = RelNerve.pt a := by
  rw [Equiv.symm_apply_apply]
  rfl

theorem cst_ev_ι (a : B) :
    cst Y a ≫ ev Y a ≫ (ContrFiber.fib (proj Y) (yonedaEquiv (v0 a ≫ ce a))).ι = fiberIncl Y a := by
  have h1 : (MapOverL.mapSZeroIso (proj Y) (v0 a ≫ ce a)).hom ≫
      (ContrFiber.fib (proj Y) (yonedaEquiv (v0 a ≫ ce a))).ι =
        lift (MapOver.toPt _) (𝟙 _) ≫ uncurry (incl (proj Y) Δ[0] (v0 a ≫ ce a)) := by
    change MapOverL.toFib (proj Y) (v0 a ≫ ce a) ≫ _ = _
    unfold MapOverL.toFib
    apply ContrFiber.fibLift_ι
  have h2 : (MapOverL.homEquiv (proj Y) Δ[0] (v0 a ≫ ce a) (Y.obj a) (cst Y a ≫ res (proj Y) (v0 a) (ce a))).1 =
      (v0 a ▷ Y.obj a) ≫ cstG Y a := by
    rw [MapOverL.homEquiv_res]
    unfold cst
    rw [Equiv.apply_symm_apply]
  unfold ev
  rw [Category.assoc, h1, ← Category.assoc]
  have h3 : (cst Y a ≫ res (proj Y) (v0 a) (ce a)) ≫ lift (MapOver.toPt _) (𝟙 _) =
      lift (MapOver.toPt _) (𝟙 _) ≫ ((Δ[0] : SSet.{u}) ◁ (cst Y a ≫ res (proj Y) (v0 a) (ce a))) :=
    CartesianMonoidalCategory.hom_ext _ _ (ProductCone.toPt_ext _ _) (by simp)
  rw [← Category.assoc (cst Y a ≫ res (proj Y) (v0 a) (ce a)), h3, Category.assoc, ← uncurry_natural_left]
  change lift (MapOver.toPt _) (𝟙 _) ≫
    (MapOverL.homEquiv (proj Y) Δ[0] (v0 a ≫ ce a) (Y.obj a) (cst Y a ≫ res (proj Y) (v0 a) (ce a))).1 = _
  rw [h2]
  ext U y
  refine Simp.ext' rfl fun J hJ => ?_
  change (stdSimplex.face J).ι ≫ SSet.yonedaEquiv.symm y ≫ Y.map (𝟙 a) = ((stdSimplex.face J).ι ≫
    SSet.yonedaEquiv.symm y) ≫ eqToHom _
  rw [Y.map_id, Category.comp_id]
  exact (Category.comp_id _).symm

/-- Evaluation after the constant map is the identification of `Y(a)` with the strict fibre. -/
theorem cst_ev_isIso (a : B) : IsIso (cst Y a ≫ ev Y a) := by
  have h2 := ContrFiber.fib_isPullback (proj Y) (SSet.yonedaEquiv (v0 a ≫ ce a))
  rw [v0_ce] at h2
  have he := IsPullback.isoIsPullback_hom_fst _ _ (RelNerve.fiber_isPullback (Y := Y) a) h2
  have h : cst Y a ≫ ev Y a = (IsPullback.isoIsPullback _ _ (RelNerve.fiber_isPullback (Y := Y) a) h2).hom := by
    rw [← cancel_mono (ContrFiber.fib (proj Y) (SSet.yonedaEquiv (v0 a ≫ ce a))).ι, Category.assoc, cst_ev_ι, he]
  rw [h]
  infer_instance

instance cst_mono (a : B) : Mono (cst Y a) := by
  have := cst_ev_isIso Y a
  exact mono_of_mono (cst Y a) (ev Y a)

/-- **The constant map is a weak equivalence** (initial evaluation; `Y` objectwise Kan). -/
theorem cst_weq [∀ b, KanComplex (Y.obj b)] (a : B) : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (cst Y a) := by
  have := cst_ev_isIso Y a
  exact StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left (ev_weq Y a) (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _)

/-! ### Functoriality in the object -/

/-- `Map_{NB}(N(Under a), R_B Y)`. -/
abbrev MSo (a : B) : SSet.{u} := MapS (proj Y) (E a) (ce a)

/-- Restriction along `N(Under b) → N(Under a)`. -/
def MSmap {a b : B} (g : a ⟶ b) : MSo Y a ⟶ MSo Y b := res (proj Y) (nerveMap (Under.map g)) (ce a)

theorem homEquiv_ext {C : SSet.{u}} {c : C ⟶ nerve B} {K : SSet.{u}} {x x' : K ⟶ MapS (proj Y) C c}
    (h : (MapOverL.homEquiv (proj Y) C c K x).1 = (MapOverL.homEquiv (proj Y) C c K x').1) : x = x' :=
  (MapOverL.homEquiv (proj Y) C c K).injective (Subtype.ext h)

theorem homEquiv_id_comp {C : SSet.{u}} {c : C ⟶ nerve B} {K : SSet.{u}} (x : K ⟶ MapS (proj Y) C c) :
    (MapOverL.homEquiv (proj Y) C c K x).1 =
      (C ◁ x) ≫ (MapOverL.homEquiv (proj Y) C c _ (𝟙 (MapS (proj Y) C c))).1 := by
  rw [← MapOverL.homEquiv_comp, Category.comp_id]

theorem homEquiv_MSmap {a b : B} (g : a ⟶ b) {K : SSet.{u}} (x : K ⟶ MSo Y a) :
    (MapOverL.homEquiv (proj Y) (E b) (ce b) K (x ≫ MSmap Y g)).1 =
      (nerveMap (Under.map g) ▷ K) ≫ (MapOverL.homEquiv (proj Y) (E a) (ce a) K x).1 :=
  MapOverL.homEquiv_res (proj Y) (nerveMap (Under.map g)) (ce a) x

theorem MSmap_id (a : B) : MSmap Y (𝟙 a) = 𝟙 _ := by
  refine homEquiv_ext Y ?_
  rw [← Category.id_comp (MSmap Y (𝟙 a)), homEquiv_MSmap]
  have : nerveMap (Under.map (𝟙 a)) = 𝟙 (E a) := by rw [Under.mapId_eq]; rfl
  rw [this, MonoidalCategory.id_whiskerRight, Category.id_comp]

theorem MSmap_comp {a b c : B} (g : a ⟶ b) (h : b ⟶ c) : MSmap Y (g ≫ h) = MSmap Y g ≫ MSmap Y h := by
  refine homEquiv_ext Y ?_
  rw [← Category.id_comp (MSmap Y (g ≫ h)), homEquiv_MSmap, homEquiv_MSmap, ← Category.id_comp (MSmap Y g),
    homEquiv_MSmap, ← MonoidalCategory.comp_whiskerRight_assoc]
  have : nerveMap (Under.map (g ≫ h)) = nerveMap (Under.map h) ≫ nerveMap (Under.map g) := by
    rw [Under.mapComp_eq]; rfl
  rw [this]

/-- **The homotopy limit diagram** `a ↦ Map_{NB}(N(Under a), R_B Y)`. -/
def MS : B ⥤ SSet.{u} where
  obj := MSo Y
  map := MSmap Y
  map_id := MSmap_id Y
  map_comp := MSmap_comp Y

/-- **`cst` is natural.** -/
theorem cst_natural {a b : B} (g : a ⟶ b) : cst Y a ≫ MSmap Y g = Y.map g ≫ cst Y b := by
  refine homEquiv_ext Y ?_
  rw [homEquiv_MSmap, MapOverL.homEquiv_comp]
  unfold cst
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  ext U xy
  refine Simp.ext' rfl fun J hJ => ?_
  change (stdSimplex.face J).ι ≫ SSet.yonedaEquiv.symm xy.2 ≫ Y.map (g ≫ uh xy.1 _) =
    ((stdSimplex.face J).ι ≫ SSet.yonedaEquiv.symm ((Y.map g).app _ xy.2) ≫ Y.map (uh xy.1 _)) ≫ eqToHom _
  rw [Y.map_comp, ← SSet.yonedaEquiv_symm_comp]
  simp only [Category.assoc]
  exact (Category.comp_id _).symm

/-- The constant maps as a natural transformation `Y ⟶ MS Y`. -/
def cstNat : Y ⟶ MS Y where
  app := cst Y
  naturality _ _ g := (cst_natural Y g).symm

/-! ### Functoriality in the diagram -/

variable {Y} {Y' Y'' : B ⥤ SSet.{u}}

/-- Postcomposition with `R_B φ`. -/
def post (φ : Y ⟶ Y') {C : SSet.{u}} (c : C ⟶ nerve B) : MapS (proj Y) C c ⟶ MapS (proj Y') C c :=
  (MapOverL.homEquiv (proj Y') C c _).symm ⟨(MapOverL.homEquiv (proj Y) C c _ (𝟙 _)).1 ≫ RelNerve.map φ, by
    rw [Category.assoc, map_proj, (MapOverL.homEquiv (proj Y) C c _ (𝟙 _)).2]⟩

theorem homEquiv_post (φ : Y ⟶ Y') {C : SSet.{u}} (c : C ⟶ nerve B) {K : SSet.{u}} (x : K ⟶ MapS (proj Y) C c) :
    (MapOverL.homEquiv (proj Y') C c K (x ≫ post φ c)).1 = (MapOverL.homEquiv (proj Y) C c K x).1 ≫ RelNerve.map φ := by
  rw [MapOverL.homEquiv_comp, post, Equiv.apply_symm_apply, homEquiv_id_comp Y x, Category.assoc]

theorem post_id {C : SSet.{u}} (c : C ⟶ nerve B) : post (𝟙 Y) c = 𝟙 _ :=
  homEquiv_ext Y (by rw [← Category.id_comp (post (𝟙 Y) c), homEquiv_post, RelNerve.map_id, Category.comp_id])

theorem post_comp (φ : Y ⟶ Y') (ψ : Y' ⟶ Y'') {C : SSet.{u}} (c : C ⟶ nerve B) :
    post (φ ≫ ψ) c = post φ c ≫ post ψ c :=
  homEquiv_ext Y'' (by rw [← Category.id_comp (post (φ ≫ ψ) c), homEquiv_post, homEquiv_post, ← Category.id_comp (post φ c),
    homEquiv_post, RelNerve.map_comp, Category.assoc])

theorem post_res (φ : Y ⟶ Y') {A C : SSet.{u}} (i : A ⟶ C) (c : C ⟶ nerve B) :
    post φ c ≫ res (proj Y') i c = res (proj Y) i c ≫ post φ (i ≫ c) :=
  homEquiv_ext Y' (by
    rw [MapOverL.homEquiv_res, homEquiv_post, ← Category.id_comp (post φ c), homEquiv_post,
      ← Category.id_comp (res (proj Y) i c), MapOverL.homEquiv_res, Category.assoc])

theorem post_MSmap (φ : Y ⟶ Y') {a b : B} (g : a ⟶ b) : post φ (ce a) ≫ MSmap Y' g = MSmap Y g ≫ post φ (ce b) :=
  post_res φ (nerveMap (Under.map g)) (ce a)

/-- `MS` on maps of diagrams. -/
def MSpost (φ : Y ⟶ Y') : MS Y ⟶ MS Y' where
  app a := post φ (ce a)
  naturality _ _ g := (post_MSmap φ g).symm

theorem cst_post (φ : Y ⟶ Y') (a : B) : cst Y a ≫ post φ (ce a) = φ.app a ≫ cst Y' a := by
  refine homEquiv_ext Y' ?_
  rw [homEquiv_post, MapOverL.homEquiv_comp]
  unfold cst
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  ext U xy
  refine Simp.ext' rfl fun J hJ => ?_
  change ((stdSimplex.face J).ι ≫ SSet.yonedaEquiv.symm xy.2 ≫ Y.map (uh xy.1 _)) ≫ φ.app _ =
    ((stdSimplex.face J).ι ≫ SSet.yonedaEquiv.symm ((φ.app a).app _ xy.2) ≫ Y'.map (uh xy.1 _)) ≫ eqToHom _
  rw [← SSet.yonedaEquiv_symm_comp]
  simp only [Category.assoc, φ.naturality]
  exact (Category.comp_id _).symm

theorem cstNat_post (φ : Y ⟶ Y') : cstNat Y ≫ MSpost φ = φ ≫ cstNat Y' :=
  NatTrans.ext (funext fun a => cst_post φ a)

end StableAdams.ArithmeticFractureSquare.RigidReedyU.Holim
