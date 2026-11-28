module

public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Generators.MappingCylinder
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Monoidal
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.PushoutProduct
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.ProductCylinder
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.DisjointBasepoint.SmashWeakEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Tensor.LevelNaturality
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.ProjectiveCornerMap
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.AdjointStructureMap
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Whitehead for mapping objects of symmetric spectra

* `endpt_eq`, `uPlusIso`: `S⁰ ≅ Δ[0]₊` and `e_i = (S⁰ ≅ Δ[0]₊) ≫ (vertex i)₊`;
  `levelW_TK_endpt`: `X ⊗ e_i : X ⊗ S⁰ ⟶ X ⊗ I₊` is a level weak equivalence for every `X`
  (level formula `spTensorKLevelIso_natK` and `smash_plus_mono_weak`).
* `eUnit X : X ⊗ S⁰ ≅ X`, natural (`eUnit_natural`).
* `rep X Y x : X ⊗ S⁰ ⟶ Y`, the map represented by a vertex `x` of `Map(X, Y)`; restriction
  (`rep_pre`) and postcomposition (`rep_post`); vertices in one component of `Map(X, Y)` represent
  maps that are simultaneously level weak or not (`levelW_rep_of_mk_eq`; an edge is a homotopy
  `X ⊗ I₊ ⟶ Y`).
* **`levelW_of_bijective_mapπ₀`**: if `Map(q, X)` and `Map(q, Y)` are bijective on components, `q`
  is a level weak equivalence (the Yoneda argument; `StableAdams.GammaSpaceHomotopyTheory` 2-of-6 `of_comp_of_comp`).
* `levelW` two-out-of-three helpers.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

namespace StableAdams.SectionedFibrationClassification.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymSp.Inj


lemma fromUnit_comp {X Y : PointedSSet.{0}} (x : X.right _⦋0⦌) (g : X ⟶ Y) :
    fromUnit X x ≫ g = fromUnit Y (g.right.app _ x) := by
  apply Under.UnderMorphism.ext
  ext n (o : Option PUnit)
  rcases o with _ | ⟨⟨⟩⟩
  · exact PointedSSet.app_point g n
  · change g.right.app n (X.right.map (toZero n) x) = Y.right.map (toZero n) (g.right.app _ x)
    exact NatTrans.naturality_apply g.right (toZero n) x

/-- The vertex `i` of `Δ[1]`, as a map `Δ[0] ⟶ Δ[1]`. -/
noncomputable def vI (i : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1] :=
  SSet.const (SSet.stdSimplex.const 1 i _)

/-- `S⁰ ⟶ Δ[0]₊`. -/
noncomputable def uPlus : 𝟙_ PointedSSet.{0} ⟶ plus.obj Δ[0] :=
  fromUnit _ ((coprod.inr : (Δ[0] : SSet.{0}) ⟶ Δ[0] ⨿ Δ[0]).app _ (SSet.stdSimplex.const 0 0 _))

lemma endpt_eq (i : Fin 2) : endpt i = uPlus ≫ plus.map (vI i) := by
  rw [uPlus]
  refine Eq.trans ?_ (fromUnit_comp _ _).symm
  rw [endpt]
  congr 1
  exact (congrArg (fun φ : (Δ[0] : SSet.{0}) ⟶ Δ[0] ⨿ Δ[1] => φ.app _ (SSet.stdSimplex.const 0 0 _))
    (coprod.inr_map (𝟙 _) (vI i))).symm


/-- `Δ[0]₊ ⟶ S⁰`. -/
noncomputable def wPlus : plus.obj Δ[0] ⟶ 𝟙_ PointedSSet.{0} :=
  Under.homMk (coprod.desc (𝟙_ PointedSSet.{0}).hom unitVertex) (coprod.inl_desc _ _)

lemma fromUnit_unit : fromUnit (𝟙_ PointedSSet.{0}) (PointedSSet.tensorUnitSimplex _) = 𝟙 _ := by
  apply Under.UnderMorphism.ext
  ext n (o : Option PUnit)
  rcases o with _ | ⟨⟨⟩⟩
  · rfl
  · rfl

lemma uPlus_wPlus : uPlus ≫ wPlus = 𝟙 _ := by
  rw [uPlus]
  refine (fromUnit_comp (X := plus.obj Δ[0]) _ wPlus).trans ?_
  have h : wPlus.right.app (op ⦋0⦌) ((coprod.inr : (Δ[0] : SSet.{0}) ⟶ Δ[0] ⨿ Δ[0]).app _
      (SSet.stdSimplex.const 0 0 _)) = PointedSSet.tensorUnitSimplex _ :=
    congrArg (fun φ : (Δ[0] : SSet.{0}) ⟶ (𝟙_ PointedSSet.{0}).right =>
      φ.app (op ⦋0⦌) (SSet.stdSimplex.const 0 0 _)) (coprod.inr_desc _ _)
  rw [h, fromUnit_unit]

lemma stdSimplex_zero_eq {n : SimplexCategoryᵒᵖ} (x y : (Δ[0] : SSet.{0}).obj n) : x = y := by
  apply SSet.stdSimplex.objEquiv.injective
  ext i : 3
  exact Subsingleton.elim _ _

lemma wPlus_uPlus : wPlus ≫ uPlus = 𝟙 _ := by
  apply (plusAdj.homEquiv _ _).injective
  change coprod.inr ≫ (wPlus ≫ uPlus).right = coprod.inr ≫ 𝟙 _
  ext n x
  have h1 : wPlus.right.app n ((coprod.inr : (Δ[0] : SSet.{0}) ⟶ Δ[0] ⨿ Δ[0]).app n x) =
      PointedSSet.tensorUnitSimplex n :=
    congrArg (fun φ : (Δ[0] : SSet.{0}) ⟶ (𝟙_ PointedSSet.{0}).right => φ.app n x)
      (coprod.inr_desc _ _)
  change uPlus.right.app n (wPlus.right.app n ((coprod.inr : (Δ[0] : SSet.{0}) ⟶ Δ[0] ⨿ Δ[0]).app n x)) =
    (coprod.inr : (Δ[0] : SSet.{0}) ⟶ Δ[0] ⨿ Δ[0]).app n x
  rw [h1]
  change (Δ[0] ⨿ Δ[0] : SSet.{0}).map (toZero n)
    ((coprod.inr : (Δ[0] : SSet.{0}) ⟶ Δ[0] ⨿ Δ[0]).app _ (SSet.stdSimplex.const 0 0 _)) = _
  rw [← NatTrans.naturality_apply]
  exact congrArg _ (stdSimplex_zero_eq _ _)

/-- `S⁰ ≅ Δ[0]₊`. -/
noncomputable def uPlusIso : 𝟙_ PointedSSet.{0} ≅ plus.obj Δ[0] :=
  ⟨uPlus, wPlus, uPlus_wPlus, wPlus_uPlus⟩


lemma terminal_stdSimplex_one_weak :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0})) := by
  let t := SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0})
  let l : (Δ[1] : SSet.{0}) ⟶ (Δ[0] : SSet.{0}) ⊗ Δ[1] := CartesianMonoidalCategory.lift t (𝟙 _)
  have hsnd : IsIso (CartesianMonoidalCategory.snd (Δ[0] : SSet.{0}) Δ[1]) :=
    ⟨⟨l, by
      apply CartesianMonoidalCategory.hom_ext
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [l], by simp [l]⟩⟩
  have hf := (StableAdams.SectionedFibrationClassification.ProdCyl.fst_weq (Δ[0] : SSet.{0})).1
  have e : CartesianMonoidalCategory.fst (Δ[0] : SSet.{0}) Δ[1] =
      CartesianMonoidalCategory.snd (Δ[0] : SSet.{0}) Δ[1] ≫ t :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [e] at hf
  exact StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_right
    (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _) hf

lemma vI_weak (i : Fin 2) : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (vI i) := by
  have h : vI i ≫ SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0}) = 𝟙 _ :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  refine StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left terminal_stdSimplex_one_weak ?_
  rw [h]
  exact StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _

instance vI_mono (i : Fin 2) : Mono (vI i) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [CategoryTheory.mono_iff_injective]
  intro x y _
  exact stdSimplex_zero_eq x y

/-- `X_n ∧ e_i` is a weak equivalence. -/
lemma whisker_endpt_weak (X : PointedSSet.{0}) (i : Fin 2) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (X ◁ endpt i).right := by
  rw [endpt_eq, MonoidalCategory.whiskerLeft_comp, Under.comp_right]
  have h1 : IsIso (X ◁ uPlus).right := by
    have : IsIso (X ◁ uPlus) := (whiskerLeftIso X uPlusIso).isIso_hom
    exact Functor.map_isIso (Under.forget _) (X ◁ uPlus)
  exact (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _).comp
    ((smash_plus_mono_weak X (vI i)).2 (vI_weak i))


lemma weak_right_of_iso {X Y : PointedSSet.{0}} (e : X ≅ Y) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence e.hom.right := by
  have : IsIso e.hom.right := Functor.map_isIso (Under.forget _) e.hom
  exact StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _

/-- **`X ⊗ e_i : X ⊗ S⁰ ⟶ X ⊗ I₊` is a level weak equivalence.** -/
theorem levelW_TK_endpt (X : SymmetricSpectrum) (i : Fin 2) :
    levelW ((TK.obj X).map (endpt i)) := by
  intro n
  have h := congrArg CommaMorphism.right (spTensorKLevelIso_natK n X (endpt i))
  have h' : ((evSpectrum n).map ((TK.obj X).map (endpt i))).right ≫
      (spTensorKLevelIso Iplus X n).hom.right =
      (spTensorKLevelIso (𝟙_ PointedSSet.{0}) X n).hom.right ≫
        ((evSpectrum n).obj X ◁ endpt i).right := h
  have hw : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
      (((evSpectrum n).map ((TK.obj X).map (endpt i))).right ≫
        (spTensorKLevelIso Iplus X n).hom.right) := by
    rw [h']
    exact (weak_right_of_iso _).comp (whisker_endpt_weak _ i)
  exact StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left (weak_right_of_iso _) hw

/-- `X ⊗ S⁰ ≅ X`. -/
noncomputable def eUnit (X : SymmetricSpectrum) : (TK.obj X).obj (𝟙_ PointedSSet.{0}) ≅ X :=
  whiskerLeftIso X freeZeroUnitIso ≪≫ ρ_ X

lemma eUnit_natural {X Y : SymmetricSpectrum} (f : X ⟶ Y) :
    (TK.map f).app (𝟙_ PointedSSet.{0}) ≫ (eUnit Y).hom = (eUnit X).hom ≫ f := by
  change f ▷ _ ≫ (Y ◁ freeZeroUnitIso.hom ≫ (ρ_ Y).hom) = (X ◁ freeZeroUnitIso.hom ≫ (ρ_ X).hom) ≫ f
  rw [← Category.assoc, ← whisker_exchange, Category.assoc, Category.assoc, rightUnitor_naturality]


/-! ### Level weak equivalences: two-out-of-three -/

lemma lev_comp' (n : ℕ) {X Y Z : SymmetricSpectrum} (f : X ⟶ Y) (g : Y ⟶ Z) :
    lev n (f ≫ g) = lev n f ≫ lev n g := (levF n).map_comp f g

lemma levelW_iso {X Y : SymmetricSpectrum} (e : X ≅ Y) : levelW e.hom := fun n => by
  have : IsIso (lev n e.hom) := Functor.map_isIso (levF n) e.hom
  exact StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _

lemma levelW_comp {X Y Z : SymmetricSpectrum} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : levelW f)
    (hg : levelW g) : levelW (f ≫ g) := fun n => by
  rw [lev_comp']; exact (hf n).comp (hg n)

lemma levelW_of_comp_left {X Y Z : SymmetricSpectrum} {f : X ⟶ Y} {g : Y ⟶ Z} (hg : levelW g)
    (hfg : levelW (f ≫ g)) : levelW f := fun n => by
  have := hfg n
  rw [lev_comp'] at this
  exact StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left (hg n) this

lemma levelW_of_comp_right {X Y Z : SymmetricSpectrum} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : levelW f)
    (hfg : levelW (f ≫ g)) : levelW g := fun n => by
  have := hfg n
  rw [lev_comp'] at this
  exact StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_right (hf n) this

lemma levelW_comp_iff_right {X Y Z : SymmetricSpectrum} {f : X ⟶ Y} (g : Y ⟶ Z) (hf : levelW f) :
    levelW (f ≫ g) ↔ levelW g :=
  ⟨levelW_of_comp_right hf, levelW_comp hf⟩

lemma levelW_of_comp_of_comp {X Y : SymmetricSpectrum} {q : X ⟶ Y} {g : Y ⟶ X}
    (h1 : levelW (q ≫ g)) (h2 : levelW (g ≫ q)) : levelW q := fun n => by
  have a := h1 n
  have b := h2 n
  rw [lev_comp'] at a b
  unfold StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence at a b ⊢
  rw [CategoryTheory.Functor.map_comp, TopCat.hom_comp] at a b
  exact StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_comp_of_comp a b

/-! ### Vertices and edges of mapping objects -/

/-- The vertex of a pointed map out of `S⁰`. -/
noncomputable def vertU {M : PointedSSet.{0}} (a : 𝟙_ PointedSSet.{0} ⟶ M) : M.right _⦋0⦌ :=
  a.right.app _ (PointedSSet.tensorUnitSimplex _)

lemma fromUnit_vert {M : PointedSSet.{0}} (a : 𝟙_ PointedSSet.{0} ⟶ M) : fromUnit M (vertU a) = a := by
  apply Under.UnderMorphism.ext
  ext n (o : Option PUnit)
  rcases o with _ | ⟨⟨⟩⟩
  · exact (PointedSSet.app_point a n).symm
  · change M.right.map (toZero n) (a.right.app _ (PointedSSet.tensorUnitSimplex _)) =
      a.right.app n (PointedSSet.tensorUnitSimplex n)
    rw [← NatTrans.naturality_apply]
    rfl

lemma vert_fromUnit {M : PointedSSet.{0}} (x : M.right _⦋0⦌) : vertU (fromUnit M x) = x := by
  change M.right.map (toZero (op ⦋0⦌)) x = x
  erw [toZero_zero, CategoryTheory.Functor.map_id]
  rfl

lemma fromUnit_injective {M : PointedSSet.{0}} : Function.Injective (fromUnit M) := fun x y h => by
  rw [← vert_fromUnit x, ← vert_fromUnit y, h]

lemma const_eq_δ (i : Fin 2) :
    SSet.stdSimplex.objEquiv (SSet.stdSimplex.const 1 i (op ⦋0⦌)) = SimplexCategory.δ (1 - i) := by
  ext j : 3
  fin_cases i <;> fin_cases j <;> rfl

/-- The pointed map `I₊ ⟶ M` of an edge. -/
noncomputable def edgeMap {M : PointedSSet.{0}} (s : M.right _⦋1⦌) : Iplus ⟶ M :=
  Under.homMk (coprod.desc M.hom (SSet.yonedaEquiv.symm s)) (coprod.inl_desc _ _)

lemma endpt_edgeMap {M : PointedSSet.{0}} (s : M.right _⦋1⦌) (i : Fin 2) :
    endpt i ≫ edgeMap s = fromUnit M (M.right.δ (1 - i) s) := by
  rw [endpt]
  refine (fromUnit_comp (X := Iplus) _ (edgeMap s)).trans ?_
  congr 1
  have h : (edgeMap s).right.app (op ⦋0⦌) ((coprod.inr : (Δ[1] : SSet.{0}) ⟶ Δ[0] ⨿ Δ[1]).app _
      (SSet.stdSimplex.const 1 i _)) = (SSet.yonedaEquiv.symm s).app _ (SSet.stdSimplex.const 1 i _) :=
    congrArg (fun φ : (Δ[1] : SSet.{0}) ⟶ M.right => φ.app (op ⦋0⦌) (SSet.stdSimplex.const 1 i _))
      (coprod.inr_desc _ _)
  refine h.trans ?_
  rw [SSet.yonedaEquiv_symm_app, const_eq_δ]
  rfl


/-! ### Vertices of `Map(X, Y)` as maps `X ⊗ S⁰ ⟶ Y` -/

/-- The map `X ⊗ S⁰ ⟶ Y` represented by a vertex of `Map(X, Y)`. -/
noncomputable def rep (X Y : SymmetricSpectrum) (x : ((MapG.obj (op X)).obj Y).right _⦋0⦌) :
    (TK.obj X).obj (𝟙_ PointedSSet.{0}) ⟶ Y :=
  ((mapAdj₂.adj X).homEquiv _ _).symm (fromUnit _ x)

/-- The vertex of `Map(X, Y)` of a map `X ⊗ S⁰ ⟶ Y`. -/
noncomputable def vtxOf (X Y : SymmetricSpectrum) (f : (TK.obj X).obj (𝟙_ PointedSSet.{0}) ⟶ Y) :
    ((MapG.obj (op X)).obj Y).right _⦋0⦌ :=
  vertU ((mapAdj₂.adj X).homEquiv _ _ f)

lemma rep_vtxOf (X Y : SymmetricSpectrum) (f : (TK.obj X).obj (𝟙_ PointedSSet.{0}) ⟶ Y) :
    rep X Y (vtxOf X Y f) = f := by
  rw [rep, vtxOf, fromUnit_vert, Equiv.symm_apply_apply]

lemma rep_injective (X Y : SymmetricSpectrum) : Function.Injective (rep X Y) := fun _ _ h =>
  fromUnit_injective (((mapAdj₂.adj X).homEquiv _ _).symm.injective h)

/-- Along an edge, the represented maps are simultaneously level weak or not. -/
lemma levelW_rep_of_edge (X Y : SymmetricSpectrum) {x₀ x₁ : ((MapG.obj (op X)).obj Y).right _⦋0⦌}
    (e : SSet.Edge x₀ x₁) : levelW (rep X Y x₀) ↔ levelW (rep X Y x₁) := by
  let H := ((mapAdj₂.adj X).homEquiv _ _).symm (edgeMap e.edge)
  have hH : ∀ i : Fin 2, (TK.obj X).map (endpt i) ≫ H =
      rep X Y (((MapG.obj (op X)).obj Y).right.δ (1 - i) e.edge) := fun i => by
    rw [rep, ← endpt_edgeMap, Adjunction.homEquiv_naturality_left_symm]
  have h0 := hH 0
  have h1 := hH 1
  rw [show (1 : Fin 2) - 0 = 1 from rfl, e.src_eq] at h0
  rw [show (1 : Fin 2) - 1 = 0 from rfl, e.tgt_eq] at h1
  rw [← h0, ← h1, levelW_comp_iff_right _ (levelW_TK_endpt X 0),
    levelW_comp_iff_right _ (levelW_TK_endpt X 1)]

lemma levelW_rep_of_eqvGen (X Y : SymmetricSpectrum) {x₀ x₁ : ((MapG.obj (op X)).obj Y).right _⦋0⦌}
    (h : Relation.EqvGen SSet.π₀Rel x₀ x₁) : levelW (rep X Y x₀) ↔ levelW (rep X Y x₁) := by
  induction h with
  | rel _ _ hr => exact levelW_rep_of_edge X Y hr.some
  | refl => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

lemma levelW_rep_of_mk_eq (X Y : SymmetricSpectrum) {x₀ x₁ : ((MapG.obj (op X)).obj Y).right _⦋0⦌}
    (h : SSet.π₀.mk x₀ = SSet.π₀.mk x₁) : levelW (rep X Y x₀) ↔ levelW (rep X Y x₁) :=
  levelW_rep_of_eqvGen X Y ((SSet.π₀.mk_eq_mk_iff _ _).1 h)

/-- Restriction along `q` on vertices. -/
lemma rep_pre {X Y : SymmetricSpectrum} (q : X ⟶ Y) (Z : SymmetricSpectrum)
    (x : ((MapG.obj (op Y)).obj Z).right _⦋0⦌) :
    rep X Z (((MapG.map q.op).app Z).right.app _ x) = (TK.map q).app _ ≫ rep Y Z x := by
  rw [rep, rep, ← mapAdj₂_homEquiv_symm_comp, fromUnit_comp]

/-- Postcomposition with `p` on vertices. -/
lemma rep_post (X : SymmetricSpectrum) {Y Z : SymmetricSpectrum} (p : Y ⟶ Z)
    (x : ((MapG.obj (op X)).obj Y).right _⦋0⦌) :
    rep X Z (((MapG.obj (op X)).map p).right.app _ x) = rep X Y x ≫ p := by
  rw [rep, rep, ← Adjunction.homEquiv_naturality_right_symm, fromUnit_comp]


/-- **Whitehead for mapping objects**: if restriction along `q` induces bijections
`π₀ Map(Y, X) → π₀ Map(X, X)` and `π₀ Map(Y, Y) → π₀ Map(X, Y)`, then `q` is a level weak
equivalence. -/
theorem levelW_of_bijective_mapπ₀ {X Y : SymmetricSpectrum} (q : X ⟶ Y)
    (h1 : Function.Bijective (SSet.mapπ₀ ((MapG.map q.op).app X).right))
    (h2 : Function.Bijective (SSet.mapπ₀ ((MapG.map q.op).app Y).right)) : levelW q := by
  have hnat : (TK.map q).app (𝟙_ PointedSSet.{0}) = (eUnit X).hom ≫ q ≫ (eUnit Y).inv := by
    rw [← Category.assoc, ← eUnit_natural, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨c, hc⟩ := h1.2 (SSet.π₀.mk (vtxOf X X (eUnit X).hom))
  induction c using SSet.π₀.rec with
  | mk w =>
  rw [SSet.mapπ₀_mk] at hc
  let g' := rep Y X w
  have W1 := levelW_rep_of_mk_eq X X hc
  rw [rep_pre, rep_vtxOf] at W1
  have hqg' : levelW ((TK.map q).app _ ≫ g') := W1.2 (levelW_iso _)
  -- the second test
  let P := ((MapG.obj (op X)).map q).right
  have hP : SSet.π₀.mk (P.app _ (((MapG.map q.op).app X).right.app _ w)) =
      SSet.π₀.mk (P.app _ (vtxOf X X (eUnit X).hom)) := by
    exact congrArg (SSet.mapπ₀ P) hc
  have e1 : P.app _ (((MapG.map q.op).app X).right.app _ w) =
      ((MapG.map q.op).app Y).right.app _ (vtxOf Y Y (g' ≫ q)) := by
    apply rep_injective
    rw [rep_post, rep_pre, rep_pre, rep_vtxOf, Category.assoc]
  have e2 : P.app _ (vtxOf X X (eUnit X).hom) =
      ((MapG.map q.op).app Y).right.app _ (vtxOf Y Y (eUnit Y).hom) := by
    apply rep_injective
    rw [rep_post, rep_pre, rep_vtxOf, rep_vtxOf, eUnit_natural]
  rw [e1, e2] at hP
  have W2 := levelW_rep_of_mk_eq Y Y (h2.1 hP)
  rw [rep_vtxOf, rep_vtxOf] at W2
  have hg'q : levelW (g' ≫ q) := W2.2 (levelW_iso _)
  refine levelW_of_comp_of_comp (g := (eUnit Y).inv ≫ g') ?_ ?_
  · rw [hnat] at hqg'
    simp only [Category.assoc] at hqg'
    exact levelW_of_comp_right (levelW_iso _) hqg'
  · rw [Category.assoc]
    exact levelW_comp (levelW_iso (eUnit Y).symm) hg'q

end StableAdams.SectionedFibrationClassification.SymStab
