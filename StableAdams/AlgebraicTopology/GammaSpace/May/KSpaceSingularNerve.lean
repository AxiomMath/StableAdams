module

public import StableAdams.AlgebraicTopology.GammaSpace.May.KSpaceProductEquiv
public import StableAdams.AlgebraicTopology.GammaSpace.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.SingletonProjection
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The singular-nerve Γ-space of the k-native forward May construction and its specialness

For a permutative category `𝒜` internal to k-spaces (`KPermCat`, in particular the underlying category of
continuous fixed-smash action data; no weak Hausdorff, unit or identity cofibration hypothesis):

* `ptSing C c₀`, `ptSingMap`: pointed singular nerves of internal categories in k-spaces;
* `piProj`, `piLevel`, **`isIso_piSingMap`**: `B_sing(C^ι) ≅ (B_sing C)^ι` for the k-product internal category;
* `epsOne`, `sigOne`, **`oneSingIso`**: `𝒜(𝟏) ≅ 𝒜` strictly, so `B_sing 𝒜(𝟏) ≅ B_sing 𝒜`;
* `PtKArrowCat`, **`ptSingFunctor : PtKArrowCat ⥤ PtSSet`**: the pointed singular nerve as a
  functor on internal
  categories in k-spaces with a chosen object;
* **`mayGammaK P : FinPt ⥤ PtKArrowCat`**: the Γ-category `𝐧 ↦ 𝒜(𝐧)`, pointed at the unit object;
* **`maySingGamma P : GammaSpace`**: `𝐧 ↦ B_sing 𝒜(𝐧)` pointed at the unit object, maps `B_sing(d^𝒜)`, reduced;
  its functor is `maySingFunctor P = mayGammaK P ⋙ ptSingFunctor` (by definition,
  `maySingFunctor_eq`);
* **`segalMap_eq`**: the Segal map is `B_sing(P) ≫ piSingMap ≫ segalPsi`, with `P` the singleton restriction;
* **`maySingGamma_isSpecial`**: the Γ-space is special: `B_sing P` is weak by the continuous section `J` and the
  forward comparison transformation `γ : 1 ⇒ JP` (no continuous inverse family).

These are the `ContPermCat` statements with the same formulas, for `KPermCat`.
-/

open CategoryTheory Opposite StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.KBar

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.MayGamma

section PiSing

variable (C : KArrowCat.{u}) (ι : Type) 

/-- **The projection** `C^ι → C` to the `i`-th factor. -/
def piProj (i : ι) : KArrowFunctor (piK C ι) C where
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
def piObj {k : ℕ} (F : ι → C.Level k) (j : Fin (k + 1)) : (piK C ι).Obj :=
  (show (piK C ι).Ob from fun i => ((F i).obj j : C.Ob) : (piK C ι).Obj)

/-- The consecutive arrows of the product string. -/
def piArr {k : ℕ} (F : ι → C.Level k) (j : Fin k) :
    @Quiver.Hom (piK C ι).Obj _ (piObj F j.castSucc) (piObj F j.succ) :=
  ⟨show (piK C ι).Mor from fun i =>
      (((F i).map (homOfLE (Fin.castSucc_le_succ j)) : _ ⟶ _) : ArrowCat.Hom _ _ _).val,
    funext fun i => (((F i).map (homOfLE (Fin.castSucc_le_succ j)) : _ ⟶ _) : ArrowCat.Hom _ _ _).src_eq,
    funext fun i => (((F i).map (homOfLE (Fin.castSucc_le_succ j)) : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq⟩

/-- **The product string** of a family of strings. -/
def piLevel {k : ℕ} (F : ι → C.Level k) : (piK C ι).Level k :=
  ComposableArrows.mkOfObjOfMapSucc (piObj F) (piArr F)

theorem piLevel_obj {k : ℕ} (F : ι → C.Level k) (j : Fin (k + 1)) :
    ((piLevel F).obj j : (piK C ι).Ob) = (show (piK C ι).Ob from fun i => ((F i).obj j : C.Ob)) := rfl

theorem piLevel_map' {k : ℕ} (F : ι → C.Level k) (j : Fin k) :
    (((piLevel F).map' j (j + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).val =
      (show (piK C ι).Mor from fun i => (((F i).map' j (j + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).val) := by
  unfold piLevel
  exact congrArg (fun f => ((f : _ ⟶ _) : ArrowCat.Hom _ _ _).val)
    (ComposableArrows.mkOfObjOfMapSucc_map_succ _ (piArr F) j j.2)

theorem piProj_levelMap_piLevel {k : ℕ} (F : ι → C.Level k) (i : ι) :
    (piProj C ι i).levelMap k (piLevel F) = F i := by
  apply KArrowCat.coords_injective
  refine Prod.ext (funext fun j => rfl) (funext fun j => ?_)
  change (show ι → C.Mor from (((piLevel F).map' j (j + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).val) i = _
  rw [piLevel_map' F j]
  rfl

theorem piLevel_piProj {k : ℕ} (G : (piK C ι).Level k) :
    piLevel (fun i => (piProj C ι i).levelMap k G) = G := by
  apply KArrowCat.coords_injective
  refine Prod.ext (funext fun j => rfl) (funext fun j => ?_)
  change (((piLevel _).map' j (j + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).val = _
  rw [piLevel_map' _ j]
  rfl

theorem continuous_piLevel {T : Type*} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T] {k : ℕ}
    {F : T → ι → C.Level k} (hF : ∀ i, Continuous fun t => F t i) : Continuous fun t => piLevel (F t) := by
  refine (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T ((piK C ι).Level k) _
    (TopologicalSpace.induced ((piK C ι).coords k) inferInstance) _ _).1 (continuous_induced_rng.2 ?_)
  refine (continuous_pi fun j => ?_).prodMk (continuous_pi fun j => ?_)
  · exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T (∀ i : ι, C.Ob) _).1
      (continuous_pi fun i => (KArrowCat.continuous_obj j).comp (hF i))
  · have : (fun t => (((piLevel (F t)).map' j (j + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).val) =
        fun t => (show (piK C ι).Mor from fun i => (((F t i).map' j (j + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).val) :=
      funext fun t => piLevel_map' _ j
    change Continuous fun t => (((piLevel (F t)).map' j (j + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).val
    rw [this]
    exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T (∀ i : ι, C.Mor) _).1
      (continuous_pi fun i => (KArrowCat.continuous_arr_succ (A := C) j j.2).comp (hF i))

variable (ι) in
/-- The `ι`-fold product simplicial set. -/
def piSSet (X : SSet.{u}) : SSet.{u} where
  obj K := ι → X.obj K
  map θ := TypeCat.ofHom fun x i => X.map θ (x i)
  map_id K := by ext; simp
  map_comp f g := by ext; simp

variable (C ι) in
/-- **The product map** `B_sing(C^ι) → (B_sing C)^ι`. -/
def piSingMap : (piK C ι).singNerve ⟶ piSSet ι C.singNerve where
  app K := TypeCat.ofHom fun σ i => (piProj C ι i).singNerveMap.app K σ
  naturality K L θ := by
    ext σ
    funext i
    exact congrFun (congrArg (fun f => (ConcreteCategory.hom f : _ → _))
      ((piProj C ι i).singNerveMap.naturality θ)) σ

theorem piSingMap_app (K : SimplexCategoryᵒᵖ) (σ : (piK C ι).singNerve.obj K) (i : ι) :
    (piSingMap C ι).app K σ i = (piProj C ι i).singNerveMap.app K σ := rfl

/-- **`B_sing(C^ι) ≅ (B_sing C)^ι`.** -/
theorem isIso_piSingMap : IsIso (piSingMap C ι) := by
  have : ∀ K, IsIso ((piSingMap C ι).app K) := fun K => by
    rw [isIso_iff_bijective]
    let E := TopCat.toSSetObjEquiv ((piK C ι).internalNerve.obj K) K
    let E' := TopCat.toSSetObjEquiv (C.internalNerve.obj K) K
    have happ : ∀ σ i, E' ((piSingMap C ι).app K σ i) =
        (TopCat.ofHom ⟨(piProj C ι i).levelMap K.unop.len, (piProj C ι i).continuous_levelMap _⟩ :
          (piK C ι).internalNerve.obj K ⟶ C.internalNerve.obj K).hom.comp (E σ) := fun σ i => rfl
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


end PiSing

/-- The unique non-basepoint of `𝟏`. -/
def oneS : {s : Fin 2 // s ≠ 0} := ⟨1, by decide⟩

instance : Subsingleton {s : Fin 2 // s ≠ 0} :=
  ⟨fun a b => Subtype.ext (by have := a.2; have := b.2; omega)⟩

theorem rs2_cases (S : RigidSubset (Fin 2) 0) : S = ⊥ ∨ S = single oneS := by
  by_cases h : (1 : Fin 2) ∈ S.carrier
  · refine Or.inr (RigidSubset.ext ?_)
    ext x
    fin_cases x
    · simp [single, oneS, S.base_mem]
    · simp [single, oneS, h]
  · refine Or.inl (RigidSubset.ext ?_)
    ext x
    fin_cases x
    · simp [S.base_mem]
    · simp [h]

theorem disj2 {S T : RigidSubset (Fin 2) 0} (h : Disj S T) : S = ⊥ ∨ T = ⊥ := by
  rcases rs2_cases S with hS | hS
  · exact Or.inl hS
  rcases rs2_cases T with hT | hT
  · exact Or.inr hT
  exfalso
  have h1 : (1 : Fin 2) ∈ S.carrier ∩ T.carrier := by
    rw [hS, hT]; simp [single, oneS]
  rw [h] at h1
  simp at h1

theorem deg2_le (S : RigidSubset (Fin 2) 0) : S.deg ≤ 1 := by
  rcases rs2_cases S with rfl | rfl
  · rw [deg_bot]; omega
  · rw [deg_single]

variable {P : KPermCat.{u}}

/-- **`JP = 1` on objects of `𝒜(𝟏)`.** -/
theorem sectionObj_restriction_one (a : MayObj P.toPermCat (Fin 2) 0) :
    sectionObj ((restriction P.toPermCat (Fin 2) 0).obj a) = a := by
  have hob : ∀ S, (sectionObj ((restriction P.toPermCat (Fin 2) 0).obj a)).ob S = a.ob S := fun S =>
    sectionObj_restriction_ob_of_deg_le_one a S (deg2_le S)
  refine MayObj.ext_val hob fun S T h => ?_
  rcases disj2 h with rfl | rfl
  · rw [MayObj.cmpVal_bot_left, MayObj.cmpVal_bot_left, hob]
  · rw [MayObj.cmpVal_bot_right, MayObj.cmpVal_bot_right, hob]

theorem cv_bot (f : MayArr P.toPermCat (Fin 2) 0) : f.cv ⊥ = P.ident P.unit := by
  change ((f.hom.app ⊥ : _ ⟶ _) : ArrowCat.Hom _ _ _).val = _
  rw [f.hom.app_bot, ArrowCat.eqToHom_val, f.src.ob_bot]

/-- **`JP = 1` on total arrows of `𝒜(𝟏)`.** -/
theorem sectionArr_restriction_one (f : KMayArrTop P (Fin 2) 0) :
    (sectionCont P (Fin 2) 0).morMap ((restrictionCont P (Fin 2) 0).morMap f) = f := by
  have hs : ((sectionCont P (Fin 2) 0).morMap ((restrictionCont P (Fin 2) 0).morMap f) :
      MayArr P.toPermCat (Fin 2) 0).src =
      sectionObj ((restriction P.toPermCat (Fin 2) 0).obj (show MayArr P.toPermCat (Fin 2) 0 from f).src) :=
    congrArg sectionObj (funext fun s => MayArr.src_cv _ _)
  have ht : ((sectionCont P (Fin 2) 0).morMap ((restrictionCont P (Fin 2) 0).morMap f) :
      MayArr P.toPermCat (Fin 2) 0).tgt =
      sectionObj ((restriction P.toPermCat (Fin 2) 0).obj (show MayArr P.toPermCat (Fin 2) 0 from f).tgt) :=
    congrArg sectionObj (funext fun s => MayArr.tgt_cv _ _)
  refine MayArr.ext_cv (hs.trans (sectionObj_restriction_one _)) (ht.trans (sectionObj_restriction_one _))
    fun S => ?_
  rcases rs2_cases S with rfl | rfl
  · change mapVal _ (ordList ⊥) = _
    rw [ordList_bot]
    exact (cv_bot (show MayArr P.toPermCat (Fin 2) 0 from f)).symm
  · exact congrFun (restriction_section_morMap ((restrictionCont P (Fin 2) 0).morMap f)) oneS

variable (P) in
/-- The constant family `𝒜 → 𝒜^{𝟏 ∖ 0}`. -/
def constFam : KArrowFunctor P.toKArrowCat (prodCat P (Fin 2) 0) where
  obMap x := show {s : Fin 2 // s ≠ 0} → P.Ob from fun _ => x
  morMap f := show {s : Fin 2 // s ≠ 0} → P.Mor from fun _ => f
  continuous_obMap := by
    have := P.toKArrowCat.cgOb
    exact continuous_toKPi _ fun _ => continuous_id
  continuous_morMap := by
    have := P.toKArrowCat.cgMor
    exact continuous_toKPi _ fun _ => continuous_id
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

variable (P) in
/-- **`𝒜(𝟏) → 𝒜`**, `a ↦ a_{0,1}`. -/
def epsOne : KArrowFunctor (mayK P (Fin 2) 0) P.toKArrowCat :=
  (restrictionCont P (Fin 2) 0).comp (piProj P.toKArrowCat {s : Fin 2 // s ≠ 0} oneS)

variable (P) in
/-- **`𝒜 → 𝒜(𝟏)`**, the ordered tensor of the constant family. -/
def sigOne : KArrowFunctor P.toKArrowCat (mayK P (Fin 2) 0) :=
  (constFam P).comp (sectionCont P (Fin 2) 0)

theorem epsOne_sigOne : (sigOne P).comp (epsOne P) = KArrowFunctor.id _ :=
  kfunctor_ext (funext fun x => congrFun (restriction_section_obMap ((constFam P).obMap x)) oneS)
    (funext fun φ => congrFun (restriction_section_morMap ((constFam P).morMap φ)) oneS)

theorem constFam_epsOne_obMap (a : KMayTop P (Fin 2) 0) :
    (constFam P).obMap ((epsOne P).obMap a) = (restrictionCont P (Fin 2) 0).obMap a :=
  funext fun s => by rw [Subsingleton.elim s oneS]; rfl

theorem constFam_epsOne_morMap (f : KMayArrTop P (Fin 2) 0) :
    (constFam P).morMap ((epsOne P).morMap f) = (restrictionCont P (Fin 2) 0).morMap f :=
  funext fun s => by rw [Subsingleton.elim s oneS]; rfl

theorem sigOne_epsOne : (epsOne P).comp (sigOne P) = KArrowFunctor.id _ := by
  refine kfunctor_ext (funext fun a => ?_) (funext fun f => ?_)
  · change (sectionCont P (Fin 2) 0).obMap ((constFam P).obMap ((epsOne P).obMap a)) = a
    exact (congrArg (sectionCont P (Fin 2) 0).obMap (constFam_epsOne_obMap a)).trans
      (sectionObj_restriction_one (show MayObj P.toPermCat (Fin 2) 0 from a))
  · change (sectionCont P (Fin 2) 0).morMap ((constFam P).morMap ((epsOne P).morMap f)) = f
    exact (congrArg (sectionCont P (Fin 2) 0).morMap (constFam_epsOne_morMap f)).trans
      (sectionArr_restriction_one f)

variable (P) in
/-- **`B_sing 𝒜(𝟏) ≅ B_sing 𝒜`.** -/
def oneSingIso : (mayK P (Fin 2) 0).singNerve ≅ P.toKArrowCat.singNerve where
  hom := (epsOne P).singNerveMap
  inv := (sigOne P).singNerveMap
  hom_inv_id := by rw [← KArrowFunctor.singNerveMap_comp, sigOne_epsOne, KArrowFunctor.singNerveMap_id]
  inv_hom_id := by rw [← KArrowFunctor.singNerveMap_comp, epsOne_sigOne, KArrowFunctor.singNerveMap_id]

theorem epsOne_unit : (epsOne P).obMap (MayObj.unitObj P.toPermCat (Fin 2) 0) = P.unit := rfl

/-! ### Pointed singular nerves -/

section Pointed

variable {A B C : KArrowCat.{u}}

theorem singBase_map (C : KArrowCat.{u}) (c₀ : C.Ob) {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) :
    C.singNerve.map θ (C.singBase c₀ K) = C.singBase c₀ L := by
  apply (TopCat.toSSetObjEquiv (C.internalNerve.obj L) L).injective
  ext w
  rfl

/-- **The pointed singular nerve** of `C` at the object `c₀`. -/
def ptSing (C : KArrowCat.{u}) (c₀ : C.Ob) : PtSSet.{u} where
  obj K := ⟨C.singNerve.obj K, C.singBase c₀ K⟩
  map θ := ⟨C.singNerve.map θ, singBase_map C c₀ θ⟩
  map_id K := Pointed.Hom.ext (by
    funext σ
    exact congrFun (congrArg (fun f => (ConcreteCategory.hom f : _ → _)) (C.singNerve.map_id K)) σ)
  map_comp f g := Pointed.Hom.ext (by
    funext σ
    exact congrFun (congrArg (fun f => (ConcreteCategory.hom f : _ → _)) (C.singNerve.map_comp f g)) σ)

theorem toSSet_ptSing (C : KArrowCat.{u}) (c₀ : C.Ob) : PtSSet.toSSet.obj (ptSing C c₀) = C.singNerve :=
  rfl

/-- The pointed map of a continuous internal functor preserving the chosen objects. -/
def ptSingMap (Φ : KArrowFunctor A B) {a₀ : A.Ob} {b₀ : B.Ob} (h : Φ.obMap a₀ = b₀) :
    ptSing A a₀ ⟶ ptSing B b₀ where
  app K := ⟨Φ.singNerveMap.app K, (Φ.singNerveMap_base a₀ K).trans (by rw [h]; rfl)⟩
  naturality K L θ := Pointed.Hom.ext (by
    funext σ
    exact congrFun (congrArg (fun f => (ConcreteCategory.hom f : _ → _)) (Φ.singNerveMap.naturality θ)) σ)

theorem ptSingMap_app (Φ : KArrowFunctor A B) {a₀ : A.Ob} {b₀ : B.Ob} (h : Φ.obMap a₀ = b₀)
    (K : SimplexCategoryᵒᵖ) (σ : A.singNerve.obj K) :
    ((ptSingMap Φ h).app K).toFun σ = Φ.singNerveMap.app K σ := rfl

theorem ptSingMap_congr {Φ Ψ : KArrowFunctor A B} (e : Φ = Ψ) {a₀ : A.Ob} {b₀ : B.Ob}
    (h : Φ.obMap a₀ = b₀) (h' : Ψ.obMap a₀ = b₀) : ptSingMap Φ h = ptSingMap Ψ h' := by
  subst e; rfl

theorem ptSingMap_id {a₀ : A.Ob} : ptSingMap (KArrowFunctor.id A) (rfl : _ = a₀) = 𝟙 _ := by
  refine NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun σ => ?_))
  change (KArrowFunctor.id A).singNerveMap.app K σ = σ
  rw [KArrowFunctor.singNerveMap_id]; rfl

theorem ptSingMap_comp (Φ : KArrowFunctor A B) (Ψ : KArrowFunctor B C) {a₀ : A.Ob} {b₀ : B.Ob} {c₀ : C.Ob}
    (h : Φ.obMap a₀ = b₀) (h' : Ψ.obMap b₀ = c₀) :
    ptSingMap (Φ.comp Ψ) (by change Ψ.obMap (Φ.obMap a₀) = c₀; rw [h, h']) = ptSingMap Φ h ≫ ptSingMap Ψ h' := by
  refine NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun σ => ?_))
  change (Φ.comp Ψ).singNerveMap.app K σ = Ψ.singNerveMap.app K (Φ.singNerveMap.app K σ)
  rw [KArrowFunctor.singNerveMap_comp]; rfl

theorem singNerveMap_comp_apply (Φ : KArrowFunctor A B) (Ψ : KArrowFunctor B C) (K : SimplexCategoryᵒᵖ)
    (σ : A.singNerve.obj K) : (Φ.comp Ψ).singNerveMap.app K σ = Ψ.singNerveMap.app K (Φ.singNerveMap.app K σ) := by
  rw [KArrowFunctor.singNerveMap_comp]; rfl

/-- Simplices of a category with subsingleton object and arrow spaces are unique. -/
theorem subsingleton_singNerve (C : KArrowCat.{u}) [Subsingleton C.Ob] [Subsingleton C.Mor]
    (K : SimplexCategoryᵒᵖ) : Subsingleton (C.singNerve.obj K) := by
  constructor
  intro σ σ'
  apply (TopCat.toSSetObjEquiv (C.internalNerve.obj K) K).injective
  ext w
  apply KArrowCat.coords_injective
  exact Prod.ext (funext fun _ => Subsingleton.elim _ _) (funext fun _ => Subsingleton.elim _ _)

end Pointed

/-! ### Internal categories in k-spaces with a chosen object -/

/-- An internal category in k-spaces with a chosen object. -/
structure PtKArrowCat where
  /-- the internal category -/
  cat : KArrowCat.{u}
  /-- the chosen object -/
  pt : cat.Ob

namespace PtKArrowCat

/-- Continuous internal functors preserving the chosen objects. -/
@[ext]
structure Hom (A B : PtKArrowCat.{u}) where
  /-- the underlying continuous internal functor -/
  functor : KArrowFunctor A.cat B.cat
  map_pt : functor.obMap A.pt = B.pt

instance : Category PtKArrowCat.{u} where
  Hom := Hom
  id A := ⟨KArrowFunctor.id A.cat, rfl⟩
  comp F G := ⟨F.functor.comp G.functor, by
    change G.functor.obMap (F.functor.obMap _) = _
    rw [F.map_pt, G.map_pt]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[simp] theorem id_functor (A : PtKArrowCat.{u}) :
    (𝟙 A : Hom A A).functor = KArrowFunctor.id A.cat := rfl

@[simp] theorem comp_functor {A B C : PtKArrowCat.{u}} (F : A ⟶ B) (G : B ⟶ C) :
    (F ≫ G : Hom A C).functor = F.functor.comp G.functor := rfl

end PtKArrowCat

/-- **The pointed singular nerve as a functor** on internal categories in k-spaces with a chosen
object:
`(C, c₀) ↦ (B_sing C, c₀)` and `Φ ↦ B_sing Φ`. -/
def ptSingFunctor : PtKArrowCat.{u} ⥤ PtSSet.{u} where
  obj A := ptSing A.cat A.pt
  map F := ptSingMap F.functor F.map_pt
  map_id _ := ptSingMap_id
  map_comp F G := ptSingMap_comp F.functor G.functor F.map_pt G.map_pt

@[simp] theorem ptSingFunctor_obj (A : PtKArrowCat.{u}) :
    ptSingFunctor.obj A = ptSing A.cat A.pt := rfl

@[simp] theorem ptSingFunctor_map {A B : PtKArrowCat.{u}} (F : A ⟶ B) :
    ptSingFunctor.map F = ptSingMap F.functor F.map_pt := rfl

theorem ptSingFunctor_map_comp {A B C : PtKArrowCat.{u}} (F : A ⟶ B) (G : B ⟶ C) :
    ptSingFunctor.map (F ≫ G) = ptSingFunctor.map F ≫ ptSingFunctor.map G :=
  ptSingFunctor.map_comp F G

/-! ### The Γ-space -/

variable (P : KPermCat.{u})

/-- `𝒜(𝐧)` on the skeleton `FinPt`. -/
abbrev mayAt (n : StableAdams.GammaSpaceHomotopyTheory.FinPt) : KArrowCat.{u} := mayK P (Fin (n.n + 1)) 0

/-- `d^𝒜` on the skeleton `FinPt`. -/
abbrev mayMapAt {m n : StableAdams.GammaSpaceHomotopyTheory.FinPt} (f : m ⟶ n) : KArrowFunctor (mayAt P m) (mayAt P n) :=
  mayReindexK P f.toFun 0

/-- The unit object of `𝒜(𝐧)`. -/
abbrev unitAt (n : StableAdams.GammaSpaceHomotopyTheory.FinPt) : (mayAt P n).Ob := MayObj.unitObj P.toPermCat (Fin (n.n + 1)) 0

theorem mayMapAt_id (n : StableAdams.GammaSpaceHomotopyTheory.FinPt) : mayMapAt P (𝟙 n) = KArrowFunctor.id _ := mayReindexK_id

theorem mayMapAt_comp {m n k : StableAdams.GammaSpaceHomotopyTheory.FinPt} (f : m ⟶ n) (g : n ⟶ k) :
    mayMapAt P (f ≫ g) = (mayMapAt P f).comp (mayMapAt P g) :=
  mayReindexK_comp f.toFun 0 g.toFun 0 g.map_zero

theorem reindex_unit {m n : StableAdams.GammaSpaceHomotopyTheory.FinPt} (f : m ⟶ n) :
    (mayMapAt P f).obMap (unitAt P m) = unitAt P n :=
  MayObj.reindexObj_unit _ _

/-- **The Γ-category of the k-native May construction**: `𝐧 ↦ 𝒜(𝐧)` pointed at its unit object,
with the
reindexing functors `d^𝒜`. -/
def mayGammaK : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ PtKArrowCat.{u} where
  obj n := ⟨mayAt P n, unitAt P n⟩
  map f := ⟨mayMapAt P f, reindex_unit P f⟩
  map_id n := PtKArrowCat.Hom.ext (mayMapAt_id P n)
  map_comp f g := PtKArrowCat.Hom.ext (mayMapAt_comp P f g)

@[simp] theorem mayGammaK_obj (n : StableAdams.GammaSpaceHomotopyTheory.FinPt) :
    (mayGammaK P).obj n = ⟨mayAt P n, unitAt P n⟩ := rfl

@[simp] theorem mayGammaK_map_functor {m n : StableAdams.GammaSpaceHomotopyTheory.FinPt}
    (f : m ⟶ n) :
    ((mayGammaK P).map f).functor = mayMapAt P f := rfl

theorem mayGammaK_map_comp {m n k : StableAdams.GammaSpaceHomotopyTheory.FinPt} (f : m ⟶ n)
    (g : n ⟶ k) :
    (mayGammaK P).map (f ≫ g) = (mayGammaK P).map f ≫ (mayGammaK P).map g :=
  (mayGammaK P).map_comp f g

/-- **The singular-nerve Γ-object** `𝐧 ↦ B_sing 𝒜(𝐧)`, pointed at the unit object: the Γ-category
`mayGammaK P` followed by the pointed singular nerve `ptSingFunctor`. -/
def maySingFunctor : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ PtSSet.{u} :=
  mayGammaK P ⋙ ptSingFunctor

/-- The singular-nerve Γ-object is the composite of the two steps. -/
theorem maySingFunctor_eq : maySingFunctor P = mayGammaK P ⋙ ptSingFunctor := rfl

theorem maySingFunctor_obj (n : StableAdams.GammaSpaceHomotopyTheory.FinPt) :
    (maySingFunctor P).obj n = ptSing (mayAt P n) (unitAt P n) := rfl

theorem maySingFunctor_map {m n : StableAdams.GammaSpaceHomotopyTheory.FinPt} (f : m ⟶ n) :
    (maySingFunctor P).map f = ptSingMap (mayMapAt P f) (reindex_unit P f) := rfl

theorem maySingFunctor_map_comp {m n k : StableAdams.GammaSpaceHomotopyTheory.FinPt} (f : m ⟶ n)
    (g : n ⟶ k) :
    (maySingFunctor P).map (f ≫ g) = (maySingFunctor P).map f ≫ (maySingFunctor P).map g :=
  (maySingFunctor P).map_comp f g

/-- `B_sing 𝒜(𝟎)` is the point. -/
theorem maySingGamma_reduced : IsReduced (maySingFunctor P) := fun K => by
  have h := mayK_zero_subsingleton (P := P)
  exact @subsingleton_singNerve (mayAt P (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0)) h.1 h.2
    K

/-- **The singular-nerve Γ-space of the forward May construction.** -/
def maySingGamma : GammaSpace.{u} := ⟨maySingFunctor P, maySingGamma_reduced P⟩

theorem maySingGamma_act {m n : StableAdams.GammaSpaceHomotopyTheory.FinPt} (f : m ⟶ n) (K : SimplexCategoryᵒᵖ)
    (σ : (mayAt P m).singNerve.obj K) :
    (maySingGamma P).act f K σ = (mayMapAt P f).singNerveMap.app K σ := rfl

theorem maySing_map_eq {m n : StableAdams.GammaSpaceHomotopyTheory.FinPt} (f : m ⟶ n) :
    (maySingGamma P).obj.map f = ptSingMap (mayMapAt P f) (reindex_unit P f) := rfl


variable (P : KPermCat.{u})

/-- The singleton `{0, i + 1}` of `𝐧`. -/
def succS {n : ℕ} (i : Fin n) : {s : Fin (n + 1) // s ≠ 0} := ⟨i.succ, Fin.succ_ne_zero i⟩

theorem pullback_proj {n : ℕ} (i : Fin n) :
    pullback (a₀ := (0 : Fin (n + 1))) (FinPt.proj n i).toFun 0 (single oneS) = single (succS i) := by
  refine RigidSubset.ext ?_
  ext a
  rw [mem_pullback]
  simp only [single, oneS, succS, Finset.mem_insert, Finset.mem_singleton, FinPt.proj]
  constructor
  · rintro (h | ⟨h, h'⟩)
    · exact Or.inl h
    · right
      by_contra hne
      exact h' (by simp [hne])
  · rintro (h | h)
    · exact Or.inl h
    · right; subst h; simp

/-- **`ε ∘ pᵢ^𝒜 = prᵢ₊₁ ∘ P`.** -/
theorem reindex_proj_eps {n : ℕ} (i : Fin n) :
    (mayMapAt P (FinPt.proj n i)).comp (epsOne P) =
      (restrictionCont P (Fin (n + 1)) 0).comp (piProj P.toKArrowCat _ (succS i)) := by
  refine kfunctor_ext (funext fun a => ?_) (funext fun f => ?_)
  · change (show MayObj P.toPermCat (Fin (n + 1)) 0 from a).ob (pullback (FinPt.proj n i).toFun 0 (single oneS)) =
      (show MayObj P.toPermCat (Fin (n + 1)) 0 from a).ob (single (succS i))
    rw [pullback_proj]
  · change (show MayArr P.toPermCat (Fin (n + 1)) 0 from f).cv (pullback (FinPt.proj n i).toFun 0 (single oneS)) =
      (show MayArr P.toPermCat (Fin (n + 1)) 0 from f).cv (single (succS i))
    rw [pullback_proj]

/-- `x ↦ (B_sing σ (x_{i+1}))ᵢ`. -/
def segalPsi (n : ℕ) :
    piSSet {s : Fin (n + 1) // s ≠ 0} P.toKArrowCat.singNerve ⟶
      SSetPow (mayK P (Fin 2) 0).singNerve n where
  app K := TypeCat.ofHom fun x i => (sigOne P).singNerveMap.app K (x (succS i))
  naturality K L θ := by
    ext x
    funext i
    exact congrFun (congrArg (fun f => (ConcreteCategory.hom f : _ → _)) ((sigOne P).singNerveMap.naturality θ))
      (x (succS i))

/-- Its inverse `y ↦ (B_sing ε (y_{s - 1}))ₛ`. -/
def segalPsiInv (n : ℕ) :
    SSetPow (mayK P (Fin 2) 0).singNerve n ⟶
      piSSet {s : Fin (n + 1) // s ≠ 0} P.toKArrowCat.singNerve where
  app K := TypeCat.ofHom fun y s => (epsOne P).singNerveMap.app K (y (s.1.pred s.2))
  naturality K L θ := by
    ext y
    funext s
    exact congrFun (congrArg (fun f => (ConcreteCategory.hom f : _ → _)) ((epsOne P).singNerveMap.naturality θ))
      (y (s.1.pred s.2))

theorem eps_sig_apply (K : SimplexCategoryᵒᵖ) (x : P.toKArrowCat.singNerve.obj K) :
    (epsOne P).singNerveMap.app K ((sigOne P).singNerveMap.app K x) = x :=
  congrFun (congrArg (fun f => (ConcreteCategory.hom f : _ → _)) (congrArg (fun f => NatTrans.app f K)
    (oneSingIso P).inv_hom_id)) x

theorem sig_eps_apply (K : SimplexCategoryᵒᵖ) (y : (mayK P (Fin 2) 0).singNerve.obj K) :
    (sigOne P).singNerveMap.app K ((epsOne P).singNerveMap.app K y) = y :=
  congrFun (congrArg (fun f => (ConcreteCategory.hom f : _ → _)) (congrArg (fun f => NatTrans.app f K)
    (oneSingIso P).hom_inv_id)) y

theorem isIso_segalPsi (n : ℕ) : IsIso (segalPsi P n) := by
  refine ⟨⟨segalPsiInv P n, ?_, ?_⟩⟩
  · ext K x
    funext s
    change (epsOne P).singNerveMap.app K ((sigOne P).singNerveMap.app K (x (succS (s.1.pred s.2)))) = x s
    rw [eps_sig_apply]
    exact congrArg x (Subtype.ext (Fin.succ_pred s.1 s.2))
  · ext K y
    funext i
    change (sigOne P).singNerveMap.app K ((epsOne P).singNerveMap.app K (y ((succS i).1.pred (succS i).2))) = y i
    rw [sig_eps_apply]
    exact congrArg y (Fin.pred_succ i)

/-- **The Segal map is `B_sing(P)` followed by an isomorphism.** -/
theorem segalMap_eq (n : ℕ) :
    (maySingGamma P).segalMap n =
      (restrictionCont P (Fin (n + 1)) 0).singNerveMap ≫ piSingMap P.toKArrowCat _ ≫ segalPsi P n := by
  ext K σ
  funext i
  change (mayMapAt P (FinPt.proj n i)).singNerveMap.app K σ =
    (sigOne P).singNerveMap.app K ((piProj P.toKArrowCat _ (succS i)).singNerveMap.app K
      ((restrictionCont P (Fin (n + 1)) 0).singNerveMap.app K σ))
  refine (sig_eps_apply P K _).symm.trans (congrArg (fun y => (sigOne P).singNerveMap.app K y) ?_)
  exact (singNerveMap_comp_apply _ _ K σ).symm.trans
    ((congrArg (fun Φ => (KArrowFunctor.singNerveMap Φ).app K σ) (reindex_proj_eps P i)).trans
      (singNerveMap_comp_apply _ _ K σ))

/-- **`B_sing(P)` is a Kan–Quillen weak equivalence** (continuous section `J` and the based forward contraction). -/
theorem isWeak_restriction (A : Type) [DecidableEq A] [LinearOrder A] (a₀ : A) :
    SSetW.IsWeakEquivalence (restrictionCont P A a₀).singNerveMap :=
  (weak_of_retraction _ _ (section_comp_restriction P A a₀) (gammaContNatTrans P A a₀)).1

/-- **The singular-nerve May Γ-space is special.** -/
theorem maySingGamma_isSpecial : (maySingGamma P).IsSpecial := fun n => by
  rw [segalMap_eq]
  have := isIso_segalPsi P n
  have := isIso_piSingMap (C := P.toKArrowCat) (ι := {s : Fin (n + 1) // s ≠ 0})
  exact (isWeak_restriction P (Fin (n + 1)) 0).comp
    (SSetW.isWeakEquivalence_of_isIso (piSingMap P.toKArrowCat _ ≫ segalPsi P n))


end StableAdams.ConnectiveComplexKTheory.MayGamma
