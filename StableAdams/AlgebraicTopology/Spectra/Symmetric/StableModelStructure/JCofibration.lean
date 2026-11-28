module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.FiberDetection
public import Mathlib.CategoryTheory.Monoidal.PushoutProduct
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.DetectionFibrantTarget
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.SimplicialOmegaSpectrum
public import Mathlib

@[expose] public section

/-!
# `J`-cofibrations, SM7 for `J`, and the fiber reduction of detection

* `levelT_of_rlp_genJ_of_fiber_WOmega`: a `J`-injective map (arbitrary target) whose fiber over a
  point lies in `W_Ω` is a level trivial fibration (`J`-fibrant-target detection applied to
  the fiber, the level identification of fibers, and `levelT_of_rlp_genJ_of_fiber`).
* `lift_ppSq_c`: `c_n □ j` lifts against every `J`-injective map, for each pointed mono `j`.
* `ppSq_llp_rlp_genJ` (**SM7 for `J`**): `i □ j` is a `J`-cofibration for every `J`-cofibration
  `i` and pointed mono `j`. For the generators `c_n □ (∂Δ[m]₊ → Δ[m]₊)` the Mathlib pushout-product
  associator gives `(c_n □ F₀b) □ F₀j ≅ c_n □ F₀(b □ j)` (`arrJcPPIso`), with
  `ppFreeArrowIso`.
* `llp_rlp_genJ_le_WOmega`: every `J`-cofibration lies in `W_Ω`; mapping it into a `J`-fibrant
  spectrum is a trivial fibration (`rlp_I_mapPre_of_llp_rlp_genJ`), for arbitrary attaching objects.
-/

open CategoryTheory Limits Opposite Simplicial MorphismProperty

set_option linter.style.haveILetI false

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab

/-- **Detection reduces to the fiber**: a `J`-injective map (arbitrary target) whose fiber over a
point lies in `W_Ω` is a level trivial fibration. -/
theorem levelT_of_rlp_genJ_of_fiber_WOmega {E B : SymmetricSpectrum} (q : E ⟶ B) (hq : J.rlp q)
    {T P : SymmetricSpectrum} (hT : IsTerminal T) (b : T ⟶ B) (i : P ⟶ E) (t : P ⟶ T)
    (h : IsPullback i t q b) (hw : WOmega t) : levelT q := by
  have ht : J.rlp t := J.rlp.of_isPullback h hq
  have hTf : J.rlp (terminal.from T) := by
    have : IsIso (terminal.from T) := isIso_of_isTerminal hT terminalIsTerminal _
    exact MorphismProperty.rlp_of_isIso _ _
  have hlt : levelT t := levelT_of_rlp_genJ_of_WOmega_of_rlp_terminal t ht hw hTf
  refine levelT_of_rlp_genJ_of_fiber q hq fun n => ?_
  haveI := (freeSpectrumAdj n).rightAdjoint_preservesLimits
  haveI := StableAdams.SectionedFibrationClassification.SymSp.Inj.plusAdj.rightAdjoint_preservesLimits
  have hTn : IsTerminal ((evSpectrum n).obj T).right :=
    IsTerminal.isTerminalObj (evSpectrum n ⋙ CategoryTheory.Under.forget (Δ[0] : SSet.{0})) T hT
  have hPn : IsPullback (lev n i) (lev n t) (lev n q) (lev n b) := h.map (levF n)
  let e0 : ((evSpectrum n).obj T).right ≅ (Δ[0] : SSet.{0}) :=
    hTn.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀
  have hb : e0.hom ≫ ((evSpectrum n).obj B).hom = ((evSpectrum n).map b).right := by
    have h0 : e0.hom ≫ ((evSpectrum n).obj T).hom = 𝟙 _ := hTn.hom_ext _ _
    rw [← Under.w ((evSpectrum n).map b), ← Category.assoc, h0, Category.id_comp]
  have hP' : IsPullback (lev n i) (lev n t ≫ e0.hom)
      ((evSpectrum n).map q).right ((evSpectrum n).obj B).hom := by
    refine IsPullback.of_iso hPn (Iso.refl _) (Iso.refl _) e0 (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simpa using hb.symm
  have e := hP'.flip.isoPullback
  have hwt : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (lev n t) :=
    StableAdams.GammaSpaceHomotopyTheory.KanQuillen.rlp_I_le_weakEquivalences _ (hlt n)
  have h1 : terminal.from (pullback ((evSpectrum n).obj B).hom ((evSpectrum n).map q).right) =
      e.symm.hom ≫ lev n t ≫ terminal.from _ := terminal.hom_ext _ _
  rw [h1]
  haveI : IsIso (terminal.from ((levF n).obj T)) :=
    isIso_of_isTerminal hTn terminalIsTerminal _
  exact (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso e.symm.hom).comp
    (hwt.comp (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _))

section JCof

/-- Lifting in pointed simplicial sets reduces to underlying lifting. -/
lemma under_lift {K L X Y : PointedSSet.{0}} (j : K ⟶ L) (p : X ⟶ Y) [hj : Mono j.right]
    (hp : SSet.modelCategoryQuillen.I.rlp p.right) : HasLiftingProperty j p := by
  refine ⟨fun {u v} sq => ?_⟩
  have sq' : CommSq u.right j.right p.right v.right := ⟨congrArg CommaMorphism.right sq.w⟩
  have hl : HasLiftingProperty j.right p.right :=
    StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel.lift_mono_of_rlp_I j.right p.right hp
  let l := sq'.lift
  have hpt : L.hom ≫ l = X.hom := by
    rw [← Under.w j, Category.assoc, sq'.fac_left, Under.w u]
  exact ⟨⟨{ l := Under.homMk l hpt
            fac_left := Under.UnderMorphism.ext sq'.fac_left
            fac_right := Under.UnderMorphism.ext sq'.fac_right }⟩⟩

/-- **`c_n □ j` lifts against every `J`-injective map**, for every pointed monomorphism `j`. -/
theorem lift_ppSq_c {E B : SymmetricSpectrum} (q : E ⟶ B) (hq : J.rlp q) (n : ℕ)
    {K L : PointedSSet.{0}} (j : K ⟶ L) [Mono j.right] :
    HasLiftingProperty (ppSq (c n) j).ι q := by
  rw [lift_map_iff (c n) j q (Functor.PullbackObjObj.ofHasPullback MapG (c n) q)]
  exact under_lift j _ (((rlp_genJ_iff q).1 hq).2 n)

open MonoidalCategory.Arrow in
/-- The `tensL L` corner is the monoidal pushout product with `L j` (generic). -/
noncomputable def tensLArrowIso {C D : Type*} [Category C] [Category D] [MonoidalCategory C]
    [MonoidalClosed C] [HasPushouts C] (L : D ⥤ C) {A A' : C} (i : A ⟶ A') {K K' : D} (j : K ⟶ K') :
    CategoryTheory.Arrow.mk (Functor.PushoutObjObj.ofHasPushout (ParamAdj.tensL L) i j).ι ≅
      ((pushoutProduct.obj (CategoryTheory.Arrow.mk i)).obj (CategoryTheory.Arrow.mk (L.map j))) :=
  Iso.refl _

open MonoidalCategory.Arrow in
noncomputable def ppSqArrowIso {A A' : SymmetricSpectrum} (i : A ⟶ A') {K L : PointedSSet.{0}}
    (j : K ⟶ L) :
    CategoryTheory.Arrow.mk (ppSq i j).ι ≅
      ((pushoutProduct.obj (CategoryTheory.Arrow.mk i)).obj
        (CategoryTheory.Arrow.mk ((freeSpectrum 0).map j))) :=
  tensLArrowIso (freeSpectrum 0) i j

open MonoidalCategory.Arrow in
/-- The pushout-product associator in a monoidal closed category (generic). -/
noncomputable def assocPP {C : Type*} [Category C] [MonoidalCategory C] [MonoidalClosed C]
    [HasPushouts C] (X₁ X₂ X₃ : CategoryTheory.Arrow C)
    [PreservesColimitsOfShape WalkingSpan (MonoidalCategory.tensorRight X₃.left)]
    [PreservesColimitsOfShape WalkingSpan (MonoidalCategory.tensorRight X₃.right)] :
    ((pushoutProduct.obj ((pushoutProduct.obj X₁).obj X₂)).obj X₃) ≅
      (pushoutProduct.obj X₁).obj ((pushoutProduct.obj X₂).obj X₃) := by
  haveI := (ihom.adjunction X₁.left).leftAdjoint_preservesColimits
  haveI := (ihom.adjunction X₁.right).leftAdjoint_preservesColimits
  exact PushoutProduct.associator X₁ X₂ X₃

open MonoidalCategory.Arrow in
/-- `arrJc (n, m)` as the monoidal pushout product `c_n □ F₀(∂Δ[m]₊ → Δ[m]₊)`. -/
noncomputable def arrJcIso (n m : ℕ) :
    CategoryTheory.Arrow.mk (arrJc (n, m)) ≅
      (pushoutProduct.obj (CategoryTheory.Arrow.mk (c n))).obj
        (CategoryTheory.Arrow.mk ((freeSpectrum 0).map (bdryPlus m))) :=
  let sq := Functor.PushoutObjObj.ofHasPushout spTensor (cn n) (bdryPlus m)
  let sq' := sq.ofNatIso tkIso.symm
  (CategoryTheory.Arrow.isoMk (f := CategoryTheory.Arrow.mk sq.ι)
      (g := CategoryTheory.Arrow.mk sq'.ι) (Iso.refl _) ((tkIso.symm.app _).app _)
      (Category.id_comp _) ≪≫
    Functor.PushoutObjObj.ι_iso_of_iso_left (f₁ := CategoryTheory.Arrow.mk (cn n))
      (f₁' := CategoryTheory.Arrow.mk (c n)) (f₂ := CategoryTheory.Arrow.mk (bdryPlus m)) sq'
      (ppSq (c n) (bdryPlus m)) (Iso.refl _)) ≪≫ ppSqArrowIso (c n) (bdryPlus m)

open MonoidalCategory.Arrow in
/-- **`arrJc (n, m) □ j ≅ c_n □ (bdryPlus m □ j)`.** -/
noncomputable def arrJcPPIso (n m : ℕ) {K L : PointedSSet.{0}} (j : K ⟶ L) :
    CategoryTheory.Arrow.mk (ppSq (arrJc (n, m)) j).ι ≅
      CategoryTheory.Arrow.mk (ppSq (c n) (ptPP (bdryPlus m) j)).ι :=
  ppSqArrowIso _ j ≪≫ (pushoutProduct.mapIso (arrJcIso n m)).app _ ≪≫ assocPP _ _ _ ≪≫
    (pushoutProduct.obj (CategoryTheory.Arrow.mk (c n))).mapIso
      ((ppSqArrowIso ((freeSpectrum 0).map (bdryPlus m)) j).symm ≪≫ ppFreeArrowIso 0 _ j) ≪≫
    (ppSqArrowIso (c n) (ptPP (bdryPlus m) j)).symm

/-- The `spTensor` corner with `bdryPlus m` is the `TK` corner. -/
noncomputable def spPPIso {A A' : SymmetricSpectrum} (i : A ⟶ A') (m : ℕ) :
    CategoryTheory.Arrow.mk (Functor.PushoutObjObj.ofHasPushout spTensor i (bdryPlus m)).ι ≅
      CategoryTheory.Arrow.mk (ppSq i (bdryPlus m)).ι :=
  let sq := Functor.PushoutObjObj.ofHasPushout spTensor i (bdryPlus m)
  let sq' := sq.ofNatIso tkIso.symm
  CategoryTheory.Arrow.isoMk (f := CategoryTheory.Arrow.mk sq.ι)
      (g := CategoryTheory.Arrow.mk sq'.ι) (Iso.refl _) ((tkIso.symm.app _).app _)
      (Category.id_comp _) ≪≫
    Functor.PushoutObjObj.ι_iso_of_iso_left (f₁ := CategoryTheory.Arrow.mk i)
      (f₁' := CategoryTheory.Arrow.mk i) (f₂ := CategoryTheory.Arrow.mk (bdryPlus m)) sq'
      (ppSq i (bdryPlus m)) (Iso.refl _)

/-- `arrJc (n, m) □ j` lifts against every `J`-injective map. -/
theorem lift_ppSq_arrJc (n m : ℕ) {K L : PointedSSet.{0}} (j : K ⟶ L) [hj : Mono j.right]
    {X Y : SymmetricSpectrum} (p : X ⟶ Y) (hp : J.rlp p) :
    HasLiftingProperty (ppSq (arrJc (n, m)) j).ι p := by
  haveI : Mono (ptPP (bdryPlus m) j).right :=
    (ptPP_mono_weak _ j (plus_right_mono_weak (SSet.boundary.{0} m).ι).1 hj).1
  exact (HasLiftingProperty.iff_of_arrow_iso_left (arrJcPPIso n m j) p).2
    (lift_ppSq_c p hp n _)

/-- **SM7 for `J`**: the pushout product of a `J`-cofibration with a pointed monomorphism is a
`J`-cofibration. -/
theorem ppSq_llp_rlp_genJ {A A' : SymmetricSpectrum} (i : A ⟶ A') (hi : J.rlp.llp i)
    {K L : PointedSSet.{0}} (j : K ⟶ L) [hj : Mono j.right] : J.rlp.llp (ppSq i j).ι := by
  intro X Y p hp
  let sqC := Functor.PullbackObjObj.ofHasPullback Gc j p
  rw [lift_cot_iff i j p sqC]
  refine hi _ (fun _ _ g hg => ?_)
  rw [← lift_cot_iff g j p sqC]
  rcases hg with hg | hg
  · exact pp_trivCof g (le_llp_rlp _ _ hg) j hj _
      (MorphismProperty.antitone_rlp (le_sup_left : genJ0 ≤ genJ) _ hp)
  · obtain ⟨⟨n, m⟩⟩ := hg
    exact lift_ppSq_arrJc n m j p hp

theorem rlp_I_cornerMap_of_llp_rlp_genJ {A B : SymmetricSpectrum} (f : A ⟶ B) (hf : J.rlp.llp f)
    (Z : SymmetricSpectrum) (hZ : J.rlp (terminal.from Z)) :
    SSet.modelCategoryQuillen.I.rlp (cornerMap f (terminal.from Z)) := by
  rintro _ _ _ ⟨m⟩
  haveI : Mono (bdryPlus m).right := (plus_right_mono_weak (SSet.boundary.{0} m).ι).1
  refine (lift_spTensor_pp_iff f m _).1 ?_
  exact (HasLiftingProperty.iff_of_arrow_iso_left (spPPIso f m) _).2
    (ppSq_llp_rlp_genJ f hf (bdryPlus m) _ hZ)

/-- For a mapping bifunctor with terminal values on the terminal object, a trivial corner map
gives a trivial restriction map (generic). -/
lemma rlp_I_app_of_corner {C : Type*} [Category C] [HasTerminal C]
    (G : Cᵒᵖ ⥤ C ⥤ PointedSSet.{0}) {A B : C} (f : A ⟶ B) (Z : C)
    (hT : ∀ X : C, IsTerminal ((G.obj (op X)).obj (⊤_ C)))
    (h : SSet.modelCategoryQuillen.I.rlp
      (Functor.PullbackObjObj.ofHasPullback G f (terminal.from Z)).π.right) :
    SSet.modelCategoryQuillen.I.rlp ((G.map f.op).app Z).right := by
  let sq := Functor.PullbackObjObj.ofHasPullback G f (terminal.from Z)
  haveI : IsIso ((G.map f.op).app (⊤_ C)) := isIso_of_isTerminal (hT B) (hT A) _
  haveI : IsIso sq.fst := by
    change IsIso (pullback.fst _ _)
    infer_instance
  have e : ((G.map f.op).app Z).right = sq.π.right ≫ sq.fst.right := by
    rw [← Under.comp_right, sq.π_fst]
  have : IsIso sq.fst.right := (CategoryTheory.Under.forget _).map_isIso sq.fst
  rw [e]
  exact SSet.modelCategoryQuillen.I.rlp.comp_mem _ _ h
    (MorphismProperty.rlp_of_isIso SSet.modelCategoryQuillen.I _)

noncomputable def isTerminal_mapG_terminal (X : SymmetricSpectrum) :
    IsTerminal ((MapG.obj (op X)).obj (⊤_ SymmetricSpectrum)) := by
  haveI := (mapAdj₂.adj X).rightAdjoint_preservesLimits
  exact IsTerminal.isTerminalObj _ _ terminalIsTerminal

/-- **`J`-cofibrations lie in `W_Ω`**: mapping a `J`-cofibration into a `J`-fibrant spectrum is
a trivial fibration. -/
theorem rlp_I_mapPre_of_llp_rlp_genJ {A B : SymmetricSpectrum} (f : A ⟶ B) (hf : J.rlp.llp f)
    (Z : SymmetricSpectrum) (hZ : J.rlp (terminal.from Z)) :
    SSet.modelCategoryQuillen.I.rlp (mapPre f Z).right :=
  rlp_I_app_of_corner MapG f Z isTerminal_mapG_terminal
    (rlp_I_cornerMap_of_llp_rlp_genJ f hf Z hZ)

/-- **`J`-cofibrations are `W_Ω`-equivalences** (arbitrary attaching objects). -/
theorem llp_rlp_genJ_le_WOmega : J.rlp.llp ≤ WOmega := fun _ _ f hf Z _ hZK hZΩ =>
  StableAdams.GammaSpaceHomotopyTheory.KanQuillen.rlp_I_le_weakEquivalences _
    (rlp_I_mapPre_of_llp_rlp_genJ f hf Z ((rlp_genJ_terminal_iff_omega Z).2 ⟨hZK, hZΩ⟩))

end JCof

end StableAdams.ConnectiveComplexKTheory.SymStab
