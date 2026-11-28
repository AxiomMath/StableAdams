module

public import StableAdams.AlgebraicTopology.GammaSpace.May.KSpaceSingularNerve
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The inverse-pair May internal category on all grades and its singular Γ-space

For a permutative category `𝒜` internal to k-spaces (no separation axiom), the inverse-pair topology on May objects is
the k-ification of the topology induced by all subset objects `a_S`, all forward comparisons `i_{S,T}` **and** their
inverse comparisons `i_{S,T}⁻¹` (`enrCoords`). Total arrows keep both endpoint families (now in the inverse-pair
topology) and all components. Then:

* **`mayEnrK P A a₀ : KArrowCat`**, the inverse-pair May internal category `𝒜^±(A)` (same records as `mayK`);
* `WMay : 𝒜^±(A) → 𝒜(A)`, the identity on records, a continuous internal functor (the forward topology is coarser);
* `mayReindexEK d b₀`: reindexing is continuous for the inverse-pair topology (`invCmpVal_reindexObj`: the inverse of a
  reindexed comparison is the reindexed inverse), strictly functorial and natural for `WMay`;
* `maySingGammaE P : GammaSpace`: `𝐧 ↦ B_sing 𝒜^±(𝐧)` pointed at the unit object, and `singW P : maySingGammaE P ⟶
  maySingGamma P`, the forgetful map of Γ-spaces.
-/

open CategoryTheory MonoidalCategory TopologicalSpace Opposite StableAdams.GammaSpaceHomotopyTheory

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.MayGamma

universe u

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar RigidSubset Shuffle PermCat

variable {P : KPermCat.{u}} {A : Type} [DecidableEq A] {a₀ : A}

/-- The value of the inverse comparison `i_{S,T}⁻¹`. -/
def invCmpVal (a : MayObj P.toPermCat A a₀) (S T : RigidSubset A a₀) (h : Disj S T) : P.Mor :=
  haveI := a.isIso_cmp S T h
  ((inv (a.cmp S T h) : _ ⟶ _) : ArrowCat.Hom _ _ _).val

variable (P A a₀) in
/-- May objects with the inverse-pair topology. -/
def KMayEnrTop : Type u := MayObj P.toPermCat A a₀

open Classical in
/-- Object, comparison and inverse-comparison coordinates. -/
def enrCoords (a : KMayEnrTop P A a₀) :
    ((RigidSubset A a₀ → P.Ob) × (RigidSubset A a₀ → RigidSubset A a₀ → P.Mor)) ×
      (RigidSubset A a₀ → RigidSubset A a₀ → P.Mor) :=
  (mayCoords (show KMayTop P A a₀ from a), fun S T =>
    if h : Disj S T then invCmpVal (show MayObj P.toPermCat A a₀ from a) S T h else P.ident P.unit)

instance : TopologicalSpace (KMayEnrTop P A a₀) :=
  @compactlyGenerated.{u} (KMayEnrTop P A a₀) (induced enrCoords inferInstance)

instance : UCompactlyGeneratedSpace.{u} (KMayEnrTop P A a₀) :=
  @StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_generated (KMayEnrTop P A a₀) (induced enrCoords inferInstance)

lemma continuous_enrCoords : Continuous (enrCoords (P := P) (A := A) (a₀ := a₀)) :=
  @Continuous.comp (KMayEnrTop P A a₀) (KMayEnrTop P A a₀) _ _ (induced enrCoords inferInstance) _ _ _
    continuous_induced_dom
    (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_counit (KMayEnrTop P A a₀) (induced enrCoords inferInstance))

lemma continuous_enr_ob (S : RigidSubset A a₀) :
    Continuous fun a : KMayEnrTop P A a₀ => (show MayObj P.toPermCat A a₀ from a).ob S :=
  (continuous_apply S).comp (continuous_fst.comp (continuous_fst.comp continuous_enrCoords))

lemma continuous_enr_cmpVal (S T : RigidSubset A a₀) (h : Disj S T) :
    Continuous fun a : KMayEnrTop P A a₀ => (show MayObj P.toPermCat A a₀ from a).cmpVal S T h := by
  have := (continuous_apply T).comp ((continuous_apply S).comp (continuous_snd.comp (continuous_fst.comp
    (continuous_enrCoords (P := P) (A := A) (a₀ := a₀)))))
  convert this using 1
  funext a
  simp [enrCoords, mayCoords, h]

lemma continuous_invCmpVal (S T : RigidSubset A a₀) (h : Disj S T) :
    Continuous fun a : KMayEnrTop P A a₀ => invCmpVal (show MayObj P.toPermCat A a₀ from a) S T h := by
  have := (continuous_apply T).comp ((continuous_apply S).comp (continuous_snd.comp
    (continuous_enrCoords (P := P) (A := A) (a₀ := a₀))))
  convert this using 1
  funext a
  simp [enrCoords, h]

/-- Maps into the inverse-pair object space are tested on objects, comparisons and inverse comparisons. -/
lemma continuous_toMayEnrTop {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    (g : T → KMayEnrTop P A a₀)
    (hob : ∀ S, Continuous fun t => (show MayObj P.toPermCat A a₀ from g t).ob S)
    (hcmp : ∀ S T' h, Continuous fun t => (show MayObj P.toPermCat A a₀ from g t).cmpVal S T' h)
    (hinv : ∀ S T' h, Continuous fun t => invCmpVal (show MayObj P.toPermCat A a₀ from g t) S T' h) :
    Continuous g := by
  refine (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T (KMayEnrTop P A a₀) _
    (induced enrCoords inferInstance) _ g).1 (continuous_induced_rng.2 ?_)
  refine Continuous.prodMk ((continuous_pi hob).prodMk (continuous_pi fun S => continuous_pi fun T' => ?_))
    (continuous_pi fun S => continuous_pi fun T' => ?_)
  · by_cases h : Disj S T'
    · convert hcmp S T' h using 1
      funext t
      simp [mayCoords, h]
    · convert (continuous_const : Continuous fun _ : T => P.ident P.unit) using 1
      funext t
      simp [mayCoords, h]
  · by_cases h : Disj S T'
    · convert hinv S T' h using 1
      funext t
      simp [h]
    · convert (continuous_const : Continuous fun _ : T => P.ident P.unit) using 1
      funext t
      simp [h]

/-- The forward topology is coarser. -/
theorem continuous_enrToFwd :
    Continuous fun a : KMayEnrTop P A a₀ => (show KMayTop P A a₀ from a) :=
  continuous_toMayTop _ (fun S => continuous_enr_ob S) (fun S T h => continuous_enr_cmpVal S T h)

omit [DecidableEq A] in
lemma inv_eqToHom_comp_val {X X' Y : P.Obj} (e : X = X') (f : X' ⟶ Y) (hf : IsIso f)
    (hc : IsIso (eqToHom e ≫ f)) :
    ((@inv _ _ _ _ (eqToHom e ≫ f) hc : _ ⟶ _) : ArrowCat.Hom _ _ _).val =
      ((@inv _ _ _ _ f hf : _ ⟶ _) : ArrowCat.Hom _ _ _).val := by
  subst e
  congr 1
  simp

/-- **The inverse of a reindexed comparison is the reindexed inverse comparison.** -/
theorem invCmpVal_reindexObj [Fintype A] {B : Type} [DecidableEq B] (d : A → B) (b₀ : B)
    (a : MayObj P.toPermCat A a₀) (S T : RigidSubset B b₀) (h : Disj S T) :
    invCmpVal (MayObj.reindexObj d b₀ a) S T h = invCmpVal a _ _ (pullback_disj (a₀ := a₀) (d := d) h) := by
  unfold invCmpVal
  exact inv_eqToHom_comp_val (congrArg a.ob (pullback_sup S T)) (a.cmp _ _ (pullback_disj h))
    (a.isIso_cmp _ _ _) ((MayObj.reindexObj d b₀ a).isIso_cmp S T h)

theorem continuous_reindexObjE [Fintype A] {B : Type} [DecidableEq B] (d : A → B) (b₀ : B) :
    Continuous fun a : KMayEnrTop P A a₀ => (show KMayEnrTop P B b₀ from
      MayObj.reindexObj d b₀ (show MayObj P.toPermCat A a₀ from a)) := by
  refine continuous_toMayEnrTop _ (fun S => continuous_enr_ob _) (fun S T h => ?_) (fun S T h => ?_)
  · have : (fun a : KMayEnrTop P A a₀ => (MayObj.reindexObj d b₀ (show MayObj P.toPermCat A a₀ from a)).cmpVal S T h) =
        fun a => (show MayObj P.toPermCat A a₀ from a).cmpVal _ _ (pullback_disj (a₀ := a₀) (d := d) h) :=
      funext fun a => MayObj.reindexObj_cmpVal d b₀ _ S T h
    rw [this]
    exact continuous_enr_cmpVal _ _ _
  · have : (fun a : KMayEnrTop P A a₀ => invCmpVal (MayObj.reindexObj d b₀ (show MayObj P.toPermCat A a₀ from a)) S T h) =
        fun a => invCmpVal (show MayObj P.toPermCat A a₀ from a) _ _ (pullback_disj (a₀ := a₀) (d := d) h) :=
      funext fun a => invCmpVal_reindexObj d b₀ _ S T h
    rw [this]
    exact continuous_invCmpVal _ _ _

/-! ### Total arrows in the inverse-pair topology -/

variable (P A a₀) in
/-- Total arrows with both endpoint families in the inverse-pair topology. -/
def KMayEnrArrTop : Type u := MayArr P.toPermCat A a₀

/-- Source, target and component coordinates. -/
def enrArrCoords (f : KMayEnrArrTop P A a₀) :
    KMayEnrTop P A a₀ × KMayEnrTop P A a₀ × (RigidSubset A a₀ → P.Mor) :=
  ((show MayArr P.toPermCat A a₀ from f).src, (show MayArr P.toPermCat A a₀ from f).tgt,
    fun S => (show MayArr P.toPermCat A a₀ from f).cv S)

instance : TopologicalSpace (KMayEnrArrTop P A a₀) :=
  @compactlyGenerated.{u} (KMayEnrArrTop P A a₀) (induced enrArrCoords inferInstance)

instance : UCompactlyGeneratedSpace.{u} (KMayEnrArrTop P A a₀) :=
  @StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_generated (KMayEnrArrTop P A a₀) (induced enrArrCoords inferInstance)

lemma continuous_enrArrCoords : Continuous (enrArrCoords (P := P) (A := A) (a₀ := a₀)) :=
  @Continuous.comp (KMayEnrArrTop P A a₀) (KMayEnrArrTop P A a₀) _ _ (induced enrArrCoords inferInstance) _ _ _
    continuous_induced_dom
    (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_counit (KMayEnrArrTop P A a₀) (induced enrArrCoords inferInstance))

lemma continuous_enrArrSrc : Continuous fun f : KMayEnrArrTop P A a₀ =>
    (show KMayEnrTop P A a₀ from (show MayArr P.toPermCat A a₀ from f).src) :=
  continuous_fst.comp continuous_enrArrCoords

lemma continuous_enrArrTgt : Continuous fun f : KMayEnrArrTop P A a₀ =>
    (show KMayEnrTop P A a₀ from (show MayArr P.toPermCat A a₀ from f).tgt) :=
  continuous_fst.comp (continuous_snd.comp continuous_enrArrCoords)

lemma continuous_enrCv (S : RigidSubset A a₀) :
    Continuous fun f : KMayEnrArrTop P A a₀ => (show MayArr P.toPermCat A a₀ from f).cv S :=
  (continuous_apply S).comp (continuous_snd.comp (continuous_snd.comp continuous_enrArrCoords))

lemma continuous_toMayEnrArrTop {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    (g : T → KMayEnrArrTop P A a₀)
    (hs : Continuous fun t => (show KMayEnrTop P A a₀ from (show MayArr P.toPermCat A a₀ from g t).src))
    (ht : Continuous fun t => (show KMayEnrTop P A a₀ from (show MayArr P.toPermCat A a₀ from g t).tgt))
    (hc : ∀ S, Continuous fun t => (show MayArr P.toPermCat A a₀ from g t).cv S) :
    Continuous g :=
  (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T (KMayEnrArrTop P A a₀) _
    (induced enrArrCoords inferInstance) _ g).1
    (continuous_induced_rng.2 (hs.prodMk (ht.prodMk (continuous_pi hc))))

theorem continuous_mayIdentE :
    Continuous fun a : KMayEnrTop P A a₀ =>
      (show KMayEnrArrTop P A a₀ from MayArr.ident (show MayObj P.toPermCat A a₀ from a)) :=
  continuous_toMayEnrArrTop _ continuous_id continuous_id fun S => KPC.continuous_ident_fam (continuous_enr_ob S)

theorem continuous_mayCompE :
    Continuous fun p : StableAdams.SectionedFibrationClassification.KSpace {p : KMayEnrArrTop P A a₀ × KMayEnrArrTop P A a₀ //
        (show MayArr P.toPermCat A a₀ from p.1).tgt = (show MayArr P.toPermCat A a₀ from p.2).src} =>
      (show KMayEnrArrTop P A a₀ from MayArr.comp (show MayArr P.toPermCat A a₀ from p.1.1)
        (show MayArr P.toPermCat A a₀ from p.1.2) p.2) := by
  have h₁ := continuous_fst.comp (continuous_subtype_val.comp (continuous_kspace_val (Y :=
    {p : KMayEnrArrTop P A a₀ × KMayEnrArrTop P A a₀ //
      (show MayArr P.toPermCat A a₀ from p.1).tgt = (show MayArr P.toPermCat A a₀ from p.2).src})))
  have h₂ := continuous_snd.comp (continuous_subtype_val.comp (continuous_kspace_val (Y :=
    {p : KMayEnrArrTop P A a₀ × KMayEnrArrTop P A a₀ //
      (show MayArr P.toPermCat A a₀ from p.1).tgt = (show MayArr P.toPermCat A a₀ from p.2).src})))
  refine continuous_toMayEnrArrTop _ ?_ ?_ fun S => ?_
  · exact (continuous_enrArrSrc.comp h₁).congr fun _ => rfl
  · exact (continuous_enrArrTgt.comp h₂).congr fun _ => rfl
  · refine (continuous_congr fun p => (MayArr.cv_comp _ _ _ S).symm).mp ?_
    exact KPC.continuous_comp_fam ((continuous_enrCv S).comp h₁) ((continuous_enrCv S).comp h₂) _

variable (P A a₀) in
/-- **The inverse-pair May internal category `𝒜^±(A)`** on all grades. -/
def mayEnrK : KArrowCat.{u} where
  toArrowCat := (mayPermCat P.toPermCat A a₀).toArrowCat
  topOb := (inferInstance : TopologicalSpace (KMayEnrTop P A a₀))
  topMor := (inferInstance : TopologicalSpace (KMayEnrArrTop P A a₀))
  cgOb := (inferInstance : UCompactlyGeneratedSpace.{u} (KMayEnrTop P A a₀))
  cgMor := (inferInstance : UCompactlyGeneratedSpace.{u} (KMayEnrArrTop P A a₀))
  continuous_src := continuous_enrArrSrc
  continuous_tgt := continuous_enrArrTgt
  continuous_ident := continuous_mayIdentE
  continuous_comp := continuous_mayCompE

theorem continuous_enrArrToFwd :
    Continuous fun f : KMayEnrArrTop P A a₀ => (show KMayArrTop P A a₀ from f) :=
  continuous_toMayArrTop _ (continuous_enrToFwd.comp continuous_enrArrSrc)
    (continuous_enrToFwd.comp continuous_enrArrTgt) fun S => continuous_enrCv S

variable (P A a₀) in
/-- **The forgetful functor `W : 𝒜^±(A) → 𝒜(A)`**, the identity on records. -/
def WMay : KArrowFunctor (mayEnrK P A a₀) (mayK P A a₀) where
  obMap a := a
  morMap f := f
  continuous_obMap := continuous_enrToFwd
  continuous_morMap := continuous_enrArrToFwd
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

/-! ### Reindexing -/

variable {B : Type} [DecidableEq B] [Fintype A]

theorem continuous_reindexArrE (d : A → B) (b₀ : B) :
    Continuous fun f : KMayEnrArrTop P A a₀ => (show KMayEnrArrTop P B b₀ from
      MayArr.reindex d b₀ (show MayArr P.toPermCat A a₀ from f)) := by
  refine continuous_toMayEnrArrTop _ ?_ ?_ fun S => ?_
  · exact ((continuous_reindexObjE d b₀).comp continuous_enrArrSrc).congr fun _ => rfl
  · exact ((continuous_reindexObjE d b₀).comp continuous_enrArrTgt).congr fun _ => rfl
  · exact (continuous_enrCv (pullback d b₀ S)).congr fun _ => rfl

variable (P) in
/-- **Reindexing `d^𝒜 : 𝒜^±(A) → 𝒜^±(B)`.** -/
def mayReindexEK (d : A → B) (b₀ : B) : KArrowFunctor (mayEnrK P A a₀) (mayEnrK P B b₀) where
  obMap := MayObj.reindexObj d b₀
  morMap := MayArr.reindex d b₀
  continuous_obMap := continuous_reindexObjE d b₀
  continuous_morMap := continuous_reindexArrE d b₀
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp := (mayReindexK P (a₀ := a₀) d b₀).morMap_comp

theorem mayReindexEK_W (d : A → B) (b₀ : B) :
    (mayReindexEK P (a₀ := a₀) d b₀).comp (WMay P B b₀) = (WMay P A a₀).comp (mayReindexK P d b₀) := rfl

theorem mayReindexEK_id : mayReindexEK P (a₀ := a₀) id a₀ = KArrowFunctor.id (mayEnrK P A a₀) := by
  have h := congrArg (fun F : KArrowFunctor (mayK P A a₀) (mayK P A a₀) => (F.obMap, F.morMap))
    (mayReindexK_id (P := P) (a₀ := a₀))
  exact kfunctor_ext (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem mayReindexEK_comp {C : Type} [DecidableEq C] [Fintype B] (d : A → B) (b₀ : B) (c : B → C)
    (c₀ : C) (hc : c b₀ = c₀) :
    mayReindexEK P (a₀ := a₀) (c ∘ d) c₀ = (mayReindexEK P d b₀).comp (mayReindexEK P c c₀) := by
  have h := congrArg (fun F : KArrowFunctor (mayK P A a₀) (mayK P C c₀) => (F.obMap, F.morMap))
    (mayReindexK_comp (P := P) (a₀ := a₀) d b₀ c c₀ hc)
  exact kfunctor_ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-! ### The inverse-pair singular Γ-space -/

variable (P)

/-- `𝒜^±(𝐧)` on the skeleton `FinPt`. -/
abbrev mayEAt (n : StableAdams.GammaSpaceHomotopyTheory.FinPt) : KArrowCat.{u} := mayEnrK P (Fin (n.n + 1)) 0

/-- `d^𝒜` on `𝒜^±`. -/
abbrev mayEMapAt {m n : StableAdams.GammaSpaceHomotopyTheory.FinPt} (f : m ⟶ n) : KArrowFunctor (mayEAt P m) (mayEAt P n) :=
  mayReindexEK P f.toFun 0

theorem mayEMapAt_id (n : StableAdams.GammaSpaceHomotopyTheory.FinPt) : mayEMapAt P (𝟙 n) = KArrowFunctor.id _ := mayReindexEK_id

theorem mayEMapAt_comp {m n k : StableAdams.GammaSpaceHomotopyTheory.FinPt} (f : m ⟶ n) (g : n ⟶ k) :
    mayEMapAt P (f ≫ g) = (mayEMapAt P f).comp (mayEMapAt P g) :=
  mayReindexEK_comp f.toFun 0 g.toFun 0 g.map_zero

/-- **The singular-nerve Γ-object** `𝐧 ↦ B_sing 𝒜^±(𝐧)`, pointed at the unit object. -/
def maySingFunctorE : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ PtSSet.{u} where
  obj n := ptSing (mayEAt P n) (unitAt P n)
  map f := ptSingMap (mayEMapAt P f) (reindex_unit P f)
  map_id n := (ptSingMap_congr (mayEMapAt_id P n) _ rfl).trans ptSingMap_id
  map_comp f g := (ptSingMap_congr (mayEMapAt_comp P f g) _
    (by rw [← mayEMapAt_comp P f g]; exact reindex_unit P (f ≫ g))).trans
    (ptSingMap_comp (mayEMapAt P f) (mayEMapAt P g) (reindex_unit P f) (reindex_unit P g))

theorem maySingGammaE_reduced : IsReduced (maySingFunctorE P) := fun K => by
  have h := mayK_zero_subsingleton (P := P)
  have : Subsingleton (mayEAt P (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0)).Ob := h.1
  have : Subsingleton (mayEAt P (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0)).Mor := h.2
  exact subsingleton_singNerve _ K

/-- **The singular-nerve Γ-space of the inverse-pair May construction.** -/
def maySingGammaE : GammaSpace.{u} := ⟨maySingFunctorE P, maySingGammaE_reduced P⟩

/-- **The forgetful map of Γ-spaces** `B_sing 𝒜^± → B_sing 𝒜`. -/
def singW : maySingGammaE P ⟶ maySingGamma P where
  hom :=
    { app n := ptSingMap (WMay P (Fin (n.n + 1)) 0) rfl
      naturality m n f := NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun σ => by
        change (WMay P (Fin (n.n + 1)) 0).singNerveMap.app K ((mayEMapAt P f).singNerveMap.app K σ) =
          (mayMapAt P f).singNerveMap.app K ((WMay P (Fin (m.n + 1)) 0).singNerveMap.app K σ)
        exact (singNerveMap_comp_apply _ _ K σ).symm.trans
          ((congrArg (fun Φ => (KArrowFunctor.singNerveMap Φ).app K σ) (mayReindexEK_W f.toFun 0)).trans
            (singNerveMap_comp_apply _ _ K σ)))) }

theorem singW_app (n : StableAdams.GammaSpaceHomotopyTheory.FinPt) (K : SimplexCategoryᵒᵖ) (σ : (mayEAt P n).singNerve.obj K) :
    (((singW P).hom.app n).app K).toFun σ = (WMay P (Fin (n.n + 1)) 0).singNerveMap.app K σ := rfl

end StableAdams.ConnectiveComplexKTheory.MayGamma
