module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.KSpaceGrading
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Category
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Functoriality of the k-native May Γ-space in maps of continuous fixed-smash action data

A map `φ : FixedSmashHom P Q` of continuous fixed-smash action data acts on the action categories by the
strict functor `φ.toStrict`, hence on coherent May families and total arrows (`pushObj`, `pushArr`:
subset objects `φ(a_S)`, comparisons `φ(i_{S,T})`, components `φ(α_S)`; every label is pushed by `fM`). Here:

* `continuous_obMap`, `continuous_morMap`: `φ` is continuous on `Ob ≅ ∐ Vᵢ` and `Mor ≅ ∐ Vᵢ ×_k Mᵢ`;
* **`mayMapK φ A a₀ : KArrowFunctor (mayK P A a₀) (mayK Q A a₀)`**, with `mayMapK_reindex` (strict naturality in every
  pointed map), `mayMapK_unit`, `rank_pushObj` (grades are preserved);
* **`mayGammaMapK φ : mayGammaK P ⟶ mayGammaK Q`**, the map of Γ-categories, with `mayGammaMapK_id`,
  `mayGammaMapK_comp`;
* **`maySingGammaMapK φ : maySingGamma P ⟶ maySingGamma Q`**, its whiskering by the pointed
  singular nerve, and **`gradedMapK φ : GradedHom (mayGradedK P)
  (mayGradedK Q)`**, a map over `𝒩`; `maySingGammaMapK_id`, `maySingGammaMapK_comp`.
-/

open CategoryTheory Opposite StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.KBar StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.MayGamma

variable {P Q R : FixedSmashData.{u}} (φ : FixedSmashHom P Q)

/-! ### Continuity on the action categories -/

theorem continuous_smap : Continuous φ.smap :=
  continuous_sigma fun i => continuous_sigmaMk.comp (φ.continuous_fV i)

theorem continuous_mmap : Continuous φ.mmap := by
  refine continuous_sigma fun i => continuous_sigmaMk.comp ?_
  refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (StableAdams.SectionedFibrationClassification.KSpace (P.V i × P.M i)) (Q.V i × Q.M i) _).1 ?_
  exact ((φ.continuous_fV i).comp (continuous_fst.comp continuous_kspace_val)).prodMk
    ((φ.continuous_fM i).comp (continuous_snd.comp continuous_kspace_val))

theorem continuous_obMap : Continuous φ.obMap :=
  Q.obEquiv.symm.continuous.comp ((continuous_smap φ).comp P.obEquiv.continuous)

theorem continuous_morMap : Continuous φ.morMap :=
  Q.morEquiv.symm.continuous.comp ((continuous_mmap φ).comp P.morEquiv.continuous)

/-! ### The induced internal functor of May categories -/

variable {A : Type} [DecidableEq A] {a₀ : A}

theorem continuous_pushObj :
    Continuous fun a : KMayTop P.toKPermCat A a₀ => (show KMayTop Q.toKPermCat A a₀ from
      φ.toStrict.pushObj (show MayObj P.toPermCat A a₀ from a)) :=
  continuous_toMayTop _ (fun S => (continuous_obMap φ).comp (continuous_ob S))
    (fun S T h => (continuous_morMap φ).comp (continuous_cmpVal S T h))

theorem continuous_pushArr :
    Continuous fun f : KMayArrTop P.toKPermCat A a₀ => (show KMayArrTop Q.toKPermCat A a₀ from
      φ.toStrict.pushArr (show MayArr P.toPermCat A a₀ from f)) :=
  continuous_toMayArrTop _ ((continuous_pushObj φ).comp continuous_arrSrc) ((continuous_pushObj φ).comp continuous_arrTgt)
    (fun S => (continuous_morMap φ).comp (continuous_cv S))

theorem pushArr_ident (a : MayObj P.toPermCat A a₀) :
    φ.toStrict.pushArr (MayArr.ident a) = MayArr.ident (φ.toStrict.pushObj a) :=
  MayArr.ext_cv rfl rfl fun S => φ.toStrict.morMap_ident _

theorem pushArr_comp (f g : MayArr P.toPermCat A a₀) (h : f.tgt = g.src) :
    φ.toStrict.pushArr (MayArr.comp f g h) =
      MayArr.comp (φ.toStrict.pushArr f) (φ.toStrict.pushArr g)
        (by change φ.toStrict.pushObj f.tgt = φ.toStrict.pushObj g.src; rw [h]) :=
  MayArr.ext_cv rfl rfl fun S => (congrArg φ.toStrict.morMap (MayArr.cv_comp f g h S)).trans
    ((φ.toStrict.morMap_comp _ _ _).trans
      (MayArr.cv_comp (φ.toStrict.pushArr f) (φ.toStrict.pushArr g) _ S).symm)

variable (A a₀) in
/-- **The May internal functor `φ^𝒜 : 𝒜_P(A) → 𝒜_Q(A)` of a map of fixed-smash action data.** -/
def mayMapK : KArrowFunctor (mayK P.toKPermCat A a₀) (mayK Q.toKPermCat A a₀) where
  obMap a := φ.toStrict.pushObj a
  morMap f := φ.toStrict.pushArr f
  continuous_obMap := continuous_pushObj φ
  continuous_morMap := continuous_pushArr φ
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident a := pushArr_ident φ a
  morMap_comp f g h := pushArr_comp φ f g h

theorem pushObj_reindexObj [Fintype A] {B : Type} [DecidableEq B] (d : A → B) (b₀ : B) (a : MayObj P.toPermCat A a₀) :
    φ.toStrict.pushObj (MayObj.reindexObj d b₀ a) = MayObj.reindexObj d b₀ (φ.toStrict.pushObj a) :=
  MayObj.ext_val (fun _ => rfl) fun S T h => by
    rw [StrictPermFunctor.pushObj_cmpVal, MayObj.reindexObj_cmpVal, MayObj.reindexObj_cmpVal,
      StrictPermFunctor.pushObj_cmpVal]

/-- **Strict naturality in pointed maps**: `d^𝒜 ∘ φ^𝒜 = φ^𝒜 ∘ d^𝒜`. -/
theorem mayMapK_reindex [Fintype A] {B : Type} [DecidableEq B] (d : A → B) (b₀ : B) :
    (mayReindexK P.toKPermCat (a₀ := a₀) d b₀).comp (mayMapK φ B b₀) =
      (mayMapK φ A a₀).comp (mayReindexK Q.toKPermCat d b₀) :=
  kfunctor_ext (funext fun a => pushObj_reindexObj φ d b₀ a)
    (funext fun f => MayArr.ext_cv (pushObj_reindexObj φ d b₀ _) (pushObj_reindexObj φ d b₀ _)
      fun S => rfl)

theorem mayMapK_unit : (mayMapK φ A a₀).obMap (MayObj.unitObj P.toPermCat A a₀) = MayObj.unitObj Q.toPermCat A a₀ :=
  MayObj.ext_val (fun _ => φ.toStrict.obMap_unit) fun S T h => by
    change φ.toStrict.morMap (P.ident P.unit) = Q.ident Q.unit
    rw [φ.toStrict.morMap_ident, φ.toStrict.obMap_unit]

theorem mayMapK_id : mayMapK (FixedSmashHom.id P) A a₀ = KArrowFunctor.id _ := by
  have hob : ∀ x : P.Ob, (FixedSmashHom.id P).obMap x = x := fun x => P.obEquiv.injective
    ((FixedSmashHom.id P).obEquiv_obMap x)
  have hmor : ∀ m : P.Mor, (FixedSmashHom.id P).morMap m = m := fun m => P.morEquiv.injective
    ((FixedSmashHom.id P).morEquiv_morMap m)
  have hpo : ∀ a : MayObj P.toPermCat A a₀, (FixedSmashHom.id P).toStrict.pushObj a = a := fun a =>
    MayObj.ext_val (fun S => hob _) fun S T h => hmor _
  exact kfunctor_ext (funext hpo) (funext fun f => MayArr.ext_cv (hpo _) (hpo _) fun S => hmor _)

theorem mayMapK_comp (ψ : FixedSmashHom Q R) :
    mayMapK (φ.comp ψ) A a₀ = (mayMapK φ A a₀).comp (mayMapK ψ A a₀) := by
  have hob : ∀ x : P.Ob, (φ.comp ψ).obMap x = ψ.obMap (φ.obMap x) := fun x => R.obEquiv.injective
    (((φ.comp ψ).obEquiv_obMap x).trans (by rw [ψ.obEquiv_obMap, φ.obEquiv_obMap]; rfl))
  have hmor : ∀ m : P.Mor, (φ.comp ψ).morMap m = ψ.morMap (φ.morMap m) := fun m => R.morEquiv.injective
    (((φ.comp ψ).morEquiv_morMap m).trans (by rw [ψ.morEquiv_morMap, φ.morEquiv_morMap]; rfl))
  have hpo : ∀ a : MayObj P.toPermCat A a₀,
      (φ.comp ψ).toStrict.pushObj a = ψ.toStrict.pushObj (φ.toStrict.pushObj a) := fun a =>
    MayObj.ext_val (fun S => hob _) fun S T h => hmor _
  exact kfunctor_ext (funext hpo) (funext fun f => MayArr.ext_cv (hpo _) (hpo _) fun S => hmor _)

/-! ### The induced map of Γ-spaces over `𝒩` -/

/-- **May functoriality of the Γ-category**: the May internal functors `φ^𝒜` at every `𝐧`,
natural in `𝐧`. -/
def mayGammaMapK : mayGammaK P.toKPermCat ⟶ mayGammaK Q.toKPermCat where
  app n := ⟨mayMapK φ (Fin (n.n + 1)) 0, mayMapK_unit φ⟩
  naturality _ _ f := PtKArrowCat.Hom.ext (mayMapK_reindex φ f.toFun 0)

@[simp] theorem mayGammaMapK_app_functor (n : StableAdams.GammaSpaceHomotopyTheory.FinPt) :
    ((mayGammaMapK φ).app n).functor = mayMapK φ (Fin (n.n + 1)) 0 := rfl

theorem mayGammaMapK_id : mayGammaMapK (FixedSmashHom.id P) = 𝟙 (mayGammaK P.toKPermCat) :=
  NatTrans.ext (funext fun n => PtKArrowCat.Hom.ext (mayMapK_id (A := Fin (n.n + 1)) (a₀ := 0)))

theorem mayGammaMapK_comp (ψ : FixedSmashHom Q R) :
    mayGammaMapK (φ.comp ψ) = mayGammaMapK φ ≫ mayGammaMapK ψ :=
  NatTrans.ext (funext fun n =>
    PtKArrowCat.Hom.ext (mayMapK_comp φ ψ (A := Fin (n.n + 1)) (a₀ := 0)))

/-- **May functoriality**: `B_sing 𝒜_P(𝐧) → B_sing 𝒜_Q(𝐧)`, natural in `𝐧`; the Γ-category map
`mayGammaMapK φ`
whiskered by the pointed singular nerve. -/
def maySingGammaMapK : maySingGamma P.toKPermCat ⟶ maySingGamma Q.toKPermCat where
  hom := Functor.whiskerRight (mayGammaMapK φ) ptSingFunctor

theorem maySingGammaMapK_hom :
    (maySingGammaMapK φ).hom = Functor.whiskerRight (mayGammaMapK φ) ptSingFunctor := rfl

theorem maySingGammaMapK_app (n : StableAdams.GammaSpaceHomotopyTheory.FinPt) (K : SimplexCategoryᵒᵖ) (σ : (mayAt P.toKPermCat n).singNerve.obj K) :
    (((maySingGammaMapK φ).hom.app n).app K).toFun σ = (mayMapK φ (Fin (n.n + 1)) 0).singNerveMap.app K σ := rfl

theorem maySingGammaMapK_id : maySingGammaMapK (FixedSmashHom.id P) = 𝟙 (maySingGamma P.toKPermCat) := by
  apply ObjectProperty.hom_ext
  rw [maySingGammaMapK_hom, mayGammaMapK_id, Functor.whiskerRight_id']
  rfl

theorem maySingGammaMapK_comp (ψ : FixedSmashHom Q R) :
    maySingGammaMapK (φ.comp ψ) = maySingGammaMapK φ ≫ maySingGammaMapK ψ := by
  apply ObjectProperty.hom_ext
  rw [maySingGammaMapK_hom, mayGammaMapK_comp, Functor.whiskerRight_comp]
  rfl

theorem rank_pushObj {n : ℕ} (a : KMayTop P.toKPermCat (Fin (n + 1)) 0) :
    rank Q n ((mayMapK φ (Fin (n + 1)) 0).obMap a) = rank P n a :=
  funext fun t => φ.grade_obMap _

/-- **The map over `𝒩`.** -/
def gradedMapK : GradedHom (mayGradedK P) (mayGradedK Q) where
  f := maySingGammaMapK φ
  grade_f n K σ := congrArg objGrade (gRank_singNerveMap (C := mayCatAt P n) (D := mayCatAt Q n)
    (continuous_rank (P := P) (n := n)) (rank_arr P n) (mayMapK φ (Fin (n + 1)) 0) (rank Q n) id
    (fun a => rank_pushObj φ a) σ)

end StableAdams.ConnectiveComplexKTheory.MayGamma
