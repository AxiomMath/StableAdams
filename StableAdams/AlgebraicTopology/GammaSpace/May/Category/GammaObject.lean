module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.ContinuousPermutative
public import StableAdams.CategoryTheory.Monoidal.Permutative.Topological
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# May's construction as a Γ-object of continuous internal permutative categories

For a pointed map `d : A → B` the reindexing `d^𝒜` (objects, comparisons and arrow components
pulled back along `d^* S = {a₀} ∪ d⁻¹(S \ {b₀})`) is a strict continuous permutative functor
`𝒜(A) → 𝒜(B)`. Reindexing is strictly functorial, and `𝒜(𝟎)` is trivial. Hence
`𝐧 ↦ 𝒜(𝐧)` is a Γ-object of continuous internal permutative categories.
-/

open CategoryTheory MonoidalCategory TopologicalSpace

namespace StableAdams.SectionedFibrationClassification

universe u

open RigidSubset

namespace MayObj

variable {P : PermCat.{u}} {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype A] {a₀ : A}

lemma reindexObj_cmpVal (d : A → B) (b₀ : B) (a : MayObj P A a₀) (S T : RigidSubset B b₀)
    (h : Disj S T) :
    (reindexObj d b₀ a).cmpVal S T h = a.cmpVal _ _ (pullback_disj (a₀ := a₀) (d := d) h) :=
  (ArrowCat.comp_congr P.toArrowCat (ArrowCat.eqToHom_val _) rfl _).trans
    (ArrowCat.ident_comp' P.toArrowCat _ _ _)

/-- Reindexing preserves the unit object. -/
theorem reindexObj_unit (d : A → B) (b₀ : B) :
    reindexObj d b₀ (unitObj P A a₀) = unitObj P B b₀ :=
  ext_val (fun _ => rfl) fun S T h => (reindexObj_cmpVal d b₀ _ S T h).trans rfl

/-- Reindexing strictly preserves the tensor of May objects. -/
theorem reindexObj_tensor (d : A → B) (b₀ : B) (a b : MayObj P A a₀) :
    reindexObj d b₀ (tensor a b) = tensor (reindexObj d b₀ a) (reindexObj d b₀ b) :=
  ext_val (fun _ => rfl) fun S T h => by
    rw [reindexObj_cmpVal, tensor_cmpVal, tensor_cmpVal]
    exact ArrowCat.comp_congr P.toArrowCat
      (congrArg₂ P.tensorMor (reindexObj_cmpVal d b₀ a S T h).symm
        (reindexObj_cmpVal d b₀ b S T h).symm) rfl _

end MayObj

namespace MayArr

variable {P : PermCat.{u}} {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype A] {a₀ : A}

/-- Reindexing of a total arrow. -/
def reindex (d : A → B) (b₀ : B) (f : MayArr P A a₀) : MayArr P B b₀ :=
  ⟨MayObj.reindexObj d b₀ f.src, MayObj.reindexObj d b₀ f.tgt, MayObj.reindexHom d b₀ f.hom⟩

lemma cv_reindex (d : A → B) (b₀ : B) (f : MayArr P A a₀) (S : RigidSubset B b₀) :
    (reindex d b₀ f).cv S = f.cv (pullback d b₀ S) := rfl

end MayArr

variable {P : ContPermCat.{u}} {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype A]
  [Fintype B] {a₀ : A}

omit [Fintype B] in
theorem continuous_reindexArr (d : A → B) (b₀ : B) :
    Continuous fun f : MayArrTop P A a₀ => (show MayArrTop P B b₀ from
      MayArr.reindex d b₀ (show MayArr P.toPermCat A a₀ from f)) := by
  refine continuous_toMayArrTop _ ?_ ?_ fun S => ?_
  · exact ((continuous_reindexObj d b₀).comp continuous_arrSrc).congr fun _ => rfl
  · exact ((continuous_reindexObj d b₀).comp continuous_arrTgt).congr fun _ => rfl
  · exact (continuous_cv (pullback d b₀ S)).congr fun _ => rfl

variable (P) in
/-- **Reindexing `d^𝒜 : 𝒜(A) → 𝒜(B)` is a strict continuous permutative functor.** -/
noncomputable def mayReindex (d : A → B) (b₀ : B) :
    ContPermFunctor (mayContPermCat P A a₀) (mayContPermCat P B b₀) where
  obMap := MayObj.reindexObj d b₀
  morMap := MayArr.reindex d b₀
  continuous_obMap := continuous_reindexObj d b₀
  continuous_morMap := continuous_reindexArr d b₀
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp f g h := MayArr.ext_cv rfl rfl fun S =>
    (MayArr.cv_comp f g h _).trans
      (MayArr.cv_comp (MayArr.reindex d b₀ f) (MayArr.reindex d b₀ g) (congrArg (MayObj.reindexObj d b₀) h) S).symm
  obMap_unit := MayObj.reindexObj_unit d b₀
  obMap_tensor := MayObj.reindexObj_tensor d b₀
  morMap_tensor _ _ := MayArr.ext_cv (MayObj.reindexObj_tensor d b₀ _ _)
    (MayObj.reindexObj_tensor d b₀ _ _) fun _ => rfl
  morMap_sym _ _ := MayArr.ext_cv (MayObj.reindexObj_tensor d b₀ _ _)
    (MayObj.reindexObj_tensor d b₀ _ _) fun _ => rfl

lemma mayReindex_obMap (d : A → B) (b₀ : B) :
    (mayReindex P (a₀ := a₀) d b₀).obMap = MayObj.reindexObj d b₀ := rfl

theorem mayReindex_id :
    mayReindex P (a₀ := a₀) id a₀ = ContPermFunctor.id (mayContPermCat P A a₀) := by
  have hob : MayObj.reindexObj (P := P.toPermCat) (a₀ := a₀) id a₀ = fun a => a :=
    funext fun a => congrArg (fun F : MayObj P.toPermCat A a₀ ⥤ MayObj P.toPermCat A a₀ => F.obj a)
      (MayObj.reindex_id (P := P.toPermCat) (a₀ := a₀))
  refine ContPermFunctor.ext hob (funext fun f => MayArr.ext_cv (congrFun hob _) (congrFun hob _)
    fun S => ?_)
  change f.cv (pullback id a₀ S) = f.cv S
  rw [pullback_id]

theorem mayReindex_comp {C : Type} [DecidableEq C] [Fintype C] (d : A → B) (b₀ : B) (c : B → C)
    (c₀ : C) (hc : c b₀ = c₀) :
    mayReindex P (a₀ := a₀) (c ∘ d) c₀ =
      ContPermFunctor.comp (mayReindex P d b₀) (mayReindex P c c₀) := by
  have hob : MayObj.reindexObj (P := P.toPermCat) (a₀ := a₀) (c ∘ d) c₀ =
      MayObj.reindexObj c c₀ ∘ MayObj.reindexObj d b₀ :=
    funext fun a => congrArg (fun F : MayObj P.toPermCat A a₀ ⥤ MayObj P.toPermCat C c₀ => F.obj a)
      (MayObj.reindex_comp (P := P.toPermCat) (a₀ := a₀) d b₀ c c₀ hc)
  refine ContPermFunctor.ext hob (funext fun f => MayArr.ext_cv (congrFun hob _) (congrFun hob _)
    fun S => ?_)
  change f.cv (pullback (c ∘ d) c₀ S) = f.cv (pullback d b₀ (pullback c c₀ S))
  rw [pullback_comp c hc]

/-! ### The Γ-object -/

lemma rigidSubset_fin_one_eq_bot (S : RigidSubset (Fin 1) 0) : S = ⊥ := by
  refine RigidSubset.ext ?_
  ext x
  simp only [Fin.fin_one_eq_zero x]
  exact ⟨fun _ => Finset.mem_singleton_self _, fun _ => S.base_mem⟩

/-- `𝒜(𝟎)` is the trivial category. -/
theorem mayContPermCat_zero_trivial : (mayContPermCat P (Fin 1) 0).IsTrivial := by
  have hob : ∀ a b : MayObj P.toPermCat (Fin 1) 0, a = b := fun a b =>
    MayObj.ext_val (fun S => by rw [rigidSubset_fin_one_eq_bot S, a.ob_bot, b.ob_bot])
      fun S T h => by
        obtain rfl := rigidSubset_fin_one_eq_bot S
        obtain rfl := rigidSubset_fin_one_eq_bot T
        rw [MayObj.cmpVal_bot_left, MayObj.cmpVal_bot_left, bot_sup, a.ob_bot, b.ob_bot]
  refine ⟨⟨hob⟩, ⟨fun f g => MayArr.ext_cv (hob _ _) (hob _ _) fun S => ?_⟩⟩
  obtain rfl := rigidSubset_fin_one_eq_bot S
  change ((f.hom.app ⊥ : _ ⟶ _) : ArrowCat.Hom _ _ _).val = ((g.hom.app ⊥ : _ ⟶ _) : ArrowCat.Hom _ _ _).val
  rw [f.hom.app_bot, g.hom.app_bot, ArrowCat.eqToHom_val, ArrowCat.eqToHom_val, f.src.ob_bot,
    g.src.ob_bot]

variable (P) in
/-- **May's Γ-category**: the functor `𝐧 ↦ 𝒜(𝐧)` on the skeleton `FinPt` of finite pointed sets,
with the reindexing functors `d^𝒜`. -/
noncomputable def mayGammaOnGammaSkeleton : FinPt ⥤ ContPermCat.{u} where
  obj n := mayContPermCat P (Fin (n.n + 1)) 0
  map f := mayReindex P f.toFun 0
  map_id _ := mayReindex_id
  map_comp f g := mayReindex_comp f.toFun 0 g.toFun 0 g.map_zero

variable (P) in
/-- `𝒜(𝟎)` is trivial. -/
theorem mayGammaOnGammaSkeleton_zero_trivial :
    ((mayGammaOnGammaSkeleton P).obj (GammaSpaceHomotopyTheory.FinPt.of 0)).IsTrivial :=
  mayContPermCat_zero_trivial

end StableAdams.SectionedFibrationClassification
