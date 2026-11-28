module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.InjectiveLevelModel.CountablePresentable
import all Mathlib.CategoryTheory.Iso
import all Mathlib.CategoryTheory.Limits.HasLimits
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Subspectrum
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import StableAdams.CategoryTheory.Monoidal.DayConvolution.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.FibrantReplacement.StageSubcomplex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Spectra of subspectra and maps from simplexwise data

Model: `SymmetricSpectrum =
Mod SymmetricSequence.{0} sphere` (from Tau Ceti), universe zero.

* `homOfLevel`: a family of simplicial maps `φ_n : U(E_n) ⟶ U(X_n)` preserving the basepoints, the
  symmetric group actions and the sphere action `𝕊_a ∧ E_b → E_{a+b}` is a map of spectra
  `E ⟶ X` whose level `n` underlying map is `φ_n` (definitionally).
* `lev_perm`, `lev_actS`: every map of spectra preserves the actions simplexwise.
* `hom_ext_lev`: maps of spectra are determined by their underlying level maps.
* `toSp D`: the symmetric spectrum of a subspectrum `D : SubSp B` (levels `D_n`, action restricted
  from `B`), with the inclusion `ιSp D : toSp D ⟶ B` (`lev n (ιSp D) = (D.lv n).ι`) and the lift
  `liftSp` of maps whose levels land in `D`.
* `SubSp.sup`, `SubSp.iSup`: unions of subspectra.
-/

open CategoryTheory Limits Simplicial MonoidalCategory Opposite

namespace StableAdams.SectionedFibrationClassification.SymSp.Sub

noncomputable section

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra SSet StableAdams.SectionedFibrationClassification.SymSp ProjLevel
open scoped DayFunctor MonoidalCategory.ExternalProduct

local notation "𝔪" => FiniteBijection.mk
local notation "𝕊" => SymmetricSequence.sphere

/-- Extensionality for maps of simplicial sets, simplexwise. -/
lemma shom_ext {K L : SSet.{0}} {f g : K ⟶ L} (h : ∀ U x, f.app U x = g.app U x) : f = g :=
  NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ (h U))

/-- The action of a general bijection `a ⟶ b` on levels. -/
abbrev permG (B : SymmetricSpectrum) {a b : FiniteBijection} (σ : a ⟶ b) :
    Lv B a.len ⟶ Lv B b.len := (B.X.functor.map σ).right

lemma len_eq_of_hom {a b : FiniteBijection} (σ : a ⟶ b) : a.len = b.len :=
  Fin.equiv_iff_eq.1 ⟨σ.toEquiv⟩

/-! ### Maps of spectra preserve the structure simplexwise -/

lemma lev_perm {E F : SymmetricSpectrum} (f : E ⟶ F) {a b : FiniteBijection} (σ : a ⟶ b)
    (U : SimplexCategoryᵒᵖ) (x : (Lv E a.len).obj U) :
    (lev b.len f).app U ((permG E σ).app U x) = (permG F σ).app U ((lev a.len f).app U x) :=
  congrArg (fun φ => φ.right.app U x) (f.hom.natTrans.naturality σ)

lemma act_comp {E F : SymmetricSpectrum} (f : E ⟶ F) (a b : ℕ) :
    act E a b ≫ f.hom.natTrans.app (𝔪 (a + b)) =
      (Sph a ◁ f.hom.natTrans.app (𝔪 b)) ≫ act F a b := by
  have h1 := DayFunctor.η_app_comp_whiskerLeft_natTrans_app 𝕊 f.hom (𝔪 a) (𝔪 b)
  have h2 := NatTrans.congr_app (congrArg DayFunctor.Hom.natTrans (ModLim.hom_sm 𝕊 f))
    (𝔪 a ⊗ 𝔪 b)
  simp only [DayFunctor.comp_natTrans, NatTrans.comp_app] at h2
  simp only [act, Category.assoc]
  erw [h2]
  rw [← Category.assoc, h1, Category.assoc]

lemma lev_actS {E F : SymmetricSpectrum} (f : E ⟶ F) (a b : ℕ) {U : SimplexCategoryᵒᵖ}
    (s : (Sph a).right.obj U) (x : (Lv E b).obj U) :
    (lev (a + b) f).app U (actS E a b s x) = actS F a b s ((lev b f).app U x) :=
  (congrArg (fun φ => φ.right.app U (PointedSSet.smashMk s x)) (act_comp f a b)).trans
    (congrArg ((act F a b).right.app U)
      (PointedSSet.whiskerLeft_app_smashMk (f.hom.natTrans.app (𝔪 b)) s x))

lemma lev_pt {E F : SymmetricSpectrum} (f : E ⟶ F) (n : ℕ) (U : SimplexCategoryᵒᵖ) :
    (lev n f).app U (pt E n U) = pt F n U :=
  PointedSSet.app_point ((evSpectrum n).map f) U

/-- **Maps of spectra are determined by their underlying level maps.** -/
lemma hom_ext_lev {E F : SymmetricSpectrum} {f g : E ⟶ F} (h : ∀ n, lev n f = lev n g) :
    f = g := by
  apply Mod.hom_ext
  apply DayFunctor.hom_ext
  refine NatTrans.ext (funext fun b => ?_)
  apply Under.UnderMorphism.ext
  exact h b.len

/-! ### Maps from simplexwise data -/

section homOfLevel

variable {E X : SymmetricSpectrum} (φ : ∀ n, Lv E n ⟶ Lv X n)
  (hpt : ∀ n U, (φ n).app U (pt E n U) = pt X n U)
  (hperm : ∀ {a b : FiniteBijection} (σ : a ⟶ b) U (x : (Lv E a.len).obj U),
    (φ b.len).app U ((permG E σ).app U x) = (permG X σ).app U ((φ a.len).app U x))
  (hact : ∀ a b U (s : (Sph a).right.obj U) (x : (Lv E b).obj U),
    (φ (a + b)).app U (actS E a b s x) = actS X a b s ((φ b).app U x))

include hpt in
lemma homOfLevel_w (b : FiniteBijection) :
    (E.X.functor.obj b).hom ≫ φ b.len = (X.X.functor.obj b).hom :=
  shom_ext fun U z => by
    change (φ b.len).app U ((E.X.functor.obj b).hom.app U z) = (X.X.functor.obj b).hom.app U z
    rw [PointedSSet.hom_app, PointedSSet.hom_app]
    exact hpt b.len U

/-- The natural transformation of a structure-preserving level family. -/
def natOfLevel : E.X.functor ⟶ X.X.functor where
  app b := Under.homMk (φ b.len) (homOfLevel_w φ hpt b)
  naturality a b σ := by
    apply Under.UnderMorphism.ext
    exact shom_ext fun U x => hperm σ U x

include hact in
lemma homOfLevel_sm :
    ModLim.sm 𝕊 E.X ≫ (⟨natOfLevel φ hpt hperm⟩ : E.X ⟶ X.X) =
      𝕊 ◁ (⟨natOfLevel φ hpt hperm⟩ : E.X ⟶ X.X) ≫ ModLim.sm 𝕊 X.X := by
  apply DayFunctor.tensor_hom_ext
  intro x y
  simp only [DayFunctor.comp_natTrans, NatTrans.comp_app]
  rw [← Category.assoc, ← Category.assoc ((DayFunctor.η _ _).app (x, y)),
    DayFunctor.η_app_comp_whiskerLeft_natTrans_app, Category.assoc]
  apply PointedSSet.tensor_ext
  intro U s e
  exact hact x.len y.len U s e

/-- **A map of spectra from structure-preserving simplexwise data.** -/
def homOfLevel : E ⟶ X :=
  ModLim.homMk 𝕊 ⟨natOfLevel φ hpt hperm⟩ (homOfLevel_sm φ hpt hperm hact)

@[simp]
lemma lev_homOfLevel (n : ℕ) : lev n (homOfLevel φ hpt hperm hact) = φ n := rfl

end homOfLevel

/-! ### Unions of subspectra -/

variable {B : SymmetricSpectrum}

lemma SubSp.perm_mem_gen (D : SubSp B) {a b : FiniteBijection} (σ : a ⟶ b) (U : SimplexCategoryᵒᵖ)
    (x : (Lv B a.len).obj U) (hx : x ∈ (D.lv a.len).obj U) :
    (permG B σ).app U x ∈ (D.lv b.len).obj U := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  have h : a = b := len_eq_of_hom σ
  subst h
  exact D.perm_mem a σ U x hx

/-- The union of two subspectra. -/
def SubSp.sup (D D' : SubSp B) : SubSp B where
  lv n := D.lv n ⊔ D'.lv n
  pt_mem n U := Or.inl (D.pt_mem n U)
  perm_mem n σ U x hx := hx.elim (fun h => Or.inl (D.perm_mem n σ U x h))
    (fun h => Or.inr (D'.perm_mem n σ U x h))
  act_mem a b U s x hx := hx.elim (fun h => Or.inl (D.act_mem a b U s x h))
    (fun h => Or.inr (D'.act_mem a b U s x h))

/-- The union of a nonempty family of subspectra. -/
def SubSp.iSup {ι : Type*} [Nonempty ι] (D : ι → SubSp B) : SubSp B where
  lv n := ⨆ i, (D i).lv n
  pt_mem n U := (KanFill.mem_iSup_obj _ _).2 ⟨Classical.arbitrary ι, (D _).pt_mem n U⟩
  perm_mem n σ U x hx := by
    obtain ⟨k, hk⟩ := (KanFill.mem_iSup_obj _ _).1 hx
    exact (KanFill.mem_iSup_obj _ _).2 ⟨k, (D k).perm_mem n σ U x hk⟩
  act_mem a b U s x hx := by
    obtain ⟨k, hk⟩ := (KanFill.mem_iSup_obj _ _).1 hx
    exact (KanFill.mem_iSup_obj _ _).2 ⟨k, (D k).act_mem a b U s x hk⟩

/-- `D ⊓ C` is countable if `C` is. -/
lemma SubSp.countable_of_le {D C : SubSp B} (h : D ≤ C) (hC : C.Countable) : D.Countable := by
  haveI : _root_.Countable (Σ m : ℕ, Σ n : ℕ, (C.lv m).obj (op ⦋n⦌)) := hC
  exact Function.Injective.countable (f := fun x : (Σ m : ℕ, Σ n : ℕ, (D.lv m).obj (op ⦋n⦌)) =>
    (⟨x.1, x.2.1, ⟨x.2.2.1, h x.1 _ x.2.2.2⟩⟩ : Σ m : ℕ, Σ n : ℕ, (C.lv m).obj (op ⦋n⦌)))
    (by
      rintro ⟨m, n, x, hx⟩ ⟨m', n', x', hx'⟩ e
      simp only [Sigma.mk.injEq] at e
      obtain ⟨rfl, e⟩ := e
      obtain ⟨rfl, e⟩ := (Sigma.mk.inj_iff.1 (eq_of_heq e))
      have := congrArg Subtype.val (eq_of_heq e)
      subst this
      rfl)

/-! ### The spectrum of a subspectrum -/

variable (D : SubSp B)

lemma ptRange (b : FiniteBijection) :
    Subcomplex.range (B.X.functor.obj b).hom ≤ D.lv b.len := by
  rintro U _ ⟨z, rfl⟩
  rw [PointedSSet.hom_app]
  exact D.pt_mem b.len U

lemma permRange {a b : FiniteBijection} (σ : a ⟶ b) :
    Subcomplex.range ((D.lv a.len).ι ≫ permG B σ) ≤ D.lv b.len := by
  rintro U _ ⟨⟨x, hx⟩, rfl⟩
  exact D.perm_mem_gen σ U x hx

/-- Maps into a subcomplex are equal if their underlying simplices are. -/
lemma sub_ext {L K : SSet.{0}} {A : L.Subcomplex} {f g : K ⟶ (A : SSet.{0})}
    (h : ∀ U x, (f.app U x).1 = (g.app U x).1) : f = g :=
  shom_ext fun U x => Subtype.ext (h U x)

/-- The levels of `D` as based simplicial sets. -/
abbrev subObj (b : FiniteBijection) : PointedSSet.{0} :=
  Under.mk (Subcomplex.lift (B.X.functor.obj b).hom (ptRange D b))

/-- The action of a bijection on the levels of `D`. -/
def subMap {a b : FiniteBijection} (σ : a ⟶ b) : subObj D a ⟶ subObj D b :=
  Under.homMk (Subcomplex.lift ((D.lv a.len).ι ≫ permG B σ) (permRange D σ)) (by
    refine sub_ext (A := D.lv b.len) fun U z => ?_
    change (permG B σ).app U ((B.X.functor.obj a).hom.app U z) = (B.X.functor.obj b).hom.app U z
    rw [PointedSSet.hom_app, PointedSSet.hom_app]
    exact PointedSSet.app_point (B.X.functor.map σ) U)

lemma subMap_apply {a b : FiniteBijection} (σ : a ⟶ b) (U : SimplexCategoryᵒᵖ)
    (z : (D.lv a.len : SSet.{0}).obj U) :
    ((subMap D σ).right.app U z).1 = (permG B σ).app U z.1 := rfl

/-- The underlying symmetric sequence of `D`. -/
def seqOfSub : SymmetricSequence.{0} :=
  DayFunctor.mk
    { obj := subObj D
      map := subMap D
      map_id := fun b => by
        apply Under.UnderMorphism.ext
        refine sub_ext (A := D.lv b.len) fun U z => ?_
        change (permG B (𝟙 b)).app U z.1 = z.1
        rw [permG, CategoryTheory.Functor.map_id]
        rfl
      map_comp := fun {a b c} σ τ => by
        apply Under.UnderMorphism.ext
        refine sub_ext (A := D.lv c.len) fun U z => ?_
        change (permG B (σ ≫ τ)).app U z.1 = (permG B τ).app U ((permG B σ).app U z.1)
        rw [permG, CategoryTheory.Functor.map_comp]
        rfl }

/-- The inclusion of symmetric sequences. -/
def ιSeq : seqOfSub D ⟶ B.X :=
  ⟨{ app := fun b => Under.homMk (D.lv b.len).ι (Subcomplex.lift_ι _ (ptRange D b))
     naturality := fun a b σ => by
       apply Under.UnderMorphism.ext
       exact shom_ext fun U z => rfl }⟩

lemma ιSeq_app_right (b : FiniteBijection) : ((ιSeq D).natTrans.app b).right = (D.lv b.len).ι :=
  rfl

lemma ιSeq_cancel {Z : SymmetricSequence.{0}} {f g : Z ⟶ seqOfSub D}
    (h : f ≫ ιSeq D = g ≫ ιSeq D) : f = g := by
  apply DayFunctor.hom_ext
  refine NatTrans.ext (funext fun b => ?_)
  apply Under.UnderMorphism.ext
  refine sub_ext (A := D.lv b.len) fun U x => ?_
  exact congrArg (fun φ : Z ⟶ B.X => (φ.natTrans.app b).right.app U x) h

instance : Mono (ιSeq D) := ⟨fun _ _ h => ιSeq_cancel D h⟩

/-- The restricted sphere action at `(x, y)`, before lifting. -/
abbrev actB (p : FiniteBijection × FiniteBijection) :
    (𝕊).functor.obj p.1 ⊗ B.X.functor.obj p.2 ⟶ B.X.functor.obj (p.1 ⊗ p.2) :=
  (DayFunctor.η 𝕊 B.X).app p ≫ (ModLim.sm 𝕊 B.X).natTrans.app (p.1 ⊗ p.2)

lemma actB_nat {p p' : FiniteBijection × FiniteBijection} (fg : p ⟶ p') :
    (((𝕊).functor ⊠ B.X.functor).map fg) ≫ actB p' =
      actB p ≫ B.X.functor.map (fg.1 ⊗ₘ fg.2) := by
  have h1 := (DayFunctor.η 𝕊 B.X).naturality fg
  have h2 := (ModLim.sm 𝕊 B.X).natTrans.naturality (fg.1 ⊗ₘ fg.2)
  change (((𝕊).functor ⊠ B.X.functor).map fg ≫ ((DayFunctor.η 𝕊 B.X).app p' ≫
      (ModLim.sm 𝕊 B.X).natTrans.app (p'.1 ⊗ p'.2))) = ((DayFunctor.η 𝕊 B.X).app p ≫
      (ModLim.sm 𝕊 B.X).natTrans.app (p.1 ⊗ p.2)) ≫ B.X.functor.map (fg.1 ⊗ₘ fg.2)
  rw [← Category.assoc, h1, Category.assoc, Category.assoc]
  congr 1

lemma actB_apply (p : FiniteBijection × FiniteBijection) (U : SimplexCategoryᵒᵖ)
    (s : ((𝕊).functor.obj p.1).right.obj U) (e : (Lv B p.2.len).obj U) :
    (actB p).right.app U (PointedSSet.smashMk s e) = actS B p.1.len p.2.len s e := rfl

lemma actRange (p : FiniteBijection × FiniteBijection) :
    Subcomplex.range (((𝕊).functor.obj p.1 ◁ (ιSeq D).natTrans.app p.2 ≫ actB p).right) ≤
      D.lv (p.1 ⊗ p.2).len := by
  rintro U _ ⟨z, rfl⟩
  induction z using PointedSSet.smashMk_induction with
  | h s e =>
    have h := D.act_mem p.1.len p.2.len U s e.1 e.2
    have e2 : (((𝕊).functor.obj p.1 ◁ (ιSeq D).natTrans.app p.2 ≫ actB p).right.app U
        (PointedSSet.smashMk s e)) = actS B p.1.len p.2.len s e.1 := rfl
    rw [e2]
    exact h

/-- The restricted action, componentwise. -/
def actSubApp (p : FiniteBijection × FiniteBijection) :
    (𝕊).functor.obj p.1 ⊗ (seqOfSub D).functor.obj p.2 ⟶ (seqOfSub D).functor.obj (p.1 ⊗ p.2) :=
  Under.homMk (Subcomplex.lift _ (actRange D p)) (by
    refine sub_ext (A := D.lv (p.1 ⊗ p.2).len) fun U z => ?_
    exact congrArg (fun φ : Δ[0] ⟶ (B.X.functor.obj (p.1 ⊗ p.2)).right => φ.app U z)
      (Under.w ((𝕊).functor.obj p.1 ◁ (ιSeq D).natTrans.app p.2 ≫ actB p)))

lemma actSubApp_ι (p : FiniteBijection × FiniteBijection) :
    actSubApp D p ≫ (ιSeq D).natTrans.app (p.1 ⊗ p.2) =
      (𝕊).functor.obj p.1 ◁ (ιSeq D).natTrans.app p.2 ≫ actB p := by
  apply Under.UnderMorphism.ext
  exact shom_ext fun U z => rfl

/-- The restricted action as a natural transformation. -/
@[no_expose] def actSub : (𝕊).functor ⊠ (seqOfSub D).functor ⟶ tensor FiniteBijection ⋙ (seqOfSub D).functor where
  app := actSubApp D
  naturality p p' fg := by
    apply Under.UnderMorphism.ext
    refine sub_ext (A := D.lv (p'.1 ⊗ p'.2).len) fun U z => ?_
    induction z using PointedSSet.smashMk_induction with
    | h s e =>
      exact congrArg (fun φ => φ.right.app U (PointedSSet.smashMk s e.1)) (actB_nat (B := B) fg)

/-- The action of `toSp D`. -/
def smulSub : 𝕊 ⊗ seqOfSub D ⟶ seqOfSub D := DayFunctor.tensorDesc (actSub D)

lemma smulSub_ι : smulSub D ≫ ιSeq D = 𝕊 ◁ ιSeq D ≫ ModLim.sm 𝕊 B.X := by
  apply DayFunctor.tensor_hom_ext
  intro x y
  simp only [DayFunctor.comp_natTrans, NatTrans.comp_app]
  rw [← Category.assoc, smulSub, DayFunctor.η_comp_tensorDesc_app, ← Category.assoc,
    DayFunctor.η_app_comp_whiskerLeft_natTrans_app, Category.assoc]
  exact actSubApp_ι D (x, y)

/-- The module structure on `seqOfSub D`. -/
@[instance_reducible]
def modSub : ModObj 𝕊 (seqOfSub D) where
  smul := smulSub D
  one_smul := by
    change MonObj.one ▷ seqOfSub D ≫ smulSub D = (λ_ (seqOfSub D)).hom
    rw [← cancel_mono (ιSeq D)]
    rw [Category.assoc, smulSub_ι, ← whisker_exchange_assoc, ModLim.one_sm, leftUnitor_naturality]
  mul_smul := by
    change MonObj.mul ▷ seqOfSub D ≫ smulSub D =
      (α_ 𝕊 𝕊 (seqOfSub D)).hom ≫ 𝕊 ◁ smulSub D ≫ smulSub D
    rw [← cancel_mono (ιSeq D)]
    rw [Category.assoc, smulSub_ι, Category.assoc, Category.assoc, smulSub_ι,
      ← MonoidalCategory.whiskerLeft_comp_assoc, smulSub_ι, ← whisker_exchange_assoc, ModLim.mul_sm,
      associator_naturality_right_assoc, MonoidalCategory.whiskerLeft_comp_assoc]

/-- **The spectrum of a subspectrum.** -/
def toSp : SymmetricSpectrum :=
  letI := modSub D
  ⟨seqOfSub D⟩

/-- **The inclusion of a subspectrum.** -/
def ιSp : toSp D ⟶ B := ModLim.homMk 𝕊 (X := toSp D) (ιSeq D) (smulSub_ι D)

@[simp] lemma lev_ιSp (n : ℕ) : lev n (ιSp D) = (D.lv n).ι := rfl

lemma Lv_toSp (n : ℕ) : Lv (toSp D) n = (D.lv n : SSet.{0}) := rfl

lemma ιSp_levelMono : levelMono (ιSp D) := fun n =>
  (inferInstance : Mono (D.lv n).ι)

/-- `toSp D` is countable if `D` is. -/
lemma toSp_countable (hD : D.Countable) : IsCountableSpectrum (toSp D) := hD

/-! ### Lifting through a subspectrum -/

variable {D}

/-- **Lift of a map whose levels land in `D`.** -/
def liftSp {E : SymmetricSpectrum} (g : E ⟶ B) (h : ∀ n, Subcomplex.range (lev n g) ≤ D.lv n) :
    E ⟶ toSp D :=
  homOfLevel (fun n => Subcomplex.lift (lev n g) (h n))
    (fun n U => Subtype.ext ((lev_pt g n U).trans (lev_pt (ιSp D) n U).symm))
    (fun {a' _} σ U x => Subtype.ext ((lev_perm g σ U x).trans
      (lev_perm (ιSp D) σ U ((Subcomplex.lift (lev a'.len g) (h a'.len)).app U x)).symm))
    (fun a b U s x => Subtype.ext ((lev_actS g a b s x).trans
      (lev_actS (ιSp D) a b s ((Subcomplex.lift (lev b g) (h b)).app U x)).symm))

@[simp] lemma lev_liftSp {E : SymmetricSpectrum} (g : E ⟶ B)
    (h : ∀ n, Subcomplex.range (lev n g) ≤ D.lv n) (n : ℕ) :
    lev n (liftSp g h) = Subcomplex.lift (lev n g) (h n) := rfl

/-- The inclusion `toSp D ⟶ toSp D'` for `D ≤ D'`. -/
def inclSp {D D' : SubSp B} (h : D ≤ D') : toSp D ⟶ toSp D' :=
  liftSp (ιSp D) fun n => by
    rintro U _ ⟨x, rfl⟩
    exact h n _ x.2

lemma lev_inclSp {D D' : SubSp B} (h : D ≤ D') (n : ℕ) :
    lev n (inclSp h) = Subcomplex.homOfLE (h n) := rfl

lemma inclSp_levelMono {D D' : SubSp B} (h : D ≤ D') : levelMono (inclSp h) := fun n =>
  (inferInstance : Mono (Subcomplex.homOfLE (h n)))

end

end StableAdams.SectionedFibrationClassification.SymSp.Sub
