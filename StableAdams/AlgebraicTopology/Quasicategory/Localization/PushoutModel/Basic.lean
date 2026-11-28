module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.Restriction
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Localization.ClassBijectionTransfer
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.EnrichedFunctorClass
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.JClassPath
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectEvaluation
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `K_W = N C ⊔_{∐ Δ[1]} ∐ J` and the Joyal extension in class form

For `X : Cat.{u, u}` and `W : MorphismProperty X`, let `WIdx X W` be the set of `1`-simplices of
`N X` whose arrow lies in `W` (`MarkedCoreRestriction.markN W`), and

  `K_W = pushout (∐_w Δ[1] ⟶ N X, ∐_w ΔJ : ∐_w Δ[1] ⟶ ∐_w J)`,

with `kIn : N X ⟶ K_W` and `jIn w : J ⟶ K_W`, `w ≫ kIn = ΔJ ≫ jIn w`.

* `kIn_marked`: restriction along `kIn` sends every vertex of `D^{K_W}` to a `W`-marked one;
* **`classRestrKW_bijective`**: for every quasicategory `D`,
  `kIn^* : [K_W, D]_J → [N X, D]_{J,W}` is bijective. Surjectivity: each marked edge extends over
  `J` (`extend_to_J`). Injectivity: a family of equivalence arrows over `N X` is extended over each
  `J` by lifting against the trivial fibration `e₀ : EqArr(D) → D` (`eval_rlp_monomorphisms`), and
  the remaining discrepancy, two maps out of `J` agreeing on `Δ[1]`, is removed by
  `eqArr_of_agree`.
-/

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  MorphismProperty

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.LocalizationPushoutModel

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.MarkedFun StableAdams.SectionedFibrationClassification.CTest
  StableAdams.SectionedFibrationClassification.FunComplex StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.PW

variable (X : Cat.{u, u}) (W : MorphismProperty X)

/-- The marked `1`-simplices of `N X`. -/
abbrev WIdx : Type u := {w : (nerve X) _⦋1⦌ // w ∈ MarkedCoreRestriction.markN.{u, u} (A := (X : Type u)) W}

variable {X W} in
/-- A marked `1`-simplex as a map `Δ[1] ⟶ N X`. -/
def wE (w : WIdx X W) : (Δ[1] : SSet.{u}) ⟶ nerve X := SSet.yonedaEquiv.symm w.1

/-- The attaching map `∐_w Δ[1] ⟶ N X`. -/
def wAtt : (∐ fun _ : WIdx X W => (Δ[1] : SSet.{u})) ⟶ nerve X := Sigma.desc wE

/-- `∐_w ΔJ : ∐_w Δ[1] ⟶ ∐_w J`. -/
def wJ : (∐ fun _ : WIdx X W => (Δ[1] : SSet.{u})) ⟶ ∐ fun _ : WIdx X W => J.{u} :=
  Limits.Sigma.map fun _ => ΔJ

/-- **`K_W = N X ⊔_{∐ Δ[1]} ∐ J`.** -/
abbrev KW : SSet.{u} := pushout (wAtt X W) (wJ X W)

/-- `N X ⟶ K_W`. -/
def kIn : nerve X ⟶ KW X W := pushout.inl _ _

variable {X W}

/-- `J ⟶ K_W` at a marked simplex. -/
def jIn (w : WIdx X W) : J.{u} ⟶ KW X W := Sigma.ι (fun _ : WIdx X W => J.{u}) w ≫ pushout.inr _ _

lemma wE_kIn (w : WIdx X W) : wE w ≫ kIn X W = ΔJ ≫ jIn w := by
  have h := pushout.condition (f := wAtt X W) (g := wJ X W)
  have h2 := Sigma.ι (fun _ : WIdx X W => (Δ[1] : SSet.{u})) w ≫= h
  rw [← Category.assoc, ← Category.assoc,
    show Sigma.ι (fun _ : WIdx X W => (Δ[1] : SSet.{u})) w ≫ wAtt X W = wE w from Sigma.ι_desc _ _,
    show Sigma.ι (fun _ : WIdx X W => (Δ[1] : SSet.{u})) w ≫ wJ X W =
      ΔJ ≫ Sigma.ι (fun _ : WIdx X W => J.{u}) w from Limits.Sigma.ι_map _ _,
    Category.assoc] at h2
  exact h2

/-- Maps out of `K_W`. -/
def descKW {Y : SSet.{u}} (f : nerve X ⟶ Y) (g : WIdx X W → (J.{u} ⟶ Y))
    (h : ∀ w, wE w ≫ f = ΔJ ≫ g w) : KW X W ⟶ Y :=
  pushout.desc f (Sigma.desc g) (by
    apply Sigma.hom_ext; intro w
    simp only [wAtt, wJ, ← Category.assoc, Sigma.ι_desc, Limits.Sigma.ι_map]
    simp [h w])

@[simp] lemma kIn_descKW {Y : SSet.{u}} (f : nerve X ⟶ Y) (g : WIdx X W → (J.{u} ⟶ Y)) (h) :
    kIn X W ≫ descKW f g h = f := pushout.inl_desc _ _ _

@[simp] lemma jIn_descKW {Y : SSet.{u}} (f : nerve X ⟶ Y) (g : WIdx X W → (J.{u} ⟶ Y)) (h)
    (w : WIdx X W) : jIn w ≫ descKW f g h = g w := by
  rw [jIn, Category.assoc, descKW, pushout.inr_desc, Sigma.ι_desc]

lemma KW_hom_ext {Y : SSet.{u}} {f g : KW X W ⟶ Y} (h₁ : kIn X W ≫ f = kIn X W ≫ g)
    (h₂ : ∀ w, jIn w ≫ f = jIn w ≫ g) : f = g := by
  apply pushout.hom_ext h₁
  apply Sigma.hom_ext; intro w
  simpa only [jIn, Category.assoc] using h₂ w

lemma kIn_app_w (w : WIdx X W) :
    (kIn X W).app _ w.1 = (jIn w).app _ (SSet.yonedaEquiv ΔJ.{u}) := by
  have := congrArg SSet.yonedaEquiv (wE_kIn w)
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at this
  simpa [wE] using this

variable (D : SSet.{u}) [D.Quasicategory]

/-- Restriction along `kIn` lands in the `W`-marked vertices. -/
lemma kIn_marked (x : (Fun (KW X W) D) _⦋0⦌) :
    IsMarked (nerve X) (MarkedCoreRestriction.markN.{u, u} (A := (X : Type u)) W) D
      ((JInv.pre D (kIn X W)).app _ x) := by
  intro w hw
  change IsEquivEdge (SSet.Edge.mk' (onEdge (KW X W) D x ((kIn X W).app _ w)))
  rw [onEdge_eq, kIn_app_w (W := W) ⟨w, hw⟩]
  exact isEquivEdge_J_map (jIn ⟨w, hw⟩ ≫ lift (𝟙 _) (RelNerve.toPt _) ≫ (x : KW X W ⊗ Δ[0] ⟶ D)) _

variable (X W)

/-- **The class map `kIn^* : [K_W, D]_J → [N X, D]_{J,W}`.** -/
def classRestrKW : JClasses (KW X W) D →
    JClassesW (nerve X) (MarkedCoreRestriction.markN.{u, u} (A := (X : Type u)) W) D :=
  fun c => ⟨classRestr (kIn X W) D c, Quotient.inductionOn c fun a =>
    ⟨_, kIn_marked D a.pt, (classRestr_jClass _ D a.pt).symm⟩⟩

lemma classRestrKW_toV (g : KW X W ⟶ D) :
    (classRestrKW X W D (jClass _ D (toV g))).1 = jClass _ D (toV (kIn X W ≫ g)) :=
  AdjunctDwyerKanEquivalence.classRestr_toV _ _

variable {X W D}

/-- Two maps out of `K_W` which agree on `N X` have the same class. -/
theorem jClass_eq_of_kIn_eq {g g' : KW X W ⟶ D} (h : kIn X W ≫ g = kIn X W ≫ g') :
    jClass _ D (toV g) = jClass _ D (toV g') := by
  have hw : ∀ w : WIdx X W, ΔJ ≫ jIn w ≫ g = ΔJ ≫ jIn w ≫ g' := by
    intro w
    rw [← Category.assoc, ← wE_kIn, Category.assoc, h, ← Category.assoc, wE_kIn, Category.assoc]
  choose P hP0 hP1 hP2 using fun w => eqArr_of_agree (jIn w ≫ g) (jIn w ≫ g') (hw w)
  let Q := descKW (kIn X W ≫ g ≫ cst) P (fun w => by
    rw [hP0, ← Category.assoc (wE w), wE_kIn]; simp only [Category.assoc])
  refine (jClass_eq_iff_path g g').2 ⟨Q, KW_hom_ext ?_ ?_, KW_hom_ext ?_ ?_⟩
  · rw [← Category.assoc, kIn_descKW, Category.assoc, Category.assoc, cst_eval, Category.comp_id]
  · intro w; rw [← Category.assoc, jIn_descKW, hP1]
  · rw [← Category.assoc, kIn_descKW, Category.assoc, Category.assoc, cst_eval, Category.comp_id, h]
  · intro w; rw [← Category.assoc, jIn_descKW, hP2]

/-- **R5(a): Joyal extension in class form.** -/
theorem classRestrKW_bijective : Function.Bijective (classRestrKW X W D) := by
  constructor
  · intro c₁ c₂ hc
    obtain ⟨x₁, rfl⟩ := FreeResolutionClassBijection.jClass_surjective D _ c₁
    obtain ⟨x₂, rfl⟩ := FreeResolutionClassBijection.jClass_surjective D _ c₂
    let g₁ : KW X W ⟶ D := lift (𝟙 _) (RelNerve.toPt _) ≫ (x₁ : KW X W ⊗ Δ[0] ⟶ D)
    let g₂ : KW X W ⟶ D := lift (𝟙 _) (RelNerve.toPt _) ≫ (x₂ : KW X W ⊗ Δ[0] ⟶ D)
    have e₁ : x₁ = toV g₁ := eq_fst_comp _
    have e₂ : x₂ = toV g₂ := eq_fst_comp _
    rw [e₁, e₂] at hc ⊢
    have hc' := congrArg Subtype.val hc
    rw [classRestrKW_toV, classRestrKW_toV, jClass_eq_iff_path] at hc'
    obtain ⟨Q, hQ0, hQ1⟩ := hc'
    have hsq : ∀ w : WIdx X W,
        CommSq (wE w ≫ Q) ΔJ (eqArrEval (X := D) 0) (jIn w ≫ g₁) := fun w =>
      ⟨by rw [Category.assoc, hQ0, ← Category.assoc, wE_kIn, Category.assoc]⟩
    have hl : ∀ w : WIdx X W, (hsq w).HasLift := fun w =>
      ((EqArrPow.eval_rlp_monomorphisms D 0) _ (monomorphisms.infer_property ΔJ.{u})).sq_hasLift
        (hsq w)
    let Qw : WIdx X W → (J.{u} ⟶ (EqArr (X := D) : SSet.{u})) := fun w => (hsq w).lift
    let Q' := descKW Q Qw (fun w => ((hsq w).fac_left).symm)
    have h0 : Q' ≫ eqArrEval 0 = g₁ := KW_hom_ext
      (by rw [← Category.assoc, kIn_descKW, hQ0])
      (fun w => by rw [← Category.assoc, jIn_descKW]; exact (hsq w).fac_right)
    have hA : jClass _ D (toV g₁) = jClass _ D (toV (Q' ≫ eqArrEval 1)) :=
      (jClass_eq_iff_path _ _).2 ⟨Q', h0, rfl⟩
    rw [hA]
    apply jClass_eq_of_kIn_eq
    rw [← Category.assoc, kIn_descKW, hQ1]
  · rintro ⟨c, f, hf, rfl⟩
    let f' : nerve X ⟶ D := lift (𝟙 _) (RelNerve.toPt _) ≫ (f : nerve X ⊗ Δ[0] ⟶ D)
    have ef : f = toV f' := eq_fst_comp _
    have hE : ∀ w : WIdx X W, IsEquivEdge (SSet.Edge.mk' (SSet.yonedaEquiv (wE w ≫ f'))) := by
      intro w
      rw [SSet.yonedaEquiv_comp]
      have := hf w.1 w.2
      rw [onEdge_eq] at this
      simp only [wE]
      exact this
    choose E hE' using fun w => extend_to_J (wE w ≫ f') (hE w)
    let g := descKW f' E (fun w => (hE' w).symm)
    refine ⟨jClass _ D (toV g), Subtype.ext ?_⟩
    rw [classRestrKW_toV, kIn_descKW, ← ef]

end StableAdams.GammaSpaceHomotopyTheory.LocalizationPushoutModel
