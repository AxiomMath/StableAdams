module

public import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.QuillenTheoremA.TwoSidedBisimplicial
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The projections of the two-sided construction

* **`sgn C`**: the singular nerve in coordinates, `j ↦ C(Δ^j, Level_j C)`, with **`sgnIso C : B_sing C ≅ sgn C`**;
  **`sgnMap Φ`** and **`sgnIso_natural`**: under these isomorphisms `B_sing Φ` is `f ↦ Φ ∘ f`;
* **`sA A`**: `(p, j) ↦ C(Δ^j, Level_j A)` (constant outer direction), **`sB B`**: `(p, j) ↦ C(Δ^j, Level_p B)`;
  `diag (sA A) = sgn A` (**`diagSAIso`**);
* **`vY Φ : twoSided Φ ⟶ sA A`** (forget `σ, u`), **`wY Φ : twoSided Φ ⟶ sB B`** (forget `τ, u`);
* **`cmpY Φ : twoSided Φ ⟶ twoSided (𝟭 B)`** (apply `Φ` to `τ`), with **`cmpY_wY`**: `cmpY ≫ wY 𝟭 = wY Φ` and
  **`cmpY_vY`**: `cmpY ≫ vY 𝟭 = vY Φ ≫ sAMap Φ`.
-/

noncomputable section

open CategoryTheory Simplicial Opposite StableAdams.SectionedFibrationClassification

namespace StableAdams.ConnectiveComplexKTheory.HomologicalFibre

variable {A B : ContArrowCat.{0}}

/-! ### The singular nerve in coordinates -/

variable (A) in
/-- **The singular nerve in coordinates.** -/
def sgn : SSet.{0} where
  obj Δ := C(Tk Δ, A.Level Δ.unop.len)
  map θ := TypeCat.ofHom fun (f : C(Tk _, A.Level _)) =>
    (⟨fun t => A.levelMap θ.unop (f (dlm θ t)),
      (A.continuous_levelMap θ.unop).comp (f.continuous.comp (dlm θ).continuous)⟩ : C(Tk _, A.Level _))
  map_id Δ := by
    refine ConcreteCategory.hom_ext _ _ fun (f : C(Tk Δ, A.Level _)) => ContinuousMap.ext fun t => ?_
    change A.levelMap (𝟙 _) (f (dlm (𝟙 Δ) t)) = f t
    rw [dlm_id]; rfl
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun (f : C(Tk _, A.Level _)) => ContinuousMap.ext fun t => ?_
    change A.levelMap (θ'.unop ≫ θ.unop) (f (dlm (θ ≫ θ') t)) =
      A.levelMap θ'.unop (A.levelMap θ.unop (f (dlm θ (dlm θ' t))))
    rw [dlm_comp]; rfl

variable (A) in
/-- **`B_sing A ≅ sgn A`.** -/
def sgnIso : A.singNerve ≅ sgn A :=
  NatIso.ofComponents (fun Δ => (TopCat.toSSetObjEquivSet (A.internalNerve.obj Δ) Δ).toIso)
    fun {Δ Δ'} θ => by
    ext σ
    refine ContinuousMap.ext fun t => ?_
    exact TopCat.toSSetObjEquivSet_naturality_apply θ.unop
      ((TopCat.toSSet.map (A.internalNerve.map θ)).app Δ σ) t

/-- The map of coordinate singular nerves. -/
def sgnMap (Φ : ContArrowFunctor A B) : sgn A ⟶ sgn B where
  app Δ := TypeCat.ofHom fun (f : C(Tk _, A.Level _)) =>
    (⟨fun t => Φ.levelMap _ (f t), (Φ.continuous_levelMap _).comp f.continuous⟩ : C(Tk _, B.Level _))
  naturality _ _ _ := rfl

theorem sgnIso_natural (Φ : ContArrowFunctor A B) :
    Φ.singNerveMap ≫ (sgnIso B).hom = (sgnIso A).hom ≫ sgnMap Φ := by
  ext Δ σ
  rfl

/-! ### The two targets -/

variable (A) in
/-- `(p, j) ↦ C(Δ^j, Level_j A)`. -/
def sA : BisimpSet := (Functor.const SimplexCategoryᵒᵖ).obj (sgn A)

/-- The induced map. -/
def sAMap (Φ : ContArrowFunctor A B) : sA A ⟶ sA B := (Functor.const SimplexCategoryᵒᵖ).map (sgnMap Φ)

/-- The column of `sB` at `p`: singular simplices of `Level_p B`. -/
def sBCol (B : ContArrowCat.{0}) (p : ℕ) : SSet.{0} where
  obj Δ := C(Tk Δ, B.Level p)
  map θ := TypeCat.ofHom fun (f : C(Tk _, B.Level p)) => (f.comp (dlm θ) : C(Tk _, B.Level p))
  map_id Δ := by
    refine ConcreteCategory.hom_ext _ _ fun (f : C(Tk Δ, B.Level p)) => ContinuousMap.ext fun t => ?_
    change f (dlm (𝟙 Δ) t) = f t
    rw [dlm_id]; rfl
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun (f : C(Tk _, B.Level p)) => ContinuousMap.ext fun t => ?_
    change f (dlm (θ ≫ θ') t) = f (dlm θ (dlm θ' t))
    rw [dlm_comp]; rfl

/-- The outer operators of `sB`. -/
def sBColMap (B : ContArrowCat.{0}) {p p' : ℕ} (φ : SimplexCategory.mk p' ⟶ SimplexCategory.mk p) :
    sBCol B p ⟶ sBCol B p' where
  app Δ := TypeCat.ofHom fun (f : C(Tk Δ, B.Level p)) =>
    (⟨fun t => B.levelMap φ (f t), (B.continuous_levelMap φ).comp f.continuous⟩ : C(Tk Δ, B.Level p'))
  naturality _ _ _ := rfl

variable (B) in
/-- `(p, j) ↦ C(Δ^j, Level_p B)`. -/
def sB : BisimpSet where
  obj P := sBCol B P.unop.len
  map φ := sBColMap B φ.unop
  map_id _ := rfl
  map_comp _ _ := rfl

variable (A) in
/-- `diag (sA A) = sgn A`. -/
def diagSAIso : diagSSet (sA A) ≅ sgn A := NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

/-! ### The projections -/

variable (Φ : ContArrowFunctor A B)

/-- **The projection to the `A`-strings.** -/
def vY : twoSided Φ ⟶ sA A where
  app P :=
    { app Δ := TypeCat.ofHom fun (f : C(Tk Δ, WPt Φ P.unop.len Δ.unop.len)) =>
        (⟨fun t => (f t).τ, (continuous_wτ _ _).comp f.continuous⟩ : C(Tk Δ, A.Level _))
      naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

/-- **The projection to the `B`-strings.** -/
def wY : twoSided Φ ⟶ sB B where
  app P :=
    { app Δ := TypeCat.ofHom fun (f : C(Tk Δ, WPt Φ P.unop.len Δ.unop.len)) =>
        (⟨fun t => (f t).σ, (continuous_wσ _ _).comp f.continuous⟩ : C(Tk Δ, B.Level _))
      naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

/-- Applying `Φ` to the `A`-string of a point. -/
def wCmp {p j : ℕ} (w : WPt Φ p j) : WPt (ContArrowFunctor.id B) p j where
  σ := w.σ
  τ := Φ.levelMap j w.τ
  u := w.u
  hs := w.hs
  ht := w.ht

theorem continuous_wCmp (p j : ℕ) : Continuous (wCmp Φ (p := p) (j := j)) :=
  continuous_wpt (continuous_wσ p j) ((Φ.continuous_levelMap j).comp (continuous_wτ p j)) (continuous_wu p j)

/-- **The comparison with the identity functor of `B`.** -/
def cmpY : twoSided Φ ⟶ twoSided (ContArrowFunctor.id B) where
  app P :=
    { app Δ := TypeCat.ofHom fun (f : C(Tk Δ, WPt Φ P.unop.len Δ.unop.len)) =>
        (⟨fun t => wCmp Φ (f t), (continuous_wCmp Φ _ _).comp f.continuous⟩ :
          C(Tk Δ, WPt (ContArrowFunctor.id B) P.unop.len Δ.unop.len))
      naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

theorem cmpY_wY : cmpY Φ ≫ wY (ContArrowFunctor.id B) = wY Φ := rfl

theorem cmpY_vY : cmpY Φ ≫ vY (ContArrowFunctor.id B) = vY Φ ≫ sAMap Φ := rfl

end StableAdams.ConnectiveComplexKTheory.HomologicalFibre
