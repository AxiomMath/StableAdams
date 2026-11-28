module

public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Tower.TruncatedLift
public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.TensorLatching
public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Tower.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.Lifting
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fibre square of the Tot tower

For a cosimplicial simplicial set `Z` and `n : ℕ`, the passage from the families on `Δ_{<n}` to
those on `Δ_{≤ n}` is a pullback of simplicial sets (Bousfield–Kan X.6, Goerss–Jardine VII.5):

```
Tot_{≤n} Z ──────────────→ Map(Δ[n], Z^n)
    │                            │ (restrict to ∂Δ[n], compose with m : Z^n → M^n Z)
    ↓                            ↓
Tot_{<n} Z ──(ℓ, m)──→ Map(∂Δ[n], Z^n) × Map(Δ[n], M^n Z)
```

Here `Map(A, Y)` (`mapS A Y`) has `r`-simplices `Δ[r] ⊗ A ⟶ Y`; `M^n Z = matchF reedy Z ⦋n⦌` is the
Reedy matching object, `m = matchMap reedy Z ⦋n⦌`; the bottom map sends a family `w` on
`Δ_{<n}` to its latching part `Δ[r] ⊗ ∂Δ[n] ≅ L_n(Δ[r] ⊗ Δ[•]) → L_n Z → Z^n` (using
`latchTensorIso`, i.e. that `∂Δ[n]` is the latching object of `Δ[•]`) and its matching part
`Δ[r] ⊗ Δ[n] → M_n(Δ[r] ⊗ Δ[•]) → M^n Z`. No fibrancy is needed (`totStage_isPullback`).
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness

open StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.BKCoefficient StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization
  StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.SimplexReedy SSet

/-- The mapping space `Map(A, Y)`: `r`-simplices are maps `Δ[r] ⊗ A ⟶ Y`. -/
def mapS (A Y : SSet.{u}) : SSet.{u} where
  obj r := SSet.stdSimplex.obj r.unop ⊗ A ⟶ Y
  map f := TypeCat.ofHom fun y => (SSet.stdSimplex.map f.unop ▷ A) ≫ y
  map_id r := TypeCat.homEquiv.injective <| funext fun y => by
    change SSet.stdSimplex.map (𝟙 r.unop) ▷ A ≫ y = y
    rw [CategoryTheory.Functor.map_id, id_whiskerRight, Category.id_comp]
  map_comp f g := TypeCat.homEquiv.injective <| funext fun y => by
    change SSet.stdSimplex.map (g.unop ≫ f.unop) ▷ A ≫ y =
      SSet.stdSimplex.map g.unop ▷ A ≫ SSet.stdSimplex.map f.unop ▷ A ≫ y
    rw [CategoryTheory.Functor.map_comp, comp_whiskerRight, Category.assoc]

lemma mapS_map (A Y : SSet.{u}) {r r' : SimplexCategoryᵒᵖ} (f : r ⟶ r') (y : (mapS A Y).obj r) :
    (mapS A Y).map f y = (SSet.stdSimplex.map f.unop ▷ A) ≫ (y : _ ⟶ Y) := rfl

variable (Z : CosimplicialObject SSet.{u}) (n : ℕ)

lemma deg_eq : reedy.deg ⦋n⦌ = n := rfl

/-- The matching object `M^n Z` (definitionally `matchF reedy Z ⦋n⦌`). -/
abbrev matchObj : SSet.{u} := matching reedy ((degLT n).ι ⋙ Z) (deg_eq n).le

lemma matchObj_eq : matchObj Z n = matchF reedy Z ⦋n⦌ := rfl

/-- `L_n(Δ[r] ⊗ Δ[•]) ≅ Δ[r] ⊗ ∂Δ[n]` (`latchTensorIso`), with the latching object written at
level `n`. -/
def latchIso (r : SimplexCategory) :
    latching reedy ((degLT n).ι ⋙ cyl.{u}.obj r) (deg_eq n).le ≅
      SSet.stdSimplex.{u}.obj r ⊗ (∂Δ[n] : SSet.{u}) :=
  latchTensorIso (SSet.stdSimplex.{u}.obj r) n

lemma latchIso_hom_latchMap (r : SimplexCategory) :
    (latchIso n r).hom ≫ SSet.stdSimplex.{u}.obj r ◁ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι =
      latchMapAt reedy (cyl.{u}.obj r) (deg_eq n).le :=
  latchTensorIso_hom_latchMap _ n

lemma latchingMap_latchIso {r r' : SimplexCategory} (f : r' ⟶ r) :
    latchingMap reedy (Functor.whiskerLeft (degLT n).ι (cyl.{u}.map f)) (deg_eq n).le ≫
        (latchIso n r).hom =
      (latchIso n r').hom ≫ SSet.stdSimplex.{u}.map f ▷ (∂Δ[n] : SSet.{u}) :=
  latchFMap_latchTensorIso (SSet.stdSimplex.{u}.map f) n

/-- The latching part `Δ[r] ⊗ ∂Δ[n] ⟶ Z^n` of a family on `Δ_{<n}`. -/
def latchPart {r : SimplexCategory} (w : (degLT n).ι ⋙ cyl.{u}.obj r ⟶ (degLT n).ι ⋙ Z) :
    SSet.stdSimplex.{u}.obj r ⊗ (∂Δ[n] : SSet.{u}) ⟶ Z.obj ⦋n⦌ :=
  (latchIso n r).inv ≫ latchingMap reedy w (deg_eq n).le ≫ latchMapAt reedy Z (deg_eq n).le

/-- The matching part `Δ[r] ⊗ Δ[n] ⟶ M^n Z` of a family on `Δ_{<n}`. -/
def matchPart {r : SimplexCategory} (w : (degLT n).ι ⋙ cyl.{u}.obj r ⟶ (degLT n).ι ⋙ Z) :
    (cyl.{u}.obj r).obj ⦋n⦌ ⟶ matchObj Z n :=
  matchMapAt reedy (cyl.{u}.obj r) (deg_eq n).le ≫ matchingMap reedy w (deg_eq n).le

lemma latchPart_naturality {r r' : SimplexCategory} (f : r' ⟶ r)
    (w : (degLT n).ι ⋙ cyl.{u}.obj r ⟶ (degLT n).ι ⋙ Z) :
    latchPart Z n (Functor.whiskerLeft (degLT n).ι (cyl.{u}.map f) ≫ w) =
      (SSet.stdSimplex.{u}.map f ▷ (∂Δ[n] : SSet.{u})) ≫ latchPart Z n w := by
  have e' : (latchIso n r').inv ≫
      latchingMap reedy (Functor.whiskerLeft (degLT n).ι (cyl.{u}.map f)) (deg_eq n).le =
      (SSet.stdSimplex.{u}.map f ▷ (∂Δ[n] : SSet.{u})) ≫ (latchIso n r).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact latchingMap_latchIso n f
  unfold latchPart
  rw [latchingMap_comp, Category.assoc, reassoc_of% e']

lemma matchPart_naturality {r r' : SimplexCategory} (f : r' ⟶ r)
    (w : (degLT n).ι ⋙ cyl.{u}.obj r ⟶ (degLT n).ι ⋙ Z) :
    matchPart Z n (Functor.whiskerLeft (degLT n).ι (cyl.{u}.map f) ≫ w) =
      (cyl.{u}.map f).app ⦋n⦌ ≫ matchPart Z n w := by
  unfold matchPart
  rw [matchingMap_comp, ← Category.assoc, ← matchMapAt_comm reedy (cyl.{u}.map f) (deg_eq n).le,
    Category.assoc]

/-- The top map `Tot_{≤n} Z ⟶ Map(Δ[n], Z^n)`: the component at `[n]`. -/
def totStageTop : (TotP (degLE n)).obj Z ⟶ mapS Δ[n] (Z.obj ⦋n⦌) where
  app r := TypeCat.ofHom fun z =>
    ((z : (degLE n).ι ⋙ cyl.{u}.obj r.unop ⟶ (degLE n).ι ⋙ Z).app ⟨⦋n⦌, (deg_eq n).le⟩ :
      _ ⊗ Δ[n] ⟶ _)
  naturality _ _ _ := rfl

/-- The right map `Map(Δ[n], Z^n) ⟶ Map(∂Δ[n], Z^n) × Map(Δ[n], M^n Z)`. -/
def totStageRight : mapS Δ[n] (Z.obj ⦋n⦌) ⟶
    mapS (∂Δ[n] : SSet.{u}) (Z.obj ⦋n⦌) ⊗ mapS Δ[n] (matchObj Z n) where
  app r := TypeCat.ofHom fun y =>
    ((SSet.stdSimplex.{u}.obj r.unop ◁ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι) ≫
        (y : SSet.stdSimplex.{u}.obj r.unop ⊗ Δ[n] ⟶ _),
      (y : SSet.stdSimplex.{u}.obj r.unop ⊗ Δ[n] ⟶ _) ≫ matchMapAt reedy Z (deg_eq n).le)
  naturality r r' f := by
    refine TypeCat.homEquiv.injective (funext fun y => Prod.ext ?_ ?_)
    · change SSet.stdSimplex.{u}.obj r'.unop ◁ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫
          SSet.stdSimplex.{u}.map f.unop ▷ Δ[n] ≫
            (y : SSet.stdSimplex.{u}.obj r.unop ⊗ Δ[n] ⟶ _) =
        SSet.stdSimplex.{u}.map f.unop ▷ _ ≫
          SSet.stdSimplex.{u}.obj r.unop ◁ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫
            (y : SSet.stdSimplex.{u}.obj r.unop ⊗ Δ[n] ⟶ _)
      exact whisker_exchange_assoc _ _ _
    · exact Category.assoc _ _ _

/-- The bottom map `Tot_{<n} Z ⟶ Map(∂Δ[n], Z^n) × Map(Δ[n], M^n Z)`. -/
def totStageBot : (TotP (degLT n)).obj Z ⟶
    mapS (∂Δ[n] : SSet.{u}) (Z.obj ⦋n⦌) ⊗ mapS Δ[n] (matchObj Z n) where
  app _ := TypeCat.ofHom fun w => (latchPart Z n w, matchPart Z n w)
  naturality _ _ f := TypeCat.homEquiv.injective (funext fun w =>
    Prod.ext (latchPart_naturality Z n f.unop w) (matchPart_naturality Z n f.unop w))

lemma latchPart_lower {r : SimplexCategory}
    (z : (degLE n).ι ⋙ cyl.{u}.obj r ⟶ (degLE n).ι ⋙ Z) :
    latchPart Z n (TruncReedy.lower z) =
      SSet.stdSimplex.{u}.obj r ◁ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫
        z.app ⟨⦋n⦌, (deg_eq n).le⟩ := by
  have h := TruncReedy.latchMapAt_truncComm reedy (n := n) z (x := ⦋n⦌) (deg_eq n)
  unfold latchPart
  rw [Iso.inv_comp_eq, ← h, ← latchIso_hom_latchMap]
  exact Category.assoc _ _ _

lemma matchPart_lower {r : SimplexCategory}
    (z : (degLE n).ι ⋙ cyl.{u}.obj r ⟶ (degLE n).ι ⋙ Z) :
    matchPart Z n (TruncReedy.lower z) =
      z.app ⟨⦋n⦌, (deg_eq n).le⟩ ≫ matchMapAt reedy Z (deg_eq n).le :=
  (TruncReedy.matchMapAt_truncComm reedy (n := n) z (x := ⦋n⦌) (deg_eq n)).symm

lemma totStage_w :
    totStageTop Z n ≫ totStageRight Z n =
      (totPRestr (degLT_le_degLE n)).app Z ≫ totStageBot Z n :=
  NatTrans.ext (funext fun _ => TypeCat.homEquiv.injective (funext fun z =>
    Prod.ext (latchPart_lower Z n z).symm (matchPart_lower Z n z).symm))

/-! ### The pullback property -/

lemma eq_top (x : {x : SimplexCategory // reedy.deg x = n}) : x.1 = ⦋n⦌ := by
  obtain ⟨⟨k⟩, hk⟩ := x
  change k = n at hk
  subst hk
  rfl

/-- The components at the objects of degree `n`, transported from `[n]`. -/
def topComps {r : SimplexCategory} (y : (cyl.{u}.obj r).obj ⦋n⦌ ⟶ Z.obj ⦋n⦌)
    (x : {x : SimplexCategory // reedy.deg x = n}) :
    ((degLE n).ι ⋙ cyl.{u}.obj r).obj ⟨x.1, x.2.le⟩ ⟶ ((degLE n).ι ⋙ Z).obj ⟨x.1, x.2.le⟩ :=
  eqToHom (congrArg (cyl.{u}.obj r).obj (eq_top n x)) ≫ y ≫
    eqToHom (congrArg Z.obj (eq_top n x)).symm

lemma topComps_top {r : SimplexCategory} (y : (cyl.{u}.obj r).obj ⦋n⦌ ⟶ Z.obj ⦋n⦌) :
    topComps Z n y ⟨⦋n⦌, deg_eq n⟩ = y := by
  unfold topComps
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

lemma topComps_compatible {r : SimplexCategory}
    (y : SSet.stdSimplex.{u}.obj r ⊗ Δ[n] ⟶ Z.obj ⦋n⦌)
    (w : (degLT n).ι ⋙ cyl.{u}.obj r ⟶ (degLT n).ι ⋙ Z)
    (h₁ : SSet.stdSimplex.{u}.obj r ◁ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ y =
      latchPart Z n w)
    (h₂ : y ≫ matchMapAt reedy Z (deg_eq n).le = matchPart Z n w) :
    Compatible (G := (degLE n).ι ⋙ cyl.{u}.obj r) (G' := (degLE n).ι ⋙ Z) w
      (topComps Z n y) := by
  rintro ⟨⟨k⟩, hk⟩
  change k = n at hk
  subst hk
  rw [extℓ_restr, extℓ_restr, extm_restr, extm_restr]
  erw [topComps_top]
  refine ⟨?_, h₂⟩
  rw [← latchIso_hom_latchMap]
  refine (Category.assoc _ _ _).trans ?_
  erw [h₁]
  exact Iso.hom_inv_id_assoc _ _

/-- **The fibre square of the Tot tower is a pullback, levelwise.** -/
lemma totStage_isPullback_app (r : SimplexCategoryᵒᵖ) :
    IsPullback ((totStageTop Z n).app r) (((totPRestr (degLT_le_degLE n)).app Z).app r)
      ((totStageRight Z n).app r) ((totStageBot Z n).app r) := by
  rw [Types.isPullback_iff]
  refine ⟨NatTrans.congr_app (totStage_w Z n) r, ?_, ?_⟩
  · rintro z₁ z₂ ⟨ht, hl⟩
    change (z₁ : (degLE n).ι ⋙ cyl.{u}.obj r.unop ⟶ _).app ⟨⦋n⦌, (deg_eq n).le⟩ =
      (z₂ : (degLE n).ι ⋙ cyl.{u}.obj r.unop ⟶ _).app ⟨⦋n⦌, (deg_eq n).le⟩ at ht
    change resP (degLT_le_degLE n) (z₁ : (degLE n).ι ⋙ cyl.{u}.obj r.unop ⟶ _) =
      resP (degLT_le_degLE n) (z₂ : (degLE n).ι ⋙ cyl.{u}.obj r.unop ⟶ _) at hl
    refine NatTrans.ext (funext fun y => ?_)
    by_cases hy : reedy.deg y.obj < n
    · exact NatTrans.congr_app hl ⟨y.obj, hy⟩
    · obtain ⟨⟨k⟩, hk⟩ := y
      change k ≤ n at hk
      change ¬ k < n at hy
      obtain rfl : k = n := by omega
      exact ht
  · intro y w h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change SSet.stdSimplex.{u}.obj r.unop ◁ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫
      (y : SSet.stdSimplex.{u}.obj r.unop ⊗ Δ[n] ⟶ _) = latchPart Z n w at h₁
    change (y : SSet.stdSimplex.{u}.obj r.unop ⊗ Δ[n] ⟶ _) ≫ matchMapAt reedy Z (deg_eq n).le =
      matchPart Z n w at h₂
    let y' : (cyl.{u}.obj r.unop).obj ⦋n⦌ ⟶ Z.obj ⦋n⦌ := y
    let w' : ObjectProperty.ιOfLE (Reedy.lt_le reedy n) ⋙ (degLE n).ι ⋙ cyl.{u}.obj r.unop ⟶
        ObjectProperty.ιOfLE (Reedy.lt_le reedy n) ⋙ (degLE n).ι ⋙ Z := w
    let z := TransGlue.trans (G := (degLE n).ι ⋙ cyl.{u}.obj r.unop) (G' := (degLE n).ι ⋙ Z) w'
      (topComps Z n y') (topComps_compatible Z n y' w h₁ h₂)
    refine ⟨z, ?_, ?_⟩
    · exact (TransGlue.app_eq (G := (degLE n).ι ⋙ cyl.{u}.obj r.unop) (G' := (degLE n).ι ⋙ Z)
        w' (topComps Z n y') ⟨⦋n⦌, (deg_eq n).le⟩ (deg_eq n)).trans (topComps_top Z n y')
    · change resP (degLT_le_degLE n) z = w
      exact NatTrans.ext (funext fun y'' =>
        TransGlue.app_lt (G := (degLE n).ι ⋙ cyl.{u}.obj r.unop) (G' := (degLE n).ι ⋙ Z)
          w' (topComps Z n y') ⟨y''.obj, _⟩ y''.property)

/-- **The fibre square of the Tot tower** (Bousfield–Kan X.6): `Tot_{≤ n} Z` is the pullback of
`Map(Δ[n], Z^n) ⟶ Map(∂Δ[n], Z^n) × Map(Δ[n], M^n Z)` along the latching/matching map of
`Tot_{< n} Z`. -/
theorem totStage_isPullback :
    IsPullback (totStageTop Z n) ((totPRestr (degLT_le_degLE n)).app Z) (totStageRight Z n)
      (totStageBot Z n) where
  w := totStage_w Z n
  isLimit' := ⟨evaluationJointlyReflectsLimits _ fun r =>
    (isLimitMapConePullbackConeEquiv _ _).2 (totStage_isPullback_app Z n r).isLimit⟩

end StableAdams.ArithmeticFractureSquare.BKCompleteness
