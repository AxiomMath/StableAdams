module

public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.FibrantReplacement.Stage
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.GCD
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Basic

@[expose] public section

/-!
# The countable free Kan-filling functor

`T_0 X = X`, `T_{r+1} X = St (T_r X)` (attach a simplex along every horn of `T_r X`), and `T X = colim_r T_r X`,
with `u_X : X → T X` the colimit inclusion. Each stage inclusion lifts against every Kan fibration, hence so does
their sequential composite: `u_X` is an anodyne extension and a monomorphism. A horn in `T X` factors through a
finite stage (horns are finite), and its attached simplex at the next stage fills it: `T X` is Kan.
-/

open CategoryTheory Limits Simplicial Opposite MorphismProperty HomotopicalAlgebra

namespace StableAdams.SectionedFibrationClassification

universe u

namespace KanFill

open SSet SSet.modelCategoryQuillen

section Lift

variable {Y E S : SSet.{u}} (p : E ⟶ S) (hp : J.rlp p) {u' : Y ⟶ E} {v : St Y ⟶ S}
  (sq : CommSq u' (incl Y) p v)

include sq in
lemma horn_sq (l : Lab Y) : CommSq (l.a ≫ u') (horn.{u} (l.n + 1) l.i).ι p (fill l ≫ v) :=
  ⟨by rw [Category.assoc, sq.w, ← Category.assoc, ← ι_fill, Category.assoc]⟩

/-- The chosen filler of a labelled horn. -/
noncomputable def σ (l : Lab Y) : (Δ[l.n + 1] : SSet.{u}) ⟶ E :=
  have := hp _ (horn_ι_mem_J (l.n + 1) l.i)
  (horn_sq p sq l).lift

include hp in
lemma σ_fac_left (l : Lab Y) : (horn.{u} (l.n + 1) l.i).ι ≫ σ p hp sq l = l.a ≫ u' := by
  have := hp _ (horn_ι_mem_J (l.n + 1) l.i)
  exact (horn_sq p sq l).fac_left

include hp in
lemma σ_fac_right (l : Lab Y) : σ p hp sq l ≫ p = fill l ≫ v := by
  have := hp _ (horn_ι_mem_J (l.n + 1) l.i)
  exact (horn_sq p sq l).fac_right

include hp sq in
/-- The lift on stage simplices. -/
noncomputable def liftFun (U : SimplexCategoryᵒᵖ) : (St Y).obj U → E.obj U :=
  Sum.elim (u'.app U) (fun x => (σ p hp sq x.1).app U x.2.1)

include hp sq in
lemma liftFun_val (l : Lab Y) {U : SimplexCategoryᵒᵖ} (s : (Δ[l.n + 1] : SSet.{u}).obj U) :
    liftFun p hp sq U (val l s) = (σ p hp sq l).app U s := by
  by_cases h : s ∈ (horn.{u} (l.n + 1) l.i).obj U
  · rw [val_of_mem l h]
    exact (congrArg (fun φ => φ.app U ⟨s, h⟩) (σ_fac_left p hp sq l)).symm
  · rw [val_of_not_mem l h]
    rfl

include hp sq in
/-- The lift `St Y → E`. -/
noncomputable def liftMap : St Y ⟶ E where
  app U := ↾(liftFun p hp sq U)
  naturality U V θ := by
    ext (y | ⟨l, t, ht⟩)
    · exact NatTrans.naturality_apply u' θ y
    · change liftFun p hp sq V (val l ((Δ[l.n + 1] : SSet.{u}).map θ t)) = E.map θ ((σ p hp sq l).app U t)
      rw [liftFun_val]
      exact NatTrans.naturality_apply (σ p hp sq l) θ t

include hp sq in
lemma incl_hasLift : sq.HasLift :=
  ⟨⟨{ l := liftMap p hp sq
      fac_left := NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun y => rfl)
      fac_right := by
        refine NatTrans.ext (funext fun U => ?_)
        ext (y | ⟨l, t, ht⟩)
        · exact congrArg (fun φ => φ.app U y) sq.w
        · change p.app U ((σ p hp sq l).app U t) = v.app U (Sum.inr ⟨l, t, ht⟩)
          rw [← val_of_not_mem l ht]
          exact congrArg (fun φ => φ.app U t) (σ_fac_right p hp sq l) }⟩⟩

end Lift

/-- **Each stage inclusion is anodyne.** -/
lemma incl_anodyne (Y : SSet.{u}) : anodyneExtensions (incl Y) := fun _ _ p hp =>
  ⟨fun sq => incl_hasLift p ((modelCategoryQuillen.fibration_iff p).1 ((HomotopicalAlgebra.fibration_iff p).2 hp)) sq⟩

/-! ### The tower and its colimit -/

/-- `T_r` as a functor. -/
noncomputable def towerF (r : ℕ) : SSet.{u} ⥤ SSet.{u} :=
  Nat.rec (𝟭 _) (fun _ F => F ⋙ stage) r

/-- The tower `T_0 → T_1 → ⋯`. -/
noncomputable def tower : ℕ ⥤ (SSet.{u} ⥤ SSet.{u}) :=
  Functor.ofSequence (X := towerF.{u}) (fun r => Functor.whiskerLeft (towerF.{u} r) stageι)

/-- **The free Kan-filling functor** `T = colim_r T_r`. -/
noncomputable def T : SSet.{u} ⥤ SSet.{u} := colimit tower.{u}

/-- **The natural map** `u : X → T X`. -/
noncomputable def uT : 𝟭 SSet.{u} ⟶ T := colimit.ι tower.{u} 0

/-- The evaluated tower at `X`. -/
noncomputable abbrev towerAt (X : SSet.{u}) : ℕ ⥤ SSet.{u} := tower.{u} ⋙ (evaluation _ _).obj X

/-- The colimit cocone at `X`. -/
noncomputable def coconeAt (X : SSet.{u}) : Cocone (towerAt X) :=
  ((evaluation _ _).obj X).mapCocone (colimit.cocone tower.{u})

noncomputable def coconeAt_isColimit (X : SSet.{u}) : IsColimit (coconeAt X) :=
  isColimitOfPreserves ((evaluation _ _).obj X) (colimit.isColimit tower.{u})

lemma towerAt_map_succ (X : SSet.{u}) (r : ℕ) (h : r ≤ r + 1) :
    (towerAt X).map (homOfLE h) = incl ((towerF r).obj X) := by
  change (tower.{u}.map (homOfLE h)).app X = _
  have := Functor.ofSequence_map_homOfLE_succ (X := towerF.{u})
    (fun r => Functor.whiskerLeft (towerF.{u} r) stageι) r
  exact congrArg (fun φ => φ.app X) this

/-- The transfinite-composition presentation of `u_X`. -/
noncomputable def uT_tc (X : SSet.{u}) : anodyneExtensions.{u}.TransfiniteCompositionOfShape ℕ (uT.app X) where
  F := towerAt X
  isoBot := Iso.refl _
  incl := (coconeAt X).ι
  isColimit := coconeAt_isColimit X
  fac := Category.id_comp _
  map_mem r _ := by
    have e : (towerAt X).map (homOfLE (Order.le_succ r)) = incl ((towerF r).obj X) :=
      towerAt_map_succ X r _
    exact e ▸ incl_anodyne _

instance : anodyneExtensions.{u}.IsStableUnderTransfiniteCompositionOfShape ℕ := by
  unfold anodyneExtensions
  infer_instance

/-- **`u_X` is an anodyne extension.** -/
theorem uT_anodyne (X : SSet.{u}) : anodyneExtensions (uT.app X) :=
  anodyneExtensions.transfiniteCompositionsOfShape_le ℕ _ ⟨uT_tc X⟩

/-- **`u_X` is a monomorphism.** -/
instance uT_mono (X : SSet.{u}) : Mono (uT.app X) :=
  StableAdams.GammaSpaceHomotopyTheory.KanQuillen.anodyneExtensions_le_monomorphisms _ (uT_anodyne X)

instance (K : SSet.{u}) [K.Finite] : PreservesColimitsOfShape ℕ (coyoneda.obj (op K)) :=
  preservesColimitsOfShape_of_equiv (ULift.orderIso.{u} (α := ℕ)).equivalence _

/-- A map from a finite simplicial set to a sequential colimit factors through a stage. -/
lemma exists_stage {K : SSet.{u}} [K.Finite] {D : ℕ ⥤ SSet.{u}} {c : Cocone D} (hc : IsColimit c) (f : K ⟶ c.pt) :
    ∃ (r : ℕ) (g : K ⟶ D.obj r), g ≫ c.ι.app r = f :=
  Types.jointly_surjective_of_isColimit (isColimitOfPreserves (coyoneda.obj (op K)) hc) f

/-- **`T X` is a Kan complex.** -/
instance T_kan (Z : SSet.{u}) : KanComplex (T.obj Z) := by
  rw [KanComplex, isFibrant_iff, modelCategoryQuillen.fibration_iff]
  intro _ _ j hj
  simp only [J, iSup_iff] at hj
  obtain ⟨m, ⟨k⟩⟩ := hj
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨r, a', ha'⟩ := exists_stage (coconeAt_isColimit Z)
    (show (Λ[m + 1, k] : SSet.{u}) ⟶ (coconeAt Z).pt from a)
  let l : Lab ((towerF r).obj Z) := ⟨m, k, a'⟩
  have hw : (coconeAt Z).ι.app r = incl ((towerF r).obj Z) ≫ (coconeAt Z).ι.app (r + 1) := by
    rw [← towerAt_map_succ Z r (Nat.le_add_right r 1)]
    exact ((coconeAt Z).w (homOfLE (Nat.le_add_right r 1))).symm
  exact ⟨⟨{ l := fill l ≫ (coconeAt Z).ι.app (r + 1)
            fac_left := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (coconeAt Z).ι.app (r + 1)) (ι_fill l)).trans
              ((Category.assoc _ _ _).trans ((congrArg (a' ≫ ·) hw.symm).trans ha')))
            fac_right := terminal.hom_ext _ _ }⟩⟩

end KanFill

end StableAdams.SectionedFibrationClassification

namespace StableAdams.SectionedFibrationClassification

universe u

namespace KanFill

open SSet SSet.modelCategoryQuillen

section Desc

variable {Y Z : SSet.{u}} (g : Y ⟶ Z) (h : ∀ l : Lab Y, (Δ[l.n + 1] : SSet.{u}) ⟶ Z)
  (hw : ∀ l, (horn.{u} (l.n + 1) l.i).ι ≫ h l = l.a ≫ g)

/-- The map out of a stage determined by its values on old simplices and attached simplices. -/
noncomputable def descFun (U : SimplexCategoryᵒᵖ) : (St Y).obj U → Z.obj U :=
  Sum.elim (g.app U) (fun x => (h x.1).app U x.2.1)

include hw in
lemma descFun_val (l : Lab Y) {U : SimplexCategoryᵒᵖ} (s : (Δ[l.n + 1] : SSet.{u}).obj U) :
    descFun g h U (val l s) = (h l).app U s := by
  by_cases hs : s ∈ (horn.{u} (l.n + 1) l.i).obj U
  · rw [val_of_mem l hs]
    exact (congrArg (fun φ => φ.app U ⟨s, hs⟩) (hw l)).symm
  · rw [val_of_not_mem l hs]
    rfl

include hw in
/-- **The stage attaches a simplex along every labelled horn** (the universal property of the pushout of the
coproduct of all labelled horns along their labels). -/
lemma stage_universal : ∃! k : St Y ⟶ Z, incl Y ≫ k = g ∧ ∀ l, fill l ≫ k = h l := by
  refine ⟨{ app := fun U => ↾(descFun g h U)
            naturality := fun U V θ => by
              ext (y | ⟨l, t, ht⟩)
              · exact NatTrans.naturality_apply g θ y
              · change descFun g h V (val l ((Δ[l.n + 1] : SSet.{u}).map θ t)) = Z.map θ ((h l).app U t)
                rw [descFun_val g h hw]
                exact NatTrans.naturality_apply (h l) θ t },
    ⟨NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun y => rfl),
      fun l => NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun s => descFun_val g h hw l s)⟩, ?_⟩
  rintro k ⟨hk₁, hk₂⟩
  refine NatTrans.ext (funext fun U => ?_)
  ext (y | ⟨l, t, ht⟩)
  · exact congrArg (fun φ => φ.app U y) hk₁
  · change k.app U (Sum.inr ⟨l, t, ht⟩) = (h l).app U t
    rw [← val_of_not_mem l ht]
    exact congrArg (fun φ => φ.app U t) (hk₂ l)

end Desc

/-- The attached simplices are compatible with maps: `St f` sends the simplex of `a` to that of `f ∘ a`. -/
lemma fill_stF {Y Y' : SSet.{u}} (f : Y ⟶ Y') (l : Lab Y) : fill l ≫ stF f = fill (l.map f) := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun s => ?_)
  change (stF f).app U (val l s) = val (l.map f) s
  by_cases hs : s ∈ (horn.{u} (l.n + 1) l.i).obj U
  · rw [val_of_mem l hs, val_of_mem (l.map f) hs]
    rfl
  · rw [val_of_not_mem l hs, val_of_not_mem (l.map f) hs]
    rfl

/-- **Every label is retained as a distinct cell**: the top simplex of the attached simplex of `l` is the new
simplex `(l, 1)`, even when the horn `l` is already fillable. -/
lemma fill_top {Y : SSet.{u}} (l : Lab Y) :
    ∃ h : stdSimplex.objEquiv.symm (𝟙 ⦋l.n + 1⦌) ∉ (horn.{u} (l.n + 1) l.i).obj (op ⦋l.n + 1⦌),
      (fill l).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋l.n + 1⦌)) = Sum.inr ⟨l, _, h⟩ :=
  ⟨objEquiv_symm_notMem_horn_of_isIso _ _, val_of_not_mem l _⟩

end KanFill

end StableAdams.SectionedFibrationClassification
