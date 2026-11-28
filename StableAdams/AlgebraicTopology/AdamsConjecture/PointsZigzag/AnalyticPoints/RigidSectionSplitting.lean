module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.AnalyticPoints.ActionNerve
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.MayCoordinates.Arrow
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The analytic rigid sections in coordinates: action and operators

In coordinates `O_{J,S}(ℂ) ≅ ∏_k X_{J t_k}(ℂ) × H_J(ℂ)` the action of `K_J(ℂ) ≅ ∏_t N_{J t}(ℂ) × H_J(ℂ)` is
factorwise (`oisPtHomeo_act`, `oisPtHomeo_natural`), so the analytic rigid nerve space splits as
`anSplitIso : rigN fixedSN J S ⋙ ptFunctor ≅ topProd (topDiag (anSphAct J S)) (topDiag (anRegAct J))`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 4000000

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- **In coordinates the analytic action of `K_J` on `O_{J,S}` is `(x_k, c)(g, h) = (x_k g_{t_k}, c h)`**, for every
support `S` (`oiPtHomeo_actOI` treats `S = univ`). -/
theorem oisPtHomeo_act (s : SimplexCategoryᵒᵖ) (o : Pt (fixedSN.OIS J s S).hom) (g : Pt (fixedSN.KI J).hom) :
    oisPtHomeo J S s ((anActData J S s).act o g) =
      (fun k => actAn ((oisPtHomeo J S s o).1 k) ((kiPt J g).1 (sEnum S k)),
        fun k => (oisPtHomeo J S s o).2 k * (kiPt J g).2 k) := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · apply (ptE _).injective
    simp only [oisPtHomeo_fst, kiPt_fst, actAn, ptE_symm_apply]
    change lift (ptE _ o) (ptE _ g) ≫ fixedSN.actMap J s S ≫ fixedSN.xc J s S k = _
    rw [actMap_xc]
  · change (oisPtHomeo J S s ((anActData J S s).act o g)).2 k = (oisPtHomeo J S s o).2 k * (kiPt J g).2 k
    apply (ptE _).injective
    rw [oisPtHomeo_snd, oisPtHomeo_snd, kiPt_snd, ptE_mul, ptE_symm_apply, ptE_symm_apply, ptE_symm_apply]
    change lift (ptE _ o) (ptE _ g) ≫ fixedSN.actMap J s S ≫ fixedSN.cc J s S ≫ finπ _ k = _
    rw [actMap_cc_assoc, mul_finπ, Category.assoc, Category.assoc]

/-- **In coordinates the simplicial operators act on the singleton coordinates and fix the comparison coordinates.** -/
theorem oisPtHomeo_natural {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') (x : Pt (fixedSN.OIS J s S).hom) :
    oisPtHomeo J S s' ((anSO (OIsimp fixedSN J S)).map α x) =
      (fun k => opAn α ((oisPtHomeo J S s x).1 k), (oisPtHomeo J S s x).2) := by
  have hmap : ptE _ ((anSO (OIsimp fixedSN J S)).map α x : Pt (fixedSN.OIS J s' S).hom) =
      ptE _ x ≫ fixedSN.OISmap J S α := rfl
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · refine (oisPtHomeo_fst J S s' _ k).trans ?_
    change _ = opAn α ((oisPtHomeo J S s x).1 k)
    rw [oisPtHomeo_fst, opAn, ptE_symm_apply]
    congr 1
    refine (congrArg (fun f => f ≫ fixedSN.xc J s' S k) hmap).trans ?_
    simp only [Category.assoc, OISmap_xc]
  · refine (oisPtHomeo_snd J S s' _ k).trans ((congrArg (ptE _).symm ?_).trans (oisPtHomeo_snd J S s x k).symm)
    refine (congrArg (fun f => f ≫ fixedSN.cc J s' S ≫ finπ _ k) hmap).trans ?_
    simp only [Category.assoc, OISmap_cc_assoc]

section genericSph

variable {P : GradedPermCat (Over SpecC)} {m : ℕ} (I : Fin m → ℕ) (R : Finset (Fin m))

lemma opAn_id {i : ℕ} {s : SimplexCategoryᵒᵖ} (x : P.XP i s) : opAn (𝟙 s) x = x := by
  apply (ptE _).injective
  rw [opAn, ptE_symm_apply, CategoryTheory.Functor.map_id, Category.comp_id]

lemma opAn_comp {i : ℕ} {s s' s'' : SimplexCategoryᵒᵖ} (α : s ⟶ s') (β : s' ⟶ s'') (x : P.XP i s) :
    opAn (α ≫ β) x = opAn β (opAn α x) := by
  apply (ptE _).injective
  rw [opAn, opAn, opAn]
  simp only [ptE_symm_apply, CategoryTheory.Functor.map_comp, Category.assoc]

lemma continuous_opAn' {i : ℕ} {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') : Continuous (opAn (P := P) (i := i) α) :=
  ((anSO (P.X i)).map α).hom.continuous

variable (P) in
/-- The analytic sphere coordinates over the support, as a simplicial space. -/
def anSphXG : SimplexCategoryᵒᵖ ⥤ TopCat.{0} where
  obj s := TopCat.of (∀ k : Fin R.card, P.XP (I (sEnum R k)) s)
  map α := TopCat.ofHom ⟨fun v k => opAn α (v k), continuous_pi fun k => (continuous_opAn' α).comp (continuous_apply k)⟩
  map_id s := ConcreteCategory.hom_ext _ _ fun v => by
    show (fun k => opAn (𝟙 s) (v k)) = v
    exact funext fun k => opAn_id (v k)
  map_comp α β := ConcreteCategory.hom_ext _ _ fun v => by
    show (fun k => opAn (α ≫ β) (v k)) = fun k => opAn β (opAn α (v k))
    exact funext fun k => opAn_comp α β (v k)

variable (P) in
/-- The analytic action of `∏_t G_{I t}(ℂ)` on the sphere coordinates over the support, in one degree. -/
def anSphActDataG (s : SimplexCategoryᵒᵖ) :
    RightActData (∀ k : Fin R.card, P.XP (I (sEnum R k)) s) (∀ t, P.GP (I t)) where
  act v g k := actAn (v k) (g (sEnum R k))
  act_one v := funext fun k => actAn_one (v k)
  act_mul v g h := funext fun k => (actAn_mul (v k) (g (sEnum R k)) (h (sEnum R k))).symm

lemma continuous_actAn' (s : SimplexCategoryᵒᵖ) (i : ℕ) :
    Continuous fun p : P.XP i s × P.GP i => actAn (P := P) p.1 p.2 :=
  continuous_actAn (P := P) i s

lemma continuous_sphPair (s : SimplexCategoryᵒᵖ) (k : Fin R.card) :
    Continuous fun p : (∀ k : Fin R.card, P.XP (I (sEnum R k)) s) × (∀ t, P.GP (I t)) =>
      ((p.1 k, p.2 (sEnum R k)) : P.XP (I (sEnum R k)) s × P.GP (I (sEnum R k))) :=
  ((continuous_apply k).comp continuous_fst).prodMk ((continuous_apply (sEnum R k)).comp continuous_snd)

lemma continuous_sphCoord (s : SimplexCategoryᵒᵖ) (k : Fin R.card) :
    Continuous fun p : (∀ k : Fin R.card, P.XP (I (sEnum R k)) s) × (∀ t, P.GP (I t)) =>
      actAn (P := P) (p.1 k) (p.2 (sEnum R k)) := by
  have h : Continuous ((fun q : P.XP (I (sEnum R k)) s × P.GP (I (sEnum R k)) => actAn (P := P) q.1 q.2) ∘
      (fun p : (∀ k : Fin R.card, P.XP (I (sEnum R k)) s) × (∀ t, P.GP (I t)) =>
        ((p.1 k, p.2 (sEnum R k)) : P.XP (I (sEnum R k)) s × P.GP (I (sEnum R k))))) :=
    (continuous_actAn' s (I (sEnum R k))).comp (continuous_sphPair I R s k)
  simpa only [Function.comp_def] using h

lemma continuous_sphAct (s : SimplexCategoryᵒᵖ) :
    Continuous fun p : (∀ k : Fin R.card, P.XP (I (sEnum R k)) s) × (∀ t, P.GP (I t)) =>
      (anSphActDataG P I R s).act p.1 p.2 :=
  continuous_pi fun k => continuous_sphCoord I R s k

variable (P) in
/-- **The analytic action of `∏_t G_{I t}(ℂ)` on the sphere coordinates over the support.** -/
def anSphActG : TopSimpAct (anSphXG P I R) (∀ t, P.GP (I t)) where
  D :=
    { act := fun s => anSphActDataG P I R s
      equivariant := fun α v g => by
        show (fun k => opAn α (actAn (v k) (g (sEnum R k)))) = fun k => actAn (opAn α (v k)) (g (sEnum R k))
        exact funext fun k => opAn_actAn α (v k) (g (sEnum R k)) }
  cont s := continuous_sphAct I R s

/-- The constant simplicial space on a topological space. -/
abbrev constTop (Y : Type) [TopologicalSpace Y] : SimplexCategoryᵒᵖ ⥤ TopCat.{0} where
  obj _ := TopCat.of Y
  map _ := 𝟙 _

/-- **The regular action of a topological group on itself**, constant in the simplicial direction. -/
def topRegAct (Hc : Type) [TopologicalSpace Hc] [Group Hc] [IsTopologicalGroup Hc] : TopSimpAct (constTop Hc) Hc where
  D :=
    { act := fun _ => regAct Hc
      equivariant := fun _ _ _ => rfl }
  cont _ := continuous_mul

end genericSph

/-- The analytic sphere-coordinate action of the `(S, N)` system. -/
abbrev anSphAct := anSphActG fixedSN J S

/-- The analytic regular comparison action of the `(S, N)` system. -/
abbrev anRegAct := topRegAct (KHsn J)

/-! ### The analytic factor actions -/


lemma kiPt_mul (g h : Pt (fixedSN.KI J).hom) : kiPt J (g * h) = kiPt J g * kiPt J h := by
  refine Prod.ext (funext fun t => ?_) (funext fun k => ?_)
  · apply (ptE _).injective
    change ptE _ ((kiPt J (g * h)).1 t) = ptE _ ((kiPt J g).1 t * (kiPt J h).1 t)
    rw [kiPt_fst, ptE_mul, kiPt_fst, kiPt_fst, ptE_symm_apply, ptE_symm_apply, ptE_symm_apply, ptHomEquiv_mul]
    exact MonObj.mul_comp _ _ _
  · apply (ptE _).injective
    change ptE _ ((kiPt J (g * h)).2 k) = ptE _ ((kiPt J g).2 k * (kiPt J h).2 k)
    rw [kiPt_snd, ptE_mul, kiPt_snd, kiPt_snd, ptE_symm_apply, ptE_symm_apply, ptE_symm_apply, ptHomEquiv_mul]
    exact MonObj.mul_comp _ _ _

lemma kiPt_one : kiPt J (1 : Pt (fixedSN.KI J).hom) = 1 := by
  have h := kiPt_mul J 1 1
  rw [_root_.mul_one] at h
  exact mul_left_cancel (h.symm.trans (_root_.mul_one _).symm)

/-- **The analytic splitting coordinate functor**: `O_{J,S}(ℂ) ≅ (sphere coordinates) × H_J(ℂ)` and
`K_J(ℂ) ≅ ∏_t N_{J t}(ℂ) × H_J(ℂ)`. -/
def anSplitCoord : TopSimpCoord (anAct J S) (prodTopAct (anSphAct J S) (anRegAct J)) where
  Ψ :=
    { Φ := fun s =>
        { F := fun o => oisPtHomeo J S s o
          L := fun _ g => kiPt J g
          tgt := fun o g => oisPtHomeo_act J S s o g
          one := fun _ => kiPt_one J
          mul := fun _ g h => kiPt_mul J g h }
      F_natural := fun α o => (oisPtHomeo_natural J S α o).symm
      L_natural := fun _ _ _ => rfl }
  contF s := (oisPtHomeo J S s).continuous
  contL _ := (kiPt J).continuous.comp continuous_snd

/-- The components of the analytic splitting are homeomorphisms. -/
def anSplitHomeo (s : SimplexCategoryᵒᵖ) :
    (topDiag (anAct J S)).obj s ≃ₜ (topDiag (prodTopAct (anSphAct J S) (anRegAct J))).obj s :=
  (oisPtHomeo J S s).prodCongr (Homeomorph.piCongrRight fun _ => kiPt J)

end StableAdams.ArithmeticFractureSquare.PointNerve
