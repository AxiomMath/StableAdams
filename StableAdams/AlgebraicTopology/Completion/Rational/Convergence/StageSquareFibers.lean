module

public import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.StageSquare
public import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.Transport
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.FirstStagePathPullback
import StableAdams.AlgebraicTopology.SimplicialModule.MappingSpace.HornRestrictionSurjective
import StableAdams.AlgebraicTopology.SimplicialModule.MappingSpace.RelativeConnectivity
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The stage square is fibrewise bijective

For a cosimplicial simplicial set `Z` with a linear structure `L`, `N = N^{t+2}` and the stage square
(`stageTop`, `stageBot`, `hornRes`):

* **`stage_inj`**: two `r`-simplices of `Tot_{t+2} Z` with the same image in `Tot_{t+1} Z` and the
  same top family `π ∘ z_{t+2}` are equal (the top components agree by the normal form
  `eq_of_normProj_eq_of_sL_eq`: their codegeneracies are the matching part of the common image);
* **`stage_surj`**: if `z₀ ∈ Tot_{t+2} Z` and `e ∈ hornMod N (t+1)` have the same horn restriction,
  then some `z` with the image of `z₀` in `Tot_{t+1} Z` has top family `e` (add `e - π z₀`, which
  vanishes on `∂Δ[t+2]` and lies in the normalized piece, to the top component, and glue by the
  Bousfield–Kan fibre square `totSSucc_isPullback`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo

open StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.BKCompleteness.Assembly
  StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization
  StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.SimplexReedy
  StableAdams.ArithmeticFractureSquare.CosimplicialReedyFibrancy.Reedy

local notation "UM" => StableAdams.ArithmeticFractureSquare.SimplicialModel.U

variable {R : Type u} [CommRing R] {Z : CosimplicialObject SSet.{u}} (L : LinearStructure R Z)
  (t : ℕ)

/-- The fibre square at level `r`, in `Type`. -/
lemma stage_isPullback_app (r : SimplexCategoryᵒᵖ) :
    IsPullback ((totStageTop Z (t + 2)).app r) (((totSSucc (t + 1)).app Z).app r)
      ((totStageRight Z (t + 2)).app r) ((totSSuccBot Z (t + 1)).app r) :=
  (totSSucc_isPullback Z (t + 1)).map ((evaluation SimplexCategoryᵒᵖ (Type u)).obj r)

/-- The matching map on `E x` is the linear matching map. -/
lemma matchMapAt_E (m : SimplexCategoryᵒᵖ) (x : (L.M (t + 2)).obj m) :
    (matchMapAt reedy Z (deg_eq (t + 2)).le).app m ((L.e (t + 2)).hom.app m x) =
      (L.matchingIso (t + 1) ≪≫ matchFIso Z (t + 1)).hom.app m
        (((L.matchingMapMod (t + 1)).app m).hom x) :=
  congrArg (fun f => f.app m x) (e_matchMapAt L (t + 1))

lemma matchIso_injective (m : SimplexCategoryᵒᵖ) :
    Function.Injective ((L.matchingIso (t + 1) ≪≫ matchFIso Z (t + 1)).hom.app m) := fun a b h => by
  have ha := congrArg (fun f => f.app m a) (L.matchingIso (t + 1) ≪≫ matchFIso Z (t + 1)).hom_inv_id
  have hb := congrArg (fun f => f.app m b) (L.matchingIso (t + 1) ≪≫ matchFIso Z (t + 1)).hom_inv_id
  simp only [NatTrans.comp_app, types_comp_apply, NatTrans.id_app, types_id_apply] at ha hb
  rw [← ha, ← hb, h]

/-- **Injectivity on fibres.** -/
theorem stage_inj {r : SimplexCategoryᵒᵖ} (z₁ z₂ : ((TotS (t + 2)).obj Z).obj r)
    (h₁ : ((totSSucc (t + 1)).app Z).app r z₁ = ((totSSucc (t + 1)).app Z).app r z₂)
    (h₂ : (stageTop L t).app r z₁ = (stageTop L t).app r z₂) : z₁ = z₂ := by
  have hP := ((Types.isPullback_iff _ _ _ _).1 (stage_isPullback_app (Z := Z) t r))
  refine hP.2.1 z₁ z₂ ⟨?_, h₁⟩
  have hw₁ := congrArg (fun f => f z₁) hP.1
  have hw₂ := congrArg (fun f => f z₂) hP.1
  simp only [types_comp_apply] at hw₁ hw₂
  have hR : (totStageRight Z (t + 2)).app r ((totStageTop Z (t + 2)).app r z₁) =
      (totStageRight Z (t + 2)).app r ((totStageTop Z (t + 2)).app r z₂) := by
    rw [hw₁, hw₂, h₁]
  have hM := congrArg Prod.snd hR
  change ((totStageTop Z (t + 2)).app r z₁ : _ ⊗ Δ[t + 2] ⟶ _) ≫ matchMapAt reedy Z (deg_eq _).le =
    ((totStageTop Z (t + 2)).app r z₂ : _ ⊗ Δ[t + 2] ⟶ _) ≫ matchMapAt reedy Z (deg_eq _).le at hM
  suffices hs : ((totStageTop Z (t + 2)).app r z₁ : SSet.stdSimplex.obj r.unop ⊗ Δ[t + 2] ⟶
      Z.obj ⦋t + 2⦌) =
    ((totStageTop Z (t + 2)).app r z₂ : SSet.stdSimplex.obj r.unop ⊗ Δ[t + 2] ⟶ Z.obj ⦋t + 2⦌) from hs
  refine NatTrans.ext (funext fun m => TypeCat.homEquiv.injective (funext fun y => ?_))
  change ((totStageTop Z (t + 2)).app r z₁ : _ ⊗ Δ[t + 2] ⟶ Z.obj ⦋t + 2⦌).app m y =
    ((totStageTop Z (t + 2)).app r z₂ : _ ⊗ Δ[t + 2] ⟶ Z.obj ⦋t + 2⦌).app m y
  set a₁ := ((totStageTop Z (t + 2)).app r z₁ : _ ⊗ Δ[t + 2] ⟶ Z.obj ⦋t + 2⦌).app m y
  set a₂ := ((totStageTop Z (t + 2)).app r z₂ : _ ⊗ Δ[t + 2] ⟶ Z.obj ⦋t + 2⦌).app m y
  have hx : (L.e (t + 2)).inv.app m a₁ = (L.e (t + 2)).inv.app m a₂ := by
    refine eq_of_normProj_eq_of_sL_eq L (t + 1) m _ _ ?_ ?_
    · have := congrArg (fun g : (hornMod (normS L (t + 1)) (t + 1)).obj r => g.1.1 m y) h₂
      exact this
    · intro j hj
      have hm := congrArg (fun f => f.app m y) hM
      change (matchMapAt reedy Z (deg_eq _).le).app m a₁ =
        (matchMapAt reedy Z (deg_eq _).le).app m a₂ at hm
      rw [← E_einv L (t + 2) m a₁, ← E_einv L (t + 2) m a₂] at hm
      change (matchMapAt reedy Z (deg_eq _).le).app m ((L.e (t + 2)).hom.app m _) =
        (matchMapAt reedy Z (deg_eq _).le).app m ((L.e (t + 2)).hom.app m _) at hm
      rw [matchMapAt_E, matchMapAt_E] at hm
      have hmm := matchIso_injective L t m hm
      have := congrArg (fun v => v.1 ⟨j, hj⟩) hmm
      exact this
  have := congrArg (fun x => (L.e (t + 2)).hom.app m x) hx
  simp only at this
  rwa [show (L.e (t + 2)).hom.app m ((L.e (t + 2)).inv.app m a₁) = a₁ from E_einv L (t + 2) m a₁,
    show (L.e (t + 2)).hom.app m ((L.e (t + 2)).inv.app m a₂) = a₂ from E_einv L (t + 2) m a₂]
    at this

/-- `π ∘ ι = id` on the normalized piece, pointwise. -/
lemma normProj_normι_apply (m : ℕ) (p : SimplexCategoryᵒᵖ) (v : (normS L m).obj p) :
    ((normProj L m).app p).hom (((normι L m).app p).hom v) = v :=
  congrArg (fun f => (f.app p).hom v) (normι_normProj L m)

/-- The perturbed top component `E (E⁻¹ a + ι n)`. -/
def perturb {r : SimplexCategoryᵒᵖ}
    (a : SSet.stdSimplex.obj r.unop ⊗ Δ[t + 2] ⟶ Z.obj ⦋t + 2⦌)
    (n : (mapMod Δ[t + 1 + 1] (normS L (t + 1))).obj r) :
    SSet.stdSimplex.obj r.unop ⊗ Δ[t + 2] ⟶ Z.obj ⦋t + 2⦌ where
  app m := TypeCat.ofHom fun y => (L.e (t + 2)).hom.app m
    ((L.e (t + 2)).inv.app m (a.app m y) + (n.1 m y).1)
  naturality m m' θ := by
    refine TypeCat.homEquiv.injective (funext fun y => ?_)
    change (L.e (t + 2)).hom.app m' ((L.e (t + 2)).inv.app m' (a.app m' (_)) + (n.1 m' _).1) =
      (Z.obj ⦋t + 2⦌).map θ ((L.e (t + 2)).hom.app m
        ((L.e (t + 2)).inv.app m (a.app m y) + (n.1 m y).1))
    have ha := congrArg (fun f => f y) (a.naturality θ)
    simp only [types_comp_apply] at ha
    erw [ha, n.2 θ y]
    have hi := congrArg (fun f => f (a.app m y)) ((L.e (t + 2)).inv.naturality θ)
    simp only [types_comp_apply] at hi
    erw [hi]
    change L.E (t + 2) m' (((L.M (t + 2)).map θ).hom _ + (((normS L (t + 1)).map θ).hom (n.1 m y)).1) =
      _
    rw [kerObj_map_val, ← map_add, L.E_map]
    rfl

lemma perturb_app {r : SimplexCategoryᵒᵖ}
    (a : SSet.stdSimplex.obj r.unop ⊗ Δ[t + 2] ⟶ Z.obj ⦋t + 2⦌)
    (n : (mapMod Δ[t + 1 + 1] (normS L (t + 1))).obj r) {m : SimplexCategoryᵒᵖ} (y) :
    (perturb L t a n).app m y = (L.e (t + 2)).hom.app m
      ((L.e (t + 2)).inv.app m (a.app m y) + (n.1 m y).1) := rfl

/-- **Surjectivity on fibres.** -/
theorem stage_surj {r : SimplexCategoryᵒᵖ} (z₀ : ((TotS (t + 2)).obj Z).obj r)
    (e : (hornMod (normS L (t + 1)) (t + 1)).obj r)
    (he : ((hornRes (normS L (t + 1)) t).app r).hom e =
      ((hornRes (normS L (t + 1)) t).app r).hom ((stageTop L t).app r z₀)) :
    ∃ z : ((TotS (t + 2)).obj Z).obj r,
      ((totSSucc (t + 1)).app Z).app r z = ((totSSucc (t + 1)).app Z).app r z₀ ∧
        (stageTop L t).app r z = e := by
  have hP := ((Types.isPullback_iff _ _ _ _).1 (stage_isPullback_app (Z := Z) t r))
  let n : (hornMod (normS L (t + 1)) (t + 1)).obj r := e - (stageTop L t).app r z₀
  have hn0 : ((hornRes (normS L (t + 1)) t).app r).hom n = 0 := by
    change ((hornRes (normS L (t + 1)) t).app r).hom (e - _) = 0
    rw [map_sub, he, sub_self]
  have hnrel : n.1 ∈ faceVanishS (normS L (t + 1)) (t + 1) (fun _ => True) r := by
    refine (mem_relS_iff_ker' (normS L (t + 1)) t r n.1).2 ⟨n.2, ?_⟩
    have := congrArg Subtype.val hn0
    rw [hornRes_app_val] at this
    exact this
  let nR : (relMod (normS L (t + 1)) (t + 1)).obj r := ⟨n.1, hnrel⟩
  let a : SSet.stdSimplex.obj r.unop ⊗ Δ[t + 2] ⟶ Z.obj ⦋t + 2⦌ := (totStageTop Z (t + 2)).app r z₀
  let W := perturb L t a n.1
  have hR : (totStageRight Z (t + 2)).app r W = (totStageRight Z (t + 2)).app r a := by
    refine Prod.ext ?_ ?_
    · change SSet.stdSimplex.obj r.unop ◁ (∂Δ[t + 2] : (Δ[t + 2] : SSet.{u}).Subcomplex).ι ≫ W =
        SSet.stdSimplex.obj r.unop ◁ (∂Δ[t + 2] : (Δ[t + 2] : SSet.{u}).Subcomplex).ι ≫ a
      refine NatTrans.ext (funext fun m => TypeCat.homEquiv.injective (funext fun y => ?_))
      obtain ⟨y1, y2, hy2⟩ := y
      have hs : ¬ Function.Surjective (SSet.stdSimplex.objEquiv y2).toOrderHom := hy2
      obtain ⟨j, hj⟩ := not_forall.1 hs
      have h0 : n.1.1 m (y1, y2) = 0 := rel_vanish (normS L (t + 1)) (t + 1) nR (y1, y2) j
        fun k hk => hj ⟨k, hk⟩
      change (L.e (t + 2)).hom.app m ((L.e (t + 2)).inv.app m (a.app m (y1, y2)) +
        (n.1.1 m (y1, y2)).1) = a.app m (y1, y2)
      rw [h0]
      change (L.e (t + 2)).hom.app m ((L.e (t + 2)).inv.app m (a.app m (y1, y2)) + 0) = _
      rw [add_zero]
      exact E_einv L (t + 2) m _
    · change W ≫ matchMapAt reedy Z (deg_eq _).le = a ≫ matchMapAt reedy Z (deg_eq _).le
      refine NatTrans.ext (funext fun m => TypeCat.homEquiv.injective (funext fun y => ?_))
      change (matchMapAt reedy Z (deg_eq _).le).app m (W.app m y) =
        (matchMapAt reedy Z (deg_eq _).le).app m (a.app m y)
      rw [perturb_app, matchMapAt_E, ← E_einv L (t + 2) m (a.app m y)]
      change _ = (matchMapAt reedy Z (deg_eq _).le).app m ((L.e (t + 2)).hom.app m _)
      rw [matchMapAt_E, map_add]
      have hk : ((L.matchingMapMod (t + 1)).app m).hom (n.1.1 m y).1 = 0 := (n.1.1 m y).2
      rw [hk, add_zero, einv_E]
  have hw := congrArg (fun f => f z₀) hP.1
  simp only [types_comp_apply] at hw
  obtain ⟨z, hz₁, hz₂⟩ := hP.2.2 W (((totSSucc (t + 1)).app Z).app r z₀) (hR.trans hw)
  refine ⟨z, hz₂, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext m y
  obtain ⟨y1, y2⟩ := y
  change ((normProj L (t + 1)).app m).hom ((L.e (t + 2)).inv.app m
    (((totStageTop Z (t + 2)).app r z : _ ⊗ Δ[t + 2] ⟶ Z.obj ⦋t + 2⦌).app m (y1, y2))) =
      e.1.1 m (y1, y2)
  rw [hz₁]
  change ((normProj L (t + 1)).app m).hom ((L.e (t + 2)).inv.app m ((L.e (t + 2)).hom.app m
    ((L.e (t + 2)).inv.app m (a.app m (y1, y2)) + (n.1.1 m (y1, y2)).1))) = e.1.1 m (y1, y2)
  erw [E_inj_app, map_add]
  set y : (SSet.stdSimplex.obj r.unop ⊗ Δ[t + 1 + 1]).obj m := (y1, y2)
  have hι : (n.1.1 m y).1 = ((normι L (t + 1)).app m).hom (n.1.1 m y) := rfl
  rw [hι, normProj_normι_apply]
  change ((stageTop L t).app r z₀).1.1 m y + (e - (stageTop L t).app r z₀).1.1 m y = e.1.1 m y
  change _ + (e.1.1 m y - ((stageTop L t).app r z₀).1.1 m y) = _
  abel

/-- **The fibre map of the stage square is a degreewise bijection** over every vertex `y` of
`Tot_{t+1} Z` that lifts to `Tot_{t+2} Z`. -/
theorem stage_fibre_bijective (y : ((TotS (t + 1)).obj Z) _⦋0⦌) (x₀ : ((TotS (t + 2)).obj Z) _⦋0⦌)
    (hx₀ : ((totSSucc (t + 1)).app Z).app _ x₀ = y)
    (y' : (UM (relMod (normS L (t + 1)) t)) _⦋0⦌) (hy : (stageBot L t).app _ y = y')
    (r : SimplexCategoryᵒᵖ) :
    Function.Bijective ((fibreMapOverBase ((totSSucc (t + 1)).app Z)
      (Umap (hornRes (normS L (t + 1)) t)) (stageTop L t) (stageBot L t) (stage_square_comm L t)
      y y' hy).app r) := by
  refine ⟨fun a b hab => ?_, fun e => ?_⟩
  · have h₂ := congrArg Subtype.val hab
    have ha := (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.mem_fibre_iff y a.1).1 a.2
    have hb := (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.mem_fibre_iff y b.1).1 b.2
    exact Subtype.ext (stage_inj L t a.1 b.1 (ha.trans hb.symm) h₂)
  · let f : op ⦋0⦌ ⟶ r := (SimplexCategory.const r.unop ⦋0⦌ 0).op
    let z₀ := ((TotS (t + 2)).obj Z).map f x₀
    have hp : ((totSSucc (t + 1)).app Z).app r z₀ = ((TotS (t + 1)).obj Z).map f y := by
      rw [← hx₀]
      exact congrArg (fun g => g x₀) (((totSSucc (t + 1)).app Z).naturality f)
    have he := (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.mem_fibre_iff y' e.1).1 e.2
    have hcomm := congrArg (fun g => g.app r z₀) (stage_square_comm L t)
    simp only [NatTrans.comp_app, types_comp_apply] at hcomm
    have hbot : (stageBot L t).app r (((TotS (t + 1)).obj Z).map f y) =
        (UM (relMod (normS L (t + 1)) t)).map f y' := by
      rw [← hy]
      exact congrArg (fun g => g y) ((stageBot L t).naturality f)
    obtain ⟨z, hz₁, hz₂⟩ := stage_surj L t z₀ e.1 (by
      change (Umap (hornRes (normS L (t + 1)) t)).app r e.1 =
        (Umap (hornRes (normS L (t + 1)) t)).app r ((stageTop L t).app r z₀)
      rw [he]
      erw [hcomm, hp, hbot]
      rfl)
    refine ⟨⟨z, (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.mem_fibre_iff y z).2 ?_⟩, Subtype.ext hz₂⟩
    rw [hz₁, hp]
    rfl

end StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo
