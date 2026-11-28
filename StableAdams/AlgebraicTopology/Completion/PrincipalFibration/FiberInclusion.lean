module

public import StableAdams.AlgebraicTopology.Completion.PrincipalFibration.CechCrossEffect
public import StableAdams.AlgebraicTopology.Completion.PrincipalFibration.MagicExactSequenceTot
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.PrincipalFibration.CechStageKan
import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.CrossEffectTower
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The principal fibration lemma through the fibre inclusion

For a principal `q : E ⟶ B` with fibre `(Ω, ω₀)`, the fibre inclusion is `fibInclAct P : Ω ⟶ E`,
`ω ↦ ω · e₀` (`fibIncl_q`: it lies over `q e₀`). Then:

* `fibInclCech P : Ω ⟶ E ×_B E`, `ω ↦ (ω · e₀, e₀)`, lands in the first cross effect `U_1`;
* `g1Cech ∘ C^•(fibInclCech) = 1` (`g1_fibInclCech`), so `Tot C^•(fibInclCech)` is a weak
  equivalence (a section of a trivial fibration);
* `d_0 ∘ C^•(fibInclCech) = C^•(fibInclAct)` on `U'_0 = ker C^•(q)` (`magic_fibInclCech`);
* **`isWeakEquivalence_tot_fibIncl`**: `Tot C^•(fibInclAct) : Tot C^•Ω ⟶ Tot U'_0`, the fibre over
  zero of `Tot C^•(q)` (`totKerIso`), is a weak equivalence, for a principal Kan fibration over `ℚ`
  (connected fibre and total space, `q` surjective in every degree). The map is the restriction of
  `Tot C^•(fibInclAct)` (`fibInclRes_inc`).
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal

open StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.AffineProducts
  StableAdams.ArithmeticFractureSquare.Totalization StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.BKCompleteness
  StableAdams.ArithmeticFractureSquare.BKRational SSet SSet.modelCategoryQuillen

variable {E B : SSet.{u}} {q : E ⟶ B} {e₀ : E _⦋0⦌} {Ω : SSet.{u}} {ω₀ : Ω _⦋0⦌}
  (P : PrincipalAct q e₀ Ω ω₀)

/-- The fibre inclusion `ω ↦ ω · e₀`. -/
def fibInclAct : Ω ⟶ E := lift (𝟙 Ω) (SSet.const e₀) ≫ P.act

lemma const_app_zero_pt {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (SSet.const y : X ⟶ Y).app _ x = y := by
  rw [SSet.const_app, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]
  rfl

lemma fibIncl_q : fibInclAct P ≫ q = SSet.const e₀ ≫ q := by
  rw [fibInclAct, Category.assoc, P.act_q, ← Category.assoc, lift_snd]

/-- `ω ↦ (ω · e₀, e₀) ∈ E ×_B E`. -/
def fibInclCech : Ω ⟶ FP q q := FPlift (fibInclAct P) (SSet.const e₀) (fibIncl_q P)

lemma fibInclCech_eq : fibInclCech P = lift (𝟙 Ω) (SSet.const e₀) ≫
    FPlift P.act (snd Ω E) P.act_q :=
  FP_hom_ext (by rw [Category.assoc, FPlift_fst, fibInclCech, FPlift_fst, fibInclAct])
    (by rw [Category.assoc, FPlift_snd, fibInclCech, FPlift_snd, lift_snd])

lemma fibInclCech_dif : fibInclCech P ≫ P.dif = 𝟙 Ω := by
  rw [fibInclCech_eq, Category.assoc, P.dif_act, lift_fst]

lemma fibIncl_pt : (fibInclAct P).app _ ω₀ = e₀ := by
  have hj : (fibInclAct P).app _ ω₀ = P.act.app _ (ω₀, e₀) := by
    change P.act.app _ ((lift (𝟙 Ω) (SSet.const e₀)).app _ ω₀) = _
    congr 1
    exact Prod.ext rfl (const_app_zero_pt e₀ ω₀)
  have hd := congrArg (fun φ => φ.app _ (⟨(e₀, e₀), rfl⟩ : (FP q q) _⦋0⦌)) P.act_dif
  change P.act.app _ (P.dif.app _ ⟨(e₀, e₀), rfl⟩, e₀) = e₀ at hd
  rw [P.dif_pt] at hd
  exact hj.trans hd

lemma fibInclCech_pt : (fibInclCech P).app _ ω₀ = (CechX 1 (Eov q e₀)).v₀ :=
  Subtype.ext (Prod.ext (fibIncl_pt P) (const_app_zero_pt e₀ ω₀))

variable {R : Type u} [CommRing R]

/-- `C^•(fibInclCech)`, on the whole `C^• Ω`, into `U_1`. -/
def fibInclCechRes : PtLin.Hom (PtLin.sub (PtLin.topSubFam (resPt (R := R) Ω ω₀)))
    (PtLin.sub (CFCech R 1 (Eov q e₀))) :=
  (resHom (R := R) (y₀ := (CechX 1 (Eov q e₀)).v₀) (fibInclCech P) (fibInclCech_pt P)).restrictSub
    _ _ fun n p x _ => by
    refine (mem_CFCech_succ 0 (Eov q e₀) n p _).2 ⟨Submodule.mem_top, ?_⟩
    exact (rCech_fL 0 _ n p _).symm.trans ((resHom_comp_fL _ _ _ _ n p x).trans
      ((resHom_fL_congr (ψ := SSet.const e₀) _ (const_app_zero_pt e₀ ω₀) (FPlift_snd _ _ _) n p
        x).trans (resHom_const_fL _ _ _ n p x)))

/-- `C^•(fibInclAct)`, on the whole `C^• Ω`, into `U'_0 = ker C^•(q)`. -/
def fibInclRes : PtLin.Hom (PtLin.sub (PtLin.topSubFam (resPt (R := R) Ω ω₀)))
    (PtLin.sub (U'0 R q e₀)) :=
  (resHom (R := R) (y₀ := e₀) (fibInclAct P) (fibIncl_pt P)).restrictSub _ _ fun n p x _ => by
    change (resQ R q e₀).h.fL n p _ = 0
    exact ((resHom_comp_fL _ _ _ _ n p x).trans
      ((resHom_fL_congr (ψ := SSet.const (q.app _ e₀)) _ (const_app_zero_pt _ ω₀)
        ((fibIncl_q P).trans (SSet.const_comp e₀ q)) n p x).trans (resHom_const_fL _ _ _ n p x)))

/-- **`g₁ ∘ C^•(fibInclCech) = 1`.** -/
lemma g1_fibInclCech : (fibInclCechRes (R := R) P).φ ≫ (g1Cech (R := R) P (LiftOv.self q e₀)).φ =
    (subIncLin (PtLin.topSubFam (resPt (R := R) Ω ω₀))).φ := by
  refine PtLin.Hom.φ_eq ((fibInclCechRes P).comp (g1Cech P (LiftOv.self q e₀))) _ ?_
  intro n p x
  change (resHom (R := R) (x₀ := (CechX 1 (Eov q e₀)).v₀) (difL P (LiftOv.self q e₀))
    (difL_pt P _)).h.fL n p ((resHom (R := R) (y₀ := (CechX 1 (Eov q e₀)).v₀) (fibInclCech P)
      (fibInclCech_pt P)).h.fL n p x.1) = x.1
  have e : fibInclCech P ≫ difL P (LiftOv.self q e₀) = 𝟙 Ω := by
    have h1 : fibInclCech P ≫ pairS (LiftOv.self q e₀) = fibInclCech P := FP_hom_ext rfl rfl
    have h2 : fibInclCech P ≫ difL P (LiftOv.self q e₀) =
        (fibInclCech P ≫ pairS (LiftOv.self q e₀)) ≫ P.dif := (Category.assoc _ _ _).symm
    exact h2.trans ((congrArg (· ≫ P.dif) h1).trans (fibInclCech_dif P))
  exact (resHom_comp_fL _ _ _ _ n p x.1).trans ((resHom_fL_congr _ rfl e n p x.1).trans
    (resHom_id_fL n p x.1))

/-- **`d_0 ∘ C^•(fibInclCech) = C^•(fibInclAct)`.** -/
lemma magic_fibInclCech : (fibInclCechRes (R := R) P).φ ≫ (magicHom0 R q e₀).φ =
    (fibInclRes (R := R) P).φ := by
  refine PtLin.Hom.φ_eq ((fibInclCechRes P).comp (magicHom0 R q e₀)) _ ?_
  intro n p x
  apply Subtype.ext
  change (rCech R 0 (fstHom (Eov q e₀))).h.fL n p
    ((resHom (R := R) (y₀ := (CechX 1 (Eov q e₀)).v₀) (fibInclCech P) (fibInclCech_pt P)).h.fL
      n p x.1) = (resHom (R := R) (y₀ := e₀) (fibInclAct P) (fibIncl_pt P)).h.fL n p x.1
  exact (resHom_comp_fL _ _ _ _ n p x.1).trans (resHom_fL_congr _ _ (FPlift_fst _ _ _) n p x.1)

/-- `fibInclRes` is the restriction of `C^•(fibInclAct)`. -/
lemma fibInclRes_inc : (fibInclRes (R := R) P).φ ≫ (subIncLin (U'0 R q e₀)).φ =
    (subIncLin (PtLin.topSubFam (resPt (R := R) Ω ω₀))).φ ≫
      (resHom (R := R) (y₀ := e₀) (fibInclAct P) (fibIncl_pt P)).φ :=
  PtLin.Hom.φ_eq ((fibInclRes P).comp (subIncLin _)) ((subIncLin _).comp (resHom _ _))
    fun _ _ _ => rfl

lemma isIso_subInc_top (A : PtLin R) : IsIso (subIncLin (PtLin.topSubFam A)).φ := by
  have hb : ∀ (n : SimplexCategory) p,
      Function.Bijective (((PtLin.subInc (PtLin.topSubFam A)).app n).app p) := fun n p =>
    ⟨PtLin.subInc_injective _ n.len p, fun y =>
      ⟨⟨A.Einv n.len p y, Submodule.mem_top⟩, A.E_Einv n.len p y⟩⟩
  have : ∀ n, IsIso ((PtLin.subInc (PtLin.topSubFam A)).app n) := fun n => by
    have : ∀ p, IsIso (((PtLin.subInc (PtLin.topSubFam A)).app n).app p) := fun p =>
      (isIso_iff_bijective _).2 (hb n p)
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app (PtLin.subInc (PtLin.topSubFam A))

include P in
/-- **The principal fibration lemma, fibre-inclusion form.** For a principal Kan fibration `q`
(surjective in every degree, connected fibre `Ω`, connected Kan total space `E`), the map
`Tot C^•(fibInclAct) : Tot C^•Ω ⟶ Tot U'_0` into the fibre over zero of `Tot C^•(q)` is a weak
equivalence (over `ℚ`). -/
theorem isWeakEquivalence_tot_fibIncl [Fibration q] [KanComplex E]
    (hq : ∀ p, Function.Surjective (q.app p)) (hΩ : Subsingleton Ω.π₀) (hE : Subsingleton E.π₀) :
    SSetW.IsWeakEquivalence (Tot.map (fibInclRes (R := Qu.{u}) P).φ) := by
  obtain ⟨hg1, hm⟩ := principal_fibre_comparison_kan P hq hΩ hE
  have w1 := isWeakEquivalence_of_rlp_I _ hg1
  have : IsIso (subIncLin (PtLin.topSubFam (resPt (R := Qu.{u}) Ω ω₀))).φ := isIso_subInc_top _
  have wI : SSetW.IsWeakEquivalence
      (Tot.map (subIncLin (PtLin.topSubFam (resPt (R := Qu.{u}) Ω ω₀))).φ) :=
    SSetW.isWeakEquivalence_of_isIso _
  have hc : Tot.map (fibInclCechRes (R := Qu.{u}) P).φ ≫
      Tot.map (g1Cech (R := Qu.{u}) P (LiftOv.self q e₀)).φ =
        Tot.map (subIncLin (PtLin.topSubFam (resPt (R := Qu.{u}) Ω ω₀))).φ :=
    (Tot.map_comp _ _).symm.trans (congrArg Tot.map (g1_fibInclCech P))
  have w2 : SSetW.IsWeakEquivalence (Tot.map (fibInclCechRes (R := Qu.{u}) P).φ) :=
    SSetW.IsWeakEquivalence.of_comp_left w1 (hc.symm ▸ wI)
  have wm := isWeakEquivalence_of_rlp_I _ hm
  have hc2 : Tot.map (fibInclCechRes (R := Qu.{u}) P).φ ≫ Tot.map (magicHom0 Qu.{u} q e₀).φ =
      Tot.map (fibInclRes (R := Qu.{u}) P).φ :=
    (Tot.map_comp _ _).symm.trans (congrArg Tot.map (magic_fibInclCech P))
  exact hc2 ▸ w2.comp wm

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal
