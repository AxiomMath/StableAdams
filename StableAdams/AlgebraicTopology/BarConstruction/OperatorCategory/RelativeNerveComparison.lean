module

public import StableAdams.AlgebraicTopology.BarConstruction.OperatorCategory.LiftFamilyEvaluation
public import StableAdams.AlgebraicTopology.Quasicategory.RelativeNerve.Basic
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.RightProper.SimplexwiseWeak
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Tactic.Lemma
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
public import StableAdams.AlgebraicTopology.Quasicategory.RelativeNerve.LastFiberWeakEquivalence
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The comparison `β_Y : T_ℱ Y → R_ℱ Y` from the ordinary bar to the relative nerve

For a strict diagram `Y : B ⥤ sSet`, a diagonal `q`-simplex of `T_B Y` is a string `b_0 → ⋯ → b_q` with values
`x_k ∈ Y(b_k)_q`, `x_l = Y(b_k → b_l) x_k`. **The subset formula**: `β_Y` sends it to the relative-nerve simplex with
the same base chain and `y_J = x_{max J}|_{Δ[J]}` (`betaSimp`). It is a simplicial map over `N B` (`beta_proj`), the
identity on every strict fibre (`ιF_beta`: the vertex-fibre inclusion goes to the relative-nerve fibre inclusion),
and simplexwise weak (`beta_sx_weak`), by its literal last-fibre square over every base simplex
(`beta_lastPB`), the representable-bar last-fibre inclusion and the relative-nerve last-fibre contraction
(`RelNerve.fiberIncl_top_weak`, `RelNerve.isPullback_simplex`).
-/

open CategoryTheory Limits Opposite Simplicial

universe u

namespace StableAdams.SectionedFibrationClassification.OpRec

open StableAdams.GammaSpaceHomotopyTheory RelNerve

variable {B : Type u} [SmallCategory B] (Y : B ⥤ SSet.{u})

lemma compat_aux {c c' : B} {q : ℕ} (f : c ⟶ c') (x : (Y.obj c).obj (op ⦋q⦌)) (x' : (Y.obj c').obj (op ⦋q⦌))
    (hx : (Y.map f).app _ x = x') {I J : Finset (Fin (q + 1))} (h : I ⊆ J) :
    incl.{u} h ≫ (SSet.stdSimplex.face J).ι ≫ SSet.yonedaEquiv.symm x' =
      ((SSet.stdSimplex.face I).ι ≫ SSet.yonedaEquiv.symm x) ≫ Y.map f := by
  subst hx
  rw [← Category.assoc, SSet.Subcomplex.homOfLE_ι, Category.assoc, SSet.yonedaEquiv_symm_comp]

lemma yhat_congr2 {q : ℕ} {U : SimplexCategoryᵒᵖ} (b : Fin (q + 1) → B) (v : ∀ k, (Y.obj (b k)).obj U)
    {k k' : Fin (q + 1)} (h : k = k') {Z : SSet.{u}} (p : Y.obj (b k) = Z) (p' : Z = Y.obj (b k')) :
    SSet.yonedaEquiv.symm (v k) ≫ eqToHom p ≫ eqToHom p' = SSet.yonedaEquiv.symm (v k') := by
  subst h p
  simp

/-- **The subset formula**: the relative-nerve simplex of an ordinary bar string. -/
noncomputable def betaSimp {q : ℕ} (e : ComposableArrows (El (ofFunctor Y) q) q) : Simp Y q where
  b := tagStr e
  y J hJ := (SSet.stdSimplex.face J).ι ≫ SSet.yonedaEquiv.symm (e.obj (J.max' hJ)).2
  compat _ _ hI _ h :=
    compat_aux Y _ _ _ (e.map (homOfLE (Finset.max'_subset hI h))).2 h


/-- **The comparison `β_Y : T_ℱ Y → R_ℱ Y`.** -/
noncomputable def beta : TB Y ⟶ RN Y where
  app U := TypeCat.ofHom fun e =>
    (betaSimp Y (e : ComposableArrows (El (ofFunctor Y) U.unop.len) U.unop.len) : (RN Y).obj U)
  naturality U U' θ := by
    ext e
    refine Simp.ext' rfl fun J hJ => ?_
    change (SSet.stdSimplex.face J).ι ≫ SSet.yonedaEquiv.symm ((Y.obj _).map θ.unop.op _) =
      (restr θ.unop J ≫ ((SSet.stdSimplex.face _).ι ≫ SSet.yonedaEquiv.symm _) ≫ eqToHom _) ≫ eqToHom _
    simp only [Category.assoc, restr, SSet.Subcomplex.lift_ι_assoc]
    exact congrArg ((SSet.stdSimplex.face J).ι ≫ ·)
      ((SSet.yonedaEquiv_symm_naturality_left θ.unop _).symm.trans (congrArg (SSet.stdSimplex.map θ.unop ≫ ·)
        (yhat_congr2 Y _ (fun k => (e.obj k).2) (max'_image_eq θ.unop J hJ) _ _).symm))

theorem beta_proj : beta Y ≫ proj Y = tproj (ofFunctor Y) := rfl

/-- **On strict fibres `β_Y` is the relative-nerve fibre inclusion.** -/
theorem ιF_beta (b : B) : ιF (ofFunctor Y) b ≫ beta Y = fiberIncl Y b := by
  ext U x
  rfl

variable {Y}

/-- The functor `[r] → B` of a base simplex. -/
def simpF {r : ℕ} (σ : ComposableArrows B r) : ULift.{u} (Fin (r + 1)) ⥤ B :=
  (ULift.orderIso : ULift.{u} (Fin (r + 1)) ≃o Fin (r + 1)).monotone.functor ⋙ σ

lemma simpF_nerve {r : ℕ} (σ : ComposableArrows B r) :
    nerveMap (simpF σ) = (SSet.stdSimplex.isoNerve.{u} r).inv ≫ τHat σ := by
  rw [Iso.eq_inv_comp]
  ext U α
  rfl

lemma fiberIncl_baseMap {A : Type u} [SmallCategory A] (F : A ⥤ B) (a : A) :
    fiberIncl (F ⋙ Y) a ≫ baseMap Y F = fiberIncl Y (F.obj a) := by
  ext U x
  refine Simp.ext' (ComposableArrows.ext (fun _ => rfl) fun _ _ => ?_) fun J hJ => ?_
  · erw [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact F.map_id a
  · simp
    rfl

variable (Y)

/-- The last-fibre inclusion into the pullback of `R_B Y` over a base simplex. -/
noncomputable def lastRN {r : ℕ} (σ : ComposableArrows B r) :
    Y.obj (σ.obj (Fin.last r)) ⟶ pullback (proj Y) (τHat σ) :=
  fiberIncl (simpF σ ⋙ Y) ⊤ ≫ (isPullback_simplex Y (τHat σ) (simpF σ) (simpF_nerve σ)).isoPullback.hom

theorem lastRN_weak {r : ℕ} (σ : ComposableArrows B r) : SSetW.IsWeakEquivalence (lastRN Y σ) :=
  (fiberIncl_top_weak _).comp (SSetW.isWeakEquivalence_of_isIso _)

/-- **The last-fibre square of `β_Y`**: its fibre map is the identity. -/
theorem beta_lastPB {r : ℕ} (σ : ComposableArrows B r) :
    lastPB (ofFunctor Y) σ ≫ Sx.pbMap (beta Y) (beta_proj Y) (τHat σ) = lastRN Y σ := by
  have hP := isPullback_simplex Y (τHat σ) (simpF σ) (simpF_nerve σ)
  apply pullback.hom_ext
  · rw [Category.assoc, Sx.pbMap_fst, ← Category.assoc, lastPB_fst, ιF_beta, lastRN]
    exact ((fiberIncl_baseMap (simpF σ) ⊤).symm.trans
      (congrArg (fiberIncl (simpF σ ⋙ Y) ⊤ ≫ ·) hP.isoPullback_hom_fst.symm)).trans (Category.assoc _ _ _).symm
  · rw [Category.assoc, Sx.pbMap_snd, lastPB_snd, lastRN]
    have h0 : SSet.const (KanFib.vtx (Fin.last r)) =
        fiberIncl (simpF σ ⋙ Y) ⊤ ≫ proj (simpF σ ⋙ Y) ≫ (SSet.stdSimplex.isoNerve.{u} r).inv := by
      ext U x
      rfl
    exact h0.trans ((congrArg (fiberIncl (simpF σ ⋙ Y) ⊤ ≫ ·) hP.isoPullback_hom_snd.symm).trans
      (Category.assoc _ _ _).symm)

/-- **`β_Y : T_ℱ Y → R_ℱ Y` is simplexwise weak.** -/
theorem beta_sx_weak : Sx.IsSxWeak (tproj (ofFunctor Y)) (proj Y) (beta Y) (beta_proj Y) := by
  intro r τ
  obtain ⟨σ, rfl⟩ : ∃ σ : ComposableArrows B r, τHat σ = τ := ⟨SSet.yonedaEquiv τ, Equiv.symm_apply_apply _ _⟩
  have h : SSetW.IsWeakEquivalence (lastPB (ofFunctor Y) σ ≫ Sx.pbMap (beta Y) (beta_proj Y) (τHat σ)) := by
    rw [beta_lastPB]
    exact lastRN_weak Y σ
  exact SSetW.IsWeakEquivalence.of_comp_right (lastPB_weak (ofFunctor Y) σ (discTagContraction B)) h

end StableAdams.SectionedFibrationClassification.OpRec
