module

public import StableAdams.AlgebraicGeometry.GroupScheme.Normalizer.Points
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.FieldPointsEquiv
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.NormalizerModel
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PointModelNormalizerAction
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The scheme wreath action on field points of `𝒮^i` is the model action

For a field `F` and the integral sphere system `(S^{∧•}, N_•)` over `Spec ℤ` (`NModel` with
`SAct`), on `F`-points:

* `unitPt_actU`: the `𝔾_m`-action multiplies the unit coordinate of a point of `U_1`;
* `SAct_compPt`: on a complement coordinate of `S = C(U_1 → Spec ℤ)` it multiplies the label of a mixed summand
  and fixes the pole;
* `powActPt_liftN`: the wreath action of `(σ, g)` on a complement tuple permutes by `σ` and multiplies labels;
* `NActPow_powPt`: `NActPow` on `(powPt v, normFieldEquiv (b, σ))` is `powPt (nPow (b ∘ σ, σ⁻¹) v)`;
* `normPtsF`: the group isomorphism `Normalizer n Fˣ ≃* (Spec F ⟶ N_n)` composed with torus
  inversion `torInv`, for which the right action `NModel.actPos` on `F`-points is
  `y ⋆ x = nPow x⁻¹ y` (`actPos_powPt`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable {F : Type} [Field F]

/-- `Spec F` as an object over `Spec ℤ`. -/
abbrev TF (F : Type) [Field F] : Over ZB := Over.mk (toZB (SpecF F))

/-- An absolute point as a point over `Spec ℤ`. -/
abbrev ovPt {X : Over ZB} (x : SpecF F ⟶ X.left) : TF F ⟶ X := Over.homMk x (toZB_eq _ _)

/-- **The `𝔾_m`-action on a unit point multiplies the unit coordinate.** -/
theorem unitPt_actU (a : Fˣ) (g : SpecF F ⟶ (GLn ZB 1).left)
    (hg : unitPt F a ≫ pU ZB 1 = g ≫ glStr ZB 1) (w : Γ(SpecF F, ⊤)ˣ)
    (hw : glEquiv (TF F) (ovPt (X := GLn ZB 1) g) = monoGL 1 (fun _ => w)) :
    pullback.lift (unitPt F a) g hg ≫ actU ZB 1 = unitPt F (a * gammaUnits F w) := by
  refine (cancel_mono (puncturedOpens ZB 1).ι).mp (pt_ext_affA F ?_)
  apply (gammaEquiv F).injective
  rw [actU_pt, coord1_unitPt]
  have e : (lift (ovPt (X := AffOver ZB 1) (unitPt F a ≫ (puncturedOpens ZB 1).ι))
      (ovPt (X := GLn ZB 1) g) ≫ glAct).left =
      pullback.lift (unitPt F a ≫ (puncturedOpens ZB 1).ι) g (by rw [Category.assoc]; exact hg) ≫
        actA ZB 1 := by
    rw [Over.comp_left, Over.lift_left]; rfl
  have hc := glAct_points (ovPt (X := AffOver ZB 1) (unitPt F a ≫ (puncturedOpens ZB 1).ι))
    (ovPt (X := GLn ZB 1) g)
  have h0 := congrFun hc 0
  rw [hw] at h0
  change (lift _ _ ≫ glAct).left.appTop _ = _ at h0
  rw [e] at h0
  change gammaEquiv F ((pullback.lift _ g _ ≫ actA ZB 1).appTop (AffineSpace.coord ZB 0)) = _
  rw [h0]
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_one, monoGL, monoMat, Matrix.of_apply,
    Equiv.Perm.one_apply, ite_true]
  rw [map_mul]
  change gammaEquiv F (coord1 F (unitPt F a ≫ (puncturedOpens ZB 1).ι)) * _ = _
  rw [coord1_unitPt]
  rfl

variable {s : SimplexCategory}

/-- **The `𝔾_m`-action of `S = C(U_1 → Spec ℤ)` on a complement coordinate**: it multiplies the label of a
mixed `U_1`-summand and fixes the pole. -/
theorem SAct_compPt (c : Comp Fˣ s) (g : SpecF F ⟶ (GLn ZB 1).left)
    (h : compPt c ≫ KS.p s = g ≫ glStr ZB 1) (w : Γ(SpecF F, ⊤)ˣ)
    (hw : glEquiv (TF F) (ovPt (X := GLn ZB 1) g) = monoGL 1 (fun _ => w)) :
    (SAct ZB).actPt (compPt c) g h = compPt (compLab (· * gammaUnits F w) c) := by
  rcases c with p | ⟨m, a⟩
  · have e := coneActCompl_V (pU := pU1) (pV := 𝟙 ZB) (pG := glStr ZB 1) (aU := actU ZB 1)
      (aV := triv1 ZB) (s := s) (toZB (SpecF F)) g (toZB_eq _ _)
    rw [triv1, pullback.lift_fst_assoc] at e
    exact e
  · have hg : unitPt F a ≫ pU ZB 1 = g ≫ glStr ZB 1 := toZB_eq _ _
    have e := coneActCompl_U (pU := pU1) (pV := 𝟙 ZB) (pG := glStr ZB 1) (aU := actU ZB 1)
      (aV := triv1 ZB) (s := s) (mixEquiv s m) (unitPt F a) g hg
    have e2 : pullback.lift (unitPt F a) g hg ≫ actU ZB 1 ≫
        Sigma.ι (fun _ : StableAdams.AlgebraicPermutativeCategories.Mixed s => AffU ZB 1) (mixEquiv s m) ≫ (coprod.inr : _ ⟶ ZB ⨿ ∐ fun _ : StableAdams.AlgebraicPermutativeCategories.Mixed s => AffU ZB 1) =
        unitPt F (a * gammaUnits F w) ≫
          Sigma.ι (fun _ : StableAdams.AlgebraicPermutativeCategories.Mixed s => AffU ZB 1) (mixEquiv s m) ≫
            (coprod.inr : _ ⟶ ZB ⨿ ∐ fun _ : StableAdams.AlgebraicPermutativeCategories.Mixed s => AffU ZB 1) := by
      rw [← Category.assoc, unitPt_actU a g hg w hw]
    exact e.trans (e2.trans (compPt_inr m _).symm)

/-- **The wreath action on a complement tuple of `S^{∧(m+1)}`**: the `j`-th coordinate of `x · (σ, g)` is
`x_{σ j}` with its label multiplied by the unit of `g_j`. -/
theorem powActPt_liftN {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (f : Fin (m + 1) → Comp Fˣ s)
    (gs : Fin (m + 1) → (SpecF F ⟶ (GLn ZB 1).left)) (ws : Fin (m + 1) → Γ(SpecF F, ⊤)ˣ)
    (hws : ∀ j, glEquiv (TF F) (ovPt (X := GLn ZB 1) (gs j)) = monoGL 1 (fun _ => ws j))
    (hg : ∀ j, SplitSimplicial.liftN (toZB _) m (fun j => compPt (f j)) (fun _ => compPt_p _) ≫
      (KS.smashPow m).p s = gs j ≫ glStr ZB 1) :
    (SAct ZB).powActPt σ (SplitSimplicial.liftN (toZB _) m (fun j => compPt (f j)) (fun _ => compPt_p _)) gs hg =
      SplitSimplicial.liftN (toZB _) m
        (fun j => compPt (compLab (· * gammaUnits F (ws j)) (f (σ j)))) (fun _ => compPt_p _) := by
  apply SplitSimplicial.prjN_ext m
  intro j
  rw [SplitSimplicial.SplitAct.powActPt_prj]
  refine Eq.trans ?_ (SplitSimplicial.liftN_prj _ _ _ j).symm
  exact ((SAct ZB).actPt_congr (SplitSimplicial.liftN_prj _ _ _ _) (gs j) _).trans
    (SAct_compPt (f (σ j)) (gs j) _ (ws j) (hws j))

/-- The torus component point of `ofNorm`. -/
abbrev torPtOf {m : ℕ} (y : Normalizer (m + 1) Fˣ) : TF F ⟶ TorOver ZB (m + 1) :=
  (torEquiv (TF F)).symm ((normalizerMap (gammaUnits F).symm.toMonoidHom y).left ∘ y.right)

lemma normFieldEquiv_left {m : ℕ} (y : Normalizer (m + 1) Fˣ) :
    (normFieldEquiv F (toZB (SpecF F)) y).left =
      (torPtOf y).left ≫ Sigma.ι (fun _ : Equiv.Perm (Fin (m + 1)) => (torOpens ZB (m + 1) : Scheme.{0})) y.right :=
  rfl

/-- **The actual scheme wreath action of `N_{m+1}` on field points of `S^{∧(m+1)}`**: the field point
`normFieldEquiv (b, σ)` acts on `powPt v` as the model element `(b ∘ σ, σ⁻¹)`. -/
theorem NActPow_powPt {m : ℕ} (v : Pow Fˣ (m + 1) s) (y : Normalizer (m + 1) Fˣ)
    (h : powPt m v ≫ splitStr ((KS.smashPow m).p s) =
      (normFieldEquiv F (toZB (SpecF F)) y).left ≫ NStr ZB (m + 1)) :
    pullback.lift (powPt m v) (normFieldEquiv F (toZB (SpecF F)) y).left h ≫ NActPow (SAct ZB) m s =
      powPt m (AdamsNormSch.nPow (⟨y.left ∘ y.right, y.right⁻¹⟩ : Normalizer (m + 1) Fˣ) v) := by
  have ht : powPt m v ≫ splitStr ((KS.smashPow m).p s) = (torPtOf y).left ≫ torStr ZB (m + 1) := toZB_eq _ _
  have e1 := NActPow_pt (A := SAct ZB) y.right (powPt m v) (torPtOf y).left ht
  refine (Eq.trans (by rfl) e1).trans ?_
  rcases v with p | f
  · exact SplitSimplicial.SplitAct.powAct_base (SAct ZB) (σ := y.right) (Γ := torTuple ZB m) (toZB _) (torPtOf y).left (toZB_eq _ _)
  · refine (SplitSimplicial.SplitAct.powAct_inr (SAct ZB) (σ := y.right) (Γ := torTuple ZB m)
      (SplitSimplicial.liftN (toZB _) m (fun j => compPt (f j)) (fun _ => compPt_p _)) (torPtOf y).left
      (toZB_eq _ _)).trans ?_
    have hws : ∀ j, glEquiv (TF F) (ovPt (X := GLn ZB 1) ((torPtOf y).left ≫ (torGL j).left)) =
        monoGL 1 (fun _ => torEquiv (TF F) (torPtOf y) j) := fun j => by
      rw [← torGL_points]; rfl
    rw [powActPt_liftN y.right f _ _ hws]
    change _ = SplitSimplicial.liftN (toZB _) m _ (fun _ => compPt_p _) ≫ coprod.inr
    congr 2
    funext j
    rw [Equiv.apply_symm_apply]
    simp only [Function.comp_apply, normalizerMap_left]
    rw [show (gammaUnits F) ((gammaUnits F).symm.toMonoidHom (y.left (y.right j))) = y.left (y.right j) from
      (gammaUnits F).apply_symm_apply _]
    change compPt (compLab (· * y.left (y.right j)) (f (y.right j))) =
      compPt (compLab (y.left (y.right j) * ·) (f ((y.right⁻¹)⁻¹ j)))
    rw [inv_inv]
    congr 2
    funext u
    exact mul_comm _ _

/-- Inversion of the torus coordinates, a group automorphism of `N_n(A) = A^n ⋊ Σ_n` (`A` commutative). -/
def torInv {n : ℕ} {A : Type} [CommGroup A] : Normalizer n A ≃* Normalizer n A where
  toFun := normalizerMap (invMonoidHom : A →* A)
  invFun := normalizerMap (invMonoidHom : A →* A)
  left_inv _ := SemidirectProduct.ext (funext fun _ => inv_inv _) rfl
  right_inv _ := SemidirectProduct.ext (funext fun _ => inv_inv _) rfl
  map_mul' := map_mul _

lemma torInv_formula {n : ℕ} {A : Type} [CommGroup A] (x : Normalizer n A) :
    (⟨(torInv x).left ∘ (torInv x).right, (torInv x).right⁻¹⟩ : Normalizer n A) = x⁻¹ := by
  refine SemidirectProduct.ext (funext fun k => ?_) rfl
  rfl

/-- **The field points of `N_{m+1}` in the right-action convention**: `x ↦ normFieldEquiv (torInv x)`. -/
def normPtsF (F : Type) [Field F] (n : ℕ) : Normalizer n Fˣ ≃* (TF F ⟶ NOver ZB n) :=
  torInv.trans (normFieldEquiv F (toZB (SpecF F)))

/-- **The actual right action of `N_{m+1}` on the `F`-points of `S^{∧(m+1)}`** (`NModel.actPos`
of the `(S, N)` system over `Spec ℤ`) is the model action `y ⋆ x = x⁻¹ • y` (`nPow x⁻¹`). -/
theorem actPos_powPt {m : ℕ} (s : SimplexCategoryᵒᵖ) (v : Pow Fˣ (m + 1) s.unop) (x : Normalizer (m + 1) Fˣ) :
    (lift (ovPt (X := ((KS.smashPow m).toSO).obj s) (powPt m v)) (normPtsF F (m + 1) x) ≫
      (NModel.actPos (SAct ZB) m s).act).left = powPt m (AdamsNormSch.nPow x⁻¹ v) := by
  rw [NModel.actPos_left]
  refine (NActPow_powPt v (torInv x) (toZB_eq _ _)).trans ?_
  rw [torInv_formula]

end StableAdams.ArithmeticFractureSquare.PointNerve
