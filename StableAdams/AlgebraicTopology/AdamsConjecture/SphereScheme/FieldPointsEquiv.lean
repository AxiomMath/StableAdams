module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.OnePointSchemePoints
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PointModel
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.Basic
public import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.SmashPower.FiberPower
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Points of the integral sphere scheme `𝒮^i` over a field are the unit model

For a field `F` and the `ℤ`-form `𝒮^i = gradedS (Spec ℤ) i` of the simplicial sphere scheme
(`S^0 = Spec ℤ`, `S^{m+1} = S^{∧(m+1)}` with `S = C(U_1 → Spec ℤ)`), the `F`-points
`𝒮(F)^i_s = (Spec F ⟶ 𝒮^i_s)` are, in every degree `s`, the point-space model
`sphereModel i (Fˣ)` of `SphereScheme/PointModel.lean`:
the basepoint, and tuples of coordinates that are either the `a = 1` end or a pair
(mixed label `a`, unit of `F`). The identification commutes with every simplicial operator and is
natural in ring maps `F → F'` (which act on points by precomposition with `Spec` of the map, and on
the model by the induced map of unit groups).
-/

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.TeichFrob

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories Opposite

/-- The mixed labels of the scheme model and of the point model agree. -/
def mixEquiv (s : SimplexCategory) : Mixed s ≃ StableAdams.AlgebraicPermutativeCategories.Mixed s where
  toFun m := ⟨m.a, m.mixed⟩
  invFun a := ⟨a.1, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The one-factor sphere `S = C(U_1 → Spec ℤ)`. -/
abbrev KS : SplitSimplicial ZB := sphereSplitS ZB

section Field

variable {F : Type} [Field F] {s r : SimplexCategory}

/-- A complement coordinate of the model as an `F`-point of `S'_s = Spec ℤ ⨿ ∐_{a} U_1`. -/
def compPt : Comp Fˣ s → (SpecF F ⟶ KS.obj' s)
  | Sum.inl _ => toZB _ ≫ coprod.inl
  | Sum.inr (m, a) => (unitPt F a ≫ Sigma.ι (fun _ : StableAdams.AlgebraicPermutativeCategories.Mixed s => AffU ZB 1) (mixEquiv s m))
      ≫ coprod.inr

variable (F s) in
/-- `compPt` as an equivalence. -/
def compEquiv : Comp Fˣ s ≃ (SpecF F ⟶ KS.obj' s) :=
  (Equiv.sumCongr (Equiv.ofUnique PUnit (SpecF F ⟶ ZB))
    ((((mixEquiv s).prodCongr (unitPtEquiv F)).trans
      (Equiv.sigmaEquivProd (StableAdams.AlgebraicPermutativeCategories.Mixed s) (SpecF F ⟶ AffU ZB 1)).symm).trans
      (sigmaPtEquiv (T := SpecF F) (fun _ : StableAdams.AlgebraicPermutativeCategories.Mixed s => AffU ZB 1)))).trans
    (coprodPtEquiv _ _)

lemma compEquiv_apply (c : Comp Fˣ s) : compEquiv F s c = compPt c := by
  rcases c with p | ⟨m, a⟩
  · exact congrArg (· ≫ coprod.inl) (toZB_eq _ _)
  · rfl

lemma compPt_inr (m : Mixed s) (a : Fˣ) : compPt (Sum.inr (m, a)) =
    unitPt F a ≫ Sigma.ι (fun _ : StableAdams.AlgebraicPermutativeCategories.Mixed s => AffU ZB 1) (mixEquiv s m) ≫ coprod.inr :=
  Category.assoc _ _ _

/-- The structure map of `U_1`. -/
abbrev pU1 : AffU ZB 1 ⟶ ZB := (puncturedOpens ZB 1).ι ≫ AffA ZB 1 ↘ ZB

omit [Field F] in
lemma KS_map_hom (θ : r ⟶ s) : (KS.map θ).hom = coneMap pU1 pU1 θ := rfl

/-- A `pt ⨿ S'_r` value as an `F`-point of `S_r = Spec ℤ ⨿ S'_r`. -/
def bindPt : PUnit.{1} ⊕ Comp Fˣ r → (SpecF F ⟶ ZB ⨿ KS.obj' r)
  | Sum.inl _ => toZB _ ≫ coprod.inl
  | Sum.inr c => compPt c ≫ coprod.inr

omit [Field F] in
lemma cone_inl (T : Scheme.{0}) (θ : r ⟶ s) :
    (toZB T ≫ (coprod.inl : ZB ⟶ ZB ⨿ ∐ fun _ : StableAdams.AlgebraicPermutativeCategories.Mixed s => AffU ZB 1)) ≫
      coprod.inr ≫ coneMap pU1 pU1 θ = (toZB T ≫ coprod.inl) ≫ coprod.inr := by
  simp only [Category.assoc, inr_inl_coneMap]

lemma cone_inr (θ : r ⟶ s) (m : Mixed s) (a : Fˣ) :
    (unitPt F a ≫ Sigma.ι (fun _ : StableAdams.AlgebraicPermutativeCategories.Mixed s => AffU ZB 1) (mixEquiv s m) ≫
      (coprod.inr : _ ⟶ ZB ⨿ ∐ fun _ : StableAdams.AlgebraicPermutativeCategories.Mixed s => AffU ZB 1)) ≫
      coprod.inr ≫ coneMap pU1 pU1 θ = unitPt F a ≫ coneLabelMap pU1 pU1 (θ ≫ m.a) := by
  simp only [Category.assoc, ι_inr_inr_coneMap]
  rfl

/-- The scheme operator on a complement coordinate is the model operator `compMap`. -/
theorem compPt_op (θ : r ⟶ s) (c : Comp Fˣ s) :
    compPt c ≫ coprod.inr ≫ (KS.map θ).hom = bindPt (compMap θ c) := by
  classical
  rcases c with p | ⟨m, a⟩
  · exact cone_inl _ θ
  · refine (cone_inr θ m a).trans ?_
    unfold coneLabelMap
    by_cases hm : IsMixed (θ ≫ m.a)
    · have h0 : ¬ IsConst0 (θ ≫ m.a) := hm.1
      have h1 : ¬ IsConst1 (θ ≫ m.a) := hm.2
      simp only [compMap, hm, ↓reduceDIte, h0, h1, bindPt, compPt]
      exact (Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm
    · by_cases hz : IsZeroLabel (θ ≫ m.a)
      · have h0 : IsConst0 (θ ≫ m.a) := hz
        simp only [compMap, hm, ↓reduceDIte, hz, ↓reduceIte, h0, bindPt]
        rw [← Category.assoc, toZB_eq (unitPt F a ≫ pU1) (toZB _)]
        rfl
      · have h1 : IsConst1 (θ ≫ m.a) := isOneLabel_of_not hm hz
        have h0 : ¬ IsConst0 (θ ≫ m.a) := hz
        simp only [compMap, hm, ↓reduceDIte, hz, ↓reduceIte, h0, h1, bindPt, compPt]
        rw [← Category.assoc, toZB_eq (unitPt F a ≫ pU1) (toZB _)]
        exact (Category.assoc _ _ _).symm

variable {F' : Type} [Field F']

/-- Ring maps act on complement coordinates by the induced map of units. -/
theorem specMap_compPt (φ : F →+* F') (c : Comp Fˣ s) :
    specMap φ ≫ compPt c = compPt (compLab (Units.map φ.toMonoidHom) c) := by
  rcases c with p | ⟨m, a⟩
  · change specMap φ ≫ toZB _ ≫ coprod.inl = toZB _ ≫ coprod.inl
    rw [← Category.assoc]
    exact congrArg (· ≫ coprod.inl) (toZB_eq _ _)
  · change specMap φ ≫ (unitPt F a ≫ _) ≫ _ = (unitPt F' (Units.map φ.toMonoidHom a) ≫ _) ≫ _
    rw [← specMap_unitPt]
    simp only [Category.assoc]
    rfl

/-! ### Smash powers -/

variable (m : ℕ)

lemma compPt_p (c : Comp Fˣ s) : compPt c ≫ KS.p s = toZB _ := toZB_eq _ _

/-- A model point of `𝒮^{m+1}_s` as an `F`-point. -/
def powPt : Pow Fˣ (m + 1) s → (SpecF F ⟶ ZB ⨿ (KS.smashPow m).obj' s)
  | Sum.inl _ => toZB _ ≫ coprod.inl
  | Sum.inr f => SplitSimplicial.liftN (toZB _) m (fun j => compPt (f j)) (fun _ => compPt_p _) ≫
      coprod.inr

variable (F s) in
/-- `T`-points of the complement of `K^{∧(m+1)}` over the terminal base are tuples. -/
def tupleEquiv : (Fin (m + 1) → (SpecF F ⟶ KS.obj' s)) ≃ (SpecF F ⟶ (KS.smashPow m).obj' s) where
  toFun x := SplitSimplicial.liftN (toZB _) m x (fun _ => toZB_eq _ _)
  invFun f j := f ≫ KS.prj s m j
  left_inv _ := funext fun _ => SplitSimplicial.liftN_prj _ _ _ _
  right_inv f := ((SplitSimplicial.eq_liftN m f).trans (SplitSimplicial.liftN_indep _ _ _ _)).symm

variable (F s) in
/-- The composite equivalence underlying `powPt`. -/
def powEquiv₀ : Pow Fˣ (m + 1) s ≃ (SpecF F ⟶ ZB ⨿ (KS.smashPow m).obj' s) :=
  (Equiv.sumCongr (Equiv.ofUnique PUnit (SpecF F ⟶ ZB))
    ((Equiv.piCongrRight fun _ => compEquiv F s).trans (tupleEquiv F s m))).trans
    (coprodPtEquiv _ _)

lemma powEquiv₀_apply (v : Pow Fˣ (m + 1) s) : powEquiv₀ F s m v = powPt m v := by
  rcases v with p | f
  · exact congrArg (· ≫ coprod.inl) (toZB_eq _ _)
  · change SplitSimplicial.liftN _ m (fun j => compEquiv F s (f j)) _ ≫ coprod.inr = _
    simp only [compEquiv_apply]
    rfl

variable (F s) in
/-- `powPt` as an equivalence: `𝒮^{m+1}_s(F) ≃ Pow Fˣ (m+1) s`. -/
def powEquiv : Pow Fˣ (m + 1) s ≃ (SpecF F ⟶ ZB ⨿ (KS.smashPow m).obj' s) :=
  Equiv.ofBijective (powPt m) (by
    have h := (powEquiv₀ F s m).bijective
    rwa [show (powEquiv₀ F s m : _ → _) = powPt m from funext (powEquiv₀_apply m)] at h)

lemma powEquiv_apply (v : Pow Fˣ (m + 1) s) : powEquiv F s m v = powPt m v := rfl

/-- The scheme operators of `𝒮^{m+1}` are the model operators `powMap`. -/
theorem powPt_op (θ : r ⟶ s) (v : Pow Fˣ (m + 1) s) :
    powPt m v ≫ ((KS.smashPow m).map θ).hom = powPt m (powMap (m + 1) θ v) := by
  rcases v with p | f
  · change (toZB _ ≫ coprod.inl) ≫ _ = toZB _ ≫ coprod.inl
    rw [Category.assoc, SplitHom.base]
  · change (SplitSimplicial.liftN _ m _ _ ≫ coprod.inr) ≫ _ =
      powPt m (collapse fun k => compMap θ (f k))
    rw [Category.assoc]
    rcases exists_eq_inr_or (f := fun k => compMap θ (f k)) with ⟨c, hc⟩ | ⟨k, hk⟩
    · rw [hc, collapse_inr]
      rw [SplitSimplicial.powMap_survive θ m _ (fun j => compPt (c j)) (fun j => by
        rw [← Category.assoc, SplitSimplicial.liftN_prj, compPt_op, congrFun hc j]; rfl)]
      exact congrArg (· ≫ coprod.inr) (SplitSimplicial.liftN_indep _ _ _ _)
    · rw [collapse_of_inl k ⟨⟩ hk]
      exact SplitSimplicial.powMap_collapse θ m _ k (toZB _) (by
        rw [← Category.assoc, SplitSimplicial.liftN_prj, compPt_op]
        exact congrArg bindPt hk)

lemma specMap_liftN (φ : F →+* F') (x : Fin (m + 1) → (SpecF F ⟶ KS.obj' s))
    (h : ∀ j, x j ≫ KS.p s = toZB _) :
    specMap φ ≫ SplitSimplicial.liftN (toZB _) m x h =
      SplitSimplicial.liftN (toZB _) m (fun j => specMap φ ≫ x j) (fun _ => toZB_eq _ _) :=
  SplitSimplicial.prjN_ext m fun j => by
    rw [Category.assoc, SplitSimplicial.liftN_prj, SplitSimplicial.liftN_prj]

/-- Ring maps act on the points of `𝒮^{m+1}_s` by the induced map of units. -/
theorem specMap_powPt (φ : F →+* F') (v : Pow Fˣ (m + 1) s) :
    specMap φ ≫ powPt m v = powPt m (powLab (m + 1) (Units.map φ.toMonoidHom) v) := by
  rcases v with p | f
  · change specMap φ ≫ toZB _ ≫ coprod.inl = toZB _ ≫ coprod.inl
    rw [← Category.assoc]
    exact congrArg (· ≫ coprod.inl) (toZB_eq _ _)
  · change specMap φ ≫ SplitSimplicial.liftN _ m _ _ ≫ coprod.inr =
      SplitSimplicial.liftN _ m (fun j => compPt (compLab _ (f j))) _ ≫ coprod.inr
    rw [← Category.assoc, specMap_liftN]
    simp only [specMap_compPt]

end Field

end StableAdams.ArithmeticFractureSquare.TeichFrob

end
