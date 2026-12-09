module

public import StableAdams.AlgebraicTopology.FractureSquare.HomotopyGroups
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the arithmetic fracture square

A map of completion data — pointed maps `f : X → X'`, `f_C : C → C'` with `κ' f = f_C κ` —
induces `fracPullbackMap : X_ℚ ×^h_{C_ℚ} C → X'_ℚ ×^h_{C'_ℚ} C'`,
`(c, y, γ) ↦ (f_C c, L_ℚ f y, L_ℚ f_C ∘ γ)`, strictly functorial, commuting strictly with both
projections and with the canonical maps `θ` (`fracPullbackMap_theta`). The comparison maps
`g : X_(p) → X_ℚ ×^h_{C_ℚ} C` of `fracture_equivalence` are natural up to pointed homotopy
(`fracture_natural`).
-/

open TensorProduct
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ReducedLocalization StableAdams.ArithmeticFractureSquare.NDR
  StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.CompactTest
  StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy StableAdams.ArithmeticFractureSquare.StrictLocalizationUniversality
open ContinuousMap
open scoped unitInterval Topology

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ArithmeticFracture

variable {X C X' C' : PtSp.{u}} {κ : PtHom X C} {κ' : PtHom X' C'}

/-- The square `L_ℚ κ' ∘ L_ℚ f = L_ℚ f_C ∘ L_ℚ κ`. -/
theorem rQ_square (f : PtHom X X') (fC : PtHom C C') (hsq : PtHom.comp κ' f = PtHom.comp fC κ) :
    (rQ κ').comp (lsMap.{u} SQ f) = (lsMap.{u} SQ fC).comp (rQ κ) := by
  rw [← lsMap_comp, ← lsMap_comp, hsq]

/-- **The induced map of fracture pullbacks**, `(c, y, γ) ↦ (f_C c, L_ℚ f y, L_ℚ f_C ∘ γ)`. -/
def fracPullbackMap (f : PtHom X X') (fC : PtHom C C') (hsq : PtHom.comp κ' f = PtHom.comp fC κ) :
    C(FracPullback κ, FracPullback κ') where
  toFun z := ⟨(fC.toFun z.1.1, mappingPathMap (lsMap.{u} SQ f) (lsMap.{u} SQ fC)
      (rQ_square f fC hsq) z.1.2), by
    change lsMap.{u} SQ fC (eta.{u} SQ C z.1.1) = lsMap.{u} SQ fC (endpointMap (rQ κ) z.1.2)
    rw [z.2]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (fC.toFun.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((mappingPathMap _ _ (rQ_square f fC hsq)).continuous.comp
        (continuous_snd.comp continuous_subtype_val))

@[simp]
theorem hoFst_fracPullbackMap (f : PtHom X X') (fC : PtHom C C')
    (hsq : PtHom.comp κ' f = PtHom.comp fC κ) :
    (hoFst (rQ κ') (lQ C')).comp (fracPullbackMap f fC hsq) = fC.toFun.comp (hoFst (rQ κ) (lQ C)) :=
  rfl

@[simp]
theorem hoY_fracPullbackMap (f : PtHom X X') (fC : PtHom C C')
    (hsq : PtHom.comp κ' f = PtHom.comp fC κ) :
    (hoY (rQ κ') (lQ C')).comp (fracPullbackMap f fC hsq) =
      (lsMap.{u} SQ f).comp (hoY (rQ κ) (lQ C)) :=
  rfl

/-- **Strict naturality of `θ`.** -/
theorem fracPullbackMap_theta (f : PtHom X X') (fC : PtHom C C')
    (hsq : PtHom.comp κ' f = PtHom.comp fC κ) :
    (fracPullbackMap f fC hsq).comp (theta κ) = (theta κ').comp f.toFun := by
  refine ContinuousMap.ext fun x => Subtype.ext (Prod.ext ?_ ?_)
  · exact (DFunLike.congr_fun (congrArg PtHom.toFun hsq) x).symm
  · exact (DFunLike.congr_fun
      (mappingPathMap_comp_const (lsMap.{u} SQ f) (lsMap.{u} SQ fC) (rQ_square f fC hsq))
      (eta.{u} SQ X x) :)

variable (p : ℕ) [hp : Fact p.Prime]

/-- **Naturality of the comparison up to pointed homotopy.** For maps `g : X_(p) → P`,
`g' : X'_(p) → P'` as in `fracture_equivalence`, `P(f) ∘ g ≃ g' ∘ L_(p) f` rel the basepoint. -/
theorem fracture_natural [SimplyConnectedSpace X'.carrier] [SimplyConnectedSpace C'.carrier]
    (hX' : IsClosedHEP.{u} ({X'.base} : Set X'.carrier)) (hXc' : HasPointedCWType X'.carrier X'.base)
    (hC' : IsClosedHEP.{u} ({C'.base} : Set C'.carrier)) (hCc' : HasPointedCWType C'.carrier C'.base)
    (hκ' : IsPCompletionMap p κ')
    (f : PtHom X X') (fC : PtHom C C') (hsq : PtHom.comp κ' f = PtHom.comp fC κ)
    (g : C(LS.{u} (SP p) X, FracPullback κ)) (hg0 : g (lsBase.{u} (SP p) X) = theta κ X.base)
    (hg : HomotopicRel (g.comp (eta.{u} (SP p) X)) (theta κ) {X.base})
    (g' : C(LS.{u} (SP p) X', FracPullback κ')) (hg0' : g' (lsBase.{u} (SP p) X') = theta κ' X'.base)
    (hg' : HomotopicRel (g'.comp (eta.{u} (SP p) X')) (theta κ') {X'.base}) :
    HomotopicRel ((fracPullbackMap f fC hsq).comp g) (g'.comp (lsMap.{u} (SP p) f))
      {lsBase.{u} (SP p) X} := by
  have := simplyConnected_fracture p hX' hXc' hC' hCc' κ' hκ'
  have hZ : ∀ k : ℕ, Nonempty (Module (PLocal.R p)
      (Additive (π_ (k + 2) (FracPullback κ') (theta κ' X'.base)))) := fun k =>
    NilpotentLocalization.nonempty_module_of_isLocal (SP p) (eP p)
      (isLocal_fracture p hX' hXc' hC' hCc' κ' hκ' k)
  have hinit := NilpotentLocalization.localization_initial (SP p) (eP p) X (FracPullback κ')
    (theta κ' X'.base) hZ
  have hb' : theta κ' (f.toFun X.base) = theta κ' X'.base := by rw [f.map_base]
  have h1 : (fracPullbackMap f fC hsq).comp g (lsBase.{u} (SP p) X) = theta κ' X'.base := by
    change fracPullbackMap f fC hsq (g (lsBase.{u} (SP p) X)) = _
    rw [hg0]
    exact (DFunLike.congr_fun (fracPullbackMap_theta f fC hsq) X.base).trans hb'
  have h2 : (g'.comp (lsMap.{u} (SP p) f)) (lsBase.{u} (SP p) X) = theta κ' X'.base := by
    change g' (lsMap.{u} (SP p) f (lsBase.{u} (SP p) X)) = _
    rw [lsMap_base, hg0']
  refine hinit.2.1 _ _ h1 h2 ?_
  -- both composites restrict to `θ' ∘ f`
  have ha : HomotopicRel (((fracPullbackMap f fC hsq).comp g).comp (eta.{u} (SP p) X))
      ((theta κ').comp f.toFun) {X.base} := by
    obtain ⟨H⟩ := hg
    refine ⟨(H.compContinuousMap (fracPullbackMap f fC hsq)).cast rfl ?_⟩
    exact fracPullbackMap_theta f fC hsq
  have hb : HomotopicRel ((g'.comp (lsMap.{u} (SP p) f)).comp (eta.{u} (SP p) X))
      ((theta κ').comp f.toFun) {X.base} := by
    obtain ⟨H⟩ := hg'
    exact ⟨StrictLocalizationUniversality.HomotopyRel.precomp H f.toFun f.map_base⟩
  exact ha.trans hb.symm

end StableAdams.ArithmeticFractureSquare.ArithmeticFracture
