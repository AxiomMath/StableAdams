module

public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.NormalizedPiece
public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Tower.FiberSquare
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.UnderlyingKanComplex
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.FiniteDimensionalLifting
import StableAdams.AlgebraicTopology.SimplicialModule.MappingSpace.Adjunction
import StableAdams.AlgebraicTopology.SimplicialModule.MappingSpace.BoundaryExtension
import StableAdams.AlgebraicTopology.SimplicialModule.MappingSpace.SplitSurjectionLifting
import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Tower.Fibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Lifting against one stage of the Tot tower

For a cosimplicial simplicial set `Z` and `n = s + 1`:

* `latchPart_matchMapAt`: the latching and matching parts of a family on `Δ_{<n}` are compatible
  (`ℓ ≫ m = (Δ[r] ◁ ∂Δ[n].ι) ≫ m'`), i.e. the bottom map of the fibre square lands in compatible
  pairs;
* **`hasLiftingProperty_totSSucc_of_matchMap`**: `Tot_{s+1} Z ⟶ Tot_s Z` lifts against
  `∂Δ[k] ⟶ Δ[k]` as soon as the matching map `Z^n ⟶ M^n Z` lifts against the pushout-product
  inclusion `(∂Δ[k] ⊗ Δ[n]) ∪ (Δ[k] ⊗ ∂Δ[n]) ⟶ Δ[k] ⊗ Δ[n]` (fibre square + adjunction);
* **`hasLiftingProperty_totSSucc_of_homology`**: for `Z` with a linear structure `L`, if the
  normalized piece `N^{s+1} = normS L s` has `H_j = 0` for all `j ≤ k + s`, then
  `Tot_{s+1} Z ⟶ Tot_s Z` lifts against `∂Δ[k] ⟶ Δ[k]` (the matching map is a split linear
  surjection with kernel `N^{s+1}`, and the pushout-product inclusion has cells of dimension
  `≤ k + s + 1`).
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness

open StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.BKCoefficient StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization
  StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.SimplexReedy SSet
  StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized StableAdams.ArithmeticFractureSquare.Reedy
  StableAdams.ArithmeticFractureSquare.CosimplicialReedyFibrancy.Reedy

variable (Z : CosimplicialObject SSet.{u})

lemma latchPart_matchMapAt_kappa (n : ℕ) {r : SimplexCategory}
    (w : (degLT n).ι ⋙ cyl.{u}.obj r ⟶ (degLT n).ι ⋙ Z) :
    latchPart Z n w ≫ matchMapAt reedy Z (deg_eq n).le =
      (latchIso n r).inv ≫ kappa reedy (restr reedy (cyl.{u}.obj r) n) (deg_eq n).le ≫
        matchingMap reedy w (deg_eq n).le := by
  unfold latchPart
  rw [Category.assoc, Category.assoc, latchMapAt_matchMapAt, ← kappa_natural]

/-- Compatibility of the latching and matching parts of a family on `Δ_{<n}`. -/
lemma latchPart_matchMapAt (n : ℕ) {r : SimplexCategory}
    (w : (degLT n).ι ⋙ cyl.{u}.obj r ⟶ (degLT n).ι ⋙ Z) :
    latchPart Z n w ≫ matchMapAt reedy Z (deg_eq n).le =
      SSet.stdSimplex.{u}.obj r ◁ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ matchPart Z n w := by
  have this := congrArg (fun g => g ≫ matchMapAt reedy (cyl.{u}.obj r) (deg_eq n).le ≫
    matchingMap reedy w (deg_eq n).le) (latchIso_hom_latchMap n r)
  have h4 : (latchIso n r).hom ≫ (SSet.stdSimplex.{u}.obj r ◁
      (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ matchPart Z n w) =
      kappa reedy (restr reedy (cyl.{u}.obj r) n) (deg_eq n).le ≫
        matchingMap reedy w (deg_eq n).le :=
    (Category.assoc _ _ _).symm.trans (this.trans (by
      rw [← Category.assoc, latchMapAt_matchMapAt]))
  exact (latchPart_matchMapAt_kappa Z n w).trans ((Iso.inv_comp_eq _).2 h4.symm)

/-- **One stage of the Tot tower**, reduced to the matching map. -/
theorem hasLiftingProperty_totSSucc_of_matchMap (s k : ℕ)
    (h : HasLiftingProperty
      (Subcomplex.unionProd (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex)
        (∂Δ[s + 1] : (Δ[s + 1] : SSet.{u}).Subcomplex)).ι
      (matchMapAt reedy Z (deg_eq (s + 1)).le)) :
    HasLiftingProperty (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ((totSSucc s).app Z) := by
  refine ⟨fun {t b} sq => ?_⟩
  have P := totSSucc_isPullback Z s
  let y₀ := t ≫ totStageTop Z (s + 1)
  let v := b ≫ totSSuccBot Z s
  let Y₀ := fromMapS y₀
  let V₁ := fromMapS (v ≫ fst _ _)
  let V₂ := fromMapS (v ≫ snd _ _)
  have hw : y₀ ≫ totStageRight Z (s + 1) = (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ v := by
    simp only [y₀, v, Category.assoc]
    rw [P.w, ← Category.assoc, sq.w, Category.assoc]
  have e : ∀ {T : SSet.{u}} (g : mapS (∂Δ[s + 1] : SSet.{u}) (Z.obj ⦋s + 1⦌) ⊗
      mapS Δ[s + 1] (matchObj Z (s + 1)) ⟶ T),
      (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ v ≫ g = y₀ ≫ totStageRight Z (s + 1) ≫ g := by
    intro T g
    rw [← Category.assoc, ← hw, Category.assoc]
  have h1 : (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ▷ (∂Δ[s + 1] : SSet.{u}) ≫ V₁ =
      (∂Δ[k] : SSet.{u}) ◁ (∂Δ[s + 1] : (Δ[s + 1] : SSet.{u}).Subcomplex).ι ≫ Y₀ := by
    simp only [V₁, Y₀]
    rw [← fromMapS_comp_left, e, fromMapS_totStageRight_fst]
  have h2 : Y₀ ≫ matchMapAt reedy Z (deg_eq (s + 1)).le = (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ▷ Δ[s + 1] ≫ V₂ := by
    simp only [V₂, Y₀]
    rw [← fromMapS_comp_left, e, fromMapS_totStageRight_snd]
  have h3 : V₁ ≫ matchMapAt reedy Z (deg_eq (s + 1)).le = Δ[k] ◁ (∂Δ[s + 1] : (Δ[s + 1] : SSet.{u}).Subcomplex).ι ≫ V₂ := by
    refine NatTrans.ext (funext fun r => TypeCat.homEquiv.injective (funext fun z => ?_))
    exact congrArg (fun g => g.app r (idSimp r, z.2))
      (latchPart_matchMapAt Z (s + 1) ((totPLtSuccIso s).inv.app Z |>.app r (b.app r z.1)))
  let U := Subcomplex.unionProd (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex)
    (∂Δ[s + 1] : (Δ[s + 1] : SSet.{u}).Subcomplex)
  have PU := Subcomplex.unionProd.isPushout (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex)
    (∂Δ[s + 1] : (Δ[s + 1] : SSet.{u}).Subcomplex)
  let a : (U : SSet.{u}) ⟶ Z.obj ⦋s + 1⦌ := PU.desc V₁ Y₀ h1
  have sqU : CommSq a U.ι (matchMapAt reedy Z (deg_eq (s + 1)).le) V₂ := ⟨by
    apply PU.hom_ext
    · rw [PU.inl_desc_assoc, Subcomplex.unionProd.ι₁_ι_assoc, h3]
    · rw [PU.inr_desc_assoc, Subcomplex.unionProd.ι₂_ι_assoc, h2]⟩
  let Yl := sqU.lift
  have hYl₁ : Δ[k] ◁ (∂Δ[s + 1] : (Δ[s + 1] : SSet.{u}).Subcomplex).ι ≫ Yl = V₁ := by
    rw [← Subcomplex.unionProd.ι₁_ι, Category.assoc, sqU.fac_left, PU.inl_desc]
  have hYl₂ : (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ▷ Δ[s + 1] ≫ Yl = Y₀ := by
    rw [← Subcomplex.unionProd.ι₂_ι, Category.assoc, sqU.fac_left, PU.inr_desc]
  let y := toMapS Yl
  have hy : y ≫ totStageRight Z (s + 1) = v := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · apply fromMapS_injective
      rw [Category.assoc, fromMapS_totStageRight_fst, fromMapS_toMapS, hYl₁]
    · apply fromMapS_injective
      rw [Category.assoc, fromMapS_totStageRight_snd, fromMapS_toMapS]
      exact sqU.fac_right
  have hy₀ : (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ y = y₀ := by
    apply fromMapS_injective
    rw [fromMapS_comp_left, fromMapS_toMapS, hYl₂]
  exact ⟨⟨{ l := P.lift y b hy
            fac_left := by
              apply P.hom_ext
              · rw [Category.assoc, P.lift_fst, hy₀]
              · rw [Category.assoc, P.lift_snd, sq.w]
            fac_right := P.lift_snd _ _ _ }⟩⟩

section Linear

variable {R : Type u} [Ring R] {Z} (L : LinearStructure R Z)

/-- The matching map of a linear cosimplicial simplicial set lifts against `j` whenever
`U (N^{m+1}) ⟶ *` does. -/
theorem hasLiftingProperty_matchMapAt_of_linear (m : ℕ) {P Q : SSet.{u}} (j : P ⟶ Q)
    [HasLiftingProperty j (terminal.from (U (normS L m)))] :
    HasLiftingProperty j (matchMapAt reedy Z (deg_eq (m + 1)).le) :=
  hasLiftingProperty_of_split (L.matchingMapMod m) (L.matchingSection m)
    (L.matchingSection_spec m) _ (L.e (m + 1)) (L.matchingIso m ≪≫ matchFIso Z m) (by
      change (L.e (m + 1)).hom ≫ matchMap reedy Z ⦋m + 1⦌ = _
      rw [← matchingMapSSet_matchFIso, ← Category.assoc, ← L.matchingIso_comm, Iso.trans_hom,
        Category.assoc]) j

/-- **One stage of the Tot tower, homological form.** If `N^{s+1} = normS L s` has vanishing
Moore homology in all degrees `≤ k + s`, then `Tot_{s+1} Z ⟶ Tot_s Z` has the right lifting
property against `∂Δ[k] ⟶ Δ[k]`. -/
theorem hasLiftingProperty_totSSucc_of_homology (s k : ℕ)
    (hN : ∀ j ≤ k + s, Subsingleton ((moore (normS L s)).homology j)) :
    HasLiftingProperty (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ((totSSucc s).app Z) := by
  have : HasLiftingProperty
      (Subcomplex.unionProd (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex)
        (∂Δ[s + 1] : (Δ[s + 1] : SSet.{u}).Subcomplex)).ι
      (terminal.from (U (normS L s))) :=
    hasLiftingProperty_of_mono_of_hasDimensionLE _ (k + (s + 1)) _ fun d hd =>
      hasLiftingProperty_boundary_U d fun m hm => hN m (by omega)
  exact hasLiftingProperty_totSSucc_of_matchMap Z s k
    (hasLiftingProperty_matchMapAt_of_linear L s _)

end Linear

end StableAdams.ArithmeticFractureSquare.BKCompleteness
