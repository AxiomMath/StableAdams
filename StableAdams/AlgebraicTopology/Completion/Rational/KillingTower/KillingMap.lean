module

public import Mathlib.Algebra.Field.ULift
public import StableAdams.AlgebraicTopology.Completion.Rational.KillingTower.ModuleKillingMap
public import StableAdams.AlgebraicTopology.Completion.Rational.SimplyConnected
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.Rational.KillingTower.UnitHomotopyFirstDegree
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.ArbitraryVertex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rational killing map

For a Kan complex `B` with one component, `π_{j+1}(B) = 1` for `j ≤ c` at every vertex and
uniquely divisible `π_{c+2}(B, b₀)`, let `W = H_{c+2}(N V B)` and `G = Γ(W[c+2])`. The **killing
map** is the composite

  `ratKillMap B b₀ c : B ⟶ ℚ_∞ B ⟶ Tot_0 ≅ U(V B) ⟶ U G`

of the unit, the projection to `Tot_0`, `ratTot0Iso` and `U (dkKillMap (V B) (c+2))`.

* `kG_homology`: `H_j(N G) = 0` for `j ≠ c + 2`;
* **`bijective_mapπ_ratKillMap`**: `ratKillMap` is bijective on `π_{c+2}` at `b₀`.
-/

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen
  StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine StableAdams.ArithmeticFractureSquare.Reedy
  StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution StableAdams.ArithmeticFractureSquare.Totalization SSet StableAdams.ArithmeticFractureSquare.BKRational
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution

variable (B : SSet.{u}) (b₀ : B _⦋0⦌) (c : ℕ)

/-- The Eilenberg–Mac Lane module killing `π_{c+2}`. -/
abbrev kG : SimplicialObject (ModuleCat.{u} Qu.{u}) :=
  emModule ((moore (V Qu.{u} B)).homology (c + 2)) (c + 2)

lemma kG_homology (j : ℕ) (hj : j ≠ c + 2) : Subsingleton ((moore (kG B c)).homology j) :=
  subsingleton_of_isZero (isZero_emHomology _ hj)

/-- **The killing map.** -/
def ratKillMap : B ⟶ StableAdams.ArithmeticFractureSquare.SimplicialModel.U (kG B c) :=
  ((ratCompletionUnit B ≫ (totToTotS 0).app (resolution (simplicialMonad Qu.{u}) B)) ≫
    (ratTot0Iso B b₀).hom) ≫ Umap (dkKillMap (V Qu.{u} B) (c + 2))

/-- **The killing map is bijective on `π_{c+2}`.** -/
theorem bijective_mapπ_ratKillMap [KanComplex B] (h0 : Subsingleton B.π₀)
    (hc : ∀ j < c + 1, ∀ y, Subsingleton (KanCx.π B (j + 1) y))
    (hd : UniquelyDivisible (KanCx.π B (c + 2) b₀)) :
    Function.Bijective (KanCx.mapπ (ratKillMap B b₀ c) rfl :
      KanCx.π B (c + 2) b₀ → KanCx.π _ (c + 2) ((ratKillMap B b₀ c).app _ b₀)) := by
  let _ := kanComplex_ratCompletion B b₀
  let _ : KanComplex (Tot.obj (resolution (simplicialMonad Qu.{u}) B)) :=
    kanComplex_ratCompletion B b₀
  let L := Lres (R := Qu.{u}) B b₀
  let _ := totS_kanComplex (reedyFib_of_linear L) 0
  have hY := reducedHomology_vanish_of_connected B b₀ h0 (c + 1) hc
  -- the unit
  have h1 := bijective_mapπ_ratCompletionUnit B b₀ c h0 hc hd
  -- `Tot ⟶ Tot_0`
  have hconn := isConnectedMap_totToTotS_Qu B b₀ (c + 1) (by omega) hY 0
  let η : B ⟶ Tot.obj (resolution (simplicialMonad Qu.{u}) B) := ratCompletionUnit B
  let t := (totToTotS 0).app (resolution (simplicialMonad Qu.{u}) B)
  let e := (ratTot0Iso B b₀).hom
  let k := Umap (dkKillMap (V Qu.{u} B) (c + 2))
  have h2 := hconn.bijective_π (c + 1) (η.app _ b₀) (by omega)
  -- `ratTot0Iso`
  have h3 := mapπ_bijective_of_iso (ratTot0Iso B b₀) (c + 2) (t.app _ (η.app _ b₀))
  -- `U (dkKillMap)`
  have h4 : Function.Bijective (KanCx.mapπ k rfl : KanCx.π _ (c + 2) (e.app _ (t.app _
      (η.app _ b₀))) → KanCx.π _ (c + 2) _) := by
    have hH := isIso_homologyMap_dkKillMap (V Qu.{u} B) (c + 2)
    have hb : Function.Bijective (HomologicalComplex.homologyMap
        ((normalizedMooreComplex (ModuleCat.{u} Qu.{u})).map (dkKillMap (V Qu.{u} B) (c + 2)))
          (c + 2)).hom :=
      (ConcreteCategory.bijective_of_isIso _)
    have hsq : ⇑(vertexEquiv (kG B c) (c + 1) (k.app _ (e.app _ (t.app _ (η.app _ b₀))))) ∘
        (KanCx.mapπ k rfl) = (HomologicalComplex.homologyMap
          ((normalizedMooreComplex (ModuleCat.{u} Qu.{u})).map (dkKillMap (V Qu.{u} B) (c + 2)))
            (c + 2)).hom ∘ ⇑(vertexEquiv (V Qu.{u} B) (c + 1) (e.app _ (t.app _ (η.app _ b₀)))) :=
      funext fun s => vertexEquiv_naturality (c + 1) (dkKillMap (V Qu.{u} B) (c + 2)) _ s
    have h5 : Function.Bijective (⇑(vertexEquiv (kG B c) (c + 1)
        (k.app _ (e.app _ (t.app _ (η.app _ b₀))))) ∘ (KanCx.mapπ k rfl)) := by
      rw [hsq]
      exact hb.comp (vertexEquiv _ _ _).bijective
    exact (Function.Bijective.of_comp_iff' (vertexEquiv _ _ _).bijective _).1 h5
  have hcomp : (KanCx.mapπ (ratKillMap B b₀ c) rfl : KanCx.π B (c + 2) b₀ → _) =
      (KanCx.mapπ k rfl) ∘ (KanCx.mapπ e rfl) ∘ (KanCx.mapπ t rfl) ∘ (KanCx.mapπ η rfl) := by
    funext s
    change _ = KanCx.mapπ k rfl (KanCx.mapπ e rfl (KanCx.mapπ t rfl (KanCx.mapπ η rfl s)))
    rw [KanCx.mapπ_comp η t, KanCx.mapπ_comp (η ≫ t) e, KanCx.mapπ_comp ((η ≫ t) ≫ e) k]
    rfl
  rw [hcomp]
  exact h4.comp (h3.comp (h2.comp h1))

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing
