module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottSpectrum.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.CategoryTheory.Limits.HasLimits
import all TauCeti.Topology.Homotopy.Extension.Basic
public import StableAdams.AlgebraicTopology.KTheory.AdamsOperation.Telescope.NaturalOperation
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottMap.WellPointed
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pointed singular maps, based multiplication by `q`, and loop maps

* `ptSingMap f hf`: the pointed singular map of a based continuous map;
* **`based_of_tb`**: a self-map of `T` whose value at `tb` is joined to `tb` is homotopic to one
  fixing `tb` (`hep_tb`);
* **`qBased q`**: multiplication by `q` has a representative fixing `tb`, acting by `q` on the `K⁰`
  classes of compact connected families;
* `loopMap f hf` (`γ ↦ f ∘ γ` on `ΩT`), with `loopMap_base`.
-/

noncomputable section

open CategoryTheory Matrix Set Topology StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.GammaSpaceHomotopyTheory unitInterval Simplicial
open MonoidalCategory
open StableAdams.ArithmeticFractureSquare.ClassicalAdams
open TauCeti

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

/-! ### The pointed singular map -/

section PtSing

variable {X Y Z : TopCat.{0}} {x0 : X} {y0 : Y} {z0 : Z}

/-- The pointed singular map of a based continuous map. -/
def ptSingMap (f : C(X, Y)) (hf : f x0 = y0) : ptSing X x0 ⟶ ptSing Y y0 where
  app K := ⟨fun s => (TopCat.toSSet.map (TopCat.ofHom f)).app K s, by
    change (TopCat.toSSet.map (TopCat.ofHom f)).app K ((X.toSSetObjEquivSet K).symm (ContinuousMap.const _ x0)) =
      (Y.toSSetObjEquivSet K).symm (ContinuousMap.const _ y0)
    rw [toSSet_map_symm]
    congr 1
    exact ContinuousMap.ext fun _ => hf⟩
  naturality K L θ := Pointed.Hom.ext (funext fun s =>
    (ConcreteCategory.congr_hom ((TopCat.toSSet.map (TopCat.ofHom f)).naturality θ) s :))

end PtSing

/-! ### Based classical operations -/

/-- **A self-map of `T` with `h(tb)` joined to `tb` is homotopic to one fixing `tb`.** -/
theorem based_of_tb (h : C(Tel, Tel))
    (hpt : (h.comp (ContinuousMap.const Unit tb)).Homotopic (ContinuousMap.const Unit tb)) :
    ∃ hb : C(Tel, Tel), h.Homotopic hb ∧ hb tb = tb := by
  obtain ⟨F⟩ := hpt
  let HA : C(I × ({tb} : Set Tel), Tel) :=
    ⟨fun p => F (p.1, ()), F.continuous.comp (continuous_fst.prodMk continuous_const)⟩
  have hHA : ∀ a : ({tb} : Set Tel), HA (0, a) = h a := by
    rintro ⟨a, ha⟩
    obtain rfl : a = tb := ha
    exact F.apply_zero ()
  obtain ⟨G, hG0, hGA⟩ := hep_tb h HA hHA
  refine ⟨⟨fun x => G (1, x), G.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    ⟨⟨G, fun x => hG0 x, fun x => rfl⟩⟩, ?_⟩
  change G (1, tb) = tb
  rw [show (tb : Tel) = ((⟨tb, rfl⟩ : ({tb} : Set Tel)) : Tel) from rfl, hGA]
  exact F.apply_one ()

/-- **A based representative of multiplication by `q`.** -/
theorem qBased (q : ℕ) : ∃ qb : C(Tel, Tel),
    (∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X] [Nonempty X] (F : C(X, Tel)),
      kzeroTelEquivS.symm (⟦qb.comp F⟧ : TCls X) = q • kzeroTelEquivS.symm (⟦F⟧ : TCls X)) ∧ qb tb = tb := by
  obtain ⟨qc, hqc⟩ := qTop_cls q
  have hpt : (qc.comp (ContinuousMap.const Unit tb)).Homotopic (ContinuousMap.const Unit tb) := by
    apply Quotient.exact (s := telSetoid _)
    apply kzeroTelEquivS.symm.injective
    rw [hqc, kzero_const_tb, smul_zero]
  obtain ⟨qb, hc, hfix⟩ := based_of_tb qc hpt
  refine ⟨qb, fun X _ _ _ _ F => ?_, hfix⟩
  rw [← hqc]
  exact congrArg _ (Quotient.sound (s := telSetoid _) (hc.symm.comp (ContinuousMap.Homotopic.refl _)))

/-! ### Loop maps -/

/-- `Ωf : γ ↦ f ∘ γ`. -/
def loopMap (f : C(Tel, Tel)) (hf : f tb = tb) : C(TopCat.of loopT, TopCat.of loopT) :=
  ⟨fun γ => ⟨f.comp γ.1, by
      change f (γ.1 0) = tb ∧ f (γ.1 1) = tb
      rw [γ.2.1, γ.2.2, hf]
      exact ⟨rfl, rfl⟩⟩,
    ((ContinuousMap.continuous_postcomp f).comp continuous_subtype_val).subtype_mk _⟩

theorem loopMap_base (f : C(Tel, Tel)) (hf : f tb = tb) : loopMap f hf cLoop = cLoop :=
  Subtype.ext (ContinuousMap.ext fun _ => hf)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
