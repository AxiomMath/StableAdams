module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Transport of `π₂(kuGeom)` to the actual level-one space `sGamma(𝟏)`, and homotopy groups along weak equivalences

* `basedHomotopyGroupMap_comp`, **`homotopyMulEquiv`**: mutually inverse based maps give a group isomorphism
  `π_N(X, x) ≃* π_N(Y, y)`;
* **`realIsoMulEquiv`**: an isomorphism of pointed simplicial sets gives `π_N(|X|, ∗) ≃* π_N(|Y|, ∗)` of realizations
  (`realBase_naturality`);
* **`kuPiTwoEquiv : π₂(kuGeom) ≃+ π₂(|sGamma(𝟏)|, ∗)`**: `kuStableIso 2` followed by
  `nablaZeroIso : ∇(sGamma)₀ ≅ sGamma(𝟏)`;
* **`weakMulEquiv`**: a Kan–Quillen weak equivalence `f : A ⟶ B` (`SSetW.IsWeakEquivalence`:
  `|f|` a weak homotopy equivalence) gives `π_{n+1}(|A|, x) ≃* π_{n+1}(|B|, |f| x)` at every point `x`, the form in
  which the level-one zigzag `sGamma(𝟏) ≅ B_sing S⁻¹𝒰 ← B_sing 𝒯fr → Sing T` (`frZigzag_weak`) acts.
-/

noncomputable section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open scoped Topology.Homotopy

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

section Based

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {N : Type*}

theorem basedHomotopyGroupMap_comp (g : C(X, Y)) (h : C(Y, Z)) {x : X} {y : Y} {z : Z} (hg : g x = y) (hh : h y = z)
    (a : HomotopyGroup N X x) :
    basedHomotopyGroupMap h hh (basedHomotopyGroupMap g hg a) =
      basedHomotopyGroupMap (h.comp g) (by rw [ContinuousMap.comp_apply, hg, hh]) a := by
  induction a using Quotient.inductionOn with | h p => rfl

theorem basedHomotopyGroupMap_id_of {g : C(X, X)} (hid : ∀ t, g t = t) {x : X} (hg : g x = x)
    (a : HomotopyGroup N X x) : basedHomotopyGroupMap g hg a = a := by
  induction a using Quotient.inductionOn with | h p => ?_
  exact congrArg _ (Subtype.ext (ContinuousMap.ext fun t => hid _))

/-- **Mutually inverse based maps give an isomorphism of homotopy groups.** -/
def homotopyMulEquiv [DecidableEq N] [Nonempty N] (g : C(X, Y)) (g' : C(Y, X)) (hgg : ∀ t, g' (g t) = t)
    (hgg' : ∀ t, g (g' t) = t) {x : X} {y : Y} (hg : g x = y) :
    HomotopyGroup N X x ≃* HomotopyGroup N Y y where
  toFun := basedHomotopyGroupHom g hg
  invFun := basedHomotopyGroupHom g' (by rw [← hg, hgg])
  left_inv a := by
    change basedHomotopyGroupMap g' _ (basedHomotopyGroupMap g hg a) = a
    rw [basedHomotopyGroupMap_comp]
    exact basedHomotopyGroupMap_id_of hgg _ a
  right_inv a := by
    change basedHomotopyGroupMap g _ (basedHomotopyGroupMap g' _ a) = a
    rw [basedHomotopyGroupMap_comp]
    exact basedHomotopyGroupMap_id_of hgg' _ a
  map_mul' := map_mul _

end Based

/-- **An isomorphism of pointed simplicial sets gives isomorphic homotopy groups of realizations.** -/
def realIsoMulEquiv {A B : PtSSet.{0}} (e : A ≅ B) (n : ℕ) :
    HomotopyGroup (Fin (n + 1)) (SSet.toTop.obj (PtSSet.toSSet.obj A)) (PtSSet.realBase A) ≃*
      HomotopyGroup (Fin (n + 1)) (SSet.toTop.obj (PtSSet.toSSet.obj B)) (PtSSet.realBase B) :=
  homotopyMulEquiv (SSet.toTop.map (PtSSet.toSSet.map e.hom)).hom (SSet.toTop.map (PtSSet.toSSet.map e.inv)).hom
    (fun t => by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp, e.hom_inv_id,
        CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]; rfl)
    (fun t => by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp, e.inv_hom_id,
        CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]; rfl)
    (realBase_naturality e.hom)

/-- **A weak equivalence of simplicial sets is an isomorphism on every homotopy group of the realizations.** -/
def weakMulEquiv {A B : SSet.{0}} (f : A ⟶ B) (hf : SSetW.IsWeakEquivalence f) (n : ℕ)
    (x : SSet.toTop.obj A) :
    HomotopyGroup (Fin (n + 1)) (SSet.toTop.obj A) x ≃*
      HomotopyGroup (Fin (n + 1)) (SSet.toTop.obj B) ((SSet.toTop.map f).hom x) :=
  MulEquiv.ofBijective (basedHomotopyGroupHom (SSet.toTop.map f).hom rfl) (by
    have h := hf.2 n x
    convert h using 1
    funext a
    induction a using Quotient.inductionOn with | h p => rfl)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
