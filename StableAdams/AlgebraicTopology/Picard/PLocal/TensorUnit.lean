module

public import StableAdams.AlgebraicTopology.Picard.PLocal.FiberVertex
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Picard.PLocal.FiberEquivalence
import StableAdams.AlgebraicTopology.Quasicategory.Localization.HomotopyCategory.Vertices
import StableAdams.AlgebraicTopology.Quasicategory.Core.Relative.LeftFibration
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.LeftFibration
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.MappingSpan
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The tensor and unit relations of the actual `p`-local fibre

Uses the generic `StableAdams.PicardGammaSpace.InvertiblePresentation`
`Tensor`/`Unit`/`IsInvertible` relations.

Generic, for any relative nerve presentation `proj Y → N(Fin_*)`:
* `coreV`, `lifted_coreV`: core vertices at every arity, and coCartesian edges of `p` between fibre vertices are lifts
  in the relative core (`coCartesianEdgeLift`, `leftFibration_isCoCartesian`);
* `fv`, `cylE`, `lifted_fv`: the Segal transport cylinder `cyl α` gives, for every `f : ⟨m⟩ → ⟨n⟩` and
  `v ∈ Y⟨m⟩`, a core lift from `v` to `Y(f) v`;
* **`tensor_fold`**, **`unit_fromZero`**, **`unit_cases`**: the active fold of `v ∈ Y⟨2⟩` is a
  tensor, for the generic `Tensor` relation, of its inert projections; the empty tensor
  `⟨0⟩ → ⟨1⟩` is a unit for the `Unit` relation, and every unit is equivalent to it.

Actual, for `pres p = N(specY W_{J_p}) → N(Fin_*)`:
* `pushA`, `lvn`, `map_lvn` (`Y(α)(ℓP) = ℓ(push_α P)`), `lvn_surjective`, `core_vtx_iff`;
* **`tensor_vtx`**: the fold (the smash of all entries) of a family over `⟨2⟩` is a tensor of its
  inert projections, up to isomorphism in `(W_{J_p})⁻¹`;
* **`unit_vtx`**, **`unit_vtx_cases`**, `emptyFam`, `unitFam`, **`fib1_unitFam`** (its fibre tensor is the sphere
  `𝟙_ CofSp`);
* `fibLoc_iso`: an isomorphism of families in `(W_{J_p})⁻¹ (SObj CofSp 1)` gives an isomorphism of
  their fibre tensors in the ordinary central localization `(W_{J_p})⁻¹ CofSp`.
-/

open CategoryTheory Limits Simplicial Opposite MorphismProperty MonoidalCategory CartesianMonoidalCategory
open StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory SSet

universe u

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.PicardCore

open StableAdams.PicardGammaSpace

section Core

variable {E : SSet.{u}} (q : E ⟶ CoCart.NFin.{u}) (hm : CoCart.IsSymMonPresentation q)

/-- The vertex of the relative core over `⟨n⟩` of a vertex of the strict fibre over `⟨n⟩`
(the generic `InvertiblePresentation.unitVertex` at arbitrary arity). -/
def coreV (n : ℕ) (x : (CoCart.fib q (CoCart.vtx n) : SSet.{u}) _⦋0⦌) :
    InvertibleComponents.vertex (InvertiblePresentation.coreProjection q) n := by
  let := hm.1.1
  let : (CoCart.fib q (CoCart.vtx n) : SSet.{u}).Quasicategory := by
    rw [KanFib.fib_eq]
    exact Span.fib_quasicategory q (CoCart.vtx n)
  exact (ComponentSegal.fibreIso (InvertiblePresentation.coreProjection q) n).hom.app _
    ((RelativeCoreMonoidal.fiberIso q n).inv.app _ (StableAdams.SectionedFibrationClassification.Core.cv x))

theorem coreV_val (n : ℕ) (x : (CoCart.fib q (CoCart.vtx n) : SSet.{u}) _⦋0⦌) :
    (coreV q hm n x).val.val = x.val := rfl

theorem coreV_one (x : (CoCart.fib q (CoCart.vtx 1) : SSet.{u}) _⦋0⦌) :
    coreV q hm 1 x = InvertiblePresentation.unitVertex q hm x := rfl

/-- **A coCartesian edge of the presentation between fibre vertices is a lift in the relative core.** -/
theorem lifted_coreV {m n : ℕ} (f : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)
    (x : (CoCart.fib q (CoCart.vtx m) : SSet.{u}) _⦋0⦌) (y : (CoCart.fib q (CoCart.vtx n) : SSet.{u}) _⦋0⦌)
    (e : (Δ[1] : SSet.{u}) ⟶ E) (he : PrefixSlice.IsCoCartesian q e)
    (hb : e ≫ q = SSet.yonedaEquiv.symm
      (show CoCart.NFin.{u} _⦋1⦌ from ComposableArrows.mk₁ (InvertibleComponents.baseMap f)))
    (h1 : stdSimplex.δ 1 ≫ e = SSet.yonedaEquiv.symm x.val)
    (h0 : stdSimplex.δ 0 ≫ e = SSet.yonedaEquiv.symm y.val) :
    InvertibleComponents.Lifted (InvertiblePresentation.coreProjection q) f (coreV q hm m x) (coreV q hm n y) := by
  let := hm.1.1
  refine ⟨RelativeCore.coCartesianEdgeLift q e he, ?_, ?_, ?_,
    StableAdams.SectionedFibrationClassification.CoCart.leftFibration_isCoCartesian _ (InvertiblePresentation.core_left q hm) _⟩
  · rw [InvertiblePresentation.coreProjection, RelativeCore.coCartesianEdgeLift_ι_assoc, hb]
  · rw [← cancel_mono (RelativeCore.relativeCore q).ι, Category.assoc, RelativeCore.coCartesianEdgeLift_ι, h1]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  · rw [← cancel_mono (RelativeCore.relativeCore q).ι, Category.assoc, RelativeCore.coCartesianEdgeLift_ι, h0]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl

end Core

section RN

open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal RelNerve

variable {Y : CoCart.FinS.{u} ⥤ SSet.{u}} [∀ b, Quasicategory (Y.obj b)]

/-- The vertex of the strict fibre over `⟨n⟩` of a vertex of `Y⟨n⟩`. -/
abbrev fv (n : ℕ) (v : (Y.obj (CoCart.pt n)) _⦋0⦌) : (CoCart.fib (proj Y) (CoCart.vtx n) : SSet.{u}) _⦋0⦌ :=
  (fibIso Y (CoCart.pt n) (CoCart.vtx n) (vtx_eq n)).inv.app _ v

omit [∀ b, Quasicategory (Y.obj b)] in
theorem fv_val (n : ℕ) (v : (Y.obj (CoCart.pt n)) _⦋0⦌) : (fv n v).val = (fiberIncl Y (CoCart.pt n)).app _ v := by
  rw [← fibIso_inv_ι Y (CoCart.pt n) (CoCart.vtx n) (vtx_eq n)]
  rfl

/-- The transport-cylinder edge of a vertex along `α`. -/
abbrev cylE {b c : CoCart.FinS.{u}} (α : b ⟶ c) (v : (Y.obj b) _⦋0⦌) : (Δ[1] : SSet.{u}) ⟶ RN Y :=
  lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ cyl α

omit [∀ b, Quasicategory (Y.obj b)] in
lemma cylE_ep {b : CoCart.FinS.{u}} (v : (Y.obj b) _⦋0⦌) (i : Fin 2) :
    SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) ≫ lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) =
      SSet.yonedaEquiv.symm v ≫ CoCart.vI (Y.obj b) i := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, CoCart.vI, Category.comp_id, SSet.comp_const, SSet.yonedaEquiv_symm_zero]
  · simp only [Category.assoc, lift_snd, CoCart.vI, Category.comp_id, SSet.comp_const]
    rw [← SSet.yonedaEquiv_symm_zero]
    exact (SSet.yonedaEquiv.symm_apply_apply _).symm

theorem cylE_coCart {b c : CoCart.FinS.{u}} (α : b ⟶ c) (v : (Y.obj b) _⦋0⦌) :
    PrefixSlice.IsCoCartesian (proj Y) (cylE α v) := by
  have h := cyl_edge_isCoCartesian α (SSet.yonedaEquiv.symm v)
  rwa [Equiv.apply_symm_apply] at h

omit [∀ b, Quasicategory (Y.obj b)] in
theorem cylE_proj {b c : CoCart.FinS.{u}} (α : b ⟶ c) (v : (Y.obj b) _⦋0⦌) :
    cylE α v ≫ proj Y = SSet.yonedaEquiv.symm (show CoCart.NFin.{u} _⦋1⦌ from ComposableArrows.mk₁ α) := by
  rw [cylE, Category.assoc, cyl_proj, ← Category.assoc, lift_snd, Category.id_comp]

omit [∀ b, Quasicategory (Y.obj b)] in
theorem cylE_src {b c : CoCart.FinS.{u}} (α : b ⟶ c) (v : (Y.obj b) _⦋0⦌) :
    stdSimplex.δ 1 ≫ cylE α v = SSet.yonedaEquiv.symm ((fiberIncl Y b).app _ v) := by
  rw [cylE, ← Category.assoc]
  have ep0 := cylE_ep v 0
  rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 by ext j; fin_cases j; rfl] at ep0
  change stdSimplex.δ 1 ≫ lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) =
    SSet.yonedaEquiv.symm v ≫ CoCart.vI (Y.obj b) 0 at ep0
  rw [ep0, Category.assoc, cyl_zero, SSet.yonedaEquiv_symm_comp]

omit [∀ b, Quasicategory (Y.obj b)] in
theorem cylE_tgt {b c : CoCart.FinS.{u}} (α : b ⟶ c) (v : (Y.obj b) _⦋0⦌) :
    stdSimplex.δ 0 ≫ cylE α v = SSet.yonedaEquiv.symm ((fiberIncl Y c).app _ ((Y.map α).app _ v)) := by
  rw [cylE, ← Category.assoc]
  have ep1 := cylE_ep v 1
  rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 by ext j; fin_cases j; rfl] at ep1
  change stdSimplex.δ 0 ≫ lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) =
    SSet.yonedaEquiv.symm v ≫ CoCart.vI (Y.obj b) 1 at ep1
  rw [ep1, Category.assoc, cyl_one, ← Category.assoc, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]

variable (hm : CoCart.IsSymMonPresentation (proj Y))

/-- **Transport in the relative core of a relative nerve**: the core vertex of `v ∈ Y⟨m⟩` lifts along `f` to the
core vertex of `Y(f) v`. -/
theorem lifted_fv {m n : ℕ} (f : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (v : (Y.obj (CoCart.pt m)) _⦋0⦌) :
    InvertibleComponents.Lifted (InvertiblePresentation.coreProjection (proj Y)) f (coreV (proj Y) hm m (fv m v))
      (coreV (proj Y) hm n (fv n ((Y.map (InvertibleComponents.baseMap f)).app _ v))) :=
  lifted_coreV (proj Y) hm f _ _ (cylE (InvertibleComponents.baseMap f) v) (cylE_coCart _ v) (cylE_proj _ v)
    (by rw [cylE_src, fv_val]) (by rw [cylE_tgt, fv_val])

/-- Every vertex of the relative core over `⟨n⟩` is the core vertex of a vertex of `Y⟨n⟩`. -/
theorem coreV_surjective (n : ℕ) (w : InvertibleComponents.vertex (InvertiblePresentation.coreProjection (proj Y)) n) :
    ∃ v : (Y.obj (CoCart.pt n)) _⦋0⦌, coreV (proj Y) hm n (fv n v) = w := by
  let := hm.1.1
  let : (CoCart.fib (proj Y) (CoCart.vtx n) : SSet.{u}).Quasicategory := by
    rw [KanFib.fib_eq]
    exact Span.fib_quasicategory (proj Y) (CoCart.vtx n)
  let w' := (ComponentSegal.fibreIso (InvertiblePresentation.coreProjection (proj Y)) n).inv.app _ w
  let z := ((RelativeCoreMonoidal.fiberIso (proj Y) n).hom.app _ w').val
  refine ⟨(fibIso Y (CoCart.pt n) (CoCart.vtx n) (vtx_eq n)).hom.app _ z, ?_⟩
  have hz : fv n ((fibIso Y (CoCart.pt n) (CoCart.vtx n) (vtx_eq n)).hom.app _ z) = z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (fibIso Y (CoCart.pt n) (CoCart.vtx n) (vtx_eq n)).hom_inv_id _) z
  rw [hz]
  rfl

/-- Equivalence of fibre vertices over `⟨1⟩` is equality of their classes in the relative core. -/
theorem eqRel_iff_core (x y : (CoCart.fib (proj Y) (CoCart.vtx 1) : SSet.{u}) _⦋0⦌) :
    letI := hm.1.1
    letI : (CoCart.fib (proj Y) (CoCart.vtx 1) : SSet.{u}).Quasicategory := by
      rw [KanFib.fib_eq]
      exact Span.fib_quasicategory (proj Y) (CoCart.vtx 1)
    CTest.EqRel (CoCart.fib (proj Y) (CoCart.vtx 1) : SSet.{u}) x y ↔
      π₀.mk (coreV (proj Y) hm 1 x) = π₀.mk (coreV (proj Y) hm 1 y) := by
  letI := hm.1.1
  letI : (CoCart.fib (proj Y) (CoCart.vtx 1) : SSet.{u}).Quasicategory := by
    rw [KanFib.fib_eq]
    exact Span.fib_quasicategory (proj Y) (CoCart.vtx 1)
  letI := LeftFibTot.fib_kan (InvertiblePresentation.coreProjection (proj Y))
    (InvertiblePresentation.core_left (proj Y) hm) (CommaRect.bv (CoCart.pt 1))
  exact (InvertiblePresentation.unitVertex_equivalence_iff (proj Y) hm x y).symm.trans
    (InvertibleComponents.kan_components_iff _ _).symm

/-- The inert projections and the fold of `⟨2⟩`. -/
abbrev pr0 : CoCart.pt.{u} 2 ⟶ CoCart.pt 1 := InvertibleComponents.baseMap (StableAdams.GammaSpaceHomotopyTheory.FinPt.proj 2 0)
abbrev pr1 : CoCart.pt.{u} 2 ⟶ CoCart.pt 1 := InvertibleComponents.baseMap (StableAdams.GammaSpaceHomotopyTheory.FinPt.proj 2 1)
abbrev fold2 : CoCart.pt.{u} 2 ⟶ CoCart.pt 1 := InvertibleComponents.baseMap (StableAdams.GammaSpaceHomotopyTheory.FinPt.fold 2)
abbrev unit0 : CoCart.pt.{u} 0 ⟶ CoCart.pt 1 := InvertibleComponents.baseMap (StableAdams.GammaSpaceHomotopyTheory.FinPt.fromZero _)

/-- **The tensor relation along the active fold.** If `x`, `y` are equivalent to the inert projections of
`v ∈ Y⟨2⟩`, then `Y(fold) v` is a tensor of `x` and `y`. -/
theorem tensor_fold (v : (Y.obj (CoCart.pt 2)) _⦋0⦌) (x y : (CoCart.fib (proj Y) (CoCart.vtx 1) : SSet.{u}) _⦋0⦌)
    (hx : π₀.mk (coreV (proj Y) hm 1 x) = π₀.mk (coreV (proj Y) hm 1 (fv 1 ((Y.map pr0).app _ v))))
    (hy : π₀.mk (coreV (proj Y) hm 1 y) = π₀.mk (coreV (proj Y) hm 1 (fv 1 ((Y.map pr1).app _ v)))) :
    InvertiblePresentation.Tensor (proj Y) hm x y (fv 1 ((Y.map fold2).app _ v)) :=
  ⟨coreV (proj Y) hm 2 (fv 2 v),
    (InvertibleComponents.lifted_component _ (InvertiblePresentation.core_left (proj Y) hm) _ _ _ (lifted_fv hm _ v)).trans hx.symm,
    (InvertibleComponents.lifted_component _ (InvertiblePresentation.core_left (proj Y) hm) _ _ _ (lifted_fv hm _ v)).trans hy.symm,
    lifted_fv hm _ v⟩

/-- **The unit relation along the empty tensor** `⟨0⟩ → ⟨1⟩`. -/
theorem unit_fromZero (v : (Y.obj (CoCart.pt 0)) _⦋0⦌) :
    InvertiblePresentation.Unit (proj Y) hm (fv 1 ((Y.map unit0).app _ v)) :=
  ⟨_, lifted_fv hm _ v⟩

/-- **Every unit is equivalent to the empty tensor of every vertex over `⟨0⟩`.** -/
theorem unit_cases (x : (CoCart.fib (proj Y) (CoCart.vtx 1) : SSet.{u}) _⦋0⦌)
    (h : InvertiblePresentation.Unit (proj Y) hm x) (v : (Y.obj (CoCart.pt 0)) _⦋0⦌) :
    π₀.mk (coreV (proj Y) hm 1 x) = π₀.mk (coreV (proj Y) hm 1 (fv 1 ((Y.map unit0).app _ v))) :=
  (InvertibleComponents.unit_component _ (InvertiblePresentation.core_left (proj Y) hm) (InvertiblePresentation.core_monoidal (proj Y) hm) _ h).trans
    (InvertibleComponents.unit_component _ (InvertiblePresentation.core_left (proj Y) hm) (InvertiblePresentation.core_monoidal (proj Y) hm) _
      (unit_fromZero hm v)).symm

end RN

section Actual

open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.ConnectiveComplexKTheory.SymStab
  StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy RelNerve

variable (p : ℕ)

/-- The pushforward of labelled families of cofibrant spectra along an arrow of `Fin_*`. -/
abbrev pushA {m n : ℕ} (α : CoCart.pt.{1} m ⟶ CoCart.pt n) : SObj CofSp m ⥤ SObj CofSp n := push α.down.1 α.down.2

/-- The localized vertex `ℓ P ∈ L(SObj CofSp n, W_{J_p})` of a labelled family over `⟨n⟩`. -/
abbrev lvn (n : ℕ) (P : SObj CofSp n) : ((specY (WJp p)).obj (CoCart.pt n)) _⦋0⦌ :=
  StableAdams.GammaSpaceHomotopyTheory.LocalizationSourceMap.ellv (WSD (n := n) (WCW (WJp p))) P

theorem map_lvn {m n : ℕ} (α : CoCart.pt.{1} m ⟶ CoCart.pt n) (P : SObj CofSp m) :
    ((specY (WJp p)).map α).app _ (lvn p m P) = lvn p n ((pushA α).obj P) :=
  StableAdams.GammaSpaceHomotopyTheory.LocalizationSourceMap.LMap_ellv (W := WSD (n := m) (WCW (WJp p))) (V := WSD (n := n) (WCW (WJp p)))
    (pushA α) (push_rel (WCW (WJp p)) (WCW_iso (WJp p)) (WCW_tensor (WJp p)) α.down.1 α.down.2) P

theorem lvn_surjective (n : ℕ) (v : ((specY (WJp p)).obj (CoCart.pt n)) _⦋0⦌) : ∃ P, lvn p n P = v :=
  ell_vtx_surj (WSD (n := n) (WCW (WJp p))) (show (LL (WSD (n := n) (WCW (WJp p)))) _⦋0⦌ from v)

theorem vtx_eq_fv (A : SObj CofSp 1) : vtx p A = fv 1 (lvn p 1 A) := rfl

/-- Classes in the relative core of actual vertices are isomorphism classes of the ordinary localization. -/
theorem core_vtx_iff (A B : SObj CofSp 1) :
    π₀.mk (coreV (pres p) (pres_monoidal p) 1 (vtx p A)) = π₀.mk (coreV (pres p) (pres_monoidal p) 1 (vtx p B)) ↔
      Nonempty ((W1 p).Q.obj A ≅ (W1 p).Q.obj B) :=
  (eqRel_iff_core (pres_monoidal p) (vtx p A) (vtx p B)).symm.trans (vtx_eqRel_iff p A B)

/-- **The actual tensor**: if `A`, `B` are the inert projections of a family `P` over `⟨2⟩` up to isomorphism in
`(W_{J_p})⁻¹`, then the fold of `P` (the smash of all its entries) is a tensor of `A` and `B`. -/
theorem tensor_vtx (P : SObj CofSp 2) (A B : SObj CofSp 1)
    (hA : Nonempty ((W1 p).Q.obj A ≅ (W1 p).Q.obj ((pushA pr0).obj P)))
    (hB : Nonempty ((W1 p).Q.obj B ≅ (W1 p).Q.obj ((pushA pr1).obj P))) :
    InvertiblePresentation.Tensor (pres p) (pres_monoidal p) (vtx p A) (vtx p B) (vtx p ((pushA fold2).obj P)) := by
  have h := tensor_fold (pres_monoidal p) (lvn p 2 P) (vtx p A) (vtx p B)
    (by rw [map_lvn]; exact (core_vtx_iff p _ _).2 hA) (by rw [map_lvn]; exact (core_vtx_iff p _ _).2 hB)
  rwa [map_lvn] at h

/-- **The actual unit** is the empty tensor of any family over `⟨0⟩`. -/
theorem unit_vtx (Z : SObj CofSp 0) :
    InvertiblePresentation.Unit (pres p) (pres_monoidal p) (vtx p ((pushA unit0).obj Z)) := by
  have h := unit_fromZero (pres_monoidal p) (lvn p 0 Z)
  rwa [map_lvn] at h

theorem unit_vtx_cases (C : SObj CofSp 1) (h : InvertiblePresentation.Unit (pres p) (pres_monoidal p) (vtx p C))
    (Z : SObj CofSp 0) : Nonempty ((W1 p).Q.obj C ≅ (W1 p).Q.obj ((pushA unit0).obj Z)) := by
  have h' := unit_cases (pres_monoidal p) _ h (lvn p 0 Z)
  rw [map_lvn] at h'
  exact (core_vtx_iff p _ _).1 h'

/-- The empty labelled family over `⟨0⟩`. -/
def emptyFam : SObj CofSp 0 := ⟨0, Fin.elim0, Fin.elim0⟩

/-- **The unit family**: the empty tensor over `⟨1⟩`. -/
abbrev unitFam : SObj CofSp 1 := (pushA unit0).obj emptyFam

/-- **Its fibre tensor is the sphere.** -/
theorem fib1_unitFam : (fib1 (C := CofSp)).obj unitFam = 𝟙_ CofSp := rfl

theorem fibLoc_iso {A B : SObj CofSp 1} (i : (W1 p).Q.obj A ≅ (W1 p).Q.obj B) :
    Nonempty ((WCW (WJp p)).Q.obj ((fib1 (C := CofSp)).obj A) ≅ (WCW (WJp p)).Q.obj ((fib1 (C := CofSp)).obj B)) :=
  ⟨(fibLocIso p A).symm ≪≫ (fibLoc p).mapIso i ≪≫ fibLocIso p B⟩

end Actual

end StableAdams.AlgebraicPermutativeCategories.PicardCore
