module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.RowsPointedMaps
import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.MayMapFormula
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.SegalProjection.ObjectCoordinate
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.Graded
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay Opposite Topology

/-!
# The algebraic and realized May label maps at a singleton fibre

* `rkM_cast`, `lift_eqToHom_Ms`, `img_single` (generic);
* **`lab_Φd_single`**: when `d⁻¹{v} = {u}`, the singleton label at `v` of the arrow of `p ≫ Φ_d` is the singleton
  label at `u` of the arrow of `p` (`Φd_label`, with the trivial singleton coordinates `e_single`);
* **`gc_Hd_single`**: hence the `v`-th singleton coordinate of `H_d(o, g)` is the `u`-th singleton coordinate of
  `g`, cast along `I u = μ_I{u}` (`fixedMorEquiv_symm_lab`, rank rigidity `rkM_injective`);
* `ptCast`, **`kiPt_hdQ_single`**: the same for the realized label map `|H_d|` (on coend generators, `hdQ_mk`).
-/

noncomputable section
namespace StableAdams.ArithmeticFractureSquare.FdCoord

section alg
variable {B : Scheme.{0}} {P : GradedPermCat (Over B)} {s : SimplexCategoryᵒᵖ} {T : Over B} {m : ℕ}
  {I : Fin m → ℕ}

theorem rkM_cast {a b : ℕ} (h : a = b) (z : T ⟶ P.Ms s a) :
    rkM a z = rkM b (z ≫ eqToHom (congrArg (fun r => P.Ms s r) h)) := by
  subst h; simp

theorem lift_eqToHom_Ms {a b : ℕ} (h : a = b) (y : T ⟶ P.Xs s a) (g : T ⟶ P.G a) :
    lift y g ≫ eqToHom (congrArg (fun r => P.Ms s r) h) =
      lift (y ≫ eqToHom (congrArg (fun r => P.Xs s r) h)) (g ≫ eqToHom (congrArg P.G h)) := by
  subst h; simp

theorem img_single {n : ℕ} (d : PtMap m n) {v : Fin n} {u : Fin m} (hd : d.pre {v} = {u}) :
    I u = imgGrading I d v := by
  rw [imgGrading, hd]; exact muI_singleton u

/-- **The arrow label of `Φ_d` at a singleton fibre** is the source label (`Φd_label`). -/
theorem lab_Φd_single {n : ℕ} (d : PtMap m n) (p : T ⟶ P.OI I s ⊗ P.KI I) (v : Fin n) (u : Fin m)
    (hd : d.pre {v} = {u}) :
    ((fixedMorEquiv P s T _).symm (p ≫ Φd P s I d)).1.hom.α {v} =
      ((fixedMorEquiv P s T I).symm p).1.hom.α {u} := by
  have h2 := Φd_label d p v
  rw [hd, MayCoord.e_single, MayCoord.e_single, StrictPermCat.invM_ident, sl_singleton] at h2
  rw [h2]
  have hf : StrictPermCat.fT (MayHom.toLab ((fixedMorEquiv P s T I).symm p).1.hom).1 [u] =
      ((fixedMorEquiv P s T I).symm p).1.hom.α {u} := (P.PC s T).tensorMor_unit _
  rw [hf]
  exact (congrArg (fun f => (P.PC s T).cmp f _)
    (StrictPermCat.ident_cmp _ (((fixedMorEquiv P s T I).symm p).1.hom.src_α {u}).symm)).trans
    (StrictPermCat.cmp_ident _ (((fixedMorEquiv P s T I).symm p).1.hom.tgt_α {u}).symm)

/-- **`H_d` at a singleton fibre**: when `d⁻¹{v} = {u}`, the `v`-th singleton label of `H_d(o, g)` is the `u`-th
singleton label of `g`, cast along `I u = μ_I{u}`. -/
theorem gc_Hd_single {n : ℕ} (d : PtMap m n) (o : T ⟶ P.OI I s) (g : T ⟶ P.KI I) (v : Fin n) (u : Fin m)
    (hd : d.pre {v} = {u}) :
    (lift o g ≫ Hd P s I d) ≫ P.gc (imgGrading I d) v =
      (g ≫ P.gc I u) ≫ eqToHom (congrArg P.G (img_single d hd)) := by
  have e : I u = imgGrading I d v := img_single d hd
  have h := lab_Φd_single d (lift o g) v u hd
  have h1 := fixedMorEquiv_symm_lab (lift o g ≫ Φd P s I d) v
  have h2 := fixedMorEquiv_symm_lab (lift o g) u
  have h3 := (h1.symm.trans (h.trans h2)).trans (rkM_cast e _)
  have h4 := congrArg (· ≫ snd _ _) (rkM_injective h3)
  rw [lift_eqToHom_Ms e, lift_snd, lift_snd] at h4
  refine Eq.trans ?_ (h4.trans ?_)
  · rw [lift_Φd, lift_snd]; simp only [Category.assoc]
  · rw [lift_snd]; simp only [Category.assoc]

end alg

variable {P : GradedPermCat (Over SpecC)} (B : BlockPres P) (hG : GroupConds P)
  [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]

/-- Transport of an analytic group point along an equality of ranks. -/
def ptCast {a b : ℕ} (e : a = b) (x : Pt (P.G a).hom) : Pt (P.G b).hom :=
  (ptE _).symm (ptE _ x ≫ eqToHom (congrArg P.G e))

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] in
theorem ptCast_rfl {a : ℕ} (x : Pt (P.G a).hom) : ptCast (P := P) rfl x = x := by
  simp [ptCast]

/-- **The realized label map at a singleton fibre**: when `d⁻¹{v} = {u}`, the `v`-th singleton label of
`|H_d|(y, g)` is the `u`-th singleton label of `g`, cast along `I u = μ_I{u}`. -/
theorem kiPt_hdQ_single {m n : ℕ} (I : Fin m → ℕ) (d : PtMap m n) (v : Fin n) (u : Fin m)
    (hd : d.pre {v} = {u}) (y : OIQ P I) (g : Pt (P.KI I).hom) :
    (kiPt (imgGrading I d) (hdQ B I d y g)).1 v = ptCast (img_single d hd) ((kiPt I g).1 u) := by
  obtain ⟨s, o, t, hz⟩ := StableAdams.SimplicialSpaceRealization.mk_surjective (WithGeneratedByTopology.equiv y)
  have hz' : y = WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s o t) := by rw [hz]; rfl
  subst hz'
  erw [hdQ_mk B I d s o t g]
  rw [kiPt_fst, kiPt_fst, ptCast, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact congrArg (ptE _).symm (gc_Hd_single d (ptE _ o) (ptE _ g) v u hd)

end StableAdams.ArithmeticFractureSquare.FdCoord
