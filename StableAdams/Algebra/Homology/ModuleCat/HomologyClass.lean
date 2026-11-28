module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Elementwise homology classes of complexes of modules

For a homological complex `K` of `R`-modules, `cls K j x hx` is the homology class of an
element `x : K.X j` with `d x = 0`. Every class is of this form, two cycles have the same class
exactly when their difference is a boundary, and `cls` commutes with the maps induced by chain
maps.
-/

open CategoryTheory

universe u v

namespace StableAdams.ArithmeticFractureSquare.SimplicialModel

namespace ModuleHomology

variable {R : Type u} [Ring R] {ι : Type*} {c : ComplexShape ι}

variable (K : HomologicalComplex (ModuleCat.{v} R) c) (j : ι)

/-- The homology class of a cycle `x : K.X j`. -/
noncomputable def cls (x : K.X j) (hx : (K.d j (c.next j)).hom x = 0) : K.homology j :=
  (K.sc j).moduleCatHomologyIso.inv.hom
    ((LinearMap.range (K.sc j).moduleCatToCycles).mkQ ⟨x, LinearMap.mem_ker.2 hx⟩)

lemma cls_eq_homologyπ (x : K.X j) (hx : (K.d j (c.next j)).hom x = 0) :
    cls K j x hx = (K.homologyπ j).hom
      ((K.sc j).moduleCatCyclesIso.inv.hom ⟨x, LinearMap.mem_ker.2 hx⟩) := by
  have := congrArg (fun φ => φ.hom (⟨x, LinearMap.mem_ker.2 hx⟩ :
    LinearMap.ker (K.sc j).g.hom)) (K.sc j).moduleCatCyclesIso_inv_π
  exact this.symm

lemma cls_surjective (h : K.homology j) :
    ∃ (x : K.X j) (hx : (K.d j (c.next j)).hom x = 0), cls K j x hx = h := by
  obtain ⟨q, hq⟩ := ((K.sc j).moduleCatHomologyIso.toLinearEquiv.symm).surjective h
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ q
  exact ⟨x, LinearMap.mem_ker.1 hx, hq⟩

lemma cls_eq_cls_iff' (x y : K.X j) (hx : (K.d j (c.next j)).hom x = 0)
    (hy : (K.d j (c.next j)).hom y = 0) :
    cls K j x hx = cls K j y hy ↔
      ∃ b : K.X (c.prev j), (K.d (c.prev j) j).hom b = x - y := by
  have hinj : Function.Injective (K.sc j).moduleCatHomologyIso.inv.hom :=
    ((K.sc j).moduleCatHomologyIso.toLinearEquiv.symm).injective
  unfold cls
  refine hinj.eq_iff.trans ?_
  refine (Submodule.Quotient.eq _).trans ?_
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, congrArg Subtype.val hb⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, Subtype.ext hb⟩

lemma cls_eq_cls_iff {i : ι} (hi : c.prev j = i) (x y : K.X j)
    (hx : (K.d j (c.next j)).hom x = 0) (hy : (K.d j (c.next j)).hom y = 0) :
    cls K j x hx = cls K j y hy ↔ ∃ b : K.X i, (K.d i j).hom b = x - y := by
  subst hi
  exact cls_eq_cls_iff' K j x y hx hy

lemma d_next_eq_zero_iff {k : ι} (hk : c.next j = k) (x : K.X j) :
    (K.d j (c.next j)).hom x = 0 ↔ (K.d j k).hom x = 0 := by
  subst hk
  rfl

lemma cls_congr {x y : K.X j} (h : x = y) (hx : (K.d j (c.next j)).hom x = 0)
    (hy : (K.d j (c.next j)).hom y = 0) : cls K j x hx = cls K j y hy := by
  subst h
  rfl

variable {K} in
lemma map_d_eq_zero {L : HomologicalComplex (ModuleCat.{v} R) c} (φ : K ⟶ L)
    (x : K.X j) (hx : (K.d j (c.next j)).hom x = 0) :
    (L.d j (c.next j)).hom ((φ.f j).hom x) = 0 := by
  have := congrArg (fun ψ => ψ.hom x) (φ.comm j (c.next j))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
  rw [this, hx, map_zero]

variable {K} in
lemma cls_naturality {L : HomologicalComplex (ModuleCat.{v} R) c} (φ : K ⟶ L)
    (x : K.X j) (hx : (K.d j (c.next j)).hom x = 0) :
    (HomologicalComplex.homologyMap φ j).hom (cls K j x hx) =
      cls L j ((φ.f j).hom x) (map_d_eq_zero j φ x hx) := by
  rw [cls_eq_homologyπ, cls_eq_homologyπ]
  have hπ := congrArg (fun ψ => ψ.hom ((K.sc j).moduleCatCyclesIso.inv.hom
    ⟨x, LinearMap.mem_ker.2 hx⟩)) (HomologicalComplex.homologyπ_naturality φ j)
  simp only [ModuleCat.hom_comp] at hπ
  refine hπ.trans ?_
  change (L.homologyπ j).hom _ = (L.homologyπ j).hom _
  congr 1
  apply (ModuleCat.mono_iff_injective (L.iCycles j)).1 inferInstance
  have hc := congrArg (fun ψ => ψ.hom ((K.sc j).moduleCatCyclesIso.inv.hom
    ⟨x, LinearMap.mem_ker.2 hx⟩)) (HomologicalComplex.cyclesMap_i φ j)
  have h1 := congrArg (fun ψ => ψ.hom (⟨x, LinearMap.mem_ker.2 hx⟩ :
    LinearMap.ker (K.sc j).g.hom)) (K.sc j).moduleCatCyclesIso_inv_iCycles
  have h2 := congrArg (fun ψ => ψ.hom (⟨(φ.f j).hom x,
    LinearMap.mem_ker.2 (map_d_eq_zero j φ x hx)⟩ :
    LinearMap.ker (L.sc j).g.hom)) (L.sc j).moduleCatCyclesIso_inv_iCycles
  simp only [ModuleCat.hom_comp] at hc h1 h2
  refine hc.trans ?_
  refine Eq.trans ?_ h2.symm
  exact congrArg (φ.f j).hom h1

end ModuleHomology

end StableAdams.ArithmeticFractureSquare.SimplicialModel
