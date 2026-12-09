module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.DirectedSystemTransitions
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Topology.Sheaves.Presheaf
import Mathlib.Algebra.Category.Grp.FilteredColimits
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.TriangularColimit.Iso
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The directed colimit of the corrected exact system

For the actual levelwise pushout square
of strict sequential pointed simplicial spectra with levelwise monomorphic `A → B`, and `q : ℤ`,
on the colimits `L_q(E) = colim_{T_q} G_q(E)` of the triangular functors:

* the connecting map `cdelta q : L_q(D) ⟶ L_{q-1}(A)` is the colimit of the corrected boundaries
  `deltaG` over the common cofinal valid region `V_q` (`deltaCocone`; well defined by the
  two-axis compatibility `deltaG_triTrans`, independent of the chosen valid index, `dComp_indep`);
  on representatives at a valid index it is `deltaG` (`cdelta_ι`);
* the colimit segment
  `L_q(A) → L_q(B) × L_q(C) → L_q(D) → L_{q-1}(A) → L_{q-1}(B) × L_{q-1}(C)`, with the
  original maps `(i_*, -f_*)`, `g_* + h_*` (`colimMap` of the natural transformations),
  is exact (`colim_exact₁`, `colim_exact₂`, `colim_exact₃`), by the representative argument:
  filtered colimits of abelian groups (Mathlib `Concrete.colimit_exists_rep`,
  `Concrete.colimit_rep_eq_iff_exists`; the forgetful functor of `AddCommGrpCat` preserves
  filtered colimits), with all representatives moved into `V_q`.
-/

open CategoryTheory Limits Set Topology
open scoped unitInterval Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris

open StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.Susp StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram
  StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionColimit StableAdams.GammaSpaceHomotopyTheory.ReducedCylinderCWStructure.MV StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision

/-- The forgetful functor of `AddCommGrpCat.{u}` preserves filtered colimits over small
(universe `0`) index categories such as `T_q`. -/
instance forget_preservesFilteredColimits₀ :
    PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{u}) :=
  preservesSmallestFilteredColimits_of_preservesFilteredColimits _

/-! ### Generic colimit manipulations over `T_q` -/

section Generic

variable {q' : ℤ} (F : Tq q' ⥤ AddCommGrpCat.{u})

theorem colim_move {p p' : Tq q'} (hle : p ≤ p') (y : F.obj p) :
    colimit.ι F p y = colimit.ι F p' (F.map (homOfLE hle) y) := by
  rw [← colimit.w F (homOfLE hle), ConcreteCategory.comp_apply]

theorem colim_zero {p : Tq q'} (y : F.obj p) (hy : colimit.ι F p y = 0) :
    ∃ (p' : Tq q') (hle : p ≤ p'), F.map (homOfLE hle) y = 0 := by
  rw [show (0 : ToType (colimit F)) = colimit.ι F p 0 from (map_zero (colimit.ι F p).hom).symm,
    Concrete.colimit_rep_eq_iff_exists] at hy
  obtain ⟨k, f, g, e⟩ := hy
  refine ⟨k, leOfHom f, ?_⟩
  rw [show homOfLE (leOfHom f) = f from rfl, e]
  exact map_zero (F.map g).hom

end Generic

theorem triTrans_comp_apply (E : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}) (q : ℤ) {p p' p'' : Tq q} (h : p ≤ p')
    (h' : p' ≤ p'') (x : triG E q p.1.1 p.1.2) :
    triTrans E q (h.trans h') x = triTrans E q h' (triTrans E q h x) := by
  rw [← ConcreteCategory.comp_apply]
  exact congrArg (fun f => f x) ((triFunctor E q).map_comp (homOfLE h) (homOfLE h'))

theorem triTrans_refl_apply (E : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}) (q : ℤ) (p : Tq q)
    (x : triG E q p.1.1 p.1.2) : triTrans E q (le_refl p) x = x :=
  congrArg (fun f => f x) ((triFunctor E q).map_id p)

/-- Every element of `L_q(E)` has a representative at a valid index (as an object of `T_q`). -/
theorem rep_valid (E : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}) (q : ℤ) (x : ToType (colimit (triFunctor E q))) :
    ∃ (n m : ℕ) (hp : (n, m) ∈ Vq q) (y : triG E q n m),
      colimit.ι (triFunctor E q) (vT hp) y = x := by
  obtain ⟨p, y, rfl⟩ := Concrete.colimit_exists_rep (triFunctor E q) x
  obtain ⟨v, hv, h1, h2⟩ := Vq_cofinal q p.1
  have hle : p ≤ vT (n := v.1) (m := v.2) hv := ⟨h1, h2⟩
  exact ⟨v.1, v.2, hv, _, (colim_move _ hle y).symm⟩

/-- Every element of `L_{q-1}(E)` has a representative at a valid index of `V_q`. -/
theorem rep_valid' (E : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}) (q : ℤ)
    (x : ToType (colimit (triFunctor E (q - 1)))) :
    ∃ (n m : ℕ) (hp : (n, m) ∈ Vq q) (y : triG E (q - 1) n m),
      colimit.ι (triFunctor E (q - 1)) (vT' hp) y = x := by
  obtain ⟨p, y, rfl⟩ := Concrete.colimit_exists_rep (triFunctor E (q - 1)) x
  obtain ⟨v, hv, h1, h2⟩ := Vq_cofinal q p.1
  have hle : p ≤ vT' (n := v.1) (m := v.2) hv := ⟨h1, h2⟩
  exact ⟨v.1, v.2, hv, _, (colim_move _ hle y).symm⟩

/-- A representative vanishing in `L_q(E)` vanishes at a later valid index. -/
theorem zero_valid (E : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}) (q : ℤ) {n m : ℕ} (hp : (n, m) ∈ Vq q)
    (y : triG E q n m) (hy : colimit.ι (triFunctor E q) (vT hp) y = 0) :
    ∃ (n' m' : ℕ) (hp' : (n', m') ∈ Vq q) (hle : n ≤ n' ∧ m ≤ m'),
      triTrans E q (p := vT hp) (p' := vT hp') hle y = 0 := by
  obtain ⟨p', hle, e⟩ := colim_zero _ _ hy
  obtain ⟨v, hv, h1, h2⟩ := Vq_cofinal q p'.1
  have hle' : p' ≤ vT (n := v.1) (m := v.2) hv := ⟨h1, h2⟩
  refine ⟨v.1, v.2, hv, (hle.trans hle'), ?_⟩
  rw [triTrans_comp_apply E q hle hle']
  exact (congrArg (triTrans E q hle') e).trans (map_zero (triTrans E q hle').hom)

/-- A representative vanishing in `L_{q-1}(E)` vanishes at a later valid index. -/
theorem zero_valid' (E : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}) (q : ℤ) {n m : ℕ} (hp : (n, m) ∈ Vq q)
    (y : triG E (q - 1) n m) (hy : colimit.ι (triFunctor E (q - 1)) (vT' hp) y = 0) :
    ∃ (n' m' : ℕ) (hp' : (n', m') ∈ Vq q) (hle : n ≤ n' ∧ m ≤ m'),
      triTrans E (q - 1) (p := vT' hp) (p' := vT' hp') hle y = 0 := by
  obtain ⟨p', hle, e⟩ := colim_zero _ _ hy
  obtain ⟨v, hv, h1, h2⟩ := Vq_cofinal q p'.1
  have hle' : p' ≤ vT' (n := v.1) (m := v.2) hv := ⟨h1, h2⟩
  refine ⟨v.1, v.2, hv, (hle.trans hle'), ?_⟩
  rw [triTrans_comp_apply E (q - 1) hle hle']
  exact (congrArg (triTrans E (q - 1) hle') e).trans (map_zero (triTrans E (q - 1) hle').hom)

theorem colimMap_ι_apply {q' : ℤ} {F G : Tq q' ⥤ AddCommGrpCat.{u}} (α : F ⟶ G) (p : Tq q')
    (y : F.obj p) : colimMap α (colimit.ι F p y) = colimit.ι G p (α.app p y) := by
  rw [← ConcreteCategory.comp_apply, ι_colimMap, ConcreteCategory.comp_apply]

/-! ### The colimit connecting map -/

section Delta

variable {A B C D : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}} (fi : A ⟶ B) (fg : A ⟶ C) (fi' : C ⟶ D)
  (fg' : B ⟶ D) [hm : ∀ n, Mono (PtSSet.toSSet.map (fi.f n))]
  (h : ∀ n, IsPushout (fg.f n) (fi.f n) (fi'.f n) (fg'.f n)) (hw : fi ≫ fg' = fg ≫ fi')

/-- The composite `G_q(D)_p → G_q(D)_v → G_{q-1}(A)_v → L_{q-1}(A)` through a valid `v ≥ p`. -/
def dComp (q : ℤ) (p : Tq q) {n m : ℕ} (hp : (n, m) ∈ Vq q) (hle : p ≤ vT hp) :
    (triFunctor D q).obj p ⟶ colimit (triFunctor A (q - 1)) :=
  triTrans D q hle ≫ deltaG fi fg fi' fg' h hw q n m hp ≫
    colimit.ι (triFunctor A (q - 1)) (vT' hp)

theorem dComp_mono (q : ℤ) (p : Tq q) {n m n' m' : ℕ} (hp : (n, m) ∈ Vq q)
    (hp' : (n', m') ∈ Vq q) (hvw : n ≤ n' ∧ m ≤ m') (hle : p ≤ vT hp) :
    dComp fi fg fi' fg' h hw q p hp hle =
      dComp fi fg fi' fg' h hw q p hp' (le_trans (b := vT hp) hle hvw) := by
  ext x
  have e1 := triTrans_comp_apply D q hle (show vT hp ≤ vT hp' from hvw) x
  have e2 := deltaG_triTrans_apply fi fg fi' fg' h hw q hp hp' hvw (triTrans D q hle x)
  have e3 := colim_move (triFunctor A (q - 1)) (show vT' hp ≤ vT' hp' from hvw)
    (deltaG fi fg fi' fg' h hw q n m hp (triTrans D q hle x))
  exact e3.trans (congrArg (fun t => colimit.ι (triFunctor A (q - 1)) (vT' hp') t) (e2.symm.trans
    (congrArg (fun t => deltaG fi fg fi' fg' h hw q n' m' hp' t) e1.symm)))

theorem dComp_indep (q : ℤ) (p : Tq q) {n m n' m' : ℕ} (hp : (n, m) ∈ Vq q)
    (hp' : (n', m') ∈ Vq q) (hle : p ≤ vT hp) (hle' : p ≤ vT hp') :
    dComp fi fg fi' fg' h hw q p hp hle = dComp fi fg fi' fg' h hw q p hp' hle' := by
  obtain ⟨w, hwv, ⟨a1, a2⟩, ⟨b1, b2⟩⟩ := Vq_directed hp hp'
  rw [dComp_mono fi fg fi' fg' h hw q p hp (n' := w.1) (m' := w.2) hwv ⟨a1, a2⟩ hle,
    dComp_mono fi fg fi' fg' h hw q p hp' (n' := w.1) (m' := w.2) hwv ⟨b1, b2⟩ hle']

/-- A chosen valid index above `p`. -/
def vSel (q : ℤ) (p : Tq q) : ℕ × ℕ := Classical.choose (Vq_cofinal q p.1)

omit hm in
theorem vSel_spec (q : ℤ) (p : Tq q) :
    ((vSel q p).1, (vSel q p).2) ∈ Vq q ∧ p.1.1 ≤ (vSel q p).1 ∧ p.1.2 ≤ (vSel q p).2 :=
  Classical.choose_spec (Vq_cofinal q p.1)

/-- **The cocone of corrected boundaries.** -/
def deltaCocone (q : ℤ) : Cocone (triFunctor D q) where
  pt := colimit (triFunctor A (q - 1))
  ι :=
    { app := fun p => dComp fi fg fi' fg' h hw q p (vSel_spec q p).1
        (show p ≤ vT (vSel_spec q p).1 from (vSel_spec q p).2)
      naturality := fun p p' f => by
        simp only [Functor.const_obj_map]
        rw [dComp_indep fi fg fi' fg' h hw q p (vSel_spec q p).1 (vSel_spec q p').1 _
          (le_trans (leOfHom f) (show p' ≤ vT (vSel_spec q p').1 from (vSel_spec q p').2))]
        ext x
        exact congrArg (fun t => colimit.ι (triFunctor A (q - 1)) (vT' (vSel_spec q p').1)
          (deltaG fi fg fi' fg' h hw q _ _ (vSel_spec q p').1 t))
          (triTrans_comp_apply D q (leOfHom f)
            (show p' ≤ vT (vSel_spec q p').1 from (vSel_spec q p').2) x).symm }

/-- **The colimit connecting map** `L_q(D) ⟶ L_{q-1}(A)`. -/
def cdelta (q : ℤ) : colimit (triFunctor D q) ⟶ colimit (triFunctor A (q - 1)) :=
  colimit.desc (triFunctor D q) (deltaCocone fi fg fi' fg' h hw q)

theorem ι_cdelta (q : ℤ) (p : Tq q) {n m : ℕ} (hp : (n, m) ∈ Vq q) (hle : p ≤ vT hp) :
    colimit.ι (triFunctor D q) p ≫ cdelta fi fg fi' fg' h hw q =
      dComp fi fg fi' fg' h hw q p hp hle :=
  (colimit.ι_desc _ _).trans (dComp_indep fi fg fi' fg' h hw q p _ hp _ hle)

/-- **On representatives at a valid index**, the connecting map is the corrected boundary. -/
theorem cdelta_ι (q : ℤ) {n m : ℕ} (hp : (n, m) ∈ Vq q) (z : triG D q n m) :
    cdelta fi fg fi' fg' h hw q (colimit.ι (triFunctor D q) (vT hp) z) =
      colimit.ι (triFunctor A (q - 1)) (vT' hp) (deltaG fi fg fi' fg' h hw q n m hp z) := by
  change (colimit.ι (triFunctor D q) (vT hp) ≫ cdelta fi fg fi' fg' h hw q) z = _
  rw [ι_cdelta fi fg fi' fg' h hw q (vT hp) hp le_rfl]
  exact congrArg (fun x => colimit.ι (triFunctor A (q - 1)) (vT' hp)
    (deltaG fi fg fi' fg' h hw q n m hp x)) (triTrans_refl_apply D q (vT hp) z)

/-! ### The colimit maps -/

omit hm in
/-- `(i_*, -f_*)` on the colimits. -/
def cPhi (q : ℤ) : ToType (colimit (triFunctor A q)) →+
    ToType (colimit (triFunctor B q)) × ToType (colimit (triFunctor C q)) :=
  (colimMap (triNat fi q)).hom.prod (-(colimMap (triNat fg q)).hom)

omit hm in
/-- `g_* + h_*` on the colimits. -/
def cPsi (q : ℤ) : ToType (colimit (triFunctor B q)) × ToType (colimit (triFunctor C q)) →+
    ToType (colimit (triFunctor D q)) :=
  (colimMap (triNat fg' q)).hom.coprod (colimMap (triNat fi' q)).hom

omit hm in
theorem cPhi_ι (q : ℤ) (p : Tq q) (x : triG A q p.1.1 p.1.2) :
    cPhi fi fg q (colimit.ι (triFunctor A q) p x) =
      (colimit.ι (triFunctor B q) p (stPhi fi fg p.1.1 (triDeg q p.1.2) (p.1.2 - p.1.1) x).1,
        colimit.ι (triFunctor C q) p (stPhi fi fg p.1.1 (triDeg q p.1.2) (p.1.2 - p.1.1) x).2) := by
  refine Prod.ext (colimMap_ι_apply (triNat fi q) p x) ?_
  change -(colimMap (triNat fg q)) (colimit.ι (triFunctor A q) p x) =
    colimit.ι (triFunctor C q) p (-(triMap fg q p.1.1 p.1.2) x)
  exact (congrArg Neg.neg (colimMap_ι_apply (triNat fg q) p x)).trans
    (map_neg (colimit.ι (triFunctor C q) p).hom _).symm

omit hm in
theorem cPsi_ι (q : ℤ) (p : Tq q) (y : triG B q p.1.1 p.1.2 × triG C q p.1.1 p.1.2) :
    cPsi fi' fg' q (colimit.ι (triFunctor B q) p y.1, colimit.ι (triFunctor C q) p y.2) =
      colimit.ι (triFunctor D q) p (stPsi fi' fg' p.1.1 (triDeg q p.1.2) (p.1.2 - p.1.1) y) := by
  change colimMap (triNat fg' q) (colimit.ι (triFunctor B q) p y.1) +
      colimMap (triNat fi' q) (colimit.ι (triFunctor C q) p y.2) =
    colimit.ι (triFunctor D q) p ((triMap fg' q p.1.1 p.1.2) y.1 + (triMap fi' q p.1.1 p.1.2) y.2)
  exact (congrArg₂ (· + ·) (colimMap_ι_apply (triNat fg' q) p y.1)
    (colimMap_ι_apply (triNat fi' q) p y.2)).trans (map_add (colimit.ι (triFunctor D q) p).hom _ _).symm

/-! ### Exactness on the colimits -/

include h hw in
/-- **Exactness at `L_q(B) × L_q(C)`.** -/
theorem colim_exact₁ (q : ℤ) : Function.Exact (cPhi fi fg q) (cPsi fi' fg' q) := by
  intro y
  constructor
  · intro hy
    obtain ⟨n₁, m₁, hp₁, y₁, e₁⟩ := rep_valid B q y.1
    obtain ⟨n₂, m₂, hp₂, y₂, e₂⟩ := rep_valid C q y.2
    obtain ⟨w, hwv, ⟨a1, a2⟩, ⟨b1, b2⟩⟩ := Vq_directed hp₁ hp₂
    have l1 : vT hp₁ ≤ vT (n := w.1) (m := w.2) hwv := ⟨a1, a2⟩
    have l2 : vT hp₂ ≤ vT (n := w.1) (m := w.2) hwv := ⟨b1, b2⟩
    obtain ⟨z, hz⟩ : ∃ z : triG B q w.1 w.2 × triG C q w.1 w.2,
        z = (triTrans B q l1 y₁, triTrans C q l2 y₂) := ⟨_, rfl⟩
    have ey : y = (colimit.ι (triFunctor B q) (vT hwv) z.1, colimit.ι (triFunctor C q) (vT hwv) z.2) :=
      hz ▸ Prod.ext (e₁.symm.trans (colim_move (triFunctor B q) l1 y₁))
        (e₂.symm.trans (colim_move (triFunctor C q) l2 y₂))
    rw [ey] at hy
    have hy' := (cPsi_ι fi' fg' q (vT hwv) z).symm.trans hy
    obtain ⟨n', m', hp', hle, h0⟩ := zero_valid D q hwv _ hy'
    have h0' := (stPsi_triTrans fi' fg' q (p := vT hwv) (p' := vT hp') hle z).trans h0
    obtain ⟨x, hx⟩ := ((deltaG_exact fi fg fi' fg' h hw q n' m' hp').1 _).1 h0'
    refine ⟨colimit.ι (triFunctor A q) (vT hp') x, ?_⟩
    refine (cPhi_ι fi fg q (vT hp') x).trans ?_
    rw [ey]
    refine Prod.ext ?_ ?_
    · exact (congrArg (fun t => colimit.ι (triFunctor B q) (vT hp') t.1) hx).trans
        (colim_move (triFunctor B q) (show vT hwv ≤ vT hp' from hle) z.1).symm
    · exact (congrArg (fun t => colimit.ι (triFunctor C q) (vT hp') t.2) hx).trans
        (colim_move (triFunctor C q) (show vT hwv ≤ vT hp' from hle) z.2).symm
  · rintro ⟨x, rfl⟩
    obtain ⟨n, m, hp, x₀, rfl⟩ := rep_valid A q x
    have e := ((deltaG_exact fi fg fi' fg' h hw q n m hp).1
      (stPhi fi fg n (triDeg q m) (m - n) x₀)).2 ⟨x₀, rfl⟩
    rw [cPhi_ι]
    refine (cPsi_ι fi' fg' q (vT hp) _).trans ?_
    exact (congrArg (fun t => colimit.ι (triFunctor D q) (vT hp) t) e).trans (map_zero _)

/-- **Exactness at `L_q(D)`.** -/
theorem colim_exact₂ (q : ℤ) :
    Function.Exact (cPsi fi' fg' q) (cdelta fi fg fi' fg' h hw q) := by
  intro z
  constructor
  · intro hz
    obtain ⟨n, m, hp, z₀, rfl⟩ := rep_valid D q z
    rw [cdelta_ι] at hz
    obtain ⟨n', m', hp', hle, h0⟩ := zero_valid' A q hp _ hz
    have h0' := (deltaG_triTrans_apply fi fg fi' fg' h hw q hp hp' hle z₀).trans h0
    obtain ⟨y, hy⟩ := ((deltaG_exact fi fg fi' fg' h hw q n' m' hp').2.1 _).1 h0'
    refine ⟨(colimit.ι (triFunctor B q) (vT hp') y.1, colimit.ι (triFunctor C q) (vT hp') y.2), ?_⟩
    refine (cPsi_ι fi' fg' q (vT hp') y).trans ?_
    exact (congrArg (fun t => colimit.ι (triFunctor D q) (vT hp') t) hy).trans
      (colim_move (triFunctor D q) (show vT hp ≤ vT hp' from hle) z₀).symm
  · rintro ⟨y, rfl⟩
    obtain ⟨n₁, m₁, hp₁, y₁, e₁⟩ := rep_valid B q y.1
    obtain ⟨n₂, m₂, hp₂, y₂, e₂⟩ := rep_valid C q y.2
    obtain ⟨w, hwv, ⟨a1, a2⟩, ⟨b1, b2⟩⟩ := Vq_directed hp₁ hp₂
    have l1 : vT hp₁ ≤ vT (n := w.1) (m := w.2) hwv := ⟨a1, a2⟩
    have l2 : vT hp₂ ≤ vT (n := w.1) (m := w.2) hwv := ⟨b1, b2⟩
    have ey : y = (colimit.ι (triFunctor B q) (vT hwv) (triTrans B q l1 y₁),
        colimit.ι (triFunctor C q) (vT hwv) (triTrans C q l2 y₂)) :=
      Prod.ext (e₁.symm.trans (colim_move (triFunctor B q) l1 y₁)) (e₂.symm.trans (colim_move (triFunctor C q) l2 y₂))
    have e := ((deltaG_exact fi fg fi' fg' h hw q w.1 w.2 hwv).2.1
      (stPsi fi' fg' w.1 (triDeg q w.2) (w.2 - w.1) (triTrans B q l1 y₁, triTrans C q l2 y₂))).2
      ⟨_, rfl⟩
    rw [ey]
    refine (congrArg (cdelta fi fg fi' fg' h hw q)
      (cPsi_ι fi' fg' q (vT hwv) (triTrans B q l1 y₁, triTrans C q l2 y₂))).trans ?_
    refine (cdelta_ι fi fg fi' fg' h hw q hwv _).trans ?_
    exact (congrArg (fun t => colimit.ι (triFunctor A (q - 1)) (vT' hwv) t) e).trans (map_zero _)

/-- **Exactness at `L_{q-1}(A)`.** -/
theorem colim_exact₃ (q : ℤ) :
    Function.Exact (cdelta fi fg fi' fg' h hw q) (cPhi fi fg (q - 1)) := by
  intro a
  constructor
  · intro ha
    obtain ⟨n, m, hp, a₀, rfl⟩ := rep_valid' A q a
    rw [cPhi_ι] at ha
    obtain ⟨n₁, m₁, hp₁, l₁, h₁⟩ := zero_valid' B q hp _ (congrArg Prod.fst ha)
    obtain ⟨n₂, m₂, hp₂, l₂, h₂⟩ := zero_valid' C q hp _ (congrArg Prod.snd ha)
    obtain ⟨w, hwv, ⟨a1, a2⟩, ⟨b1, b2⟩⟩ := Vq_directed hp₁ hp₂
    have k1 : vT' hp₁ ≤ vT' (n := w.1) (m := w.2) hwv := ⟨a1, a2⟩
    have k2 : vT' hp₂ ≤ vT' (n := w.1) (m := w.2) hwv := ⟨b1, b2⟩
    have kk : vT' hp ≤ vT' (n := w.1) (m := w.2) hwv := le_trans (b := vT' hp₁) l₁ k1
    have hz : stPhi fi fg w.1 (triDeg (q - 1) w.2) (w.2 - w.1) (triTrans A (q - 1) kk a₀) = 0 := by
      rw [stPhi_triTrans fi fg (q - 1) kk a₀]
      refine Prod.ext ?_ ?_
      · exact (triTrans_comp_apply B (q - 1) (show vT' hp ≤ vT' hp₁ from l₁) k1 _).trans
          ((congrArg (fun t => triTrans B (q - 1) k1 t) h₁).trans (map_zero _))
      · exact (triTrans_comp_apply C (q - 1) (show vT' hp ≤ vT' hp₂ from l₂) k2 _).trans
          ((congrArg (fun t => triTrans C (q - 1) k2 t) h₂).trans (map_zero _))
    obtain ⟨z, hz'⟩ := ((deltaG_exact fi fg fi' fg' h hw q w.1 w.2 hwv).2.2 _).1 hz
    refine ⟨colimit.ι (triFunctor D q) (vT hwv) z, ?_⟩
    rw [cdelta_ι]
    exact (congrArg (fun t => colimit.ι (triFunctor A (q - 1)) (vT' hwv) t) hz').trans
      (colim_move (triFunctor A (q - 1)) kk a₀).symm
  · rintro ⟨z, rfl⟩
    obtain ⟨n, m, hp, z₀, rfl⟩ := rep_valid D q z
    have e := ((deltaG_exact fi fg fi' fg' h hw q n m hp).2.2
      (deltaG fi fg fi' fg' h hw q n m hp z₀)).2 ⟨z₀, rfl⟩
    rw [cdelta_ι]
    refine (cPhi_ι fi fg (q - 1) (vT' hp) _).trans ?_
    exact Prod.ext ((congrArg (fun t => colimit.ι (triFunctor B (q - 1)) (vT' hp) t.1) e).trans
      (map_zero _)) ((congrArg (fun t => colimit.ι (triFunctor C (q - 1)) (vT' hp) t.2) e).trans
      (map_zero _))

end Delta

end StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris
