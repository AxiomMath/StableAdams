module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.SingletonTuples
public import StableAdams.Topology.Compactness.CompactlyGenerated.KProductCoherence
public import Mathlib.Tactic.Linter.HaveILetI
public import Mathlib.Tactic.Linter.Style
public import Mathlib.Tactic.TypeStar
public import StableAdams.Topology.CWComplex.HomotopyExtension.RelCWComplex
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.RelativeCWLifting
public import StableAdams.Topology.Category.CGWH.MappingSpace.Composition
public import StableAdams.Topology.Category.CGWH.MappingSpace.CompactParameter
public import StableAdams.Topology.Category.CGWH.MappingSpace.WeakHausdorff
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `Nat_k(F, K) → B` is an ordinary Serre fibration

* `nkHomeo : Nat_k(F, K) ≃ₜ Tup`, the actual homeomorphism (`nkHomeo_apply`, `nkHomeo_symm_apply`).
* `bTup : Tup → B`, `bNK : Nat_k(F, K) → B` (`bNK_apply`).
* **`isSerreFibration_bTup`**: a cube lifting problem is solved coordinatewise by relative Serre
  homotopy lifting for the CW pair `{*} × I^m ⊂ Yᵢ × I^m` against `Eᵢ → B`, with prescribed initial
  lift `f_{i,z}` and prescribed lift `sᵢ(β(z, t))` on the basepoint; the lifts are assembled by the
  exponential law. No contraction or continuously chosen inverse is used.
* **`isSerreFibration_bNK`**: hence `Nat_k(F, K) → B` is a Serre fibration.
-/

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre
open scoped unitInterval

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

variable {n : ℕ} {Yf : CWFactors.{u} n} {E : Rig n ⥤ TopCat.{u}}

/-! ### Continuity of the comparison -/

/-- `q ↦ fᵢ(q)`, continuous into `[Yᵢ, Eᵢ]ₖ`. -/
def fSingK (i : Fin n) : C(NE Yf (Kfun E), kHom.{u} (Yf.Y i) (E.obj (sing i))) :=
  expEquiv ⟨fun w => (kt (evE Yf (Kfun E) (sing i)
      (kProdMap (⟨ins Yf i, continuous_ins Yf i⟩ : C(Yf.Y i, Fobj Yf (sing i)))
        (ContinuousMap.id (NE Yf (Kfun E))) w))).1.2 (ci i),
    ((continuous_apply (ci i)).comp (continuous_snd.comp (continuous_subtype_val.comp
      WithGeneratedByTopology.continuous_equiv))).comp
      ((evE Yf (Kfun E) (sing i)).continuous.comp (kProdMap _ _).continuous)⟩

theorem continuous_toTup :
    Continuous fun q : NE Yf (Kfun E) => (toTup (nat q) : TupSet Yf E) := by
  refine Continuous.subtype_mk ((?_ : Continuous fun q : NE Yf (Kfun E) => bK (nat q)).prodMk
    (continuous_pi fun i => ?_)) _
  · exact (continuous_fst.comp (continuous_subtype_val.comp WithGeneratedByTopology.continuous_equiv)).comp
      ((continuous_hom_eval (ptF Yf (zero n))).comp (continuous_nat_apply (zero n)))
  · exact (WithGeneratedByTopology.continuous_equiv.comp (fSingK (Yf := Yf) (E := E) i).continuous).congr
      fun q => rfl

/-- `z ↦ fᵢ`, continuous into `[Yᵢ, Eᵢ]ₖ`. -/
def zHom (i : Fin n) : C(Tup Yf E, kHom.{u} (Yf.Y i) (E.obj (sing i))) :=
  ⟨fun z => WithGeneratedByTopology.equiv.symm ((WithGeneratedByTopology.equiv z).1.2 i),
    StableAdams.ArithmeticFractureSquare.CompactTest.continuous_symm_comp ((continuous_apply i).comp (continuous_snd.comp
      (continuous_subtype_val.comp WithGeneratedByTopology.continuous_equiv)))⟩

/-- The joint inverse map `F(S) ×ₖ Tup → K(S)`. -/
def ofTupK (S : Rig n) : C(kProd.{u} (Fobj Yf S) (Tup Yf E), Kobj E S) :=
  ⟨fun w => WithGeneratedByTopology.equiv.symm (ofTupSet (WithGeneratedByTopology.equiv
      (WithGeneratedByTopology.equiv w).2) S (WithGeneratedByTopology.equiv w).1),
    StableAdams.ArithmeticFractureSquare.CompactTest.continuous_symm_comp (Continuous.subtype_mk
      (((continuous_fst.comp (continuous_subtype_val.comp WithGeneratedByTopology.continuous_equiv)).comp
        continuous_kProd_snd).prodMk (continuous_pi fun j =>
        ((evK.{u} (A := Yf.Y j.1) (Z := E.obj (sing j.1))).continuous.comp
          (kProdMap ⟨fun x => coord Yf x j, continuous_coord Yf j⟩ (zHom j.1)).continuous).congr
          fun w => rfl)) _)⟩

theorem continuous_ofTup : Continuous fun z : Tup Yf E => (ofTup (WithGeneratedByTopology.equiv z) :
    NatSet Yf (Kfun E)) := by
  refine Continuous.subtype_mk (continuous_pi fun S => ?_) _
  exact (WithGeneratedByTopology.continuous_equiv.comp (expEquiv (ofTupK (Yf := Yf) (E := E) S)).continuous).congr
    fun z => rfl

/-- **`Nat_k(F, K) ≃ₜ Tup`.** -/
def nkHomeo : NE Yf (Kfun E) ≃ₜ Tup Yf E where
  toFun q := WithGeneratedByTopology.equiv.symm (toTup (nat q))
  invFun z := WithGeneratedByTopology.equiv.symm (ofTup (WithGeneratedByTopology.equiv z))
  left_inv q := congrArg WithGeneratedByTopology.equiv.symm (ofTup_toTup (nat q))
  right_inv z := by
    show WithGeneratedByTopology.equiv.symm (toTup (ofTup (WithGeneratedByTopology.equiv z))) = z
    rw [toTup_ofTup]; rfl
  continuous_toFun := StableAdams.ArithmeticFractureSquare.CompactTest.continuous_symm_comp continuous_toTup
  continuous_invFun := StableAdams.ArithmeticFractureSquare.CompactTest.continuous_symm_comp continuous_ofTup

theorem nkHomeo_apply (q : NE Yf (Kfun E)) :
    WithGeneratedByTopology.equiv (nkHomeo q) = toTup (nat q) := rfl

theorem nkHomeo_symm_apply (z : Tup Yf E) :
    nat (nkHomeo.symm z) = ofTup (WithGeneratedByTopology.equiv z) := rfl

variable (Yf E) in
/-- The projection `Tup → B`. -/
def bTup : C(Tup Yf E, Bse E) :=
  ⟨fun z => (WithGeneratedByTopology.equiv z).1.1,
    continuous_fst.comp (continuous_subtype_val.comp WithGeneratedByTopology.continuous_equiv)⟩

variable (Yf E) in
/-- The projection `Nat_k(F, K) → B`, `p ↦` the base point of `p_{0}(*)`. -/
def bNK : C(NE Yf (Kfun E), Bse E) :=
  (bTup Yf E).comp ⟨nkHomeo (Yf := Yf) (E := E), nkHomeo.continuous⟩

theorem bNK_apply (q : NE Yf (Kfun E)) : bNK Yf E q = bK (nat q) := rfl

/-! ### The Serre property -/

/-- Serre fibrations are invariant under homeomorphisms over the base. -/
theorem isSerreFibration_comp_homeo {X X' B : Type*} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace B] (e : X ≃ₜ X') (p : C(X', B)) (hp : IsSerreFibration p) :
    IsSerreFibration (p.comp (e : C(X, X'))) := by
  intro m g H hH
  obtain ⟨L, hL0, hpL⟩ := hp m ((e : C(X, X')).comp g) H hH
  refine ⟨(e.symm : C(X', X)).comp L, fun x => ?_, ?_⟩
  · simp [hL0]
  · ext q; simpa using DFunLike.congr_fun hpL q

section Lift

variable (hser : ∀ S, IsSerreFibration (pr E S))
include hser

/-- The coordinatewise relative lift. -/
theorem exists_coord_lift (i : Fin n) {m : ℕ} (g : C(Cube m, Tup Yf E)) (H : C(Cube m × I, Bse E))
    (hH : ∀ x, H (x, 0) = bTup Yf E (g x)) :
    ∃ l : C(Yf.Y i × (Cube m × I), E.obj (sing i)),
      (∀ y z, l (y, (z, 0)) = (WithGeneratedByTopology.equiv (g z)).1.2 i y) ∧
      (∀ z t, l (Yf.y₀ i, (z, t)) = sec E (sing i) (H (z, t))) ∧
      ∀ q, pr E (sing i) (l q) = H q.2 := by
  classical
  have := StableAdams.ArithmeticFractureSquare.Serre.isGeneratedBy_tests_of_compact.{u} (Cube m)
  letI := StableAdams.ArithmeticFractureSquare.CWHEP.relCWComplexOfSubcomplex (Yf.pt i)
  -- the joint initial map `Yᵢ × I^m → Eᵢ`
  let g0 : C(Yf.Y i × Cube m, E.obj (sing i)) := jointOf ((zHom i).comp g)
  have hg0 : ∀ y z, g0 (y, z) = (WithGeneratedByTopology.equiv (g z)).1.2 i y := fun _ _ => rfl
  let G : Yf.Y i × (Cube m × I) → E.obj (sing i) := fun q =>
    if q.2.2 = 0 then g0 (q.1, q.2.1) else sec E (sing i) (H q.2)
  have hGb : ContinuousOn G {q | q.2.2 = 0} := by
    refine (g0.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).continuousOn.congr
      fun q hq => ?_
    simp only [G, ite_eq_left (show q.2.2 = 0 from hq)]
    rfl
  have hGp : ContinuousOn G {q | q.1 = Yf.y₀ i} := by
    refine ((sec E (sing i)).continuous.comp (H.continuous.comp continuous_snd)).continuousOn.congr
      fun q hq => ?_
    simp only [G]
    split_ifs with h
    · show g0 (q.1, q.2.1) = sec E (sing i) (H q.2)
      have hq' : q.1 = Yf.y₀ i := hq
      rw [hq', hg0, ((WithGeneratedByTopology.equiv (g q.2.1)).2.2 i)]
      show sec E (sing i) (bTup Yf E (g q.2.1)) = _
      rw [← hH]
      congr 2
      exact Prod.ext rfl h.symm
    · rfl
  have hGc : ContinuousOn G ({q | q.2.2 = 0} ∪ {q | q.1 = Yf.y₀ i}) :=
    hGb.union_of_isClosed hGp (isClosed_eq (continuous_snd.comp continuous_snd) continuous_const)
      (isClosed_eq continuous_fst continuous_const)
  have hlift := cw_domain_relative_serre_homotopy_lifting (C := (univ : Set (Yf.Y i)))
    (D := (Yf.pt i : Set (Yf.Y i))) (pr E (sing i)) (hser (sing i)) m
  let A := {q : ↥(univ : Set (Yf.Y i)) × (Cube m × I) | q.2.2 = 0 ∨ (q.1 : Yf.Y i) ∈ (Yf.pt i : Set _)}
  let ι : C(A, Yf.Y i × (Cube m × I)) := ⟨fun q => (q.1.1.1, q.1.2), by fun_prop⟩
  have hιG : ∀ q : A, ι q ∈ ({q | q.2.2 = 0} ∪ {q | q.1 = Yf.y₀ i} : Set (Yf.Y i × (Cube m × I))) := by
    rintro ⟨q, hq | hq⟩
    · exact Or.inl hq
    · right; rw [Yf.hpt i] at hq; exact hq
  let gA : C(A, E.obj (sing i)) := ⟨G ∘ ι, hGc.comp_continuous ι.continuous hιG⟩
  let hB : C(↥(univ : Set (Yf.Y i)) × (Cube m × I), Bse E) := ⟨fun q => H q.2, by fun_prop⟩
  obtain ⟨L, hLA, hpL⟩ := hlift gA hB fun q => by
    show H q.1.2 = pr E (sing i) (G (q.1.1.1, q.1.2))
    simp only [G]
    split_ifs with h
    · rw [hg0, (WithGeneratedByTopology.equiv (g q.1.2.1)).2.1 i]
      show H q.1.2 = bTup Yf E (g q.1.2.1)
      rw [← hH]
      congr 1; exact Prod.ext rfl h
    · exact (pr_sec E _ _).symm
  let e : Yf.Y i × (Cube m × I) → ↥(univ : Set (Yf.Y i)) × (Cube m × I) := fun q => (⟨q.1, trivial⟩, q.2)
  refine ⟨L.comp ⟨e, by fun_prop⟩, fun y z => ?_, fun z t => ?_, fun q => ?_⟩
  · have := hLA ⟨e (y, (z, 0)), Or.inl rfl⟩
    exact this.trans (by simp [gA, G, ι, e, hg0])
  · have hm : ((⟨Yf.y₀ i, trivial⟩ : (univ : Set (Yf.Y i))) : Yf.Y i) ∈ (Yf.pt i : Set _) := by
      rw [Yf.hpt i]; rfl
    have := hLA ⟨e (Yf.y₀ i, (z, t)), Or.inr hm⟩
    refine this.trans ?_
    show G (Yf.y₀ i, (z, t)) = _
    simp only [G]
    split_ifs with h
    · rw [hg0, (WithGeneratedByTopology.equiv (g z)).2.2 i]
      show sec E (sing i) (bTup Yf E (g z)) = _
      rw [← hH]
      show sec E (sing i) (H (z, 0)) = sec E (sing i) (H (z, t))
      rw [← h]
    · rfl
  · exact DFunLike.congr_fun hpL (e q)

/-- **`Tup → B` is an ordinary Serre fibration.** -/
theorem isSerreFibration_bTup : IsSerreFibration (bTup Yf E) := by
  intro m g H hH
  haveI := StableAdams.ArithmeticFractureSquare.Serre.isGeneratedBy_tests_of_compact.{u} (Cube m × I)
  choose l hl0 hlpt hlp using fun i => exists_coord_lift hser i g H hH
  let Lset : Cube m × I → TupSet Yf E := fun k =>
    ⟨(H k, fun i => WithGeneratedByTopology.equiv (curryOf (l i) k)),
      fun i y => hlp i (y, k), fun i => hlpt i k.1 k.2⟩
  have hL : Continuous Lset := Continuous.subtype_mk (H.continuous.prodMk (continuous_pi fun i =>
    WithGeneratedByTopology.continuous_equiv.comp (curryOf (l i)).continuous)) _
  refine ⟨⟨WithGeneratedByTopology.equiv.symm ∘ Lset,
    StableAdams.ArithmeticFractureSquare.CompactTest.continuous_symm_comp hL⟩, fun x => ?_, ?_⟩
  · show WithGeneratedByTopology.equiv.symm (Lset (x, 0)) = g x
    apply (WithGeneratedByTopology.equiv (X := tests.{u}) (Y := TupSet Yf E)).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    refine Prod.ext (hH x) (funext fun i => ContinuousMapGeneratedBy.ext (funext fun y => ?_))
    exact hl0 i y x
  · ext k; rfl

/-- **`Nat_k(F, K) → B` is an ordinary Serre fibration.** -/
theorem isSerreFibration_bNK : IsSerreFibration (bNK Yf E) :=
  isSerreFibration_comp_homeo nkHomeo _ (isSerreFibration_bTup hser)

end Lift

end StableAdams.ConnectiveComplexKTheory.Principalization
