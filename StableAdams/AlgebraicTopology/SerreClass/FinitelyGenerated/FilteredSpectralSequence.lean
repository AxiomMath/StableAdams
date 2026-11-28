module

public import StableAdams.Algebra.Homology.SpectralSequence.FilteredComplexConvergence
public import Mathlib.GroupTheory.Finiteness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.Basic

@[expose] public section

/-!
# Finite generation through a first-quadrant filtered spectral sequence

For a filtration `Fl` of a chain complex `C` of `R`-modules (`StableAdams.ArithmeticFractureSquare.FilteredSpectral`):

* `fg_subQuot`: a subquotient of a finitely generated module is finitely generated;
* `fg_E_succ`: the next page is a subquotient of the previous one;
* `fg_E_of_neighbours`: page `r` at `(a, n)` is finitely generated if page `r + 1` there and the source
  of the incoming and the target of the outgoing differential are (two-out-of-three along
  `E ⟶ E` and the homology identification `nextPageEquiv`);
* `fg_Hc_of_Einf`: for a first-quadrant filtration, `H_n(C)` is finitely generated if every
  `E^∞_{a,n}`, `0 ≤ a ≤ n`, is (`EinfEquiv` and the finite filtration `FH`);
* `fg_Einf_of_Hc`: conversely each `E^∞_{a,n}` is a subquotient of `H_n(C)`.
-/

open StableAdams.ArithmeticFractureSquare.FilteredSpectral StableAdams.ArithmeticFractureSquare.FieldDuality

universe u

namespace StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration

variable {R : Type u} [CommRing R]

theorem fg_submodule {M : Type*} [AddCommGroup M] [Module R M] (p : Submodule R M)
    (h : AddGroup.FG M) : AddGroup.FG p :=
  fg_of_injective p.subtype.toAddMonoidHom Subtype.val_injective h

theorem fg_quotient {M : Type*} [AddCommGroup M] [Module R M] (p : Submodule R M)
    (h : AddGroup.FG M) : AddGroup.FG (M ⧸ p) :=
  fg_of_surjective p.mkQ.toAddMonoidHom (Submodule.mkQ_surjective p) h

theorem fg_subQuot {M : Type*} [AddCommGroup M] [Module R M] (p q : Submodule R M)
    (h : AddGroup.FG M) : AddGroup.FG (SubQuot p q) :=
  fg_quotient _ (fg_submodule p h)

/-- An extension of submodules: `q ≤ p`, `q` and `p / q` finitely generated. -/
theorem fg_of_subQuot {M : Type*} [AddCommGroup M] [Module R M] {p q : Submodule R M} (hqp : q ≤ p)
    (hq : AddGroup.FG q) (hpq : AddGroup.FG (SubQuot p q)) : AddGroup.FG p := by
  refine fg_of_exact (Submodule.inclusion hqp).toAddMonoidHom
    (Submodule.comap p.subtype q).mkQ.toAddMonoidHom (fun x => ?_) (fun y hy => ?_) hq hpq
  · simp only [LinearMap.toAddMonoidHom_coe, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_inclusion]
    exact x.2
  · simp only [LinearMap.toAddMonoidHom_coe, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply] at hy
    exact ⟨⟨y, hy⟩, rfl⟩

variable {C : ChainComplex (ModuleCat.{u} R) ℕ} (Fl : Filtration C)

theorem fg_E_succ (r : ℕ) (a : ℤ) (n : ℕ) (h : AddGroup.FG (E Fl r a n)) :
    AddGroup.FG (E Fl (r + 1) a n) :=
  fg_of_addEquiv (nextPageEquiv Fl r a n).symm.toAddEquiv (fg_subQuot _ _ h)

/-- **Two-out-of-three on a page.** -/
theorem fg_E_of_neighbours (r : ℕ) (a : ℤ) (n : ℕ) (hnext : AddGroup.FG (E Fl (r + 1) a n))
    (hin : AddGroup.FG (E Fl r (a + (r + 1)) (n + 1)))
    (hout : AddGroup.FG (E Fl r (a - (r + 1)) (n - 1))) : AddGroup.FG (E Fl r a n) := by
  have hrange : AddGroup.FG (LinearMap.range (drIn Fl r a n)) :=
    fg_of_surjective (drIn Fl r a n).rangeRestrict.toAddMonoidHom
      (LinearMap.surjective_rangeRestrict _) hin
  have hle : LinearMap.range (drIn Fl r a n) ≤ LinearMap.ker (dr Fl r a n) := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, dr_drIn]; rfl
  have hker : AddGroup.FG (LinearMap.ker (dr Fl r a n)) := by
    refine fg_of_exact (Submodule.inclusion hle).toAddMonoidHom
      (Submodule.comap (LinearMap.ker (dr Fl r a n)).subtype
        (LinearMap.range (drIn Fl r a n))).mkQ.toAddMonoidHom (fun x => ?_) (fun y hy => ?_)
      hrange (fg_of_addEquiv (nextPageEquiv Fl r a n).toAddEquiv hnext)
    · simp only [LinearMap.toAddMonoidHom_coe, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_inclusion]
      exact x.2
    · simp only [LinearMap.toAddMonoidHom_coe, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply] at hy
      exact ⟨⟨y, hy⟩, rfl⟩
  refine fg_of_exact (LinearMap.ker (dr Fl r a n)).subtype.toAddMonoidHom
    (dr Fl r a n).toAddMonoidHom (fun x => x.2) (fun y hy => ⟨⟨y, hy⟩, rfl⟩) hker hout

variable {Fl}

/-- **The abutment is finitely generated** if every `E^∞_{a,n}` is. -/
theorem fg_Hc_of_Einf (hF : FirstQuadrant Fl) (n : ℕ)
    (h : ∀ a : ℕ, a ≤ n → AddGroup.FG (Einf Fl a n)) : AddGroup.FG (Hc C n) := by
  have key : ∀ a : ℕ, a ≤ n → AddGroup.FG (FH Fl a n) := by
    intro a
    induction a with
    | zero =>
      intro _
      have hbot : FH Fl ((0 : ℕ) - 1 : ℤ) n = ⊥ := FH_neg hF (by norm_num) n
      have hq := fg_of_addEquiv (EinfEquiv hF ((0 : ℕ) : ℤ) n (by norm_num) (by push_cast; omega)).toAddEquiv
        (h 0 (Nat.zero_le _))
      refine fg_of_subQuot (q := FH Fl ((0 : ℕ) - 1 : ℤ) n) (FH_mono (by omega) n) ?_ hq
      rw [hbot]; exact fg_of_subsingleton
    | succ a ih =>
      intro ha
      have hq := fg_of_addEquiv (EinfEquiv hF ((a + 1 : ℕ) : ℤ) n (by positivity) (by push_cast; omega)).toAddEquiv
        (h (a + 1) ha)
      have hprev : FH Fl ((a + 1 : ℕ) - 1 : ℤ) n = FH Fl (a : ℤ) n := by congr 1; push_cast; ring
      refine fg_of_subQuot (q := FH Fl ((a + 1 : ℕ) - 1 : ℤ) n) (FH_mono (by omega) n) ?_ hq
      rw [hprev]; exact ih (by omega)
  have htop := key n le_rfl
  rw [FH_top hF n] at htop
  exact fg_of_addEquiv (Submodule.topEquiv (R := R) (M := Hc C n)).toAddEquiv htop

/-- Each `E^∞_{a,n}` is a subquotient of `H_n(C)`. -/
theorem fg_Einf_of_Hc (hF : FirstQuadrant Fl) (a : ℤ) (n : ℕ) (h0 : 0 ≤ a) (ha : a ≤ (n : ℤ) + 1)
    (h : AddGroup.FG (Hc C n)) : AddGroup.FG (Einf Fl a n) :=
  fg_of_addEquiv (EinfEquiv hF a n h0 ha).symm.toAddEquiv (fg_subQuot _ _ h)

end StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration
