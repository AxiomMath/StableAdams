module

public import StableAdams.Algebra.Homology.SpectralSequence.FilteredComplexConnectingMap
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.RelativeSimplexProduct.Homology
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Elementary facts on the concrete relative homology `HRel`

Generic helpers for comparing classes: reindexing `HRel` along equalities of indices
(`hrelCast`), linearity of the class map `hcl`, and the passage from Mathlib's homology classes
(`homClass`) to `hcl`.
-/

open CategoryTheory Limits

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace SimplicialModel

open StableAdams.ArithmeticFractureSquare.FilteredSpectral StableAdams.ArithmeticFractureSquare.SimplicialFiltration

variable {R : Type u} [CommRing R] {C : ChainComplex (ModuleCat.{u} R) ℕ} (Fl : Filtration C)

/-- Reindexing `HRel` along equalities of all three indices. -/
def hrelCast {p p' q q' : ℤ} {N N' : ℕ} (hp : p = p') (hq : q = q') (hN : N = N') :
    HRel Fl p q N ≃ₗ[R] HRel Fl p' q' N' := by
  subst hp hq hN
  exact LinearEquiv.refl R _

lemma hrelCast_hcl {p p' q q' : ℤ} {N N' : ℕ} (hp : p = p') (hq : q = q') (hN : N = N')
    (x : C.X N) (hx : x ∈ Cyc Fl p q N) (hx' : (C.XIsoOfEq hN).hom.hom x ∈ Cyc Fl p' q' N') :
    hrelCast Fl hp hq hN (hcl Fl x hx) = hcl Fl ((C.XIsoOfEq hN).hom.hom x) hx' := by
  subst hp hq hN
  rfl

lemma hcl_add {p q : ℤ} {n : ℕ} (x y : C.X n) (hx : x ∈ Cyc Fl p q n) (hy : y ∈ Cyc Fl p q n) :
    hcl Fl x hx + hcl Fl y hy = hcl Fl (x + y) (add_mem hx hy) := rfl

lemma hcl_smul {p q : ℤ} {n : ℕ} (r : R) (x : C.X n) (hx : x ∈ Cyc Fl p q n) :
    r • hcl Fl x hx = hcl Fl (r • x) (Submodule.smul_mem _ r hx) := rfl

lemma hcl_sum {p q : ℤ} {n : ℕ} {ι : Type*} (s : Finset ι) (x : ι → C.X n)
    (hx : ∀ i, x i ∈ Cyc Fl p q n) :
    ∑ i ∈ s, hcl Fl (x i) (hx i) = hcl Fl (∑ i ∈ s, x i) (Submodule.sum_mem _ fun i _ => hx i) := by
  change ∑ i ∈ s, toHRel Fl p q n ⟨x i, hx i⟩ = toHRel Fl p q n ⟨_, _⟩
  rw [← map_sum]
  congr 1
  ext1
  simp

lemma hcl_congr' {p q : ℤ} {n : ℕ} {x y : C.X n} (h : x = y) (hx : x ∈ Cyc Fl p q n)
    (hy : y ∈ Cyc Fl p q n) : hcl Fl x hx = hcl Fl y hy := by
  subst h; rfl

/-- A representative of a Mathlib cycle of `F_p/F_q` lies in `Cyc`. -/
lemma mem_Cyc_of_cycle {p q : ℤ} {N : ℕ} (m : ModuleCat.of R R ⟶ (relComplex Fl p q).X N)
    (hm : m ≫ (relComplex Fl p q).d N (N - 1) = 0) (x : C.X N) (hxF : x ∈ Fl.F p N)
    (hmx : m.hom 1 = Submodule.Quotient.mk ⟨x, hxF⟩) : x ∈ Cyc Fl p q N := by
  refine ⟨hxF, ?_⟩
  have h := congrArg (fun φ => ModuleCat.Hom.hom φ (1 : R)) hm
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] at h
  rw [hmx] at h
  change relD Fl p q N (N - 1) (Submodule.Quotient.mk _) = 0 at h
  rw [relD_mk, Submodule.Quotient.mk_eq_zero] at h
  exact h

/-- **Mathlib classes versus concrete classes.** -/
lemma homologyEquiv_symm_homClass {p q : ℤ} {N : ℕ}
    (m : ModuleCat.of R R ⟶ (relComplex Fl p q).X N)
    (hm : m ≫ (relComplex Fl p q).d N (N - 1) = 0) (x : C.X N) (hxF : x ∈ Fl.F p N)
    (hmx : m.hom 1 = Submodule.Quotient.mk ⟨x, hxF⟩) (hx : x ∈ Cyc Fl p q N) :
    (homologyEquiv Fl p q N).symm ((homClass (relComplex Fl p q) N m hm).hom 1) = hcl Fl x hx := by
  rw [LinearEquiv.symm_apply_eq]
  change _ = toMathlibHomology Fl p q N (hcl Fl x hx)
  rw [toMathlibHomology_hcl]
  change ((relComplex Fl p q).homologyπ N).hom
      (((relComplex Fl p q).liftCycles m (N - 1) (down_nat_next N) hm).hom 1) = _
  congr 1
  apply iCycles_injective'
  rw [iCycles_cycMap, ← ModuleCat.comp_apply, HomologicalComplex.liftCycles_i, hmx]
  rfl

end SimplicialModel

end StableAdams.ArithmeticFractureSquare
