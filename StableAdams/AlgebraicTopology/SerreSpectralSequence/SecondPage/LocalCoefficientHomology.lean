module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.SecondPage.TwistedDifferential
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The second page is local-coefficient homology

`secondPageEquiv p R a b : E²_{a, a+b} ≃ H_a(C_*(Y; H_b(p; R)))`, where `E²` is the page
`E (baseFiltration p R) 1 a (a + b)` of the filtered spectral sequence of the base filtration and
the right side is the concrete homology `Hc` (`ker d_a / im d_{a+1}`) of `twistedChains p R b`:
the second page is the homology of `d¹` (`nextPageEquiv`), and under the first-page
identifications `d¹` is the twisted differential (`delta_gradedHomologyEquiv_symm`).
-/

open CategoryTheory Limits Simplicial HomotopicalAlgebra Opposite

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace SimplicialModel

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialFiltration
  StableAdams.ArithmeticFractureSquare.FilteredSpectral StableAdams.ArithmeticFractureSquare.FieldDuality

/-! ### Subquotients of compatible pairs of maps -/

section SubQuotCongr

variable {R : Type*} [Ring R] {A A' B B' C C' : Type*} [AddCommGroup A] [Module R A]
  [AddCommGroup A'] [Module R A'] [AddCommGroup B] [Module R B] [AddCommGroup B'] [Module R B']
  [AddCommGroup C] [Module R C] [AddCommGroup C'] [Module R C']
  (f : A →ₗ[R] B) (g : C →ₗ[R] A) (f' : A' →ₗ[R] B') (g' : C' →ₗ[R] A') (eA : A ≃ₗ[R] A')
  (eC : C ≃ₗ[R] C') (hker : ∀ x, f x = 0 ↔ f' (eA x) = 0) (hg : ∀ c, eA (g c) = g' (eC c))

include hker in
lemma map_ker_eq : (LinearMap.ker f).map eA.toLinearMap = LinearMap.ker f' := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hker x).1 hx
  · intro hy
    refine ⟨eA.symm y, (hker _).2 ?_, eA.apply_symm_apply y⟩
    rw [eA.apply_symm_apply]
    exact hy

include hker in
/-- `ker f ≃ ker f'` through `eA`. -/
noncomputable def kerCongr : LinearMap.ker f ≃ₗ[R] LinearMap.ker f' :=
  (eA.submoduleMap (LinearMap.ker f)).trans (LinearEquiv.ofEq _ _ (map_ker_eq f f' eA hker))

include hker in
lemma kerCongr_apply (x : LinearMap.ker f) : (kerCongr f f' eA hker x : A') = eA x := rfl

include hg in
lemma mem_range_iff (x : A) : eA x ∈ LinearMap.range g' ↔ x ∈ LinearMap.range g := by
  constructor
  · rintro ⟨c', hc'⟩
    refine ⟨eC.symm c', eA.injective ?_⟩
    rw [hg, eC.apply_symm_apply, hc']
  · rintro ⟨c, rfl⟩
    exact ⟨eC c, (hg c).symm⟩

include hker hg in
/-- **The subquotients `ker f / im g` and `ker f' / im g'` of compatible pairs are isomorphic.** -/
noncomputable def subQuotCongr :
    SubQuot (LinearMap.ker f) (LinearMap.range g) ≃ₗ[R]
      SubQuot (LinearMap.ker f') (LinearMap.range g') :=
  Submodule.Quotient.equiv _ _ (kerCongr f f' eA hker) (by
    ext y
    rw [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap, Submodule.mem_comap,
      Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_subtype]
    rw [← mem_range_iff g g' eA eC hg]
    change eA (((kerCongr f f' eA hker).symm y : A)) ∈ _ ↔ _
    rw [← kerCongr_apply f f' eA hker, LinearEquiv.apply_symm_apply])

include hker hg in
lemma subQuotCongr_mk (x : LinearMap.ker f) :
    subQuotCongr f g f' g' eA eC hker hg (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (kerCongr f f' eA hker x) := rfl

end SubQuotCongr

variable (R : Type u) [CommRing R] {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p]

/-! ### Reindexing the pages -/

/-- Reindexing `E` along equalities of indices. -/
def castE {C : ChainComplex (ModuleCat.{u} R) ℕ} (Fl : Filtration C) {r : ℕ} {a a' : ℤ}
    {N N' : ℕ} (ha : a = a') (hN : N = N') : E Fl r a N ≃ₗ[R] E Fl r a' N' := by
  subst ha hN
  exact LinearEquiv.refl R _

lemma castE_mkE {C : ChainComplex (ModuleCat.{u} R) ℕ} (Fl : Filtration C) {r : ℕ} {a a' : ℤ}
    {N N' : ℕ} (ha : a = a') (hN : N = N') (x : C.X N) (hx : x ∈ Zr Fl (r + 1) a N)
    (hx' : (C.XIsoOfEq hN).hom.hom x ∈ Zr Fl (r + 1) a' N') :
    castE R Fl ha hN (mkE Fl x hx) = mkE Fl ((C.XIsoOfEq hN).hom.hom x) hx' := by
  subst ha hN
  rfl

open Classical in
/-- `gradedHomologyEquiv` with codomain the twisted chains. -/
noncomputable def gradedHomologyEquivGr (a b : ℕ) :
    HGr (baseFiltration p R) (a : ℤ) (a + b) ≃ₗ[R] TwC R b p a :=
  gradedHomologyEquiv p R a b

/-- The first page in bidegree `(a, b)` is the module of twisted `a`-chains. -/
noncomputable def firstPageTwisted (a b : ℕ) :
    E (baseFiltration p R) 0 (a : ℤ) (a + b) ≃ₗ[R] TwC R b p a :=
  (firstPageEquiv (baseFiltration p R) (a : ℤ) (a + b)).trans (gradedHomologyEquivGr R p a b)

lemma firstPageTwisted_mkE (a b : ℕ) (x : (X.normalizedChainComplex (ModuleCat.of R R)).X (a + b))
    (hx : x ∈ Zr (baseFiltration p R) (0 + 1) (a : ℤ) (a + b)) :
    firstPageTwisted R p a b (mkE _ x hx) =
      (gradedHomologyEquivRel R p a b) (hcl (baseFiltration p R) x hx) := rfl

lemma mem_Zr_cast {C : ChainComplex (ModuleCat.{u} R) ℕ} (Fl : Filtration C) {r : ℕ} {a a' : ℤ}
    {N N' : ℕ} (ha : a = a') (hN : N = N') {x : C.X N} (hx : x ∈ Zr Fl r a N) :
    (C.XIsoOfEq hN).hom.hom x ∈ Zr Fl r a' N' := by
  subst ha hN
  simpa using hx

lemma mem_Cyc_cast {C : ChainComplex (ModuleCat.{u} R) ℕ} (Fl : Filtration C) {a a' q q' : ℤ}
    {N N' : ℕ} (ha : a = a') (hq : q = q') (hN : N = N') {x : C.X N} (hx : x ∈ Cyc Fl a q N) :
    (C.XIsoOfEq hN).hom.hom x ∈ Cyc Fl a' q' N' := by
  subst ha hq hN
  simpa using hx

/-! ### The differentials correspond -/

/-- `delta_hcl` for a representative given as an element of `Z¹`. -/
lemma delta_hcl_zr {C : ChainComplex (ModuleCat.{u} R) ℕ} (Fl : Filtration C) {a c : ℤ} {N : ℕ}
    (x : C.X N) (hx : x ∈ Zr Fl (0 + 1) a N) :
    delta Fl a (a - 1) c N (hcl Fl (p := a) (q := a - 1) x hx) =
      hcl Fl (dO C N x) (dO_mem_Cyc Fl x hx) :=
  delta_hcl Fl x hx

lemma cast_succ_sub_zero_one (n : ℕ) : ((n + 1 : ℕ) : ℤ) - ((0 + 1 : ℕ) : ℤ) = (n : ℤ) := by
  push_cast; ring

/-- **Outgoing**: under the first-page identifications, `d¹` is the twisted differential. -/
lemma twistedD_firstPageTwisted (n b : ℕ)
    (e : E (baseFiltration p R) 0 ((n + 1 : ℕ) : ℤ) (n + 1 + b)) :
    twistedD R b p n (firstPageTwisted R p (n + 1) b e) =
      firstPageTwisted R p n b (castE R (baseFiltration p R) (cast_succ_sub_zero_one n)
        (succ_add_sub_one n b) (dr (baseFiltration p R) 0 ((n + 1 : ℕ) : ℤ) (n + 1 + b) e)) := by
  obtain ⟨x, hx, rfl⟩ := mkE_surjective _ e
  have hd := delta_gradedHomologyEquiv_symm R p n b (firstPageTwisted R p (n + 1) b (mkE _ x hx))
  rw [LinearEquiv.eq_symm_apply] at hd
  rw [← hd, firstPageTwisted_mkE, LinearEquiv.symm_apply_apply]
  refine (congrArg (fun z => gradedHomologyEquivRel R p n b (hrelCast (baseFiltration p R)
    (cast_succ_sub_one n) rfl (succ_add_sub_one n b) z))
      (delta_hcl_zr R _ (c := (n : ℤ) - 1) x hx)).trans ?_
  refine (congrArg (gradedHomologyEquivRel R p n b) (hrelCast_hcl _ _ _ _ _ _
    (mem_Cyc_cast R _ (cast_succ_sub_one n) rfl (succ_add_sub_one n b)
      (dO_mem_Cyc (baseFiltration p R) (c := (n : ℤ) - 1) x hx)))).trans ?_
  conv_rhs => rw [dr_mkE, castE_mkE _ _ _ _ _ _ (mem_Zr_cast R _ (by push_cast; ring)
    (succ_add_sub_one n b) (dO_mem_Zr _ 0 _ _ x hx))]
  rfl

/-- **Incoming**: `(E¹ ≅ C_a) ∘ d¹ = twistedD ∘ (E¹ ≅ C_{a+1})` (after reindexing). -/
lemma firstPageTwisted_drIn (a b : ℕ)
    (e : E (baseFiltration p R) 0 ((a : ℤ) + (0 + 1 : ℕ)) (a + b + 1)) :
    firstPageTwisted R p a b (drIn (baseFiltration p R) 0 (a : ℤ) (a + b) e) =
      twistedD R b p a (firstPageTwisted R p (a + 1) b (castE R (baseFiltration p R)
        (show (a : ℤ) + ((0 + 1 : ℕ) : ℤ) = ((a + 1 : ℕ) : ℤ) by push_cast; ring)
        (show a + b + 1 = a + 1 + b by omega) e)) := by
  obtain ⟨x, hx, rfl⟩ := mkE_surjective _ e
  have hx' := mem_Zr_cast R (baseFiltration p R)
    (show (a : ℤ) + ((0 + 1 : ℕ) : ℤ) = ((a + 1 : ℕ) : ℤ) by push_cast; ring)
    (show a + b + 1 = a + 1 + b by omega) hx
  have hd := delta_gradedHomologyEquiv_symm R p a b
    (firstPageTwisted R p (a + 1) b (mkE _ _ hx'))
  rw [LinearEquiv.eq_symm_apply] at hd
  conv_rhs => rw [castE_mkE _ _ _ _ _ _ hx', ← hd, firstPageTwisted_mkE,
    LinearEquiv.symm_apply_apply]
  refine Eq.trans ?_ (congrArg (fun z => gradedHomologyEquivRel R p a b (hrelCast
    (baseFiltration p R) (cast_succ_sub_one a) rfl (succ_add_sub_one a b) z))
      (delta_hcl_zr R _ (c := (a : ℤ) - 1) _ hx')).symm
  refine Eq.trans ?_ (congrArg (gradedHomologyEquivRel R p a b) (hrelCast_hcl _ _ _ _ _ _
    (mem_Cyc_cast R _ (cast_succ_sub_one a) rfl (succ_add_sub_one a b)
      (dO_mem_Cyc (baseFiltration p R) (c := (a : ℤ) - 1) _ hx')))).symm
  change gradedHomologyEquivRel R p a b (hcl (baseFiltration p R) _ _) = _
  congr 1
  refine hcl_congr' _ ?_ _ _
  change _ = ((X.normalizedChainComplex (ModuleCat.of R R)).XIsoOfEq _).hom.hom
    ((((X.normalizedChainComplex (ModuleCat.of R R)).d (a + 1 + b) (a + 1 + b - 1))).hom
      (((X.normalizedChainComplex (ModuleCat.of R R)).XIsoOfEq _).hom.hom x))
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, HomologicalComplex.d_comp_XIsoOfEq_hom,
    HomologicalComplex.XIsoOfEq_hom_comp_d]
  rfl

/-! ### The second page -/

lemma twistedChains_dO_zero (b : ℕ) : dO (twistedChains R b p) 0 = 0 := by
  rw [dO, (twistedChains R b p).shape 0 (0 - 1) (by simp)]
  rfl

omit [Fibration p] in
lemma E_neg_subsingleton (b : ℕ) (e : E (baseFiltration p R) 0 ((0 : ℕ) - ((0 + 1 : ℕ) : ℤ)) b) :
    e = 0 := by
  obtain ⟨x, hx, rfl⟩ := mkE_surjective _ e
  have hx0 : x = 0 := by
    have h := hx.1
    rw [(baseFiltration_firstQuadrant p R).neg _ (by norm_num) b] at h
    exact h
  subst hx0
  rfl

/-- The incoming reindexing `E¹_{a+1} ≅ C_{a+1}`. -/
noncomputable def firstPageTwistedIn (a b : ℕ) :
    E (baseFiltration p R) 0 ((a : ℤ) + (0 + 1 : ℕ)) (a + b + 1) ≃ₗ[R] TwC R b p (a + 1) :=
  (castE R (baseFiltration p R)
    (show (a : ℤ) + ((0 + 1 : ℕ) : ℤ) = ((a + 1 : ℕ) : ℤ) by push_cast; ring)
    (show a + b + 1 = a + 1 + b by omega)).trans (firstPageTwisted R p (a + 1) b)

lemma hker_secondPage (a b : ℕ) (x : E (baseFiltration p R) 0 (a : ℤ) (a + b)) :
    dr (baseFiltration p R) 0 (a : ℤ) (a + b) x = 0 ↔
      dO (twistedChains R b p) a (firstPageTwisted R p a b x) = 0 := by
  cases a with
  | zero =>
    rw [twistedChains_dO_zero]
    exact ⟨fun _ => rfl, fun _ => E_neg_subsingleton R p _ _⟩
  | succ n =>
    have e : dO (twistedChains R b p) (n + 1) (firstPageTwisted R p (n + 1) b x) =
        twistedD R b p n (firstPageTwisted R p (n + 1) b x) := by
      rw [dO]
      change ((twistedChains R b p).d (n + 1) n).hom _ = _
      rw [twistedChains_d]
      rfl
    rw [e, twistedD_firstPageTwisted]
    exact ((LinearEquiv.map_eq_zero_iff _).trans (LinearEquiv.map_eq_zero_iff _)).symm

lemma hg_secondPage (a b : ℕ) (c : E (baseFiltration p R) 0 ((a : ℤ) + (0 + 1 : ℕ)) (a + b + 1)) :
    firstPageTwisted R p a b (drIn (baseFiltration p R) 0 (a : ℤ) (a + b) c) =
      dI (twistedChains R b p) a (firstPageTwistedIn R p a b c) := by
  rw [firstPageTwisted_drIn, dI, twistedChains_d]
  rfl

/-- **`E²_{a,b} = H_a(Y; H_b(p; R))`**: the second page of the spectral sequence of the base
filtration is the homology of the normalized twisted chains. -/
noncomputable def secondPageEquiv (a b : ℕ) :
    E (baseFiltration p R) 1 (a : ℤ) (a + b) ≃ₗ[R] Hc (twistedChains R b p) a :=
  (nextPageEquiv (baseFiltration p R) 0 (a : ℤ) (a + b)).trans
    (subQuotCongr _ _ _ _ (firstPageTwisted R p a b) (firstPageTwistedIn R p a b)
      (hker_secondPage R p a b) (hg_secondPage R p a b))

end SimplicialModel

end StableAdams.ArithmeticFractureSquare
