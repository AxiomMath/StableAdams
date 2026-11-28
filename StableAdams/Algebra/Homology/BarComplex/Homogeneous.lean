module

public import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.InhomogeneousBarComplex
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RepresentationTheory.Coinduced
public import StableAdams.AlgebraicTopology.EilenbergMacLane.HomogeneousBar
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The homogeneous bar complex with constant coefficients: chain-level models

For a commutative ring `R` and an abelian group `A`:

* `HC R A`: the homogeneous bar complex, the alternating-face complex of the free simplicial
  `R`-module on `B A`; its `q`-chains are `(B A)_q →₀ R`, where `(B A)_q` is the set of
  translation orbits of `A^{q+1}`, and `d [a_0,…,a_q] = ∑ (-1)^i [… â_i …]` (`HC_d_gen`);
* `freeChainIso X`: for every simplicial set, this complex is isomorphic to Mathlib's
  `SSet.chainComplex X (ModuleCat.of R R)` on the same simplex basis;
* `inhomIso R A : HC R A ≅ inhomogeneousChains (Rep.trivial R (Multiplicative A) R)`, sending the
  orbit of `(a_0,…,a_q)` to the tuple of consecutive differences (`inhomIso_hom_gen`).
-/

open CategoryTheory Limits Opposite Simplicial

universe u

namespace StableAdams.ArithmeticFractureSquare.HomogeneousBarChains

open StableAdams.ArithmeticFractureSquare.HomogeneousBar StableAdams.ArithmeticFractureSquare.Bar

set_option linter.unusedSectionVars false

/-! ### The free simplicial module and Mathlib's simplicial chains -/

section Free

variable (R : Type u) [CommRing R]

/-- The comparison `R[S] ⟶ ∐_S R`, the basis vector of `s` going to the summand of `s`. -/
noncomputable def freeToSigma (S : Type u) :
    (ModuleCat.free R).obj S ⟶ (sigmaConst.obj (ModuleCat.of R R)).obj S :=
  ModuleCat.ofHom (Finsupp.lsum R fun s : S => (Sigma.ι (fun _ : S => ModuleCat.of R R) s).hom)

/-- The comparison `∐_S R ⟶ R[S]`. -/
noncomputable def sigmaToFree (S : Type u) :
    (sigmaConst.obj (ModuleCat.of R R)).obj S ⟶ (ModuleCat.free R).obj S :=
  Sigma.desc fun s => (ModuleCat.ofHom (Finsupp.lsingle s) :
    ModuleCat.of R R ⟶ (ModuleCat.free R).obj S)

lemma freeToSigma_single {S : Type u} (s : S) (r : R) :
    freeToSigma R S (Finsupp.single s r) = (Sigma.ι (fun _ : S => ModuleCat.of R R) s).hom r := by
  change (Finsupp.lsum R fun s : S => (Sigma.ι (fun _ : S => ModuleCat.of R R) s).hom)
    (Finsupp.single s r) = _
  rw [Finsupp.lsum_single]

lemma ι_sigmaToFree {S : Type u} (s : S) :
    Sigma.ι (fun _ : S => ModuleCat.of R R) s ≫ sigmaToFree R S =
      (ModuleCat.ofHom (Finsupp.lsingle s) : ModuleCat.of R R ⟶ (ModuleCat.free R).obj S) :=
  Sigma.ι_desc _ _

/-- The free module on a type is the coproduct of copies of `R`, naturally. -/
noncomputable def freeSigmaIso :
    ModuleCat.free R ≅ (sigmaConst.obj (ModuleCat.of R R) : Type u ⥤ ModuleCat.{u} R) :=
  NatIso.ofComponents
    (fun S =>
      { hom := freeToSigma R S
        inv := sigmaToFree R S
        hom_inv_id := by
          refine ModuleCat.free_hom_ext fun s => ?_
          change sigmaToFree R S (freeToSigma R S (Finsupp.single s 1)) = Finsupp.single s 1
          rw [freeToSigma_single, ← ModuleCat.comp_apply, ι_sigmaToFree]
          rfl
        inv_hom_id := by
          refine Sigma.hom_ext _ _ fun s => ?_
          rw [reassoc_of% ι_sigmaToFree]
          erw [Category.comp_id]
          ext : 2
          exact freeToSigma_single R s 1 })
    (by
      intro S T f
      refine ModuleCat.free_hom_ext fun s => ?_
      change freeToSigma R T ((ModuleCat.free R).map f (Finsupp.single s 1)) =
        ((sigmaConst.obj (ModuleCat.of R R)).map f) (freeToSigma R S (Finsupp.single s 1))
      rw [freeToSigma_single, ← ModuleCat.comp_apply]
      erw [ModuleCat.free_map_apply]
      rw [ModuleCat.freeMk, freeToSigma_single]
      simp [sigmaConst])

/-- The alternating-face complex of the free simplicial module on `X`. -/
noncomputable abbrev freeChains (X : SSet.{u}) : ChainComplex (ModuleCat.{u} R) ℕ :=
  (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{u} R)).obj (X ⋙ ModuleCat.free R)

/-- The free-module chains of `X` are Mathlib's simplicial chains `C_*(X; R)`. -/
noncomputable def freeChainIso (X : SSet.{u}) :
    freeChains R X ≅ X.chainComplex (ModuleCat.of R R) :=
  (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{u} R)).mapIso
    (Functor.isoWhiskerLeft X (freeSigmaIso R))

lemma freeChainIso_hom_single (X : SSet.{u}) {n : ℕ} (x : X _⦋n⦌) (r : R) :
    (freeChainIso R X).hom.f n (Finsupp.single x r) =
      (X.ιChainComplex (R := ModuleCat.of R R) x).hom r :=
  freeToSigma_single R x r

lemma freeChains_d_single (X : SSet.{u}) {n : ℕ} (x : X _⦋n + 1⦌) (r : R) :
    (freeChains R X).d (n + 1) n (Finsupp.single x r) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (X.δ i x) r := by
  rw [show (freeChains R X).d (n + 1) n = _ from
    AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq (X ⋙ ModuleCat.free R) n]
  simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul]
  erw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [LinearMap.smul_apply]
  congr 1
  exact Finsupp.mapDomain_single

end Free

/-! ### Translation coinvariants are free on orbits -/

section Coinvariants

variable (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A]

variable {A}

lemma smul_tuple_apply {q : ℕ} (g : Multiplicative A) (x : Fin (q + 1) → A) (i : Fin (q + 1)) :
    (g • x) i = Multiplicative.toAdd g + x i := rfl

/-- The zero-first representative of a translation orbit: the partial sums of its consecutive
differences. -/
noncomputable def rep {q : ℕ} (z : (B A) _⦋q⦌) : Fin (q + 1) → A :=
  partialSums ((barIso A).hom.app (op ⦋q⦌) z)

lemma quot_rep {q : ℕ} (z : (B A) _⦋q⦌) : (quot A).app (op ⦋q⦌) (rep z) = z := by
  rw [rep, ← barIso_inv_app]
  exact congrArg (fun φ => φ z) (((barIso A).app (op ⦋q⦌)).hom_inv_id)

/-- The orbit of a homogeneous tuple, as a function of the tuple. -/
noncomputable def orb {q : ℕ} (x : Fin (q + 1) → A) : (B A) _⦋q⦌ := (quot A).app (op ⦋q⦌) x

lemma orb_rep {q : ℕ} (z : (B A) _⦋q⦌) : orb (rep z) = z := quot_rep z

variable (A)

variable {A}

variable (A)

variable {A}

end Coinvariants

/-! ### The homogeneous bar complex -/

section Complex

variable (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A]

/-- **The homogeneous bar complex** `q ↦ R[A^{q+1}]_A = R[(B A)_q]`, the alternating-face complex
of the free simplicial `R`-module on the translation quotient `B A`. -/
noncomputable abbrev HC : ChainComplex (ModuleCat.{u} R) ℕ := freeChains R (B A)

variable {A}

/-- The basis chain `[a_0, …, a_q]` of the homogeneous bar complex. -/
noncomputable abbrev gen {q : ℕ} (x : Fin (q + 1) → A) (r : R) : (HC R A).X q :=
  Finsupp.single ((quot A).app (op ⦋q⦌) x) r

/-- **The homogeneous differential** `d[a_0,…,a_{q+1}] = ∑ (-1)^i [a_0,…,â_i,…,a_{q+1}]`. -/
theorem HC_d_gen {q : ℕ} (x : Fin (q + 2) → A) (r : R) :
    (HC R A).d (q + 1) q (gen R x r) =
      ∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) • gen R (x ∘ i.succAbove) r :=
  freeChains_d_single R (B A) _ r

/-- Translated tuples give the same basis chain. -/
theorem gen_translate {q : ℕ} (x : Fin (q + 1) → A) (a : A) (r : R) :
    gen R (fun i => x i + a) r = gen R x r := by
  unfold gen
  rw [(quot_eq_iff (n := op ⦋q⦌) x (fun i => x i + a)).2 ⟨a, rfl⟩]

/-! ### Comparison with Mathlib's inhomogeneous group chains -/

variable (A)

/-- The trivial representation `R` of `A`, written multiplicatively. -/
noncomputable abbrev trivRep : Rep R (Multiplicative A) := Rep.trivial R (Multiplicative A) R

/-- **The explicit chain isomorphism** `R[A^{•+1}]_A ≅ C_•(A; R)` with Mathlib's inhomogeneous
group chains: `C_*(B A; R) ≅ C_*(ND; R)` by consecutive differences, then the identity on the tuple
basis. -/
noncomputable def inhomIso : HC R A ≅ groupHomology.inhomogeneousChains (trivRep R A) :=
  freeChainIso R (B A) ≪≫
    ((SSet.chainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).mapIso (barIso A) ≪≫
    chainIso R (Multiplicative A)

variable {A}

/-- Consecutive differences of a homogeneous tuple. -/
def diffs {q : ℕ} (x : Fin (q + 1) → A) : Fin q → Multiplicative A :=
  fun i => Multiplicative.ofAdd (x i.succ - x i.castSucc)

/-- **On basis chains**, the orbit of `(a_0,…,a_q)` goes to the tuple of consecutive
differences `(a_1 - a_0, …, a_q - a_{q-1})`. -/
theorem inhomIso_hom_gen {q : ℕ} (x : Fin (q + 1) → A) (r : R) :
    (inhomIso R A).hom.f q (gen R x r) = Finsupp.single (diffs x) r := by
  change (chainIso R (Multiplicative A)).hom.f q
    ((SSet.chainComplexMap (barIso A).hom (ModuleCat.of R R)).f q
      ((freeChainIso R (B A)).hom.f q (gen R x r))) = _
  rw [freeChainIso_hom_single, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
    reassoc_of% SSet.ι_chainComplexMap_f, ι_chainIso_hom_f]
  simp only [ModuleCat.hom_ofHom, Finsupp.lsingle_apply]
  congr 1

end Complex

end StableAdams.ArithmeticFractureSquare.HomogeneousBarChains
