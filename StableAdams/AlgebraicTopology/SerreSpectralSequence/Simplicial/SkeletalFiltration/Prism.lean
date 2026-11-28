module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.SkeletalFiltration.RelativeKunneth
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.TypeStar

/-!
# The prism: the cross product with the top simplex and the `d¹` signs

For a simplicial set `K` and coefficients `R` in an abelian category with coproducts (for instance
`ModuleCat ℤ` or `ModuleCat ℚ`), `StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre.Kunneth` constructs, by induction on `p`, natural
isomorphisms `kunnethIso : H_{m+p}(Δ[p] ⊗ K, ∂Δ[p] ⊗ K) ≅ H_m(K)`.  Here we identify these
isomorphisms with the classical cross product with the identity simplex `ι_p` of `Δ[p]`
(Eilenberg–Zilber) and compute the `d¹` of the skeletal filtration of a product.

## The cross product `ezChain`

The chains of `K` are `(K.chainComplex R).X q = ∐_{τ : K _⦋q⦌} R`.  The cross product with `ι_p` is
a family of morphisms
`ezChain R K p q n h : (K.chainComplex R).X q ⟶ ((Δ[p] ⊗ K).chainComplex R).X n`
(`h : p + q = n`), satisfying the Leibniz formula
`∂ ez_p τ = ∑_{i=0}^p (-1)^i (δ^i ▷ K)_* ez_{p-1} τ + (-1)^p ez_p (∂ τ)` (`ezChain_d`), and such
that for `p = 0` it is the chain map induced by `K ≅ Δ[0] ⊗ K` (`ezChain_zero`).

Instead of the explicit shuffle formula (whose Leibniz formula needs the cancellation of the
interior faces of the shuffle triangulation in pairs), `ezChain` is constructed by acyclic models,
completely explicitly; only the Leibniz formula and the case `p = 0` are used below, so the shuffle
formula itself is not needed.  For `τ : K _⦋q⦌` (a map `τ : Δ[q] ⟶ K`), `ez_p τ` is the image
under `Δ[p] ◁ τ` of the universal chain `uez p q` of `Δ[p] ⊗ Δ[q]` (`Prism.uez`).  The chains
`uez p q` are defined by induction on `p + q`: `uez 0 q` and `uez p 0` are the generators
`(⋆, ι_q)` and `(ι_p, ⋆)`, and for `p, q ≥ 1`

`uez p q = cone (∑_i (-1)^i (δ^i ▷ Δ[q])_* uez (p-1) q`
`  + (-1)^p ∑_k (-1)^k (Δ[p] ◁ δ^k)_* uez p (q-1))`,

where `cone` prepends the bottom vertex `(0, 0)` to a simplex of `Δ[p] ⊗ Δ[q]`; it satisfies
`∂ cone + cone ∂ = 𝟙` in positive degrees (`Prism.coneChain_d`).  The Leibniz formula
`∂ uez p q = ∑_i (-1)^i (δ^i ▷ Δ[q])_* uez (p-1) q`
`  + (-1)^p ∑_k (-1)^k (Δ[p] ◁ δ^k)_* uez p (q-1)`
(`Prism.uez_d`) follows by induction, since the right-hand side is a cycle by the cosimplicial
identity `∑ (-1)^{i+j} δ^j δ^i = 0` (`AlternatingCofaceMapComplex.d_squared`) and the
cancellation of the mixed terms by the sign `(-1)^p`.

## Main results

* `ezRel R p m K : (K.chainComplex R).X m ⟶ ((kunnethPair p K).chainComplex R).X (m + p)`:
  `ez_p` followed by the projection to the relative chains of `(Δ[p] ⊗ K, ∂Δ[p] ⊗ K)`.  It sends
  cycles to cycles (`ezRel_comp_d_of_cycle`).
* `kunnethIso_inv_comp`: **the inverse of `kunnethIso R p m K` is `[z] ↦ [ez_p z]`**, with no sign:
  `homologyπ ≫ (kunnethIso R p m K).inv = cycEZ R p m K ≫ homologyπ`, where `cycEZ` is `ezRel`
  restricted to cycles.
  In particular `z ↦ [ez_p z]` induces an isomorphism `H_m(K) ≅ H_{m+p}(Δ[p] ⊗ K, ∂Δ[p] ⊗ K)`.
* `kunnethIso_inv_comp_kunnethTripleδ`: **the `d¹` formula**.  For `i : Fin (p + 2)`, the
  connecting map `kunnethTripleδ R p i (m + p) K` of the triple
  `(Δ[p+1] ⊗ K, ∂Δ[p+1] ⊗ K, Λ[p+1, i] ⊗ K)`, precomposed with the inverse of `kunnethIso (p + 1)`,
  is `(-1)^i` times the excision map along the `i`-th face `δ i` (`kunnethExcisionMap`)
  precomposed with the inverse of `kunnethIso p`.

The proof of the comparison with `kunnethIso` is by induction on `p`: the case `p = 0` is
`ezChain_zero`, and the step uses the characterisation of `kunnethIso (p + 1)` through the
connecting map of the triple (`kunnethIso_succ_inv_kunnethTripleδ`), together with the computation
(`cycEZ_step`) of this connecting map on `[ez_{p+1} z]` for a cycle `z`: the boundary of
`ez_{p+1} z` is `∑_i (-1)^i (δ^i ▷ K)_* ez_p z`, and modulo `Λ[p+1, i] ⊗ K` only the `i`-th term
survives.
-/

@[expose] public section

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe w

namespace StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre

namespace Prism

open SSet

/-! ### The cone on simplices of `Δ[p]` and `Δ[p] ⊗ Δ[q]` -/

/-- Prepend the bottom vertex `0` to a simplex of `Δ[p]`. -/
def consBot {p n : ℕ} (x : (Δ[p] : SSet.{w}) _⦋n⦌) : (Δ[p] : SSet.{w}) _⦋n + 1⦌ :=
  SSet.stdSimplex.objMk
    ⟨Fin.cons (α := fun _ => Fin (p + 1)) 0 (fun j => x j), by
      rw [Fin.monotone_iff_le_succ]
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.castSucc_zero, Fin.cons_zero]
        exact Fin.zero_le _
      · simp only [← Fin.succ_castSucc, Fin.cons_succ]
        exact SSet.stdSimplex.monotone_apply x (Fin.castSucc_le_succ j)⟩

@[simp]
lemma consBot_apply_zero {p n : ℕ} (x : (Δ[p] : SSet.{w}) _⦋n⦌) : consBot x 0 = 0 := rfl

@[simp]
lemma consBot_apply_succ {p n : ℕ} (x : (Δ[p] : SSet.{w}) _⦋n⦌) (j : Fin (n + 1)) :
    consBot x j.succ = x j := rfl

lemma δ_zero_consBot {p n : ℕ} (x : (Δ[p] : SSet.{w}) _⦋n⦌) :
    (Δ[p] : SSet.{w}).δ 0 (consBot x) = x := by
  apply SSet.stdSimplex.ext
  intro j
  rw [SSet.stdSimplex.δ_apply, Fin.succAbove_zero, consBot_apply_succ]

lemma δ_succ_consBot {p n : ℕ} (x : (Δ[p] : SSet.{w}) _⦋n + 1⦌) (i : Fin (n + 2)) :
    (Δ[p] : SSet.{w}).δ i.succ (consBot x) = consBot ((Δ[p] : SSet.{w}).δ i x) := by
  apply SSet.stdSimplex.ext
  intro j
  rw [SSet.stdSimplex.δ_apply]
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [Fin.succ_succAbove_zero]; rfl
  · rw [Fin.succ_succAbove_succ, consBot_apply_succ, consBot_apply_succ, SSet.stdSimplex.δ_apply]

/-- The cone operator on simplices of a product of two standard simplices: prepend the bottom
vertex `(0, 0)`. -/
def coneS {p q n : ℕ} (x : (Δ[p] ⊗ Δ[q] : SSet.{w}).obj (op ⦋n⦌)) :
    (Δ[p] ⊗ Δ[q] : SSet.{w}).obj (op ⦋n + 1⦌) :=
  (consBot x.1, consBot x.2)

lemma δ_zero_coneS {p q n : ℕ} (x : (Δ[p] ⊗ Δ[q] : SSet.{w}).obj (op ⦋n⦌)) :
    (Δ[p] ⊗ Δ[q] : SSet.{w}).δ 0 (coneS x) = x :=
  Prod.ext (δ_zero_consBot x.1) (δ_zero_consBot x.2)

lemma δ_succ_coneS {p q n : ℕ} (x : (Δ[p] ⊗ Δ[q] : SSet.{w}).obj (op ⦋n + 1⦌))
    (i : Fin (n + 2)) :
    (Δ[p] ⊗ Δ[q] : SSet.{w}).δ i.succ (coneS x) = coneS ((Δ[p] ⊗ Δ[q] : SSet.{w}).δ i x) :=
  Prod.ext (δ_succ_consBot x.1 i) (δ_succ_consBot x.2 i)

/-! ### Chain-level operators on the chains of `Δ[p] ⊗ Δ[q]` -/

section Chains

variable {A : Type*} [Category* A] [Preadditive A] [HasCoproducts.{w} A] (R : A)

/-- The morphism `(X.chainComplex R).X n ⟶ T` with prescribed restrictions `ι_x ≫ _ = f x` to the
summands. -/
noncomputable def chainDesc {X : SSet.{w}} {n : ℕ} {T : A} (f : X _⦋n⦌ → (R ⟶ T)) :
    (X.chainComplex R).X n ⟶ T :=
  Cofan.IsColimit.desc (X.isColimitChainComplexXCofan R n) f

@[reassoc (attr := simp)]
lemma ιChainComplex_comp_chainDesc {X : SSet.{w}} {n : ℕ} {T : A} (f : X _⦋n⦌ → (R ⟶ T))
    (x : X _⦋n⦌) : X.ιChainComplex x ≫ chainDesc R f = f x :=
  Cofan.IsColimit.fac (X.isColimitChainComplexXCofan R n) f x

/-- The cone operator on the chains of `Δ[p] ⊗ Δ[q]`. -/
noncomputable def coneChain (p q n : ℕ) :
    ((Δ[p] ⊗ Δ[q] : SSet.{w}).chainComplex R).X n ⟶
      ((Δ[p] ⊗ Δ[q] : SSet.{w}).chainComplex R).X (n + 1) :=
  chainDesc R (fun x => (Δ[p] ⊗ Δ[q] : SSet.{w}).ιChainComplex (coneS x))

@[reassoc (attr := simp)]
lemma ιChainComplex_comp_coneChain (p q n : ℕ) (x : (Δ[p] ⊗ Δ[q] : SSet.{w}).obj (op ⦋n⦌)) :
    (Δ[p] ⊗ Δ[q] : SSet.{w}).ιChainComplex (R := R) x ≫ coneChain R p q n =
      (Δ[p] ⊗ Δ[q] : SSet.{w}).ιChainComplex (coneS x) :=
  ιChainComplex_comp_chainDesc R _ x

/-- `cone ≫ d + d ≫ cone = 𝟙` in positive degrees: `Δ[p] ⊗ Δ[q]` is a cone on its vertex
`(0, 0)`. -/
lemma coneChain_d (p q n : ℕ) :
    coneChain R p q (n + 1) ≫ ((Δ[p] ⊗ Δ[q] : SSet.{w}).chainComplex R).d (n + 2) (n + 1) +
      ((Δ[p] ⊗ Δ[q] : SSet.{w}).chainComplex R).d (n + 1) n ≫ coneChain R p q n = 𝟙 _ := by
  apply SSet.chainComplex_hom_ext
  intro x
  rw [Preadditive.comp_add, ← Category.assoc, ιChainComplex_comp_coneChain,
    SSet.ιChainComplex_d, ← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp,
    Fin.sum_univ_succ, Category.comp_id, δ_zero_coneS]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, δ_succ_coneS, Preadditive.zsmul_comp,
    ιChainComplex_comp_coneChain, pow_succ, mul_neg, mul_one, neg_smul]
  rw [Finset.sum_neg_distrib]
  abel

/-- The chain map of the `i`-th face of the first factor `Δ[p] ⟶ Δ[p + 1]`, in degree `n`. -/
noncomputable abbrev pushL (p q : ℕ) (i : Fin (p + 2)) (n : ℕ) :
    ((Δ[p] ⊗ Δ[q] : SSet.{w}).chainComplex R).X n ⟶
      ((Δ[p + 1] ⊗ Δ[q] : SSet.{w}).chainComplex R).X n :=
  (SSet.chainComplexMap (SSet.stdSimplex.δ i ▷ (Δ[q] : SSet.{w})) R).f n

/-- The chain map of the `k`-th face of the second factor `Δ[q] ⟶ Δ[q + 1]`, in degree `n`. -/
noncomputable abbrev pushR (p q : ℕ) (k : Fin (q + 2)) (n : ℕ) :
    ((Δ[p] ⊗ Δ[q] : SSet.{w}).chainComplex R).X n ⟶
      ((Δ[p] ⊗ Δ[q + 1] : SSet.{w}).chainComplex R).X n :=
  (SSet.chainComplexMap ((Δ[p] : SSet.{w}) ◁ SSet.stdSimplex.δ k) R).f n

/-- The cosimplicial object `j ↦ (Δ[j] ⊗ Δ[q]).chainComplex R` in degree `n`. -/
noncomputable def cosimpL (q n : ℕ) : CosimplicialObject A :=
  SSet.stdSimplex.{w} ⋙ tensorRight (Δ[q] : SSet.{w}) ⋙ (SSet.chainComplexFunctor A).obj R ⋙
    HomologicalComplex.eval _ _ n

/-- The cosimplicial object `j ↦ (Δ[p] ⊗ Δ[j]).chainComplex R` in degree `n`. -/
noncomputable def cosimpR (p n : ℕ) : CosimplicialObject A :=
  SSet.stdSimplex.{w} ⋙ tensorLeft (Δ[p] : SSet.{w}) ⋙ (SSet.chainComplexFunctor A).obj R ⋙
    HomologicalComplex.eval _ _ n

lemma cosimpL_δ (q n p : ℕ) (i : Fin (p + 2)) : (cosimpL R q n).δ i = pushL R p q i n := rfl

lemma cosimpR_δ (p n q : ℕ) (k : Fin (q + 2)) : (cosimpR R p n).δ k = pushR R p q k n := rfl

omit [HasCoproducts.{w} A] in
/-- The cosimplicial identity `∑ (-1)^{i+j} δ^j δ^i = 0`, in the form used for the cancellations
in `uez_d`. -/
lemma sum_sum_δ (X : CosimplicialObject A) (p : ℕ) {T : A} (e : T ⟶ X.obj ⦋p⦌) :
    ∑ i : Fin (p + 3), (-1 : ℤ) ^ (i : ℕ) •
      ((∑ i' : Fin (p + 2), (-1 : ℤ) ^ (i' : ℕ) • (e ≫ X.δ i')) ≫ X.δ i) = 0 := by
  have h := AlgebraicTopology.AlternatingCofaceMapComplex.d_squared X p
  have h2 := congrArg (fun f => e ≫ f) h
  simp only [AlgebraicTopology.AlternatingCofaceMapComplex.objD] at h2
  rw [Preadditive.comp_sum] at h2
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.zsmul_comp,
    Preadditive.comp_zsmul, Category.assoc, comp_zero] at h2 ⊢
  exact h2

lemma pushR_pushL (p q : ℕ) (k : Fin (q + 2)) (i : Fin (p + 2)) (n : ℕ) :
    pushR R p q k n ≫ pushL R p (q + 1) i n = pushL R p q i n ≫ pushR R (p + 1) q k n := by
  simp only [pushR, pushL, ← HomologicalComplex.comp_f, ← Functor.map_comp,
    whisker_exchange]

lemma push_comp_d {X Y : SSet.{w}} (f : X ⟶ Y) (n : ℕ) :
    (SSet.chainComplexMap f R).f (n + 1) ≫ (Y.chainComplex R).d (n + 1) n =
      (X.chainComplex R).d (n + 1) n ≫ (SSet.chainComplexMap f R).f n :=
  (SSet.chainComplexMap f R).comm (n + 1) n

lemma sum_sum_pushL (p q n : ℕ) {T : A}
    (e : T ⟶ ((Δ[p] ⊗ Δ[q] : SSet.{w}).chainComplex R).X n) :
    ∑ i : Fin (p + 3), (-1 : ℤ) ^ (i : ℕ) •
      ((∑ i' : Fin (p + 2), (-1 : ℤ) ^ (i' : ℕ) • (e ≫ pushL R p q i' n)) ≫
        pushL R (p + 1) q i n) = 0 :=
  sum_sum_δ (cosimpL R q n) p e

lemma sum_sum_pushR (p q n : ℕ) {T : A}
    (e : T ⟶ ((Δ[p] ⊗ Δ[q] : SSet.{w}).chainComplex R).X n) :
    ∑ k : Fin (q + 3), (-1 : ℤ) ^ (k : ℕ) •
      ((∑ k' : Fin (q + 2), (-1 : ℤ) ^ (k' : ℕ) • (e ≫ pushR R p q k' n)) ≫
        pushR R p (q + 1) k n) = 0 :=
  sum_sum_δ (cosimpR R p n) q e

end Chains

/-! ### The universal cross product chains `uez p q` of `Δ[p] ⊗ Δ[q]` -/

/-- The simplex `(⋆, 𝟙_q)` of `Δ[0] ⊗ Δ[q]` in degree `n = q`. -/
def xZero (n q : ℕ) (h : n = q) : (Δ[0] ⊗ Δ[q] : SSet.{w}).obj (op ⦋n⦌) :=
  (SSet.stdSimplex.objMk (OrderHom.const _ 0),
    SSet.stdSimplex.objMk (n := ⦋q⦌) (m := op ⦋n⦌)
      ⟨fun i => Fin.cast (show n + 1 = q + 1 by omega) i, fun a b hab => by simpa using hab⟩)

/-- The simplex `(𝟙_p, ⋆)` of `Δ[p] ⊗ Δ[0]` in degree `n = p`. -/
def xOne (n p : ℕ) (h : n = p) : (Δ[p] ⊗ Δ[0] : SSet.{w}).obj (op ⦋n⦌) :=
  (SSet.stdSimplex.objMk (n := ⦋p⦌) (m := op ⦋n⦌)
      ⟨fun i => Fin.cast (show n + 1 = p + 1 by omega) i, fun a b hab => by simpa using hab⟩,
    SSet.stdSimplex.objMk (OrderHom.const _ 0))

section Uez

variable {A : Type*} [Category* A] [Preadditive A] [HasCoproducts.{w} A] (R : A)

/-- The universal cross product chains: `uez R n p q h` is a chain of degree `n = p + q` of
`Δ[p] ⊗ Δ[q]` with coefficients in `R`, namely the generator `(⋆, 𝟙_q)` if `p = 0`, the generator
`(𝟙_p, ⋆)` if `q = 0`, and otherwise the cone of
`∑_i (-1)^i (δ^i ▷ Δ[q])_* uez_{p-1,q} + (-1)^p ∑_k (-1)^k (Δ[p] ◁ δ^k)_* uez_{p,q-1}`. -/
noncomputable def uez : (n p q : ℕ) → p + q = n →
    (R ⟶ ((Δ[p] ⊗ Δ[q] : SSet.{w}).chainComplex R).X n)
  | n, 0, q, h => (Δ[0] ⊗ Δ[q] : SSet.{w}).ιChainComplex (xZero n q (by omega))
  | n, p + 1, 0, h => (Δ[p + 1] ⊗ Δ[0] : SSet.{w}).ιChainComplex (xOne n (p + 1) (by omega))
  | 0, p + 1, q + 1, h => absurd h (by omega)
  | n + 1, p + 1, q + 1, h =>
      (∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
          (uez n p (q + 1) (by omega) ≫ pushL R p (q + 1) i n) +
        (-1 : ℤ) ^ (p + 1) • ∑ k : Fin (q + 2), (-1 : ℤ) ^ (k : ℕ) •
          (uez n (p + 1) q (by omega) ≫ pushR R (p + 1) q k n)) ≫ coneChain R (p + 1) (q + 1) n

lemma uez_zero_left (n q : ℕ) (h : 0 + q = n) :
    uez R n 0 q h = (Δ[0] ⊗ Δ[q] : SSet.{w}).ιChainComplex (xZero n q (by omega)) := by
  rw [uez]

lemma uez_succ_zero (n p : ℕ) (h : p + 1 + 0 = n) :
    uez R n (p + 1) 0 h =
      (Δ[p + 1] ⊗ Δ[0] : SSet.{w}).ιChainComplex (xOne n (p + 1) (by omega)) := by
  rw [uez]

lemma uez_zero_right (n p : ℕ) (h : p + 0 = n) :
    uez R n p 0 h = (Δ[p] ⊗ Δ[0] : SSet.{w}).ιChainComplex (xOne n p (by omega)) := by
  cases p with
  | zero =>
    rw [uez_zero_left]
    congr 1
    refine Prod.ext (SSet.stdSimplex.ext _ _ fun i => Fin.ext (by omega))
      (SSet.stdSimplex.ext _ _ fun i => Fin.ext (by omega))
  | succ p => exact uez_succ_zero R n p h

lemma uez_succ_succ (n p q : ℕ) (h : p + 1 + (q + 1) = n + 1) :
    uez R (n + 1) (p + 1) (q + 1) h =
      (∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
          (uez R n p (q + 1) (by omega) ≫ pushL R p (q + 1) i n) +
        (-1 : ℤ) ^ (p + 1) • ∑ k : Fin (q + 2), (-1 : ℤ) ^ (k : ℕ) •
          (uez R n (p + 1) q (by omega) ≫ pushR R (p + 1) q k n)) ≫
        coneChain R (p + 1) (q + 1) n := by
  rw [uez]

/-- The part `∑ i, (-1)^i (δ^i ▷ Δ[q])_* uez_{p-1,q}` of the boundary of `uez_{p,q}` (zero for
`p = 0`). -/
noncomputable def uezFaces : (n p q : ℕ) → p + q = n + 1 →
    (R ⟶ ((Δ[p] ⊗ Δ[q] : SSet.{w}).chainComplex R).X n)
  | _, 0, _, _ => 0
  | n, p + 1, q, h =>
    ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • (uez R n p q (by omega) ≫ pushL R p q i n)

/-- The part `(-1)^p ∑ k, (-1)^k (Δ[p] ◁ δ^k)_* uez_{p,q-1}` of the boundary of `uez_{p,q}` (zero
for `q = 0`). -/
noncomputable def uezBoundary : (n p q : ℕ) → p + q = n + 1 →
    (R ⟶ ((Δ[p] ⊗ Δ[q] : SSet.{w}).chainComplex R).X n)
  | _, _, 0, _ => 0
  | n, p, q + 1, h =>
    (-1 : ℤ) ^ p • ∑ k : Fin (q + 2), (-1 : ℤ) ^ (k : ℕ) •
      (uez R n p q (by omega) ≫ pushR R p q k n)

lemma uez_succ_succ' (n p q : ℕ) (h : p + 1 + (q + 1) = n + 1) :
    uez R (n + 1) (p + 1) (q + 1) h =
      (uezFaces R n (p + 1) (q + 1) h + uezBoundary R n (p + 1) (q + 1) h) ≫
        coneChain R (p + 1) (q + 1) n := by
  rw [uez_succ_succ]
  rfl

lemma uezFaces_zero (n q : ℕ) (h : 0 + q = n + 1) : uezFaces R n 0 q h = 0 := rfl

lemma uezBoundary_zero (n p : ℕ) (h : p + 0 = n + 1) : uezBoundary R n p 0 h = 0 := rfl

lemma uez_d_zero_left (n : ℕ) (h : 0 + (n + 1) = n + 1) :
    uez R (n + 1) 0 (n + 1) h ≫ ((Δ[0] ⊗ Δ[n + 1] : SSet.{w}).chainComplex R).d (n + 1) n =
      uezFaces R n 0 (n + 1) h + uezBoundary R n 0 (n + 1) h := by
  rw [uezFaces_zero, zero_add, uez_zero_left, SSet.ιChainComplex_d]
  show _ = (-1 : ℤ) ^ 0 • ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) •
      (uez R n 0 n (by omega) ≫ pushR R 0 n k n)
  rw [pow_zero, one_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [uez_zero_left, SSet.ι_chainComplexMap_f]
  congr 2

lemma uez_d_zero_right (n : ℕ) (h : n + 1 + 0 = n + 1) :
    uez R (n + 1) (n + 1) 0 h ≫ ((Δ[n + 1] ⊗ Δ[0] : SSet.{w}).chainComplex R).d (n + 1) n =
      uezFaces R n (n + 1) 0 h + uezBoundary R n (n + 1) 0 h := by
  rw [uezBoundary_zero, add_zero, uez_succ_zero, SSet.ιChainComplex_d]
  show _ = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (uez R n n 0 (by omega) ≫ pushL R n 0 i n)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [uez_zero_right, SSet.ι_chainComplexMap_f]
  congr 2

/-- The cancellation of the mixed terms between `(-1)^{p+1} ∑_k ∑_i` and `∑_i ∑_k`. -/
lemma T23_zero (p q n : ℕ) {T : A}
    (e : T ⟶ ((Δ[p] ⊗ Δ[q] : SSet.{w}).chainComplex R).X n) :
    ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
        (((-1 : ℤ) ^ p • ∑ k : Fin (q + 2), (-1 : ℤ) ^ (k : ℕ) • (e ≫ pushR R p q k n)) ≫
          pushL R p (q + 1) i n) +
      (-1 : ℤ) ^ (p + 1) • ∑ k : Fin (q + 2), (-1 : ℤ) ^ (k : ℕ) •
        ((∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • (e ≫ pushL R p q i n)) ≫
          pushR R (p + 1) q k n) = 0 := by
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, Finset.smul_sum, smul_smul,
    Category.assoc, ← pushR_pushL]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun k i => _)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← add_smul]
  have h0 : ((-1 : ℤ) ^ (k : ℕ) * ((-1) ^ p * (-1) ^ (i : ℕ)) +
      (-1) ^ (p + 1) * ((-1) ^ (i : ℕ) * (-1) ^ (k : ℕ))) = 0 := by ring
  rw [h0, zero_smul]

/-- The key computation: the boundary of the recursive chain `uez_{p+1,q+1}` before applying the
cone is a cycle. -/
lemma B_d_zero (n p q : ℕ) (h : p + 1 + (q + 1) = n + 1 + 1)
    (ih : ∀ p q (h : p + q = n + 1), uez R (n + 1) p q h ≫
      ((Δ[p] ⊗ Δ[q] : SSet.{w}).chainComplex R).d (n + 1) n =
        uezFaces R n p q h + uezBoundary R n p q h) :
    (uezFaces R (n + 1) (p + 1) (q + 1) h + uezBoundary R (n + 1) (p + 1) (q + 1) h) ≫
      ((Δ[p + 1] ⊗ Δ[q + 1] : SSet.{w}).chainComplex R).d (n + 1) n = 0 := by
  have hL : uezFaces R (n + 1) (p + 1) (q + 1) h = ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
      (uez R (n + 1) p (q + 1) (by omega) ≫ pushL R p (q + 1) i (n + 1)) := rfl
  have hR : uezBoundary R (n + 1) (p + 1) (q + 1) h = (-1 : ℤ) ^ (p + 1) • ∑ k : Fin (q + 2),
      (-1 : ℤ) ^ (k : ℕ) • (uez R (n + 1) (p + 1) q (by omega) ≫ pushR R (p + 1) q k (n + 1)) := rfl
  have h1 : ∀ i : Fin (p + 2), (uez R (n + 1) p (q + 1) (by omega) ≫ pushL R p (q + 1) i (n + 1)) ≫
      ((Δ[p + 1] ⊗ Δ[q + 1] : SSet.{w}).chainComplex R).d (n + 1) n =
      (uezFaces R n p (q + 1) (by omega) + uezBoundary R n p (q + 1) (by omega)) ≫
        pushL R p (q + 1) i n :=
    fun i => by
      rw [Category.assoc, pushL, push_comp_d, ← Category.assoc, ih]
  have h2 : ∀ k : Fin (q + 2), (uez R (n + 1) (p + 1) q (by omega) ≫
      pushR R (p + 1) q k (n + 1)) ≫
      ((Δ[p + 1] ⊗ Δ[q + 1] : SSet.{w}).chainComplex R).d (n + 1) n =
      (uezFaces R n (p + 1) q (by omega) + uezBoundary R n (p + 1) q (by omega)) ≫
        pushR R (p + 1) q k n :=
    fun k => by
      rw [Category.assoc, pushR, push_comp_d, ← Category.assoc, ih]
  rw [hL, hR, Preadditive.add_comp, Preadditive.sum_comp, Preadditive.zsmul_comp,
    Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, h1, h2, Preadditive.add_comp, smul_add,
    Finset.sum_add_distrib]
  have T1 : ∑ x : Fin (p + 2), (-1 : ℤ) ^ (x : ℕ) •
      (uezFaces R n p (q + 1) (by omega) ≫ pushL R p (q + 1) x n) = 0 := by
    cases p with
    | zero => simp [uezFaces_zero]
    | succ p' => exact sum_sum_pushL R p' (q + 1) n (uez R n p' (q + 1) (by omega))
  have T4 : (-1 : ℤ) ^ (p + 1) • ∑ x : Fin (q + 2), (-1 : ℤ) ^ (x : ℕ) •
      (uezBoundary R n (p + 1) q (by omega) ≫ pushR R (p + 1) q x n) = 0 := by
    cases q with
    | zero => simp [uezBoundary_zero]
    | succ q' =>
      have key := sum_sum_pushR R (p + 1) q' n (uez R n (p + 1) q' (by omega))
      have e1 : ∀ x : Fin (q' + 3), (-1 : ℤ) ^ (x : ℕ) •
          (uezBoundary R n (p + 1) (q' + 1) (by omega) ≫ pushR R (p + 1) (q' + 1) x n) =
          (-1 : ℤ) ^ (p + 1) • ((-1 : ℤ) ^ (x : ℕ) •
            ((∑ k' : Fin (q' + 2), (-1 : ℤ) ^ (k' : ℕ) •
              (uez R n (p + 1) q' (by omega) ≫ pushR R (p + 1) q' k' n)) ≫
                pushR R (p + 1) (q' + 1) x n)) := fun x => by
        show (-1 : ℤ) ^ (x : ℕ) • (((-1 : ℤ) ^ (p + 1) • _) ≫ _) = _
        rw [Preadditive.zsmul_comp, smul_comm]
      simp only [e1, ← Finset.smul_sum, key, smul_zero]
  have T23 := T23_zero R p q n (uez R n p q (by omega))
  have T23' : ∑ x : Fin (p + 2), (-1 : ℤ) ^ (x : ℕ) •
      (uezBoundary R n p (q + 1) (by omega) ≫ pushL R p (q + 1) x n) +
      (-1 : ℤ) ^ (p + 1) • ∑ x : Fin (q + 2), (-1 : ℤ) ^ (x : ℕ) •
      (uezFaces R n (p + 1) q (by omega) ≫ pushR R (p + 1) q x n) = 0 := T23
  rw [add_assoc, ← add_assoc (∑ x : Fin (p + 2), (-1 : ℤ) ^ (x : ℕ) •
      (uezBoundary R n p (q + 1) (by omega) ≫ pushL R p (q + 1) x n)), T23']
  rw [T1, zero_add, zero_add, T4]

/-- **Leibniz formula for the universal cross product chains.**
`∂ uez_{p,q} = ∑_{i=0}^p (-1)^i (δ^i ▷ Δ[q])_* uez_{p-1,q} + (-1)^p ∑_{k=0}^q (-1)^k (Δ[p] ◁ δ^k)_*
uez_{p,q-1}`, where the first sum is absent for `p = 0` and the second for `q = 0`. -/
theorem uez_d : ∀ (n p q : ℕ) (h : p + q = n + 1),
    uez R (n + 1) p q h ≫ ((Δ[p] ⊗ Δ[q] : SSet.{w}).chainComplex R).d (n + 1) n =
      uezFaces R n p q h + uezBoundary R n p q h := by
  intro n
  induction n with
  | zero =>
    intro p q h
    rcases p with _ | p
    · obtain rfl : q = 1 := by omega
      exact uez_d_zero_left R 0 h
    · rcases q with _ | q
      · obtain rfl : p = 0 := by omega
        exact uez_d_zero_right R 0 h
      · omega
  | succ n ih =>
    intro p q h
    rcases p with _ | p
    · obtain rfl : q = n + 2 := by omega
      exact uez_d_zero_left R (n + 1) h
    · rcases q with _ | q
      · obtain rfl : p = n + 1 := by omega
        exact uez_d_zero_right R (n + 1) h
      · rw [uez_succ_succ' R (n + 1) p q h, Category.assoc]
        have e : coneChain R (p + 1) (q + 1) (n + 1) ≫
            ((Δ[p + 1] ⊗ Δ[q + 1] : SSet.{w}).chainComplex R).d (n + 2) (n + 1) =
            𝟙 _ - ((Δ[p + 1] ⊗ Δ[q + 1] : SSet.{w}).chainComplex R).d (n + 1) n ≫
              coneChain R (p + 1) (q + 1) n := eq_sub_of_add_eq (coneChain_d R (p + 1) (q + 1) n)
        rw [e, Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
          B_d_zero R n p q h ih, zero_comp, sub_zero]

end Uez

end Prism

open Prism

/-! ### The cross product with the identity simplex on the chains of `K` -/

section EZ

variable {A : Type*} [Category* A] [Preadditive A] [HasCoproducts.{w} A] (R : A)

/-- The cross product with the identity simplex of `Δ[p]` on the chains of `K`, in degrees
`q ↦ n = p + q`: on the summand indexed by a `q`-simplex `τ : Δ[q] ⟶ K` of `K` it is
`uez p q` pushed forward along `Δ[p] ◁ τ : Δ[p] ⊗ Δ[q] ⟶ Δ[p] ⊗ K`. -/
noncomputable def ezChain (K : SSet.{w}) (p q n : ℕ) (h : p + q = n) :
    (K.chainComplex R).X q ⟶ ((Δ[p] ⊗ K : SSet.{w}).chainComplex R).X n :=
  chainDesc R (fun τ => uez R n p q h ≫
    (SSet.chainComplexMap ((Δ[p] : SSet.{w}) ◁ SSet.yonedaEquiv.symm τ) R).f n)

@[reassoc (attr := simp)]
lemma ιChainComplex_comp_ezChain (K : SSet.{w}) (p q n : ℕ) (h : p + q = n) (τ : K _⦋q⦌) :
    K.ιChainComplex (R := R) τ ≫ ezChain R K p q n h = uez R n p q h ≫
      (SSet.chainComplexMap ((Δ[p] : SSet.{w}) ◁ SSet.yonedaEquiv.symm τ) R).f n :=
  ιChainComplex_comp_chainDesc R _ τ

/-- The part `∑ i, (-1)^i (δ^i ▷ K)_* ez_{p-1}` of the boundary of `ez_p` (zero for `p = 0`). -/
noncomputable def ezFaces (K : SSet.{w}) : (n p q : ℕ) → p + q = n + 1 →
    ((K.chainComplex R).X q ⟶ ((Δ[p] ⊗ K : SSet.{w}).chainComplex R).X n)
  | _, 0, _, _ => 0
  | n, p + 1, q, h =>
    ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • (ezChain R K p q n (by omega) ≫
      (SSet.chainComplexMap (SSet.stdSimplex.δ i ▷ K) R).f n)

/-- The part `(-1)^p ez_p ∘ ∂` of the boundary of `ez_p` (zero for `q = 0`). -/
noncomputable def ezBoundary (K : SSet.{w}) : (n p q : ℕ) → p + q = n + 1 →
    ((K.chainComplex R).X q ⟶ ((Δ[p] ⊗ K : SSet.{w}).chainComplex R).X n)
  | _, _, 0, _ => 0
  | n, p, q + 1, h =>
    (-1 : ℤ) ^ p • ((K.chainComplex R).d (q + 1) q ≫ ezChain R K p q n (by omega))

lemma ιChainComplex_comp_ezFaces (K : SSet.{w}) (n p q : ℕ) (h : p + q = n + 1) (τ : K _⦋q⦌) :
    K.ιChainComplex (R := R) τ ≫ ezFaces R K n p q h = uezFaces R n p q h ≫
      (SSet.chainComplexMap ((Δ[p] : SSet.{w}) ◁ SSet.yonedaEquiv.symm τ) R).f n := by
  cases p with
  | zero => simp [ezFaces, uezFaces_zero]
  | succ p =>
    have hL : uezFaces R n (p + 1) q h = ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
      (uez R n p q (by omega) ≫ pushL R p q i n) := rfl
    have hK : ezFaces R K n (p + 1) q h = ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
      (ezChain R K p q n (by omega) ≫
        (SSet.chainComplexMap (SSet.stdSimplex.δ i ▷ K) R).f n) := rfl
    rw [hL, hK, Preadditive.comp_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, ← Category.assoc,
      ιChainComplex_comp_ezChain, Category.assoc, Category.assoc, pushL,
      ← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f, ← Functor.map_comp,
      ← Functor.map_comp, whisker_exchange]

lemma ιChainComplex_comp_ezBoundary (K : SSet.{w}) (n p q : ℕ) (h : p + q = n + 1) (τ : K _⦋q⦌) :
    K.ιChainComplex (R := R) τ ≫ ezBoundary R K n p q h = uezBoundary R n p q h ≫
      (SSet.chainComplexMap ((Δ[p] : SSet.{w}) ◁ SSet.yonedaEquiv.symm τ) R).f n := by
  cases q with
  | zero => simp [ezBoundary, uezBoundary_zero]
  | succ q =>
    have hL : uezBoundary R n p (q + 1) h = (-1 : ℤ) ^ p • ∑ k : Fin (q + 2), (-1 : ℤ) ^ (k : ℕ) •
      (uez R n p q (by omega) ≫ pushR R p q k n) := rfl
    have hK : ezBoundary R K n p (q + 1) h = (-1 : ℤ) ^ p • ((K.chainComplex R).d (q + 1) q ≫
      ezChain R K p q n (by omega)) := rfl
    rw [hL, hK, Preadditive.comp_zsmul, Preadditive.zsmul_comp, ← Category.assoc,
      SSet.ιChainComplex_d, Preadditive.sum_comp, Preadditive.sum_comp]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Preadditive.zsmul_comp, Preadditive.zsmul_comp, ιChainComplex_comp_ezChain, Category.assoc,
      pushR, ← HomologicalComplex.comp_f, ← Functor.map_comp, ← MonoidalCategory.whiskerLeft_comp,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm]

/-- **Leibniz formula for the cross product with the identity simplex.**
For `τ` a `q`-simplex of `K`,
`∂ ez_p τ = ∑_{i=0}^p (-1)^i (δ^i ▷ K)_* ez_{p-1} τ + (-1)^p ez_p (∂ τ)`
(the first sum is absent for `p = 0` and the last term for `q = 0`). -/
theorem ezChain_d (K : SSet.{w}) (n p q : ℕ) (h : p + q = n + 1) :
    ezChain R K p q (n + 1) h ≫ ((Δ[p] ⊗ K : SSet.{w}).chainComplex R).d (n + 1) n =
      ezFaces R K n p q h + ezBoundary R K n p q h := by
  apply SSet.chainComplex_hom_ext
  intro τ
  rw [← Category.assoc, ιChainComplex_comp_ezChain, Category.assoc, push_comp_d,
    ← Category.assoc, uez_d, Preadditive.add_comp, Preadditive.comp_add, ιChainComplex_comp_ezFaces,
    ιChainComplex_comp_ezBoundary]

/-- The Leibniz formula `ezChain_d` for an arbitrary pair of degrees `n = n' + 1`. -/
theorem ezChain_d' (K : SSet.{w}) (n n' p q : ℕ) (hn : n = n' + 1) (h : p + q = n) :
    ezChain R K p q n h ≫ ((Δ[p] ⊗ K : SSet.{w}).chainComplex R).d n n' =
      ezFaces R K n' p q (by omega) + ezBoundary R K n' p q (by omega) := by
  subst hn
  exact ezChain_d R K n' p q h

end EZ

/-! ### The cross product on the relative chains -/

section Rel

variable {A : Type*} [Category* A] [Abelian A] [HasCoproducts.{w} A] (R : A)

open Kunneth

/-- The projection from the chain complex of `Δ[p] ⊗ K` to the relative chain complex of the pair
`(Δ[p] ⊗ K, ∂Δ[p] ⊗ K)`. -/
noncomputable abbrev πC (p : ℕ) (K : SSet.{w}) :
    (Δ[p] ⊗ K : SSet.{w}).chainComplex R ⟶ (kunnethPair p K).chainComplex R :=
  (kunnethPair p K).chainComplexπ R

/-- The projection from the chains of `Δ[p] ⊗ K` to the relative chains of the pair
`(Δ[p] ⊗ K, ∂Δ[p] ⊗ K)`, in degree `n`. -/
noncomputable abbrev πK (p : ℕ) (K : SSet.{w}) (n : ℕ) :
    ((Δ[p] ⊗ K : SSet.{w}).chainComplex R).X n ⟶ ((kunnethPair p K).chainComplex R).X n :=
  ((kunnethPair p K).chainComplexπ R).f n

/-- The projection from the chains of `∂Δ[p+1] ⊗ K` to the relative chains of the pair
`(∂Δ[p+1] ⊗ K, Λ[p+1, i] ⊗ K)`, in degree `n`. -/
noncomputable abbrev πH (p : ℕ) (i : Fin (p + 2)) (K : SSet.{w}) (n : ℕ) :
    (((∂Δ[p + 1] : SSet.{w}) ⊗ K : SSet.{w}).chainComplex R).X n ⟶
      ((kunnethHornPair p i K).chainComplex R).X n :=
  ((kunnethHornPair p i K).chainComplexπ R).f n

/-- The cross product with the identity simplex of `Δ[p]`, followed by the projection to the
relative chains of the pair `(Δ[p] ⊗ K, ∂Δ[p] ⊗ K)`. -/
noncomputable def ezRel (p m : ℕ) (K : SSet.{w}) :
    (K.chainComplex R).X m ⟶ ((kunnethPair p K).chainComplex R).X (m + p) :=
  ezChain R K p m (m + p) (by omega) ≫ πK R p K (m + p)

lemma chainComplexMap_comp' {X Y Z : SSet.{w}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    SSet.chainComplexMap (f ≫ g) R = SSet.chainComplexMap f R ≫ SSet.chainComplexMap g R :=
  Functor.map_comp _ _ _

/-- The `i`-th face `Δ[p] ⊗ K ⟶ Δ[p+1] ⊗ K` is zero in the relative chains of
`(Δ[p+1] ⊗ K, ∂Δ[p+1] ⊗ K)`. -/
lemma pushFace_comp_π (p : ℕ) (i : Fin (p + 2)) (K : SSet.{w}) (n : ℕ) :
    (SSet.chainComplexMap (SSet.stdSimplex.δ i ▷ K) R).f n ≫ πK R (p + 1) K n = 0 := by
  have h : (SSet.stdSimplex.δ i ▷ K : (Δ[p] ⊗ K : SSet.{w}) ⟶ Δ[p + 1] ⊗ K) =
      (SSet.boundary.ι i ▷ K) ≫ ∂Δ[p + 1].ι ▷ K := by
    rw [← comp_whiskerRight, SSet.boundary.ι_ι]
  have h0 : (SSet.chainComplexMap (∂Δ[p + 1].ι ▷ K) R).f n ≫ πK R (p + 1) K n = 0 :=
    SSetPair.chainComplex_condition_f (kunnethPair (p + 1) K) R n
  rw [h, chainComplexMap_comp', HomologicalComplex.comp_f, Category.assoc, h0, comp_zero]

/-- The `i'`-th face of `∂Δ[p+1]` lies in the horn `Λ[p+1, i]` if `i' ≠ i`: the corresponding
chains vanish in the relative chains of `(∂Δ[p+1] ⊗ K, Λ[p+1,i] ⊗ K)`. -/
lemma pushBoundaryFace_comp_π_horn (p : ℕ) (i i' : Fin (p + 2)) (hi : i' ≠ i) (K : SSet.{w})
    (n : ℕ) :
    (SSet.chainComplexMap (SSet.boundary.ι i' ▷ K) R).f n ≫ πH R p i K n = 0 := by
  have h : (SSet.boundary.ι i' : (Δ[p] : SSet.{w}) ⟶ (∂Δ[p + 1] : SSet.{w})) =
      SSet.horn.ι i i' hi ≫ hornToBoundary p i := by
    rw [← cancel_mono (∂Δ[p + 1].ι)]
    have h1 : hornToBoundary.{w} p i ≫ ∂Δ[p + 1].ι =
        (Λ[p + 1, i] : (Δ[p + 1] : SSet.{w}).Subcomplex).ι :=
      SSet.Subcomplex.homOfLE_ι (Kunneth.horn_le_boundary p i)
    rw [SSet.boundary.ι_ι, Category.assoc, h1, SSet.horn.ι_ι]
  have h0 : (SSet.chainComplexMap (hornToBoundary p i ▷ K) R).f n ≫ πH R p i K n = 0 :=
    SSetPair.chainComplex_condition_f (kunnethHornPair p i K) R n
  rw [h, comp_whiskerRight, chainComplexMap_comp', HomologicalComplex.comp_f, Category.assoc, h0,
    comp_zero]

/-- The `i`-th face of `∂Δ[p+1] ⊗ K`, viewed in the relative chains of
`(∂Δ[p+1] ⊗ K, Λ[p+1, i] ⊗ K)`, is the image of the relative chains of `(Δ[p] ⊗ K, ∂Δ[p] ⊗ K)`
under the excision map. -/
lemma pushBoundaryFace_comp_π_horn_self (p : ℕ) (i : Fin (p + 2)) (K : SSet.{w}) (n : ℕ) :
    (SSet.chainComplexMap (SSet.boundary.ι i ▷ K) R).f n ≫ πH R p i K n =
      πK R p K n ≫ (SSetPair.chainComplexMap (kunnethExcisionMap p i K) R).f n :=
  congrArg (fun φ => HomologicalComplex.Hom.f φ n)
    (Kunneth.chainComplexMap_chainComplexπ R (kunnethExcisionMap p i K))

lemma comp_ezBoundary_of_cycle (K : SSet.{w}) (n p m : ℕ) (h : p + m = n + 1) {T : A}
    (z : T ⟶ (K.chainComplex R).X m) (hz : ∀ j, z ≫ (K.chainComplex R).d m j = 0) :
    z ≫ ezBoundary R K n p m h = 0 := by
  cases m with
  | zero => simp [ezBoundary]
  | succ m' =>
    show z ≫ ((-1 : ℤ) ^ p • ((K.chainComplex R).d (m' + 1) m' ≫ _)) = 0
    rw [Preadditive.comp_zsmul, ← Category.assoc, hz m', zero_comp, smul_zero]

lemma ezFaces_comp_πK (K : SSet.{w}) (n p q : ℕ) (h : p + q = n + 1) :
    ezFaces R K n p q h ≫ πK R p K n = 0 := by
  cases p with
  | zero => simp [ezFaces]
  | succ p =>
    show (∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • (ezChain R K p q n (by omega) ≫
      (SSet.chainComplexMap (SSet.stdSimplex.δ i ▷ K) R).f n)) ≫ πK R (p + 1) K n = 0
    rw [Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Preadditive.zsmul_comp, Category.assoc, pushFace_comp_π, comp_zero, smul_zero]

/-- The boundary of the cross product of a cycle `z` of `K` with the identity simplex of
`Δ[p+1]` is the alternating sum of the cross products of `z` with the identity simplex of
`Δ[p]`, pushed forward along the faces. -/
lemma comp_ezChain_succ_d (K : SSet.{w}) (p m : ℕ) {T : A} (z : T ⟶ (K.chainComplex R).X m)
    (hz : ∀ j, z ≫ (K.chainComplex R).d m j = 0) :
    z ≫ ezChain R K (p + 1) m (m + p + 1) (by omega) ≫
        ((Δ[p + 1] ⊗ K : SSet.{w}).chainComplex R).d (m + p + 1) (m + p) =
      z ≫ ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • (ezChain R K p m (m + p) (by omega) ≫
        (SSet.chainComplexMap (SSet.stdSimplex.δ i ▷ K) R).f (m + p)) := by
  rw [ezChain_d' R K (m + p + 1) (m + p) (p + 1) m rfl (by omega), Preadditive.comp_add,
    comp_ezBoundary_of_cycle R K _ _ _ _ z hz, add_zero]
  rfl

/-- `z ↦ ez_p z` sends cycles of `K` to cycles of the relative chains of
`(Δ[p] ⊗ K, ∂Δ[p] ⊗ K)`. -/
lemma ezRel_comp_d_of_cycle (p m : ℕ) (K : SSet.{w}) {T : A} (z : T ⟶ (K.chainComplex R).X m)
    (hz : ∀ j, z ≫ (K.chainComplex R).d m j = 0) (j : ℕ) :
    (z ≫ ezRel R p m K) ≫ ((kunnethPair p K).chainComplex R).d (m + p) j = 0 := by
  by_cases hj : j + 1 = m + p
  · have hπ : πK R p K (m + p) ≫ ((kunnethPair p K).chainComplex R).d (m + p) j =
        ((Δ[p] ⊗ K : SSet.{w}).chainComplex R).d (m + p) j ≫ πK R p K j :=
      ((kunnethPair p K).chainComplexπ R).comm (m + p) j
    have h1 := ezChain_d' R K (m + p) j p m hj.symm (by omega)
    calc (z ≫ ezRel R p m K) ≫ ((kunnethPair p K).chainComplex R).d (m + p) j
        = z ≫ (ezChain R K p m (m + p) (by omega) ≫
          ((Δ[p] ⊗ K : SSet.{w}).chainComplex R).d (m + p) j) ≫ πK R p K j := by
          rw [Category.assoc, ezRel, Category.assoc, hπ]
          simp only [Category.assoc]
      _ = 0 := by
          rw [h1, Preadditive.add_comp, ezFaces_comp_πK, zero_add, ← Category.assoc,
            comp_ezBoundary_of_cycle R K _ _ _ _ z hz, zero_comp]
  · rw [((kunnethPair p K).chainComplex R).shape _ _ (by simpa using hj), comp_zero]

/-- The relative cycle `[ez_p z]` attached to the universal cycle `z` of `K` (that is, `ezRel`
restricted to cycles). -/
noncomputable def cycEZ (p m : ℕ) (K : SSet.{w}) :
    (K.chainComplex R).cycles m ⟶ ((kunnethPair p K).chainComplex R).cycles (m + p) :=
  ((kunnethPair p K).chainComplex R).liftCycles
    ((K.chainComplex R).iCycles m ≫ ezRel R p m K) ((ComplexShape.down ℕ).next (m + p)) rfl
    (ezRel_comp_d_of_cycle R p m K _ (fun j => (K.chainComplex R).iCycles_d m j) _)

@[reassoc (attr := simp)]
lemma cycEZ_iCycles (p m : ℕ) (K : SSet.{w}) :
    cycEZ R p m K ≫ ((kunnethPair p K).chainComplex R).iCycles (m + p) =
      (K.chainComplex R).iCycles m ≫ ezRel R p m K :=
  HomologicalComplex.liftCycles_i _ _ _ _ _

/-- **The connecting map on the cross product with the top simplex.**
For a cycle `z` of `K`, the connecting map of the triple `(Δ[p+1] ⊗ K, ∂Δ[p+1] ⊗ K,
Λ[p+1, i] ⊗ K)` sends `[ez_{p+1} z]` to `(-1)^i` times the image under the excision along the `i`-th
face of `[ez_p z]`.  This follows from the Leibniz formula: modulo `Λ[p+1, i] ⊗ K` the boundary
`∑_j (-1)^j (δ^j ▷ K)_* ez_p z` of `ez_{p+1} z` is `(-1)^i (δ^i ▷ K)_* ez_p z`. -/
theorem cycEZ_step (p m : ℕ) (i : Fin (p + 2)) (K : SSet.{w}) :
    cycEZ R (p + 1) m K ≫ ((kunnethPair (p + 1) K).chainComplex R).homologyπ (m + p + 1) ≫
        kunnethTripleδ R p i (m + p) K =
      (-1 : ℤ) ^ (i : ℕ) • (cycEZ R p m K ≫
        ((kunnethPair p K).chainComplex R).homologyπ (m + p) ≫
        SSetPair.homologyMap (kunnethExcisionMap p i K) R (m + p)) := by
  have hS := (kunnethPair (p + 1) K).shortExact_chainComplexShortComplex R
  obtain ⟨z, hz_def⟩ : ∃ z : (K.chainComplex R).cycles m ⟶ (K.chainComplex R).X m,
      z = (K.chainComplex R).iCycles m := ⟨_, rfl⟩
  have hz : ∀ j, z ≫ (K.chainComplex R).d m j = 0 := fun j => by
    rw [hz_def]; exact (K.chainComplex R).iCycles_d m j
  let x₁ : (K.chainComplex R).cycles m ⟶
      (((∂Δ[p + 1] : SSet.{w}) ⊗ K : SSet.{w}).chainComplex R).X (m + p) :=
    z ≫ ∑ i' : Fin (p + 2), (-1 : ℤ) ^ (i' : ℕ) • (ezChain R K p m (m + p) (by omega) ≫
      (SSet.chainComplexMap (SSet.boundary.ι i' ▷ K) R).f (m + p))
  have hx₁ : x₁ ≫ (SSet.chainComplexMap (∂Δ[p + 1].ι ▷ K) R).f (m + p) =
      (z ≫ ezChain R K (p + 1) m (m + p + 1) (by omega)) ≫
        ((Δ[p + 1] ⊗ K : SSet.{w}).chainComplex R).d (m + p + 1) (m + p) := by
    have h2 := comp_ezChain_succ_d R K p m z hz
    calc x₁ ≫ (SSet.chainComplexMap (∂Δ[p + 1].ι ▷ K) R).f (m + p)
        = z ≫ (∑ i' : Fin (p + 2), (-1 : ℤ) ^ (i' : ℕ) • (ezChain R K p m (m + p) (by omega) ≫
            (SSet.chainComplexMap (SSet.boundary.ι i' ▷ K) R).f (m + p))) ≫
              (SSet.chainComplexMap (∂Δ[p + 1].ι ▷ K) R).f (m + p) := Category.assoc _ _ _
      _ = z ≫ ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • (ezChain R K p m (m + p) (by omega) ≫
            (SSet.chainComplexMap (SSet.stdSimplex.δ i ▷ K) R).f (m + p)) := by
          rw [Preadditive.sum_comp]
          refine congrArg (z ≫ ·) (Finset.sum_congr rfl fun i' _ => ?_)
          rw [Preadditive.zsmul_comp, Category.assoc, ← HomologicalComplex.comp_f,
            ← chainComplexMap_comp', ← comp_whiskerRight, SSet.boundary.ι_ι]
      _ = z ≫ ezChain R K (p + 1) m (m + p + 1) (by omega) ≫
            ((Δ[p + 1] ⊗ K : SSet.{w}).chainComplex R).d (m + p + 1) (m + p) := h2.symm
      _ = _ := (Category.assoc _ _ _).symm
  have key := hS.δ_eq (m + p + 1) (m + p) (by simp)
    (z ≫ ezRel R (p + 1) m K) (ezRel_comp_d_of_cycle R (p + 1) m K z hz _)
    (z ≫ ezChain R K (p + 1) m (m + p + 1) (by omega)) (Category.assoc _ _ _) x₁ hx₁
    ((ComplexShape.down ℕ).next (m + p)) rfl
  -- the image of `x₁` in the relative chains of the horn pair
  have hmain : x₁ ≫ πH R p i K (m + p) = (-1 : ℤ) ^ (i : ℕ) • (z ≫ ezRel R p m K ≫
      (SSetPair.chainComplexMap (kunnethExcisionMap p i K) R).f (m + p)) := by
    have hx : x₁ ≫ πH R p i K (m + p) = z ≫ ∑ i' : Fin (p + 2), (-1 : ℤ) ^ (i' : ℕ) •
        (ezChain R K p m (m + p) (by omega) ≫
          ((SSet.chainComplexMap (SSet.boundary.ι i' ▷ K) R).f (m + p) ≫ πH R p i K (m + p))) := by
      simp only [x₁, Category.assoc, Preadditive.sum_comp, Preadditive.zsmul_comp]
    rw [hx, Finset.sum_eq_single i]
    · rw [pushBoundaryFace_comp_π_horn_self, ← Category.assoc (ezChain R K p m (m + p) _) _ _,
        Preadditive.comp_zsmul]
      simp only [ezRel, Category.assoc]
    · intro i' _ hi'
      rw [pushBoundaryFace_comp_π_horn R p i i' hi' K, comp_zero, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hcyc : cycEZ R (p + 1) m K = ((kunnethPair (p + 1) K).chainComplex R).liftCycles
      (z ≫ ezRel R (p + 1) m K) (m + p) (ChainComplex.next_nat_succ _)
      (ezRel_comp_d_of_cycle R (p + 1) m K z hz _) := by
    apply (cancel_mono (((kunnethPair (p + 1) K).chainComplex R).iCycles (m + p + 1))).1
    refine (cycEZ_iCycles R (p + 1) m K).trans ?_
    rw [← hz_def]
    exact (HomologicalComplex.liftCycles_i _ _ _ _ _).symm
  obtain ⟨πh, hπh⟩ : ∃ f : (((kunnethPair (p + 1) K).left : SSet.{w}).chainComplex R) ⟶
      ((kunnethHornPair p i K).chainComplex R), f = (kunnethHornPair p i K).chainComplexπ R :=
    ⟨_, rfl⟩
  have hπf : πh.f (m + p) = πH R p i K (m + p) := by rw [hπh]
  have hδ : kunnethTripleδ R p i (m + p) K = hS.δ (m + p + 1) (m + p) (by simp) ≫
      HomologicalComplex.homologyMap πh (m + p) := by
    rw [hπh]; rfl
  have step := congrArg (· ≫ HomologicalComplex.homologyMap πh (m + p)) key
  simp only [Functor.id_obj, Category.assoc] at step
  rw [hδ, hcyc]
  rw [step, HomologicalComplex.homologyπ_naturality]
  show _ = (-1 : ℤ) ^ (i : ℕ) • (cycEZ R p m K ≫
    ((kunnethPair p K).chainComplex R).homologyπ (m + p) ≫
    HomologicalComplex.homologyMap (SSetPair.chainComplexMap (kunnethExcisionMap p i K) R) (m + p))
  rw [HomologicalComplex.homologyπ_naturality, ← Category.assoc, ← Preadditive.zsmul_comp,
    ← Category.assoc]
  congr 1
  rw [← cancel_mono (((kunnethHornPair p i K).chainComplex R).iCycles (m + p)), Category.assoc,
    HomologicalComplex.cyclesMap_i]
  erw [HomologicalComplex.liftCycles_i_assoc]
  rw [hπf]
  erw [hmain]
  rw [Preadditive.zsmul_comp, Preadditive.zsmul_comp, Category.assoc,
    HomologicalComplex.cyclesMap_i, cycEZ_iCycles_assoc, hz_def]

/-! ### Comparison with `kunnethIso` -/

/-- The inclusion `K ⟶ Δ[0] ⊗ K`, `k ↦ (⋆, k)`. -/
noncomputable def incl0 (K : SSet.{w}) : K ⟶ (Δ[0] ⊗ K : SSet.{w}) :=
  lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)

lemma incl0_snd (K : SSet.{w}) : incl0 K ≫ snd (Δ[0] : SSet.{w}) K = 𝟙 K := by
  simp [incl0]

/-- The inverse of the base case `kunnethIso R 0 m K` is induced by `incl0 K : K ⟶ Δ[0] ⊗ K`. -/
lemma kunnethIso_zero_inv (m : ℕ) (K : SSet.{w}) :
    (kunnethIso R 0 m K).inv = SSet.homologyMap (incl0 K) R m ≫
      (kunnethPair 0 K).homologyπ R m := by
  have h := (coneContraction.{w} 0).isIso_homologyMap_snd R K m
  have hj : SSet.homologyMap (incl0 K) R m ≫ SSet.homologyMap (snd (Δ[0] : SSet.{w}) K) R m =
      𝟙 _ := by
    rw [← SSet.homologyMap_comp, incl0_snd, SSet.homologyMap_id]
  have := h
  have : inv (SSet.homologyMap (snd (Δ[0] : SSet.{w}) K) R m) = SSet.homologyMap (incl0 K) R m :=
    IsIso.inv_eq_of_inv_hom_id hj
  rw [kunnethIso_zero]
  show inv (SSet.homologyMap (snd (Δ[0] : SSet.{w}) K) R m) ≫ _ = _
  rw [this]
  rfl

/-- For `p = 0` the cross product with the identity simplex is the chain map induced by
`K ≅ Δ[0] ⊗ K`. -/
lemma ezChain_zero (K : SSet.{w}) (m : ℕ) (h : 0 + m = m + 0) :
    ezChain R K 0 m (m + 0) h = (SSet.chainComplexMap (incl0 K) R).f m := by
  apply SSet.chainComplex_hom_ext
  intro τ
  rw [ιChainComplex_comp_ezChain, uez_zero_left, SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f]
  congr 1
  refine Prod.ext (SSet.stdSimplex.ext _ _ fun i => Fin.ext (by omega)) ?_
  show (SSet.yonedaEquiv.symm τ).app (op ⦋m⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋m⦌)) = τ
  rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
  simp

lemma kunnethIso_inv_comp_zero (m : ℕ) (K : SSet.{w}) :
    (K.chainComplex R).homologyπ m ≫ (kunnethIso R 0 m K).inv =
      cycEZ R 0 m K ≫ ((kunnethPair 0 K).chainComplex R).homologyπ (m + 0) := by
  have hcyc : cycEZ R 0 m K = HomologicalComplex.cyclesMap (SSet.chainComplexMap (incl0 K) R) m ≫
      HomologicalComplex.cyclesMap (πC R 0 K) m := by
    apply (cancel_mono (((kunnethPair 0 K).chainComplex R).iCycles m)).1
    calc cycEZ R 0 m K ≫ ((kunnethPair 0 K).chainComplex R).iCycles m
        = (K.chainComplex R).iCycles m ≫ ezRel R 0 m K := cycEZ_iCycles R 0 m K
      _ = (K.chainComplex R).iCycles m ≫ (SSet.chainComplexMap (incl0 K) R).f m ≫
          (πC R 0 K).f m := by
          simp only [ezRel, ezChain_zero R K m (by omega)]
          rfl
      _ = ((K.chainComplex R).iCycles m ≫ (SSet.chainComplexMap (incl0 K) R).f m) ≫
          (πC R 0 K).f m := (Category.assoc _ _ _).symm
      _ = (HomologicalComplex.cyclesMap (SSet.chainComplexMap (incl0 K) R) m ≫
            ((Δ[0] ⊗ K : SSet.{w}).chainComplex R).iCycles m) ≫ (πC R 0 K).f m := by
          rw [HomologicalComplex.cyclesMap_i]
      _ = HomologicalComplex.cyclesMap (SSet.chainComplexMap (incl0 K) R) m ≫
            (((Δ[0] ⊗ K : SSet.{w}).chainComplex R).iCycles m ≫ (πC R 0 K).f m) :=
          Category.assoc _ _ _
      _ = HomologicalComplex.cyclesMap (SSet.chainComplexMap (incl0 K) R) m ≫
            (HomologicalComplex.cyclesMap (πC R 0 K) m ≫
              ((kunnethPair 0 K).chainComplex R).iCycles m) := by
          rw [HomologicalComplex.cyclesMap_i]
      _ = _ := (Category.assoc _ _ _).symm
  rw [kunnethIso_zero_inv, hcyc]
  show _ ≫ HomologicalComplex.homologyMap (SSet.chainComplexMap (incl0 K) R) m ≫
    HomologicalComplex.homologyMap (πC R 0 K) m = _
  rw [HomologicalComplex.homologyπ_naturality_assoc, HomologicalComplex.homologyπ_naturality,
    Category.assoc]
  rfl

/-- **The inverse of the Künneth-lite isomorphism is induced by the cross product with the
identity simplex**: for every cycle `z` of `K`, `[z] ↦ [ez_p z]`.  Precisely, the composite
`Z_m(K) ⟶ H_m(K) ⟶ H_{m+p}(Δ[p] ⊗ K, ∂Δ[p] ⊗ K)` through `(kunnethIso R p m K).inv` is the relative
cycle `cycEZ R p m K` followed by the quotient map to homology.  There is no sign. -/
theorem kunnethIso_inv_comp : ∀ (p m : ℕ) (K : SSet.{w}),
    (K.chainComplex R).homologyπ m ≫ (kunnethIso R p m K).inv =
      cycEZ R p m K ≫ ((kunnethPair p K).chainComplex R).homologyπ (m + p)
  | 0, m, K => kunnethIso_inv_comp_zero R m K
  | p + 1, m, K => by
    have ih := kunnethIso_inv_comp p m K
    have hT : IsIso (kunnethTripleδ R p 0 (m + p) K) := inferInstance
    rw [← cancel_mono (kunnethTripleδ R p 0 (m + p) K)]
    have h1 := cycEZ_step R p m 0 K
    simp only [Fin.val_zero, pow_zero, one_smul] at h1
    rw [Category.assoc, kunnethIso_succ_inv_kunnethTripleδ, ← Category.assoc, ih, Category.assoc]
    exact h1.symm.trans (Category.assoc _ _ _).symm

/-- **The `d¹` formula for the Künneth-lite isomorphisms.**  The connecting map of the triple
`(Δ[p+1] ⊗ K, ∂Δ[p+1] ⊗ K, Λ[p+1, i] ⊗ K)`, precomposed with the inverse of `kunnethIso (p + 1)`,
is `(-1)^i` times the excision map along the `i`-th face `δ i` precomposed with the inverse of
`kunnethIso p`. -/
theorem kunnethIso_inv_comp_kunnethTripleδ (p m : ℕ) (i : Fin (p + 2)) (K : SSet.{w}) :
    (kunnethIso R (p + 1) m K).inv ≫ kunnethTripleδ R p i (m + p) K =
      (-1 : ℤ) ^ (i : ℕ) • ((kunnethIso R p m K).inv ≫
        SSetPair.homologyMap (kunnethExcisionMap p i K) R (m + p)) := by
  rw [← cancel_epi ((K.chainComplex R).homologyπ m)]
  have h1 := kunnethIso_inv_comp R (p + 1) m K
  have h2 := kunnethIso_inv_comp R p m K
  calc (K.chainComplex R).homologyπ m ≫ (kunnethIso R (p + 1) m K).inv ≫
        kunnethTripleδ R p i (m + p) K
      = ((K.chainComplex R).homologyπ m ≫ (kunnethIso R (p + 1) m K).inv) ≫
        kunnethTripleδ R p i (m + p) K := (Category.assoc _ _ _).symm
    _ = (cycEZ R (p + 1) m K ≫ ((kunnethPair (p + 1) K).chainComplex R).homologyπ (m + p + 1)) ≫
        kunnethTripleδ R p i (m + p) K := by rw [h1]; rfl
    _ = cycEZ R (p + 1) m K ≫ ((kunnethPair (p + 1) K).chainComplex R).homologyπ (m + p + 1) ≫
        kunnethTripleδ R p i (m + p) K := Category.assoc _ _ _
    _ = (-1 : ℤ) ^ (i : ℕ) • (cycEZ R p m K ≫
        ((kunnethPair p K).chainComplex R).homologyπ (m + p) ≫
        SSetPair.homologyMap (kunnethExcisionMap p i K) R (m + p)) := cycEZ_step R p m i K
    _ = (-1 : ℤ) ^ (i : ℕ) • ((cycEZ R p m K ≫
        ((kunnethPair p K).chainComplex R).homologyπ (m + p)) ≫
        SSetPair.homologyMap (kunnethExcisionMap p i K) R (m + p)) := by rw [Category.assoc]
    _ = (-1 : ℤ) ^ (i : ℕ) • (((K.chainComplex R).homologyπ m ≫ (kunnethIso R p m K).inv) ≫
        SSetPair.homologyMap (kunnethExcisionMap p i K) R (m + p)) := by rw [h2]
    _ = _ := by rw [Category.assoc, Preadditive.comp_zsmul]

end Rel

end StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre
