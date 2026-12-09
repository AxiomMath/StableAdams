module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar

/-!
# Elementary spectral-sequence chases for a filtered simplicial set

Let `X` be a simplicial set with an increasing family of subcomplexes `fil : ℕ → X.Subcomplex`
(`hmono : Monotone fil`) such that `fil 0 = ⊥` (`hbot`) and every `N`-simplex of `X` lies in
`fil (N + 1)` (`hfil`).  For a coefficient module `A : ModuleCat R` we use Mathlib's relative
simplicial homology `SSetPair.homology` of the pairs `fil p ≤ fil (p + 1)` and consider

* `E1 A fil hmono p q = H_{p+q}(fil (p+1), fil p)`;
* `d1 A fil hmono p q : E1 (p+1) q ⟶ E1 p q`, the connecting map followed by the projection,
  with `d1_comp_d1`;
* `E2 A fil hmono p q`, the homology of `E¹_{p+1,q} → E¹_{p,q} → E¹_{p-1,q}` (the outgoing map is
  `0` for `p = 0`, i.e. `E¹_{-1,q} = 0`);
* the abutment filtration `Gs N m` of `H_N`, the image of `H_N(fil m) → H_N(X)`;
* the edge maps `edgeFib q : E2 0 q ⟶ H_q(X)` and `edgeBase p : H_p(X) ⟶ E2 p 0`.

## Main results

* `abutment` (A): for `N = p + q`, the graded piece `Gs N (p+1) / Gs N p` is a subquotient of
  `E²_{p,q}`.
* `fibreEdge_piece` (B): `ker (edgeFib q)` has a finite filtration `Kfib q`, from `0`
  (`Kfib_zero`) to `ker (edgeFib q)` (`Kfib_top`), whose successive quotients are subquotients of
  `E²_{r,q+1-r}`, `2 ≤ r ≤ q+1`.
* `ker_edgeBase`, `baseEdge_piece` (C): `ker (edgeBase p) = Gs p p`, and `E²_{P+1,0}` has a
  filtration `Qfil P`, from `ker κ` (`Qfil_zero`) to `E²_{P+1,0}` (`Qfil_self`), whose successive
  quotients are subquotients of `E²_{a,P-a}`, `a < P`.
* `serre_abutment`, `serre_baseEdge` (A', C'): the consequences for a predicate closed under
  submodules, quotients and extensions (`IsSerreClass`), and `abutment_finrank`,
  `baseEdge_finrank`, the dimension counts for a division ring such as `ℚ`.

Only the long exact sequences of the pairs `fil p ≤ fil (p+1)` and of `fil m ≤ X` are used.  The
chases are carried out for an abstract `FilteredCouple` of modules (a filtered exact couple)
and then applied to `FilteredCouple.ofSSet`.
-/

@[expose] public section

universe u

namespace StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre

open CategoryTheory Limits Simplicial Opposite

variable {R : Type u} [Ring R]

/-! ## I. Subquotients, Serre classes and dimension counts -/

/-! ### Subquotients -/

/-- `M` is a subquotient of `E`: it is a quotient of a submodule of `E`. -/
def IsSubquotient (M E : ModuleCat.{u} R) : Prop :=
  ∃ (V : Submodule R E) (g : ↥V →ₗ[R] M), Function.Surjective g

/-- The quotient `V / U` (more precisely `V / (U ∩ V)`) of two submodules `U`, `V` of `M`. -/
abbrev subquot {M : ModuleCat.{u} R} (U V : Submodule R M) : ModuleCat.{u} R :=
  ModuleCat.of R (↥V ⧸ U.comap V.subtype)

/-- Auxiliary version of `IsSubquotient.of_span`, needed before `of_span` is stated. -/
private theorem isSubquotient_of_span_aux {M E : ModuleCat.{u} R} {V : Type u} [AddCommGroup V]
    [Module R V] (f : V →ₗ[R] E) (g : V →ₗ[R] M) (hg : Function.Surjective g)
    (hfg : ∀ v, f v = 0 → g v = 0) : IsSubquotient M E := by
  have hker : LinearMap.ker f ≤ LinearMap.ker g := fun v hv => hfg v hv
  have hliftQ : Function.Surjective ((LinearMap.ker f).liftQ g hker) := by
    intro m
    obtain ⟨v, rfl⟩ := hg m
    exact ⟨Submodule.Quotient.mk v, rfl⟩
  exact ⟨LinearMap.range f,
    (LinearMap.ker f).liftQ g hker ∘ₗ f.quotKerEquivRange.symm.toLinearMap,
    hliftQ.comp f.quotKerEquivRange.symm.surjective⟩

/-- A span `E ← V → M` with `V → M` onto and `ker (V → E) ⊆ ker (V → M)` exhibits `M` as a
subquotient of `E`. -/
theorem IsSubquotient.of_span {M E : ModuleCat.{u} R} {V : Type u} [AddCommGroup V] [Module R V]
    (f : V →ₗ[R] E) (g : V →ₗ[R] M) (hg : Function.Surjective g)
    (hfg : ∀ v, f v = 0 → g v = 0) : IsSubquotient M E :=
  isSubquotient_of_span_aux f g hg hfg

/-- Variant of `IsSubquotient.of_span` for a graded piece `W / U` of a pair of submodules
of `M`. -/
theorem IsSubquotient.of_piece {M E : ModuleCat.{u} R} {U W : Submodule R M}
    {V : Type u} [AddCommGroup V] [Module R V]
    (f : V →ₗ[R] E) (θ : V →ₗ[R] M) (hW : ∀ v, θ v ∈ W)
    (hsurj : ∀ w ∈ W, ∃ v, θ v - w ∈ U) (hU : ∀ v, f v = 0 → θ v ∈ U) :
    IsSubquotient (subquot U W) E := by
  refine IsSubquotient.of_span f ((U.comap W.subtype).mkQ ∘ₗ θ.codRestrict W hW) ?_ ?_
  · intro x
    obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨v, hv⟩ := hsurj w hw
    refine ⟨v, ?_⟩
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]
    simpa using hv
  · intro v hv
    simpa [Submodule.Quotient.mk_eq_zero] using hU v hv

/-! ### Serre classes (closure hypotheses) -/

/-- Closure hypotheses on a predicate `P` on `ModuleCat R`: closed under submodules (hence
isomorphism), quotients and extensions. -/
structure IsSerreClass (P : ModuleCat.{u} R → Prop) : Prop where
  of_mono : ∀ {M N : ModuleCat.{u} R} (f : M ⟶ N), Mono f → P N → P M
  of_epi : ∀ {M N : ModuleCat.{u} R} (f : M ⟶ N), Epi f → P M → P N
  of_shortExact : ∀ (S : ShortComplex (ModuleCat.{u} R)), S.ShortExact → P S.X₁ → P S.X₃ →
    P S.X₂

namespace IsSerreClass

variable {P : ModuleCat.{u} R → Prop} (hP : IsSerreClass P)
include hP

/-- Closure under isomorphism (an isomorphism is a monomorphism). -/
theorem of_iso {M N : ModuleCat.{u} R} (e : M ≅ N) (h : P M) : P N :=
  hP.of_mono e.inv inferInstance h

/-- Closure under linear equivalences. -/
theorem of_linearEquiv {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (e : M ≃ₗ[R] N) (h : P (ModuleCat.of R M)) : P (ModuleCat.of R N) :=
  hP.of_iso e.toModuleIso h

/-- Closure under submodules. -/
theorem of_submodule {M : ModuleCat.{u} R} (V : Submodule R M) (h : P M) :
    P (ModuleCat.of R V) :=
  hP.of_mono (ModuleCat.ofHom V.subtype) ((ModuleCat.mono_iff_injective _).2 V.injective_subtype) h

/-- Closure under quotients, i.e. under surjective linear images. -/
theorem of_surjective {M N : ModuleCat.{u} R} (f : M →ₗ[R] N) (hf : Function.Surjective f)
    (h : P M) : P N :=
  hP.of_epi (ModuleCat.ofHom f) ((ModuleCat.epi_iff_surjective _).2 hf) h

/-- The range of a linear map out of a module in the class lies in the class. -/
theorem of_range {M N : ModuleCat.{u} R} (f : M →ₗ[R] N) (h : P M) :
    P (ModuleCat.of R (LinearMap.range f)) :=
  hP.of_surjective f.rangeRestrict f.surjective_rangeRestrict h

/-- Closure under subquotients. -/
theorem of_isSubquotient {M E : ModuleCat.{u} R} (h : IsSubquotient M E) (hE : P E) : P M := by
  obtain ⟨V, g, hg⟩ := h
  exact hP.of_surjective g hg (hP.of_submodule V hE)

/-- A zero module satisfies `P` as soon as one module does. -/
theorem of_subsingleton {M : ModuleCat.{u} R} (hM : P M) (N : Type u) [AddCommGroup N]
    [Module R N] [Subsingleton N] : P (ModuleCat.of R N) :=
  hP.of_mono (ModuleCat.ofHom (0 : N →ₗ[R] M))
    ((ModuleCat.mono_iff_injective _).2 fun a b _ => Subsingleton.elim a b) hM

/-- A module whose top submodule lies in the class lies in the class. -/
theorem of_top {M : ModuleCat.{u} R} (h : P (ModuleCat.of R (⊤ : Submodule R M))) : P M :=
  hP.of_linearEquiv Submodule.topEquiv h

/-- Extension closure phrased for a pair of submodules. -/
theorem of_subquot_ext {M : ModuleCat.{u} R} {U V : Submodule R M} (hUV : U ≤ V)
    (hU : P (ModuleCat.of R U)) (hq : P (subquot U V)) : P (ModuleCat.of R V) := by
  have hexact : Function.Exact (Submodule.inclusion hUV) (U.comap V.subtype).mkQ := by
    rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_inclusion]
  have hS := ModuleCat.shortComplex_shortExact
    (ShortComplex.moduleCatMk (Submodule.inclusion hUV) (U.comap V.subtype).mkQ
      hexact.linearMap_comp_eq_zero) hexact (Submodule.inclusion_injective hUV)
    (Submodule.mkQ_surjective _)
  exact hP.of_shortExact _ hS hU hq

/-- Extension closure phrased for a linear map: `P (ker f)` and `P (range f)` give `P M`. -/
theorem of_ker_range {M N : ModuleCat.{u} R} (f : M →ₗ[R] N)
    (hk : P (ModuleCat.of R (LinearMap.ker f))) (hr : P (ModuleCat.of R (LinearMap.range f))) :
    P M := by
  have hS := LinearMap.shortExact_shortComplexKer (f := f.rangeRestrict)
    f.surjective_rangeRestrict
  have hk' : P (ModuleCat.of R (LinearMap.ker f.rangeRestrict)) :=
    hP.of_linearEquiv (LinearEquiv.ofEq _ _ (LinearMap.ker_rangeRestrict f).symm) hk
  exact hP.of_shortExact _ hS hk' hr

/-- Induction along a finite increasing filtration. -/
theorem of_filtration {M : ModuleCat.{u} R} (K : ℕ → Submodule R M) (n : ℕ)
    (hK : ∀ r, r < n → K r ≤ K (r + 1)) (h0 : P (ModuleCat.of R (K 0)))
    (h : ∀ r, r < n → P (subquot (K r) (K (r + 1)))) : P (ModuleCat.of R (K n)) := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    exact hP.of_subquot_ext (hK n (Nat.lt_succ_self n))
      (ih (fun r hr => hK r (Nat.lt_succ_of_lt hr)) fun r hr => h r (Nat.lt_succ_of_lt hr))
      (h n (Nat.lt_succ_self n))

end IsSerreClass

/-! ### Dimension counts -/

section finrank

variable {K : Type u} [DivisionRing K]

/-- A subquotient of a finite-dimensional space is finite dimensional. -/
theorem IsSubquotient.finiteDimensional {M E : ModuleCat.{u} K} (h : IsSubquotient M E)
    [FiniteDimensional K E] : FiniteDimensional K M := by
  obtain ⟨V, g, hg⟩ := h
  exact Module.Finite.of_surjective g hg

/-- A subquotient of a finite-dimensional space has at most its dimension. -/
theorem IsSubquotient.finrank_le {M E : ModuleCat.{u} K} (h : IsSubquotient M E)
    [FiniteDimensional K E] : Module.finrank K M ≤ Module.finrank K E := by
  obtain ⟨V, g, hg⟩ := h
  exact (LinearMap.finrank_le_finrank_of_surjective hg).trans (Submodule.finrank_le V)

/-- Dimension along a finite increasing filtration. -/
theorem finrank_filtration_le {M : ModuleCat.{u} K} (Q : ℕ → Submodule K M) (n : ℕ)
    (hQ : ∀ r, r < n → Q r ≤ Q (r + 1)) (h0 : FiniteDimensional K (Q 0))
    (h : ∀ r, r < n → FiniteDimensional K (subquot (Q r) (Q (r + 1)))) :
    FiniteDimensional K (Q n) ∧ Module.finrank K (Q n) ≤ Module.finrank K (Q 0) +
      ∑ r ∈ Finset.range n, Module.finrank K (subquot (Q r) (Q (r + 1))) := by
  induction n with
  | zero => exact ⟨h0, by simp⟩
  | succ n ih =>
    obtain ⟨hfin, hle⟩ := ih (fun r hr => hQ r (Nat.lt_succ_of_lt hr))
      fun r hr => h r (Nat.lt_succ_of_lt hr)
    have hq := h n (Nat.lt_succ_self n)
    set N : Submodule K ↥(Q (n + 1)) := (Q n).comap (Q (n + 1)).subtype
    have e : ↥(Q n) ≃ₗ[K] ↥N :=
      (Submodule.comapSubtypeEquivOfLe (hQ n (Nat.lt_succ_self n))).symm
    have : FiniteDimensional K ↥N := LinearEquiv.finiteDimensional e
    have : FiniteDimensional K (↥(Q (n + 1)) ⧸ N) := hq
    have hfin' : FiniteDimensional K ↥(Q (n + 1)) := Module.Finite.of_submodule_quotient N
    refine ⟨hfin', ?_⟩
    have hsum : Module.finrank K (↥(Q (n + 1)) ⧸ N) + Module.finrank K ↥N =
        Module.finrank K ↥(Q (n + 1)) := Submodule.finrank_quotient_add_finrank N
    have heq : Module.finrank K ↥N = Module.finrank K ↥(Q n) := e.finrank_eq.symm
    rw [Finset.sum_range_succ]
    change Module.finrank K ↥(Q (n + 1)) ≤ Module.finrank K ↥(Q 0) +
      (∑ r ∈ Finset.range n, Module.finrank K (subquot (Q r) (Q (r + 1))) +
        Module.finrank K (↥(Q (n + 1)) ⧸ N))
    omega

end finrank

/-! ## II. Homology classes of short complexes of modules -/

section homology

variable (S : ShortComplex (ModuleCat.{u} R))

/-- The class in `S.homology` of a cycle `z ∈ ker S.g`. -/
noncomputable def cycleClass : ↥(LinearMap.ker S.g.hom) →ₗ[R] S.homology :=
  (S.moduleCatCyclesIso.inv ≫ S.homologyπ).hom

/-- Every class in the homology is the class of a cycle. -/
theorem cycleClass_surjective : Function.Surjective (cycleClass S) := by
  have : Epi (S.moduleCatCyclesIso.inv ≫ S.homologyπ) := inferInstance
  exact (ModuleCat.epi_iff_surjective _).1 this

/-- `cycleClass` through the explicit quotient description of the homology. -/
private theorem cycleClass_eq (z : ↥(LinearMap.ker S.g.hom)) :
    cycleClass S z = S.moduleCatHomologyIso.inv (S.moduleCatLeftHomologyData.π z) :=
  S.moduleCatCyclesIso_inv_π_apply z

/-- A cycle has class zero iff it lies in the image of `S.f` (is a boundary). -/
theorem cycleClass_eq_zero_iff (z : ↥(LinearMap.ker S.g.hom)) :
    cycleClass S z = 0 ↔ (z : S.X₂) ∈ LinearMap.range S.f.hom := by
  have hinj : Function.Injective S.moduleCatHomologyIso.inv :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  rw [cycleClass_eq, map_eq_zero_iff _ hinj]
  show (Submodule.Quotient.mk z : ↥(LinearMap.ker S.g.hom) ⧸ LinearMap.range S.moduleCatToCycles)
    = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, Subtype.ext hy⟩

/-- Two maps out of the homology which agree on all cycle classes are equal. -/
theorem homology_hom_ext {M : ModuleCat.{u} R} {φ ψ : S.homology ⟶ M}
    (h : ∀ z, φ (cycleClass S z) = ψ (cycleClass S z)) : φ = ψ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨z, rfl⟩ := cycleClass_surjective S x
  exact h z

/-- A linear map out of the cycles that kills the boundaries descends to the homology. -/
noncomputable def homologyDesc {M : ModuleCat.{u} R} (φ : ↥(LinearMap.ker S.g.hom) →ₗ[R] M)
    (hφ : ∀ y : S.X₁, ∀ hy : S.g (S.f y) = 0, φ ⟨S.f y, hy⟩ = 0) : S.homology ⟶ M :=
  S.moduleCatHomologyIso.hom ≫ ModuleCat.ofHom
    ((LinearMap.range S.moduleCatToCycles).liftQ φ (by
      rintro _ ⟨y, rfl⟩
      exact hφ y (S.moduleCat_zero_apply y)))

/-- `homologyDesc` evaluated on a cycle class. -/
@[simp] theorem homologyDesc_cycleClass {M : ModuleCat.{u} R} (φ : ↥(LinearMap.ker S.g.hom) →ₗ[R] M)
    (hφ : ∀ y : S.X₁, ∀ hy : S.g (S.f y) = 0, φ ⟨S.f y, hy⟩ = 0) (z : ↥(LinearMap.ker S.g.hom)) :
    homologyDesc S φ hφ (cycleClass S z) = φ z := by
  rw [cycleClass_eq]
  unfold homologyDesc
  erw [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  rfl

/-- A piece `W / U` of a pair of submodules of `M` is a subquotient of `S.homology` if it is
parametrized by cycles of `S`, in such a way that boundaries are sent to `U`. -/
theorem IsSubquotient.of_piece_homology {M : ModuleCat.{u} R} {U W : Submodule R M} {V : Type u}
    [AddCommGroup V] [Module R V] (f : V →ₗ[R] S.X₂) (θ : V →ₗ[R] M)
    (hf : ∀ v, S.g (f v) = 0) (hW : ∀ v, θ v ∈ W) (hsurj : ∀ w ∈ W, ∃ v, θ v - w ∈ U)
    (hU : ∀ v, f v ∈ LinearMap.range S.f.hom → θ v ∈ U) :
    IsSubquotient (subquot U W) S.homology := by
  refine IsSubquotient.of_piece
    (cycleClass S ∘ₗ f.codRestrict (LinearMap.ker S.g.hom) fun v => LinearMap.mem_ker.2 (hf v))
    θ hW hsurj fun v hv => hU v ?_
  exact (cycleClass_eq_zero_iff S ⟨f v, LinearMap.mem_ker.2 (hf v)⟩).1 hv

end homology

/-! ## III. Filtered exact couples: `E¹`, `E²`, `d¹` and the chase lemmas -/

/-- Algebraic data of an "exact couple" of modules coming from an increasing filtration
`F₀ ⊆ F₁ ⊆ ⋯` of a space `X`:
`D p N = H_N(F_p)`, `E p N = H_N(F_{p+1}, F_p)`, `H N = H_N(X)`, with the maps of the long exact
sequences of the pairs `(F_{p+1}, F_p)` and the maps `H_N(F_p) → H_N(X)`. -/
structure ExactCouple (R : Type u) [Ring R] where
  D : ℕ → ℕ → ModuleCat.{u} R
  E : ℕ → ℕ → ModuleCat.{u} R
  H : ℕ → ModuleCat.{u} R
  tr : ∀ {s t : ℕ}, s ≤ t → ∀ N : ℕ, D s N ⟶ D t N
  j : ∀ p N : ℕ, D (p + 1) N ⟶ E p N
  k : ∀ p N M : ℕ, M + 1 = N → (E p N ⟶ D p M)
  ι : ∀ p N : ℕ, D p N ⟶ H N
  tr_refl : ∀ (s N : ℕ), tr (le_refl s) N = 𝟙 (D s N)
  tr_comp : ∀ {s t w : ℕ} (h₁ : s ≤ t) (h₂ : t ≤ w) (N : ℕ),
    tr h₁ N ≫ tr h₂ N = tr (h₁.trans h₂) N
  tr_ι : ∀ {s t : ℕ} (h : s ≤ t) (N : ℕ), tr h N ≫ ι t N = ι s N
  j_tr : ∀ (p N : ℕ) (y : D p N), j p N (tr (Nat.le_succ p) N y) = 0
  exact_j : ∀ (p N : ℕ) (x : D (p + 1) N), j p N x = 0 → ∃ y, tr (Nat.le_succ p) N y = x
  k_j : ∀ (p N M : ℕ) (h : M + 1 = N) (y : D (p + 1) N), k p N M h (j p N y) = 0
  exact_k : ∀ (p N M : ℕ) (h : M + 1 = N) (w : E p N), k p N M h w = 0 → ∃ y, j p N y = w
  j_surj : ∀ (p : ℕ) (w : E p 0), ∃ y, j p 0 y = w
  tr_k : ∀ (p N M : ℕ) (h : M + 1 = N) (w : E p N), tr (Nat.le_succ p) M (k p N M h w) = 0
  exact_tr : ∀ (p N M : ℕ) (h : M + 1 = N) (x : D p M),
    tr (Nat.le_succ p) M x = 0 → ∃ w, k p N M h w = x

/-- An exact couple whose filtration is exhaustive in the strong sense needed for the chases:
`F₀` is empty, and `H_N(F_t) → H_N(X)` is onto for `t ≥ N + 1` and injective for `t ≥ N + 2`
(this holds when every `n`-simplex of `X` lies in `F_{n+1}`). -/
structure FilteredCouple (R : Type u) [Ring R] extends ExactCouple R where
  D_zero : ∀ (N : ℕ) (x : D 0 N), x = 0
  ι_surj : ∀ (N t : ℕ), N + 1 ≤ t → ∀ x : H N, ∃ y : D t N, ι t N y = x
  ι_inj : ∀ (N t : ℕ), N + 2 ≤ t → ∀ y : D t N, ι t N y = 0 → y = 0

namespace ExactCouple

variable {R : Type u} [Ring R] (C : ExactCouple R)

/-- The `E¹`-term `E¹_{p,q} = H_{p+q}(F_{p+1}, F_p)`. -/
abbrev E1 (p q : ℕ) : ModuleCat.{u} R := C.E p (p + q)

/-- The differential `d¹ : E¹_{p+1,q} → E¹_{p,q}`. -/
noncomputable def d1 (p q : ℕ) : C.E1 (p + 1) q ⟶ C.E1 p q :=
  C.k (p + 1) (p + 1 + q) (p + q) (by omega) ≫ C.j p (p + q)

/-- `d¹` on elements: apply the connecting map and then `j`. -/
theorem d1_apply (p q : ℕ) (w : C.E1 (p + 1) q) :
    C.d1 p q w = C.j p (p + q) (C.k (p + 1) (p + 1 + q) (p + q) (by omega) w) := rfl

/-- `d¹ ∘ d¹ = 0`. -/
theorem d1_comp_d1 (p q : ℕ) : C.d1 (p + 1) q ≫ C.d1 p q = 0 := by
  ext x
  show C.d1 p q (C.d1 (p + 1) q x) = 0
  rw [d1_apply, d1_apply]
  rw [C.k_j]
  simp

/-- The outgoing differential `E¹_{p,q} → E¹_{p-1,q}` (zero for `p = 0`). -/
noncomputable def dOut : (p q : ℕ) → (C.E1 p q ⟶ C.E1 (p - 1) q)
  | 0, _ => 0
  | p + 1, q => C.d1 p q

/-- The maps `H_N(F_t) → H_N(X)` are compatible with the transition maps (on elements). -/
theorem ι_tr_apply {s t : ℕ} (h : s ≤ t) (N : ℕ) (x : C.D s N) :
    C.ι t N (C.tr h N x) = C.ι s N x := by
  rw [← C.tr_ι h N]
  rfl

/-- Composition of transition maps (on elements). -/
theorem tr_tr_apply {s t w : ℕ} (h₁ : s ≤ t) (h₂ : t ≤ w) (N : ℕ) (x : C.D s N) :
    C.tr h₂ N (C.tr h₁ N x) = C.tr (h₁.trans h₂) N x := by
  rw [← C.tr_comp h₁ h₂ N]
  rfl

/-- The transition map for `s ≤ s` is the identity (on elements). -/
theorem tr_refl_apply (s N : ℕ) (x : C.D s N) : C.tr (le_refl s) N x = x := by
  rw [C.tr_refl]
  rfl

/-- The short complex `E¹_{p+1,q} → E¹_{p,q} → E¹_{p-1,q}` whose homology is `E²_{p,q}`. -/
noncomputable def E2cx (p q : ℕ) : ShortComplex (ModuleCat.{u} R) where
  X₁ := C.E1 (p + 1) q
  X₂ := C.E1 p q
  X₃ := C.E1 (p - 1) q
  f := C.d1 p q
  g := C.dOut p q
  zero := by
    cases p with
    | zero => simp [dOut]
    | succ p => exact C.d1_comp_d1 p q

/-- The `E²`-term. -/
noncomputable def E2 (p q : ℕ) : ModuleCat.{u} R := (C.E2cx p q).homology

/-- Elements in the image of `j` are cycles for the outgoing differential. -/
theorem dOut_j (p q : ℕ) (y : C.D (p + 1) (p + q)) : C.dOut p q (C.j p (p + q) y) = 0 := by
  cases p with
  | zero => rfl
  | succ p =>
    show C.d1 p q (C.j (p + 1) (p + 1 + q) y) = 0
    rw [d1_apply, C.k_j]
    simp

/-- The absolute filtration of `H_N`: the image of `H_N(F_m)`. -/
def Gs (N m : ℕ) : Submodule R (C.H N) := LinearMap.range (C.ι m N).hom

/-- Membership in the abutment filtration. -/
theorem mem_Gs {N m : ℕ} {x : C.H N} : x ∈ C.Gs N m ↔ ∃ y : C.D m N, C.ι m N y = x := Iff.rfl

/-- The abutment filtration is increasing. -/
theorem Gs_mono (N : ℕ) : Monotone (C.Gs N) := by
  intro s t h x hx
  obtain ⟨y, rfl⟩ := (C.mem_Gs).1 hx
  exact ⟨C.tr h N y, C.ι_tr_apply h N y⟩

end ExactCouple

namespace FilteredCouple

open ExactCouple

variable {R : Type u} [Ring R] (C : FilteredCouple R)

/-- The abutment filtration starts at `⊥`, since `F₀` is empty. -/
theorem Gs_zero (N : ℕ) : C.Gs N 0 = ⊥ := by
  ext x
  simp only [mem_Gs, Submodule.mem_bot]
  constructor
  · rintro ⟨y, rfl⟩
    rw [C.D_zero N y]; simp
  · rintro rfl
    exact ⟨0, by simp⟩

/-- The abutment filtration of `H_N` is exhausted at the step `N + 1`. -/
theorem Gs_succ_self (N : ℕ) : C.Gs N (N + 1) = ⊤ := by
  ext x
  simp only [mem_Gs, Submodule.mem_top, iff_true]
  exact C.ι_surj N (N + 1) le_rfl x

/-- **(A) Abutment.** For `N = p + q`, the graded piece `Gs N (p+1) / Gs N p` of the abutment
filtration of `H_N` is a subquotient of `E²_{p,q}`. -/
theorem abutment (p q : ℕ) :
    IsSubquotient (subquot (C.Gs (p + q) p) (C.Gs (p + q) (p + 1))) (C.E2 p q) := by
  refine IsSubquotient.of_piece_homology (C.E2cx p q) (U := C.Gs (p + q) p)
    (W := C.Gs (p + q) (p + 1)) (C.j p (p + q)).hom (C.ι (p + 1) (p + q)).hom
    (fun v => C.dOut_j p q v) (fun v => ⟨v, rfl⟩) (fun w hw => ?_) (fun v hv => ?_)
  · obtain ⟨x, rfl⟩ := hw
    exact ⟨x, by simp⟩
  · obtain ⟨w', hw'⟩ : ∃ w : C.E (p + 1) (p + 1 + q), C.d1 p q w = C.j p (p + q) v := hv
    have h1 : C.j p (p + q) v = C.j p (p + q)
        (C.k (p + 1) (p + 1 + q) (p + q) (by omega) w') := by
      rw [← C.d1_apply]
      exact hw'.symm
    have h2 : C.j p (p + q) (v - C.k (p + 1) (p + 1 + q) (p + q) (by omega) w') = 0 := by
      rw [map_sub, h1, sub_self]
    obtain ⟨y, hy⟩ := C.exact_j p (p + q) _ h2
    have h3 : C.ι (p + 1) (p + q) (C.k (p + 1) (p + 1 + q) (p + q) (by omega) w') = 0 := by
      rw [← C.ι_tr_apply (Nat.le_succ (p + 1)) (p + q), C.tr_k]
      simp
    refine ⟨y, ?_⟩
    have h4 : v = C.k (p + 1) (p + 1 + q) (p + q) (by omega) w' +
        C.tr (Nat.le_succ p) (p + q) y := by
      rw [hy]; abel
    show C.ι p (p + q) y = C.ι (p + 1) (p + q) v
    rw [h4, map_add, h3, zero_add, ι_tr_apply]

/-! ### The fibre edge -/

/-- The map `j : H_N(F₁) → H_N(F₁, F₀)` is injective, since `H_N(F₀) = 0`. -/
theorem j_zero_inj (N : ℕ) (x : C.D 1 N) (hx : C.j 0 N x = 0) : x = 0 := by
  obtain ⟨y, hy⟩ := C.exact_j 0 N x hx
  rw [← hy, C.D_zero N y, map_zero]

/-- The map `j : H_N(F₁) → H_N(F₁, F₀)` is surjective. -/
theorem j_zero_surj (N : ℕ) (w : C.E 0 N) : ∃ y : C.D 1 N, C.j 0 N y = w := by
  cases N with
  | zero => exact C.j_surj 0 w
  | succ M =>
    apply C.exact_k 0 (M + 1) M rfl w
    exact C.D_zero M _

/-- For `p = 0` the map `j : H_N(F₁) → H_N(F₁, F₀)` is an isomorphism. -/
noncomputable def jEquiv (N : ℕ) : C.D 1 N ≃ₗ[R] C.E 0 N :=
  LinearEquiv.ofBijective (C.j 0 N).hom
    ⟨(injective_iff_map_eq_zero _).2 fun x hx => C.j_zero_inj N x hx,
      fun w => C.j_zero_surj N w⟩

/-- `jEquiv` is given by `j`. -/
@[simp] theorem jEquiv_apply (N : ℕ) (x : C.D 1 N) : C.jEquiv N x = C.j 0 N x := rfl

/-- `jEquiv.symm` is a left inverse of `j`. -/
theorem jEquiv_symm_j (N : ℕ) (x : C.D 1 N) : (C.jEquiv N).symm (C.j 0 N x) = x :=
  (C.jEquiv N).symm_apply_apply x

/-- `jEquiv.symm` is a right inverse of `j`. -/
theorem j_jEquiv_symm (N : ℕ) (w : C.E 0 N) : C.j 0 N ((C.jEquiv N).symm w) = w :=
  (C.jEquiv N).apply_symm_apply w

/-- For `p = 0` the outgoing differential is zero: every element is a cycle. -/
theorem g_E2cx_zero (q : ℕ) (z : (C.E2cx 0 q).X₂) : (C.E2cx 0 q).g z = 0 := rfl

/-- The map from the cycles of `E¹_{0,q}` (all of `E¹_{0,q}`) to `H_q(F₂)`. -/
noncomputable def fibLiftCycles (q : ℕ) :
    ↥(LinearMap.ker (C.E2cx 0 q).g.hom) →ₗ[R] C.D 2 (0 + q) :=
  (C.tr (Nat.le_succ 1) (0 + q)).hom ∘ₗ (C.jEquiv (0 + q)).symm.toLinearMap ∘ₗ
    (LinearMap.ker (C.E2cx 0 q).g.hom).subtype

/-- `fibLiftCycles` kills the boundaries. -/
theorem fibLiftCycles_boundary (q : ℕ) (y : C.E1 (0 + 1) q)
    (hy : (C.E2cx 0 q).g ((C.E2cx 0 q).f y) = 0) :
    C.fibLiftCycles q ⟨(C.E2cx 0 q).f y, hy⟩ = 0 := by
  show C.tr (Nat.le_succ 1) (0 + q) ((C.jEquiv (0 + q)).symm (C.d1 0 q y)) = 0
  rw [d1_apply, jEquiv_symm_j]
  exact C.tr_k 1 (0 + 1 + q) (0 + q) (by omega) y

/-- The map `E²_{0,q} → H_q(F₂)` induced by `H_q(F₁) → H_q(F₂)`; it is injective. -/
noncomputable def fibLift (q : ℕ) : C.E2 0 q ⟶ C.D 2 (0 + q) :=
  homologyDesc (C.E2cx 0 q) (C.fibLiftCycles q) (C.fibLiftCycles_boundary q)

/-- `fibLift` on the class of `j x`. -/
theorem fibLift_cycleClass (q : ℕ) (x : C.D 1 (0 + q)) :
    C.fibLift q (cycleClass (C.E2cx 0 q) ⟨C.j 0 (0 + q) x, C.g_E2cx_zero q _⟩) =
      C.tr (Nat.le_succ 1) (0 + q) x := by
  refine (homologyDesc_cycleClass (C.E2cx 0 q) (C.fibLiftCycles q)
    (C.fibLiftCycles_boundary q) ⟨C.j 0 (0 + q) x, C.g_E2cx_zero q _⟩).trans ?_
  show C.tr (Nat.le_succ 1) (0 + q) ((C.jEquiv (0 + q)).symm (C.j 0 (0 + q) x)) = _
  rw [jEquiv_symm_j]

/-- Every class in `E²_{0,q}` is the class of some `j x`. -/
theorem exists_cycleClass_eq (q : ℕ) (e : C.E2 0 q) :
    ∃ x : C.D 1 (0 + q),
      e = cycleClass (C.E2cx 0 q) ⟨C.j 0 (0 + q) x, C.g_E2cx_zero q _⟩ := by
  obtain ⟨z, rfl⟩ := cycleClass_surjective (C.E2cx 0 q) e
  refine ⟨(C.jEquiv (0 + q)).symm z.1, ?_⟩
  congr 1
  exact Subtype.ext (C.j_jEquiv_symm (0 + q) z.1).symm

/-- `fibLift` is injective. -/
theorem fibLift_injective (q : ℕ) : Function.Injective (C.fibLift q).hom := by
  refine (injective_iff_map_eq_zero _).2 fun e he => ?_
  obtain ⟨x, rfl⟩ := C.exists_cycleClass_eq q e
  have h2 : C.tr (Nat.le_succ 1) (0 + q) x = 0 := by
    rw [← C.fibLift_cycleClass q x]; exact he
  obtain ⟨w, hw⟩ := C.exact_tr 1 (0 + 1 + q) (0 + q) (by omega) x h2
  refine (cycleClass_eq_zero_iff (C.E2cx 0 q) _).2 ⟨w, ?_⟩
  show C.d1 0 q w = C.j 0 (0 + q) x
  rw [d1_apply, hw]

/-- `fibLift`, read in an equal total degree `M`. -/
noncomputable def fibLiftAt (q M : ℕ) (hM : 0 + q = M) : C.E2 0 q ⟶ C.D 2 M := by
  subst hM; exact C.fibLift q

/-- The filtration of `E²_{0,q}`: `K_m = ker (E²_{0,q} → H_q(F₂) → H_q(F_{m+2}))`. -/
noncomputable def Kfib (q m : ℕ) : Submodule R (C.E2 0 q) :=
  LinearMap.ker ((C.tr (Nat.le_add_left 2 m) (0 + q)).hom ∘ₗ (C.fibLift q).hom)

/-- Description of `Kfib` through `fibLiftAt`, in any total degree `M` equal to `0 + q`. -/
theorem mem_Kfib_iff (q m M : ℕ) (hM : 0 + q = M) (e : C.E2 0 q) :
    e ∈ C.Kfib q m ↔ C.tr (Nat.le_add_left 2 m) M (C.fibLiftAt q M hM e) = 0 := by
  subst hM
  exact Iff.rfl

/-- The image of `fibLiftAt` lies in the image of `H_q(F₁)`. -/
theorem exists_fibLiftAt_eq (q M : ℕ) (hM : 0 + q = M) (e : C.E2 0 q) :
    ∃ x : C.D 1 M, C.fibLiftAt q M hM e = C.tr (Nat.le_succ 1) M x := by
  subst hM
  obtain ⟨x, rfl⟩ := C.exists_cycleClass_eq q e
  exact ⟨x, C.fibLift_cycleClass q x⟩

/-- The first step of the filtration is zero, by injectivity of `fibLift`. -/
theorem Kfib_zero (q : ℕ) : C.Kfib q 0 = ⊥ := by
  ext e
  rw [Submodule.mem_bot]
  constructor
  · intro he
    have h1 : C.tr (Nat.le_add_left 2 0) (0 + q) (C.fibLift q e) = 0 := he
    rw [show C.tr (Nat.le_add_left 2 0) (0 + q) (C.fibLift q e) =
      C.tr (le_refl 2) (0 + q) (C.fibLift q e) from rfl, C.tr_refl_apply] at h1
    exact C.fibLift_injective q (h1.trans (map_zero _).symm)
  · rintro rfl
    exact map_zero _

/-- The filtration `Kfib` is increasing. -/
theorem Kfib_mono (q : ℕ) : Monotone (C.Kfib q) := by
  intro m m' hmm' e he
  have h1 : C.tr (Nat.le_add_left 2 m) (0 + q) (C.fibLift q e) = 0 := he
  show C.tr (Nat.le_add_left 2 m') (0 + q) (C.fibLift q e) = 0
  have h2 : C.tr (Nat.le_add_left 2 m') (0 + q) (C.fibLift q e) =
      C.tr (by omega : m + 2 ≤ m' + 2) (0 + q)
        (C.tr (Nat.le_add_left 2 m) (0 + q) (C.fibLift q e)) := by
    rw [C.tr_tr_apply]
  rw [h2, h1, map_zero]

/-- **The edge map** `E²_{0,q} → H_q(X)`, induced by `H_q(F₁) → H_q(X)`. -/
noncomputable def edgeFib (q : ℕ) : C.E2 0 q ⟶ C.H q :=
  C.fibLift q ≫ C.ι 2 (0 + q) ≫ eqToHom (congrArg C.H (Nat.zero_add q))

/-- `edgeFib` and `ι ∘ fibLift` have the same kernel. -/
theorem edgeFib_apply_eq_zero_iff (q : ℕ) (e : C.E2 0 q) :
    C.edgeFib q e = 0 ↔ C.ι 2 (0 + q) (C.fibLift q e) = 0 := by
  have key : ∀ (a b : ℕ) (h : a = b) (x : C.H a),
      (eqToHom (congrArg C.H h) : C.H a ⟶ C.H b) x = 0 ↔ x = 0 := by
    intro a b h x
    subst h
    simp
  exact key _ _ (Nat.zero_add q) _

/-- The last step of the filtration is the kernel of `edgeFib`. -/
theorem Kfib_top (q : ℕ) : C.Kfib q q = LinearMap.ker (C.edgeFib q).hom := by
  ext e
  rw [LinearMap.mem_ker]
  show _ ↔ C.edgeFib q e = 0
  rw [edgeFib_apply_eq_zero_iff]
  have h1 : C.ι 2 (0 + q) (C.fibLift q e) =
      C.ι (q + 2) (0 + q) (C.tr (Nat.le_add_left 2 q) (0 + q) (C.fibLift q e)) := by
    rw [C.ι_tr_apply]
  rw [h1]
  constructor
  · intro he
    have h2 : C.tr (Nat.le_add_left 2 q) (0 + q) (C.fibLift q e) = 0 := he
    rw [h2, map_zero]
  · intro he
    exact C.ι_inj (0 + q) (q + 2) (by omega) _ he

end FilteredCouple

/-- The pullback `{(a, b) | f a = g b}` of two linear maps, as a submodule of `A × B`. -/
def pbSub {A B Z : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup Z] [Module R Z] (f : A →ₗ[R] Z) (g : B →ₗ[R] Z) : Submodule R (A × B) :=
  LinearMap.ker (f.comp (LinearMap.fst R A B) - g.comp (LinearMap.snd R A B))

/-- Membership in the pullback submodule. -/
theorem mem_pbSub {A B Z : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup Z] [Module R Z] (f : A →ₗ[R] Z) (g : B →ₗ[R] Z) (a : A) (b : B) :
    (a, b) ∈ pbSub f g ↔ f a = g b := by
  simp [pbSub, sub_eq_zero]

namespace FilteredCouple

open ExactCouple

variable {R : Type u} [Ring R] (C : FilteredCouple R)

/-- **(B) Fibre edge, graded pieces.** For `m + 2 + s = q + 1`, the piece
`K_{m+1} / K_m` of the filtration of `ker (edgeFib q)` is a subquotient of `E²_{m+2, s}`. -/
theorem fibreEdge_piece (q m s : ℕ) (hs : m + 2 + s = q + 1) :
    IsSubquotient (subquot (C.Kfib q m) (C.Kfib q (m + 1))) (C.E2 (m + 2) s) := by
  have hM : 0 + q = m + 1 + s := by omega
  have hMN : m + 1 + s + 1 = m + 2 + s := by omega
  let kk : C.E (m + 2) (m + 2 + s) →ₗ[R] C.D (m + 2) (m + 1 + s) :=
    (C.k (m + 2) (m + 2 + s) (m + 1 + s) hMN).hom
  let bb : C.E2 0 q →ₗ[R] C.D (m + 2) (m + 1 + s) :=
    (C.tr (Nat.le_add_left 2 m) (m + 1 + s)).hom ∘ₗ (C.fibLiftAt q (m + 1 + s) hM).hom
  refine IsSubquotient.of_piece_homology (C.E2cx (m + 2) s) (U := C.Kfib q m)
    (W := C.Kfib q (m + 1)) (V := ↥(pbSub kk bb))
    ((LinearMap.fst R (C.E (m + 2) (m + 2 + s)) (C.E2 0 q)).comp (pbSub kk bb).subtype)
    ((LinearMap.snd R (C.E (m + 2) (m + 2 + s)) (C.E2 0 q)).comp (pbSub kk bb).subtype)
    ?_ ?_ ?_ ?_
  · rintro ⟨⟨w, e⟩, hv⟩
    rw [mem_pbSub] at hv
    obtain ⟨x, hx⟩ := C.exists_fibLiftAt_eq q (m + 1 + s) hM e
    show C.d1 (m + 1) s w = 0
    have h1 : C.d1 (m + 1) s w = C.j (m + 1) (m + 1 + s) (kk w) := rfl
    have h2 : bb e = C.tr (Nat.le_succ (m + 1)) (m + 1 + s)
        (C.tr (by omega : 1 ≤ m + 1) (m + 1 + s) x) := by
      show C.tr (Nat.le_add_left 2 m) (m + 1 + s) (C.fibLiftAt q (m + 1 + s) hM e) = _
      rw [hx, C.tr_tr_apply, C.tr_tr_apply]
    rw [h1, hv, h2]
    exact C.j_tr (m + 1) (m + 1 + s) _
  · rintro ⟨⟨w, e⟩, hv⟩
    rw [mem_pbSub] at hv
    show e ∈ C.Kfib q (m + 1)
    rw [C.mem_Kfib_iff q (m + 1) (m + 1 + s) hM e]
    have h3 : C.tr (Nat.le_succ (m + 2)) (m + 1 + s)
        (C.k (m + 2) (m + 2 + s) (m + 1 + s) hMN w) = 0 := C.tr_k _ _ _ _ w
    have h4 : C.tr (Nat.le_add_left 2 (m + 1)) (m + 1 + s) (C.fibLiftAt q (m + 1 + s) hM e) =
        C.tr (Nat.le_succ (m + 2)) (m + 1 + s) (bb e) := by
      show _ = C.tr _ _ (C.tr _ _ (C.fibLiftAt q (m + 1 + s) hM e))
      rw [C.tr_tr_apply]
    rw [h4, ← hv]
    exact h3
  · intro e he
    rw [C.mem_Kfib_iff q (m + 1) (m + 1 + s) hM e] at he
    have h5 : C.tr (Nat.le_succ (m + 2)) (m + 1 + s) (bb e) = 0 := by
      have : C.tr (Nat.le_succ (m + 2)) (m + 1 + s) (bb e) =
          C.tr (Nat.le_add_left 2 (m + 1)) (m + 1 + s) (C.fibLiftAt q (m + 1 + s) hM e) := by
        show C.tr _ _ (C.tr _ _ (C.fibLiftAt q (m + 1 + s) hM e)) = _
        rw [C.tr_tr_apply]
      rw [this]
      exact he
    obtain ⟨w, hw⟩ := C.exact_tr (m + 2) (m + 2 + s) (m + 1 + s) hMN (bb e) h5
    refine ⟨⟨(w, e), (mem_pbSub _ _ _ _).2 hw⟩, ?_⟩
    show e - e ∈ C.Kfib q m
    rw [sub_self]
    exact Submodule.zero_mem _
  · rintro ⟨⟨w, e⟩, hv⟩ hr
    rw [mem_pbSub] at hv
    obtain ⟨w', hw''⟩ : ∃ w' : C.E1 (m + 2 + 1) s, C.d1 (m + 2) s w' = w := hr
    show e ∈ C.Kfib q m
    rw [C.mem_Kfib_iff q m (m + 1 + s) hM e]
    have h6 : kk w = 0 := by
      rw [← hw'']
      show (C.k (m + 2) (m + 2 + s) (m + 1 + s) hMN) (C.d1 (m + 2) s w') = 0
      rw [d1_apply]
      exact C.k_j _ _ _ _ _
    exact hv ▸ h6

end FilteredCouple

/-! ### The base edge -/

/-- Descent of a linear map along a surjection (killing the kernel). -/
noncomputable def liftOfSurjective {D H M : Type*} [AddCommGroup D] [Module R D]
    [AddCommGroup H] [Module R H] [AddCommGroup M] [Module R M]
    (f : D →ₗ[R] H) (hf : Function.Surjective f) (α : D →ₗ[R] M) (h : ∀ x, f x = 0 → α x = 0) :
    H →ₗ[R] M :=
  (Submodule.liftQ (LinearMap.ker f) α (fun x hx => h x hx)).comp
    (LinearMap.quotKerEquivOfSurjective f hf).symm.toLinearMap

/-- `liftOfSurjective f hf α h` is the factorisation of `α` through `f`. -/
theorem liftOfSurjective_apply {D H M : Type*} [AddCommGroup D] [Module R D]
    [AddCommGroup H] [Module R H] [AddCommGroup M] [Module R M]
    (f : D →ₗ[R] H) (hf : Function.Surjective f) (α : D →ₗ[R] M) (h : ∀ x, f x = 0 → α x = 0)
    (x : D) : liftOfSurjective f hf α h (f x) = α x := by
  have : (LinearMap.quotKerEquivOfSurjective f hf).symm (f x) = Submodule.Quotient.mk x := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  show (Submodule.liftQ (LinearMap.ker f) α (fun x hx => h x hx))
    ((LinearMap.quotKerEquivOfSurjective f hf).symm (f x)) = α x
  rw [this]
  rfl

namespace FilteredCouple

open ExactCouple

variable {R : Type u} [Ring R] (C : FilteredCouple R)

/-- `x ↦ [j x] ∈ E²_{p,0}` for `x ∈ H_p(F_{p+1})`. -/
noncomputable def edgeBaseAux (p : ℕ) : C.D (p + 1) p →ₗ[R] C.E2 p 0 :=
  cycleClass (C.E2cx p 0) ∘ₗ
    (C.j p (p + 0)).hom.codRestrict (LinearMap.ker (C.E2cx p 0).g.hom)
      (fun x => LinearMap.mem_ker.2 (C.dOut_j p 0 x))

/-- `edgeBaseAux x` vanishes iff `j x` is a `d¹`-boundary. -/
theorem edgeBaseAux_eq_zero_iff (p : ℕ) (x : C.D (p + 1) p) :
    C.edgeBaseAux p x = 0 ↔ ∃ w : C.E (p + 1) (p + 1 + 0),
      C.d1 p 0 w = C.j p (p + 0) x :=
  cycleClass_eq_zero_iff (C.E2cx p 0) ⟨C.j p (p + 0) x, LinearMap.mem_ker.2 (C.dOut_j p 0 x)⟩

/-- `edgeBaseAux` kills the kernel of `H_p(F_{p+1}) → H_p(X)`. -/
theorem edgeBaseAux_kernel (p : ℕ) (x : C.D (p + 1) p) (hx : C.ι (p + 1) p x = 0) :
    C.edgeBaseAux p x = 0 := by
  have h1 : C.tr (Nat.le_succ (p + 1)) p x = 0 := by
    refine C.ι_inj p (p + 1 + 1) (by omega) _ ?_
    rw [C.ι_tr_apply]
    exact hx
  obtain ⟨w, hw⟩ := C.exact_tr (p + 1) (p + 1 + 0) p (by omega) x h1
  rw [edgeBaseAux_eq_zero_iff]
  refine ⟨w, ?_⟩
  rw [d1_apply]
  exact congrArg (fun y => C.j p (p + 0) y) hw

/-- **The base edge map** `H_p(X) → E²_{p,0}`; its kernel is the image of `H_p(F_p)`. -/
noncomputable def edgeBase (p : ℕ) : C.H p ⟶ C.E2 p 0 :=
  ModuleCat.ofHom (liftOfSurjective (C.ι (p + 1) p).hom
    (fun x => by obtain ⟨y, hy⟩ := C.ι_surj p (p + 1) le_rfl x; exact ⟨y, hy⟩)
    (C.edgeBaseAux p) (C.edgeBaseAux_kernel p))

/-- `edgeBase` is induced by `edgeBaseAux` through `H_p(F_{p+1}) ↠ H_p(X)`. -/
theorem edgeBase_apply (p : ℕ) (x : C.D (p + 1) p) :
    C.edgeBase p (C.ι (p + 1) p x) = C.edgeBaseAux p x :=
  liftOfSurjective_apply _ _ _ _ x

/-- The kernel of `edgeBase p` is the image of `H_p(F_p) → H_p(X)`. -/
theorem ker_edgeBase (p : ℕ) : LinearMap.ker (C.edgeBase p).hom = C.Gs p p := by
  ext h
  rw [LinearMap.mem_ker, mem_Gs]
  obtain ⟨x, rfl⟩ := C.ι_surj p (p + 1) le_rfl h
  show C.edgeBase p (C.ι (p + 1) p x) = 0 ↔ _
  rw [edgeBase_apply]
  constructor
  · intro hx
    obtain ⟨w, hw⟩ := (edgeBaseAux_eq_zero_iff C p x).1 hx
    have hk : C.j p (p + 0) (x - C.k (p + 1) (p + 1 + 0) p (by omega) w) = 0 := by
      rw [map_sub, ← hw, d1_apply]
      exact sub_self _
    obtain ⟨y, hy⟩ := C.exact_j p p _ hk
    refine ⟨y, ?_⟩
    have h2 : C.ι (p + 1) p (C.k (p + 1) (p + 1 + 0) p (by omega) w) = 0 := by
      rw [← C.ι_tr_apply (Nat.le_succ (p + 1)) p, C.tr_k]
      simp
    have h3 : x = C.k (p + 1) (p + 1 + 0) p (by omega) w + C.tr (Nat.le_succ p) p y := by
      rw [hy]; abel
    rw [h3, map_add, h2, zero_add, ι_tr_apply]
  · rintro ⟨y, hy⟩
    have h4 : C.ι (p + 1) p (x - C.tr (Nat.le_succ p) p y) = 0 := by
      rw [map_sub, ι_tr_apply, hy, sub_self]
    have h5 := C.edgeBaseAux_kernel p _ h4
    have h6 : C.edgeBaseAux p (C.tr (Nat.le_succ p) p y) = 0 := by
      rw [edgeBaseAux_eq_zero_iff]
      refine ⟨0, ?_⟩
      rw [map_zero]
      exact (C.j_tr p p y).symm
    have : x = (x - C.tr (Nat.le_succ p) p y) + C.tr (Nat.le_succ p) p y := by abel
    rw [this, map_add, h5, h6, add_zero]

/-- The map from the cycles of `E¹_{P+1,0}` to `H_P(F_{P+1})` given by the connecting map. -/
noncomputable def kappaCycles (P : ℕ) :
    ↥(LinearMap.ker (C.E2cx (P + 1) 0).g.hom) →ₗ[R] C.D (P + 1) P :=
  (C.k (P + 1) (P + 1 + 0) P (by omega)).hom ∘ₗ
    (LinearMap.ker (C.E2cx (P + 1) 0).g.hom).subtype

/-- `kappaCycles` kills the boundaries. -/
theorem kappaCycles_boundary (P : ℕ) (y : C.E1 (P + 1 + 1) 0)
    (hy : (C.E2cx (P + 1) 0).g ((C.E2cx (P + 1) 0).f y) = 0) :
    C.kappaCycles P ⟨(C.E2cx (P + 1) 0).f y, hy⟩ = 0 := by
  show C.k (P + 1) (P + 1 + 0) P (by omega) (C.d1 (P + 1) 0 y) = 0
  rw [d1_apply]
  exact C.k_j _ _ _ _ _

/-- The map `κ : E²_{P+1,0} → H_P(F_{P+1})` (the "transgression" before passing to `E^∞`). -/
noncomputable def kappa (P : ℕ) : C.E2 (P + 1) 0 ⟶ C.D (P + 1) P :=
  homologyDesc (C.E2cx (P + 1) 0) (C.kappaCycles P) (C.kappaCycles_boundary P)

/-- `κ` on the class of a cycle `z` is the connecting map applied to `z`. -/
theorem kappa_cycleClass (P : ℕ) (z : ↥(LinearMap.ker (C.E2cx (P + 1) 0).g.hom)) :
    C.kappa P (cycleClass (C.E2cx (P + 1) 0) z) =
      C.k (P + 1) (P + 1 + 0) P (by omega) z.1 :=
  homologyDesc_cycleClass (C.E2cx (P + 1) 0) (C.kappaCycles P) (C.kappaCycles_boundary P) z

/-- The image of `edgeBase (P + 1)` is the kernel of `κ`. -/
theorem range_edgeBase_succ (P : ℕ) :
    LinearMap.range (C.edgeBase (P + 1)).hom = LinearMap.ker (C.kappa P).hom := by
  ext e
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨h, rfl⟩
    obtain ⟨x, rfl⟩ := C.ι_surj (P + 1) (P + 1 + 1) le_rfl h
    show C.kappa P (C.edgeBase (P + 1) (C.ι (P + 1 + 1) (P + 1) x)) = 0
    rw [edgeBase_apply]
    refine (C.kappa_cycleClass P ⟨C.j (P + 1) (P + 1 + 0) x, _⟩).trans ?_
    exact C.k_j _ _ _ _ _
  · intro he
    obtain ⟨z, rfl⟩ := cycleClass_surjective (C.E2cx (P + 1) 0) e
    have hz : C.k (P + 1) (P + 1 + 0) P (by omega) z.1 = 0 := by
      rw [← C.kappa_cycleClass P z]; exact he
    obtain ⟨y, hy⟩ := C.exact_k (P + 1) (P + 1 + 0) P (by omega) z.1 hz
    refine ⟨C.ι (P + 1 + 1) (P + 1) y, ?_⟩
    show C.edgeBase (P + 1) (C.ι (P + 1 + 1) (P + 1) y) = _
    rw [edgeBase_apply]
    show cycleClass (C.E2cx (P + 1) 0) ⟨C.j (P + 1) (P + 1 + 0) y, _⟩ = _
    congr 1
    exact Subtype.ext hy

/-- `edgeBase 0` is surjective. -/
theorem range_edgeBase_zero : LinearMap.range (C.edgeBase 0).hom = ⊤ := by
  rw [eq_top_iff]
  rintro e -
  obtain ⟨z, rfl⟩ := cycleClass_surjective (C.E2cx 0 0) e
  obtain ⟨y, hy⟩ := C.j_surj 0 z.1
  refine ⟨C.ι (0 + 1) 0 y, ?_⟩
  show C.edgeBase 0 (C.ι (0 + 1) 0 y) = _
  rw [edgeBase_apply]
  show cycleClass (C.E2cx 0 0) ⟨C.j 0 (0 + 0) y, _⟩ = _
  congr 1
  exact Subtype.ext hy

/-- The map `D t P → D (P+1) P` (zero if `t > P + 1`). -/
noncomputable def trTo (P t : ℕ) : C.D t P →ₗ[R] C.D (P + 1) P :=
  if h : t ≤ P + 1 then (C.tr h P).hom else 0

/-- `trTo` is the transition map when `t ≤ P + 1`. -/
theorem trTo_apply (P t : ℕ) (h : t ≤ P + 1) (y : C.D t P) : C.trTo P t y = C.tr h P y := by
  simp [trTo, h]

/-- The filtration of `E²_{P+1,0}` by preimages of the images of `H_P(F_t) → H_P(F_{P+1})`. -/
noncomputable def Qfil (P t : ℕ) : Submodule R (C.E2 (P + 1) 0) :=
  (LinearMap.range (C.trTo P t)).comap (C.kappa P).hom

/-- Membership in `Qfil`. -/
theorem mem_Qfil (P t : ℕ) (e : C.E2 (P + 1) 0) :
    e ∈ C.Qfil P t ↔ ∃ y : C.D t P, C.trTo P t y = C.kappa P e := Iff.rfl

/-- `Q₀` is the kernel of `κ`, i.e. the image of `edgeBase`. -/
theorem Qfil_zero (P : ℕ) : C.Qfil P 0 = LinearMap.ker (C.kappa P).hom := by
  ext e
  rw [mem_Qfil, LinearMap.mem_ker]
  constructor
  · rintro ⟨y, hy⟩
    rw [← hy, C.D_zero P y, map_zero]
  · intro he
    exact ⟨0, by rw [map_zero]; exact he.symm⟩

/-- `Q_P` is everything. -/
theorem Qfil_self (P : ℕ) : C.Qfil P P = ⊤ := by
  rw [eq_top_iff]
  rintro e -
  obtain ⟨z, rfl⟩ := cycleClass_surjective (C.E2cx (P + 1) 0) e
  refine (C.mem_Qfil P P (cycleClass (C.E2cx (P + 1) 0) z)).2 ?_
  have hz : C.j P (P + 0) (C.k (P + 1) (P + 1 + 0) P (by omega) z.1) = 0 := by
    have := z.2
    rw [LinearMap.mem_ker] at this
    exact this
  obtain ⟨y, hy⟩ := C.exact_j P P _ hz
  refine ⟨y, ?_⟩
  rw [C.trTo_apply P P (Nat.le_succ P), kappa_cycleClass]
  exact hy

/-- `Qfil P` is increasing for `a ≤ P`. -/
theorem Qfil_mono (P a : ℕ) (ha : a ≤ P) : C.Qfil P a ≤ C.Qfil P (a + 1) := by
  intro e he
  obtain ⟨y, hy⟩ := (C.mem_Qfil P a e).1 he
  refine (C.mem_Qfil P (a + 1) e).2 ⟨C.tr (Nat.le_succ a) P y, ?_⟩
  rw [C.trTo_apply P (a + 1) (by omega), tr_tr_apply, ← hy, C.trTo_apply P a (by omega)]

/-- **(C) Base edge, graded pieces.** For `b ≥ 1`, the piece `Q_{a+1} / Q_a` of the filtration of
`E²_{a+b+1,0}` is a subquotient of `E²_{a,b}`. -/
theorem baseEdge_piece (a b : ℕ) (hb : 1 ≤ b) :
    IsSubquotient (subquot (C.Qfil (a + b) a) (C.Qfil (a + b) (a + 1))) (C.E2 a b) := by
  let kap : C.E2 (a + b + 1) 0 →ₗ[R] C.D (a + b + 1) (a + b) := (C.kappa (a + b)).hom
  let tt : C.D (a + 1) (a + b) →ₗ[R] C.D (a + b + 1) (a + b) := C.trTo (a + b) (a + 1)
  refine IsSubquotient.of_piece_homology (C.E2cx a b) (U := C.Qfil (a + b) a)
    (W := C.Qfil (a + b) (a + 1)) (V := ↥(pbSub kap tt))
    ((C.j a (a + b)).hom.comp
      ((LinearMap.snd R (C.E2 (a + b + 1) 0) (C.D (a + 1) (a + b))).comp
        (pbSub kap tt).subtype))
    ((LinearMap.fst R (C.E2 (a + b + 1) 0) (C.D (a + 1) (a + b))).comp (pbSub kap tt).subtype)
    ?_ ?_ ?_ ?_
  · rintro ⟨⟨e, y⟩, hv⟩
    exact C.dOut_j a b y
  · rintro ⟨⟨e, y⟩, hv⟩
    rw [mem_pbSub] at hv
    exact (C.mem_Qfil (a + b) (a + 1) e).2 ⟨y, hv.symm⟩
  · intro e he
    obtain ⟨y, hy⟩ := (C.mem_Qfil (a + b) (a + 1) e).1 he
    refine ⟨⟨(e, y), (mem_pbSub kap tt e y).2 hy.symm⟩, ?_⟩
    show e - e ∈ C.Qfil (a + b) a
    rw [sub_self]
    exact Submodule.zero_mem _
  · rintro ⟨⟨e, y⟩, hv⟩ hr
    rw [mem_pbSub] at hv
    obtain ⟨w', hw'⟩ : ∃ w' : C.E1 (a + 1) b, C.d1 a b w' = C.j a (a + b) y := hr
    show e ∈ C.Qfil (a + b) a
    have h1 : C.j a (a + b) (y - C.k (a + 1) (a + 1 + b) (a + b) (by omega) w') = 0 := by
      rw [map_sub, ← hw', d1_apply]
      exact sub_self _
    obtain ⟨y', hy'⟩ := C.exact_j a (a + b) _ h1
    refine (C.mem_Qfil (a + b) a e).2 ⟨y', ?_⟩
    have h2 : C.kappa (a + b) e = C.tr (by omega : a + 1 ≤ a + b + 1) (a + b) y := by
      have h2' : C.kappa (a + b) e = C.trTo (a + b) (a + 1) y := hv
      rw [h2']
      exact C.trTo_apply (a + b) (a + 1) (by omega) y
    have h3 : y = C.k (a + 1) (a + 1 + b) (a + b) (by omega) w' +
        C.tr (Nat.le_succ a) (a + b) y' := by
      rw [hy']; abel
    have h4 : C.tr (by omega : a + 1 ≤ a + b + 1) (a + b)
        (C.k (a + 1) (a + 1 + b) (a + b) (by omega) w') = 0 := by
      have h4' : C.tr (by omega : a + 1 ≤ a + b + 1) (a + b)
          (C.k (a + 1) (a + 1 + b) (a + b) (by omega) w') =
          C.tr (by omega : a + 1 + 1 ≤ a + b + 1) (a + b)
            (C.tr (Nat.le_succ (a + 1)) (a + b)
              (C.k (a + 1) (a + 1 + b) (a + b) (by omega) w')) := by
        rw [C.tr_tr_apply]
      rw [h4', C.tr_k, map_zero]
    rw [C.trTo_apply (a + b) a (by omega), h2, h3, map_add, h4, zero_add, tr_tr_apply]

/-! ### Primed forms of the pieces (with the degree as a free variable) -/

/-- Variant of `abutment` with the total degree `N = p + q` as a free variable. -/
theorem abutment' (p q N : ℕ) (hN : p + q = N) :
    IsSubquotient (subquot (C.Gs N p) (C.Gs N (p + 1))) (C.E2 p q) := by
  subst hN
  exact C.abutment p q

/-- Variant of `baseEdge_piece` with the degree `n = a + b` as a free variable. -/
theorem baseEdge_piece' (a b n : ℕ) (hn : a + b = n) (hb : 1 ≤ b) :
    IsSubquotient (subquot (C.Qfil n a) (C.Qfil n (a + 1))) (C.E2 a b) := by
  subst hn
  exact C.baseEdge_piece a b hb

/-! ### Packaged corollaries for Serre classes -/

variable {P : ModuleCat.{u} R → Prop}

/-- **(A')** If all `E²_{p,N-p}` lie in a Serre class, so does `H_N`. -/
theorem serre_abutment (hP : IsSerreClass P) (N : ℕ)
    (h : ∀ p q, p + q = N → P (C.E2 p q)) : P (C.H N) := by
  have key : P (ModuleCat.of R ↥(C.Gs N (N + 1))) := by
    refine hP.of_filtration (C.Gs N) (N + 1) (fun r _ => C.Gs_mono N (Nat.le_succ r)) ?_ ?_
    · have : Subsingleton ↥(C.Gs N 0) := by rw [C.Gs_zero N]; infer_instance
      exact hP.of_subsingleton (h 0 N (by omega)) _
    · intro r hr
      obtain ⟨q, hq⟩ : ∃ q, r + q = N := ⟨N - r, by omega⟩
      exact hP.of_isSubquotient (C.abutment' r q N hq) (h r q hq)
  rw [C.Gs_succ_self N] at key
  exact hP.of_top key

/-- **(C')** If `H_p` and `E²_{p-r,r-1}` for `2 ≤ r ≤ p` lie in a Serre class, so does
`E²_{p,0}`. -/
theorem serre_baseEdge (hP : IsSerreClass P) (p : ℕ) (hH : P (C.H p))
    (h : ∀ a b, a + b + 1 = p → 1 ≤ b → P (C.E2 a b)) : P (C.E2 p 0) := by
  cases p with
  | zero =>
    refine hP.of_top ?_
    rw [← C.range_edgeBase_zero]
    exact hP.of_range (C.edgeBase 0).hom hH
  | succ n =>
    have key : P (ModuleCat.of R ↥(C.Qfil n n)) := by
      refine hP.of_filtration (C.Qfil n) n (fun r hr => C.Qfil_mono n r (by omega)) ?_ ?_
      · rw [C.Qfil_zero, ← C.range_edgeBase_succ]
        exact hP.of_range (C.edgeBase (n + 1)).hom hH
      · intro r hr
        exact hP.of_isSubquotient (C.baseEdge_piece' r (n - r) n (by omega) (by omega))
          (h r (n - r) (by omega) (by omega))
    rw [C.Qfil_self n] at key
    exact hP.of_top key

end FilteredCouple

/-! ### Dimension count for the base edge -/

namespace FilteredCouple

open ExactCouple

section dimension

variable {K : Type u} [DivisionRing K] (C : FilteredCouple K)

/-- Dimension count for the base edge: abstract version of `StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre.baseEdge_finrank`. -/
theorem baseEdge_finrank (p : ℕ) [FiniteDimensional K (C.H p)]
    (h : ∀ a b, a + b + 1 = p → 1 ≤ b → FiniteDimensional K (C.E2 a b)) :
    FiniteDimensional K (C.E2 p 0) ∧
      Module.finrank K (C.E2 p 0) ≤ Module.finrank K (C.H p) +
        ∑ r ∈ Finset.Icc 2 p, Module.finrank K (C.E2 (p - r) (r - 1)) := by
  cases p with
  | zero =>
    have hfd : FiniteDimensional K ↥(LinearMap.range (C.edgeBase 0).hom) := inferInstance
    have hfin := C.range_edgeBase_zero
    rw [hfin] at hfd
    have hfd' : FiniteDimensional K (C.E2 0 0) := Module.Finite.equiv Submodule.topEquiv
    refine ⟨hfd', ?_⟩
    have h1 := LinearMap.finrank_range_le (C.edgeBase 0).hom
    rw [hfin, finrank_top] at h1
    simpa using h1
  | succ n =>
    have h0 : FiniteDimensional K ↥(C.Qfil n 0) := by
      rw [C.Qfil_zero, ← C.range_edgeBase_succ]
      infer_instance
    have hpieces : ∀ r, r < n → FiniteDimensional K (subquot (C.Qfil n r) (C.Qfil n (r + 1))) := by
      intro r hr
      have : FiniteDimensional K (C.E2 r (n - r)) := h r (n - r) (by omega) (by omega)
      exact (C.baseEdge_piece' r (n - r) n (by omega) (by omega)).finiteDimensional
    obtain ⟨hfd, hle⟩ := finrank_filtration_le (C.Qfil n) n
      (fun r hr => C.Qfil_mono n r (by omega)) h0 hpieces
    rw [C.Qfil_self n] at hfd hle
    have hfd' : FiniteDimensional K (C.E2 (n + 1) 0) := Module.Finite.equiv Submodule.topEquiv
    refine ⟨hfd', ?_⟩
    rw [finrank_top] at hle
    have hA : Module.finrank K ↥(C.Qfil n 0) ≤ Module.finrank K (C.H (n + 1)) := by
      rw [C.Qfil_zero, ← C.range_edgeBase_succ]
      exact LinearMap.finrank_range_le _
    have hB : ∑ r ∈ Finset.range n, Module.finrank K (subquot (C.Qfil n r) (C.Qfil n (r + 1))) ≤
        ∑ r ∈ Finset.range n, Module.finrank K (C.E2 r (n - r)) := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hr' : r < n := Finset.mem_range.1 hr
      have : FiniteDimensional K (C.E2 r (n - r)) := h r (n - r) (by omega) (by omega)
      exact (C.baseEdge_piece' r (n - r) n (by omega) (by omega)).finrank_le
    have hsum : ∑ r ∈ Finset.range n, Module.finrank K (C.E2 r (n - r)) =
        ∑ r ∈ Finset.Icc 2 (n + 1), Module.finrank K (C.E2 (n + 1 - r) (r - 1)) := by
      refine Finset.sum_nbij' (fun r => n + 1 - r) (fun r => n + 1 - r) ?_ ?_ ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_range, Finset.mem_Icc] at hr ⊢
        omega
      · intro r hr
        simp only [Finset.mem_range, Finset.mem_Icc] at hr ⊢
        omega
      · intro r hr
        simp only [Finset.mem_range] at hr
        omega
      · intro r hr
        simp only [Finset.mem_Icc] at hr
        omega
      · intro r hr
        simp only [Finset.mem_range] at hr
        have e1 : n + 1 - (n + 1 - r) = r := by omega
        have e2 : n + 1 - r - 1 = n - r := by omega
        rw [e1, e2]
    omega

/-- Dimension count for the abutment: abstract version of
`StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre.abutment_finrank`. -/
theorem abutment_finrank (N : ℕ) (h : ∀ p q, p + q = N → FiniteDimensional K (C.E2 p q)) :
    FiniteDimensional K (C.H N) ∧ Module.finrank K (C.H N) ≤
      ∑ p ∈ Finset.range (N + 1), Module.finrank K (C.E2 p (N - p)) := by
  have h0 : FiniteDimensional K ↥(C.Gs N 0) := by
    rw [C.Gs_zero N]
    infer_instance
  have hpieces : ∀ r, r < N + 1 → FiniteDimensional K (subquot (C.Gs N r) (C.Gs N (r + 1))) := by
    intro r hr
    have : FiniteDimensional K (C.E2 r (N - r)) := h r (N - r) (by omega)
    exact (C.abutment' r (N - r) N (by omega)).finiteDimensional
  obtain ⟨hfd, hle⟩ := finrank_filtration_le (C.Gs N) (N + 1)
    (fun r _ => C.Gs_mono N (Nat.le_succ r)) h0 hpieces
  rw [C.Gs_succ_self N] at hfd hle
  have hfd' : FiniteDimensional K (C.H N) := Module.Finite.equiv Submodule.topEquiv
  refine ⟨hfd', ?_⟩
  rw [finrank_top] at hle
  have hA : Module.finrank K ↥(C.Gs N 0) = 0 := by
    rw [C.Gs_zero N]
    exact finrank_bot K _
  have hB : ∑ r ∈ Finset.range (N + 1),
      Module.finrank K (subquot (C.Gs N r) (C.Gs N (r + 1))) ≤
        ∑ r ∈ Finset.range (N + 1), Module.finrank K (C.E2 r (N - r)) := by
    refine Finset.sum_le_sum fun r hr => ?_
    have hr' : r < N + 1 := Finset.mem_range.1 hr
    have : FiniteDimensional K (C.E2 r (N - r)) := h r (N - r) (by omega)
    exact (C.abutment' r (N - r) N (by omega)).finrank_le
  omega

end dimension

end FilteredCouple

/-! ## IV. The exact couple of a filtered simplicial set -/

/-! ### Vanishing of relative homology -/

section Vanishing

variable (A : ModuleCat.{u} R)

/-- Relative homology of a pair vanishes in degree `n` if every `n`-simplex of the ambient
simplicial set lies in the subcomplex (i.e. `P.hom` is surjective on `n`-simplices). -/
theorem isZero_pair_homology_of_surjective (P : SSetPair.{u}) (n : ℕ)
    (h : Function.Surjective (P.hom.app (op ⦋n⦌))) : IsZero (P.homology A n) := by
  have : Epi ((SSet.chainComplexMap P.hom A).f n) := by
    refine ⟨fun {Z} g₁ g₂ hg => SSet.chainComplex_hom_ext fun y => ?_⟩
    obtain ⟨x, rfl⟩ := h y
    rw [← SSet.ι_chainComplexMap_f _ _ P.hom A x, Category.assoc, Category.assoc, hg]
  have hX : IsZero ((P.chainComplex A).X n) :=
    CokernelCofork.IsColimit.isZero_of_epi (P.isColimitCokernelCoforkChainComplexX A n)
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  exact HomologicalComplex.ExactAt.of_isZero hX

/-- The homology of the empty subcomplex vanishes. -/
theorem isZero_homology_of_eq_bot {X : SSet.{u}} {B : X.Subcomplex} (hB : B = ⊥) (n : ℕ) :
    IsZero ((B : SSet.{u}).homology A n) := by
  subst hB
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  exact HomologicalComplex.ExactAt.of_isZero
    ((HomologicalComplex.eval _ _ n).map_isZero (SSet.isZero_chainComplex _ A))

end Vanishing

/-! ### The couples `ExactCouple.ofSSet` and `FilteredCouple.ofSSet` -/

section Concrete

variable (A : ModuleCat.{u} R) {X : SSet.{u}} (fil : ℕ → X.Subcomplex) (hmono : Monotone fil)

/-- The pair of simplicial sets `fil p ≤ fil (p+1)`. -/
noncomputable abbrev stagePair (p : ℕ) : SSetPair.{u} :=
  SSetPair.of (SSet.Subcomplex.homOfLE (hmono (Nat.le_succ p)))

/-- The exact couple of an increasing family of subcomplexes
`D p N = H_N(fil p)`, `E p N = H_N(fil (p+1), fil p)`, `H N = H_N(X)`, with coefficients in
`A`. -/
noncomputable def ExactCouple.ofSSet : ExactCouple R where
  D p N := SSet.homology (fil p : SSet.{u}) A N
  E p N := (stagePair fil hmono p).homology A N
  H N := SSet.homology X A N
  tr h N := SSet.homologyMap (SSet.Subcomplex.homOfLE (hmono h)) A N
  j p N := (stagePair fil hmono p).homologyπ A N
  k p N M h := (stagePair fil hmono p).homologyδ A N M h
  ι p N := SSet.homologyMap (fil p).ι A N
  tr_refl s N := by
    rw [SSet.Subcomplex.homOfLE_refl]
    exact SSet.homologyMap_id _ _ _
  tr_comp h₁ h₂ N := by
    rw [← SSet.homologyMap_comp, SSet.Subcomplex.homOfLE_comp]
  tr_ι h N := by
    rw [← SSet.homologyMap_comp, SSet.Subcomplex.homOfLE_ι]
  j_tr p N y :=
    ShortComplex.moduleCat_zero_apply
      (ShortComplex.mk _ _ ((stagePair fil hmono p).homologyMap_hom_homologyπ A N)) y
  exact_j p N x hx :=
    (ShortComplex.moduleCat_exact_iff _).1 ((stagePair fil hmono p).homology_exact₂ A N) x hx
  k_j p N M h y :=
    ShortComplex.moduleCat_zero_apply
      (ShortComplex.mk _ _ ((stagePair fil hmono p).comp_homologyδ A N M h)) y
  exact_k p N M h w hw :=
    (ShortComplex.moduleCat_exact_iff _).1 ((stagePair fil hmono p).homology_exact₃ A N M h) w hw
  j_surj p w := by
    have : Epi ((stagePair fil hmono p).homologyπ A 0) := inferInstance
    exact (ModuleCat.epi_iff_surjective _).1 this w
  tr_k p N M h w :=
    ShortComplex.moduleCat_zero_apply
      (ShortComplex.mk _ _ ((stagePair fil hmono p).homologyδ_comp A N M h)) w
  exact_tr p N M h x hx :=
    (ShortComplex.moduleCat_exact_iff _).1 ((stagePair fil hmono p).homology_exact₁ A N M h) x hx

variable (hbot : fil 0 = ⊥) (hfil : ∀ N : ℕ, ∀ x : X _⦋N⦌, x ∈ (fil (N + 1)).obj (op ⦋N⦌))

/-- The filtered exact couple of a filtered simplicial set, assuming `fil 0 = ⊥` and that every
`N`-simplex of `X` lies in `fil (N+1)`. -/
noncomputable def FilteredCouple.ofSSet : FilteredCouple R where
  toExactCouple := ExactCouple.ofSSet A fil hmono
  D_zero N x := by
    have h := ModuleCat.subsingleton_of_isZero (isZero_homology_of_eq_bot A hbot N)
    exact @Subsingleton.elim _ h _ _
  ι_surj N t ht x := by
    have hP : IsZero ((SSet.Subcomplex.pair (fil t)).homology A N) :=
      isZero_pair_homology_of_surjective A _ N
        (fun x => ⟨⟨x, hmono ht _ (hfil N x)⟩, rfl⟩)
    have hsub := ModuleCat.subsingleton_of_isZero hP
    exact (ShortComplex.moduleCat_exact_iff _).1
      ((SSet.Subcomplex.pair (fil t)).homology_exact₂ A N) x (Subsingleton.elim _ _)
  ι_inj N t ht y hy := by
    have hP : IsZero ((SSet.Subcomplex.pair (fil t)).homology A (N + 1)) :=
      isZero_pair_homology_of_surjective A _ (N + 1)
        (fun x => ⟨⟨x, hmono ht _ (hfil (N + 1) x)⟩, rfl⟩)
    have hsub := ModuleCat.subsingleton_of_isZero hP
    obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).1
      ((SSet.Subcomplex.pair (fil t)).homology_exact₁ A (N + 1) N) y hy
    rw [← hz, Subsingleton.elim z 0]
    exact map_zero _

end Concrete

/-! ## V. The pages `E¹`, `E²` of a filtered simplicial set and the chase theorems -/

/-! ### The pages `E¹`, `E²` -/

section API

variable (A : ModuleCat.{u} R) {X : SSet.{u}} (fil : ℕ → X.Subcomplex) (hmono : Monotone fil)

/-- The `E¹`-term `E¹_{p,q} = H_{p+q}(fil (p+1), fil p)` of the filtered simplicial set
`fil : ℕ → X.Subcomplex`, with coefficients in `A`. -/
noncomputable abbrev E1 (p q : ℕ) : ModuleCat.{u} R :=
  (stagePair fil hmono p).homology A (p + q)

/-- The differential `d¹ : E¹_{p+1,q} → E¹_{p,q}`: the connecting map
`H_{p+1+q}(fil (p+2), fil (p+1)) → H_{p+q}(fil (p+1))` followed by the projection
`H_{p+q}(fil (p+1)) → H_{p+q}(fil (p+1), fil p)`. -/
noncomputable def d1 (p q : ℕ) : E1 A fil hmono (p + 1) q ⟶ E1 A fil hmono p q :=
  (stagePair fil hmono (p + 1)).homologyδ A (p + 1 + q) (p + q) (by omega) ≫
    (stagePair fil hmono p).homologyπ A (p + q)

/-- `d1` is the differential of the exact couple of the filtered simplicial set. -/
theorem d1_eq (p q : ℕ) : d1 A fil hmono p q = (ExactCouple.ofSSet A fil hmono).d1 p q := rfl

/-- The outgoing differential `E¹_{p,q} → E¹_{p-1,q}`; it is `0` for `p = 0` (where
`E¹_{-1,q} := 0`) and `d¹` for `p ≥ 1`. -/
noncomputable abbrev d1Out (p q : ℕ) : E1 A fil hmono p q ⟶ E1 A fil hmono (p - 1) q :=
  (ExactCouple.ofSSet A fil hmono).dOut p q

/-- The outgoing differential from `E¹_{0,q}` is zero. -/
theorem d1Out_zero (q : ℕ) : d1Out A fil hmono 0 q = 0 := rfl

/-- The outgoing differential from `E¹_{p+1,q}` is `d¹`. -/
theorem d1Out_succ (p q : ℕ) : d1Out A fil hmono (p + 1) q = d1 A fil hmono p q := rfl

/-- The complex `E¹_{p+1,q} → E¹_{p,q} → E¹_{p-1,q}` (with `d¹` and `d1Out`) whose homology
is `E²_{p,q}`. -/
noncomputable abbrev E2complex (p q : ℕ) : ShortComplex (ModuleCat.{u} R) :=
  (ExactCouple.ofSSet A fil hmono).E2cx p q

/-- Unfolding of the first term of `E2complex`. -/
theorem E2complex_X₁ (p q : ℕ) : (E2complex A fil hmono p q).X₁ = E1 A fil hmono (p + 1) q := rfl

/-- Unfolding of the middle term of `E2complex`. -/
theorem E2complex_X₂ (p q : ℕ) : (E2complex A fil hmono p q).X₂ = E1 A fil hmono p q := rfl

/-- Unfolding of the last term of `E2complex`. -/
theorem E2complex_X₃ (p q : ℕ) : (E2complex A fil hmono p q).X₃ = E1 A fil hmono (p - 1) q := rfl

/-- Unfolding of the first map of `E2complex`. -/
theorem E2complex_f (p q : ℕ) : (E2complex A fil hmono p q).f = d1 A fil hmono p q := rfl

/-- Unfolding of the second map of `E2complex`. -/
theorem E2complex_g (p q : ℕ) : (E2complex A fil hmono p q).g = d1Out A fil hmono p q := rfl

/-- The `E²`-term `E²_{p,q}`: the homology of `E¹_{p+1,q} → E¹_{p,q} → E¹_{p-1,q}`
(with `E¹_{-1,q} := 0`). -/
noncomputable abbrev E2 (p q : ℕ) : ModuleCat.{u} R := (E2complex A fil hmono p q).homology

end API

/-! ### The base edge map -/

section Chase

variable (A : ModuleCat.{u} R) {X : SSet.{u}} (fil : ℕ → X.Subcomplex)

variable (hmono : Monotone fil) (hbot : fil 0 = ⊥)
  (hfil : ∀ N : ℕ, ∀ x : X _⦋N⦌, x ∈ (fil (N + 1)).obj (op ⦋N⦌))

include hmono hbot hfil

/-- **The base edge map** `H_p(X) → E²_{p,0}`: the class of `j x ∈ E¹_{p,0}` for any lift
`x ∈ H_p(fil (p+1))` of an absolute class. -/
noncomputable def edgeBase (p : ℕ) : SSet.homology X A p ⟶ E2 A fil hmono p 0 :=
  (FilteredCouple.ofSSet A fil hmono hbot hfil).edgeBase p

/-- `edgeBase` is induced by the identity of `H_p(X)`: it sends the image in `H_p(X)` of
`x ∈ H_p(fil (p+1))` to the class in `E²_{p,0}` of `j x ∈ E¹_{p,0}`. -/
theorem edgeBase_apply (p : ℕ) (x : (SSet.homology (fil (p + 1) : SSet.{u}) A p : ModuleCat.{u} R))
    (hz : (E2complex A fil hmono p 0).g ((stagePair fil hmono p).homologyπ A (p + 0) x) = 0) :
    edgeBase A fil hmono hbot hfil p (SSet.homologyMap (fil (p + 1)).ι A p x) =
      cycleClass (E2complex A fil hmono p 0) ⟨(stagePair fil hmono p).homologyπ A (p + 0) x, hz⟩ :=
  (FilteredCouple.ofSSet A fil hmono hbot hfil).edgeBase_apply p x

/-! ### Packaged corollaries for Serre classes and the dimension count -/

section Corollaries

variable {P : ModuleCat.{u} R → Prop}

/-- **(A')** If `P (E²_{p,N-p})` for all `p ≤ N`, then `P (H_N(X))`. -/
theorem serre_abutment (hP : IsSerreClass P) (N : ℕ)
    (h : ∀ p, p ≤ N → P (E2 A fil hmono p (N - p))) : P (SSet.homology X A N) :=
  (FilteredCouple.ofSSet A fil hmono hbot hfil).serre_abutment hP N fun p q hpq => by
    have hh := h p (by omega)
    have e : N - p = q := by omega
    rw [e] at hh
    exact hh

/-- **(C')** If `P (H_p(X))` and `P (E²_{p-r,r-1})` for `2 ≤ r ≤ p`, then `P (E²_{p,0})`. -/
theorem serre_baseEdge (hP : IsSerreClass P) (p : ℕ) (hH : P (SSet.homology X A p))
    (h : ∀ r, 2 ≤ r → r ≤ p → P (E2 A fil hmono (p - r) (r - 1))) : P (E2 A fil hmono p 0) :=
  (FilteredCouple.ofSSet A fil hmono hbot hfil).serre_baseEdge hP p hH fun a b hab hb => by
    have hh := h (b + 1) (by omega) (by omega)
    have e1 : p - (b + 1) = a := by omega
    have e2 : b + 1 - 1 = b := by omega
    rw [e1, e2] at hh
    exact hh

end Corollaries

end Chase

/-! ### Rational dimension count -/

section Dimension

variable {K : Type u} [DivisionRing K] (A : ModuleCat.{u} K) {X : SSet.{u}} (fil : ℕ → X.Subcomplex)
  (hmono : Monotone fil) (hbot : fil 0 = ⊥)
  (hfil : ∀ N : ℕ, ∀ x : X _⦋N⦌, x ∈ (fil (N + 1)).obj (op ⦋N⦌))

include hmono hbot hfil

/-- **Dimension version of (A)** (e.g. for `K = ℚ`): if the `E²_{p,N-p}` (`p ≤ N`) are finite
dimensional, then so is `H_N(X)` and `dim H_N(X) ≤ ∑_{p=0}^{N} dim E²_{p,N-p}`. -/
theorem abutment_finrank (N : ℕ)
    (h : ∀ p, p ≤ N → FiniteDimensional K (E2 A fil hmono p (N - p))) :
    FiniteDimensional K (SSet.homology X A N : ModuleCat.{u} K) ∧
      Module.finrank K (SSet.homology X A N : ModuleCat.{u} K) ≤
        ∑ p ∈ Finset.range (N + 1), Module.finrank K (E2 A fil hmono p (N - p)) :=
  (FilteredCouple.ofSSet A fil hmono hbot hfil).abutment_finrank N fun p q hpq => by
    have hh := h p (by omega)
    have e : N - p = q := by omega
    rw [e] at hh
    exact hh

/-- **Dimension version of (C)** (e.g. for `K = ℚ`): if `H_p(X)` and the `E²_{p-r,r-1}`
(`2 ≤ r ≤ p`) are finite dimensional, then so is `E²_{p,0}` and
`dim E²_{p,0} ≤ dim H_p(X) + ∑_{r=2}^{p} dim E²_{p-r,r-1}`. -/
theorem baseEdge_finrank (p : ℕ) [FiniteDimensional K (SSet.homology X A p : ModuleCat.{u} K)]
    (h : ∀ r, 2 ≤ r → r ≤ p → FiniteDimensional K (E2 A fil hmono (p - r) (r - 1))) :
    FiniteDimensional K (E2 A fil hmono p 0) ∧
      Module.finrank K (E2 A fil hmono p 0) ≤
        Module.finrank K (SSet.homology X A p : ModuleCat.{u} K) +
          ∑ r ∈ Finset.Icc 2 p, Module.finrank K (E2 A fil hmono (p - r) (r - 1)) := by
  have hH : FiniteDimensional K ((FilteredCouple.ofSSet A fil hmono hbot hfil).H p) :=
    inferInstanceAs (FiniteDimensional K (SSet.homology X A p : ModuleCat.{u} K))
  exact (FilteredCouple.ofSSet A fil hmono hbot hfil).baseEdge_finrank p fun a b hab hb => by
    have hh := h (b + 1) (by omega) (by omega)
    have e1 : p - (b + 1) = a := by omega
    have e2 : b + 1 - 1 = b := by omega
    rw [e1, e2] at hh
    exact hh

end Dimension

end StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre
