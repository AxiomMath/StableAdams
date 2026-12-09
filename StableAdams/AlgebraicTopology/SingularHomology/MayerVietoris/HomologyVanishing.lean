module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simplicial chains supported on a subcomplex

For a commutative ring `R` and a simplicial set `K`:

* `toFin`, `ofFin`, `finEquiv`: the simplicial `n`-chains `(K.chainComplex R).X n` are the finitely supported
  functions `K _⦋n⦌ →₀ R`; **`toFin_map`**: a map of simplicial sets acts by `Finsupp.mapDomain`;
* `bd_iff_isZero`: homology vanishes in degree `j` iff every `j`-cycle is a boundary;
* `SubCh S m`: the `m`-chains supported on a subcomplex `S`, exactly the images of the chains of
  `S`; `bd_SubCh`: if `S` has vanishing homology in degree `m`, every `m`-cycle supported on `S`
  is the boundary of a chain supported on `S`.
-/

noncomputable section

open CategoryTheory Limits Simplicial

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

universe u

variable (R : Type u) [CommRing R]

/-- Simplicial chains with coefficients in `R`. -/
abbrev Ch (X : SSet.{u}) : ChainComplex (ModuleCat.{u} R) ℕ := X.chainComplex (ModuleCat.of R R)

/-- Chains as finitely supported functions on simplices. -/
def toFin (X : SSet.{u}) (n : ℕ) : (Ch R X).X n →ₗ[R] (X _⦋n⦌ →₀ R) :=
  (Cofan.IsColimit.desc (X.isColimitChainComplexXCofan (ModuleCat.of R R) n)
    (fun x => ModuleCat.ofHom (Finsupp.lsingle x))).hom

lemma toFin_ι (X : SSet.{u}) {n : ℕ} (x : X _⦋n⦌) (r : R) :
    toFin R X n ((X.ιChainComplex (R := ModuleCat.of R R) x).hom r) = Finsupp.single x r := by
  have := Cofan.IsColimit.fac (X.isColimitChainComplexXCofan (ModuleCat.of R R) n)
    (fun x => ModuleCat.ofHom (Finsupp.lsingle x)) x
  have h2 := congrArg (fun φ => ModuleCat.Hom.hom φ r) this
  simpa [toFin, SSet.chainComplexXCofan] using h2

/-- The chain of a finitely supported function. -/
def ofFin (X : SSet.{u}) (n : ℕ) : (X _⦋n⦌ →₀ R) →ₗ[R] (Ch R X).X n :=
  Finsupp.linearCombination R fun x => (X.ιChainComplex (R := ModuleCat.of R R) x).hom 1

lemma ofFin_single (X : SSet.{u}) {n : ℕ} (x : X _⦋n⦌) (r : R) :
    ofFin R X n (Finsupp.single x r) = (X.ιChainComplex (R := ModuleCat.of R R) x).hom r := by
  rw [ofFin, Finsupp.linearCombination_single, ← map_smul, smul_eq_mul, mul_one]

lemma toFin_ofFin (X : SSet.{u}) (n : ℕ) (f : X _⦋n⦌ →₀ R) : toFin R X n (ofFin R X n f) = f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | single x r => rw [ofFin_single, toFin_ι]

lemma ofFin_toFin (X : SSet.{u}) (n : ℕ) (c : (Ch R X).X n) : ofFin R X n (toFin R X n c) = c := by
  have h : (ModuleCat.ofHom (toFin R X n) ≫ ModuleCat.ofHom (ofFin R X n)) = 𝟙 ((Ch R X).X n) := by
    refine SSet.chainComplex_hom_ext fun x => ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp, Function.comp_apply,
      Category.comp_id]
    change ofFin R X n (toFin R X n ((X.ιChainComplex (R := ModuleCat.of R R) x).hom r)) = _
    rw [toFin_ι, ofFin_single]
  exact congrArg (fun φ => (ModuleCat.Hom.hom φ) c) h

/-- **Chains are finitely supported functions on simplices.** -/
def finEquiv (X : SSet.{u}) (n : ℕ) : (Ch R X).X n ≃ₗ[R] (X _⦋n⦌ →₀ R) :=
  LinearEquiv.ofLinearMap (toFin R X n) (ofFin R X n) (LinearMap.ext (toFin_ofFin R X n))
    (LinearMap.ext (ofFin_toFin R X n))

/-- **A map of simplicial sets acts on chains by `mapDomain`.** -/
lemma toFin_map {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ) (c : (Ch R X).X n) :
    toFin R Y n (((SSet.chainComplexMap f (ModuleCat.of R R)).f n).hom c) =
      Finsupp.mapDomain (f.app _) (toFin R X n c) := by
  rw [← ofFin_toFin R X n c, toFin_ofFin]
  induction (toFin R X n c) using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg, Finsupp.mapDomain_add]
  | single x r =>
    rw [ofFin_single, Finsupp.mapDomain_single]
    change toFin R Y n ((X.ιChainComplex x ≫ (SSet.chainComplexMap f (ModuleCat.of R R)).f n).hom r) = _
    rw [SSet.ι_chainComplexMap_f, toFin_ι]

lemma toFin_injective (X : SSet.{u}) (n : ℕ) : Function.Injective (toFin R X n) :=
  (finEquiv R X n).injective

/-! ### Cycles and boundaries -/

variable {R}

/-- **Vanishing homology: every cycle is a boundary.** -/
theorem bd_iff_isZero (C : ChainComplex (ModuleCat.{u} R) ℕ) (j : ℕ) :
    IsZero (C.homology j) ↔
      ∀ x : C.X j, (C.d j (j - 1)).hom x = 0 → ∃ y : C.X (j + 1), (C.d (j + 1) j).hom y = x := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' C (j + 1) j (j - 1) (by simp) (by
      rcases j with _ | j
      · simp
      · simp), ShortComplex.moduleCat_exact_iff]
  rfl

/-! ### Chains supported on a subcomplex -/

variable {K : SSet.{u}}

/-- Chains of `K` supported on the simplices of `S`. -/
def SubCh (S : K.Subcomplex) (m : ℕ) : Set ((Ch R K).X m) :=
  {c | ∀ x ∈ (toFin R K m c).support, x ∈ S.obj (Opposite.op ⦋m⦌)}

omit [CommRing R] in
lemma SubCh_def [CommRing R] (S : K.Subcomplex) (m : ℕ) (c : (Ch R K).X m) :
    c ∈ SubCh S m ↔ ∀ x ∈ (toFin R K m c).support, x ∈ S.obj (Opposite.op ⦋m⦌) := Iff.rfl

lemma map_mem_SubCh (S : K.Subcomplex) (m : ℕ) (a : (Ch R (S : SSet.{u})).X m) :
    ((SSet.chainComplexMap S.ι (ModuleCat.of R R)).f m).hom a ∈ SubCh S m := by
  classical
  intro x hx
  rw [toFin_map] at hx
  obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hx)
  exact y.2

lemma exists_of_mem_SubCh (S : K.Subcomplex) (m : ℕ) {c : (Ch R K).X m} (hc : c ∈ SubCh S m) :
    ∃ a : (Ch R (S : SSet.{u})).X m, ((SSet.chainComplexMap S.ι (ModuleCat.of R R)).f m).hom a = c := by
  refine ⟨ofFin R _ m (Finsupp.comapDomain Subtype.val (toFin R K m c) Subtype.val_injective.injOn), ?_⟩
  apply toFin_injective R K m
  rw [toFin_map, toFin_ofFin]
  refine Finsupp.mapDomain_comapDomain _ Subtype.val_injective _ fun x hx => ⟨⟨x, hc x hx⟩, rfl⟩

lemma map_injective (S : K.Subcomplex) (m : ℕ) :
    Function.Injective ((SSet.chainComplexMap S.ι (ModuleCat.of R R)).f m).hom := by
  intro a b h
  have h' := congrArg (toFin R K m) h
  rw [toFin_map, toFin_map] at h'
  exact toFin_injective R _ m (Finsupp.mapDomain_injective Subtype.val_injective h')

lemma SubCh_add (S : K.Subcomplex) (m : ℕ) {c c' : (Ch R K).X m} (hc : c ∈ SubCh S m)
    (hc' : c' ∈ SubCh S m) : c + c' ∈ SubCh S m := by
  classical
  intro x hx
  rw [map_add] at hx
  rcases Finset.mem_union.1 (Finsupp.support_add hx) with h | h
  exacts [hc x h, hc' x h]

lemma SubCh_neg (S : K.Subcomplex) (m : ℕ) {c : (Ch R K).X m} (hc : c ∈ SubCh S m) : -c ∈ SubCh S m := by
  intro x hx
  rw [map_neg, Finsupp.support_neg] at hx
  exact hc x hx

lemma SubCh_mono {S T : K.Subcomplex} (h : S ≤ T) (m : ℕ) {c : (Ch R K).X m} (hc : c ∈ SubCh S m) :
    c ∈ SubCh T m := fun x hx => h _ (hc x hx)

/-- The inclusion of a subcomplex is a chain map. -/
lemma map_comm (S : K.Subcomplex) (i j : ℕ) (t : (Ch R (S : SSet.{u})).X i) :
    ((Ch R K).d i j).hom (((SSet.chainComplexMap S.ι (ModuleCat.of R R)).f i).hom t) =
      ((SSet.chainComplexMap S.ι (ModuleCat.of R R)).f j).hom (((Ch R (S : SSet.{u})).d i j).hom t) := by
  have := congrArg (fun φ => ModuleCat.Hom.hom φ t) ((SSet.chainComplexMap S.ι (ModuleCat.of R R)).comm i j)
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at this
  exact this

lemma d_mem_SubCh (S : K.Subcomplex) (i j : ℕ) {c : (Ch R K).X i} (hc : c ∈ SubCh S i) :
    ((Ch R K).d i j).hom c ∈ SubCh S j := by
  obtain ⟨a, rfl⟩ := exists_of_mem_SubCh S i hc
  rw [map_comm]
  exact map_mem_SubCh S j _

/-- A cycle of `K` supported on `S` bounds a chain supported on `S` when `H_m(S) = 0`. -/
lemma bd_SubCh (S : K.Subcomplex) (m : ℕ) (hS : IsZero ((S : SSet.{u}).homology (ModuleCat.of R R) m))
    {c : (Ch R K).X m} (hc : c ∈ SubCh S m) (hd : ((Ch R K).d m (m - 1)).hom c = 0) :
    ∃ e : (Ch R K).X (m + 1), e ∈ SubCh S (m + 1) ∧ ((Ch R K).d (m + 1) m).hom e = c := by
  obtain ⟨a, rfl⟩ := exists_of_mem_SubCh S m hc
  have hcomm := map_comm (R := R) S
  have ha : ((Ch R (S : SSet.{u})).d m (m - 1)).hom a = 0 := by
    apply map_injective S (m - 1)
    rw [← hcomm, hd, map_zero]
  obtain ⟨t, ht⟩ := (bd_iff_isZero _ m).1 hS a ha
  exact ⟨_, map_mem_SubCh S (m + 1) t, by rw [hcomm, ht]⟩

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
