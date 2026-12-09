module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.HomogeneousBarHomology
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The homogeneous bar complex and directed unions of subgroups

For a directed family `S : ι → AddSubgroup A` whose union is `A`:

* the chain maps of injective homomorphisms are injective on chain modules (`HCMap_f_injective`);
* every finite-support chain of `HC R A` comes from one stage (`exists_stage_chain`);
* every cycle comes from a cycle at one stage (`exists_stage_cycle`);
* every homology class of `HC R A` comes from one stage (`homology_exists_stage`).

No averaging, flatness or field hypothesis is used; `R` is any commutative ring.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace StableAdams.ArithmeticFractureSquare.HomogeneousBarChains

open StableAdams.ArithmeticFractureSquare.HomogeneousBar

set_option linter.unusedSectionVars false

section Injective

variable {A A' : Type u} [AddCommGroup A] [AddCommGroup A']

/-- An injective homomorphism induces injective maps on translation orbits. -/
theorem BMap_injective {f : A →+ A'} (hf : Function.Injective f) (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((BMap f).app n) := by
  intro z w h
  obtain ⟨x, rfl⟩ := quot_surjective n z
  obtain ⟨y, rfl⟩ := quot_surjective n w
  let x' : Fin (n.unop.len + 1) → A := x
  let y' : Fin (n.unop.len + 1) → A := y
  change (quot A').app n (f ∘ x') = (quot A').app n (f ∘ y') at h
  obtain ⟨a, ha⟩ := (quot_eq_iff _ _).1 h
  change (quot A).app n x' = (quot A).app n y'
  refine (quot_eq_iff x' y').2 ⟨y' 0 - x' 0, funext fun i => hf ?_⟩
  have hi : f (y' i) = f (x' i) + a := congrFun ha i
  have h0 : f (y' 0) = f (x' 0) + a := congrFun ha 0
  change f (y' i) = f (x' i + (y' 0 - x' 0))
  rw [map_add, map_sub, hi, h0]
  abel

variable (R : Type u) [CommRing R]

/-- **The chain modules include injectively** along an injective homomorphism. -/
theorem HCMap_f_injective {f : A →+ A'} (hf : Function.Injective f) (q : ℕ) :
    Function.Injective ((HCMap R f).f q) :=
  Finsupp.mapDomain_injective (BMap_injective hf (op ⦋q⦌))

end Injective

section Union

variable (R : Type u) [CommRing R] {A : Type u} [AddCommGroup A] {ι : Type*}
  (S : ι → AddSubgroup A)

/-- The stage inclusion `HC R (S i) ⟶ HC R A`. -/
noncomputable abbrev stage (i : ι) : HC R (S i) ⟶ HC R A := HCMap R (S i).subtype

/-- The transition map `HC R (S i) ⟶ HC R (S j)` for `S i ≤ S j`. -/
noncomputable abbrev transition {i j : ι} (h : S i ≤ S j) : HC R (S i) ⟶ HC R (S j) :=
  HCMap R (AddSubgroup.inclusion h)

theorem stage_f_injective (i : ι) (q : ℕ) : Function.Injective ((stage R S i).f q) :=
  HCMap_f_injective R (AddSubgroup.subtype_injective (S i)) q

variable {S}

/-- Finitely many elements of a directed union lie in one stage. -/
theorem exists_stage_finset [Nonempty ι] (hdir : Directed (· ≤ ·) S) (hcov : ∀ a, ∃ i, a ∈ S i)
    (s : Finset A) : ∃ i, ∀ a ∈ s, a ∈ S i := by
  classical
  choose c hc using hcov
  obtain ⟨i, hi⟩ := hdir.finset_le (s.image c)
  exact ⟨i, fun a ha => hi (c a) (Finset.mem_image_of_mem c ha) (hc a)⟩

/-- Every translation orbit of the union comes from one stage. -/
theorem exists_stage_orbit (hdir : Directed (· ≤ ·) S) (hcov : ∀ a, ∃ i, a ∈ S i) {q : ℕ}
    (z : (B A) _⦋q⦌) : ∃ i, ∃ y : (B (S i)) _⦋q⦌, (BMap (S i).subtype).app (op ⦋q⦌) y = z := by
  classical
  obtain ⟨x, rfl⟩ := quot_surjective _ z
  have : Nonempty ι := ⟨(hcov 0).choose⟩
  obtain ⟨i, hi⟩ := exists_stage_finset hdir hcov (Finset.univ.image x)
  refine ⟨i, orb (fun k => (⟨x k, hi _ (Finset.mem_image_of_mem x (Finset.mem_univ k))⟩ : S i)),
    ?_⟩
  rfl

/-- **Every finite-support chain comes from one stage.** -/
theorem exists_stage_chain (hdir : Directed (· ≤ ·) S) (hcov : ∀ a, ∃ i, a ∈ S i) {q : ℕ}
    (c : (HC R A).X q) : ∃ i, ∃ w : (HC R (S i)).X q, (stage R S i).f q w = c := by
  classical
  have : Nonempty ι := ⟨(hcov 0).choose⟩
  let c' : (B A) _⦋q⦌ →₀ R := c
  choose st y hy using fun z : (B A) _⦋q⦌ => exists_stage_orbit hdir hcov z
  obtain ⟨i, hi⟩ := hdir.finset_le (c'.support.image st)
  have hrange : (c'.support : Set _) ⊆ Set.range ((BMap (S i).subtype).app (op ⦋q⦌)) := by
    intro z hz
    have hle : S (st z) ≤ S i := hi _ (Finset.mem_image_of_mem st hz)
    refine ⟨(BMap (AddSubgroup.inclusion hle)).app (op ⦋q⦌) (y z), ?_⟩
    exact (congrArg (fun φ => φ.app (op ⦋q⦌) (y z))
      (BMap_comp (AddSubgroup.inclusion hle) (S i).subtype)).symm.trans (hy z)
  refine ⟨i, Finsupp.comapDomain _ c' (BMap_injective (AddSubgroup.subtype_injective (S i))
    (op ⦋q⦌)).injOn, ?_⟩
  exact Finsupp.mapDomain_comapDomain _
    (BMap_injective (AddSubgroup.subtype_injective (S i)) (op ⦋q⦌)) c' hrange

/-- **Cycles occur at one stage**: a cycle of `HC R A` is the image of a cycle of some stage. -/
theorem exists_stage_cycle (hdir : Directed (· ≤ ·) S) (hcov : ∀ a, ∃ i, a ∈ S i) {p q : ℕ}
    (c : (HC R A).X p) (hc : (HC R A).d p q c = 0) :
    ∃ i, ∃ w : (HC R (S i)).X p, (stage R S i).f p w = c ∧ (HC R (S i)).d p q w = 0 := by
  obtain ⟨i, w, rfl⟩ := exists_stage_chain R hdir hcov c
  refine ⟨i, w, rfl, stage_f_injective R S i q ?_⟩
  rw [map_zero, ← hc, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
    (stage R S i).comm]

end Union

/-! ### Elements of homology of complexes of modules -/

section Elements

variable {R : Type u} [CommRing R] (K : ChainComplex (ModuleCat.{u} R) ℕ)

/-- Every homology class is the class of a cycle. -/
theorem homologyπ_surjective (n : ℕ) : Function.Surjective (K.homologyπ n) :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

/-- A chain whose differential vanishes is a cycle. -/
theorem exists_cycles_of_d_eq_zero (n : ℕ) (x : K.X n)
    (hx : K.d n ((ComplexShape.down ℕ).next n) x = 0) : ∃ z : K.cycles n, K.iCycles n z = x := by
  have hS : (ShortComplex.mk ((K.sc n).iCycles) ((K.sc n).g) (K.sc n).iCycles_g).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (K.sc n).cyclesIsKernel
  exact (ShortComplex.moduleCat_exact_iff _).1 hS x hx

end Elements

/-! ### Homology commutes with directed unions -/

section HomologyUnion

variable (R : Type u) [CommRing R] {A : Type u} [AddCommGroup A] {ι : Type*}
  {S : ι → AddSubgroup A}

/-- **Surjectivity on homology**: every homology class of `HC R A` comes from some stage. -/
theorem homology_exists_stage (hdir : Directed (· ≤ ·) S) (hcov : ∀ a, ∃ i, a ∈ S i) (n : ℕ)
    (h : (HC R A).homology n) :
    ∃ i, ∃ h' : (HC R (S i)).homology n,
      HomologicalComplex.homologyMap (stage R S i) n h' = h := by
  obtain ⟨z, rfl⟩ := homologyπ_surjective (HC R A) n h
  have hz : (HC R A).d n ((ComplexShape.down ℕ).next n) ((HC R A).iCycles n z) = 0 := by
    rw [← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]
    simp
  obtain ⟨i, w, hw, hdw⟩ := exists_stage_cycle R hdir hcov _ hz
  obtain ⟨z', hz'⟩ := exists_cycles_of_d_eq_zero _ n w hdw
  refine ⟨i, (HC R (S i)).homologyπ n z', ?_⟩
  rw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply]
  congr 1
  apply (ModuleCat.mono_iff_injective ((HC R A).iCycles n)).1 inferInstance
  rw [← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i, ModuleCat.comp_apply, hz', hw]

end HomologyUnion

end StableAdams.ArithmeticFractureSquare.HomogeneousBarChains
