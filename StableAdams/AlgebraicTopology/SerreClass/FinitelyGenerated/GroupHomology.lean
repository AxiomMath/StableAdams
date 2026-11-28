module

public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
public import Mathlib.RepresentationTheory.Induced
public import Mathlib.Tactic.Continuity
public import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.RepresentationTheory.Homological.GroupHomology.LongExactSequence
import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.Coefficients
import StableAdams.RingTheory.Noetherian.GroupRing

@[expose] public section

/-!
# Finite generation of group homology over a Noetherian group ring

Let `k` be a commutative ring with finitely generated additive group and `G` a group with `k[G]`
Noetherian. For every representation `M` that is finitely generated as a `k[G]`-module, every
`H_n(G, M)` is finitely generated (`fg_groupHomology`). In particular, for a finitely generated
commutative group `G` and `k` Noetherian, `H_n(G, k)` is finitely generated (`fg_groupHomology_trivial`).

Proof (dimension shifting in the coefficients): `M` is a quotient of `P = Ind_⊥^G(k^r)`
(`indResHomEquiv` on generators), the kernel is finitely generated (Noetherian `k[G]`),
`H_{n+1}(G, P) ≅ H_{n+1}(⊥, k^r) = 0` (Shapiro, `groupHomology.indIso`), and the long exact sequence
of the short exact sequence of inhomogeneous chain complexes (`map_chainsFunctor_shortExact`) with
the lemmas `fg_homology_X₃_succ`, `fg_homology_X₃_zero` gives the induction on `n`.
-/

open CategoryTheory Limits

universe u

namespace StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration

variable {k G : Type u} [CommRing k] [Group G] [DecidableEq G]

/-- A representation that is finitely generated as a `k[G]`-module. -/
def RepFG (M : Rep k G) : Prop := Module.Finite (MonoidAlgebra k G) M.ρ.asModule

/-- The free cover `Ind_⊥^G(k^r)`. -/
noncomputable abbrev coverRep (r : ℕ) : Rep k G :=
  Rep.ind (⊥ : Subgroup G).subtype (Rep.trivial k (⊥ : Subgroup G) (Fin r → k))

theorem isZero_groupHomology_coverRep (r n : ℕ) :
    IsZero (groupHomology (coverRep (k := k) (G := G) r) (n + 1)) :=
  (isZero_groupHomology_succ_of_subsingleton _ n).of_iso
    (groupHomology.indIso (⊥ : Subgroup G) _ (n + 1))


/-- A `G`-stable `k`-submodule containing `k[G]`-generators is everything. -/
theorem mem_of_stable {M : Rep k G} (N : Submodule k M)
    (hN : ∀ (g : G) (x : M), x ∈ N → M.ρ g x ∈ N) (s : Set M.ρ.asModule)
    (hs : Submodule.span (MonoidAlgebra k G) s = ⊤) (hsN : ∀ y ∈ s, M.ρ.asModuleEquiv y ∈ N) (x : M) :
    x ∈ N := by
  let N' : Submodule (MonoidAlgebra k G) M.ρ.asModule :=
    { carrier := {y | M.ρ.asModuleEquiv y ∈ N}
      add_mem' := fun {a b} ha hb => N.add_mem ha hb
      zero_mem' := N.zero_mem
      smul_mem' := fun r y hy => by
        induction r using MonoidAlgebra.induction_on with
        | of g =>
          change M.ρ.asModuleEquiv (MonoidAlgebra.single g (1 : k) • y) ∈ N
          rw [Representation.single_smul, one_smul]
          exact hN g _ hy
        | add a b ha hb =>
          change M.ρ.asModuleEquiv ((a + b) • y) ∈ N
          rw [add_smul, map_add]; exact N.add_mem ha hb
        | smul c a ha =>
          change M.ρ.asModuleEquiv ((c • a) • y) ∈ N
          rw [smul_assoc, map_smul]; exact N.smul_mem c ha }
  have : Submodule.span (MonoidAlgebra k G) s ≤ N' := Submodule.span_le.2 hsN
  rw [hs] at this
  exact this (show M.ρ.asModuleEquiv.symm x ∈ (⊤ : Submodule (MonoidAlgebra k G) M.ρ.asModule)
    from trivial) |> fun h => by
      have h' : M.ρ.asModuleEquiv (M.ρ.asModuleEquiv.symm x) ∈ N := h
      simpa using h'


/-- The `⊥`-equivariant map `k^r → M` determined by `m : Fin r → M`. -/
noncomputable def coverGenMap {M : Rep k G} {r : ℕ} (m : Fin r → M) :
    Rep.trivial k (⊥ : Subgroup G) (Fin r → k) ⟶ Rep.res (⊥ : Subgroup G).subtype M :=
  Rep.ofHom ⟨Fintype.linearCombination k m, fun g => by
    obtain ⟨g, hg⟩ := g
    rw [Subgroup.mem_bot] at hg
    subst hg
    ext v
    simp⟩

/-- The induced cover `Ind_⊥^G(k^r) ⟶ M`. -/
noncomputable def coverMap {M : Rep k G} {r : ℕ} (m : Fin r → M) : coverRep (k := k) r ⟶ M :=
  (Rep.indResHomEquiv (⊥ : Subgroup G).subtype _ M).symm (coverGenMap m)

theorem coverMap_mk {M : Rep k G} {r : ℕ} (m : Fin r → M) (v : Fin r → k) :
    (coverMap m).hom (Representation.IndV.mk (⊥ : Subgroup G).subtype _ 1 v) =
      Fintype.linearCombination k m v := by
  have h := (Rep.indResHomEquiv (⊥ : Subgroup G).subtype
    (Rep.trivial k (⊥ : Subgroup G) (Fin r → k)) M).apply_symm_apply (coverGenMap m)
  have := congrArg (fun f => f.hom v) h
  exact this


theorem coverMap_surjective {M : Rep k G} {r : ℕ} (m : Fin r → M)
    (hm : Submodule.span (MonoidAlgebra k G) (Set.range (M.ρ.asModuleEquiv.symm ∘ m)) = ⊤) :
    Function.Surjective (coverMap m).hom := by
  intro x
  have := mem_of_stable (LinearMap.range (coverMap m).hom.toLinearMap)
    (fun g y hy => by
      obtain ⟨z, rfl⟩ := hy
      exact ⟨(coverRep (k := k) r).ρ g z, (Rep.hom_comm_apply (coverMap m) g z)⟩)
    _ hm (fun y hy => by
      obtain ⟨i, rfl⟩ := hy
      simp only [Function.comp_apply, LinearEquiv.apply_symm_apply]
      refine ⟨Representation.IndV.mk (⊥ : Subgroup G).subtype _ 1 (Pi.single i 1), ?_⟩
      change (coverMap m).hom _ = _
      rw [coverMap_mk]
      simp) x
  exact this

omit [DecidableEq G] in
theorem rho_mem_of_mem {M : Rep k G} (S : Submodule (MonoidAlgebra k G) M.ρ.asModule) (g : G)
    (y : M) (hy : M.ρ.asModuleEquiv.symm y ∈ S) : M.ρ.asModuleEquiv.symm (M.ρ g y) ∈ S := by
  have := S.smul_mem (MonoidAlgebra.single g (1 : k)) hy
  rwa [Representation.single_smul, one_smul, LinearEquiv.apply_symm_apply] at this

/-- **The cover is a finitely generated `k[G]`-module.** -/
theorem repFG_coverRep (r : ℕ) : RepFG (coverRep (k := k) (G := G) r) := by
  set P := coverRep (k := k) (G := G) r
  let mk := fun (h : G) => Representation.IndV.mk (⊥ : Subgroup G).subtype
    (Rep.trivial k (⊥ : Subgroup G) (Fin r → k)).ρ h
  let gens : Fin r → P.ρ.asModule := fun i => P.ρ.asModuleEquiv.symm (mk 1 (Pi.single i 1))
  suffices hspan : Submodule.span (MonoidAlgebra k G) (Set.range gens) = ⊤ from
    ⟨Submodule.fg_def.2 ⟨Set.range gens, Set.finite_range _, hspan⟩⟩
  set S := Submodule.span (MonoidAlgebra k G) (Set.range gens)
  have hmk1 : ∀ v : Fin r → k, P.ρ.asModuleEquiv.symm (mk 1 v) ∈ S := by
    intro v
    have hv : v = ∑ i, v i • Pi.single i 1 := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, map_smul]
    exact S.smul_of_tower_mem (v i) (Submodule.subset_span ⟨i, rfl⟩)
  have hmk : ∀ (h : G) (v : Fin r → k), P.ρ.asModuleEquiv.symm (mk h v) ∈ S := by
    intro h v
    have e : mk h v = P.ρ h⁻¹ (mk 1 v) := by
      simp only [mk, P, coverRep, Rep.ind, Representation.ind_mk, one_mul, inv_inv]
    rw [e]; exact rho_mem_of_mem S h⁻¹ _ (hmk1 v)
  rw [eq_top_iff]
  rintro x -
  rw [← P.ρ.asModuleEquiv.symm_apply_apply x]
  generalize P.ρ.asModuleEquiv x = y
  induction y using Representation.Coinvariants.induction_on with
  | h t =>
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact S.zero_mem
    | tmul a v =>
      induction a using MonoidAlgebra.induction_on with
      | of h => exact hmk h v
      | add a b ha hb =>
        rw [TensorProduct.add_tmul, map_add, map_add]; exact S.add_mem ha hb
      | smul c a ha =>
        rw [← TensorProduct.smul_tmul', map_smul, map_smul]
        exact S.smul_of_tower_mem c ha
    | add a b ha hb => rw [map_add, map_add]; exact S.add_mem ha hb

omit [DecidableEq G] in
/-- An injective morphism of representations is `k[G]`-linear on `asModule`. -/
noncomputable def asModuleMap {A B : Rep k G} (f : A ⟶ B) :
    A.ρ.asModule →ₗ[MonoidAlgebra k G] B.ρ.asModule where
  toFun x := B.ρ.asModuleEquiv.symm (f.hom (A.ρ.asModuleEquiv x))
  map_add' x y := by simp
  map_smul' r x := by
    induction r using MonoidAlgebra.induction_on with
    | of g =>
      change B.ρ.asModuleEquiv.symm (f.hom (A.ρ.asModuleEquiv (MonoidAlgebra.single g (1 : k) • x))) =
        MonoidAlgebra.single g (1 : k) • B.ρ.asModuleEquiv.symm (f.hom (A.ρ.asModuleEquiv x))
      rw [Representation.single_smul, Representation.single_smul, one_smul, one_smul]
      exact Rep.hom_comm_apply f g (A.ρ.asModuleEquiv x)
    | add a b ha hb => simp only [add_smul, map_add, ha, hb, RingHom.id_apply]
    | smul c a ha =>
      simp only [smul_assoc, RingHom.id_apply] at ha ⊢
      rw [map_smul, map_smul, map_smul, ha]

omit [DecidableEq G] in
theorem repFG_of_mono [IsNoetherianRing (MonoidAlgebra k G)] {A B : Rep k G} (f : A ⟶ B) [Mono f]
    (hB : RepFG B) : RepFG A := by
  have : Module.Finite (MonoidAlgebra k G) B.ρ.asModule := hB
  have hinj : Function.Injective (asModuleMap f) := fun x y h => by
    have h' : f.hom (A.ρ.asModuleEquiv x) = f.hom (A.ρ.asModuleEquiv y) := by
      simpa [asModuleMap] using h
    exact A.ρ.asModuleEquiv.injective ((Rep.mono_iff_injective f).1 inferInstance h')
  exact Module.Finite.of_injective (asModuleMap f) hinj

theorem fg_groupHomology_zero_coverRep [Fact (AddGroup.FG k)] (r : ℕ) :
    FGM (groupHomology (coverRep (k := k) (G := G) r) 0) := by
  refine fgm_of_iso (groupHomology.indIso (⊥ : Subgroup G) _ 0).symm ?_
  refine fgm_of_iso (groupHomology.H0Iso _).symm ?_
  exact fg_of_surjective (Representation.Coinvariants.mk _).toAddMonoidHom
    (Representation.Coinvariants.mk_surjective _) (fg_pi r)

/-- **Group homology of a finitely generated representation is finitely generated.** -/
theorem fg_groupHomology [Fact (AddGroup.FG k)] [IsNoetherianRing (MonoidAlgebra k G)] :
    ∀ (n : ℕ) (M : Rep k G), RepFG M → FGM (groupHomology M n) := by
  intro n
  induction n with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    intro M hM
    have : Module.Finite (MonoidAlgebra k G) M.ρ.asModule := hM
    obtain ⟨r, m, hm⟩ := Module.Finite.exists_fin (R := MonoidAlgebra k G) (M := M.ρ.asModule)
    let m' : Fin r → M := fun i => M.ρ.asModuleEquiv (m i)
    have hm' : Submodule.span (MonoidAlgebra k G) (Set.range (M.ρ.asModuleEquiv.symm ∘ m')) = ⊤ := by
      have e : (M.ρ.asModuleEquiv.symm ∘ m') = m := funext fun i => LinearEquiv.symm_apply_apply _ _
      rw [e]; exact hm
    let F := coverMap m'
    have : Epi F := (Rep.epi_iff_surjective F).2 (coverMap_surjective m' hm')
    let S := ShortComplex.mk (kernel.ι F) F (kernel.condition F)
    have hS : S.ShortExact :=
      { exact := S.exact_of_f_is_kernel (kernelIsKernel F) }
    have hS' := groupHomology.map_chainsFunctor_shortExact hS
  · exact fg_homology_X₃_zero hS' (fg_groupHomology_zero_coverRep r)
  · exact fg_homology_X₃_succ hS' n
      (fgm_of_isZero (isZero_groupHomology_coverRep (k := k) (G := G) r n))
      (ih _ (repFG_of_mono (kernel.ι F) (repFG_coverRep r)))

omit [DecidableEq G] in
theorem repFG_trivial : RepFG (Rep.trivial k G k) := by
  refine ⟨Submodule.fg_def.2 ⟨{(Rep.trivial k G k).ρ.asModuleEquiv.symm 1}, Set.finite_singleton _, ?_⟩⟩
  rw [eq_top_iff]
  rintro x -
  have : x = (MonoidAlgebra.single (1 : G) ((Rep.trivial k G k).ρ.asModuleEquiv x)) •
      (Rep.trivial k G k).ρ.asModuleEquiv.symm 1 := by
    rw [Representation.single_smul]
    simp
    rfl
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- **Integral group homology of a finitely generated commutative group is finitely generated**
(coefficients any commutative Noetherian ring with finitely generated additive group). -/
theorem fg_groupHomology_trivial {G : Type u} [CommGroup G] [Group.FG G] [DecidableEq G]
    [IsNoetherianRing k] [Fact (AddGroup.FG k)] (n : ℕ) :
    FGM (groupHomology (Rep.trivial k G k) n) := by
  have := isNoetherianRing_monoidAlgebra k G
  exact fg_groupHomology n _ repFG_trivial

end StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration
