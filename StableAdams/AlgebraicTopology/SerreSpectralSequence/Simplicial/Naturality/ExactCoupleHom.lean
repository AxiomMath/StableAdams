module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.SkeletalFiltration.ExactCouple
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Linter.Style

/-!
# Morphisms of exact couples and the induced maps on `E²`

A morphism `φ : ExactCouple.Hom C C'` of exact couples consists of families of maps
`fD p N : D p N ⟶ D' p N`, `fE p N : E p N ⟶ E' p N`, `fH N : H N ⟶ H' N` commuting with the
transition maps `tr`, `j`, `k` and `ι`.  It induces maps of the `E¹`-terms (`fE p (p + q)`), which
commute with `d¹` (`fE_d1`) and hence give a morphism of short complexes `E2cxMap` and maps
`E2map φ p q : C.E2 p q ⟶ C'.E2 p q` on the `E²`-terms, compatible with composition (`E2map_comp`),
with the expected formula on classes of cycles (`E2map_cycleClass`).  If `fE` is an isomorphism
in the relevant range, so is `E2map` (`isIso_E2map`).
-/

@[expose] public section

universe u

namespace StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre

open CategoryTheory Limits

variable {R : Type u} [Ring R]

/-! ### Homology classes and morphisms of short complexes of modules -/

section ShortComplexMaps

/-- A morphism of short complexes of modules sends cycles to cycles. -/
theorem moduleCat_map_mem_ker {S S' : ShortComplex (ModuleCat.{u} R)} (ψ : S ⟶ S')
    {z : S.X₂} (hz : z ∈ LinearMap.ker S.g.hom) : ψ.τ₂ z ∈ LinearMap.ker S'.g.hom := by
  rw [LinearMap.mem_ker] at hz ⊢
  have h : S'.g (ψ.τ₂ z) = ψ.τ₃ (S.g z) := congrArg (fun f : S.X₂ ⟶ S'.X₃ => f z) ψ.comm₂₃
  show S'.g (ψ.τ₂ z) = 0
  rw [h]
  have : S.g z = 0 := hz
  rw [this, map_zero]

/-- The homology map of a morphism of short complexes of modules, on the class of a cycle. -/
theorem homologyMap_cycleClass {S S' : ShortComplex (ModuleCat.{u} R)} (ψ : S ⟶ S')
    (z : ↥(LinearMap.ker S.g.hom)) :
    ShortComplex.homologyMap ψ (cycleClass S z) =
      cycleClass S' ⟨ψ.τ₂ z.1, moduleCat_map_mem_ker ψ z.2⟩ := by
  unfold cycleClass
  show (S.moduleCatCyclesIso.inv ≫ S.homologyπ ≫ ShortComplex.homologyMap ψ) z = _
  rw [ShortComplex.homologyπ_naturality]
  let r : S.moduleCatLeftHomologyData.K ⟶ S'.moduleCatLeftHomologyData.K :=
    ModuleCat.ofHom (ψ.τ₂.hom.restrict (fun x hx => moduleCat_map_mem_ker ψ hx))
  have key : S.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap ψ =
      r ≫ S'.moduleCatCyclesIso.inv := by
    rw [← cancel_mono S'.iCycles]
    simp only [Category.assoc, ShortComplex.cyclesMap_i,
      ShortComplex.moduleCatCyclesIso_inv_iCycles_assoc,
      ShortComplex.moduleCatCyclesIso_inv_iCycles]
    ext x
    rfl
  rw [← Category.assoc, key, Category.assoc]
  rfl

/-- The class of a cycle only depends on the underlying element. -/
theorem cycleClass_congr (S : ShortComplex (ModuleCat.{u} R)) {z z' : ↥(LinearMap.ker S.g.hom)}
    (h : z.1 = z'.1) : cycleClass S z = cycleClass S z' := by
  rw [Subtype.ext h]

end ShortComplexMaps

/-! ### Morphisms of exact couples -/

/-- A morphism of exact couples: maps `D p N ⟶ D' p N`, `E p N ⟶ E' p N`, `H N ⟶ H' N` commuting
with `tr`, `j`, `k` and `ι`. -/
structure ExactCouple.Hom (C C' : ExactCouple R) where
  /-- The map on `D p N`. -/
  fD : ∀ p N : ℕ, C.D p N ⟶ C'.D p N
  /-- The map on `E p N`. -/
  fE : ∀ p N : ℕ, C.E p N ⟶ C'.E p N
  /-- The map on `H N`. -/
  fH : ∀ N : ℕ, C.H N ⟶ C'.H N
  /-- `fD` commutes with the transition maps `tr`. -/
  tr_comm : ∀ {s t : ℕ} (h : s ≤ t) (N : ℕ), C.tr h N ≫ fD t N = fD s N ≫ C'.tr h N
  /-- `fD` and `fE` commute with `j`. -/
  j_comm : ∀ p N : ℕ, C.j p N ≫ fE p N = fD (p + 1) N ≫ C'.j p N
  /-- `fE` and `fD` commute with the connecting maps `k`. -/
  k_comm : ∀ (p N M : ℕ) (h : M + 1 = N), C.k p N M h ≫ fD p M = fE p N ≫ C'.k p N M h
  /-- `fD` and `fH` commute with the maps `ι` to the abutment. -/
  ι_comm : ∀ p N : ℕ, C.ι p N ≫ fH N = fD p N ≫ C'.ι p N

/-- Morphisms of filtered couples are morphisms of the underlying exact couples. -/
abbrev FilteredCouple.Hom (C C' : FilteredCouple R) : Type u :=
  ExactCouple.Hom C.toExactCouple C'.toExactCouple

namespace ExactCouple.Hom

section Basic

variable {C C' C'' : ExactCouple R}

/-- The composition of morphisms of exact couples. -/
def comp (φ : Hom C C') (ψ : Hom C' C'') : Hom C C'' where
  fD p N := φ.fD p N ≫ ψ.fD p N
  fE p N := φ.fE p N ≫ ψ.fE p N
  fH N := φ.fH N ≫ ψ.fH N
  tr_comm h N := by
    rw [← Category.assoc, φ.tr_comm, Category.assoc, ψ.tr_comm, Category.assoc]
  j_comm p N := by
    rw [← Category.assoc, φ.j_comm, Category.assoc, ψ.j_comm, Category.assoc]
  k_comm p N M h := by
    rw [← Category.assoc, φ.k_comm, Category.assoc, ψ.k_comm, Category.assoc]
  ι_comm p N := by
    rw [← Category.assoc, φ.ι_comm, Category.assoc, ψ.ι_comm, Category.assoc]

/-- Two morphisms of exact couples are equal as soon as their components agree. -/
@[ext] theorem ext {φ ψ : Hom C C'} (hD : ∀ p N, φ.fD p N = ψ.fD p N)
    (hE : ∀ p N, φ.fE p N = ψ.fE p N) (hH : ∀ N, φ.fH N = ψ.fH N) : φ = ψ := by
  cases φ
  cases ψ
  have h1 := funext fun p => funext (hD p)
  have h2 := funext fun p => funext (hE p)
  have h3 := funext hH
  subst h1 h2 h3
  rfl

@[simp] theorem comp_fD (φ : Hom C C') (ψ : Hom C' C'') (p N : ℕ) :
    (φ.comp ψ).fD p N = φ.fD p N ≫ ψ.fD p N := rfl
@[simp] theorem comp_fE (φ : Hom C C') (ψ : Hom C' C'') (p N : ℕ) :
    (φ.comp ψ).fE p N = φ.fE p N ≫ ψ.fE p N := rfl
@[simp] theorem comp_fH (φ : Hom C C') (ψ : Hom C' C'') (N : ℕ) :
    (φ.comp ψ).fH N = φ.fH N ≫ ψ.fH N := rfl

variable (φ : Hom C C')

/-- Element form of `tr_comm`. -/
theorem fD_tr {s t : ℕ} (h : s ≤ t) (N : ℕ) (x : C.D s N) :
    φ.fD t N (C.tr h N x) = C'.tr h N (φ.fD s N x) :=
  congrArg (fun f : C.D s N ⟶ C'.D t N => f x) (φ.tr_comm h N)

/-- Element form of `j_comm`. -/
theorem fE_j (p N : ℕ) (x : C.D (p + 1) N) :
    φ.fE p N (C.j p N x) = C'.j p N (φ.fD (p + 1) N x) :=
  congrArg (fun f : C.D (p + 1) N ⟶ C'.E p N => f x) (φ.j_comm p N)

/-- Element form of `k_comm`. -/
theorem fD_k (p N M : ℕ) (h : M + 1 = N) (w : C.E p N) :
    φ.fD p M (C.k p N M h w) = C'.k p N M h (φ.fE p N w) :=
  congrArg (fun f : C.E p N ⟶ C'.D p M => f w) (φ.k_comm p N M h)

/-- Element form of `ι_comm`. -/
theorem fH_ι (p N : ℕ) (x : C.D p N) :
    φ.fH N (C.ι p N x) = C'.ι p N (φ.fD p N x) :=
  congrArg (fun f : C.D p N ⟶ C'.H N => f x) (φ.ι_comm p N)

/-- The maps `fE` commute with `d¹`. -/
theorem fE_d1 (p q : ℕ) :
    φ.fE (p + 1) (p + 1 + q) ≫ C'.d1 p q = C.d1 p q ≫ φ.fE p (p + q) := by
  unfold ExactCouple.d1
  rw [← Category.assoc, ← φ.k_comm, Category.assoc, Category.assoc, ← φ.j_comm]

/-- The maps `fE` commute with the outgoing differential. -/
theorem fE_dOut (p q : ℕ) :
    φ.fE p (p + q) ≫ C'.dOut p q = C.dOut p q ≫ φ.fE (p - 1) (p - 1 + q) := by
  cases p with
  | zero =>
    show φ.fE 0 (0 + q) ≫ (0 : C'.E1 0 q ⟶ C'.E1 (0 - 1) q) =
      (0 : C.E1 0 q ⟶ C.E1 (0 - 1) q) ≫ φ.fE (0 - 1) (0 - 1 + q)
    simp
  | succ p => exact φ.fE_d1 p q

/-- A morphism of exact couples induces a morphism of the short complexes whose homology are the
`E²`-terms. -/
noncomputable def E2cxMap (p q : ℕ) : C.E2cx p q ⟶ C'.E2cx p q where
  τ₁ := φ.fE (p + 1) (p + 1 + q)
  τ₂ := φ.fE p (p + q)
  τ₃ := φ.fE (p - 1) (p - 1 + q)
  comm₁₂ := φ.fE_d1 p q
  comm₂₃ := φ.fE_dOut p q

/-- The induced map `E²_{p,q} ⟶ E²'_{p,q}`. -/
noncomputable def E2map (p q : ℕ) : C.E2 p q ⟶ C'.E2 p q :=
  ShortComplex.homologyMap (φ.E2cxMap p q)

/-- `fE` preserves the cycles of the complex computing `E²_{p,q}`. -/
theorem fE_mem_ker (p q : ℕ) {z : C.E1 p q} (hz : z ∈ LinearMap.ker (C.E2cx p q).g.hom) :
    φ.fE p (p + q) z ∈ LinearMap.ker (C'.E2cx p q).g.hom :=
  moduleCat_map_mem_ker (φ.E2cxMap p q) hz

/-- The induced map on `E²` sends the class of a cycle `z` to the class of `fE z`. -/
theorem E2map_cycleClass (p q : ℕ) (z : ↥(LinearMap.ker (C.E2cx p q).g.hom)) :
    φ.E2map p q (cycleClass (C.E2cx p q) z) =
      cycleClass (C'.E2cx p q) ⟨φ.fE p (p + q) z.1, φ.fE_mem_ker p q z.2⟩ :=
  homologyMap_cycleClass (φ.E2cxMap p q) z

theorem E2map_comp (ψ : Hom C' C'') (p q : ℕ) :
    (φ.comp ψ).E2map p q = φ.E2map p q ≫ ψ.E2map p q := by
  have : (φ.comp ψ).E2cxMap p q = φ.E2cxMap p q ≫ ψ.E2cxMap p q := by
    ext <;> rfl
  rw [E2map, this, ShortComplex.homologyMap_comp]
  rfl

/-- If `fE` is epi in bidegree `(p+1, p+1+q)`, an isomorphism in `(p, p+q)` and mono in
`(p-1, p-1+q)`, then `E2map φ p q` is an isomorphism. -/
theorem isIso_E2map_of_epi_of_isIso_of_mono (p q : ℕ) (h₁ : Epi (φ.fE (p + 1) (p + 1 + q)))
    (h₂ : IsIso (φ.fE p (p + q))) (h₃ : Mono (φ.fE (p - 1) (p - 1 + q))) :
    IsIso (φ.E2map p q) := by
  have : Epi (φ.E2cxMap p q).τ₁ := h₁
  have : IsIso (φ.E2cxMap p q).τ₂ := h₂
  have : Mono (φ.E2cxMap p q).τ₃ := h₃
  exact ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono (φ.E2cxMap p q)

/-- If `fE` is an isomorphism in bidegrees `(p+1, p+1+q)`, `(p, p+q)`, `(p-1, p-1+q)`, then
`E2map φ p q` is an isomorphism. -/
theorem isIso_E2map (p q : ℕ) (h₁ : IsIso (φ.fE (p + 1) (p + 1 + q)))
    (h₂ : IsIso (φ.fE p (p + q))) (h₃ : IsIso (φ.fE (p - 1) (p - 1 + q))) :
    IsIso (φ.E2map p q) :=
  φ.isIso_E2map_of_epi_of_isIso_of_mono p q inferInstance h₂ inferInstance

/-- If `fE` is an isomorphism along the diagonals `(p, p + q)`, then `E2map φ p q` is an
isomorphism for all `p` (with this fixed `q`). -/
theorem isIso_E2map_of_forall (q : ℕ) (h : ∀ p : ℕ, IsIso (φ.fE p (p + q))) (p : ℕ) :
    IsIso (φ.E2map p q) :=
  φ.isIso_E2map p q (h (p + 1)) (h p) (h (p - 1))

end Basic

end ExactCouple.Hom

end StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre
