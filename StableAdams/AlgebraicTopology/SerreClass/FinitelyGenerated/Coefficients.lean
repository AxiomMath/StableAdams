module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.Basic
public import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-!
# Finitely generated coefficients

For a ring `R` whose additive group is finitely generated (e.g. `ULift.{u} ℤ`) and a simplicial set
`X : SSet.{u}`, if every `H_a(X; R)` is finitely generated then so is every `H_a(X; M)` for every
`R`-module `M` that is finitely generated as an abelian group (`fg_coeffH`), for both the
unnormalized complex `X.chainComplex M` and the normalized complex `X.normalizedChainComplex M`
(`fg_homology_normalized_coeff`).

Route: the chains `(X.chainComplex M).X n = ∐_{X_n} M` are exact in `M` (AB4 for `ModuleCat R`,
`coeffFunctor_shortExact`); finite free modules by induction on the rank; a general `M` by a
presentation `0 → K → R^r → M → 0` and induction on the degree.
-/

open CategoryTheory Limits Simplicial

universe u

namespace StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration

variable {R : Type u} [Ring R]

/-- Chains of `X` as a functor of the coefficient module. -/
noncomputable abbrev coeffFunctor (X : SSet.{u}) : ModuleCat.{u} R ⥤ ChainComplex (ModuleCat.{u} R) ℕ :=
  SSet.chainComplexFunctor (ModuleCat.{u} R) ⋙ (evaluation SSet.{u} _).obj X

/-- In each degree, the chain functor is `M ↦ ∐_{X_n} M`, i.e. `const ⋙ colim`. -/
noncomputable def coeffFunctorDegIso (X : SSet.{u}) (n : ℕ) :
    coeffFunctor (R := R) X ⋙ HomologicalComplex.eval _ _ n ≅
      Functor.const (Discrete (X _⦋n⦌)) ⋙ colim :=
  NatIso.ofComponents (fun M => HasColimit.isoOfNatIso (Discrete.natIso fun _ => Iso.refl _))
    (fun {M N} φ => by
      apply colimit.hom_ext
      rintro ⟨x⟩
      simp [coeffFunctor, SSet.chainComplexFunctor, sigmaConst])

instance (X : SSet.{u}) (n : ℕ) :
    PreservesFiniteLimits (coeffFunctor (R := R) X ⋙ HomologicalComplex.eval _ _ n) :=
  preservesFiniteLimits_of_natIso (coeffFunctorDegIso X n).symm

instance (X : SSet.{u}) (n : ℕ) :
    PreservesFiniteColimits (coeffFunctor (R := R) X ⋙ HomologicalComplex.eval _ _ n) :=
  preservesFiniteColimits_of_natIso (coeffFunctorDegIso X n).symm

instance (X : SSet.{u}) : (coeffFunctor (R := R) X).Additive := by
  dsimp [coeffFunctor]; infer_instance

/-- **Exactness in the coefficients.** -/
theorem coeffFunctor_shortExact (X : SSet.{u}) {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) :
    (S.map (coeffFunctor X)).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n =>
    hS.map_of_exact (coeffFunctor X ⋙ HomologicalComplex.eval _ _ n)

/-- Homology with coefficients in `M`. -/
noncomputable abbrev coeffH (X : SSet.{u}) (M : ModuleCat.{u} R) (a : ℕ) : ModuleCat.{u} R :=
  ((coeffFunctor X).obj M).homology a

theorem fg_coeffH_of_isZero (X : SSet.{u}) {M : ModuleCat.{u} R} (hM : IsZero M) (a : ℕ) :
    FGM (coeffH X M a) :=
  fgm_of_isZero ((HomologicalComplex.homologyFunctor _ _ a).map_isZero
    ((coeffFunctor X).map_isZero hM))

section Free

/-- The split short exact sequence `R → R^{r+1} → R^r` (`x ↦ (x, 0, …, 0)`, `v ↦ v ∘ succ`). -/
noncomputable def consSES (r : ℕ) : ShortComplex (ModuleCat.{u} R) where
  X₁ := ModuleCat.of R R
  X₂ := ModuleCat.of R (Fin (r + 1) → R)
  X₃ := ModuleCat.of R (Fin r → R)
  f := ModuleCat.ofHom
    { toFun := fun x => Fin.cons x 0
      map_add' := fun x y => by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      map_smul' := fun c x => by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp }
  g := ModuleCat.ofHom
    { toFun := fun v => fun j => v j.succ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  zero := by
    ext x
    rfl

theorem consSES_shortExact (r : ℕ) : (consSES (R := R) r).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro v hv
    refine ⟨v 0, funext fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · have := congrFun hv j
      change (0 : R) = v j.succ
      exact this.symm
  · rw [ModuleCat.mono_iff_injective]
    exact fun x y h => congrFun h 0
  · rw [ModuleCat.epi_iff_surjective]
    intro v
    exact ⟨Fin.cons 0 v, rfl⟩

variable (X : SSet.{u})

theorem fg_coeffH_free (a : ℕ) (hX : FGM (coeffH X (ModuleCat.of R R) a)) (r : ℕ) :
    FGM (coeffH X (ModuleCat.of R (Fin r → R)) a) := by
  induction r with
  | zero =>
    have : Subsingleton (Fin 0 → R) := inferInstance
    exact fg_coeffH_of_isZero X (ModuleCat.isZero_of_subsingleton _) a
  | succ r ih =>
    exact fg_homology_X₂ (coeffFunctor_shortExact X (consSES_shortExact r)) a hX ih

end Free

theorem exists_surjection (M : ModuleCat.{u} R) (hM : FGM M) :
    ∃ (r : ℕ) (f : (Fin r → R) →ₗ[R] M), Function.Surjective f := by
  have : Module.Finite ℤ M := (fg_iff_moduleFinite).1 hM
  have : Module.Finite R M := Module.Finite.of_restrictScalars_finite ℤ R M
  exact Module.Finite.exists_fin' R M

theorem fg_pi [hR : Fact (AddGroup.FG R)] (r : ℕ) : AddGroup.FG (Fin r → R) := by
  have : Module.Finite ℤ R := (fg_iff_moduleFinite).1 hR.out
  exact (fg_iff_moduleFinite).2 inferInstance

/-- The presentation `0 → ker f → R^r → M → 0` of a surjection. -/
noncomputable def presSES {M : ModuleCat.{u} R} {r : ℕ} (f : (Fin r → R) →ₗ[R] M) :
    ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (ModuleCat.ofHom (LinearMap.ker f).subtype) (ModuleCat.ofHom f)
    (by ext x; exact x.2)

theorem presSES_shortExact {M : ModuleCat.{u} R} {r : ℕ} (f : (Fin r → R) →ₗ[R] M)
    (hf : Function.Surjective f) : (presSES f).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    exact fun v hv => ⟨⟨v, hv⟩, rfl⟩
  · rw [ModuleCat.mono_iff_injective]; exact Subtype.val_injective
  · rw [ModuleCat.epi_iff_surjective]; exact hf

/-- **Finitely generated coefficients, degreewise bounded.** If `H_j(X; R)` is finitely generated for
`j ≤ a`, then `H_a(X; M)` is finitely generated for every additively finitely generated `M`. -/
theorem fg_coeffH [Fact (AddGroup.FG R)] (X : SSet.{u}) :
    ∀ (a : ℕ), (∀ j ≤ a, FGM (coeffH X (ModuleCat.of R R) j)) →
      ∀ (M : ModuleCat.{u} R), FGM M → FGM (coeffH X M a) := by
  intro a
  induction a with
  | zero =>
    intro hX M hM
    obtain ⟨r, f, hf⟩ := exists_surjection M hM
    exact fg_homology_X₃_zero (coeffFunctor_shortExact X (presSES_shortExact f hf))
      (fg_coeffH_free X 0 (hX 0 le_rfl) r)
  | succ a ih =>
    intro hX M hM
    obtain ⟨r, f, hf⟩ := exists_surjection M hM
    have hK : FGM (ModuleCat.of R (LinearMap.ker f)) :=
      fg_of_injective (LinearMap.ker f).subtype.toAddMonoidHom Subtype.val_injective (fg_pi r)
    exact fg_homology_X₃_succ (coeffFunctor_shortExact X (presSES_shortExact f hf)) a
      (fg_coeffH_free X (a + 1) (hX (a + 1) le_rfl) r)
      (ih (fun j hj => hX j (by omega)) _ hK)

/-- The normalized version. -/
theorem fg_homology_normalized_coeff [Fact (AddGroup.FG R)] (X : SSet.{u}) (a : ℕ)
    (hX : ∀ j ≤ a, FGM ((X.normalizedChainComplex (ModuleCat.of R R)).homology j))
    (M : ModuleCat.{u} R) (hM : FGM M) :
    FGM ((X.normalizedChainComplex M).homology a) := by
  have e : ∀ (N : ModuleCat.{u} R) a, coeffH X N a ≅ (X.normalizedChainComplex N).homology a :=
    fun N a => (X.homotopyEquivNormalizedChainComplex N).toHomologyIso a
  exact fgm_of_iso (e M a) (fg_coeffH X a (fun j hj => fgm_of_iso (e _ j).symm (hX j hj)) M hM)

end StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration
