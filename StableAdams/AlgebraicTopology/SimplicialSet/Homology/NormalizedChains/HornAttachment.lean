module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.BaseFiltration
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Normalized chains of a horn attachment

Let `Y` be the pushout of `φ : ∐ₐ Λ[n a, i a] ⟶ X` along `∐ₐ Λ[n a, i a] ⟶ ∐ₐ Δ[n a]`
(`A` arbitrary, `φ` arbitrary). We show that `j : X ⟶ Y` is a monomorphism, that
`N_k(j; R)` is injective, that the cokernel of `N_*(j; R)` is the explicit complex
`cellComplex` (free on `u_a` in degree `n a` and `v_a` in degree `n a - 1`, with
`d u_a = (-1)^{i_a} v_a`, `d v_a = 0`), that this complex has the contraction
`h v_a = (-1)^{i_a} u_a`, `h u_a = 0` when all `n a ≥ 1`, and hence that `N_*(j; R)` and
`C_*(j; R)` are quasi-isomorphisms.
-/

open CategoryTheory Limits Opposite

open scoped Simplicial

universe u

namespace StableAdams.ArithmeticFractureSquare.SimplicialFiltration

open SSet

section TypesPushout

variable {X₁ X₂ X₃ X₄ : Type u} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}

/-- In a pushout square of types whose left map is injective, the bottom map is injective
at points outside the range of the left map. -/
theorem types_eq_of_isPushout_of_notMem_range (h : IsPushout t l r b)
    (hl : Function.Injective l) {x y : X₃} (hx : x ∉ Set.range l) (hxy : b x = b y) :
    x = y := by
  have : Mono l := (mono_iff_injective l).2 hl
  let e := IsColimit.coconePointUniqueUpToIso h.flip.isColimit
    (Types.Pushout.isColimitCocone l t)
  have he : ∀ z, e.hom (b z) = Types.Pushout.inl l t z := fun z =>
    ConcreteCategory.congr_hom (IsColimit.comp_coconePointUniqueUpToIso_hom h.flip.isColimit
      (Types.Pushout.isColimitCocone l t) WalkingSpan.left) z
  have h2 := congrArg e.hom hxy
  rw [he, he] at h2
  have h3 := (Types.Pushout.quot_mk_eq_iff l t (Sum.inl x) (Sum.inl y)).1 h2
  rw [Types.Pushout.inl_rel'_inl_iff] at h3
  rcases h3 with h3 | ⟨x₀, y₀, -, rfl, rfl⟩
  · exact h3
  · exact absurd ⟨x₀, rfl⟩ hx

theorem types_inr_injective_of_isPushout (h : IsPushout t l r b)
    (hl : Function.Injective l) : Function.Injective r :=
  Types.pushoutCocone_inr_injective_of_isColimit h.flip.isColimit hl

theorem types_eq_inr_iff_of_isPushout (h : IsPushout t l r b)
    (hl : Function.Injective l) (x : X₃) (y : X₂) :
    b x = r y ↔ ∃ s, l s = x ∧ t s = y :=
  Types.pushoutCocone_inl_eq_inr_iff_of_isColimit h.flip.isColimit hl x y

end TypesPushout

section StdSimplex

/-- The top simplex of `Δ[m]`, placed in degree `k = m`. -/
def topSimplex : ∀ {m k : ℕ}, m = k → (Δ[m] : SSet.{u}) _⦋k⦌
  | _, _, rfl => stdSimplex.objEquiv.symm (𝟙 _)

/-- The `i`-th face of the top simplex of `Δ[m]`, placed in degree `k = m - 1`. -/
def faceSimplex : ∀ {m k : ℕ} (_ : Fin (m + 1)), m = k + 1 → (Δ[m] : SSet.{u}) _⦋k⦌
  | _, _, i, rfl => stdSimplex.objEquiv.symm (SimplexCategory.δ i)

theorem topSimplex_notMem_horn {m k : ℕ} (i : Fin (m + 1)) (h : m = k) :
    topSimplex.{u} h ∉ (horn.{u} m i).obj (op ⦋k⦌) := by
  subst h; exact objEquiv_symm_notMem_horn_of_isIso i (𝟙 _)

theorem faceSimplex_notMem_horn {m k : ℕ} (i : Fin (m + 1)) (h : m = k + 1) :
    faceSimplex.{u} i h ∉ (horn.{u} m i).obj (op ⦋k⦌) := by
  subst h; exact (objEquiv_symm_δ_notMem_horn_iff i i).2 rfl

theorem topSimplex_mem_nonDegenerate {m k : ℕ} (h : m = k) :
    topSimplex.{u} h ∈ (Δ[m] : SSet.{u}).nonDegenerate k := by
  subst h; exact stdSimplex.objEquiv_symm_id_mem_nonDegenerate m

theorem faceSimplex_mem_nonDegenerate {m k : ℕ} (i : Fin (m + 1)) (h : m = k + 1) :
    faceSimplex.{u} i h ∈ (Δ[m] : SSet.{u}).nonDegenerate k := by
  subst h
  rw [faceSimplex, stdSimplex.objEquiv_symm_mem_nonDegenerate_iff_mono]
  infer_instance

/-- The nondegenerate simplices of `Δ[m]` outside `Λ[m, i]` are the top simplex and its
`i`-th face. -/
theorem eq_top_or_face_of_notMem_horn {m k : ℕ} (i : Fin (m + 1)) (β : (Δ[m] : SSet.{u}) _⦋k⦌)
    (hβ : β ∈ (Δ[m] : SSet.{u}).nonDegenerate k) (hh : β ∉ (horn.{u} m i).obj (op ⦋k⦌)) :
    (∃ h : m = k, β = topSimplex h) ∨ (∃ h : m = k + 1, β = faceSimplex i h) := by
  obtain ⟨f, rfl⟩ := stdSimplex.objEquiv.symm.surjective β
  rw [stdSimplex.objEquiv_symm_mem_nonDegenerate_iff_mono] at hβ
  have hle := SimplexCategory.len_le_of_mono f
  simp only at hle
  rcases (show m = k ∨ m = k + 1 ∨ k + 1 < m by omega) with h | h | h
  · subst h
    exact Or.inl ⟨rfl, by rw [SimplexCategory.eq_id_of_mono f]; rfl⟩
  · subst h
    obtain ⟨j, rfl⟩ := SimplexCategory.eq_δ_of_mono f
    obtain rfl : j = i := (objEquiv_symm_δ_notMem_horn_iff j i).1 hh
    exact Or.inr ⟨rfl, rfl⟩
  · exact absurd (by rw [horn_obj_eq_univ i k h]; trivial) hh

theorem δ_topSimplex_mem_horn {k : ℕ} (i l : Fin (k + 2)) (hl : l ≠ i) :
    (Δ[k + 1] : SSet.{u}).δ l (topSimplex rfl) ∈ (horn.{u} (k + 1) i).obj (op ⦋k⦌) := by
  have : (Δ[k + 1] : SSet.{u}).δ l (topSimplex rfl) =
      stdSimplex.objEquiv.symm (SimplexCategory.δ l) := by
    simp [topSimplex]
  rw [this]
  exact (objEquiv_symm_δ_mem_horn_iff l i).2 hl

theorem δ_topSimplex_self {k : ℕ} (i : Fin (k + 2)) :
    (Δ[k + 1] : SSet.{u}).δ i (topSimplex rfl) = faceSimplex i rfl := by
  simp [topSimplex, faceSimplex]

theorem δ_faceSimplex_mem_horn {k : ℕ} (i : Fin (k + 3)) (l : Fin (k + 2)) :
    (Δ[k + 2] : SSet.{u}).δ l (faceSimplex i rfl) ∈ (horn.{u} (k + 2) i).obj (op ⦋k⦌) := by
  rw [faceSimplex, stdSimplex.δ_objEquiv_symm_apply, mem_horn_iff_notMem_range]
  refine ⟨i.succAbove l, Fin.succAbove_ne i l, ?_⟩
  rintro ⟨x, hx⟩
  have hx' : i.succAbove (l.succAbove x) = i.succAbove l := hx
  exact Fin.succAbove_ne l x (Fin.succAbove_right_injective hx')

theorem δ_topSimplex_mem_horn_of_ne {m k : ℕ} (i : Fin (m + 1)) (h : m = k + 1)
    (l : Fin (k + 2)) (hl : (l : ℕ) ≠ i) :
    (Δ[m] : SSet.{u}).δ l (topSimplex h) ∈ (horn.{u} m i).obj (op ⦋k⦌) := by
  subst h
  exact δ_topSimplex_mem_horn i l (fun e => hl (by rw [e]))

theorem δ_topSimplex_of_eq {m k : ℕ} (i : Fin (m + 1)) (h : m = k + 1)
    (l : Fin (k + 2)) (hl : (l : ℕ) = i) :
    (Δ[m] : SSet.{u}).δ l (topSimplex h) = faceSimplex i h := by
  subst h
  obtain rfl : l = i := Fin.ext hl
  exact δ_topSimplex_self l

theorem δ_faceSimplex_mem_horn' {m k : ℕ} (i : Fin (m + 1)) (h : m = k + 1 + 1)
    (l : Fin (k + 2)) :
    (Δ[m] : SSet.{u}).δ l (faceSimplex i h) ∈ (horn.{u} m i).obj (op ⦋k⦌) := by
  subst h
  exact δ_faceSimplex_mem_horn i l

end StdSimplex

section Basis

variable (R : Type u) [CommRing R]

open Classical in
/-- The coordinate functional of a nondegenerate simplex on normalized chains. -/
noncomputable def chainCoord (Z : SSet.{u}) (k : ℕ) (x : Z.nonDegenerate k) :
    (Z.normalizedChainComplex (ModuleCat.of R R)).X k ⟶ ModuleCat.of R R :=
  Cofan.IsColimit.desc (Z.isColimitCofanNormalizedChainComplex (ModuleCat.of R R) k)
    (fun y => if y = x then 𝟙 _ else 0)

open Classical in
theorem chainCoord_chain (Z : SSet.{u}) (k : ℕ) (x y : Z.nonDegenerate k) :
    (chainCoord R Z k x).hom (chain R y.1) = if y = x then 1 else 0 := by
  have := Cofan.IsColimit.fac (Z.isColimitCofanNormalizedChainComplex (ModuleCat.of R R) k)
    (fun y => if y = x then 𝟙 _ else 0) y
  rw [chain, ← ModuleCat.comp_apply]
  change (Z.ιNormalizedChainComplex y.1 ≫ chainCoord R Z k x).hom 1 = _
  rw [chainCoord]
  change Z.ιNormalizedChainComplex y.1 ≫ _ = _ at this
  rw [this]
  split_ifs <;> simp

/-- The nondegenerate simplices form a basis of the normalized chains. -/
noncomputable def chainBasis (Z : SSet.{u}) (k : ℕ) :
    Module.Basis (Z.nonDegenerate k) R ((Z.normalizedChainComplex (ModuleCat.of R R)).X k) :=
  Module.Basis.mk (v := fun x => chain R x.1)
    (by
      rw [linearIndependent_iff']
      intro s g hg x hx
      have := congrArg (chainCoord R Z k x).hom hg
      rw [map_sum, Finset.sum_eq_single x] at this
      · rw [map_smul, chainCoord_chain, ite_eq_left rfl, smul_eq_mul, mul_one] at this
        simpa using this
      · intro y _ hy
        rw [map_smul, chainCoord_chain, ite_eq_right hy, smul_zero]
      · intro h; exact absurd hx h)
    (by
      rw [← span_chain_nonDegenerate R Z k]
      refine Submodule.span_mono ?_
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩)

@[simp]
theorem chainBasis_apply (Z : SSet.{u}) (k : ℕ) (x : Z.nonDegenerate k) :
    chainBasis R Z k x = chain R x.1 := by
  simp [chainBasis]

theorem chain_eq_zero_of_degenerate {Z : SSet.{u}} {k : ℕ} (x : Z _⦋k⦌)
    (hx : x ∈ Z.degenerate k) : chain R x = 0 := by
  rw [chain, ιNormalizedChainComplex_eq_zero _ _ hx]
  rfl

end Basis

section SigmaApp

variable {A : Type u} (F : A → SSet.{u})

/-- Coproducts of simplicial sets are computed degreewise. -/
noncomputable def sigmaAppIsColimit (k : ℕ) :
    IsColimit (Cofan.mk ((∐ F).obj (op ⦋k⦌)) fun a => (Sigma.ι F a).app (op ⦋k⦌) :
      Cofan fun a => (F a).obj (op ⦋k⦌)) :=
  isColimitCofanMkObjOfIsColimit ((evaluation _ _).obj (op ⦋k⦌)) F (Sigma.ι F)
    (coproductIsCoproduct F)

theorem sigma_app_surjective {k : ℕ} (z : (∐ F).obj (op ⦋k⦌)) :
    ∃ a y, (Sigma.ι F a).app (op ⦋k⦌) y = z :=
  Cofan.inj_jointly_surjective_of_isColimit (sigmaAppIsColimit F k) z

theorem sigma_app_eq_iff {k : ℕ} {a b : A} (y : (F a).obj (op ⦋k⦌)) (y' : (F b).obj (op ⦋k⦌)) :
    (Sigma.ι F a).app (op ⦋k⦌) y = (Sigma.ι F b).app (op ⦋k⦌) y' ↔
      ∃ h : a = b, y' = cast (by rw [h]) y :=
  Cofan.inj_apply_eq_iff_of_isColimit (sigmaAppIsColimit F k) y y'

end SigmaApp

section Attachment

variable {A : Type u} (n : A → ℕ) (i : ∀ a, Fin (n a + 1)) {X : SSet.{u}}
  (φ : (∐ fun a => (Λ[n a, i a] : SSet.{u})) ⟶ X)

/-- The coproduct of the horn inclusions `∐ Λ[n a, i a] ⟶ ∐ Δ[n a]`. -/
noncomputable abbrev hornCoprodInc :
    (∐ fun a => (Λ[n a, i a] : SSet.{u})) ⟶ ∐ fun a => (Δ[n a] : SSet.{u}) :=
  Limits.Sigma.map fun a => Λ[n a, i a].ι

/-- The simplicial set `Y` obtained by attaching the simplices along the horns. -/
noncomputable abbrev attach : SSet.{u} := pushout φ (hornCoprodInc n i)

/-- The inclusion `j : X ⟶ Y`. -/
noncomputable abbrev attachInl : X ⟶ attach n i φ := pushout.inl _ _

/-- The characteristic map of the `a`-th attached simplex. -/
noncomputable abbrev cell (a : A) : (Δ[n a] : SSet.{u}) ⟶ attach n i φ :=
  Sigma.ι (fun a => (Δ[n a] : SSet.{u})) a ≫ pushout.inr _ _

theorem isPushout_app (k : ℕ) :
    IsPushout (φ.app (op ⦋k⦌)) ((hornCoprodInc n i).app (op ⦋k⦌))
      ((attachInl n i φ).app (op ⦋k⦌)) ((pushout.inr φ (hornCoprodInc n i)).app (op ⦋k⦌)) :=
  (IsPushout.of_hasPushout φ (hornCoprodInc n i)).map ((evaluation _ _).obj (op ⦋k⦌))

theorem hornCoprodInc_app_ι {k : ℕ} (a : A) (y : (Λ[n a, i a] : SSet.{u}).obj (op ⦋k⦌)) :
    (hornCoprodInc n i).app (op ⦋k⦌) ((Sigma.ι (fun a => (Λ[n a, i a] : SSet.{u})) a).app _ y) =
      (Sigma.ι (fun a => (Δ[n a] : SSet.{u})) a).app _ (Λ[n a, i a].ι.app _ y) := by
  change ((Sigma.ι (fun a => (Λ[n a, i a] : SSet.{u})) a ≫ hornCoprodInc n i).app _) y = _
  rw [Limits.Sigma.ι_map]
  rfl

theorem hornCoprodInc_app_injective (k : ℕ) :
    Function.Injective ((hornCoprodInc n i).app (op ⦋k⦌)) := by
  intro z z' h
  obtain ⟨a, y, rfl⟩ := sigma_app_surjective _ z
  obtain ⟨b, y', rfl⟩ := sigma_app_surjective _ z'
  rw [hornCoprodInc_app_ι, hornCoprodInc_app_ι] at h
  obtain ⟨rfl, h⟩ := (sigma_app_eq_iff _ _ _).1 h
  obtain rfl : y = y' := Subtype.ext h.symm
  rfl

theorem mem_range_hornCoprodInc_iff {k : ℕ} (a : A) (β : (Δ[n a] : SSet.{u}).obj (op ⦋k⦌)) :
    (Sigma.ι (fun a => (Δ[n a] : SSet.{u})) a).app _ β ∈
        Set.range ((hornCoprodInc n i).app (op ⦋k⦌)) ↔
      β ∈ (horn.{u} (n a) (i a)).obj (op ⦋k⦌) := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨b, y, rfl⟩ := sigma_app_surjective _ z
    rw [hornCoprodInc_app_ι] at hz
    obtain ⟨rfl, rfl⟩ := (sigma_app_eq_iff _ _ _).1 hz
    exact y.2
  · intro hβ
    exact ⟨_, hornCoprodInc_app_ι n i a ⟨β, hβ⟩⟩

theorem attachInl_app_injective (k : ℕ) :
    Function.Injective ((attachInl n i φ).app (op ⦋k⦌)) :=
  types_inr_injective_of_isPushout (isPushout_app n i φ k) (hornCoprodInc_app_injective n i k)

instance mono_attachInl : Mono (attachInl n i φ) := by
  rw [NatTrans.mono_iff_mono_app]
  intro k
  induction k using Opposite.rec with | _ k
  induction k using SimplexCategory.rec with | _ k
  exact (mono_iff_injective _).2 (attachInl_app_injective n i φ k)

theorem cell_app_ι {k : ℕ} (a : A) (y : (Λ[n a, i a] : SSet.{u}) _⦋k⦌) :
    (cell n i φ a).app _ (Λ[n a, i a].ι.app _ y) = (attachInl n i φ).app _
      (φ.app _ ((Sigma.ι (fun a => (Λ[n a, i a] : SSet.{u})) a).app _ y)) := by
  have := congrArg (fun f => f.app (op ⦋k⦌)
    ((Sigma.ι (fun a => (Λ[n a, i a] : SSet.{u})) a).app _ y))
    (pushout.condition (f := φ) (g := hornCoprodInc n i))
  simp only [NatTrans.comp_app_apply] at this
  rw [this, hornCoprodInc_app_ι]
  rfl

theorem cell_app_of_mem_horn {k : ℕ} (a : A) (β : (Δ[n a] : SSet.{u}).obj (op ⦋k⦌))
    (hβ : β ∈ (horn.{u} (n a) (i a)).obj (op ⦋k⦌)) :
    ∃ x, (cell n i φ a).app _ β = (attachInl n i φ).app _ x :=
  ⟨_, cell_app_ι n i φ a ⟨β, hβ⟩⟩

theorem cell_app_notMem_range {k : ℕ} (a : A) (β : (Δ[n a] : SSet.{u}).obj (op ⦋k⦌))
    (hβ : β ∉ (horn.{u} (n a) (i a)).obj (op ⦋k⦌)) (x : X.obj (op ⦋k⦌)) :
    (cell n i φ a).app _ β ≠ (attachInl n i φ).app _ x := by
  intro h
  obtain ⟨s, hs, -⟩ := (types_eq_inr_iff_of_isPushout (isPushout_app n i φ k)
    (hornCoprodInc_app_injective n i k) _ x).1 h
  exact hβ ((mem_range_hornCoprodInc_iff n i a β).1 ⟨s, hs⟩)

theorem cell_app_injective {k : ℕ} {a b : A} (β : (Δ[n a] : SSet.{u}).obj (op ⦋k⦌))
    (β' : (Δ[n b] : SSet.{u}).obj (op ⦋k⦌))
    (hβ : β ∉ (horn.{u} (n a) (i a)).obj (op ⦋k⦌))
    (h : (cell n i φ a).app _ β = (cell n i φ b).app _ β') :
    ∃ h : a = b, β' = cast (by rw [h]) β := by
  have := types_eq_of_isPushout_of_notMem_range (isPushout_app n i φ k)
    (hornCoprodInc_app_injective n i k)
    (fun hh => hβ ((mem_range_hornCoprodInc_iff n i a β).1 hh)) h
  exact (sigma_app_eq_iff _ _ _).1 this

theorem attach_cases {k : ℕ} (y : (attach n i φ).obj (op ⦋k⦌)) :
    (∃ x, (attachInl n i φ).app _ x = y) ∨
      ∃ a β, β ∉ (horn.{u} (n a) (i a)).obj (op ⦋k⦌) ∧ (cell n i φ a).app _ β = y := by
  rcases Types.eq_or_eq_of_isPushout' (isPushout_app n i φ k) y with h | ⟨z, rfl, hz⟩
  · exact Or.inl h
  · obtain ⟨a, β, rfl⟩ := sigma_app_surjective _ z
    exact Or.inr ⟨a, β, fun hh => hz ((mem_range_hornCoprodInc_iff n i a β).2 hh), rfl⟩

theorem cell_app_mem_nonDegenerate {k : ℕ} (a : A) (β : (Δ[n a] : SSet.{u}).obj (op ⦋k⦌))
    (hβ : β ∉ (horn.{u} (n a) (i a)).obj (op ⦋k⦌))
    (hβ' : β ∈ (Δ[n a] : SSet.{u}).nonDegenerate k) :
    (cell n i φ a).app _ β ∈ (attach n i φ).nonDegenerate k := by
  rw [mem_nonDegenerate_iff_notMem_degenerate]
  intro hd
  obtain _ | k := k
  · simp at hd
  rw [degenerate_eq_iUnion_range_σ] at hd
  simp only [Set.mem_iUnion, Set.mem_range] at hd
  obtain ⟨l, y, hy⟩ := hd
  have hy' : y = (attach n i φ).δ l.castSucc ((cell n i φ a).app _ β) := by
    rw [← hy, δ_comp_σ_self_apply]
  rw [← δ_naturality_apply] at hy'
  rw [hy', ← σ_naturality_apply] at hy
  rcases cell_app_injective n i φ β _ hβ hy.symm with ⟨_, h⟩
  rw [mem_nonDegenerate_iff_notMem_degenerate] at hβ'
  apply hβ'
  rw [degenerate_eq_iUnion_range_σ]
  simp only [Set.mem_iUnion, Set.mem_range]
  exact ⟨l, _, h⟩

/-- The generators of the quotient in degree `k`: `u_a` for `n a = k` (left summand) and
`v_a` for `n a = k + 1` (right summand). -/
abbrev Gen (k : ℕ) : Type u := {a // n a = k} ⊕ {a // n a = k + 1}

/-- The new nondegenerate `k`-simplices of `Y`: the top simplex `u_a` of each attached
`Δ[n a]` with `n a = k`, and its `i a`-th face `v_a` when `n a = k + 1`. -/
noncomputable def newSimplex {k : ℕ} : Gen n k → (attach n i φ).obj (op ⦋k⦌)
  | Sum.inl a => (cell n i φ a.1).app _ (topSimplex a.2)
  | Sum.inr a => (cell n i φ a.1).app _ (faceSimplex (i a.1) a.2)

theorem newSimplex_ne_attachInl {k : ℕ} (e : Gen n k) (x : X.obj (op ⦋k⦌)) :
    newSimplex n i φ e ≠ (attachInl n i φ).app _ x := by
  rcases e with ⟨a, h⟩ | ⟨a, h⟩
  · exact cell_app_notMem_range n i φ a _ (topSimplex_notMem_horn _ h) x
  · exact cell_app_notMem_range n i φ a _ (faceSimplex_notMem_horn _ h) x

theorem newSimplex_injective {k : ℕ} : Function.Injective (newSimplex n i φ (k := k)) := by
  rintro (⟨a, h⟩ | ⟨a, h⟩) (⟨b, h'⟩ | ⟨b, h'⟩) he
  · rcases cell_app_injective n i φ _ _ (topSimplex_notMem_horn _ h) he with ⟨hab, _⟩
    exact congrArg Sum.inl (Subtype.ext hab)
  · rcases cell_app_injective n i φ _ _ (topSimplex_notMem_horn _ h) he with ⟨hab, _⟩
    have hab' : a = b := hab
    subst hab'
    omega
  · rcases cell_app_injective n i φ _ _ (faceSimplex_notMem_horn _ h) he with ⟨hab, _⟩
    have hab' : a = b := hab
    subst hab'
    omega
  · rcases cell_app_injective n i φ _ _ (faceSimplex_notMem_horn _ h) he with ⟨hab, _⟩
    exact congrArg Sum.inr (Subtype.ext hab)

theorem newSimplex_mem_nonDegenerate {k : ℕ} (e : Gen n k) :
    newSimplex n i φ e ∈ (attach n i φ).nonDegenerate k := by
  rcases e with ⟨a, h⟩ | ⟨a, h⟩
  · exact cell_app_mem_nonDegenerate n i φ a _ (topSimplex_notMem_horn _ h)
      (topSimplex_mem_nonDegenerate h)
  · exact cell_app_mem_nonDegenerate n i φ a _ (faceSimplex_notMem_horn _ h)
      (faceSimplex_mem_nonDegenerate _ h)

/-- The nondegenerate simplices of `Y` are the old nondegenerate ones and the new ones. -/
theorem nonDegenerate_attach_cases {k : ℕ} (y : (attach n i φ).obj (op ⦋k⦌))
    (hy : y ∈ (attach n i φ).nonDegenerate k) :
    (∃ x ∈ X.nonDegenerate k, (attachInl n i φ).app _ x = y) ∨
      ∃ e, newSimplex n i φ e = y := by
  rcases attach_cases n i φ y with ⟨x, rfl⟩ | ⟨a, β, hβ, rfl⟩
  · exact Or.inl ⟨x, (nonDegenerate_iff_of_mono (attachInl n i φ) x).1 hy, rfl⟩
  · right
    have hβ' : β ∈ (Δ[n a] : SSet.{u}).nonDegenerate k := by
      rw [mem_nonDegenerate_iff_notMem_degenerate] at hy ⊢
      exact fun hd => hy (degenerate_app_apply hd _)
    rcases eq_top_or_face_of_notMem_horn (i a) β hβ' hβ with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact ⟨Sum.inl ⟨a, h⟩, rfl⟩
    · exact ⟨Sum.inr ⟨a, h⟩, rfl⟩

end Attachment

section CellComplex

variable {A : Type u} (n : A → ℕ) (i : ∀ a, Fin (n a + 1)) (R : Type u) [CommRing R]

/-- The differential on generators: `d u_a = (-1)^{i_a} v_a` and `d v_a = 0`. -/
noncomputable def cellDiffGen (k : ℕ) : Gen n (k + 1) → (Gen n k →₀ R)
  | Sum.inl a => ((-1 : R) ^ (i a.1 : ℕ)) • Finsupp.single (Sum.inr a) 1
  | Sum.inr _ => 0

/-- The differential `E_{k+1} → E_k` of the explicit quotient complex. -/
noncomputable def cellDiff (k : ℕ) : (Gen n (k + 1) →₀ R) →ₗ[R] (Gen n k →₀ R) :=
  Finsupp.linearCombination R (cellDiffGen n i R k)

theorem cellDiff_single_inl (k : ℕ) (a : {a // n a = k + 1}) :
    cellDiff n i R k (Finsupp.single (Sum.inl a) 1) =
      ((-1 : R) ^ (i a.1 : ℕ)) • Finsupp.single (Sum.inr a) 1 := by
  simp [cellDiff, cellDiffGen]

theorem cellDiff_single_inr (k : ℕ) (a : {a // n a = k + 1 + 1}) :
    cellDiff n i R k (Finsupp.single (Sum.inr a) 1) = 0 := by
  simp [cellDiff, cellDiffGen]

theorem cellDiff_comp (k : ℕ) : cellDiff n i R k ∘ₗ cellDiff n i R (k + 1) = 0 := by
  refine Finsupp.lhom_ext' fun e => LinearMap.ext_ring ?_
  rcases e with a | a
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, cellDiff_single_inl,
      map_smul, cellDiff_single_inr, smul_zero]
    rfl
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, cellDiff_single_inr,
      map_zero]
    rfl

/-- The explicit quotient complex `⨁_a (R u_a ⊕ R v_a)`: in degree `k` it is free on the
`u_a` with `n a = k` and the `v_a` with `n a = k + 1`, with `d u_a = (-1)^{i_a} v_a`,
`d v_a = 0`. -/
noncomputable def cellComplex : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (fun k => ModuleCat.of R (Gen n k →₀ R))
    (fun k => ModuleCat.ofHom (cellDiff n i R k))
    (fun k => by
      ext1
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_zero]
      exact cellDiff_comp n i R k)

theorem cellComplex_d (k : ℕ) :
    (cellComplex n i R).d (k + 1) k = ModuleCat.ofHom (cellDiff n i R k) :=
  ChainComplex.of_d (fun k => ModuleCat.of R (Gen n k →₀ R))
    (fun k => ModuleCat.ofHom (cellDiff n i R k)) k

/-- The contraction on generators: `h v_a = (-1)^{i_a} u_a` and `h u_a = 0`. -/
noncomputable def cellContractGen (k : ℕ) : Gen n k → (Gen n (k + 1) →₀ R)
  | Sum.inl _ => 0
  | Sum.inr a => ((-1 : R) ^ (i a.1 : ℕ)) • Finsupp.single (Sum.inl a) 1

/-- The contraction `h : E_k → E_{k+1}`. -/
noncomputable def cellContract (k : ℕ) : (Gen n k →₀ R) →ₗ[R] (Gen n (k + 1) →₀ R) :=
  Finsupp.linearCombination R (cellContractGen n i R k)

theorem cellContract_single_inl (k : ℕ) (a : {a // n a = k}) :
    cellContract n i R k (Finsupp.single (Sum.inl a) 1) = 0 := by
  simp [cellContract, cellContractGen]

theorem cellContract_single_inr (k : ℕ) (a : {a // n a = k + 1}) :
    cellContract n i R k (Finsupp.single (Sum.inr a) 1) =
      ((-1 : R) ^ (i a.1 : ℕ)) • Finsupp.single (Sum.inl a) 1 := by
  simp [cellContract, cellContractGen]

theorem neg_one_pow_smul_smul {M : Type*} [AddCommGroup M] [Module R M] (m : ℕ) (x : M) :
    ((-1 : R) ^ m) • ((-1 : R) ^ m) • x = x := by
  rw [smul_smul, ← mul_pow]
  simp

theorem cellContract_succ_spec (k : ℕ) :
    cellDiff n i R (k + 1) ∘ₗ cellContract n i R (k + 1) +
      cellContract n i R k ∘ₗ cellDiff n i R k = LinearMap.id := by
  refine Finsupp.lhom_ext' fun e => LinearMap.ext_ring ?_
  rcases e with a | a
  · simp only [LinearMap.comp_apply, LinearMap.add_apply, Finsupp.lsingle_apply,
      LinearMap.id_apply]
    rw [cellContract_single_inl, map_zero, zero_add, cellDiff_single_inl,
      map_smul, cellContract_single_inr, neg_one_pow_smul_smul]
  · simp only [LinearMap.comp_apply, LinearMap.add_apply, Finsupp.lsingle_apply,
      LinearMap.id_apply]
    rw [cellContract_single_inr, map_smul, cellDiff_single_inl,
      neg_one_pow_smul_smul, cellDiff_single_inr, map_zero, add_zero]

theorem cellContract_zero_spec (hn : ∀ a, 1 ≤ n a) :
    cellDiff n i R 0 ∘ₗ cellContract n i R 0 = LinearMap.id := by
  refine Finsupp.lhom_ext' fun e => LinearMap.ext_ring ?_
  rcases e with a | a
  · exact absurd a.2 (by have := hn a.1; omega)
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
      cellContract_single_inr, map_smul, cellDiff_single_inl, neg_one_pow_smul_smul]
    rfl

/-- The contraction as homotopy data. -/
noncomputable def cellContractHom : ∀ (k j : ℕ) (_ : (ComplexShape.down ℕ).Rel j k),
    (cellComplex n i R).X k ⟶ (cellComplex n i R).X j
  | k, _, rfl => ModuleCat.ofHom (cellContract n i R k)

theorem cellContractHom_eq (k : ℕ) :
    cellContractHom n i R k (k + 1) rfl = ModuleCat.ofHom (cellContract n i R k) := by
  rfl

/-- The quotient complex is contractible: `d h + h d = id`. -/
noncomputable def cellComplexContraction (hn : ∀ a, 1 ≤ n a) :
    Homotopy (𝟙 (cellComplex n i R)) 0 :=
  (Homotopy.ofEq (by
    refine HomologicalComplex.hom_ext _ _ fun k => ?_
    rcases k with _ | k
    · rw [Homotopy.nullHomotopicMap'_f_of_not_rel_left (k₁ := 0 + 1) rfl (by simp),
        cellContractHom_eq, cellComplex_d]
      ext1
      exact (cellContract_zero_spec n i R hn).symm
    · rw [Homotopy.nullHomotopicMap'_f (k₂ := k + 1 + 1) (k₀ := k) rfl rfl,
        cellContractHom_eq, cellContractHom_eq, cellComplex_d, cellComplex_d]
      ext1
      exact ((add_comm (cellContract n i R k ∘ₗ cellDiff n i R k)
        (cellDiff n i R (k + 1) ∘ₗ cellContract n i R (k + 1))).trans
        (cellContract_succ_spec n i R k)).symm)).trans
    (Homotopy.nullHomotopy' (cellContractHom n i R))

theorem cellComplex_acyclic (hn : ∀ a, 1 ≤ n a) : (cellComplex n i R).Acyclic := by
  intro k
  rw [HomologicalComplex.exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero,
    ← HomologicalComplex.homologyMap_id, (cellComplexContraction n i R hn).homologyMap_eq,
    HomologicalComplex.homologyMap_zero]

end CellComplex

section ChainLemmas

variable (R : Type u) [CommRing R]

theorem chain_d {Z : SSet.{u}} {k : ℕ} (z : Z _⦋k + 1⦌) :
    ((Z.normalizedChainComplex (ModuleCat.of R R)).d (k + 1) k).hom (chain R z) =
      ∑ l : Fin (k + 2), ((-1 : ℤ) ^ (l : ℕ)) • chain R (Z.δ l z) := by
  rw [chain, ← ModuleCat.comp_apply, ιNormalizedChainComplex_d]
  simp [chain]

end ChainLemmas

section Chains

variable {A : Type u} (n : A → ℕ) (i : ∀ a, Fin (n a + 1)) {X : SSet.{u}}
  (φ : (∐ fun a => (Λ[n a, i a] : SSet.{u})) ⟶ X) (R : Type u) [CommRing R]

/-- `N_k(j) : N_k(X) → N_k(Y)` as a linear map. -/
noncomputable abbrev inclMap (k : ℕ) :
    (X.normalizedChainComplex (ModuleCat.of R R)).X k →ₗ[R]
      ((attach n i φ).normalizedChainComplex (ModuleCat.of R R)).X k :=
  ((normalizedChainComplexMap (attachInl n i φ) (ModuleCat.of R R)).f k).hom

open Classical in
/-- The quotient map `N_k(Y) → E_k`: new generators to themselves, old simplices to zero. -/
noncomputable def quotMap (k : ℕ) :
    ((attach n i φ).normalizedChainComplex (ModuleCat.of R R)).X k →ₗ[R] (Gen n k →₀ R) :=
  (chainBasis R (attach n i φ) k).constr R fun y =>
    if h : ∃ e, newSimplex n i φ e = y.1 then Finsupp.single h.choose 1 else 0

open Classical in
/-- A retraction `N_k(Y) → N_k(X)` of `N_k(j)`. -/
noncomputable def retrMap (k : ℕ) :
    ((attach n i φ).normalizedChainComplex (ModuleCat.of R R)).X k →ₗ[R]
      (X.normalizedChainComplex (ModuleCat.of R R)).X k :=
  (chainBasis R (attach n i φ) k).constr R fun y =>
    if h : ∃ x, (attachInl n i φ).app _ x = y.1 then chain R h.choose else 0

/-- A section `E_k → N_k(Y)` of the quotient map. -/
noncomputable def sectMap (k : ℕ) :
    (Gen n k →₀ R) →ₗ[R] ((attach n i φ).normalizedChainComplex (ModuleCat.of R R)).X k :=
  Finsupp.linearCombination R fun e => chain R (newSimplex n i φ e)

theorem inclMap_chain {k : ℕ} (x : X _⦋k⦌) :
    inclMap n i φ R k (chain R x) = chain R ((attachInl n i φ).app _ x) :=
  chain_map R _ x

theorem quotMap_chain_inl {k : ℕ} (x : X _⦋k⦌) :
    quotMap n i φ R k (chain R ((attachInl n i φ).app _ x)) = 0 := by
  by_cases hx : (attachInl n i φ).app _ x ∈ (attach n i φ).nonDegenerate k
  · rw [← chainBasis_apply R _ k ⟨_, hx⟩, quotMap, Module.Basis.constr_basis, dite_eq_right]
    rintro ⟨e, he⟩
    exact newSimplex_ne_attachInl n i φ e x he
  · rw [chain_eq_zero_of_degenerate R _ (by rwa [mem_degenerate_iff_notMem_nonDegenerate]),
      map_zero]

theorem quotMap_chain_new {k : ℕ} (e : Gen n k) :
    quotMap n i φ R k (chain R (newSimplex n i φ e)) = Finsupp.single e 1 := by
  rw [← chainBasis_apply R _ k ⟨_, newSimplex_mem_nonDegenerate n i φ e⟩, quotMap,
    Module.Basis.constr_basis, dite_eq_left ⟨e, rfl⟩]
  congr 1
  exact newSimplex_injective n i φ (Exists.choose_spec (p := fun e' =>
    newSimplex n i φ e' = newSimplex n i φ e) ⟨e, rfl⟩)

theorem retrMap_chain_inl {k : ℕ} (x : X _⦋k⦌) :
    retrMap n i φ R k (chain R ((attachInl n i φ).app _ x)) = chain R x := by
  by_cases hx : x ∈ X.nonDegenerate k
  · have hx' := (nonDegenerate_iff_of_mono (attachInl n i φ) x).2 hx
    rw [← chainBasis_apply R _ k ⟨_, hx'⟩, retrMap, Module.Basis.constr_basis, dite_eq_left ⟨x, rfl⟩]
    congr 1
    exact attachInl_app_injective n i φ k (Exists.choose_spec (p := fun x' =>
      (attachInl n i φ).app _ x' = (attachInl n i φ).app _ x) ⟨x, rfl⟩)
  · rw [← mem_degenerate_iff_notMem_nonDegenerate] at hx
    rw [chain_eq_zero_of_degenerate R _ hx,
      chain_eq_zero_of_degenerate R _ (degenerate_app_apply hx _), map_zero]

theorem retrMap_chain_new {k : ℕ} (e : Gen n k) :
    retrMap n i φ R k (chain R (newSimplex n i φ e)) = 0 := by
  rw [← chainBasis_apply R _ k ⟨_, newSimplex_mem_nonDegenerate n i φ e⟩, retrMap,
    Module.Basis.constr_basis, dite_eq_right]
  rintro ⟨x, hx⟩
  exact newSimplex_ne_attachInl n i φ e x hx.symm

theorem sectMap_single {k : ℕ} (e : Gen n k) :
    sectMap n i φ R k (Finsupp.single e 1) = chain R (newSimplex n i φ e) := by
  simp [sectMap]

theorem retrMap_comp_inclMap (k : ℕ) :
    retrMap n i φ R k ∘ₗ inclMap n i φ R k = LinearMap.id := by
  refine (chainBasis R X k).ext fun x => ?_
  rw [LinearMap.comp_apply, chainBasis_apply, inclMap_chain, retrMap_chain_inl]
  rfl

theorem quotMap_comp_inclMap (k : ℕ) :
    quotMap n i φ R k ∘ₗ inclMap n i φ R k = 0 := by
  refine (chainBasis R X k).ext fun x => ?_
  rw [LinearMap.comp_apply, chainBasis_apply, inclMap_chain, quotMap_chain_inl]
  rfl

theorem quotMap_comp_sectMap (k : ℕ) :
    quotMap n i φ R k ∘ₗ sectMap n i φ R k = LinearMap.id := by
  refine Finsupp.lhom_ext' fun e => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply]
  rw [sectMap_single, quotMap_chain_new]

theorem inclMap_retrMap_add (k : ℕ) :
    inclMap n i φ R k ∘ₗ retrMap n i φ R k + sectMap n i φ R k ∘ₗ quotMap n i φ R k =
      LinearMap.id := by
  refine (chainBasis R _ k).ext fun y => ?_
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply,
    chainBasis_apply]
  rcases nonDegenerate_attach_cases n i φ y.1 y.2 with ⟨x, -, hx⟩ | ⟨e, he⟩
  · rw [← hx, retrMap_chain_inl, inclMap_chain, quotMap_chain_inl, map_zero, add_zero]
  · rw [← he, retrMap_chain_new, quotMap_chain_new, sectMap_single, map_zero, zero_add]

theorem quotMap_chain_cell_of_mem_horn {k : ℕ} (a : A) (β : (Δ[n a] : SSet.{u}).obj (op ⦋k⦌))
    (hβ : β ∈ (horn.{u} (n a) (i a)).obj (op ⦋k⦌)) :
    quotMap n i φ R k (chain R ((cell n i φ a).app _ β)) = 0 := by
  obtain ⟨x, hx⟩ := cell_app_of_mem_horn n i φ a β hβ
  rw [hx, quotMap_chain_inl]

theorem quotMap_d (k : ℕ) :
    quotMap n i φ R k ∘ₗ
        (((attach n i φ).normalizedChainComplex (ModuleCat.of R R)).d (k + 1) k).hom =
      cellDiff n i R k ∘ₗ quotMap n i φ R (k + 1) := by
  refine (chainBasis R _ (k + 1)).ext fun y => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, chainBasis_apply]
  rcases nonDegenerate_attach_cases n i φ y.1 y.2 with ⟨x, -, hx⟩ | ⟨e, he⟩
  · rw [← hx, quotMap_chain_inl, map_zero, ← inclMap_chain]
    have := congrArg (fun f => f.hom (chain R x))
      ((normalizedChainComplexMap (attachInl n i φ) (ModuleCat.of R R)).comm (k + 1) k)
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at this
    rw [inclMap, this]
    exact LinearMap.congr_fun (quotMap_comp_inclMap n i φ R k) _
  · rw [← he, quotMap_chain_new, chain_d, map_sum]
    rcases e with ⟨a, h⟩ | ⟨a, h⟩
    · rw [cellDiff_single_inl, Finset.sum_eq_single ⟨i a, by omega⟩]
      · rw [map_zsmul]
        change ((-1 : ℤ) ^ (i a : ℕ)) • quotMap n i φ R k (chain R
          ((attach n i φ).δ _ ((cell n i φ a).app _ (topSimplex h)))) = _
        rw [← δ_naturality_apply, δ_topSimplex_of_eq (i a) h _ rfl]
        change ((-1 : ℤ) ^ (i a : ℕ)) • quotMap n i φ R k (chain R
          (newSimplex n i φ (Sum.inr ⟨a, h⟩))) = _
        rw [quotMap_chain_new, ← Int.cast_smul_eq_zsmul R]
        simp
      · intro l _ hl
        rw [map_zsmul]
        change ((-1 : ℤ) ^ (l : ℕ)) • quotMap n i φ R k (chain R
          ((attach n i φ).δ _ ((cell n i φ a).app _ (topSimplex h)))) = 0
        rw [← δ_naturality_apply, quotMap_chain_cell_of_mem_horn n i φ R a _
          (δ_topSimplex_mem_horn_of_ne (i a) h l (fun e => hl (Fin.ext e))), smul_zero]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [cellDiff_single_inr]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [map_zsmul]
      change ((-1 : ℤ) ^ (l : ℕ)) • quotMap n i φ R k (chain R
        ((attach n i φ).δ _ ((cell n i φ a).app _ (faceSimplex (i a) h)))) = 0
      rw [← δ_naturality_apply, quotMap_chain_cell_of_mem_horn n i φ R a _
        (δ_faceSimplex_mem_horn' (i a) h l), smul_zero]

end Chains

section Main

variable {A : Type u} (n : A → ℕ) (i : ∀ a, Fin (n a + 1)) {X : SSet.{u}}
  (φ : (∐ fun a => (Λ[n a, i a] : SSet.{u})) ⟶ X) (R : Type u) [CommRing R]

/-- The quotient chain map `N_*(Y; R) ⟶ E`. -/
noncomputable def quotHom :
    (attach n i φ).normalizedChainComplex (ModuleCat.of R R) ⟶ cellComplex n i R where
  f k := ModuleCat.ofHom (quotMap n i φ R k)
  comm' := by
    rintro _ k rfl
    rw [cellComplex_d]
    ext1
    exact (quotMap_d n i φ R k).symm

/-- The short complex `N_*(X; R) ⟶ N_*(Y; R) ⟶ E`. -/
noncomputable def attachShortComplex : ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.mk (normalizedChainComplexMap (attachInl n i φ) (ModuleCat.of R R))
    (quotHom n i φ R) (by
      refine HomologicalComplex.hom_ext _ _ fun k => ?_
      ext1
      simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f, ModuleCat.hom_comp,
        ModuleCat.hom_zero]
      exact quotMap_comp_inclMap n i φ R k)

/-- The degreewise splitting of the short complex. -/
noncomputable def attachSplitting (k : ℕ) :
    ((attachShortComplex n i φ R).map (HomologicalComplex.eval _ _ k)).Splitting where
  r := ModuleCat.ofHom (retrMap n i φ R k)
  s := ModuleCat.ofHom (sectMap n i φ R k)
  f_r := by ext1; exact retrMap_comp_inclMap n i φ R k
  s_g := by ext1; exact quotMap_comp_sectMap n i φ R k
  id := by ext1; exact inclMap_retrMap_add n i φ R k

theorem attachShortComplex_shortExact : (attachShortComplex n i φ R).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun k =>
    (attachSplitting n i φ R k).shortExact

instance : Epi (attachShortComplex n i φ R).g := (attachShortComplex_shortExact n i φ R).epi_g

/-- `N_*(j)` is a quasi-isomorphism. -/
theorem quasiIso_normalizedChainComplexMap_attachInl (hn : ∀ a, 1 ≤ n a) :
    QuasiIso (normalizedChainComplexMap (attachInl n i φ) (ModuleCat.of R R)) := by
  have hS := attachShortComplex_shortExact n i φ R
  have h0 : ∀ k, IsZero ((attachShortComplex n i φ R).X₃.homology k) := fun k =>
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (cellComplex_acyclic n i R hn k)
  rw [quasiIso_iff]
  intro k
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have : Mono (HomologicalComplex.homologyMap (attachShortComplex n i φ R).f k) :=
    (hS.homology_exact₁ (k + 1) k rfl).mono_g ((h0 _).eq_of_src _ _)
  have : Epi (HomologicalComplex.homologyMap (attachShortComplex n i φ R).f k) :=
    (hS.homology_exact₂ k).epi_f ((h0 _).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi (HomologicalComplex.homologyMap (attachShortComplex n i φ R).f k)

/-- `C_*(j)` (unnormalized chains) is a quasi-isomorphism. -/
theorem quasiIso_chainComplexMap_attachInl (hn : ∀ a, 1 ≤ n a) :
    QuasiIso (chainComplexMap (attachInl n i φ) (ModuleCat.of R R)) := by
  have := quasiIso_normalizedChainComplexMap_attachInl n i φ R hn
  have : QuasiIso (chainComplexMap (attachInl n i φ) (ModuleCat.of R R) ≫
      (attach n i φ).toNormalizedChainComplex (ModuleCat.of R R)) := by
    rw [← toNormalizedChainComplex_normalizedChainComplexMap]
    infer_instance
  exact quasiIso_of_comp_right _ ((attach n i φ).toNormalizedChainComplex (ModuleCat.of R R))

end Main

end StableAdams.ArithmeticFractureSquare.SimplicialFiltration
