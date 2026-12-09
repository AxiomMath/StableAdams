


module

public import Mathlib.AlgebraicTopology.Reedy.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.AlgebraicTopology.SimplexCategory.Defs
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The Reedy structure on the simplex category

`Δ` is an ordinary Reedy category with degree `len`, inverse maps the epimorphisms (surjections),
direct maps the monomorphisms (injections): nonidentity surjections lower and nonidentity injections
raise the degree, and every map factors uniquely, including the intermediate object, as a surjection
followed by an injection onto its image. Dually `Δᵒᵖ` is Reedy.
-/

open CategoryTheory HomotopicalAlgebra MorphismProperty

namespace StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization

namespace SimplexReedy

lemma eq_of_len {X Y : SimplexCategory} (h : X.len = Y.len) : X = Y := by
  obtain ⟨a⟩ := X
  obtain ⟨b⟩ := Y
  simp only at h
  subst h
  rfl

lemma epi_lt {X Y : SimplexCategory} (f : X ⟶ Y) (hf : epimorphisms _ f) (hf' : ¬ identities _ f) :
    Y.len < X.len := by
  have : Epi f := hf
  rcases (SimplexCategory.len_le_of_epi f).lt_or_eq with h | h
  · exact h
  · obtain rfl := eq_of_len h
    exact absurd (by rw [SimplexCategory.eq_id_of_epi f]; exact MorphismProperty.ofHoms.mk _) hf'

lemma mono_lt {X Y : SimplexCategory} (f : X ⟶ Y) (hf : monomorphisms _ f) (hf' : ¬ identities _ f) :
    X.len < Y.len := by
  have : Mono f := hf
  rcases (SimplexCategory.len_le_of_mono f).lt_or_eq with h | h
  · exact h
  · obtain rfl := eq_of_len h
    exact absurd (by rw [SimplexCategory.eq_id_of_mono f]; exact MorphismProperty.ofHoms.mk _) hf'

/-- The image factorization of a map in `Δ`. -/
noncomputable def imageFactorization {X Y : SimplexCategory} (f : X ⟶ Y) :
    (epimorphisms SimplexCategory).MapFactorizationData (monomorphisms SimplexCategory) f := by
  classical
  let S := Finset.univ.image f.toOrderHom
  have hS : S.card = (S.card - 1) + 1 := by
    have : 0 < S.card := Finset.card_pos.2 (Finset.image_nonempty.2 Finset.univ_nonempty)
    omega
  have hmem : ∀ x, f.toOrderHom x ∈ S := fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x)
  let g : Fin (X.len + 1) → Fin (S.card - 1 + 1) := fun x => (S.orderIsoOfFin hS).symm ⟨_, hmem x⟩
  have hg : ∀ x, S.orderEmbOfFin hS (g x) = f.toOrderHom x := fun x => by
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  have hgm : Monotone g := fun x x' h =>
    (S.orderIsoOfFin hS).symm.monotone (Subtype.mk_le_mk.2 (f.toOrderHom.monotone h))
  exact
    { Z := SimplexCategory.mk (S.card - 1)
      i := SimplexCategory.Hom.mk ⟨g, hgm⟩
      p := SimplexCategory.Hom.mk (S.orderEmbOfFin hS).toOrderHom
      fac := by ext x : 3; exact hg x
      hi := by
        rw [epimorphisms.iff, SimplexCategory.epi_iff_surjective]
        intro j
        obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (Finset.orderEmbOfFin_mem S hS j)
        refine ⟨x, (S.orderEmbOfFin hS).injective ?_⟩
        change S.orderEmbOfFin hS (g x) = _
        rw [hg, hx]
      hp := by
        rw [monomorphisms.iff, SimplexCategory.mono_iff_injective]
        exact (S.orderEmbOfFin hS).injective }

/-- Factorizations of a map in `Δ` are unique. -/
lemma factorization_subsingleton {X Y : SimplexCategory} (f : X ⟶ Y) :
    Subsingleton ((epimorphisms SimplexCategory).MapFactorizationData (monomorphisms SimplexCategory) f) := by
  classical
  constructor
  rintro ⟨Z₁, i₁, p₁, fac₁, hi₁, hp₁⟩ ⟨Z₂, i₂, p₂, fac₂, hi₂, hp₂⟩
  rw [epimorphisms.iff, SimplexCategory.epi_iff_surjective] at hi₁ hi₂
  rw [monomorphisms.iff, SimplexCategory.mono_iff_injective] at hp₁ hp₂
  have hrange : ∀ {Z : SimplexCategory} (i : X ⟶ Z) (p : Z ⟶ Y), Function.Surjective i.toOrderHom →
      i ≫ p = f → Finset.univ.image p.toOrderHom = Finset.univ.image f.toOrderHom := by
    intro Z i p hi hf
    subst hf
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨x, rfl⟩ := hi z
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, rfl⟩
  have hc₁ := Finset.card_image_of_injective Finset.univ hp₁
  have hc₂ := Finset.card_image_of_injective Finset.univ hp₂
  rw [hrange i₁ p₁ hi₁ fac₁, Finset.card_univ, Fintype.card_fin] at hc₁
  rw [hrange i₂ p₂ hi₂ fac₂, Finset.card_univ, Fintype.card_fin] at hc₂
  obtain rfl : Z₁ = Z₂ := eq_of_len (by omega)
  have hp : p₁ = p₂ := by
    let S := Finset.univ.image f.toOrderHom
    have h₁ : ∀ x, p₁.toOrderHom x ∈ S := fun x => by
      change _ ∈ Finset.univ.image f.toOrderHom
      rw [← hrange i₁ p₁ hi₁ fac₁]; exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
    have h₂ : ∀ x, p₂.toOrderHom x ∈ S := fun x => by
      change _ ∈ Finset.univ.image f.toOrderHom
      rw [← hrange i₂ p₂ hi₂ fac₂]; exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
    have hcard : S.card = Z₁.len + 1 := by omega
    have e₁ := Finset.orderEmbOfFin_unique hcard h₁ (p₁.toOrderHom.monotone.strictMono_of_injective hp₁)
    have e₂ := Finset.orderEmbOfFin_unique hcard h₂ (p₂.toOrderHom.monotone.strictMono_of_injective hp₂)
    ext x : 3
    exact congrFun (e₁.trans e₂.symm) x
  subst hp
  have : Mono p₁ := (SimplexCategory.mono_iff_injective).2 hp₁
  obtain rfl : i₁ = i₂ := (cancel_mono p₁).1 (fac₁.trans fac₂.symm)
  rfl

/-- **`Δ` is a Reedy category**: degree `len`, inverse maps surjections, direct maps injections. -/
noncomputable def reedy : ReedyStructure (epimorphisms SimplexCategory) (monomorphisms SimplexCategory) ℕ where
  deg X := X.len
  lt₁ f hf hf' := epi_lt f hf hf'
  lt₂ f hf hf' := mono_lt f hf hf'
  nonempty_unique f :=
    haveI := factorization_subsingleton f
    ⟨uniqueOfSubsingleton (imageFactorization f)⟩

/-- **`Δᵒᵖ` is a Reedy category** (simplicial objects). -/
noncomputable def reedyOp : ReedyStructure (monomorphisms SimplexCategory).op (epimorphisms SimplexCategory).op ℕ :=
  reedy.op

end SimplexReedy

end StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization
