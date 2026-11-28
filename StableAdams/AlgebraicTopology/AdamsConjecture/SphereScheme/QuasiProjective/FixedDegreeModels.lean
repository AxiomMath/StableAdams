module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.QuasiProjective.PrincipalPieces
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.GradedZigzag
public import StableAdams.AlgebraicGeometry.GroupScheme.Monomial.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.QuasiProjective.DegreeComponents
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fixed-degree finite quasi-projective component models
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace StableAdams.AlgebraicPermutativeCategories

variable {B : Scheme.{0}}

lemma quasiCompact_sigmaDesc {ι : Type} [Finite ι] {X : ι → Scheme.{0}} (p : ∀ i, X i ⟶ B)
    (h : ∀ i, QuasiCompact (p i)) : QuasiCompact (Sigma.desc p) := by
  constructor
  intro U hU hc
  have e : (Sigma.desc p : (∐ X : Scheme.{0}) → B) ⁻¹' U =
      ⋃ i, (Sigma.ι X i : X i → (∐ X : Scheme.{0})) '' ((p i : X i → B) ⁻¹' U) := by
    ext x
    obtain ⟨⟨i, y⟩, rfl⟩ := (sigmaMk X).surjective x
    rw [sigmaMk_mk]
    constructor
    · intro hx
      refine Set.mem_iUnion.mpr ⟨i, y, ?_, rfl⟩
      change (Sigma.ι X i ≫ Sigma.desc p) y ∈ U at hx
      rwa [Sigma.ι_desc] at hx
    · rintro hx
      obtain ⟨k, z, hz, hzy⟩ := Set.mem_iUnion.mp hx
      rw [← hzy]
      change (Sigma.ι X k ≫ Sigma.desc p) z ∈ U
      rwa [Sigma.ι_desc]
  rw [e]
  exact isCompact_iUnion fun i => ((h i).isCompact_preimage U hU hc).image (Sigma.ι X i).continuous

lemma quasiCompact_coprodDesc {X Y : Scheme.{0}} (p : X ⟶ B) (q : Y ⟶ B) [QuasiCompact p]
    [QuasiCompact q] : QuasiCompact (coprod.desc p q) := by
  constructor
  intro U hU hc
  have e : (coprod.desc p q : (X ⨿ Y : Scheme.{0}) → B) ⁻¹' U =
      (coprod.inl : X ⟶ X ⨿ Y) '' ((p : X → B) ⁻¹' U) ∪
        (coprod.inr : Y ⟶ X ⨿ Y) '' ((q : Y → B) ⁻¹' U) := by
    ext x
    obtain ⟨y | y, rfl⟩ := (coprodMk X Y).surjective x
    · rw [coprodMk_inl]
      constructor
      · intro hx
        refine Or.inl ⟨y, ?_, rfl⟩
        change (coprod.inl ≫ coprod.desc p q) y ∈ U at hx
        rwa [coprod.inl_desc] at hx
      · rintro (⟨z, hz, hzy⟩ | ⟨z, hz, hzy⟩)
        · rw [← hzy]
          change (coprod.inl ≫ coprod.desc p q) z ∈ U
          rwa [coprod.inl_desc]
        · exact absurd hzy (inr_ne_inl _ _ _ _)
    · rw [coprodMk_inr]
      constructor
      · intro hx
        refine Or.inr ⟨y, ?_, rfl⟩
        change (coprod.inr ≫ coprod.desc p q) y ∈ U at hx
        rwa [coprod.inr_desc] at hx
      · rintro (⟨z, hz, hzy⟩ | ⟨z, hz, hzy⟩)
        · exact absurd hzy (inl_ne_inr _ _ _ _)
        · rw [← hzy]
          change (coprod.inr ≫ coprod.desc p q) z ∈ U
          rwa [coprod.inr_desc]
  rw [e]
  exact (((QuasiCompact.isCompact_preimage (f := p) U hU hc).image
    (coprod.inl : X ⟶ X ⨿ Y).continuous).union
    ((QuasiCompact.isCompact_preimage (f := q) U hU hc).image (coprod.inr : Y ⟶ X ⨿ Y).continuous))

/-- A finite coproduct of quasi-compact pieces has quasi-compact structure morphism. -/
lemma IsFinCoprod.quasiCompact {P : ∀ {X : Scheme.{0}}, (X ⟶ B) → Prop}
    (hP : ∀ {X : Scheme.{0}} {p : X ⟶ B}, P p → QuasiCompact p) {X : Scheme.{0}} {p : X ⟶ B}
    (h : IsFinCoprod B P p) : QuasiCompact p := by
  induction h with
  | piece h => exact hP h
  | sigma p _ ih => exact quasiCompact_sigmaDesc p ih
  | coprod _ _ ih ih' => exact quasiCompact_coprodDesc _ _
  | iso e _ ih => infer_instance

lemma IsBasicProd.isPaperPiece {X : Scheme.{0}} {p : X ⟶ B} (h : IsBasicProd B p) :
    IsPaperPiece B p := by
  induction h with
  | base => exact IsPaperPiece.base
  | aff a => exact IsPaperPiece.aff a
  | punct a => exact IsPaperPiece.punct a
  | prod _ _ ih ih' => exact ih.prod ih'
  | iso e _ ih => exact ih.iso e

/-- The factors of a fixed-degree product: `D^a_s`, `E^a_s`, `S^a_s`, `GL_a`, `N_a`. -/
inductive SphereFactor
  | D (a : ℕ) (s : SimplexCategory)
  | E (a : ℕ) (s : SimplexCategory)
  | S (a : ℕ) (s : SimplexCategory)
  | GL (a : ℕ)
  | N (a : ℕ)

variable (B) in
/-- The scheme over `B` named by a factor (in its fixed degree, with `D^0 = E^0 = S^0 = B`). -/
noncomputable def SphereFactor.over : SphereFactor → Over B
  | .D a s => Over.mk ((gradedD B a).str.app (op s))
  | .E a s => Over.mk ((gradedE B a).str.app (op s))
  | .S a s => Over.mk ((gradedS B a).str.app (op s))
  | .GL a => Over.mk (glStr B a)
  | .N a => Over.mk (NStr B a)

lemma SphereFactor.finCoprod : ∀ f : SphereFactor, IsFinCoprod B (IsPaperPiece B) (f.over B).hom
  | .D 0 _ => IsFinCoprod.piece IsPaperPiece.base
  | .D (a + 1) s => ((sphere_degree_components B (a + 1) 0 s).1).mono IsBasicProd.isPaperPiece
  | .E 0 _ => IsFinCoprod.piece IsPaperPiece.base
  | .E (a + 1) s => ((sphere_degree_components B 0 a s).2.2.1).mono IsBasicProd.isPaperPiece
  | .S 0 _ => IsFinCoprod.piece IsPaperPiece.base
  | .S (a + 1) s => ((sphere_degree_components B 0 a s).2.2.2.1).mono IsBasicProd.isPaperPiece
  | .GL a => IsFinCoprod.piece (IsPaperPiece.gl a)
  | .N a => IsFinCoprod.sigma (fun _ : Equiv.Perm (Fin a) => torStr B a)
      fun _ => IsFinCoprod.piece (IsPaperPiece.tor a)

end StableAdams.AlgebraicPermutativeCategories
