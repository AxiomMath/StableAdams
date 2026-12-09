module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.Homeomorph
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Topology.Sheaves.Presheaf
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CellNormalForm
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.ClosedEmbedding
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CompactFactorization
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realization preserves equalizers

For `f g : K ⟶ M` and any equalizer fork `c` of `f, g` in simplicial sets, `|c.ι|` is a closed
embedding with image `{p | |f| p = |g| p}`; hence `|Eq(f, g)|` is homeomorphic to the ordinary
subspace equalizer. The key input is the uniqueness of the cell normal form together with the fact
that a monotone map is determined by the pushforward of one interior point.
-/

open CategoryTheory Limits Opposite Topology Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace Equalizers

open RealizationPiZero ChainCoupling ClosedMono CellForm CompactFactor SSet

/-- A monotone map is determined by the pushforward of a point with positive coordinates. -/
lemma eq_of_map_eq {k m : ℕ} (π π' : ⦋k⦌ ⟶ ⦋m⦌) (w : stdSimplex ℝ (Fin (k + 1)))
    (hw : ∀ i, 0 < w i) (h : stdSimplex.map π.toOrderHom w = stdSimplex.map π'.toOrderHom w) :
    π = π' := by
  classical
  have key : ∀ (σ σ' : ⦋k⦌ ⟶ ⦋m⦌), stdSimplex.map σ.toOrderHom w = stdSimplex.map σ'.toOrderHom w →
      ∀ i j, σ i ≤ j → σ' i ≤ j := by
    intro σ σ' he i j hij
    by_contra hne
    have hsub : ∀ x, σ' x ≤ j → σ x ≤ j := by
      intro x hx
      rcases le_or_gt x i with hxi | hxi
      · exact (σ.toOrderHom.monotone hxi).trans hij
      · exact absurd ((σ'.toOrderHom.monotone hxi.le).trans hx) hne
    have hs := sum_ite_map σ.toOrderHom w (· ≤ j)
    have hs' := sum_ite_map σ'.toOrderHom w (· ≤ j)
    rw [he] at hs
    have hlt : ∑ x, (if σ' x ≤ j then w x else 0) < ∑ x, (if σ x ≤ j then w x else 0) := by
      refine Finset.sum_lt_sum (fun x _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
      · by_cases hx : σ' x ≤ j
        · simp only [hx, hsub x hx, ↓reduceIte, le_refl]
        · simp only [hx, ↓reduceIte]
          split_ifs
          · exact (hw x).le
          · exact le_rfl
      · change (if σ' i ≤ j then w i else 0) < if σ i ≤ j then w i else 0
        simp only [hne, hij, ↓reduceIte]
        exact hw i
    exact absurd (hs.symm.trans hs') hlt.ne'
  ext i : 3
  exact le_antisymm (key π' π h.symm i _ le_rfl) (key π π' h i _ le_rfl)

variable {K M : SSet.{u}} (f g : K ⟶ M)

/-- The equalizer subcomplex `{x | f x = g x}`. -/
def eqSub : K.Subcomplex where
  obj n := {x | f.app n x = g.app n x}
  map θ x hx := by
    have h1 := ConcreteCategory.congr_hom (f.naturality θ) x
    have h2 := ConcreteCategory.congr_hom (g.naturality θ) x
    exact h1.trans ((congrArg _ hx).trans h2.symm)

lemma eqSub_ι_comp : (eqSub f g).ι ≫ f = (eqSub f g).ι ≫ g := by
  ext n ⟨x, hx⟩
  exact hx

/-- Points equalized by `|f|, |g|` come from the equalizer subcomplex. -/
theorem range_eqSub :
    Set.range (SSet.toTop.map (eqSub f g).ι) = {p | SSet.toTop.map f p = SSet.toTop.map g p} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    change (SSet.toTop.map _ ≫ SSet.toTop.map f) q = (SSet.toTop.map _ ≫ SSet.toTop.map g) q
    rw [← Functor.map_comp, ← Functor.map_comp, eqSub_ι_comp]
  · intro hp
    obtain ⟨k, y, w, hw, rfl⟩ := exists_canon_point p
    change SSet.toTop.map f (simplex y.1 w) = SSet.toTop.map g (simplex y.1 w) at hp
    rw [simplex_naturality, simplex_naturality] at hp
    obtain ⟨k₁, π₁, _, y₁, h₁⟩ := M.exists_nonDegenerate (f.app _ y.1)
    obtain ⟨k₂, π₂, _, y₂, h₂⟩ := M.exists_nonDegenerate (g.app _ y.1)
    rw [h₁, h₂, simplex_map, simplex_map] at hp
    obtain ⟨rfl, hy, hw'⟩ := canon_unique y₁ y₂ _ _ (map_pos_of_epi π₁ w hw)
      (map_pos_of_epi π₂ w hw) hp
    cases eq_of_heq hy
    have hπ := eq_of_map_eq π₁ π₂ w hw (eq_of_heq hw')
    subst hπ
    have hmem : y.1 ∈ (eqSub f g).obj _ := h₁.trans h₂.symm
    exact ⟨_, (simplex_eq_ι (A := eqSub f g) (Subtype.mk y.1 hmem) w).symm⟩

/-- `|Eq(f, g)| ≃ₜ {p | |f| p = |g| p}`. -/
noncomputable def equalizerHomeo :
    |(eqSub f g : SSet.{u})| ≃ₜ {p : |K| // SSet.toTop.map f p = SSet.toTop.map g p} :=
  (isClosedEmbedding_toTop_map (eqSub f g).ι).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_eqSub f g))

lemma equalizerHomeo_apply (x : |(eqSub f g : SSet.{u})|) :
    (equalizerHomeo f g x).1 = SSet.toTop.map (eqSub f g).ι x := rfl

section Pullback

open MonoidalCategory CartesianMonoidalCategory ProdSimplex

variable {C : SSet.{u}} (p : K ⟶ C) (q : M ⟶ C)

/-- The pullback `K ×_C M` as a subcomplex of `K × M`. -/
abbrev pbSub : (K ⊗ M).Subcomplex := eqSub (fst K M ≫ p) (snd K M ≫ q)

/-- **Realization of pullbacks**: `|K ×_C M|` is homeomorphic to the subspace
`{(x, y) | |p| x = |q| y}` of the CGWH product `k(|K| × |M|)`. -/
noncomputable def pullbackHomeo : |(pbSub p q : SSet.{u})| ≃ₜ
    {x : KSpace (|K| × |M|) //
      SSet.toTop.map p (x : |K| × |M|).1 = SSet.toTop.map q (x : |K| × |M|).2} :=
  (equalizerHomeo _ _).trans ((cgwhProductHomeo K M).subtype fun z => by
    rw [cgwhProductHomeo_apply]
    change (SSet.toTop.map (fst K M ≫ p)) z = (SSet.toTop.map (snd K M ≫ q)) z ↔ _
    rw [Functor.map_comp, Functor.map_comp]
    rfl)

lemma pullbackHomeo_apply (z : |(pbSub p q : SSet.{u})|) :
    ((pullbackHomeo p q z).1 : |K| × |M|) =
      (SSet.toTop.map ((pbSub p q).ι ≫ fst K M) z, SSet.toTop.map ((pbSub p q).ι ≫ snd K M) z) := by
  change (cgwhProductHomeo K M (SSet.toTop.map (pbSub p q).ι z) : |K| × |M|) = _
  rw [cgwhProductHomeo_apply, Functor.map_comp, Functor.map_comp]
  rfl

end Pullback

end Equalizers

end StableAdams.GammaSpaceHomotopyTheory
