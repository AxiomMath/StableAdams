module

public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Finite
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realization sends monomorphisms to closed embeddings

For every monomorphism `i : X ⟶ Y` of simplicial sets, `|i| : |X| → |Y|` is a closed embedding.

The proof uses Mathlib's relative skeleta of `i`: each stage is a pushout along a coproduct of
realized boundary inclusions `|∂Δ[d]| → |Δ[d]|`, which are closed embeddings (compact into
Hausdorff, injective by `injective_toTop_map_ι`); closed embeddings are stable under pushout
along closed embeddings and under sequential colimits.
-/

open CategoryTheory Limits Topology Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace ClosedMono

open FiniteRealization

/-- Closed embeddings are stable under pushout in `TopCat`. -/
theorem isClosedEmbedding_of_isPushout {A B C P : TopCat.{u}} {t : A ⟶ C} {l : A ⟶ B}
    {r : C ⟶ P} {b : B ⟶ P} (h : IsPushout t l r b) (hl : IsClosedEmbedding l) :
    IsClosedEmbedding r := by
  have hT := h.map (forget TopCat.{u})
  have hl' : Function.Injective ((forget TopCat.{u}).map l) := hl.injective
  have hpb := Types.isPullback_of_isPushout hT.flip hl'
  rw [Types.isPullback_iff] at hpb
  have hrr : Function.Injective ((forget TopCat.{u}).map r) :=
    Types.pushoutCocone_inr_injective_of_isColimit hT.flip.isColimit hl'
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap r.hom.continuous hrr ?_
  intro F hF
  refine (TopCat.isClosed_iff_of_isColimit _ h.isColimit _).2 ?_
  have hb : b ⁻¹' (r '' F) = l '' (t ⁻¹' F) := by
    ext x
    constructor
    · rintro ⟨c, hc, he⟩
      obtain ⟨a, h1, h2⟩ := hpb.2.2 x c he.symm
      refine ⟨a, ?_, h1⟩
      change t a ∈ F
      rw [show t a = c from h2]
      exact hc
    · rintro ⟨a, ha, rfl⟩
      exact ⟨t a, ha, ConcreteCategory.congr_hom h.w a⟩
  have hr : r ⁻¹' (r '' F) = F := Set.preimage_image_eq _ hrr
  rintro (_ | _ | _)
  · change IsClosed ((t ≫ r) ⁻¹' (r '' F))
    change IsClosed (t ⁻¹' (r ⁻¹' (r '' F)))
    rw [hr]
    exact hF.preimage t.hom.continuous
  · change IsClosed (r ⁻¹' (r '' F))
    rw [hr]
    exact hF
  · change IsClosed (b ⁻¹' (r '' F))
    rw [hb]
    exact hl.isClosedMap _ (hF.preimage t.hom.continuous)

section Discrete

variable {J : Type u} {G G' : Discrete J ⥤ TopCat.{u}} {c : Cocone G} {c' : Cocone G'}

/-- A summand-preserving map of discrete colimits which is a closed embedding on each summand is a
closed embedding. -/
theorem isClosedEmbedding_of_isColimit (hc : IsColimit c) (hc' : IsColimit c') (f : c.pt ⟶ c'.pt)
    (g : ∀ j, G.obj j → G'.obj j) (hg : ∀ j, IsClosedEmbedding (g j))
    (hf : ∀ j y, f (c.ι.app j y) = c'.ι.app j (g j y)) : IsClosedEmbedding f := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap f.hom.continuous
    (injective_of_isColimit hc hc' f g (fun j => (hg j).injective) hf) ?_
  intro F hF
  refine (TopCat.isClosed_iff_of_isColimit _ hc' _).2 fun j => ?_
  have : c'.ι.app j ⁻¹' (f '' F) = g j '' (c.ι.app j ⁻¹' F) := by
    ext z
    constructor
    · rintro ⟨p, hp, he⟩
      obtain ⟨k, y, rfl⟩ := jointly_surjective hc p
      rw [hf] at he
      have h' := congrArg (hc'.desc (sigmaCocone G')) he
      rw [desc_sigma_apply hc', desc_sigma_apply hc'] at h'
      obtain ⟨k⟩ := k
      obtain ⟨j⟩ := j
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h'
      exact ⟨y, hp, eq_of_heq h2⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨c.ι.app j y, hy, hf j y⟩
  rw [this]
  exact (hg j).isClosedMap _ (hF.preimage (c.ι.app j).hom.continuous)

end Discrete

section Sequential

variable {G : ℕ ⥤ TopCat.{u}}

lemma isClosedEmbedding_map_of_succ
    (hG : ∀ n, IsClosedEmbedding (G.map (homOfLE (Nat.le_succ n)))) {m n : ℕ} (h : m ≤ n) :
    IsClosedEmbedding (G.map (homOfLE h)) := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [show (homOfLE (le_refl m) : m ⟶ m) = 𝟙 m from Subsingleton.elim _ _, G.map_id]
    exact IsClosedEmbedding.id
  | succ n hmn ih =>
    rw [show (homOfLE (hmn.trans (Nat.le_succ n)) : m ⟶ n + 1) =
      homOfLE hmn ≫ homOfLE (Nat.le_succ n) from Subsingleton.elim _ _, G.map_comp]
    exact (hG n).comp ih

/-- In a sequential colimit of closed embeddings, the colimit inclusions are closed embeddings. -/
theorem isClosedEmbedding_ι_of_isColimit
    (hG : ∀ n, IsClosedEmbedding (G.map (homOfLE (Nat.le_succ n)))) {c : Cocone G}
    (hc : IsColimit c) (m : ℕ) : IsClosedEmbedding (c.ι.app m) := by
  have hT := isColimitOfPreserves (forget TopCat.{u}) hc
  have inj : ∀ k, Function.Injective (c.ι.app k) := by
    intro k x y hxy
    obtain ⟨k', f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hT x y).1 hxy
    exact (isClosedEmbedding_map_of_succ hG (leOfHom f)).injective
      (by rw [show homOfLE (leOfHom f) = f from Subsingleton.elim _ _]; exact hf)
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap (c.ι.app m).hom.continuous
    (inj m) ?_
  intro F hF
  refine (TopCat.isClosed_iff_of_isColimit _ hc _).2 fun n => ?_
  have hm : m ≤ max m n := le_max_left _ _
  have hn : n ≤ max m n := le_max_right _ _
  have : c.ι.app n ⁻¹' (c.ι.app m '' F) =
      G.map (homOfLE hn) ⁻¹' (G.map (homOfLE hm) '' F) := by
    ext p
    have hwm := ConcreteCategory.congr_hom (c.w (homOfLE hm))
    have hwn := ConcreteCategory.congr_hom (c.w (homOfLE hn))
    constructor
    · rintro ⟨x, hx, he⟩
      refine ⟨x, hx, inj (max m n) ?_⟩
      change (G.map (homOfLE hm) ≫ c.ι.app _) x = (G.map (homOfLE hn) ≫ c.ι.app _) p
      rw [c.w, c.w]
      exact he
    · rintro ⟨x, hx, he⟩
      refine ⟨x, hx, ?_⟩
      have := congrArg (c.ι.app (max m n)) he
      change (G.map (homOfLE hm) ≫ c.ι.app _) x = (G.map (homOfLE hn) ≫ c.ι.app _) p at this
      rwa [c.w, c.w] at this
  rw [this]
  exact ((isClosedEmbedding_map_of_succ hG hm).isClosedMap _ hF).preimage
    (G.map (homOfLE hn)).hom.continuous

end Sequential

section Realization

open SSet SSet.relativeCellComplexOfMono

lemma isClosedEmbedding_toTop_boundary (d : ℕ) :
    IsClosedEmbedding (SSet.toTop.map (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι) := by
  have := compactSpace_of_finite (∂Δ[d] : SSet.{u})
  exact (SSet.toTop.map _).hom.continuous.isClosedEmbedding (injective_toTop_map_ι _)

variable {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i]

omit [Mono i] in
lemma isClosedEmbedding_toTop_l (d : ℕ) : IsClosedEmbedding (SSet.toTop.map (l i d)) :=
  isClosedEmbedding_of_isColimit (isColimitOfPreserves SSet.toTop
      (colimit.isColimit (Discrete.functor fun _ : Cell i d => (∂Δ[d] : SSet.{u}))))
    (isColimitOfPreserves SSet.toTop
      (colimit.isColimit (Discrete.functor fun _ : Cell i d => (Δ[d] : SSet.{u}))))
    _ (fun _ => SSet.toTop.map (∂Δ[d]).ι) (fun _ => isClosedEmbedding_toTop_boundary d)
    (fun ⟨c⟩ y => by
      have := ConcreteCategory.congr_hom (congrArg SSet.toTop.map (Cell.ι_l c)) y
      simp only [Functor.map_comp] at this
      exact this)

omit [Mono i] in
lemma isClosedEmbedding_toTop_r (d : ℕ) : IsClosedEmbedding (SSet.toTop.map (r i d)) :=
  isClosedEmbedding_of_isPushout ((isPushout i d).map SSet.toTop)
    (isClosedEmbedding_toTop_l i d)

/-- **Realization sends monomorphisms to closed embeddings.** -/
theorem isClosedEmbedding_toTop_map : IsClosedEmbedding (SSet.toTop.map i) := by
  let R := relativeCellComplexOfMono i
  have hc := isColimitOfPreserves SSet.toTop R.isColimit
  have hstep : ∀ n, IsClosedEmbedding ((R.F ⋙ SSet.toTop).map (homOfLE (Nat.le_succ n))) :=
    fun n => isClosedEmbedding_toTop_r i n
  have h0 := isClosedEmbedding_ι_of_isColimit hstep hc ⊥
  have hfac : SSet.toTop.map i =
      SSet.toTop.map R.isoBot.inv ≫ SSet.toTop.map (R.incl.app ⊥) := by
    rw [← Functor.map_comp, R.fac]
  rw [hfac]
  exact h0.comp (TopCat.homeoOfIso (SSet.toTop.mapIso R.isoBot.symm)).isClosedEmbedding

end Realization

end ClosedMono

end StableAdams.GammaSpaceHomotopyTheory
