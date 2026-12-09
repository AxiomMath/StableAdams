module

public import StableAdams.AlgebraicTopology.ModelCategory.CosimplicialFrame.LatchingMono
public import StableAdams.AlgebraicTopology.SimplicialNerve.PinchedCube.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialNerve.PinchedCube.Contraction

@[expose] public section

/-!
# Pinched cubes are Reedy cofibrant

The latching object of `n ↦ Sⁿ±` is the colimit of the proper faces. Face maps are injective on
flags, and two flags of proper faces with one image are supported in the intersection of the two
faces, which is again a proper face through which both factor; so the latching maps are
monomorphisms (the cofibrations of simplicial sets).
-/

open CategoryTheory Limits Simplicial Opposite MorphismProperty

namespace StableAdams.SectionedFibrationClassification

namespace Pinched

open SSet LatchMono

namespace Flag

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {q : ℕ}

lemma image_injective' (f : β →o α) (hf : Function.Injective f) :
    Function.Injective (Flag.image (q := q) f) := by
  intro F G h
  apply ext'
  funext t
  exact Finset.image_injective hf (congrArg (fun H => H.B t) h)

/-- A flag supported in the range of an injective monotone map is a direct image along it. -/
lemma exists_image_eq [Fintype β] (f : β →o α) (hf : Function.Injective f) (x : Flag α q)
    (hx : x.B (Fin.last q) ⊆ Finset.univ.image f) : ∃ z : Flag β q, z.image f = x := by
  let e : β ↪o α := OrderEmbedding.ofStrictMono f (f.monotone.strictMono_of_injective hf)
  exact ⟨x.preimage e hx, Flag.image_preimage e x hx⟩

end Flag

/-! ### Common faces of two proper faces of `[n]` -/

lemma surj_eq_id {k n : ℕ} (f : ⦋k⦌ ⟶ ⦋n⦌) [Mono f] (h : Function.Surjective f.toOrderHom) :
    MorphismProperty.identities SimplexCategory f := by
  have : Epi f := SimplexCategory.epi_iff_surjective.2 h
  have hlen := le_antisymm (SimplexCategory.len_le_of_mono f) (SimplexCategory.len_le_of_epi f)
  change k = n at hlen
  subst hlen
  rw [SimplexCategory.eq_id_of_mono f]
  exact MorphismProperty.ofHoms.mk _

lemma injective_of_mono {k n : ℕ} (f : ⦋k⦌ ⟶ ⦋n⦌) (hf : monomorphisms SimplexCategory f) :
    Function.Injective f.toOrderHom := by
  have : Mono f := hf
  exact SimplexCategory.mono_iff_injective.1 this

lemma lobj_injective {n : ℕ} (a : LObj n) : Function.Injective a.hom.toOrderHom := by
  obtain ⟨⟨k⟩, f, hf, -⟩ := a
  exact injective_of_mono f hf

/-- **Two proper faces meeting in a vertex have a common proper face** onto their intersection. -/
lemma common_face {n : ℕ} (a b : LObj n) (v₀ : Fin (n + 1)) (ha : ∃ s, a.hom.toOrderHom s = v₀)
    (hb : ∃ s, b.hom.toOrderHom s = v₀) :
    ∃ (c : LObj n) (f : Reedy.LatchHom c a) (g : Reedy.LatchHom c b), ∀ v : Fin (n + 1),
      (∃ s, a.hom.toOrderHom s = v) → (∃ s, b.hom.toOrderHom s = v) → ∃ s, c.hom.toOrderHom s = v := by
  classical
  obtain ⟨⟨ka⟩, fa, hfa, hnea⟩ := a
  obtain ⟨⟨kb⟩, fb, hfb, hneb⟩ := b
  have hia := injective_of_mono fa hfa
  have hib := injective_of_mono fb hfb
  let J : Finset (Fin (n + 1)) := Finset.univ.image fa.toOrderHom ∩ Finset.univ.image fb.toOrderHom
  have hJ : J.Nonempty := by
    obtain ⟨s, hs⟩ := ha; obtain ⟨s', hs'⟩ := hb
    exact ⟨v₀, Finset.mem_inter.2 ⟨Finset.mem_image.2 ⟨s, Finset.mem_univ _, hs⟩,
      Finset.mem_image.2 ⟨s', Finset.mem_univ _, hs'⟩⟩⟩
  obtain ⟨k, hk⟩ : ∃ k, J.card = k + 1 := ⟨J.card - 1, by have := hJ.card_pos; omega⟩
  let ch : ⦋k⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk (J.orderEmbOfFin hk).toOrderHom
  have hch_inj : Function.Injective ch.toOrderHom := (J.orderEmbOfFin hk).injective
  -- factorization through `fa`
  have factor : ∀ {kx : ℕ} (fx : ⦋kx⦌ ⟶ ⦋n⦌), Function.Injective fx.toOrderHom →
      J ⊆ Finset.univ.image fx.toOrderHom → ∃ h : ⦋k⦌ ⟶ ⦋kx⦌, Mono h ∧ h ≫ fx = ch := by
    intro kx fx hinj hJx
    let J' : Finset (Fin (kx + 1)) := Finset.univ.filter fun s => fx.toOrderHom s ∈ J
    have hJ' : J'.image fx.toOrderHom = J := by
      ext v
      simp only [J', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨s, hs, rfl⟩; exact hs
      · intro hv
        obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 (hJx hv)
        exact ⟨s, hv, rfl⟩
    have hk' : J'.card = k + 1 := by
      rw [← hk, ← hJ', Finset.card_image_of_injective _ hinj]
    have hsm : StrictMono fun t => fx.toOrderHom (J'.orderEmbOfFin hk' t) :=
      (fx.toOrderHom.monotone.strictMono_of_injective hinj).comp (J'.orderEmbOfFin hk').strictMono
    have heq : (fun t => fx.toOrderHom (J'.orderEmbOfFin hk' t)) = J.orderEmbOfFin hk :=
      Finset.orderEmbOfFin_unique hk (fun t => by
        have := Finset.orderEmbOfFin_mem J' hk' t
        exact (Finset.mem_filter.1 this).2) hsm
    refine ⟨SimplexCategory.Hom.mk (J'.orderEmbOfFin hk').toOrderHom, ?_, ?_⟩
    · exact SimplexCategory.mono_iff_injective.2 (J'.orderEmbOfFin hk').injective
    · ext t : 3
      exact congrFun heq t
  obtain ⟨h₁, hm₁, hw₁⟩ := factor fa hia Finset.inter_subset_left
  obtain ⟨h₂, hm₂, hw₂⟩ := factor fb hib Finset.inter_subset_right
  have hne : ¬ MorphismProperty.identities SimplexCategory ch := by
    intro hid
    apply hnea
    have : Mono fa := hfa
    refine surj_eq_id fa fun v => ?_
    obtain ⟨X, hX⟩ := (MorphismProperty.ofHoms_iff _ _).1 hid
    have h1 := congrArg (fun a => a.left.len) hX
    have h2 := congrArg (fun a => a.right.len) hX
    simp only [Arrow.mk_left, Arrow.mk_right] at h1 h2
    change k = X.len at h1
    change n = X.len at h2
    have hcard : J.card = n + 1 := by omega
    have hJu : J = Finset.univ := Finset.eq_univ_of_card _ (by rw [hcard, Fintype.card_fin])
    have hv : v ∈ J := hJu ▸ Finset.mem_univ v
    obtain ⟨s, -, hs⟩ := Finset.mem_image.1 (Finset.mem_inter.1 hv).1
    exact ⟨s, hs⟩
  let c : LObj n := ⟨⦋k⦌, ch, SimplexCategory.mono_iff_injective.2 hch_inj, hne⟩
  refine ⟨c, ⟨h₁, hm₁, hw₁⟩, ⟨h₂, hm₂, hw₂⟩, fun v ⟨s, hs⟩ ⟨s', hs'⟩ => ?_⟩
  have hv : v ∈ J := Finset.mem_inter.2 ⟨Finset.mem_image.2 ⟨s, Finset.mem_univ _, hs⟩,
    Finset.mem_image.2 ⟨s', Finset.mem_univ _, hs'⟩⟩
  have : v ∈ Set.range (J.orderEmbOfFin hk) := by rw [Finset.range_orderEmbOfFin]; exact hv
  obtain ⟨t, ht⟩ := this
  exact ⟨t, ht⟩

/-! ### Reedy cofibrancy -/

/-! ### Faces of `Sⁿ±` indexed by arbitrary subsets -/

end Pinched

end StableAdams.SectionedFibrationClassification
