module

public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.SkeletalFiltration.Subcomplex
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.ReedyCofibrant
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The pushout presentation of the skeletal coend filtration

For `N = n + 1`:

* `P E N = (E_N × ∂Δ[N]) ∪ (L_N E × Δ[N]) ⊆ E_N × Δ[N]`, the union subcomplex with `L_N E` the
  image of the (monomorphic) outer latching map; `latchPushout`: it is the actual pushout
  `(E_N × ∂Δ[N]) ⊔_{L_N E × ∂Δ[N]} (L_N E × Δ[N])` of the outer latching object `L_N E` itself,
  and its map to `E_N × Δ[N]` is the subcomplex inclusion, a monomorphism;
* `skelPushout`: the square
  `P E N ⟶ F_n E`, `P E N ⟶ E_N × Δ[N]`, `F_n E ⟶ F_N E` (`skelMap`), `E_N × Δ[N] ⟶ F_N E`
  (the chart) is an actual pushout in `SSet`.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.SkelPush

open StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.SkelDiag StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.SkelFilt

variable (E : BisSet.{u})

lemma isPushout_of_app {A B X P : SSet.{u}} {t : A ⟶ B} {l : A ⟶ X} {r : B ⟶ P} {b : X ⟶ P}
    (w : t ≫ r = l ≫ b) (h : ∀ n, IsPushout (t.app n) (l.app n) (r.app n) (b.app n)) :
    IsPushout t l r b :=
  ⟨⟨w⟩, ⟨evaluationJointlyReflectsColimits _ fun n =>
    (isColimitMapCoconePushoutCoconeEquiv _ w).2 (h n).isColimit⟩⟩

/-- The image of the outer latching map: the outer-degenerate simplices of `E_N`. -/
noncomputable abbrev latchSub (N : ℕ) : (E.obj (op ⦋N⦌)).Subcomplex :=
  SSet.Subcomplex.range (outerLatchMap E N)

/-- **`P_N E = (E_N × ∂Δ[N]) ∪ (L_N E × Δ[N])`** as a subcomplex of `E_N × Δ[N]`. -/
noncomputable abbrev P (N : ℕ) : (E.obj (op ⦋N⦌) ⊗ Δ[N]).Subcomplex :=
  (latchSub E N).unionProd ∂Δ[N]

lemma mem_latchSub {N : ℕ} {r : SimplexCategoryᵒᵖ} (x : (E.obj (op ⦋N⦌)).obj r) :
    x ∈ (latchSub E N).obj r ↔ x ∈ (Diagonal.col E r).degenerate N := by
  change x ∈ Set.range ((outerLatchMap E N).app r) ↔ _
  rw [Diagonal.range_latchMap_app]

lemma mem_boundary_iff_not_epi {N : ℕ} {r : SimplexCategoryᵒᵖ} (β : r.unop ⟶ ⦋N⦌) :
    SSet.stdSimplex.objEquiv.symm β ∈ (∂Δ[N] : (Δ[N] : SSet.{u}).Subcomplex).obj r ↔ ¬ Epi β := by
  change ¬ Function.Surjective β.toOrderHom ↔ _
  rw [SimplexCategory.epi_iff_surjective]

/-- **The latching pushout**: `P_N E` is the actual pushout of
`E_N × ∂Δ[N] ← L_N E × ∂Δ[N] → L_N E × Δ[N]`, with `L_N E` the outer latching object. -/
theorem latchPushout (N : ℕ) :
    IsPushout (outerLatchMap E N ▷ (∂Δ[N] : SSet.{u})) (outerLatch E N ◁ (∂Δ[N]).ι)
      (SSet.Subcomplex.unionProd.ι₁ (latchSub E N) ∂Δ[N])
      (SSet.Subcomplex.toRange (outerLatchMap E N) ▷ Δ[N] ≫
        SSet.Subcomplex.unionProd.ι₂ (latchSub E N) ∂Δ[N]) := by
  have : Mono (outerLatchMap E N) := Diagonal.mono_latchMap E _
  let e : outerLatch E N ≅ (latchSub E N : SSet.{u}) :=
    asIso (SSet.Subcomplex.toRange (outerLatchMap E N))
  have he : e.inv ≫ outerLatchMap E N = (latchSub E N).ι := by
    rw [Iso.inv_comp_eq]; rfl
  refine (SSet.Subcomplex.unionProd.isPushout (latchSub E N) ∂Δ[N]).of_iso
    (whiskerRightIso e _).symm (Iso.refl _) (whiskerRightIso e _).symm (Iso.refl _) ?_ ?_ ?_ ?_
  · change _ ≫ 𝟙 _ = e.inv ▷ _ ≫ _
    rw [Category.comp_id, ← comp_whiskerRight, he]
  · exact (whisker_exchange (C := SSet.{u}) e.inv (∂Δ[N]).ι).symm
  · simp
  · change _ ≫ 𝟙 _ = e.inv ▷ _ ≫ _ ≫ _
    rw [Category.comp_id, ← Category.assoc, ← comp_whiskerRight]
    change _ = ((e.inv ≫ e.hom) ▷ _) ≫ _
    rw [Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-! ### The pushout square `F_N = F_n ⊔_{P_N} (E_N × Δ[N])` -/

variable (n : ℕ)

lemma epi_of_image_len {N : ℕ} {r : SimplexCategoryᵒᵖ} (β : r.unop ⟶ ⦋N⦌)
    (h : (image β).len = N) : Epi β := by
  have hδ : Mono (image.ι β) := inferInstance
  rw [SimplexCategory.mono_iff_injective] at hδ
  have hsurj : Function.Surjective (image.ι β).toOrderHom := by
    have hb : Function.Bijective (image.ι β).toOrderHom := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨hδ, ?_⟩
      simp only [Fintype.card_fin]
      change (image β).len + 1 = N + 1
      rw [h]
    exact hb.2
  have : Epi (image.ι β) := SimplexCategory.epi_iff_surjective.2 hsurj
  rw [← image.fac β]
  exact epi_comp _ _

lemma P_sub {r : SimplexCategoryᵒᵖ} (x : (E.obj (op ⦋n + 1⦌)).obj r) (β : r.unop ⟶ ⦋n + 1⦌)
    (h : (x, SSet.stdSimplex.objEquiv.symm β) ∈ (P E (n + 1)).obj r) :
    (E.map β.op).app r x ∈ (skelSub E n).obj r := by
  rcases (SSet.Subcomplex.mem_unionProd_iff _ _ _).1 h with hb | hx
  · rw [mem_boundary_iff_not_epi] at hb
    have hk : (image β).len ≤ n + 1 := SimplexCategory.len_le_of_mono (image.ι β)
    have hk' : (image β).len ≤ n := by
      rcases Nat.lt_or_ge (image β).len (n + 1) with h' | h'
      · omega
      · exact absurd (epi_of_image_len β (le_antisymm hk h')) hb
    refine ⟨(image β).len, hk', factorThruImage β, (E.map (image.ι β).op).app r x, ?_⟩
    have e1 : (E.map β.op).app r x = (E.map (factorThruImage β ≫ image.ι β).op).app r x := by
      rw [image.fac]
    rw [e1]
    change (E.map ((image.ι β).op ≫ (factorThruImage β).op)).app r x = _
    rw [E.map_comp]
    rfl
  · rw [mem_latchSub] at hx
    obtain ⟨m, hm, f, -, y, rfl⟩ := ((Diagonal.col E r).mem_degenerate_iff _).1 hx
    refine ⟨m, by omega, β ≫ f, y, ?_⟩
    change (E.map β.op).app r ((E.map f.op).app r y) = (E.map (f.op ≫ β.op)).app r y
    rw [E.map_comp]
    rfl

lemma notP {r : SimplexCategoryᵒᵖ} (x : (E.obj (op ⦋n + 1⦌)).obj r) (β : r.unop ⟶ ⦋n + 1⦌)
    (h : (x, SSet.stdSimplex.objEquiv.symm β) ∉ (P E (n + 1)).obj r) :
    x ∈ (Diagonal.col E r).nonDegenerate (n + 1) ∧ Epi β := by
  have key := fun hh => h ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2 hh)
  refine ⟨?_, ?_⟩
  · rw [SSet.mem_nonDegenerate_iff_notMem_degenerate, ← mem_latchSub]
    exact fun hx => key (Or.inr hx)
  · by_contra hb
    exact key (Or.inl ((mem_boundary_iff_not_epi _).2 hb))

/-- The attaching map `P_N E ⟶ F_n E` (`N = n + 1`): the chart of degree `N` restricted to
`P_N E` lands in the lower filtration. -/
noncomputable def attach : (P E (n + 1) : SSet.{u}) ⟶ skelF E n :=
  SSet.Subcomplex.lift ((P E (n + 1)).ι ≫ comp E ⦋n + 1⦌) (by
    rintro r _ ⟨p, rfl⟩
    obtain ⟨⟨x, b⟩, hp⟩ := p
    obtain ⟨β, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective b
    exact P_sub E n x β hp) ≫ fromSkel E n

lemma attach_ιF : attach E n ≫ ιF E n = (P E (n + 1)).ι ≫ comp E ⦋n + 1⦌ := by
  unfold attach ιF
  rw [Category.assoc, ← Category.assoc (fromSkel E n), fromSkel_toSkel, Category.id_comp]
  rfl

lemma attach_w : attach E n ≫ skelMap E n = (P E (n + 1)).ι ≫ chart E (n + 1) (n + 1) le_rfl := by
  rw [← cancel_mono (ιF E (n + 1)), Category.assoc, skelMap_ιF, attach_ιF, Category.assoc]
  congr 1
  exact (ι_ιF E (n + 1) ⟨⦋n + 1⦌, le_rfl⟩).symm

lemma ιF_injective (k : ℕ) (r : SimplexCategoryᵒᵖ) : Function.Injective ((ιF E k).app r) := by
  have h : Mono (ιF E k) := inferInstance
  rw [NatTrans.mono_iff_mono_app] at h
  exact (mono_iff_injective _).1 (h r)

lemma ιF_ch (k j : ℕ) (hj : j ≤ k) (r : SimplexCategoryᵒᵖ) (x : (E.obj (op ⦋j⦌)).obj r)
    (β : r.unop ⟶ ⦋j⦌) : (ιF E k).app r (ch E k j hj r x β) = (E.map β.op).app r x :=
  toSkel_ch E k j hj r x β

lemma skelMap_ιF_app (r : SimplexCategoryᵒᵖ) (w : (skelF E n).obj r) :
    (ιF E (n + 1)).app r ((skelMap E n).app r w) = (ιF E n).app r w :=
  congrArg (fun φ => φ.app r w) (skelMap_ιF E n)

lemma mem_range_chart_top {r : SimplexCategoryᵒᵖ} {m : ℕ} (h : m = n + 1) (hm : m ≤ n + 1)
    (y : (E.obj (op ⦋m⦌)).obj r) (f : r.unop ⟶ ⦋m⦌) :
    ch E (n + 1) m hm r y f ∈ Set.range ((chart E (n + 1) (n + 1) le_rfl).app r) := by
  subst h; exact ⟨_, rfl⟩

/-- For `N = n + 1`, the square
`P_N E ⟶ F_n E`, `P_N E ↪ E_N × Δ[N]`, `F_n E ↪ F_N E`, `E_N × Δ[N] ⟶ F_N E` is an actual
pushout of simplicial sets. -/
theorem skelPushout :
    IsPushout (attach E n) (P E (n + 1)).ι (skelMap E n) (chart E (n + 1) (n + 1) le_rfl) := by
  refine isPushout_of_app (attach_w E n) fun r => ?_
  have hr : Mono ((skelMap E n).app r) := by
    have h : Mono (skelMap E n) := inferInstance
    rw [NatTrans.mono_iff_mono_app] at h
    exact h r
  have hrinj : Function.Injective ((skelMap E n).app r) := (mono_iff_injective _).1 hr
  have w' : (attach E n).app r ≫ (skelMap E n).app r =
      (P E (n + 1)).ι.app r ≫ (chart E (n + 1) (n + 1) le_rfl).app r := by
    rw [← NatTrans.comp_app, attach_w, NatTrans.comp_app]
  refine Types.isPushout_of_isPullback_of_mono' ?_ ?_ ?_
  · rw [Types.isPullback_iff]
    refine ⟨w', fun x₁ y₁ h => Subtype.ext h.2, fun x₂ x₃ h => ?_⟩
    obtain ⟨x, b⟩ := x₃
    obtain ⟨β, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective b
    have hP : (x, SSet.stdSimplex.objEquiv.symm β) ∈ (P E (n + 1)).obj r := by
      by_contra hP
      obtain ⟨hx, hβ⟩ := notP E n x β hP
      have hz : (ιF E n).app r x₂ ∈ (skelSub E n).obj r := by
        rw [← range_ιF]; exact ⟨x₂, rfl⟩
      obtain ⟨m, hm, τ, y, hy⟩ := hz
      have h2 := congrArg ((ιF E (n + 1)).app r) h
      rw [skelMap_ιF_app] at h2
      change _ = (ιF E (n + 1)).app r (ch E (n + 1) (n + 1) le_rfl r x β) at h2
      rw [ιF_ch, hy] at h2
      obtain ⟨hle, -⟩ := ch_eq_nf E (n := n) hm r y τ β ⟨x, hx⟩ h2
      omega
    refine ⟨⟨_, hP⟩, hrinj ?_, rfl⟩
    exact (congrArg (fun φ => φ ⟨_, hP⟩) w').trans h.symm
  · ext w
    simp only [Set.sup_eq_union, Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    have hz : (ιF E (n + 1)).app r w ∈ (skelSub E (n + 1)).obj r := by
      rw [← range_ιF]; exact ⟨w, rfl⟩
    have hle := ez_le E hz
    have := (ez E r ((ιF E (n + 1)).app r w)).epi
    rcases Nat.lt_or_ge (ez E r ((ιF E (n + 1)).app r w)).m (n + 1) with hlt | hge
    · left
      have hz' : (ιF E (n + 1)).app r w ∈ (skelSub E n).obj r :=
        ⟨_, by omega, (ez E r _).f, (ez E r _).y.1, (ez E r _).eq⟩
      rw [← range_ιF] at hz'
      obtain ⟨w', hw'⟩ := hz'
      refine ⟨w', ιF_injective E (n + 1) r ?_⟩
      rw [skelMap_ιF_app]; exact hw'
    · right
      have hwe : w = ch E (n + 1) _ hle r (ez E r ((ιF E (n + 1)).app r w)).y.1
          (ez E r ((ιF E (n + 1)).app r w)).f := by
        apply ιF_injective E (n + 1) r
        rw [ιF_ch]
        exact (ez E r _).eq
      obtain ⟨a, ha⟩ := mem_range_chart_top E n (le_antisymm hle hge) hle _ _
      exact ⟨a, ha.trans hwe.symm⟩
  · rintro ⟨x, b⟩ ⟨x', b'⟩ h₁ h₂ h
    obtain ⟨β, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective b
    obtain ⟨β', rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective b'
    have hP : (x, SSet.stdSimplex.objEquiv.symm β) ∉ (P E (n + 1)).obj r :=
      fun hP => h₁ ⟨⟨_, hP⟩, rfl⟩
    have hP' : (x', SSet.stdSimplex.objEquiv.symm β') ∉ (P E (n + 1)).obj r :=
      fun hP => h₂ ⟨⟨_, hP⟩, rfl⟩
    obtain ⟨hx, hβ⟩ := notP E n x β hP
    obtain ⟨hx', hβ'⟩ := notP E n x' β' hP'
    have h2 := congrArg ((ιF E (n + 1)).app r) h
    change (ιF E (n + 1)).app r (ch E (n + 1) (n + 1) le_rfl r x β) =
      (ιF E (n + 1)).app r (ch E (n + 1) (n + 1) le_rfl r x' β') at h2
    rw [ιF_ch, ιF_ch] at h2
    have hz : (Diagonal.col E r).map β.op x = (Diagonal.col E r).map β'.op x' := h2
    obtain rfl := (Diagonal.col E r).unique_nonDegenerate_map (n := r.unop.len) _ β ⟨x, hx⟩ rfl
      β' ⟨x', hx'⟩ hz
    obtain h3 := (Diagonal.col E r).unique_nonDegenerate_simplex (n := r.unop.len) _ β ⟨x, hx⟩
      rfl β ⟨x', hx'⟩ hz
    rw [show x = x' from congrArg Subtype.val h3]

/-! ### Degree zero: `F_0 E = E_0` -/

lemma hom_zero_ext {a : SimplexCategory} (f g : a ⟶ ⦋0⦌) : f = g := by
  ext i : 3
  exact Subsingleton.elim (α := Fin 1) _ _

/-- **`F_0 E ≅ E_0 × Δ[0]`**: the degree-zero chart is an isomorphism. -/
theorem chart_zero_isIso : IsIso (chart E 0 0 le_rfl) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro r
  rw [isIso_iff_bijective]
  constructor
  · rintro ⟨x, b⟩ ⟨x', b'⟩ h
    obtain ⟨β, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective b
    obtain ⟨β', rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective b'
    rw [hom_zero_ext β' β] at h
    have h2 := congrArg ((ιF E 0).app r) h
    change (ιF E 0).app r (ch E 0 0 le_rfl r x β) = (ιF E 0).app r (ch E 0 0 le_rfl r x' β) at h2
    rw [ιF_ch, ιF_ch] at h2
    let sec : ⦋0⦌ ⟶ r.unop := SimplexCategory.const _ _ 0
    have hs : ∀ y : (E.obj (op ⦋0⦌)).obj r, (E.map sec.op).app r ((E.map β.op).app r y) = y := by
      intro y
      change ((E.map β.op ≫ E.map sec.op).app r) y = y
      rw [← E.map_comp, ← op_comp, hom_zero_ext (sec ≫ β) (𝟙 _), op_id, E.map_id]
      rfl
    have hx : x = x' := by rw [← hs x, ← hs x', h2]
    rw [hx, hom_zero_ext β' β]
  · intro w
    have hz : (ιF E 0).app r w ∈ (skelSub E 0).obj r := by
      rw [← range_ιF]; exact ⟨w, rfl⟩
    obtain ⟨m, hm, τ, y, hy⟩ := hz
    obtain rfl : m = 0 := by omega
    refine ⟨(y, SSet.stdSimplex.objEquiv.symm τ), ιF_injective E 0 r ?_⟩
    change (ιF E 0).app r (ch E 0 0 le_rfl r y τ) = _
    rw [ιF_ch, hy]

end StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.SkelPush
