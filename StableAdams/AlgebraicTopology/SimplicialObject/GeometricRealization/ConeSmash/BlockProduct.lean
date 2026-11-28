module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.ReducedTupleRigidity
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite products of split cone smashes with a constant factor

Data: a finite type `β` of blocks, for each block `b` a finite family `f b j : U b j → A b j`
(`j : κ b`, possibly empty: a rank-zero terminal block), and a constant space `K`.

* `blockProd f K : SimplexCategoryᵒᵖ ⥤ TopCat`, in degree `s` the `k`-product
  `K ×ₖ ∏ₖ_b (⋀ⱼ C(f b j))_s`;
* `RB f K = K ×ₖ ∏ₖ_b ⋀ⱼ M(f b j)`;
* **`blockFwd`**: the forward map `(k, (p_b), t) ↦ (k, (fwd_b(p_b, t))_b)`;
* **`blockFwd_injective`**: by normalising basepoint blocks, a face onto the support, the collapse
  of the flat family over `Σ b, κ b`, and the rigidity `rigidF`.
-/

noncomputable section

open CategoryTheory Opposite Topology StableAdams.ArithmeticFractureSquare.CompactTest unitInterval

universe u

namespace StableAdams.SimplicialSpaceRealization

variable {β : Type} {κ : β → Type} {U A : ∀ b, κ b → Type u} [∀ b j, TopologicalSpace (U b j)]
  [∀ b j, TopologicalSpace (A b j)] (f : ∀ b j, C(U b j, A b j)) (K : Type u) [TopologicalSpace K]

/-- Degree `s` of the block product. -/
abbrev BPt (s : SimplexCategory) : Type u :=
  kify.{u} (K × ∀ b, DPt (U := U b) (A := A b) s)

/-- The operator of the block product. -/
def bMap {s s' : SimplexCategory} (θ : s' ⟶ s) : C(BPt (U := U) (A := A) K s, BPt (U := U) (A := A) K s') :=
  kifyMap ((ContinuousMap.id K).prodMap (ContinuousMap.piMap fun b => dMap (U := U b) (A := A b) (f b) θ))

/-- Flat coordinate tuples. -/
abbrev FT (s : SimplexCategory) : Type u := ∀ q : Σ b, κ b, ConePt (U := U q.1 q.2) (A := A q.1 q.2) s

/-- The generator point of `k` and a flat tuple. -/
def bOf {s : SimplexCategory} (k : K) (x : FT (U := U) (A := A) s) : BPt (U := U) (A := A) K s :=
  WithGeneratedByTopology.equiv.symm (k, fun b => smashOf fun j => x ⟨b, j⟩)

theorem exists_bOf {s : SimplexCategory} (w : BPt (U := U) (A := A) K s) :
    ∃ k x, bOf (U := U) (A := A) K k x = w := by
  choose x hx using fun b => smashOf_surjective ((WithGeneratedByTopology.equiv w).2 b)
  refine ⟨(WithGeneratedByTopology.equiv w).1, fun q => x q.1 q.2, ?_⟩
  apply WithGeneratedByTopology.equiv.injective
  change ((WithGeneratedByTopology.equiv w).1, fun b => smashOf fun j => x b j) = _
  rw [show (fun b => smashOf fun j => x b j) = (WithGeneratedByTopology.equiv w).2 from
    funext fun b => hx b]

/-- **The block product** `K ×ₖ ∏ₖ_b ⋀ⱼ C(f b j)`. -/
def blockProd : SimplexCategoryᵒᵖ ⥤ TopCat.{u} where
  obj s := TopCat.of (BPt (U := U) (A := A) K s.unop)
  map θ := TopCat.ofHom (bMap f K θ.unop)
  map_id s := by
    ext w
    obtain ⟨k, x, rfl⟩ := exists_bOf K w
    change bOf K k (fun q => coneMapFun (f q.1 q.2) (𝟙 s.unop) (x q)) = bOf K k x
    simp only [coneMapFun_id, id]
  map_comp θ θ' := by
    ext w
    obtain ⟨k, x, rfl⟩ := exists_bOf K w
    change bOf K k (fun q => coneMapFun (f q.1 q.2) (θ'.unop ≫ θ.unop) (x q)) =
      bOf K k (fun q => coneMapFun (f q.1 q.2) θ'.unop (coneMapFun (f q.1 q.2) θ.unop (x q)))
    simp only [coneMapFun_comp, Function.comp_apply]

/-- The target `K ×ₖ ∏ₖ_b ⋀ⱼ M(f b j)`. -/
abbrev RB : Type u := kify.{u} (K × ∀ b, MSmash (f b))

theorem bMap_bOf {s s' : SimplexCategory} (θ : s' ⟶ s) (k : K) (x : FT (U := U) (A := A) s) :
    (blockProd f K).map θ.op (bOf K k x) = bOf K k fun q => coneMapFun (f q.1 q.2) θ (x q) := rfl

/-! ### The forward map -/

/-- The forward map in degree `s`. -/
def fwdB (s : SimplexCategory) : C(BPt (U := U) (A := A) K s × Δ.{u} s, RB f K) where
  toFun p := WithGeneratedByTopology.equiv.symm ((WithGeneratedByTopology.equiv p.1).1,
    fun b => fwdS (U := U b) (A := A b) (f b) s ((WithGeneratedByTopology.equiv p.1).2 b, p.2))
  continuous_toFun := by
    haveI : IsGeneratedBy tests.{u} (BPt (U := U) (A := A) K s × Δ.{u} s) :=
      isGeneratedBy_prod (Δ.{u} s)
    have he : Continuous fun p : BPt (U := U) (A := A) K s × Δ.{u} s =>
        WithGeneratedByTopology.equiv p.1 :=
      WithGeneratedByTopology.continuous_equiv.comp continuous_fst
    refine continuous_symm_comp ((continuous_fst.comp he).prodMk (continuous_pi fun b => ?_))
    exact (fwdS (f b) s).continuous.comp
      (((continuous_apply b).comp (continuous_snd.comp he)).prodMk continuous_snd)

/-- **The forward comparison** `Q(K ×ₖ ∏ₖ_b ⋀ⱼ C(f b j)) → K ×ₖ ∏ₖ_b ⋀ⱼ M(f b j)`. -/
def blockFwd : C(Q (blockProd f K), RB f K) :=
  lift (Z := blockProd f K) (fun s => fwdB f K s) fun {m s} θ w t => by
    obtain ⟨k, x, rfl⟩ := exists_bOf K w
    change (WithGeneratedByTopology.equiv (X := tests.{u})).symm (k, fun b => smashOf fun j =>
        fwdFun (f b j) m (coneMapFun (f b j) θ (x ⟨b, j⟩), t)) =
      (WithGeneratedByTopology.equiv (X := tests.{u})).symm (k, fun b => smashOf fun j =>
        fwdFun (f b j) s (x ⟨b, j⟩, simplexMap θ t))
    simp only [fwdFun_compat]

theorem blockFwd_mk (s : SimplexCategory) (k : K) (x : FT (U := U) (A := A) s) (t : Δ.{u} s) :
    blockFwd f K (mk (Z := blockProd f K) s (bOf K k x) t) =
      WithGeneratedByTopology.equiv.symm (k, fun b => smashOf fun j =>
        fwdFun (f b j) s (x ⟨b, j⟩, t)) := rfl

/-! ### Reduction -/

/-- Normalisation: a block containing a basepoint coordinate becomes the all-basepoint block. -/
def normB {s : SimplexCategory} (x : FT (U := U) (A := A) s) : FT (U := U) (A := A) s := by
  classical
  exact fun q => if ∃ j, x ⟨q.1, j⟩ = Sum.inl () then Sum.inl () else x q

theorem bOf_normB {s : SimplexCategory} (k : K) (x : FT (U := U) (A := A) s) :
    bOf (U := U) (A := A) K k (normB x) = bOf K k x := by
  classical
  unfold bOf
  congr 2
  funext b
  by_cases hb : ∃ j, x ⟨b, j⟩ = Sum.inl ()
  · obtain ⟨j, hj⟩ := hb
    rw [smashOf_of_mem (x := fun j => x ⟨b, j⟩) (j := j) hj,
      smashOf_of_mem (x := fun j => normB x ⟨b, j⟩) (j := j)]
    change (if ∃ j', x ⟨b, j'⟩ = Sum.inl () then Sum.inl () else x ⟨b, j⟩) = Sum.inl ()
    rw [ite_eq_left ⟨j, hj⟩]
  · congr 1
    funext j
    change (if ∃ j', x ⟨b, j'⟩ = Sum.inl () then Sum.inl () else x ⟨b, j⟩) = x ⟨b, j⟩
    rw [ite_eq_right hb]

/-- Block-normal tuples: a block containing a basepoint coordinate is entirely basepoint. -/
def BNorm {s : SimplexCategory} (x : FT (U := U) (A := A) s) : Prop :=
  ∀ b, (∃ j, x ⟨b, j⟩ = Sum.inl ()) → ∀ j, x ⟨b, j⟩ = Sum.inl ()

theorem bNorm_normB {s : SimplexCategory} (x : FT (U := U) (A := A) s) : BNorm (normB x) := by
  classical
  intro b hb j
  change (if ∃ j', x ⟨b, j'⟩ = Sum.inl () then Sum.inl () else x ⟨b, j⟩) = Sum.inl ()
  obtain ⟨j₀, hj₀⟩ := hb
  change (if ∃ j', x ⟨b, j'⟩ = Sum.inl () then Sum.inl () else x ⟨b, j₀⟩) = Sum.inl () at hj₀
  split_ifs at hj₀ ⊢ with h
  · rfl
  · exact absurd ⟨j₀, hj₀⟩ h

/-- The flat family. -/
abbrev fF : ∀ q : Σ b, κ b, C(U q.1 q.2, A q.1 q.2) := fun q => f q.1 q.2

theorem bNorm_collapse {s : SimplexCategory} (x : FT (U := U) (A := A) s) (hx : BNorm x) :
    BNorm (U := U) (A := A) (collapsePt (U := fun q : Σ b, κ b => U q.1 q.2)
      (A := fun q : Σ b, κ b => A q.1 q.2) x) := by
  intro b hb j
  obtain ⟨j₀, hj₀⟩ := hb
  rw [collapsePt_eq_inl_iff] at hj₀ ⊢
  exact hx b ⟨j₀, hj₀⟩ j

/-- **Reduction of block generators.** -/
theorem reduceB (s : SimplexCategory) (k : K) (x : FT (U := U) (A := A) s) (t : Δ.{u} s) :
    ∃ (q : SimplexCategory) (y : FT (U := U) (A := A) q) (t' : Δ.{u} q),
      IsRed (U := fun q : Σ b, κ b => U q.1 q.2) (A := fun q : Σ b, κ b => A q.1 q.2) y t' ∧
      BNorm y ∧ mk (Z := blockProd f K) s (bOf K k x) t = mk (Z := blockProd f K) q (bOf K k y) t' := by
  classical
  obtain ⟨s', δ, t', hδ, hpos⟩ := exists_face s t
  have h1 : mk (Z := blockProd f K) s (bOf K k x) t =
      mk (Z := blockProd f K) s' (bOf K k fun q => coneMapFun (f q.1 q.2) δ (x q)) t' := by
    have := mk_rel (Z := blockProd f K) δ (bOf K k x) t'
    rw [hδ, bMap_bOf] at this
    exact this.symm
  have hn := bOf_normB (U := U) (A := A) K k (fun q => coneMapFun (f q.1 q.2) δ (x q))
  obtain ⟨x', hx'⟩ : ∃ x', normB (U := U) (A := A) (fun q => coneMapFun (f q.1 q.2) δ (x q)) = x' :=
    ⟨_, rfl⟩
  have hbn : BNorm x' := hx' ▸ bNorm_normB _
  rw [hx'] at hn
  refine ⟨_, collapsePt (U := fun q : Σ b, κ b => U q.1 q.2) (A := fun q : Σ b, κ b => A q.1 q.2) x',
    simplexMap (collapse (U := fun q : Σ b, κ b => U q.1 q.2) (A := fun q : Σ b, κ b => A q.1 q.2) x') t',
    isRed_collapse _ t' hpos, bNorm_collapse x' hbn, ?_⟩
  rw [h1, ← hn]
  have h2 : x' = fun q => coneMapFun (f q.1 q.2) (collapse (U := fun q : Σ b, κ b => U q.1 q.2)
      (A := fun q : Σ b, κ b => A q.1 q.2) x') (collapsePt (U := fun q : Σ b, κ b => U q.1 q.2)
      (A := fun q : Σ b, κ b => A q.1 q.2) x' q) :=
    funext fun q => (coneMapFun_collapsePt (fF f) x' q).symm
  conv_lhs => rw [h2]
  exact mk_rel (Z := blockProd f K) (collapse (U := fun q : Σ b, κ b => U q.1 q.2)
    (A := fun q : Σ b, κ b => A q.1 q.2) x') (bOf K k (collapsePt (U := fun q : Σ b, κ b => U q.1 q.2)
    (A := fun q : Σ b, κ b => A q.1 q.2) x')) t'

/-! ### Injectivity -/

theorem fwd_block_eq {q q' : SimplexCategory} {y : FT (U := U) (A := A) q} {t : Δ.{u} q}
    {y' : FT (U := U) (A := A) q'} {t' : Δ.{u} q'}
    (hr : IsRed (U := fun q : Σ b, κ b => U q.1 q.2) (A := fun q : Σ b, κ b => A q.1 q.2) y t)
    (hr' : IsRed (U := fun q : Σ b, κ b => U q.1 q.2) (A := fun q : Σ b, κ b => A q.1 q.2) y' t')
    (hn : BNorm y) (hn' : BNorm y') (b : β)
    (h : (smashOf fun j => fwdFun (f b j) q (y ⟨b, j⟩, t) : MSmash (f b)) =
      smashOf fun j => fwdFun (f b j) q' (y' ⟨b, j⟩, t')) (j : κ b) :
    fwdFun (f b j) q (y ⟨b, j⟩, t) = fwdFun (f b j) q' (y' ⟨b, j⟩, t') := by
  have : Nonempty (κ b) := ⟨j⟩
  rcases smashOf_eq_iff.1 h with h | ⟨⟨i, hi⟩, ⟨i', hi'⟩⟩
  · exact congrFun h j
  · rw [fwdFun_eq_base_iff (f := fF f) ⟨b, i⟩ _ t hr.pos] at hi
    rw [fwdFun_eq_base_iff (f := fF f) ⟨b, i'⟩ _ t' hr'.pos] at hi'
    rw [hn b ⟨i, hi⟩ j, hn' b ⟨i', hi'⟩ j]
    rfl

/-- **The block forward comparison is injective.** -/
theorem blockFwd_injective : Function.Injective (blockFwd f K) := by
  intro p p' hpp'
  obtain ⟨s, w, t, rfl⟩ := mk_surjective p
  obtain ⟨s', w', t', rfl⟩ := mk_surjective p'
  obtain ⟨k, x, rfl⟩ := exists_bOf K w
  obtain ⟨k', x', rfl⟩ := exists_bOf K w'
  obtain ⟨q, y, ty, hr, hn, h1⟩ := reduceB f K s k x t
  obtain ⟨q', y', ty', hr', hn', h2⟩ := reduceB f K s' k' x' t'
  rw [h1, h2] at hpp' ⊢
  rw [blockFwd_mk, blockFwd_mk] at hpp'
  have hp := WithGeneratedByTopology.equiv.symm.injective hpp'
  obtain ⟨rfl, hb⟩ := Prod.mk.inj hp
  have hsig := rigidF (f := fF f) hr hr' fun qq =>
    fwd_block_eq f hr hr' hn hn' qq.1 (congrFun hb qq.1) qq.2
  obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 hsig
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq h3)
  rfl

end StableAdams.SimplicialSpaceRealization
