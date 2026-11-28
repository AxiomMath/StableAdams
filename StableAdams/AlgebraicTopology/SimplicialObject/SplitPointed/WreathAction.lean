module

public import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.SmashPower.FiberPower
import all Aesop.Builder.Tactic
import all Mathlib.Tactic.Linarith.Datatypes
import all Mathlib.Tactic.Observe
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Actions on split simplicial objects and the wreath actions on their smash powers

A group object `G` over `B` acting on the complements of a split simplicial object `K`
(compatibly with all operators) induces, on each smash power `K^{∧ (n+1)}`, the action of
permutations and `G^{n+1}` with the convention that the `j`-th output coordinate is the
`σ(j)`-th input acted on by `g_j`.
-/

universe v u

open CategoryTheory CategoryTheory.Limits

namespace StableAdams.AlgebraicPermutativeCategories

namespace SplitSimplicial

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [FinitaryExtensive C] {B : C}
  {K : SplitSimplicial B} {G : C} (pG : G ⟶ B)

/-- Transport between pullbacks of equal maps (generic). -/
noncomputable def pbTr {X Y Z : C} {f f' : X ⟶ Z} {g g' : Y ⟶ Z} (hf : f = f') (hg : g = g') :
    pullback f g ⟶ pullback f' g' :=
  pullback.map f g f' g' (𝟙 X) (𝟙 Y) (𝟙 Z) (by rw [hf, Category.comp_id, Category.id_comp])
    (by rw [hg, Category.comp_id, Category.id_comp])

@[reassoc (attr := simp)] lemma pbTr_fst {X Y Z : C} {f f' : X ⟶ Z} {g g' : Y ⟶ Z}
    (hf : f = f') (hg : g = g') : pbTr hf hg ≫ pullback.fst f' g' = pullback.fst f g := by
  rw [pbTr, pbMap_fst, Category.comp_id]

@[reassoc (attr := simp)] lemma pbTr_snd {X Y Z : C} {f f' : X ⟶ Z} {g g' : Y ⟶ Z}
    (hf : f = f') (hg : g = g') : pbTr hf hg ≫ pullback.snd f' g' = pullback.snd f g := by
  rw [pbTr, pbMap_snd, Category.comp_id]

omit [FinitaryExtensive C] in
lemma liftEqG {T X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z} {u u' : T ⟶ X} {v v' : T ⟶ Y}
    (hu : u = u') (hv : v = v') (h : u ≫ f = v ≫ g) :
    pullback.lift u v h = pullback.lift u' v' (by rw [← hu, ← hv]; exact h) := by
  subst hu hv; rfl

omit [FinitaryExtensive C] in
@[reassoc] lemma lift_pbMap_gen {T X Y Z X' Y' Z' : C} {f₁ : X ⟶ Z} {g₁ : Y ⟶ Z} {f₂ : X' ⟶ Z'}
    {g₂ : Y' ⟶ Z'} (i₁ : X ⟶ X') (i₂ : Y ⟶ Y') (i₃ : Z ⟶ Z') (e₁ : f₁ ≫ i₃ = i₁ ≫ f₂)
    (e₂ : g₁ ≫ i₃ = i₂ ≫ g₂) (a : T ⟶ X) (b : T ⟶ Y) (h : a ≫ f₁ = b ≫ g₁) :
    pullback.lift a b h ≫ pullback.map f₁ g₁ f₂ g₂ i₁ i₂ i₃ e₁ e₂ =
      pullback.lift (a ≫ i₁) (b ≫ i₂) (by rw [Category.assoc, ← e₁, ← Category.assoc, h,
        Category.assoc, e₂, Category.assoc]) := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, pullback.lift_snd]

variable (s : SimplexCategory) (a : pullback (K.p s) pG ⟶ K.obj' s)

/-- The pointed action on `B ⨿ K'_s` induced by an action on the complement. -/
noncomputable def actFull : pullback (splitStr (K.p s)) pG ⟶ B ⨿ K.obj' s :=
  (BinaryCofan.IsColimit.desc' (pbLIsColimit (splitStr (K.p s)) pG)
    (pbTr (inl_splitStr (K.p s)) rfl ≫ pullback.fst _ _ ≫ coprod.inl)
    (pbTr (inr_splitStr (K.p s)) rfl ≫ a ≫ coprod.inr)).1

lemma pbL₁_actFull : pbL₁ (splitStr (K.p s)) pG ≫ actFull pG s a =
    pbTr (inl_splitStr (K.p s)) rfl ≫ pullback.fst _ _ ≫ coprod.inl :=
  (BinaryCofan.IsColimit.desc' (pbLIsColimit (splitStr (K.p s)) pG) _ _).2.1

lemma pbL₂_actFull : pbL₂ (splitStr (K.p s)) pG ≫ actFull pG s a =
    pbTr (inr_splitStr (K.p s)) rfl ≫ a ≫ coprod.inr :=
  (BinaryCofan.IsColimit.desc' (pbLIsColimit (splitStr (K.p s)) pG) _ _).2.2

variable {T : C}

@[reassoc] lemma actFull_base (b : T ⟶ B) (g : T ⟶ G) (h : b = g ≫ pG) :
    pullback.lift (b ≫ coprod.inl) g (by rw [Category.assoc, inl_splitStr, Category.comp_id, h]) ≫
      actFull pG s a = b ≫ coprod.inl := by
  have e : pullback.lift (b ≫ coprod.inl) g (by rw [Category.assoc, inl_splitStr,
      Category.comp_id, h]) = pullback.lift (f := coprod.inl ≫ splitStr (K.p s)) (g := pG) b g
        (by rw [inl_splitStr, Category.comp_id, h]) ≫ pbL₁ (splitStr (K.p s)) pG := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pbL₁_fst, pullback.lift_fst_assoc]
    · rw [pullback.lift_snd, Category.assoc, pbL₁_snd, pullback.lift_snd]
  rw [e, Category.assoc, pbL₁_actFull, pbTr_fst_assoc, pullback.lift_fst_assoc]

@[reassoc] lemma actFull_inr (x : T ⟶ K.obj' s) (g : T ⟶ G) (h : x ≫ K.p s = g ≫ pG) :
    pullback.lift (x ≫ coprod.inr) g (by rw [Category.assoc, inr_splitStr, h]) ≫
      actFull pG s a = pullback.lift x g h ≫ a ≫ coprod.inr := by
  have e : pullback.lift (x ≫ coprod.inr) g (by rw [Category.assoc, inr_splitStr, h]) =
      pullback.lift (f := coprod.inr ≫ splitStr (K.p s)) (g := pG) x g
        (by rw [inr_splitStr, h]) ≫ pbL₂ (splitStr (K.p s)) pG := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pbL₂_fst, pullback.lift_fst_assoc]
    · rw [pullback.lift_snd, Category.assoc, pbL₂_snd, pullback.lift_snd]
  have e₂ : pullback.lift (f := coprod.inr ≫ splitStr (K.p s)) (g := pG) x g
      (by rw [inr_splitStr, h]) ≫ pbTr (inr_splitStr (K.p s)) rfl = pullback.lift x g h := by
    apply pullback.hom_ext
    · rw [Category.assoc, pbTr_fst, pullback.lift_fst, pullback.lift_fst]
    · rw [Category.assoc, pbTr_snd, pullback.lift_snd, pullback.lift_snd]
  rw [e, Category.assoc, pbL₂_actFull, reassoc_of% e₂]

variable (K) {pG}

/-- A right action of the group object `(G, e, μ)` over `B` on the complements of `K`,
compatible with all simplicial operators (through the induced pointed actions). -/
structure SplitAct (e : B ⟶ G) (μ : pullback pG pG ⟶ G) (he : e ≫ pG = 𝟙 B)
    (hμ : μ ≫ pG = pullback.fst _ _ ≫ pG) where
  /-- The action on the complement in degree `s`. -/
  a : ∀ s, pullback (K.p s) pG ⟶ K.obj' s
  a_p : ∀ s, a s ≫ K.p s = pullback.fst _ _ ≫ K.p s
  natural : ∀ {r s : SimplexCategory} (α : r ⟶ s),
    pullback.map _ _ _ _ (K.map α).hom (𝟙 G) (𝟙 B)
      (by rw [Category.comp_id, SplitHom.comm]) (by rw [Category.comp_id, Category.id_comp]) ≫
      actFull pG r (a r) = actFull pG s (a s) ≫ (K.map α).hom
  unit : ∀ s {T : C} (x : T ⟶ K.obj' s),
    pullback.lift x (x ≫ K.p s ≫ e) (by rw [Category.assoc, Category.assoc, he, Category.comp_id])
      ≫ a s = x
  assoc : ∀ s {T : C} (x : T ⟶ K.obj' s) (g h : T ⟶ G) (hxg : x ≫ K.p s = g ≫ pG)
    (hgh : g ≫ pG = h ≫ pG),
    pullback.lift (pullback.lift x g hxg ≫ a s) h
        (by rw [Category.assoc, a_p, pullback.lift_fst_assoc, hxg, hgh]) ≫ a s =
      pullback.lift x (pullback.lift g h hgh ≫ μ)
        (by rw [Category.assoc, hμ, pullback.lift_fst_assoc, hxg]) ≫ a s

variable {K} {e : B ⟶ G} {μ : pullback pG pG ⟶ G} {he : e ≫ pG = 𝟙 B}
  {hμ : μ ≫ pG = pullback.fst _ _ ≫ pG} (A : SplitAct K e μ he hμ)

/-- The action on a complement point. -/
noncomputable abbrev SplitAct.actPt {s : SimplexCategory} (x : T ⟶ K.obj' s) (g : T ⟶ G)
    (h : x ≫ K.p s = g ≫ pG) : T ⟶ K.obj' s :=
  pullback.lift x g h ≫ A.a s

lemma SplitAct.actPt_p {s : SimplexCategory} (x : T ⟶ K.obj' s) (g : T ⟶ G) (h : x ≫ K.p s = g ≫ pG) :
    A.actPt x g h ≫ K.p s = x ≫ K.p s := by
  rw [Category.assoc, A.a_p, pullback.lift_fst_assoc]

/-- Operators on acted complement points (point form of `natural`). -/
lemma SplitAct.actPt_map {r s : SimplexCategory} (α : r ⟶ s) (x : T ⟶ K.obj' s) (g : T ⟶ G)
    (h : x ≫ K.p s = g ≫ pG) :
    A.actPt x g h ≫ coprod.inr ≫ (K.map α).hom =
      pullback.lift (x ≫ coprod.inr ≫ (K.map α).hom) g
        (by rw [Category.assoc, Category.assoc, SplitHom.comm, inr_splitStr, h]) ≫
        actFull pG r (A.a r) := by
  have key := pullback.lift (f := splitStr (K.p s)) (g := pG) (x ≫ coprod.inr) g
    (by rw [Category.assoc, inr_splitStr, h]) ≫= A.natural α
  rw [actFull_inr_assoc _ _ _ x g h] at key
  rw [Category.assoc, ← key, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · rw [Category.assoc, pbMap_fst, pullback.lift_fst_assoc, pullback.lift_fst, Category.assoc]
  · rw [Category.assoc, pbMap_snd, pullback.lift_snd_assoc, pullback.lift_snd, Category.comp_id]

variable {s : SimplexCategory} {n : ℕ}

attribute [reassoc] prj_p

lemma SplitAct.actPt_congr {x x' : T ⟶ K.obj' s} (hx : x = x') (g : T ⟶ G)
    (h : x ≫ K.p s = g ≫ pG) : A.actPt x g h = A.actPt x' g (hx ▸ h) := by
  subst hx; rfl

/-- The wreath action on a complement point of `K^{∧ (n+1)}`: the `j`-th coordinate of
`x · (σ, g)` is `x_{σ j} · g_j`. -/
noncomputable def SplitAct.powActPt (σ : Equiv.Perm (Fin (n + 1))) (x : T ⟶ (K.smashPow n).obj' s)
    (g : Fin (n + 1) → (T ⟶ G)) (hg : ∀ j, x ≫ (K.smashPow n).p s = g j ≫ pG) :
    T ⟶ (K.smashPow n).obj' s :=
  liftN (x ≫ (K.smashPow n).p s) n
    (fun j => A.actPt (x ≫ K.prj s n (σ j)) (g j) (by rw [Category.assoc, prj_p]; exact hg j))
    (fun j => by rw [A.actPt_p, Category.assoc, prj_p])

lemma SplitAct.powActPt_prj (σ : Equiv.Perm (Fin (n + 1))) (x : T ⟶ (K.smashPow n).obj' s)
    (g : Fin (n + 1) → (T ⟶ G)) (hg : ∀ j, x ≫ (K.smashPow n).p s = g j ≫ pG) (j : Fin (n + 1)) :
    A.powActPt σ x g hg ≫ K.prj s n j =
      A.actPt (x ≫ K.prj s n (σ j)) (g j) (by rw [Category.assoc, prj_p]; exact hg j) :=
  liftN_prj _ _ _ _

lemma SplitAct.powActPt_p (σ : Equiv.Perm (Fin (n + 1))) (x : T ⟶ (K.smashPow n).obj' s)
    (g : Fin (n + 1) → (T ⟶ G)) (hg : ∀ j, x ≫ (K.smashPow n).p s = g j ≫ pG) :
    A.powActPt σ x g hg ≫ (K.smashPow n).p s = x ≫ (K.smashPow n).p s :=
  liftN_p _ _ _

/-- The identity element acts trivially. -/
lemma SplitAct.powActPt_one (x : T ⟶ (K.smashPow n).obj' s) :
    A.powActPt 1 x (fun _ => x ≫ (K.smashPow n).p s ≫ e)
      (fun _ => by rw [Category.assoc, Category.assoc, he, Category.comp_id]) = x := by
  apply prjN_ext n
  intro j
  rw [A.powActPt_prj]
  simp only [Equiv.Perm.one_apply]
  have := A.unit s (x ≫ K.prj s n j)
  refine Eq.trans ?_ this
  congr 1
  rw [Category.assoc, prj_p_assoc]

/-- The wreath action is a right action: `(x · (σ, g)) · (τ, h) = x · (σ τ, (g ∘ τ) h)`. -/
lemma SplitAct.powActPt_mul (σ τ : Equiv.Perm (Fin (n + 1))) (x : T ⟶ (K.smashPow n).obj' s)
    (g h : Fin (n + 1) → (T ⟶ G)) (hg : ∀ j, x ≫ (K.smashPow n).p s = g j ≫ pG)
    (hh : ∀ j, x ≫ (K.smashPow n).p s = h j ≫ pG) :
    A.powActPt τ (A.powActPt σ x g hg) h (fun j => by rw [A.powActPt_p]; exact hh j) =
      A.powActPt (σ * τ) x (fun j => pullback.lift (g (τ j)) (h j)
        ((hg (τ j)).symm.trans (hh j)) ≫ μ)
        (fun j => by rw [Category.assoc, hμ, pullback.lift_fst_assoc, hg]) := by
  apply prjN_ext n
  intro j
  have e : A.powActPt σ x g hg ≫ K.prj s n (τ j) =
      A.actPt (x ≫ K.prj s n (σ (τ j))) (g (τ j)) (by rw [Category.assoc, prj_p]; exact hg _) :=
    A.powActPt_prj _ _ _ _ _
  exact (A.powActPt_prj τ _ _ _ j).trans ((A.actPt_congr e _ _).trans
    ((A.assoc s _ _ _ _ _).trans (A.powActPt_prj (σ * τ) x (fun j => pullback.lift (g (τ j)) (h j)
      ((hg (τ j)).symm.trans (hh j)) ≫ μ) _ j).symm))

lemma SplitAct.actPt_comp {P : C} (q : P ⟶ T) (x : T ⟶ K.obj' s) (g : T ⟶ G)
    (h : x ≫ K.p s = g ≫ pG) :
    q ≫ A.actPt x g h = A.actPt (q ≫ x) (q ≫ g) (by rw [Category.assoc, h, Category.assoc]) := by
  rw [SplitAct.actPt, ← Category.assoc, comp_pullbackLift]

@[reassoc] lemma SplitAct.powActPt_comp {P : C} (q : P ⟶ T) (σ : Equiv.Perm (Fin (n + 1)))
    (x : T ⟶ (K.smashPow n).obj' s) (g : Fin (n + 1) → (T ⟶ G))
    (hg : ∀ j, x ≫ (K.smashPow n).p s = g j ≫ pG) :
    q ≫ A.powActPt σ x g hg = A.powActPt σ (q ≫ x) (fun j => q ≫ g j)
      (fun j => by rw [Category.assoc, hg j, Category.assoc]) := by
  apply prjN_ext n
  intro j
  rw [Category.assoc, A.powActPt_prj, A.powActPt_prj, A.actPt_comp]
  exact A.actPt_congr (Category.assoc _ _ _).symm _ _

/-- A group-tuple: an object `Γ` over `B` with `n+1` coordinate maps to `G`. -/
structure Tuple (pG : G ⟶ B) (n : ℕ) where
  /-- The object. -/
  Γ : C
  /-- Its structure map. -/
  pΓ : Γ ⟶ B
  /-- The coordinates. -/
  γ : Fin (n + 1) → (Γ ⟶ G)
  hγ : ∀ j, γ j ≫ pG = pΓ

variable (σ : Equiv.Perm (Fin (n + 1))) (Γ : Tuple pG n) (s)

/-- The complement action of `(σ, γ)` on `K^{∧ (n+1)}`. -/
noncomputable def SplitAct.powActC :
    pullback ((K.smashPow n).p s) Γ.pΓ ⟶ (K.smashPow n).obj' s :=
  A.powActPt σ (pullback.fst _ _) (fun j => pullback.snd _ _ ≫ Γ.γ j)
    (fun j => by rw [Category.assoc, Γ.hγ, pullback.condition])

/-- The pointed action of `(σ, γ)` on `(K^{∧ (n+1)})_s`, fixing the basepoint summand. -/
noncomputable def SplitAct.powAct :
    pullback (splitStr ((K.smashPow n).p s)) Γ.pΓ ⟶ B ⨿ (K.smashPow n).obj' s :=
  actFull Γ.pΓ s (A.powActC s σ Γ)

variable {σ Γ s}

lemma SplitAct.powActC_pt (x : T ⟶ (K.smashPow n).obj' s) (t : T ⟶ Γ.Γ)
    (h : x ≫ (K.smashPow n).p s = t ≫ Γ.pΓ) :
    pullback.lift x t h ≫ A.powActC s σ Γ =
      A.powActPt σ x (fun j => t ≫ Γ.γ j) (fun j => by rw [Category.assoc, Γ.hγ, h]) := by
  rw [SplitAct.powActC, A.powActPt_comp]
  congr 1
  · exact pullback.lift_fst _ _ _
  · funext j; rw [← Category.assoc, pullback.lift_snd]

variable {r : SimplexCategory} (α : r ⟶ s) {σ : Equiv.Perm (Fin (n + 1))}

/-- If every coordinate of `x` survives `α`, so does every coordinate of `x · (σ, g)`. -/
lemma SplitAct.powActPt_survive (x : T ⟶ (K.smashPow n).obj' s) (g : Fin (n + 1) → (T ⟶ G))
    (hg : ∀ j, x ≫ (K.smashPow n).p s = g j ≫ pG) (z : Fin (n + 1) → (T ⟶ K.obj' r))
    (hz : ∀ j, x ≫ K.prj s n j ≫ coprod.inr ≫ (K.map α).hom = z j ≫ coprod.inr) :
    A.powActPt σ x g hg ≫ coprod.inr ≫ ((K.smashPow n).map α).hom =
      A.powActPt σ (liftN (x ≫ (K.smashPow n).p s) n z (fun j => by
          have := hz j =≫ splitStr (K.p r)
          simp only [Category.assoc, SplitHom.comm, inr_splitStr, prj_p] at this
          exact this.symm)) g (fun j => by rw [liftN_p]; exact hg j) ≫ coprod.inr := by
  have hz' : ∀ j, A.powActPt σ x g hg ≫ K.prj s n j ≫ coprod.inr ≫ (K.map α).hom =
      A.actPt (z (σ j)) (g j) (by
        have := hz (σ j) =≫ splitStr (K.p r)
        simp only [Category.assoc, SplitHom.comm, inr_splitStr, prj_p] at this
        rw [← this]; exact hg j) ≫ coprod.inr := by
    intro j
    rw [reassoc_of% (A.powActPt_prj σ x g hg j)]
    refine (Category.assoc _ _ _).symm.trans ((A.actPt_map α _ _ _).trans ?_)
    rw [liftEqG (by simpa only [Category.assoc] using hz (σ j)) rfl, actFull_inr]
    exact (Category.assoc _ _ _).symm
  rw [powMap_survive _ _ _ _ hz']
  congr 1
  apply prjN_ext n
  intro j
  rw [liftN_prj, A.powActPt_prj]
  exact A.actPt_congr (liftN_prj _ _ _ _).symm _ _

/-- If some coordinate of `x` collapses under `α`, so does `x · (σ, g)`. -/
lemma SplitAct.powActPt_collapse (x : T ⟶ (K.smashPow n).obj' s) (g : Fin (n + 1) → (T ⟶ G))
    (hg : ∀ j, x ≫ (K.smashPow n).p s = g j ≫ pG) (j₀ : Fin (n + 1)) (b : T ⟶ B)
    (hb : x ≫ K.prj s n j₀ ≫ coprod.inr ≫ (K.map α).hom = b ≫ coprod.inl) :
    A.powActPt σ x g hg ≫ coprod.inr ≫ ((K.smashPow n).map α).hom = b ≫ coprod.inl := by
  have hb' : b = g (σ.symm j₀) ≫ pG := by
    have := hb =≫ splitStr (K.p r)
    simp only [Category.assoc, SplitHom.comm, inr_splitStr, prj_p, inl_splitStr,
      Category.comp_id] at this
    rw [← this]; exact hg _
  refine powMap_collapse _ _ _ (σ.symm j₀) b ?_
  rw [reassoc_of% (A.powActPt_prj σ x g hg (σ.symm j₀))]
  refine (Category.assoc _ _ _).symm.trans ((A.actPt_map α _ _ _).trans ?_)
  have e : x ≫ K.prj s n (σ (σ.symm j₀)) ≫ coprod.inr ≫ (K.map α).hom = b ≫ coprod.inl := by
    rw [Equiv.apply_symm_apply]; exact hb
  rw [liftEqG ((Category.assoc _ _ _).trans e) rfl, actFull_base _ _ _ _ _ hb']

variable {Γ : Tuple pG n}

@[reassoc] lemma SplitAct.powAct_inr (x : T ⟶ (K.smashPow n).obj' s) (t : T ⟶ Γ.Γ)
    (h : x ≫ (K.smashPow n).p s = t ≫ Γ.pΓ) :
    pullback.lift (x ≫ coprod.inr) t (by rw [Category.assoc, inr_splitStr, h]) ≫
      A.powAct s σ Γ = A.powActPt σ x (fun j => t ≫ Γ.γ j)
        (fun j => by rw [Category.assoc, Γ.hγ, h]) ≫ coprod.inr := by
  rw [SplitAct.powAct, actFull_inr _ _ _ x t h, reassoc_of% (A.powActC_pt x t h)]

@[reassoc] lemma SplitAct.powAct_base (b : T ⟶ B) (t : T ⟶ Γ.Γ) (h : b = t ≫ Γ.pΓ) :
    pullback.lift (b ≫ coprod.inl) t (by rw [Category.assoc, inl_splitStr, Category.comp_id, h]) ≫
      A.powAct s σ Γ = b ≫ coprod.inl :=
  actFull_base _ _ _ b t h

lemma SplitAct.powActPt_congr {x x' : T ⟶ (K.smashPow n).obj' s} {g g' : Fin (n + 1) → (T ⟶ G)}
    (hx : x = x') (hg' : g = g') (hg : ∀ j, x ≫ (K.smashPow n).p s = g j ≫ pG) :
    A.powActPt σ x g hg = A.powActPt σ x' g' (by subst hx hg'; exact hg) := by
  subst hx hg'; rfl

/-- The power action on a point `x ≫ inr ≫ α^*`, for an arbitrary complement point `x`. -/
lemma SplitAct.powAct_inr_map (x : T ⟶ (K.smashPow n).obj' s) (t : T ⟶ Γ.Γ)
    (h : x ≫ (K.smashPow n).p s = t ≫ Γ.pΓ) :
    pullback.lift (x ≫ coprod.inr ≫ ((K.smashPow n).map α).hom) t (by
        rw [Category.assoc, Category.assoc, SplitHom.comm, inr_splitStr, h]) ≫
      A.powAct r σ Γ = A.powActPt σ x (fun j => t ≫ Γ.γ j)
        (fun j => by rw [Category.assoc, Γ.hγ, h]) ≫ coprod.inr ≫ ((K.smashPow n).map α).hom := by
  classical
  apply split_extN (n + 1) (fun j => x ≫ K.prj s n j ≫ coprod.inr ≫ (K.map α).hom)
  intro P q hq
  rw [← Category.assoc, comp_pullbackLift, A.powActPt_comp_assoc]
  by_cases hall : ∀ j, ∃ z : P ⟶ K.obj' r,
      q ≫ x ≫ K.prj s n j ≫ coprod.inr ≫ (K.map α).hom = z ≫ coprod.inr
  · choose z hz0 using hall
    have hz : ∀ j, (q ≫ x) ≫ K.prj s n j ≫ coprod.inr ≫ (K.map α).hom = z j ≫ coprod.inr :=
      fun j => (Category.assoc _ _ _).trans (hz0 j)
    rw [A.powActPt_survive α _ _ _ z hz]
    have e := powMap_survive α n (q ≫ x) z hz
    rw [liftEqG ((Category.assoc _ _ _).symm.trans e) rfl, A.powAct_inr _ _ (by
      rw [liftN_p, Category.assoc, h, Category.assoc])]
    congr 1
    exact A.powActPt_congr rfl (funext fun j => Category.assoc _ _ _) _
  · simp only [not_forall, not_exists] at hall
    obtain ⟨j₀, hj₀⟩ := hall
    obtain ⟨b, hb⟩ := (hq j₀).resolve_right (fun ⟨z, hz⟩ => hj₀ z hz)
    have hb' : b = (q ≫ t) ≫ Γ.pΓ := by
      have := hb =≫ splitStr (K.p r)
      simp only [Category.assoc, SplitHom.comm, inr_splitStr, prj_p, inl_splitStr,
        Category.comp_id] at this
      rw [← this, h, Category.assoc]
    rw [A.powActPt_collapse α _ _ _ j₀ b (by simpa only [Category.assoc] using hb)]
    have e := powMap_collapse α n (q ≫ x) j₀ b (by simpa only [Category.assoc] using hb)
    rw [liftEqG ((Category.assoc _ _ _).symm.trans e) rfl, A.powAct_base _ _ hb']

/-- The power action commutes with every simplicial operator of `K^{∧ (n+1)}`. -/
theorem SplitAct.powAct_natural :
    pullback.map _ _ _ _ ((K.smashPow n).map α).hom (𝟙 Γ.Γ) (𝟙 B)
        (by rw [Category.comp_id, SplitHom.comm]) (by rw [Category.comp_id, Category.id_comp]) ≫
      A.powAct r σ Γ = A.powAct s σ Γ ≫ ((K.smashPow n).map α).hom := by
  apply split_ext1 (pullback.fst (splitStr ((K.smashPow n).p s)) Γ.pΓ)
  intro P q hq
  have hc := q ≫= pullback.condition (f := splitStr ((K.smashPow n).p s)) (g := Γ.pΓ)
  have hqe : q = pullback.lift (q ≫ pullback.fst _ _) (q ≫ pullback.snd _ _)
      (by simpa only [Category.assoc] using hc) := by
    apply pullback.hom_ext <;> simp only [pullback.lift_fst, pullback.lift_snd]
  rw [hqe, lift_pbMap_gen_assoc]
  rcases hq with ⟨b, hb⟩ | ⟨x, hx⟩
  · have hbt : b = (q ≫ pullback.snd _ _) ≫ Γ.pΓ := by
      rw [reassoc_of% hb, inl_splitStr, Category.comp_id] at hc; rw [hc, Category.assoc]
    rw [liftEqG (show (q ≫ pullback.fst _ _) ≫ ((K.smashPow n).map α).hom = b ≫ coprod.inl by
        rw [hb, Category.assoc, SplitHom.base]) (Category.comp_id _),
      A.powAct_base _ _ (by rw [hbt]), liftEqG hb rfl, A.powAct_base_assoc _ _ hbt,
      SplitHom.base]
  · have hxt : x ≫ (K.smashPow n).p s = (q ≫ pullback.snd _ _) ≫ Γ.pΓ := by
      rw [reassoc_of% hx, inr_splitStr] at hc; rw [hc, Category.assoc]
    rw [liftEqG hx rfl, A.powAct_inr_assoc _ _ hxt, liftEqG (show (q ≫ pullback.fst _ _) ≫
      ((K.smashPow n).map α).hom = x ≫ coprod.inr ≫ ((K.smashPow n).map α).hom by
        rw [hx, Category.assoc]) (Category.comp_id _)]
    exact A.powAct_inr_map α x _ hxt

section laws

variable {s : SimplexCategory} {σ τ : Equiv.Perm (Fin (n + 1))}

/-- Split a point of `B ⨿ X'` into its two cases (a convenient form of `split_ext1`). -/
lemma split_cases {X' W : C} (c : T ⟶ B ⨿ X') {u w : T ⟶ W}
    (h₀ : ∀ {P : C} (q : P ⟶ T) (b : P ⟶ B), q ≫ c = b ≫ coprod.inl → q ≫ u = q ≫ w)
    (h₁ : ∀ {P : C} (q : P ⟶ T) (x : P ⟶ X'), q ≫ c = x ≫ coprod.inr → q ≫ u = q ≫ w) :
    u = w :=
  split_ext1 c fun q hq => by
    rcases hq with ⟨b, hb⟩ | ⟨x, hx⟩
    · exact h₀ q b hb
    · exact h₁ q x hx

lemma SplitAct.powAct_pt_comp {P : C} (q : P ⟶ T) (c : T ⟶ B ⨿ (K.smashPow n).obj' s)
    (t : T ⟶ Γ.Γ) (h : c ≫ splitStr ((K.smashPow n).p s) = t ≫ Γ.pΓ) :
    q ≫ pullback.lift c t h ≫ A.powAct s σ Γ =
      pullback.lift (q ≫ c) (q ≫ t) (by rw [Category.assoc, h, Category.assoc]) ≫
        A.powAct s σ Γ := by
  rw [← Category.assoc, comp_pullbackLift]

/-- The power action lies over `B`. -/
lemma SplitAct.powAct_str :
    A.powAct s σ Γ ≫ splitStr ((K.smashPow n).p s) =
      pullback.fst _ _ ≫ splitStr ((K.smashPow n).p s) := by
  apply split_cases (pullback.fst (splitStr ((K.smashPow n).p s)) Γ.pΓ)
  · intro P q b hb
    have hc := q ≫= pullback.condition (f := splitStr ((K.smashPow n).p s)) (g := Γ.pΓ)
    rw [reassoc_of% hb, inl_splitStr, Category.comp_id] at hc
    rw [pt_eq_lift q, liftEqG hb rfl, A.powAct_base_assoc _ _ (by rw [hc, Category.assoc]),
      pullback.lift_fst_assoc, Category.assoc]
  · intro P q x hx
    have hc := q ≫= pullback.condition (f := splitStr ((K.smashPow n).p s)) (g := Γ.pΓ)
    rw [reassoc_of% hx, inr_splitStr] at hc
    rw [pt_eq_lift q, liftEqG hx rfl, A.powAct_inr_assoc _ _ (by rw [hc, Category.assoc]),
      pullback.lift_fst_assoc, inr_splitStr, A.powActPt_p, Category.assoc, inr_splitStr]

/-- A unit tuple point acts trivially through the identity permutation. -/
lemma SplitAct.powAct_one (c : T ⟶ B ⨿ (K.smashPow n).obj' s) (t : T ⟶ Γ.Γ)
    (h : c ≫ splitStr ((K.smashPow n).p s) = t ≫ Γ.pΓ)
    (ht : ∀ j, t ≫ Γ.γ j = t ≫ Γ.pΓ ≫ e) :
    pullback.lift c t h ≫ A.powAct s 1 Γ = c := by
  apply split_cases c
  · intro P q b hb
    rw [A.powAct_pt_comp, liftEqG hb rfl, A.powAct_base _ _ (by
      have := q ≫= h
      rw [reassoc_of% hb, inl_splitStr, Category.comp_id] at this
      rw [this, Category.assoc]), hb]
  · intro P q x hx
    have hxt : x ≫ (K.smashPow n).p s = (q ≫ t) ≫ Γ.pΓ := by
      have := q ≫= h
      rw [reassoc_of% hx, inr_splitStr] at this
      rw [this, Category.assoc]
    rw [A.powAct_pt_comp, liftEqG hx rfl, A.powAct_inr _ _ hxt, hx]
    congr 1
    refine (A.powActPt_congr rfl (funext fun j => ?_) _).trans (A.powActPt_one x)
    rw [Category.assoc, ht, ← Category.assoc q, ← Category.assoc (q ≫ t), ← hxt, Category.assoc]

/-- Composition of power actions: `(c · (σ, t)) · (τ, u) = c · (σ τ, w)` whenever the
coordinates of `w` are `(t_{τ j} u_j)_j`. -/
lemma SplitAct.powAct_mul {Γ' Γ'' : Tuple pG n} (c : T ⟶ B ⨿ (K.smashPow n).obj' s)
    (t : T ⟶ Γ.Γ) (u : T ⟶ Γ'.Γ) (w : T ⟶ Γ''.Γ)
    (h : c ≫ splitStr ((K.smashPow n).p s) = t ≫ Γ.pΓ) (htu : t ≫ Γ.pΓ = u ≫ Γ'.pΓ)
    (hw : ∀ j, w ≫ Γ''.γ j = pullback.lift (t ≫ Γ.γ (τ j)) (u ≫ Γ'.γ j)
      (by rw [Category.assoc, Γ.hγ, htu, Category.assoc, Γ'.hγ]) ≫ μ) :
    pullback.lift (pullback.lift c t h ≫ A.powAct s σ Γ) u
        (by rw [Category.assoc, A.powAct_str, pullback.lift_fst_assoc, h, htu]) ≫
        A.powAct s τ Γ' =
      pullback.lift c w (by
        rw [h, ← Γ''.hγ 0, ← Category.assoc, hw 0, Category.assoc, hμ, pullback.lift_fst_assoc,
          Category.assoc, Γ.hγ]) ≫ A.powAct s (σ * τ) Γ'' := by
  have hwB : w ≫ Γ''.pΓ = t ≫ Γ.pΓ := by
    rw [← Γ''.hγ 0, ← Category.assoc, hw 0, Category.assoc, hμ, pullback.lift_fst_assoc,
      Category.assoc, Γ.hγ]
  apply split_cases c
  · intro P q b hb
    have hbt : b = (q ≫ t) ≫ Γ.pΓ := by
      have := q ≫= h
      rw [reassoc_of% hb, inl_splitStr, Category.comp_id] at this
      rw [this, Category.assoc]
    have e1 : q ≫ pullback.lift c t h ≫ A.powAct s σ Γ = b ≫ coprod.inl := by
      rw [A.powAct_pt_comp, liftEqG hb rfl, A.powAct_base _ _ hbt]
    conv_lhs => rw [A.powAct_pt_comp, liftEqG e1 rfl, A.powAct_base _ _ (by
      rw [hbt, Category.assoc, htu, Category.assoc])]
    conv_rhs => rw [A.powAct_pt_comp, liftEqG hb rfl, A.powAct_base _ _ (by
      rw [hbt, Category.assoc, Category.assoc, hwB])]
  · intro P q x hx
    have hxt : x ≫ (K.smashPow n).p s = (q ≫ t) ≫ Γ.pΓ := by
      have := q ≫= h
      rw [reassoc_of% hx, inr_splitStr] at this
      rw [this, Category.assoc]
    have e1 : q ≫ pullback.lift c t h ≫ A.powAct s σ Γ =
        A.powActPt σ x (fun j => (q ≫ t) ≫ Γ.γ j)
          (fun j => by rw [Category.assoc, Γ.hγ, hxt]) ≫ coprod.inr := by
      rw [A.powAct_pt_comp, liftEqG hx rfl, A.powAct_inr _ _ hxt]
    conv_lhs => rw [A.powAct_pt_comp, liftEqG e1 rfl, A.powAct_inr _ _ (by
      rw [A.powActPt_p, hxt, Category.assoc, htu, Category.assoc]),
      A.powActPt_mul σ τ x _ _ _ (fun j => by
        rw [Category.assoc, Γ'.hγ, hxt, Category.assoc, htu, Category.assoc])]
    conv_rhs => rw [A.powAct_pt_comp, liftEqG hx rfl, A.powAct_inr _ _ (by
      rw [hxt, Category.assoc, Category.assoc, hwB])]
    congr 1
    refine A.powActPt_congr rfl (funext fun j => ?_) _
    exact (congrArg (· ≫ μ) (liftEqG (Category.assoc _ _ _) (Category.assoc _ _ _) _)).trans
      ((congrArg (· ≫ μ) (comp_pullbackLift q _ _ _).symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (q ≫ ·) (hw j).symm).trans (Category.assoc _ _ _).symm)))

end laws

end SplitSimplicial

end StableAdams.AlgebraicPermutativeCategories
