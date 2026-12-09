module

public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Equivariant lifting for free relative cells

A `G`-equivariant monomorphism of
simplicial sets with free `G`-action on the simplices off its image has the equivariant left
lifting property against every equivariant map whose underlying map is a trivial fibration
(i.e. has the right lifting property against all boundary inclusions).

Proof: the free-orbit reduction. Mathlib's relative skeletal filtration
`skeletonOfMono i d = range i ⊔ sk_d Y` attaches, at stage `d`, the nondegenerate
`d`-simplices off the image along their boundaries (`relativeCellComplexOfMono.isPushout`).
Every stage is `G`-stable and `G` acts freely on the attached cells; choosing one
representative per orbit, a non-equivariant lift is chosen on each representative and
transported along the (unique) group element to the other cells of the orbit. Gluing along the
pushouts and the colimit of the filtration gives an equivariant lift.
-/

open CategoryTheory Limits Opposite Simplicial

universe u

namespace StableAdams.SectionedFibrationClassification.BFGamma.GroupModel

open SSet SSet.relativeCellComplexOfMono

variable {G : Type} [Group G]

/-! ### Actions by automorphisms -/

section Act

variable (Y : Action SSet.{u} G)

lemma ρ_comp_ρ_inv (g : G) : (Y.ρ g).asHom ≫ (Y.ρ g⁻¹).asHom = 𝟙 _ := by
  rw [← End.mul_asHom, ← map_mul, inv_mul_cancel, map_one]
  rfl

lemma ρ_inv_comp_ρ (g : G) : (Y.ρ g⁻¹).asHom ≫ (Y.ρ g).asHom = 𝟙 _ := by
  rw [← End.mul_asHom, ← map_mul, mul_inv_cancel, map_one]
  rfl

lemma ρ_mul_app (g h : G) {n : SimplexCategoryᵒᵖ} (y : Y.V.obj n) :
    (Y.ρ (g * h)).asHom.app n y = (Y.ρ g).asHom.app n ((Y.ρ h).asHom.app n y) := by
  rw [map_mul, End.mul_asHom]
  rfl

lemma ρ_one_app {n : SimplexCategoryᵒᵖ} (y : Y.V.obj n) : (Y.ρ 1).asHom.app n y = y := by
  rw [map_one]
  rfl

lemma ρ_inv_app_ρ_app (g : G) {n : SimplexCategoryᵒᵖ} (y : Y.V.obj n) :
    (Y.ρ g⁻¹).asHom.app n ((Y.ρ g).asHom.app n y) = y := by
  rw [← ρ_mul_app, inv_mul_cancel, ρ_one_app]

instance isIso_ρ (g : G) : IsIso (Y.ρ g).asHom :=
  ⟨⟨(Y.ρ g⁻¹).asHom, ρ_comp_ρ_inv Y g, ρ_inv_comp_ρ Y g⟩⟩

end Act

/-! ### The equivariant skeletal filtration -/

section Lift

variable {X Y : Action SSet.{u} G} (i : X ⟶ Y)

/-- Stage `d` of the relative skeletal filtration. -/
abbrev S (d : ℕ) : Y.V.Subcomplex := skeletonOfMono i.hom d

lemma range_app_ρ {n : SimplexCategoryᵒᵖ} (a : X.V.obj n) (g : G) :
    (Y.ρ g).asHom.app n (i.hom.app n a) = i.hom.app n ((X.ρ g).asHom.app n a) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (i.comm g) n) a).symm

lemma S_stable (g : G) (d : ℕ) : S i d ≤ (S i d).preimage (Y.ρ g).asHom := by
  change Subcomplex.range i.hom ⊔ Y.V.skeleton d ≤ _
  refine sup_le ?_ ?_
  · rintro n _ ⟨a, rfl⟩
    change (Y.ρ g).asHom.app n (i.hom.app n a) ∈ (S i d).obj n
    rw [range_app_ρ]
    exact Or.inl ⟨_, rfl⟩
  · refine iSup_le fun k => iSup_le fun x => ?_
    rw [Subcomplex.ofSimplex_le_iff, Subcomplex.preimage_obj, Set.mem_preimage]
    have hx : (Y.ρ g).asHom.app _ x.1 ∈ Y.V.nonDegenerate k :=
      (nonDegenerate_iff_of_isIso (Y.ρ g).asHom x.1).mpr x.2
    exact (skeleton_le_skeletonOfMono i.hom d) _ (Y.V.mem_skeleton _ k.isLt)

lemma S_stable_app (g : G) (d : ℕ) {n : SimplexCategoryᵒᵖ} (y : Y.V.obj n)
    (hy : y ∈ (S i d).obj n) : (Y.ρ g).asHom.app n y ∈ (S i d).obj n :=
  S_stable i g d n hy

/-- The action of `g` on stage `d`. -/
def σ (g : G) (d : ℕ) : (S i d : SSet) ⟶ (S i d : SSet) :=
  Subcomplex.lift ((S i d).ι ≫ (Y.ρ g).asHom) (by
    rintro n _ ⟨y, rfl⟩
    exact S_stable_app i g d _ y.2)

@[reassoc (attr := simp)]
lemma σ_ι (g : G) (d : ℕ) : σ i g d ≫ (S i d).ι = (S i d).ι ≫ (Y.ρ g).asHom := rfl

/-- The inclusion of `X` into stage `d`. -/
def toS (d : ℕ) : X.V ⟶ (S i d : SSet) :=
  Subcomplex.lift i.hom (by
    rintro n _ ⟨a, rfl⟩
    exact Or.inl ⟨a, rfl⟩)

@[reassoc (attr := simp)]
lemma toS_ι (d : ℕ) : toS i d ≫ (S i d).ι = i.hom := rfl

lemma r_ι (d : ℕ) : r i.hom d ≫ (S i (d + 1)).ι = (S i d).ι := rfl

lemma toS_r (d : ℕ) : toS i d ≫ r i.hom d = toS i (d + 1) := rfl

lemma σ_r (g : G) (d : ℕ) : σ i g d ≫ r i.hom d = r i.hom d ≫ σ i g (d + 1) := rfl

lemma toS_σ (g : G) (d : ℕ) : toS i d ≫ σ i g d = (X.ρ g).asHom ≫ toS i d := by
  rw [← cancel_mono (S i d).ι]
  simp only [Category.assoc, σ_ι, toS_ι_assoc, toS_ι]
  exact (i.comm g).symm

/-! #### Cells and the free action on them -/

variable {i} {d : ℕ}

/-- The action on the attached cells. -/
def cellSMul (g : G) (c : Cell i.hom d) : Cell i.hom d where
  simplex := (Y.ρ g).asHom.app _ c.simplex
  nonDegenerate := (nonDegenerate_iff_of_isIso (Y.ρ g).asHom c.simplex).mpr c.nonDegenerate
  notMem := by
    rintro ⟨a, ha⟩
    refine c.notMem ⟨(X.ρ g⁻¹).asHom.app _ a, ?_⟩
    rw [← range_app_ρ, ha, ρ_inv_app_ρ_app]

instance : MulAction G (Cell i.hom d) where
  smul := cellSMul
  one_smul c := Cell.ext (ρ_one_app Y c.simplex)
  mul_smul g h c := Cell.ext (ρ_mul_app Y g h c.simplex)

@[simp] lemma smul_simplex (g : G) (c : Cell i.hom d) :
    (g • c).simplex = (Y.ρ g).asHom.app _ c.simplex := rfl

lemma smul_map (g : G) (c : Cell i.hom d) : (g • c).map = c.map ≫ (Y.ρ g).asHom := by
  apply yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

variable (hfree : ∀ (y : Y.V _⦋d⦌), y ∉ Set.range (i.hom.app _) →
  ∀ g : G, (Y.ρ g).asHom.app _ y = y → g = 1)

include hfree

lemma smul_eq_self {g : G} {c : Cell i.hom d} (h : g • c = c) : g = 1 :=
  hfree c.simplex c.notMem g (congrArg Cell.simplex h)

lemma smul_inj {g g' : G} {c : Cell i.hom d} (h : g • c = g' • c) : g = g' := by
  have : (g'⁻¹ * g) • c = c := by rw [mul_smul, h, ← mul_smul, inv_mul_cancel, one_smul]
  have := smul_eq_self hfree this
  rw [inv_mul_eq_one] at this
  exact this.symm

omit hfree in
/-- The chosen orbit representative. -/
noncomputable def rep (c : Cell i.hom d) : Cell i.hom d :=
  (Quotient.mk (MulAction.orbitRel G (Cell i.hom d)) c).out

omit hfree in
lemma exists_smul_rep (c : Cell i.hom d) : ∃ g : G, g • rep c = c := by
  have h : MulAction.orbitRel G (Cell i.hom d) (rep c) c :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel G (Cell i.hom d)) c))
  obtain ⟨g, hg⟩ := h
  refine ⟨g⁻¹, ?_⟩
  change g • c = rep c at hg
  rw [← hg, ← mul_smul, inv_mul_cancel, one_smul]

omit hfree in
/-- The group element carrying the representative to the cell. -/
noncomputable def gel (c : Cell i.hom d) : G := (exists_smul_rep c).choose

omit hfree in
lemma gel_smul_rep (c : Cell i.hom d) : gel c • rep c = c := (exists_smul_rep c).choose_spec

omit hfree in
lemma rep_smul (g : G) (c : Cell i.hom d) : rep (g • c) = rep c := by
  unfold rep
  congr 1
  exact Quotient.sound ⟨g, rfl⟩

lemma gel_smul (g : G) (c : Cell i.hom d) : gel (g • c) = g * gel c := by
  apply smul_inj hfree (c := rep c)
  rw [mul_smul, gel_smul_rep, ← rep_smul g c, gel_smul_rep]

end Lift

/-! ### The stagewise construction of an equivariant lift -/

section Stages

variable {X Y E B : Action SSet.{u} G} (i : X ⟶ Y) [Mono i.hom]
  (hfree : ∀ (d : ℕ) (y : Y.V _⦋d⦌), y ∉ Set.range (i.hom.app _) →
    ∀ g : G, (Y.ρ g).asHom.app _ y = y → g = 1)
  (p : E ⟶ B) (hp : ∀ d : ℕ, HasLiftingProperty (boundary.{u} d).ι p.hom)
  (top : X ⟶ E) (bot : Y ⟶ B) (sq : top.hom ≫ p.hom = i.hom ≫ bot.hom)

/-- An equivariant partial lift on stage `d`. -/
structure Stage (d : ℕ) where
  /-- the partial lift -/
  ℓ : (S i d : SSet) ⟶ E.V
  htop : toS i d ≫ ℓ = top.hom
  hbot : ℓ ≫ p.hom = (S i d).ι ≫ bot.hom
  heq : ∀ g : G, σ i g d ≫ ℓ = ℓ ≫ (E.ρ g).asHom

omit [Mono i.hom] in
lemma S_zero_mem {n : SimplexCategoryᵒᵖ} (y : (S i 0 : SSet).obj n) :
    ∃ a, i.hom.app n a = y.1 := by
  have h : y.1 ∈ (skeletonOfMono i.hom 0).obj n := y.2
  rw [skeletonOfMono_zero] at h
  exact h

instance isIso_toS_zero : IsIso (toS i 0) := by
  have hm : ∀ n, Function.Injective (i.hom.app n) := fun n =>
    (mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app i.hom).mp inferInstance n)
  have : ∀ n, IsIso ((toS i 0).app n) := fun n => (isIso_iff_bijective _).mpr
    ⟨fun a b h => hm n (congrArg Subtype.val h), fun y => by
      obtain ⟨a, ha⟩ := S_zero_mem i y
      exact ⟨a, Subtype.ext ha⟩⟩
  exact NatIso.isIso_of_isIso_app _

include sq in
/-- The initial stage: `S 0 = range i ≅ X`. -/
noncomputable def stage0 : Stage i p top bot 0 where
  ℓ := inv (toS i 0) ≫ top.hom
  htop := IsIso.hom_inv_id_assoc _ _
  hbot := by
    rw [Category.assoc, sq, ← toS_ι i 0]
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
  heq g := by
    have h1 : σ i g 0 ≫ inv (toS i 0) = inv (toS i 0) ≫ (X.ρ g).asHom := by
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, toS_σ]
    rw [← Category.assoc, h1, Category.assoc, top.comm g, Category.assoc]

variable {i p top bot}

lemma tσ (g : G) {d : ℕ} (c : Cell i.hom d) :
    c.ιSigmaBoundary ≫ t i.hom d ≫ σ i g d = (g • c).ιSigmaBoundary ≫ t i.hom d := by
  rw [← cancel_mono (S i d).ι]
  simp only [Category.assoc, σ_ι]
  rw [Cell.ι_t_ι_eq_ι_l_b_ι_assoc, Cell.ι_t_ι_eq_ι_l_b_ι, Cell.ι_b_ι_assoc, Cell.ι_b_ι,
    smul_map]

lemma bσ (g : G) {d : ℕ} (c : Cell i.hom d) :
    c.ιSigmaStdSimplex ≫ b i.hom d ≫ σ i g (d + 1) = (g • c).ιSigmaStdSimplex ≫ b i.hom d := by
  rw [← cancel_mono (S i (d + 1)).ι]
  simp only [Category.assoc, σ_ι]
  rw [Cell.ι_b_ι_assoc, Cell.ι_b_ι, smul_map]

lemma cellSq {d : ℕ} (L : Stage i p top bot d) (c : Cell i.hom d) :
    CommSq (c.ιSigmaBoundary ≫ t i.hom d ≫ L.ℓ) (boundary.{u} d).ι p.hom (c.map ≫ bot.hom) :=
  ⟨by
    simp only [Category.assoc]
    rw [L.hbot, Cell.ι_t_ι_eq_ι_l_b_ι_assoc, Cell.ι_b_ι_assoc]⟩

/-- A chosen non-equivariant lift on a cell. -/
noncomputable def lam {d : ℕ} (L : Stage i p top bot d) (c : Cell i.hom d) :
    Δ[d] ⟶ E.V :=
  haveI := hp d
  (cellSq L c).lift

lemma lam_left {d : ℕ} (L : Stage i p top bot d) (c : Cell i.hom d) :
    (boundary.{u} d).ι ≫ lam hp L c = c.ιSigmaBoundary ≫ t i.hom d ≫ L.ℓ :=
  haveI := hp d
  (cellSq L c).fac_left

lemma lam_right {d : ℕ} (L : Stage i p top bot d) (c : Cell i.hom d) :
    lam hp L c ≫ p.hom = c.map ≫ bot.hom :=
  haveI := hp d
  (cellSq L c).fac_right

/-- The equivariantly transported lift on an arbitrary cell. -/
noncomputable def phi {d : ℕ} (L : Stage i p top bot d) (c : Cell i.hom d) : Δ[d] ⟶ E.V :=
  lam hp L (rep c) ≫ (E.ρ (gel c)).asHom

lemma phi_left {d : ℕ} (L : Stage i p top bot d) (c : Cell i.hom d) :
    (boundary.{u} d).ι ≫ phi hp L c = c.ιSigmaBoundary ≫ t i.hom d ≫ L.ℓ := by
  rw [phi, ← Category.assoc, lam_left, Category.assoc, Category.assoc, ← L.heq,
    ← Category.assoc (t i.hom d), ← Category.assoc, tσ, gel_smul_rep, Category.assoc]

lemma phi_right {d : ℕ} (L : Stage i p top bot d) (c : Cell i.hom d) :
    phi hp L c ≫ p.hom = c.map ≫ bot.hom := by
  rw [phi, Category.assoc, p.comm, ← Category.assoc, lam_right, Category.assoc, ← bot.comm,
    ← Category.assoc, ← smul_map, gel_smul_rep]

include hfree in
lemma phi_smul {d : ℕ} (L : Stage i p top bot d) (g : G) (c : Cell i.hom d) :
    phi hp L (g • c) = phi hp L c ≫ (E.ρ g).asHom := by
  rw [phi, phi, rep_smul, gel_smul (hfree d), map_mul, End.mul_asHom, Category.assoc]

include hfree in
/-- The next stage, glued along Mathlib's pushout square. -/
noncomputable def stageSucc {d : ℕ} (L : Stage i p top bot d) : Stage i p top bot (d + 1) where
  ℓ := (isPushout i.hom d).desc L.ℓ (Sigma.desc (phi hp L)) (Sigma.hom_ext _ _ fun c => by
    rw [Cell.ι_l_assoc, Sigma.ι_desc, phi_left])
  htop := by rw [← toS_r, Category.assoc, IsPushout.inl_desc, L.htop]
  hbot := by
    apply (isPushout i.hom d).hom_ext
    · rw [IsPushout.inl_desc_assoc, L.hbot, ← Category.assoc, r_ι]
    · refine Sigma.hom_ext _ _ fun c => ?_
      rw [IsPushout.inr_desc_assoc, Sigma.ι_desc_assoc, phi_right, Cell.ι_b_ι_assoc]
  heq g := by
    apply (isPushout i.hom d).hom_ext
    · rw [← Category.assoc, ← σ_r, Category.assoc, IsPushout.inl_desc, L.heq,
        IsPushout.inl_desc_assoc]
    · refine Sigma.hom_ext _ _ fun c => ?_
      rw [← Category.assoc, ← Category.assoc, Category.assoc (Sigma.ι _ c), bσ,
        Category.assoc, IsPushout.inr_desc, Sigma.ι_desc, IsPushout.inr_desc_assoc,
        Sigma.ι_desc_assoc, phi_smul hfree]

include hfree in
lemma stageSucc_r {d : ℕ} (L : Stage i p top bot d) :
    r i.hom d ≫ (stageSucc hfree hp L).ℓ = L.ℓ := IsPushout.inl_desc _ _ _ _

variable (i p top bot) in
include hfree sq in
/-- All stages. -/
noncomputable def stage (d : ℕ) : Stage i p top bot d :=
  Nat.rec (motive := fun d => Stage i p top bot d) (stage0 i p top bot sq)
    (fun _ L => stageSucc hfree hp L) d

include hfree in
lemma stage_compat {d d' : ℕ} (h : d ≤ d') :
    (relativeCellComplexOfMono i.hom).F.map (homOfLE h) ≫ (stage i hfree p hp top bot sq d').ℓ =
      (stage i hfree p hp top bot sq d).ℓ := by
  refine Nat.le_induction ?_ (fun k hk ih => ?_) d' h
  · have h1 : (relativeCellComplexOfMono i.hom).F.map (homOfLE (le_refl d)) = 𝟙 _ :=
      (congrArg (relativeCellComplexOfMono i.hom).F.map (Subsingleton.elim _ _)).trans
        ((relativeCellComplexOfMono i.hom).F.map_id d)
    exact (congrArg (· ≫ (stage i hfree p hp top bot sq d).ℓ) h1).trans (Category.id_comp _)
  · have e : (homOfLE (hk.trans (Nat.le_succ k)) : d ⟶ k + 1) =
        homOfLE hk ≫ homOfLE (Nat.le_succ k) := rfl
    have h2 := (relativeCellComplexOfMono i.hom).F.map_comp (homOfLE hk) (homOfLE (Nat.le_succ k))
    exact (congrArg (· ≫ (stage i hfree p hp top bot sq (k + 1)).ℓ)
      ((congrArg (relativeCellComplexOfMono i.hom).F.map e).trans h2)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (stageSucc_r hfree hp (stage i hfree p hp top bot sq k))).trans ih))

variable (i p top bot) in
include hfree sq in
/-- The equivariant lift, assembled along the skeletal filtration. -/
noncomputable def liftMap : Y.V ⟶ E.V :=
  (relativeCellComplexOfMono i.hom).isColimit.desc (Cocone.mk E.V
    { app := fun d => (stage i hfree p hp top bot sq d).ℓ
      naturality := fun d d' h =>
        (stage_compat hfree hp sq (leOfHom h)).trans (Category.comp_id _).symm })

lemma ι_liftMap (d : ℕ) :
    (S i d).ι ≫ liftMap i hfree p hp top bot sq = (stage i hfree p hp top bot sq d).ℓ :=
  (relativeCellComplexOfMono i.hom).isColimit.fac _ d

lemma liftMap_ext {Z : SSet.{u}} {φ ψ : Y.V ⟶ Z} (h : ∀ d, (S i d).ι ≫ φ = (S i d).ι ≫ ψ) :
    φ = ψ :=
  (relativeCellComplexOfMono i.hom).isColimit.hom_ext h

lemma liftMap_left : i.hom ≫ liftMap i hfree p hp top bot sq = top.hom := by
  rw [← toS_ι i 0, Category.assoc, ι_liftMap]
  exact (stage i hfree p hp top bot sq 0).htop

lemma liftMap_right : liftMap i hfree p hp top bot sq ≫ p.hom = bot.hom :=
  liftMap_ext fun d => by
    rw [← Category.assoc, ι_liftMap]
    exact (stage i hfree p hp top bot sq d).hbot

lemma liftMap_comm (g : G) :
    (Y.ρ g).asHom ≫ liftMap i hfree p hp top bot sq =
      liftMap i hfree p hp top bot sq ≫ (E.ρ g).asHom :=
  liftMap_ext fun d => by
    rw [← Category.assoc, ← σ_ι, Category.assoc, ι_liftMap, ← Category.assoc, ι_liftMap]
    exact (stage i hfree p hp top bot sq d).heq g

end Stages

/-- **Equivariant lifting for free relative cells (simplicial sets).** A `G`-map whose
underlying map is a monomorphism with free action on the simplices off its image lifts
equivariantly against every `G`-map whose underlying map lifts against all boundary
inclusions. -/
theorem hasLiftingProperty_of_free {X Y E B : Action SSet.{u} G} (i : X ⟶ Y) [Mono i.hom]
    (hfree : ∀ (d : ℕ) (y : Y.V _⦋d⦌), y ∉ Set.range (i.hom.app _) →
      ∀ g : G, (Y.ρ g).asHom.app _ y = y → g = 1)
    (p : E ⟶ B) (hp : ∀ d : ℕ, HasLiftingProperty (boundary.{u} d).ι p.hom) :
    HasLiftingProperty i p where
  sq_hasLift {top bot} sq := by
    have sq' : top.hom ≫ p.hom = i.hom ≫ bot.hom := congrArg Action.Hom.hom sq.w
    exact ⟨⟨{ l := ⟨liftMap i hfree p hp top bot sq', liftMap_comm hfree hp sq'⟩
              fac_left := Action.Hom.ext (liftMap_left hfree hp sq')
              fac_right := Action.Hom.ext (liftMap_right hfree hp sq') }⟩⟩




end StableAdams.SectionedFibrationClassification.BFGamma.GroupModel
