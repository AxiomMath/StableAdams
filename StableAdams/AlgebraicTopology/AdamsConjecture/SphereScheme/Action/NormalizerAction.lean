module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.Action.MultiplicativeGroupAction
public import StableAdams.AlgebraicGeometry.GroupScheme.Monomial.GroupLaw
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actions of `N_n` on `S^n` and `E^n`
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial MonoidalCategory
  CartesianMonoidalCategory MonObj

namespace StableAdams.AlgebraicPermutativeCategories

variable {B : Scheme.{0}} {n : ℕ}

/-- The `j`-th torus coordinate `T_n ⟶ G_1`, `t ↦ (t_j)`. -/
noncomputable def torGL (j : Fin n) : TorOver B n ⟶ GLn B 1 :=
  (glEquiv _).symm (monoGL 1 fun _ => torEquiv _ (𝟙 _) j)

lemma torGL_points {T : Over B} (j : Fin n) (φ : T ⟶ TorOver B n) :
    glEquiv T (φ ≫ torGL j) = monoGL 1 fun _ => torEquiv T φ j := by
  rw [torGL, glEquiv_comp, Equiv.apply_symm_apply, monoGL_map]
  congr 1
  funext _
  conv_rhs => rw [← Category.comp_id φ, torEquiv_comp]

lemma torOne_torGL (j : Fin n) :
    torOne (B := B) (n := n) ≫ torGL j = (η : 𝟙_ (Over B) ⟶ GLn B 1) := by
  apply (glEquiv _).injective
  have h1 := torOne_points (B := B) (n := n) (T := 𝟙_ (Over B))
  have h2 := glEquiv_one (B := B) (n := 1) (T := 𝟙_ (Over B))
  rw [Subsingleton.elim (toUnit (𝟙_ (Over B))) (𝟙 _), Category.id_comp] at h1 h2
  rw [torGL_points, h1, h2, monoGL_one]

lemma torMul_torGL {T : Over B} (τ : Equiv.Perm (Fin n)) (j : Fin n) (a b : T ⟶ TorOver B n) :
    lift a b ≫ torMul τ ≫ torGL j = lift (a ≫ torGL (τ j)) (b ≫ torGL j) ≫ μ := by
  apply (glEquiv _).injective
  rw [← Category.assoc, torGL_points, torMul_points, glEquiv_mul, torGL_points, torGL_points,
    monoGL_mul, _root_.mul_one]

variable (B n)

/-- The torus as a group-tuple for `G_1`: coordinates `t ↦ t_j`. -/
noncomputable abbrev torTuple (m : ℕ) : SplitSimplicial.Tuple (glStr B 1) m :=
  ⟨(torOpens B (m + 1) : Scheme.{0}), torStr B (m + 1), fun j => (torGL j).left,
    fun j => Over.w (torGL j)⟩

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

open SplitSimplicial

variable {B : Scheme.{0}} {K : SplitSimplicial B} {n : ℕ}
  (A : SplitAct K (glE B 1) (glM B 1) glE_str glM_str) (m : ℕ)

lemma ι_NStr (σ : Equiv.Perm (Fin n)) :
    Sigma.ι (fun _ : Equiv.Perm (Fin n) => (torOpens B n : Scheme.{0})) σ ≫ NStr B n =
      torStr B n := by
  rw [NStr, Sigma.ι_desc]

/-- The degree-`s` right action of `N_{m+1}` on
`K^{∧ (m+1)}`; on the component `σ` it is the wreath action of `(σ, t)`. -/
noncomputable def NActPow (s : SimplexCategory) :
    pullback (splitStr ((K.smashPow m).p s)) (NStr B (m + 1)) ⟶ B ⨿ (K.smashPow m).obj' s :=
  sigmaDescR (splitStr ((K.smashPow m).p s)) (NStr B (m + 1)) fun σ =>
    pbTr rfl (ι_NStr σ) ≫ A.powAct s σ (torTuple B m)

variable {A m} {s : SimplexCategory} {T : Scheme.{0}}

lemma sigmaPieceR_NActPow (σ : Equiv.Perm (Fin (m + 1))) :
    sigmaPieceR (splitStr ((K.smashPow m).p s)) (NStr B (m + 1)) σ ≫ NActPow A m s =
      pbTr rfl (ι_NStr σ) ≫ A.powAct s σ (torTuple B m) :=
  sigmaPieceR_descR _ _ _ σ

/-- The action on a point whose `N`-coordinate lies in the component `σ`. -/
lemma NActPow_pt (σ : Equiv.Perm (Fin (m + 1))) (c : T ⟶ B ⨿ (K.smashPow m).obj' s)
    (t : T ⟶ (torOpens B (m + 1) : Scheme.{0}))
    (h : c ≫ splitStr ((K.smashPow m).p s) = t ≫ torStr B (m + 1)) :
    pullback.lift c (t ≫ Sigma.ι (fun _ : Equiv.Perm (Fin (m + 1)) =>
        (torOpens B (m + 1) : Scheme.{0})) σ) (by rw [Category.assoc, ι_NStr, h]) ≫
      NActPow A m s = pullback.lift c t h ≫ A.powAct s σ (torTuple B m) := by
  have e : pullback.lift c (t ≫ Sigma.ι (fun _ : Equiv.Perm (Fin (m + 1)) =>
        (torOpens B (m + 1) : Scheme.{0})) σ) (by rw [Category.assoc, ι_NStr, h]) =
      pullback.lift (f := splitStr ((K.smashPow m).p s))
        (g := Sigma.ι (fun _ : Equiv.Perm (Fin (m + 1)) => (torOpens B (m + 1) : Scheme.{0})) σ ≫
          NStr B (m + 1)) c t (by rw [ι_NStr, h]) ≫
        sigmaPieceR (splitStr ((K.smashPow m).p s)) (NStr B (m + 1)) σ := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, sigmaPieceR, pbMap_fst, Category.comp_id,
        pullback.lift_fst]
    · rw [pullback.lift_snd, Category.assoc, sigmaPieceR, pbMap_snd, pullback.lift_snd_assoc]
  rw [e, Category.assoc, sigmaPieceR_NActPow]
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ A.powAct s σ (torTuple B m)) ?_)
  apply pullback.hom_ext
  · rw [Category.assoc, pbTr_fst, pullback.lift_fst, pullback.lift_fst]
  · rw [Category.assoc, pbTr_snd, pullback.lift_snd, pullback.lift_snd]

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

open SplitSimplicial

variable {B : Scheme.{0}} {n : ℕ} {T : Scheme.{0}}

lemma torGL_str (j : Fin n) : (torGL (B := B) (n := n) j).left ≫ glStr B 1 = torStr B n :=
  Over.w (torGL j)

/-- Scheme form of `torMul_torGL`. -/
lemma torMul_torGL_left (τ : Equiv.Perm (Fin n)) (j : Fin n)
    (t u : T ⟶ (torOpens B n : Scheme.{0})) (htu : t ≫ torStr B n = u ≫ torStr B n) :
    pullback.lift t u htu ≫ (torMul τ).left ≫ (torGL j).left =
      pullback.lift (t ≫ (torGL (τ j)).left) (u ≫ (torGL j).left)
        (by rw [Category.assoc, Category.assoc, torGL_str, torGL_str]; exact htu)
        ≫ glM B 1 := by
  have := congrArg CommaMorphism.left (torMul_torGL (B := B) (T := Over.mk (t ≫ torStr B n)) τ j
    (Over.homMk t rfl) (Over.homMk u htu.symm))
  simp only [Over.comp_left, Over.lift_left, Over.homMk_left] at this
  exact this

lemma torOne_torGL_left (j : Fin n) :
    (torOne (B := B) (n := n)).left ≫ (torGL j).left = glE B 1 :=
  congrArg CommaMorphism.left (torOne_torGL j)

lemma torOne_str : (torOne (B := B) (n := n)).left ≫ torStr B n = 𝟙 B := Over.w torOne

/-- The unit of `N_n` on schemes lies in the identity component. -/
lemma NOne_left : (NOne (B := B) (n := n)).left =
    (torOne (B := B) (n := n)).left ≫
      Sigma.ι (fun _ : Equiv.Perm (Fin n) => (torOpens B n : Scheme.{0})) 1 := rfl

/-- The multiplication of `N_n` on component points. -/
lemma NMul_left_pt (σ τ : Equiv.Perm (Fin n)) (t u : T ⟶ (torOpens B n : Scheme.{0}))
    (htu : t ≫ torStr B n = u ≫ torStr B n) :
    pullback.lift (t ≫ Sigma.ι (fun _ : Equiv.Perm (Fin n) => (torOpens B n : Scheme.{0})) σ)
        (u ≫ Sigma.ι (fun _ : Equiv.Perm (Fin n) => (torOpens B n : Scheme.{0})) τ)
        (by show _ ≫ _ ≫ NStr B n = _ ≫ _ ≫ NStr B n; rw [ι_NStr, ι_NStr, htu]) ≫ NMulLeft =
      (pullback.lift t u htu ≫ (torMul τ).left) ≫
        Sigma.ι (fun _ : Equiv.Perm (Fin n) => (torOpens B n : Scheme.{0})) (σ * τ) := by
  have e : pullback.lift (t ≫ Sigma.ι (fun _ : Equiv.Perm (Fin n) =>
        (torOpens B n : Scheme.{0})) σ)
        (u ≫ Sigma.ι (fun _ : Equiv.Perm (Fin n) => (torOpens B n : Scheme.{0})) τ)
        (by show _ ≫ _ ≫ NStr B n = _ ≫ _ ≫ NStr B n; rw [ι_NStr, ι_NStr, htu]) =
      pullback.lift t u htu ≫ (NιOver (B := B) σ ⊗ₘ NιOver τ).left := by
    apply pullback.hom_ext
    · erw [pullback.lift_fst, Category.assoc, Over.tensorHom_left_fst, pullback.lift_fst_assoc]
      rfl
    · erw [pullback.lift_snd, Category.assoc, Over.tensorHom_left_snd, pullback.lift_snd_assoc]
      rfl
  rw [e, Category.assoc, tensor_NMulLeft, Over.comp_left, Category.assoc]
  rfl

lemma NOne_str : (NOne (B := B) (n := n)).left ≫ NStr B n = 𝟙 B := Over.w NOne

lemma NMulLeft_str : NMulLeft (B := B) (n := n) ≫ NStr B n =
    pullback.fst (NStr B n) (NStr B n) ≫ NStr B n := Over.w NMul

/-- Maps out of `X ×_B N_n` are determined on points lying in a single component. -/
lemma N_pb_ext {X W : Scheme.{0}} (pX : X ⟶ B) {u w : pullback pX (NStr B n) ⟶ W}
    (h : ∀ (σ : Equiv.Perm (Fin n)) {P : Scheme.{0}} (c : P ⟶ X) (t : P ⟶ (torOpens B n : Scheme.{0}))
      (hc : c ≫ pX = t ≫ torStr B n),
      pullback.lift c (t ≫ Sigma.ι (fun _ : Equiv.Perm (Fin n) => (torOpens B n : Scheme.{0})) σ)
        (by rw [Category.assoc, ι_NStr, hc]) ≫ u =
      pullback.lift c (t ≫ Sigma.ι (fun _ : Equiv.Perm (Fin n) => (torOpens B n : Scheme.{0})) σ)
        (by rw [Category.assoc, ι_NStr, hc]) ≫ w) : u = w := by
  refine hom_ext_sigma (pullback.snd pX (NStr B n)) fun σ P q x hx => ?_
  have hc : (q ≫ pullback.fst _ _) ≫ pX = x ≫ torStr B n := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hx, Category.assoc, ι_NStr]
  have e : q = pullback.lift (q ≫ pullback.fst _ _)
      (x ≫ Sigma.ι (fun _ : Equiv.Perm (Fin n) => (torOpens B n : Scheme.{0})) σ)
      (by rw [Category.assoc (f := x), ι_NStr, hc]) := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
    · rw [pullback.lift_snd, hx]
  rw [e]
  exact h σ _ _ hc

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

open SplitSimplicial

variable {B : Scheme.{0}} {K : SplitSimplicial B}
  {A : SplitAct K (glE B 1) (glM B 1) glE_str glM_str} {m : ℕ} {s : SimplexCategory}
  {T : Scheme.{0}}

/-- The torus coordinates of a component point. -/
lemma torTuple_γ (j : Fin (m + 1)) : (torTuple B m).γ j = (torGL j).left := rfl

/-- The `N`-action lies over `B`. -/
theorem NActPow_str :
    NActPow A m s ≫ splitStr ((K.smashPow m).p s) =
      pullback.fst _ _ ≫ splitStr ((K.smashPow m).p s) := by
  apply N_pb_ext
  intro σ P c t hc
  rw [reassoc_of% (NActPow_pt σ c t hc), A.powAct_str, pullback.lift_fst_assoc,
    pullback.lift_fst_assoc]

/-- The `N`-action fixes the basepoint summand. -/
theorem NActPow_base :
    pbL₁ (splitStr ((K.smashPow m).p s)) (NStr B (m + 1)) ≫ NActPow A m s =
      pbTr (inl_splitStr ((K.smashPow m).p s)) rfl ≫ pullback.fst _ _ ≫ coprod.inl := by
  apply N_pb_ext
  intro σ P c t hc
  have e : pullback.lift c (t ≫ Sigma.ι (fun _ : Equiv.Perm (Fin (m + 1)) =>
      (torOpens B (m + 1) : Scheme.{0})) σ) (by rw [Category.assoc, ι_NStr, hc]) ≫
        pbL₁ (splitStr ((K.smashPow m).p s)) (NStr B (m + 1)) =
      pullback.lift (c ≫ coprod.inl) (t ≫ Sigma.ι (fun _ : Equiv.Perm (Fin (m + 1)) =>
        (torOpens B (m + 1) : Scheme.{0})) σ)
        (by rw [Category.assoc, Category.assoc, ι_NStr]; exact hc) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pbL₁_fst, pullback.lift_fst_assoc, pullback.lift_fst]
    · rw [Category.assoc, pbL₁_snd, pullback.lift_snd, pullback.lift_snd]
  have hct : c = t ≫ torStr B (m + 1) := by
    rw [← hc, inl_splitStr, Category.comp_id]
  rw [reassoc_of% e, NActPow_pt σ (c ≫ coprod.inl) t (by
    rw [Category.assoc, inl_splitStr, Category.comp_id, hct])]
  refine (A.powAct_base (s := s) (σ := σ) (Γ := torTuple B m) c t hct).trans ?_
  rw [pbTr_fst_assoc, pullback.lift_fst_assoc]

/-- The `N`-action commutes with every simplicial operator. -/
theorem NActPow_natural {r : SimplexCategory} (α : r ⟶ s) :
    pullback.map _ _ _ _ ((K.smashPow m).map α).hom (𝟙 _) (𝟙 B)
        (by rw [Category.comp_id, SplitHom.comm]) (by rw [Category.comp_id, Category.id_comp]) ≫
      NActPow A m r = NActPow A m s ≫ ((K.smashPow m).map α).hom := by
  apply N_pb_ext
  intro σ P c t hc
  rw [lift_pbMap_gen_assoc, liftEqG rfl (Category.comp_id _),
    NActPow_pt σ (c ≫ ((K.smashPow m).map α).hom) t (by
      rw [Category.assoc, SplitHom.comm, hc]), reassoc_of% (NActPow_pt σ c t hc)]
  have := pullback.lift c t hc ≫= A.powAct_natural (σ := σ) (Γ := torTuple B m) α
  rw [lift_pbMap_gen_assoc, liftEqG rfl (Category.comp_id _)] at this
  exact this

/-- The unit of `N_{m+1}` acts trivially. -/
theorem NActPow_unit :
    pullback.lift (𝟙 _) (splitStr ((K.smashPow m).p s) ≫ (NOne (B := B) (n := m + 1)).left)
        (by rw [Category.id_comp, Category.assoc, NOne_str, Category.comp_id]) ≫
      NActPow A m s = 𝟙 _ := by
  rw [liftEqG rfl (show splitStr ((K.smashPow m).p s) ≫ (NOne (B := B) (n := m + 1)).left =
      (splitStr ((K.smashPow m).p s) ≫ (torOne (B := B) (n := m + 1)).left) ≫
        Sigma.ι (fun _ : Equiv.Perm (Fin (m + 1)) => (torOpens B (m + 1) : Scheme.{0})) 1 by
      rw [NOne_left, Category.assoc]),
    NActPow_pt 1 (𝟙 _) (splitStr ((K.smashPow m).p s) ≫ (torOne (B := B) (n := m + 1)).left)
      (by rw [Category.id_comp, Category.assoc, torOne_str, Category.comp_id])]
  refine A.powAct_one (Γ := torTuple B m) _ _ _ fun j => ?_
  rw [torTuple_γ, Category.assoc, torOne_torGL_left, Category.assoc, ← Category.assoc _ (torStr _ _),
    torOne_str, Category.id_comp]

/-- The `N`-action is a right action: `(c · g) · h = c · (g h)`. -/
theorem NActPow_assoc (c : T ⟶ B ⨿ (K.smashPow m).obj' s) (g h : T ⟶ NSch B (m + 1))
    (hcg : c ≫ splitStr ((K.smashPow m).p s) = g ≫ NStr B (m + 1))
    (hgh : g ≫ NStr B (m + 1) = h ≫ NStr B (m + 1)) :
    pullback.lift (pullback.lift c g hcg ≫ NActPow A m s) h
        (by rw [Category.assoc, NActPow_str, pullback.lift_fst_assoc, hcg, hgh]) ≫ NActPow A m s =
      pullback.lift c (pullback.lift (f := NStr B (m + 1)) (g := NStr B (m + 1)) g h hgh ≫
          NMulLeft) (by rw [hcg, Category.assoc, NMulLeft_str, pullback.lift_fst_assoc]) ≫
        NActPow A m s := by
  refine hom_ext_sigma g fun σ P p x hx => ?_
  refine hom_ext_sigma (p ≫ h) fun τ P' p' y hy => ?_
  rw [← Category.assoc p' p, ← Category.assoc p' p, ← Category.assoc (p' ≫ p),
    ← Category.assoc (p' ≫ p)]
  have hg' : (p' ≫ p) ≫ g = (p' ≫ x) ≫ Sigma.ι (fun _ : Equiv.Perm (Fin (m + 1)) =>
      (torOpens B (m + 1) : Scheme.{0})) σ := by rw [Category.assoc, hx, Category.assoc]
  have hh' : (p' ≫ p) ≫ h = y ≫ Sigma.ι (fun _ : Equiv.Perm (Fin (m + 1)) =>
      (torOpens B (m + 1) : Scheme.{0})) τ := by rw [Category.assoc, hy]
  have hct : ((p' ≫ p) ≫ c) ≫ splitStr ((K.smashPow m).p s) =
      (p' ≫ x) ≫ torStr B (m + 1) := by
    rw [Category.assoc, hcg, ← Category.assoc, hg', Category.assoc, ι_NStr]
  have htu : (p' ≫ x) ≫ torStr B (m + 1) = y ≫ torStr B (m + 1) := by
    calc (p' ≫ x) ≫ torStr B (m + 1) = (p' ≫ x) ≫ Sigma.ι (fun _ : Equiv.Perm (Fin (m + 1)) =>
          (torOpens B (m + 1) : Scheme.{0})) σ ≫ NStr B (m + 1) := by rw [ι_NStr]
      _ = ((p' ≫ p) ≫ g) ≫ NStr B (m + 1) := by rw [← Category.assoc (p' ≫ x), hg']
      _ = ((p' ≫ p) ≫ h) ≫ NStr B (m + 1) := by simp only [Category.assoc, hgh]
      _ = y ≫ torStr B (m + 1) := by rw [hh', Category.assoc, ι_NStr]
  have e1 : (p' ≫ p) ≫ pullback.lift c g hcg ≫ NActPow A m s =
      pullback.lift ((p' ≫ p) ≫ c) (p' ≫ x) hct ≫ A.powAct s σ (torTuple B m) := by
    rw [← Category.assoc, comp_pullbackLift, liftEqG rfl hg', NActPow_pt σ _ _ hct]
  have e2 : (p' ≫ p) ≫ pullback.lift (f := NStr B (m + 1)) (g := NStr B (m + 1)) g h hgh ≫
      NMulLeft = (pullback.lift (p' ≫ x) y htu ≫ (torMul τ).left) ≫
        Sigma.ι (fun _ : Equiv.Perm (Fin (m + 1)) => (torOpens B (m + 1) : Scheme.{0}))
          (σ * τ) := by
    rw [← Category.assoc, comp_pullbackLift, liftEqG hg' hh']
    exact NMul_left_pt σ τ _ _ htu
  have hw : ∀ j, (pullback.lift (p' ≫ x) y htu ≫ (torMul τ).left) ≫ (torTuple B m).γ j =
      pullback.lift ((p' ≫ x) ≫ (torTuple B m).γ (τ j)) (y ≫ (torTuple B m).γ j)
        (by rw [Category.assoc, (torTuple B m).hγ, htu, Category.assoc, (torTuple B m).hγ]) ≫
        glM B 1 := fun j =>
    (Category.assoc _ _ _).trans (torMul_torGL_left τ j _ _ htu)
  rw [comp_pullbackLift, liftEqG e1 hh', NActPow_pt τ _ y _, comp_pullbackLift,
    liftEqG rfl e2, NActPow_pt (σ * τ) _ _ _]
  exact A.powAct_mul _ _ _ _ hct htu hw

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable (B : Scheme.{0}) (m : ℕ) (s : SimplexCategory)

/-- The degree-`s` right action of `N_{m+1}` on
`S^{m+1} = S^{∧ (m+1)}`; laws `NActPow_str`, `NActPow_base`, `NActPow_natural`, `NActPow_unit`,
`NActPow_assoc`. -/
noncomputable abbrev NActS := NActPow (SAct B) m s

/-- The degree-`s` right action of `N_{m+1}` on `E^{m+1} = (D^1)^{∧ (m+1)}`. -/
noncomputable abbrev NActE := NActPow (DAct1 B) m s

end StableAdams.AlgebraicPermutativeCategories
