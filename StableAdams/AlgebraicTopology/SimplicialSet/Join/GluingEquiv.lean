module

public import StableAdams.AlgebraicTopology.Quasicategory.Slice.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# The finite gluing equivalence for suffix slices

Maps `A → C_{/τ}` correspond naturally to maps `A ⋆ K → C` fixed by `τ` on `K`. A map `F : A ⋆ K → C`
gives `a ↦ (a ⋆ id) ≫ F`. Conversely a simplex `x` of `A ⋆ K` either lies in the suffix `K`, where it
is sent by `τ`, or has a nonempty block of prefix values; it then factors as `(a ⋆ id) ∘ y` with `a`
a simplex of `A` and `y` a simplex of `J_p(K)`, and is sent to `φ(a)(y)`. The value does not depend on
the factorization: every factorization is reached from the initial one, whose prefix block is the
identity, by some `g ⋆ id`.
-/

open CategoryTheory Simplicial Opposite SimplexCategory

namespace StableAdams.SectionedFibrationClassification

namespace OrdJoin

universe u

open SSet SSet.stdSimplex Finset

variable {p q r m : ℕ}

/-! ### Value formulas for `g ⋆ id` -/

lemma joinFun_val_lt (g : Fin (p + 1) → Fin (r + 1)) (v : Fin (p + 1 + m + 1)) (h : v.val < p + 1) :
    (joinFun m g v).val = (g ⟨v, h⟩).val := by
  simp [joinFun, h, pre]

lemma joinFun_val_ge (g : Fin (p + 1) → Fin (r + 1)) (v : Fin (p + 1 + m + 1)) (h : ¬ v.val < p + 1) :
    (joinFun m g v).val = r + 1 + (v.val - (p + 1)) := by
  simp [joinFun, h, suf]

lemma joinFun_lt_iff (g : Fin (p + 1) → Fin (r + 1)) (v : Fin (p + 1 + m + 1)) :
    (joinFun m g v).val < r + 1 ↔ v.val < p + 1 := by
  by_cases h : v.val < p + 1
  · rw [joinFun_val_lt g v h]; exact ⟨fun _ => h, fun _ => (g _).2⟩
  · rw [joinFun_val_ge g v h]; omega

/-! ### Factorizations of a simplex of `A ⋆ K` -/

variable {A : (Δ[r] : SSet.{u}).Subcomplex} {K : (Δ[m] : SSet.{u}).Subcomplex}

/-- A factorization `f = (a ⋆ id) ∘ y` through `J_p(K)` with `a` a simplex of `A`. -/
def IsDecomp (A : (Δ[r] : SSet.{u}).Subcomplex) (K : (Δ[m] : SSet.{u}).Subcomplex) {U : SimplexCategoryᵒᵖ}
    (f : U.unop ⟶ ⦋r + 1 + m⦌) (p : ℕ) (a : ⦋p⦌ ⟶ ⦋r⦌) (y : U.unop ⟶ ⦋p + 1 + m⦌) : Prop :=
  (objEquiv.symm a : Δ[r] _⦋p⦌) ∈ A.obj _ ∧
    (objEquiv.symm y : (Δ[p + 1 + m] : SSet.{u}).obj U) ∈ (join (⊤ : (Δ[p] : SSet.{u}).Subcomplex) K).obj U ∧
      y ≫ joinHom m a = f

/-- **The initial factorization**: a simplex of `A ⋆ K` with a prefix value factors through
`J_p(K)`, initially among all such factorizations. -/
lemma exists_initial {U : SimplexCategoryᵒᵖ} (f : U.unop ⟶ ⦋r + 1 + m⦌)
    (hf : face (preSet f) ≤ A ∧ face (sufSet f) ≤ K) (h : ∃ k, (f.toOrderHom k).val < r + 1) :
    ∃ (p₀ : ℕ) (a₀ : ⦋p₀⦌ ⟶ ⦋r⦌) (y₀ : U.unop ⟶ ⦋p₀ + 1 + m⦌), IsDecomp A K f p₀ a₀ y₀ ∧
      ∀ (p : ℕ) (a : ⦋p⦌ ⟶ ⦋r⦌) (y : U.unop ⟶ ⦋p + 1 + m⦌), IsDecomp A K f p a y →
        ∃ g : ⦋p₀⦌ ⟶ ⦋p⦌, g ≫ a = a₀ ∧ y₀ ≫ joinHom m g = y := by
  classical
  let F := f.toOrderHom
  let n := U.unop.len
  have hFlt : ∀ k, (F k).val < r + 1 + m + 1 := fun k => (F k).2
  let S : Finset (Fin (n + 1)) := univ.filter fun k => (F k).val < r + 1
  have hS : S.Nonempty := by obtain ⟨k, hk⟩ := h; exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩⟩
  let k₀ := S.max' hS
  have hk₀ : (F k₀).val < r + 1 := (Finset.mem_filter.1 (S.max'_mem hS)).2
  have pre_iff : ∀ k : Fin (n + 1), (F k).val < r + 1 ↔ k ≤ k₀ := fun k =>
    ⟨fun hk => S.le_max' k (by simp [S, hk]), fun hk => lt_of_le_of_lt (F.monotone hk) hk₀⟩
  let p₀ := k₀.val
  have hp₀ : p₀ < n + 1 := k₀.2
  have pre_iff' : ∀ k : Fin (n + 1), (F k).val < r + 1 ↔ k.val ≤ p₀ := fun k => pre_iff k
  let pos : Fin (p₀ + 1) → Fin (n + 1) := fun i => ⟨i, by omega⟩
  have hpos : ∀ i, (F (pos i)).val < r + 1 := fun i => (pre_iff' _).2 (by simp [pos]; omega)
  let a₀f : Fin (p₀ + 1) →o Fin (r + 1) :=
    ⟨fun i => ⟨(F (pos i)).val, hpos i⟩, fun i i' hii' => F.monotone (show (pos i).val ≤ (pos i').val from hii')⟩
  let a₀ : ⦋p₀⦌ ⟶ ⦋r⦌ := Hom.mk a₀f
  let y₀fun : Fin (n + 1) → Fin (p₀ + 1 + m + 1) := fun k =>
    if hk : k.val ≤ p₀ then ⟨k, by omega⟩ else ⟨p₀ + 1 + ((F k).val - (r + 1)), by have := hFlt k; omega⟩
  have hy₀mono : Monotone y₀fun := by
    intro k k' hkk'
    have hkk'' : k.val ≤ k'.val := hkk'
    have hF' := F.monotone hkk'
    have hF'' : (F k).val ≤ (F k').val := hF'
    show (y₀fun k).val ≤ (y₀fun k').val
    simp only [y₀fun]
    split_ifs with h1 h2 h2 <;> simp only <;> omega
  let y₀ : U.unop ⟶ ⦋p₀ + 1 + m⦌ := Hom.mk ⟨y₀fun, hy₀mono⟩
  have hfac : y₀ ≫ joinHom m a₀ = f := by
    ext k : 3
    apply Fin.ext
    change (joinFun m a₀f (y₀fun k)).val = (F k).val
    by_cases hk : k.val ≤ p₀
    · have : (y₀fun k).val < p₀ + 1 := by simp [y₀fun, hk]; omega
      rw [joinFun_val_lt _ _ this]
      simp [a₀f, y₀fun, hk, pos]
      rfl
    · have : ¬ (y₀fun k).val < p₀ + 1 := by simp [y₀fun, hk]
      rw [joinFun_val_ge _ _ this]
      have hFk : ¬ (F k).val < r + 1 := fun h => hk ((pre_iff' k).1 h)
      simp [y₀fun, hk]; omega
  have ha₀ : (objEquiv.symm a₀ : Δ[r] _⦋p₀⦌) ∈ A.obj _ := by
    refine hf.1 _ ((mem_face_iff _ _).2 fun i => (mem_preSet _ _).2 ⟨pos i, Fin.ext ?_⟩)
    rfl
  have hy₀ : (objEquiv.symm y₀ : (Δ[p₀ + 1 + m] : SSet.{u}).obj U) ∈
      (join (⊤ : (Δ[p₀] : SSet.{u}).Subcomplex) K).obj U := by
    refine ⟨le_top, ?_⟩
    change face (sufSet y₀) ≤ K
    rw [← sufSet_joinHom y₀ a₀, hfac]
    exact hf.2
  refine ⟨p₀, a₀, y₀, ⟨ha₀, hy₀, hfac⟩, fun p a y ⟨_, _, hy⟩ => ?_⟩
  have hFy : ∀ k, (F k).val = (joinFun m a.toOrderHom (y.toOrderHom k)).val := fun k =>
    congrArg (fun z : U.unop ⟶ ⦋r + 1 + m⦌ => (z.toOrderHom k).val) hy.symm
  have hylt : ∀ i : Fin (p₀ + 1), (y.toOrderHom (pos i)).val < p + 1 := fun i =>
    (joinFun_lt_iff _ _).1 ((hFy _) ▸ hpos i)
  let gf : Fin (p₀ + 1) →o Fin (p + 1) :=
    ⟨fun i => ⟨(y.toOrderHom (pos i)).val, hylt i⟩,
      fun i i' hii' => y.toOrderHom.monotone (show (pos i).val ≤ (pos i').val from hii')⟩
  refine ⟨Hom.mk gf, ?_, ?_⟩
  · ext i : 3
    apply Fin.ext
    change (a.toOrderHom (gf i)).val = (F (pos i)).val
    rw [hFy, joinFun_val_lt _ _ (hylt i)]
    rfl
  · ext k : 3
    apply Fin.ext
    change (joinFun m gf (y₀fun k)).val = (y.toOrderHom k).val
    by_cases hk : k.val ≤ p₀
    · have : (y₀fun k).val < p₀ + 1 := by simp [y₀fun, hk]; omega
      rw [joinFun_val_lt _ _ this]
      simp [gf, y₀fun, hk, pos]
      rfl
    · have : ¬ (y₀fun k).val < p₀ + 1 := by simp [y₀fun, hk]
      rw [joinFun_val_ge _ _ this]
      have hFk : ¬ (F k).val < r + 1 := fun h => hk ((pre_iff' k).1 h)
      have hyk : ¬ (y.toOrderHom k).val < p + 1 := fun h => hFk ((hFy k) ▸ (joinFun_lt_iff _ _).2 h)
      have := hFy k
      rw [joinFun_val_ge _ _ hyk] at this
      have hv : (y₀fun k).val = p₀ + 1 + ((F k).val - (r + 1)) := by simp only [y₀fun, dite_eq_right hk]
      rw [hv]
      simp only [SimplexCategory.len_mk] at this ⊢
      omega

/-- **A simplex of `A ⋆ K` without prefix values lies in the suffix `K`.** -/
lemma exists_suffix {U : SimplexCategoryᵒᵖ} (x : (join A K : SSet.{u}).obj U)
    (h : ¬ ∃ k, ((objEquiv x.1).toOrderHom k).val < r + 1) :
    ∃ b : (K : SSet.{u}).obj U, (sufIncl A K).app U b = x := by
  simp only [not_exists, not_lt] at h
  let F := (objEquiv x.1).toOrderHom
  have hFlt : ∀ k, (F k).val < r + 1 + m + 1 := fun k => (F k).2
  let bf : Fin (U.unop.len + 1) →o Fin (m + 1) :=
    ⟨fun k => ⟨(F k).val - (r + 1), by have := hFlt k; omega⟩, fun k k' hkk' => by
      have : (F k).val ≤ (F k').val := F.monotone hkk'
      show (F k).val - (r + 1) ≤ (F k').val - (r + 1); omega⟩
  have hfac : (Hom.mk bf : U.unop ⟶ ⦋m⦌) ≫ sufHom r = objEquiv x.1 := by
    ext k : 3
    apply Fin.ext
    change r + 1 + ((F k).val - (r + 1)) = (F k).val
    have := h k
    change r + 1 ≤ (F k).val at this
    omega
  have hb : (objEquiv.symm (Hom.mk bf) : (Δ[m] : SSet.{u}).obj U) ∈ K.obj U := by
    refine x.2.2 _ ((mem_face_iff _ _).2 fun k => ?_)
    rw [← hfac, sufSet_sufHom]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine ⟨⟨_, hb⟩, Subtype.ext (objEquiv.injective ?_)⟩
  exact hfac

/-! ### The value of a factorization -/

variable {C : SSet.{u}} {τ : (K : SSet.{u}) ⟶ C}

/-- The value `φ(a)(y)` of a factorization. -/
def decompVal (φ : (A : SSet.{u}) ⟶ slice K τ) {U : SimplexCategoryᵒᵖ} (p : ℕ) (a : ⦋p⦌ ⟶ ⦋r⦌)
    (ha : (objEquiv.symm a : Δ[r] _⦋p⦌) ∈ A.obj _) (y : U.unop ⟶ ⦋p + 1 + m⦌)
    (hy : (objEquiv.symm y : (Δ[p + 1 + m] : SSet.{u}).obj U) ∈
      (join (⊤ : (Δ[p] : SSet.{u}).Subcomplex) K).obj U) : C.obj U :=
  (φ.app (op ⦋p⦌) ⟨objEquiv.symm a, ha⟩).1.app U ⟨objEquiv.symm y, hy⟩

/-- The value is unchanged along `g ⋆ id`. -/
lemma decompVal_congr (φ : (A : SSet.{u}) ⟶ slice K τ) {U : SimplexCategoryᵒᵖ} {p₀ p : ℕ}
    {a₀ : ⦋p₀⦌ ⟶ ⦋r⦌} {a : ⦋p⦌ ⟶ ⦋r⦌} (ha₀ ha) {y₀ : U.unop ⟶ ⦋p₀ + 1 + m⦌} {y : U.unop ⟶ ⦋p + 1 + m⦌}
    (hy₀ hy) (g : ⦋p₀⦌ ⟶ ⦋p⦌) (hg : g ≫ a = a₀) (hgy : y₀ ≫ joinHom m g = y) :
    decompVal φ p a ha y hy = decompVal φ p₀ a₀ ha₀ y₀ hy₀ := by
  unfold decompVal
  have e1 : (⟨objEquiv.symm y, hy⟩ : (J p K).obj U) = (jMap K g).app U ⟨objEquiv.symm y₀, hy₀⟩ :=
    by subst hgy; rfl
  have e2 : (A : SSet.{u}).map g.op ⟨objEquiv.symm a, ha⟩ =
      (⟨objEquiv.symm a₀, ha₀⟩ : (A : SSet.{u}).obj (op ⦋p₀⦌)) := by subst hg; rfl
  calc (φ.app (op ⦋p⦌) ⟨objEquiv.symm a, ha⟩).1.app U ⟨objEquiv.symm y, hy⟩
      = ((slice K τ).map g.op (φ.app (op ⦋p⦌) ⟨objEquiv.symm a, ha⟩)).1.app U
          ⟨objEquiv.symm y₀, hy₀⟩ :=
        congrArg (fun z => (φ.app (op ⦋p⦌) ⟨objEquiv.symm a, ha⟩).1.app U z) e1
    _ = (φ.app (op ⦋p₀⦌) ((A : SSet.{u}).map g.op ⟨objEquiv.symm a, ha⟩)).1.app U
          ⟨objEquiv.symm y₀, hy₀⟩ :=
        congrArg (fun z : (slice K τ).obj (op ⦋p₀⦌) => z.1.app U ⟨objEquiv.symm y₀, hy₀⟩)
          (NatTrans.naturality_apply φ g.op ⟨objEquiv.symm a, ha⟩).symm
    _ = _ := by rw [e2]

/-- A suffix simplex has the value `τ`. -/
lemma decompVal_suffix (φ : (A : SSet.{u}) ⟶ slice K τ) {U : SimplexCategoryᵒᵖ} (b : (K : SSet.{u}).obj U)
    {p : ℕ} {a : ⦋p⦌ ⟶ ⦋r⦌} (ha) {y : U.unop ⟶ ⦋p + 1 + m⦌} (hy)
    (hfac : y ≫ joinHom m a = objEquiv b.1 ≫ sufHom r) :
    decompVal φ p a ha y hy = τ.app U b := by
  unfold decompVal
  have hyb : y = objEquiv b.1 ≫ sufHom p := by
    ext k : 3
    apply Fin.ext
    have e := congrArg (fun z => (z.toOrderHom k).val) hfac
    change (joinFun m a.toOrderHom (y.toOrderHom k)).val = r + 1 + ((objEquiv b.1).toOrderHom k).val at e
    change (y.toOrderHom k).val = p + 1 + ((objEquiv b.1).toOrderHom k).val
    have hge : ¬ (y.toOrderHom k).val < p + 1 := fun h => by
      have := (joinFun_lt_iff (m := m) a.toOrderHom _).2 h
      simp only [SimplexCategory.len_mk] at this e
      omega
    rw [joinFun_val_ge _ _ hge] at e
    simp only [SimplexCategory.len_mk] at e
    omega
  have e1 : (⟨objEquiv.symm y, hy⟩ : (J p K).obj U) = (sufIncl ⊤ K).app U b :=
    by subst hyb; rfl
  rw [e1]
  have := congrArg (fun F => F.app U b) (φ.app (op ⦋p⦌) ⟨objEquiv.symm a, ha⟩).2
  exact this

/-! ### The gluing map -/

/-- A factorization of a simplex of `A ⋆ K` through `J_p(K)`. -/
structure Fac (A : (Δ[r] : SSet.{u}).Subcomplex) (K : (Δ[m] : SSet.{u}).Subcomplex) {U : SimplexCategoryᵒᵖ}
    (f : U.unop ⟶ ⦋r + 1 + m⦌) where
  p : ℕ
  a : ⦋p⦌ ⟶ ⦋r⦌
  y : U.unop ⟶ ⦋p + 1 + m⦌
  ha : (objEquiv.symm a : Δ[r] _⦋p⦌) ∈ A.obj _
  hy : (objEquiv.symm y : (Δ[p + 1 + m] : SSet.{u}).obj U) ∈
    (join (⊤ : (Δ[p] : SSet.{u}).Subcomplex) K).obj U
  fac : y ≫ joinHom m a = f

/-- The value `φ(a)(y)` of a factorization. -/
def Fac.val {U : SimplexCategoryᵒᵖ} {f : U.unop ⟶ ⦋r + 1 + m⦌} (D : Fac A K f)
    (φ : (A : SSet.{u}) ⟶ slice K τ) : C.obj U :=
  decompVal φ D.p D.a D.ha D.y D.hy

lemma nonempty_fac {U : SimplexCategoryᵒᵖ} (x : (join A K : SSet.{u}).obj U)
    (h : ∃ k, ((objEquiv x.1).toOrderHom k).val < r + 1) : Nonempty (Fac A K (objEquiv x.1)) := by
  obtain ⟨p, a, y, ⟨ha, hy, hfac⟩, -⟩ := exists_initial (objEquiv x.1) x.2 h
  exact ⟨⟨p, a, y, ha, hy, hfac⟩⟩

open Classical in
/-- The value of the glued map on a simplex of `A ⋆ K`. -/
noncomputable def glueApp (φ : (A : SSet.{u}) ⟶ slice K τ) (U : SimplexCategoryᵒᵖ)
    (x : (join A K : SSet.{u}).obj U) : C.obj U :=
  if h : ∃ k, ((objEquiv x.1).toOrderHom k).val < r + 1 then (nonempty_fac x h).some.val φ
  else τ.app U (exists_suffix x h).choose

lemma sufIncl_val {U : SimplexCategoryᵒᵖ} (b : (K : SSet.{u}).obj U) :
    objEquiv ((sufIncl A K).app U b).1 = objEquiv b.1 ≫ sufHom r := rfl

lemma not_pre_sufIncl {U : SimplexCategoryᵒᵖ} (b : (K : SSet.{u}).obj U) :
    ¬ ∃ k, ((objEquiv ((sufIncl A K).app U b).1).toOrderHom k).val < r + 1 := by
  rintro ⟨k, hk⟩
  change r + 1 + _ < r + 1 at hk
  omega

lemma sufIncl_injective {U : SimplexCategoryᵒᵖ} {b b' : (K : SSet.{u}).obj U}
    (h : (sufIncl A K).app U b = (sufIncl A K).app U b') : b = b' := by
  have e := congrArg (fun x : (join A K : SSet.{u}).obj U => objEquiv x.1) h
  simp only [sufIncl_val] at e
  apply Subtype.ext
  apply objEquiv.injective
  ext k : 3
  have := congrArg (fun z => (z.toOrderHom k).val) e
  change r + 1 + _ = r + 1 + _ at this
  exact Fin.ext (by omega)

/-- **The glued value does not depend on the factorization.** -/
lemma glueApp_eq (φ : (A : SSet.{u}) ⟶ slice K τ) {U : SimplexCategoryᵒᵖ}
    (x : (join A K : SSet.{u}).obj U) (D : Fac A K (objEquiv x.1)) : glueApp φ U x = D.val φ := by
  unfold glueApp
  split_ifs with h
  · obtain ⟨p₀, a₀, y₀, ⟨ha₀, hy₀, _⟩, huniv⟩ := exists_initial (objEquiv x.1) x.2 h
    have key : ∀ D' : Fac A K (objEquiv x.1), D'.val φ = decompVal φ p₀ a₀ ha₀ y₀ hy₀ := fun D' => by
      obtain ⟨g, hg, hgy⟩ := huniv D'.p D'.a D'.y ⟨D'.ha, D'.hy, D'.fac⟩
      exact decompVal_congr φ ha₀ D'.ha hy₀ D'.hy g hg hgy
    rw [key, key]
  · obtain hb := (exists_suffix x h).choose_spec
    refine (decompVal_suffix φ _ D.ha D.hy ?_).symm
    rw [D.fac]
    exact (congrArg (fun z : (join A K : SSet.{u}).obj U => objEquiv z.1) hb).symm.trans (sufIncl_val _)

lemma glueApp_sufIncl (φ : (A : SSet.{u}) ⟶ slice K τ) {U : SimplexCategoryᵒᵖ}
    (b : (K : SSet.{u}).obj U) : glueApp φ U ((sufIncl A K).app U b) = τ.app U b := by
  unfold glueApp
  rw [dite_eq_right (not_pre_sufIncl b)]
  congr 1
  exact sufIncl_injective (exists_suffix _ (not_pre_sufIncl b)).choose_spec

/-- **The glued map `A ⋆ K → C` of `φ : A → C_{/τ}`.** -/
noncomputable def glue (φ : (A : SSet.{u}) ⟶ slice K τ) : (join A K : SSet.{u}) ⟶ C where
  app U := ↾glueApp φ U
  naturality {U V} β := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change glueApp φ V ((join A K : SSet.{u}).map β x) = C.map β (glueApp φ U x)
    by_cases h : ∃ k, ((objEquiv x.1).toOrderHom k).val < r + 1
    · let D := (nonempty_fac x h).some
      let D' : Fac A K (objEquiv ((join A K : SSet.{u}).map β x).1) :=
        ⟨D.p, D.a, β.unop ≫ D.y, D.ha, by
          rw [← map_objEquiv_symm]; exact (join (⊤ : (Δ[D.p] : SSet.{u}).Subcomplex) K).map β D.hy,
          by rw [Category.assoc, D.fac]; rfl⟩
      rw [glueApp_eq φ _ D', glueApp_eq φ _ D]
      unfold Fac.val decompVal
      exact NatTrans.naturality_apply (φ.app (op ⦋D.p⦌) ⟨objEquiv.symm D.a, D.ha⟩).1 β
        (⟨objEquiv.symm D.y, D.hy⟩ : (J D.p K).obj U)
    · obtain ⟨b, rfl⟩ := exists_suffix x h
      rw [← NatTrans.naturality_apply, glueApp_sufIncl, glueApp_sufIncl, NatTrans.naturality_apply]

lemma glue_app (φ : (A : SSet.{u}) ⟶ slice K τ) {U : SimplexCategoryᵒᵖ} (x : (join A K : SSet.{u}).obj U) :
    (glue φ).app U x = glueApp φ U x := rfl

lemma sufIncl_glue (φ : (A : SSet.{u}) ⟶ slice K τ) : sufIncl A K ≫ glue φ = τ := by
  ext U b
  exact glueApp_sufIncl φ b

/-! ### Restriction of a map out of `A ⋆ K` -/

lemma joinMap_comp (α : ⦋p⦌ ⟶ ⦋q⦌) (a : ⦋q⦌ ⟶ ⦋r⦌) (ha : (objEquiv.symm a : Δ[r] _⦋q⦌) ∈ A.obj _)
    (ha' : (objEquiv.symm (α ≫ a) : Δ[r] _⦋p⦌) ∈ A.obj _) :
    joinMap K (α ≫ a) ha' = jMap K α ≫ joinMap K a ha := by
  rw [← cancel_mono (join A K).ι, Category.assoc, joinMap_ι, joinMap_ι, jMap_ι_assoc, ← Functor.map_comp,
    joinHom_comp]

lemma objEquiv_mem {U : SimplexCategoryᵒᵖ} (a : (A : SSet.{u}).obj U) :
    (objEquiv.symm (objEquiv a.1) : Δ[r] _⦋U.unop.len⦌) ∈ A.obj _ := by
  rw [Equiv.symm_apply_apply]; exact a.2

/-- **The restriction `a ↦ (a ⋆ id) ≫ F` of a map `F : A ⋆ K → C` fixed on `K`.** -/
def restrictJoin (F : (join A K : SSet.{u}) ⟶ C) (hF : sufIncl A K ≫ F = τ) : (A : SSet.{u}) ⟶ slice K τ where
  app U := ↾fun a => ⟨joinMap K (objEquiv a.1) (objEquiv_mem a) ≫ F, by
    rw [← Category.assoc, sufIncl_joinMap, hF]⟩
  naturality {U V} β := by
    refine ConcreteCategory.hom_ext _ _ fun a => ?_
    apply Subtype.ext
    change joinMap K (β.unop ≫ objEquiv a.1) _ ≫ F = jMap K β.unop ≫ joinMap K (objEquiv a.1) _ ≫ F
    rw [← Category.assoc]
    exact congrArg (· ≫ F) (joinMap_comp (p := V.unop.len) (q := U.unop.len) β.unop (objEquiv a.1) _ _)

lemma restrictJoin_app (F : (join A K : SSet.{u}) ⟶ C) (hF : sufIncl A K ≫ F = τ) {U : SimplexCategoryᵒᵖ}
    (a : (A : SSet.{u}).obj U) :
    ((restrictJoin F hF).app U a).1 = joinMap K (objEquiv a.1) (objEquiv_mem a) ≫ F := rfl

/-- **The finite gluing equivalence**: maps `A → C_{/τ}` are the maps `A ⋆ K → C` fixed by `τ` on `K`. -/
noncomputable def gluingEquiv (A : (Δ[r] : SSet.{u}).Subcomplex) (K : (Δ[m] : SSet.{u}).Subcomplex)
    (τ : (K : SSet.{u}) ⟶ C) :
    ((A : SSet.{u}) ⟶ slice K τ) ≃ {F : (join A K : SSet.{u}) ⟶ C // sufIncl A K ≫ F = τ} where
  toFun φ := ⟨glue φ, sufIncl_glue φ⟩
  invFun F := restrictJoin F.1 F.2
  left_inv φ := by
    ext U a V y
    change glueApp φ V ((joinMap K (objEquiv a.1) (objEquiv_mem a)).app V y) = _
    rw [glueApp_eq φ _ ⟨U.unop.len, objEquiv a.1, objEquiv y.1, objEquiv_mem a,
      by rw [Equiv.symm_apply_apply]; exact y.2, rfl⟩]
    unfold Fac.val decompVal
    obtain ⟨a, ha⟩ := a
    obtain ⟨y, hy⟩ := y
    simp only [Equiv.symm_apply_apply]
    rfl
  right_inv F := by
    obtain ⟨F, hF⟩ := F
    apply Subtype.ext
    ext U x
    change glueApp (restrictJoin F hF) U x = F.app U x
    by_cases h : ∃ k, ((objEquiv x.1).toOrderHom k).val < r + 1
    · let D := (nonempty_fac x h).some
      rw [glueApp_eq _ x D]
      unfold Fac.val decompVal
      change F.app U ((joinMap K (objEquiv.{u} (objEquiv.{u}.symm D.a)) _).app U ⟨objEquiv.symm D.y, D.hy⟩) = _
      congr 1
      apply Subtype.ext
      apply objEquiv.injective
      change objEquiv.{u} (objEquiv.{u}.symm D.y) ≫ joinHom m (objEquiv.{u} (objEquiv.{u}.symm D.a)) = objEquiv x.1
      simp only [Equiv.apply_symm_apply]
      exact D.fac
    · obtain ⟨b, rfl⟩ := exists_suffix x h
      rw [glueApp_sufIncl, ← hF]
      rfl

lemma gluingEquiv_apply (τ : (K : SSet.{u}) ⟶ C) (φ : (A : SSet.{u}) ⟶ slice K τ) :
    (gluingEquiv A K τ φ).1 = glue φ := rfl

lemma gluingEquiv_symm_apply (τ : (K : SSet.{u}) ⟶ C) (F : {F : (join A K : SSet.{u}) ⟶ C // sufIncl A K ≫ F = τ}) :
    (gluingEquiv A K τ).symm F = restrictJoin F.1 F.2 := rfl

/-! ### Naturality of the gluing equivalence -/

/-- Naturality in `A`. -/
lemma restrictJoin_homOfLE {A' : (Δ[r] : SSet.{u}).Subcomplex} (hA : A' ≤ A) (F : (join A K : SSet.{u}) ⟶ C)
    (hF : sufIncl A K ≫ F = τ) :
    restrictJoin (Subcomplex.homOfLE (join_mono hA le_rfl) ≫ F) (by rw [← Category.assoc]; exact hF) =
      Subcomplex.homOfLE hA ≫ restrictJoin F hF := rfl

/-- Naturality in `C`. -/
lemma restrictJoin_comp {D : SSet.{u}} (F : (join A K : SSet.{u}) ⟶ C) (hF : sufIncl A K ≫ F = τ) (g : C ⟶ D) :
    restrictJoin (F ≫ g) (by rw [← Category.assoc, hF]) = restrictJoin F hF ≫ slicePost K τ g := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun a => ?_)
  apply Subtype.ext
  exact (Category.assoc _ _ _).symm

/-- Naturality in `K`. -/
lemma restrictJoin_restrict {L : (Δ[m] : SSet.{u}).Subcomplex} (h : K ≤ L) {τ : (L : SSet.{u}) ⟶ C}
    (F : (join A L : SSet.{u}) ⟶ C) (hF : sufIncl A L ≫ F = τ) :
    restrictJoin (Subcomplex.homOfLE (join_mono le_rfl h) ≫ F)
        (by rw [← Category.assoc, sufIncl_homOfLE, Category.assoc, hF]) =
      restrictJoin F hF ≫ sliceRestrict h τ := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun a => ?_)
  apply Subtype.ext
  change joinMap K (objEquiv a.1) _ ≫ Subcomplex.homOfLE _ ≫ F =
    Subcomplex.homOfLE _ ≫ joinMap L (objEquiv a.1) _ ≫ F
  rfl

end OrdJoin

end StableAdams.SectionedFibrationClassification
