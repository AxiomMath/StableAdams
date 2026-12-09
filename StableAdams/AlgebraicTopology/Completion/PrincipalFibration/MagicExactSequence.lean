module

public import StableAdams.AlgebraicTopology.Completion.PrincipalFibration.CechTower
public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.ExactSequenceTot
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The magic exact sequence of a Čech nerve

For a map `q : E ⟶ B` with basepoint `e₀`, put `U_k ⊆ C^•(E ×_B ⋯ ×_B E)` (`k + 1` factors) the
joint kernel of the resolutions of the deletions of the `k` outer factors (`CFCech k`), and `d_0`
the resolution of the deletion of the innermost factor. Then:

* `cfCech_mapL`: the levelwise action of any (not necessarily simplicial) map over `B` carries
  `U_k` into `U_k` (in each bidegree);
* **`magic_mem_zero`, `magic_mem_succ`**: `d_0` carries `U_{k+1}` into `U'_k = U_k ∩ ker d_0`
  (`U'_0 = ker C^•(q)`);
* **`magic_surj_zero`, `magic_surj_succ`**: if `q` is surjective in simplicial degree `p`, then
  `d_0 : U_{k+1} ⟶ U'_k` is surjective in every bidegree `(n, p)` (an extra degeneracy of the
  levelwise Čech nerve built from a set-theoretic section).

So `0 ⟶ U'_{k+1} ⟶ U_{k+1} ⟶ U'_k ⟶ 0` is exact (the kernel of `d_0` on `U_{k+1}` is `U'_{k+1}`
by definition).
-/

open CategoryTheory Limits Opposite Simplicial Finsupp

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal

open StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution StableAdams.ArithmeticFractureSquare.AffineProducts
  StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine SSet

variable {R : Type u} [CommRing R]

/-! ### Set-level functoriality of the resolution -/

/-- `T^n` applied to a map of sets in a fixed simplicial degree. -/
def pwL (n : ℕ) {X Y : SSet.{u}} (p : SimplexCategoryᵒᵖ) (f : X.obj p → Y.obj p) :
    (pw (simplicialMonad R) n X).obj p → (pw (simplicialMonad R) n Y).obj p :=
  match n with
  | 0 => f
  | n + 1 => Amap (pwL n p f)

lemma pwL_app (n : ℕ) {X Y : SSet.{u}} (φ : X ⟶ Y) (p : SimplexCategoryᵒᵖ) :
    pwL (R := R) n p (φ.app p) = (pwMap (simplicialMonad R) n φ).app p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext a
    change Amap (pwL (R := R) n p (φ.app p)) a = Amap ((pwMap (simplicialMonad R) n φ).app p) a
    rw [ih]

lemma pwL_comp (n : ℕ) {X Y W : SSet.{u}} (p : SimplexCategoryᵒᵖ) (f : X.obj p → Y.obj p)
    (g : Y.obj p → W.obj p) :
    pwL (R := R) n p (g ∘ f) = pwL (R := R) n p g ∘ pwL (R := R) n p f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext a
    change Amap (pwL (R := R) n p (g ∘ f)) a = Amap (pwL n p g) (Amap (pwL n p f) a)
    rw [ih]
    exact Amap_comp _ _ a

lemma pwL_id (n : ℕ) {X : SSet.{u}} (p : SimplexCategoryᵒᵖ) :
    pwL (R := R) n p (id : X.obj p → X.obj p) = id := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext a
    change Amap (pwL (R := R) n p id) a = a
    rw [ih]
    exact Amap_id a

lemma mapDomain_pwL_comp (n : ℕ) {X Y W : SSet.{u}} (p : SimplexCategoryᵒᵖ) (f : X.obj p → Y.obj p)
    (g : Y.obj p → W.obj p) (v : (pw (simplicialMonad R) n X).obj p →₀ R) :
    mapDomain (pwL (R := R) n p g) (mapDomain (pwL (R := R) n p f) v) =
      mapDomain (pwL (R := R) n p (g ∘ f)) v := by
  rw [pwL_comp, mapDomain_comp]

/-! ### Levelwise maps over `B` and the levelwise Čech tower -/

variable {E B : SSet.{u}} {q : E ⟶ B} {e₀ : E _⦋0⦌}

/-- A map of sets over `B` in simplicial degree `p`. -/
structure LevelHom (W W' : Ov q e₀) (p : SimplexCategoryᵒᵖ) where
  /-- The map. -/
  f : W.V.obj p → W'.V.obj p
  /-- It lies over `B`. -/
  hf : ∀ w, W'.p.app p (f w) = W.p.app p w

/-- A simplicial map over `B`, in degree `p`. -/
def Ov.Hom.toL {W W' : Ov q e₀} (g : Ov.Hom W W') (p : SimplexCategoryᵒᵖ) : LevelHom W W' p :=
  ⟨g.h.app p, fun w => congrArg (fun φ => φ.app p w) g.hp⟩

/-- Composition. -/
def LevelHom.comp {W W' W'' : Ov q e₀} {p : SimplexCategoryᵒᵖ} (F : LevelHom W W' p) (G : LevelHom W' W'' p) :
    LevelHom W W'' p :=
  ⟨G.f ∘ F.f, fun w => (G.hf _).trans (F.hf w)⟩

/-- The identity. -/
def LevelHom.id (W : Ov q e₀) (p : SimplexCategoryᵒᵖ) : LevelHom W W p := ⟨fun w => w, fun _ => rfl⟩

/-- `E ×_B −` on levelwise maps. -/
def LevelHom.fp {W W' : Ov q e₀} {p : SimplexCategoryᵒᵖ} (F : LevelHom W W' p) : LevelHom W.fp W'.fp p where
  f x := ⟨(x.1.1, F.f x.1.2), x.2.trans (F.hf x.1.2).symm⟩
  hf x := F.hf x.1.2

/-- The iterated fibre product on levelwise maps. -/
def CXL (k : ℕ) {W W' : Ov q e₀} {p : SimplexCategoryᵒᵖ} (F : LevelHom W W' p) :
    LevelHom (CechX k W) (CechX k W') p :=
  match k with
  | 0 => F
  | k + 1 => CXL k F.fp

lemma CXL_congr (k : ℕ) : ∀ {W W' : Ov q e₀} {p : SimplexCategoryᵒᵖ} (F G : LevelHom W W' p),
    F.f = G.f → (CXL k F).f = (CXL k G).f := by
  induction k with
  | zero => intro _ _ _ _ _ h; exact h
  | succ k ih =>
    intro W W' p F G h
    apply ih
    cases F
    cases G
    simp only at h
    subst h
    rfl

lemma CXL_comp (k : ℕ) : ∀ {W W' W'' : Ov q e₀} {p : SimplexCategoryᵒᵖ} (F : LevelHom W W' p)
    (G : LevelHom W' W'' p), (CXL k (F.comp G)).f = (CXL k G).f ∘ (CXL k F).f := by
  induction k with
  | zero => intro _ _ _ _ _ _; rfl
  | succ k ih =>
    intro W W' W'' p F G
    change (CXL k (F.comp G).fp).f = (CXL k G.fp).f ∘ (CXL k F.fp).f
    rw [← ih]
    rfl

lemma CXL_id (k : ℕ) : ∀ (W : Ov q e₀) (p : SimplexCategoryᵒᵖ),
    (CXL k (LevelHom.id W p)).f = fun w => w := by
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro W p
    exact (CXL_congr k (LevelHom.id W p).fp (LevelHom.id W.fp p) rfl).trans (ih W.fp p)

lemma CXL_toL (k : ℕ) : ∀ {W W' : Ov q e₀} (g : Ov.Hom W W') (p : SimplexCategoryᵒᵖ),
    (CXL k (g.toL p)).f = (CXmap k g).h.app p := by
  induction k with
  | zero => intro _ _ _ _; rfl
  | succ k ih =>
    intro W W' g p
    change (CXL k (g.toL p).fp).f = (CXmap k (Ov.fpHom g)).h.app p
    rw [← ih]
    rfl

/-! ### The cross-effect sub-objects of the Čech tower -/

variable (R) in
/-- The resolution of `CechX k W`. -/
abbrev RCech (k : ℕ) (W : Ov q e₀) : PtLin R := resPt (R := R) (CechX k W).V (CechX k W).v₀

variable (R) in
/-- The resolution of `CXmap k g`. -/
abbrev rCech (k : ℕ) {W W' : Ov q e₀} (g : Ov.Hom W W') :
    PtLin.Hom (RCech R k W) (RCech R k W') :=
  resHom (R := R) (CXmap k g).h (CXmap k g).hb

/-- The levelwise action of `CXL k F` on the linear coordinates of `C^•(CechX k W)`. -/
def kCX (k n : ℕ) {W W' : Ov q e₀} {p : SimplexCategoryᵒᵖ} (F : LevelHom W W' p)
    (x : ((RCech R k W).L.M n).obj p) : ((RCech R k W').L.M n).obj p :=
  ⟨mapDomain (pwL (R := R) n p (CXL k F).f) x.1, mapDomain_mem_K R _ _ x.2⟩

lemma kCX_val (k n : ℕ) {W W' : Ov q e₀} {p : SimplexCategoryᵒᵖ} (F : LevelHom W W' p)
    (x : ((RCech R k W).L.M n).obj p) :
    (kCX k n F x).1 = mapDomain (pwL (R := R) n p (CXL k F).f) x.1 := rfl

lemma kCX_comp (k n : ℕ) {W W' W'' : Ov q e₀} {p : SimplexCategoryᵒᵖ} (F : LevelHom W W' p)
    (G : LevelHom W' W'' p) (x : ((RCech R k W).L.M n).obj p) :
    kCX k n G (kCX k n F x) = kCX k n (F.comp G) x := by
  apply Subtype.ext
  rw [kCX_val, kCX_val, kCX_val, ← mapDomain_comp, ← pwL_comp, CXL_comp]

lemma kCX_congr (k n : ℕ) {W W' : Ov q e₀} {p : SimplexCategoryᵒᵖ} (F G : LevelHom W W' p)
    (h : F.f = G.f) (x : ((RCech R k W).L.M n).obj p) : kCX k n F x = kCX k n G x := by
  apply Subtype.ext
  rw [kCX_val, kCX_val, CXL_congr k F G h]

lemma kCX_id (k n : ℕ) {W : Ov q e₀} {p : SimplexCategoryᵒᵖ} (x : ((RCech R k W).L.M n).obj p) :
    kCX k n (LevelHom.id W p) x = x := by
  apply Subtype.ext
  rw [kCX_val, CXL_id]
  change mapDomain (pwL n p id) x.1 = x.1
  rw [pwL_id]
  exact mapDomain_id

lemma kCX_zero (k n : ℕ) {W W' : Ov q e₀} {p : SimplexCategoryᵒᵖ} (F : LevelHom W W' p) :
    kCX (R := R) k n F 0 = 0 := by
  apply Subtype.ext
  rw [kCX_val]
  exact mapDomain_zero

lemma rCech_fL (k : ℕ) {W W' : Ov q e₀} (g : Ov.Hom W W') (n : ℕ) (p : SimplexCategoryᵒᵖ)
    (x : ((RCech R k W).L.M n).obj p) :
    (rCech R k g).h.fL n p x = kCX k n (g.toL p) x := by
  apply Subtype.ext
  rw [resHom_fL, kCX_val, CXL_toL, pwL_app]

/-- The identification `C^•(CechX (k+1) W) = C^•(CechX k (E ×_B W))`. -/
def dnCech {k n : ℕ} {W : Ov q e₀} {p : SimplexCategoryᵒᵖ} (x : ((RCech R (k + 1) W).L.M n).obj p) :
    ((RCech R k W.fp).L.M n).obj p := x

/-- The inverse identification. -/
def upCech {k n : ℕ} {W : Ov q e₀} {p : SimplexCategoryᵒᵖ} (x : ((RCech R k W.fp).L.M n).obj p) :
    ((RCech R (k + 1) W).L.M n).obj p := x

lemma dn_up {k n : ℕ} {W : Ov q e₀} {p : SimplexCategoryᵒᵖ} (x : ((RCech R k W.fp).L.M n).obj p) :
    dnCech (upCech x) = x := rfl

lemma dn_kCX (k n : ℕ) {W W' : Ov q e₀} {p : SimplexCategoryᵒᵖ} (F : LevelHom W W' p)
    (x : ((RCech R (k + 1) W).L.M n).obj p) : dnCech (kCX (k + 1) n F x) = kCX k n F.fp (dnCech x) := rfl

variable (R) in
/-- **The cross effects of the Čech tower** `U_k W`: the joint kernel of the resolutions of the
deletions of the `k` outer factors. -/
def CFCech (k : ℕ) (W : Ov q e₀) : (RCech R k W).SubFam :=
  match k with
  | 0 => PtLin.topSubFam _
  | k + 1 => (CFCech k W.fp).inf (rCech R k W.sndHom).kerFam

/-- The second projection, levelwise. -/
abbrev sndL (W : Ov q e₀) (p : SimplexCategoryᵒᵖ) : LevelHom W.fp W p := W.sndHom.toL p

lemma mem_CFCech_succ (k : ℕ) (W : Ov q e₀) (n : ℕ) (p : SimplexCategoryᵒᵖ)
    (x : ((RCech R (k + 1) W).L.M n).obj p) :
    x ∈ (CFCech R (k + 1) W).S n p ↔
      dnCech x ∈ (CFCech R k W.fp).S n p ∧ kCX k n (sndL W p) (dnCech x) = 0 := by
  change dnCech x ∈ ((CFCech R k W.fp).inf (rCech R k W.sndHom).kerFam).S n p ↔ _
  exact Submodule.mem_inf.trans (and_congr Iff.rfl (LinearMap.mem_ker.trans (by rw [rCech_fL])))

/-- **Levelwise maps over `B` preserve the cross effects.** -/
theorem cfCech_mapL (k : ℕ) : ∀ {W W' : Ov q e₀} {p : SimplexCategoryᵒᵖ} (F : LevelHom W W' p)
    (n : ℕ) (x : ((RCech R k W).L.M n).obj p), x ∈ (CFCech R k W).S n p →
      kCX k n F x ∈ (CFCech R k W').S n p := by
  induction k with
  | zero => intro _ _ _ _ _ _ _; exact Submodule.mem_top
  | succ k ih =>
    intro W W' p F n x hx
    have hx' := (mem_CFCech_succ k W n p x).1 hx
    refine (mem_CFCech_succ k W' n p _).2 ⟨?_, ?_⟩
    · rw [dn_kCX]
      exact ih F.fp n _ hx'.1
    · rw [dn_kCX, kCX_comp, kCX_congr k n (F.fp.comp (sndL W' p)) ((sndL W p).comp F) rfl, ← kCX_comp, hx'.2,
        kCX_zero]

/-! ### The Čech nerve of `q` and the magic exact sequence -/

variable (q e₀) in
/-- `E` over `B` through `q`. -/
def Eov : Ov q e₀ := ⟨E, q, e₀, rfl⟩

/-- The first projection `E ×_B W ⟶ E` as a map over `B`. -/
def fstHom (W : Ov q e₀) : Ov.Hom W.fp (Eov q e₀) where
  h := FPfst W.p
  hp := FPfst_q W.p
  hb := rfl

/-- The first projection, levelwise. -/
abbrev fstL (W : Ov q e₀) (p : SimplexCategoryᵒᵖ) : LevelHom W.fp (Eov q e₀) p := (fstHom W).toL p

variable (R q e₀) in
/-- The face `d_0 : C^•(CechX (k+1) E) ⟶ C^•(CechX k E)`, deleting the innermost factor. -/
def d0Hom (k : ℕ) : PtLin.Hom (RCech R (k + 1) (Eov q e₀)) (RCech R k (Eov q e₀)) :=
  rCech R k (fstHom (Eov q e₀))

lemma d0Hom_fL (k n : ℕ) (p : SimplexCategoryᵒᵖ) (x : ((RCech R (k + 1) (Eov q e₀)).L.M n).obj p) :
    (d0Hom R q e₀ k).h.fL n p x = kCX k n (fstL (Eov q e₀) p) (dnCech x) :=
  rCech_fL k _ n p (dnCech x)

variable (R q e₀) in
/-- The resolution of `q`. -/
def resQ : PtLin.Hom (RCech R 0 (Eov q e₀)) (resPt (R := R) B (q.app _ e₀)) :=
  resHom (R := R) q rfl

variable (R q e₀) in
/-- `U'_0 = ker C^•(q)`. -/
def U'0 : (RCech R 0 (Eov q e₀)).SubFam := (resQ R q e₀).kerFam

variable (R q e₀) in
/-- `U'_{k+1} = U_{k+1} ∩ ker d_0`. -/
def U'succ (k : ℕ) : (RCech R (k + 1) (Eov q e₀)).SubFam :=
  (CFCech R (k + 1) (Eov q e₀)).inf (d0Hom R q e₀ k).kerFam

lemma mem_U'succ (k n : ℕ) (p : SimplexCategoryᵒᵖ) (x : ((RCech R (k + 1) (Eov q e₀)).L.M n).obj p) :
    x ∈ (U'succ R q e₀ k).S n p ↔ x ∈ (CFCech R (k + 1) (Eov q e₀)).S n p ∧
      kCX k n (fstL (Eov q e₀) p) (dnCech x) = 0 := by
  change x ∈ ((CFCech R (k + 1) (Eov q e₀)).inf (d0Hom R q e₀ k).kerFam).S n p ↔ _
  exact Submodule.mem_inf.trans (and_congr Iff.rfl (LinearMap.mem_ker.trans (by rw [d0Hom_fL])))

lemma mem_U'0 (n : ℕ) (p : SimplexCategoryᵒᵖ) (y : ((RCech R 0 (Eov q e₀)).L.M n).obj p) :
    y ∈ (U'0 R q e₀).S n p ↔ mapDomain (pwL (R := R) n p (q.app p)) y.1 = 0 := by
  change (resQ R q e₀).h.fL n p y = 0 ↔ _
  have h : ((resQ R q e₀).h.fL n p y).1 = mapDomain (pwL (R := R) n p (q.app p)) y.1 :=
    (resHom_fL (R := R) q rfl n p y).trans (by rw [pwL_app])
  constructor
  · intro h0
    rw [← h, h0]
    rfl
  · intro h0
    apply Subtype.ext
    rw [h, h0]
    rfl

/-- **`d_0` carries `U_1` into `U'_0`.** -/
theorem magic_mem_zero (n : ℕ) (p : SimplexCategoryᵒᵖ)
    (x : ((RCech R 1 (Eov q e₀)).L.M n).obj p) (hx : x ∈ (CFCech R 1 (Eov q e₀)).S n p) :
    (d0Hom R q e₀ 0).h.fL n p x ∈ (U'0 R q e₀).S n p := by
  have hx' : mapDomain (pwL (R := R) n p (CXL 0 (sndL (Eov q e₀) p)).f) (dnCech x).1 = 0 :=
    congrArg Subtype.val ((mem_CFCech_succ 0 (Eov q e₀) n p x).1 hx).2
  rw [mem_U'0, d0Hom_fL, kCX_val]
  have : q.app p ∘ (CXL 0 (fstL (Eov q e₀) p)).f = q.app p ∘ (CXL 0 (sndL (Eov q e₀) p)).f :=
    funext fun y => y.2
  have key : ∀ v : (pw (simplicialMonad R) n (CechX 0 (Eov q e₀).fp).V).obj p →₀ R,
      mapDomain (pwL (R := R) n p (CXL 0 (sndL (Eov q e₀) p)).f) v = 0 →
        mapDomain (pwL (R := R) n p (q.app p ∘ (CXL 0 (fstL (Eov q e₀) p)).f)) v = 0 := by
    intro v hv
    calc mapDomain (pwL (R := R) n p (q.app p ∘ (CXL 0 (fstL (Eov q e₀) p)).f)) v
        = mapDomain (pwL (R := R) n p (q.app p ∘ (CXL 0 (sndL (Eov q e₀) p)).f)) v := by
          rw [this]
      _ = mapDomain (pwL (R := R) n p (q.app p))
          (mapDomain (pwL (R := R) n p (CXL 0 (sndL (Eov q e₀) p)).f) v) :=
          (mapDomain_pwL_comp n p _ _ v).symm
      _ = 0 := (congrArg (mapDomain (pwL (R := R) n p (q.app p))) hv).trans mapDomain_zero
  exact (mapDomain_pwL_comp n p _ _ _).trans (key _ hx')

/-- **`d_0` carries `U_{k+2}` into `U'_{k+1}`.** -/
theorem magic_mem_succ (k n : ℕ) (p : SimplexCategoryᵒᵖ)
    (x : ((RCech R (k + 2) (Eov q e₀)).L.M n).obj p)
    (hx : x ∈ (CFCech R (k + 2) (Eov q e₀)).S n p) :
    (d0Hom R q e₀ (k + 1)).h.fL n p x ∈ (U'succ R q e₀ k).S n p := by
  have hx' := (mem_CFCech_succ (k + 1) (Eov q e₀) n p x).1 hx
  rw [mem_U'succ, d0Hom_fL]
  refine ⟨cfCech_mapL (k + 1) _ n _ hx'.1, ?_⟩
  have h2 : kCX k n (sndL (Eov q e₀) p).fp (dnCech (dnCech x)) = 0 := congrArg dnCech hx'.2
  rw [dn_kCX, kCX_comp, kCX_congr k n ((fstL (Eov q e₀) p).fp.comp (fstL (Eov q e₀) p))
    ((sndL (Eov q e₀) p).fp.comp (fstL (Eov q e₀) p)) rfl,
    ← kCX_comp, h2, kCX_zero]

variable {p : SimplexCategoryᵒᵖ} (σ : B.obj p → E.obj p) (hσ : ∀ b, q.app p (σ b) = b)

/-- The extra degeneracy `e ↦ (e, σ (q e))`. -/
def secL : LevelHom (Eov q e₀) (Eov q e₀).fp p where
  f e := ⟨(e, σ (q.app p e)), (hσ _).symm⟩
  hf _ := hσ _

include σ hσ in
/-- **`d_0 : U_1 ⟶ U'_0` is surjective in degree `p`.** -/
theorem magic_surj_zero (n : ℕ) (y : ((RCech R 0 (Eov q e₀)).L.M n).obj p)
    (hy : y ∈ (U'0 R q e₀).S n p) :
    ∃ x : ((RCech R 1 (Eov q e₀)).L.M n).obj p, x ∈ (CFCech R 1 (Eov q e₀)).S n p ∧
      (d0Hom R q e₀ 0).h.fL n p x = y := by
  have hy' := (mem_U'0 n p y).1 hy
  refine ⟨kCX 0 n (secL σ hσ) y, (mem_CFCech_succ 0 (Eov q e₀) n p _).2
    ⟨Submodule.mem_top, ?_⟩, ?_⟩
  · apply Subtype.ext
    change mapDomain (pwL n p (sndL (Eov q e₀) p).f) (mapDomain (pwL n p (secL σ hσ).f) y.1) = 0
    refine (mapDomain_pwL_comp n p _ _ _).trans ?_
    change mapDomain (pwL (R := R) n p (σ ∘ q.app p)) y.1 = 0
    exact (mapDomain_pwL_comp n p (q.app p) σ y.1).symm.trans
      ((congrArg (mapDomain (pwL (R := R) n p σ)) hy').trans mapDomain_zero)
  · refine (d0Hom_fL 0 n p _).trans ?_
    exact (kCX_comp 0 n (secL σ hσ) (fstL (Eov q e₀) p) y).trans
      ((kCX_congr 0 n ((secL σ hσ).comp (fstL (Eov q e₀) p)) (LevelHom.id _ p) rfl y).trans
        (kCX_id 0 n y))

include σ hσ in
/-- **`d_0 : U_{k+2} ⟶ U'_{k+1}` is surjective in degree `p`.** -/
theorem magic_surj_succ (k n : ℕ) (y : ((RCech R (k + 1) (Eov q e₀)).L.M n).obj p)
    (hy : y ∈ (U'succ R q e₀ k).S n p) :
    ∃ x : ((RCech R (k + 2) (Eov q e₀)).L.M n).obj p, x ∈ (CFCech R (k + 2) (Eov q e₀)).S n p ∧
      (d0Hom R q e₀ (k + 1)).h.fL n p x = y := by
  obtain ⟨hy1, hy2⟩ := (mem_U'succ k n p y).1 hy
  refine ⟨upCech (kCX (k + 1) n (secL σ hσ) y), (mem_CFCech_succ (k + 1) (Eov q e₀) n p _).2
    ⟨cfCech_mapL (k + 1) (secL σ hσ) n y hy1, ?_⟩, ?_⟩
  · rw [dn_up, kCX_comp]
    change kCX k n ((secL σ hσ).comp (sndL (Eov q e₀) p)).fp (dnCech y) = 0
    rw [kCX_congr k n ((secL σ hσ).comp (sndL (Eov q e₀) p)).fp
      ((fstL (Eov q e₀) p).comp (secL σ hσ)) (by
      funext z
      apply Subtype.ext
      refine Prod.ext rfl ?_
      change σ (q.app p z.1.2) = σ (q.app p z.1.1)
      rw [z.2]
      rfl), ← kCX_comp, hy2, kCX_zero]
  · rw [d0Hom_fL, dn_up, kCX_comp, kCX_congr (k + 1) n ((secL σ hσ).comp (fstL (Eov q e₀) p)) (LevelHom.id _ p) rfl,
      kCX_id]

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal
