module

public import StableAdams.AlgebraicTopology.SimplicialCategory.FreeResolution.Operators
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import StableAdams.AlgebraicTopology.SimplicialCategory.FreeResolution.NormalizedFreeComonad
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The normalized free resolution: simplicial object, augmentation and extra degeneracy

* `opMap θ : F^q C ⟶ F^p C` for every weakly increasing `θ : Fin p → Fin q` (augmented
  simplex category), `opMap_comp`, `opMap_id`;
* `resolution C : SimplicialObject Cat`, `[n] ↦ R_n C = F^{n+1} C`; its faces and degeneracies are
  the prescribed `F^i ε F^{n-i}` and `F^i δ F^{n-i}` (`resolution_δ_eq_dd`,
  `resolution_σ_eq_ss`);
* for objects `x y` of `C`, the augmented simplicial set `homAug C x y`:
  `R_• C(x, y) → c C(x, y)`, with augmentation the full evaluation `R_n C → C`;
* `extraDegeneracy C x y`: the extra degeneracy `t(w) = ⟨w⟩`, `t(a) = ⟨a⟩` in degree `-1`.
-/

open CategoryTheory Opposite Simplicial Finset

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.NormalizedFreeResolution.FreeRes

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.FreeCat StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.FreeCat StableAdams.GammaSpaceHomotopyTheory.NormalizedFreeResolution.FV

variable (X : Cat.{u, u})

/-! ### All weakly increasing maps act -/

/-- **`R(θ) : F^q C ⟶ F^p C`** for a weakly increasing `θ : Fin p → Fin q`. -/
noncomputable def opMap {p q : ℕ} (θ : Fin p → Fin q) : Fpow q X ⟶ Fpow p X :=
  RR X (fibV θ) ≫ eqToHom (congrArg (Fpow · X) (fsum_fibV θ))

lemma RR_congr {q : ℕ} {L L' : FV q} (e : L = L') {m : ℕ} (h : L.fsum = m) (h' : L'.fsum = m) :
    RR X L ≫ eqToHom (congrArg (Fpow · X) h) = RR X L' ≫ eqToHom (congrArg (Fpow · X) h') := by
  subst e; rfl

theorem opMap_comp {p q r : ℕ} (θ : Fin p → Fin q) {φ : Fin q → Fin r} (hφ : Monotone φ) :
    opMap X (φ ∘ θ) = opMap X φ ≫ opMap X θ := by
  unfold opMap
  rw [RR_congr X (fibV_comp θ hφ) (fsum_fibV _) ((fsum_comp _ _).trans ((fsum_cast _ _).trans (fsum_fibV θ)))]
  rw [show eqToHom (congrArg (Fpow · X)
      ((fsum_comp _ _).trans ((fsum_cast _ _).trans (fsum_fibV θ)))) =
      eqToHom (congrArg (Fpow · X) (fsum_comp (fibV φ) ((fibV θ).cast (fsum_fibV φ).symm))) ≫
        eqToHom (congrArg (Fpow · X) ((fsum_cast _ _).trans (fsum_fibV θ))) by
    rw [eqToHom_trans]]
  rw [← Category.assoc, RR_comp, RR_cast]
  simp only [Category.assoc, eqToHom_trans]

lemma cnt_id (n j : ℕ) (hj : j < n) : cnt (id : Fin n → Fin n) j = 1 := by
  rw [cnt, Finset.card_eq_one]
  exact ⟨⟨j, hj⟩, by ext i; simp [Fin.ext_iff]⟩

lemma fibV_id (n : ℕ) : fibV (id : Fin n → Fin n) = idV n := by
  rw [fibV, ← ofN_one]; exact ofN_congr n fun j hj => cnt_id n j hj

theorem opMap_id (n : ℕ) : opMap X (id : Fin n → Fin n) = 𝟙 _ := by
  unfold opMap
  rw [RR_congr X (fibV_id n) (fsum_fibV _) (fsum_idV n), RR_idV]

/-! ### The simplicial object `R_• C` -/

/-- **The normalized free resolution** `[n] ↦ R_n C = F^{n+1} C` as a simplicial object of `Cat`;
`θ : [m] → [n]` acts by `R(θ)`. -/
noncomputable def resolution : SimplicialObject Cat.{u, u} where
  obj K := Fpow (K.unop.len + 1) X
  map θ := opMap X θ.unop.toOrderHom
  map_id K := opMap_id X _
  map_comp f g := opMap_comp X g.unop.toOrderHom f.unop.toOrderHom.monotone

@[simp] lemma resolution_obj (n : ℕ) : (resolution X).obj (op ⦋n⦌) = Fpow (n + 1) X := rfl

/-- The augmentation `R_n C ⟶ C`: the action of the empty map `∅ → [n]`. -/
noncomputable def aug (n : ℕ) : Fpow (n + 1) X ⟶ Fpow 0 X :=
  opMap X (Fin.elim0 : Fin 0 → Fin (n + 1))

lemma aug_naturality {m n : ℕ} (θ : Fin (m + 1) → Fin (n + 1)) (hθ : Monotone θ) :
    opMap X θ ≫ aug X m = aug X n := by
  rw [aug, aug, ← opMap_comp X _ hθ]
  congr 1
  funext i; exact i.elim0

/-! ### Fibre vectors of the generators -/

/-- `θ⁺ : Fin (p+1) → Fin (q+1)`, `0 ↦ 0`, `i + 1 ↦ θ i + 1`. -/
def shiftMap {p q : ℕ} (θ : Fin p → Fin q) : Fin (p + 1) → Fin (q + 1) :=
  Fin.cases 0 fun i => (θ i).succ

lemma cnt_shiftMap_zero {p q : ℕ} (θ : Fin p → Fin q) : cnt (shiftMap θ) 0 = 1 := by
  simp only [cnt]; rw [Fin.card_filter_univ_succ]; simp [shiftMap]

lemma cnt_shiftMap_succ {p q : ℕ} (θ : Fin p → Fin q) (j : ℕ) :
    cnt (shiftMap θ) (j + 1) = cnt θ j := by
  simp only [cnt]; rw [Fin.card_filter_univ_succ]; simp [shiftMap]

lemma fibV_shiftMap {p q : ℕ} (θ : Fin p → Fin q) : fibV (shiftMap θ) = (fibV θ).cons 1 := by
  change (ofN q fun j => cnt (shiftMap θ) (j + 1)).cons (cnt (shiftMap θ) 0) =
    (ofN q (cnt θ)).cons 1
  rw [cnt_shiftMap_zero, ofN_congr q fun j _ => cnt_shiftMap_succ θ j]

lemma cnt_succ_zero {p q : ℕ} (θ : Fin p → Fin q) : cnt (Fin.succ ∘ θ) 0 = 0 := by
  simp [cnt]

lemma cnt_succ_succ {p q : ℕ} (θ : Fin p → Fin q) (j : ℕ) :
    cnt (Fin.succ ∘ θ) (j + 1) = cnt θ j := by
  simp [cnt]

lemma fibV_succ {p q : ℕ} (θ : Fin p → Fin q) :
    fibV (Fin.succ ∘ θ) = (fibV θ).cons 0 := by
  change (ofN q fun j => cnt (Fin.succ ∘ θ) (j + 1)).cons (cnt (Fin.succ ∘ θ) 0) =
    (ofN q (cnt θ)).cons 0
  rw [cnt_succ_zero, ofN_congr q fun j _ => cnt_succ_succ θ j]

lemma fibV_elim0 (q : ℕ) : fibV (Fin.elim0 : Fin 0 → Fin q) = ofN q fun _ => 0 :=
  ofN_congr q fun _ _ => by simp [cnt]

lemma δ_succ_toOrderHom {n : ℕ} (i : Fin (n + 2)) :
    ⇑(SimplexCategory.δ i.succ).toOrderHom = shiftMap (SimplexCategory.δ i).toOrderHom := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · exact Fin.succ_succAbove_zero i
  · exact Fin.succ_succAbove_succ i k

lemma σ_succ_toOrderHom {n : ℕ} (i : Fin (n + 1)) :
    ⇑(SimplexCategory.σ i.succ).toOrderHom = shiftMap (SimplexCategory.σ i).toOrderHom := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · change Fin.predAbove i.succ 0 = 0
    simp [Fin.predAbove]
  · exact Fin.succ_predAbove_succ i k

lemma δ_zero_toOrderHom (n : ℕ) :
    ⇑(SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom = Fin.succ ∘ (id : Fin (n + 1) → _) := by
  funext j; exact congrFun Fin.succAbove_zero j

lemma δ_one_toOrderHom :
    ⇑(SimplexCategory.δ (1 : Fin 2)).toOrderHom = shiftMap (Fin.elim0 : Fin 0 → Fin 1) := by
  funext j
  refine Fin.cases ?_ (fun k => k.elim0) j
  rfl

/-! ### Computing `R(θ)` on arrows -/

lemma mk_opMap {p q : ℕ} (θ : Fin p → Fin q) (L : FV q) (hfib : fibV θ = L) {a b : Fpow q X}
    (g : a ⟶ b) : mk X ((opMap X θ).toFunctor.map g) = mk X ((RR X L).toFunctor.map g) := by
  unfold opMap
  rw [mk_comp_map, mk_eqToHom_map (fsum_fibV _)]
  subst hfib; rfl

lemma mk_opMap_bpow {p q : ℕ} (θ : Fin p → Fin (q + 1)) (k : ℕ) (L : FV q)
    (hfib : fibV θ = L.cons k) {a b : Fpow q X} (g : a ⟶ b) :
    mk X ((opMap X θ).toFunctor.map (bpow X 1 g)) = mk X (bpow X k ((RR X L).toFunctor.map g)) := by
  rw [mk_opMap X θ _ hfib]
  change mk X ((liftUp X k (RR X L)).toFunctor.map (bpow X 1 g)) = _
  rw [liftUp_map_bracket]
  rfl

lemma mk_RR_idV (n : ℕ) {a b : Fpow n X} (g : a ⟶ b) :
    mk X ((RR X (idV n)).toFunctor.map g) = mk X g := by
  have := congrArg (fun G => mk X (G.toFunctor.map g)) (RR_idV X n)
  beta_reduce at this
  rwa [mk_comp_map, mk_eqToHom_map (fsum_idV _), Cat.Hom.id_map] at this

/-! ### The augmented hom simplicial sets `R_• C(x, y) → c C(x, y)` -/

/-- Arrows of `F^n C` from `x` to `y` (endpoints read in `C`). -/
def HomAt (n : ℕ) (x y : X) : Type u :=
  {f : Σ a b : Fpow n X, a ⟶ b // toX X f.1 = x ∧ toX X f.2.1 = y}

variable {X}

/-- An endpoint-preserving functor acts on `HomAt`. -/
def homMap {n m : ℕ} {x y : X} (G : Fpow n X ⟶ Fpow m X)
    (hG : ∀ a, toX X (G.toFunctor.obj a) = toX X a) : HomAt X n x y → HomAt X m x y :=
  fun f => ⟨⟨_, _, G.toFunctor.map f.1.2.2⟩, (hG _).trans f.2.1, (hG _).trans f.2.2⟩

lemma homMap_congr {n m : ℕ} {x y : X} {G G' : Fpow n X ⟶ Fpow m X} (e : G = G')
    (hG : ∀ a, toX X (G.toFunctor.obj a) = toX X a)
    (hG' : ∀ a, toX X (G'.toFunctor.obj a) = toX X a) :
    homMap (x := x) (y := y) G hG = homMap G' hG' := by
  subst e; rfl

lemma homMap_ext {n : ℕ} {x y : X} {f f' : HomAt X n x y}
    (h : mk X f.1.2.2 = mk X f'.1.2.2) : f = f' := by
  apply Subtype.ext
  obtain ⟨-, h⟩ := Sigma.mk.inj_iff.1 h
  exact eq_of_heq h

variable (X)

lemma toX_opMap_obj {p q : ℕ} (θ : Fin p → Fin q) (a : Fpow q X) :
    toX X ((opMap X θ).toFunctor.obj a) = toX X a :=
  (toX_eqToHom_obj (fsum_fibV θ) _).trans (toX_RR_obj X _ a)

/-- **The hom simplicial set** `R_• C(x, y)`. -/
noncomputable def homSSet (x y : X) : SimplicialObject (Type u) where
  obj K := HomAt X (K.unop.len + 1) x y
  map θ := ↾(homMap ((resolution X).map θ) (toX_opMap_obj X _))
  map_id K := congrArg TypeCat.ofHom
    ((homMap_congr ((resolution X).map_id K) _ (fun _ => rfl)).trans rfl)
  map_comp f g := congrArg TypeCat.ofHom ((homMap_congr ((resolution X).map_comp f g) _
    (fun a => (toX_opMap_obj X _ _).trans (toX_opMap_obj X _ a))).trans rfl)

/-- **The augmented hom simplicial set** `R_• C(x, y) → c C(x, y)`. -/
noncomputable def homAug (x y : X) : SimplicialObject.Augmented (Type u) where
  left := homSSet X x y
  right := HomAt X 0 x y
  hom :=
    { app K := ↾(homMap (aug X K.unop.len) (toX_opMap_obj X _))
      naturality K K' θ := by
        ext f
        apply homMap_ext
        change mk X ((aug X K'.unop.len).toFunctor.map
            ((opMap X θ.unop.toOrderHom).toFunctor.map f.1.2.2)) =
          mk X ((aug X K.unop.len).toFunctor.map f.1.2.2)
        rw [← mk_comp_map, aug_naturality X _ θ.unop.toOrderHom.monotone] }

/-- The normalized singleton on `HomAt`. -/
noncomputable def brk {n : ℕ} {x y : X} (f : HomAt X n x y) : HomAt X (n + 1) x y :=
  ⟨⟨_, _, bpow X 1 f.1.2.2⟩, f.2.1, f.2.2⟩

lemma homSSet_map_val {x y : X} {K K' : SimplexCategoryᵒᵖ} (θ : K ⟶ K')
    (f : (homSSet X x y).obj K) :
    (((homSSet X x y).map θ) f).1 =
      ⟨_, _, (opMap X θ.unop.toOrderHom).toFunctor.map f.1.2.2⟩ := rfl

lemma brk_val {n : ℕ} {x y : X} (f : HomAt X n x y) :
    (brk X f).1 = ⟨_, _, bpow X 1 f.1.2.2⟩ := rfl

/-- The action of `R(θ)` on `HomAt`. -/
noncomputable def hmap {p q : ℕ} {x y : X} (θ : Fin p → Fin q) (f : HomAt X q x y) :
    HomAt X p x y :=
  homMap (opMap X θ) (toX_opMap_obj X θ) f

lemma mk_hmap_brk {p q : ℕ} {x y : X} (θ : Fin p → Fin (q + 1)) (f : HomAt X q x y) :
    mk X (hmap X θ (brk X f)).1.2.2 = mk X ((opMap X θ).toFunctor.map (bpow X 1 f.1.2.2)) := rfl

lemma mk_brk_hmap {p q : ℕ} {x y : X} (θ : Fin p → Fin q) (f : HomAt X q x y) :
    mk X (brk X (hmap X θ f)).1.2.2 = mk X (bpow X 1 ((opMap X θ).toFunctor.map f.1.2.2)) := rfl

lemma homSSet_map_apply {x y : X} {K K' : SimplexCategoryᵒᵖ} (θ : K ⟶ K')
    (f : (homSSet X x y).obj K) : (homSSet X x y).map θ f = hmap X θ.unop.toOrderHom f := rfl

lemma hmap_shift_brk {p q : ℕ} {x y : X} (θ : Fin p → Fin q) (f : HomAt X q x y) :
    hmap X (shiftMap θ) (brk X f) = brk X (hmap X θ f) := by
  apply homMap_ext
  rw [mk_hmap_brk, mk_brk_hmap, mk_opMap_bpow X _ 1 _ (fibV_shiftMap _)]
  exact mk_bpow (mk_opMap X _ _ rfl _).symm 1

lemma brk_δ_succ (x y : X) (n : ℕ) (i : Fin (n + 2)) (f : HomAt X (n + 1 + 1) x y) :
    (homSSet X x y).δ i.succ (brk X f) = brk X ((homSSet X x y).δ i f) := by
  have h := hmap_shift_brk X (SimplexCategory.δ i).toOrderHom f
  rw [← δ_succ_toOrderHom] at h
  exact h

lemma hmap_σ_succ_brk {x y : X} (n : ℕ) (i : Fin (n + 1)) (f : HomAt X (n + 1) x y) :
    hmap X (SimplexCategory.σ i.succ).toOrderHom (brk X f) =
      brk X (hmap X (SimplexCategory.σ i).toOrderHom f) := by
  rw [σ_succ_toOrderHom]
  exact hmap_shift_brk X _ f

set_option maxHeartbeats 1000000 in
lemma brk_σ_succ (x y : X) (n : ℕ) (i : Fin (n + 1)) (f : HomAt X (n + 1) x y) :
    (homSSet X x y).σ i.succ (brk X f) = brk X ((homSSet X x y).σ i f) :=
  hmap_σ_succ_brk X n i f

/-- **The extra degeneracy** `t(w) = ⟨w⟩` of `R_• C(x, y) → c C(x, y)`, including
`t(a) = ⟨a⟩` in augmented degree `-1`. -/
noncomputable def extraDegeneracy (x y : X) : (homAug X x y).ExtraDegeneracy where
  s' := ↾(brk X (n := 0))
  s n := ↾(brk X (n := n + 1))
  s'_comp_ε := by
    ext f
    apply homMap_ext
    change mk X ((opMap X (Fin.elim0 : Fin 0 → Fin 1)).toFunctor.map (bpow X 1 f.1.2.2)) = _
    rw [mk_opMap_bpow X _ 0 FV.nil (fibV_elim0 1)]
    rfl
  s₀_comp_δ₁ := by
    ext f
    apply homMap_ext
    change mk X ((opMap X (SimplexCategory.δ (1 : Fin 2)).toOrderHom).toFunctor.map
      (bpow X 1 f.1.2.2)) = mk X (bpow X 1 ((opMap X (Fin.elim0 : Fin 0 → Fin 1)).toFunctor.map
        f.1.2.2))
    rw [δ_one_toOrderHom, mk_opMap_bpow X _ 1 _ (fibV_shiftMap _)]
    exact mk_bpow (mk_opMap X _ _ rfl _).symm 1
  s_comp_δ₀ n := by
    ext f
    apply homMap_ext
    change mk X ((opMap X (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom).toFunctor.map
      (bpow X 1 f.1.2.2)) = mk X f.1.2.2
    rw [δ_zero_toOrderHom, mk_opMap_bpow X _ 0 _ ((fibV_succ _).trans (by rw [fibV_id]))]
    exact mk_RR_idV X _ _
  s_comp_δ n i := ConcreteCategory.hom_ext _ _ (brk_δ_succ X x y n i)
  s_comp_σ n i := ConcreteCategory.hom_ext _ _ (brk_σ_succ X x y n i)

/-! ### The faces and degeneracies are `F^i ε F^{n-i}` and `F^i δ F^{n-i}` -/

lemma FCatMap_map_gen {t s : ℕ} (G : Fpow t X ⟶ Fpow s X) {a b : Fpow t X} (e : NonIdHom a b) :
    (FCatMap G).toFunctor.map (gen X e) = bpow X 1 (G.toFunctor.map e.val) :=
  FMap_of G.toFunctor (x := nObj a) (y := nObj b) e

lemma epsCat_map_gen {t : ℕ} {a b : Fpow t X} (e : NonIdHom a b) :
    (epsCat (Fpow t X)).toFunctor.map (gen X e) = e.val :=
  eps_of (C := Fpow t X) (x := nObj a) (y := nObj b) e

lemma deltaCat_map_gen {t : ℕ} {a b : Fpow t X} (e : NonIdHom a b) :
    (deltaCat (Fpow t X)).toFunctor.map (gen X e) = bpow X 1 (gen X e) :=
  delta_of (C := Fpow t X) (x := nObj a) (y := nObj b) e

lemma opMap_shiftMap {p q : ℕ} (θ : Fin p → Fin q) :
    opMap X (shiftMap θ) = FCatMap (opMap X θ) := by
  apply hom_ext_paths
  · intro a
    exact (toX_opMap_obj X _ a).trans (toX_opMap_obj X θ (unObj a)).symm
  · intro a b e
    rw [mk_opMap X _ _ (fibV_shiftMap θ), FCatMap_map_gen]
    change mk X ((liftUp X 1 (RR X (fibV θ))).toFunctor.map (gen X e)) = _
    rw [liftUp_map_gen]
    exact (mk_bpow (mk_opMap X θ _ rfl e.val).symm 1)

lemma opMap_succ {p q : ℕ} (θ : Fin p → Fin q) :
    opMap X (Fin.succ ∘ θ) = epsCat (Fpow q X) ≫ opMap X θ := by
  apply hom_ext_paths
  · intro a
    exact (toX_opMap_obj X _ a).trans (toX_opMap_obj X θ (unObj a)).symm
  · intro a b e
    have e2 : mk X ((epsCat (Fpow q X) ≫ opMap X θ).toFunctor.map (gen X e)) =
        mk X ((opMap X θ).toFunctor.map e.val) := by
      rw [← epsCat_map_gen X e]; rfl
    rw [e2, mk_opMap X _ _ (fibV_succ θ)]
    change mk X ((liftUp X 0 (RR X (fibV θ))).toFunctor.map (gen X e)) = _
    rw [liftUp_map_gen]
    exact (mk_opMap X θ _ rfl e.val).symm

/-- `0, 1 ↦ 0`, `k + 1 ↦ k`: the degeneracy `σ 0`. -/
def dupMap (n : ℕ) : Fin (n + 2) → Fin (n + 1) := Fin.cases 0 id

lemma fibV_dupMap (n : ℕ) : fibV (dupMap n) = (idV n).cons 2 := by
  change (ofN n fun j => cnt (dupMap n) (j + 1)).cons (cnt (dupMap n) 0) = (idV n).cons 2
  have hs : ∀ k : Fin (n + 1), dupMap n k.succ = k := fun k => Fin.cases_succ _
  have h0 : cnt (dupMap n) 0 = 2 := by
    simp only [cnt]; rw [Fin.card_filter_univ_succ]
    split_ifs with h
    · simp only [hs]
      rw [Finset.card_eq_one.2 ⟨0, Finset.ext fun i => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => Fin.ext h, fun h => by rw [h]; rfl⟩⟩]
    · exact absurd rfl h
  have h1 : ∀ j < n, cnt (dupMap n) (j + 1) = 1 := fun j hj => by
    simp only [cnt]; rw [Fin.card_filter_univ_succ]
    split_ifs with h
    · exact absurd h (by change ¬ (0 = j + 1); omega)
    · simp only [hs]
      rw [Finset.card_eq_one]
      exact ⟨⟨j + 1, by omega⟩, Finset.ext fun i => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => Fin.ext h, fun h => by rw [h]⟩⟩
  rw [h0, ofN_congr n h1, ofN_one]

lemma opMap_dupMap (n : ℕ) : opMap X (dupMap n) = deltaCat (Fpow n X) := by
  apply hom_ext_paths
  · intro a
    exact toX_opMap_obj X _ a
  · intro a b e
    rw [mk_opMap X _ _ (fibV_dupMap n), deltaCat_map_gen]
    change mk X ((liftUp X 2 (RR X (idV n))).toFunctor.map (gen X e)) = _
    rw [liftUp_map_gen]
    refine (mk_bpow (mk_RR_idV X n e.val) 2).trans ?_
    change mk X (bpow X 1 (bpow X 1 e.val)) = _
    rw [bpow_one_of_not e.val e.prop]
    rfl

lemma δ_zero_toOrderHom' (n : ℕ) :
    ⇑(SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom = Fin.succ ∘ (id : Fin (n + 1) → _) :=
  δ_zero_toOrderHom n

lemma σ_zero_toOrderHom (n : ℕ) :
    ⇑(SimplexCategory.σ (0 : Fin (n + 1))).toOrderHom = dupMap n := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [SimplexCategory.σ, dupMap, Fin.predAbove]
  · change Fin.predAbove 0 k.succ = k
    simp

lemma opMap_elim0_one : opMap X (Fin.elim0 : Fin 0 → Fin 1) = epsCat X := by
  have h1 : (Fin.elim0 : Fin 0 → Fin 1) = Fin.succ ∘ (id : Fin 0 → Fin 0) :=
    funext fun i => i.elim0
  rw [h1, opMap_succ, opMap_id, Category.comp_id]
  rfl

/-- **The faces of `R_• C` are the prescribed `d_i = F^i ε F^{n-i}`.** -/
theorem resolution_δ_eq_dd : ∀ (n : ℕ) (i : Fin (n + 2)),
    (resolution X).δ i = dd (n + 1) i.val X
  | n, ⟨0, _⟩ => by
    change opMap X (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom = _
    rw [δ_zero_toOrderHom', opMap_succ, opMap_id, Category.comp_id, dd_zero]
  | 0, ⟨1, _⟩ => by
    change opMap X (SimplexCategory.δ (1 : Fin 2)).toOrderHom = _
    rw [δ_one_toOrderHom, opMap_shiftMap, opMap_elim0_one]; rfl
  | m + 1, ⟨j + 1, hj⟩ => by
    have hi : (⟨j + 1, hj⟩ : Fin (m + 3)) = (⟨j, by omega⟩ : Fin (m + 2)).succ := rfl
    rw [hi]
    change opMap X (SimplexCategory.δ (⟨j, by omega⟩ : Fin (m + 2)).succ).toOrderHom = _
    rw [δ_succ_toOrderHom, opMap_shiftMap]
    have ih := resolution_δ_eq_dd m ⟨j, by omega⟩
    change opMap X (SimplexCategory.δ (⟨j, by omega⟩ : Fin (m + 2))).toOrderHom = _ at ih
    rw [ih]; rfl
  | 0, ⟨j + 2, hj⟩ => by omega

/-- **The degeneracies of `R_• C` are the prescribed `s_i = F^i δ F^{n-i}`.** -/
theorem resolution_σ_eq_ss : ∀ (n : ℕ) (i : Fin (n + 1)),
    (resolution X).σ i = ss n i.val X
  | n, ⟨0, _⟩ => by
    change opMap X (SimplexCategory.σ (0 : Fin (n + 1))).toOrderHom = _
    rw [σ_zero_toOrderHom, opMap_dupMap, ss_zero]
  | m + 1, ⟨j + 1, hj⟩ => by
    have hi : (⟨j + 1, hj⟩ : Fin (m + 2)) = (⟨j, by omega⟩ : Fin (m + 1)).succ := rfl
    rw [hi]
    change opMap X (SimplexCategory.σ (⟨j, by omega⟩ : Fin (m + 1)).succ).toOrderHom = _
    rw [σ_succ_toOrderHom, opMap_shiftMap]
    have ih := resolution_σ_eq_ss m ⟨j, by omega⟩
    change opMap X (SimplexCategory.σ (⟨j, by omega⟩ : Fin (m + 1))).toOrderHom = _ at ih
    rw [ih]; rfl
  | 0, ⟨j + 1, hj⟩ => by omega

end StableAdams.GammaSpaceHomotopyTheory.NormalizedFreeResolution.FreeRes
