module

public import StableAdams.AlgebraicTopology.SimplexCategory.Augmented.FiberVector
public import StableAdams.AlgebraicTopology.SimplicialCategory.FreeResolution.NormalizedFreeCategory
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow

@[expose] public section

/-!
# The normalized free resolution `R_• C` as an actual simplicial object

For a weakly increasing `θ : Fin p → Fin q` with fibre vector `(k₀, …, k_{q-1})`
(`FV.fibV`), the operator `R(θ) : F^q C ⟶ F^p C` is defined recursively on the outer level:
a generator `⟨g⟩` of `F(F^{q-1} C)` goes to the `k₀`-fold normalized singleton
`⟨⋯⟨R(θ') g⟩⋯⟩` (`bpow`), where `θ'` is the rest of `θ`; for `k₀ = 0` this is evaluation
`ε`, for `k₀ = 1` it is `F(R θ')`, for `k₀ = 2` it involves `δ` (`RR`, `liftUp`).
Composition of monotone maps corresponds to grouping of fibre vectors (`FV.fibV_comp`), and
`RR_comp`, `RR_idV` make `[n] ↦ F^{n+1} C` a simplicial object in `Cat` (`resolution`).
-/

open CategoryTheory Opposite

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.NormalizedFreeResolution.FreeRes

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.FreeCat StableAdams.GammaSpaceHomotopyTheory.NormalizedFreeResolution.FV

variable (X : Cat.{u, u})

/-! ### Objects -/

/-- The underlying object of `C` of an object of `F^n C`. -/
noncomputable def toX : {n : ℕ} → Fpow n X → X
  | 0, a => a
  | n + 1, a => toX (n := n) (unObj a)

/-- An object of `C` as an object of `F^n C`. -/
noncomputable def ofX : (n : ℕ) → X → Fpow n X
  | 0, x => x
  | n + 1, x => fObj (ofX n x)

lemma ofX_toX : ∀ {n : ℕ} (a : Fpow n X), ofX X n (toX X a) = a
  | 0, _ => rfl
  | n + 1, a => congrArg (fun b : Fpow n X => (fObj b : Fpow (n + 1) X)) (ofX_toX (n := n) a)

lemma toX_ofX : ∀ (n : ℕ) (x : X), toX X (ofX X n x) = x
  | 0, _ => rfl
  | n + 1, x => toX_ofX n x

lemma toX_injective {n : ℕ} {a b : Fpow n X} (h : toX X a = toX X b) : a = b := by
  rw [← ofX_toX X a, ← ofX_toX X b, h]

/-- `k` more levels: the same object of `F^{s+k} C`. -/
noncomputable def up : (k : ℕ) → {s : ℕ} → Fpow s X → Fpow (s + k) X
  | 0, _, a => a
  | k + 1, _, a => fObj (up k a)

lemma toX_up : ∀ (k : ℕ) {s : ℕ} (a : Fpow s X), toX X (up X k a) = toX X a
  | 0, _, _ => rfl
  | k + 1, _, a => toX_up k a

/-- The `k`-fold normalized singleton `⟨⋯⟨g⟩⋯⟩`. -/
noncomputable def bpow : (k : ℕ) → {s : ℕ} → {a b : Fpow s X} → (a ⟶ b) →
    (up X k a ⟶ up X k b)
  | 0, _, _, _, g => g
  | k + 1, _, _, _, g => bracket (bpow k g)

lemma bpow_id : ∀ (k : ℕ) {s : ℕ} (a : Fpow s X), bpow X k (𝟙 a) = 𝟙 _
  | 0, _, _ => rfl
  | k + 1, _, a => by
    change bracket (bpow X k (𝟙 a)) = _
    rw [bpow_id k a, bracket_id]; rfl

/-! ### Total arrows -/

/-- Arrows of all the `F^n C`, with their level and endpoints. -/
abbrev TArr := Σ n : ℕ, Σ a b : Fpow n X, a ⟶ b

/-- An arrow as a total arrow. -/
abbrev mk {n : ℕ} {a b : Fpow n X} (g : a ⟶ b) : TArr X := ⟨n, a, b, g⟩

variable {X}

lemma eq_of_mk_eq {n : ℕ} {a b a' b' : Fpow n X} {f : a ⟶ b} {g : a' ⟶ b'}
    (h : mk X f = mk X g) : ∃ (ha : a = a') (hb : b = b'), f = eqToHom ha ≫ g ≫ eqToHom hb.symm := by
  obtain ⟨-, h⟩ := Sigma.mk.inj_iff.1 h
  obtain ⟨ha, h⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h)
  subst ha
  obtain ⟨hb, h⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h)
  subst hb
  exact ⟨rfl, rfl, by simpa using eq_of_heq h⟩

lemma mk_bpow {n n' : ℕ} {a b : Fpow n X} {a' b' : Fpow n' X} {f : a ⟶ b} {f' : a' ⟶ b'}
    (h : mk X f = mk X f') (k : ℕ) : mk X (bpow X k f) = mk X (bpow X k f') := by
  cases h; rfl

lemma mk_comp_map {C : Cat.{u, u}} {n m : ℕ} (G : Fpow n X ⟶ C) (H : C ⟶ Fpow m X)
    {a b : Fpow n X} (f : a ⟶ b) :
    mk X ((G ≫ H).toFunctor.map f) = mk X (H.toFunctor.map (G.toFunctor.map f)) := rfl

lemma mk_eqToHom_map {n n' : ℕ} (h : n = n') {a b : Fpow n X} (f : a ⟶ b) :
    mk X ((eqToHom (congrArg (Fpow · X) h)).toFunctor.map f) = mk X f := by
  subst h; rfl

lemma toX_eqToHom_obj {n n' : ℕ} (h : n = n') (a : Fpow n X) :
    toX X ((eqToHom (congrArg (Fpow · X) h)).toFunctor.obj a) = toX X a := by
  subst h; rfl

lemma bpow_add : ∀ (k : ℕ) {s j : ℕ} {a b : Fpow s X} (g : a ⟶ b),
    mk X (bpow X k (bpow X j g)) = mk X (bpow X (j + k) g)
  | 0, _, _, _, _, _ => rfl
  | k + 1, _, _, _, _, g => mk_bpow (bpow_add k g) 1

variable (X) in
/-- A free generator `⟨e⟩` of `F(F^t C)`. -/
noncomputable def gen {t : ℕ} {a b : Fpow t X} (e : NonIdHom a b) : up X 1 a ⟶ up X 1 b :=
  (Paths.of (NonId (Fpow t X))).map (X := nObj a) (Y := nObj b) e

lemma bpow_one_of_not {t : ℕ} {a b : Fpow t X} (g : a ⟶ b) (hg : ¬ IsIdArrow g) :
    bpow X 1 g = gen X ⟨g, hg⟩ := bracket_of_not g hg

/-- Equality of functors out of a path category, tested on objects of `C` and on generators. -/
lemma hom_ext_paths {t m : ℕ} {G G' : Fpow (t + 1) X ⟶ Fpow m X}
    (hobj : ∀ a, toX X (G.toFunctor.obj a) = toX X (G'.toFunctor.obj a))
    (hmap : ∀ (a b : Fpow t X) (e : NonIdHom a b),
      mk X (G.toFunctor.map (gen X e)) = mk X (G'.toFunctor.map (gen X e))) : G = G' := by
  apply Cat.ext
  have h_obj : G.toFunctor.obj = G'.toFunctor.obj := funext fun a => toX_injective X (hobj a)
  exact Paths.ext_functor (V := NonId (Fpow t X)) h_obj fun a b e => by
    obtain ⟨_, _, h⟩ := eq_of_mk_eq (hmap a b e)
    exact h

variable (X)

/-! ### The operators `R(θ)` -/

/-- `⟨g⟩ ↦ ⟨⋯⟨G g⟩⋯⟩` (`k` brackets), as a functor `F(F^t C) ⥤ F^{s+k} C`. -/
noncomputable def liftUp (k : ℕ) {t s : ℕ} (G : Fpow t X ⟶ Fpow s X) :
    Fpow (t + 1) X ⟶ Fpow (s + k) X :=
  Functor.toCatHom (Paths.lift
    { obj := fun a => up X k (G.toFunctor.obj (unObj a))
      map := fun {_ _} g => bpow X k (G.toFunctor.map g.val) })

lemma liftUp_map_gen (k : ℕ) {t s : ℕ} (G : Fpow t X ⟶ Fpow s X) {a b : Fpow t X}
    (e : NonIdHom a b) :
    (liftUp X k G).toFunctor.map (gen X e) = bpow X k (G.toFunctor.map e.val) :=
  Paths.lift_toPath _ _

lemma liftUp_map_bracket (k : ℕ) {t s : ℕ} (G : Fpow t X ⟶ Fpow s X) {a b : Fpow t X}
    (g : a ⟶ b) :
    (liftUp X k G).toFunctor.map (bpow X 1 g) = bpow X k (G.toFunctor.map g) := by
  by_cases hg : IsIdArrow g
  · obtain hab := hg.eq
    subst hab
    rw [(isIdArrow_iff g).1 hg, bpow_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id, bpow_id]
    rfl
  · rw [bpow_one_of_not g hg, liftUp_map_gen]

lemma toX_liftUp_obj (k : ℕ) {t s : ℕ} (G : Fpow t X ⟶ Fpow s X)
    (hG : ∀ a, toX X (G.toFunctor.obj a) = toX X a) (a : Fpow (t + 1) X) :
    toX X ((liftUp X k G).toFunctor.obj a) = toX X a :=
  (toX_up X k _).trans (hG _)

/-- **`R(θ)`** for the monotone map with fibre vector `M`. -/
noncomputable def RR : {q : ℕ} → (M : FV q) → (Fpow q X ⟶ Fpow M.fsum X)
  | _, .nil => 𝟙 _
  | _, .cons k M => liftUp X k (RR M)

lemma toX_RR_obj : ∀ {q : ℕ} (M : FV q) (a : Fpow q X), toX X ((RR X M).toFunctor.obj a) = toX X a
  | _, .nil, _ => rfl
  | _, .cons k M, a => toX_liftUp_obj X k (RR X M) (toX_RR_obj M) a

/-- `R(θ)` on a `μ`-fold singleton: the first `μ` entries of the fibre vector are absorbed. -/
lemma RR_bpow : ∀ (μ : ℕ) {s : ℕ} (L : FV (s + μ)) {a b : Fpow s X} (h : a ⟶ b),
    mk X ((RR X L).toFunctor.map (bpow X μ h)) =
      mk X (bpow X (L.split μ).1.fsum ((RR X (L.split μ).2).toFunctor.map h))
  | 0, _, _, _, _, _ => rfl
  | μ + 1, _, .cons k L, a, b, h => by
    change mk X ((liftUp X k (RR X L)).toFunctor.map (bpow X 1 (bpow X μ h))) =
      mk X (bpow X ((L.split μ).1.fsum + k) ((RR X (L.split μ).2).toFunctor.map h))
    rw [liftUp_map_bracket]
    exact (mk_bpow (RR_bpow μ L h) k).trans (bpow_add k _)

/-- **Functoriality of `R`**: `R(φ ∘ θ) = R(θ) ∘ R(φ)`, in fibre-vector form. -/
theorem RR_comp : ∀ {r : ℕ} (M : FV r) (L : FV M.fsum),
    RR X (M.comp L) ≫ eqToHom (congrArg (Fpow · X) (fsum_comp M L)) = RR X M ≫ RR X L
  | _, .nil, .nil => by
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _; rfl
  | _, .cons μ M, L => by
    apply hom_ext_paths
    · intro a
      rw [Cat.Hom.comp_obj, Cat.Hom.comp_obj, toX_eqToHom_obj (fsum_comp _ _), toX_RR_obj,
        toX_RR_obj, toX_RR_obj]
    · intro a b e
      have ih := RR_comp M (L.split μ).2
      rw [mk_comp_map, mk_comp_map, mk_eqToHom_map (fsum_comp _ _)]
      change mk X ((liftUp X _ (RR X (M.comp (L.split μ).2))).toFunctor.map (gen X e)) =
        mk X ((RR X L).toFunctor.map ((liftUp X μ (RR X M)).toFunctor.map (gen X e)))
      rw [liftUp_map_gen, liftUp_map_gen]
      refine Eq.trans ?_ (RR_bpow X μ (s := M.fsum) L _).symm
      refine mk_bpow ?_ _
      have := congrArg (fun G => mk X (G.toFunctor.map e.val)) ih
      simp only [mk_comp_map] at this
      exact (mk_eqToHom_map (fsum_comp _ _) _).symm.trans this

/-- **Units**: `R(1) = 1`. -/
theorem RR_idV : ∀ n : ℕ, RR X (idV n) ≫ eqToHom (congrArg (Fpow · X) (fsum_idV n)) = 𝟙 _
  | 0 => by change 𝟙 _ ≫ 𝟙 _ = 𝟙 _; rfl
  | n + 1 => by
    apply hom_ext_paths
    · intro a
      rw [Cat.Hom.comp_obj, toX_eqToHom_obj (fsum_idV _), toX_RR_obj]; rfl
    · intro a b e
      rw [mk_comp_map, mk_eqToHom_map (fsum_idV _)]
      change mk X ((liftUp X 1 (RR X (idV n))).toFunctor.map (gen X e)) = mk X (gen X e)
      rw [liftUp_map_gen]
      have := congrArg (fun G => mk X (G.toFunctor.map e.val)) (RR_idV n)
      beta_reduce at this
      rw [mk_comp_map, mk_eqToHom_map (fsum_idV _), Cat.Hom.id_map] at this
      refine (mk_bpow this 1).trans ?_
      rw [bpow_one_of_not e.val e.prop]
      rfl

/-- Transport of fibre vectors along an equality of lengths. -/
lemma RR_cast {q q' : ℕ} (h : q = q') (L : FV q) :
    RR X (L.cast h) = eqToHom (congrArg (Fpow · X) h.symm) ≫ RR X L ≫
      eqToHom (congrArg (Fpow · X) (fsum_cast h L).symm) := by
  subst h; simp

end StableAdams.GammaSpaceHomotopyTheory.NormalizedFreeResolution.FreeRes
