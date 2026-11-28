module

public import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.FullOfPrismHom
public import StableAdams.AlgebraicTopology.SimplicialSet.AnodyneExtensions.StaircaseFiltration
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Coherent full mapping spaces: mixed cube maps, canonical representatives

For a simplex `f` of `Map_{N_hc C}(x, y)` and a chain `w` of the prism, the cube map of `f(w)` on a
mixed interval `[a, b]` (bottom vertex `a`, top vertex `b`) is valued in `K = C(x, y)`. On a positive
face `t_c = 1` it is the interval starting at `c` when `c` is a bottom vertex and the interval ending
at `c` when `c` is a top vertex. Operators act by direct images of cubes. Each pair of normal flags
has a canonical cube representative.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace CoherentMapRes

universe v u

open SSet CubeNerve Binerve Pinched MappingSpace CoherentHorn

lemma assoc4_eqToHom {C : Type*} [Category C] {A B C' D E F G : C} (d : A ⟶ B) (F' : B ⟶ C') (e1 : C' = D)
    (e2 : D = E) (e3 : E = F) (e4 : F = G) (e5 : C' = G) :
    (((d ≫ F' ≫ eqToHom e1) ≫ eqToHom e2) ≫ eqToHom e3) ≫ eqToHom e4 = d ≫ F' ≫ eqToHom e5 := by
  subst e1 e2 e3 e4; simp

section Tab

variable {O : Type u} [EnrichedCategory SSet.{v} O] {x y : (hcNerve.{v, u} O) _⦋0⦌} {n : ℕ}
  (f : (FMap x y).obj (op ⦋n⦌))

lemma toData_f_congr {J : Type v} [LinearOrder J] {G G' : EnrichedFunctor SSet.{v} (SimplicialThickening J) O}
    (hG : G = G') (a b : SimplicialThickening J) (h : a.as ≤ b.as) :
    (toData J O G).f a b h = (toData J O G').f a b h ≫ eqToHom (by rw [hG]) := by
  subst hG; simp

/-- **The cube map of `f` on a mixed interval**, valued in `K = C(x, y)`. -/
noncomputable def Tab {q : ℕ} (w : ((Δ[n] : SSet.{max u v}) ⊗ Δ[1]).obj (op ⦋q⦌)) (a b : T.{v} q) (h : a.as ≤ b.as)
    (ha : (chainOf w a.as.down).2 = 0) (hb : (chainOf w b.as.down).2 = 1) : Cube (CubeNerve.Int a.as b.as) ⟶ KH x y :=
  (toData _ O (TF f w)).f a b h ≫ eqToHom (congrArg₂ (fun p q => EnrichedCategory.Hom (V := SSet.{v}) p q)
    (obz_bot ha) (obz_top hb))

/-- **Operators act on mixed cube maps by direct images.** -/
lemma Tab_dir {p q : ℕ} (θ : ⦋p⦌ ⟶ ⦋q⦌) (w : ((Δ[n] : SSet.{max u v}) ⊗ Δ[1]).obj (op ⦋q⦌)) (a b : T.{v} p)
    (h : a.as ≤ b.as) (ha : (chainOf w (θ.toOrderHom a.as.down)).2 = 0)
    (hb : (chainOf w (θ.toOrderHom b.as.down)).2 = 1) :
    Tab f (((Δ[n] : SSet.{max u v}) ⊗ Δ[1]).map θ.op w) a b h ha hb =
      dir θ.toOrderHom.uliftMap a b h ≫ Tab f w ⟨θ.toOrderHom.uliftMap a.as⟩ ⟨θ.toOrderHom.uliftMap b.as⟩
        (θ.toOrderHom.uliftMap.monotone h) ha hb := by
  have hnat : f.1.app _ (((Δ[n] : SSet.{max u v}) ⊗ Δ[1]).map θ.op w) = (hcNerve.{v, u} O).map θ.op (f.1.app _ w) :=
    NatTrans.naturality_apply f.1 θ.op w
  have h1 := toData_tr (f.1.app _ (((Δ[n] : SSet.{max u v}) ⊗ Δ[1]).map θ.op w)) _ (f_obj f _) a b h
  have h2 := toData_f_congr hnat a b h
  have h3 : (toData _ O ((hcNerve.{v, u} O).map θ.op (f.1.app _ w))).f a b h =
      dir θ.toOrderHom.uliftMap a b h ≫ (toData _ O (f.1.app _ w)).f _ _ (θ.toOrderHom.uliftMap.monotone h) :=
    toData_comp θ.toOrderHom.uliftMap (f.1.app _ w) a b h
  have h4 := toData_tr (f.1.app _ w) _ (f_obj f w) ⟨θ.toOrderHom.uliftMap a.as⟩ ⟨θ.toOrderHom.uliftMap b.as⟩
    (θ.toOrderHom.uliftMap.monotone h)
  have h4' := eq_comp_eqToHom_of _ _ _ h4.symm
  unfold Tab
  change (toData _ O (tr _ _ _)).f a b h ≫ _ = _
  rw [h1, h2, h3, h4']
  exact assoc4_eqToHom _ _ _ _ _ _ _

lemma glue_split' {J : Type v} [LinearOrder J] (a c b : J) (h₁ : a < c) (h₂ : c < b) {U : SimplexCategoryᵒᵖ}
    (X : (Cube (CubeNerve.Int a b)).obj U) (hX : cv X ⟨c, h₁, h₂⟩ = CubeNerve.cst 1 U) :
    (glue a c b).app U (((rdL a c b h₂).app U X, (rdR a c b h₁).app U X) :
      (Cube (CubeNerve.Int a c) ⊗ Cube (CubeNerve.Int c b) : SSet.{v}).obj U) = X :=
  glue_split a c b h₁ h₂ X hX

/-- **On a positive face at a bottom vertex `c`, the mixed cube map is the interval starting at `c`.** -/
lemma Tab_split_bot {q : ℕ} (w : ((Δ[n] : SSet.{max u v}) ⊗ Δ[1]).obj (op ⦋q⦌)) (a c b : T.{v} q)
    (h₁ : a.as < c.as) (h₂ : c.as < b.as) (ha : (chainOf w a.as.down).2 = 0) (hb : (chainOf w b.as.down).2 = 1)
    (hc : (chainOf w c.as.down).2 = 0) {U : SimplexCategoryᵒᵖ} (X : (Cube (CubeNerve.Int a.as b.as)).obj U)
    (hX : cv X ⟨c.as, h₁, h₂⟩ = CubeNerve.cst 1 U) :
    (Tab f w a b (h₁.le.trans h₂.le) ha hb).app U X = (Tab f w c b h₂.le hc hb).app U ((rdR a.as c.as b.as h₁).app U X) := by
  have hcomp : _ = _ ≫ eComp SSet.{v} (obz x y (chainOf w) a) (obz x y (chainOf w) c) (obz x y (chainOf w) b) :=
    (toData _ O (TF f w)).comp a c b h₁ h₂
  rw [TF_id f w a c h₁.le (fun h => by rw [hc] at h; exact absurd h.2 (by decide))] at hcomp
  have h3 := hcomp.trans (unit_tensor_comp ((obz_bot ha).trans (obz_bot hc).symm)
    ((toData _ O (TF f w)).f c b h₂.le))
  have h4 : glue a.as c.as b.as ≫ Tab f w a b (h₁.le.trans h₂.le) ha hb = snd _ _ ≫ Tab f w c b h₂.le hc hb := by
    unfold Tab
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ eqToHom _) h3).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (eqToHom_trans _ _))))
  have := congrArg (fun F => F.app U (((rdL a.as c.as b.as h₂).app U X, (rdR a.as c.as b.as h₁).app U X) :
    (Cube (CubeNerve.Int a.as c.as) ⊗ Cube (CubeNerve.Int c.as b.as) : SSet.{v}).obj U)) h4
  have e := glue_split' a.as c.as b.as h₁ h₂ X hX
  calc (Tab f w a b (h₁.le.trans h₂.le) ha hb).app U X = (Tab f w a b (h₁.le.trans h₂.le) ha hb).app U
        ((glue a.as c.as b.as).app U (((rdL a.as c.as b.as h₂).app U X, (rdR a.as c.as b.as h₁).app U X) :
          (Cube (CubeNerve.Int a.as c.as) ⊗ Cube (CubeNerve.Int c.as b.as) : SSet.{v}).obj U)) := by rw [e]
    _ = _ := this

/-- **On a positive face at a top vertex `c`, the mixed cube map is the interval ending at `c`.** -/
lemma Tab_split_top {q : ℕ} (w : ((Δ[n] : SSet.{max u v}) ⊗ Δ[1]).obj (op ⦋q⦌)) (a c b : T.{v} q)
    (h₁ : a.as < c.as) (h₂ : c.as < b.as) (ha : (chainOf w a.as.down).2 = 0) (hb : (chainOf w b.as.down).2 = 1)
    (hc : (chainOf w c.as.down).2 = 1) {U : SimplexCategoryᵒᵖ} (X : (Cube (CubeNerve.Int a.as b.as)).obj U)
    (hX : cv X ⟨c.as, h₁, h₂⟩ = CubeNerve.cst 1 U) :
    (Tab f w a b (h₁.le.trans h₂.le) ha hb).app U X = (Tab f w a c h₁.le ha hc).app U ((rdL a.as c.as b.as h₂).app U X) := by
  have hcomp : _ = _ ≫ eComp SSet.{v} (obz x y (chainOf w) a) (obz x y (chainOf w) c) (obz x y (chainOf w) b) :=
    (toData _ O (TF f w)).comp a c b h₁ h₂
  rw [TF_id f w c b h₂.le (fun h => by rw [hc] at h; exact absurd h.1 (by decide))] at hcomp
  have h3 := hcomp.trans (tensor_unit_comp ((obz_top hc).trans (obz_top hb).symm)
    ((toData _ O (TF f w)).f a c h₁.le))
  have h4 : glue a.as c.as b.as ≫ Tab f w a b (h₁.le.trans h₂.le) ha hb = fst _ _ ≫ Tab f w a c h₁.le ha hc := by
    unfold Tab
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ eqToHom _) h3).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (eqToHom_trans _ _))))
  have := congrArg (fun F => F.app U (((rdL a.as c.as b.as h₂).app U X, (rdR a.as c.as b.as h₁).app U X) :
    (Cube (CubeNerve.Int a.as c.as) ⊗ Cube (CubeNerve.Int c.as b.as) : SSet.{v}).obj U)) h4
  have e := glue_split' a.as c.as b.as h₁ h₂ X hX
  calc (Tab f w a b (h₁.le.trans h₂.le) ha hb).app U X = (Tab f w a b (h₁.le.trans h₂.le) ha hb).app U
        ((glue a.as c.as b.as).app U (((rdL a.as c.as b.as h₂).app U X, (rdR a.as c.as b.as h₁).app U X) :
          (Cube (CubeNerve.Int a.as c.as) ⊗ Cube (CubeNerve.Int c.as b.as) : SSet.{v}).obj U)) := by rw [e]
    _ = _ := this

end Tab

/-! ### Canonical representatives of flag pairs -/

section Canon

variable {n q : ℕ} (z : Fin (q + 1) →o Fin (n + 1) × Fin 2) (a b : T.{v} q)

open scoped Classical in
/-- **The canonical cube point of a flag pair**: a bottom coordinate is one where its label lies in the
positive flag, a top coordinate where its label lies in the negative flag. -/
noncomputable def canon {U : SimplexCategoryᵒᵖ} (w : WPU.{v} n U.unop.len) : (Cube (CubeNerve.Int a.as b.as)).obj U :=
  mkC fun s => imk.{v} ⟨fun t => if (z s.1.down).2 = 0 then (if ULift.up (z s.1.down).1 ∈ w.P.B t then 1 else 0)
      else (if OrderDual.toDual (ULift.up.{v} (z s.1.down).1) ∈ w.N.B t then 1 else 0), fun t t' h => by
    dsimp only
    by_cases hz : (z s.1.down).2 = 0
    · simp only [ite_eq_left hz]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (w.P.mono h h1) h2
      · exact Fin.zero_le _
      · exact le_rfl
    · simp only [ite_eq_right hz]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (w.N.mono h h1) h2
      · exact Fin.zero_le _
      · exact le_rfl⟩

variable {z a b}

lemma ival_canon {U : SimplexCategoryᵒᵖ} (w : WPU.{v} n U.unop.len) (s : CubeNerve.Int a.as b.as)
    (t : Fin (U.unop.len + 1)) :
    ival (cv (canon z a b w) s) t = 1 ↔ ((z s.1.down).2 = 0 ∧ ULift.up (z s.1.down).1 ∈ w.P.B t) ∨
      ((z s.1.down).2 = 1 ∧ OrderDual.toDual (ULift.up.{v} (z s.1.down).1) ∈ w.N.B t) := by
  classical
  unfold canon
  rw [ival_imk]
  change (if (z s.1.down).2 = 0 then (if ULift.up (z s.1.down).1 ∈ w.P.B t then (1 : Fin 2) else 0)
      else (if OrderDual.toDual (ULift.up.{v} (z s.1.down).1) ∈ w.N.B t then 1 else 0)) = 1 ↔ _
  rcases snd_eq_zero_or_one (z s.1.down).2 with h | h
  · rw [ite_eq_left h]
    split_ifs with h1
    · exact ⟨fun _ => Or.inl ⟨h, h1⟩, fun _ => rfl⟩
    · refine ⟨fun e => absurd e (by decide), ?_⟩
      rintro (⟨-, h2⟩ | ⟨h2, -⟩)
      · exact absurd h2 h1
      · rw [h] at h2; exact absurd h2 (by decide)
  · rw [ite_eq_right (by rw [h]; decide)]
    split_ifs with h1
    · exact ⟨fun _ => Or.inr ⟨h, h1⟩, fun _ => rfl⟩
    · refine ⟨fun e => absurd e (by decide), ?_⟩
      rintro (⟨h2, -⟩ | ⟨-, h2⟩)
      · rw [h] at h2; exact absurd h2 (by decide)
      · exact absurd h2 h1

/-- **Faces of canonical points**: along an injective `θ`, the direct image of the canonical point of
`z ∘ θ` is the canonical point of `z`, provided the latter vanishes off the image. -/
lemma dir_canon {p : ℕ} (θ : ⦋p⦌ ⟶ ⦋q⦌) (hθ : Function.Injective θ.toOrderHom) (a b : T.{v} p) (h : a.as ≤ b.as)
    {U : SimplexCategoryᵒᵖ} (w : WPU.{v} n U.unop.len)
    (hvan : ∀ w' : CubeNerve.Int (θ.toOrderHom.uliftMap a.as) (θ.toOrderHom.uliftMap b.as),
      (∀ s : ULift.{v} (Fin (p + 1)), θ.toOrderHom.uliftMap s ≠ w'.1) →
        ∀ t, ¬ ival (cv (canon z ⟨θ.toOrderHom.uliftMap a.as⟩ ⟨θ.toOrderHom.uliftMap b.as⟩ w) w') t = 1) :
    (dir θ.toOrderHom.uliftMap a b h).app U (canon (z.comp θ.toOrderHom) a b w) =
      canon z ⟨θ.toOrderHom.uliftMap a.as⟩ ⟨θ.toOrderHom.uliftMap b.as⟩ w := by
  set φ : ULift.{v} (Fin (p + 1)) →o ULift.{v} (Fin (q + 1)) := θ.toOrderHom.uliftMap
  have hφ : Function.Injective φ := fun s s' e => ULift.ext (hθ (congrArg ULift.down e))
  funext w'
  apply ival_ext
  intro t
  by_cases hw : ∃ s : CubeNerve.Int a.as b.as, φ s.1 = w'.1
  · obtain ⟨s, hs⟩ := hw
    change ival (cv ((dir φ a b h).app U (canon (z.comp θ.toOrderHom) a b w)) w') t = 1 ↔
      ival (cv (canon z ⟨φ a.as⟩ ⟨φ b.as⟩ w) w') t = 1
    rw [dir_val_of_injective φ hφ a b h _ s w' hs, ival_canon, ival_canon]
    have e : z (θ.toOrderHom s.1.down) = z w'.1.down := by
      change z (φ s.1).down = _; rw [hs]
    change ((z (θ.toOrderHom s.1.down)).2 = 0 ∧ ULift.up (z (θ.toOrderHom s.1.down)).1 ∈ w.P.B t) ∨
      ((z (θ.toOrderHom s.1.down)).2 = 1 ∧ OrderDual.toDual (ULift.up.{v} (z (θ.toOrderHom s.1.down)).1) ∈ w.N.B t) ↔ _
    rw [e]
  · have hns : ∀ s : ULift.{v} (Fin (p + 1)), φ s ≠ w'.1 := by
      intro s hs
      have hsm : StrictMono φ := φ.monotone.strictMono_of_injective hφ
      have h1 : a.as < s := hsm.lt_iff_lt.1 (hs ▸ w'.2.1)
      have h2 : s < b.as := hsm.lt_iff_lt.1 (hs ▸ w'.2.2)
      exact hw ⟨⟨s, h1, h2⟩, hs⟩
    change ival (cv ((dir φ a b h).app U (canon (z.comp θ.toOrderHom) a b w)) w') t = 1 ↔
      ival (cv (canon z ⟨φ a.as⟩ ⟨φ b.as⟩ w) w') t = 1
    rw [dir_val_notMem φ a b h _ w' hns]
    exact ⟨fun e => absurd (show (0 : Fin 2) = 1 from e) (by decide), fun e => absurd e (hvan w' hns t)⟩

end Canon

/-! ### Staircases -/

section Stairs

variable {n : ℕ}

/-- **The staircase chain** `(0,0), …, (k,0), (k,1), …, (n,1)`. -/
noncomputable abbrev zk (k : Fin (n + 1)) : Fin (n + 2) →o Fin (n + 1) × Fin 2 := (Staircase.chain k).toOrderHom

lemma zk_fst_of_le (k : Fin (n + 1)) (s : Fin (n + 2)) (h : s.val ≤ k.val) : ((zk k s).1).val = s.val := by
  change ((Staircase.chainFun k s).1).val = s.val
  rw [Staircase.chainFun_of_le _ _ h]

lemma zk_snd_of_le (k : Fin (n + 1)) (s : Fin (n + 2)) (h : s.val ≤ k.val) : (zk k s).2 = 0 := by
  change (Staircase.chainFun k s).2 = 0
  rw [Staircase.chainFun_of_le _ _ h]

lemma zk_fst_of_lt (k : Fin (n + 1)) (s : Fin (n + 2)) (h : k.val < s.val) : ((zk k s).1).val = s.val - 1 := by
  change ((Staircase.chainFun k s).1).val = s.val - 1
  rw [Staircase.chainFun_of_lt _ _ h]

lemma zk_snd_of_lt (k : Fin (n + 1)) (s : Fin (n + 2)) (h : k.val < s.val) : (zk k s).2 = 1 := by
  change (Staircase.chainFun k s).2 = 1
  rw [Staircase.chainFun_of_lt _ _ h]

lemma zk_strictMono (k : Fin (n + 1)) : StrictMono (zk k) := (Staircase.chain k).strictMono

/-- The prism simplex of the staircase `P_k`. -/
noncomputable abbrev wk.{r} (k : Fin (n + 1)) : ((Δ[n] : SSet.{r}) ⊗ Δ[1]).obj (op ⦋n + 1⦌) :=
  prodStdSimplex.objEquiv.symm (zk k)

lemma zk_zero (k : Fin (n + 1)) : (zk k 0).2 = 0 := zk_snd_of_le k 0 (Nat.zero_le _)

lemma zk_last (k : Fin (n + 1)) : (zk k (Fin.last (n + 1))).2 = 1 := zk_snd_of_lt k _ (by simp; omega)

/-- **The piece `max B_q ≤ k ≤ min T_q`.** -/
def InPiece (k : Fin (n + 1)) {q : ℕ} (w : WPU.{v} n q) : Prop :=
  (∀ l ∈ w.P.B (Fin.last q), l.down ≤ k) ∧ (∀ l ∈ w.N.B (Fin.last q), k ≤ (OrderDual.ofDual l).down)

/-- **The flag pair of the canonical point of a pair in the piece `k`** is the pair. -/
lemma Mz_canon (k : Fin (n + 1)) {U : SimplexCategoryᵒᵖ} (w : WPU.{v} n U.unop.len) (hw : InPiece k w) :
    (Mz (zk k) ⟨p0.{v}⟩ ⟨pL.{v}⟩ (zk_zero k) (zk_last k)).app U (canon (zk k) ⟨p0⟩ ⟨pL⟩ w) = w := by
  set X := canon (zk k) ⟨p0.{v}⟩ ⟨pL.{v}⟩ w
  apply WPU.ext'
  · change fflag (botS (zk k) ⟨p0⟩ ⟨pL⟩ X) (botS_mono X) (botS_ne X 0) = w.P
    have hset : botS (zk k) ⟨p0.{v}⟩ ⟨pL.{v}⟩ X = fun t => insert ⊥ (w.P.B t) := by
      funext t
      ext l
      rw [mem_botS, Finset.mem_insert]
      have hb0 : (ULift.up (zk k (0 : Fin (n + 2))).1 : Lb.{v} n) = ⊥ :=
        ULift.ext (Fin.ext (zk_fst_of_le k 0 (Nat.zero_le _)))
      constructor
      · rintro (rfl | ⟨s, hs, h1, rfl⟩)
        · exact Or.inl hb0
        · rcases (ival_canon w s t).1 h1 with ⟨-, h2⟩ | ⟨h2, -⟩
          · exact Or.inr h2
          · rw [hs] at h2; exact absurd h2 (by decide)
      · rintro (rfl | hl)
        · exact Or.inl hb0.symm
        · by_cases hl0 : l = ⊥
          · exact Or.inl (hl0.trans hb0.symm)
          · have hle : l.down.val ≤ k.val := hw.1 l (w.P.mono (Fin.le_last _) hl)
            have hpos : 0 < l.down.val := by
              rcases Nat.eq_zero_or_pos l.down.val with h | h
              · exact absurd (ULift.ext (Fin.ext h)) hl0
              · exact h
            have hk := k.2
            let s : CubeNerve.Int (⟨p0.{v}⟩ : T.{v} (n + 1)).as (⟨pL.{v}⟩ : T.{v} (n + 1)).as :=
              ⟨ULift.up ⟨l.down.val, by omega⟩, by change (0 : Fin (n + 2)) < _; rw [Fin.lt_def]; simpa using hpos,
                by change (⟨l.down.val, _⟩ : Fin (n + 2)) < Fin.last (n + 1); rw [Fin.lt_def]; simp; omega⟩
            have hlab : (ULift.up (zk k s.1.down).1 : Lb.{v} n) = l :=
              ULift.ext (Fin.ext (zk_fst_of_le k _ hle))
            have hbot : (zk k s.1.down).2 = 0 := zk_snd_of_le k _ hle
            exact Or.inr ⟨s, hbot, (ival_canon w s t).2 (Or.inl ⟨hbot, hlab ▸ hl⟩), hlab⟩
    rw [fflag_congr hset (botS_mono X) (botS_ne X 0) (fun t t' h => Finset.insert_subset_insert _ (w.P.mono h))
      (Finset.insert_nonempty _ _)]
    refine Eq.trans ?_ (fflag_self w.P)
    exact (fflag_eq_of_sub _ _ w.P.mono (w.P.nonempty 0) _ _ (fun t => Finset.subset_insert _ _) w.P.r (w.P.r_mem 0)
      (fun t l hl hn => by
        rcases Finset.mem_insert.1 hl with rfl | hl
        · exact bot_le
        · exact absurd hl hn)).symm
  · change fflag (topS (zk k) ⟨p0⟩ ⟨pL⟩ X) (topS_mono X) (topS_ne X 0) = w.N
    have htop : (OrderDual.toDual (ULift.up (zk k (Fin.last (n + 1))).1) : (Lb.{v} n)ᵒᵈ) =
        OrderDual.toDual (ULift.up (Fin.last n)) :=
      congrArg _ (ULift.ext (Fin.ext (by rw [zk_fst_of_lt k _ (by simp; omega)]; simp)))
    have hset : topS (zk k) ⟨p0.{v}⟩ ⟨pL.{v}⟩ X = fun t => insert (OrderDual.toDual (ULift.up (Fin.last n))) (w.N.B t) := by
      funext t
      ext l
      rw [mem_topS, Finset.mem_insert]
      constructor
      · rintro (rfl | ⟨s, hs, h1, rfl⟩)
        · exact Or.inl htop
        · rcases (ival_canon w s t).1 h1 with ⟨h2, -⟩ | ⟨-, h2⟩
          · rw [hs] at h2; exact absurd h2 (by decide)
          · exact Or.inr h2
      · rintro (rfl | hl)
        · exact Or.inl htop.symm
        · by_cases hln : (OrderDual.ofDual l).down = Fin.last n
          · left
            refine Eq.trans ?_ htop.symm
            change OrderDual.toDual (OrderDual.ofDual l) = OrderDual.toDual (ULift.up (Fin.last n))
            rw [← hln]
          · have hge : k.val ≤ (OrderDual.ofDual l).down.val := hw.2 l (w.N.mono (Fin.le_last _) hl)
            have hlt : (OrderDual.ofDual l).down.val < n := by
              have := (OrderDual.ofDual l).down.2
              rcases Nat.lt_or_ge (OrderDual.ofDual l).down.val n with h | h
              · exact h
              · exact absurd (Fin.ext (by simp; omega)) hln
            let s : CubeNerve.Int (⟨p0.{v}⟩ : T.{v} (n + 1)).as (⟨pL.{v}⟩ : T.{v} (n + 1)).as :=
              ⟨ULift.up ⟨(OrderDual.ofDual l).down.val + 1, by omega⟩,
                by change (0 : Fin (n + 2)) < _; rw [Fin.lt_def]; simp,
                by change (⟨_, _⟩ : Fin (n + 2)) < Fin.last (n + 1); rw [Fin.lt_def]; simp; omega⟩
            have hks : k.val < s.1.down.val := by change k.val < (OrderDual.ofDual l).down.val + 1; omega
            have hlab : (OrderDual.toDual (ULift.up (zk k s.1.down).1) : (Lb.{v} n)ᵒᵈ) = l := by
              change OrderDual.toDual (ULift.up (zk k s.1.down).1) = OrderDual.toDual (OrderDual.ofDual l)
              congr 1
              apply ULift.ext; apply Fin.ext
              rw [zk_fst_of_lt k _ hks]
              change (OrderDual.ofDual l).down.val + 1 - 1 = _
              omega
            have htp : (zk k s.1.down).2 = 1 := zk_snd_of_lt k _ hks
            exact Or.inr ⟨s, htp, (ival_canon w s t).2 (Or.inr ⟨htp, hlab ▸ hl⟩), hlab⟩
    rw [fflag_congr hset (topS_mono X) (topS_ne X 0) (fun t t' h => Finset.insert_subset_insert _ (w.N.mono h))
      (Finset.insert_nonempty _ _)]
    refine Eq.trans ?_ (fflag_self w.N)
    exact (fflag_eq_of_sub _ _ w.N.mono (w.N.nonempty 0) _ _ (fun t => Finset.subset_insert _ _) w.N.r (w.N.r_mem 0)
      (fun t l hl hn => by
        rcases Finset.mem_insert.1 hl with rfl | hl
        · change OrderDual.ofDual w.N.r ≤ ULift.up (Fin.last n)
          exact Fin.le_last _
        · exact absurd hl hn)).symm

end Stairs

/-! ### Mixed cube maps depend only on the flag pair -/

section Invariance

variable {O : Type u} [EnrichedCategory SSet.{v} O] {x y : (hcNerve.{v, u} O) _⦋0⦌} {n : ℕ}
  (f : (FMap x y).obj (op ⦋n⦌))

lemma Tab_agree_bot {q : ℕ} (w : ((Δ[n] : SSet.{max u v}) ⊗ Δ[1]).obj (op ⦋q⦌)) (a b : T.{v} q) (h : a.as ≤ b.as)
    (ha : (chainOf w a.as.down).2 = 0) (hb : (chainOf w b.as.down).2 = 1) (c : CubeNerve.Int a.as b.as)
    (hc : (chainOf w c.1.down).2 = 0) {U : SimplexCategoryᵒᵖ} (X X' : (Cube (CubeNerve.Int a.as b.as)).obj U)
    (hX : cv X c = CubeNerve.cst 1 U) (hX' : cv X' c = CubeNerve.cst 1 U)
    (hag : ∀ s : CubeNerve.Int a.as b.as, c.1 < s.1 → cv X s = cv X' s) :
    (Tab f w a b h ha hb).app U X = (Tab f w a b h ha hb).app U X' := by
  rw [Tab_split_bot f w a ⟨c.1⟩ b c.2.1 c.2.2 ha hb hc X hX, Tab_split_bot f w a ⟨c.1⟩ b c.2.1 c.2.2 ha hb hc X' hX']
  congr 1
  funext s
  exact hag ⟨s.1, c.2.1.trans s.2.1, s.2.2⟩ s.2.1

lemma Tab_agree_top {q : ℕ} (w : ((Δ[n] : SSet.{max u v}) ⊗ Δ[1]).obj (op ⦋q⦌)) (a b : T.{v} q) (h : a.as ≤ b.as)
    (ha : (chainOf w a.as.down).2 = 0) (hb : (chainOf w b.as.down).2 = 1) (c : CubeNerve.Int a.as b.as)
    (hc : (chainOf w c.1.down).2 = 1) {U : SimplexCategoryᵒᵖ} (X X' : (Cube (CubeNerve.Int a.as b.as)).obj U)
    (hX : cv X c = CubeNerve.cst 1 U) (hX' : cv X' c = CubeNerve.cst 1 U)
    (hag : ∀ s : CubeNerve.Int a.as b.as, s.1 < c.1 → cv X s = cv X' s) :
    (Tab f w a b h ha hb).app U X = (Tab f w a b h ha hb).app U X' := by
  rw [Tab_split_top f w a ⟨c.1⟩ b c.2.1 c.2.2 ha hb hc X hX, Tab_split_top f w a ⟨c.1⟩ b c.2.1 c.2.2 ha hb hc X' hX']
  congr 1
  funext s
  exact hag ⟨s.1, s.2.1, s.2.2.trans c.2.2⟩ s.2.2

variable {q : ℕ} (w : ((Δ[n] : SSet.{max u v}) ⊗ Δ[1]).obj (op ⦋q⦌))

omit f in
lemma fst_lt_of_snd_eq {z : Fin (q + 1) →o Fin (n + 1) × Fin 2} (hz : StrictMono z) {s s' : Fin (q + 1)} (h : s < s')
    (he : (z s).2 = (z s').2) : (z s).1 < (z s').1 := by
  have := hz h
  rcases Prod.lt_iff.1 this with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact h1
  · rw [he] at h2; exact absurd h2 (lt_irrefl _)

omit f in
lemma eq_of_snd_fst_eq {z : Fin (q + 1) →o Fin (n + 1) × Fin 2} (hz : StrictMono z) {s s' : Fin (q + 1)}
    (h2 : (z s).2 = (z s').2) (h1 : (z s).1 = (z s').1) : s = s' :=
  hz.injective (Prod.ext h1 h2)

/-- **A mixed cube map of a strictly monotone chain factors through the flag pair**: its value at a
cube point equals its value at the canonical point of the flag pair. -/
lemma Tab_canon (hz : StrictMono (chainOf w)) (a b : T.{v} q) (h : a.as ≤ b.as) (ha : (chainOf w a.as.down).2 = 0)
    (hb : (chainOf w b.as.down).2 = 1) {U : SimplexCategoryᵒᵖ} (X : (Cube (CubeNerve.Int a.as b.as)).obj U) :
    (Tab f w a b h ha hb).app U X = (Tab f w a b h ha hb).app U (canon (chainOf w) a b ((Mz (chainOf w) a b ha hb).app U X)) := by
  classical
  set z := chainOf w
  set M : WPU.{v} n U.unop.len := (Mz z a b ha hb).app U X
  set Y : (Cube (CubeNerve.Int a.as b.as)).obj U := mkC fun s => if (z s.1.down).2 = 0 then cv (canon z a b M) s else cv X s
  have hYb : ∀ s : CubeNerve.Int a.as b.as, (z s.1.down).2 = 0 → cv Y s = cv (canon z a b M) s := fun s hs => ite_eq_left hs
  have hYt : ∀ s : CubeNerve.Int a.as b.as, (z s.1.down).2 = 1 → cv Y s = cv X s := fun s hs =>
    ite_eq_right (by rw [hs]; decide)
  have hP : ∀ t l, l ∈ M.P.B t ↔ l ∈ botS z a b X t ∧ (botS z a b X 0).max' (botS_ne X 0) ≤ l := fun t l =>
    mem_fflag (hS := botS_mono X) (hne := botS_ne X 0)
  have hN : ∀ t l, l ∈ M.N.B t ↔ l ∈ topS z a b X t ∧ (topS z a b X 0).max' (topS_ne X 0) ≤ l := fun t l =>
    mem_fflag (hS := topS_mono X) (hne := topS_ne X 0)
  -- bottom coordinates above the bottom renormalization agree
  have FB : ∀ s : CubeNerve.Int a.as b.as, (z s.1.down).2 = 0 →
      (botS z a b X 0).max' (botS_ne X 0) < ULift.up (z s.1.down).1 → cv (canon z a b M) s = cv X s := by
    intro s hs hr
    apply ival_ext
    intro t
    rw [ival_canon]
    constructor
    · rintro (⟨-, h1⟩ | ⟨h1, -⟩)
      · rcases mem_botS.1 ((hP t _).1 h1).1 with h2 | ⟨s', hs', h3, h4⟩
        · exfalso
          have := fst_lt_of_snd_eq hz (show a.as.down < s.1.down from s.2.1) (ha.trans hs.symm)
          exact absurd (congrArg ULift.down h2) (ne_of_gt this)
        · have e := eq_of_snd_fst_eq hz (hs'.trans hs.symm) (congrArg ULift.down h4)
          have : s' = s := Subtype.ext (ULift.ext e)
          rw [← this]; exact h3
      · rw [hs] at h1; exact absurd h1 (by decide)
    · intro h1
      exact Or.inl ⟨hs, (hP t _).2 ⟨mem_botS.2 (Or.inr ⟨s, hs, h1, rfl⟩), hr.le⟩⟩
  -- top coordinates below the top renormalization agree
  have FT : ∀ s : CubeNerve.Int a.as b.as, (z s.1.down).2 = 1 →
      (topS z a b X 0).max' (topS_ne X 0) < OrderDual.toDual (ULift.up.{v} (z s.1.down).1) → cv (canon z a b M) s = cv X s := by
    intro s hs hr
    apply ival_ext
    intro t
    rw [ival_canon]
    constructor
    · rintro (⟨h1, -⟩ | ⟨-, h1⟩)
      · rw [hs] at h1; exact absurd h1 (by decide)
      · rcases mem_topS.1 ((hN t _).1 h1).1 with h2 | ⟨s', hs', h3, h4⟩
        · exfalso
          have := fst_lt_of_snd_eq hz (show s.1.down < b.as.down from s.2.2) (hs.trans hb.symm)
          exact absurd (congrArg ULift.down (OrderDual.toDual.injective h2)) (ne_of_lt this)
        · have e := eq_of_snd_fst_eq hz (hs'.trans hs.symm) (congrArg ULift.down (OrderDual.toDual.injective h4))
          have : s' = s := Subtype.ext (ULift.ext e)
          rw [← this]; exact h3
    · intro h1
      exact Or.inr ⟨hs, (hN t _).2 ⟨mem_topS.2 (Or.inr ⟨s, hs, h1, rfl⟩), hr.le⟩⟩
  -- step 1: replace the bottom coordinates
  have step1 : (Tab f w a b h ha hb).app U X = (Tab f w a b h ha hb).app U Y := by
    rcases (mem_botS (z := z)).1 (Finset.max'_mem (botS z a b X 0) (botS_ne X 0)) with hr | ⟨c, hc, h1, hr⟩
    · congr 1
      funext s
      change cv X s = cv Y s
      rcases snd_eq_zero_or_one (z s.1.down).2 with hs | hs
      · rw [hYb s hs, FB s hs (by
          rw [hr]
          exact fst_lt_of_snd_eq hz (show a.as.down < s.1.down from s.2.1) (ha.trans hs.symm))]
      · rw [hYt s hs]
    · have hXc : cv X c = CubeNerve.cst 1 U := isOne_eq_cst ((isOne_iff _).2 h1)
      have hYc : cv Y c = CubeNerve.cst 1 U := by
        rw [hYb c hc]
        refine isOne_eq_cst ((isOne_iff _).2 ((ival_canon M c 0).2 (Or.inl ⟨hc, ?_⟩)))
        exact (hP 0 _).2 ⟨by rw [hr]; exact Finset.max'_mem _ _, by rw [hr]⟩
      refine Tab_agree_bot f w a b h ha hb c hc X Y hXc hYc fun s hcs => ?_
      rcases snd_eq_zero_or_one (z s.1.down).2 with hs | hs
      · rw [hYb s hs, FB s hs (by
          rw [← hr]
          exact fst_lt_of_snd_eq hz (show c.1.down < s.1.down from hcs) (hc.trans hs.symm))]
      · rw [hYt s hs]
  -- step 2: replace the top coordinates
  have step2 : (Tab f w a b h ha hb).app U Y = (Tab f w a b h ha hb).app U (canon z a b M) := by
    rcases (mem_topS (z := z)).1 (Finset.max'_mem (topS z a b X 0) (topS_ne X 0)) with hr | ⟨c, hc, h1, hr⟩
    · congr 1
      funext s
      change cv Y s = cv (canon z a b M) s
      rcases snd_eq_zero_or_one (z s.1.down).2 with hs | hs
      · rw [hYb s hs]
      · rw [hYt s hs, FT s hs (by
          rw [hr]
          exact OrderDual.toDual_lt_toDual.2 (fst_lt_of_snd_eq hz (show s.1.down < b.as.down from s.2.2)
            (hs.trans hb.symm)))]
    · have hXc : cv X c = CubeNerve.cst 1 U := isOne_eq_cst ((isOne_iff _).2 h1)
      have hYc : cv Y c = CubeNerve.cst 1 U := by rw [hYt c hc]; exact hXc
      have hCc : cv (canon z a b M) c = CubeNerve.cst 1 U := by
        refine isOne_eq_cst ((isOne_iff _).2 ((ival_canon M c 0).2 (Or.inr ⟨hc, ?_⟩)))
        exact (hN 0 _).2 ⟨by rw [hr]; exact Finset.max'_mem _ _, by rw [hr]⟩
      refine Tab_agree_top f w a b h ha hb c hc Y _ hYc hCc fun s hsc => ?_
      rcases snd_eq_zero_or_one (z s.1.down).2 with hs | hs
      · rw [hYb s hs]
      · rw [hYt s hs, FT s hs (by
          rw [← hr]
          exact OrderDual.toDual_lt_toDual.2 (fst_lt_of_snd_eq hz (show s.1.down < c.1.down from hsc)
            (hs.trans hc.symm)))]
  exact step1.trans step2

end Invariance

/-! ### Independence of the staircase -/

section KIndep

variable {O : Type u} [EnrichedCategory SSet.{v} O] {x y : (hcNerve.{v, u} O) _⦋0⦌} {n : ℕ}
  (f : (FMap x y).obj (op ⦋n⦌))

lemma p0_le_pL' : (⟨p0.{v} (n := n)⟩ : T.{v} (n + 1)).as ≤ (⟨pL.{v}⟩ : T.{v} (n + 1)).as := Fin.zero_le _

/-- **The top cube map of the staircase `P_k`.** -/
noncomputable abbrev TopK (k : Fin (n + 1)) : Cube (CubeNerve.Int (p0.{v} (n := n)) pL) ⟶ KH x y :=
  Tab f (wk.{max u v} k) ⟨p0⟩ ⟨pL⟩ p0_le_pL' (zk_zero k) (zk_last k)

/-- **Mixed cube maps at canonical points restrict along faces.** -/
lemma Tab_face {p q : ℕ} (w : ((Δ[n] : SSet.{max u v}) ⊗ Δ[1]).obj (op ⦋q⦌)) (θ : ⦋p⦌ ⟶ ⦋q⦌)
    (hθ : Function.Injective θ.toOrderHom) (a b : T.{v} p) (h : a.as ≤ b.as)
    (ha : (chainOf w (θ.toOrderHom a.as.down)).2 = 0) (hb : (chainOf w (θ.toOrderHom b.as.down)).2 = 1)
    {U : SimplexCategoryᵒᵖ} (w' : WPU.{v} n U.unop.len)
    (hvan : ∀ w'' : CubeNerve.Int (θ.toOrderHom.uliftMap a.as) (θ.toOrderHom.uliftMap b.as),
      (∀ s : ULift.{v} (Fin (p + 1)), θ.toOrderHom.uliftMap s ≠ w''.1) →
        ∀ t, ¬ ival (cv (canon (chainOf w) ⟨θ.toOrderHom.uliftMap a.as⟩ ⟨θ.toOrderHom.uliftMap b.as⟩ w') w'') t = 1) :
    (Tab f (((Δ[n] : SSet.{max u v}) ⊗ Δ[1]).map θ.op w) a b h ha hb).app U (canon ((chainOf w).comp θ.toOrderHom) a b w') =
      (Tab f w ⟨θ.toOrderHom.uliftMap a.as⟩ ⟨θ.toOrderHom.uliftMap b.as⟩ (θ.toOrderHom.uliftMap.monotone h) ha hb).app U
        (canon (chainOf w) ⟨θ.toOrderHom.uliftMap a.as⟩ ⟨θ.toOrderHom.uliftMap b.as⟩ w') := by
  rw [Tab_dir f θ w a b h ha hb]
  change (Tab f w _ _ _ ha hb).app U ((dir θ.toOrderHom.uliftMap a b h).app U _) = _
  rw [dir_canon θ hθ a b h w' hvan]

lemma Tab_canon_congr {q : ℕ} (w : ((Δ[n] : SSet.{max u v}) ⊗ Δ[1]).obj (op ⦋q⦌)) {a b a' b' : T.{v} q}
    (ea : a = a') (eb : b = b') (h : a.as ≤ b.as) (ha : (chainOf w a.as.down).2 = 0) (hb : (chainOf w b.as.down).2 = 1)
    (h' : a'.as ≤ b'.as) (ha' : (chainOf w a'.as.down).2 = 0) (hb' : (chainOf w b'.as.down).2 = 1)
    {U : SimplexCategoryᵒᵖ} (w' : WPU.{v} n U.unop.len) :
    (Tab f w a b h ha hb).app U (canon (chainOf w) a b w') = (Tab f w a' b' h' ha' hb').app U (canon (chainOf w) a' b' w') := by
  subst ea eb; rfl

lemma Tab_canon_congr_w {q : ℕ} {w w' : ((Δ[n] : SSet.{max u v}) ⊗ Δ[1]).obj (op ⦋q⦌)} (e : w = w') (a b : T.{v} q)
    (h : a.as ≤ b.as) (ha : (chainOf w a.as.down).2 = 0) (hb : (chainOf w b.as.down).2 = 1)
    (ha' : (chainOf w' a.as.down).2 = 0) (hb' : (chainOf w' b.as.down).2 = 1) {U : SimplexCategoryᵒᵖ}
    (m : WPU.{v} n U.unop.len) :
    (Tab f w a b h ha hb).app U (canon (chainOf w) a b m) = (Tab f w' a b h ha' hb').app U (canon (chainOf w') a b m) := by
  subst e; rfl

/-- The face `δ_{k+1}` common to the staircases `P_k` and `P_{k+1}`. -/
lemma zk_comp_δ (k : Fin (n + 1)) (hk : k.val + 1 ≤ n) :
    (zk k).comp (SimplexCategory.δ (⟨k.val + 1, by omega⟩ : Fin (n + 2))).toOrderHom =
      (zk ⟨k.val + 1, by omega⟩).comp (SimplexCategory.δ (⟨k.val + 1, by omega⟩ : Fin (n + 2))).toOrderHom := by
  refine OrderHom.ext _ _ (funext fun s => ?_)
  change zk k ((⟨k.val + 1, _⟩ : Fin (n + 2)).succAbove s) = zk ⟨k.val + 1, _⟩ ((⟨k.val + 1, _⟩ : Fin (n + 2)).succAbove s)
  by_cases hs : s.val ≤ k.val
  · have e : (⟨k.val + 1, by omega⟩ : Fin (n + 2)).succAbove s = s.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp; omega)
    rw [e]
    refine Prod.ext (Fin.ext ?_) ?_
    · rw [zk_fst_of_le _ _ (by simpa using hs), zk_fst_of_le _ _ (by simp; omega)]
    · rw [zk_snd_of_le _ _ (by simpa using hs), zk_snd_of_le _ _ (by simp; omega)]
  · have e : (⟨k.val + 1, by omega⟩ : Fin (n + 2)).succAbove s = s.succ :=
      Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp; omega)
    rw [e]
    refine Prod.ext (Fin.ext ?_) ?_
    · rw [zk_fst_of_lt _ _ (by simp; omega), zk_fst_of_lt _ _ (by simp; omega)]
    · rw [zk_snd_of_lt _ _ (by simp; omega), zk_snd_of_lt _ _ (by simp; omega)]

lemma not_mem_image_δ {j : Fin (n + 2)} (w' : ULift.{v} (Fin (n + 2)))
    (hw : ∀ s : ULift.{v} (Fin (n + 1)), (SimplexCategory.δ j).toOrderHom.uliftMap s ≠ w') : w'.down = j := by
  by_contra hne
  obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hne
  exact hw (ULift.up s) (ULift.ext hs)

/-- **Adjacent staircases agree on the common piece.** -/
lemma TopK_step (k : Fin (n + 1)) (hk : k.val + 1 ≤ n) {U : SimplexCategoryᵒᵖ} (w : WPU.{v} n U.unop.len)
    (h1 : InPiece k w) (h2 : InPiece ⟨k.val + 1, by omega⟩ w) :
    (TopK f k).app U (canon (zk k) ⟨p0⟩ ⟨pL⟩ w) =
      (TopK f ⟨k.val + 1, by omega⟩).app U (canon (zk ⟨k.val + 1, by omega⟩) ⟨p0⟩ ⟨pL⟩ w) := by
  set j : Fin (n + 2) := ⟨k.val + 1, by omega⟩ with hj
  set k1 : Fin (n + 1) := ⟨k.val + 1, by omega⟩ with hk1
  set δ := SimplexCategory.δ j
  have hδinj : Function.Injective δ.toOrderHom := Fin.succAbove_right_injective
  have hc := zk_comp_δ k hk
  have hw : ((Δ[n] : SSet.{max u v}) ⊗ Δ[1]).map δ.op (wk.{max u v} k) =
      ((Δ[n] : SSet.{max u v}) ⊗ Δ[1]).map δ.op (wk.{max u v} k1) :=
    prodStdSimplex.objEquiv.injective hc
  have h0' : (⟨ULift.up 0⟩ : T.{v} n).as ≤ (⟨ULift.up (Fin.last n)⟩ : T.{v} n).as := Fin.zero_le _
  have hj0 : (0 : Fin (n + 1)).castSucc < j := by rw [Fin.lt_def]; change 0 < k.val + 1; omega
  have hjL : j ≤ (Fin.last n).castSucc := by rw [Fin.le_def]; change k.val + 1 ≤ n; omega
  have e0 : (⟨δ.toOrderHom.uliftMap (ULift.up.{v} 0)⟩ : T.{v} (n + 1)) = ⟨p0⟩ := by
    apply congrArg; apply ULift.ext
    exact Fin.succAbove_of_castSucc_lt _ _ hj0
  have eL : (⟨δ.toOrderHom.uliftMap (ULift.up.{v} (Fin.last n))⟩ : T.{v} (n + 1)) = ⟨pL⟩ := by
    apply congrArg; apply ULift.ext
    change j.succAbove (Fin.last n) = Fin.last (n + 1)
    rw [Fin.succAbove_of_le_castSucc _ _ hjL]; rfl
  have ha0 : ∀ k' : Fin (n + 1), (zk k' (δ.toOrderHom 0)).2 = 0 := fun k' => by
    change (zk k' (j.succAbove 0)).2 = 0
    rw [Fin.succAbove_of_castSucc_lt _ _ hj0]; exact zk_zero k'
  have hbL : ∀ k' : Fin (n + 1), (zk k' (δ.toOrderHom (Fin.last n))).2 = 1 := fun k' => by
    change (zk k' (j.succAbove (Fin.last n))).2 = 1
    rw [Fin.succAbove_of_le_castSucc _ _ hjL]; exact zk_last k'
  -- the staircase `P_k` restricted to the face
  have hA : (TopK f k).app U (canon (zk k) ⟨p0⟩ ⟨pL⟩ w) =
      (Tab f (((Δ[n] : SSet.{max u v}) ⊗ Δ[1]).map δ.op (wk.{max u v} k)) ⟨ULift.up 0⟩ ⟨ULift.up (Fin.last n)⟩ h0'
        (ha0 k) (hbL k)).app U (canon ((zk k).comp δ.toOrderHom) ⟨ULift.up 0⟩ ⟨ULift.up (Fin.last n)⟩ w) := by
    refine (Tab_canon_congr f (wk.{max u v} k) e0.symm eL.symm p0_le_pL' (zk_zero k) (zk_last k)
      (δ.toOrderHom.uliftMap.monotone h0') (ha0 k) (hbL k) w).trans ?_
    refine (Tab_face f (wk.{max u v} k) δ hδinj _ _ h0' (ha0 k) (hbL k) w ?_).symm
    intro w'' hns t h3
    have hjw := not_mem_image_δ w''.1 hns
    have hlt : k.val < (w''.1.down).val := by rw [hjw]; change k.val < k.val + 1; omega
    rcases (ival_canon w w'' t).1 h3 with ⟨h4, -⟩ | ⟨-, h4⟩
    · change ((zk k) w''.1.down).2 = 0 at h4
      rw [zk_snd_of_lt k _ hlt] at h4; exact absurd h4 (by decide)
    · have := h2.2 _ (w.N.mono (Fin.le_last _) h4)
      change k.val + 1 ≤ ((zk k w''.1.down).1).val at this
      rw [zk_fst_of_lt k _ hlt, hjw] at this
      change k.val + 1 ≤ k.val + 1 - 1 at this
      omega
  -- the staircase `P_{k+1}` restricted to the face
  have hB : (TopK f k1).app U (canon (zk k1) ⟨p0⟩ ⟨pL⟩ w) =
      (Tab f (((Δ[n] : SSet.{max u v}) ⊗ Δ[1]).map δ.op (wk.{max u v} k1)) ⟨ULift.up 0⟩ ⟨ULift.up (Fin.last n)⟩ h0'
        (ha0 k1) (hbL k1)).app U (canon ((zk k1).comp δ.toOrderHom) ⟨ULift.up 0⟩ ⟨ULift.up (Fin.last n)⟩ w) := by
    refine (Tab_canon_congr f (wk.{max u v} k1) e0.symm eL.symm p0_le_pL' (zk_zero k1) (zk_last k1)
      (δ.toOrderHom.uliftMap.monotone h0') (ha0 k1) (hbL k1) w).trans ?_
    refine (Tab_face f (wk.{max u v} k1) δ hδinj _ _ h0' (ha0 k1) (hbL k1) w ?_).symm
    intro w'' hns t h3
    have hjw := not_mem_image_δ w''.1 hns
    have hle : (w''.1.down).val ≤ k1.val := by rw [hjw]
    rcases (ival_canon w w'' t).1 h3 with ⟨-, h4⟩ | ⟨h4, -⟩
    · have := h1.1 _ (w.P.mono (Fin.le_last _) h4)
      change ((zk k1 w''.1.down).1).val ≤ k.val at this
      rw [zk_fst_of_le k1 _ hle, hjw] at this
      change k.val + 1 ≤ k.val at this
      omega
    · change ((zk k1) w''.1.down).2 = 1 at h4
      rw [zk_snd_of_le k1 _ hle] at h4; exact absurd h4 (by decide)
  rw [hA, hB]
  exact Tab_canon_congr_w f hw _ _ h0' _ _ _ _ w

/-- **The value at a canonical point is independent of the admissible staircase.** -/
lemma TopK_indep {U : SimplexCategoryᵒᵖ} (w : WPU.{v} n U.unop.len) (k k' : Fin (n + 1)) (hkk : k ≤ k')
    (h1 : InPiece k w) (h2 : InPiece k' w) :
    (TopK f k).app U (canon (zk k) ⟨p0⟩ ⟨pL⟩ w) = (TopK f k').app U (canon (zk k') ⟨p0⟩ ⟨pL⟩ w) := by
  have main : ∀ d : ℕ, ∀ k' : Fin (n + 1), k'.val = k.val + d → InPiece k' w →
      (TopK f k).app U (canon (zk k) ⟨p0⟩ ⟨pL⟩ w) = (TopK f k').app U (canon (zk k') ⟨p0⟩ ⟨pL⟩ w) := by
    intro d
    induction d with
    | zero =>
      intro k' hd _
      obtain rfl : k' = k := Fin.ext (by omega)
      rfl
    | succ d ih =>
      intro k' hd h2
      have hk'' : k.val + d + 1 ≤ n := by have := k'.2; omega
      have hlt : k.val + d < n + 1 := by omega
      have hlt' : k.val + d + 1 < n + 1 := by omega
      have hmid : InPiece ⟨k.val + d, hlt⟩ w :=
        ⟨fun l hl => (h1.1 l hl).trans (show k.val ≤ k.val + d by omega),
          fun l hl => le_trans (show k.val + d ≤ k'.val by omega) (h2.2 l hl)⟩
      obtain rfl : k' = ⟨k.val + d + 1, hlt'⟩ := Fin.ext (by simp; omega)
      rw [ih ⟨k.val + d, hlt⟩ rfl hmid]
      exact TopK_step f ⟨k.val + d, hlt⟩ hk'' w hmid h2
  exact main (k'.val - k.val) k' (by have : k.val ≤ k'.val := hkk; omega) h2

end KIndep

end CoherentMapRes

end StableAdams.SectionedFibrationClassification
