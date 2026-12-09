module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.WordSplitting.PositionwiseFunctor
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Identity insertion and adjacent composition of hammock columns

For position data `D`
(`FixedWordRoofCompression.HD.Dat`):

* `Ins s' s`: the word map `s' → s` missing exactly one position `m`; `insDat I D` inserts an
  identity column at `m`, and `insHom I D : mkF D ⋙ wordMap ι ⟶ mkF (insDat I D)` is the
  `eqToHom` comparison with the actual word-map functor;
* `Mrg s s''`: the word map `s → s''` identifying the adjacent equal-sign positions `m, m+1`;
  `mrgDat M D` composes the two columns, and `mrgHom M D : mkF D ⋙ wordMap μ ⟶ mkF (mrgDat M D)`.

Hence (`HD.cyl_normMap`, `HD.normMap_wordMap`) the normalization maps of `mkF D` and
`mkF (insDat I D)` (resp. `mkF (mrgDat M D)`) are joined by a `Δ[1]`-cylinder.
-/

open CategoryTheory Quiver

universe v u v' u'

namespace StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordNorm

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]
  {𝒞 : Type u'} [Category.{v'} 𝒞]

/-! ### Paths in a shape -/

omit [W.IsMultiplicative] in
lemma lift_conj {a : SWord} (G : Vtx a ⥤q C) {i j i' j' : Vtx a} (P : Quiver.Path i j)
    (P' : Quiver.Path i' j') (hi : i = i') (hj : j = j') :
    (Paths.lift G).map P = eqToHom (congrArg G.obj hi) ≫ (Paths.lift G).map P' ≫
      eqToHom (congrArg G.obj hj).symm := by
  subst hi hj
  rw [path_subsingleton a P P']
  exact conj_rfl _ _ _

lemma wm_map {a b : SWordCat} (α : a ⟶ b) {x y : C} (B : Ham W a x y) {i j : Vtx b}
    (e : i ⟶ j) : ((wordMap W α x y).obj B).G.map e = (Paths.lift B.G).map (fiberPath α e) := by
  change (Paths.lift B.G).map ((shapeMap α).map e.toPath) = _
  congr 1
  exact Paths.lift_toPath _ _

omit [W.IsMultiplicative] in
lemma cancel1 {P₁ P Q Q₁ S R : C} (Z : P ⟶ Q) (a : P₁ = P) (b : Q = Q₁) (h₁ : Q₁ = S)
    (h₂ : P₁ = R) (c : R = P) (d : Q = S) :
    (eqToHom a ≫ Z ≫ eqToHom b) ≫ eqToHom h₁ = eqToHom h₂ ≫ eqToHom c ≫ Z ≫ eqToHom d := by
  subst_vars; simp

omit [W.IsMultiplicative] in
lemma cancel0 {P₁ P Q₁ S R : C} (a : P₁ = P) (b : P = Q₁) (h₁ : Q₁ = S) (h₂ : P₁ = R)
    (c : R = S) : (eqToHom a ≫ 𝟙 P ≫ eqToHom b) ≫ eqToHom h₁ = eqToHom h₂ ≫ eqToHom c := by
  subst_vars; simp

omit [W.IsMultiplicative] in
lemma Dat.conj_natf {s : SWord} {x y : C} (D : Dat W 𝒞 s x y) {A A' : 𝒞} (φ : A ⟶ A')
    (p : Fin s.n) (h : s.s p = true) {k₁ k₂ : Fin (s.n + 1)} (e₁ : k₁ = p.castSucc)
    (e₂ : k₂ = p.succ) :
    (eqToHom (congrArg (D.ob A) e₁) ≫ D.cf A p h ≫ eqToHom (congrArg (D.ob A) e₂).symm) ≫
        D.v φ k₂ =
      D.v φ k₁ ≫ eqToHom (congrArg (D.ob A') e₁) ≫ D.cf A' p h ≫
        eqToHom (congrArg (D.ob A') e₂).symm := by
  subst e₁ e₂; simpa using D.natf φ p h

omit [W.IsMultiplicative] in
lemma Dat.conj_natb {s : SWord} {x y : C} (D : Dat W 𝒞 s x y) {A A' : 𝒞} (φ : A ⟶ A')
    (p : Fin s.n) (h : s.s p = false) {k₁ k₂ : Fin (s.n + 1)} (e₁ : k₁ = p.succ)
    (e₂ : k₂ = p.castSucc) :
    (eqToHom (congrArg (D.ob A) e₁) ≫ D.cb A p h ≫ eqToHom (congrArg (D.ob A) e₂).symm) ≫
        D.v φ k₂ =
      D.v φ k₁ ≫ eqToHom (congrArg (D.ob A') e₁) ≫ D.cb A' p h ≫
        eqToHom (congrArg (D.ob A') e₂).symm := by
  subst e₁ e₂; simpa using D.natb φ p h

omit [W.IsMultiplicative] in
lemma Dat.v_eqToHom {s : SWord} {x y : C} (D : Dat W 𝒞 s x y) {A A' : 𝒞} (φ : A ⟶ A')
    {k₁ k₂ : Fin (s.n + 1)} (e : k₁ = k₂) :
    eqToHom (congrArg (D.ob A) e) ≫ D.v φ k₂ = D.v φ k₁ ≫ eqToHom (congrArg (D.ob A') e) := by
  subst e; simp

/-! ### Insertion of an identity column -/

/-- A word map `s' → s` missing exactly the position `m`. -/
structure Ins (s' s : SWord) where
  m : ℕ
  hm : m ≤ s'.n
  hn : s.n = s'.n + 1
  sgn : ∀ j : Fin s'.n, s.s ⟨if j.val < m then j.val else j.val + 1, by
    have := j.isLt; split_ifs <;> omega⟩ = s'.s j

variable {s' s : SWord} (I : Ins s' s)

/-- The word map. -/
def Ins.map : (s' : SWordCat) ⟶ s where
  f j := ⟨if j.val < I.m then j.val else j.val + 1, by have := j.isLt; have := I.hn; split_ifs <;> omega⟩
  mono a b hab := by
    have : a.val ≤ b.val := hab
    change (if a.val < I.m then a.val else a.val + 1) ≤ (if b.val < I.m then b.val else b.val + 1)
    split_ifs <;> omega
  sign j := I.sgn j

/-- The vertex map. -/
def Ins.d (k : Fin (s.n + 1)) : Fin (s'.n + 1) :=
  ⟨if k.val ≤ I.m then k.val else k.val - 1, by
    have := k.isLt; have := I.hn; have := I.hm; split_ifs <;> omega⟩

lemma Ins.vmap_eq (k : Fin (s.n + 1)) : vmap I.map k = I.d k :=
  vmap_ext fun j => by
    rw [lt_vmap_iff]
    change (if j.val < I.m then j.val else j.val + 1) < k.val ↔
      j.val < (if k.val ≤ I.m then k.val else k.val - 1)
    split_ifs <;> omega

lemma Ins.d_zero : I.d 0 = 0 := Fin.ext (by simp [Ins.d])

lemma Ins.d_last : I.d (Fin.last s.n) = Fin.last s'.n :=
  Fin.ext (by have := I.hn; have := I.hm; simp [Ins.d]; split_ifs <;> omega)

/-- The position of `s'` at a position `p ≠ m` of `s`. -/
def Ins.pos (p : Fin s.n) (hp : p.val ≠ I.m) : Fin s'.n :=
  ⟨if p.val < I.m then p.val else p.val - 1, by
    have := p.isLt; have := I.hn; have := I.hm; split_ifs <;> omega⟩

lemma Ins.d_castSucc (p : Fin s.n) (hp : p.val ≠ I.m) :
    I.d p.castSucc = (I.pos p hp).castSucc :=
  Fin.ext (by simp only [Ins.d, Ins.pos, Fin.val_castSucc]; split_ifs <;> omega)

lemma Ins.d_succ (p : Fin s.n) (hp : p.val ≠ I.m) : I.d p.succ = (I.pos p hp).succ :=
  Fin.ext (by simp only [Ins.d, Ins.pos, Fin.val_succ]; split_ifs <;> omega)

lemma Ins.d_eq (p : Fin s.n) (hp : p.val = I.m) : I.d p.castSucc = I.d p.succ :=
  Fin.ext (by simp only [Ins.d, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega)

lemma Ins.map_pos (p : Fin s.n) (hp : p.val ≠ I.m) : I.map.f (I.pos p hp) = p :=
  Fin.ext (by
    change (if (I.pos p hp).val < I.m then (I.pos p hp).val else (I.pos p hp).val + 1) = p.val
    simp only [Ins.pos]; split_ifs <;> omega)

lemma Ins.sgn_pos (p : Fin s.n) (hp : p.val ≠ I.m) : s'.s (I.pos p hp) = s.s p := by
  rw [← I.map.sign (I.pos p hp), I.map_pos p hp]

variable {x y : C}

/-- **Insert an identity column at `m`.** -/
def insDat (D : Dat W 𝒞 s' x y) : Dat W 𝒞 s x y where
  ob A k := D.ob A (I.d k)
  cf A p h := if hp : p.val = I.m then eqToHom (congrArg (D.ob A) (I.d_eq p hp)) else
    eqToHom (congrArg (D.ob A) (I.d_castSucc p hp)) ≫
      D.cf A (I.pos p hp) ((I.sgn_pos p hp).trans h) ≫
      eqToHom (congrArg (D.ob A) (I.d_succ p hp)).symm
  cb A p h := if hp : p.val = I.m then eqToHom (congrArg (D.ob A) (I.d_eq p hp)).symm else
    eqToHom (congrArg (D.ob A) (I.d_succ p hp)) ≫
      D.cb A (I.pos p hp) ((I.sgn_pos p hp).trans h) ≫
      eqToHom (congrArg (D.ob A) (I.d_castSucc p hp)).symm
  hb A p h := by
    split_ifs with hp
    · exact W_eqToHom W _
    · exact W_conj W (D.hb _ _ _) _ _
  src A := (congrArg (D.ob A) I.d_zero).trans (D.src A)
  tgt A := (congrArg (D.ob A) I.d_last).trans (D.tgt A)
  v φ k := D.v φ (I.d k)
  hv φ k := D.hv φ _
  natf φ p h := by
    split_ifs with hp
    · exact D.v_eqToHom φ (I.d_eq p hp)
    · exact D.conj_natf φ _ _ (I.d_castSucc p hp) (I.d_succ p hp)
  natb φ p h := by
    split_ifs with hp
    · exact D.v_eqToHom φ (I.d_eq p hp).symm
    · exact D.conj_natb φ _ _ (I.d_succ p hp) (I.d_castSucc p hp)
  vsrc φ := by rw [D.vconj φ I.d_zero, D.vsrc]; simp
  vtgt φ := by rw [D.vconj φ I.d_last, D.vtgt]; simp
  vid A k := D.vid A _
  vcomp φ ψ k := D.vcomp φ ψ _

/-- **The comparison with the actual word-map functor.** -/
noncomputable def insHom (D : Dat W 𝒞 s' x y) : mkF D ⋙ wordMap W I.map x y ⟶ mkF (insDat I D) where
  app A :=
    { v := fun k => eqToHom (congrArg (D.ob A) (I.vmap_eq k))
      mem := fun _ => W_eqToHom W _
      nat := fun {i j} e => by
        refine gen_cases (P := fun {i j} (e : i ⟶ j) =>
          ((wordMap W I.map x y).obj (mkH D A)).G.map e ≫
              eqToHom (congrArg (D.ob A) (I.vmap_eq j)) =
            eqToHom (congrArg (D.ob A) (I.vmap_eq i)) ≫ (mkH (insDat I D) A).G.map e)
          (fun p h => ?_) (fun p h => ?_) e
        · erw [wm_map, mkH_map_fwd]
          change _ = _ ≫ (if hp : p.val = I.m then _ else _)
          split_ifs with hp
          · have key := lift_conj (mkH D A).G (fiberPath I.map (fwdGen s p h))
              (Quiver.Path.nil : Quiver.Path (toV (I.d p.castSucc) : Vtx s') _)
              (I.vmap_eq _) ((I.vmap_eq _).trans (I.d_eq p hp).symm)
            rw [Paths.lift_nil] at key
            exact (congrArg (· ≫ _) key).trans (cancel0 _ _ _ _ _)
          · have key := lift_conj (mkH D A).G (fiberPath I.map (fwdGen s p h))
              (fwdGen s' (I.pos p hp) ((I.sgn_pos p hp).trans h)).toPath
              ((I.vmap_eq _).trans (I.d_castSucc p hp)) ((I.vmap_eq _).trans (I.d_succ p hp))
            rw [show (Paths.lift (mkH D A).G).map (fwdGen _ _ _).toPath = _ from
              (Paths.lift_toPath _ _).trans (mkH_map_fwd _ _ _ _)] at key
            exact (congrArg (· ≫ _) key).trans (cancel1 _ _ _ _ _ _ _)
        · erw [wm_map, mkH_map_bwd]
          change _ = _ ≫ (if hp : p.val = I.m then _ else _)
          split_ifs with hp
          · have key := lift_conj (mkH D A).G (fiberPath I.map (bwdGen s p h))
              (Quiver.Path.nil : Quiver.Path (toV (I.d p.castSucc) : Vtx s') _)
              ((I.vmap_eq _).trans (I.d_eq p hp).symm) (I.vmap_eq _)
            rw [Paths.lift_nil] at key
            exact (congrArg (· ≫ _) key).trans (cancel0 _ _ _ _ _)
          · have key := lift_conj (mkH D A).G (fiberPath I.map (bwdGen s p h))
              (bwdGen s' (I.pos p hp) ((I.sgn_pos p hp).trans h)).toPath
              ((I.vmap_eq _).trans (I.d_succ p hp)) ((I.vmap_eq _).trans (I.d_castSucc p hp))
            rw [show (Paths.lift (mkH D A).G).map (bwdGen _ _ _).toPath = _ from
              (Paths.lift_toPath _ _).trans (mkH_map_bwd _ _ _ _)] at key
            exact (congrArg (· ≫ _) key).trans (cancel1 _ _ _ _ _ _ _)
      src := rfl
      tgt := rfl }
  naturality A A' φ := hom_ext fun k => by
    rw [comp_v, comp_v]
    exact (D.v_eqToHom φ (I.vmap_eq k)).symm

/-! ### Composition of two adjacent columns -/

/-- A word map `s → s''` identifying the adjacent equal-sign positions `m, m + 1`. -/
structure Mrg (s s'' : SWord) where
  m : ℕ
  hn : s.n = s''.n + 1
  hm : m + 1 < s.n
  same : s.s ⟨m, by omega⟩ = s.s ⟨m + 1, hm⟩
  sgn : ∀ j : Fin s.n, s''.s ⟨if j.val ≤ m then j.val else j.val - 1, by
    have := j.isLt; split_ifs <;> omega⟩ = s.s j

variable {s'' : SWord} (μ : Mrg s s'')

/-- The word map. -/
def Mrg.map : (s : SWordCat) ⟶ s'' where
  f j := ⟨if j.val ≤ μ.m then j.val else j.val - 1, by
    have := j.isLt; have := μ.hn; have := μ.hm; split_ifs <;> omega⟩
  mono a b hab := by
    have : a.val ≤ b.val := hab
    change (if a.val ≤ μ.m then a.val else a.val - 1) ≤ (if b.val ≤ μ.m then b.val else b.val - 1)
    split_ifs <;> omega
  sign j := μ.sgn j

/-- The vertex map. -/
def Mrg.d (k : Fin (s''.n + 1)) : Fin (s.n + 1) :=
  ⟨if k.val ≤ μ.m then k.val else k.val + 1, by
    have := k.isLt; have := μ.hn; have := μ.hm; split_ifs <;> omega⟩

lemma Mrg.vmap_eq (k : Fin (s''.n + 1)) : vmap μ.map k = μ.d k :=
  vmap_ext fun j => by
    rw [lt_vmap_iff]
    change (if j.val ≤ μ.m then j.val else j.val - 1) < k.val ↔
      j.val < (if k.val ≤ μ.m then k.val else k.val + 1)
    split_ifs <;> omega

lemma Mrg.d_zero : μ.d 0 = 0 := Fin.ext (by simp [Mrg.d])

lemma Mrg.d_last : μ.d (Fin.last s''.n) = Fin.last s.n :=
  Fin.ext (by have := μ.hn; have := μ.hm; simp [Mrg.d]; split_ifs <;> omega)

/-- The position of `s` at a position `p ≠ m` of `s''`. -/
def Mrg.pos (p : Fin s''.n) (_ : p.val ≠ μ.m) : Fin s.n :=
  ⟨if p.val < μ.m then p.val else p.val + 1, by
    have := p.isLt; have := μ.hn; split_ifs <;> omega⟩

lemma Mrg.d_castSucc (p : Fin s''.n) (hp : p.val ≠ μ.m) :
    μ.d p.castSucc = (μ.pos p hp).castSucc :=
  Fin.ext (by simp only [Mrg.d, Mrg.pos, Fin.val_castSucc]; split_ifs <;> omega)

lemma Mrg.d_succ (p : Fin s''.n) (hp : p.val ≠ μ.m) : μ.d p.succ = (μ.pos p hp).succ :=
  Fin.ext (by simp only [Mrg.d, Mrg.pos, Fin.val_succ]; split_ifs <;> omega)

lemma Mrg.map_pos (p : Fin s''.n) (hp : p.val ≠ μ.m) : μ.map.f (μ.pos p hp) = p :=
  Fin.ext (by
    change (if (μ.pos p hp).val ≤ μ.m then (μ.pos p hp).val else (μ.pos p hp).val - 1) = p.val
    simp only [Mrg.pos]; split_ifs <;> omega)

lemma Mrg.sgn_pos (p : Fin s''.n) (hp : p.val ≠ μ.m) : s.s (μ.pos p hp) = s''.s p := by
  rw [← μ.map.sign (μ.pos p hp), μ.map_pos p hp]

/-- The first merged position. -/
abbrev Mrg.p0 : Fin s.n := ⟨μ.m, by have := μ.hm; omega⟩

/-- The second merged position. -/
abbrev Mrg.p1 : Fin s.n := ⟨μ.m + 1, μ.hm⟩

lemma Mrg.sgn_p0 (p : Fin s''.n) (hp : p.val = μ.m) : s.s μ.p0 = s''.s p := by
  rw [← μ.sgn μ.p0]; congr 1; exact Fin.ext (by simp [hp])

lemma Mrg.d_castSucc_m (p : Fin s''.n) (hp : p.val = μ.m) : μ.d p.castSucc = μ.p0.castSucc :=
  Fin.ext (by simp only [Mrg.d, Fin.val_castSucc]; split_ifs <;> omega)

lemma Mrg.d_succ_m (p : Fin s''.n) (hp : p.val = μ.m) : μ.d p.succ = μ.p1.succ :=
  Fin.ext (by simp only [Mrg.d, Fin.val_succ]; split_ifs <;> omega)

/-- **Compose the two columns at `m, m + 1`.** -/
def mrgDat (D : Dat W 𝒞 s x y) : Dat W 𝒞 s'' x y where
  ob A k := D.ob A (μ.d k)
  cf A p h := if hp : p.val = μ.m then
      eqToHom (congrArg (D.ob A) (μ.d_castSucc_m p hp)) ≫
        (D.cf A μ.p0 ((μ.sgn_p0 p hp).trans h) ≫
        D.cf A μ.p1 (μ.same.symm.trans ((μ.sgn_p0 p hp).trans h))) ≫
        eqToHom (congrArg (D.ob A) (μ.d_succ_m p hp)).symm
    else eqToHom (congrArg (D.ob A) (μ.d_castSucc p hp)) ≫
      D.cf A (μ.pos p hp) ((μ.sgn_pos p hp).trans h) ≫
      eqToHom (congrArg (D.ob A) (μ.d_succ p hp)).symm
  cb A p h := if hp : p.val = μ.m then
      eqToHom (congrArg (D.ob A) (μ.d_succ_m p hp)) ≫
        (D.cb A μ.p1 (μ.same.symm.trans ((μ.sgn_p0 p hp).trans h)) ≫
        D.cb A μ.p0 ((μ.sgn_p0 p hp).trans h)) ≫
        eqToHom (congrArg (D.ob A) (μ.d_castSucc_m p hp)).symm
    else eqToHom (congrArg (D.ob A) (μ.d_succ p hp)) ≫
      D.cb A (μ.pos p hp) ((μ.sgn_pos p hp).trans h) ≫
      eqToHom (congrArg (D.ob A) (μ.d_castSucc p hp)).symm
  hb A p h := by
    split_ifs with hp
    · exact W_conj W (W.comp_mem _ _ (D.hb A μ.p1 _) (D.hb A μ.p0 _)) _ _
    · exact W_conj W (D.hb _ _ _) _ _
  src A := (congrArg (D.ob A) μ.d_zero).trans (D.src A)
  tgt A := (congrArg (D.ob A) μ.d_last).trans (D.tgt A)
  v φ k := D.v φ (μ.d k)
  hv φ k := D.hv φ _
  natf φ p h := by
    split_ifs with hp
    · rw [D.vconj φ (μ.d_succ_m p hp), D.vconj φ (μ.d_castSucc_m p hp)]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [reassoc_of% (D.natf φ μ.p1 _)]
      erw [reassoc_of% (D.natf φ μ.p0 _)]
    · exact D.conj_natf φ _ _ (μ.d_castSucc p hp) (μ.d_succ p hp)
  natb φ p h := by
    split_ifs with hp
    · rw [D.vconj φ (μ.d_succ_m p hp), D.vconj φ (μ.d_castSucc_m p hp)]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [reassoc_of% (D.natb φ μ.p0 _)]
      erw [reassoc_of% (D.natb φ μ.p1 _)]
    · exact D.conj_natb φ _ _ (μ.d_succ p hp) (μ.d_castSucc p hp)
  vsrc φ := by rw [D.vconj φ μ.d_zero, D.vsrc]; simp
  vtgt φ := by rw [D.vconj φ μ.d_last, D.vtgt]; simp
  vid A k := D.vid A _
  vcomp φ ψ k := D.vcomp φ ψ _

/-- **The comparison with the actual word-map functor.** -/
noncomputable def mrgHom (D : Dat W 𝒞 s x y) : mkF D ⋙ wordMap W μ.map x y ⟶ mkF (mrgDat μ D) where
  app A :=
    { v := fun k => eqToHom (congrArg (D.ob A) (μ.vmap_eq k))
      mem := fun _ => W_eqToHom W _
      nat := fun {i j} e => by
        refine gen_cases (P := fun {i j} (e : i ⟶ j) =>
          ((wordMap W μ.map x y).obj (mkH D A)).G.map e ≫
              eqToHom (congrArg (D.ob A) (μ.vmap_eq j)) =
            eqToHom (congrArg (D.ob A) (μ.vmap_eq i)) ≫ (mkH (mrgDat μ D) A).G.map e)
          (fun p h => ?_) (fun p h => ?_) e
        · erw [wm_map, mkH_map_fwd]
          change _ = _ ≫ (if hp : p.val = μ.m then _ else _)
          split_ifs with hp
          · have h0 : s.s μ.p0 = true := (μ.sgn_p0 p hp).trans h
            have h1 : s.s μ.p1 = true := μ.same.symm.trans h0
            have key := lift_conj (mkH D A).G (fiberPath μ.map (fwdGen s'' p h))
              ((fwdGen s μ.p0 h0).toPath.cons (fwdGen s μ.p1 h1))
              ((μ.vmap_eq _).trans (μ.d_castSucc_m p hp)) ((μ.vmap_eq _).trans (μ.d_succ_m p hp))
            rw [show (Paths.lift (mkH D A).G).map ((fwdGen s μ.p0 h0).toPath.cons (fwdGen s μ.p1 h1)) = _
              from (Paths.lift_cons _ _ _).trans (congrArg₂ (· ≫ ·)
                ((Paths.lift_toPath _ _).trans (mkH_map_fwd _ _ _ _)) (mkH_map_fwd _ _ _ _))] at key
            exact (congrArg (· ≫ _) key).trans (cancel1 _ _ _ _ _ _ _)
          · have key := lift_conj (mkH D A).G (fiberPath μ.map (fwdGen s'' p h))
              (fwdGen s (μ.pos p hp) ((μ.sgn_pos p hp).trans h)).toPath
              ((μ.vmap_eq _).trans (μ.d_castSucc p hp)) ((μ.vmap_eq _).trans (μ.d_succ p hp))
            rw [show (Paths.lift (mkH D A).G).map (fwdGen _ _ _).toPath = _ from
              (Paths.lift_toPath _ _).trans (mkH_map_fwd _ _ _ _)] at key
            exact (congrArg (· ≫ _) key).trans (cancel1 _ _ _ _ _ _ _)
        · erw [wm_map, mkH_map_bwd]
          change _ = _ ≫ (if hp : p.val = μ.m then _ else _)
          split_ifs with hp
          · have h0 : s.s μ.p0 = false := (μ.sgn_p0 p hp).trans h
            have h1 : s.s μ.p1 = false := μ.same.symm.trans h0
            have key := lift_conj (mkH D A).G (fiberPath μ.map (bwdGen s'' p h))
              ((bwdGen s μ.p1 h1).toPath.cons (bwdGen s μ.p0 h0))
              ((μ.vmap_eq _).trans (μ.d_succ_m p hp)) ((μ.vmap_eq _).trans (μ.d_castSucc_m p hp))
            rw [show (Paths.lift (mkH D A).G).map ((bwdGen s μ.p1 h1).toPath.cons (bwdGen s μ.p0 h0)) = _
              from (Paths.lift_cons _ _ _).trans (congrArg₂ (· ≫ ·)
                ((Paths.lift_toPath _ _).trans (mkH_map_bwd _ _ _ _)) (mkH_map_bwd _ _ _ _))] at key
            exact (congrArg (· ≫ _) key).trans (cancel1 _ _ _ _ _ _ _)
          · have key := lift_conj (mkH D A).G (fiberPath μ.map (bwdGen s'' p h))
              (bwdGen s (μ.pos p hp) ((μ.sgn_pos p hp).trans h)).toPath
              ((μ.vmap_eq _).trans (μ.d_succ p hp)) ((μ.vmap_eq _).trans (μ.d_castSucc p hp))
            rw [show (Paths.lift (mkH D A).G).map (bwdGen _ _ _).toPath = _ from
              (Paths.lift_toPath _ _).trans (mkH_map_bwd _ _ _ _)] at key
            exact (congrArg (· ≫ _) key).trans (cancel1 _ _ _ _ _ _ _)
      src := rfl
      tgt := rfl }
  naturality A A' φ := hom_ext fun k => by
    rw [comp_v, comp_v]
    exact (D.v_eqToHom φ (μ.vmap_eq k)).symm

end StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

namespace StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]
  {𝒞 : Type u'} [Category.{v'} 𝒞] {s' s : SWord} (I : Ins s' s) {x y : C}
  (D : Dat W 𝒞 s' x y)

lemma insDat_cf_ne (A : 𝒞) (p : Fin s.n) (h : s.s p = true) (hp : p.val ≠ I.m) :
    (insDat I D).cf A p h = eqToHom (congrArg (D.ob A) (I.d_castSucc p hp)) ≫
      D.cf A (I.pos p hp) ((I.sgn_pos p hp).trans h) ≫
      eqToHom (congrArg (D.ob A) (I.d_succ p hp)).symm := dite_eq_right hp

lemma insDat_cf_eq (A : 𝒞) (p : Fin s.n) (h : s.s p = true) (hp : p.val = I.m) :
    (insDat I D).cf A p h = eqToHom (congrArg (D.ob A) (I.d_eq p hp)) := dite_eq_left hp

lemma insDat_cb_ne (A : 𝒞) (p : Fin s.n) (h : s.s p = false) (hp : p.val ≠ I.m) :
    (insDat I D).cb A p h = eqToHom (congrArg (D.ob A) (I.d_succ p hp)) ≫
      D.cb A (I.pos p hp) ((I.sgn_pos p hp).trans h) ≫
      eqToHom (congrArg (D.ob A) (I.d_castSucc p hp)).symm := dite_eq_right hp

lemma insDat_cb_eq (A : 𝒞) (p : Fin s.n) (h : s.s p = false) (hp : p.val = I.m) :
    (insDat I D).cb A p h = eqToHom (congrArg (D.ob A) (I.d_eq p hp)).symm := dite_eq_left hp

lemma insDat_v {A A' : 𝒞} (φ : A ⟶ A') (k : Fin (s.n + 1)) : (insDat I D).v φ k = D.v φ (I.d k) := rfl

end StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

namespace StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]
  {𝒞 : Type u'} [Category.{v'} 𝒞] {s s'' : SWord} (μ : Mrg s s'') {x y : C}
  (D : Dat W 𝒞 s x y)

lemma mrgDat_cf_ne (A : 𝒞) (p : Fin s''.n) (h : s''.s p = true) (hp : p.val ≠ μ.m) :
    (mrgDat μ D).cf A p h = eqToHom (congrArg (D.ob A) (μ.d_castSucc p hp)) ≫
      D.cf A (μ.pos p hp) ((μ.sgn_pos p hp).trans h) ≫
      eqToHom (congrArg (D.ob A) (μ.d_succ p hp)).symm := dite_eq_right hp

lemma mrgDat_cb_ne (A : 𝒞) (p : Fin s''.n) (h : s''.s p = false) (hp : p.val ≠ μ.m) :
    (mrgDat μ D).cb A p h = eqToHom (congrArg (D.ob A) (μ.d_succ p hp)) ≫
      D.cb A (μ.pos p hp) ((μ.sgn_pos p hp).trans h) ≫
      eqToHom (congrArg (D.ob A) (μ.d_castSucc p hp)).symm := dite_eq_right hp

lemma mrgDat_cb_m (A : 𝒞) (p : Fin s''.n) (h : s''.s p = false) (hp : p.val = μ.m) :
    (mrgDat μ D).cb A p h = eqToHom (congrArg (D.ob A) (μ.d_succ_m p hp)) ≫
        (D.cb A μ.p1 (μ.same.symm.trans ((μ.sgn_p0 p hp).trans h)) ≫
        D.cb A μ.p0 ((μ.sgn_p0 p hp).trans h)) ≫
        eqToHom (congrArg (D.ob A) (μ.d_castSucc_m p hp)).symm := dite_eq_left hp

lemma mrgDat_v {A A' : 𝒞} (φ : A ⟶ A') (k : Fin (s''.n + 1)) :
    (mrgDat μ D).v φ k = D.v φ (μ.d k) := rfl

lemma Mrg.dv (k : Fin (s''.n + 1)) : (μ.d k).val = if k.val ≤ μ.m then k.val else k.val + 1 := rfl

lemma Mrg.posv (p : Fin s''.n) (hp : p.val ≠ μ.m) :
    (μ.pos p hp).val = if p.val < μ.m then p.val else p.val + 1 := rfl

lemma Ins.dv {s' : SWord} (I : Ins s' s) (k : Fin (s.n + 1)) :
    (I.d k).val = if k.val ≤ I.m then k.val else k.val - 1 := rfl

lemma Ins.posv {s' : SWord} (I : Ins s' s) (p : Fin s.n) (hp : p.val ≠ I.m) :
    (I.pos p hp).val = if p.val < I.m then p.val else p.val - 1 := rfl

end StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD
