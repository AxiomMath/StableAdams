module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.WordSplitting.Concatenation
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.SignedWord.Normalization
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.MixedWord
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.NerveZigzag
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Hammock functors from position data

For a relative category
`(C, W)` and a category `𝒞`, a functor `𝒞 ⥤ Z_s(C, W; x, y)` is described position by position
(`Dat`): objects at the vertices, forward and backward columns, and vertical maps for the arrows
of `𝒞`.

* `mkF D : 𝒞 ⥤ Ham W s x y`, `dataOf F` with `mkF (dataOf F) = F`;
* `mkNat`: natural transformations from vertical families commuting with the columns;
* `datHom`: the `eqToHom` comparison of two data with equal objects and conjugate columns;
* `cyl_normMap`: a natural transformation of hammock functors gives a `Δ[1]`-cylinder between
  the normalization maps on nerves.
-/

open CategoryTheory Quiver

universe v u v' u'

namespace StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordNorm

variable {C : Type u} [Category.{v} C] (W : MorphismProperty C) [W.IsMultiplicative]

lemma W_eqToHom {a b : C} (h : a = b) : W (eqToHom h) := by
  subst h; exact W.id_mem _

lemma W_conj {a b a' b' : C} {f : a ⟶ b} (hf : W f) (h1 : a' = a) (h2 : b = b') :
    W (eqToHom h1 ≫ f ≫ eqToHom h2) :=
  W.comp_mem _ _ (W_eqToHom W h1) (W.comp_mem _ _ hf (W_eqToHom W h2))

/-- Statements about all generators reduce to forward and backward generators. -/
lemma gen_cases {s : SWord} {P : ∀ {i j : Vtx s}, (i ⟶ j) → Prop}
    (hf : ∀ p h, P (fwdGen s p h)) (hb : ∀ p h, P (bwdGen s p h)) :
    ∀ {i j : Vtx s} (e : i ⟶ j), P e := by
  rintro i j ⟨p, ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩⟩
  · exact hf p h
  · exact hb p h

variable (𝒞 : Type u') [Category.{v'} 𝒞]

/-- **Position data of a functor `𝒞 ⥤ Z_s(C, W; x, y)`.** -/
structure Dat (s : SWord) (x y : C) where
  ob : 𝒞 → Fin (s.n + 1) → C
  cf : ∀ (A : 𝒞) (p : Fin s.n), s.s p = true → (ob A p.castSucc ⟶ ob A p.succ)
  cb : ∀ (A : 𝒞) (p : Fin s.n), s.s p = false → (ob A p.succ ⟶ ob A p.castSucc)
  hb : ∀ A p h, W (cb A p h)
  src : ∀ A, ob A 0 = x
  tgt : ∀ A, ob A (Fin.last s.n) = y
  v : ∀ {A A' : 𝒞} (_ : A ⟶ A') (k : Fin (s.n + 1)), ob A k ⟶ ob A' k
  hv : ∀ {A A' : 𝒞} (φ : A ⟶ A') k, W (v φ k)
  natf : ∀ {A A' : 𝒞} (φ : A ⟶ A') p h, cf A p h ≫ v φ p.succ = v φ p.castSucc ≫ cf A' p h
  natb : ∀ {A A' : 𝒞} (φ : A ⟶ A') p h, cb A p h ≫ v φ p.castSucc = v φ p.succ ≫ cb A' p h
  vsrc : ∀ {A A' : 𝒞} (φ : A ⟶ A'), v φ 0 = eqToHom ((src A).trans (src A').symm)
  vtgt : ∀ {A A' : 𝒞} (φ : A ⟶ A'),
    v φ (Fin.last s.n) = eqToHom ((tgt A).trans (tgt A').symm)
  vid : ∀ (A : 𝒞) k, v (𝟙 A) k = 𝟙 _
  vcomp : ∀ {A A' A'' : 𝒞} (φ : A ⟶ A') (ψ : A' ⟶ A'') k, v (φ ≫ ψ) k = v φ k ≫ v ψ k

variable {W 𝒞}
variable {s : SWord} {x y : C}

lemma Dat.vconj (D : Dat W 𝒞 s x y) {A A' : 𝒞} (φ : A ⟶ A') {k k' : Fin (s.n + 1)}
    (h : k = k') : D.v φ k = eqToHom (congrArg (D.ob A) h) ≫ D.v φ k' ≫
      eqToHom (congrArg (D.ob A') h).symm := by
  subst h; simp

/-- The hammock of the data at an object. -/
def mkH (D : Dat W 𝒞 s x y) (A : 𝒞) : Ham W s x y where
  G := mkPre (D.ob A) (D.cf A) (D.cb A)
  src := D.src A
  tgt := D.tgt A
  bwd := fun {i j} e he => by
    revert he
    refine gen_cases (P := fun {i j} (e : i ⟶ j) => sign e = false →
      W ((mkPre (D.ob A) (D.cf A) (D.cb A)).map e)) (fun p h he => ?_) (fun p h _ => ?_) e
    · exact absurd (h.symm.trans he) Bool.noConfusion
    · rw [mkPre_map_bwd]; exact D.hb A p h

lemma mkH_map_fwd (D : Dat W 𝒞 s x y) (A : 𝒞) (p : Fin s.n) (h : s.s p = true) :
    (mkH D A).G.map (fwdGen s p h) = D.cf A p h := mkPre_map_fwd _ _ _ p h

lemma mkH_map_bwd (D : Dat W 𝒞 s x y) (A : 𝒞) (p : Fin s.n) (h : s.s p = false) :
    (mkH D A).G.map (bwdGen s p h) = D.cb A p h := mkPre_map_bwd _ _ _ p h

/-- The map of hammocks of an arrow of `𝒞`. -/
def mkHom (D : Dat W 𝒞 s x y) {A A' : 𝒞} (φ : A ⟶ A') : HamHom (mkH D A) (mkH D A') where
  v := D.v φ
  mem := D.hv φ
  nat := fun {i j} e => by
    refine gen_cases (P := fun {i j} (e : i ⟶ j) =>
      (mkH D A).G.map e ≫ D.v φ j = D.v φ i ≫ (mkH D A').G.map e) (fun p h => ?_)
      (fun p h => ?_) e
    · rw [mkH_map_fwd, mkH_map_fwd]; exact D.natf φ p h
    · rw [mkH_map_bwd, mkH_map_bwd]; exact D.natb φ p h
  src := D.vsrc φ
  tgt := D.vtgt φ

/-- **The functor of position data.** -/
def mkF (D : Dat W 𝒞 s x y) : 𝒞 ⥤ Ham W s x y where
  obj := mkH D
  map φ := mkHom D φ
  map_id A := hom_ext fun k => D.vid A k
  map_comp φ ψ := hom_ext fun k => D.vcomp φ ψ k

@[simp] lemma mkF_map_v (D : Dat W 𝒞 s x y) {A A' : 𝒞} (φ : A ⟶ A') (k : Vtx s) :
    ((mkF D).map φ : HamHom _ _).v k = D.v φ k := rfl

/-- **A natural transformation from a vertical family.** -/
def mkNat (D D' : Dat W 𝒞 s x y) (η : ∀ A k, D.ob A k ⟶ D'.ob A k) (hη : ∀ A k, W (η A k))
    (sqf : ∀ A p h, D.cf A p h ≫ η A p.succ = η A p.castSucc ≫ D'.cf A p h)
    (sqb : ∀ A p h, D.cb A p h ≫ η A p.castSucc = η A p.succ ≫ D'.cb A p h)
    (hsrc : ∀ A, η A 0 = eqToHom ((D.src A).trans (D'.src A).symm))
    (htgt : ∀ A, η A (Fin.last s.n) = eqToHom ((D.tgt A).trans (D'.tgt A).symm))
    (hnat : ∀ {A A' : 𝒞} (φ : A ⟶ A') k, D.v φ k ≫ η A' k = η A k ≫ D'.v φ k) :
    mkF D ⟶ mkF D' where
  app A :=
    { v := η A
      mem := hη A
      nat := fun {i j} e => by
        refine gen_cases (P := fun {i j} (e : i ⟶ j) =>
          (mkH D A).G.map e ≫ η A j = η A i ≫ (mkH D' A).G.map e) (fun p h => ?_)
          (fun p h => ?_) e
        · rw [mkH_map_fwd, mkH_map_fwd]; exact sqf A p h
        · rw [mkH_map_bwd, mkH_map_bwd]; exact sqb A p h
      src := hsrc A
      tgt := htgt A }
  naturality A A' φ := hom_ext fun k => hnat φ k

/-! ### The data of a functor -/

/-- The position data of a hammock functor. -/
def dataOf (F : 𝒞 ⥤ Ham W s x y) : Dat W 𝒞 s x y where
  ob A k := (F.obj A).G.obj k
  cf A p h := (F.obj A).G.map (fwdGen s p h)
  cb A p h := (F.obj A).G.map (bwdGen s p h)
  hb A p h := (F.obj A).bwd _ h
  src A := (F.obj A).src
  tgt A := (F.obj A).tgt
  v φ k := (F.map φ : HamHom _ _).v k
  hv φ k := (F.map φ : HamHom _ _).mem k
  natf φ p h := (F.map φ : HamHom _ _).nat _
  natb φ p h := (F.map φ : HamHom _ _).nat _
  vsrc φ := (F.map φ : HamHom _ _).src
  vtgt φ := (F.map φ : HamHom _ _).tgt
  vid A k := by rw [F.map_id]; rfl
  vcomp φ ψ k := by rw [F.map_comp]; rfl

omit [W.IsMultiplicative] in
lemma conj_rfl {a b : C} (f : a ⟶ b) (h : a = a) (h' : b = b) :
    f = eqToHom h ≫ f ≫ eqToHom h' := by simp

lemma mkH_dataOf (F : 𝒞 ⥤ Ham W s x y) (A : 𝒞) : mkH (dataOf F) A = F.obj A :=
  Ham.ext (pre_ext (fun _ => rfl) (fun p h => (mkH_map_fwd (dataOf F) A p h).trans (conj_rfl _ _ _))
    (fun p h => (mkH_map_bwd (dataOf F) A p h).trans (conj_rfl _ _ _)))

theorem mkF_dataOf (F : 𝒞 ⥤ Ham W s x y) : mkF (dataOf F) = F := by
  fapply CategoryTheory.Functor.ext
  · exact mkH_dataOf F
  · intro A A' φ
    ext k
    rw [comp_v, comp_v]
    erw [eqToHom_v (mkH_dataOf F A), eqToHom_v (mkH_dataOf F A').symm]
    exact conj_rfl _ _ _

/-! ### Comparison of data with equal objects -/

/-- **The `eqToHom` comparison** of two data with pointwise equal objects and conjugate
columns. -/
def datHom (D D' : Dat W 𝒞 s x y) (e : ∀ A k, D.ob A k = D'.ob A k)
    (ef : ∀ A p h, D.cf A p h ≫ eqToHom (e A p.succ) = eqToHom (e A p.castSucc) ≫ D'.cf A p h)
    (eb : ∀ A p h, D.cb A p h ≫ eqToHom (e A p.castSucc) = eqToHom (e A p.succ) ≫ D'.cb A p h)
    (ev : ∀ {A A' : 𝒞} (φ : A ⟶ A') k,
      D.v φ k ≫ eqToHom (e A' k) = eqToHom (e A k) ≫ D'.v φ k) : mkF D ⟶ mkF D' :=
  mkNat D D' (fun A k => eqToHom (e A k)) (fun A k => W_eqToHom W _) ef eb (fun _ => rfl)
    (fun _ => rfl) ev

/-! ### Cylinders of normalization maps -/

/-- A natural transformation of hammock functors gives a `Δ[1]`-cylinder between the
normalization maps. -/
lemma cyl_normMap {𝒞 : Type (max u v)} [Category.{v} 𝒞] {F G : 𝒞 ⥤ Ham W s x y} (α : F ⟶ G) :
    ReducedFreeAlgebraMonad.MixedConv.Cyl (nerveMap F ≫ normMap W s x y) (nerveMap G ≫ normMap W s x y) := by
  obtain ⟨H, h0, h1⟩ := RestrictedEndRoofComparison.NZ.cyl_natHtpy α
  exact ⟨H ≫ normMap W s x y, by rw [reassoc_of% h0], by rw [reassoc_of% h1]⟩

/-- Word maps do not change the normalization maps. -/
lemma normMap_wordMap {𝒞 : Type (max u v)} [Category.{v} 𝒞] {a b : SWordCat}
    (α : a ⟶ b) (F : 𝒞 ⥤ Ham W a x y) :
    nerveMap (F ⋙ wordMap W α x y) ≫ normMap W b x y = nerveMap F ≫ normMap W a x y := by
  have h := (normCocone W x y).w α
  change nerveMap (wordMap W α x y) ≫ normMap W b x y = normMap W a x y at h
  change (nerveMap F ≫ nerveMap (wordMap W α x y)) ≫ normMap W b x y = _
  rw [Category.assoc, h]

end StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD
