module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.BackwardInsertion.FunctorialPrefix
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Roof.CompressionBaseCase
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.BackwardInsertion.WordChains
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.PrefixMapWeakEquivalence
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.BackwardInsertion.InsertionFunctor
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The hammock constructions of the backward identity insertion

The constructions of the
proof, for a functor `F : 𝒞 ⥤ In` into input diagrams and pushes `π₁, π₂` of the prefix/suffix
level arrows into `(𝓜_cf)_q` (`Push`: the identity at level `q`, or the restriction
`[q] → [0]` of ordinary arrows). All hammocks live in `Z_s((𝓜_cf)_q, W_q; X, Y)`.

* `Od`: the original larger word `X ← A_0 → ⋯ → A_i ← B_0 → ⋯ → B_j ← Y`;
* `Rcd P` (for a functorial prefix `P`, e.g. canonical, split or common): the smaller word
  `X ←(a u_0) U_0 → ⋯ → U_i = T = V_0 → ⋯ → V_j ←(v_j b) Y`;
* `Lcd`: the intermediate larger word with the completed left prefix, the central backward
  arrow `c : B_0 → T` and the original right suffix;
* `Occd`: for inputs with `w = eqToHom`, the smaller word `X ← A_0 → ⋯ → A_i = B_0 → ⋯ ← Y`;
* chain maps `LtoOd : L ⟶ 1`, `LtoIR : L ⟶ I R` (via `CD1.ins`), `Rhom` (maps of functorial
  prefixes, e.g. the common-prefix comparisons), `OcToRs : 1 ⟶ R_s`; every component is a
  genuine ordinary marked word map with identity external endpoints, and the squares are
  exactly the cotensor and tensor completion equations.
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite Simplicial
  MorphismProperty

universe v u v' u'

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Cons

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ParamSq
  StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Input StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Input.In StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Pref StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Chain
open StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.PosRun (QA dg oT tT oT_tT oT_comp oT_tens_comp dg_comp dg_id)
open StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement.Prefix (Run Prefix)
open StableAdams.GammaSpaceHomotopyTheory.ConstantCotensorPrefixCompletion.CotPre (canon canonMap)
open StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.MixedConv (we_of_tc we_of_tf)

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  (D : SimplicialModelData M)

/-! ### Pushes of level-`r` arrows into level `q` -/

/-- A push of level-`r` arrows to level-`q` arrows: functorial, preserving constant arrows. -/
structure Push (r q : ℕ) where
  map : ∀ {U V : M}, QA r U V → QA q U V
  map_comp : ∀ {U V W : M} (s : QA r U V) (t : QA r V W), map (s ≫ t) = map s ≫ map t
  map_dg : ∀ {U V : M} (a : U ⟶ V), map (dg r a) = dg q a

/-- The identity push. -/
def Push.id (q : ℕ) : Push (M := M) q q where
  map s := s
  map_comp _ _ := rfl
  map_dg _ := rfl

/-- The restriction of ordinary (`0`-level) arrows to constant `q`-arrows. -/
def Push.res (q : ℕ) : Push (M := M) 0 q where
  map s := ConstantPositiveRunCompletion.RunOrd.res q s
  map_comp s t := ConstantPositiveRunCompletion.RunOrd.res_comp s t
  map_dg a := ConstantPositiveRunCompletion.RunOrd.res_dg a

/-! ### Packaging into `(𝓜_cf)_q` -/

variable {q : ℕ}

/-- A bifibrant object as an object of `(𝓜_cf)_q`. -/
abbrev pk (q : ℕ) (U : M) (h : cfProperty M U) : Deg (McfS M) q :=
  toDeg q (⟨U, h⟩ : (cfProperty M).FullSubcategory)

/-- A `q`-arrow as an arrow of `(𝓜_cf)_q`. -/
def lq (q : ℕ) {U V : M} {hU : cfProperty M U} {hV : cfProperty M V} (s : QA q U V) :
    pk q U hU ⟶ pk q V hV := s

/-- The constant `q`-arrow of an ordinary map. -/
abbrev ld (q : ℕ) {U V : M} {hU : cfProperty M U} {hV : cfProperty M V} (a : U ⟶ V) :
    pk q U hU ⟶ pk q V hV := lq q (dg q a)

section Lemmas

variable {U U' V V' W' : M} {hU : cfProperty M U} {hU' : cfProperty M U'} {hV : cfProperty M V}
  {hV' : cfProperty M V'} {hW' : cfProperty M W'}

lemma lq_comp (s : QA q U V) (t : QA q V W') :
    lq q (hU := hU) (hV := hV) s ≫ lq q (hV := hW') t = lq q (s ≫ t) := rfl

lemma ld_comp (a : U ⟶ V) (b : V ⟶ W') :
    ld q (hU := hU) (hV := hW') (a ≫ b) = ld q (hV := hV) a ≫ ld q b := by
  unfold ld; rw [dg_comp]; rfl

lemma ld_id : ld q (hU := hU) (hV := hU) (𝟙 U) = 𝟙 _ := by
  unfold ld; rw [dg_id]; rfl

lemma ld_sq {a : U ⟶ V} {b : V ⟶ W'} {c : U ⟶ U'} {d : U' ⟶ W'} (h : a ≫ b = c ≫ d) :
    ld q (hU := hU) (hV := hV) a ≫ ld q (hV := hW') b = ld q (hV := hU') c ≫ ld q d := by
  rw [← ld_comp, ← ld_comp, h]

omit [SimplicialCategory M] in
lemma pk_congr (h : U = U') : pk q U hU = pk q U' hU' := by subst h; rfl

lemma ld_eqToHom (h : U = U') : ld q (hU := hU) (hV := hU') (eqToHom h) = eqToHom (pk_congr h) := by
  subst h; rw [eqToHom_refl, ld_id, eqToHom_refl]

lemma Wq_ld {a : U ⟶ V} (ha : weakEquivalences M a) :
    FixedWordRoofCompression.RC.Wq' (M := M) q (ld q (hU := hU) (hV := hV) a) :=
  ⟨InducedCategory.homMk a, ha, rfl⟩

lemma push_sq {r : ℕ} (π : Push (M := M) r q) {s : QA r U U'} {s' : QA r V V'} {a : U ⟶ V}
    {b : U' ⟶ V'} (h : s ≫ dg r b = dg r a ≫ s') :
    lq q (hU := hU) (hV := hU') (π.map s) ≫ ld q (hV := hV') b =
      ld q (hV := hV) a ≫ lq q (π.map s') := by
  change π.map s ≫ dg q b = dg q a ≫ π.map s'
  rw [← π.map_dg, ← π.map_dg, ← π.map_comp, h, π.map_comp]

lemma ld_heq {f : U ⟶ V} {g : U' ⟶ V'} (e₁ : U = U') (e₂ : V = V') (h : HEq f g) :
    HEq (ld q (hU := hU) (hV := hV) f) (ld q (hU := hU') (hV := hV') g) := by
  subst e₁ e₂; obtain rfl := eq_of_heq h; rfl

end Lemmas

omit [SimplicialCategory M] in
lemma eqToHom_we {U U' : M} (h : U = U') : weakEquivalences M (eqToHom h) := by
  subst h; exact (weakEquivalences M).id_mem _

/-! ### The constructions -/

/-- The underlying object of `M`. -/
abbrev ob (X : McfS M) : M := (show (cfProperty M).FullSubcategory from X).obj

lemma ob_cf (X : McfS M) : cfProperty M (ob X) := (show (cfProperty M).FullSubcategory from X).property

variable {r₁ r₂ i j : ℕ} {X Y : McfS M} {𝒞 : Type u'} [Category.{v'} 𝒞]
  (F : 𝒞 ⥤ In M r₁ r₂ i j (ob X) (ob Y)) (π₁ : Push (M := M) r₁ q) (π₂ : Push (M := M) r₂ q)

/-- **The original larger word.** -/
def Od : CD2 (FixedWordRoofCompression.RC.Wq' (M := M) q) 𝒞 i j (toDeg q X) (toDeg q Y) where
  P c l h := pk q ((F.obj c).A l) ((F.obj c).hA l h)
  S c l h := pk q ((F.obj c).B l) ((F.obj c).hB l h)
  pf c l h := lq q (π₁.map ((F.obj c).f l h))
  sf c l h := lq q (π₂.map ((F.obj c).g l h))
  a c := (ld q (hV := ob_cf X) (F.obj c).a : _ ⟶ toDeg q X)
  w c := ld q (F.obj c).w
  b c := (ld q (hU := ob_cf Y) (F.obj c).b : toDeg q Y ⟶ _)
  ha c := Wq_ld (F.obj c).ha
  hw c := Wq_ld (F.obj c).hw
  hb c := Wq_ld (F.obj c).hb
  vP φ l h := ld q ((F.map φ : In.Hom _ _).αA l h)
  vS φ l h := ld q ((F.map φ : In.Hom _ _).αB l h)
  hvP φ l h := Wq_ld ((F.map φ : In.Hom _ _).wA l h)
  hvS φ l h := Wq_ld ((F.map φ : In.Hom _ _).wB l h)
  nP φ l h := push_sq π₁ ((F.map φ : In.Hom _ _).sf l h)
  nS φ l h := push_sq π₂ ((F.map φ : In.Hom _ _).sg l h)
  na φ := (congrArg (dg q) (F.map φ : In.Hom _ _).sa).trans (dg_comp _ _)
  nw φ := ld_sq (F.map φ : In.Hom _ _).sw
  nb φ := (dg_comp _ _).symm.trans (congrArg (dg q) (F.map φ : In.Hom _ _).sb)
  iP c l h := by rw [F.map_id]; exact ld_id
  iS c l h := by rw [F.map_id]; exact ld_id
  mP φ ψ l h := by rw [F.map_comp]; exact ld_comp _ _
  mS φ ψ l h := by rw [F.map_comp]; exact ld_comp _ _

variable {D} in
lemma oT_hg {I I' : In M r₁ r₂ i j (ob X) (ob Y)} (P : Prefix (run D I)) (P' : Prefix (run D I'))
    {φ : Run.Hom (run D I) (run D I')} (ψ : Prefix.Hom φ P P') (l : ℕ) (h : l < i) :
    oT D r₁ (P.g l h) ≫ dg r₁ (ψ.c (l + 1) h) = dg r₁ (ψ.c l h.le) ≫ oT D r₁ (P'.g l h) := by
  rw [← oT_comp, ψ.hg, oT_tens_comp]

variable {D} in
lemma na_aux {I I' : In M r₁ r₂ i j (ob X) (ob Y)} (P : Prefix (run D I)) (P' : Prefix (run D I'))
    (φ : I ⟶ I') (ψ : Prefix.Hom (runHom D φ) P P') :
    P.u 0 (Nat.zero_le _) ≫ I.a = ψ.c 0 (Nat.zero_le _) ≫ P'.u 0 (Nat.zero_le _) ≫ I'.a :=
  calc P.u 0 _ ≫ I.a = P.u 0 _ ≫ ((φ : In.Hom _ _).αA 0 _ ≫ I'.a) :=
        congrArg (P.u 0 _ ≫ ·) (φ : In.Hom _ _).sa
    _ = (P.u 0 _ ≫ (φ : In.Hom _ _).αA 0 _) ≫ I'.a := (Category.assoc _ _ _).symm
    _ = (ψ.c 0 _ ≫ P'.u 0 _) ≫ I'.a := congrArg (· ≫ I'.a) (ψ.hu 0 (Nat.zero_le _)).symm
    _ = _ := Category.assoc _ _ _

lemma nb_aux {I I' : In M r₁ r₂ i j (ob X) (ob Y)} (φ : I ⟶ I') :
    (I.b ≫ v D I j le_rfl) ≫ (stM D φ j le_rfl).1 = I'.b ≫ v D I' j le_rfl :=
  calc (I.b ≫ v D I j le_rfl) ≫ (stM D φ j le_rfl).1
        = I.b ≫ (v D I j le_rfl ≫ (stM D φ j le_rfl).1) := Category.assoc _ _ _
    _ = I.b ≫ ((φ : In.Hom _ _).αB j le_rfl ≫ v D I' j le_rfl) :=
        congrArg (I.b ≫ ·) (stM D φ j le_rfl).2
    _ = (I.b ≫ (φ : In.Hom _ _).αB j le_rfl) ≫ v D I' j le_rfl := (Category.assoc _ _ _).symm
    _ = _ := congrArg (· ≫ v D I' j le_rfl) (φ : In.Hom _ _).sb

/-- **The smaller word of a functorial prefix**:
`X ←(a u_0) U_0 → ⋯ → U_i = T = V_0 → ⋯ → V_j ←(v_j b) Y`. -/
def Rcd (P : FP D F) : CD1 (FixedWordRoofCompression.RC.Wq' (M := M) q) 𝒞 i j (toDeg q X) (toDeg q Y) where
  P c l h := pk q ((P.P c).U l) ((P.P c).hU l h)
  S c l h := pk q (V D (F.obj c) l h) (V_cf D (F.obj c) l h)
  e c := pk_congr (P.P c).top
  pf c l h := lq q (π₁.map (oT D r₁ ((P.P c).g l h)))
  sf c l h := lq q (π₂.map (G D (F.obj c) l h))
  a c := (ld q (hV := ob_cf X) ((P.P c).u 0 (Nat.zero_le _) ≫ (F.obj c).a) : _ ⟶ toDeg q X)
  b c := (ld q (hU := ob_cf Y) ((F.obj c).b ≫ v D (F.obj c) j le_rfl) : toDeg q Y ⟶ _)
  ha c := Wq_ld ((weakEquivalences M).comp_mem _ _ (we_of_tf ((P.P c).hu 0 _)) (F.obj c).ha)
  hb c := Wq_ld ((weakEquivalences M).comp_mem _ _ (F.obj c).hb (we_of_tc (v_tc D _ j le_rfl)))
  vP φ l h := ld q ((P.m φ).c l h)
  vS φ l h := ld q (stM D (F.map φ) l h).1
  hvP φ l h := Wq_ld (StrongCotensorPrefixRefinement.Prefix.Prefix.Hom.weak _ l h)
  hvS φ l h := Wq_ld (stM_weak D (F.map φ) l h)
  nP φ l h := push_sq π₁ (oT_hg _ _ (P.m φ) l h)
  nS φ l h := push_sq π₂ (G_stM D (F.map φ) l h)
  nj {c c'} φ := Chain.CD1.conj_of_heq _ _ (ld_heq (P.P c).top (P.P c').top (by
    rw [(P.m φ).htop]; exact Chain.heq_conj _ _ _))
  na {c c'} φ := (congrArg (dg q) (na_aux (P.P c) (P.P c') (F.map φ) (P.m φ))).trans
    (dg_comp _ _)
  nb {c c'} φ := (dg_comp _ _).symm.trans (congrArg (dg q) (nb_aux D (F.map φ)))
  iP c l h := by rw [P.m_id]; exact ld_id
  iS c l h := by
    change ld q (stM D (F.map (𝟙 c)) l h).1 = 𝟙 _
    rw [F.map_id, stM_id]; exact ld_id
  mP φ ψ l h := by rw [P.m_comp]; exact ld_comp _ _
  mS φ ψ l h := by
    change ld q (stM D (F.map (φ ≫ ψ)) l h).1 = _
    rw [F.map_comp, stM_comp]; exact ld_comp _ _

/-! ### Auxiliary equations -/

section Aux

variable {D} {I I' : In M r₁ r₂ i j (ob X) (ob Y)}

lemma hgu_aux (P : Prefix (run D I)) (l : ℕ) (h : l < i) :
    oT D r₁ (P.g l h) ≫ dg r₁ (P.u (l + 1) h) = dg r₁ (P.u l h.le) ≫ I.f l h := by
  rw [← oT_comp, P.hg l h, oT_tens_comp]
  exact congrArg (dg r₁ (P.u l h.le) ≫ ·) (oT_tT _)

lemma na_id_aux (P P' : Prefix (run D I)) (ψ : Prefix.Hom (Run.Hom.id (run D I)) P P') :
    P.u 0 (Nat.zero_le _) ≫ I.a = ψ.c 0 (Nat.zero_le _) ≫ P'.u 0 (Nat.zero_le _) ≫ I.a :=
  calc P.u 0 _ ≫ I.a = (P.u 0 _ ≫ 𝟙 _) ≫ I.a := by rw [Category.comp_id]
    _ = (ψ.c 0 _ ≫ P'.u 0 _) ≫ I.a := congrArg (· ≫ I.a) (ψ.hu 0 (Nat.zero_le _)).symm
    _ = _ := Category.assoc _ _ _

lemma lw_aux (φ : I ⟶ I') (P : Prefix (run D I)) (P' : Prefix (run D I'))
    (ψ : Prefix.Hom (runHom D φ) P P') :
    (Input.In.c D I ≫ eqToHom P.top.symm) ≫ ψ.c i le_rfl =
      (φ : In.Hom _ _).αB 0 (Nat.zero_le _) ≫ Input.In.c D I' ≫ eqToHom P'.top.symm := by
  rw [ψ.htop]
  simp
  rw [reassoc_of% (c_zMap D φ)]

lemma lwu_aux (P : Prefix (run D I)) :
    (Input.In.c D I ≫ eqToHom P.top.symm) ≫ P.u i le_rfl = I.w := by
  rw [P.htop]
  simp

end Aux

/-! ### The intermediate word `L` -/

/-- **The intermediate larger word** `X ← U_0 → ⋯ → U_i = T ←c B_0 → ⋯ → B_j ← Y`. -/
def Lcd : CD2 (FixedWordRoofCompression.RC.Wq' (M := M) q) 𝒞 i j (toDeg q X) (toDeg q Y) where
  P := (Rcd D F π₁ π₂ (canonFP D F)).P
  S := (Od F π₁ π₂).S
  pf := (Rcd D F π₁ π₂ (canonFP D F)).pf
  sf := (Od F π₁ π₂).sf
  a := (Rcd D F π₁ π₂ (canonFP D F)).a
  w c := ld q (Input.In.c D (F.obj c) ≫ eqToHom (canon (run D (F.obj c))).top.symm)
  b := (Od F π₁ π₂).b
  ha := (Rcd D F π₁ π₂ (canonFP D F)).ha
  hw c := Wq_ld ((weakEquivalences M).comp_mem _ _ (we_of_tc (c_tc D _)) (eqToHom_we _))
  hb := (Od F π₁ π₂).hb
  vP := (Rcd D F π₁ π₂ (canonFP D F)).vP
  vS := (Od F π₁ π₂).vS
  hvP := (Rcd D F π₁ π₂ (canonFP D F)).hvP
  hvS := (Od F π₁ π₂).hvS
  nP := (Rcd D F π₁ π₂ (canonFP D F)).nP
  nS := (Od F π₁ π₂).nS
  na := (Rcd D F π₁ π₂ (canonFP D F)).na
  nw {c c'} φ := ld_sq (lw_aux (F.map φ) _ _ _)
  nb := (Od F π₁ π₂).nb
  iP := (Rcd D F π₁ π₂ (canonFP D F)).iP
  iS := (Od F π₁ π₂).iS
  mP := (Rcd D F π₁ π₂ (canonFP D F)).mP
  mS := (Od F π₁ π₂).mS

/-- **`L ⟶ 1`**: the prefix trivial fibrations and `p`, identities on the suffix. -/
def LtoOd : CD2.Hom (Lcd D F π₁ π₂) (Od F π₁ π₂) where
  η c :=
    { vP := fun l h => ld q ((canon (run D (F.obj c))).u l h)
      vS := fun l h => 𝟙 _
      hP := fun l h => Wq_ld (we_of_tf ((canon _).hu l h))
      hS := fun l h => (FixedWordRoofCompression.RC.Wq' (M := M) q).id_mem _
      nP := fun l h => push_sq π₁ (hgu_aux _ l h)
      nS := fun l h => (Category.comp_id _).trans (Category.id_comp _).symm
      na := dg_comp _ _
      nw := (ld_comp _ _).symm.trans ((congrArg (ld q) (lwu_aux _)).trans
        (Category.id_comp _).symm)
      nb := Category.comp_id _ }
  nP φ l h := ld_sq ((canonMap (runHom D (F.map φ))).hu l h)
  nS φ l h := (Category.comp_id _).trans (Category.id_comp _).symm

/-- **`L ⟶ I R`**: identities on the prefix, the tensor-completion legs `v_l` (with `v_0 = c`)
on the suffix. -/
def LtoIR : CD2.Hom (Lcd D F π₁ π₂) (Rcd D F π₁ π₂ (canonFP D F)).ins where
  η c :=
    { vP := fun l h => 𝟙 _
      vS := fun l h => ld q (v D (F.obj c) l h)
      hP := fun l h => (FixedWordRoofCompression.RC.Wq' (M := M) q).id_mem _
      hS := fun l h => Wq_ld (we_of_tc (v_tc D _ l h))
      nP := fun l h => (Category.comp_id _).trans (Category.id_comp _).symm
      nS := fun l h => push_sq π₂ (G_seam D (F.obj c) l h).symm
      na := (Category.id_comp _).symm
      nw := by
        change ld q (Input.In.c D (F.obj c) ≫ eqToHom (canon (run D (F.obj c))).top.symm) ≫ 𝟙 _ =
          ld q (Input.In.c D (F.obj c)) ≫ eqToHom (pk_congr (canon (run D (F.obj c))).top).symm
        rw [Category.comp_id, ld_comp (hV := T_cf D (F.obj c)), ld_eqToHom]
      nb := (ld_comp _ _).symm }
  nP φ l h := (Category.comp_id _).trans (Category.id_comp _).symm
  nS φ l h := ld_sq (stM D (F.map φ) l h).2.symm

/-! ### Maps of functorial prefixes -/

/-- **The smaller-word map of a map of functorial prefixes** (identity on the suffix). -/
def Rhom {P₁ P₂ : FP D F} (η : FPHom P₁ P₂) :
    CD1.Hom (Rcd D F π₁ π₂ P₁) (Rcd D F π₁ π₂ P₂) where
  η c :=
    { vP := fun l h => ld q ((η.η c).c l h)
      vS := fun l h => 𝟙 _
      hP := fun l h => Wq_ld (StrongCotensorPrefixRefinement.Prefix.Prefix.Hom.weak _ l h)
      hS := fun l h => (FixedWordRoofCompression.RC.Wq' (M := M) q).id_mem _
      nP := fun l h => push_sq π₁ (oT_hg _ _ (η.η c) l h)
      nS := fun l h => (Category.comp_id _).trans (Category.id_comp _).symm
      nj := Chain.CD1.conj_of_heq _ _ (by
        refine (ld_heq (P₁.P c).top (P₂.P c).top (f := (η.η c).c i le_rfl)
          (g := 𝟙 (V D (F.obj c) 0 (Nat.zero_le _))) (hU' := V_cf D (F.obj c) 0 (Nat.zero_le _))
          (hV' := V_cf D (F.obj c) 0 (Nat.zero_le _)) ?_).trans ?_
        · rw [(η.η c).htop]
          exact (Chain.heq_conj _ _ _).trans (heq_of_eq rfl)
        · exact heq_of_eq ld_id)
      na := (congrArg (dg q) (na_id_aux _ _ (η.η c))).trans (dg_comp _ _)
      nb := Category.comp_id _ }
  nP φ l h := ld_sq (η.nat φ l h)
  nS φ l h := (Category.comp_id _).trans (Category.id_comp _).symm

/-! ### The smaller original word and the section-preserving prefix -/

section Small

variable (e : ∀ c, (F.obj c).B 0 = (F.obj c).A i) (hw : ∀ c, (F.obj c).w = eqToHom (e c))

include hw in
lemma sw_heq {c c' : 𝒞} (φ : c ⟶ c') :
    HEq ((F.map φ : In.Hom _ _).αA i le_rfl) ((F.map φ : In.Hom _ _).αB 0 (Nat.zero_le _)) := by
  refine DegreewiseStandardLocalization.BwdIns.heq_of_conj (e c).symm (e c').symm ?_
  have hs := (F.map φ : In.Hom _ _).sw
  rw [hw, hw] at hs
  rw [← cancel_epi (eqToHom (e c)), reassoc_of% hs]
  simp

/-- **The smaller original word** `X ← A_0 → ⋯ → A_i = B_0 → ⋯ → B_j ← Y` of inputs whose
central backward arrow is an identity. -/
def Occd : CD1 (FixedWordRoofCompression.RC.Wq' (M := M) q) 𝒞 i j (toDeg q X) (toDeg q Y) where
  P := (Od F π₁ π₂).P
  S := (Od F π₁ π₂).S
  e c := pk_congr (e c).symm
  pf := (Od F π₁ π₂).pf
  sf := (Od F π₁ π₂).sf
  a := (Od F π₁ π₂).a
  b := (Od F π₁ π₂).b
  ha := (Od F π₁ π₂).ha
  hb := (Od F π₁ π₂).hb
  vP := (Od F π₁ π₂).vP
  vS := (Od F π₁ π₂).vS
  hvP := (Od F π₁ π₂).hvP
  hvS := (Od F π₁ π₂).hvS
  nP := (Od F π₁ π₂).nP
  nS := (Od F π₁ π₂).nS
  nj {c c'} φ := Chain.CD1.conj_of_heq _ _ (ld_heq (e c).symm (e c').symm (sw_heq F e hw φ))
  na := (Od F π₁ π₂).na
  nb := (Od F π₁ π₂).nb
  iP := (Od F π₁ π₂).iP
  iS := (Od F π₁ π₂).iS
  mP := (Od F π₁ π₂).mP
  mS := (Od F π₁ π₂).mS

lemma sec_g_aux (c : 𝒞) (l : ℕ) (h : l < i) :
    (F.obj c).f l h ≫ dg r₁ ((spl D F e hw c).sec (l + 1) h) =
      dg r₁ ((spl D F e hw c).sec l h.le) ≫ oT D r₁ ((spl D F e hw c).P.g l h) := by
  rw [← oT_tens_comp, (spl D F e hw c).hsg l h, oT_comp]
  exact congrArg (· ≫ dg r₁ ((spl D F e hw c).sec (l + 1) h)) (oT_tT _).symm

lemma sec_a_aux (c : 𝒞) : (F.obj c).a = (spl D F e hw c).sec 0 (Nat.zero_le _) ≫
    ((spl D F e hw c).P.u 0 (Nat.zero_le _) ≫ (F.obj c).a) := by
  rw [← Category.assoc, (spl D F e hw c).hsu 0 (Nat.zero_le _), Category.id_comp]

/-- **`1 ⟶ R_s`**: the sections `s_l` on the prefix and the tensor legs `v_l` on the suffix;
at the central vertex both are `c`. -/
def OcToRs : CD1.Hom (Occd F π₁ π₂ e hw) (Rcd D F π₁ π₂ (splitFP D F e hw)) where
  η c :=
    { vP := fun l h => ld q ((spl D F e hw c).sec l h)
      vS := fun l h => ld q (v D (F.obj c) l h)
      hP := fun l h => Wq_ld (we_of_tc ((spl D F e hw c).hsec l h))
      hS := fun l h => Wq_ld (we_of_tc (v_tc D _ l h))
      nP := fun l h => push_sq π₁ (sec_g_aux D F e hw c l h)
      nS := fun l h => push_sq π₂ (G_seam D (F.obj c) l h).symm
      nj := Chain.CD1.conj_of_heq _ _ (ld_heq (e c).symm (spl D F e hw c).P.top (by
        rw [(spl D F e hw c).htop]
        change HEq ((eqToHom (e c).symm ≫ Input.In.c D (F.obj c)) ≫ _) (Input.In.c D (F.obj c))
        rw [Category.assoc]
        exact Chain.heq_conj _ _ _))
      na := (congrArg (dg q) (sec_a_aux D F e hw c)).trans (dg_comp _ _)
      nb := (ld_comp _ _).symm }
  nP φ l h := ld_sq (splitFP_nsec D F e hw φ l h).symm
  nS φ l h := ld_sq (stM D (F.map φ) l h).2.symm

end Small

end StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Cons
