/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.LocalSystem.TraceEpi
public import StableAdams.Topology.Sheaves.LocalSystem.TraceMorphism
public import StableAdams.Topology.Sheaves.LocalSystem.TraceSections
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Group-isomorphism frames and the unit morphism `F|_O ⟶ q_* C(-, G)`

Consider a sheaf `F` of abelian groups on `Y` whose germ maps are bijective on a basis
`Bs` of `O`, sections `S` with additive germ maps, and fix an abelian group `G`. Then:

* `rhoAddEquiv`, `rAddEquiv`: the sheet maps and restrictions of `locSysF` are additive equivalences;
* **`isoFrames G`**: the group isomorphisms `G ≃+ F_v` form a locally constant family on `O`; its frame covering
  `q : Tot(isoFrames G) → O` canonically trivialises `F` (at the frame `e`, `F_v ≅ G` via `e⁻¹`);
* **`unitFun`**, `isLocallyConstant_unitFun`, `unitCont`: for a section `x` of `F` over `upOpen V`,
  `z = (v, e) ↦ e⁻¹(x_v)` is a locally constant, hence continuous, `G`-valued function on `q⁻¹ V` (on a sheet
  over a basic set it is constant);
* **`unitMorph`**: these assemble to a morphism of presheaves of abelian groups `F|_O ⟶ q_* C(-, G)`, and
  `unitSheafMorph` is the same morphism between the sheaves `traceTgt` and `unitTgt`;
* **`nonempty_addEquiv_of_preconnected`**: on a preconnected `O`, all stalks are isomorphic as groups.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SheafComparison
  StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

section contG

variable (X : TopCat.{0}) (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]

/-- `U ↦ C(U, G)`. -/
def contGPresheaf : TopCat.Presheaf AddCommGrpCat.{0} X where
  obj U := AddCommGrpCat.of C((unop U : Opens X), G)
  map {U V} i := AddCommGrpCat.ofHom (ContinuousMap.compAddMonoidHom'
    ⟨fun x => ⟨x.1, i.unop.le x.2⟩, continuous_subtype_val.subtype_mk _⟩)
  map_id U := by ext f x; rfl
  map_comp i j := by ext f x; rfl

/-- Forgetting the groups gives Mathlib's presheaf of continuous maps to `G`. -/
def contGPresheafForgetIso : contGPresheaf X G ⋙ forget AddCommGrpCat.{0} ≅ TopCat.presheafToTop X (TopCat.of G) :=
  NatIso.ofComponents (fun U => Equiv.toIso
    { toFun := fun f => TopCat.ofHom (show C((unop U : Opens X), G) from f)
      invFun := fun g => (show C((unop U : Opens X), TopCat.of G) from g.hom)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })
    (fun i => by
      ext f
      rfl)

/-- **`U ↦ C(U, G)` is a sheaf of abelian groups.** -/
theorem contGPresheaf_isSheaf : (contGPresheaf X G).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat.{0})]
  exact TopCat.Presheaf.isSheaf_of_iso (contGPresheafForgetIso X G).symm (TopCat.sheafToTop (TopCat.of G)).2

end contG

variable {Y : TopCat.{0}} (F : TopCat.Sheaf AddCommGrpCat.{0} Y) (O : Opens Y) (Bs : Set (Opens Y))
  (hBs : ∀ U ∈ Bs, U ≤ O ∧ (U : Set Y).Nonempty)
  (hbasis : ∀ y ∈ O, ∀ W : Opens Y, y ∈ W → ∃ U ∈ Bs, y ∈ U ∧ U ≤ W)
  (S : Opens Y → Type) [∀ U, AddCommGroup (S U)] (φ : ∀ U, S U → F.1.obj (op U))
  (res : ∀ {U U' : Opens Y}, U' ≤ U → S U → S U')
  (hnat : ∀ (U U' : Opens Y) (h : U' ≤ U) (s : S U), φ U' (res h s) = F.1.map (homOfLE h).op (φ U s))
  (hbij : ∀ U ∈ Bs, ∀ (y : Y) (hy : y ∈ U), Function.Bijective (fun s => F.presheaf.germ U y hy (φ U s)))
  (hadd : ∀ U (a b : S U), φ U (a + b) = φ U a + φ U b)
  (G : Type) [AddCommGroup G]

/-- The sheet map as an additive equivalence. -/
def rhoAddEquiv (N : (locSysF F O Bs hBs hbasis S φ res hnat hbij).B) (v : O) (hv : v ∈ N.1) :
    S (preOpen O Bs N) ≃+ F.presheaf.stalk v.1 :=
  AddEquiv.mk' ((locSysF F O Bs hBs hbasis S φ res hnat hbij).ρ N v hv)
    (rho_add F O Bs hBs hbasis S φ res hnat hbij hadd N v hv)

lemma rhoAddEquiv_apply (N : (locSysF F O Bs hBs hbasis S φ res hnat hbij).B) (v : O) (hv : v ∈ N.1)
    (s : S (preOpen O Bs N)) :
    rhoAddEquiv F O Bs hBs hbasis S φ res hnat hbij hadd N v hv s =
      (locSysF F O Bs hBs hbasis S φ res hnat hbij).ρ N v hv s := rfl

/-- The restriction of sections between basic sets as an additive equivalence. -/
def rAddEquiv (N N' : (locSysF F O Bs hBs hbasis S φ res hnat hbij).B) (h : N'.1 ⊆ N.1) :
    S (preOpen O Bs N) ≃+ S (preOpen O Bs N') :=
  (rhoAddEquiv F O Bs hBs hbasis S φ res hnat hbij hadd N _
      (h ((locSysF F O Bs hBs hbasis S φ res hnat hbij).nonempty_of_mem _ N'.2).choose_spec)).trans
    (rhoAddEquiv F O Bs hBs hbasis S φ res hnat hbij hadd N' _
      ((locSysF F O Bs hBs hbasis S φ res hnat hbij).nonempty_of_mem _ N'.2).choose_spec).symm

lemma rAddEquiv_apply (N N' : (locSysF F O Bs hBs hbasis S φ res hnat hbij).B) (h : N'.1 ⊆ N.1)
    (s : S (preOpen O Bs N)) :
    rAddEquiv F O Bs hBs hbasis S φ res hnat hbij hadd N N' h s =
      (locSysF F O Bs hBs hbasis S φ res hnat hbij).r N N' h s :=
  ((locSysF F O Bs hBs hbasis S φ res hnat hbij).r_eq N N' h _
    ((locSysF F O Bs hBs hbasis S φ res hnat hbij).nonempty_of_mem _ N'.2).choose_spec s).symm

/-- **Group-isomorphism frames** `G ≃+ F_v` form a locally constant family. -/
def isoFrames : LocSys O where
  F v := G ≃+ F.presheaf.stalk v.1
  B := (locSysF F O Bs hBs hbasis S φ res hnat hbij).B
  isOpen_of_mem := (locSysF F O Bs hBs hbasis S φ res hnat hbij).isOpen_of_mem
  nonempty_of_mem := (locSysF F O Bs hBs hbasis S φ res hnat hbij).nonempty_of_mem
  basis := (locSysF F O Bs hBs hbasis S φ res hnat hbij).basis
  S N := G ≃+ S (preOpen O Bs N)
  ρ N v hv :=
    { toFun := fun e => e.trans (rhoAddEquiv F O Bs hBs hbasis S φ res hnat hbij hadd N v hv)
      invFun := fun e => e.trans (rhoAddEquiv F O Bs hBs hbasis S φ res hnat hbij hadd N v hv).symm
      left_inv := fun e => by ext g; simp
      right_inv := fun e => by ext g; simp }
  r N N' h e := e.trans (rAddEquiv F O Bs hBs hbasis S φ res hnat hbij hadd N N' h)
  compat N N' h v hv e := by
    ext g
    change rhoAddEquiv F O Bs hBs hbasis S φ res hnat hbij hadd N' v hv
        (rAddEquiv F O Bs hBs hbasis S φ res hnat hbij hadd N N' h (e g)) =
      rhoAddEquiv F O Bs hBs hbasis S φ res hnat hbij hadd N v (h hv) (e g)
    rw [rAddEquiv_apply]
    exact (locSysF F O Bs hBs hbasis S φ res hnat hbij).compat N N' h v hv (e g)

lemma isoFrames_ρ_apply (N : (locSysF F O Bs hBs hbasis S φ res hnat hbij).B) (v : O) (hv : v ∈ N.1)
    (E : (isoFrames F O Bs hBs hbasis S φ res hnat hbij hadd G).S N) (g : G) :
    (show G ≃+ F.presheaf.stalk v.1 from (isoFrames F O Bs hBs hbasis S φ res hnat hbij hadd G).ρ N v hv E) g =
      (locSysF F O Bs hBs hbasis S φ res hnat hbij).ρ N v hv ((show G ≃+ S (preOpen O Bs N) from E) g) := rfl

/-- The frame covering `q` of the isomorphism frames, as a map of spaces. -/
def isoCov : TopCat.of (isoFrames F O Bs hBs hbasis S φ res hnat hbij hadd G).Tot ⟶ TopCat.of O :=
  TopCat.ofHom ⟨(isoFrames F O Bs hBs hbasis S φ res hnat hbij hadd G).proj,
    (isoFrames F O Bs hBs hbasis S φ res hnat hbij hadd G).continuous_proj⟩

/-- **The unit function** `(v, e) ↦ e⁻¹(x_v)` on `q⁻¹ V`. -/
def unitFun (V : Opens (TopCat.of O)) (x : F.1.obj (op (upOpen O V)))
    (z : ((Opens.map (isoCov F O Bs hBs hbasis S φ res hnat hbij hadd G)).obj V :
      Set (TopCat.of (isoFrames F O Bs hBs hbasis S φ res hnat hbij hadd G).Tot))) : G :=
  z.1.2.symm (F.presheaf.germ (upOpen O V) z.1.1.1 (mem_upOpen O V z.2) x)

/-- **The unit function is locally constant**, hence continuous for any topology on `G`. -/
theorem isLocallyConstant_unitFun (V : Opens (TopCat.of O)) (x : F.1.obj (op (upOpen O V))) :
    IsLocallyConstant (unitFun F O Bs hBs hbasis S φ res hnat hbij hadd G V x) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  rintro ⟨⟨v₀, e₀⟩, hz₀⟩
  have hv₀ : v₀.1 ∈ upOpen O V := mem_upOpen O V hz₀
  obtain ⟨N, hN, hvN, -⟩ := (locSysF F O Bs hBs hbasis S φ res hnat hbij).basis v₀ Set.univ isOpen_univ (Set.mem_univ _)
  let s : S (preOpen O Bs ⟨N, hN⟩) := ((locSysF F O Bs hBs hbasis S φ res hnat hbij).ρ ⟨N, hN⟩ v₀ hvN).symm (F.presheaf.germ (upOpen O V) v₀.1 hv₀ x)
  have hs : F.presheaf.germ (preOpen O Bs ⟨N, hN⟩) v₀.1 (mem_preOpen O Bs hvN) (φ _ s) =
      F.presheaf.germ (upOpen O V) v₀.1 hv₀ x :=
    ((locSysF F O Bs hBs hbasis S φ res hnat hbij).ρ ⟨N, hN⟩ v₀ hvN).apply_symm_apply _
  obtain ⟨W, hvW, iP, iU, heq⟩ := F.presheaf.germ_eq v₀.1 _ hv₀ _ x hs
  let E₀ : (isoFrames F O Bs hBs hbasis S φ res hnat hbij hadd G).S ⟨N, hN⟩ := ((isoFrames F O Bs hBs hbasis S φ res hnat hbij hadd G).ρ ⟨N, hN⟩ v₀ hvN).symm e₀
  let T : Set ((Opens.map (isoCov F O Bs hBs hbasis S φ res hnat hbij hadd G)).obj V :
      Set (TopCat.of (isoFrames F O Bs hBs hbasis S φ res hnat hbij hadd G).Tot)) := {z | z.1 ∈ (isoFrames F O Bs hBs hbasis S φ res hnat hbij hadd G).sheet ⟨N, hN⟩ E₀ ∧ z.1.1.1 ∈ W}
  have hTo : IsOpen T :=
    (((isoFrames F O Bs hBs hbasis S φ res hnat hbij hadd G).isOpen_sheet _ _).preimage continuous_subtype_val).inter
      (W.isOpen.preimage (continuous_subtype_val.comp ((isoFrames F O Bs hBs hbasis S φ res hnat hbij hadd G).continuous_proj.comp continuous_subtype_val)))
  have hz₀T : (⟨⟨v₀, e₀⟩, hz₀⟩ : ((Opens.map (isoCov F O Bs hBs hbasis S φ res hnat hbij hadd G)).obj V :
      Set (TopCat.of (isoFrames F O Bs hBs hbasis S φ res hnat hbij hadd G).Tot))) ∈ T := ⟨(isoFrames F O Bs hBs hbasis S φ res hnat hbij hadd G).mem_sheet_self ⟨N, hN⟩ v₀ hvN e₀, hvW⟩
  -- the value on `T`
  have hval : ∀ z ∈ T, unitFun F O Bs hBs hbasis S φ res hnat hbij hadd G V x z = E₀.symm s := by
    rintro ⟨⟨w, e⟩, hz⟩ ⟨⟨hwN, he⟩, hwW⟩
    change e.symm (F.presheaf.germ (upOpen O V) w.1 (mem_upOpen O V hz) x) = E₀.symm s
    have hg : F.presheaf.germ (upOpen O V) w.1 (mem_upOpen O V hz) x =
        F.presheaf.germ (preOpen O Bs ⟨N, hN⟩) w.1 (iP.le hwW) (φ _ s) := by
      have := congrArg (F.presheaf.germ W w.1 hwW) heq
      rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply] at this
      exact this.symm
    rw [hg]
    change e = (isoFrames F O Bs hBs hbasis S φ res hnat hbij hadd G).ρ ⟨N, hN⟩ w hwN E₀ at he
    rw [he]
    change (E₀.trans (rhoAddEquiv F O Bs hBs hbasis S φ res hnat hbij hadd ⟨N, hN⟩ w hwN)).symm
      (rhoAddEquiv F O Bs hBs hbasis S φ res hnat hbij hadd ⟨N, hN⟩ w hwN s) = E₀.symm s
    exact congrArg E₀.symm ((rhoAddEquiv F O Bs hBs hbasis S φ res hnat hbij hadd ⟨N, hN⟩ w hwN).symm_apply_apply s)
  filter_upwards [hTo.mem_nhds hz₀T] with z hz
  rw [hval z hz, hval _ hz₀T]

/-- The unit function as a continuous map. -/
def unitCont [TopologicalSpace G] (V : Opens (TopCat.of O)) (x : F.1.obj (op (upOpen O V))) :
    C(((Opens.map (isoCov F O Bs hBs hbasis S φ res hnat hbij hadd G)).obj V :
      Opens (TopCat.of (isoFrames F O Bs hBs hbasis S φ res hnat hbij hadd G).Tot)), G) :=
  ⟨unitFun F O Bs hBs hbasis S φ res hnat hbij hadd G V x,
    (isLocallyConstant_unitFun F O Bs hBs hbasis S φ res hnat hbij hadd G V x).continuous⟩

variable [TopologicalSpace G] [IsTopologicalAddGroup G]

/-- The unit is additive. -/
lemma unitCont_add (V : Opens (TopCat.of O)) (a b : F.1.obj (op (upOpen O V))) :
    unitCont F O Bs hBs hbasis S φ res hnat hbij hadd G V (a + b) =
      unitCont F O Bs hBs hbasis S φ res hnat hbij hadd G V a +
        unitCont F O Bs hBs hbasis S φ res hnat hbij hadd G V b := by
  ext z
  change z.1.2.symm (F.presheaf.germ (upOpen O V) z.1.1.1 (mem_upOpen O V z.2) (a + b)) =
    z.1.2.symm (F.presheaf.germ (upOpen O V) z.1.1.1 (mem_upOpen O V z.2) a) +
      z.1.2.symm (F.presheaf.germ (upOpen O V) z.1.1.1 (mem_upOpen O V z.2) b)
  rw [map_add, map_add]

/-- **The unit morphism** `F|_O ⟶ q_* C(-, G)`. -/
def unitMorph :
    O.isOpenEmbedding.isOpenMap.functor.op ⋙ F.1 ⟶
      (TopCat.Presheaf.pushforward AddCommGrpCat.{0} (isoCov F O Bs hBs hbasis S φ res hnat hbij hadd G)).obj
        (contGPresheaf (TopCat.of (isoFrames F O Bs hBs hbasis S φ res hnat hbij hadd G).Tot) G) where
  app V := AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun x => unitCont F O Bs hBs hbasis S φ res hnat hbij hadd G
      (unop V) x) (unitCont_add F O Bs hBs hbasis S φ res hnat hbij hadd G (unop V)))
  naturality {V V'} j := by
    have key : ∀ (x : F.1.obj (op (upOpen O (unop V))))
        (z : ((Opens.map (isoCov F O Bs hBs hbasis S φ res hnat hbij hadd G)).obj (unop V') :
          Set (TopCat.of (isoFrames F O Bs hBs hbasis S φ res hnat hbij hadd G).Tot))),
        unitCont F O Bs hBs hbasis S φ res hnat hbij hadd G (unop V')
          (F.1.map (O.isOpenEmbedding.isOpenMap.functor.map j.unop).op x) z =
        unitCont F O Bs hBs hbasis S φ res hnat hbij hadd G (unop V) x ⟨z.1, j.unop.le z.2⟩ := by
      intro x z
      change z.1.2.symm (F.presheaf.germ (upOpen O (unop V')) z.1.1.1 (mem_upOpen O (unop V') z.2)
          (F.1.map (O.isOpenEmbedding.isOpenMap.functor.map j.unop).op x)) =
        z.1.2.symm (F.presheaf.germ (upOpen O (unop V)) z.1.1.1 (mem_upOpen O (unop V) (j.unop.le z.2)) x)
      rw [TopCat.Presheaf.germ_res_apply]
    ext x
    exact ContinuousMap.ext (key x)

/-- The target sheaf `q_* C(-, G)`. -/
def unitTgt : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of O) :=
  ⟨_, TopCat.Sheaf.pushforward_sheaf_of_sheaf (isoCov F O Bs hBs hbasis S φ res hnat hbij hadd G)
    (contGPresheaf_isSheaf (TopCat.of (isoFrames F O Bs hBs hbasis S φ res hnat hbij hadd G).Tot) G)⟩

/-- The unit morphism as a morphism of sheaves `F|_O ⟶ q_* C(-, G)`. -/
def unitSheafMorph : traceTgt F O ⟶ unitTgt F O Bs hBs hbasis S φ res hnat hbij hadd G :=
  ObjectProperty.homMk (unitMorph F O Bs hBs hbasis S φ res hnat hbij hadd G)

include Bs hBs hbasis S φ res hnat hbij hadd in
/-- **On a preconnected `O` all stalks are isomorphic as groups.** -/
theorem nonempty_addEquiv_of_preconnected [PreconnectedSpace O] (v w : O) :
    Nonempty (F.presheaf.stalk v.1 ≃+ F.presheaf.stalk w.1) := by
  have hlc : IsLocallyConstant fun u : O => (Nonempty (F.presheaf.stalk v.1 ≃+ F.presheaf.stalk u.1) : Prop) := by
    rw [IsLocallyConstant.iff_exists_open]
    intro u
    obtain ⟨N, hN, hu, -⟩ := (locSysF F O Bs hBs hbasis S φ res hnat hbij).basis u Set.univ isOpen_univ (Set.mem_univ _)
    refine ⟨N, (locSysF F O Bs hBs hbasis S φ res hnat hbij).isOpen_of_mem N hN, hu, fun u' hu' => ?_⟩
    have e : F.presheaf.stalk u.1 ≃+ F.presheaf.stalk u'.1 :=
      (rhoAddEquiv F O Bs hBs hbasis S φ res hnat hbij hadd ⟨N, hN⟩ u hu).symm.trans
        (rhoAddEquiv F O Bs hBs hbasis S φ res hnat hbij hadd ⟨N, hN⟩ u' hu')
    exact propext ⟨fun ⟨f⟩ => ⟨f.trans e.symm⟩, fun ⟨f⟩ => ⟨f.trans e⟩⟩
  have := hlc.apply_eq_of_preconnectedSpace v w
  have h : Nonempty (F.presheaf.stalk v.1 ≃+ F.presheaf.stalk v.1) := ⟨AddEquiv.refl _⟩
  rw [show (Nonempty (F.presheaf.stalk v.1 ≃+ F.presheaf.stalk v.1) : Prop) =
    Nonempty (F.presheaf.stalk v.1 ≃+ F.presheaf.stalk w.1) from this] at h
  exact h

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
