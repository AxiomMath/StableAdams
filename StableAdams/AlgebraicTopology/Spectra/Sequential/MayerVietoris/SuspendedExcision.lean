module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CWComplex.SuspensionPushout
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CWComplex.CellPreservingMap
public import StableAdams.Topology.CWComplex.Classical.ReducedMappingCylinder.CWStructure
import StableAdams.Topology.Homotopy.Excision.CW.Span
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Suspended one-mono relative excision

**Relative excision for the actual suspended level-mono square.** Let
`A → C`, `A ↪ B` (monomorphic), `C → D`, `B → D` be an actual pushout square of pointed
simplicial sets. Realize it in the fixed model (`realPtCW`: Mathlib's realization with the cells
of the nondegenerate simplices) and apply `k ≥ 3` ordered reduced suspensions
(`iterSusp`). Write `B_k = Σᵏ|B|`, `A_k = Σᵏ|i|(Σᵏ|A|) ⊆ B_k`, `D_k = Σᵏ|D|`,
`C_k = Σᵏ|i'|(Σᵏ|C|) ⊆ D_k`. Then

* `D_k` is the pushout of the suspended realized square (`isPushout_iterSusp_real`; the canonical
  map `B_k ⊔_{A_k} C_k → D_k` is a homeomorphism);
* the actual map of pairs `e = Σᵏ|g'| : (B_k, A_k) → (D_k, C_k)` induces on the relative
  cube groups (`π_j`, `j = n + 3`, `RelHomotopyGroup.mapHom (n + 1)`) a bijection for
  `3 ≤ j < 2k - 2` and a surjection for `j = 2k - 2`.

Proof: the generic `squareExcision` for a pushout square of pointed Hausdorff CW complexes whose
first leg is a cell-preserving subcomplex inclusion and whose second leg is cellular, with all
non-basepoint cells of `B`, `C` in dimension `≥ k`: the square is presented as the span
`(univ ⊇ E) → univ` (`f₀`), `e` factors literally as
`(B_k, A_k) ≅ (B, E) → (D̃, M_f) → (B ⊔_E C, C) ≅ (D_k, C_k)` (`ePair_eq`), the middle maps being
the excision of `inclPairD_range` (high-cell theorem on the CW triad of `D̃`,
collapse) and the outer maps homeomorphisms of pairs.
-/

open CategoryTheory Limits Set Topology Topology.RelCWComplex
open scoped unitInterval

universe u

noncomputable section

set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision

open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.NDR StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.Susp StableAdams.GammaSpaceHomotopyTheory.ReducedCylinderSpanComparison.RedCyl
  StableAdams.GammaSpaceHomotopyTheory.ReducedCylinderCWStructure.CylCW StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup StableAdams.GammaSpaceHomotopyTheory.HighCellRelativeExcision

section Square

variable {PA PB PC PD : PtCW.{u}} (α : PA.Hom PB) (γ : PA.Hom PC) (β : PB.Hom PD)
  (δ : PC.Hom PD)

/-- The basepoint of `(B, α(A))`. -/
def ptA : range α.f := ⟨PB.x₀, PA.x₀, α.map_pt⟩

/-- The basepoint of `(D, δ(C))` (the same construction as `ptA`). -/
abbrev ptC : range δ.f := ptA δ

/-- **The actual map of pairs** `e = β : (B, α(A)) → (D, δ(C))`. -/
def ePair (hw : ∀ a, β.f (α.f a) = δ.f (γ.f a)) :
    BasedPairMap (range α.f) (range δ.f) (ptA α) (ptC δ) where
  toContinuousMap := β.f
  mapsTo' := by rintro _ ⟨a, rfl⟩; exact ⟨γ.f a, (hw a).symm⟩
  map_basepoint' := β.map_pt

@[simp] theorem ePair_apply (hw : ∀ a, β.f (α.f a) = δ.f (γ.f a)) (b : PB.X) :
    (ePair α γ β δ hw).toContinuousMap b = β.f b := rfl

theorem hw_of_isPushout
    (h : IsPushout (TopCat.ofHom γ.f) (TopCat.ofHom α.f) (TopCat.ofHom δ.f) (TopCat.ofHom β.f))
    (a : PA.X) : β.f (α.f a) = δ.f (γ.f a) :=
  (congrArg (fun φ => φ.hom a) h.w).symm

variable {α} (hα : IsSubcomplexInclusion α)

/-- The subcomplex `E = α(A)`. -/
def Esub : CWComplex.Subcomplex (univ : Set PB.X) := hα.sub.choose

theorem c₀_mem_Esub : PB.c₀ ∈ (Esub hα).I 0 := hα.sub.choose_spec.1

theorem range_eq_Esub : range α.f = (Esub hα : Set PB.X) := hα.sub.choose_spec.2

/-- `A ≃ₜ α(A)`. -/
def eAα : PA.X ≃ₜ range α.f := hα.closedEmbedding.isEmbedding.toHomeomorph

theorem eAα_symm_apply (a : PA.X) : (eAα hα).symm ⟨α.f a, mem_range_self a⟩ = a :=
  IsEmbedding.toHomeomorph_symm_apply _ a

theorem mem_Esub_iff (x : PB.X) : x ∈ (Esub hα : Set PB.X) ↔ x ∈ range α.f := by
  rw [range_eq_Esub hα]

/-- The basepoint of the span. -/
def a₀E : ASub (Esub hα) := ⟨⟨PB.x₀, mem_univ _⟩, (mem_Esub_iff hα _).2 ⟨PA.x₀, α.map_pt⟩⟩

/-- Reading a point of `E` in `A`. -/
def toAα (a : ASub (Esub hα)) : PA.X :=
  (eAα hα).symm ⟨a.1.1, (mem_Esub_iff hα a.1.1).1 a.2⟩

theorem continuous_toAα : Continuous (toAα hα) :=
  (eAα hα).symm.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
    (fun a => (mem_Esub_iff hα a.1.1).1 a.2))

theorem α_toAα (a : ASub (Esub hα)) : α.f (toAα hα a) = a.1.1 := by
  have := congrArg Subtype.val ((eAα hα).apply_symm_apply
    ⟨a.1.1, (mem_Esub_iff hα a.1.1).1 a.2⟩)
  exact this

theorem toAα_α (a : PA.X) (h : (⟨α.f a, mem_univ _⟩ : (univ : Set PB.X)) ∈ ASub (Esub hα)) :
    toAα hα ⟨⟨α.f a, mem_univ _⟩, h⟩ = a := by
  unfold toAα
  exact eAα_symm_apply hα a

/-- **The gluing map of the span**, `E → C`, `α a ↦ γ a`. -/
def fE : C(ASub (Esub hα), (univ : Set PC.X)) :=
  ⟨fun a => ⟨γ.f (toAα hα a), mem_univ _⟩, (γ.f.continuous.comp (continuous_toAα hα)).subtype_mk _⟩

theorem toAα_a₀ : toAα hα (a₀E hα) = PA.x₀ := by
  have : a₀E hα = ⟨⟨α.f PA.x₀, mem_univ _⟩, (mem_Esub_iff hα _).2 ⟨_, rfl⟩⟩ := by
    apply Subtype.ext; apply Subtype.ext; exact α.map_pt.symm
  rw [this, toAα_α]

theorem fE_a₀ : ((fE γ hα (a₀E hα) : univ) : PC.X) = PC.x₀ := by
  change γ.f (toAα hα (a₀E hα)) = _
  rw [toAα_a₀, γ.map_pt]

/-! #### The CW hypotheses of the span -/

theorem openCell_c₀ (P : PtCW.{u}) : openCell (C := (univ : Set P.X)) 0 P.c₀ = {P.x₀} := by
  rw [openCell_zero_eq_singleton, ← closedCell_zero_eq_singleton]; exact P.hc₀

theorem zeroCell_eq (P : PtCW.{u}) {k : ℕ} (hk : 1 ≤ k)
    (hP : ∀ m (c : cell (univ : Set P.X) m), (⟨m, c⟩ : Σ n, cell (univ : Set P.X) n) ≠ ⟨0, P.c₀⟩ →
      k ≤ m) (c : cell (univ : Set P.X) 0) : c = P.c₀ := by
  by_contra hc
  have := hP 0 c (fun h => hc (eq_of_heq (Sigma.mk.inj_iff.1 h).2))
  omega

theorem j₀_mem : openCell (C := ((Esub hα : Set PB.X))) 0
    (⟨PB.c₀, c₀_mem_Esub hα⟩ : cell ((Esub hα : Set PB.X)) 0) =
    {aX (a₀E hα)} := openCell_c₀ PB

theorem skeleton_E_sub {n : ℕ} {x : PB.X}
    (hx : x ∈ (skeleton ((Esub hα : Set PB.X)) n : Set PB.X)) :
    x ∈ (skeleton (univ : Set PB.X) n : Set PB.X) := by
  have hx' : x ∈ skeleton ((Esub hα : Set PB.X)) n := hx
  obtain ⟨m, hm, j, hj⟩ := CWComplex.mem_skeleton_iff.1 hx'
  have : x ∈ skeleton (univ : Set PB.X) n := CWComplex.mem_skeleton_iff.2 ⟨m, hm, j.1, hj⟩
  exact this

theorem fE_cellular (hαc : CellMap α.f) (hγ : IsCellular γ.f) (n : ℕ) (a : ASub (Esub hα))
    (ha : a.1.1 ∈ (skeleton ((Esub hα : Set PB.X)) n : Set PB.X)) :
    ((fE γ hα a : univ) : PC.X) ∈ (skeleton (univ : Set PC.X) n : Set PC.X) := by
  have h1 := skeleton_E_sub hα ha
  rw [← α_toAα hα a] at h1
  have h2 := hαc.reflect h1
  exact hγ _ ⟨_, h2, rfl⟩

end Square

/-! ### The pushout presentation -/

section Present

variable {PA PB PC PD : PtCW.{u}} {α : PA.Hom PB} (γ : PA.Hom PC) (β : PB.Hom PD)
  (δ : PC.Hom PD) (hα : IsSubcomplexInclusion α)

/-- `β` read on `univ`. -/
def βU : C((univ : Set PB.X), PD.X) := β.f.comp ⟨Subtype.val, continuous_subtype_val⟩

/-- `δ` read on `univ`. -/
def δU : C((univ : Set PC.X), PD.X) := δ.f.comp ⟨Subtype.val, continuous_subtype_val⟩

/-- `A ≃ₜ E`. -/
def eAE : PA.X ≃ₜ ASub (Esub hα) where
  toFun a := ⟨⟨α.f a, mem_univ _⟩, (mem_Esub_iff hα _).2 ⟨a, rfl⟩⟩
  invFun := toAα hα
  left_inv a := toAα_α hα a _
  right_inv a := by
    apply Subtype.ext; apply Subtype.ext
    exact α_toAα hα a
  continuous_toFun := ((α.f.continuous.subtype_mk _).subtype_mk _)
  continuous_invFun := continuous_toAα hα

/-- **The span presentation of the pushout square.** -/
theorem isPushout_present
    (h : IsPushout (TopCat.ofHom γ.f) (TopCat.ofHom α.f) (TopCat.ofHom δ.f) (TopCat.ofHom β.f)) :
    IsPushout (TopCat.ofHom (fE γ hα)) (TopCat.ofHom (sval (ASub (Esub hα))))
      (TopCat.ofHom (δU δ)) (TopCat.ofHom (βU β)) :=
  h.of_iso (TopCat.isoOfHomeo (eAE hα)) (TopCat.isoOfHomeo (Homeomorph.Set.univ PC.X).symm)
    (TopCat.isoOfHomeo (Homeomorph.Set.univ PB.X).symm) (Iso.refl _)
    (by
      ext a
      change γ.f a = γ.f (toAα hα (eAE hα a))
      rw [show toAα hα (eAE hα a) = a from (eAE hα).symm_apply_apply a])
    (by ext a; rfl) (by ext c; rfl) (by ext b; rfl)

/-- `Φ : B ⊔_E C ≃ₜ D`. -/
def Φ (h : IsPushout (TopCat.ofHom γ.f) (TopCat.ofHom α.f) (TopCat.ofHom δ.f)
    (TopCat.ofHom β.f)) : Pushout (fE γ hα) ≃ₜ PD.X :=
  homeoOfIsPushout _ (isPushout_present γ β δ hα h)

variable (h : IsPushout (TopCat.ofHom γ.f) (TopCat.ofHom α.f) (TopCat.ofHom δ.f)
    (TopCat.ofHom β.f))

theorem Φ_inB (b : (univ : Set PB.X)) : Φ γ β δ hα h (Pushout.inB _ b) = β.f b :=
  homeoOfIsPushout_inB _ _ b

theorem Φ_inX (c : (univ : Set PC.X)) : Φ γ β δ hα h (Pushout.inX _ c) = δ.f c :=
  homeoOfIsPushout_inX _ _ c

/-- `(B ⊔_E C, C) → (D, δ(C))`. -/
def ΦPair : BasedPairMap (subDp (fE γ hα)) (range δ.f) (ptDp (a₀E hα) (fE γ hα)) (ptC δ) where
  toContinuousMap := ⟨Φ γ β δ hα h, (Φ γ β δ hα h).continuous⟩
  mapsTo' := by
    rintro _ ⟨c, rfl⟩
    exact ⟨c.1, (Φ_inX γ β δ hα h c).symm⟩
  map_basepoint' := by
    change Φ γ β δ hα h (Pushout.inX _ (fE γ hα (a₀E hα))) = PD.x₀
    rw [Φ_inX, fE_a₀, δ.map_pt]

/-- `(D, δ(C)) → (B ⊔_E C, C)`. -/
def ΦPairInv : BasedPairMap (range δ.f) (subDp (fE γ hα)) (ptC δ) (ptDp (a₀E hα) (fE γ hα)) where
  toContinuousMap := ⟨(Φ γ β δ hα h).symm, (Φ γ β δ hα h).symm.continuous⟩
  mapsTo' := by
    rintro _ ⟨c, rfl⟩
    refine ⟨⟨c, mem_univ _⟩, ?_⟩
    change Pushout.inX _ ⟨c, mem_univ _⟩ = (Φ γ β δ hα h).symm (δ.f c)
    rw [Homeomorph.eq_symm_apply, Φ_inX]
  map_basepoint' := by
    change (Φ γ β δ hα h).symm PD.x₀ = Pushout.inX _ (fE γ hα (a₀E hα))
    rw [Homeomorph.symm_apply_eq, Φ_inX, fE_a₀, δ.map_pt]

theorem mapHom_ΦPair_bijective (n : ℕ) :
    Function.Bijective (RelHomotopyGroup.mapHom n (ΦPair γ β δ hα h)) :=
  mapHom_bijective_of_inverse _ (ΦPairInv γ β δ hα h)
    (BasedPairMap.ext (by ext x; exact (Φ γ β δ hα h).symm_apply_apply x))
    (BasedPairMap.ext (by ext x; exact (Φ γ β δ hα h).apply_symm_apply x)) n

/-- `(B, α(A)) → (univ, E)`. -/
def ψPair : BasedPairMap (range α.f) (ASub (Esub hα)) (ptA α) (a₀E hα) where
  toContinuousMap := ⟨fun x => ⟨x, mem_univ _⟩, continuous_id.subtype_mk _⟩
  mapsTo' := fun x hx => (mem_Esub_iff hα x).2 hx
  map_basepoint' := rfl

/-- `(univ, E) → (B, α(A))`. -/
def ψPairInv : BasedPairMap (ASub (Esub hα)) (range α.f) (a₀E hα) (ptA α) where
  toContinuousMap := ⟨Subtype.val, continuous_subtype_val⟩
  mapsTo' := fun x hx => (mem_Esub_iff hα x.1).1 hx
  map_basepoint' := rfl

theorem mapHom_ψPair_bijective (n : ℕ) :
    Function.Bijective (RelHomotopyGroup.mapHom n (ψPair hα)) :=
  mapHom_bijective_of_inverse _ (ψPairInv hα) (BasedPairMap.ext (by ext x; rfl))
    (BasedPairMap.ext (by ext x; rfl)) n

/-- **The original pair map factors literally through the excision of the span.** -/
theorem ePair_eq :
    ePair α γ β δ (hw_of_isPushout α γ β δ h) =
      (ΦPair γ β δ hα h).comp ((inclPairD (a₀E hα) (fE γ hα)).comp (ψPair hα)) := by
  apply BasedPairMap.ext; ext b
  exact (Φ_inB γ β δ hα h ⟨b, mem_univ _⟩).symm

end Present

/-! ### Excision for pushout squares of pointed CW complexes -/

/-- **Excision for an actual pushout square of pointed Hausdorff CW complexes** whose first leg
`α` is a cell-preserving subcomplex inclusion and whose second leg `γ` is cellular, with every
non-basepoint cell of `B` and of `C` of dimension `≥ k`, `k ≥ 3`: the actual map of pairs
`β : (B, α(A)) → (D, δ(C))` is bijective on `π_j` for `3 ≤ j < 2k - 2` and surjective for
`j = 2k - 2`. -/
theorem squareExcision {PA PB PC PD : PtCW.{u}} {α : PA.Hom PB} (γ : PA.Hom PC) (β : PB.Hom PD)
    (δ : PC.Hom PD) (hα : IsSubcomplexInclusion α) (hαc : CellMap α.f) (hγ : IsCellular γ.f)
    (h : IsPushout (TopCat.ofHom γ.f) (TopCat.ofHom α.f) (TopCat.ofHom δ.f) (TopCat.ofHom β.f))
    (k : ℕ) (hk : 3 ≤ k)
    (hB : ∀ m (c : cell (univ : Set PB.X) m),
      (⟨m, c⟩ : Σ n, cell (univ : Set PB.X) n) ≠ ⟨0, PB.c₀⟩ → k ≤ m)
    (hC : ∀ m (c : cell (univ : Set PC.X) m),
      (⟨m, c⟩ : Σ n, cell (univ : Set PC.X) n) ≠ ⟨0, PC.c₀⟩ → k ≤ m) :
    (∀ n : ℕ, n + 3 < 2 * k - 2 → Function.Bijective
      (RelHomotopyGroup.mapHom (n + 1) (ePair α γ β δ (hw_of_isPushout α γ β δ h)))) ∧
    (∀ n : ℕ, n + 3 = 2 * k - 2 → Function.Surjective
      (RelHomotopyGroup.mapHom (n + 1) (ePair α γ β δ (hw_of_isPushout α γ β δ h)))) := by
  have hk1 : 1 ≤ k := by omega
  have hE0 := c₀_mem_Esub hα
  obtain ⟨E1, E2⟩ := inclPairD_range (a₀E hα) (fE γ hα) ⟨PB.c₀, hE0⟩ (by
      rw [j₀_mem hα]; exact mem_singleton _)
    (fE_cellular γ hα hαc hγ) PC.c₀ (by rw [fE_a₀, openCell_c₀]; exact mem_singleton _) k hk
    (fun n c hc => hB n c (fun h' => by
      obtain ⟨rfl, h''⟩ := Sigma.mk.inj_iff.1 h'
      exact hc ((eq_of_heq h'') ▸ hE0)))
    (fun j => by
      have : j.1 = PB.c₀ := zeroCell_eq PB hk1 hB j.1
      change openCell (C := (univ : Set PB.X)) 0 j.1 = _
      rw [this, openCell_c₀]; rfl)
    (fun n j hn => hB n j.1 (fun h' => hn (congrArg Sigma.fst h')))
    (fun j => by rw [zeroCell_eq PC hk1 hC j, openCell_c₀, fE_a₀])
    (fun n j hn => hC n j (fun h' => hn (congrArg Sigma.fst h')))
  have hfac : ∀ n, RelHomotopyGroup.mapHom (n + 1) (ePair α γ β δ (hw_of_isPushout α γ β δ h)) =
      (RelHomotopyGroup.mapHom (n + 1) (ΦPair γ β δ hα h)).comp
        ((RelHomotopyGroup.mapHom (n + 1) (inclPairD (a₀E hα) (fE γ hα))).comp
          (RelHomotopyGroup.mapHom (n + 1) (ψPair hα))) := by
    intro n
    rw [RelHomotopyGroup.mapHom_comp, RelHomotopyGroup.mapHom_comp, ← ePair_eq]
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · rw [hfac, MonoidHom.coe_comp, MonoidHom.coe_comp]
    exact bij_comp3 (mapHom_ψPair_bijective hα _) (E1 n hn) (mapHom_ΦPair_bijective γ β δ hα h _)
  · rw [hfac, MonoidHom.coe_comp, MonoidHom.coe_comp]
    exact (mapHom_ΦPair_bijective γ β δ hα h _).2.comp
      ((E2 n hn).comp (mapHom_ψPair_bijective hα _).2)

/-! ### The realized suspended square -/

section Real

variable {A B C D : PtSSet.{u}} {g : A ⟶ C} {i : A ⟶ B} {i' : C ⟶ D} {g' : B ⟶ D}

/-- **The actual pair map** `e = Σᵏ|g'| : (Σᵏ|B|, Σᵏ|i|(Σᵏ|A|)) → (Σᵏ|D|, Σᵏ|i'|(Σᵏ|C|))` of the
`k`-suspended realized square. -/
def eReal (h : IsPushout g i i' g') [Mono (PtSSet.toSSet.map i)] (k : ℕ) :
    BasedPairMap (range ((ReducedSuspensionCWStructure.Susp.realHom i).iterSusp k).f)
      (range ((ReducedSuspensionCWStructure.Susp.realHom i').iterSusp k).f)
      (ptA ((ReducedSuspensionCWStructure.Susp.realHom i).iterSusp k)) (ptC ((ReducedSuspensionCWStructure.Susp.realHom i').iterSusp k)) :=
  ePair _ ((ReducedSuspensionCWStructure.Susp.realHom g).iterSusp k) ((ReducedSuspensionCWStructure.Susp.realHom g').iterSusp k) _
    (hw_of_isPushout _ _ _ _ (isPushout_iterSusp_real h k))

@[simp] theorem eReal_apply (h : IsPushout g i i' g') [Mono (PtSSet.toSSet.map i)] (k : ℕ)
    (b : (iterSusp k (realPtCW B)).X) :
    (eReal h k).toContinuousMap b = ((ReducedSuspensionCWStructure.Susp.realHom g').iterSusp k).f b := rfl

/-- **Suspended one-mono relative excision.** For an actual pushout square of pointed
simplicial sets `A → C`, `A ↪ B` (monomorphic), `C → D`, `B → D`, realized in the fixed model and
suspended `k ≥ 3` times (ordered reduced suspensions `Σᵏ`):

* the suspended realized square `A_k → C_k`, `A_k ↪ B_k`, `C_k → D_k`, `B_k → D_k` is a pushout
  in `TopCat` (so `D_k = Σᵏ|D|` is the pushout of the suspended square);
* the actual map of pairs `e = Σᵏ|g'| : (B_k, A_k) → (D_k, C_k)` (with `A_k = Σᵏ|i|(Σᵏ|A|)`,
  `C_k = Σᵏ|i'|(Σᵏ|C|)`) is an isomorphism on the relative groups `π_j` for `3 ≤ j < 2k - 2` and an
  epimorphism for `j = 2k - 2` (`j = n + 3`, `RelHomotopyGroup.mapHom (n + 1)`). -/
theorem suspendedOneMonoRelativeExcision (h : IsPushout g i i' g') [Mono (PtSSet.toSSet.map i)]
    (k : ℕ) (hk : 3 ≤ k) :
    IsPushout (TopCat.ofHom ((ReducedSuspensionCWStructure.Susp.realHom g).iterSusp k).f)
      (TopCat.ofHom ((ReducedSuspensionCWStructure.Susp.realHom i).iterSusp k).f)
      (TopCat.ofHom ((ReducedSuspensionCWStructure.Susp.realHom i').iterSusp k).f)
      (TopCat.ofHom ((ReducedSuspensionCWStructure.Susp.realHom g').iterSusp k).f) ∧
    (∀ n : ℕ, n + 3 < 2 * k - 2 →
      Function.Bijective (RelHomotopyGroup.mapHom (n + 1) (eReal h k))) ∧
    (∀ n : ℕ, n + 3 = 2 * k - 2 →
      Function.Surjective (RelHomotopyGroup.mapHom (n + 1) (eReal h k))) :=
  ⟨isPushout_iterSusp_real h k,
    squareExcision _ _ _ (iterSusp_realMono i k) (cellMap_iterSusp_realMono i k)
      (iterSusp_realMap_cellular g k) (isPushout_iterSusp_real h k) k hk
      (le_dim_of_ne_basepoint (realPtCW B) k) (le_dim_of_ne_basepoint (realPtCW C) k)⟩

end Real

end StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision
