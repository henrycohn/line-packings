module

public import LinePackings.Geometry.Circles.CircleReconstructions

/-! # Closed circle certificates with complete seed and sign coverage -/

@[expose] public section

namespace LinePackings.CircleEnclosures

open RationalBounds

variable {N : ℕ}

def preprocess (pattern : Fin N → Fin N → Option Bool) :
    List (GramCertificates.Action N) → GramCertificates.Box N → GramCertificates.Result N
  | [],B => .refined B
  | step :: rest,B => match step.apply pattern B with
    | .invalid => .invalid
    | .excluded => .excluded
    | .refined B' => preprocess pattern rest B'

theorem preprocess_sound {pattern : Fin N → Fin N → Option Bool} {actions : List (GramCertificates.Action N)}
    {X : Configuration 3 N} {c : ℝ} {G : GramCertificates.Box N} (hX : IsLinePacking X)
    (hreal : RealizesSignedGraph X c pattern) (hG : G.Mem X c) :
    (preprocess pattern actions G).Sound X c := by
  induction actions generalizing G with
  | nil => exact hG
  | cons step rest ih =>
    have h := step.sound hX hreal hG
    cases hstep : step.apply pattern G with
    | invalid => simp only [preprocess,hstep,GramCertificates.Result.Sound]
    | excluded => simp only [hstep,GramCertificates.Result.Sound] at h
    | refined B =>
      simpa only [preprocess,hstep] using ih (by simpa only [hstep,GramCertificates.Result.Sound] using h)

def checkSeedBranchTo (pattern : Fin N → Fin N → Option Bool) (next : PackingBox N → Bool)
    (G : GramCertificates.Box N) (seed : Fin 3 → Fin N) (negative : Bool) : Bool :=
  let V := seedBoxes G seed negative
  continueWith (fun B₀ =>
    continueWith (fun B₁ =>
      continueWith next (B₁.insert pattern (seed 2) (V 2)))
      (B₀.insert pattern (seed 1) (V 1)))
    ((PackingBox.empty G).insert pattern (seed 0) (V 0))

def checkSeedBranch (pattern : Fin N → Fin N → Option Bool) (steps : List (Reconstruction N))
    (G : GramCertificates.Box N) (seed : Fin 3 → Fin N) (negative : Bool) : Bool :=
  checkSeedBranchTo pattern (replay pattern steps) G seed negative

private theorem false_of_checkSeedBranchTo {pattern : Fin N → Fin N → Option Bool}
    {next : PackingBox N → Bool} {G : GramCertificates.Box N} {seed : Fin 3 → Fin N}
    {negative : Bool} {X : Configuration 3 N} {c : ℝ}
    (hX : IsLinePacking X) (hreal : RealizesSignedGraph X c pattern) (hG : G.Mem X c)
    (hboxes : ∀ i, (seedBoxes G seed negative i).Mem (X (seed i)))
    (hnext : ∀ B, B.Mem X c → next B = true → False)
    (hcheck : checkSeedBranchTo pattern next G seed negative = true) : False := by
  unfold checkSeedBranchTo at hcheck
  refine false_of_continueWith (PackingBox.insert_sound hX.1 hreal (PackingBox.mem_empty hG) (hboxes 0)) ?_ hcheck
  intro B₀ hB₀ hcheck₀
  refine false_of_continueWith (PackingBox.insert_sound hX.1 hreal hB₀ (hboxes 1)) ?_ hcheck₀
  intro B₁ hB₁ hcheck₁
  refine false_of_continueWith (PackingBox.insert_sound hX.1 hreal hB₁ (hboxes 2)) ?_ hcheck₁
  exact hnext

def checkSeedTo (pattern : Fin N → Fin N → Option Bool) (next : PackingBox N → Bool)
    (G : GramCertificates.Box N) (seed : Fin 3 → Fin N) : Bool :=
  if Function.Injective seed ∧ 0 < (seedAxis G seed).1 then
    if (seedRadicand G seed).2 < 0 then true else
      checkSeedBranchTo pattern next G seed false && checkSeedBranchTo pattern next G seed true
  else false

def checkSeed (pattern : Fin N → Fin N → Option Bool) (steps : List (Reconstruction N))
    (G : GramCertificates.Box N) (seed : Fin 3 → Fin N) : Bool :=
  checkSeedTo pattern (replay pattern steps) G seed

theorem false_of_checkSeedTo {pattern : Fin N → Fin N → Option Bool}
    {next : PackingBox N → Bool} {G : GramCertificates.Box N} {seed : Fin 3 → Fin N}
    {X : Configuration 3 N} {c : ℝ}
    (hX : IsLinePacking X) (hreal : RealizesSignedGraph X c pattern) (hG : G.Mem X c)
    (hnext : ∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (B : PackingBox N),
      IsLinePacking (U ∘ X) → RealizesSignedGraph (U ∘ X) c pattern →
      B.Mem (U ∘ X) c → next B = true → False)
    (hcheck : checkSeedTo pattern next G seed = true) : False := by
  unfold checkSeedTo at hcheck
  split at hcheck
  · rename_i hseed
    obtain ⟨hupper,U,negative,hboxes⟩ := exists_mem_seedBoxes hX hG hseed.1 hseed.2
    rw [ite_eq_right (not_lt_of_ge hupper)] at hcheck
    let Y : Configuration 3 N := fun i => U (X i)
    have hunit (i) : ‖Y i‖ = 1 := (U.norm_map _).trans (hX.1 i)
    have hY : IsLinePacking Y := by
      refine ⟨hunit,fun i j hij => ⟨U.injective.ne (hX.2 i j hij).1,?_⟩⟩
      intro he
      apply (hX.2 i j hij).2
      apply U.injective
      rw [map_neg]
      exact he
    have hgram (i j) : gram Y i j = gram X i j := U.inner_map_map _ _
    have hG' : G.Mem Y c := ⟨hG.1,fun i j => (hgram i j).symm ▸ hG.2 i j⟩
    have hreal' : RealizesSignedGraph Y c pattern := fun i j hij => (hgram i j).symm ▸ hreal i j hij
    have hnext' (B : PackingBox N) := hnext U B hY hreal'
    rcases Bool.and_eq_true_iff.mp hcheck with ⟨hp,hn⟩
    cases negative
    · exact false_of_checkSeedBranchTo hY hreal' hG' hboxes hnext' hp
    · exact false_of_checkSeedBranchTo hY hreal' hG' hboxes hnext' hn
  · contradiction

private theorem false_of_checkSeed {pattern : Fin N → Fin N → Option Bool}
    {steps : List (Reconstruction N)} {G : GramCertificates.Box N} {seed : Fin 3 → Fin N}
    {X : Configuration 3 N} {c : ℝ}
    (hX : IsLinePacking X) (hreal : RealizesSignedGraph X c pattern) (hG : G.Mem X c)
    (hcheck : checkSeed pattern steps G seed = true) : False :=
  false_of_checkSeedTo hX hreal hG (fun _ _ hY hreal' => false_of_replay hY hreal') hcheck

def restrictCoherence (B : GramCertificates.Box N) (pattern : Fin N → Fin N → Option Bool)
    (I : Interval) : GramCertificates.Box N :=
  ⟨I,fun i j => intersectInterval (B.entry i j) ((GramCertificates.initial pattern I).entry i j)⟩

private theorem mem_restrictCoherence {pattern : Fin N → Fin N → Option Bool}
    {B : GramCertificates.Box N} {I : Interval} {X : Configuration 3 N} {c : ℝ}
    (hX : IsLinePacking X) (hreal : RealizesSignedGraph X c pattern) (hB : B.Mem X c) (hI : Mem I c) :
    (restrictCoherence B pattern I).Mem X c :=
  ⟨hI,fun i j => mem_intersectInterval (hB.2 i j) ((GramCertificates.mem_initial hX.1 hreal hI).2 i j)⟩

def continueGram (next : GramCertificates.Box N → Bool) (result : GramCertificates.Result N) : Bool :=
  match result with
  | .invalid => false
  | .excluded => true
  | .refined B => next B

private theorem false_of_continueGram {next : GramCertificates.Box N → Bool}
    {result : GramCertificates.Result N} {X : Configuration 3 N} {c : ℝ} (h : result.Sound X c)
    (hnext : ∀ B, B.Mem X c → next B = true → False) (hcheck : continueGram next result = true) : False := by
  cases result with
  | invalid => exact Bool.false_ne_true hcheck
  | excluded => exact h
  | refined B => exact hnext B h hcheck

/-- A leaf supplies its scalar contractions. Splits cover both closed sides
of the coherence or Gram threshold, including their shared endpoint. -/
inductive CircleCertificate (N : ℕ) where
  | leaf (scalarSteps : List (GramCertificates.Action N))
  | split (mid : ℚ) (left right : CircleCertificate N)
  | splitEntry (i j : Fin N) (mid : ℚ) (left right : CircleCertificate N)

def CircleCertificate.checkBoxTo (pattern : Fin N → Fin N → Option Bool)
    (finish : GramCertificates.Box N → Bool) : CircleCertificate N → GramCertificates.Box N → Bool
  | .leaf actions,B =>
    if ∃ i j : Fin N, (B.entry i j).2 < (B.entry i j).1 then true
    else match preprocess pattern actions B with
      | .invalid => false
      | .excluded => true
      | .refined G => finish G
  | .split mid left right,B =>
    (decide (B.coherence.1 ≤ mid ∧ mid ≤ B.coherence.2) &&
      checkBoxTo pattern finish left (restrictCoherence B pattern (B.coherence.1,mid))) &&
      checkBoxTo pattern finish right (restrictCoherence B pattern (mid,B.coherence.2))
  | .splitEntry i j mid left right,B =>
    (decide (i ≠ j) && continueGram (checkBoxTo pattern finish left)
      (GramCertificates.tighten B i j ((B.entry i j).1,mid))) &&
    continueGram (checkBoxTo pattern finish right) (GramCertificates.tighten B i j (mid,(B.entry i j).2))

def CircleCertificate.checkBox (pattern : Fin N → Fin N → Option Bool) (seed : Fin 3 → Fin N)
    (steps : List (Reconstruction N)) : CircleCertificate N → GramCertificates.Box N → Bool :=
  CircleCertificate.checkBoxTo pattern (fun G => checkSeed pattern steps G seed)

def CircleCertificate.check (pattern : Fin N → Fin N → Option Bool) (seed : Fin 3 → Fin N)
    (steps : List (Reconstruction N)) (cert : CircleCertificate N) (I : Interval) : Bool :=
  cert.checkBox pattern seed steps (GramCertificates.initial pattern I)

theorem CircleCertificate.false_of_checkBoxTo {pattern : Fin N → Fin N → Option Bool}
    {finish : GramCertificates.Box N → Bool}
    {X : Configuration 3 N} {c : ℝ} {cert : CircleCertificate N} {B : GramCertificates.Box N}
    (hX : IsLinePacking X) (hreal : RealizesSignedGraph X c pattern) (hB : B.Mem X c)
    (hfinish : ∀ B, B.Mem X c → finish B = true → False)
    (hcheck : cert.checkBoxTo pattern finish B = true) : False := by
  induction cert generalizing B with
  | leaf actions =>
    simp only [CircleCertificate.checkBoxTo] at hcheck
    split at hcheck
    · rename_i hbad
      obtain ⟨i,j,hij⟩ := hbad
      exact not_mem_of_width_neg hij (hB.2 i j)
    · have h := preprocess_sound (actions := actions) hX hreal hB
      cases hs : preprocess pattern actions B with
      | invalid => simp only [hs,Bool.false_eq_true] at hcheck
      | excluded => simp only [hs,GramCertificates.Result.Sound] at h
      | refined G =>
        exact hfinish G (by simpa only [hs,GramCertificates.Result.Sound] using h)
          (by simpa only [hs] using hcheck)
  | split mid left right ihl ihr =>
    simp only [CircleCertificate.checkBoxTo,Bool.and_eq_true_iff] at hcheck
    rcases le_total c (mid:ℝ) with h | h
    · exact ihl (mem_restrictCoherence (I := (B.coherence.1,mid)) hX hreal hB ⟨hB.1.1,h⟩) hcheck.1.2
    · exact ihr (mem_restrictCoherence (I := (mid,B.coherence.2)) hX hreal hB ⟨h,hB.1.2⟩) hcheck.2
  | splitEntry i j mid left right ihl ihr =>
    simp only [CircleCertificate.checkBoxTo,Bool.and_eq_true_iff] at hcheck
    rcases le_total (gram X i j) (mid:ℝ) with h | h
    · exact false_of_continueGram
        (GramCertificates.tighten_sound (I := ((B.entry i j).1,mid)) hB ⟨(hB.2 i j).1,h⟩)
        (fun _ => ihl) hcheck.1.2
    · exact false_of_continueGram
        (GramCertificates.tighten_sound (I := (mid,(B.entry i j).2)) hB ⟨h,(hB.2 i j).2⟩)
        (fun _ => ihr) hcheck.2

theorem CircleCertificate.false_of_checkBox {pattern : Fin N → Fin N → Option Bool}
    {seed : Fin 3 → Fin N} {steps : List (Reconstruction N)}
    {X : Configuration 3 N} {c : ℝ} {cert : CircleCertificate N} {B : GramCertificates.Box N}
    (hX : IsLinePacking X) (hreal : RealizesSignedGraph X c pattern) (hB : B.Mem X c)
    (hcheck : cert.checkBox pattern seed steps B = true) : False :=
  cert.false_of_checkBoxTo hX hreal hB (fun _ => false_of_checkSeed hX hreal) hcheck

theorem CircleCertificate.false_of_check {pattern : Fin N → Fin N → Option Bool}
    {seed : Fin 3 → Fin N} {steps : List (Reconstruction N)}
    {X : Configuration 3 N} {c : ℝ} {cert : CircleCertificate N} {I : Interval}
    (hX : IsLinePacking X) (hreal : RealizesSignedGraph X c pattern) (hI : Mem I c)
    (hcheck : cert.check pattern seed steps I = true) : False :=
  cert.false_of_checkBox hX hreal (GramCertificates.mem_initial hX.1 hreal hI) hcheck

end LinePackings.CircleEnclosures
