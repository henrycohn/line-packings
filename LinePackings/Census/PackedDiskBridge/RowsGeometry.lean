module

public import LinePackings.Census.PackedDiskBridge.RowsIncidence
public import LinePackings.Geometry.Contact.ContactArcParameters
public import LinePackings.Census.ContactDegrees
public import LinePackings.Census.ContactEdges

/-! # Incident darts along a geometric peeling prefix -/

public section
namespace LinePackings.Census.PackedDiskBridge

theorem degree_le_five_of_realizes {N : ℕ} {Y : Configuration 3 N}
    (s : RawState) (realized : RealizesContactEdges Y s.edges)
    (pairs : (s.edges.map (fun e => orderedPair e.first e.second)).Nodup)
    (unit : ∀ i, ‖Y i‖ = 1) (hc : coherence Y < 1) (v : Nat) : degree s v ≤ 5 := by
  by_cases hv : v < N
  · exact (degree_le_card_contactNeighbors s realized pairs ⟨v,hv⟩).trans (card_contactNeighbors_le_five unit hc _)
  · have h : degree s v = 0 := by
      apply List.countP_eq_zero.mpr
      intro e he
      obtain ⟨i,j,hi,hj,_,_⟩ := realized e he
      simp only [Bool.or_eq_true,beq_iff_eq,hi,hj]
      omega
    omega

private theorem endpoints_mem {f : List Nat} {p : Nat × Nat} (hp : p ∈ boundaryEdges f) :
    p.1 ∈ f ∧ p.2 ∈ f := by
  rw [boundaryEdges_eq_map_directedBoundaryEdges] at hp
  obtain ⟨⟨a,b⟩,he,rfl⟩ := List.mem_map.mp hp
  obtain ⟨i,ha,hb⟩ := (mem_directedBoundaryEdges_iff f a b).mp he
  have ha' := ha ▸ List.get_mem f i
  have hb' := hb ▸ List.get_mem f (finRotate f.length i)
  rcases Nat.le_total a b with h | h
  · simpa only [orderedPair,Nat.min_eq_left h,Nat.max_eq_right h] using And.intro ha' hb'
  · simpa only [orderedPair,Nat.min_eq_right h,Nat.max_eq_left h] using And.intro hb' ha'

/-- A stored edge uses either two original boundary labels or two vertices of
a face already processed. First-appearance naming bounds both endpoint labels
in the disk and in the projective signed graph. -/
theorem assigned_endpoints (k : Nat) (s : RawState) (hl : 2*k ≤ s.nextVertex)
    (disk : s.diskEdges = ((initial k).diskEdges ++ s.faces.flatMap boundaryEdges).eraseDups)
    (signed : s.edges = (((initial k).diskEdges ++ s.faces.flatMap boundaryEdges).map (edgeCode k)).eraseDups)
    (assigned : ∀ f ∈ s.faces, ∀ a ∈ f, quotient k a < s.nextVertex-k) :
    (∀ e ∈ s.edges, e.first < s.nextVertex-k ∧ e.second < s.nextVertex-k) ∧
    (∀ e ∈ s.diskEdges, e.1 < s.nextVertex ∧ e.2 < s.nextVertex) := by
  have bound (p : Nat × Nat) (hp : p ∈ (initial k).diskEdges ++ s.faces.flatMap boundaryEdges) :
      quotient k p.1 < s.nextVertex-k ∧ quotient k p.2 < s.nextVertex-k := by
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨ha,hb⟩ := endpoints_mem (f := List.range (2*k)) h
      rw [List.mem_range] at ha hb
      exact ⟨by unfold quotient; split <;> omega,by unfold quotient; split <;> omega⟩
    · obtain ⟨f,hf,hp⟩ := List.mem_flatMap.mp h
      exact ⟨assigned f hf p.1 (endpoints_mem hp).1,assigned f hf p.2 (endpoints_mem hp).2⟩
  constructor
  · intro e he
    rw [signed,List.mem_eraseDups] at he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    obtain ⟨ha,hb⟩ := bound p hp
    change min (quotient k p.1) (quotient k p.2) < s.nextVertex-k ∧
      max (quotient k p.1) (quotient k p.2) < s.nextVertex-k
    omega
  · intro e he
    rw [disk,List.mem_eraseDups] at he
    obtain ⟨ha,hb⟩ := bound e he
    unfold quotient at ha hb
    split at ha <;> split at hb <;> omega

/-- Pass the directed disk-edge inventory and the geometric rule identifying the two
copies of an original cut edge to the corner count. -/
theorem incidence_of_named_darts {N k : Nat} (hk : 3 ≤ 2*k) (P : LinePacking 3 N)
    (S : Set (UnitSphere (Space 3))) (name : LiftedVertex N → Nat)
    (Y : Configuration 3 N) (s : RawState) (raw : List (Nat × Nat))
    (hraw : s.edges = (raw.map (edgeCode k)).eraseDups)
    (hreal : RealizesContactEdges Y s.edges)
    (hregion : (s.regions.flatMap boundaryEdges).Nodup)
    (htrace : List.Disjoint (s.regions.flatMap directedBoundaryEdges) (s.faces.flatMap directedBoundaryEdges) ∧
      (s.faces.flatMap directedBoundaryEdges).Nodup ∧
      (∀ a b, (a,b) ∈ s.regions.flatMap directedBoundaryEdges → orderedPair a b ∈ (initial k).diskEdges →
        (a,b) ∈ directedBoundaryEdges (List.range (2*k))) ∧
      (∀ a b, (a,b) ∈ s.faces.flatMap directedBoundaryEdges → orderedPair a b ∈ (initial k).diskEdges →
        (a,b) ∈ directedBoundaryEdges (List.range (2*k))))
    (stored : ∀ a b, (a,b) ∈ (s.faces ++ s.regions).flatMap directedBoundaryEdges → orderedPair a b ∈ raw)
    (meaning : ∀ a b, (a,b) ∈ (s.faces ++ s.regions).flatMap directedBoundaryEdges →
      ∃ e : ContactDart P, name e.fst = a ∧ name e.snd = b ∧ sphereContactArc P e ⊆ closure S)
    (aliases : ∀ e f : ContactDart P, sphereContactArc P e ⊆ closure S → sphereContactArc P f ⊆ closure S →
      orderedPair (quotient k (name e.fst)) (quotient k (name e.snd)) =
        orderedPair (quotient k (name f.fst)) (quotient k (name f.snd)) →
      orderedPair (name e.fst) (name e.snd) = orderedPair (name f.fst) (name f.snd) ∨
        orderedPair (name e.fst) (name e.snd) ∈ (initial k).diskEdges ∧
          orderedPair (name f.fst) (name f.snd) ∈ (initial k).diskEdges) (v : Nat) :
    corners k s v + frontierCorners k s v ≤ degree s v := by
  apply corners_add_frontier_le_of_trace hk s hregion htrace.1 htrace.2.1 _ _ _ _ v
  · intro e he
    obtain ⟨i,j,hi,hj,hne,_⟩ := hreal e he
    exact fun eqv => hne (Fin.ext (hi.symm.trans (eqv.trans hj)))
  · intro a b hab
    rw [hraw,List.mem_eraseDups]
    exact List.mem_map_of_mem (stored a b hab)
  · intro a b c d hab hcd hkey
    obtain ⟨e,rfl,rfl,he⟩ := meaning a b hab
    obtain ⟨f,rfl,rfl,hf⟩ := meaning c d hcd
    exact aliases e f he hf hkey
  · intro a b h hi
    rw [List.flatMap_append,List.mem_append] at h
    exact h.elim (fun hf => htrace.2.2.2 a b hf hi) (fun hw => htrace.2.2.1 a b hw hi)

end LinePackings.Census.PackedDiskBridge
