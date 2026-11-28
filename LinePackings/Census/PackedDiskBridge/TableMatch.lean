module

public import LinePackings.Census.PackedDiskBridge.Certificates

/-! # Passing a packed census witness to the original terminal disk -/

public section
namespace LinePackings.Census.PackedDiskBridge

theorem SameLeaf.matched_of_isoAt {tab : List ℕ} {size K : ℕ} {s : RawState} {q : PackedDisk.PS}
    (h : SameLeaf s q) (i : Fin size) (hi : PackedDisk.LeafIsoAt tab K q i.val) :
    Matched tab size K s := by
  refine ⟨⟨rfl, rfl, rfl, ?_, rfl, rfl⟩, i.val, i.isLt, ?_⟩
  · change (s.faces.reverse.map packFace).reverse.map readFace = s.faces
    rw [← h.encoded]
    exact h.decoded
  · unfold PackedDisk.LeafIsoAt at hi ⊢
    rw [h.fresh, h.encoded] at hi
    exact hi

/-- A table entry can be used directly as soon as the raw disk is reached
in the packed traversal; the orientation and all corner equalities are
those of this particular leaf. -/
theorem matched_of_packed_census {N K K₀ size : ℕ} {tab : List ℕ} {s : RawState} {q : PackedDisk.PS}
    (census : PackedDisk.Census N K₀ tab) (ends : PackedDisk.TableEnds tab size)
    (hk : 0 < K) (hlo : K₀ ≤ K) (hhi : K ≤ N)
    (hr : PackedDisk.Reach (PackedDisk.mkPar N K) (PackedDisk.root (PackedDisk.mkPar N K)) q)
    (h : SameLeaf s q) : Matched tab size K s := by
  obtain ⟨i,hi⟩ := census.bounded ends hk hlo hhi hr h.terminal
  exact h.matched_of_isoAt i hi

end LinePackings.Census.PackedDiskBridge
