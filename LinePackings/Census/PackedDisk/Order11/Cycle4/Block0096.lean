module

public import LinePackings.Census.PackedDisk.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0096

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3840 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 5, 2, 1, 0, 1, 0, 1, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3841 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 1, 0, 1, 0, 1, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3842 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 1, 0, 1, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3843 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 1, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3844 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3845 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3846 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3847 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3848 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 1, 1, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3849 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 1, 0, 0, 1, 1, 0, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3850 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 1, 0, 0, 1, 1, 0, 1, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3851 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 2, 1, 0, 0, 1, 1, 0, 1, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3852 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 1, 0, 0, 1, 1, 0, 1, 1, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3853 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 1, 1, 0, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3854 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 1, 1, 0, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3855 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 1, 0, 0, 1, 1, 0, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3856 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 0, 1, 1, 0, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3857 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 3, 1, 0, 0, 1, 1, 0, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3858 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 1, 0, 0, 1, 1, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3859 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 1, 0, 0, 1, 1, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3860 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 3, 1, 0, 0, 1, 1, 0, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3861 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 1, 0, 0, 1, 1, 0, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3862 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 1, 0, 0, 1, 1, 0, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3863 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 1, 1, 0, 1, 1, 0] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3864 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 1, 0, 1, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3865 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 1, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3866 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3867 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 1, 1, 0, 1, 1, 0] 6 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3868 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 1, 0, 1, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3869 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 1, 1, 0, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3870 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 2, 1, 0, 1, 1, 0, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3871 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 1, 0, 1, 1, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3872 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 1, 0, 1, 1, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3873 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 1, 0, 1, 1, 0, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3874 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 1, 0, 1, 1, 0, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3875 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 1, 0, 1, 1, 0, 1, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3876 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 1, 1, 0, 1, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3877 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0, 1, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3878 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3879 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 1, 1, 0, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0096
