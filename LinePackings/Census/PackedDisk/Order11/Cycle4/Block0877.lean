module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0877

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35080 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35081 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 4, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35082 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 1, 0, 4, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35083 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 1, 0, 4, 5, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35084 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35085 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35086 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 4, 5, 5, 2, 1] 4 8 w = true :=
  ⟨unpackHints 4 16 72 [
      (3, 0x78912510158198134a809125101571980cea8a04c3009572a50cea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35087 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35088 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 0, 2, 0, 4, 5, 5, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35089 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35090 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 2, 0, 4, 5, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35091 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 2, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35092 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35093 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35094 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 2, 0, 0, 2, 0, 4, 5, 5, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35095 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 2, 0, 0, 2, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35096 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 2, 0, 4, 5, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35097 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 2, 0, 0, 2, 0, 4, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35098 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 0, 2, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35099 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 2, 0, 4, 5, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35100 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 0, 2, 0, 4, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35101 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 4, 2, 0, 0, 2, 0, 4, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35102 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 2, 0, 4, 5, 5, 2, 1] 6 54 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35103 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 2, 0, 4, 5, 5, 2, 1] 5 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35104 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 4, 5, 5, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35105 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 2, 0, 4, 5, 5, 2, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35106 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 0, 4, 5, 5, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35107 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 1, 0, 2, 0, 4, 5, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35108 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 1, 0, 2, 0, 4, 5, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35109 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 2, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35110 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 2, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35111 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 1, 0, 2, 0, 4, 5, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35112 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 1, 0, 2, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35113 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 1, 0, 2, 0, 4, 5, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35114 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 2, 0, 4, 5, 5, 2, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35115 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 2, 0, 4, 5, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35116 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 4, 1, 0, 2, 0, 4, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35117 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 2, 0, 4, 5, 5, 2, 1] 7 111 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35118 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 4, 5, 5, 2, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35119 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 4, 5, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0877
