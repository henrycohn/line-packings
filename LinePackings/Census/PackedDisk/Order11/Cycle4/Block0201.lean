module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0201

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8040 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 1, 1, 2, 0, 0, 2, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8041 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 1, 2, 0, 0, 2, 3, 1, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8042 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 2, 0, 0, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8043 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 1, 2, 0, 0, 2, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8044 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 2, 0, 0, 2, 3, 1, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8045 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 2, 0, 0, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8046 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 2, 0, 0, 2, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackHints 4 16 72 [
      (9, 0x720503008d54a913471ba898c98b30090c0a1498033a8a8a4b0c0aa32234cdca200c1ef70204e3008d54250019a3247541c540801f200204e3008d54250064201526185043a80b7420150408cf64a90b73)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8047 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 0, 2, 3, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8048 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 2, 2, 0, 0, 2, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8049 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 2, 2, 0, 0, 2, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8050 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 2, 2, 0, 0, 2, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8051 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 2, 2, 0, 0, 2, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8052 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 2, 0, 0, 2, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8053 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 2, 0, 0, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8054 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 0, 2, 2, 0, 0, 2, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8055 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 2, 2, 0, 0, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8056 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 2, 0, 0, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8057 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 2, 0, 2, 2, 0, 0, 2, 3, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8058 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 2, 2, 0, 0, 2, 3, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8059 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 2, 2, 0, 0, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8060 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 2, 0, 2, 2, 0, 0, 2, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8061 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 2, 2, 0, 0, 2, 3, 1, 1, 0] 7 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8062 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 2, 0, 0, 2, 3, 1, 1, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8063 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 0, 2, 3, 1, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8064 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 1, 2, 2, 0, 0, 2, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8065 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 2, 2, 0, 0, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8066 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 1, 2, 2, 0, 0, 2, 3, 1, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8067 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 2, 0, 0, 2, 3, 1, 1, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8068 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 2, 0, 0, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8069 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 2, 0, 0, 2, 3, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8070 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 2, 0, 0, 2, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8071 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 2, 2, 2, 0, 0, 2, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8072 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 2, 2, 2, 0, 0, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8073 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 2, 2, 2, 0, 0, 2, 3, 1, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8074 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 2, 2, 0, 0, 2, 3, 1, 1, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8075 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 2, 2, 0, 0, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8076 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 2, 0, 0, 2, 3, 1, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8077 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 2, 3, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8078 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 3, 2, 0, 0, 2, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8079 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 3, 2, 0, 0, 2, 3, 1, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0201
