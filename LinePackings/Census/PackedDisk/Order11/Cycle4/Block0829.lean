module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0829

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33160 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 0, 4, 5, 2, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33161 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 4, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33162 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 0, 2, 3, 0, 4, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33163 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 2, 3, 0, 4, 5, 2, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33164 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 3, 0, 4, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33165 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33166 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 0, 4, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33167 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 1, 2, 3, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33168 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 1, 2, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33169 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 2, 3, 0, 4, 5, 2, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33170 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 3, 0, 4, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33171 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33172 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33173 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 0, 4, 5, 2, 1] 3 4 w = true :=
  ⟨unpackHints 4 16 72 [
      (3, 0x720503008d92a9134d9a04e3008d82a90cf09009452051619d0cf0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33174 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 1, 0, 0, 3, 3, 0, 4, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33175 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 1, 0, 0, 3, 3, 0, 4, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33176 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 0, 3, 3, 0, 4, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33177 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 3, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33178 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 0, 3, 3, 0, 4, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33179 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 3, 0, 4, 5, 2, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33180 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 3, 0, 4, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33181 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 1, 0, 1, 0, 3, 3, 0, 4, 5, 2, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33182 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 3, 3, 0, 4, 5, 2, 1] 6 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33183 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 3, 3, 0, 4, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33184 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33185 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 3, 3, 0, 4, 5, 2, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33186 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 3, 0, 4, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33187 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 3, 3, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33188 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 3, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33189 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 3, 3, 0, 4, 5, 2, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33190 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 3, 0, 4, 5, 2, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33191 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 3, 0, 4, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33192 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 3, 3, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33193 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33194 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 3, 0, 4, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33195 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 3, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33196 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 3, 3, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33197 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 3, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33198 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 3, 0, 4, 5, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33199 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 4, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0829
