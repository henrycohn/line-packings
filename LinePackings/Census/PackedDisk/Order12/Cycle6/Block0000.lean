module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 6-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle6.Block0000

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g0 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 1, 1, 1, 0, 0, 0] 5 31 w = true :=
  ⟨unpackHints 6 15 76 [
      (5, 0x79db4bca081008a20997556685cad92040f68d795726deb030048768da3ca89357781802768d8dc899b0067556375b4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 1, 1, 0, 0, 0] 2 1 w = true :=
  ⟨unpackHints 6 15 76 [
      (3, 0x8bceaa5db2408042099551e2448adbc0c0768d2da0bab80664d23f5b4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 1, 1, 0, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 1, 0, 0, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 1, 0, 0, 2, 1, 0, 0] 6 63 w = true :=
  ⟨unpackHints 6 15 76 [
      (1, 0x756eb340ad92040f68e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 2, 1, 0, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 2, 1, 0, 0] 2 1 w = true :=
  ⟨unpackHints 6 15 76 [
      (2, 0x552d1230699b8c0f68db16ab83a6c3004875b4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 2, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 3, 1, 0, 2, 1, 0, 0] 5 31 w = true :=
  ⟨unpackHints 6 15 76 [
      (3, 0x934b6441757180275b4b446964d7571804f68d85d75338699b080768d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 3, 1, 0, 2, 1, 0, 0] 2 1 w = true :=
  ⟨unpackHints 6 15 76 [
      (1, 0x559f4120ad940c0768e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 1, 0, 2, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 1, 0, 2, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 2, 1, 0, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 2, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 3, 2, 1, 0, 0] 2 3 w = true :=
  ⟨unpackHints 6 15 76 [
      (2, 0xaae167190201193a0998a46c9d97571804a099)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 3, 2, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 3, 2, 1, 0, 0] 6 63 w = true :=
  ⟨unpackHints 6 15 76 [
      (1, 0x48e369b28a200ce2099)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 3, 2, 1, 0, 0] 3 1 w = true :=
  ⟨unpackHints 6 15 76 [
      (1, 0x85566758699b0802099)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 3, 3, 2, 1, 0, 0] 5 31 w = true :=
  ⟨unpackHints 6 15 76 [
      (5, 0x79db4bc9704080420992aeadbc26e30048768d795726dd3581802768da3ca89346bbc0c0768d8dc8fa28c01224df5b4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 3, 3, 2, 1, 0, 0] 2 1 w = true :=
  ⟨unpackHints 6 15 76 [
      (3, 0x8bceaa5cad920402099aacb0bb4ef92040f68d2da0d920c012a8f75b4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 3, 2, 1, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 4, 3, 2, 1, 0, 0] 4 15 w = true :=
  ⟨unpackHints 6 15 76 [
      (7, 0x8344895cefa2880a0b88344895cefa2880a09979d54bc9b0408042099a3c48934abbc0c0768d8dcefa28801224df5b42ae4dbc2ae30048768d795126dd7581802768d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 3, 2, 1, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 2, 1, 0, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 1, 0, 0] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 1, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackHints 6 15 76 [
      (5, 0x79e9792902011912099a3d1268af03008a768d85912688efa2880f5b42adb7848c01228f768d7964dba20600954768d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 0, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 0, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 1, 0, 0, 1, 0] 2 3 w = true :=
  ⟨unpackHints 6 15 76 [
      (2, 0x7a24d150c022ad1768d73269b10f1a2840768d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 1, 0, 0, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 1, 0, 1, 0, 0, 1, 0] 7 127 w = true :=
  ⟨unpackHints 6 15 76 [
      (1, 0x4b26e258c012a91f68d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 1, 0, 0, 1, 0] 5 14 w = true :=
  ⟨unpackHints 6 15 76 [
      (1, 0x449afa08f1b2880f68d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 3, 1, 0, 0, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 3, 1, 0, 0, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 4, 3, 1, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackHints 6 15 76 [
      (3, 0x79e34ba93361002f5b4b452c992ae3004af68d48eb37320601156f68d)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle6.Block0000
