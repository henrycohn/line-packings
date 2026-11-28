module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0132

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5280 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5281 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 2, 0, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5282 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5283 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5284 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5285 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5286 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5287 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5288 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5289 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5290 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5291 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5292 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5293 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5294 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5295 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5296 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 1, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5297 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 1, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5298 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5299 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5300 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5301 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5302 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨unpackHints 5 15 76 [
      (3, 0x1046a315095de98634010c28215495ded06354080492a0eb55a78bc5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5303 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5304 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5305 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5306 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackHints 5 15 76 [
      (8, 0x100868215495ded12512004692916855af9251008c4b3992a452b8635008c4821d4b4d6d92501008871992a5e2b98df01844b3912855ab12503080e920965522d0dfa11008a30d674d7118df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5307 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 3 w = true :=
  ⟨unpackHints 5 15 76 [
      (1, 0x1844a31d0b4d690635)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5308 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5309 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5310 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5311 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨unpackHints 5 15 76 [
      (2, 0x36ad3171006788b000005118e8a4677889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5312 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5313 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5314 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 0, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackHints 5 15 76 [
      (12, 0x88692916855af924d0104a71997a453396890104a71997a453396a7008c4b3912855ab124f10088a30d674d7118de201cc8185444aeb4dc223140a59d09a4674e1301844821d4b4d6dc5c20104692996a452f45c2231c09d948a44e3cdc20104a71997a45338ad60004471992a452b805e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5315 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5316 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5317 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5318 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackHints 5 15 76 [
      (9, 0x30044821d4b4d6d92271180c51113856ef8619100c4a31d0b4d69063350082a3250bbce9c67b1100a71917855b34681008c4b3992a452b876e100c8b3a12ab4ab0d94008c4a3250bbd2b85a011008619d5b4d710741)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5319 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 14 w = true :=
  ⟨unpackHints 5 15 76 [
      (5, 0x10468215495ded133e0104871992a5e2b930c010468215495ded076e000809298e8a467000b0104871992a5e2b8746)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0132
