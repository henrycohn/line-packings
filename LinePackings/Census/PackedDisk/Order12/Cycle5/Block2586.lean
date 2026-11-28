module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2586

private def images : List Nat := [
  0x202d0309146494f1228a200ceb4d91012ae408cab45930126e408caa5991a30698da460114f122f251010a38ccb30699ba8601151012778204aa30cea30698de460114fabc0454ae71a62cb30698d2460114f61a8a2004eb4112a8a36718089288c9b0698da860114f1228c30090b494f93c04552e71a62c730699da8601151101f59208665951101f792086651517c404552e71a66c54404652e71a66e99a8a2004eb410da1a4a2004eb410d03c8a95ea919db0030698d2460114f05d845522f38d3305cc2442af6957381af24080ea308a04446652e92ae6e99af04080ea308a03c0454aa71a62c0128e408d0b498bb400454aa71a5ec1224a200d4bc58fb48697d6060114dac00454ae71a5ec95c697d6060114d]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103440 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 6, 7, 7, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (3, 0x859d0616740858d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103441 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103442 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 6, 7, 7, 6, 4, 1] 4 13 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (13, 0x3059e16162c2859c0c18c0486301218b8305b40c18b84859f1216783059f0a16282858b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103443 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 6, 7, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103444 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103445 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 6, 7, 7, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103446 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 0, 0, 6, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103447 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 2, 0, 0, 0, 6, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (23, 0x130c0848300118bcd42b500fa0ba3e82e50ad253e8300e9f9c341734c805c247a9491ea61c79f0b941d1c79f4a141e247aa471e7e22172c71e691a01686804d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103448 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 2, 0, 0, 0, 6, 7, 7, 6, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (6, 0x5a1b29587095619f148c3a46306918bcb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103449 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 2, 0, 0, 0, 6, 7, 7, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (75, 0x178abd721c51a871d6a1c71c8715721c59995d0562bfd58afe562b7158adb562bf558ada5622e1588b65622d508e5d561dd158773561dc9b87496e1d21b8702561c2978800721a25a86956a1a51b86755619f5a8717562c0158ade5622ed587756a1a399a02e562b7d588bc423be1587765e2229786d85e1d8178ace5e2af189f31562b75588ba4239bd787f65230ed48c3f52310548c405230f948c3d5230f118c2c4630a918c2b4630b518c2946312918c4846312518c1c46306d18be9462f9d18be8462fa918be6462f3918bcc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103450 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 0, 0, 6, 7, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103451 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103452 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 6, 7, 7, 6, 4, 1] 5 21 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (22, 0x8c16c5c872c721ca1b870c6e1d1db87016e1bfa305df6e19d1b866f86170e2864f861712087377c1bf5b866e821ccdf066e7c19cde8c45761cddd8733)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103453 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 6, 7, 7, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103454 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 6, 7, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103455 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 6, 7, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103456 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 6, 7, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103457 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103458 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 6, 7, 7, 6, 4, 1] 4 9 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (1, 0x240bc4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103459 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 1, 0, 0, 2, 0, 0, 6, 7, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103460 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 1, 0, 0, 2, 0, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103461 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 2, 0, 0, 6, 7, 7, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103462 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 0, 6, 7, 7, 6, 4, 1] 6 47 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103463 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 6, 7, 7, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103464 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103465 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 6, 7, 7, 6, 4, 1] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103466 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 6, 7, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103467 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 2, 0, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103468 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 2, 0, 0, 6, 7, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103469 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103470 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 0, 6, 7, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103471 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 2, 0, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103472 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 2, 0, 0, 6, 7, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103473 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 2, 2, 0, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103474 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 2, 0, 0, 6, 7, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103475 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 2, 0, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103476 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 0, 0, 6, 7, 7, 6, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103477 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 6, 7, 7, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103478 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103479 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2586
