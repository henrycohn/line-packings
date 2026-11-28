module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0810

private def images : List Nat := [
  0x202d03090c929f51228a200d69b22f012ae408d68b26b0126e408d4b322ba30698da40229e7122f25101471991b30699ba8022a270127782054619cba30698de40229e7abc0454ae34c586b30698d240229e761a8a200568224fa8a3671812511899b0698da80229e71228c30096929f193c04552e34c586730699da8022a27101f59208cb2a27101f79208ca2a277c404552e34cd8654404652e34cdc699a8a20056821afa1a4a20056821af03c8a95ea33b608030698d240229e705d84552271a66e05cc2442ad2ae6e81af2408146114f04446652e55cdc899af0408146114f03c0454aa34c5860128e408d693171b400454aa34bd861224a200d78b1f5b48697d600229a7ac00454ae34bd8695c697d600229a7]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32400 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 5, 4, 3, 1, 0] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32401 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 5, 4, 3, 1, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32402 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 5, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32403 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 5, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (3, 0x859d0616740858d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32404 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 0, 5, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32405 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 5, 5, 4, 3, 1, 0] 4 13 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (13, 0x3059e16162c2859c0c18c0486301218b8305b40c18b84859f1216783059f0a16282858b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32406 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 5, 5, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32407 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 5, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32408 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 5, 5, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32409 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 0, 0, 5, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32410 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 2, 0, 0, 0, 5, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (23, 0x130c0848300118bcd42b500fa0ba3e82e50ad253e8300e9f9c341734c805c247a9491ea61c79f0b941d1c79f4a141e247aa471e7e22172c71e691a01686804d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32411 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 2, 0, 0, 0, 5, 5, 4, 3, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (6, 0x5a1b29587095619f148c3a46306918bcb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32412 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 2, 0, 0, 0, 5, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (75, 0x178abd721c51a871d6a1c71c8715721c59995d0562bfd58afe562b7158adb562bf558ada5622e1588b65622d508e5d561dd158773561dc9b87496e1d21b8702561c2978800721a25a86956a1a51b86755619f5a8717562c0158ade5622ed587756a1a399a02e562b7d588bc423be1587765e2229786d85e1d8178ace5e2af189f31562b75588ba4239bd787f65230ed48c3f52310548c405230f948c3d5230f118c2c4630a918c2b4630b518c2946312918c4846312518c1c46306d18be9462f9d18be8462fa918be6462f3918bcc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32413 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 0, 0, 5, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32414 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 0, 5, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32415 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 5, 5, 4, 3, 1, 0] 5 21 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (22, 0x8c16c5c872c721ca1b870c6e1d1db87016e1bfa305df6e19d1b866f86170e2864f861712087377c1bf5b866e821ccdf066e7c19cde8c45761cddd8733)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32416 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 5, 4, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32417 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 5, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32418 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 5, 5, 4, 3, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32419 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 5, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32420 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 5, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32421 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 5, 5, 4, 3, 1, 0] 4 9 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (1, 0x240bc4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32422 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 1, 0, 0, 2, 0, 0, 5, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32423 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 1, 0, 0, 2, 0, 0, 5, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32424 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 2, 0, 0, 5, 5, 4, 3, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32425 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 0, 5, 5, 4, 3, 1, 0] 6 47 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32426 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 5, 5, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32427 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 0, 5, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32428 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 5, 5, 4, 3, 1, 0] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32429 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 5, 5, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32430 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 2, 0, 0, 5, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32431 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 2, 0, 0, 5, 5, 4, 3, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32432 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 0, 5, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32433 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 0, 5, 5, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32434 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 2, 0, 0, 5, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32435 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 2, 0, 0, 5, 5, 4, 3, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32436 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 2, 2, 0, 0, 5, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32437 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 2, 0, 0, 5, 5, 4, 3, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32438 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 2, 0, 0, 5, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32439 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 0, 0, 5, 5, 4, 3, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0810
