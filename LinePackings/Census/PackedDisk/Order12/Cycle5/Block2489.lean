module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2489

private def images : List Nat := [
  0xa32434c6e0229e7bbe8022a434c58693ec022a834c586bb2434c6a0229e71224c200d75c1d51228e300978a9931224e30097a29915525661010408ce1008f9228c55a2701150309147c9b79204d7dea0341658204dada60339651220e3009792994ab9834cec022a27bc520232835cdc6732d45101381848a4520232c35cdc6646d4510137184830057ab892429919090c200d55c1d650092408d463a167dea022a476c10265a22011533be886d220122cf3cd44bc1d45c8cc200485ca8ebc0cd40804ab222011533bec85090c200d4941d7142a4019cb4ceccb204d7d24034165a204dbca003396565a2022a877c9027a04dbd24034165b9011a298233a69a090c200d25c1d65090c200d4941d634ae01228d7c544a0092408ca63a1704ae6121b47957089017a31461224fa090a200d283996342e01224d7d1448dde022a876c9028d9e022a876c90284a8cbb8cb40804bc24cab8cb4080495de01228d3c544951e0122cd3c544342e40090e6ca8aac24cb38cb408049090a200d5839967de2022a834cd867d22022ac34cd869d9834c680229e75090c200d7941d53326201151bbe88a0092408d663a0b12ac6011919a6aeac96eb40cd4080455220232c34cdc6332220114fbd24833aa40090dbc24aab992b40ca20048652c022a477c1025090c200d5941d690090408d4531d69090a200d683994a8090408d2531d68aa9661012408ce7d1579204c200d0a2a5661010408ce7d2e022a476c102bc9e01228d3c5443005361150451f78aad361014408ce819c8100969b15480904019d55cecc8b2c022a877c902809040199375a8a300516114e44a976008e3091454a169da0ca38cb40804]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99560 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 7, 7, 4, 0, 4, 0, 7, 6, 4, 1] 5 22 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (18, 0x691a20cae79163e402849803921f899c601133ce044f94399e70733e00c5ee204821428f4c042909060bea0a4968089f8009f85)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99561 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 7, 7, 4, 0, 4, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99562 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 7, 4, 0, 4, 0, 7, 6, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99563 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 8, 7, 4, 0, 4, 0, 7, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (32, 0x3b14d27c29a4f43f29d88533b109876291ce49dd16a7393928085a9b78d973196a71034516c66b994cd73318ac422f84165a9c14a893a1492762655b04cab649956d121f40221c924226c8844db9089b421136c4226d4783c10e876e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99564 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 8, 7, 4, 0, 4, 0, 7, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x7187d6e30fb1d9ac6babf0f5e43a2e30fe1c61fd38c3fe7187f2e30ffdc61fdb8c3ed7187dee30fb9d9ac8babf39757e56e51019ca20438c3f06e70ccd8d011b19693632cc6c65d4d8cc79b19849a28b76c6678d8cd08c562097c2166a63d2b8c1857183132239a6446e6b2b0bd716f2b19b55595864b2b0fda4e7c2e2dd7672a00c88dbd911c22cac305c5c0ac66d516670d3049fc599c3a98684d790ef099c6b599b3ab8c571717522e0fbe5b469eb3386d6670e2b3ad8552d50a429cd4853a290a75513e549c70a138e16271c274c392c98726930e4aa5b8eb4955f292abe12557e24aafb4955f48e70991ce0fa39c25453c7a8a78f914f2120aadc4350d682ab810556f20aadf4155ba82ab8905570a0aae3),
      (7, 0xbc8741c61fab8c3fc7187ece31029c61f9b8c3f4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99565 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 8, 7, 4, 0, 4, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99566 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 7, 4, 0, 4, 0, 7, 6, 4, 1] 5 22 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (26, 0x1f10c31f0a687f803ce30ff5c61fbb944041424c2f8863c4ce2fbdacf33e14cc3c2c3de09e70a14701428ea92abd52557ba4aaf64738268a78b514f1720aaca41559882ab2d05566a0aace)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99567 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 4, 0, 4, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99568 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 7, 4, 0, 4, 0, 7, 6, 4, 1] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (21, 0x4d2e628b3dd92e7dbe65179cb9f6e943ef52474ea410f44821e98f35a3167bbe3497b459eed292934724f0e24ded43c9408392870aec5a0e4a3c09746)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99569 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 4, 0, 4, 0, 7, 6, 4, 1] 10 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99570 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 4, 0, 7, 6, 4, 1] 8 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99571 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 7, 6, 4, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99572 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 0, 1, 4, 0, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99573 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 1, 4, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99574 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 1, 4, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99575 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 4, 0, 7, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99576 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 4, 0, 7, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99577 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 4, 0, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99578 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 1, 4, 0, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99579 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 1, 4, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99580 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 4, 0, 7, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99581 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 1, 4, 0, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99582 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 3, 0, 1, 4, 0, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99583 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 3, 0, 1, 4, 0, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99584 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 1, 4, 0, 7, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99585 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 1, 4, 0, 7, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99586 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 4, 0, 7, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99587 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 4, 0, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99588 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 0, 1, 4, 0, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99589 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 1, 4, 0, 7, 6, 4, 1] 8 223 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99590 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 0, 7, 6, 4, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99591 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99592 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99593 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 0, 0, 5, 0, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99594 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 5, 0, 7, 6, 4, 1] 4 13 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (3, 0x13e1cde743374e86fd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99595 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 5, 0, 7, 6, 4, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (18, 0x28c38fd1871ea30e45461c868c390508718a10e333e1cd67c39b4f8734a10d1f421a428c34cd18698a30d2f461cc68438dd08691)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99596 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 0, 7, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99597 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 5, 0, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99598 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 0, 5, 0, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99599 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 5, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2489
