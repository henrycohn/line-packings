module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0614

private def images : List Nat := [
  0x1221651013719941221651014719921221751013719940115282054619d612215510167199285aad122477a88033a37200556a24a121d6200d38b28a820409daa453ced12216200d35ba8c01194408d35bad001154408d19b2ce01152408d78b28e12215718125119633a772004d8228a01152718556a21633a35200576a24a01196408d35bab0121d5200d38b2ca12215200d35bacc33ad52004d8224a122167181251194928807d6c2441a701156408d19b2ae01154408d78b26e40804bc24aa3cedb41026d640229e732040bc244551ed9008a408d48b2ce02046bca0eaacad4095281814611d630048b30947aa33628808da82449e7819d6408146115230048b3092a29f1bd24a3c582011c9819d64081361154a99d640811611520288c8da6eaa467999d64081461150849026de80229e7619d5200578224a69a1540816711521da8c4cdc401a0b8808a71854921b7999d72004d8228a6891281814511d66008a7185492217899d5200576a24a]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24560 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 3, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (32, 0x4816409f51048134120470481181204a1e7f9009f5b04812c1204f0481402c1c90e83e42c1b90b070c79fe3027d60641b40b06d4641b3143a3441f810481583a0fb0481502c1be027d7409f5a04816c12052027d4c09f50)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24561 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24562 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 3, 1, 0] 4 9 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (40, 0x4817409f520459681165b4e5639395870480e012036027d70120342053ed19b450457d52e6bb30bc98b208c466d2c115f24b9afcc235a2c7ce119b4a0457cd0a5f93c887891ece3a5394115ff359d0c814e6205390814e5308c78814e7308c7c8191a2c7c28a1d23247b1081919)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24563 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 6, 5, 2, 0, 0, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24564 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 6, 5, 2, 0, 0, 4, 3, 1, 0] 5 22 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (4, 0x5217a4b1f0c5458d9485ea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24565 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 5, 2, 0, 0, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24566 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 6, 7, 6, 5, 2, 0, 0, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (56, 0x8a5e8e68db9847e1611f8b9a3811e0626827d85d0d849618e2485a38a5e95f8dbf847e4a11f9a7e3825e0628827d8dd0d866618f9885af725225f8dc68e7a3239ea17e3839e062a8e7a79d0d83661981885d88a5e91f8dbe847e3e11f977e3821e0627827d89d0d856618f5885ae725221f8dc56e7a19b9e9d7e3835e06296a47a1d0d8272521db9e6d6e79eda91f066197d885d75c59b161216)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24567 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 7, 6, 5, 2, 0, 0, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24568 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 7, 6, 5, 2, 0, 0, 4, 3, 1, 0] 5 15 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (33, 0x2297729a36eab93f0847e2668e05a418da905ecaa7ce670d7e9218b658639921692297737e370211f90847e61f8e0aa417b6a9f3a9c35fd9863f6216c1c940c7e371e39e8b8e7a81f8e0fa417ba811929c35f648631661989885da)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24569 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 6, 5, 2, 0, 0, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24570 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 5, 2, 0, 0, 4, 3, 1, 0] 7 63 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (25, 0x2e0736b01c66d8751b61d3ad8721b61c7ad8698b01a4300730bc1c3ad8726b61c92d869bbc19fed8744b01b16c073db81cd6c0718b61d4ad874fb61c8ad871fb61a66c068f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24571 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 0, 4, 3, 1, 0] 8 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24572 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 4, 3, 1, 0] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24573 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 4, 3, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24574 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24575 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24576 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24577 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24578 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24579 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24580 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24581 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 0, 0, 1, 0, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24582 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24583 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 1, 0, 0, 0, 1, 0, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24584 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24585 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 4, 1, 1, 0, 0, 0, 1, 0, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24586 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 1, 0, 0, 0, 1, 0, 4, 3, 1, 0] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24587 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1, 0, 4, 3, 1, 0] 5 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24588 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24589 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24590 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 1, 0, 0, 1, 0, 4, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24591 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 0, 4, 3, 1, 0] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24592 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 4, 3, 1, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24593 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24594 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 0, 4, 3, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24595 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24596 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 1, 0, 4, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24597 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 4, 3, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24598 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 1, 0, 1, 0, 4, 3, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24599 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 1, 0, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0614
