module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2326

private def images : List Nat := [
  0x12291200d69ad8f01257408d0abd8bb4d026c684019cb121d1200d69ad94121d3200d6aad91121d5200d0bad9301154408d2bbd911221651013a38ccb41026ce84019cb0115482052b30ce049447d6c61220db19d4408109308a310028d14c72257310029b14e82297310028b1547225611006921507329730048a30967415211804821d253297118049b99042a97118048d18e42a5702046a4a0463aeb11006a298883ad3619d5200569ad1030048b30909514f999d640811a308a3004873090951566008a71856a4910819d640813a308ab19d4408119308a0288c952c233a2930804ac10e62a5730048b308e849549091471810b288c6008a8184eb511211804ac1c8532d3aa8807de48119917c9026d6c401a0b121d5300969b55012215300969b54f549027d6c401a0d100cc8208eb5152041026ce84019cb049447d2c61220d310029d98e82154310029b99682154a008a82052b30ce038c29b2ca22215030c28d2ca221d3310028d19672152138c05d61241196a891051013b38cc11006bd148839935091261014b40ce9008a82057a30ce5091261016a40ce9091051015b38cc30804ada0e6291211804bca08531d5a09126100ab40ceb49027aa8401a0d7c9026d2c401a0ba41026cac4019cb8b0809aac8119d5ba8807ca8811991bb0808aa88119d37a8808d2c811993b808c9204aa38d0a30808aac8119d3928807d2c811991b09126100aa40cea091051012b38ccac1026cec4019cb941026d6c4019cb0115261854b410e549027da8401a0d928807de8811991549027d2c401a0d041026ca84019cb008cea288cb4112a28807cac811991028807ca8811991030808aa88119d311006a215283996a49027aac401a0d30804aba16629121180492214531d65008c92054b38d07808a92054b30d09008a82054b30ceb808a82052a30ce0008a82052a30ce008cc92894b391011006bc95043994530808d2c8119d311804ac112531d6118049d9d042994308049d9d462910100cebc9158308a11006ac11673152]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93040 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0x635)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93041 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93042 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93043 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 0, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (30, 0x827279030ec1c4fe814beb07d7d68da9061c333c333cbc2a6c9854dc31b969832cb0c659568a8bc2171a802e34fc4c4e40a8bc313138a220238003b707861904249e1917082a70984c5c2070edc0e18d410928010dfa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93044 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 0, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (63, 0x6a21d12c5a9258b513510be6a21952c4b21a86d246138a9e3e0d34633a589653812ca843501208a2a309c8441d788434fd0475e050f1a2e1384782f0cf88621690152d213a782f08e87c19c0b523812c8143d60b84e0850f1b2e137e6a1e8cd43d11b866d0a1de65c245c2876f1709be350f346a1e6cd43ce9a879c320ba2623d6cb8458988f87311eb85c2700b848c968f222e12305a3d90ac0300510e32616ee5226f42886b0f90442616f04c2750900471100ae)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93045 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 4, 0, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (68, 0x195a3ab6245c64779ab07a3600cda333321716a22d89185c1e44ac1e717a5a60cce9c5e520c32c7d82969f0c8f1a5610e832b4406476f052d3f191e36ac1e8958432852d1d0a5a20323d615842f98ad6d315b5462b5b8b56a216ad755c1ec8a89fb0299568532c30a649814c9182992929b0ec0a63ec14c4c16c4e12d89be5b137eb6270558369054ced0a9990b0b5b9616d52d8919581eb8b62701607c3ab079d560f36a86658666e18ccd930a9e5e153b854e727854e9c505f5a32beb0659290cb246)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93046 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] 5 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93047 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93048 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (21, 0x2c2d6d5b1162b03d6d583cd3885d16f333cde9fd065926358b786b13a8a041106486b3699966d4fd8d62ddc64871b409bd65249ecc186594928318dfa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93049 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] 6 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93050 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93051 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93052 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93053 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 0, 4, 0, 6, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x2e11965c2b94b8583050f103c171c782898f04a29e0afc3c164e782e35dc77a9e09443c15f6782c99dc7341e0a252d1eb25c2328b8572170b050a1e805a3d68f05119e09422e118e5c2b84b8581850f123c14407824fddc78e1e0941771de87824f9dc7339a8ab97d183c6a2b34d43afbe8c387d183efa3074d455c1a8ab535156e6a2ad9ec2c61a8acc350ebc6a2b24d45659a875b350eba6a2b28d43ae1a8ac835158c6a1d64d45569a8ac735155c6a1d69e4336b98059350f426a1e78d43d01a879f370cd85c1ddc287781708c62e15c05c2c0828764050eeb3c143e7824f4287581e093c771c5ce81bb4b8464970ae32e16085a3c80b8464170ae22d1ec65a3c84f04a039804c2400be4802409003d12008f),
      (51, 0x6a21d4d44399a88703510e46a21c4d44379a885e3510b66a2170d44321a88613510c66a2174d44311a88607d17a26a1b44d43681a86cf350d926a1b20d43669a86cc350d968430dcb83bd1e07993c0f305c1de4b83bc1a86ce460efefc1d29185842308d04615d0fa2f40d4369be8bcf4218ae8c1e050862b210d5b4219ec843559185852308d24615d28435690867a210d55)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93054 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 0, 6, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93055 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 4, 0, 6, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (46, 0x240a4aca1e689029313a585a08e50cd27f490288132471264f524b9c079028765ab5b240a1fc721088e48c328799e38fcdc99c789028a614b4663922cc71f8c872897205108b56a1c721018741230e516208e3e40a7060a63cd0e643e40a494814320a997d1c840a30f32c5161388290d0e644a08e55c11c89855f5b04beb206554854e93)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93056 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 6, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] 6 23 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (8, 0xa6161ee817d694904c11ca882390b4717ae843c14f85a0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93057 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93058 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 6, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (14, 0x230f335885ca902821187992b907f569268ab340156a41aade08b305d0660c36cc186aa492ab305f5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93059 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] 6 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93060 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93061 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (14, 0x2d4385d98738b60cd76a1bf2d4335930738b30f116a19a8983c4130b11b315d64c237498575d98b11)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93062 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 7, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (15, 0x17c163af02d6da8739b90b7d6a1ceaf02d65a86c1b50d857418e8b83a117073eb90ba45c1c9cb83a6130b12)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93063 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93064 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 4, 1, 0, 0, 0, 4, 6, 4, 1] 7 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93065 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 1, 0, 0, 0, 4, 6, 4, 1] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93066 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 0, 4, 6, 4, 1] 7 14 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (4, 0xc40b3b8816370c2cee08666)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93067 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 4, 6, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93068 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93069 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93070 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93071 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93072 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 4, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93073 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 2, 0, 0, 0, 1, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93074 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 2, 0, 0, 0, 1, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93075 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 2, 0, 0, 0, 1, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93076 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 2, 0, 0, 0, 1, 0, 4, 6, 4, 1] 7 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93077 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 0, 0, 1, 0, 4, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93078 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 0, 1, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93079 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 0, 1, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2326
