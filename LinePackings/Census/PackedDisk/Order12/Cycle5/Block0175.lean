module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0175

private def images : List Nat := [
  0x12291200cb63ef201257408cf62e34bc923642a77a880121d1200cb652f2121d3200cb646f4121d5200cb64e3601154408cf64676122165100e33255bc52364aa77a880011548204c33a77049447d6c8834e3b19d44080c22a33310028d14895daf310029b148a5df1310028b14895aaf110069214ca5e2f30048a309054aef11804821cca5e6b118049b98aa5e29118048d18a95de902046a4a0ebacad11006a298eb4d31619d52004b442f230048b309453e33999d64080c22a15300487309455a336008a71852442f5819d64080c22a55b19d44080c22a130288c952ce8a46730804ac10a95ded30048b3092551f1909147180a232376008a81854449f711804ac1ccb4d2baa8807de466452374d23652e78a880121d53008d542f2122153008d53ef25cd23752e78b080100cc82094549f70452364aa77a880049447d2c8834e3310029d988551f1310029b988552f1a008a8204c33a77038c29b2c885565030c28d2c874d65310028d18854aef138c05d60465a69a89105100e3325711006bd14e64d31509126101033ab79008a8204c33ad5509126101033af5909105100e3329730804ada0a449ed11804bca0c7552ba09126101033977bcd2372ea78b08074d23656e78a880ac52364ee77a8808b0809aac675523ba8807ca8664523bb0808aa8674d237a8808d2c664d23b808c9204e34175a30808aac674d23928807d2c664523b09126101033975a09105100e33277a452364ae77a8809c523652e77a880011526185043ab75cd2375ea78b080928807de86645235cd23756e78b0800452364ea77a880008cea2890449b7a28807cac664523028807ca8664523030808aa8674d2311006a214e65a71acd2372ee78b08030804aba0a44aed118049220c75aab5008c9204e342b77808a9204c342b79008a8204c33ab7b808a8204c33a750008a8204c33a75008cc9288e442b711006bc94e65229530808d2c674d2311804ac10c75a6b118049d9ca65229308049d9ca442ad100cebc90c22a9111006ac10c54aef]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7000 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7001 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7002 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7003 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7004 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7005 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 1, 0, 2, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7006 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0x635)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7007 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7008 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7009 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 0, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (30, 0x827279030ec1c4fe814beb0797d68da9061c333c333cbc2a6c9854dc31b969832cb0c659568a8bc2171a802e34fc4c4e40a8bc313138a220238003b707861904249e1917082a70984c5c2070edc0e18d410928010dfa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7010 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 0, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (63, 0x6821d1285a9250b513410be682195284b21a06d246138a9c3e0d30633a509653812ca843501208a2a309c8441d788434fd0475e050f1a2e1384782f0cf88621610152c213a782f08e87c19c0b523812c8143d60b84e0850f1b2e137e681e8cd03d11b066d0a1de65c245c2876f1709be340f34681e6cd03ce9a079c320ba2603d6cb8458980f87301eb85c2700b848c960f222e1230583d90a80300510e32616ee5226f42886b0f10442616f04c2750900471100ae)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7011 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 4, 0, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (68, 0x195a3ab6245c64779ab07a3600cda333321716a22d89185c1e44ac1e717a5a60cce9c5e520c32c7d82969f0c8f1a5610e832b4406476f052d3f191e36ac1e8958432852d1d0a5a20323d615842f982d6d305b5460b5b8b16a2162d755c1ec8a89fb0299568532c30a649814c9182992929b0ec0a63ec14c4c16c4e12d89be5b137eb6270558369054ced0a9990b0b5b9616d52d8919581eb8b62701607c3ab079d560f36a86658666e18ccd930a9e5e153b854e727854e9c505f5a32beb0659290cb246)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7012 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] 5 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7013 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7014 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (21, 0x2c2d6d5b1162b03d6d583cd3885d16f333cde9fd065926358b786b13a8a041106486b3699966d4fd8d62ddc64871b409bd65249ecc186594928318dfa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7015 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] 6 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7016 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7017 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7018 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7019 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 0, 4, 0, 6, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x2e11965c2b94b8583050f103c171c782898f04a29e0afc3c164e782e35d877a9e09443c15f6782c99d87341e0a252c1eb25c2328b8572170b050a1e80583d68f05119e09422e118e5c2b84b8581850f123c14407824fdd878e1e0941761de87824f9d87339a0ab97c183c682b34d03afbe0c387c183ef83074d055c1a0ab534156e682ad9ec2c61a0acc340ebc682b24d05659a075b340eba682b28d03ae1a0ac834158c681d64d05569a0ac734155c681d69e4336b90059340f42681e78d03d01a079f360cd85c1ddc287781708c62e15c05c2c0828764050eeb3c143e7824f4287581e093c761c5ce81bb4b8464970ae32e1608583c80b8464170ae22c1ec6583c84f04a039004c2400be4802409003d12008f),
      (51, 0x6821d4d04399a08703410e46821c4d04379a085e3410b6682170d04321a08613410c6682174d04311a08607c17a2681b44d03681a06cf340d92681b20d03669a06cc340d968430dcb83bd1e07993c0f305c1de4b83bc1a06ce460efefc1d29185842308d04615d0f82f40d0369be0bcf4218ae8c1e050862b210d5b4219ec843559185852308d24615d28435690867a210d55)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7020 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 0, 6, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7021 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 4, 0, 6, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (46, 0x240a4aca1e689029313a585a08e50cd27f490288132471264f524b9c0790287658b5b240a1fc721088e48c328799e38fcdc99c789028a614b4663922cc71f8c872897205108b16a1c721018741230e516208e3e40a7060a63cd0e643e40a494814320a997d1c840a30f32c5161388290d0e644a08e55c11c89855f5b04beb206554854e93)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7022 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 6, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] 6 23 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (8, 0xa6161ee817d694904c11ca882390b4717ae843c14f85a0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7023 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7024 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 6, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (14, 0x230f335885ca902821187992b907f569268ab340156a41aade08b305d0660c36cc186aa492ab305f5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7025 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] 6 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7026 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7027 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (14, 0x2d0385d98738b60cd7681bf2d0335930738b30f116819a8983c4130b11b315d64c237498575d98b11)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7028 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 7, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (15, 0x17c163af02d6da0739b90b7d681ceaf02d65a06c1b40d857418e8b83a117073eb90ba45c1c9cb83a6130b12)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7029 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7030 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] 7 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7031 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 1, 0, 2, 2, 1, 1, 0, 0] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7032 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 2, 2, 1, 1, 0, 0] 7 14 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (4, 0xc40b3b8816370c2cee00666)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7033 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 2, 1, 1, 0, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7034 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7035 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 1, 1, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7036 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 3, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7037 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 1, 0, 0, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7038 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 0, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7039 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 1, 0, 0, 0, 3, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0175
