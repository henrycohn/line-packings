module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0704

private def images : List Nat := [
  0x12291200d35b1f701257408d57b17195c697d6055b0c0121d1200d35b297121d3200d55b237121d5200d75b27101154408d77b233122165101471992b41026ce80339650115482056619d3049447d6c2441a7b19d44081261151310028d14e44aed310029b150452ef310028b14e44ad5110069214e652f130048a308e82a5711804821ca652f3118049b988552f1118048d18854aef02046a4a0c75d6511006a299075a69619d5200535a21730048b3092a29f1999d640814611503004873092a2ad16008a7185492217819d64081461152b19d440812611500288c952c67452330804ac10c54aef30048b309092a8f9091471816511916008a81856a224f11804ac1ca65a69aa8807de42332297c9026d6c034165121d5300936aa1712215300936a9f7549027d6c0341a5100cc82096a2a4f041026ce8033965049447d2c2441a7310029d99042a8f310029b99042a97a008a82056619d3038c29b2c4442ab030c28d2c443a6b310028d18e42a57138c05d608232d3a8910510167199211006bd150732695091261016819d59008a82054619d65091261014819d790910510167199430804ada0c5224f11804bca0a63aa9a091261016819cbb49027aa80341a57c9026d2c034165a41026cac0339658b0809aac233aa9ba8807ca8233229bb0808aa8233a697a8808d2c233269b808c9205471a0ba30808aac233a69928807d2c233229b091261014819cba09105101671993ac1026cec033965941026d6c0339650115261856821d5549027da80341a5928807de8233229549027d2c0341a5041026ca8033965008cea28968224da28807cac233229028807ca8233229030808aa8233a6911006a2150732d3a49027aac0341a530804aba0c52257118049220a63ad55008c9205671a157808a9205661a159008a82056619d5b808a82054619d30008a82054619d3008cc928967221511006bc94873291530808d2c233a6911804ac10a63ad3118049d9c853291308049d9cc52215100cebc9106115411006ac10e62a57]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28160 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28161 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 1, 0, 0, 3, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28162 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0x635)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28163 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28164 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28165 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 0, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (30, 0x827279030ec1c4fe814beb07d7d68da9061c333c333cbc2a6c9854dc31b969832cb0c659568a8bc2171a802e34fc4c4e40a8bc313138a220238003b707861904249e1917082a70984c5c2070edc0e18d410928010dfa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28166 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 0, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (63, 0x6a21d12c5a9258b513510be6a21952c4b21a86d246138a9e3e0d34633a589653812ca843501208a2a309c8441d788434fd0475e050f1a2e1384782f0cf88621690152d213a782f08e87c19c0b523812c8143d60b84e0850f1b2e137e6a1e8cd43d11b866d0a1de65c245c2876f1709be350f346a1e6cd43ce9a879c320ba2623d6cb8458988f87311eb85c2700b848c968f222e12305a3d90ac0300510e32616ee5226f42886b0f90442616f04c2750900471100ae)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28167 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 4, 0, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (68, 0x195a3ab6245c64779ab07a3600cda333321716a22d89185c1e44ac1e717a5a60cce9c5e520c32c7d82969f0c8f1a5610e832b4406476f052d3f191e36ac1e8958432852d1d0a5a20323d615842f98ad6d315b5462b5b8b56a216ad755c1ec8a89fb0299568532c30a649814c9182992929b0ec0a63ec14c4c16c4e12d89be5b137eb6270558369054ced0a9990b0b5b9616d52d8919581eb8b62701607c3ab079d560f36a86658666e18ccd930a9e5e153b854e727854e9c505f5a32beb0659290cb246)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28168 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] 5 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28169 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28170 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (21, 0x2c2d6d5b1162b03d6d583cd3885d16f333cde9fd065926358b786b13a8a041106486b3699966d4fd8d62ddc64871b409bd65249ecc186594928318dfa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28171 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] 6 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28172 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28173 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28174 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28175 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 0, 4, 0, 6, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x2e11965c2b94b8583050f103c171c782898f04a29e0afc3c164e782e35dc77a9e09443c15f6782c99dc7341e0a252d1eb25c2328b8572170b050a1e805a3d68f05119e09422e118e5c2b84b8581850f123c14407824fddc78e1e0941771de87824f9dc7339a8ab97d183c6a2b34d43afbe8c387d183efa3074d455c1a8ab535156e6a2ad9ec2c61a8acc350ebc6a2b24d45659a875b350eba6a2b28d43ae1a8ac835158c6a1d64d45569a8ac735155c6a1d69e4336b98059350f426a1e78d43d01a879f370cd85c1ddc287781708c62e15c05c2c0828764050eeb3c143e7824f4287581e093c771c5ce81bb4b8464970ae32e16085a3c80b8464170ae22d1ec65a3c84f04a039804c2400be4802409003d12008f),
      (51, 0x6a21d4d44399a88703510e46a21c4d44379a885e3510b66a2170d44321a88613510c66a2174d44311a88607d17a26a1b44d43681a86cf350d926a1b20d43669a86cc350d968430dcb83bd1e07993c0f305c1de4b83bc1a86ce460efefc1d29185842308d04615d0fa2f40d4369be8bcf4218ae8c1e050862b210d5b4219ec843559185852308d24615d28435690867a210d55)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28176 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 0, 6, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28177 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 4, 0, 6, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (46, 0x240a4aca1e689029313a585a08e50cd27f490288132471264f524b9c079028765ab5b240a1fc721088e48c328799e38fcdc99c789028a614b4663922cc71f8c872897205108b56a1c721018741230e516208e3e40a7060a63cd0e643e40a494814320a997d1c840a30f32c5161388290d0e644a08e55c11c89855f5b04beb206554854e93)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28178 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 6, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] 6 23 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (8, 0xa6161ee817d694904c11ca882390b4717ae843c14f85a0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28179 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28180 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 6, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (14, 0x230f335885ca902821187992b907f569268ab340156a41aade08b305d0660c36cc186aa492ab305f5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28181 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] 6 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28182 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28183 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (14, 0x2d4385d98738b60cd76a1bf2d4335930738b30f116a19a8983c4130b11b315d64c237498575d98b11)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28184 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 7, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (15, 0x17c163af02d6da8739b90b7d6a1ceaf02d65a86c1b50d857418e8b83a117073eb90ba45c1c9cb83a6130b12)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28185 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28186 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] 7 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28187 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 1, 0, 0, 3, 4, 3, 1, 0] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28188 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 3, 4, 3, 1, 0] 7 14 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (4, 0xc40b3b8816370c2cee08666)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28189 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 4, 3, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28190 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28191 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28192 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28193 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28194 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 3, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28195 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 2, 0, 0, 0, 1, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28196 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 2, 0, 0, 0, 1, 3, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28197 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 0, 0, 1, 3, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28198 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 0, 1, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28199 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 4, 2, 0, 0, 0, 1, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0704
