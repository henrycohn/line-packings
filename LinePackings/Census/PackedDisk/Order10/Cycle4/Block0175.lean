module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0175

private def images : List Nat := [
  0x8232a2d43c001118879d5093db151c0448c00111468a58e001af51c0448c041298889df234daa101c44c592508048a4ef828801226d3bcd251002821af34da8101c4544d2510027220d34e081018453e481008a79db07808a8cced408d051002721b38894d7cce92019040804928ef9804883da7510d151002721b37808a84ced4080b9c0c2221ed04e2e308886ac535b8c04119102e6e30888834138b0c2221cb12e6e3010464411930c2221cb1466c3010453c53710068356914d8401a0e5a4119288c7246714e060118e4ae2023a691ada654e2c200467244c200ce84d6983db2408c0228d2508046262f9100243da78aa620119149dea72840232693c4d250804731315464c20046725a01225179d447100664e0b1a4d361002429f191002545e74b2620114f89da84808c9c4ef508099b08e341636804a945e7491881008a9c4ef710024426d3aa04009126bcea6466a200c243cd24080462a2f14dc60114c8a44a200cc9c52f32880122126bdcc2004a944e9138c0232295ccc81008a8bdb2100ce9ad31610c4009106cdea628801224f3c44c3008a93d310388c9a4e35c27161002429e71100684dab4b8c2011517cda88cded508c0225f19b542300890204022a2f3b44c200ce9ad310410233a6b2b4136115179c69038c24424d2acc4009526be290204674e2b2b6498b080119cb8808c9a46b71811511937246793d020118a89c0f4080462a2792880121d069c0a20048741a731002449af8aa299b880119ab30804549ed820040090f69e2a11804545e99b1f193080119690308033a0b1a444019914be4a6be70408c02284e3008c9452b118045426f4b046011938a56e8204022a4f3b4c4009527c52c300486cdf15100e3008c8a46b100ce5cd31611f3828803090d610024426f3a846011527c52c1100674d698b046011d38a56d3080454a2f6a0c0129b37c5246100254a0f3a5319b0803094f94542011cc49cc2011934c5ea8a66c2004672c0c22a5179c697c64a2004662400232291adc60262c2004672c44019934c5ea008ce9acad820023426b2b5e830804541f36a1f38a8803090d8be4a200c243446011927c52b03e2a200c24366f8288011989,
  0x6132247c948101067123262840322047c94c1008881973730c203a644c58a1180e991b0428403224e2ae0c12010990ef5300412a464c58e0000d51c0448c04129068cd8e00040321ec229b37c547011231008672a2964880119889add03004e2226b834023110c9bd510288243270338c2042445a5cc6be3351c0448c024119079d520308232a6f4464d7c54701123008c453a2964e2d7cd47011230204451a3363800119c8595b0100d0439a55ccc0141c8595b2035f151c0448c06111888bd522014243270339028008e9accd011423426d43db17cd47011230090023a2b33404608ca9bd1103db151c0448c80508d09b50f2018232a6f444067004c8a48b]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7000 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 4, 0, 3, 3, 3, 2, 1, 0] 5 27 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7001 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 2, 0, 4, 0, 3, 3, 3, 2, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (76, 0x1539c02a43904c7ed886a2610d3e43d42cc2c0a88958400b02a43a27d44c5b90958831791aa39a6ec4351d086a170d39921a75ec32d940581550b02a6160550642970dd4600966121600fc259a58d731808054c3214b46426e0c496a0493522f234c0e5ba81cb710396e42d0554078e200006b1533c62a39a04c3c487a9910e5262294b002c0c08956d20b0304235dd04c3880956df11ae7621a8e03d4d10729170d399c1a75f432d9a8581850b03061606102b98484b34d0800d40f13e01a2b38286c10493560926a80e5bb01cb730396e8050f30078e2800071)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7002 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 1, 2, 0, 4, 0, 3, 3, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (39, 0x5327d0a67580a9ce11521cc263f744348c0869141ea176480f384c5ba14cb8f10d23221a4684348b8f5cce299fe2508340a10689203cc190a804e25e49b8f012c0e0190a7e37518c2b9a692039f236630440320201538c853e188d82421a2c0e38881c70f038e202d06148227f0fc071)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7003 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 2, 0, 4, 0, 3, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7004 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 4, 0, 3, 3, 3, 2, 1, 0] 5 19 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (40, 0x3638c86b2a08a658a94cf4134996e1a7c24cc5411088d60393fc655d50cabd71088d73192a42619e8b464d968c9e2d19445a32802c0ca0286352111b04223640a40c0000733038c85f7c24b865b81ca002d1860160644ae441168c312b910a1606482c0c99631e0068acc0926b8ae44215719b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7005 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 4, 0, 3, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7006 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 0, 3, 3, 3, 2, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7007 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 4, 0, 3, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (19, 0x2a738c548751eea061cd37479a880ed5b0065b0e078aa8100ac01e2a88345683a135272631c5e4691c188438310470620c5a0a99bb1c7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7008 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 3, 0, 3, 0, 4, 0, 3, 3, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (23, 0x532aa90e75e8a9ce51521d87f429d086000e69d83f985a842a74735be1fcc2f410a1e821434880660402b5410a187426b9024cc9c16dc3f98527f30c45a0c91f40af)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7009 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 0, 3, 0, 4, 0, 3, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7010 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 4, 0, 3, 3, 3, 2, 1, 0] 3 5 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (23, 0x5327c4a67570a9ce41521d67ba800a65c60e69d244d35e533fbc735bba269b0078aac0f1554880650402b1078aa47426ad024b91c16e0382dbc705b7c5a0c1904505)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7011 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 3, 0, 4, 0, 3, 3, 3, 2, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x11805d14cb13299e7c8124b10273fa2c9d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7012 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 4, 0, 3, 3, 3, 2, 1, 0] 5 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x23c553)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7013 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 0, 3, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7014 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 4, 0, 3, 3, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (66, 0x168baa2ccc9e599936a5a45d474d127aa3848162a902c4d2058a296a174f5474aca6ed615102b29ba50181aa94de13d48ba7a91a4f5232902e3d5d4d7ab29d24817189b617536c2da40b8d4c185aaca7611660025c87f5538928b300d3064f24cc474998908b2fe91ecf1a3dce047b9c6a94ddd1ee70a3dce44db0c28f73954cc6fa4cc4a52d262a3a6453d4f927aa264e540ca030253d48a27a9184e54009b618930853a5c8614a9a4c933125204fa2409f14813e4902aa920555a40aad)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7015 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 0, 3, 3, 3, 2, 1, 0] 7 126 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (56, 0x5999445f733984e64b09cce4c1944c44b0184859b090bb4a9a4eb45eb966650301b352fbafa903d052079f240f3f6036505f75ed80d872feb60501818ba480d7b068af60d0481fe2aea6c1595bba40fef5d23eeba4811207f8260c2f5656f88b2a752e4402a90754595489832592687722ca99479cd08f43911e87523d0c447a1cc8f43ad1e862a3d0ec5520f88f439d20758240eae481d5eb83af57075dad8d2d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7016 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 3, 3, 3, 2, 1, 0] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7017 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 3, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7018 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 0, 3, 3, 3, 2, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7019 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 7, 5, 0, 3, 3, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (36, 0x708c6ae42211c44d73889aa711356e11b05b8469b889a97092d4dc2349bec63b649a96e11a2db2349b6469b586c16c9356d926a9b24d725c8846b0c6ad41599a82b3b444dc6a0ad0d204f19c27c34452d670aa2cc0385a229f3385526601c4cb143190050b1c0b0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7020 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 7, 5, 0, 3, 3, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (26, 0x1da33d390885599862f05cede4b6fbb47106e11aaf2620dda5b93b4b747311b2b330c1e4b693c9840721104f05dd1de4fabb4789769fb6ed3f75cc495ba94607528c6e625c5d24bcb98998)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7021 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 7, 5, 0, 3, 3, 3, 2, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7022 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 7, 5, 0, 3, 3, 3, 2, 1, 0] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (15, 0xd114b99c2aa3300e7688a7ece15559807432c50d640148c702c5a22a03385566601d2cb143d90052b1c0bc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7023 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 5, 0, 3, 3, 3, 2, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7024 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 3, 3, 3, 2, 1, 0] 8 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7025 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 3, 3, 2, 1, 0] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7026 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 3, 3, 2, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7027 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 3, 2, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7028 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 2, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7029 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7030 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7031 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7032 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (25, 0x4443a28905a9120b86223e6c48b30888f7d0c5b361e08ac316ce85e2f5091592121723e968e836533052506067dc40cb3a80e536ffc6cdf98cebe968f7ce3c8f6c2cded85a3d0c34)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7033 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7034 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7035 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (36, 0x9c2d2d385a5670b4a4d898d9a93bb335259ff87acc4096902d4d2e2cba58a6bc816c9922d3523284e54b72c3c94894118d16ca6a2d94e45b29e8b653716ca7632a1bc9cb31922d3b142bfa4675bc816ca8f99a716ca7e2d9504772648d0a7b1952762d95145054f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7036 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (4, 0x8905d3122cfe7a1bcceb095)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7037 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] 3 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x4fb08e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7038 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (5, 0x5209d0a381a944150e865fb5049cf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7039 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (4, 0xa801a94e2fda9a4e85289cf)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0175
