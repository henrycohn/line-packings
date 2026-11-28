module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0126

private def images : List Nat := [
  0x2018271a505a5cc0408958cf38cde3624ab30004130ce8a5737c9a782924008041194c4ce2f00048010ea7b144040483b66e935c782924008061308a4be700100a120ed8b8c013a504acad14948018ad8b8d0720022aa6c12150018ad9b80a230464ba7070086941ab1a446021522be2c0184c229317c8061488a4bdb011810448ad7a8c013a134acad1410a010ec9b9d0330041a66a9a5c7644aa1027160dc92acc001010120ed5b840329128bcad51012120ef6c008128043b22e100904496d3bc04028483bdb0100c8849ed2ae0e330041a66a010cc129317c9d0030d21aca88cd83724ab30004130ce4cd70000cc010697a80070184428e312010548af3b206720022aa6c9c52763caa10080538464c1b210146239b34c402219105cdaf0104c549313bc4802a123bcad2014c1192e9c004129923c52e4cdc382cad3000461942921f18c983724ab30002520062b62e0008c1192e5c0c01388c5cd31011c262a513a4403208a6c9f110088339b35c41149d8f2a8409b927644aa100061120e4cd6d2018a120ef9c0068104a4cded00007534a81000000d892acc0000074b4aa100c20388c5cd311180e221706c808138062ae2c100c87424d2ac041310a9c4ef0012763caa1000078d892acc00104a331f14cc000088a6bce93004e441935940020948741a7008c462a127a4805098683a6900002301446240c990c27a20b9100f545a71a5f090102619651181164de92ac107810261965100d22292f6c0c0240485b5f20090433a2c9ac487a8c0612139ac6d8b906010068104a4b24f33990008a89284a620062be7054a22201a6724cc8b8022a24a5100f945a71a402411c69322b9a46b8b9a60118e34c041a62a0090471a2c9ac4a6208079a13200cc129317c9c6640022a24a40950018ad9b8ce8026c511230118650a0893cc0238485c1b210088339b05cc4a92080699d150912010ec8b942430043ba701220a3018474d42049103bcad7326620102544ce830404915240812740ed2ad02041d33b4ab122009b986594489020e6196512a40821c669406711028aa4d40812341ed2ac80128cc7c5331220093986594c023942821b31008861a6e5c404530464ba70,
  0x20986839692300a7491138c043098a849e92300e54e0919c06209c8941ab2018e119305c8403110a8c9ed00888341f36ac022190e8cd6d7cda78292400a4e330041a62a4cdc7644aa10004619d092c6961013544677a00460a4a83ce94c66763caa101c604048595b27c643624ab30102040cd795737ca03624ab30080130ce8a57393da78a9240084603a0b495b26c5e79292400a6f69e0a4900293da78292400a2f69e4a4900283da7929240080f69e0a4900203da78a92400a4f89d4d2a040008c8229af8ce6f89d4d2a040749a78292400800230464ae2e008ce2216d9c00a240483b66e0308e3406b920ce830041a66a64643724ab300d2730041a62a600867424b1a4023488a6bd310114e119306c9c40320938d7261013724e35c050720043aa6c04583724ab3000e330041a62a03986008a88a8c20220d795731410e018ab9b04604148695f23081072da54cc061388c5a63293e03624ab300081408a69df21100a43e276cd3190dcb2b4c00118271a505a62f90d892acc00262763caa1000f80d892acc08a66763caa100002198e82c696c1e792924009b279e2a49002039a78292400a4d79e0a49002035e782924009f069e4a49002001a772924009f289d4d2a0408c9e7534a81001079d4d2a04003e27534a81027179d4d2a040045e7534a81000079d4d2a04040a0a010ec9b880540483b66e2018e3406b9204a920062b62e1220a010ec9b98403a6958cf150092120ef6c1c40418958cf3700933406b6a002428043b22e00090120ed5b8040398958cf173266008a88a848838062ae6c71a0c010699aa6c88dc92acc0019cc010698a804139935a4f150988018af9c004131d33a57020186121727c4403288c7c5330090433a335b48061942921f1201ca30a286cc8c02a5179c6910106231738bd02838062ae6c100d02216d7c804029cc89c69019c8008aa8b002438062ae2c045e3624ab3013388dcb2b4c0100c8229af8cc40220d07b57310090339ab4cc040299179c698cd2763caa1013288dcb2b4c00388281a4d5a63278d892acc0]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5040 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 6, 2, 0, 2, 0, 0, 2, 2, 1, 0] 7 126 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (82, 0x6e4db831a1d193c0c2b69f018d2812e67115b4f4518cc0a31d493d49811b374218c649b2e712e673244756471e78892ec109ace1d99ae3b33707666c0eccdd1d99b6411af87e58d0fcb1d1f963e3d262c18d0e0c9c8215b4f63b3384766750eccef1d99d63b33c07667704c8861c307a3727782245583e95a06344a348c8864d510c9aa4188d9a2e820818d2a8919c416dd942b6a8852d2a8a5a251313bc24671846ce20863220fc1041ca56836c1e8606cd0b11561422182644404c88702b4600226702245603e95b0634480a41181256a824ade0391200722440e447815a3101133e01074c020df8041df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5041 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 2, 0, 2, 0, 0, 2, 2, 1, 0] 8 46 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0xb812a96cb262c91cc570364ab8d214809b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5042 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 0, 2, 2, 1, 0] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5043 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 2, 2, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5044 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 2, 0, 0, 2, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5045 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 2, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5046 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 2, 0, 0, 2, 2, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5047 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 2, 0, 0, 2, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5048 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 2, 2, 0, 0, 2, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5049 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 2, 2, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5050 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 2, 0, 0, 2, 2, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5051 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 2, 0, 0, 2, 2, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5052 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 3, 2, 0, 0, 2, 2, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5053 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 3, 2, 0, 0, 2, 2, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5054 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 3, 2, 0, 0, 2, 2, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x17f08c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5055 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 3, 2, 0, 0, 2, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (5, 0x19d47f32e22a630318c0157980af5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5056 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 2, 0, 0, 2, 2, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5057 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (11, 0x782780ee0611d3185390a22703340d65811c03933761a66dc284d615c9a70c0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5058 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] 4 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (3, 0x7ec228fb8461eb08e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5059 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 1, 0, 0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (34, 0x15e9b72b692e554e062e4b193e52727ca5254a2daa22f7d4d50f294bf15117caa04dc53e0f227c1e04e97ac9d2f6537662265d314ba4d6296899299c1a4f10d48348c8fa8d11a4e12289bf4467aa218c8d0417f21ac774116b0858f0d045aea023e7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5060 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] 5 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0xbc62d574d52ae59b15ba4eab56aed6585cac70af)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5061 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (41, 0x3c012678026cf004e5de2f4bb009a7561f2e95455cd044b9691671418ee107419a944b554856f5320dd8f05b413f36009c6b8a3ed55219a6ce0b4184d66a514c63f4d8c7e7318fca633742ceb3018cdceb3529466a516cd4a318b89db2b0fb5f0b58c66e69911f1b19b9762e434c30e418199caf8545)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5062 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (4, 0x7b8c0e9f0779e81bc3cf093)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5063 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5064 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (42, 0x242dc74707eb8e0fd91e30123841244694288d2950f733532e84c048428090831b05de234a4c1a90380908719cec62fa0e45318a89e31711a502234a443d0b78639c50c43a21399c22341f85055909cce60d47b40481280902305a4ee0510540484444683afe761174e41bf199e7d90b6f97158dd8691b70a0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5065 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (41, 0x2b693256d25aaa9c105c96aa7ca434f9494a945966152929aa248f187d2ba8ca5d2f127c1dd4f83ab2da93656f1ba6ecc54cba149749b0a31d42533848a625729a88d1f51b43cc3893a95888cf584318d2083004358f0822d6c4358fa08b5f4047d0bc62fe4ae85c89b0a5ba4ecbaa81d6585e2c70b0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5066 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5067 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (8, 0x9c07b336606e6a947cd528e9b31593662aa6a94bccb2c6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5068 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] 7 126 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (36, 0xa989a753133aa0095d401329b2e615338e6a671b485b8fa812b34f74aa90e7fd3208a00839201070690e91a1acc3a43a4d4b670a90e954d98469b308b354a368ca2ed194559aa52b436d2689238cd52969b2f8b436d2101200d072149f63733ccc9a763ad4ec798)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5069 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5070 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (25, 0x54c4cda80249651a22de3cb5b4798b28d120106faca343daf15b9c07b1691e56cf8bc3dc6834f83a4820bf6ca342d8f099b00cd15e1902b58ac57314bad62af5818fead8a9d53098)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5071 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5072 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 1, 0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (68, 0xd412c3a82597504ab69dd26d23157a34a0340bbf679e377141958a0f719a948611c04ce93b2c852b72ee81e5dcfeccc8e6e24b099a94c66d160cbba4f97748b3324630cccc6198779774a72ee92e5406566a522d062bda0c57335299675984cd4a499a949e432d9c9e49cceb30721964e3f176c642db8a209f14424e26783c30883791fd2f23fae10bb4c18fb38440bf0c28f61851fc2290d81229b063ed604888bf17b379204efb49e5e9d81bc908b72a406f240ade4814bb683775c606e54805c3315)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5073 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (71, 0x1df1c67be38d77c71bef8e2f601927b8c013418c55ba5088f8fdbb565fadd2851947b49749fc655cff62a321741782e83496e941f59d2b4ba4fbd674c12e93f759d2e28b7810a2bca1461df59d25eb3a53d5692fa547673c7f6e8b269d164c39e3fbf3134ae58fb1c94227925f2eec726dd8e4bbb1c938e3ad714521e18f59bf1c738238c6f4759df8e3bbd1d637a3a96ec722dd8e47b9c5c3738b8ee716edce2e5b9c5bf6f8bb6d0645da0c8fb4191b683246d0644d98a8bb0199ab58ab56b155ad62a9af1a075b870eac06e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5074 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5075 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5076 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5077 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5078 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 2, 0, 0, 2, 2, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5079 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 3, 0, 3, 2, 0, 0, 2, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (12, 0x30057c602be0c0583fc3115f7b6f7ed68bbd4eb2fa1a2ef3bacbe42723c45f6f849cc)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0126
