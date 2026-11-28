module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0407

private def images : List Nat := [
  0x320406c9517940e30a6b834a9599d31022c22220228c26c90e3cdea6c002414ef8a9b200905919cb009b0410f38bd2c1008b0288c945233bc06121d02ae6c7ca276a880120714adf2011871a62e5cc066966672c408b08891a0d1012e2290253cc09b0900008a309b04388a93c026c1061100642a717b580228c27c9101180483a695b4714b1f201147019d3120ad828046444a3be48031d3228678a1c0228c29b51041a0d1026e22a0672c409b088638809a60b19e4c2022972c678a46b938c02300672c408b0880090d3022a23800228c27b51003daa3c40448c0a83c041a5863c9ed8a840224728a5ec3008a3100262a4f8a44401a4a8a5ed91991101ea220c0121847c553118048392b9b580228c29c10e709103024a230ef8a5b200945419d31022c228717b13301965719931022a22266644407a88830804821ed92cc0129c48a593819d31012c22902548c08b08e008ce221b3829b279e0a20048100ce5113164a0a101b249de501991101ea220440190a8be4d100cc411f254040331048bd52300486126f5458400a6a79e2980912301ea231af928f10112311804732299ac02440c07a88c1008a71a2964c460126c7a62b0454493d233b5e2448805c0cc02046941656bd719b8690118704991228677a004549cc38d307c4ea6c80241446012504adaf73269010f1509c400a6c89d2b9090f201703314243c809c0cc0090f20170330c20126e8350b118049ba295b4f27a9b0009050458474ce34ac0e30a33695693100273251524c400a2c93d4982a4f010696184c201f25a627118049412b734126388a19e2871a13201a812a42440805b8cc008ce511b044850434065cdc4509102026e33002341446bd12009102016e331b1928ef011237cdaa3c40448dc400a6c89d495008c40a6e34140239029b4d0110068224f53402331449b910008ce5126d4415283c041a586610028c9e7525719b469011c7532510106971a08101b251de5118049ba2962c00231028acce78e504b08032d238be6c200cb48e4f8b08032cce009848494964404309f242d239c56e200cd010c27424d5a65053c041a58612080531d389c8092a0f48ced011027ca0b69df2544041a586,
  0x3004474d6d82046039126c544100c474d698b004119527b6081200484dab71802219106be4a008c4441ab9b802410ce5b67000000320aa10004119527a62c010c2549ed82048202136adc61224f201703300463d029acd040804740ed92c4884c805b8cc510028c9a77a5a2448c08a88e999cb009b0410125120f48ced]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16280 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 2, 0, 2, 1, 0, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16281 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 2, 0, 2, 1, 0, 0, 0, 0, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (25, 0x5002d0900381400b82801404800a0609b40c13841826a81012e0609ba0c138c2273e84492605299c1124941c471030e50061c8c0a32f8124ad024967031b680425740665f004b2c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16282 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 1, 0, 0, 0, 0, 4, 1] 7 30 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x58003)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16283 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 0, 0, 0, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16284 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 1, 0, 0, 0, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16285 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 1, 0, 0, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16286 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16287 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 3, 1, 0, 0, 0, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (60, 0x1d14f2402b385e8728e8a8c1d14fc4744585e8638e8a531d149e436cf85a9640e8a771d14d43a29148816a90db2e21b61e1c4c5080568100acf17a1c42f43405a96b8e8af41d160c3c51f87457b8fc2a41b63a23a297c745308f149a1d14c0390c1c6d8e60d166917a1803459ac64b5a8d16751a2cf4325b54627730bd0b917a1622d4b10541070a40a81382502525004a4a488c8e010a540214a783ea2508529c0fa8981c4c54360ac867187)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16288 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 3, 1, 0, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16289 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 1, 0, 0, 0, 0, 4, 1] 5 23 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (11, 0x551a18a6490900aff2015a22f438ca04b393cb0c279e704d24f8964af120847)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16290 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 1, 0, 3, 1, 0, 0, 0, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (60, 0x2e16a65e2da05e734970b612e16c0654b605e731970b482e16866275c05a955170b522e16b45c2cd88816b189d71313ae4616178bc5b4978b6a179cce2f39945a956170b6b2e16dc3c5208b85b60fc1ed2d63be5c2d28b85a70f149b2e1698390bd0b58ee8d166d179cc23459b864b5c8d16801a2d02325b6464b6c0bce60179cbc2d4aa0540308a407a138230581b084a4a509494b10a542214a7c3ea2588529d0fa89a1f5124ae1e686717d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16291 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 3, 1, 0, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16292 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 3, 1, 0, 0, 0, 0, 4, 1] 5 23 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (43, 0x551a38bc5b38bce661a2e202f397cda7111bc95b2a8d5462761cbc5b30bce641a2e222f3974b031b1b4e1d369c32572064b85a3970b42313b0c2d4aa4b859a9a81c3313b1069650c5a95599c79a2e169a671d80b85a58e42f32d63b8325f2064c250c984916a54e27045c4a4b10949660fa8ac1f51783ea2806717c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16293 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 1, 0, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16294 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 0, 0, 0, 4, 1] 3 4 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (5, 0x1c0cbe3916582f36d0964ae9c0ccf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16295 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 3, 1, 0, 0, 0, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16296 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 3, 1, 0, 0, 0, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16297 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 3, 1, 0, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16298 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 3, 1, 0, 0, 0, 0, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16299 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 1, 0, 0, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16300 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 0, 2, 3, 1, 0, 0, 0, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (77, 0x2a099a5701447f300cfe5522a09984f01d4ad2a99504cba89a1b4f052eab3af15a5539fcc0255a06895a7ad4e4bca780e0473946a725e144d0d27828447219e8e737d028520712eb40a14c9a2ff5334eb204c2a541332a826594e4c0295690513418a00eac3897ea7828f4f05069e0a0938057a700ae4d15386275a502617268bff4cd3ae8130b0fe6001fcbff3f953a7f2a712ce03a569db4984108e6b052375b22b0f03ce382840e251cf12a318004561dc79c6f5100cb2180a94205108130c1064cb0c96cf4098507f2ff8fe5fe9f16903d851e79c6c4ee0c89d40ae)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16301 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 2, 3, 1, 0, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16302 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 3, 1, 0, 0, 0, 0, 4, 1] 6 47 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (16, 0x5b0cd69c02dd3805da700ba5a908c7f2750fe5fd1fca994e017250258d665101fca98378a6cb002e538072920846)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16303 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 2, 3, 1, 0, 0, 0, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (39, 0xcc5181aa01fa39ca16628beca8f89902d2a390cd4739bac46e8da6d27341abf623748c693c188dd3311bac6706f6cc5185951e8a803ef623754c81691902d1989d8234b67ac693c588dd3a10387473c46c3826d8189f2ff27542050032610064c208c983f5e6472bacb84ee0a92e71ba)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16304 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 2, 0, 2, 3, 1, 0, 0, 0, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (77, 0x2a0973720a08d82e35b07f82a0971640a90ad27b5504b824576f640b80ad3ab15a4f7360b8a762868eb624998a31ba439f473944cc5189951f23205bb47219c8e7378c35a334da4d68357cad2e21334e839a0765412e4a825bd98a322956926547a4a00eb5cd03bb205bd640b74c816e5c8282b904fc569fdc6275b0c4eb6ab4b894cd3a261a665b05c6360b896c1fded83fb9c5296b86d7a43040a91600522c003031406f637a840e211cf12372f0960627ebfc9d9b41a0a180a0420502325b49064b78c96d3192da2d82e2db05c41f16926b8b7abcc8e8ee0c115c4fc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16305 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 2, 0, 2, 3, 1, 0, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16306 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 3, 1, 0, 0, 0, 0, 4, 1] 6 39 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (30, 0x1ee345b904fe6c171ed83fc5b05c71bcabb7a8de4f71a85ea379b205a67989f2ad3cf55a588b60b876c1fdae294a5e149b20c9296c170c7c5d71ae8c212c9534191aed82e01b05bf9f17543e2f5cd83fa9dc5b192c952)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16307 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 3, 1, 0, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16308 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 3, 1, 0, 0, 0, 0, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (12, 0x818a6d05522e0629ac00963599774b34101fca4592c9637e0a6cfc14d5f42a9be09d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16309 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 3, 1, 0, 0, 0, 0, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16310 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 3, 1, 0, 0, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16311 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 3, 1, 0, 0, 0, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (10, 0x21c66ac38cd68719a50e33521c668c38cc38690a50a23261053b41c9ad)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16312 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 3, 1, 0, 0, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16313 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 0, 0, 0, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16314 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16315 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16316 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16317 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (3, 0x11503562406a44030e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16318 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 1 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x45f089)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16319 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (8, 0x9393a125150e4406a4809cf8f17ed1d273e344e8464bf6)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0407
