module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0317

private def images : List Nat := [
  0x8ce8111262d4c880829b8c8931c02097032040628919a4ef009b2340ab4b8048a9827c90600a2c510f34b80c700825c0c800a44519f14b2321100c419cb648440390682c04808ca9b50f8ccc40310253c04708ca9c10d82dc021a6c1200432852821af01053745066adcc980825c0c8018881498a8bc4a4100c819d3646602096e32004328526a1f1932202096e320c08284d920af0089034d8e4ac04518507a1b364dc020970320045184e821b300a2c990e95ba711100c419cb011ea909b0418408b66a3bca8009ea910f14b271600825b8c8010526450a79e2c980825b8c8008ca249898bc045184e6a21301266809af42804909467b5108cd80219ea121931100e41a0b82cc40390264c0281a4d72565301a2541e544a4c11011419cb00a66811697322c11013419cb9b0440390682c048b2423bd48129802226e341cc1101341a0b0122e9896d3219111013419cb01a42411f1531d3600868a8480124251a2f434045184e9220d030440390682d93880867a848008907196c920804ca2c1adc610110918ab7300414991419cb10150338a893002238d04b26b7418021a6a12004708ca6c112644c40490253d93310114094f9b220219ea1226e600868a84874cc4031025460e600869a8482322a901e811806809047c94c2312e9817030840728883b25001242519b043802999c44c58a009e8910f15304a4101271991010ca1320893c80609467c910009c682992414808b2425b8c8730c404d0254440819c45cd89838c40310254c4850090930ce638c404d02544ce60810511120118232a6e44002411468c98e63a6021a2a120488100a71992008ca221cc944045184c821d32014613a4883404328527220d000c40310253d2404dd1119ab61013744465a50f6c2622acc08a85243c066954c900828b8c804d2e89067629e404d9111969980ca136082bd4c700829c0c861012540c243e6e3100c409517a0538340659404641c65c902820537340659402331c49412a0118670a7042a2a1100c419d32322e9812b30951600829b8c8545e8908ad3008f8b2604acc204da2519e5442601354f320b10118e919704088a8b2404b8c2740c40310254c0471a026490a,
  0x14f110124199150250689e54184f02888332511400a220cc93c02239864ae12929e8808ad30048038d02326b338081408a9340223986526123400c2384a9a448028903324f6880a248c98bc927b2204acc2549e8808ad3000e9c1a6595022398a902281180e2094664910141402224c33840341a8595f230050439456cd106ba622acc010092521877c1d36a2062a8400090a99227639d06a2462a840429f0988ad302086ba622acc0839a8918aa10006711829c548021ae888ab3000e600868a848039a8818aa101511100c419d30105034d487b48c04dc911a0b018881418a93c8c049513090f0088e34d4c8a404131513224f0105253cc88344024d9172d27980917254c38c02331c4941699c580219ea1204022991726671009253d8989d91900867a848100d28218e5958404dc911a0b0090453a1261c402490f62a272262e9816d3098a11012419d12262c9016e3098a11011419d32320a901e81198a1100e41a13009536c50579c806464933963]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12680 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 3, 0, 5, 2, 0, 1] 5 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (61, 0xd272912da0614a7d41d14b83a29607452a324b6c5f680852a2c181afc303600606bf87cd7f0755dc1f36001d57a852a2b17d5dc0d23141a4630a08c613adca2da5604eb720aa0d913adc42822a44eb7188df0e12da08216a5c46f8683a29010b52c1f4a003ac5580de3703aefc1b1fec0a4778148ec0d8ff8176050303c985d7910a5480134b6c2351603ad010691520a5b8c12c6380da9f01bc06075a5006f008148dd01b478036a8006f020058b4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12681 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12682 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 3, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12683 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12684 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 1, 0, 3, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12685 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 1, 0, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12686 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 0, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12687 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12688 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 0, 5, 2, 0, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12689 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (23, 0x5cbc24b6f12161e242c3c4e537814aeb7495573829bc00501bb09f2ad934bf425bc044814ac8e4de114b4c213c04402fd07c5a60f09bc1d21d63a7390737828df0c4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12690 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (37, 0x109a3d2134727a8fc50eb76a15739213542426a74f5202208716402e707e5ba4fa376109e05213c007a956cf28671e5cde3ca1d6797390eed089c1a7c37c7b27568dce4d1b9c23b637bbaa6f8ed8d91f79b23f0353712696b14c4d0c19dd7032255462bc14c058097ccd2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12691 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12692 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (41, 0x241a7144343a908e8120ee4adaec21cb200b45ea0d4d872ceb604a5440b0a6e95cd072b2d8f55dcf0a95978ceeb5a7acfe5052c66a6c3cceeb7a996e45252b0a25131414aea41a8c4f5a009c9df5211df241de94dd3ea98b40d2f394a52a5b49c3c09077a91d55d2326ac1cdda08ad16d10d208e5742)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12693 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 3, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12694 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 1, 0, 2, 0, 3, 0, 5, 2, 0, 1] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (46, 0x234cfb5ea5c6ad04ae2b9795772fb5ea5870afc46f7875bd394b76d036d43c0d8a7d5af52db56aba37bbd4d3a561a2b7233d44c664ff2cbb539913379e66ac33d316b0627d29510ac18724a54b0b05f88eed099897793ab482625d098f48b8469a2625470c25ced80b6fafc7105ed472acb641596a72f6a385dcefa6f77a4df1df2e6963)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12695 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 3, 0, 5, 2, 0, 1] 6 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (42, 0x1fb4b2896cf810bbeefda5844b67a085df67dd9ccf8bb784b67b096cf27b2cbce2b9e1e93ae096cfa33d3106264a1e73ed18aed078e8b6efbb08c4c803b29ce7559cc11a77d976c8312a394a54b8abb9791d412ba67f96bd442e161c842efc39da2365db1ee76838ead0e9bddc937c740e55ea1af5103869ba)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12696 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 3, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12697 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12698 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 3, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (15, 0x108a59520efbc12cf88259ed067c3920d4bc12d048259f5035b7c96d1e92da39802e72fe5bb4071f880e3f0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12699 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 3, 0, 5, 2, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (11, 0x10f9ca4234fac12d038652b00a5b9006f0142d73801b47a036a8406f028056e9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12700 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 3, 0, 3, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12701 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 3, 0, 3, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12702 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 6, 3, 0, 3, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (25, 0x241a98483bf11e688e114b0a41df68259e904b3ca0cf86a41a9617c5211c9f6a34388085aa48c3422908f6442d3e12daa125b53b171c58072022310ce4639bd1475c226955440cd2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12703 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 3, 0, 3, 0, 5, 2, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (21, 0x529df0a5344d7a57597680085a8c8a3ad6cbb3fa4948bc51d6f0a541a2f8a5c5f14a8be29691c1b20a5b8a4706b885a9801bc6d0b5cca40b6605d6a5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12704 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 3, 0, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12705 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 3, 0, 3, 0, 5, 2, 0, 1] 9 511 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (25, 0x4d299f985316e1627c235039bda7196b61f2d6c3a655b01bda57483c3b30a62072c94461a131caef2906aee5cd62cb5b891cb4312b2c04235009bda2894ceb9275ced20d5d13e3ef)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12706 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 5, 2, 0, 1] 8 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12707 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 5, 2, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12708 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 3, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12709 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 3, 0, 5, 2, 0, 1] 5 29 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12710 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 5, 3, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12711 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 5, 3, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12712 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 5, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12713 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 5, 3, 0, 5, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12714 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 3, 0, 5, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12715 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 5, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12716 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 0, 0, 6, 3, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (48, 0x48344a0506f120d2ad6a09148343b5ebb0a981eb5740104834a15a8242b504aa41a26483448906872b30249e9a9eab370d548f84f4d1d9e9a3aa9de0d38cc4a983edd307e7a60fd151497e9d37bd268eba610034c1f7298401530822a519c349a3aa8b47851e450a2d1e34021168549e500815a010274020527f480cfe9009e3b033ac6067198acdf41b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12717 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 0, 6, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12718 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 0, 0, 6, 3, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (41, 0x5a46ec3d3c007a6a74f4d1ca41a27a007a1400f3e8504f5a46d1b541296d5ffed5049cfe915a1256090695a7f495da49e53d3bfe7a6a70f4d1c5007f8a00ff5401fe68040e50081b9fd2056927eed24d8599a44b335616546727f477cfe8f79fd20f6374d2c04a19e9a9bb012cb63749ac04ab580961)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12719 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 6, 3, 0, 5, 2, 0, 1] 4 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (9, 0x5d2f09aa3c4942826ea8f11dc9800aa3c4b702d32e05a5db8a60)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0317
