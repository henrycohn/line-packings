module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0503

private def images : List Nat := [
  0x128c0221cc9d600908cc22234728d00090c249eaa0a00339449a59432002538928b28c31002a290f8ce06408159114f6b220228c2a490e8344891814511c869a151026e22a0640812a114f6b266754025c104a44cc9804b72080899930096e4101133a6012da8209c40190a652506500451852821d489992101ea220047184ca21738808c309f442e7101102341cb6d65280914301ea23048200ca63a3494dd0ab4483a8809c5d56890751002410068298f954ce2004c522548c1c2448c0a288c0110232a0e6d640220468398b9d4048204fa99736b6b09bc483a8801214404246651f589992101ea2200472053a19716bc0c30ab34157178186152682ae2f030c28d5055ce00408d472cad9404401a4a625f5950cc8804b72082700cc41234549d0a4d6660d24030c400a6a43e91854489180f5119090914301ea2318071851aa0ab9c24eaaccc1a480101c8246aa3b660030c27cd055c400408d072cad93a70ab4483a880a45d368907510119baad120ea2001174da241d440300e30a934157112006728948b246608048214f9550271810a11736a84401a4c7263575448818125118e809123028a230c073090aa46b92206750409b08a7190204244551ae130c09d0898ac483008e62a3499982011c854a15138066209492a00320407408a935d333282045444080e4129351db1044cc9080f51102428807c8cca45b3855e241d44051c6648408a8881218403e865ce2fa09122017033050200d25392ca392cacc043c54254448a100d919ca6008e40ab034a8964e2021dea1404e302b32312b72594980878a85478912201703315101188155c6902061228e69573544046205471a40a1153730e34c286200516224a7d0c400a4c4414f8988015188929f27808c40aab34151011c8155a69022233944ab512a022c2266a79c607808c40a6b340137118235570454116113353ce313612a80cb4b88a78912202b033154122440360672050301b223aab7188014d88a2a2251804ac18974e064080d911547d242440805b8cc548046205471a08138c09408caadc640815811526b81030975449a5981c612ea8834ab138c09d08c8a6a27180b99191481c234144ab512809c602ea464d20138c05cc8c8a66261811a114f4b84c3027422a297d4489100b8198fa008c40a6b341540118814dc683a66854806a04a954488100b7198a130808d0ce9a55212204055c66008e30a344366b,
  0x22046941cb6d40471851aa1ab9890401a4a645f5ac552780876a050599d41026c2228c33a6012e0824d86754025c1040124813ea682db3899950096e410485100fa19938c66aa3c043b5029c4cea804b6a093040c2ab50f2ac4e0198824e2aa541030a6d43caba020614da879560689123022a23800818536a1e5589c033104a455200944451f269e2d32040ac88a8be42200d463969880c8101b222a2f1a693745860114c310029a9147c64d12a86045247522674c025b50474cd0a804b6a08d140c0acc8e4ae00918556a1e55b0c400a8a449f1508803518e9a634020469360b2bea271813891895d0440194c74d3190a06036a47256f8a293128ec201c62004c5229198e69ab970200cd039446526919e2d789543026924271551e021da814666654025b9048cccea804b6a082800ce5113365227a4d8f5100244012512af48ced9028a241e919da8328409508c8be6620054521af8b4c81025422a2f64d54880877a04690048611f1551065080fa119388900339449c59414c066208fa2a087d251128ec2018620055521f19c9a2450c08a88e5028c24a2919df26c2ab33869201cc0114614688948c8101b422a2f120c02398a8cea251804839899d64f4522251d84038c40098a4467564c045184fa22006008a309f2440062004c521f198900229c69459483655789075100241804ab14f8ce91549e021da81022a93c043b50282ccea8813611111d1e99b08032cce0090c2424aa3980228c2a4910]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20120 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 5, 3, 1, 0, 0, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (7, 0x2d797c12b738062adc031635811689804550a000cc2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20121 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 5, 3, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x1c62a00d26aa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20122 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 3, 0, 5, 3, 1, 0, 0, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (50, 0x16bf2631723f17a06002cfd6c649b202f40bc05af3202d797862e4be2f40c216adca8256e745497ac062ad30315690a0b4ac0c58cc275e2512ad86088ac480454c4022a84011653808ac3c3a3014201c7d100e3d8807130403a16201d080b8ec005c76042220741110370f0db70786a7c2615f41d19cd0b8dfe85c700436336a171bff0c896505c6fec2a028a110c32088620844313c26124e110c4c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20123 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 3, 0, 5, 3, 1, 0, 0, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (56, 0x7189e990cff4c866c80d26a90b8ebf14d1aa0bc9f782f364e2a19b4950cda0a8644e3432ee1a19508d0c6a4686212625b9e2a19b393d9e6c6865ea3431f0303408950c948bca0165d6ed42f27f9975ba5cb4bf00595c031a18ea0d0cb60accf465433a629a37794d9fb8a68d2a3f6797281a5313d9e5c6865844d24d72592c612495288e4b1a4526b61cb3f88e59fc872cfe64349c520866f8fd9e607a04c43432841da5e98e59ed06c9982343271)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20124 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 5, 3, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20125 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 3, 1, 0, 0, 2, 1] 6 46 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (4, 0x2a19b50d0cbb4a8684466269b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20126 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 3, 1, 0, 0, 2, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20127 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 5, 3, 1, 0, 0, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20128 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 5, 3, 1, 0, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20129 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 5, 3, 1, 0, 0, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20130 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 3, 5, 3, 1, 0, 0, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20131 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 5, 3, 1, 0, 0, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20132 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 3, 5, 3, 1, 0, 0, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20133 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 5, 3, 1, 0, 0, 2, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20134 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 2, 0, 3, 5, 3, 1, 0, 0, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20135 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 3, 5, 3, 1, 0, 0, 2, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20136 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 3, 5, 3, 1, 0, 0, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20137 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 5, 3, 1, 0, 0, 2, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20138 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 5, 3, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20139 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 3, 5, 3, 1, 0, 0, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20140 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 3, 0, 3, 5, 3, 1, 0, 0, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20141 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 3, 5, 3, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20142 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 5, 3, 1, 0, 0, 2, 1] 6 46 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20143 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 5, 3, 1, 0, 0, 2, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20144 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 5, 3, 1, 0, 0, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20145 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 5, 3, 1, 0, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20146 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 5, 3, 1, 0, 0, 2, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20147 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 4, 5, 3, 1, 0, 0, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x1b04d1cd61814680c0a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20148 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 0, 4, 5, 3, 1, 0, 0, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20149 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 0, 0, 4, 5, 3, 1, 0, 0, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x5110af28885614446c6a2236154963c9e0a0a954a924a92c7753978aa9cbc514a601ca0553e502a9f8a922f5582200a92c7a5111b5230bc194442f6aa547054963c2888dbd4e5e0ca221735297fda8154c94442f0a0553352999b8a923094446d87b0f04502a72a8885fd40a9cc2a48bf4f0466a7006293601fc9909034c847ea6423f92e11909508cd4a846625423392a119693000343941aa1ca0d10a51ec7e263e3905969c82cb0e41654901fe01112b81e0a0c91cb22222256e439419a1ca0c90a51ea805907402c841f896c0ec1dce2225793e8fb5230bc50fa40408b814a1112bb9f47da110348087282a3e900f214a36906aa7c7d201f402c9e9f8990cfc4b667d1f673d85961e0a0d0ec15c274023a3907889c83c10e41e02720f033907801c02320dc006a6e0007),
      (32, 0x480fdd1c82cad203f7c901fbb480fdf9c83c41321304a21fda510feba887f6d443fb2b81f405b0fa1ad07d31662d2a90213d4811a3a2068d960147c90213a48109f2408d0d204692720f0239077fabc29793212fa99097e5110aca888d894442aca2215c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20150 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 0, 4, 5, 3, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20151 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 0, 0, 4, 5, 3, 1, 0, 0, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (48, 0x66051c32ca8d5b4471ed21a496f14189a03ac9b814b6d1097a66051bb688df1b03ea8d7169d690d1fb302ddd9815a4d5332a690d373142ac98a16e4d108fb67846533c23199816f0cc0ad365961cb24af418e34f0c50aad6285b81b04acd861820c30c25618618b0c307cd8255a6b0c0f6086071ac3030d61816be0cd35f0646af833257c18febb08c85d84732f023917611ae680c17)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20152 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 4, 5, 3, 1, 0, 0, 2, 1] 6 11 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0xe00b8a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20153 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 4, 5, 3, 1, 0, 0, 2, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20154 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 3, 2, 0, 0, 4, 5, 3, 1, 0, 0, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x8b18014893b31feb28f247e998ca7b538033555821a12e0ae795a24d230bc15f655aef85de196b51fcacd00a56892f162fff8b1802ca53b06529d93247f17933ed8c91fc6648fe352246518ca7b648141be3e22a71d5c9a8e9e8846db12e36d895194f698b202d45010922609a7110da2878be54342d86141ad30a0d658506b342835a2141acf08007b78147d3c0a3860096ccea3702748d93ba46cb60c363d041f27748d97bbd2d92083e46f53173819415a39638dea62c2f028f97814704012d95feb23cec70c8751b10b803e0cec1dc8fd0a53791a8d3ecbc29f655b6f85dfb7bc1b1bd4c5a1e46a32f2349378146f3c0a3c5de96b8ef4b6176386e3b1c479d8e238ec70de751b86ba8d89dd46b74e911767488b33a445add222d2e911637488af39c2c29ca007ce30060),
      (63, 0x3bd2d8e0c364944621f77a5b13b1c545d2232b36145ea231214a53b2e36ddcb43811ca00fdd3a46cc6803f79401fbba00fdeba446626c28bb3e1fd59f0febcf87f5a7c3fb0f541519c28234ad11b5ea98213531449e3fcbbd50555ea98293b2c4a781471bbd2d75d8e25cec712c801f5c4e1411dd22312e911887488bf39c2c7dce16393614669b0a33cd851626a629b2d6d1495a237c58c032529d8516405f94a62d46dbb924cfb7f1b6ee3994097c65500a32a8092b34053c1414cc163ae5667ff163010)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20155 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 2, 0, 0, 4, 5, 3, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20156 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 3, 2, 0, 0, 4, 5, 3, 1, 0, 0, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x923f64d4d075ea698cb1d5c398db624d4d318a2c80c316405994a6265ad5a36d6ad191d64758506afc28357a141abb0a0d4b8506a642835e1f65e12f782f2b095763c0a3dde051baef4b5776386dbb1c376007d74ea40477488b2ba44589d222bae70b0973858439c2c1ad21949690ca3b3896ad954455de969f6551167488c3b9c2c6e6c28c962538494a7524a530fec4a70d625385aba9d7ca53a8eaea74b5753a38506ae164f4a4b27a4e593d287488b4584e6d670a546e9117d9b0a2ad78e6fabaa54a4d4e17af1cf0d78e742baa5490f17c1ad9cab56ce556b672a95839f3aabd90d5d4f82aaf641534c63a8291bc58fc429c9c292253bda6abd95284006941ffd4a1000a507ffd283ff6942014e90dff748700ba437f9d21bf6e90df8a485e4d242f1a92178f470ce3),
      (17, 0x1612977801f5dd4d331dd22304e70b169b0a28db4b172a683056f1881a9a60ed4d3079185e052d6a3cb69696c58bffa529d6b247ec7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20157 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 0, 4, 5, 3, 1, 0, 0, 2, 1] 5 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (44, 0xc22572e112b9b0895ef844ae7c22570e112b930895c6ef49e6c225713a445f26c28b5844af6c10b20e012b36c49cd77e4acabe82545e8130a1e2fa708007c2c9d96de0551eb66f38593b2aad9bcdd6cde74b27650593b29ad9bcd39400f5c600c31f15568506bb59c4b52ee2a654a1008a386715d14a02e8a5057239a5b80285c2001e5e4725ce3005f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20158 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 4, 5, 3, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20159 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 4, 5, 3, 1, 0, 0, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (45, 0xcb29dcce8d60668e5bb344f8d9a27c8cd1cb96602bff2c1a93960d437814806506b21e051ff930d3a738585b9c2bf6d21943690c9fc509d66284da4cc4dc466177a3313761985e071426a5881390c409cd6204e6f1426ab910d75c685b0e342d771a16b9870cbbc3865d61c32e71e29df8f14f1c409cce342d6f0e19798f1502c685256285447102729870cb8)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0503
