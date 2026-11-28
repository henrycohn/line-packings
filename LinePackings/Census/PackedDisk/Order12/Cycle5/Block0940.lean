module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0940

private def images : List Nat := [
  0x320402524ab45ed3100242ad2a3e2c3100242994b3e3311006732d34c68a1180463ac99aeb092040252ea89dedabad34901162846bbab349011628461180474115bb64a940c0256ee48d6d0100242a9279e2c79a57a8050231481100683ad55a66c0308ab466f38d3581002532b699d2ea32d34900b740c2028487d2c589e6c710025327689d351180474255bada83008cb091453e501180463a16aa57201a159804e231480100683a7558d2c7308015a6aa44e93004aa11d1626768da8a1326023927008d47a151b4d849b08015a2aa3ce9011938a84fb5106030801522a93ce964d4405a22451e70204674257595b402046742f5595b20204674255595b79c544059e2451a7b4544051e2449a7008ceb2213595b592040251eab44eda3ec812a20232670288cb4e3548cef95a88129e023227b5144049e2441a7020469368b2be3611006732d54ce2abd5634ba0c200d230048b119154eae018486c2c55d66e018486ca055deae6100683ab758d3391a17a804e2314811804742e9aadb2bbaa999011628461180474249badb49d5c405d268356330048a118f546769d9c4055268356330048a11965466e01848a4a176956e01848942b76956e03e8812a20232671180463a169a57500912a00ca231d00184883ab7695737008ab08d443650008d26a2857c6ca040d26dea558d2e8cd840552675d6304544051e2449a705144049e2441a7100cea914964e364cd8405a22551e78d98404d26755638d944051e2449a712880352ec9a62f1288035a8c9a62f320402524a8beed9b2978900f52046038c245eb0695733204024a0aa3eedb8912a00ca231d06594405222449e7020468364b2bef411006731534c6d40308e4cec33c68a0388c9a6a71aef09d94405222435e74d58405a6253e2768914b00ca23a127c6c812a60232a7acd4405a22435e730048a119154ece308045224fa36f0b32938900f52046300489118f54696118047410bbb654100ce8914965a923004ab11d3626b0732f59901152046b32b38900f52046100ce99149646d44284025a8c99e2fb9a159804e23148ab2d38900f520461180463a09aaef240954b00cc23a129204025a8a89ded90914b00ca231d0308045220f936f5bb2b38900f520463004891194546ce6008ab08d444a0e1180463a15bae483080452214936ee7da8812a2023267100cea9153646c86100242ad479e331008ca9a1772e4811804531d69a6b011804532d48a66e020402524a89ded032b38900f520461100662916a3e50100ccb111454a0e100ccb111453e5011804531d68a67505248129e02322711804532d47a633130c025a6aa3e29,
  0x1157a090c33a12355a204ae45262fb8915900ca231d01556605a6463e29030968a6671aeae85dc02552c99c6bbd5c024d2c89c6b30054b91915266e018546ca055a6ee018526c2c55a6ae8cec405526735631180ebc249595b430052b918f52634020526d2c579e2a1100eab2c999e2a60094b88d242e0e100d69915163e8810096a9a0b73648055c024d2c89c6b100d4b910f53650100d68914963e92ad9c024d2c89c6b00915900ca231d030052b91945262e8de84049e242da7100d4b91125360e159803566e59531011f7a090c3424a51002452d279e2c01194b090e3424a12257a80903398a01154b090c33a12129f7a00cc2424800954991c965a0654ab789009638c21008ca29117de46b38c02466c48d758204025eaa79db39204025eaa79db000912b9191551c6bbd4205264624f112a57a00cc23a0800956991c965606552f199009638c2bc94205224624efa288015e286bcf3bc902051e4544ed00914b919154dc6a288015de8934f175ab3490116284651002452cd79e3351002452ed79e33349f7a805023148652f34900b740c27100685ead58d33ba46b6ca143008e9b08015e2aa3ce94080454a1479db7b55634ba0c200d2aa58405a6253e27342f59804e2314875aa99901162846aa46bbc1d23008c9a58405a22551e77180464eb148d77408045525679db04080454af479db0a284025e2c9a4ef12257a00ca231d09204025deaa44ed51002451f2bb4f1bd144049e2441a7452ef8a85361006bc0c024eae48d6d01154b88cd44a0e65ab38900f520469204025eaa89ded01154b88d2441cc62040252ea89df234942052e46262f32880152e8935f1155c605a646452b34902052e4545ed155c605a646262b8b2b3b900f520463288014ae8836af620402524a89df73410204aa453eed1558605a6453e29159860526453e2914d8605a24551e91598605224549e9b808aa08d2441cc6204025a8a89df29100242ad479e2cb808aa08d24360e1308035a6eaad313204024aeaa45ed138c025a6ca452b3204025a8a9c5ed3100242ad47c66c1dd2b6ca143008e3080462a93b45e8]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37600 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x112c062c6abc191b0d112c01112c0f28c27d2bd726131db128c2682ab62d29eff31b6deb191d71131e5d112c1b28c2742744e426b930191d70191d6f112c36112c13259ba9111d1617ee2517ebdb15b00c242de318b5cb231aac229380111d0e21e95018ab7b201f401fe55215b5fa1b6a781b6a5b15abb91e3a681b6a821d1d501c482615b5f91b6aaa17ea7d1c239a0cae191633341633330cae0c0cae2016333718d1011b6d69163643191d51131e53131e521a67b91a67b8191d52131e5418cc5917ea4f16380f15b00315abdd1413ba1334040c9b7012958b111d220e34a710a6b00f20970e34a90e34ab0e34aa0e34a80d34150cae240cae150baaab0a8ca70987c60801d8070167060b1505060f04082f0389fa0201c60185d5008b1e),
      (16, 0x3508383607d0350a193422f8331aed2fa42b311f78331aa532208e3115e330a2ad2f9d002f9d292ebaea191b0c2d25e9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37601 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x4dd8e24c66464c66451a67e31a67e14c66564c66474bdc6c4a5dae4a5daf112ff715abd749a80d485c7a485c7b4797de111cf90e35ec0e35eb47a0fc0e35ef15b5e40e35f10e35ed0d34130e35db0e35f20baaa94610fe450e764402f54402f4050604040826438ec44281cf410da040424c2bd7042bd70c404248379a4039e54c39e54a40425539e3f615b5fd39e3f739e48415abbf39e48339e5683fd6ca1c482315b5fc3d4c183d4f0f1c238d39e3ca39e3cb39e45639e455384af43d4c1939e59739e5d039e59639e5cf3e59283e59293d4f103d4f1e15abe5384c9d384ca0379ce8379ce6379ce7379ce5379ce4379d07379d08379d063c81523c81500408183b810f3a34d739e3d139e45a384b14384cbb384cbd379d31379d33379d2f),
      (93, 0x61beda61bed8112bf66097ca5f95715e955339e54339e542112b9e5d9dfc5d9df93797e139e58f39e58e39e52f39e52e3d4ee9112fe249add85c9bd45c9bd2569603569602384cb35b91a55a1d415937b9581b565937b8581b6a57298c56962356962255bf10543588112be8112bb22c6aba4c6622112bac112bbd4042772bd7432bd74c28c2640e3fc329f25d29f2604c66584c6649112bca28c27027450f26c0e827450e26c0e7112bef112bc2529df8111cf1536b53536b5411300652b313503f34513b0b49971f111cec4a5bc75042eb201f3c1fe54115b5f817ee2117ebcc15abb41fea9c4e6dcd3fd6cb1c482515b5f74a5bc94a5db01c23964f69ca17ede917eb354f69c6485ab94a5bca4be0544e6dcf4e6dce)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37602 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x17ebd715b00752b314503f20513af75042da201f3f17ebcb15abb31fea9d4e6dc93fd6d917ea7c1c239917eb344f69354be0574e6dcb4e6dca4dd8e470f55171f22b1a67d61a67d470f5556ff1934bdc6f17ea4d17ea1c112ff915abd649a80f67e7266ee5224797df111cfa536e026dc35b47a0fd0d4f6015b5e3666e7965e24e0d34146c686c63504d0baaaa6b910e450efd6a04ca6904cc050605040827438ee94281ce410d9640424d2bd7052bd70d40424928c25368f16268f15d40425617ebcd15abbe1fea884e6dc63fd6d717ea7e1c239064e40b64e40c4e6dc764e33568f16064e3333e58163e581717ea5064e36f15abe467e6f164e3700d4f5e15b5ea666e8865e24d0d341064e41263504c0baaa462848a6284880408194281d3),
      (96, 0x28c26728c25174738d1b711d7963987863a1112c1928c27374738e72cf3979639772cf3c112c35112c1217ebda15b00b242e0318b5d77ba4f418ab91201f4376d75a15abb876d75b76d73e3fd6d876d7621c239d163e370ca83e18d1074e6dc4163fe77bc89d78639d7a3fa41a67c41a67c379639478639e18cc6c17ea4e16406015b00215abdc1413c767e7310c99dc12958c111d2177e91a10a6b80f20980d4f6115b5e876d75676d7550d34160ca85b0ca84b0ca8560a8cd609887c080319758203060b1705060e0408300389394281d10185c155bf14543589112be9112bb32beae12beae6112bad112bbe28c2782bd7442bd74d28c26328c24d74739174739070f55470f553112bcc28c26f74739272cf63736ebc72cf67112bf0112bc3),
      (43, 0x8342b982ab17112c443220d37ea0445ea0ad81e25581e256112bf76097d05f95745e956168ee2068ee1c112b9f72b41872b41b112b9b4e6dc8806bae1a67d768ee1e17ea57112fe349adda6bb968452d2743ad185b9e8d7f3b8f7ea5df7daa062ebaf37c24cb2d25eb112c052bead9796384112bff112c0e28c27c2bd7272bd72c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37603 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37604 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] 5 18 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (25, 0x864ad2864ad730a2b186277d86278730a29f7f24338522ed5939b95939ba5939b75939b8572fc330a2b015a40384a73d84a73b15a4042f9d4730a2b22f9d052f9d2e2f9d3f30a2a02f9d1d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37605 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37606 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (40, 0x8a1568891de797632994193c981b7d97632a96993a901c0030a29a94194d95cab995cab830a2838a156689330488ae1330a2849415659415669415918a1560891de093c59c8f1215921a73921a74919211901bf130a2928f121d8e8b488e8b478d882d8c86638c86618b860b8a156589333588ae148722f1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37607 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37608 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37609 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xb4a687b3a66ca2a1b59915679c3c34ac5eb5ac5eb49c2ad69912c39c3c52b27393b1f5509c2af09912d7a2a4a9aa67d5b06974a2a1b99915649c3c51afe22aafe22b9c2aef9912d6a2a49caee3feaee3fda2a1aea6ca72a6ca74a2a14e991563a51809a415a1ad16639c3c32ac57d8ac57d79c2ad49912c19c3c4fabf279a966259c2aed9912d4a2a4aaaa67e2a96624a2a1ba99155e9c3c4ea8da28a8da299c2aec9912d3a2a49da7e564a7e563a2a1afa6ca42a6ca43a2a14f99155da517c0a4152b9f9526a36427a36428a2a1aba364a3a364a4a2a14b379d32379d309f959ea118b0a118b1a118b3a09926a099409f95dc9c3c339eefa49b1b0e9c2ad59912c29c3c509de7a49b1d729c2aee9912d59a212a9a21759b1d539a217c99155f),
      (11, 0x9c3c35b2738cb563859c2ad79912c49c3c539dd31f9dd31e9c2af19912d8a2a4a4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37610 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37611 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 7, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] 5 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (80, 0x9c3c2ec6f394c5e470b27372c4c8789c2ad09912c79912bdc36eb8bf98409c3c48c2c57dc2c57ec2c57bc2c57c9c2ae69912cdc2c577b7988dc011cdc011cec011cfc11196c11197c111989915e7c01367c01368c013699c3c2dac5e6dac5e6bac5e6cbbd0ef9c2acf9912bcac5e67bf983f9c3c47be7092bce47bbe7091bbd0f09c2ae59912ccba62bbb7988ca2a4a8bde7e9bce47daa675bbbd0eea2a1b899154dba62bdb79b8a9c3c46b9bf66b9bf67b9bf5bb9bf5c9c2ae49912cbb818c7b7988bb698bbb698bcb698bdb6989eb698a0b6989fb698adb698afb698ae99154cb69930b69932a51826a415ddad15ea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37612 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37613 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] 7 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0xc80ee7caa4b7c78b1dc7880fc80eedc82d1bc7880bc80eecc82d1ac78814c80ef2c82d1cc7880cc80ef15c9de8c78815c80ee1caa1eac78b1ec78810c78af6c788f0c98ef9c9ad26c80eaac0136bc78b1cc7880ec80eb7c82cefc7880ac80eb4b69931c78813)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37614 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 4, 1, 0, 3, 1, 0, 0, 1] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37615 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 1, 0, 3, 1, 0, 0, 1] 8 30 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xcb8c46)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37616 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 3, 1, 0, 0, 1] 7 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (57, 0xc80ef3c82d1de687a3e53ba3e53ba2e4a107e38e2be38e2ae38deed7214be2c7dbe2c7dcd72149ce98b3e1d1e6e1d1ccd72152df987bd7186ce0cf70e0cf2dd721abdfa1c2de4141dd3ce3da91c5d71866dc4bcfdbc429da9ea5d9c171d83754d721bcd64bd4d62a2dd1ce87d1ce86d5aa5bd1ce90d1ce8fd1ccbad1ccb9d483d3d483c3d307a3d2458ed1ce4ad0819ecf91ddce9863ce9864ce9862ce9861cd05abcc0deccc0dedcc0dee)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37617 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 1, 0, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37618 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37619 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 3, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37620 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 3, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37621 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 3, 1, 0, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37622 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 3, 1, 0, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37623 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 3, 1, 0, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37624 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 1, 3, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37625 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 1, 3, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37626 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 1, 3, 1, 0, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37627 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 3, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37628 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 3, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37629 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 1, 0, 0, 0, 1, 3, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37630 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 0, 0, 1, 3, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37631 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1, 3, 1, 0, 0, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37632 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 3, 1, 0, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37633 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 3, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37634 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 1, 0, 0, 1, 3, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37635 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 1, 0, 0, 1, 3, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37636 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 3, 1, 0, 0, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37637 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 3, 1, 0, 0, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37638 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 3, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37639 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 3, 1, 0, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0940
