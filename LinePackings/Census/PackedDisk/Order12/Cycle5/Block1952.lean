module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1952

private def images : List Nat := [
  0xbbc52546860118975aa68100d9204a5518022053b38d0011c2351576c1128b136980835d5c674180248d5b28489b12ea80835de06abae68100d9204a129f2b80898d18610166752492b616742e69100da204a33a6cb0811a2888121b0a80cb9d9c463aa6810179204a122b0b100b9b8cc01a424308f8d15603aa68100d9204a012eaa184f6c91065934880877c942012acb20535b8d000a66728954c59600a28a308f3cd5603134880877c9420392c980878d142a3c52436e034165b3d4022053ab0d05458022055bb8d2b38d46464201149740d664e8201149a3d40220569b0d08b00a25e861224fa80cf95da2444ab5458022056ab8d254682410176c8ce900cfa5da2444ab04082548ce659148385245e860114dbc96ea9a034b080942e6a100d7a04aa222cb09479b88074cd782ea0121a59414022054b30ce434c205e507115443cc2051528119683ae6910156a04a7540c2266612ad1a4940220568b0ce43c5455e4601191732c6810159204a6440a25e861224f92a0241015b38cc5498022054b38d0b02754919138d6e7240c24ec612a9140a8ab18128b08eb3980240d3a28482018ab184e8d112202caa184c7c910a2a42410176c0ce1214025a12a30ce1298024914b38d0b380c2266612a9134100159d2a288c658c40468e40952008c47514885993800d693082451cb440c205e4e61154019c4620509d95400a84538c895991020c20560e611520104e34d8a442d5bbdb2a89055c0c0011c23514cb41120088e648c855a151010aa38869599110148a40c465a4f758860560c5091203980240d3a2848038860560c50912009c465106859530380c2266612a918a9f4b80876c9027d22ab09079b0808d26cb09474b8800384454ec64519104044555c64599370a74b80cb4c58480aaeb00cb4cd847266cb00878d14268810356ca23a6954a0241015b38cc8080e356ca23269bbd4022053a30d053e4241015b40cc93d4022057a30d0a3e424100bbc0cc546824100dbc8cea3d4022053b30d05458022055b38d26249674e8201a0b732a6810179204a434c2056567115175580240d3b28487249682ea201a4d83ae69100da204aa3d53b1e2023123756e68100d9204a2012c8d2cb19df2549f4b80834c586aadd3b0d2023227ab45044ec4019cb63936980878d1427412ca80879d9429540813eec22a27012c68284dabd12102e86ca8779570bbd53a1e2023123012c672853ab510a0d9792620229e705882540d46490fb027569a03595e853e34b80834cd865c1d5b0d20232675466cb00834d5c6a3e2ab00834cd869b997a0d2022a27ab993b0d2022a27b3993a0d2022a27,
  0x8090404956719947aa4022057a30d05008815612619d67890405152819965090405e50719949090405150719965090405192819d69008815e0a619d57aa8022053b30d0542a241013b38cc942e24100bab8cc54ae022051a30ce54ae24100dac0ce92a8022051b30ce82a4022057a30ce7890404956819942015593ee2441a72018eb26025526740954b3e402322734008136ae22a570188255e0e651124384604ed051194340081364e22a97008867490a65a156588604dd4509101200a23e50332977a88205e5461910ac2e69100d7a04a9bae6810156a04a4c6eca00877c942ac14022057930cea3d40220579b0d0055e69284d2c5165458022057ab8d203882540d6651121410aa008f95986a1193b26203396303d4022055930d07a8440469241996742e6910156a04a95140220578b0ce33292b80898bd428a89664e82019c963ac6810159204a8494022057a30ce7a84405e50419946a04605612511d605a754919138d6e32212b804dabd4499808159cc22a1553eb2b00876c10293eeaa09078b080a466cb09474b8802526cb08115b8c8049e6a284d2c51613a74b80cb4c584142aeb00cb4cd841228ab18128b08e0118ab184e8d11255242410176c0ce9100a13eec322157204604ed051194100945410665a4f3008e6560255a69042c6928447510d0090aa38869599182046055d25119634100159d59288c0184454dd045196438c205616611522494015197820ce0284403e50419940204604dd05119420195b4662339697c94022057a30d0ab980240d3b28489980c259c812a9175980240d3a28485080c2468833ad323140159d4920d0838d792ea0121a54d40c2466612acf4cc0c246c612a8f8d80c2266233aab7d00a246e233269b4c0c2262612a8fa480a23ee233229a480a23ec233229a440a23ee61224db440a23e861224d7d00a246c23326943c4605e4a6121574ee6810156a04a64c0a246c61228f62634b80877c9427266ca80878d9427d2424100bbc0cc8a98022055bb8d27d242410175c0cc62636980877d1424b80c24ea612ad183980248d5b28489b00e226a2342eb856e69100d7a04a8a80c24ee233aa98a85443ee0349a58a80c24ec233aa901242538d4bc10da285243ee0341a52020eb25869556320156a4582449e72014cb4dc2452277592c980878d14264d2ea80835de0664536980835d5c6934d682ea2011c9]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78080 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 7, 4, 0, 6, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (45, 0x1c76e0194a951c76e11bca95104a95194a980f5a991a76e1194a961877fe15cbbb17da99164a95164a97164a96164a98104a690f5a5915cbbf14497113926612bc0f11f5c30dd2a8104a670f5a580e76210dd2b60c40970b4a8c0ac54709f5c30852a807d2a807d2a906995e05c00004c01a039a1e0298ea0298ed0199c40199c50199c70098f0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78081 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 7, 4, 0, 6, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78082 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 7, 4, 0, 6, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (15, 0x22195d201a201f40191dc00d201a6f2218ea2398f01e99c51e99c422195e2198ed201a1e1f401a1e99c71dc000)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78083 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 7, 4, 0, 6, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78084 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 7, 4, 0, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78085 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 7, 4, 0, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (15, 0x274cc60696f104bd3e22199a22198e274cc71f402b1de61e1dc02426bd940696ee04bd3a2512b2249d77249d73)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78086 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 7, 4, 0, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78087 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 7, 4, 0, 6, 3, 0, 4, 1] 6 47 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x6938201a82c01a82d03965e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78088 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 4, 0, 6, 3, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78089 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 7, 4, 0, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78090 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 2, 0, 7, 4, 0, 6, 3, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (11, 0x2e0ceb2d914d2cdeea2cdef42bd4892ae13f291694291692281d85281d8b281d89)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78091 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 7, 4, 0, 6, 3, 0, 4, 1] 2 1 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (36, 0x49bde94627b64849c6475b29464afb453bf844996f44990e43e4e642c9c941d4cc41d3dd37bc0637a79e35eef940f5c13f63b13039a03459e93e72143d763b3c4d8f3b97883a05592f83a7394ae838779c37cae836914335df28345f283376f33203a63105703011432f83a6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78092 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 2, 0, 7, 4, 0, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (43, 0x5a709a194a5b5a709b59e1f65748a35748a25748a45748a558d652194a5c58d68a58d62e5724fb5724fa5724fc5724c75724fd56927b5576ea52cb8a194a58547808194a4e52cb8353d7f852cb855192a85053314e88b3194a595053324e88ce4e891c4fca814e89084d1217194a5f4cbbe84becb34acc9f194a564becb54acca6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78093 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 7, 4, 0, 6, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78094 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 7, 4, 0, 6, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (31, 0x2219001dc01065c0842219566799ba669a8b6299e11e99d62218e265c07e5fc0051dc0026398566491a06398556299e3629a4a2218e46188b86061046061055fc0075e400b5d626b5c613f22196622196a22195a5b08f8221904221908)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78095 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 7, 4, 0, 6, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78096 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 2, 0, 7, 4, 0, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (31, 0x25124c7eca097dbbfa7ca7b77ccafc7be4dd7a5a9179f25778ca7877f5bb7376ee72ca6276917d75da82740df8733bec72ca6e10504071197570cd946e3c076f83ac6e27a16e4aeb6d45e36c99156b17896ab9a16a9146690363680404)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78097 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 7, 4, 0, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (19, 0x80f0c4194a9980f0c517da9d144ac36d45d68353b07f534a0ac54681e4de194a9f82f25815cb8e81e2ee7f5351194aa080f08c7f535215cb8f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78098 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 7, 4, 0, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x1dc00c201a671e99bb1dbffe)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78099 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 7, 4, 0, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78100 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 7, 4, 0, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0x8670f742cff9194bb58670fa42cff884db1c42c9ca85cafb84db2942c9c6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78101 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 7, 4, 0, 6, 3, 0, 4, 1] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (67, 0xa476e4194b88547800a357f7194b85a357f88cd8e997c8a595476e194b892756a415cb51954766a2cc6aa1c776a064f7a064f68cd8ea9f19c89919e39919e19ec5d49ec5d29d128d9c12a89b88bf9a8936194b7f194b7d991a4a5576eb52ca65194b8398f80852ca4e52ca588cd8c252d03297c8a497c8a215cb45968cfb27512995494c27599515ca18904a6c945a5b931a6a92c04b9119ba904c458e5a958fdc1f15ca168d72518e5a948d72508cd87c8b40018ac00b89400789400542d3a888454987bbf987bbf8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78102 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 7, 4, 0, 6, 3, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78103 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 7, 4, 0, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78104 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 7, 4, 0, 6, 3, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0xaa135ba998dda84a6ea84a6fa7c6aea564eea649c9a564e6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78105 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 3, 0, 7, 4, 0, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (73, 0xa998e0a998dcd499c82218e321995f21995db6f58ad3e104d2c001cf75c5d1548922199922198d22196dd09772221969221959221907cf758ace8131cd75cfa84a65c5f6ebccd7f7cb928dca759ea84a66c97618c8ca80251218c79253c675bba84a62c5f6eec4ecb2a84a63c4ecb4c3f58fa84a61c275bbc108acc08efebfd489bfd493bef5c5bde26bbc166fbb1d61bb1d65babde8a649cab95b1cb83bf9b4cd87b7f5c6b6f5bdb2ecc1b51788b4cd8fb3f214b2d9e9b1f63b44998c43e4eeb0d38e37bc01afcb30ae75bdad75c63c4d87ac05523203a7ab8559)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78106 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 3, 0, 7, 4, 0, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x22199b22198f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78107 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 3, 0, 7, 4, 0, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78108 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 7, 4, 0, 6, 3, 0, 4, 1] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0xa998e1d9f5cfa84b8ac5f6ead8d8bed7c8a3d64957d591ff)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78109 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 7, 4, 0, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78110 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 3, 0, 7, 4, 0, 6, 3, 0, 4, 1] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (31, 0xe39331e2f371194bb6e2f374e13de885a7b6e13de922196722190521996e393c01e0538edf4b30b0d3f7def585346cc139279e393c06dd53dddd54cc36b9a0dce3b1db75c1346ef921998a21990e21998c21996fda198cda190eda196f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78111 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 7, 4, 0, 6, 3, 0, 4, 1] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78112 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 4, 0, 6, 3, 0, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78113 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 7, 4, 0, 6, 3, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78114 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 7, 4, 0, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78115 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 4, 0, 6, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78116 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 8, 4, 0, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0xeb999cea1200ea1238ea1202e89202e91277e89238e73bf1e69277e4196ce59256e418df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78117 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 8, 4, 0, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0xf0199cef1238ef1202ee1277ed3bf1ec9277)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78118 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 8, 4, 0, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78119 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 4, 0, 6, 3, 0, 4, 1] 5 22 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0xf298dff31256f2996cef1200f19202f19238)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1952
