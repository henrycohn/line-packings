module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0172

private def images : List Nat := [
  0x9b5f0408c022a0d7c9023008a120c0231f19ade39452c5980400e295b9a601000408ce8acad50880339b34c4043090e6cd711010674e2b2b4c0711938a46b10144646693bc006115179c69000c2441ed2ac02222135b4ef9c1c60114c48c078bdaa40804000467452b2b44e3008a6ca29041020118a79c0022a0f69c690080463cf14ac4a011913a66e58e698b984018ce1008a4c66d12006834ab9b84a3008e8a66d1400672ca99b1c62004a6ca294ce2c200c253d82200d07cd699b12e2004682e324b080119cb0388c9a5633c5c061152444e32014c74e0919c114b080119cb2024a645c919c0c4b88011a0b00144645c919c04309128bdab1200453cf19b0480118f3c66b7b632408c02284a011913cd2e010c2441f36ad239c5ec510069b22a200c243e337a8803090d045ea200c2434034c5ec510060110233a335b6517a8803090d12080331738bc04119914ae6e50804644e99b84a200ce6cd318c9c91acad300043090e6ae710080672ca98b0061008a4c5ed011023426b6bc04309107b573200c2441ed5cc00200ce6ac692004853ced9c1020114f3c66c01046645335b8803090e6cd71008c0231f14ac04119d34adb00104893ced5c00411a134adaf0012c2004672c801224f3b570001ea200c24348081848549ed201c6121509b404820469396d1218401a6e5c448510069b22f011c811a4c8ad2363e332acc0121ec202065cc047c90261a0b121ea2020664c049c102619cb1224a201c664453019912a5ea121860124a7c5d0019932ac69102704118a79c110114f19da80022e309486940e009102b4ea0098401a0e5a4483008a6be33120c0229b27c4486180482a4f7b4f192902011029c0c0611cb00944019cc8a6510114f19da88b06b9b8064144a7180493131331020122a7cc48200ce6cd718b0699b80659450200ce6ad3313880331734c4126115179c698826e3094869412309107b4ab9022e309486964082046639659c40453c676a1930115119de8331020126a8bdc09c0c2521a56386b9c006414d0009122b5ea5098401a0e9a642510067322974c02440ad3a910009522bcec34080121726bcc82004a6c9f16194400a0893e029b8c051189,
  0x8355279c69200408208a93ced001c61220d2adc081848934ab6bd5289c6920002200cc5c52f74804624678a9e39452b6980400880339ab4c4cc1008a4be7069e4f8a564009636cd30710062024a63a0919de76ce29590022014c7424919c4e200cc5a63214c0672ca98b242818046392b41942011cc9c66e6100242a2774c04624678a8ce1008c5a6327026c2291138c4a3008c7c53378d3193144018ce200485b671019847424b1a4026115283ce9018801216d7c40e0118919e2a0014463a0919c064080462a2f120c0231f28accc1008a4c5f20384684d2b2b586200485c9f17b632508c0224cc200485c26f141c60114c9a4ce200485c9b101248119d05b40471848941ab01880121706bdb0549e71a480010c2439ab8c8483008c7c57333840229316c8061008a4bdb00110233a2b6cc00200485b4ef12080331717c8023008a6bd312004a93d276c08071848941ab001840190e58c001008a4bced200c242a2f6cd023008a6be33408c0229b27c404408cc7c66b01102331f28ac806184883a6b009c60114c8a480309128bdab200c2441f36ac0040804629e7001ae408c022848200ce6ae7101046745335b6279bdaa40804648801217079de78cdaa408042015283da71a5238cd6e698042018a945e71a5634cdb07980412880341ed9a6514b080119cb]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6880 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 5, 4, 0, 0, 2, 3, 3, 2, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (72, 0x194402e23603064d80c9e90193d40327cc5c4950a8d240193d63427d4684fb0a8cf9192ee8325dd464bb98b8970192ede0327b4064f800caac0591040b220462d038b8997163436032a9806554860ca0151a4a2817004c14b844a981296c4223a8c4055b878e8b0e8a6c1d14d41805d0300b90601760327d006758058b120c221018442c064f600ceab0d15d01852cc24c4c8498980b17141450d024c4900c9ee019d580327c40675700caad089a5a0e154c1807282c87e04d2a60730080281a0169eb01954e013af006555004ebd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6881 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 4, 0, 0, 2, 3, 3, 2, 1, 0] 6 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (37, 0x1400b91112c646c6e84029a93c2092784144f083030a5884989b2631c04a0808941009281fa24638c46c8848b8ca10b13e21627e42c500821c60fc2350193e4033abc06555804ebb1e81023d02102c4f78514331d31220327bc2c5540050321cd71a032aa06d8770db0f0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6882 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 4, 0, 0, 2, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6883 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 4, 0, 0, 2, 3, 3, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (65, 0x1800c83001245d2148ba41b9944fb2e8fac621418c00501800ca3001a25d1f50c42839800a93001985f02a8be05597c0ac2f819a5f0338be067980087300112600204c004217c08a2f8118560d00ba42f1683fc2b0660560cf8ac19895833f2b068252055ca40c39481962c86f6590df0ac1c515838b290424560df4ac1bf1481f32c8728590e54aa10b9643992b070e560e58b21cd9583882b072e5508bca410294822b2b07185208d4b21cd1583892b07305508b8aa104148232)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6884 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 2, 3, 3, 2, 1, 0] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6885 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 3, 3, 2, 1, 0] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6886 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 1, 0, 2, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6887 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 2, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6888 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 2, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6889 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 1, 0, 2, 3, 3, 2, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6890 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 2, 3, 3, 2, 1, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6891 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 2, 3, 3, 2, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6892 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 2, 3, 3, 2, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6893 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 3, 3, 2, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6894 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 2, 3, 3, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6895 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 3, 3, 2, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6896 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 2, 0, 2, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6897 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 2, 3, 3, 2, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6898 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 2, 0, 2, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6899 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 2, 0, 2, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6900 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 2, 3, 3, 2, 1, 0] 3 4 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (5, 0x1a0399340736680e68cc11799822e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6901 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 2, 0, 2, 0, 2, 3, 3, 2, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6902 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 2, 3, 3, 2, 1, 0] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6903 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 2, 0, 2, 0, 2, 3, 3, 2, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (14, 0xea15b9c8cd13a96006ec304dd8619b039435e156710c24e46619c4b6d3761846ec310d81be1af0ac)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6904 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (28, 0x4b072c960e1d0e1cca540cd3a857490789926f11a41e2347c1368c039d1589f1c8cd43a8aa8841551087679d4b034464ea87335108581a082ba4061847e0c30fa1cb1f43873607327b039cf00669df13e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6905 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6906 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 1, 2, 0, 2, 0, 2, 3, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (54, 0x1aaf0bb55e0f6941aea40ff1a0a30b3a3d15207dec06ea985278301ba6603758ba0ded852a9ad81ec66c7a8ba1689741be3285a4650b46c9a6e98f510312b605eb61cc293c580dd3af9d825eb67ab01739748b62e8cc35c6630b62979699df2cb1cb4d9602b033495e19f2bc3305687f8a42179549bc284c0d54a406a130314c27da908375210a4a352cd425742231c44fe38e9cc64936543a649ad)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6907 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 1, 2, 0, 2, 0, 2, 3, 3, 2, 1, 0] 7 126 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (92, 0x4b0560960a02127394505cf4d853e9b0ae12c11d2582094d848075154612720a10ae53d81c27115a20e7e941cb6d898278ad214a18c42431882863106d026a620c63c3c8d28630830c60fe18c204244dc838ad10b04f212274c1c306838613058c8200eddc0a3908034c8fc2385fc46a3f88d57f11a6fe2349fc468bf0cf94c93ec9927d5e4e5334145f6747c4f27285852a83363cd650b4af2738de48753c9cdd79219afb14b9a0a303e403f7be612840a85eb8e92bc38a5526eef24311e005528d4b16abc3cef693980dd1bb6a0675357e88c8e5d38ef2e335273639eaf0df542604b942024fe38ce36eb180dd23832e13906f6dfc6e9ba0a9b741526e82a8dac71db38dd35f192)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6908 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 2, 0, 2, 3, 3, 2, 1, 0] 5 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (4, 0x8e072b1a085e3185645b0a3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6909 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 2, 0, 2, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6910 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 2, 0, 2, 0, 2, 3, 3, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6911 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 2, 3, 3, 2, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6912 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 0, 2, 0, 2, 3, 3, 2, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (14, 0x254186c9c13e94872f290e22381cdc9c22b93840b1a08be4a07448c0a490019d20033e3f89fc7f140)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6913 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 2, 0, 2, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (10, 0x26015c4c02bb980578750ae0e46691d4b019761872ec310d81cacb30ac)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6914 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 3, 0, 2, 0, 2, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (28, 0x4b072e960e210e1cda540ce3a857690789d26f12241e24995e128c03a11589f9c8cd63a8aaa841555087681d4b044464ec873359085822082bb4061887e0c34fa1cb9f43883607367b03a0f00671df13f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6915 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 3, 0, 3, 0, 2, 0, 2, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (28, 0x9b045736081676117a540cf3a8578906b1d26f12d15801a2b001420291158a01c8cd53a8aad4114367c7569d4b059e637b3b29d908544a082429ce1593604f8fa1cc1f43893607347b03a4f00454d70ee)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6916 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 0, 3, 0, 2, 0, 2, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6917 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 2, 0, 2, 3, 3, 2, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6918 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 3, 0, 2, 0, 2, 3, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0xbe0304ca16f5942dd3285b9bd0a0b7a13f2aa5c63269d2bad35f553fbd935bbdd69b0ac1719582e26b07f7d60feebcca5b76b5eaaa5c4b269d1bad333553fb97ceb62f9d6db9535f72a666e54d85bdd6db853a570a746e15bbdbdd6c208562410a05f62e83ed195b6b9c96d737ada875db50ceb4a8c71414fed41cf9df34da40aa5693a913657359aa00b2b57d63c8eac1a25d7b1dba599a5482c06902aad20ed04d96089b15556066b52ccd6a416095cc9d95e1a0abc33f578663552e36a4c2dd4985daa9fe0a94811528fb8fc0ca1f81415b1419483eb5609f1ac13dd583abab075655d434a93125552e2aa4c4c549899a892e29602c69e2a42231c5a40aad4d3ab5365448b050d5314ed4b335690582d1f1bd),
      (26, 0x2aa5c5b55e186abc218825cb104b7b41464c3ad24ce8f49481d6b4a077aa9710c9a741a503b5a49abc0adbf82159f02b696056dec0ada3849753041796056e0c0ada6cd8f5efc2eadf0183)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6919 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 4, 0, 3, 0, 2, 0, 2, 3, 3, 2, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (57, 0x5549f0c412e19b5dbeaa4f6e6d774cdaeeb9b5dcd942e05549f1aa9d5d582e2b28a1a64d892aa93dd553ab326c4ce4d8982081638825c5942a458f1c520841593626f30100e5b221c5627eaf0e32aa4f9554eaf1f81035827bf28a19e4d891aa93df90c3b9e4e53b414626747c8f2728b1d4ca3363d0650b76f27391e4875bc9cde79219cfb14fda0a31e3439fc5669a840a89eb8ea2bc38ba930c2f24315e0055d4989b)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0172
