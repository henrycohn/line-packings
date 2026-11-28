module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0165

private def images : List Nat := [
  0x110233a6b6c142011914cdc65080474533698483008c8cd6e441420124c3bd237c66c0114774d020120a3b50201a0d5cdc401142449af3c4c0122132b5ea741020124a3b4c0509122be2c508c0239336c1af8c942300890190254a2f2b48012a513bda81200463e3359850019cb4cd84839020124a3b40e40804828ed01102339736c0d01008c4cdea008c0231315b8801214f6ce060104664573720803090e5ce2c008c0229f14b004119d35b60812080332327a9c61008a8c9a8408067b5738104a200ce9c52c100ce84cab4b24a011911a5c66280474c6981802819d34acad508c0241336bd528b04071127849ea1018449e137a84061127010c2439738b0d00090d7c94400880331317a800119912adc801046745736a00222a133bd2c01840229f06a0060094d7c52400984548f14b804408d05cdaf00944649313be507a84061127010c2441b35b802200ce5c52c041ea1018449c80309106cd6e008c0231f14ac805327119de8201528bc676a0808398938d725088033a698b004309106ae6e00880339698b048019ed5ce0492a2c101c449c4a300904cdaf9b62a101c449c0c119d32ae083384022a326a18e2004a944e912880341b34b848200ce5ce2c120c023a335b40d8a84071127010c2449ed5c24d8a84071127011023426b6bc0a011911a5c6201c6122506ac0411a135b5e89314400a0879e5151002721a764d4400a0879e4d8a0407114794144009c869c00119d12ada884de81018451e1251002721a7041e81018451c1051002721a70000463c6959a500114f1a5861218401a2b7c848510068b1f2011c811a4c5c5f2011511a5860126f409865c4049b9026197172ccc94469201cb332711a4807826c30a082ae00720469acad1c12f930065958651002821f26026e30a082ae130114f1a586548046446971a331a5ec011471026e4120a3b4100114f1a5860098401a2b4bc51019924bd4470a4c301444c542610069b9318094401a4c4bd91011523bd0271a08101845484e019924c54473448848ea2004e200cc4c64a12186011ea8c8483008a7ca2c6c0ef9280448dc29b0c051131121860120a7c9d03b64a011230094401a2c4bc488288071992,
  0x5261804829e91214401a6c8bc04820469396d01102332335b8ce2004a6ca290110233a335b4808aa4f69c69101c8848ed2ae0b1a66e011872026c545e71a5861008a8c9e8330801226e82a2a011931a5c671840231338a84a6100683a69508c0232334b8ce408048aa4d74c698b00451c48718048b26b011861226e5c5731a60e01187702061224d2ad862004a93e2901880129af8a4483008c7c66b128c0239319b6488a840711876188012a127a542200ce9c52c501023426d2bc483008c7ca2b01880129b07a5c62004a6ca29044697300451d731a62e01187618801226f8a812119912adc888dd34ada6011c09b08a89c6901880121af8a8483008a7c66c019020122a7b502818049b96d71880121b28a806200486c1ea1020822a4f3b4111a5ec01147139860124a8a5b28a04071147101c664e292ae6c51002821e70314400a0879e507a04061147708c0232514ae707a040611471010454a2f3b4d0200486be4a48dd38b14401850200ce5a66c04d44644677a2408a88c7246733040229f2820ce200486c24a01942448af8b04a3008c4c66e0444664cab720cc1008a8c9e83200253e3261186200489c1ea819020124a7b551011931a5c65300474c69818ce1008c4ce2a7198400a4a8a5409b08e82467419420126c8bc4a3008c8cd2e809c60124c4ad701a66e01187819020126a7b448718049322b038698b00451e4f011911a5669b8698b00451dd0618049a46b48d7193806695d140804928ed201cc9a4e35c24e618048a46b1200683573711c62004a9c52c821420124c3bc80931c958cf1128c0239336c08063a0958cf3839020126a3b402711933a5700098474d693c5ed3c64a01123]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6600 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 3, 3, 2, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6601 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 0, 3, 3, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6602 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6603 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 3, 3, 2, 1, 0] 3 4 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x1980013d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6604 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 3, 3, 2, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6605 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 0, 0, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6606 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 2, 0, 0, 0, 3, 3, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (34, 0x2c3f804c7f0098fde131fb82c3f78402361001042000282c3f987c5f40e09e21a01dc3050302462d0c140a161fc4122fd8587f2048bf80d03482c3e1850095098f861003481e04a834236050c160917e00e0410105ec020bd60417b4082f500b0ea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6607 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 2, 0, 0, 0, 3, 3, 2, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (40, 0x18940c131fcc263f904c7f118940a3818b4742fa0e05fc1c0bf62d01dc562788b860b1c0bf03617b06c2f50d85ed1b0bd6350eec640030b872d0e09de1a01d85c3480c4a04170e5e2e1cb814348028691050e5a2e1a441439702872f050e602d01d85627781c00a1487762600184b87508b123)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6608 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 2, 0, 0, 0, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6609 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 0, 0, 3, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (24, 0x2200f44401d08803792407b23075e4301b0860391100d022015044032c8804410c08021810c0000c40001790408d1f81d80000c0000190001120002383d003c7a00480011b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6610 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 3, 3, 2, 1, 0] 5 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6611 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 3, 3, 2, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6612 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 0, 3, 3, 2, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6613 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6614 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 0, 3, 3, 2, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6615 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 3, 3, 2, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6616 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 3, 3, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6617 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 3, 3, 2, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6618 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 2, 0, 0, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (27, 0x613f0cb698996d3162e91305b4c48be97b17d2f72e912c5d2254b698b96d3152e91325d225cb698a16079a2911b8522374ae43c1488de2ae1ee52237ca44701448762890ee4ec68c9b8cb92f09e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6619 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 0, 3, 3, 2, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6620 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 2, 0, 0, 3, 3, 2, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6621 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 0, 3, 3, 2, 1, 0] 3 4 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x18823f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6622 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 2, 0, 0, 3, 3, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (64, 0x381cec761d290852e984fc43430c6761ba118a512289b544c9b4686190d0c329d87a0404bc086676456cec9f65e03c83d68413dcec3d09e44f74166108407ad0590f9a18533d30a46ccb88f4c301d87a3404bb8761e10d0c2a9fae183d30a87a6168eabeb0ad9da3430ac7d9784d0c2b9e985c3c83d47907a0de2f41d86e93b0e96615124ec3d21e44f63b0f0a755f54d0c2c1cab26381cd268617cd0c2c9bd2d032e60e6ccb8cd42d09a916b3430bc672da0cb90f19721c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6623 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 0, 3, 3, 2, 1, 0] 4 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (50, 0x19252f984b4a6300ae9d0be1883d330a5da592e68c066ed60b98ac1737582e64b05ce17c4daaf59d35dc64ab952256f2efad2e20592e6a728c7160b99ac17395700fead1e8955874aa70eb2ae1f09613b8ec3751d874c539296761e9cf227a1d8787529322a2c5b14395224b2b64f97aa72ac853a5a9a68bd24c2e6c96292129982a4b2b449656a9007691f89492f09f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6624 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 2, 0, 2, 0, 0, 3, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (65, 0x318229630406d708cd9e06829c13b603402fd78cdf706cbe5a1f7b52b0ea2265ea4553d48a97910ecc451ade11e438a32f6033f8e4ba95def1cbb5a4a76b424ea22617ae21ba63db5ca90ee78f71c975338a3a739470ce069d1c0d3b2b80c556a8ceaac451538779570fc6f9098da22d12c2819d89e3539d3ca72598eca3637052f3b1fb2da22cd458dda872dc6c632e9f2f6ce55b5b5ca794d17a2d4aea12c53825330f32e686d3cc4da0185b3c0d36601a690088d9788112f0a2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6625 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 2, 0, 2, 0, 0, 3, 3, 2, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (64, 0x382330763a9508570984fcb8eb1f0762786349a446087844c9b31771f62ee409d94658947c086716856e2d42e3e03c8538f914c4eca33370531416694840a710592444a3fd3d5d7a65cd262ac6e9d946889479c763f5a251c74469b73d5d7d0ea531b44590adc5b8636ed0b8f96112674188ce3c8534790a61f22a59d89e23b1d4c615140eca34b705303b1faeda22c60b52a1cab763821cb02a931a95d4be50d732e69065cd18d42e59a9190803286ff2b38cb923997245)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6626 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 2, 0, 0, 3, 3, 2, 1, 0] 4 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (4, 0x64855cc92bd0c2184184b6b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6627 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 2, 0, 0, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6628 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 0, 3, 3, 2, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6629 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 2, 0, 0, 3, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (94, 0x2aa5c2ce5ef9a9081d397be272f78ce5ef09bc62726313eaa7f64e520ea90811394836729034e520594a7ab50758260a8254115aa822b32b6cfe9ce63d30b249cbdd1397b9e72f77ce5eee95b7fb378c1a4c6284e51fd9ca3f93947e6728fc4a53e594a7bd4a25b2944b5c4a04b9e91b5492604e0d085249393833fd397b4272f67d1e29ca2b44745687a5d52c498c0e08042010083cf20dbd0c0e4a181c7402dea805bc500fe7a01fcd2b6fea7f46a4f48db9d13ef397b0e72f614e5eca9cbd932b6fde6f17c4ce9df9a547933ae0a6153acadbf897544326314a4c608498ae90683100d05625aea5cb5d4596a2832d44a656dfcca698b93181f2514223e48447c9188f922f23c6aa42423c7c921)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6630 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 3, 0, 2, 0, 0, 3, 3, 2, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (34, 0x2ce0d459c1a7b383696706c6ce0d959c1b3620cbd644e26c26c5d8c267620cbf613630b09c217cd5e3c83cf5fc81abf902d7091aac11d75823b2b848dd7091cac11db5823bab63fdd608ef620cc15823c2b0478a8b1512763504ec6a6ac0be23f18f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6631 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 5, 3, 0, 2, 0, 0, 3, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (73, 0xadc5415b8a33794f6de7a00ad08715a101814d82567c38adc4c95a0513794e2de7a10ad07895a04f814d96944ba44a3ccbf9614706b0856e2e515a15080422790a6efa0538adc61bda4da2b717ef27805d40d8a512eadc14ceef8ec5d425c15a1202b423856847dcb1f89e925f4a25da251e3cf492d3834be2b71128f1fbd15a29b8d73326424cf214b500b8295a0492eaeaa7a4974f4e8015b8772b40866f298cd2a3d95a04571aeaede7a1c99095959d680d024e944bbb70532b6e3640d07d014c664ad023053197264252d40fdda7195)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6632 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 5, 3, 0, 2, 0, 0, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6633 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 2, 0, 0, 3, 3, 2, 1, 0] 3 5 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (47, 0x2b675e6f1936157ac159cb79d4f1b34da16157ada50d8680976f32bb49c19ce15b3b19381fc200311e41e9be80f22b676ef22ac6543caa50d887913d72f95fe543ee159cb865c87694362a025d9c7ae0870671456ce94de324c9c10790a5f70ac1d9e41e6c7ae0b8c38830abd7e1583cc5a8a5890ed6943631e44f3c3e55096071b0ac1d60f1a5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6634 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 3, 0, 2, 0, 0, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (37, 0x554b8315b8aa1c70f2aa7f58ad08815a1022e63245683f0d486a0e389a1c41e45683c871074a512f54925e8e0d16871c45a2b45a10084efa051d00b83a01fd62b70f038840871c550e21100d0326944bdb70538a492f61003274229c0342130531921c41fb3c0518a486a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6635 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 3, 0, 2, 0, 0, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6636 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 3, 0, 2, 0, 0, 3, 3, 2, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (67, 0x1c2069b840b47082a8e1050fc20ad38411ef041f9e0842b4924ce92743524932a49d0ac6027a9249a524e876b8a1dbf02d77ab8e9c0e54d9a97a7039258c0116f571e381c7a70136376098528601a50c705b362b2a40616cd8ea50c6fb9282cb66c6e54836a50c054a18e76c4496247e22911e5a869fb5af73685a7fd213f3ad47ef5a8fd6d53d8d98ae7b02de7605bbe85a40d790bfa86a235af60e85aa7d43519aaa8ef42d20e909ffd21365a86a374ee8fc95a13d21363a3244b46488e8c901)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6637 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 0, 3, 3, 2, 1, 0] 8 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x38a03bf14076)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6638 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 3, 3, 2, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6639 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 0, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0165
