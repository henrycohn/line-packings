module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0337

private def images : List Nat := [
  0x38d0988ad428405119249e2f1200461a3372c4a011c64ce0d02848918ad83808508117118700806811697300c22a207a04601048919ab83802221ea69e33000466a1657c64d40811711479308012a0879c0233a6c2a62a0308012a0879d061008a8b24f718402224a8360f4494261006120803316e9444801a045cdcc83d52609240184a011864cdd01400671133629c23008c8a66b04848818ab731cc22a608a0460388c9a8678a251229e06a046010c2441ed9ad9322a207a046128c023a299b40f4414261006008c0231e98ac04408ce8ae6d9c48a781a8118026115379e290448a781a81180f54182490061200451a33638483008e9322b1480681169731f154982490060088a8b1e79a406100887aa0d2004881973730004394261006200c2439b09ac023008c7aa290008a781a8118004080f611470110232a6e83502011468c98e20048819b372c803090c83a6b008c02320a7a404408d05ba6d1208032a2c93c04119c86ce0a839125098401804119885cdd00104672173834ce1008892a0d8c88a781a811840619d12ae697c1125098401804928516a1e730142430b19384071a0c2ae69508c02412e9b4064094f64a252004a620f193c8012a483be0d718402222a9350201a045cdcc7c152609240184a200cc83a695080461933740483008e8b26b508803312e945d24414261006338402222a934043090c5ba51008803292c83c4a011868c9c844152609c4019d34414261006741935992400840411503b66e039105098401802019c44c58a0104881973730c0711901ae4800888828ef93000119c82b60a138c02324a8a4104080f611471208032a2c7ca0a43a622b4c09b50f888ab3024f22a004b0c212144041c664a6d43a222acc0011c8145865cd862004a821f21020823e4a3b60f22a404b0c29898603d444c4cc100888a9f270986045444cdf122a404b0c253d10988ad300ce009049c14c12006712326284e019848c94814406611f2520d0009047c94c7098604d245c048011468c98e120c0231ea8c8cc100887aa50128c02392c9c151232404b8c27190204184548409208f8a8ed03c8a8012c30a0d43a622acc07b510988ab3000d43a222acc0,
  0x45090c8ccee79e326240458d638cdc9011870114244df13b1634cdd10118748e3363c0451e277cd4d0090501142445af3cd42011c64cdb074e06035424140612a488bcad34002511f34b08074a261ada801804609f0520034c58f0114700804619315b84a011c68cda833802512714b0ce011828c94872c899822c1180a2326e1a6063020e9b46b2a00c239205c0c201046721736c04a011c64cdb01200461a335b806009447c52c01046821b37a800011823bd4812806712714b08012a483bdb030048928af8b0403426e2ad2c50804819336bd5260811711278494203d8449c4a01a046cd2e84d4203d8449c022224a3be2c00048818ab7300222a4c3c52e01046821736be505080f6112701048819b35b802019c45c52c0414203d8449c00225e06a8460014203d8449c80122066cd6e201938a8677a0805323219de8201517c8676a0807313338d70201cc4c0e35c9cc226608a84664c89881ea1180c226207a8460008c8a8677a26d508117112701848928af8b24a608117112712804819336bc0623a6c1a62a01e2c53c024140411a485b5f193542045c449c48011c68cd6d02982045c449c806393358cf101048919ed5c00411a089adaf0357070c0449c0d5081171127011023416d9bc043090e6ae7112006712716280411a085b64f0118a14de889e6c22a207a0468bd1250984019423008e8a66d12880339b09a633229e06a0460124a13e0869e2f5498249006102066cde55a4064094f64e258357370c0449c40419b0595f2835d359924008405119249df0701844cce35c0006112e38d70035d159924008404115079db350806812697324f4454261006101066c9657c6485081171187]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13480 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 1, 3, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13481 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 1, 3, 6, 5, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13482 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 3, 6, 5, 2, 0, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13483 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 3, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13484 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 3, 6, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13485 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 2, 0, 1, 3, 6, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13486 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 1, 3, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13487 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 3, 6, 5, 2, 0, 1] 6 46 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13488 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 3, 6, 5, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13489 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 3, 6, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13490 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 3, 6, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13491 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 6, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13492 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 3, 6, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13493 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 2, 3, 6, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13494 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 2, 3, 6, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13495 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 3, 6, 5, 2, 0, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13496 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 6, 5, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13497 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 4, 6, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13498 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 6, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13499 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 6, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13500 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 4, 6, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13501 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 6, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13502 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 1, 0, 0, 0, 5, 6, 5, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (73, 0x287ec0818080d6e38143f58287ea0815782238c4143f48b413916826c2d04d45a0930b4125168242221318442638884c2138c2827184c562f68ac5ea158bd82831fc4e319888ce8050fda2718004a1668942cb128586250afc4a16008840611080622101c4a1630884001107fa0a1f08424d0079a08050f801c0888340458287bf050f6210301c3257105d66c06b6f80a1ef4143d7854199050f780a1eb82604a040abd079d6c0d3ee81a7d98287bb03e1ec07c3d40f87982010403e1f2040060040798080f00101e40203c40407e8030e0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13503 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 0, 0, 0, 5, 6, 5, 2, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (53, 0xc4a0308119a2238c8625008b413a16826e2d049c5a0918884c81109922d047c442620b411d0200420400800800f81000c02001604004008015088e331682442213280800f0c4eb1111c5e22339862501088ce312859c250b304a1620942c11285842210104a1638884021107fc250b3c0407c8080f60101f00203dc0407a8081000101fc0203fc040808080fb0200520203e85c07e0030e1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13504 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 0, 5, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13505 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 0, 0, 5, 6, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (33, 0xf807c1682282d04605a0878f039d1682762d04e05a0940b411e1a0004340020680070d00051a00063e02c85a0898b411716821c3c0e70680000d00041a001a3a03ac6c0888e41111c82203904306c0880cc001198008340004680038cc00d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13506 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 5, 6, 5, 2, 0, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13507 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 5, 6, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13508 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 5, 6, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13509 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 5, 6, 5, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13510 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 5, 6, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13511 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 5, 6, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13512 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 5, 6, 5, 2, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13513 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 0, 2, 0, 0, 5, 6, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (93, 0x2381d74703868e087d220f7a4420e4884549108111c118a34507458fa88902a51206621c1584383106869eccee41195a1c4213167f33b8fe6781fcceb3f99de7f33a8fe670a08b1f41163a822c690035f1fccdb3f99ba7f3360fe66e1fccd73eb59c7b9760f03cf1de3ab35cce6749738e518c9c19ba3729306c8ea4d91981a1a7a35cce2656940d0d3e19de0632b43a5e26dcb2d041847c1308f84611f00380cc989b7c311f66611ef8c23de1847bf308f7a611eec2a11114966c311f745c0250c23d81847ae308f62611ebcb58799794962e012c5ac3d4b2d031547b72a8f6c57a4e0aa3da93f17c0a84005259aca00f713f1792662824a05e492c2391c13322e32245c4b0860db9031aa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13514 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 0, 0, 5, 6, 5, 2, 0, 1] 4 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (16, 0x46845a4a2a2d163eaa9824452e138a2083d441082870fd50e1fc9ec2953985326c13e4c85f096015d28043a4f0eb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13515 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 2, 0, 0, 5, 6, 5, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x82aa63038a8601399be62507fb680c43bd594a89b315f57e44e6fb1115f30b7bd94d4621dfcd236dd8877d3c32235b634cf0c9a9e99efbd33e2796758f0c9a1d79d0bb835f7686aaebca10860d490c1ac74270ae7357dc814838f20771e414d5725dc14abb7887b2f1f2ac447bd888f6b752df641722c82e5d905cb320b93641724dd4b75b4e1c35e72b6bce545e4151b11bcb5e7286abc32d24601a42dc3458f66715825e3565888eab111d76223a6c4474594a8db315f85d182cba304d88a85ab68c656d18a5e35d95d28bab68bf56d180ca7b7d905caae8c155b63c6c63e0d8c7c231150961cd52c1c9517f9762f48665e90ceba3045726ceadb1e15ae7b0b30d3562746178d13572c7aada2f556f55aa3193),
      (96, 0x9429cb2853924062a480c539429bb2853724ea943113c73ebe571da04631307cae5838ed01f1898f23b4094768109146931da038caee0195bae3726151da02e3131f9a1a788ed01465699cbc515480c699018c120317e50a744a14e19429c128536650a6c49d52792bec71da06a3132f48a3478ed03265763640632c80c589018af1f642a3b40dc695753725dd179d36313309a1a798bce98b1679daae4f44a6f76f0fb6c4447d8888db7525f8ac117129bcdaaf1034465a688cb2d1196d88887344642662c1310672c380cc43d79d62194cc4329166138355cda6aa192c44485a485fb1111d546300b6c72183925c372bc8567a8a8c60d7f8a72ff14f5987090801457f8a2be615d804e710685f98877e310ef8),
      (37, 0x23811f641406c82806662624cce329989928e048d7a00faf40205e8017303a16604994c0933981d0d2e3519889c64b5d4e96a28afb34c5dc651ca11a694234728468a508cfca119e93aa5a84253e40635c80c6a9018c520319240630c80c639018cf2031724062dca14ea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13516 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 0, 5, 6, 5, 2, 0, 1] 3 2 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x3a0798)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13517 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 2, 0, 0, 5, 6, 5, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (74, 0x25c678d59878a2bd054546f2c48573b8ca7b028f75e26debaddc56de8badc9b142621a972dcd32e1a8341cb565fc6b0c60532e19a5cb94ff6cf1dc2b952e5be7b2981565fcea996abcb38a770686ebc9c684c35d4186672052352c9066997252e5bba65c3f4261ee84c3bd32e1ea830d94cb8729f4ee50987aa130ed4261e284c3cd32e1da130f94b973284c3ebfdb0ba130eb41177e8293552e5bf7b29794261fe5c66f522a0ea130fd47cdea69973509880a2aa0f42620682939cfb45f9a65cf3ca9de7953b4e855b9d1e07392c9e6f9facd32e5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13518 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 0, 5, 6, 5, 2, 0, 1] 3 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (46, 0x2c461a5cc2c4b985998396e301711df9743c53e457a5cf701710e1eb80c2202b886ee310ee4e02e22c3c76d8451e7072e4e02e24bf2e897c9606f4b9f12814da5cb7979068c998f593312fbb63936e1092dc68ed2e5bd7b2975705d16e658f5d5be1baa0096ccf0ad595cdd4b9eb99643705d1adc4805b3360b5657568c2eecd85e5900fb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13519 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 1, 0, 2, 0, 0, 5, 6, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (84, 0xf0991bb23372e093e5c137c98fe7c597f385720ec200dd1b013c1a53f7f210ef696cd83f8dbb2343764646d60bddcddb1b080db46c045eaeaedbbda987ae7708809621bc1c43ba1b77b4b0f1ece11475dac1a7b2bd2761028ebd8c6d6d29da581e6acbabd5975fd05221565d87239599281cfcac1917909f09990c93313ad56835a9c6734f8c369607ad051e7a35c303ccdae7ae28cf5c4e1c010b41487682925cdc0359eb8a73b55b66e047c987bf9320a72b065e552c3cdbfcd972552eadf55d500ec8e59799d0d6ea5d1e5c95fcad28793212f2396ddab466c785ea4a29471e5a8a981e3b4617568c2e319869590101)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0337
