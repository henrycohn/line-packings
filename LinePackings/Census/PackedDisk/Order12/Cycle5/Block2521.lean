module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2521

private def images : List Nat := [
  0x756e02312b19e71100d642892839950114e30916a4a0d00094408cc7424ba0092408ca63a17b8092408ca63a1500092408ca63a15008d45110c742573005661148951f13081242a8465a2f1c532bd1855b8c0308158224453eeda19c4009135b6163080e82244552ed3081042a44652ef50088119cc8ced50185663a688556511813732c4552296008e3090aa4a17100d04114cb524f51017a322674d23300567118a9522963ac02413338d75331c2011534c69733282011514be56abcf0b49434b080abcf0bc9434b08003ac234173495b5042c234975495af619c4009155c25775a602312b19e34a19c4009135b617b008e3090aa4a0d12206011556be57300507118aa5a6971a04009155b657008ca2220e9d6ed100d25118eb5229700903090ab524d6ddebac8d14080403cf0ac9434b08030817741045524d118125220475aad3081563a0444aeb308157220454aed11812441c465aab1181043ac46526b110124298675a911101042a46652ef5caf56c0cf40804008d16114e44a973004d44a0a23ad504ab17a84d4180411815821c465a6b30813b31c4442ab11017821466524f3d1f38d9456a0403ddf38d1456a0401d5719d9c56a0c01cd348d9855b8c033a02011975a6b332244009576be9164ec02393138d750204e3424aa5da50204e342aa95da5a4ee02393138d6d7d2eb6c8d1408047d2f38a84d418040309033aaab4d231ddb35d6057a0c01dd734d5c56c0c05c2f3ab8cd408045c2b3b38cd40804a094c200d2441d635244009105b6cf1da354cd877a8801de354cd877a8807caf1a284d41804310158398255a6931013732c255229b1011a3142449e7b100fa2a42441a7448cda5a00239630594e23268a44e3655c02413338d777ccf48d9434b080055c234173495b7b9011a3142449e7b900fa2a42441a7b10137314245227b101162a82449e705e0234975495af331c2011554ced1810157314245a677101362ac245227b094e200d444a0d5d1f76c8d1408045c9b5bc0cf40804050d095da879563a28514598023a676094e200d444a17059461228c9c5e58d1f3b284d41804b094c200d2441d5048c485aa87b563341c4009155b6577c4f2bd1434b0805100fb5242441a734a04009175b68f61011b5142449e771013b31424522761011b2a82449e78ccf47d9434b0800118e3091454a17044f27d1434b080008d361150452cf01152408d663a1561013759424522742851a598023a67028903090cb524f3004da4a0a23ae9b51f38a84d4180401190309165524f5101165a82449e70101373142452270101162a82449e70094e200d444a0d028514518023a67,
  0x1224a200d68399461012a5a2672d2351017951e664523121c4019935c69701188119d68ae7501148119947c6d38a4759d9877a880accf67c5434b0809c4f47d9434b0808bcf2bd1434b080ad9c02413338d6d300965090e84a8d1009571a0a44aeda5deb6c8d14080451013732c24522712990200d64524f2005033aca65269200d24094e65a9195aab6c0cf40804300945090c7425710093619ca442d5509123009663a155081032244652ef01a4f40950232d54080e34244552ed2004e3328854af12005371988552d130815b390454a0d30817821446524f118158398455a69a090a200d28399611017929867522950094408cc7425791017a298674523156003396d2a67614ea03396d2a636156e03396d2a67115e003396d2a6b3332c2011534c68fb090c200d4941cbb0094408cc7424bb090a200d2839950114c30914941d750096408ce84a8d74ea02312b19e365090c200d4941d70090a200d283995100d7a289283989008d65110e84a8d]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100840 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100841 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x2335281190bc108b9222918c218d791c628b1edefd1edf031fe1401ed49b1ed4a022918a218d75205ef41fe13f184faa1ed496184fa51ed48c0960eb0960e91190be108b961b5efc1b5f021c621b19716e0960dc0960d81190bd108b941b5efe1b5f041c621d19716f184fa91d625e184fac197170184fa61c61bf15a47b15a4700961030961011190bb108b901a5d481b5f051a5d4719739f184fab1770b315a47d169fa015a47c15a47e16a15415a47115a47215a47f15a473128e1614865913aafa128ace0961461190c2096145108ba909612b0961280c9a7a0b9b380fb51e0e16a40d81fe0d81fd0962920ccc060caa7f0c9a7b048b8e0b9d9d0962400a90c409628f083ea807e2390673a0051d98048bc30380bb02809401046a00046f),
      (59, 0x15bbb115bbae2abf782abf722abf772abf7115bbad15bbb015bbac2abf762abf70108e2d2ac33f2ac33d2f8e142e864a0961180961171190c0108b981b5efb1b5f011c621c2df532184fa82df51f09611d09611b1190c1108b9c2cdca91b5eff2cdca82bf4a315a48215a4762ab52d2ab5232ab52c2ab52215a48115a4752ab52b2ab52115a48015a4742ab52a2ab5202ab5292ab51f2990bc29906f288e122786442690b5258b7424918c24917c23352d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100842 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100843 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (78, 0x4764944664921b5ef646649345c5ac45c5ab39cdeb39cdea39cf0839cf0744886a44886823352c23352738cfaa38c66e37cfa137c6661b6ea73263421b5ef73263431b6ea93263441b5ef8326345364f9d326346364fa4326347436d043268051b5ef9326806364fa332680713aaf842ebbd3267f641ee87326804404b2c3f49523eee803eee813eeda13df4f13df4f23c73993bce0c3bce111b5eeb3ae83939b27e39b27c38cfa538c66a1b5eec32633f1b5eed3263401b5eee32680337cf9637c65f364f9732634135b8eb31d44430c6513428ac1b5ef53328a932680831c72a31d03f31d3c930c5e6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100844 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] 5 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0x564c06083426084f6f55e367540bc1084f445345b652998851924431ca7b503bea4f124824918a24917a4edef44ed4934edeea4ed4894d92ae0b9dae4ce10e051d970104694b04cd4a920a49066548135e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100845 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 6, 6, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x6b20c915c1a65ca13d6b20e115c1a525a0ee10978f593e8a5933fc21be905ca1415ca13f609e766ae363109793593e8c69f36f5933fa21be935ca13c5ca13a6818c915a14615a1476291e0629eb715a14415a14315a14515a14015a13f15a14115a14215a13e15a13d6291e46711fa659e786291df669e74659e77669e73659e76659e75648e9c639134109785593e91219e5121b3fb21be885f17716291e36291e1629eba629eb861630210978d593e8e19713221b3fd21be8e109787593e9021b3fc21be8a5ca1455ca1435cbacb5cbac9609e775cc1a65f20ee15a13b15a13a15a13c15a1395e86725de4d510978b593e9358f36f21b3fa21be8c5cbac85cbac65cc1a55b86fa1097a75a45bd109791593e9258f36c21be9257816e028126),
      (9, 0x15baca15bac915bacb5ca13e609e7515bac715bac615bac85ca139)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100846 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 6, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (32, 0x6d17875ca140739e737799146d178b7664d55ca13b7586726d17906291e2629eb974190c6d178d3263026d178f5ca1445cbaca739e7470a0c97219146d17937163635cbac770a0e153120b6d179151c5bd6f06fa6e862c53120c6d17a76c062c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100847 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 6, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100848 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100849 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 6, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x90bab6833a38831172870d66833a3383116e83115a8f1f76833a8d11b1c1831164831183870d67833a8611b1c283116083117f15a159831178870d7215a15883117415a157831176870d6e8e0efa8d0d8d8c0f0f8b114c23353a8a24ae22bab388918d83116a8311898939a689114d870d73870d11833a9811b1bf831166831185833aa911b1be831168831187870d69870d6f870d0e15a15215a1515e87008351e611bd8d833ab511b1bd88916c83118f870d6b15a15415a15315a15515a15686065913b51e1296a485e0ab84682411b1c311bd8f8351da11bd8e833a7a82009981610e0a9d97808bc17f73a07e62390a9d987d0bc30382df7c80bd562a7f084f5855e84a52a7a0504aaa5027077b8d7a7b8d7b7a8ceb79809b788665480794),
      (48, 0x90b97a90911d920c6c90b99f9091424487b023353990914f920cd290b98f90912f90b9a8909150920c6f920cca8351cc90b9aa909154920cc8561a7a90d1cb94637252c9be8339ab8311569512ae90d1d84ac5b3561a7b90d1e5946373938aaa52caea90ba837b8d207b8d237b8d277b8d217b8d227b8d24920c0d920c0b90d1cd8339a97b8cfe83115291468090d1e7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100850 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100851 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] 9 318 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (55, 0xb00c1e0b8c57b00bd00b8d560b8cf60b8d5baf0d8eae05d4ad05b3669e72ac8d8eab85d4aa0df0a9b8eba8aaf8a8aaf9a8aaf5a8aafaa8aafba8aaf6a8aafca8aaf7a79fa0a79fa1a79f9ea79fa2a79f9f9f4a7b9f503fa2b426a2b436a42a2ba6f4f1a5d3e9a43c179be28fa2bea8a3f4f3a2beae996122a2be9fa1628904982fa0e4aa0498349f472a9eee809dc6049c12b39be2929a64b29961219819739798dd96935e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100852 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100853 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100854 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100855 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 1, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100856 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100857 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 1, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100858 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100859 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100860 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100861 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 1, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100862 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100863 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100864 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] 6 47 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100865 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100866 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100867 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 5, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100868 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100869 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100870 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100871 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100872 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100873 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100874 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100875 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100876 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100877 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100878 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 1, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100879 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 1, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2521
