module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0196

private def images : List Nat := [
  0x756e0231279c542100d64288e656710114e30912836f500094408d092dafa0092408ce85d6db8092408ce8556d00092408ce8556d008d45111095daf30056611547c5333081242a968bcad1c532bd18e3008a308158224fbb4aba19c40090d85a4a3080e82254bb4ab3081042a54bbcad50088119d3b55b00185663a755953111813732d48a4ab6008e3091285d75100d04115493db751017a323348cef30056711948a57363ac0241235d646331c201151a5e48332820114f95a08abcf0b494c20048abcf0bc94c2004803ac2341656d648042c2349656be88619c40091095e8a75a60231278d142a19c40090d85e4ab008e3091283575122060114f95e8c30050711969a57571a040090d95e8a008ca22215bb5f2100d2511948a5f77009030914935776ddebac8c20120903cf0ac94c200483081774114934ab1181252216ab4af3081563a12baca93081572212bb4ab11812441d6aacad1181043ad49acad1101242996a44ef1101042a54bbced5caf56c0c2011c9008d161152a5de93004d44a0eb556504ab17a8460118911815821d69acad30813b31d0aaca9110178215493ced3d1f38d9481008c3ddf38d1481008c1d5719d9c83008c1cd348d98e3008a33a0201189aceca322440094fa46cc64ec0239235d6060204e34257695750204e342b769573a4ee0239235b6067d2eb6c8c2012097d2f38a846011890309033ab348d771ddb35d6083008e1dd734d5d03008c5c2f3ab8c2011895c2b3b38c201189a094c200d075a69352440090db3e2a1da354cd8a200ce1de354cd8a200ce7caf1a28460118931015839969a46b31013732d48a46bb1011a315279c69b100fa2a5069c694ccecade2f508040594e2327138d35655c0241235de467ccf48d94c20048055c2341656de48b9011a315279c69b900fa2a5069c69b10137315489c69b101162a9279c6905e02349656be88331c201153b4688810157315699c697101362ad489c69b094e200d2836a95d1f76c8c2012095c9b5bc0c2011c9050d095da558d2eaac704ddaf918046094e200d285ea90594612291795b28d1f3b284601189b094c200d075669048c485aad58d2e341c40090d95e8a7c4f2bd14c200485100fb525069c6934a040090da3eca61011b515279c6971013b315489c6961011b2a9279c698ccf47d94c200480118e3091285eab044f27d14c20048008d361154b3e2901152408ce856ed610137595489c694ac70addaf91804028903091493db73004da4a0eba565b51f38a84601189011903091493eeb5101165a9279c69010137315489c690101162a9279c690094e200d2836a902c704d5af91804,
  0x1224a200ce652f161012a5a2b48cef51017951f148ced121c401991a5e4a01188119cb9d6f00114811991b4eae8a4759d98a200ceaccf67c54c200489c4f47d94c200488bcf2bd14c20048ad9c0241235b6463009650912a35f11009571a12bb569a5deb6c8c20120951013732d489c6912990200d493ee92005033ad49a56d200d240956a45ed95aab6c0c2011c9300945091095daf10093619d0b5569509123008e856ed5081032254bbcad01a4f4094cb56254080e34254bb4ab2004e33292bc52b2005371994b452b30815b3912834ab308178215493cad11815839969a4aba090a200ce65a7111017929948a4ef50094408d095daf91017a299148cef15600339699d98414ea0339698d984156e0339699c58415e0033969acd84332c201151a3e48b090c200d072eb3b0094408d092dafb090a200ce656710114c3091075eb350096408d2a35f174ea0231278d9425090c200d075eb30090a200ce65671100d7a288e62671008d651112a35f1]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7840 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7841 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7842 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x2335281190bc108b9222918c218d791ce28b1edefd1edf031fe1401ed49b1ed4a022918a218d75205ef41fe13f184faa1ed496184fa51ed48c09e0eb09e0e91190be108b961b5efc1b5f021ce21b19716e09e0dc09e0d81190bd108b941b5efe1b5f041ce21d19716f184fa91d625e184fac197170184fa61ce1bf15a47b15a47009e10309e1011190bb108b901a5d481b5f051a5d4719739f184fab1770b315a47d169fa015a47c15a47e16a15415a47115a47215a47f15a473128e1614865913aafa128ace09e1461190c209e145108ba909e12b09e1280c9a7a0b9b380fb51e0e16a40d81fe0d81fd09e2920ccc060caa7f0c9a7b048b8e0b9d9d09e2400a90c409e28f083ea807e2390673a0051d98048bc30380bb02809401046a00846f),
      (59, 0x15bbb115bbae2abf782abf722abf772abf7115bbad15bbb015bbac2abf762abf70108e2d2ac33f2ac33d2f8e142e864a09e11809e1171190c0108b981b5efb1b5f011ce21c2d7532184fa82d751f09e11d09e11b1190c1108b9c2cdca91b5eff2cdca82bf4a315a48215a4762ab52d2ab5232ab52c2ab52215a48115a4752ab52b2ab52115a48015a4742ab52a2ab5202ab5292ab51f2990bc29906f288e122786442690b5258b7424918c24917c23352d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7843 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7844 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (78, 0x4764944664921b5ef646649345c5ac45c5ab39cdeb39cdea39cf0839cf0744886a44886823352c23352738cfaa38c66e37cfa137c6661b6ea73263421b5ef73263431b6ea93263441b5ef8326345364f9d326346364fa4326347436d043268051b5ef9326806364fa332680713aaf842ebbd3267f641ee87326804404b2c3f49523eee803eee813eeda13df4f13df4f23c73993bce0c3bce111b5eeb3ae83939b27e39b27c38cfa538c66a1b5eec32633f1b5eed3263401b5eee32680337cf9637c65f364f9732634135b8eb31d44430c6513428ac1b5ef53328a932680831c72a31d03f31d3c930c5e6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7845 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] 5 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0x564c06083426084f6f55e367540bc1084f445345b652998851924431ca7b503bea4f124824918a24917a4edef44ed4934edeea4ed4894d92ae0b9dae4ce10e051d970104694b04cd4a920a49066548135e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7846 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 6, 6, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x6b20c915c1a65ca13d6b20e115c1a525a0ee10978f593e8a5933fc21be905ca1415ca13f609e766ae363109793593e8c69f36f5933fa21be935ca13c5ca13a6818c915a14615a1476291e0629eb715a14415a14315a14515a14015a13f15a14115a14215a13e15a13d6291e46711fa659e786291df669e74659e77669e73659e76659e75648e9c639134109785593e91219e5121b3fb21be885f17716291e36291e1629eba629eb861630210978d593e8e19713221b3fd21be8e109787593e9021b3fc21be8a5ca1455ca1435cbacb5cbac9609e775cc1a65f20ee15a13b15a13a15a13c15a1395e86725de4d510978b593e9358f36f21b3fa21be8c5cbac85cbac65cc1a55b86fa1097a75a45bd109791593e9258f36c21be9257816e028126),
      (9, 0x15baca15bac915bacb5ca13e609e7515bac715bac615bac85ca139)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7847 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 6, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (32, 0x6d17875ca140739e737799146d178b7664d55ca13b7586726d17906291e2629eb974190c6d178d3263026d178f5ca1445cbaca739e7470a0c97219146d17937163635cbac770a0e153120b6d179151c5bd6f06fa6e862c53120c6d17a76c062c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7848 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 6, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7849 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7850 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 6, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x90bab6833a38831172870d66833a3383116e83115a8f1f76833a8d11b1c1831164831183870d67833a8611b1c283116083117f15a159831178870d7215a15883117415a157831176870d6e8e0efa8d0d8d8c0f0f8b114c23353a8a24ae22bab388918d83116a8311898939a689114d870d73870d11833a9811b1bf831166831185833aa911b1be831168831187870d69870d6f870d0e15a15215a1515e87008351e611bd8d833ab511b1bd88916c83118f870d6b15a15415a15315a15515a15686065913b51e1296a485e0ab84682411b1c311bd8f8351da11bd8e833a7a82009981610e0a9d97808bc17f73a07e62390a9d987d0bc30382df7c80bd562a7f084f5855e84a52a7a0504aaa5027077b8d7a7b8d7b7a8ceb79809b788665480794),
      (48, 0x90b97a90911d920c6c90b99f9091424487b023353990914f920cd290b98f90912f90b9a8909150920c6f920cca8351cc90b9aa909154920cc8561a7a90d1cb94637252c9be8339ab8311569512ae90d1d84ac5b3561a7b90d1e5946373938aaa52caea90ba837b8d207b8d237b8d277b8d217b8d227b8d24920c0d920c0b90d1cd8339a97b8cfe83115291468090d1e7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7851 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7852 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] 9 318 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (55, 0xb00c1e0b8c57b00bd00b8d560b8cf60b8d5baf0d8eae05d4ad05b3669e72ac8d8eab85d4aa0df0a9b8eba8aaf8a8aaf9a8aaf5a8aafaa8aafba8aaf6a8aafca8aaf7a79fa0a79fa1a79f9ea79fa2a79f9f9f4a7b9f503fa2b426a2b436a42a2ba6f4f1a5d3e9a43c179be28fa2bea8a3f4f3a2beae996122a2be9fa1628904982fa0e4aa0498349f472a9eee809dc6049c12b39be2929a64b29961219819739798dd96935e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7853 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7854 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7855 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7856 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 1, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7857 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7858 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 1, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7859 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7860 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7861 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7862 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 1, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7863 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7864 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7865 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] 6 47 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7866 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7867 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7868 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 3, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7869 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7870 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7871 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7872 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7873 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7874 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7875 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 0, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7876 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7877 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7878 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7879 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 1, 0, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0196
