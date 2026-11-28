module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0030

private def images : List Nat := [
  0x48eab8cdc60118f1c532a30c022aa7835f2508044bcf26c68a1008901e4d8bd42011201c52f930c022848a480453e2c3180813a1269575011cc11a155c902038c8855656c98030a5472ca9899cca080454648708c09d19149574308137220d2ae0e012461228d5980c241d548d72808c0ab993495681181283aab2b5c6102b0449a55c0c20490aa3cad1014444a8f3b600331c2011519200d8496e300891ca0241006651ea85048200cc93d4b1c5359b880336422028a645277c240220467556d48e8f9c5840196a6008811a557c5238beb3610065a8440518e9a4f148e2f9d1840196ca19c4009528a52393e34610065aa42410067522c14a15019ab4b89031015732691acd24500253e2c2494022046855af54848200ceac58252204019d59b04a30248855a578a040490aa3ced0484651110ab5e690050711954ac50520c023a936890aa18047466dab6125b8c022466708158224d2ac0c1194444aaf881402204684daf120c0941d5595b11d1e99b08032d5201102342ad7808ca08ce5ce08011d411a0b6c90a1524023131719932023453ce34a84ca008e4ce06754809b15138d32a0904019917a9c6854024364a22050900cd5d5c4650808c94f38d29ac4ec9bd42011d42026c544e34c6891ba6b69804a2848200ce9c580239823417592014228c243a71651af3c24a200487b62795144009106bcf2a2880121af89e5451002455af3c24a200489c5e7551a8100806bcf092880121c29d4065a62c2404ea80cb4cd84009d3019698b082a8093819c95b5d348e155b4c02090aa008c8cdc601254121ed5c0c282240229f461aae2026c544e349a0c7080455248339941008a9410a6008811a8f8cc8062a0ea9c69951c404d8a89c6964cce2004aa452272206011949acce854024364a209d3a80cb4c58412212019abab88283aa032d336118e3408012a934d2291ba6b6980455048200ce9c58252204019d3a313358e156bcc023a040558a99c6903046511147c660a08ca2224d7c450520c023a756990e8080464e8a121523008e8d5a061146122159b95401102349af8cd313b28f50804702b0231233cd4290095819c95b60695402435ea220d49004a7c58480ab2019ab4b882400d4511938bc5201a8822a2f6b1c404e8a89c6902804408d26be207101362a271a5cc3408012a934ce291baab69804030ce2004a945208a46e9ada60114c12080342b3701424100674e2c,
  0x100c918487522b121d4200cc9414022a08119d49b68f48e71610065c9e91c68c200cba2880849e919db1abced92880121f569e125100241902042547b4ab1d2297c98601143a3d30930c0228c8101d0951a55c004520467526d50910200cea4990121c401994929d469e12510024008a818487524c6d1e78494400915934ee828801214023102342757c0045204674ead50910200ce9d1801198a22213abeb279db05100240004520467466d0090e200cc9414a0118233a75820757a6126180450986046927a4ab030c29522b2a5f33328201150720488540453e4c301840424f48cea100cc4114face0a61012a45233be0a202b27a467681440424f48ced6d5e7849440090e3328201152821d569e125100240004508cc8cdc81100642a557b6020198822a159b8c2011c8855ab9b848818046526b628808d24f38d223008e652295ccf2ab62f5080449e156be4a100893c9ed8d14201123acd2f8b0c0228738a5f46180450e2f4ca8c3008a04902342ad2adc2718088526b2b44c3020ea4d2558eb35a62e3008c05650229e71a5902004e332934ae040190254aaf68e557a62c200cb828483008ea4dad9c4f47a880120cc7504022a50402b0708cb2b64804dd4119656c1009d1c4624678aa602322a1228f3c1440399499c69830ce1008aa49117a473a308032e0a202757a4676b62f3ca8a20048331d01008a9d100ac1c2349656a0cc7504022a324300474d4245227728809b29138d34011915091279e0a120c023a756b80483142452679ad23855af300948bced92880121f389db4510024562f3b64a20048008ce9b08aa45349c4ed7a8801201389daf51002400c24288ca4e2f045e76c944009157b4f0928801228f69e1251002401ed3c24a20048719941008a8c906708109228d2ae150110233a6b6bcf46ce2a1008912080a299389df250904019d58b1239ae3471804642a241006649ea120809299489de02204a942ad3be63aad3171804628149119138d2e04004408ce9ada2a101042a4f3b44a650047267033006151d059533900c2a31cb2a63001855931654bcd095402435ea201d3a118919e2a908c0821d5595b01bd32a30c022a277b674508044d46f4c24c3008a]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1200 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 3, 0, 5, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x26bea212df5104105463e49b910413f08209987c932e49327224a19102526e412932e39494d23aa5e91d52ec8ea9723b554604a4dc02526586c70aa36386d1b0cfb1145aa88a2d524321f62190fb9005ac4802d643e69bf1e0ba00f9a610782e823949511dab048e525406c70c63457ed08a19b8ce2cbc28ec9414797110413d844c9e82286662375c311badf8ce2cc441051e3147d504a4e582526dc2264fc1e671508993a0799c503cce260949c9178b1c8b4428c5104502b69b115b4ba0a2085c4ed170240e5108a197890391046eba61e7485104148879d20812936c1d14b008994086c8b0036457e1b22c10cc10d059a4ac28eca2121dd608993e844c9dc22866a0f077206823882d582c16ac1a0949ca05ab9a82d5cd012936a07052202825380949a8000738000396),
      (24, 0x2b174711d529c76aa823154242daa14964e2e8b2715436386b2b173f0d867a8aa1408550a021dab0194d34506c70d050227f28114093886b09c43624e21a92710d71388e789c47382375b2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1201 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 0, 5, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] 7 126 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x4034f29ed0c8cf292ac7949583e41369fca7d046eb827c826e3da1909e5255c16ac1c7949553b1c311b486e8da43786d21bd3690dd9542814d64a306b25173791391a48650de44e26f22733a8e581a48658de44e869219537913814088ccde44da6f226e3791379c828a8de44d8692193178b1a1bc89acde44d46921921207259940744de45006921aa3490d79a486b4de44fe6f22813490d49a486b0d243626921ae3791411a486acd243606f227e228b5610c87e0802d5e6624c81e0b9f1989328cc49926624c73890da1bc89f4d2434e2f163737913e1bc89ecd2434c240e493280eb9940764ca03b06d23a63691d39ac94f49c435a69239b3491ce1a48e78d2473a4321f93311e21988f0cca041e6216cf310b621885b44c42da460176f300bb89805dc8bc02005d12f4),
      (63, 0x1bc918cde48c46f246437922f9bc9178de48c06f24653792309bc9174a0456e6f24673792341bc91a4de48cc3619f94190fa1bc91f0de48f66f247e37923e9bc9214de49086f24863792409bc9200de49046f24873792419bc91fcd247026923843491c01a48e0cd247044e21dc3491c31a48e14d247287123a23491cb1a48e64d2472a6923983491cba4439851e29f88d57c945963e225bdb912dee48744c343a68a82d58150e9a267638674204a620c87c90643e68068e23f94faa01a7ed00d354806969)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1202 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 5, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1203 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1204 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 5, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (74, 0x162ba14b8381364865d2e06731a01262ce08e41f34fa331a32962ba16bd54b15c1c06b2432f170338e3c176d652d4ead60f8967047ab15d0c652d7fab8e0b0b23402bd54a55c1c0db2432ed7033ae50227828113c938867d8c4b32c575b16112dc27df91c7c9344c072125f12ca2f552e17aa96cba254f5c1c21ae066816c9382b583e159c14b2c574355c7040ac57f24e25d6051c7053efc8c935cfa49ae7aaadc551502ba29b109b53855f2953ca1284ca4a3692e4fbf24a85a380481c70935d1f4a132a27df921284ca6971b694e25d726c6b49320bba971d9105ab9c2509945267b1200038f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1205 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 4, 0, 5, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x2711cebe152f5f0a9763e49b87c2a5cc0955187c932cf854bc7c2a5d409551d707088fd09167e848abf4245dfa12304516ab80846990c87d4802d60ff58147e84c80f05cfc7cd3064754b27e84c88ed582970701cf854f37c2a7b3e153d136212cf854f77d2a213e153d4481c7af605290382918000e48000292f5001279850816468acb23464bd54a65eaa520ed550cb271dcb8384d5c1c0d2e06758aa140250227a2710d0138868c9c4724f05eee7832b53bd0d253efc54dd656e1f24c0af552dd7aa96a3b55497695b5ba83ac9d048e8e70b2f72141cb68bea56c937ee2859a70b19d37c46a96c9380d8841d6eaffeb68be9d62ba08d884b11dab08b58ad8c68afe01472a74fbf14a6c42693efc58a3692d13b46709038e9a803d09905dc6983db81c1494000720000146),
      (62, 0x1b45f40b15d0089b7b88ed5819707024b819cb68049810c87c5b45f443e69fa1f34d4b75819c7cd3c8da2fa158ae8136212bd7aa9603b55451dab07ae0e03170338d10153b200b680f05db8782ee10e0eb686052642c8b09ce1660e428386d17d32d9a7fdc50b22e166996f88d5c1d6581b10838dd60996d17d2ac5740db10960e42837842e46c1d648c76ac18df11a9571c153e15201f0a8ff0255362c9c5cae0e139707038fd09127e8488954280e0a11ac3b56045c1c0a1408a089c43564e21b0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1206 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 0, 5, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1207 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] 8 190 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (65, 0x12337cd919bcc86c8af9387f992856324ba075ca158c5387f96f855957c2ac94b11c31f0ab2cf855934ba28d3e15651267b1a50227e7f9c2abfce1b64670892337eb5c0cd0cb891c9387f9e9f7e274b9ffba7df899387f9a935cf64fbf144b11c3526ba409f7e2b4ba1fc82d5cdd267b1d2b0ca1942bb54990415f0ad0ef85688921c15a4cf661fe33ed2319a19004864797f363c7f7a935cfb49ae93474ac59267b329b1acd4d8d68aa049d15024eb1b37ad8d9bd7c6cdec2366f5d194adc499ec1c5c01854e1587140fa2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1208 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1209 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1210 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0xba995dde4de52f26f3b7937cfbb93ba5d4be029acbb54d65ceb92eb1dc097529acb7f6f6904ac91175b48b82b2445959222db6916fd6488cab2446159222fac9118d6488ced446595923beac91e05648efed237b5671862a911fd58d9a2ac6cd09636676a7a1aa53d340ac6cd2f645c93a8bc7fd3d3402c6cd274f4352a5b4ad525ed66c2a73147542eaf113757889b6b82d4f5a0a1dac9064d64831eb241915920ca9a8fc5cd47e2a6a3f0b522268ab1272548913eaa9c974d65d3a6b2e2d45e8269e86a74f4d01a91075d35970aa2f40d4f4cffa6b2ded2da56e92f6cd47542da19091d0c84928a41854520c5a2906350482e68241634520c3a09059514831282417b432125a0905e50482ce7e36d73d211f9d80e04e06cf26e036f3701b8998fc64d47e12663f1b31018f),
      (29, 0x18a550fc52a87621515f10a8b1865518c42a2ce21516f10a8b988545ac32a8ce142533061261830931af1137e042396ac49c74d65d4a6b2e4d45e82ee4bac57264c0beaeaa53596fafcbc937e64f3b7b481df592e2f62a797532ba)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1211 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 0, 4, 6, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (45, 0x19f218ece0fc5e7c866b583e9d9f237ccf91bb67c8def38409f9c1f8acf91c7e7c8e233e471d9c200ec7951ae4495ef224af58f2a34ce1007eb07d43583e9f5c169dd584bd69068ff44146fa800fcd3075968828e7483493a20a38d0001768000cb3e3ff59c1f85cd8faa66c7d57363ea79b1f52cc8019e583deb2814b7922831c892bf64495f71e54678d0f88)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1212 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 4, 6, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1213 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 6, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] 6 47 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (9, 0x1b51a50d98468e4495f3583ea3ac1f32d7052e6c4237b224affae0a5b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1214 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 6, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1215 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 6, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1216 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 5, 6, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (69, 0x1c72197e0864bf38662b98124bcc08e5e390d971c86cf821933ce1988e6048b71c8e1f9c3307cc0924e391cff1c8e838e4743ce1981c79512e3ca8bb7c6fc58f2a20e0864d6f8665b82196fbe19ade6048bf302456b82d395c169bd584d169068f6b82d595c16a9ae0b555705aaeb41439a41a4cd10521690691f6c0005c72004e0864c7386633981247cb1f58e58fabf147d3790143bb60009e3900871c80478a3e9dc51f4fe28fa87147d46a444edc35ce9c79510e3ca8bf1e5459be37dfc7950f704326f7c3323be19a3de855ceec7fe37200b3b60005)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1217 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 6, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1218 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 6, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] 6 47 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (18, 0x3981279d508d2ec19bdf44330fa2190bbe1995eb84867302463aa11a9cc093be9179ef48ae5ba21989d10c86df0cc87302453a219a1d10c87)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1219 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 6, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1220 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] 7 78 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (22, 0x3ca18e3e608dbf30477f9431d3cc11a7e608c2f28639f98236bca18f35a0a16ad0515d6828bbc42d77e01693f00b4a77828abba4171dd20baee905df6c7e1bb63f11db1f87)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1221 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 1, 0, 1, 0, 1, 0, 0, 0, 0] 7 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x1e808f0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1222 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 1, 0, 0, 0, 0] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1223 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 0, 0, 0, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1224 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1225 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1226 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1227 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1228 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1229 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1230 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0, 1, 0, 0, 0, 0] 6 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1231 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 1, 0, 0, 0, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1232 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1233 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1234 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1235 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1236 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 1, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1237 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1238 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1239 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0030
