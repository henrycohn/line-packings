module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0798

private def images : List Nat := [
  0x85448510137198e342a0120ad929930128e34542409040564a745879b291011433bd0671013a315148c482025453a2c3ca0023902a30cb64c04ab8d150910a808e40a4c32e1212144055c660910900ce2aeac12290019c55cd8282906011f464c54438c02360a91a0c708044cd5433994100898aa4275260330a98a8ce85402415b254a0242880ab8cc331d42004b8224e6009481a6a120ce440801364aa090e810065cd9412910200cd9ba86641c4009724504a82080336ae98988510067d613139103008d92a90351c0120ad928c800a50751845c052400ce2aeac01a0e009056c94274a8401969640507508032d2c938c204e905350533a142004b6a24e6009581a6a1204a4488033db0a1a4e82040ab08a029c4408d3ac1b44c9877c00251606102b2431ea2890a918047c5949280482054719a024946121ed8566fab069880cb2d5f360d31019658beac1a66032ca2500928228e3344801a12555c46453461df20094514006921557118242a503028c2380a1218404e0671012518487b615409523008f8b28812a86011f164c482021253a8c38910910066add40118a408d19baa0130c822a71a3df1a28ed90048281f251db00090512212200cd5baa09114c30ab043a2ca28ef9004828a08918046bd545484861015819d2651477c0024144e202b04324a3824234144a390d34002ab992511327aa878b0402244830250732ab2aa4024102a38cd0400472052619605009040a4e334101214404dc66100a930c2ac10e20152408cf8b2840314811a33754002298614e08749f451db000905abe4a3b600120a814a06011af55080530c2445f2ad1f251db0009050104673155922200090a2022e33048202b053a4c3808814950755a78524a3b5c0120b2a41476b80241692828ed700482d65051dae0090504a0a3b5c0120b265620228677a24a8d40461c697018234944a410f33040aba0a920a06114e30ab244290548ef60804489060560e64d65330409d1ca820a2700d58226c2280a8c80461c69700861494c851c9a324a3be00120a01288e332558a4022020853a4c3900a638c2ac9109560a3b5c0120a2410157419251c0440a4c542af380823560a9390d0104693154821ec9d5c34c406595f3ab069880cb2b29370d31019657d66c1a62032ca0008d05124e434805320615248781f360d3101965646ae1a66032cb47cd834c4065948030a4a6428e4800023902830cb,
  0x2242540c0a308e1291201a056d5c6a32420112f54242302b07312b28a0ea80cc2a66a34112009457d18ca19c4009704498e3408012e48a4a0672040ab08a00a4822a8d3be356c9477c40448cc800a0e2526c58a00321449d18f0308a3090fac26032200128af9300c3388012e0890140220468cdcd8be8c1a66032cb17cd834d4065944a012083526e6890034944a458f14006428959b1f011812a3989595c600a8c24a2a4c242438c0a288c7300481854921698cdc35d4066940f93069880cb280c013984945490262c3be40128a202090951e76ae153390204d84501f160d3301965040ce4081361142040c8955656bc0c011c614a08589040424a651e7120809298ea44e02204a941d569e8d940ef508044c1b491dea10089ab6503bd4201122700d041292534043094c742b34bdb491e2a10089009443328f8cd206ca077a840224041198a44eb078000220467c58b12080ac14c93ce0100ce412505340430a4a63a914d5d281daa10089008808214c93ce81009471a1262c0411a0a44a8e690061494c7522948dd35d604019aa8890c202b233a0695402415af519d2800482b68a9284861015819d31ba8b4c080334d1102ac72a4828a460410e6556534080ab98a9a46c8d1477c80241451202ae4324a3c46ca266e200cba0d914cdc4019608914c30ab24380364533710065c86ca262e200cba0d924c5c4019601b2498b88032c047c99489c695d5e024102930cb93c0482054619727890a202b033014611023466e582461288c855c954a34011871a5c0888d25128e434502024853a8c3aa2024902a38cd03c04820526196e14a8401969641809d046724ab80a8404dc86414790ab1019854bd4e15260330a98a942a480461d3172050900ce2aeac33840ac10c928aa13246012297514c121c4056468100e8094c49e74]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31920 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 1, 0, 0, 0, 4, 5, 2, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31921 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 2, 1, 0, 0, 0, 4, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31922 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 1, 0, 0, 0, 4, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31923 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 1, 0, 0, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31924 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 0, 4, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31925 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 3, 1, 0, 0, 0, 4, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (59, 0x7c7d043e3e841c091e251beb928662c92191e471f4c228fa410c7d00823e863f01891f80c50fc062c7e03103c399e1710e18f0e68078733e3b399e1d9ccf8ece680721c6436229219241e8c920f84e907834108e19241e09d20f8622d4c2e21c6160b530ac0ee8501c6427483d1288470880e2c2e1ccc2012020f8fa300644583813701c09940d897086428bc2e1cce1424ff09109a04093f81c42600d002d05099601084c808425e0801c103128081084cc041ce8019117)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31926 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 0, 4, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (21, 0x1f1f250f8f931802e24c017225d1b7a2f85da17449ac8e3e62431f241f80c396800e4b23f5e5515a82b8fd5154553ca42b60511fab278a84880480c3e3e504c911d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31927 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31928 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 0, 3, 1, 0, 0, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31929 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 3, 1, 0, 0, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31930 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 0, 3, 1, 0, 0, 0, 4, 5, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (92, 0x2a887224044011e3ad0511fee468f1aa2867491470306919d2288ff815c7fa4ae3fd8881ac2288ff89447fc90e239c571fea288ff795c7fad08239e341ad04190739647fdca23fea571fe81c87199447fd0a23fe6571fed1a084c204067102033636228e13a41789d2068d890c227482213a41809d208c4e90627e1dca13a40d89d20844e905c274819349bfc1a4dfb4ec7b0c27482a13a41589d20b04e90527c0abb3da42d9ed2170f690ba7b485e3c8abd9a4df80ec7afc763d923aa41a0b886f84e906427481c36243109d20904e904a7209aa1c871b9c428946c451e6f221113a41689d20cc4e903a34108f3624319b121904e904e27481f13a41409d2080d62e7227482613a40f1a4e13cd270786938453281c719c0050ca028862005b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31931 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 1, 0, 0, 0, 4, 5, 2, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31932 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 3, 0, 0, 3, 1, 0, 0, 0, 4, 5, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x6387e11d8f64cec7afec52f1a62978db14bc64721c6ac38214602fada55c3d4682126bf03025f81689940508c400b86200635c1032af028bd3c4d6aba0da44f135c2789ad93c4d6e9e26b44f1317a7898cd3c4c6eb820634f1316a7898c13c4c629e26344f131c27898d53c4c5c9e26324f131b27898b1609db2b74b3b5ba59e2206cf968ae0899815c440e7e2c9c548ecba38765cf23b1ec2ac131c55e9ad2ad81403b2e8b0d06b1c6835927c0aba3b2e911d9748cecba32765cef3b2e7c1d973e4f22af87911fd54afe52aa0661527f6c763d903b1ec89d8f5f54e7016a42b695112b30109565404aac390e314f12d1a7896893c4b4834109004011b02008dc10046a6501414eabf5a69a2dd330290390e364cc0a4a59a4c12ae1f03410924902ed1940e34ca028662005a),
      (41, 0xa91b077019e1b78ad1dbc5692de3a163b1ecaa9ce0294e3388761c236c066f31c2e79b65168dc0b286f179bb6cadc5b8164adb2b6e538ce2b6032bd9a60b4d728986b944cb402ef9a8ade2d3839968088bb3963c4ecba3a765cf33b1ec3b35031d948026c887633b2e8bac12f4c6835947c0abc3e05631d97490ecba34a95a79)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31933 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 3, 0, 0, 3, 1, 0, 0, 0, 4, 5, 2, 1] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (35, 0x360337db01962d80cb0701831378a285bc5144e81b653b1ecb3986a21c05b0ee53a2a6385d038c29f99a60c0d728a06a2b7534e0e69a02478ce58fd3b2e8f1d973d0ec7b10cd40cc65201d3221d90ecba30341acf3e055e9d97494ecba36a959566387e21d8f650ec7b0062005d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31934 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 0, 3, 1, 0, 0, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31935 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 3, 0, 0, 3, 1, 0, 0, 0, 4, 5, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x842d769a4e1086c41eefa548f8340d71d97394d26fd269199e3b2e739a4df70d2331cea0c93170fb30b88074084aba04255f0212af0b88070084ab404255b1b107ea7896993c4b5004255c4f12d3a7896945c4030ee549582b8908d883e9dca92e998144359342409d6b8d270823620f8772a4c401f378ecb9c86937e8348ccebb4240dda1264fa549b349bfbbb424fdda12386919b175065aba8336dfc199efd28947d2a4cbc867f1fa566069384c7884a41a46754d233e4fa549a349bfb3b424f9da12366919b0349bf1bb42474d2332eea0cb475064b3b4237dd419b4f62c707b1638bd8b1bc0c9174f819cd7b16361a4e129e2128c6919d3348cf83d55275dca942f219fd349c0c9a4e12de2128e6919d4348cf8bb95288d26feaed093d76848d1a466bdd4193cea0cd6),
      (22, 0x6c41eafa549085aceb42d672cd26fd469199f3b2e741a4df74d2331eea0c947018309a4df6cd2331afe0c847f06610b8805dfa5164fd28b31b107cbe9523a10b3006b2683)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31936 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 3, 1, 0, 0, 0, 4, 5, 2, 1] 7 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (14, 0x22818ee720932898780c4c3c12261e07130f0086077f4303bf4ce0022710a248804734382376181842670016)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31937 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 1, 0, 0, 0, 4, 5, 2, 1] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31938 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 1, 0, 0, 0, 4, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x8e854ac742a4e3a15291d0a929d0475ce823a67411d93a08ea9c06244e0312670188b380c479c06234e031126c1883340ba999002a4b830465c18212e0c139706094c0305a60182b2c00518e854ccb830365800a1290c05948617ca430724825792b093293862049c316e521809290c2e94860dc904aee4e18b3270c5a9486164a43066482573270c3f3da43fc64edfe4e18cf270c588c8dfbc904b224825b227483a13a41cc64edda3276e26c488a8d1c618d8923a465ab62748359015151ed2180f690bf193b808c9dbb9c826963a152e36248f36244589d20dc4e90706b175d13a41d89d20da3276d11a38818c9db045c013e2e00a51f39a48f9cd1c7ce6863237da7209a68e854b0d89254d8915e27484413a4228c45bf44e908c2748438c9db3c68e2023276bf17004e),
      (96, 0x8c8dfa4646fce4825892412c792096c1448108a2407a51203c28901d94480e8a24073191be941908420c841e3237e52412c3288fc01447dfca23efd270c4993862449c319a4e18cb2412ba948607ca43092966225193b668c9dbac9c317e3237e3193b819386304646fe648257f2412c6938611524dcca4e18c3191bf8920965c9c308e4825b6f62c6d8c9db2518d7ae3276cb193b7393863449c317a3237df193b7493862ec646fc24825852412be92096bd18d7b23276c7193b7293862e4646fba48257a49276a8c9db1508810288b6cb445b64a092d4d0880f93c4b529e25ab4f12d5508810632b6c8ad8141a092d594480fca2408051204128901f4fd53aa3470720648bb8d1c1c4fd53ae3470753d48808d1c1dca42ff24e187d290bfb8b8026c5c012e2e009917004a),
      (35, 0x4904b28d64d17026e288c9daf5396d9e9cb6bf193b708c8df65396d8a3276fd191bf6920962b80ce9e3276fb191bf5920964c904b68084ac29e25ad4f12d61ac9a3204dc4f193b5d4f131d27898ed3c4c73191bea8cadb4d319c6a3276df191beba6338dd319c723276f9193b7b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31939 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 0, 0, 4, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31940 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 1, 3, 1, 0, 0, 0, 4, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31941 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 3, 1, 0, 0, 0, 4, 5, 2, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31942 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 1, 0, 0, 0, 4, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31943 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 0, 1, 1, 3, 1, 0, 0, 0, 4, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31944 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 1, 3, 1, 0, 0, 0, 4, 5, 2, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31945 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 1, 3, 1, 0, 0, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31946 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 1, 3, 1, 0, 0, 0, 4, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31947 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 3, 1, 0, 0, 0, 4, 5, 2, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31948 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 3, 1, 0, 0, 0, 4, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31949 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 1, 0, 0, 0, 4, 5, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31950 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 2, 3, 1, 0, 0, 0, 4, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31951 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 3, 1, 0, 0, 0, 4, 5, 2, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31952 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 3, 1, 0, 0, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31953 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 3, 1, 0, 0, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31954 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 3, 1, 0, 0, 0, 4, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31955 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 1, 0, 0, 0, 4, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31956 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 1, 0, 0, 0, 4, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31957 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 3, 3, 1, 0, 0, 0, 4, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (11, 0x54c29dabc1eb75e0edd2487b457000d2b4166d581f49ab005055433a2a614f5500b8c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31958 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 3, 1, 0, 0, 0, 4, 5, 2, 1] 5 30 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (41, 0x16e1fe6b70ff3de042dee03fed761d65ba886995c7f8edc3fc76e1fe4b41073590066502033364019ab200cc5c87f3adc3f936e1fc7b70fe45c07f7edc3f956e1fcbb607575a08382d041b96820ddb4106f1e454bed041c56820e1358d8b5b87f32d8155d640196b508ca5a0837ece28b9640195b187aa1485658a23f5161911b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31959 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 4, 0, 0, 3, 3, 1, 0, 0, 0, 4, 5, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0xc71e0df061de37d0f48e83ff2da95a1ed4ad0766677b823a126385aa378bcd7784ffade2f366d95b7b702c931c7833b7849fdda3126e0467dd0bff1b78415da959fecccee3666775b0442cd795b166d665330b4d3ac8e8eb60756eae0e7f50bf2aa95a6fd3078be240bb2f404dda5081ed1816b5e80eb74202bb9e2699cf1349e789a573c4d2eba0da3cf134c6789a4b3c4d299e2696ce135e6709af73c4c039e25fecf12ffe7897ef3c4c019e25fdce133de7099f3384cfb9b5995cc2d35266056ed81d589981714cc0d5e5981fb19058aa95e8f54b28d9e454c32a7e0b8c82c63c8841aa57eef2677fd933bfdc89f7726605c31c78318e3c1ac64161a6605bf14046180023bc0011e6240bb6f404db8707e5c20b07e08f8b3047c5f823e2bc00129df8109efa39ad7a03ac),
      (6, 0x1c0677cde2b426f15a2378e857227ddfc187a2)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0798
