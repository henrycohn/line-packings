module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0998

private def images : List Nat := [
  0x3404023116a494f120c023213addcb128c023913ade0d2022ab3e6d38d352026ab458f38d3548dd5bc1923008a2018ab466f38d359ae9671a22011893384022a16a490d120c023213b55cbab80464cd1b28483388012192a59518188012194b3d534088034197aadd301a88129ecb4e251298401a7075ea993ed450a260118912206012ec74eab029c464eb138d375440464c55b38c890a06012ec726ab1388033111b51521540674d11b308a120c0229d4b45930110233a56aae0d3408012194b3d5314080339559a59632080129d4b45930098455a7479e290188012192a3d51128c0232134d5d7419420128e64ed100a06436cf2ae743026e232b148d771024a232f149df540a46012ee82ead102ca2328989df270206122f26957533040229d6a491061880122d2a3d511208033953b4594128c023113b55d0ab67781962011c97188012194b45531400675513b308a010c2441959add6009444425569df70010233a13595b5012ce626071aeb2128c023a554de0d696cf8a28a100d200a06436cf2aeb31028a232f349e2f5500464453b38c86580474c4bac0c881880129d4b4d89102ca2328999e2f5010234a97695f101af2a360558d2e34002449d7a288c5088033a969a5917540464cd1b28480194245091bcd8e128c023913b560d5088034197aa5d3010c244197aadd30094444a9769df10010234255595af141c6012aa65a69012cc9a5c71aeb01010675613595b7ab98400a6855a27101c664eb149577b300474c4bac0c800a46a36055a6ee83804654d3b2848638048544bbc8c8231569c40fa20460304674c95bc10a5300474c55bc0c80300474c4bac0c81200685d559b88cb398400a685522701942458919d58ea9d93b29c8100900104aa5cd17b51248e0bbc9d43008c7018454eb138d370088aa4dd13a596001845466f38d353010255251795b71020675e49595b41014464ec989df49aed571a22011890304674c95b410a5300474c55b40c88bed450a6601189038468548dbc90a03e9250a26011891200685553b388cbbe9250a26011891020675d15595b21010685d55695f20104a95ccfab51048dd5b320a200d22022ab4df548ced936d4409e601151b468a201e61224d58e174ba4c200d4b026a2323548cefb8dd54b20a200d26cad4409e6011518da8a201e61224d5440465853ab8c84bacc2026612a91059c4626071aeb23384022a568d10d058c24360f2ae558aacc2026233aa964c047544bbc0c89b2ae20122342eb8da6c2012233aab7b69240ac6011517b6d440a260115304c467548dbc10a1208033955b4d919b2ca202261228f8ceca201e61228d,
  0x1214401a93645f7011c811ab164d77011c811a7664575ab510bcc455b8c01224a202ee33235bb5127d4455c0c0012f040a6c33975ab510b4c455b8c0abc8a95c098b0c2bb510acc455b8c06194400a90449f7a8ace3022a2313393510bd4455b8c0121860129253e3793c8aa5c098b0c27b512bd4455c0c0102b2411f6544ed102f2411f4544ed7c48aa5c099b0c25448ca5c099b8c29994400a90435f703510acc455b8c005c8aa45834cdc605c48854c55cdcc81a48102ec229f599a08102ec229f503c8a954098b0c2ac08a95c097b0c29d90ea44455b0c0011c811a9262e37b408a954097b0c21214401a5163eb6bcd0ea44455b0c040ace3026a2329171a08102ac22a5770acc3026822a9198acc3022822a8f331020121453e570590233a13595b56194400ad044a8f33102012565468f80ace302aa2326941a4a102ee2329181a48102ec22a8f331020125153e970550233a13595b73488012197a3d511214401a8e64ed16de92409e601151121c6012aa646d31298401a28756d364eca202261228f339020120c552571208034197aadd35098401a7075ea91398601268552d13408012192a3d567198400a68552d140a06012ec74eab7188012192a5951809c6012aa65a694baac2026612ad15300475853ac0c814806855574b88c130c0239155de123304022a167d112919020128c546cfb188012192a3d5174c04658d1a28488b28a202e61224f14c0675911a308a03692409e6011511388033116a49500304675093b410a0110233a169adb5101a8349f6aacb16de7581962011c912080341959add6009845523779d331ae09bc9d43008c0390234255595b7059845466f38d357cad450a260118904184726cb19e74b8e155ba4c200c8019847567758d310124811aee82ead12080339559c596011c6122d06aeb3011c6122cd82eb31208033957acd91011023428bbb64f]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39920 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (60, 0x222d7171118160cb7009cd415299814962d08edb2075e0b101a26102994136055075e00123f0c123f08123f0a123f06123f07123f09123f0b090ff7090ff9090ff608edb308edb1075e01075dfc0436050525e7113603043fce043fcd038dff01bca6075e53064ea71029950f9574075e4c064ea30ecf9f0df1160ced590b4344075c09075c0a0a42ed09109309109509109208ee9f075e4d075e4b064ea60525e8043607043fcf038e1502259c01bcad0097d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39921 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39922 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39923 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 2, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (65, 0x3b90b03b90c93b90b824cf633acfec39c56e38eed437884536e7d830d33f30e7e83471fd356255346f4528c2d628c2d133f39228bf142e532a3250c830d32a2b749c2a610631873630d33e30d33430e7e72e533e1e8eed2dee732f84ca2e531b2deeb92ce1922b74032a5ea11e8eea29f49d28bf2727de662681e020d33720e7e5256b5324b4181f6e25232ab522c5a622c5a522c5a422c5a322c5a221873020d33b20d32e1f649c1c52b81e8eec1b632f1d048a1c52951b67f01aa62319e73f184f8c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39924 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 2, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (88, 0x4268e56072ef54b32a61cc5260730554be364268e25f51eb5a23d35a23db5ee3225a3b775cf30f54b32e5d455c5a3b7a5cf36b54b3354ac6aa20d4dd54b3364263cb1f6de94268e91f6de854b3345a23c85a23cb5b493d5a3b741f711a54b3305912ab1c536c5897345746494263c841e12356c5fa55e74054be38530f2a5206ae51869850817949e7d633f3914fdeac4edc5c4df84f3f566349e7cc4c524a46eae146eaef49e7d446d74433f39036e7d94b524d46d63533f38f4ac59320d33a20e7e64263f71f6e2149e7d71f6e2048ea7820d32c46eac747581646d7051f716245617144bbcf1c536e4347cd4263f541e0dd40d3641b67ed3f563a1e8ee93e08273d880b3c81ce)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39925 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] 6 39 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (75, 0x858c0774980b7498038420fb749807831f7474980c7498058220168133d981301380aee67725fc4ac5957f673c4ac58a7725fe4263f37eb2d97de8187bbca67bbcad7c97d07725fa7bac217ac24579a4287725ff4ac59478c59f4ac5897726001b633076ade81b63317569316ed32874a9d773aaaa72686c71612e70504d6f68126ed44661cc6860709e54c05c42695a6070626bd6e26bd6ed42695c61ab8d4269426bd9164269474269406dd79760713520d2886bd6df6cc72e4264234269456bd9126a0af11e8e85690d9868893467a09c66b2ee6525f664e8aa63cc1d62824f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39926 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39927 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (72, 0x919eea0222d917110e160cae17396874a99608efc58ce1ba89631690e0ac8fe73b136000135ff71234f061ab3c08efc608efc408efb8886afd1f6dea1234b41134b108efba08efb96a0ad1038e258e673c6525fc8dc59508edca8ce1be8963358967f3136057136045123f20123f2108edcb08edc908edc5886afa08edc811362e11360708edc708edc6038e018dc58a8ce1c666b2d764e7068968138ba29708ef648aa44589635508ef600cee0c61ab5a08ef6508ef5f886afb6cd045876e1208ef636a0ad3038e1d02202866b2d96525fe64e8188663f3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39928 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39929 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39930 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 4, 3, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (67, 0x97686aa1e7aea0b010102b96102fc9102fca9fb1b29fb1d6101caf102fc69faa72102fc7102fc461cc579eecf99938119768930dea1a9dd23e606a61606a2e9c57bf606a8d606aac606a840930840930860930830ec6929763919768959a284297638f9be95161ab789a284309305d09305b58adff99333958ae0009308998adee98adf0092a25976882606b779768839768816dd7960dea4a96a2c80434af96a29b0434ad01b61e01b6296a0aef1e8e73950d906889f50442446525f401ac289401c8930745928701)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39931 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 3, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (32, 0xa0afcd102fce8ce1ca102b98102fcc8ba2930ded6a8aa443101cb10dea190ecfbe0dede50ded4b9a268f0deb309be94e61ab4b9a26900931570931550ded660dea490dea7996a27a0434b101b6176a0acf038e180442456525fa01ac21930740)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39932 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 3, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39933 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39934 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] 7 111 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (39, 0xac0a1b022026a8a428ab2271aaa095a8a427a945eda89cfea89d27a715e2a3a859a6686ba54ba08ba290a529918aa3fea529aba54c12a52a8da48b1da3a85b97686ca3ae241035dba2e412019d07019d318ba28c8ba2866dc3208aa3fd8aa3fba2e414019d0308e72f019d1b019d3d019d2c019d45)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39935 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 5, 4, 1, 0, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39936 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39937 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 6, 5, 4, 1, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0xaf2deeae9efdadadee)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39938 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 4, 0, 6, 5, 4, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (15, 0xb613aab162bfb0194a8ba289af2dcfb59ed9b4a5c98aa3fab01537b31c02adadedb2cbdab1632eb0194cb01590)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39939 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 4, 0, 6, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39940 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 0, 6, 5, 4, 1, 0, 0, 1] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0xb31bf3bac599b9121fb8882bb78609)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39941 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 0, 6, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39942 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 5, 4, 1, 0, 0, 1] 8 190 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39943 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 5, 4, 1, 0, 0, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39944 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0xbc059ebe858bbb059cbc0630bd8630bd862ebd85b4bc062ebd859fbd859ebc059fbb058abb058b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39945 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] 2 1 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0xbf059dc0859dbf058d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39946 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39947 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39948 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 2, 0, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (24, 0xce86cacd8709cd867ccc0c3ac98c1ac98bcbcb0c08ca0c00c98bcdc8ad40c7a0bac7a0b9c8ad25c7a0c0c6005cc31ea5c31ea6c21e7dc5941dc4141ec31ea9c21e7ec1805ac1804d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39949 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (75, 0xcf0abdd40714d2071dd2071cd40715d40716d195d0cd8affcd8afecd8adccd8adbcd8afdcd8adacd88b8cd88b6cd88b5c88e5dcd8774cd8773cd8772d38749d38748d38702cd870acf0800d40689d20695d20694d38675cd867dd20717cd8b00cd8adecd88bbcd8775d2068ed1a02ecd8adfcd88bcc88ef8cd8776cf088acf06d8cf0760cf0acecf0abcd09f31cd8addcd88bac88e6fcf07f6cc0c3bcc0c3fcc0c41cc0c40cc0c3ecc0c3dcc0c3cc98c2cc98c2ac98c2bc98c2dc98c29c98c4ac98c48c98c49c98c1cc98c1bc98be9c98be7c98be8c98beac98be6c98bcec98bcc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39950 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39951 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (22, 0xdb05b1d4072cd40728d3870cd38747d38701d386fedb05dfd38674d3866fd985c3da864fd985c4d80737d386fdd3866ed80733d7066ed38673d60c45d58737d58733)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39952 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39953 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39954 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39955 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39956 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39957 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39958 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39959 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0998
