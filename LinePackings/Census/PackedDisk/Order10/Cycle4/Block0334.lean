module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0334

private def images : List Nat := [
  0x70250335424144e200ca9b131128c023a2964dd3011868a84834080131e854850200ca4b9923304023a4a440ce2004c821525098404e067244a300889b1d0138803222c548483008e92991128c02424c7260e5cd8301127011023426b6bc04408d25c1af79e125340241402711903a572010c243a6d5c4d0100889314f01046929af444809b13158cef2026e4b1633c50f50813811870104682a6d43c407aa483c4ad009c4640f34ac0411a0a6c90f44942045c461dd32004c8214764c8013e0851e134080f6114794480131c851c02542643bd2c8357370c0449cd02004e92989120c02426c72c027191369571508803326e4c6007984d920ab9a5cc2404032c04129867c910140803224c53c11119849b90a019d09106962813119c46c10a7188014e2a62450200c89b14f148803292e644026114e3cd30010c2439b05cc02200cc5b931010c24326e5c402200ca8b12f6c97070c0449e4f8180b6112389e4c53c0241408508117118700a06911ab4ba2f9a98701123001844c5633bc4079a485b4b1849c602d8448e4850811711875c26e60c0449c4069a089acaf1010682a6d2bc4069a4f4acb10126c4b8e35c0027197369531601c44cd633c40412a467b5107b63251c0448c0222a2c79d33035f051c0448c6b8cdc9011873010253e712b40281a4e2ad2c0114c889f24188c74d205c0c279e51534024140c119c49c10a019d0990696280412a466c10e03004709703200271a045cd2c6c1f251c0448c049b93038d6d01942449a57c402819b379569031c44c0e35c810611ca19e681200682a6e2316d8cdc3011270194241233639ea8c987011230104a91a2f4344830090931cb128c0242697340a30910795b36bd7380c0449c027119389d2b0357170c0449d51011829b8c88188013a4a6258e012025c8c83488013a2a62448200cc5c1d301942430b19b993011c25c0c800a06938ad5a404941c61ada80120e9986b6a14c011c29c0c8032047186b920ce100909290d5ba3360c0449d6e8c983011271208032a6e64406509048c98e128c02226e835b05cdc3011270104a61a3243c0412a467c10d03846811b2428043090e941ab011023424e5b40e5c58301127,
  0x1f28204d0196554512788ad3010f849a22acc043e13688ab3008f64a204acc27c648134065964c510103090f63944048c24462c510123090f9add03304022671730cb00905138c02490a644503008e4299314080321cc54851200ca439937258404cc2544d31008e62910148803290e6445230088531d014cc02390a644809b12e38d7012080341cc54848200ca8399201102329cd84a0e449a62a840821d3688ab30002611469a5d0010c24320b74952011828b8c87a212688ab301e884da22acc0338402418a44804938cc1220b6280470a7032004740cc1224b6c112798aa10006409502324f7400461a6a1204a200cc441d3120c02414c74d5161013119c94b1c404c4682c90649e04acc254910788ad30229610123094f42a12788ad301897101311a0b8a58404c4672c8a64a204b8c2701844cce35c14c44a222bcc0025840444672d12741a22acc093e08134065966f8204d01965708c0249496451074da22acc0808c02394964e2a61013119c9021d0688ab3000a61011119c903e0813406594487181351191339020418454804408d09adcd0118614e0872c04408d0931cb12144049c66440482053619cb40a0604d8472c6e9a60b019a504d844b8e35c202718136112b9822e2254c38c062004c8214f90102335d059411649e419d481024a23d8989da281813511c941942049c4644028190e2b66b718801324854586200528214f010c24325072e027181351189819020498453c025110f849a7009c604544624c82004e8a993]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13360 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 0, 6, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13361 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x6cf0a4f9dd01b3c213213325d12c4ba1cc1b3c483678818bbd03177883b11b076ac615d51025b9985b7440aebf012d88c27b4883f00d87622d0ddae625b108916928b6dd40386dc1840348d02291672c0937a840b8d0872fe83eb7e205c6a3e804c0e2c18f4f4c1dcd88387f146f6430dec8509200235ab9c679ee8c5de718bbd43177983b1190c5de10ec4602fab103b5618aea8b145cbc25b99c5b743896e6516dd0c2bafc451619896c4813db9225b114454440868e40fd05e1d88a83b11406ed6f0ddada070db40e1b60614790bae881840542eba185573e0aae7a126ee024ee4836e2208cb920db884232dc03e3b606dc480fae001b71182a581043e440716080e2c08104d6021c760324b00395c0072b7),
      (12, 0x12d8882db74c4b6208b6dd228bf925183e476fbe03678b1dcd7c0d9e281b3c3836786)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13362 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 3, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (66, 0xf33171ddbad29325a5264b8e82130762850ed5c42dba48c923f07e2530ec4ec72b1505b6f1122d322fb3025f6600becbf97d97e2fb2fa5d06400e1bb07628e0ec4fc5a89488d01601c59a385dd857d1040e1b91b993b3732786e6660dcccc9b999a038b2c6e66c0dccd71b597d3565f469a5443b140076ae033594c6458483f56998a75b0ed5d84680c0c34c20461922fddc05864b8ba0c601c3740ec5121d89e8b50af91a034038b3058bb44afa2005d6f30aadde544964a4c82149905)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13363 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13364 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] 3 5 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (53, 0x1ddbae49cf421d8005013a2246e703248341f88d03affb86e8de233fe88f7fcd1effa23dff538335a5d01143b003875ffc2d44924680100e24ba027404667ce467fc5013a3a2ac9b445c7a7066580e24a9b59824367be1d7ff83b40aa16c94322bfa80a5e08d0042029710ebfe683b8c8b0c961740420ec0061d7fe4b50ab11a00b03892c80a5c8afa011fd74f3faea67d4908f7382961903)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13365 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (78, 0x4b60f0b6de13bb2b052649ca4c9414992929324cb46469612b814992a594d643176d862ed8076282594d6628b9204b7298b6e9114583225b07c5b6f1aca6b50ec4e8b095cc3b572876aed0c28ec468130c34bd849da018bb381d89a41f1cf2baede564098aa0bd4ba0c6aa40c9528556070dd462edb8c5db918bb623176e03b13d87628a5348521851dd4a2a381c59923409ea3a5f051728049db74f3dc2a00db84b727896e4d12dca228b0713c8f9a75ea407c7769a116d319e901c3710c28f0175bd02ab781498fc2931fa5263f8a4c7f9499002932020716552c011a53152)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13366 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13367 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (94, 0x1bec8b8c5db409364e2ba9ac575e4048f7a18bb66d295a1a8fc29b9991719a06126d2c62ed9049b6315d4da2baf25c27cb06100b6fb232df646062ed606100c12dc9825b939bb60c2dd0f807d7023176ada5155351e4d0c20146e666cdccce368d000c2026317669b15ac0c5daa0c202825b92d99465a751d24d1a880fae108cfd48c598147c0483166208cfdb342d1c685a3225a2a9af635b42d1f18b30ed28aada8f27119fa66955f4d0b4799f343919fb918b300c6a63062cc3119fc463530ecca33996ab4b266c563531ac321618a93a30c85a62a4e6c321658a93930c84a6011fec3212d804802fc7c95f8f90bf1f1d7a3602e6b3c12d82eb773c87ad772ee7665dcecab9ad044b60b2ddd16)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13368 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 0, 6, 5, 2, 0, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13369 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 6, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13370 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13371 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 3, 0, 0, 6, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (25, 0x3dcbe418b574316ad9ee5f33e2a0177397cf74228515ce3b9cc018b588f46e89e87ea3b90a677214ea50905e44e73c49d1093450ee7309dad1fba82bc748484e5618dce7e2395862)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13372 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (4, 0x771b18fb197ddc6d0bb8d9d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13373 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (14, 0x1ee6c0406af577396cf11ff1cac0a3958137f3f00fc1995dc6cabb8d9177213aee3691cac42bb90aa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13374 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 3, 0, 0, 6, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13375 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 4, 3, 0, 0, 6, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (32, 0x18b576316adc3b1bb43d1897c540ef8a816255b4be2b9f7c573d10a46e1e8c4424fa3849f56070e421a5393c89c60baee30d29b024d2b9026cf08cbcced68f881368c190e0038b810a0829cabe8c2506e72afa10643860a1bf40f221)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13376 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 3, 0, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (42, 0x62d5607636e87a2a8f8a7ee25420be2b9789506f0f454e1e8a83c889f0bb2370d283c813b9102775204ee6409dda1e8a943d4cb7db1de0da1121ea6383684327d06115562e2aad345559f8aab2b15564a2aacb455590869d691b57a2301e703681c8aaaf00da0761ea644555f28b32151555d41b40dc3d14e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13377 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 4, 3, 0, 0, 6, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (74, 0x62f06076249879bd825b9a62540c096c4f89501b0f37ae1e6f4bc889b0bb24b0d22d4813be102780204efa409e061e6f543d3387db1cf12a0761e99b90285827ce9724860e253f3c4a7e00bb254409e20813c4c4a7ed18bc2d1fa51a46be4bc87f5204f04409e0df632343481187a51d180f5462f0e8c5e1b0ec4a50f381e034cf896e6a8955c901ad284b62844aad8879c0cf46e69e8dd0bd0fd30ec49b219a0462f1147e9440386dea50ae5e44da05d77c86917a1269c4813690465cd76b46e409b520c6e03a82b6038b0ea5154dd2097c7718e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13378 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 4, 3, 0, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13379 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 3, 0, 0, 6, 5, 2, 0, 1] 3 4 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (23, 0x25abda4f42743d13b06d0a927a0ca1e89c406aee12d5e927acce1e8bf39579172af20e55e3e2aad0c5558e849f5e0da0aa2aabb03682b87a272e55fc2128383957ef)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13380 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 3, 0, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13381 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 0, 6, 5, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (21, 0x3dcb3c7b967cf73ee5e25254d472e7b96baf72d7e6471b3c4a71019cfef72d19ee5a4bdcfc27894a5310efa5c2fe4b40999502fb2a091e52100ca4225)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13382 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 6, 5, 2, 0, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13383 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 6, 5, 2, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13384 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 6, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13385 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13386 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 0, 6, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13387 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13388 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 6, 5, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13389 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 6, 5, 2, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13390 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 6, 5, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13391 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 0, 0, 0, 3, 0, 6, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (49, 0x566690a883915a8232b504756a092af55a93f1992801ead7400fad411f3f198eb504b549771accda25d091eac969d44a47a89497546256a8c4bd497722e84735107703b1ffd3d853a64bcd4acb0e786a54f0d8c9f8cbe5d0906904075007e5a00fcd47352e8e6a6514d16a00fff4318d2804005008219e1b9b3c372e7e33c4f0dd19e1b9f3ac622718fe4df1fd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13392 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 0, 0, 0, 3, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13393 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 0, 3, 0, 6, 5, 2, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13394 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 0, 0, 3, 0, 6, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (59, 0x1846e37087e45e5ac5c23707843f0712c49e11ba2c21fa9796b130c094e11b93c19c6983132ecd5005e5abebf079d7242ef0348c58cfddc0d2297242eaf2d2de0692ab0214f60429afc40d51cd27be98937a24ae8e69359aa01b0397d64ae72c0e605e5ababcb56d764a12ec942dd9283ba24ff7449f6e893f5c8af2b9187770600adf1fb5a20bcb6318b6bb2fed106959aa32b03a4b64ae7ec0e975923dab03a576074c2c6de0581d29)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13395 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 3, 0, 6, 5, 2, 0, 1] 4 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (20, 0xcd842b990e4b2c15de582bacb057990274f28d1ee4e9ffc6b47b90274b28d1e64ea31c6b47990273b1cd14581cc2c6b47f8b0aef1615d62c242)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13396 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 3, 0, 6, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13397 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (71, 0x1dabe03b151eba2989e213bb1348b6269d6c4d20d89a43b134e76269c5666a2d74545ae8a4c3b153d7aad5af55ee1d8a943b150eba29bd7453b525df2b336a559274a891ff546296a8c53d4977d2e83361d8aa43b1545325cd9e1a9f3c3656786c8d1cd52a891f74735428e6a8d14d182e832bac369f586dbea8d83d49187a73bf74e77e69ceffd39dfd3c3766786ebcf0dd4d09effa35613427bf694e17d09e275649c6a247ee8d5e5d1abcda53860ba0cc68d56cd1aad7a13c4b3e3d6e70601ce0c059c180f38302670605)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13398 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13399 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0334
