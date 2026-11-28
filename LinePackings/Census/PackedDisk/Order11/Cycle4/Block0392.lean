module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0392

private def images : List Nat := [
  0x11006521d06ce90019c41218aa4a00120867299499840222506aeae72993a1011408ce6526a20228118403408a4399490046821449518e638804ce833c554610098c8677a8023410464954700488188a73292740804d5833cd402326a11a888380e2013360cf1500047184a8224c551919100f408ca63a74202281199474d44045023018e9a8808a04674e8c5c0c540810a4d6c7192400a9373170315020566e62e062a040855cc5c8c5408009b98b818a8100440194883db3a2a547c0806a0468524f5204c200cc55232201e81180a6464403d02351527c0806a0461180463a895ce12a222c509c401a5582d8e32480101a612eb02a66e942af5100d408c62004c9b92bac1149458a13880352705b1c649002008d0231c8552609c16c719240095593e040350234a8a7c0806a04684eaf5100d408c62004c9b949ac115935d032c80102061566e5a58484eab638c92004c9522a201e8118440190ea29b388082322127368a101069514f8b08011910712b362a0030a5572d2c2080a252487b606a22516284e200cc300449b949ac1932280ea88d04d1e888a4d019650088a638d3ac10030044639498cc40412503556e60082321507367510104719935c680549f0201a8118001190463950951928a8807a046a399351011408c6600447d1498ccce0088ca293199a001118e52675408c06be4b2c68c300448d1499b9c60088ca293380284628469220ea01844cdc35c0ce03089ac06b91a42301afa2cb1422548b142710063300413a8a44262400c4549cca404a010c8839b5901c68088c42a93040483114e652407118a11a8894048010ce8317591900111d062eb2140062290e65252455ae81964008060088c7293380900219d462e70032515100f408ce0184b9d0a98b1860088fa29319c04602db5495f2718022328a4c67464e2b718a81004e0188883152ad5938adc62a0401200433a0c5ceae6566b818a81000c9c56e31502032928a8807a0465524f8100d408ca955f0201a811848010cea3171982507a8806a04634c022328a4be2250088848cdabc4801952811947c9148b142710060184823a0a652526522a201e81198ea4d4404502319c0132352266b7180264e044d560608c49510a83dc60099091135589c03221522a4d9c2ab638c92005584d6c7192400a909ad8e32480149557c0806a04692a8f8100d408ca65232201e811a4cac54403d02302137a8806a046,
  0x4801a0a2564c7564e5b6062a0402014c7091034a8402a8c121c684a7572db031502000446190a74254951cb6c0c5408060118e12a08950c0121c4551919008a1199583933100ce4119054a82011483320e9d0020190a2424c7026e5b6062a040000466111253e0814a8a01984742b072db2315020284023106a49f00184a2410c74a840328a11a488380683882431549008233148a49f0010c253a1462660219cc1228a941d0011861564854a14409cd019650104a619147424004102734065940001186145c85008242986951d0ac90d740cb2005463a6a2022811ab092d8e32480122926ba0659002a80ce2090c54a009b089ab86b8199574d70315020024612e0e2a6ac040c25d5c54cd9453232201e8118c40094c74d35850046184a722126008e3095044a9322a2065446724440195493db0432748adc62a040]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15680 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15681 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 1, 1, 0, 2, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15682 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 1, 1, 0, 2, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15683 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 1, 0, 2, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15684 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 1, 1, 0, 2, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15685 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 1, 0, 0, 1, 1, 0, 2, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15686 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 1, 0, 0, 1, 1, 0, 2, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15687 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 1, 0, 0, 1, 1, 0, 2, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15688 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 1, 1, 0, 2, 1, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15689 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 1, 0, 2, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15690 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 2, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15691 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 1, 1, 0, 2, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15692 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 1, 0, 2, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15693 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 1, 0, 1, 1, 0, 2, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15694 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 1, 0, 1, 1, 0, 2, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15695 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 1, 0, 1, 1, 0, 2, 1, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15696 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 1, 1, 0, 2, 1, 0, 1] 6 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15697 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0, 2, 1, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15698 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 2, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15699 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 2, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15700 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15701 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (45, 0x19215f01072980839882e47c01723de12abe7889a2c442f54e1f78c8080b708103a1434394c020e5501072b8083958381cb81a14fd0c90ad86485542e486817242d0612838289408144a061508ea09926d0309424202dc80a250607128603894381c4a1a0c25080512820289414101468080a35010d1a02028fc10147c060a49020d2700868dc04346c00002f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15702 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 2, 0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15703 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 2, 0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15704 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15705 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15706 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15707 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x2f2a3a885ea7842f53e5c68bb10bd5016d5efc744be83a17002cb0dd9589deca3037c51818526415a1511a18a89dea5182162734bc1320ad8a8cf265309d428c132139262c99056a4b021d0207480103a58081d32040e9c0d0e5786872c834396a1a1cb802074a0e85bfc081d18040e862484b8868540c342a0c1a15012300498d492e46a49743524b8218f998d492f86a49803524bc1f91980d492f46a497e3524bb220c29910618c863e6e411ef71f919b0e487787a43ae3d21d81e90e90f487687a43b63921e01e90ea0e85c087243ba3921df1a91560d48aa06a455a3522a91a91520d48a946a45683522b01a915b0d48ac46e12e83522b21a91570d48ad46603be2e0a3c1705218b8291c5c1490301a38180d1d0c068ec60347c2e0a3b1605228ac2544500060271f4d),
      (53, 0x7320023990cb1c483c8e244e67323863892341c483c0e244e271246702074b86872c0f01cc27614fc3a8fab1cc800ce640007321943890789c489c87a43b83522b70405220106948c2f55e6f7a831f91978c03968601cb64418671807318fc8ce0c2f56e617abe30bd5f9b47eccc2f572617ac230bd619ac8ffcc2f568617abb30bd5e195d12c9cd36c4e49ac2a29e8151d930d07d82675c9030bd629959c60c6f51e617ac6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15708 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 1] 2 1 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x451d7aa28ebb512a15c6d201330bd5c185eb00c2f5826b24544bb8fb185eae928e3fa8950ad4929af2419584c6a856617ac42f2a3d23deaad1a45088a3af7451d77a2542c0b8d1ac217aa82dabe18e897d8742e0659629e2b13be228ebd91475f08a3aee451d781513bd912a15e5182082734bc9320ac0a8cf285309e928c12a13926310ecad64b02260207478103a48081d08040e9502074c0103a6834395c1a1cb10d0e5986872dc3439721a1cb60207441242620342a0e1a15040d0a8406854083429fe4600923a8fa90f4813c7240a63920521c90288f4811c7a40903d20441e90260f481347240ac3920501a90858d484246a421435210c1b84880e481507240aa3d204a4280d00cc06bc6e13168215191980d720428590214562b08d1020d281f82378f800667b00fc),
      (4, 0x398ffe9cc8644e646fe990a4a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15709 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15710 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (40, 0x529d2e28a0abd45056ebd7ab55ebd59a7039813c4a36ba25275d12942e07c496c1458b5556e4e072facdeac166f5589c0e644e072ca7894613c4a2e9e25164f128aac094515e2a04af1cb6560117a7068f554146e9c1a3f54052529828ad4a77e0a282ad514158a812b0d381cca9c0e5e4f1285a7894293834789a0a2d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15711 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 4, 0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x59bd592cdeab566f55cf84119620748bd072b1381cb0fc60557e302a3eca46166f54ab37aa659bd50acdea8d66f544b37aa47c18403d872f9ec397ec40e937a0e56b103a35881d1cf41caa7a0e55a703975dcf228f277d578a6c1b9103c1c8c138e44bec773cbcbb192cdd665f4e82cd1733eb9390c1a9c40f14e1074d6f074db6872d1bc1d12dc150d61004ab6005d1b42a0ad800ed6b9257b5c92d9ae495cd724ad6b925ab5c92adae4958d724aa6b925a35c92cdae4964d724a96b9258b5c92c1a84a38d7251c6a128f35c9481ae4a3cd725236a128eb5c9485ae4a3ad425236b929135c947dae4a48d425226a1290b4c92a1a2496ecf24fb67927d33408ad9a0454cd022c65067932835e990148c9c1a39640525b1c7c0988349ec41a516100abb0028f57e1af6b60a2d),
      (9, 0xfc60577d9488acdeaa566f554f61cbc6207453d072a1f8c0acb37ab1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15712 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 4, 0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15713 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 4, 0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (62, 0x1f8c0b2fb29537e2d8bbf19686168c310b461d8c41574620ace12b1bd0771417e3351af5eada0ee279165a628ab1624256369ec397af61cba620745bd072a5e829fc780e548090eb404874e26454f1322ab8090eac04876626454d1322aa899157c4c8ace203d770e1e51870f38c306935801474781a358219fe3eca55608680d0433f98219efc2d048a0868010433ea84ac6fc1dc50a0867f10433e950255ebd872ed881d0ef41ca78105e1404812602409d012046809022c04812dfc142efe0a2c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15714 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 4, 0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15715 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 1] 5 22 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (5, 0x11e82b247bd5ea3deb1e382a011a2525)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15716 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15717 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 2, 0, 2, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15718 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 0, 2, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15719 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (39, 0x56d2512b2fc4b597e24aba79b554bf2aaa5fbb2926fb981500d4df846a25ddb302a0b90972ac84b96a9efc474d5962a52c815218eda8e5079442866a18340d041ed67c011b3d4f3d9dbf37ce1be1a685f5d3771b69a17d8cc9c732601cdb300e7997ae03cb16a9256af412926fc93ad22c9644fe4722eb211307)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0392
