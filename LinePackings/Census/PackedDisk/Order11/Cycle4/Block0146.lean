module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0146

private def images : List Nat := [
  0x94004508c9655d4619d3008a8829cc342a01151250a040190a9d1ed048466110b7560021848741abacdf1a34ea91502000861218eaae7110206749692b6927d5a7540a81028f934ea815020080822a4f89db503e4d3aa054080281804732934acd00090c23d53a99cca4c041a62a6394404e8889c6e6008a30a289550f342a202c8c94d8a2023443ce354804608c975606831d5010699a9c9a44ec915420323348dd52acc01450ea8087549909090e018abab04a01188345d3ac53579d922a84064c045184f442b068912301447544a3008884ead7c53479d922a8400104a619138beb47c52364cab300043090e855ab9b226754022a24a030ce980454415479993008a88280f33260115105426a202af62467a45e91cd8a200d58bd239b144018117a473628803004874c043aa0c929840562e48cf282880abd8919e50510147b12338082341486beb28cde91d58a200c00308083d6919c04119ca445b3aaa4c202b172467549840522e48ce00288083d8919c04119ca436159100a648483beb000004508c9645c24100692a347b5b0a3cf25248010088119526d5f10110234a0bab5f030048611ea9d60663aa020d33538cca4c041a62a33840241149356023142752333a60833aa202c8c9459348dd52acc064d440468879c6e819951012454aae332620248a84940230464bab09368f3c1492004f6d227929240084e442a021d52601b279e0a49002010c2431cbace306d1e792924008025110ca1e33701c664c404915093a8d3c14920055749a78292400a8e934f052480141d469e4a4900203a4d3c1492004e12215010ea931020114e35191990061214c9d22f200c2431d59ae2011804732514ac48200d05524f68088119509d5af010466291174eae300486128a8cd02019ca24d91a894401a4ca452fab8488180a2326a11804442756bd31a3cec9154203e3348d952acc012880331d59a62fa452364cab300043090a64e917d5b279e0a49002008803215193da0100cc411ea84c48019ca24d91a89c60128c9452b010c2431d59ae26700486128a8cc4e0198824552ac1c2448c0511958be691b2a559800709103014464c0f8a46c995660090a20212651e71388034114549a672040849546955112244034cea49e24408059994338801519254526810027328a9a448200d2551917c94244080699d4548046204e342b27808a40986856af1220402ccc94a0022902619d5,
  0x229f54098684c4883ea402ccc9464a202af624678d144049ec48ce022a154098674c48742a402ccc90e907a64c598049008ca08c95c5cd955e7829240094023242325d484048754062ae6c799949804544151a3d239b14401848746a021d5264a8c2020f5a46711006621517d67092880abd8919c10510137b1233c004548464b28e100cc9208f5428e955a7829240080022a023259270986012927c52b110066214f8566261804a4a0f4ac6e9453462cc020dd48a64c598041498603a8a8a4a2930c08d54f4966243a8402ccc83c045490261a1578910a900b3324c9b880a456919e91610127ad233aa6c202917246794544055ec48cf2828807d50d38c04542a61350e9327148dd52acc08c94403ea869c748bd2364cab3000243a6402ccc83e7148d952acc08008a9204c33aaa12215201a6748440198e44950a81c61208c5d671008cc9288e442b2755a7540a81000022a08130ce9c04875480599923388013152a45202204683a935b61301142325947101262a9179c6985048700c55cd8fa9993008a8829f433260115105480c30a9172ca980e8f4c98b300808090e018ab9b00393d3062cc0240c8102b253da579e556c548100913d1ed9a9020120640812a29ed2d4727a60c59804120c0239948cd6f1d22993166011f1332a0115125220675040591921510e9808754188138c085193595c64081582a4d2ba02448c051195719020424aa34ae130c09d1514959433a60115105004c3023253d2584804508c9651d0a890e018ab9b19333aa01151053e66654022a20a012061526f6ad20238c2a4e0d5a4d00090c23d549a84c202547452774ccca080922a0a9008c1192ea400471852a362b4baa2440c051193128c0221d1a4da6700486124aa444e200c8546556890e3021464d65120c023992a4560230c2951d15a404408d492daf8808811a50aadaf]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5840 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 3, 0, 4, 3, 1, 0, 0, 2, 1, 1, 0] 9 511 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (29, 0x1437320289658486fe02018c2100c23080633034ce9c2476fa0512da0289648486fd42018920f2b49079d0b03cad1c1a67860a1b07041c0501cf6540219bc0819c4038e118144b6c0418480512ca02895d008303c0219be010cb1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5841 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 3, 1, 0, 0, 2, 1, 1, 0] 8 62 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x160b9e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5842 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 3, 1, 0, 0, 2, 1, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5843 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 4, 3, 1, 0, 0, 2, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x180cea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5844 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 4, 3, 1, 0, 0, 2, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5845 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 4, 3, 1, 0, 0, 2, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5846 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 0, 3, 0, 3, 4, 3, 1, 0, 0, 2, 1, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (47, 0x1283db4941dce490f6d23853c10164606a4ade3525711a92b9114a3d484b2103925b0202c888d495b86a4ae03f256d1092d78e496b87ae29c3a81421c92d78d9c5386a4ada320b3c188ff00b8029858006a1f26bb150d448a42e1c4c34fe1f26ba0f9320094a3d84416541f263e0d811d0849ae43e4c7821263d10931f88498f03e4d721f263d0f931f87408e43604701b0239)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5847 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 0, 3, 4, 3, 1, 0, 0, 2, 1, 1, 0] 5 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (5, 0x530cea23853d9402e489c1eda4d00a6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5848 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 3, 0, 3, 4, 3, 1, 0, 0, 2, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (67, 0x2304401163fdc891d684388721747d10ba3e8a85300e412a9f9e522f500a924772c773b963c9f8b0f47e4aec2125b21092d89f5f2c0f502967948bc10932108499046ce314772c733b963a9dcb1d8e440507220273910131c88094e440487420fe390fb69c87db0e43ed6711a43378fe30c47eec623f7e311fbe36906c0c47ef0623f7a220f10328feb9947f6cca3fb2651fda3584c11947f54ca3fb0661b31188fdd0882cacd20326661198328feb18c5174c0031a5f1f482e8fa196c7d00b23e9857018a2b80c415c062cae0312550903)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5849 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 3, 4, 3, 1, 0, 0, 2, 1, 1, 0] 3 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (4, 0x4987a9a404bc8ba3e788f911a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5850 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 0, 3, 4, 3, 1, 0, 0, 2, 1, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (24, 0x4f0b56a785ab9601436961a46570b4c2b05a555401fca90003530d1ba9028fd4c346ca40a3e510524a5869394225e69012f44f0b5ca72448d3618ee981a414c0d20258690c58000e94911a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5851 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 0, 3, 4, 3, 1, 0, 0, 2, 1, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (78, 0x1c65ff6d4553371999bb452309c0a8e0d92c786c963d364b1ed8c58e8c548c1631639345230da515d4d28aef6fa0cdb452305b88336d92c726d4575364b1d17242f8b921795c90bd2e485d97242e8b921715c91b82e48db57246dcb9236b6b8d233515399a2917ec548be68a46034a2bc5a2917cb921805c90be9ac23f59e119ccf08cb5c90abae485517242bab9215a660b5732d66397a4af02528da152c9e87c990c3e4b66c8814a5e92bbaf495e58c58ecc62c75631639b1522f03e4c821f25b161b8c5302052c3e4c841f25b25f3e582f495d8441e06220f005d0eb42e47fb9723fb0b91fd55b80c9ad47d15660316b30188)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5852 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 3, 4, 3, 1, 0, 0, 2, 1, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x7e8fdebf47ef1f641b06521733290bc19485ecca42e26521763290ba19485e4ca42f465217c3290b919485dd7242e46521703290ba99485fcca42fa6521803290bf33c23317242aab9215b3790a20c484e862427c31213d36911f8c484ec624278f815ba1107813dc2978ca42ac65215c3290af1948560ca42b26b097d3290aa1948568ca42ae65215d7a0f189948554ca42b66521533480e1bb08085d8403cec201f7610103c883f9d44048ea2026751012ba8809dd44050220f017808722e47f5966031265236c3291b79948da8ca46d265236b3291b69948db8ca46e0b921755c90b83bc772cd611fcb921533791a80c48d2462468e220eff3291b09948d8cca46c46b097e5b80e19a40811d83ed2ec1f67760fb43b07da9d43ed6ea1f6c750fb6ba05175cc031ae515ba),
      (16, 0x36920b40c78c5fa468cd71a4e8088cc0c48d0c6246883123451891a33f484f1fa4276fb223f7d920b3f48d15fa4688ff0a49)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5853 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 3, 4, 3, 1, 0, 0, 2, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5854 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 4, 3, 1, 0, 0, 2, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5855 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 4, 0, 3, 4, 3, 1, 0, 0, 2, 1, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (14, 0x21a50671125728892b8c4495be1eb231070b8186941a8882cb4424d770a0b87848d44c1c3db60814f1040a7b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5856 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 3, 4, 3, 1, 0, 0, 2, 1, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (7, 0x46cbc56224af118598e8b1010c587da62a3483120c77)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5857 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 3, 4, 3, 1, 0, 0, 2, 1, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (9, 0x12321449191a849c28fe2a346f241698918fe34847d223c25e71c0f53)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5858 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 6, 4, 0, 3, 4, 3, 1, 0, 0, 2, 1, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (48, 0x8d978a35154fa6450551125798892bbcc496ce71029535593d989321cb8a36a2c404116201f8b100f4587daa2c3ed1161f678a8d204b43c125a1e012d0f03968780cdc232252000f3228338694194d5641e6450651125708892b74c496c21eb22335590897147acb43c4664506b2d0b2d99141a4b42cb2624c7d2e28f696859541c2b861a5068220b2c0e811d41c3b9e563fc1290035)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5859 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 4, 0, 3, 4, 3, 1, 0, 0, 2, 1, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (80, 0x95909ecac84fa5642752b23479591a4cac8d0e4e147d151a36ab0b4acac7efa563f7f2b1fbbaa8fa054c7d0e5a1e052d0eff968788540297a563f752d0b2b8d978351154ca905e0cc62c7a63163c315230a8ca8e1445533a1199bd08bfed7242f6b921785c90b9ae48da97246deb9236c9e847ecf423fa88a9cac548bfa22a732e485fe9e119b4f08cba7846753c23319e119ab921599e84beae485797242b0b921565c90ae2e48d8a7a12fcb923635c91b0d3003fa960007482f1586941551154fa905e28c62c7963163bb1522f68ca92544553fa118074f4240c441e094108c89f88802e47f6a7a1304b91fdb5c8fecae47f5e763e98b3018a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5860 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 0, 3, 4, 3, 1, 0, 0, 2, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5861 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 4, 0, 3, 4, 3, 1, 0, 0, 2, 1, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (18, 0x18c58f6b92369660b56b305ae6be587b011b315a8fa22d47cf09417024a0ae110935d08499009234ff5d0b3cae85c956c286eb225e95912f2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5862 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 3, 4, 3, 1, 0, 0, 2, 1, 1, 0] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5863 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 4, 3, 1, 0, 0, 2, 1, 1, 0] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5864 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 4, 3, 1, 0, 0, 2, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5865 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 4, 3, 1, 0, 0, 2, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5866 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 4, 3, 1, 0, 0, 2, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5867 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 0, 4, 4, 3, 1, 0, 0, 2, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (20, 0xb786475907d16c83e89712581b892c05bc334ade19916f0cc7b786465bc322ed833096a0a86b38562d907ca6c83e4f681b2fb3855c5907d1ec600b1600904)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5868 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 4, 4, 3, 1, 0, 0, 2, 1, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (27, 0x5bc3356de19956f0c90b786405802382c011e36c37d7b78647db0662ec0123d712136b8909adf47d72fa3eb37d1f5bbe8fad5f47e0af4143d771f8fbc92805dc7e3ace156f75212db1802bdc8001ae40015600933)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5869 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 4, 4, 3, 1, 0, 0, 2, 1, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (39, 0x6244adb122571860c1dc30618618309b122563860c11c4895ae18300f0c1835860c2dc305fd61830a30c184f8912b2c4895a6182ff70c1827860c12c00d51df82a46fc1521841ef8c20f7ce085abf042d618216b1c10b596085ad3083df58216b3b1800c6006a9700354f7e0a92bf0549df82a52fc152b630017)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5870 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 4, 3, 1, 0, 0, 2, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5871 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 4, 3, 1, 0, 0, 2, 1, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (20, 0xc48956e18307f0c1863910c0bc8860664c303b0c184b8912b3c88607e1830431e182f8a08d7c68472628239ade19a76f0cc9b78646dbc31ff1411916f0cd4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5872 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 4, 3, 1, 0, 0, 2, 1, 1, 0] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5873 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 3, 4, 4, 3, 1, 0, 0, 2, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (10, 0x342146d9d1f42ce8fa0e78296b3a3e779b0031cc879865829e06a4ad9950a78)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5874 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 3, 4, 4, 3, 1, 0, 0, 2, 1, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (32, 0xd0851ae84288f6a4691a10a34d98d1a6c05a675e3e83b0169ad0851168428835e3e85ac169ad60b4ce902887481441a40a22d20511e9028c756118fa40a354c0d1a69028d33c14a9a8168bcd8017e8800af44005fa60f30d20512678238f48146da20031)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5875 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 3, 4, 4, 3, 1, 0, 0, 2, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5876 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 3, 4, 4, 3, 1, 0, 0, 2, 1, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (9, 0x1a10a31dc8463e8428876e2d17af1f3bc6852a634296b1a11c7a10a24)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5877 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 4, 4, 3, 1, 0, 0, 2, 1, 1, 0] 6 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5878 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 4, 4, 3, 1, 0, 0, 2, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5879 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 4, 3, 1, 0, 0, 2, 1, 1, 0] 5 22 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (10, 0x38a255dc512ace106106f82a33801513c00a88df054d6f431e37a18e5ba08dc)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0146
