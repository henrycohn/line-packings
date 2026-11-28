module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0421

private def images : List Nat := [
  0x100d052095931c20110e81a925b0001198e24a095080672204ac94c62a34010537190c89014548c243d8a9b80415606400823560e5c92c512336500971840208d5731704cc02231d43266b8008cac1c65c90201193750cb8205161014548c243e75718806204a8d26e3100c4095101194128cf92202019b2aa0af8a9d5818806204a991519b2804b8c253271450457980201152a20ef6c2487b615115660488a8b2804b8c264dc62028812a2244a04029c66500e30984a215198a4851810611d501152309cd4428071146142486d68a8bd12115a600046811ca4cd9404dc62018812a2404182519d444804a284864a0673a004d26419d8a0124c11954722001410451a54638028194443994900915184c921d40184ba4dc54c5907558021a6a120c01128c72933800c28526e5a58430044a31ca4c6660088e641499d44892804851867224a7c2a22b4c012a4c0111471a0683a401328822a12435d511566052086ba622acc033ab00099241140231c232a9044a507351431542008062410e62a5501a02611c855260120ca241cc9564878ab0680cb2808c5184e92214100868390c5ca8201888541cc95615735123154200002239865261270093854cb6a046009948b8899ac4022250519b47ba90600869a848100c8a41c4549a0338881418a9558e8500434d4243a1260086aa848ac94f4404569812429f0a88ad3018e9d004345424560e6a2462a84010088950cd5c1d5821ae988ab30002411c6829949900253986aa61222a20a326233920230ca149c8854047194264112a450a7caa22b4c02004c754c95c251a29e8908ad3018454dd40260613a15600869a848a3a6c010d1509116126ea812b3094c88880a20ce9900263aa652612011c262a8644a2d941e8a18aa1000474c46541a8a008c988ca74114011d31194d822801228451a336380674c8c1468a43229990143094f74d352018612a2033aa460a71521898d080988ce5a8402523249ded551f2202223312a8be8404c46625020128f944ed5aa8f890123090d53e3320286121ac8cea4028c243c024520e311925808ca40ce1224ba30808c92a79c6201152a190d838025520e3113269002451ec51e334527150986011c023a8a130c8945948cc80518487cc04608ca74114138c09d16c8a4ac011c232a12452802304653a0892804608d47411231002629d48cd341224032a0e23050302b36b92b289c60562d4cd65,
  0x33a12009944114c4901474c4682c480114c9c1d538082351cc82e690088c754d34c16c9a85444406795512028c988ce480824524a835e7232325500f408c011a0e992a962ab150a48780cd28a4850090a30ce122500195571180511c234a90434067508c14e2a400c253890a326992880a32223392023a0232aad4480e9b00434542438134d22419d8a150069410c72cb00552e9906762813228c27511068aa02490f62a272380aa4982444ee20213aa4cd58d519b004155c6400467328484d2a0088c750c99c16e22670a816d3088e649540450230044742a66264b612325500f408d574d8021a2a121d59b004345424322a11014419d32440c9d12672c6c9a844039068555388880620cea913105193119cb00944838c964a820111091a8d5b95488880620ce9d151600829b8c88aa822018833a6201952a208c8bc024120e32992a180274e902312b742a62018812a60309cca12134a80c226b190cef508c082ead9a4af03889ace035b4d35444403106754047325451e281004a44a862b60e008c8a494f8b08aa458020a6e3228a88880620ce9804833a04a498a100c4a290e64642010d2821cb6d28a88a48780cd29a0b708126111402a222018833a73754c403102545847028a918488aa917a2422b4c089180a2a46121eaac5e8908ad300c01126e82989a80c26ceb02ad2e0184e8d18b9a48030a0c712b34a8061399424e295522a1100c419d332e0e1024c222927a055834065944a019f4449a588082355cc82d330088c754d34ae148a85243c0669454019b244165782245184e921b50488c1195472200a88ca24dcc4c591202ae988cb4900ea29828c90693606a21e0128a0208d5732504a9d4818806204a98806742886c9441008a8490fa34c2022067127462a1540a6e680cb2900c90946ac10e201cc128d492200208cc72a504d4d07304092888a19d5608105111201a0e23053a29001220451ab26391250ab0780cd289524100c819d4941c6a21a0128b0ab8d2434025161240aae680cb2d20814dcd01965]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16840 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 6, 7, 4, 1, 0, 1, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16841 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 7, 4, 1, 0, 1, 0, 3, 1, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (16, 0x6a9e900dad182281d0116097078c2983c618c089a940d77e7059fc082d7f0812817a0742ee0226a400d4464029056014830)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16842 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 7, 4, 1, 0, 1, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16843 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 7, 4, 1, 0, 1, 0, 3, 1, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (47, 0x105038082c11c3f49901fb4be8fd263c7ed2f84140e720b04b10d437086d5604140e320b0480fd26447ed2fc3d2d341d2fed8e594606ef3aa395e8a1caf448ddddb868d0343283441841a78b8a7245861b02c30d71519af0a437644e278e2713c6128f48055bd743f03c2156f641192a108209c82ae0ee1f83420ab8400711c8036ff321926a60ab7c4859f1b42adf1813148b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16844 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 4, 1, 0, 1, 0, 3, 1, 0, 1] 8 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16845 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 1, 0, 3, 1, 0, 1] 8 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16846 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 3, 1, 0, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16847 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 3, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16848 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 1, 1, 0, 3, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16849 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 1, 1, 0, 3, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16850 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 1, 0, 3, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16851 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 1, 1, 0, 3, 1, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16852 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 1, 0, 3, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16853 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 3, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16854 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0, 3, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16855 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 3, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16856 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16857 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16858 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 0, 0, 2, 0, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16859 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 0, 0, 2, 0, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16860 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 1, 0, 0, 0, 0, 2, 0, 3, 1, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (52, 0x352c83141c56ca0cab4505ae1282cbe9905b50c82daa6416d33634991b1a4ccc65226745a5e3932dc9c1e810dcd1a069820e2eac6c96dc4ccd892706c4939352cda141c78cd304ac5b713033238e1909758c84bae6425d52f18a296dc4a4c652ae5e31762f189c1851c78bc62ca5e31462eac6b96dc4c89a30de587a8c2bab10951ea048b1646534a2728331913966c88b16504d35b1254240925163c8f0e42458b1d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16861 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 2, 0, 3, 1, 0, 1] 6 19 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (50, 0x158caaeac65595591fe2b16b8158b5beac663356331a29c8cb55c30beac65565632ac2ac9145509454a5245a5391bea94916d344dbea32fdc50415e27e10213a3b489a26584d132ca5c6e05304ba6971b824aa5cca0e06090703029381cd4812fc2405c151ec54e8c2767459b53a2cda99166cf2846935442f0921c283d07037284493c41c0dc20408b8fec9647d214f3dabed1e196dcf0cb6c7616dd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16862 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 2, 0, 3, 1, 0, 1] 2 1 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (10, 0xb0f532587a8a5e4506ae8bb9d70f532971b835b94252d4d135645b20b02902)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16863 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 0, 3, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16864 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 1, 0, 0, 2, 0, 3, 1, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (60, 0x7bc2443d5f715e7190cf38c886db3433c14b1dc2b440db668870ad10bbc50b5de285cef14096136cb309b65d84db2ac26d946136f4309b79db6cd0aec3aac759afa309b799d2e31ce7593272becdb8d6c45c2b444db66896db343b64c7bdb263ecd931d26c98ec379c3d9baa2d4db72756c8a54b645259acf8d6d43603690c5bb4862d9a43174d218b8690c5cb442fd5a217eccf5a2666190a309b62d84db14cb61a66136ee32532b98c9666c26ddb623547b09b76980d768bf05a4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16865 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 0, 2, 0, 3, 1, 0, 1] 2 1 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (50, 0x1ef09032a35b1944390c9a2c76488b1f2365b791b2db4845b763cafb4ef31458d92ebbbcc595de628d1b25d67798bb3bcc4e23852af1671298d92eac61635e2ce26514471e880dc14487692203702d236a7691b53348d9e5f24bf10e62a78693b3c2e0af2110810cc2fdc81936fc12060a0903030681cd81932cbfd24f20903730481b84425ccc0c9962024ba6ff69354aaf093f0283df4045cf91705)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16866 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 2, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (25, 0xd21902690c82348640d84db6ec26db66136fcb09b7e2810746c26df7a041d4cf87c0da46dced236e69e9b7330a17d27a6dcec2860b9dc5524e0da1a6e6d0d3585f499a455cc0df3e5ea8b92c2c41)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16867 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 2, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16868 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 2, 1, 0, 0, 2, 0, 3, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (37, 0x172833db88f83db212faded663506d8fa435665b212f2cb09276a6ac6b43f97d41b686ced5836584b3b1421ed81e892bca2e4d93139ae9b4156e17bab03e38d2367f87315323d8a99166cff560827aaad6bd556b62a6d59d506d89a7ae02d31b5ba96a0894850e9a310a7d10916a8848b742237d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16869 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 2, 1, 0, 0, 2, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16870 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 2, 0, 3, 1, 0, 1] 8 191 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (23, 0x62a131710a9f2c26d8ec3abd4d96116f0508b98284532f189cb0a17bb086d058284b3c0c21edfa106af8d583658453b2c22e5ede892aab2f3555977bca5155dd955aeecab1742451)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16871 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 0, 3, 1, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16872 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 3, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16873 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 2, 0, 3, 1, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (29, 0x19d6b2fc841ff9419a0f1918cf8c8c69cd3567e496b531918d7967dc5c842441419a20a0cd0c4e5a21272d106654b1f19190d8c8c88cb3ecde516c4724b2f3925ad7c92d6c1419a1ca0cd124e5a22c84203639543ca0cd098c8c6c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16874 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 2, 0, 3, 1, 0, 1] 2 1 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (5, 0xcf594c67aca6e7c8fe1b6e370db71b9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16875 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (12, 0xd3b56368e12f2810927a384bed23598e8e1315c6b2f0db5ae06dad6fb6d955db6cab3a023fc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16876 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 1, 0, 2, 0, 3, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16877 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 1, 0, 2, 0, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16878 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 2, 0, 3, 1, 0, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16879 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 4, 1, 0, 2, 0, 3, 1, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (65, 0x1d71da0ceb576e75abbb21077a6a5a2528393a75191bba5213a506682c6462de32317734d59b925ad3c6462ff2850b66adbd1356d979ab6cb72850266adbcdca142e9ab6f39419a17a06be9cf3aac9ab6cacd5b653942953cd7c6be50a4b724d80f24b2f1925ad5c92cbbe69ab3b8cb80bc450449ab6c4f0db5bb8264293d18b7db05facd5b7737c995d356d8b9e8c5b6f52ccf74c34d3d18b9dcb5da1a9689a7a31753d18b8db05fb4d5b76e6adbb5b56a8f9ab6c56c8169360d39baf22e0d63d4dea903cf54c13fa832e6)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0421
