module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0617

private def images : List Nat := [
  0x6d44881812511cea09103024a231028180daa88e9ce8663c408a48a9d4cc788114914c310028a9c8955c62004c54112aba86644409a48a601c614e844416e156086c80451e06ab98b9808918a4033104abd500020a23e62434f03d1af92869202209288fa890d38aa893c0469d5169e557c1434900d3d1f1928692004e200c854990ac810511f5121a71400672892ab12834a0e6d40458d8620053541147a050929f40118780a4853e80230e8819d3102ab232464080da388a8b01251235121e7acccc7881149151030c29d08872e4061851a110e5800c30a32221cb6ccce888154914c9008a30aaf44069a3e326156603642440c0a288e3400243094929ee909103028a231429410fa80cd2d62663c409a48a74ccc8881549140240c29d5487b40471853a291068906011cc92a91011861468a43a62718049b10aa44503008e6215498a860122c42a4f12080329907566241006929cca4448200ca641d49808811a5063aab34002430927aa82400ce5129364523a4d71715a602473aae2e2b4c0ab4ce88813491491c66ba38ad30123a4572715a6010125428f434e32024c5522879c62510069310ea44ce1009043152ac1c2448c0a288c12880331c88526a930808d0467268e3322204d2453a0664c40aa48a8d4ce6804b2a254020469418e59627a3db351502041a674c40aa48a80e8f4c9855980c9808a30a8f4420d122460514473cf2ab62a2a040a8e4f4c18559802418048394c9d5e3a45326156603a66834025951403004518527a213651c65c0024166cab8cb8004828182338889ae1563a9032e40120aa11006a320e9a58eac0cb900482a80811a92741a5120c0241ca652667004861212550043090c74a155826663c408a48a101c66526a8a4ae300486125454453441e0234eaa44734ae8e2b4c013806620948aa401c52b938ad3022a9204fa80cd2c950409f5019a5808c0255ca64d32530808d046724060090c2424a781c2440c09288c02a0813e60334a20208a8499479c0e3322204d24524748be6c3a88092804608d14baaa9008c11a297508092995899c91c80a23291339236d4ce888134914d819d3102a9228485522023cec9c0c20124862a8f7544881812511891ce2fab0ea2018a71013a08d04c54c20274119c9838cc988154914292911011e7651d01224605144640f47a64c1ac8098e297d5875100ea99911026922850449e0234eaa0aa883c0469d52,
  0x4708d3a29914809230a34521cd01152888cf4b2957c1026cc06596b07204d980cb2d5ea202321198901154888cf4b26022a1240a8c33a357204d980cb2ca0a201f411989121d58901359980ac1447cc4869ea243a06049446024c30a34221cb8808a918556a1cd122123028a23808119d2832ab2b00474c468a575a008c888cf4ae720115030aad43940232623452eac804544467a5947091091814511933328f102292284c30091a2152789109bc0469d54100cc920957aa009b9026c40659440332482522a7beb0409b301965855c81366032cb3a39026c406595558204f980cd2820a201f211989a808a82052619c09c1447d44869e8243a2404d6660dd48a64c2acc07808a9205461a0620048732545454244264055a6719020121262a8f50910a9012699d5121d12026b331e244264055666404874c80aaccc7ce08136a032caf928808d04662448855e0234ea9560a201f21198984dc8136a032ca022a1330aad439558204f900cd2c00454902a30ce54e0813ea0334b0928807d046626917204d980cb2d62e409b301965045c81366032ca0121d12026b331e79562d50d240526663c408a48a01102341ca652640560a7cc4869c8093151a890f3900e62a7412227]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24680 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 3, 0, 4, 5, 2, 1, 0, 0, 3, 2, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (30, 0x284d16126e280dadaf86d6d8830674e1725610592d68509a3024dc4e0b263b08338d0419c6c20ce3804204202101e81080e81c4210041f80020fbf8356d900c4b520b25ab0312d502605040c4b5604204102101f00c3120021826010c12)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24681 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 3, 0, 4, 5, 2, 1, 0, 0, 3, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (36, 0xa0bae87920ec3c90721c48600e243f8a05bf43c908c2739a30f241287920a0282e721e48260f241187920843890b62539a00f241f08838c83c907a220e740f241c07920d83c908a1e48430f241007920783890be1e483510151507920c43c905c1e482c0f241487121703890ba172133)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24682 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 3, 0, 4, 5, 2, 1, 0, 0, 3, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (93, 0x3b3b601d9db88ecee007676fe3b3b5f139cd08e4e114726fda3937e02388470eceddc687b0c343d7e1a1ec90eced987676ea3b3b81229b990eced907676ca3b3b731d9dba0eced8c7676e43b3b62209c1c904e0e082707441383b01862290c30547676d04138811d9dbb104e30c7676ce4138801c9bfb8e4e130726fec3937e31c9c250e4e12c726fea3e0efd1c9c278e4e0f0726ff02f038e1e81c58eced787676e03b3b7e1d9dbe82c96b07676ba0b26391d9db78ecedf07676f604203c02101c838841c083efc030c491c9bf50e4df74726fb63938421c9bf48e4df70164b4a3938411c9bf40d0f620687b00343d941a1ecb0dce8a8687b0e343d7f1a1ec98d0f654164c58343d851a1ebe8d0f640687b223302d118811a8bc0e3458239e2a019b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24683 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 3, 0, 3, 0, 4, 5, 2, 1, 0, 0, 3, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (82, 0x3c90742739a40f2412079209c3c904425399f3ba41e07920dc3c90881e481f3a96ad87920c03c90567254ea35a45d9c953ace091006f08eb3784749bc23b0de11d4430c163184d2985222cc291146309a630a457971526c9a51285c54992e2a4d1b0b1c0d858de6b48ba342a4e9695284b4a9446309321f077f19c2398ca3c6a6148623184d51852190c290c6614861129ccf1780ee836b6ce0b263a1dadb481080ec76b6ca0b25a91dadb201081000218205c54902694591715238b8a91e17255d0b92ad02c9698b4a92a5a54972d2a4c1643c10acadd454403a2b2b78951004c164c5a52570428a6b493c6c1c9a51683e0b2818811b1284400083fe248018a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24684 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 3, 0, 3, 0, 4, 5, 2, 1, 0, 0, 3, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24685 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 3, 0, 3, 0, 4, 5, 2, 1, 0, 0, 3, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (56, 0x361638a787729166fae6b25014e091e270445d024d6a8126314d0e7e26447393224d69731123616369f0d7acf86bd889276a2695981b0b1b07270328d38184a0d440e4e0289a56dc8126b42515b48e4e02d2233f89319cd488cfea39206d1c903270485e468ce922c662d12191e8712e1422c7e9f173d09eb2ac8228a1422c789f173cc9eb4f2822b4741179ba049ad9024c688126323f38a91f173c8f8b9f27c5cf83e2e779e87fa8f43fd67820e7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24686 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 0, 4, 5, 2, 1, 0, 0, 3, 2, 1] 8 30 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (5, 0xa3157b5287e22943f09462af8a10a7e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24687 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 4, 5, 2, 1, 0, 0, 3, 2, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24688 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 5, 2, 1, 0, 0, 3, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24689 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 4, 5, 2, 1, 0, 0, 3, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (18, 0x17c9068bc399e5d84dc2e493fd6a4268b72f1a5a92b32cd5fad5c3feeb01f4c580f98ab87ebd582658aa1202550901aa456a14c1712a60b91)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24690 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 4, 0, 4, 5, 2, 1, 0, 0, 3, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x61055d3b86b3dea5132ee1aca05931bbcd2cf1dc358eee1ac9780ff63b86b41be437cdd228f6e914737c8719be4386dd2292760b53374923dba492aeb221171854bb8c2a59b2144add248e0f241932438dc3c905a1e48330f241787920a9787340c90e323ba41e9dd20f802181a3e0c211880e0b8c2a65d011bae7002d72902039480f9ca4082e5203f71854ab8c2a4dc61528e30a92008608b843105ba41eadf20176e907cb7483ddbe403adf201c6e907eb7c8061ba41f4dd20f86d063b9643c05b21448d3306069a0662dcbc6d921c6ad65f5b6ac10a34cc169a6818eca4bd30b92acb2438c4164b440b25a368345bb2438d99cd260cc8149059317b293b659498e2a910e4020ffab2438cc083fe6041ff4020ff83187d20900312480187548aa7b102ea584158cc00039),
      (35, 0x7920703c903a1e481a5e1ccf87920f176123cbb09947f927f3f484c1ea5140b72f197db87abd4a261fa4aac0b25a46640a43edc3e0164c66f34b3b780ff43c07fb5e03fd2f61f407c0fa1bd87c91e03f54ee108f7708473b8424ddc2120ee109277084c3082aed84157ac20abc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24691 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 0, 4, 5, 2, 1, 0, 0, 3, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24692 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 5, 2, 1, 0, 0, 3, 2, 1] 8 190 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (20, 0x140b5305c84c82e425e9c0bbe859032c2c818d34367cdf1f664d0d614207d06103e8d081f28840f92a646dea0e1769050a2f818733c0c399a022a12da0a2f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24693 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 5, 2, 1, 0, 0, 3, 2, 1] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24694 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 4, 5, 2, 1, 0, 0, 3, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24695 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 5, 2, 1, 0, 0, 3, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24696 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 2, 1, 0, 0, 3, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24697 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 5, 5, 2, 1, 0, 0, 3, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (54, 0x24e1813270c088f84914a830225418032a0c00938615c9c30aa3e12731f093888847544423a62211d91108eb87800449c300a4e1801270c0194049149c305a4e182b2412af92095848c30922812a120094f86000447c242a3e12131108cc888465c44233a22119b140c7d8a063e45031fa2818f71c0a1b8d8cca450322a28198d140cd18a0644c5c661a281911140cc58c864145c661e2819051308be88845fc3c00061e00090c0001)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24698 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 5, 5, 2, 1, 0, 0, 3, 2, 1] 4 11 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (32, 0x950615cdc4abe7218492a0c16960475c6432263218f72c08cd9506154dc4ac25418052a0c1594049c4d4cede2e6fad190cc58c86444c8661a5012132809399604764b023a660676f190cd18c8663464322a5c3329190c7e8c863e4a0242a58119d2c08cb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24699 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 5, 2, 1, 0, 0, 3, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24700 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 5, 2, 1, 0, 0, 3, 2, 1] 5 23 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (8, 0x8c84a84fc253e5811d5190c7d9e850dcb0233258117f3a08be)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24701 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 0, 4, 5, 5, 2, 1, 0, 0, 3, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (63, 0x524300e8e123d490c1da4860d51c238248256d2412b58a06404904ae2281921140cca8a066ad0c662e28191f490c25a48613d2430a292184d490c31a8860752430c292185b470933a2847353823928e11e34d000aa4860fc8c30328000314508d7a680034904ab64618174a0c17a0002bd242ff69217f5490c10a48609524304e9218232412b392095a4904aca482563230c0fa0000bd1c24128a1191140c7f8a066a4503236281993140cd3a18cc2450322e28198f140c8c8a0664450334a28191d400058)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24702 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 4, 5, 5, 2, 1, 0, 0, 3, 2, 1] 5 23 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (32, 0xac8548d7c5ad2cc3f1f5f16b2ae0fad5642a56b63547590a90af8b59d847bea866faf661f8eb292805847be6ae426b5b1aa7ab92c05507d12c6365f611ef8ab909b57c5ac6be2d615c1f5bae0facd6c6a96b21529590a93ab92c0d507d16a83e4f530a86)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24703 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 5, 5, 2, 1, 0, 0, 3, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24704 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 5, 5, 2, 1, 0, 0, 3, 2, 1] 6 47 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (11, 0x5707e0ada143d5f16afae0fae5ac84b6b21525541f47aa0f94da02aded01571680ac5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24705 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 5, 2, 1, 0, 0, 3, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24706 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 5, 5, 2, 1, 0, 0, 3, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (20, 0xbf85445fc2a26fa18417b08dcbb85465e04ab24018e57812ae90063c5dc2a6ae611db700952b9846cdd4253ae0129d6e08d9b70476dcc233ee018eb6e08cf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24707 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 5, 2, 1, 0, 0, 3, 2, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24708 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 1, 0, 0, 3, 2, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24709 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 3, 2, 1] 6 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x30616e9800b73)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24710 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 2, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24711 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24712 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 3, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24713 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 3, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24714 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 0, 0, 1, 0, 3, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24715 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 0, 0, 0, 1, 0, 3, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24716 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 0, 1, 0, 3, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24717 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 1, 0, 3, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24718 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 0, 0, 0, 1, 0, 3, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24719 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 0, 0, 1, 0, 3, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0617
