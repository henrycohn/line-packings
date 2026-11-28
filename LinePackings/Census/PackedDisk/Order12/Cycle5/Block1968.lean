module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1968

private def images : List Nat := [
  0x12200328959b99601146142547a1b78364241817a288e12200328969b994a445253ee0321a593e34b09474b0802022c9d53679c6b5ccd5836e0121e58cc5453ee0321a59c4d672ea0121a59c4d572ee0121a543e8251813b309064e2ab00877d102936e680809ab88a012c2519117d1b243e34b09479b08043ec251813ab09010228b51b33bcabb45eaa00876c902436c680813a388a74cc40599040954436c6808159b88a64ea67004bbc104bc45253ea0321a501282519177c9b08be74b09474b08075580218568a91243e82518179b090012c25190c8d1f21214604a14611d6936a6808174b88a10248a59a682caf64e80218577a91093682418178a88e33a001309692154011c23490cb4175754c404d9040956009c4659468553312180248cab3a1564c44055ca41a1744ac2518148b08e14940220d4b31d034dc0130968215415100328928399682cd6936a0121e563a80218579291013d4602256612144424251817a308e0488251910732d415d40240c8a31d37a234b09479b0806c9f4b09078a8807ca34b09474b08081ae89004d7d144822c6708159b08a901e6a284d2c516030c4855c244aeb70264609553c6c880aaeb00cb4cd84819c0220569b154838c405592409562018ab184e8d112202caa184c7c91071a00130969215440a0032892ab996010ce832c244aab30242411507d2cc10246811c85d6cca3240218577a910b4242418157a88c92282518178b08eb4266708154b08a84aa6708174b08a04266708154b08a341c204916611541220032892ab996011823490ab3a151290033094941d61010ab388695191758c404d9040954009845490675a9112140240d2a31d650ac0240c8a31d31214605612611d614106055d25119600940240c8a31d320146159cc9221598086159cc522150008614dcc5221574d8021857a291083a4241817a288c0448615192521d645052836e4019cb936c680809ab88a55044031d241a16a9a00130969214f1ba1692ea0321a5b090033094941cb7a852456c401a0da9a00130979214f055b779a43596287266cb00878d142742869100db204a9900c55e903090f1ba09aaee0349a5456c6708138b08a7266ca80878d942a805233eec522258901455e4e3090d452c2518119b08e12aa0240d34b1d75466cb00834d5c6919c205116611515c1d5b0d20232678a84405992419d57424241817a288c44ec670811a308a74ec660811a288814a0032889ab99684a824180fb288c856c6708099b08a8901464ec8119cb44a8251811b308e6a052856c4019cb6c0d245e840094f62844059d241a159900c756c811a0b03ac4609478d248,
  0x10ca15e4c72215ac266708174b08a201867560255a693424013097a214f3424013096a214f1224033094bc1cb95e824180f8a88c34a8013090b214f30090756c2532696284404dd441a17a2844031d241a16b8940240c8a31d343ed2a09478b080836d2a09077a880342e89004d7d14462844051d241a16442c6708159b08a142aeb00cb4cd8465240218577a91085a42418157a88c61013726aa11a1744a82518178b08e85a66708154b08a1008854a86732d13009075e42532a96284404dd441a16a284404592419d60284404592419d40090c25e8682a4f008ca25e4873291610167266a11a1501146159cc922150308614dd4522170308614dd45221685666708174b08a740c40559240956201ccacd30bac67838d592ee0121a5656c0218517a912a36c2418119a88e33a001309792154a4ac24180f8a88c94282418177a88c40a4033094bc1cb3024243d50b51a50188815e4e62a911290405992819d5010ca15e8e8224d838d692ea0121a50120232915bc9afb38d382ea0121a5011c234914b416d82ec670813a30882028cb266a7c4e372ea68004dbc9046584404dca41a15341c0220569b15401242438d4bb60b2018eb266aa44e32028cb262a93ce3bca824180f8a88c81a4013097a214f81a4013096a214f010cc74ec2442ab101069360ab51e51024682dc8a5da563a4681017a204a9094605616611c98a85493ee0321a55c0d5936e0121e5542c2410159b8cc54ae24100dac0ce33ac0220538b15414260328954b996051a2440cf2ae568a85793ea0321a5b00ca13e90921a56ca8241811b288e6d2c2418119a88e9aea67004dbc1046ca82418178a88ea0a0032892b398985ea6708099b08aaa62c980877d942726909308bb180201222551133becd009e644a912b6eb12980248d54ba1750a4033094bc1c95024233d10bd1a5a02023350eb4965136b0b80cb4cdc401242430d4bc1cb00a4443d50b51a700a0032892ab9890122c9d53679c6b102a474d90bad27740d692ea0121a59a62cb00877d142102a46454eba667102a693d105dda59b054546e0321e5ab8c404d9040956102a68364e4dd650126eadd2c89c6b1220032892bb9951290033094941d705536991cb19e2ca82047258695d639b044055ca41a17336e89004f8d144740c405992409547304405a0a41a55049e6a284d2c516730440560a41a5703a64609553c6c8055b0b88cb2be48136b0b00cb4cdc41214604a16611d5201ccb26668556385e66708154b08a12140240d4b31d301282438cab4a0d229820491671a151214605e14611d3038c404d90409549368241811b288e011c2349155c1b7,
  0x989c032097a3150a8a040215671992819d5b2e6023123819d6a2e60231232380c54ed03091440952a3ee0232272014ca46c2449e740954b3e4023227b3e48a284d81804819d2b2ea0231235304404dd441a173410013896929945484405190419d664680218579290e42852852c4019cd4364680815b388a018881424e62a97010ca1524c722171010693a04552ed010ca1518e82257bbe14911476a0405304404dd441a165504404592419d60088e34ec853291018881560e62a57230165468e30912]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78720 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 0, 7, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78721 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 7, 6, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78722 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 0, 7, 6, 3, 0, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (95, 0x8ea30c44b8fc2154010649ae0325b20113678089da2044d9d82276801926b60c96c7030cb582276844154201f53d406a800872a8543cd1620d50000e550a03b66881a9ffc0499600ef25883541fc3954261be0f206a83f06358902eaefe0252520aa71d85538f034986c18d6270cfb9c009494431ac4c0edae801293106358941db38402525e085e89042f444217a2813c7b50bae978591a742c8d480a0a8705055184f1ee42a9bd213c7bb0a39b704f1ef025c7d413c7ba03a57484f1ed81db5ce13c7b7076ce084f1ee025c8da11b033085e9983cf3a81db55e0d46d103099602547601924a40c92ae03099582d16cc14151a0a0aaa030b4c024ea0c0c2d340951e5030b4d82269ec0c2d2e074aea030b4c8178dcc094de20368b20129fe804f60c00a5660052b2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78723 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 0, 7, 6, 3, 0, 4, 1] 2 1 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (5, 0x261975130cba09866604b35f4240634)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78724 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 4, 0, 7, 6, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78725 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 4, 0, 7, 6, 3, 0, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78726 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 4, 0, 7, 6, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78727 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 4, 0, 7, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78728 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 0, 7, 6, 3, 0, 4, 1] 5 21 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (5, 0x280ad614056c0a02b0c500ed827005e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78729 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 4, 0, 7, 6, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78730 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 0, 7, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78731 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 2, 0, 4, 0, 7, 6, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78732 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 2, 0, 4, 0, 7, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78733 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 2, 0, 4, 0, 7, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78734 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 2, 0, 4, 0, 7, 6, 3, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78735 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 2, 0, 4, 0, 7, 6, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78736 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 0, 4, 0, 7, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78737 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 0, 7, 6, 3, 0, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78738 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 3, 0, 4, 0, 7, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (35, 0x111a7a087e3f243f3ca212d199052750812de03f4a6a1f36ea8f768447878723b18d91d4cb50e792ac73c9c839e43c1c24038dd43306c070c353c061a9e038d037e06715583253dd18efc80c38ec45e1a8c2b8e1c17682e0b73d1859a71e2b8f571541ea0aa0b845215ac2916a7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78739 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 3, 0, 4, 0, 7, 6, 3, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (14, 0x9ba2f24dd12f26468712f3e9887e40843f20125636991dc4ac92a0ea48e1bf23b8b491981808a3afc451d7c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78740 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 0, 4, 0, 7, 6, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78741 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 4, 0, 7, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (15, 0x167b150b0dfc457e6102b63951564acca88c08536e80290c6e89665cca3c24250e4b227b1491251eb49d9d2a4eb1eb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78742 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 0, 4, 0, 7, 6, 3, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x392ec49b427d50144c07f479c3f35261f11f18fb77e86c534434c50d9f08910f88eca65401530aae39ef8b10e1acac74f0b4386c571bfc8a4e4bb246d0a332c37af1a39fb8d8a3d877ee233529261a62934d1c64a68e324386c569bfc8a0e4bb326d0a5f3d69b4161b614f3ca6278683835292d1a6292cefc92c77e4973bf24a98565bcb0df6c7645aa3aa2d79afa29cd8a43a698a8939868a1c37a30e9e30c725bba35f41c9a94a00d3154a730d20386f759bfc814e4b77670d65538b6aa1c362b0dfe44e6e40d736851916fa5a4d1cdb86c51e935f41c1a94918d3149268e2bc33b1521855dc8cdbd74586fe5329b670d1310cb7d1f665401432786498db644c5acfa61577e30abc01855df4c2aef860c0a32f937617af608bb4de85ca18a19349e96f8f84b7c7bc5a352f),
      (3, 0x1fd1fe103806474f0ca)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78743 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 4, 0, 7, 6, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78744 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 4, 0, 7, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (62, 0x12fc00c97dffd4937e4249bfbcc2af706157b630abdb9855ed0c2af666157b52f937797af628bb4dde9630374ab4b396f8f88b7c7be5be8fc4a37ad24db3d524df8e926fed4878cba35cd1521e3188d73430d2f5c06979bd1dc39a8d736746b9b3247499123a4b890f18d47b99d23b87051ae6d08c603c45ed8122f6c11147b448a3d9644eebc04b999c25cd1488633a43a40f21d20750e903887481b4366dda14becd0d9b7a852fc2427afca0f53bc571ea88284df427afba0f53b8571ea48284de)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78745 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 4, 0, 7, 6, 3, 0, 4, 1] 7 126 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x971f4ab530515a9826b769e459f897ad9d95d67e25c12e447097236046c0d16a8430b4d21b48ea002d3487167e25616462e0b231803cf3bd17b5968bdaca079e77290f579147a9cb2bdc856262ba9db3f16382feb08dca53b67d2bef5c15c5592ad4efe546e0b05570602ab826ac4dd656263a2a36a3d57f086a75c1d553b61aa5d4cc25cbf40a0aa0546d4726bc3254eb8369af0c64d786421d24cd4de7b81551ba5379ef29bcfa14de7c8155c0e4770e929bcf9d4de7c691d2484d799d23b871135e18e8c603d52e107290f5954612c4a3095d51463128a31754204d8a102674ea3bd249bd8924ded4a0d0bc50685da751de533d2da99e96b4fb6b3a79842d3a8f9c926f614937b4a70d8d9386c681a55770d2abb2630cad37e5b899e97b4c615226bc30533d2f098c29e),
      (96, 0x41ea18b3d7ac57e8784ceea8166a9a7b3285cd9942e8725db94ea738961b600dfe558cb0eb62c36c598565f8e4bb649d4ca7643395b2bae71931c8cc8673530acbdab53c8834acca9d4d0e54766b961b5f825cc300a095763b65c961b6290e9274c6226c6311351855e98b0df84586fe630abcd31322d18bb5fac4cac462ecf031325c90e907259ead72c37e0961bf8d8736403a932a61582610fbcd17eb808be108460d8213013f217eb7e0be0fe80649ad0325b184154221e69374a37aa2f35ee97bebfc90f1900aa8b805545c434a1bebcd7bb0cfb9ba43c64579af7aabf84d4878cb2f35ee433ee6c90f18a5e6bde0556a2034afbabbd22e48e92a247498177a454ba718d5d38c5ae5d66d67e25416469c0b23518282a2414154a1551610aa8b12e1db5567e25a12e3ba),
      (37, 0x89d74937f93c36dad09b4a8c061579b30abccb64dba5b183145f26ee2f5ebeb5e9be92ad2e65be3e02ed37533d7acd9ebd64d69b3c6b4ed135a76e9ab26b8d596c86acb85b0aa855a8d162d2543f68a800213d7a9a19fea83d43269f9daafd0f89835420cf53d4692a1db4540059ea8acd0cfef)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78746 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 4, 0, 7, 6, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78747 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 0, 7, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78748 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 4, 0, 7, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (2, 0x1ba90acdce981)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78749 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 0, 4, 0, 7, 6, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (3, 0x37c1e1dbe0f0ade0782)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78750 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 0, 4, 0, 7, 6, 3, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78751 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 4, 0, 4, 0, 7, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (80, 0x7aa918b951a41ca8d18f99b227ccec5bb24ca5d92d28fcb04e7d365abd9a7bdeca9e4fbb0407d3659bd9a7b9eca9e0f5523372a3473e66c69d92650f8ba317b34f5bd95355eca9def8ba327bea713d9534deca9da0d4fc506a7e300948dc04a45202522301291c00948a81a8d368a3d1e7aa9193951a35de8f58f4cd3379e558bcf2551e514ee7ac66b73294139949f9e38d92f0521c77a83a3994a15cca502e6527d770ead399a79dcca9c0e546ac2ecb768d129a5ccd3cae654de768c6d3b265a5d690aaeae4e375721dba52015d07a7036038573eeb3b995345cca9d2e546ab1a9e028d037ddbc1b44e4036b71cc6f3884935c29b84e01689)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78752 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 4, 0, 4, 0, 7, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78753 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 4, 0, 4, 0, 7, 6, 3, 0, 4, 1] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (73, 0x117d2348be91e45f48e0be4de05ebd892ed375c5b487a068d9315dd060973460854956287a45143da689d3aeb5a76d9ab2e150346ec891f11c0338ce019c0cd0d3a041ea60c45debe1ea98300ce2f806701b434e7907a98110d5d687aa5f98b5890c2aefe2152612f937697af604bb4de23268b281a36417665821dc9630d463a86092a1f6efca1754210a53d4130ccd0989fb842a8770946ed1c240342317846ea1963750ca839b918b738520da7162cd38b82bac8c1152f06a780832539c81a370c0d1bea05249f0145c2806709bff17084c333226199b1313f7bf9215487d300fdcdc2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78754 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 4, 0, 7, 6, 3, 0, 4, 1] 9 78 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78755 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 7, 6, 3, 0, 4, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78756 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 4, 0, 7, 6, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (2, 0x2320b7b180ac3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78757 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 0, 7, 6, 3, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78758 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 5, 4, 0, 7, 6, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78759 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 5, 4, 0, 7, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1968
