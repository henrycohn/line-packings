module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0760

private def images : List Nat := [
  0xa2a4261010419c274284019336284e9d0803262c50a15710064cd8a0397511a056c9009aea2338ad82048848c023e8a60912518048d18e0118a3090fa4a0c22813a3902340524408032eae608062510a83993008c861150951e683a44009b4428ceac08013648509d0a10065cd8914910200cdab962849c40197562650719b44100250912810066d5cb921427d604019b222811a310233a88509f281006688043511263a0bac1c66c9040094050a8e2311289c0674080136485020e336482004a02a4261010419c2301cd850899ae8c8c80451de81524f8008a3b5029522c12147710132381462a06121c48028c548c240a48a80d06adc43080874244551b2121503028c2381233c48a34b1508c07225022ead91a0e408156114230190750899ae00112ae3214c9d00434942639106880881a44551f2aad8683869200509540672d2c20a90980ce5a584891809514e30915010d25098e440134c48ca0cef55402240ce4299330044ac1c85326030a0c2390bace557c00451da81088053e4833291049f0011476a052121460123463a346480451de814d8ea008a3c502a99d02004d92151a3e40228ed408cc7504024e2a41a50a00486bd4449180acdca11a02922a0341ed590c89500253e2c2248c04e8e508d0241d401a4b6a04871a8201213629954c88e80d6604186a080474948740d20090da289041a40129f46126a609c40510684ccc71002ac10aa0948200d2839933398201234520c2021b2a1151788c0836552392b65232011477a051a4d82428ee201cc9d00451e2814d91a008a3bd0214113019cdaac8683a40121b4511ca60a04051069315413880920d089140a4988119cc010d4509d044a2450254620467380433142849148a982a4904019ef42855940803362a60ab2410067bd0a15250200cd8090a30092a31d03398201274521d46480451e281418ea008a3cd0214255019cd5a48e101103488aa3624502746204674c8a0558e408d06d56e34a0349012008903390a6544e84c0662ea92540224dc64299104a8d309117957001892409cc5505484c067356920a93780cc5c524151d10198b9a49050a860111263a602198a13a08a02b0491d358cec900c4409507328c33a0400ab24298252080352507455413080920cea880869a04549ef121523028c24013aa48e8ac6765440438d022a4d98044a38c85323501890409cc54a4403102519d48c4043514263912,
  0xf0124a40a8c341c4030c24524a84c80618487d15001a04409537328c202a98ccce58c89882b3628467008e34942ab51022660ab1ca11a0c202497504a89c025120674d2cab08092634129e7546a261012419cc33a820127152248129f0a008c3999371002ac10a5101064aa243cf04094fac80461d44041f2a890d380ce24102a315223260a454e3090474c1462a06120024128e3494c891520468c408ce011869285472208a284f9408033614719b24100250804438d05524d4ba74011878a84061229acd4f38cc0112757214c880c282eae449a54ce34011877a849a4640230ef50846041a8911d5598404361222a8f0205269a0aa3ca030a4b74114694061416eaa24d281844ca9158cef9b135011c35c0d353051a208033c403128a641c998954618048cd2e8204a7ca80230e692280129f1610556c40672e6920a0d980ce5d524a900c4c1c254ce08552c239633cc0aa3cc244e256d50253e1201187900c4a204e62a2265266012295b813aa58472c6788954998047c52c12a51300957a580849a61228f2aea0312481398a8cc04351427410d6c0ce5caa0224740188812a0e64dc403133a095139a50a10026bd0a63935012035c8d372680230f1508ce830402566a4360672eb301123321f4009519b08e3410400ab2530d0ab8402266c5008c4ca0e38d7412a8c300934ba0c20249740d458e069208013e8a61a15910026bd0a611c09515030900349ea121a58d0047310254cf1a19d5608049c5486100a8d24243ce284aa40196973050acc8032d2e60aad980d05a5c4149b501a0b4b89072680230f350aa40412c71a4b18215688d2595e87a04a8ca80230f3201516504879c12a34c243cab81993a08048bd48349b40090f8a893010558198a43c12ab4c243cab80954998048a58e9900a8d18243cf3201c9654d058e8460251538c240912540c0a308e0118a818547a24c9a6a02386b818047024c540c2408062564873151a4533011835b8c02299240a8e3400241a8a241cc9cc8c0522a718488cd35011835b8c03424d509d4414114cc0460d6e31991a08047c948341b20090fa28824364034175710ce9b0402468a4360e352482004a12250200cbab98685504009f2530067c9424163460804351125ba0d74d34011878a84254d860113574228509f4910066b65033e882004a742a6610124094c201c99d4d058dc68488013688500907094c3ce88]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30400 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 6, 6, 2, 0, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30401 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 6, 2, 0, 3, 0, 5, 2, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30402 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 8, 6, 2, 0, 3, 0, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x2b40d515a05b4aa4dda527c6d2836d5941b71c9c5c984e2e3f26b886114e238870cec167764251727125f3348271404786770b3ce584198508a70ec43867508331f904e29c24e2e21066491fb2c50fd7c9020cc563c32e2122d6b8ba04b002b2e60d7c6f1740968b5402874a1d23a50e71d28720e150f470a87e2d5009122d6c089f6e002b2ea0d7c6e1b3f2d0d11bc064642e32320a00acb88c140a05d02422d50290f0fea0787f4c3c3fa42a20e51510720a8838c525a1e292d0e03954a89894bc403e7807286d122cbc889f66802b2f6201f220f0fd20787e8c3c3f441d5d130db8df835f35c31165416729a0aa5bd849c57c20cafa10658a022cec829a7b002b3020a69eb0534eb83925b008b3b60a82ce00acc1035f38415057c083fc303943701164bc04c4aa015986),
      (93, 0x8d62592f1e54978f29c74a1d03a50e61c2a1f1694e04baa8805a53972eaa1f1694e25146fa68a37d2451be8a21499910a4d088526743a06d9610c4cb0860c8429e64214f296133b5046dba81378f3f419c135c4601af8940d7ba23e47411ee1928a4f892506d0d1233161e20bf89ae21a0d7ca93bc80d059dd8ce905fa497cce06be671ce4070d4f394153f0b0943c9041959c2a96fa1271750832bf041962c7ebe4a702e4e379c50035f334db0cee6a79cb349482199649420cb043f5b0832155a8c8c73c5d0246304ff017409218948b0a0db54506dc60833080c13fdc5d024410663d30a96e8c8c738bc794c3231eb1d28728c14024609fde5d543f2d29cb178f290baa87a5a53872d29c81610c1caa4bf255267827171f135c4588a711e453877)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30403 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 8, 6, 2, 0, 3, 0, 5, 2, 1] 2 1 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x5fa9332fd49b17ea4dac23d7e611ec9308f618bc95dcc027a12f25741792b817ea4c88140234fae8aa08cb65028de48243ad40a29c27d74449ae306bd75b95ebadc2edf07171131eb888833dc5102d89bf4a4f95050704228382e27d74513eba204d71685ab94ca923a8cd4e5309f5d1324be6bad5c6fd6716546a729a0a97e1ac6072020b576153ffd0943cc8416ba95c978612717b082d7c0416c2020b600105ad6569069178ba39566888245aff502e46aa5648d44ce28a267135324e4a915e2d48af18a4578e522bc6a915e3c5aa02aa03d06501e82a80f411448beaa245f45122f981cb2d0525b28292d9514968201caa400e50d2a03a89501d44280ea1c08b3789f5d124eac8726982a134c14e994dbe4ba27f1792bbcbc95e09449e64913e6a489e79202cbc8e0282),
      (20, 0x62a42525cec4cbc7b5e5e3db02f1ed9178f6b874a29e5e3da92f1ece978f698bc7b383a514e1d28a6afd499d7ea4e8bf52755fa9342fd49ed7ea4f85e3d8c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30404 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 8, 6, 2, 0, 3, 0, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x9182bfc8c162e4051011f4bab22a499c71c6b6345fbb1a403f283901054bdf23104aefe59d17f2cecb8cbf71c65a26ec4a2a8b32ac4597b7a2b0810ec4a2987422042d50ae26f5891181cd87421f141c7f5d894510d71ba85aa164222c9e0f08a70485c328390040d3c7200f8ecfe59cf7e0a7e3e84881f02d0af516c47a8b693d45b45ee2ee4f717717b8bb7bdc7349ee39a2f71ccf7a8d32bcc4495dc3ad4f162f67721e6bb10ca1a853e4d74954752309b6a09a5d0f186d7495373b208b9d1425ca4df4e326596a14f9b5d2571c04178d7493c6f40e536a09a9b8424ad881b96d4141b620609a853f6d7495b6ba49db3a09419d04a6d429f967412934d25f9a69338d3498c66b7be33a09459d04a8d167b7674137b3a09c19adeea5072082838fb32c10ed900ffcc60590),
      (96, 0xa4164a58134d69ca2794e514baf9e2353944682a5edd4e514ca7288dd3943a53eb7c15c46014fadeed68f6d13eb7ec9f5bedac3593559ce3aace71b56738cac2878d6143c2b0a1df5652f4ab2979d594bc97ae98f56758228381aaf5d316a9170a50702f5eba6354a3794a0e064bd74c4a8bac8941c0e29ca3454e51eca6a11ed1d29c13eb7e29f5bf0a524f75294a22907eb1474d994fadf243a11093eb7c74486f3a09f80509276e8274473f42299e2bc5a7d6fd53eb7d89a61194d308f269847534c238153f574d31388416bae6ae04f3b5bb69ab8134d5c09272d7853642189ab678cd5b62e52c221356cef94b0874d5b62a52c225356ced9ab6c44a584457ad70abb7ae35dbd714cc1ae24eb55f30439397acd3cb4c5665455cb27654a93b3034a5843e4eca8f2557b6),
      (92, 0xc0a3c0a7d6f893eb7bf676ac04fadfa59daaee6b0da49f5be79ac368af5d32976f7977f8d57bfc6accd61b4ca0e07e50705781a366df21bec20b5952966e993ad544d5c0ae52cdd0bd6e0a412653a08c7c6f4a01a824274a3a8e82f5d32576f79d797f4abcbfa5de91f34a0e08650705d0a97b9de5fd2420b57a153f4ebcbfa40416bb0786431482f78b0278f2edef3eef17796046d2283827054bddaeb0910105abc082d6b8f0c85ed26437676ac1b3b55e43a110576f799548b8687421f941c12aced57d728c6a5dbde85b237ee090b8850704c81a367dc604d820b593034f19b5c6440416ade82beb16f76155dbde6db237f6090d9a50705081a78b5ae321c20b56d6942b6b3b55fd9daaea1d0f82bb7bcab2c6781421b58a0e08f626e9d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30405 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 8, 6, 2, 0, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x43a06cec2077c20cae1275aa9d7b90c990a85464634b3586ce1827dceb635035501ac506da52836e0841987c7863eba97e4c2836dc0419844a10be0506db28d1acde98e1734c70b7a637d3cb3344e95fd0b12e3200d7c63c3c007949f11c9c5c764e2e3ad12409114e26b4090b5a0485906bdfbe7e3620a0da000d7bf4ce4674141b3de9ca34f4e51f1a6a1208c13e8f350250506d99cc1c1e660e13f306ff1966323cb319120923b44c4a658c2501cac0c8d121cb0fd089b92865fa41327cfd08b322419c26252ec78fc763094029ca29f8a65d7c3c007625c6801af96b87800dc23c46c0d4fe014d3b41065630a9f83d3947ca9a84763231b41918d34d6171864633b3585ed1827dd0c13e92ff19997f8cd39ac2e460e10c8a0db5c506dca2836ce141b6ec20cc42106620),
      (5, 0x7e83229ac36a035ee16ff1ab6506d09)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30406 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 8, 6, 2, 0, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30407 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 8, 6, 2, 0, 3, 0, 5, 2, 1] 4 10 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (85, 0x1c56881122e33c9d7b4020cc5a8d62581918e86f1f7ac6463dc4d710f1828050c13fc6ff025bc68a7e3127d4149f1bca0db5a506dc91918fa8c8c7b64eab56305015d7abc7ebd5e3420cc44874102e2b44004199087864fc642cda4ba36aca587ea52c3f1356a68122f02cd5a99a52c3fabd6ba5ddbcb46d07b1f868057275de593af66c9d7b3b803afbb2176d72937db50a82da85402d74944de3f08ef9f8952e9e6cd42a0e6a150ab5d250f76ebd6d42a06de3ef2b50a8536cd242d3496c69a4bb34d26536cd3aece8255ddbcab6e135bf6cd3d65071ef283903ed07b17683d8db21ccd559a1c38083a064643032320b00acb80c140a6ff02422d502814964d2acc19652c3f72961f9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30408 : ∃ w, groupOk (mkPar 11 4) tab11 300 [8, 6, 2, 0, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30409 : ∃ w, groupOk (mkPar 11 4) tab11 300 [9, 6, 2, 0, 3, 0, 5, 2, 1] 9 511 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (40, 0x8d17c0fd15fffe8afb5f458b2fb35fd7d166f7b64edfe65a41f92a54fc95317e2d143ee571cf6c5737ad5cb5c68071e98156f32d1ecbd667baeb6b7e431ecf1240b7892047c49031e24817f0943d771203bbe9011dc480ded8fe076162b7aec3f9d56ba6e99592f40a8c7a0544fcf590be6a4c372a093f908133af8688)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30410 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 2, 0, 3, 0, 5, 2, 1] 10 142 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30411 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 5, 2, 1] 7 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30412 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30413 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 0, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30414 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 2, 3, 0, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30415 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 3, 0, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30416 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 2, 3, 0, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30417 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 2, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30418 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 2, 3, 0, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30419 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 3, 0, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30420 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 2, 3, 0, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30421 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 3, 0, 5, 2, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30422 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 2, 3, 0, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30423 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 2, 3, 0, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30424 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 2, 3, 0, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30425 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 2, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30426 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 2, 3, 0, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30427 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 3, 0, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30428 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30429 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 3, 0, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x7f44d27f42693f8134b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30430 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 0, 5, 2, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30431 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 3, 3, 0, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30432 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 3, 3, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30433 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 3, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30434 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 0, 3, 3, 0, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30435 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 3, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30436 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 3, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30437 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 3, 3, 0, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30438 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 3, 0, 5, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30439 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 3, 0, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0760
