module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0555

private def images : List Nat := [
  0x54a2023069718402490a89ded041e02286961848680d05cdc48180b7119348c4a618044cdd04484e3022c22e4e130c08288934582011f25204d400d05cdc4141040197373010328482be4c149460113163853710064c58a03262338ab8200c708d02ae4804d82338ab82011988cc2adc833982012715206e82d33019a53a58f8c8025146972e33019a503224548677a14014648695e754d80238698194204d84825c78204e3024c22d10138c09308b011461222f93450418047c94c90811511c961e6e130c08288914a0401969731519808c1a5c67404c3024a2256d80d33011c70384c3020a2240414d8682dc99adc34c40461c0f8808a1a58602dc34c40461c80818485cdcc20146121b383880918486ae0e20146121ed941af51e330112300906011f153004620469add0935477c40448c0d51df101123009460122963880620469add0001e0228696180058d2f011875098023933819235be33011871290401a7173004328486be51301c2440ad928c0828482be4c1010e340ab9b1934c1c4508060188812a2f93480609523be08121c401a3262804888cc5cdc850a2023133719d3130c08a48b58da98cc0471dc6608048c948409a034173710ce410029c54c6488e3022a121d2130c08a48b440ca1026e2324a8808c1a5c6509860113374004331d058d33740c81026c22804608ce5ce0801982011f052002400ce5c5840090c228f193804620465cdd0008ca2313193c04518486ce0e009040197173002518044c58e012061217373002710064c58a60262338ab82000608ce2ae0800222330ab7208062a1219de8012623396d820807299219e28011c23416d921d3320408b08a1416033933610ce608048c948838c81026c2292372e71019a512a0401a6973048710069c58a48dcb8cc06694027288c49e32601c4548678a1e74b67100945139060127153006608048bd480384c3022922c074b5f100945038c81022c228006115019de80094e230e99c080541cc38d32008cc239699c4805399338d3012904019b383848810065cdcc64c8e3022a120d0708044cd8a121460123363804918486ae0e7404c3026922c0a8808c1a5c6019c20113162802618044add0,
  0x3bd4d9c002414045325138d2e84de022869618f1535f200905700503224d2ac6f6263301965049e4540676a1b251df1011235cdc34c40461e3360d2f01147045834bc0451da78c9ea2004858d338b880335402424c48cef58d2d9c08033c12608ce2ae08600938a5e71adc024d8989c6b034c81022e228105008c1a5c63b60f92840225420458474d273be498b04022c699be2c3008a1ae698b8c0230698be4c3008a0120c93ce34aced945ea100891ae714b8c0230117915219da89080f5119149e2e034c2549051a62b9b8803346f9262c200cb1c64b4b8803357070d3301187644c400a6e42950110067498974cc4009b0429d0310026c90a69df092880120d3608048bd48638c400a70429501100674d8903a6a230678a2420458472d279b44e3020a225e78b64a20048149460122963a0d320409b88a54044019b37260d138c09288993e202286961a6e60d310114701051619d35a5d360d3101147039834c40451c808a99219de8001834bc0451d8a9808e1a6061200d819d359402238cc8a66b201ea84c676a1a7945ea1008969e0f928402266a6008e1a606629c02406991804131487c66748e6f8b0c0229e79262c1008b48e2f930c0229d3130c08288912011511d361e0e130c0928897ca202286961a0b70d33011871400f4119251e2e130c092889030861221372c101288874da7001e4540676a06b72633011871adc98c80461dc6410029c54c9308e3022a1204034910595af100d2839255b412888cc2adc83a58f8cc025147172d33019a534900129f16106972e71019a5549802386981a4603d026454530092839235b5e76c64a100891390601270531e34c24c3008a34100129f2611e34ca2c3008a01db17a840224076be0a10089141c40193362a277a66c1008b0184c229f19a6234be4c3008a48d719b8c02300a6008e1a60601de98b04022c08138c08b08b00d2f8b0c022a4203606725657b5478cc0448c023288c9a62f]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22200 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 2, 0, 1, 4, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22201 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 4, 2, 0, 1, 4, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22202 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 4, 2, 0, 1, 4, 4, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22203 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 4, 2, 0, 1, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22204 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 2, 0, 1, 4, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22205 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 2, 0, 1, 4, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22206 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 1, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22207 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 5, 2, 0, 1, 4, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22208 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 2, 0, 1, 4, 4, 1] 4 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22209 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 5, 5, 2, 0, 1, 4, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22210 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 5, 2, 0, 1, 4, 4, 1] 4 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22211 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 5, 2, 0, 1, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22212 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 2, 0, 1, 4, 4, 1] 7 94 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22213 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 4, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22214 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 4, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22215 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 1, 4, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22216 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 1, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22217 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 1, 4, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22218 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 4, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22219 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22220 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 4, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22221 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22222 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22223 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22224 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 0, 0, 5, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22225 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22226 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 0, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22227 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 5, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22228 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 3, 0, 0, 1, 0, 0, 0, 0, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (62, 0x801741002e91b0f9a4404446c3e702c54f058a6e382848705098e0eb71c1d6c432bcc8059f900fbb1725363f535c783d98e14811c28fa3a148c742930e102b1b0fa43481ac52b3c0c9c601805242e819052b3b8b1e481505be2a0b705416d8a56791382cc24c7904992108f28a10e5321ec5e83987a06ea550cc91c12add4208748411990abac816a92c2aeb384a39b080ba60eba88195d702d0df0415c40759cc0b99a81733702e66805ccd805a1a007451)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22229 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 3, 0, 0, 1, 0, 0, 0, 0, 5, 4, 1] 7 126 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (92, 0x4734007b78e92714f02da223bd272621f29223e5a447ca488f6874520ce51d21ca32d4733f629ba851af1d02da5445b444621f2cd2dbca263dd432906678f7509760a0a3a409470a8067ed00d001f822d3f040e5908d0c20cc9f40d221855a3f0de4f6f238c9c5e3dbc887b7920f2b351de06d310f98745200e8a3e1ca3c23947be7440a8e51ba9ca3fc38d384327174dd7501bae9f36acd06aa4dcc43e89a5b8734b70c696e14cf1f319e3e1324a68621f5c6c3e78d87d02a0a043828507075c184a191c29083a1488708168d87d32f637c5ccbf03d8bd96cbdc0956d45929e8ac5e8032bad2a14de52cc380b99994731427018c3851fc9988a92c2782584f64b09dc9388491f0ed)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22230 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 1, 0, 0, 0, 0, 5, 4, 1] 5 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (21, 0x1f830e3e81aaac0351541112985ca54053aa6463d48b5d28f1094f2d0ea10a493cb432732924de484992b340b91b01723802e46a95c2752f84a257095)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22231 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 1, 0, 0, 0, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22232 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 0, 1, 0, 0, 0, 0, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x5d8cacf3a3c4d54a3b2e8fd1e1044362174784010d885a1b107cf117b9dc4c9bb19af1b1094ea67f57af3f3a629f73b4426aa52c6c42c390224718344e10cb1c2196b7c2516e81b2da477984784309ad36bce2abb19c5763392ec6546c4b84d896a9af38b35e7086a3f30c11895a8fcbb4814c690290d205286c414348146608be4bd7a05a29e2af5e7f611e12bb19459f22a33e45266577ac23c2976329b2e8f865d1fc3620f5822f882dd2005ba900b44b97632bb268ea35527ec6882c784008d88596282f2b983d584785aec6525cc1e2b983cc6c41e3045f05999d6b333c1666772cccea5999deb333857a8ddaf915d5ea372bb194172ab6abf1ea5be29aafc7a03d8c8ad0256598816b310296388babf12e),
      (30, 0x705d10e0ba31c201cf8811d76339aec65879d1e06aa50df0ff33e201a7bdc4ef11881974798f07dc1b10963620a5e22f7af5e7b5ebcf81070bd7af3caf5e7a5ebcfabb19559f22833e45167c89e0ca914195233d6ba5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22233 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 4, 0, 0, 1, 0, 0, 0, 0, 5, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x964112d48215a90423481d069039cd2072c6c412bfdb9f82a528ff6e85fedcec1528c7fb7372b87565166041528b93d846cba3ec6c41d4906401b10480b151648324490644920c8b24191a48323c8c06e1c290c3a147c705da4847d91c205e3a1479f10b6c7e7831d08831d1fd46c424c747f41b104f1ac55e358ac46314b87d29311210c20e714582ac87d2951121061f4a44529030821d11374261f4a102dccd889084c505de1f4a002d0b702e67205cce21b9d8c2b41f84e83907c62c3d8c502c5ac812f940b45d204be5c097c91b10ad0261360a94540984c8130963620e539958a732b00f6312b338fd42558c00ab67f9fa0ff3f29fe7e9bfcfce7f9f98fc16a55f90d2bf21857e42afbc3ed5f89dabf139),
      (48, 0xa0b3833f66fe7ece00d88231c290af88f04705d98e102e7c46e6f88939f10adc7e7829ed3213abaad974790d88481b104cff6e55fedccbfdb9a7fb72eff6e51fedcb4ae1d49cbc2cf58f8c195253d6ba765d1f46aa51a6e19e8d88571b1077160e41c613f38c27d7086d3350271b4a8ac1528998418f33a459b48f5cc20c66bd21b3082b9974824be7d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22234 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 4, 0, 0, 1, 0, 0, 0, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22235 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 1, 0, 0, 0, 0, 5, 4, 1] 7 94 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0xb5a5036d935504ddedad279ac520c82773ab640b56c833ad9068128e02b147aa363f405bbfd5b20259347456c80a311021571f82d693d2797184f2e2e9e5c593cb8aa79714812edb025db0c4407ad0aea599c97692b1966267d885f8aa8c176601cec833659066eb20ce16419b6c8337d88622b10c4962188ec4310d4855ca91e3b526b92a2336d86456afcc1d523c6aa4d70d4466faecc1d58a416b641fd54621ad9081526b7eaa311d628f4ab903e622102a4790535ae8a88cdd4d6b929ad70d35ae6aa8c454d6b7cc441fd4855ea69e494d3c82a2336534f1da69e354f0b469a2b153455ea68ab94a03c294078d280f2a501e749183d76333bc460a608c18b7c5296f8a3adf1495be29146002a8a017d0b0ea),
      (12, 0xb20ce96419d6c833b588627b10c516218a6c431558862bb10c596217d6c42fb5885f7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22236 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 0, 0, 5, 4, 1] 5 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x2ea0825cf0f11f86f170077aaa303dbf093)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22237 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 0, 0, 0, 5, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0xca9e07804a2300939e0126ac3a43cee264b26bbee3c8ffc2b1478562930ac52e158a6c2b14f8049d1c811438c1a370865ce10cbdbe1293740da6d23b39041c5b12de5f522bbea4597d48d5b12e1b625ab65cdfd874875a40a6b481496902978f3471a40a3e305f15ebd04be758d7af40629d3bbea464cf91559f229832c4dc44d9b7d48d19737ab2e6fdc024d38748870abc66157e705a2217d48df0abc6e157e8c2afcd804a1f009393141755cc1ed83410efa919ae60f25cc1e98049a2fc9102ccced5999e6b333c5666762cccf25999c4bd46f17c8af2f51babea462b955b95f8f5abf1e757e3d2afc79af61642cc40d598818b1c4615f897de4106bc8211790426f2082de4107bc81db79042ee78795d8029),
      (96, 0xbea4557d48c19737c32e701da87f1b50f836a1fcece080c3a439b38207621e9e01267d7801d8748833ad75e75ae9bea4537d48bf3ad72e75ae2ceb5cf87486f3ad70601266c3a43f9d3c9f3a792e74f21ce9e379d3c7b3a78fe74f1cbd85a59d158f3a2afe7455dd60eebac1ddf583bb6ad2b5bea44bab4afb4cc7cdf522765cdffa663eafa913675ae3d40121a8023b50047e75aecd331f79d6bab44cdee9123cd1337da0016f4002ee8005ccaaab39d3c9b3c72d674f23ce8ac2382e74705cf0e1004bea45b7d48e726b7ae4d746c9ae8b87486b3643863c900c79a3b9817bb0ac07615879c2b0f185603f0ac3e61587abea46d8560430ac3ee1587bc2b0238562030ac3f5f5238c2b0258562070ac3fe5cd54),
      (20, 0xd60df1ac1beb5837eeb06fcd60df3ac1bef743566e86afdd0d5bba1abb182f82f5e845ebd07ab828afa9145f522ed5c157ab82df713676da911)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22238 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 5, 1, 0, 1, 0, 0, 0, 0, 5, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (91, 0x1cd5d5f9abac63cd1b1c175638407f9abb0f35762c9ae01935c079abaff35760c791fd8f346b0ac17e1582ec2b0658560c30ac18e15833c2b06d8560d30ac1ae15837ca9e038049c300932bb8983e51c318f23f7909ac721357e32bcbc84d5b8caf3601271720430e309f1c21b47141679a8136da47a32081acc20c86bd2213082bd9738132e6fbe0b280d481e5a903c3481cf6903998f3465a40e53fdba0e1b194ff6e7386c674ae1d6e0b2840cb13b86c66b2e6fae0b2838049930abd202d117c2af47855e9700937b141748130a183410a04c27c0984ec024c69ccacd399596fb24d599c8ab3390d667223fcfd17f9f92ff3f3656ad4abf21957e42dbdc7ddf787d2bf13a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22239 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 1, 0, 1, 0, 0, 0, 0, 5, 4, 1] 6 47 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (73, 0x6b0708d60e15ac1c2f58384f8c6b2dd0d69e31acf7435aee86b6dd0d6fb50f1b6a1e3ec43b37fb724ff6e43570506ae0b3d5c14fb6a44b6d489b2e70065cdedb50faf6a1f66ce07dd9c0fde106f70093175172eea2e5bd45caba8b94f5172cea2e51804987a671af4ce38e99c9bd338b7a6715f7c120e98999d31347ba373f746e3d5a565ab4aef6d494f69978ea2e5fd45cafb01dff603beec077bd601c3ac036f51722ea2e47d45c87a8b9075171fd000bda0017f2aaac74ce3ee99c95d33957a626cf44026e8804fd10097a201273f0e3)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0555
