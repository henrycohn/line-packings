module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1929

private def images : List Nat := [
  0x9288065e88119d1a314245e4401a0f85db4909077a88033a124004dbd144a3d4245e4401a0d0088ca99ca9a6f03480475e02532a90104892a86836ef0288e808ccade483540283ac45224d802e9a91cb19e6c1500642a44742ed150068224463aeb35c04756025326915c045490673291921f6a09478b080bc1b4909077a880941b6a09077a880bc9f1a09474b080a49f1b09474b08034a0e0205561156ac173b19c34b08071a76600898d142732d0310159204a62480752ca11a13652ce310138204a81af24004d7d144624807566a11a1740a57800cd5d5c43024fa090d2c6ca822ce308159b08a6248074eca11a151014f41a912b6f20088ca19ca4ced0bd1f0911476a0401014f448d12b6960088c748ca4d617b3232a11477a04083a46030944095634a0e020566115420191b09533be8864c80546ce30914201d3609553c6c880af5700cb4cd8412004a424662acf1200454a86732d101048a314684acf12004942c662a8f34004756c253269010485328684aef01152130d4821d6100d2411507d2cc0118e32856ac112100d09110e6de8a9b080726aa11a171008c5190e8da929b135b11c35c0c0a3133b11c35c0c003133a11c35c0c003a06030924095412a4803096819d4122500289671994442d2118157a88c008ce221509b2d4100c8511928d2ce011c6131568225400914219928aace1008a41a4c7d2d00526e6288981802008ce25148832d3010483518a83ad3038c224d9042a971490a040d4611d673080826aa11a5710156440c46524f028462518883ad3658807266a11a151400445e4662a8f0088c3490ab3a15030807266a11a150088a640c8a59d30080454906732912014c1491471a162018a138d4922160104655e48732910104865e8682a4f72676600878d14201882856cc5224f0088645e4c742ab2300eb2662342ab2280ca46e233a690104674eca442ad64d420389441a160104a6468644aef010ce64ec2442ab75a06030924095420154b4582449e7436b030813b388a75533600878d94243ef23080bac08c00af43120d5c92e8d933600835d5c68d94203092419d523a00532d230914436f211811a288e43eea11813a309043e8a11813b30900094c21a15b393264d420389441a1764d35700835de069b135700835de06a454203092419d693575b1a034b880231c054ed030914bbe33a09474b080011c614956821b543e34b09479b08043e36a09479b08092848b3ea0341a5a284893ee0341a56100eb4ea23416992050b36a033965756060309240956008ceb11928552a8d14203092419d643eb2308175c08c122125008fbd186b4dc60309040954,
  0x104664ec883aab1280643e8484aed33802856c45224d0088c3560ab3a6912006856c463a6b0104853e8684aed0104855e46742ad9a636600877d1427100264ec642a919d9c603090409547008cb266aa44e343696118119a88e342ce02053611540184a255c8b323343eca11813ab09043654118178a88e436b2118178a88e936f0308154b88a0120615156921af05ea9991cb19e2c7100682ea244aed9b080546ce309146100674ec2442ab056ed808cb2be48011d032855bc90d01154138d69220d300489360ab51e5011d032856ac90d100d09350eb55651008a43e4cb5227008045468673269010066468243a6b8a88065e88119d38a88064ec8119d570d75b1a056c90064e8a110177a0d00388a140cca22571200455e86732714b08074eca11a15a980474ec2532294b0807566a11a17136f5800cb4cdc4202167258695563726f28308ba1802122ca040d4611d32015664dc24522743ed3500513d584b30807266a11a155080464ec683aa90284624d8883ad51280645e44742ad0180474e82532299d531600877d9424d40474ec2532279d804626a683963adc047266253227b4c0464682429e79d404b2622531e7bc40493ea2429a79a480756ca11a0d7a04aa46e0232678d94243e8401a4d4514293ee401a0dbc902836a4019cb95e06436840094f9204aa3ee02322775933600878d1424484ab3e802322775404b26625322764c04a46e2429e793448a3ee022a270548a140ccb224fb82a9991cb19e2cbc004726a253267008d0229924bad5839349308bb180210113511913d6cea59f24284d81804ab933600878d94274135600879d9421010da40cf2ae5772480856ca11a4d43c4ab46802326743c4aa46e0232677248085eaa11a4d9a48075eaa11a0d85c04726a253267b3a0603092409541490a040d6611d5802ed908cb2be88909b7800cb4d5c4a82ed808cb2be4893502856c4019cb64c80756c811a0bb454243e8401a4da45f7500876c902b45f4500876c902341d6600899d1429c535b11835b8c064d35b11c35c0c0a3e33b09474b0807d14245e4401a0d7c675b09474b0809d5c603090409561008ab522c4ccef100d4429f2bb4b1ac0ceb2e6023123008d0b11d25d52cbc533a11835b8c0008ce25150b31333004895deaa44ada2880646c8119d3a594243e4401a0d4514284ac4019cd84902756c40198bb410274e840198b9514245e04019cd855c645e440094d008cea1190b4d2a71804a4ee25322972575b12036c8c081804756c2532693560e0205661152800d2bd5a243cab0088c35a0aa39330184a259c8a323354880652c8119d162880752c811a13,
  0x2468062ac8119d3546e203092419d49a9820389441a161100c5468675a693100c74ec2552291180eb42a464d2b6008254e90321f7342ae600899d942122145008f959867008685aaa121b3b3a66030904095423a60532d030914142a8028967199203ac6111558224c742a6030924095603a6603090409547008254d903229760086859ca1225560086752ca122138aa8203092419d6880825518e32257980867598a1221515e15700cb4cd84742c60309240954600825468e322573100c7560255a691100aa410665a4f041c60309240954201d564d30bac6734002936e45228f]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77160 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 3, 0, 5, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77161 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 0, 3, 0, 5, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (40, 0x8325f00d8b8c06c5c80ad57501b25b03dc3b011c74c0ed0ce06e9ec0374f5c1ba7b2069abf04f1bf81a6b0019c5e80bd79305ebc882f5e5017af240ad65402e39181740d40d594c09e886035654023a54811d18405c604038d918171c980d594e05d03902e81d810d0fc06c5ca0364b7013bfc807d624018bb200c5d7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77162 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 3, 0, 5, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77163 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 3, 0, 5, 3, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (17, 0x1e76e30ea81a071e01836efae1ae4c80cb2640635e442fedc616f7ff0afc03053df5c0b8e4405d03409b92504dc2a025e15011f24a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77164 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77165 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 3, 0, 5, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (2, 0x41a7b21fcbe9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77166 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 3, 0, 5, 3, 0, 4, 1] 8 254 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (18, 0x46e1d82370ed14ab278a12c4c4cc9d824691b13f1f589993c448c80a251997128cc4891a4544a333625198f12320108dc3bc45c80a2145f6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77167 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 3, 0, 5, 3, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77168 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 3, 0, 3, 0, 5, 3, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77169 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 0, 3, 0, 5, 3, 0, 4, 1] 5 29 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77170 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 0, 3, 0, 5, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77171 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 4, 3, 0, 3, 0, 5, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77172 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 4, 3, 0, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77173 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 4, 3, 0, 3, 0, 5, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77174 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 4, 3, 0, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77175 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 4, 3, 0, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77176 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 4, 3, 0, 3, 0, 5, 3, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77177 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 4, 3, 0, 3, 0, 5, 3, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77178 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 4, 3, 0, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77179 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 3, 0, 5, 3, 0, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77180 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 6, 3, 0, 3, 0, 5, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (20, 0x19a6db8cd361c748e503975bd1c65790cd35e06f804a365d621aaff30d0efa4669b8832199d18e3938c00f285f1a102e033616cccb8b065b05624a22a98df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77181 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 6, 3, 0, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (36, 0x298bcd13f34b0a47b784fcd2928d4b914051dc9f9a564ea7541b2b0a134498c99b63c4bc97f2547ee925214c90dfd247f6cc237b651013c8c7195e23656081be0130c00e148b0adc44840f21b1bf9086afc7fe6f241f5e5201950900f8507fe7183ee3851ece2e8f0dc6860070e3b8560)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77182 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 6, 3, 0, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (71, 0x191207ce195f064481b3865611c32b04c08ea670c96f3864b71811d1ce1939c6f88fe37c47f9ba2e80dd17426e8b9f36e3341b719a4d98cde6cc6702dda921a98cf8d4c67a6a633a35319c96784c8d6b08c6a633802ea371a98cf0d4c67660480934a4e8181201cd1ede200c6e233a39f19bd6f8018dc664484632e59f1912108c6c7be59e1383023db969d95c0baa406047ac317a838175484c08f5e6175e73023d497dd088bd421856e66a2ebac815b99e4b8ea185bb5192b7336169db44adccf45a76d22cf0989616080aac0d45751362b7335955c0f4a83b66541db2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77183 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 6, 3, 0, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (37, 0x70c8a63ec4809b319e8d4c6942371da11b8ee0418e28f99a0010638c11b8db08dc6dc46e3722371b80831a88418d38d4c59c2370e311b8731ead8e4e18eee7bd0663de8339eab12cf3baaa78a5583cee7e1e29504c0a0e87575073bf5a21d92f54c0a0d87575063a71bf1ce6a48e59c6c713d31)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77184 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 6, 3, 0, 3, 0, 5, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x3de832a8023013e12640dd46906ea3519d21793cec2c00c6b02b732f277d8a8adccb29cf70400633382b5fe537a8dc03634a01b1c380d8d0806c6960362ce01b16782b55d135a0d299e13201b1a22631c69318cf498c71f4c633ca5cd4912e6a4e494f5a07b8700d95dcc929e6296f42d4afb69a5108b41ba8b40dd458491569248f0c01ba8b60dd45948b9bca4fd7952455a6923c3148b9d68338bcc17af1e9007fa47ea8382f5e400ba1448ecbd5476590a361eed190cea8bc6874531bf22f1b0914c6fa05d0a602e85222484510db3a886d99819a41d0d95ea11192ac87f7f643fbfda1b6764018cbc00c65d42a918a1162940ba8c236579d422c558def48d08b148334db819a6c40d9758107ebae82d4e5408493a003aa0fe0e2a7ed4cd3f6a729fb52e4018c7e00c63e),
      (3, 0x418e3420c69e1062d3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77185 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 3, 0, 3, 0, 5, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77186 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 6, 3, 0, 3, 0, 5, 3, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (61, 0x1371e35eaa3bab55d5d43bf94bc4e265dea49aa78501751dfcb910b65c21e52e16fe1708798b85bf9572fcfadd7c9d58bf30ac5f9f5b6fdfa877efd56af72b5780d55abd9ad3e1acb3c26eae567e59fc0681754755cacf6b277a158aa8fac5547556ae7eb0613757a27c2b1589558acfcad576656abd9ab55cfd5cac4aad57b902ea8fab1588958acf6ab5757552713047c78d53bf94a8d47753e0a6a9b82414a829ea5414d526dfca936fe1498798a4c3ca51c77f1ef524d44216ca1e140)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77187 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 6, 3, 0, 3, 0, 5, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (32, 0x65a38f32d1c6595b17c1d50a164b8ebb2354ad8f1ce4c449576224c3311261d8d8dcec58702572c38311281435c738a9dfcc0cb1ce30d61c185bf98be4a054c638ca631c7983b17cc08e7247ea95afdc75c0ba142be495746438122f1b9d7c930ebe4986)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77188 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 6, 3, 0, 3, 0, 5, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77189 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 3, 0, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77190 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 3, 0, 3, 0, 5, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (44, 0x42a919b77e1cc0ba8c43657ba6e3bfe0def485b6b5e6334db919a6c48d975fdb4ede282df256ca82e3631be9ae9b7ad63e2319a76a1ad583da77d2cd570fd6a7c12b3dc7ec41a8b220d45b19a6bb9615749a77d28d2db8c68fc1121b53903f966420d457682749b3dc825118bd686d3e1671e0d0cd3b846007a8cdbbe919a6e18c86678669b26cc836b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77191 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 6, 3, 0, 3, 0, 5, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (78, 0x6c67a0363476ca4383e12291d5ccc2f7f8087b6334bab9981d2edd6f6c66601b19c00d8d0c06c6720363454c633826319b90aa464f5d8a502ea318d95e0debb14637bd257aed778def481ebb392f4f70879bb660d97871e5b754f1f82576f87ebc3db31dfed94365d3d416ceebb9dc41dbe1f803633b01b1a3365415dd8be50d9507c76377cb5d1fd052aff020d479757338bade02041a8d4eae67074bb7508351a1ae9b18e8db296b1ef3b58f7a4d6ac22e6293b72add539fac79c778605855d173149bb956dedc9d62ee3bc25710e44b88767dc4390ae21d9e1801e938415c060078ee005596f845626b5225bc16ecc2e13f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77192 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 6, 3, 0, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77193 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 3, 0, 3, 0, 5, 3, 0, 4, 1] 7 94 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (32, 0x802d6d0cd39f602d63cfef1fb7ea5788cd346a02d63acde3b311b87008dc38452ac9cff276c802d6dbf2c919f93b3eff19717f7904bee4d2dfa95e4fcb2ad7e4ed83ee63859bc806334e9727e5a59e76e79f53224334e9c7d4cb8be648249f9698f99239)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77194 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 3, 0, 5, 3, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77195 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77196 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 3, 0, 3, 0, 5, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (34, 0x214c9e1189d5c8531774514d4614c9bd0a64dd8bf86243f1c9e2c9b291597898a29a544f175a259e8b1175bb8869c6c3f181a1f8c0b0fc7288741b1c37c3aa0bc5d50c53cc85a2f3c29938213c80509e4018422fac1c79560bc9c706d3d582f26e413371e062f47028406)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77197 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 3, 0, 3, 0, 5, 3, 0, 4, 1] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (7, 0x42993c636e1d30a64ef82f278c1793be34c7d719c6bd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77198 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 7, 3, 0, 3, 0, 5, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (3, 0x4746efe21a6e11c64a8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77199 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 6, 7, 3, 0, 3, 0, 5, 3, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1929
