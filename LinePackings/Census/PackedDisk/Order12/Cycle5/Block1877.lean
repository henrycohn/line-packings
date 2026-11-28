module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1877

private def images : List Nat := [
  0x9c68a110176a0ce8d94243e8401a4d7d14245e4401a0d656ca110117a0d26468a11017920ce01193b09553c5e8008d0a91d25dd2c4467660947ab880855c645e440094d008ce99190b552a81804756c25326964e8a110177a0d0900d47dda2444aba314245e4401a0f65a34500877c90271ab6600899c54243c4ab46802326733a124004dbd14464ece310158204a201c95ca1538db73500474a02532e920209ab1cb19e7674ed0310156a04a85cce9aea0231231015179916995b4a3d4245e4401a0d0088ca99ca9a6f03480475e02532a90104892a86836ef0288e808ccade48150068224463aeb35c04756025326915c04549067329104cc2259d042994048ce22050b315481ab6708099b08aa2236609479b880a29f7900876c10253237a00877c902a3237500877c902b3234500877c902a49f6509078b080b5233609474b880bc97571a034b080942f43100d7a04a652ce310138204a71ab78004b6c90441a179004d7d144624807566a11a1781af24004d7d14440a57800cd5d5c461a37a00897c9426248074eca11a1571a76600898d14210111a114f3cecc1014fb19112b692732d0310159204a0088ca19ca4ced040a55810175b8cc3024fa284d2c5169d935711835c0c01014f448d12b6960088c748ca4d61781ad3708154b08a64c80546ce309141200454a86732d10088e820cc5de54201d3609553c6c820191b09533be8870ab3b00cb4c58480af5700cb4cd84b09d3a00cb4c58470a15b00cb4cd8440a96518128b08e34004756c25326901048a314684acfb30807266a11a150091032892ab99601196328549b910100d09110e6de8a0118e32856ac112232ca04dd4408d081a55708174b08ab0914518128b08e019d4220568b1525008cb184e8d11201a0e220569b154ab137811c35c8c0b40ce9aea0231230008e808cc5d648008d022152ab996100d2411507d2cc83ad2310156a04a922efa004d3c5440184a25a08a31d3038c224ed0429942598e0515381848231d00595591848232ce051538184850048b388695191a3db7909055c0c08180475e42532a914004456c662a4f0088c3490ab3a150180475602532691280645e847424d040c2255d2429961400445e4662a8f658807266a11a1573080826aa11a57008d02594893995030807266a11a1510156440c46524f010483598a941d50088a640c8a59d3008045490673291010ce620509d954612ca04dd4408d01020624916731540104a640c8a59d3000c224dd042994612ce0515381848010466514883ad310208238d6929941014833094941d6000ce220509b154010c264dd042a97200466514883ad3,
  0x742d2310156a04a8a98245e8401a4fa80c415a0e62912b80443490a63a154918074eca11a158914065e88119d398082359cc52215159d3a00cb4c58415a15700cb4cd8415116518128b08e34255708174b08a02896a184c7c910611c054ed03091403895808cc5de48118109290475a8d3080893a04552ed1180e8224465aab1180eb22046526b80044356c8531d3800c415e4e6291402052a30868594fb11805468e309121100c5490675a910090625e507315401a02255d242996239900595591848100c45491073297b4d35711835c0c0000c41560e629120118a04dd4408d0000861518e82152100865518e822570118e1515681912100864514c74257300448510a63a57100c44560e62a57011cc140d6a2912011805468e309120008234dcc522159b2ce310158204a8b28a11017920ce1180eac2e464d2b6526a110177a0d07008685aaa121b37326a11017a20d0342ae600899d942122145008f959866522a11017920ce63a6a11017a20d00090471a16532b20322a11015920ce7008254d9032297756d0310136a04a60086859ca1225565a8e310138204a63ad0310159204a880825518e32257980867598a1221515e15700cb4cd84600825468e322573100c7560255a691100aa410665a4f6008254dd032297040ce22052ab156000825458e3225501048a40cab3e4d03090908ce5de8843691b004f3cd44030903284ebc914352578080b4b88c202167258695563740c02559240956201d69a586855635080464ec683aa934a15708174b08a71804a4ec2532292015664dc24522743ed3500513d58420154b4582449e70184a64088a59d3aceca1100f6a0d07008c9a6aab44e39d6f03100d7a04a8cece310156a04a72676600878d1424080693684742eb12296518119b08e011d032855bc90d4080685e4463aab300489360ab51e5100d09350eb5565011d032856ac90d64eca1100fa20d07a04aa46e02326795e06436840094f9204aa3ee023227008d2830945a5d775933600878d1424484ab3e8023227b02a9991cb19e2c24d8e0595581848bc004726a253267b454243e8401a4d3398405a1450912008d2229944c1d7754c0259924095100890920ce5de8d231d68080bac8c810113511913d6ce83af23100da204a9b131b00877d14263933b00878d142ab933600878d94274135600879d9421010da40cf2ae5771ab6608138a888819779004d7d104419b79004f8d14443c4aa46e02326772480856ca11a4d732b0310179204a0104ab4d887d227802adb88cb2be487248085eaa11a4d802ed908cb2be88809b5b00cb4cdc4909b7800cb4d5c4b4675609474b880,
  0x99180726aa11a17700823560c52257]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75080 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 2, 0, 3, 0, 3, 0, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75081 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 2, 0, 3, 0, 3, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75082 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 3, 0, 3, 0, 4, 1] 6 57 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75083 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 3, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75084 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75085 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 4, 2, 0, 3, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75086 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 4, 2, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75087 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 4, 2, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75088 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 4, 2, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75089 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 3, 0, 3, 0, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75090 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (13, 0xb4dc40466c98293cbc12332c08cdc303c1d681b371c0a94e004996d019e010080f28039626004a7f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75091 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75092 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75093 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75094 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75095 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (37, 0x1add620d6eb184d3704269b24125d67117aea08753a4419552134d860fe6c307b75943b9a5a0f5b850e6dc286dde8c35baca16bc0209a6e386465b43194e01783ca0b5e0d0576b6c269b7e134dc50a0d3c84d35f8269b1e134d94092eb0849758c22aa821003cb07afca039d8ec1b1a160c033e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75096 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (40, 0x1b5e9a0d7349c6952e612561a19a4060936ddc64ebec12561618e2d88936fb4611fbc2fcfc716ab070b93c8c5aac242d560c16ab048b55820597d2a12560c0fe6c28ad19f851ee0e2a5b8714aa700a3dc202bb5b427f6cc092b04849583824ac0a26850011e9ec049433847a8b423d45812a2500930efc47bd6a23deb4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75097 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x2ded6616f6c0cb7b60a4b47502dece712d1d68b7b3d05bd9eb25a3a616f66c4b413485a09a32c881d16440e4b01e7c5690cf2b87b115a4360ad21ca55d48e2aea469575274aba93855d4982aea51157525caba94241b5251ff33f151c5a43dbaf05471681ff3420ff9a28a8e2d854716b1ef7c407b74d8a8e2ce3fe6882a38b5151c5b4a7c26a53e27423e37a929283c8fa76652c5d928c4f29462790a18d1e50c68e27a42393d210c9d97ec4d63e226b23492d1ed498eb364b47bb253b6a927da5490e7b247c6d623e7f391a84347fccfa4575e30f6ea511388687fcd003fe68521fb17109d4a0836a3440528320294087b75dc51eec63fe6821ff3430f9db4851eec83def910f6e9a8f1818c78c0e03c60731da89b88f517047bd6c3a170a1c8edb0e476d4702cee371d69),
      (6, 0x9e90445c5aae27a40f16f6bcc9e90404f481c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75098 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75099 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (34, 0xb7b1d8710f2f2aea57951c5d4e0ee346f778123e9e99bb3988db8bfc6cf57b147bb11afded4d4ead423e10c34e9b3151c298d1ed9a67750f32db1d16f5a98cd9fb866cfdd32d6261937544c74aae64dcf831d2a018bad18c3352260ce2f30671997cf6d4bd95665d4d2e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75100 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75101 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (32, 0x3a38d619b3f64f1c3ee80e13e3e3a891ed8b84fec92474708a3e3a889d1c224fdbe7a7dcfde3c71029f1d484f6c9687a6fff3ca14b1e386dceec95c7764ad3b10ad1d7674cebb32e7470bb3a385e1cd887824ba9473621a092ea39cd8874e5a74472d3b7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75102 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75103 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (73, 0xa370ab512c389fb7db940940ca37247512c35a85c8fd4093109f78454f2a419bd5d6133beda9d4e274de8662717c9538bf3a9c5f244de8659bd75fcdeba246f5d804d6fdea677d6d08af7c5c5ae60f6bdc261e1cd08af7a8457b74bbc32a5be1e52be8d488567d4a7bfe2215a0527f02049f6f7496aa8a4b7e25228e1e914711482a3024151891eaaa484574647aaa823984f11a89f28c0fd445c7eba2b48d115a46689562637abb3a2559fcdeaf686f5740442b121bd5ee910ac4e6f57bb37aba521f1c310fa02886ee440fe40f2176bcd08bae483e091411e91208f4850282aa814153)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75104 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75105 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (34, 0x15ee4327f6493577023849784d5dc11a125e0f57704704974d55dc0c6125d315770322b74e19598b56ab5874557ba029fd81c3dac361dc80d532dd32a7dc454cbad0334e6a532dd4296f13151dbb41ed61a0ee4062996ddd4febeca65d2019a683a996de54b7876a4edd4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75106 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75107 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] 6 47 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (37, 0xbe77cc4ebb95aad5a14c9b736bdf423092ebbaf3dd8c24bae6bbf16809a76e87b58343b9010b970f65d3c11ad9c7e4269db0125e6119a74a2e5c3e571f0f4b762f75879d7ad9c7e8269b0a1ed60c5a633f2cf6e1d6aee0e75d4e009a6be8497609698cfeb3db89597c11ac72cd561e78a75d4e1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75108 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 2, 0, 3, 0, 3, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75109 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75110 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 7, 2, 0, 3, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (17, 0xccf0f065e9a9b294f35938bd2c8d3cd63f202b1f90118c8becc51e5762725db0f3711879b8ac217a560f921b07c91580bac4bf849c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75111 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 2, 0, 3, 0, 3, 0, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (14, 0x1aec808d69e576ab843b514d4da6e1e0d370ef6926e23493715a32f4ad064bb67b922b3dc90d9dbac4cd049c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75112 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 2, 0, 3, 0, 3, 0, 4, 1] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (3, 0x35d901599e1ded8c5f6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75113 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 7, 2, 0, 3, 0, 3, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (1, 0xcf70ee)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75114 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 7, 2, 0, 3, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75115 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 7, 2, 0, 3, 0, 3, 0, 4, 1] 6 61 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75116 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 7, 7, 2, 0, 3, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75117 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 7, 2, 0, 3, 0, 3, 0, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75118 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 9, 7, 2, 0, 3, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (52, 0x7c0b383e059d1f02ce6f71d5f7b8eaebdc756ded7b6ef556107aab053d0a449e85226eace9775673ebcf7871e5d636f1ecee7818a1bbeab49df55acee9f8b76cccb3ab3cbdd29b26e94dc3762727ba4beb1d75f5aeace9c756770ba4c919d264a4dc2d426e078fba05219cf9c9ee6dd670ee6c90773705caa9d2e4f5d47181d6b880f39c309a8e0e91b6ff27637a9db1bbd302dc27446db270b6a0f51b507a4d9048d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75119 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 9, 7, 2, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (31, 0x405998e00e7490166618038d73ff51a5ffbd8afa1acf7f7764be86b65fddeaefa1acd646820b234f2dfa9626fb64ec7cb48dbf38fadf6c9e2f964057ea5893ed9101f2d23afce3bb7db222be59021f4332efa19897cb48abe8666df4331ef96402)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1877
