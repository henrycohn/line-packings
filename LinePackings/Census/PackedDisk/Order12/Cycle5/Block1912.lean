module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1912

private def images : List Nat := [
  0x100ce221559b2368b080b2666755631008c32215bb972ac102936e0229e703080a262674d6304102936a0229e7020466da92595f11100662aceaa6711d52e82ee401a4d0288c8d2c919df269a17020537115469a16020537115411006732d0aae6973080b26625522744942a3ee0232276008a138d49221763880b2666855630184893a0d2aef50184883acd2aeb383aa9600879d94201848859cd2aeb301848752cd2ae71819d602053611541180474a0c4d6eb308044424a7d2ed11804742cc4ceab6c902a3ee022a2730048259927aa9130048239948aad362880a46c2449e7100ce249514b29762880a46e2449e73004823992a2ad1118047220c9daab84902a36e0229e7110065410cb524f1180464dcaa5a2932040b368454e2f32040b4a84545ed31002532c8a3e33138c0b42a464d2b32040a364455a2f31002532c8951f1138c0b56646452b32040942e4551eda8910038d25119613080b2a667553190048219948aace32040a424453eed138c09c2c4626ab32040a3644546ef310025328893ef1138c08d6e46266b138c08d6c46266b3100253988952d1110066214e8da92110065224c7d2d0048c26c2e879575020466d250595f71100662ace9a634110066514e9a6373da6c546840090f0288c8d2e919df20308e9aac919e349d5c682ee0121a51cd2c756c401a0b0388c4c2b338d778808a130d4921d61d66c726e401a0b3d22c55e440090f7c902b36a03416568912040d4511d669a1502056711523100263a6ab45350308e4da7558cf13080444a8a7d9b01180484aee5d5a86008a138d492216909100289671994118048224e5ddb40184883acd2ae7430048251927aa3730048239948aa761180474a0c4d577100ce249514b296308044424a7d1b70388ca9a091aef2308045228c8d9f2100ce251534b237008d242a8d2be3642840b522464cef6100255a28a3cf36a040b522454cef1a6ae64ec60115192040b51e4544eda008a130d2821d6819d502056611528004821994b2a6ea900253228b3cf31d6ee6266601151ba040a49e4544ed800ce20953b3288999d54004dbc144a99d3600898d942a99d302056611503080445a0a7c9b54004a219d69b2b0999d5030904095611804742ac4cd77110066214e9da34110065228c8d9f280912038d45119640952040d4611d6118047220cadd723004823992a2a36100ce221569b23492040a5de4544ed00910038d251194019d3020546115000048219948aa6e1180463a6ab453502040a49e4544ed100cc2391492a161180465e2aa3d3378912028968199431002646c892a8f3204074ec4542ada89100289671992,
  0x12216028937199412215028967199233ad34004dac14433ad3600898d142abd02b3660341657a840ade64624f1019d6209538b28833a754004dbc144b28409d224624efa28409de24624ef51002a5a286bcf392040bd5e4544eda2040bc9e4544ed54aef20811a30c8342ad4004fbc94400912219978aa8e551f120813b30c8341b5020567115261002b566a7c4e9019d5209538b2c812215038d25119633ab30205661150ab606b2e602392301152130d6821d49d5c6b2e202312300914219978aa6e121b5040d2511d633ab702051611528b080ba6667556312216038d25119492880b3ea2441a740804a49eab44ed75a69600878d14200954219d34b2d0ab080ba66253e2701152138d56a216341b702053711549b880ba6a683563ab50293ee022a2792880ac6e2435e701152130d5821d6b4102936a0229e732040a4ae4545ed32040a5e44545ed32040a4244559ed32040942c453ead320409560453eed038c2b2e68855a5130c0a46c4549e9130c0a46e4549e902046951b0bacaf1100662a6ebd531100ce24956a31313100263acaa4669a99d602051611521100673270bd569999d602054611503080445e0aa49edacdc6b2e2023123a9a0d4004fbc944855c6b2e602312330048239968aa751aeb074ec6011893c68a64ec2011c934aed4004f8d1441d6f072e66011897d142b4660231271180484aee4d56d30048259947aa336d606b2e60239233004823994b2a3301848811d25deac100ce221568b2929d9c6a2e20231231008c32216ab97211804742acb4d2b04dc6a2e2023123100cc2391492a17118047566cb452b1cecc726a401a0b4b080a46e2549e79da29600877d142a3080b262674d638a880a3ee2449a7]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76480 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x31ad90012e5031ad20292770112020012e6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76481 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 4, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76482 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 4, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76483 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76484 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76485 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 4, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76486 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 4, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76487 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 4, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76488 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 4, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76489 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] 4 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76490 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 6, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x10929c1f45ef1f46911f4fbd2a2e1615e4533175ad30e9c82cb49d2f220c2e93641099210fe2c02d9b831099230fe32f2cab6b1f48921094f81f46632cb5b21f4f9e2b1f2b2a2e1c29e56913a51e28695625654f25652c25653f25652a27235125655325653226d6ac25654824b53f233ee1233eea24b53b233ed422ab450b1b86211ddb211dda0b1b9b0b1b9c211df20b1bbf0b1bc00b1bc120121f1f45ed1e9cfe20121e1caa9f1e9cfc2012201f45ee1e9cff1db7ac1ca9921b1bdf1092901745b51a4d0613c79319c60a1875b21094ee10928617459e17455016139c15e5cd14f5a713c8c41094e212106c110b790d95281099180fe3640ea9c20da09d0c30a30b1bf30b1bf20b1bf40a80cd09036008814d078b7906014d0505b7048641),
      (87, 0x3225963c128638bbd237520c4448c438bbca3753764656ac45bae744251e43258d322570323bcc37535837523d15e48142ea5f3e23523e23533e23543e22b341229c32256932256e323bcb323bca3753743752073752c94056c80376113deacc32257c323bd13752023f75a725658c3e25832565943dd6c82565cd3c12803b34061e9cde1b1bcf323bd33753941a4d0519c60b3ae6c3322584323bd23753793752de15e59439f61138bbcb38bbd137537b37537815e54815e5323752df3752dc36e95635656932259a32258310955a10929d1f45f01f46933439b515e3c73175ae286efe10929b1745b01a4b2f33eb5a1746083175b52d9b813219340fe3271f495f109558)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76491 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 6, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76492 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (42, 0x38bbcc37537315e5533c129c375372509bc15a42bb58ab1559330658ae1c3225a83225a910928057b0a257b0a35641f555a04254a0e353209d1094e01094d752921e51281f509bf43225a63c129038bbd34f28024c939c4ea3524ea3554ea3514d41de4c9fb74a9f304b9f2b43201c4a9f2c4995ed1094ea480e26470641)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76493 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 6, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x60a27762a5b77025bb62a5e662a5e060a58460a5697025c05d14f15d14ed5d14ee75533474532e7367f972e4983752aa5d19207162c05d19217025f67025cc7025f75d1927639bf71099440fe32c694b2610958269472e695045672def6f66c36f66c46e34b46d227b6493a91099426c612a6b22886a1eda6493b010992a0fe2c1639bf910992c0fe33168ac3769493010950368b62e611f2d672df166a59a639bf510994565229565227d10958365229b65227a65227e65229c65227b6522766522776493af10992762a5f7639bfa10992862a60062a5ec62a5f110950162a5e562a5e762a5e8611f2c60a5a960a58360a58d60a59a5f963310991d0fe3655ea4735e9f9f5d14d55d14d35d14d45d14d65d14d75c0b185c0b1f5b8af75b8b1f),
      (20, 0x79c2d6782b4779c2d5782b6b7025eb7025ec7025be7452887756cc7623c84123187623ff7025b67025ba74532c6f682f6522ca6522c860a2b43e22c0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76494 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xc30a28ac5998ac59a89a81f88906c8783608605bc858e266f520c413ae76f53766525963e258d60bbd260bbca5d128684106c8094e26f52df6f537b65259a60bbcb6f523d6f52026f52076f52c92722b32723536f53586f537465257065257c65256e652569272352653bcc653bd1653bca653bcb83e32783e32f83e2c07e495f7e489222ab6b22b49d7e4fbd7e4f9e22b5b27e46937e46917e46638146088145b07e45f07e45ef65193480992380992180955a8095588094f880929b80929d80929c83e3641ca9c28099186f52de8145506f52dc82460b82460a6f53948145b56f53786f537981459e6525848094ee652583653bd380929060bbd1653bd28092867f34065d12807e45ed7e45ee7daa9f7c121f7c12207c121e7b03607a00cd),
      (96, 0x41227b7025e07025e13752088ed2ca8ed2de8ed2c97025e499c55199c5508ee8323e259a8ed3798ed37499c59e8430cc98d3f93ae6c47025e68ed2088ed20797cf9f97c66497cf9e97c6637025e87025e5969de910993b0fe3261f49601095571f46921f4fbe96b3058ee77c8ee7866e34eb6d23188f97161099208ed2aa969dea1099228ed2b86e42d51f48931094f71f46646e3f0c1f4f9f611f3096b3068ed2dc6d3ae78ed2df8ee82d8ee8318ee8348ee82f2723558ed3738ed3788ed3768ed37b946e72946e7395e7f9946c55946c5622ab4791649a91649991649893d9f28ee82c8ee8338ed3708ed3718ed37292e7f31ca99491649b90d6cc17460b8ee6c31094ed1745518fa8028ed2028ed20c8d97c81099178ac5398c3ca88b20e3),
      (84, 0x75533f9eec5697c89397c8927025f07025f1a1bca6a02994a1bca8a029c21094df1094d67454dd6f67867025c77025c574533a6f68346522d660a27b62a5bb62a5e160a56e7453376f68335d14f75d14f87025c25d15016f677d9d46aa6f677c1095318fadd11094f39d45938fadd46f68316f68326522b46522b360a29c1094f162a5e460a5a660a57c60a59688b0cc5d14e29f1f885d14ea75533e74533b9eee7372e4993752b85d192271632f5d19237025fe7025d97026005d19289d458a9d45899c67f372e49b9b45395d19177163645d19181094db1094d91094d41094d39a166e9a15ed79bf0c7835b27025e77025e337523e8ee77d3e22d6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76495 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76496 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] 5 22 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x3c129d375371509bc05a3ee958b549591deaa91b837025b3a81bfa5292209b459a509bf2563b9255a5dda717c85315281094dd1094d53c129b375370509bbf4d3ade4ca4b34f1716a613647025b0a513afa40d8aa40d8ba385bca285b752921f9b4599509bf3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76497 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76498 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 6, 7, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xbc1210bbc59bba9b77ae59e9b35057ae5f28b9bba7ae5341ae5340af54f4ae54f3b0245bb0245db03ba9af5341ae53e2ad245ead245dad245cad245bad245ab0245ead3baaad3ba9acbba7ad3ba8acbba6ab11f9aa11f57c11f97c11f8b74959b75051b74fb7b691eab74591b7458fb84685b74683b691a4b691bfb691f7b84591b745ecb591bcb591bfb591beb591a4b591a3b691bcb691f5b591f7b591eab591f6b591e9b74984b75059b74fccb746b9b745f7b591b1b591f1b69210aa120db59210b5920fb41d267c1221ae6cc1b3507cae6ef9b03ba1af53dfb2e557af54d7b1e9b7b02450b02455b03ba5af5336ae6955ad2106ad2105ad2104aca100aca0ffaca458aca45eaca460aca457aca45faca456ab11edaa11bc7c11c17c11c0),
      (42, 0xc6f5bdb9bba1c25392c04f41c5d3f8bde778b02457b03ba7bdd2e3bdd2d5bdd2e2bdd2d4bc11eabbc54fc49841c3f63bb9bba5c25396c04f42c253fabde830b02460b9bba9bdd37dc252e3bdd37cbdd377bc11f7bbc59dba9880c1ef90bf91edbe45b4c04f43be4609bde82ebf91c1bf91f9be459dbe454fbdd37abdd375)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76499 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 7, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76500 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 7, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] 5 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (49, 0xd1f5c6cd50b1c6f5d2b9bba0c25391cd4d03d1c607d075afb02456b03ba6c25377c252d4b2e471cff5d5bc11f1bc11e9c25375c49842ce7214b9bba4c25395cd4d04ccc60cca646fb0245fb9bba8c2537cc252e2cb6477ca6471bc11f6c2537aba9881c9b517bf91ecc71875c71876c8183ac8183bbf91c0bf91f8c71880c81841c71881c81842bf9221bc120fc71b77c71b78)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76501 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76502 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] 7 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0xd212e1d31300b5920ed21304d212e0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76503 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 0, 5, 3, 0, 4, 1] 8 46 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76504 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 5, 3, 0, 4, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76505 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 5, 3, 0, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76506 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 3, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76507 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76508 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76509 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76510 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 3, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76511 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 3, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76512 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76513 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 0, 0, 1, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76514 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1, 0, 5, 3, 0, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76515 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 5, 3, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76516 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 5, 3, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76517 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 3, 3, 1, 0, 0, 1, 0, 5, 3, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76518 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 3, 1, 0, 0, 1, 0, 5, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76519 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 3, 1, 0, 0, 1, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1912
