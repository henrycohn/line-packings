module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1836

private def images : List Nat := [
  0x23a6cb0051a2906bbc54546602312750a6cb0089aba067259025e4201a8b1220035953711942012e642c35d6460114613a0d44af5301b2809057d2ca101b241a055d6ce011c232a8d8225634900141d65119571170a80cdbc90275980240d4509129b22ab1014408ce011eaa090dbca0612a6cb0089aba0602a64608d5b3a08341b2b804fa21440126cb08cbaba08129e8a00cdbca0400aa6811899baca009e8911478d2cc009a8900cbac1c40312e990158184aab980240d65091274180248d6509141024e311978552a91900141d6511959505653e202312795c5453e2023127854d672e6023123449f4b89478b080449f6a09478b080a3ee89284d81804921f4b89478b08092aeca10117184862a8eb101381848a32e89284f8180454a8cb10117184845250b284d71804856e8938cd50804952e88284d7180400894619ca4ced0b426ea204b6180484aaeb204b618043380814244552edb4e2ca00877a902bc5f2a80876a9023400c23ac25526965086059ca122137308605a0a122557180c24ec2552296268eb10138184a3566eb00898b142b80937552c89c6b056023114f922cc64e34b80877a902935f4b89078a88015e4a40091a31c635eae800899b142355d0b004d9214415110900cbbb98415148900cdbc1c48009575d2c99c6b02850311c895eac6881035ea474d2ba805035da893cab726b0b100d9184a43e36a09479b08043e34b89479b08090810336e47552b14a0032155711968080e35ea464d2b30054449eab44adb309454640121e74081034ae47556d8180815e44551ed100c8a29f2bb4b182046059ca2327583980248d650914008d471190b4d2a626ae990178184a6266eb10158184a34aee80089ab14201152a090fbb606008d571190ba66a64dc02285681914a4580228567191281aaeb00899b14271a74b80898b1427249682ea0349a3ac176999c34b0801014879a912b6f20089671a0c4d5729b12ea90178184a122eaa00919b1c6342aeb00899b142434c20564e22a3701282540cf6a256434c204a8e22a379344605e0a2393533ab0b004d9214412ae8900cdac1c42026c4baa71aef001ac4709538b28800ac6811934ba8a6592e990158184abc494626603396301242538d56a216302f27890d2c68a00a84519d34b2d09d580238d650910909b6aa2055b8c064c8205150321f775580240d65091235500141d25119673130a90179184a03a02311579228c70136991833c68a802b769a4b2bd0214a0032156711942326eb00cbac102acd80238d65091064c96726a0341639c496626a033963b4d80238d45091064e2ab1014408ce00a968914f3cd2c,
  0x61014b262674d6361017a262674d635101493ee2441a751015946e2435e764660228567191450813b5224624ef12246041ca232d533ac20410c22a551009241a0aa5dae33282059ca2221340814b49e4544ed65660238d6509105101693ea2441a7122040494e3329740817a49e4544ed15e2aa00899b1c6b804e2566a644e91522a40093b31c632280141d651192610167266685563890166266675563142c032153711948901453ee2449a7a99c20410c22a578b2802285671912a998203a0a222571181074ae46552b719820424a222970184fa49a8895778b260228567191469a020490e22a97a9a00139924115603936991833c68a042b769a4b2bd02ab260238d650910599c20424c22297a804c25e2853cf31224aa0091b31c6011945090fb4a06419c204a8c22ad09081445de4544ed80906059ca232754094604a0c23ab7819c20490c22a97100ca2228e65a3264d2eb10158184a7090605a8a23233419c20424c22a977198205a0a22255408165522464cef12a4024114619d603a6461857a2910019c20410c22a5532240141d45119600904519d4b32700198203a0a2225511813742a4626eba9a040398812ad311816742a464d2b732a0240d6509121224ab0091a31c6500881524e341b7b3260238d4509105090404a8e3323761a0403ac812a9302a86111d2442cc142c40214e3329265a60238d45091003260238d450910332c203a0a22255142a03215671192aa66eb00878b1424ceaeb100d8184a546eca101371848936b0b204b718047240c24ec255227b45e8a284d91804451f2ba84d8180495da8a40cf50804bc9b0aa04b7180443c565468023267a59e89284d81804a2a2cb1013718488aa6cb1015718488d9e8a284d918049b2aeb100b81848add2e980878b1429d536880877b1427580c226625522785c5243680229e74cc0c246c2551e78d80c22666755639d40c22622559e7b440a23e82449a7a440a23ee2449a79d92ca80835ba067540c2266255a279a6aeb100d8184ab458022855719127a054546c02326764dc0228578191475536980878b1421008a6226eb54f17424c25d46009150094461a15b3932b510a14586011d38005235da8a3cab9205453ec0232274b80c24ec25522785d2ea80879b1429b00e226a685d63b3980240d4509129a6eea900d8184a7400c226a255a6710214321b792caf726f0a900d9184aab80c2266255a2794054436c0229e7bc05243680229e77d05654660231278bc5654ea023127ac0d672e6023123a485653e2023127934d682ea02392334100159d451193434c2052ce22a7143cc205950232b301aa4709538b2c8,
  0x71015b266683563]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73440 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (72, 0x13acec895dfec048cba26495605ebd4095dfd8048cbc15c83a123b6988dd0b445845a21cf3105ebb985d7c9417bafe20f6f10ae6c485736e43e96961e76ca0eb87e071db3037ee201759dd05ee9e86b2bc432c76618eb1d0ae68d05d539417bac01675d70ae6c405736e028ebca1362f30979bc84bceb423786211aad308233c83de1cc1deff80d546206691982f5ee812b14a0958a306aa3183348c817af0608d8a5046c55835518419a4620bd79d056d7981cf48412b392073d20046c5201cf48c0dedd602466600b33001519b808ee0803762a012333805996402ccbc00b527)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73441 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (24, 0x1471698b16e7853e1c21f59d41471678b17554564ab029f0e614f8718a8d8e451c68628e34b1471a10a38d1c51c68a28e34f1471a20a38d1853e37029f1b914f8db8a7c6d851c69c28e351)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73442 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73443 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (62, 0x75b0e028e38725237d127bbe45ba0f83adf9f1d6fcc0ef5d5c91b7f248c3cc23877f11a42d88b7a62444e3614f8ee0a7c76851c71443cbd5210d491058df881ea0e40f5061fb5a20b741d05ba0d805471e02a38f8faf88c7d7bd23ebde71ea1e50f50f3077af723bd7b31d6b3f0eb59ec1aaa3e3bd73f1e6b128ef5d9875ac4a3ad6221ce0a68e1053c6f3b64379db31b3a838d7d95c69c7be334b3e197a110c7d79c1aaa420d552018309c0bc84305b8f582dc7b71764210bb21185b8f522dc7af)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73444 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73445 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] 6 47 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (16, 0x1471c6949340051c718510e7228038113fd858048d604bc85e273adf135dbc49993a00246e301237112f1cf85b900e2dc809)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73446 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] 3 1 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (34, 0xbca0ca60ca050faccc17941a4bf9c4c2c5cfc1592a0979419cbca0cc2a2c4b2ee4ab9772618bb930e5646e72a038116952e4b4a9ca02463e2e438a96e3aa0b4a99a02463f2cc4939612c841aa14857e37d2c25ea8354298afc6fc5646c22b23439568450a80cea5307bb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73447 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (90, 0x53e1c028e2ce4371670a38ce051c69488546e14719e8a38ce50ec26428e33b4371a521519e909e1c021cf5a0ae74ba0fdb303ae1fa82770840bc12a016ea817bc386edada3638fd863ac782b9cfa7e54583f2a2c9f95168fca8b611bc3008d56904119e812b5de073d253fbc0400919a402ccc20546703f2a351f951a4016a487df1fb3e3c129cd516cf67d2c75d60f3d787e9cd51642b9da8796b1e3c6dd51dcf0c0ed527675d6113a7c041cd51a8e4cce27119710ae74e1c46448e1e41215ce930ae7709bef068d107a86edadb36d3b61b665c4d8e4126b1d9f3599231aa767cd539126905703441e91878ce0c3c67263467030f19e98919a4c3c67667546e333099194d490c9b08c61e33a31a3379878cf8c48cd061e33c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73448 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73449 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (79, 0x2a554ad508dcea7d477530480a9722905b90e0925fcc5231ce27b281479b0e0a3c71951e38f28a24c9431180a0f1d74fe850a7b261d3d930c9de39c4e2bfc8b7417093be502dd05724ef938f37e7d37e3c648dbf82461e5269524d24c2809448a602a38c8151c685d9b7a3d5b291766c60f56fe07ab7f299780d4c7c35a5fe0352cef420d551d18309b8f359f919af668cd7b91e6b3da55824070829a94496f4a25612512be128939c94496e4a25608b71d4c5d90362ec81f16e3a3a497efd27aff09054791763fa2497f2922e3c690547747e7132335d5d1dc26e8bd51d46e27c2335cfd17aa3e8a0ba144847fa282e7d1417408908fe)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73450 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] 3 1 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (20, 0x5a6b272cd7efd66bf989c557459afe52511ddd64b17c0d50a158f8ebab954ad601ce4af578f06a8512bd5e415caa0ead87fa55b09fab22dd956c280aa90b6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73451 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73452 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (6, 0x170b17cb7c9572f2a44ada22b0bca926b50efe)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73453 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73454 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] 7 95 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73455 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73456 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 5, 2, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73457 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 3, 0, 5, 2, 0, 2, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (16, 0x63653e3167589788e50c4554161df4c30aefed828df0c0124b5fe536af8f00d788e56bd19985e2393aec0dc1741bf2b93be7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73458 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 3, 0, 5, 2, 0, 2, 0, 4, 1] 5 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73459 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 8, 7, 3, 0, 5, 2, 0, 2, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (58, 0x1cfc700e84aca73f1c0b982efdcb74f0c5b0b172069cb8d871dc5c83ae2e41c70ad733751c45c11faedf56466ea389b703f09bdb132dd47106e07e53464cb5ad3632d1932c6ddb4e36eda69b76d36dabdbb622a87364a455a59a5cd2cd286c2383b3c26b1ae3ad0d71d6969a6c4b5a65f9abc9d2d44e856997d434b2019a32482d045e16784dbb399a099cccd8c4555565692b00599b59beb78bff5f7662579b2c0eb97606decad39e5c9df3327380d900118c7a44a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73460 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 8, 7, 3, 0, 5, 2, 0, 2, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (32, 0x68cb4eb5a7605a32d34f0e3b077f7e980599dddd82b0edd5e6437400a1ba00988aaaccad25500b3370bb36f1d692faeb497e75a7e2bad3f19d8a46eec5229762911bb148e1d8a454eb469b751e8f3a66c95d3364e94275e4a13d9a509d71284eba9427b2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73461 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 8, 7, 3, 0, 5, 2, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73462 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 7, 3, 0, 5, 2, 0, 2, 0, 4, 1] 5 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73463 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 3, 0, 5, 2, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73464 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 7, 3, 0, 5, 2, 0, 2, 0, 4, 1] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (31, 0x3ef9451f7c836f84aaf7a239c2e8296e00a5729424fe7fa29e3f914d974109efd946f79c9e4ae8296566bf9afca21b162eaa3ef944df4c7f0f9945f7c25583dcb9c5ec0bf2ba0a757a8f18bc470617414b4f4473a79cb48bc85245788dfcf11d78)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73465 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 3, 0, 5, 2, 0, 2, 0, 4, 1] 10 254 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73466 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 2, 0, 2, 0, 4, 1] 8 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73467 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 2, 0, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73468 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 5, 2, 0, 2, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73469 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 5, 2, 0, 2, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73470 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 5, 2, 0, 2, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73471 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 5, 2, 0, 2, 0, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73472 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 4, 5, 2, 0, 2, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73473 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 5, 2, 0, 2, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73474 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 5, 2, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73475 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 5, 2, 0, 2, 0, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73476 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 0, 5, 5, 2, 0, 2, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73477 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 5, 5, 2, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73478 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 5, 5, 2, 0, 2, 0, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73479 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 5, 2, 0, 2, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1836
