module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1387

private def images : List Nat := [
  0x30055612f2429f1b99c8102516115480904019935bad46009030acf522554c6646580bab8c230054612f2429f18090401953732d47d2c8928516100630053612f042a8f859cb9d06023127819c810256611547d2e45480d8204630054612f042a4f8d2ca93049710066008e30ad2522157cae4550098b0c27d6e4548098b0c26da68850455b8c06d668858455b8c080088119d253296100d651275731319090e302d151195100d4512767313185aa0338834cd8a8cd246580bab8c241a0a102937119685ea0338834cd8a40817a2a2e232677009230af15228dbc2a0338834cd8aac2e0120877c94c4ce246580fa284630056712745322940950302d4611d371a040094d922969808e30af45220d64e245580fa204669a08102d5711537009030af45224da3e28b285361006041a23490b2be9614ae03408b4d5ccb45e45500d92046a805661232429e7332c2011117aa9212a66011d14b2d504e24659433be8861a04009579228fa5de45480d82046b51e45480d8204675a60230478d14801a4a121858d2ce122403408bad9cc619c4009578225413ac4019498b29203aa2341056de4a100d2412f162a8f051e45480d820461009671a7453229042a0120877c94c959e8a28516100612906011d1a32d395a2aa304971006819c81029361156122460118fa2ad18dde45500d920468d9e45500d920461009041ab663a6b100d651270732a98090e302d45119341a0a102d57119300952321ecb5225045e45500d9204601a040094d9228f5009040ad2619d433ac81029361151342e4009556a24f71009ab26612ad15100fa5a22332695100f8d2e61224d610119aae61228f5100fa4ae61220d9204fa2ac60119161011a2ae61224f51011b51e61224da204fb2a260119314ae4019cd5c2a9142e4019925baa9a100fb2a2233269a100f92ae61220db1011a29e61224d7009781a4c509149009040aea619d5a009240aec71a0b95de0120878d14c342e40094d9228fa2851b3266011c95090c202d2819d55090c20292819d67da24550099b0c27d5a8958455c0c08da64650095b8c29009040aca619d57809240aca61a15a809040aca619d3a42e45480f6a0468cae45500f6a0465090c20296819d37cae45500d820465009040ad4619d37d2e4548098b0c26d268858455b8c05009240af571a0da009040af3619cb9009040ab6619cb33ac40094d82254122040198b9bad412a86011c99b2d0332c20110fa2a50b49e45500d8204685aa0120877c94c84ae0120877d14c652245580f920468d1e45580d92046342c40094d9228f142440198bbbaa965a60238c35d6085090c202d5819d3,
  0x1220a20296719930115040ad3619d51220a20293719960115040ad4619d31220a202d5719930115030aef921b59204fad9a03416533ac8102516115433ac81021461152abda8958455c0c033ae4009556a212a3e24558099b0c2652e2011077aa50a45246580b9b8c21224e302d1511941220e302d2511941228e302d1511931224e302d45119140817951ec22a2701148119d1a32d330051612ee42a556008e30a92522168d24eb30c9510027dea45480d820467009030acc522555101363aa2342e93009240aee62a913005571268532d17009030aac522575d670bb8c9610028dea45480f6a0468d2e45480f6a04645220128879d98e75660230478d948bc9e0120878d14c69a08102937115665a245500f920461009781aaa63a691009241aec742ab8da6aa3049710068090e302d2511947de24550099b0c27d224558099b0c28de64650095b8c28d264658095b8c271a04009576a25490904019905bad49808e30acc522159d22eb30c951002a204fbc9a034165b204fa49a034165a20517aac6011939a6e47540b6c0c29901563922342eb8a04fb51a0349658a6a464c0bbb8c249013ab22612acf890099b2a233aeb99009ab962342ed89013b312233aab79011b2a62332a9610099baa2342ebb10098b26233aabb100963a62342ab61009742a234aebb10099b22612a8fa1011b312233a6bb101363922342ab610157412234aebb10115326233aa952051b51e0349a5ba04f92a8601191ba04fa2a2601193646e45500f92046a3ee45480d8204679017a2a223326993ec8a2851610067a057a49a034165122860118f8aad312246011977aa917c6c8a2853610068ceaab30497100661013b3922342ab0090c22a32a59e751011b326233aa9019c8102936115101a04009556a24f0204fa49a03416513a64019498b2d47a05792a8601191142a0338899d98a8bee45500d9204603ea45480d820464cea47580b6c0c2]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55480 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 6, 4, 0, 7, 7, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55481 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 6, 4, 0, 7, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55482 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 0, 7, 7, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55483 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 7, 4, 0, 7, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x9149c0817720817730817a30817a50817a40c9265081789081788053e980c92750b45e30049c90ac60109127708179807940a069771053e95002703004aa8002704041e2b041e2d041e2c041e31041e2a041e2f03a8a9022af701e808004aaf00495200270f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55484 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 7, 4, 0, 7, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0xfbce20026dc0026dd0e97430d93c60d93c70027370d94070027380d9408)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55485 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 7, 4, 0, 7, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55486 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 4, 0, 7, 7, 5, 2, 0, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (20, 0x1292ef1292f01292ed1292f71292f8153b1612931600494312931714494012931413174612931c00494712931d12933912933a10070f11871a100680)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55487 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 7, 4, 0, 7, 7, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (91, 0x1e27d61e27da1e27dc153b1a1e27851e4ad61e27841e4adc1e278d15234e15234d13174a1317471e4ae41e2797343b00153b18153b17343b0132df721e499d33a4c732da571e49a331171515234c15234b308cec2f91342e89112d0f4a2c8f7c2b8cfe2a11522a1156153b19294223282b182717a2268781258c5719959723965223965a1995d4268753258c4c1e277019947a244e1c1e27532394c015234f15235019947e1e2a1c22bc791e28101e280f1e2a621e28911e2890219c6d041e51041e3b041e3d041e3c041e41041e3a041e3f20a8ac022afc1f5ef51e4be31e4b2c1e2a401b0e9e1d26c51c87fe1c8abd1c88001b0e5d1995d01aa71e199479189b2d17933a179339179338161f2a161f29)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55488 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 7, 4, 0, 7, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55489 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 4, 0, 7, 7, 5, 2, 0, 1] 6 46 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x1293011293451293461012dd359311)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55490 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 4, 0, 7, 7, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55491 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 7, 4, 0, 7, 7, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55492 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 7, 4, 0, 7, 7, 5, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55493 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 8, 7, 4, 0, 7, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x4a9fe850ab3d5b3f1f5a42de50ab5c5b3f055a42f050ab4c50ab3a5b3f335a42d850ab52592cb44e14ae43a918592cb0592cb3592cb543a917592cb6592cb758ba01551c4f58b835396ac9396afa565ddd58b83457ddfc564498532eac551c8154b6b554b6b654b6b753289d52a65c52a66052a0bb512a5250af154a949b09144a43af8c4a94494f140c4f14894f14884f14224f14214e14ab43a91543a91643a9140b464d4d64d44ce1260ac5ff41e7cb40293409126e4b53b24a94b94a94c74908d0490ae848ad31488f09470989460103458b724480f943a9123aa79843a91343a91142ce463aa79941e7534029363f8a243f8a393e1c163e1c183e1c143d1c8d3d1c8f3d1c8b3cc6513b473801e8043aa7973968f538612837015e3682bb),
      (10, 0x4a9fdb5c20d05c20d14a9ff05c20ce5c20cf4a9fe14a9fd85c20e45c20e5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55494 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 8, 7, 4, 0, 7, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (52, 0x6b4a8d6ab6f067cb4767cb4d61949f694a823aa77f67cb27694a833aa7805ee7485dafa7402fbe684d2467cd2567ccfd67ccf701e88a66669d654d9960656d6065716465ba396d5a633954592cba592cbb606537396a4354b6b254b6b854b6b9624da9624da86194946194936063f86064863aa7836063fa3aad8260648b5fe41b01e80a3aa7845ee7be3aad835ee7605dafa55dafa4402fbf402fbd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55495 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 8, 7, 4, 0, 7, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55496 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 8, 7, 4, 0, 7, 7, 5, 2, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (62, 0x7f9d4d7112f180d3297f9d4f7112f05ee7b77f9d4e7112f476d3454023d94023db7522647e1f4c7e1f4e7d1e807bc6f17c2c6d61948f7a9aa97113187bc5967a9aaa7113175ee7b55dafa6402fc079062c7796d77112f978a5097796d97112f872e7377796d87112fb76d1ea40237b40237d75222b74148273931f71131e74146473932071131d72e74171133b71133a6d071a6e070d6d071b6d07136f870f70873270873170877d6f874b6f86806e067e6d06916d06856c85cd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55497 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 0, 8, 7, 4, 0, 7, 7, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xa6cd46a5e678a450b4a3755ca2517ba10d2aa054fe9f46bf9e52449d60e832f1f69ce3ac396b3e396df28b5b009b4ac99a5b079962458910d4270bba9810e89791902d27c126931996270c2d2a4c2a3777259b029537122a38c5942325943af850ab58943ae85a42ea50ab4a908fbe94233b943b0c50ab5091aea89313ee91a894565e4191a89357de1f57c4b1908fbd91aea693142a91a89253289a52a65d52a66152a0bc9209ab50aef691aea750af1150af1f50af1b908fc58f8ca98f8cb08e87db8e87d38db5878db5868db5a98cef8d2943468ad1528b5b062826938ad1558910e7270ba78910df8801e58801e68781b98680b6850b8d84270a8310738100f93f8a213f8a37821c2f26934a821c2d2a3761259b382a37738100f33682b9),
      (20, 0xa054faa9d98132f1f3396d4f8b5af1996244ac903cab90e8aa36b22d27c02d2a4b2a37762a38c4a6c82d396a3ba9d7ad396a25a8608ba7915ba6cd99)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55498 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 8, 7, 4, 0, 7, 7, 5, 2, 0, 1] 4 13 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x4a9fe650ab3c5b3f2150ab5a5b3f0b5a42ed50ab4b50ab395b3f3550ab5143af8d4e14b243a91a3ab19943a9193ab1953ab19758ba02551c5358b837565e5e58b83657de4b57c4d2532eab551c8258b83353289b52a65e52a66252a0bd50aeb150af13850b8e8331c28310c1b890e03701663f8a223f8a383e1c223e1c243e1c203d1c923d1c943d1c90b7d4443b504eb6ee873aaa403968f238612b3701643682ba1b0ea21b0e9f1b0ea31b2ce3b5a7251b2ce41b0ea0b0a25db48b0db487e9b38854b3884db38a4e1b0e931b0e941b2cdc1b2cddb48abbb487e2b38846b388571b0e5e1b2c85b2a71cb2a71bb1a726b1a724b1a725b1a723b0a25cb0a25baf1eb2ae16a8ae133aae133bae1338ad1eadad1eb0ad1eaead1eb2ad1eb1ad1eaf),
      (96, 0x78a4ca78a50778a508c06822c06827c06828c06714c06718c0671978a209bf221478a256c6140bc613d4c613d07414672a39a92a39ab2a3a7ac52cd6c12cdbc12cebc52cddc52d1fc12d22894ee0b5a724c52ce4c45e48b0a259b0a257af1eb1c36438c2e41632e60eb5a735c06730c12ceec0673678a20abf2215bf221678a25c78a25978a25d78a25a402372402370752237752230be2238752231bb9ca467cbe03aaa3667cbdc5daf9f67ce8c67ce5f67ce591f6e5466669cbde53560656f6065721f6e92396d593ab1813ab18260653a396a40606535606534bc6f53bb9cacbb9caa6063f96064883aaa386063fb3ab0fc60648d4d6e783ab0fd5ee77f5daf9e5daf9c402fbc4a9fdab93b444a9fedb93b36ba41ea4a9fe04a9fd7b93b53),
      (56, 0x80d33db5a72780d33c97dcd5b5a72397de484023d5b0a25a7e1f4baf1eafbb9ca97bc58cb5a7097bc58b5daf9d78a50a78a50c78a50b3b4badb5a738c068173b4baeb5a732c06705bf221278a25b78a257402374402376752234be2231c613cd74146e7414743b4bafb5a70fc0681480d31180d30b32ef315ee79a32ecca5ee79989324597c4cd4023d14023d3752265b0a256bb9ca62cad962d31162a39ac2a3a7c5daf9b402fba)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55499 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 8, 7, 4, 0, 7, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55500 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 7, 4, 0, 7, 7, 5, 2, 0, 1] 6 46 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (21, 0x7112e3b0a2587d1e8177997b7112e6c066e877997a7112e778a25840237840237a75222ebe222f6d12e26e12dc6d12e36d12e76e12dec9923bc812dec71e81)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55501 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 4, 0, 7, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55502 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 9, 9, 7, 4, 0, 7, 7, 5, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (38, 0xd82203ce9ecbcda331cc9f18551c9ecc9f45d78e92cda330cc9f15d61f15d61f18d51ecb310a5834233034233133a203310b28931485821c6e2e94852b9c9ed40e92d39ed5d28b28d28a58d11902d0c9890c94270c948ccfa21ace9ec6ce9ec8cda32fcc9f16cc9f17cb1c32ca85f6ca85f7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55503 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 9, 7, 4, 0, 7, 7, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55504 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 7, 4, 0, 7, 7, 5, 2, 0, 1] 10 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (15, 0xd90a50d90a51d9084ad9084bdd07e8dd07e7d90a44d90a45dc89acdb0785db0787da8769da876ad90a5ad90a5b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55505 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 4, 0, 7, 7, 5, 2, 0, 1] 10 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55506 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 7, 7, 5, 2, 0, 1] 8 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55507 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 7, 5, 2, 0, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55508 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 1, 7, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55509 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 1, 7, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55510 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 1, 7, 7, 5, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55511 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 7, 7, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55512 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 7, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55513 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 1, 7, 7, 5, 2, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55514 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 7, 7, 5, 2, 0, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55515 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 0, 1, 7, 7, 5, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55516 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 1, 7, 7, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55517 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 1, 7, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55518 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 1, 7, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55519 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 1, 7, 7, 5, 2, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1387
