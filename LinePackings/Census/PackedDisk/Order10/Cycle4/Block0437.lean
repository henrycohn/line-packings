module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0437

private def images : List Nat := [
  0xce9ac408b08801152309b0438486ccc08a88e1008a821e76ccce5cc408b08800910611e7548025498479d31129b330229238ce9ac026c1044080493d513b4d09ac026bd042004892a0d3be2a201f3121a701152309ed44004540c29b50e12213301ea230cc9c4407a888332510096e41102011d051db30115130a6d438cc8cc025b90433a330096d412081026f228ed0118f40a6b340487cc805c0cc122132016e33004649028acce828807cc4869cc40098a43e33689123022a2396674c026c104689103024a238ca10212225ed9808a309ed440c400a6a435f1320406c88a8bcc810270229ed31002629127c4c810212229ed80952301e9231820120851df3328406c8898bcc400a2a4364f98910301ea23202448c07a88c320406c08a93cc81026e22a0d9890e3020a231c2440c09288c320407408a9344e301732322989992101ea2200e30973441a5130c08c88a7a6001218479d528808a30a4d4384401a4c72d31020469360b2bc440194c74d310288c945233be6c8a4043bd420388c826671ad8e20133341636c1027c80451c40331449c52f100cc512514bd80228c27c91069a131012e228c20124a6262f30804921517b502548c08b08e43d428c80461e2c9a4041adc6110069ba0d5a5cc2013312a27599d31022c220c400a6c53e2968952302292398a20232121e76008a30a2f449d0409b201147999cb1022c220c0121847c55341a0d1026e22a4672c026c104819cb1026c22006121d0695733004a611f14cc0c22a5138d2e819ab1026e22040339448a5923004a6124f4c4f17aa6c10089419ed1027022840231c68a5736008a30a50439c682c026c904999cb009b0410c01218493d516c9427c40449e6400a2c53ce9710029b1513a40e9a48c19e2a12a4f012296180e94446595a87b5428cc0449c0682c026bd04035427c40449c02534c08a48e11006429938bc403310493d50300486121253d80228c293d10849426bc0449c460120e64d2b0008a30a0d438460126e6452b]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17480 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 3, 0, 4, 5, 4, 2, 0, 0, 4, 1] 5 23 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (85, 0xa898146142020b85083fb0a897d3e153514b192a25f10a3d3291721044fa2a25fcf854c2524eca897e225e10a45c5253a289493c082e10f143a226014a86c9361794ed76a2a1b20ba5dd29167ce441f2a1b2cd85e4335c08a86ca225e38a459c343884cd703309c98ba5e429167489791225e408978f2d1ff08981422604ca863d2a18eca863e25238ca896e2a25b48978829165c9c55027151894cfa25239020b7e082df020fe9083fa08980a22602c7ecfd21a58c7ecfe1c75ac6cbb21662d0653481662cc5714212cb70472a30e0dc03009f0c008c2c860082df420b7b065bc41459502c548044f1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17481 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 4, 5, 4, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17482 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 4, 5, 4, 2, 0, 0, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (96, 0x2a2639a8d0352111948527521369484094d3f9934fe72534b09490e082e6134ffd4d3fa134fe94d3ffd35001054834050870142201520e52102134feb4d3fb02c86d4821b92086c4821b41514e4821bda05fc6617d18a1cf6440f5910394f60a13d82a6283c178c9c59a7e556a2860a71946a2155a8f1829df5e3275291cf4a47253d8724f61d156a395d9cf14845d5215414854652138d484e152103d6a8d44d2de134b7a4d2e6c210014d2e613d80b4d2df134b7e4d2e6815ef801715005c55057be54840e4d2e0d34b854f60793d82059a7f956a2956aead56a3d4f61a13d86a521389484e051aea934b824f601534b84057559208944a4735291c7084001208930b1fc82c7f3),
      (43, 0x190bb86440ed3d826706ac9e1bf84a472d3d8702a263d48541521375e1bfa082e6820fff4f6029dd429784075e10227750ed484db784091dd43a082e65d1058083ff89490a642ed976766628711c8f614f60918a0ef2534a5c1a53706949bea7560ae0894d2b252431291c64f61b9b2b8a5d9d089490d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17483 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 4, 5, 4, 2, 0, 0, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17484 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 5, 4, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17485 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 4, 5, 4, 2, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (5, 0x14850a52132df48ef7a26c13d814)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17486 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 4, 0, 4, 5, 4, 2, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (96, 0xa24dee608f196621694c0ba5304298c10af4dfac51d0a24dfab4508ad143ab4509521361484d6521356808db7a26caad2e59c243a708e4af4fa93d84296610e5983caf4dee59839ad13fd484d4a85c16ad2e3a85c0e990924f610e60d177d23c698c0b4f621548510521341f48ee7a26bd3d813a24faa95092a54256893ed52134a8092e9c24f27d03f9c2a5644a959324ba4493c9b5c166d7038e4b8e608ee96604e549af9526ca4c8db9123924490e8e4b96080a382027a0809f82008a080238200723085f8b217e248608921ba1886085134a144d4851342144d8851356144d67f004e080197f0089fc01c7f008e004ff8514420050e801426080137f0279fc09f801421fc0a3),
      (5, 0x19103fa64256bd3ed4f60f13d839)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17487 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 4, 0, 4, 5, 4, 2, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17488 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 5, 4, 2, 0, 0, 4, 1] 7 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17489 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 5, 4, 2, 0, 0, 4, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17490 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 5, 4, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17491 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 5, 5, 4, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (15, 0x2ec84db82d7ae0b3db51eead47c9b31b02e0b3bb51eded47c6b51ecad8a74b6292ed47e6b52002cc634)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17492 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 5, 5, 4, 2, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17493 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 5, 4, 2, 0, 0, 4, 1] 4 7 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (1, 0x2ec84c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17494 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 5, 5, 4, 2, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (14, 0xc702971c0a4c7028710884c103a7040e8c1038b089aac1039f040e1bf04f2f08d1bc234ef08d2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17495 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 4, 5, 5, 4, 2, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (63, 0x3a050fe81437a050cc226bb64556d9155764552c226af64554d9154754568df234b089a916631f80540e625e78053fe5518f38fddce2dd38053eb31b078052ee5518338fdbdb6103889f5df235738b72db620f8052de013737c8d3b325ab449a9ce1e276d6d2dd5dd37573bce1c436d6dfd913e354567d126ab306c1d126af58c30d3220b4c885d630c754566d32213449aece19eb30635c802f32c998c802c72c971cb24af2c8d9c802c2cc635)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17496 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 5, 5, 4, 2, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17497 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 5, 5, 4, 2, 0, 0, 4, 1] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17498 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 5, 5, 4, 2, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17499 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 5, 4, 2, 0, 0, 4, 1] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17500 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 4, 2, 0, 0, 4, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17501 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 0, 4, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17502 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 4, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17503 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17504 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17505 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17506 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17507 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 0, 1, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17508 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17509 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17510 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 0, 0, 1, 0, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17511 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 0, 1, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17512 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 0, 0, 0, 1, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17513 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 0, 0, 1, 0, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17514 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 1, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17515 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 1, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17516 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17517 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17518 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 0, 0, 1, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17519 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 1, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0437
