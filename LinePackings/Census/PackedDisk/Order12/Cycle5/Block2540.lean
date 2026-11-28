module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2540

private def images : List Nat := [
  0x332c8100938bd54aa46eb4d878a880332c8100959c54f619ca20055bc1128091671812a288ca8916718109288c1220c30095bbd520308e3090a95e150504f5110685a4d0584f511068564d012f2551f148ced1a6d19d18e3008a3cd4f8da840090d02ace2327138d359500d408c475a0b702cc22a68a44e3a284c200c8859d31c6899d98a200ce934d440810b388a02dc34ce860119100ad2442ae595a7bd451718089288c05451718089288c64cca2004ebc114658ca2004eac112bc9e022a871a62cb4d834c6860114f8540d918445590f9d5834c6c60114f5504c200c8859d35504c200c885dd320291559e8934e3b5451718089288cadc51718089288c1029044aea79da5730ca20050bc91482dc34d6c60119320291b29e8934e37de2022a871a66c20151b51e8934e312011b28867559385c5371808a288c848d44080eb308a7d22022ac71a66c8aa60232c71a6ae755834cec601151759834ce86011511a66bbd5cc200d01cecb4d5cc200d01de8b4cdcc200d01de498d18a200ce9b0ca2004ebc1145d9c34ce86011913be938d9481008c61a040090bade4f3be51bd1481008c5326023ac71a6b0419ca10097acd911a6f19d58e3008a1d6d14cd8e3008a8094e30092bd1893de517d1481008c052ec22a2f38d33052cc22a2f38d333de498d18a1008eb00537190a855a504ae61220f69575052461220f69577051e454ae919db05d5c34cec60119181988100959d94fa2a20232c71a66eb30ca2004eac112951e022ac71a62c95de022a871a62c9d9834c6860114f04d834c6860114fbd1834c6460114fa59834c6460114fb51834c6460114f051834c6460114f33222011497de92341a0122457de8a33982011498de9212a860118f4c6d312986011d14ced513a640198b4c6d4141c40198b4ced4159c40198b4c69215a240198b4be920326233ac92aeb005222332c92ae6e33262011498bed4349a0122857c6ca1cdcb4d6c401a0d35982011498be92a30ca2004eb411203224552e919df2342440090b6be9635a040090b6be5433a620118b4c6d4920d450810b388c132c6011d14ae75ba0538180aa308e122860114d7c6d3121460118f8ced512986011d19a6b712ac60118f8a67502a8612251795b7151460118f8a67633988100938d95433a040090b6de5412204019cd5d6d31390c30090bc95435988100938bd5433988100959c5561494e300948a596142a4019cd5a676638ca20050bc914940d44080eb308a01988100959c54f030ca2004eac112a49e022ac71a62c1410c30092bbd5455220232c71a66eaadc34cec601191049e022a871a62c02a20232871a66e,
  0x121ca200d59c5961220c200d59add60114e408d4bc5931221251015b38cc0115682052a30ce55e20232871a66e5091461012b40ce9091451010b38cc7891451012b40ccb80938204aa30ce900958204ab30ce600977184aa491050090408ccb4dd5880977184aa490d331c8100959c556]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101600 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 6, 7, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x280c3527072b2605a12589992589982589952485f42485f02485e5231a4e22bfe22329ed22bcab215aa8215aa7082dcb2025a70828000828011f939d1e09c61e09c71e09961d9d431c95b20a4aa703ce9203ce4b03ce9103ce8903ce4803ce6903ce6803ce4503ce44082dca082dc71b63711a66c219e84b18e6a8082dcc082dc8178b89169065082dd514cb1c15db4314a7ff133dcb082dcd12a8b911160e10a0b70f28fa02aecd099bd90e85e50c1cd70d14e20c2ff20b9fc10a270103b1e503b0e203b1e303b1d703b1b303b0da03b0cc03b10d03b10b099bd1099bcf082dc907014500828a0680e6058b7a058b79058b7b0589ed0589ee0589ec0390b902900c03906c0487d20390cd02900a0180790180750080a30080a20180660080a1),
      (16, 0x2e12902dbbd32c25a60828021f939c1095ba0f473103cd320f4b4603cd0603cd05082dd32bc5b52ad394082dd4290790)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101601 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101602 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 6, 7, 6, 4, 1] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x8280c3588c43588c536893736890135887b35887c3a8efc3a8f353a8f363a8f2f3a8f2e3a8efd3a8f763a8f713587c63a8e76038f6c0a4c8c03cc8b0a2d2403ad234224d84224da4224d944a88944a88808280943c7431a66e308280a43c7423ace4108280b4224d14224d241956c4096503f68443e452d3d156e3c17e83b05eb3b05ea3b05e903acd203ac9003accf03acae03ac9a03ac7103ac6a3ab0aa3ab1883ab0a93ab18603ac9308281d08281e391b7438aedf3793bb3588c0368931368932038e87038e72038e843689f2368975038e7e038e79038e42038e413587c2038e743487ec3487f73487d93487d73487d63487fc3487fa3487fb3487f93487db3487da33807033806b33806a31869332868831869230868a2f80522f8050),
      (52, 0x231a4b4a35c04a35c14a35c2082dd908280e4998ee4824cc1f93a21d9d4103ccbd03ccbb03ccb303cca003cc9d47dc7b47dc7a082dd808280d1b63701a66f14665221a6726082dda08280f391b7045b4043793ba3919dc1a67313793c714ca543acc943ace633ace5e082ddb0828103919db3accfc3793c60c1cd63aad503aad513aad4c3aad4b3aad273aad8e3aad8a3ab1063ab101099bd203ad87)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101603 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 1, 0, 2, 1, 0, 0, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (67, 0x3accb73accb53ace8e3ace8b09ab3609bc793919bf504c204c974303ad5a03ad563ab1df3ab1dc09ab313ab1db391b5f502ac04c973d3689f8368978038f3f038f3b3587c5038f2834888b34888434888343c7443ace4909bc784f30de3ab0dd3ab0dc4e4c883e452e4e2d1e4e2d1f4d07104d07124d071103ad3403ad2d4bacd84bacd73ab0d03ab1bb3ab0cf3ab1b909ab2e3ab0ce3ab1b8391b6038aee04c973e3689f3368976038f0c038f034b8e8c4b8e8b3587c3038efb34888e34888734888d348886348885)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101604 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 2, 1, 0, 0, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101605 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 1, 0, 2, 1, 0, 0, 0, 6, 7, 6, 4, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x6587d8638b4b638b4a638b4931868d31868c31868b64431e64432002af7003b1d6058b580290340390c964431f3aad573588793a8f3c63898456a3aa56a35d56a3ab56a35c058b570290240390c862201c62200e62202561205961205261205b62202d61205d61203461205861205161205a61205c6097d8038f6b5f9f2c5f9f2f5f9f2d5e9f515e9f505e9f535f9f2e5e9f525d14fb5bb96d5bb9695bb96b5cab30548c8a548c71548c735b91155b910f5b9113548ca25b9111528ce3528cd7528cdc528ce0598bec5a8b70598bd4588ac15738cb53b95953b95156a62753b94c552e06548cef548ccd5391015390ff548c89548c70548c725390f65390f05390f1548ca15390f9528cc3528cbc528cbb528ca8528caf528cb1518c01518bff),
      (90, 0x38ad3338ad2b02b1ba02b1b702b1b611150903af6f68973f0c1caf03b1b268973c058b7d058b5a0589f1058972388f0b388f010290b40290350390b80290b30390320390b0058b3c0290b20390210390a60c1cae3aad2e68973b3588c335887a3a8f043a8f053587c43a8e7b658889658882638b71638b6d638b6c6389876389866389856586d73586d638acd138acce38accd38acad38acac38ac9902b18702b18555283711160702af306793c10c1cd303b1b16793976688bd05893005892f388e86388e83388e82058b7c058b590589f00589ef058971388e7d388e7c388e770290aa0290260390b70290a90290250390af058b3b0290a80390200390a56587f56587f46587f36587f26587f1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101606 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 0, 0, 0, 6, 7, 6, 4, 1] 7 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (64, 0xe86d6048bd4638b707806d7048bec778bee768bfc768bfb778bed768bfa71c1e06f1fd23ab1d97514166f1fc54a3fbf1f9fb66d41da6d41db748e49379fba6d41dc379fb93ab10c73bc7f72bd676d41d86d41d93b05f171c1e170bf2a6f1fbf6e0c2f3ab1e43ab0e36d41de1f9fb72589c36d41dd6d41df1f9fb81e09b206818f6c80a53380765e9f3d5e9f415e9f3c5e9f3f5e9f405e9f435e9f3e5e9f425e9f3b6b93de5f9f306a9f2b25898b5e9f555e9f545e9f561e09a769818600809f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101607 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 0, 6, 7, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101608 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101609 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 1, 0, 0, 0, 6, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101610 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 3, 1, 0, 0, 0, 6, 7, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (93, 0x7ca03f3689fb4b8e6d3488a0811f7f811f7e7ca03d811f803689f64b8e5b4b8e8e3488a23488a5801cd87ba56c03ad187c96037b9ffc3588c1368938368939038eee038eab038ee93689fa038ec44b8e387c95e97f191a7e231f7c961c7c96627c96577f14e77e231e7c95fc3588c236893a3a8f293a8f2a3a8f6d7e22797e22787a9ef641956b7a9ef53d156f7d1b4c7ba5867ba2b703acd07c95f87c95ef7ba0147a9efc3588be3588bf368933368934368935368936038e88038e62038e73038e853689f53689f7038e64038e7f3689f44b8e4f038e4334882134881f34882034881e7986a534882834883134882634882734882f34883034882534882e3488243086ac3086af3086a23086ad3086ae3086a12f8054)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101611 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 3, 1, 0, 0, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101612 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 1, 0, 0, 0, 6, 7, 6, 4, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (26, 0x7ca03e3689eb4b8e5934889c3486dd83163d7c95fa82a07c3588b736892d36892e038e613689ea038e633689e94b8e4d34881a3488183488193488173488163086a83086a63086a73086a5548bf9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101613 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 1, 0, 0, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101614 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 0, 6, 7, 6, 4, 1] 6 43 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (33, 0x8e05fd0589f98d0d808c85dc8b07236686b08a8696882c85880e5e8708b93588b9358878898e5e880e588707c187087834885734883c34883b3086bd3086b384885784883b84883c34883a860beb860bd33488a78586bd8586b3598beb8488a7598bd3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101615 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 6, 7, 6, 4, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101616 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 6, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101617 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 0, 0, 6, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101618 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101619 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101620 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101621 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 1, 0, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101622 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 0, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101623 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 6, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101624 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 4, 1, 0, 0, 1, 0, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101625 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 1, 0, 0, 1, 0, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101626 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 1, 0, 0, 6, 7, 6, 4, 1] 7 111 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101627 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 6, 7, 6, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101628 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 6, 7, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101629 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 6, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101630 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 0, 0, 6, 7, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101631 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 6, 7, 6, 4, 1] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101632 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 6, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101633 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 0, 6, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101634 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101635 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 6, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101636 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 1, 0, 0, 6, 7, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101637 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 0, 6, 7, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101638 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101639 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 1, 0, 0, 6, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2540
