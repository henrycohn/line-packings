module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1215

private def images : List Nat := [
  0xa8895deb2b4f1854d2b808f4094c626d38900fa28467259599011b28469b1c40552685d63058d2789458a28c05617698457c90ab398404d2255227741840552255a67bb648151e022a27120c024aeeac16d48dd5832c60115393e8a15a2023127120c024a8ebc16d010c243ad25c2ac010c2439925c2f5a5d914900f9284665a914900f9284615c803224ca2a2f64dd54900bbc0c23400243ad451193646d34900bab8c2ab6d034d60239230104a91a177a1b5010c243af26c1750110234af05b6af544046091771a54bc5547900d92046a21968a85371006a59527900d82046202aa9b1c71a6f0010c243a8d5c2d3120c02424cabaeb2026a8d5871a6ee558046091571a12128c02224eac2ed532968900f92046a49567a05161006b31548900f9204633840242eaa224d64d4405a22451e7010c2439925c2d5a58489008b819cc101c685e6d2aea98dd547900d92046451968a85371006a5d527900d820468380461a5650914b28046091571a12530047091781a54ab98404d2255a2710144659113be92b31c404d2685563030467115782254028046091571a121200682a5671194102067224b2b6f495d948a849710060104a919d56a216659548900f92046b314405222449e793688159e022a27a314405e22449e70314405222449e755a547900d82046552577900d8204695d547a0516100664554b900f92046756575c0c56a040bbd52a900d82046121c605a046526b94154ba04f61006a3152b900f8204634080131c8a2ad3011c6159885ce9133880132c892a91bbd54890099b0c2809c605aa464d2ba3c48900978198a544046091671a5495e156a0455b8c0aba575c0c56a0402018a8cec71a6ae48dd7832a60115354ad4790098b0c22026a8b2c71a6aea2a577a0456c0c0a4956790098b0c2128c02224ebc1b4120c02424cbb974120c0242ecab97233840242ea921b5120c02424cab977bc848800957198a95048800977198a54a97790098b0c2552577a0456c0c095954790098b0c27599349011a28460120ea98576c90a1200682a967119222802432d2819d463ad349011a28467419549013b28460104aa1a176a24e75a555c0c56a040102067490b2b696b3a555c0c56a040028046091471a1284ad56a0455b8c0952176a0455b8c0550046091671a12158803220c929f5546977a0456c8c0a3d56890099b0c253e97890099b0c25459699009ab8c2754d0b80924094ca28046091671a12a4848800977198a530047091681a545504890097819cc93ed56a0455c0c0a3e576a0455c0c0030467115682254bbe556a0455c0c095c48800957198a04848800957198a,
  0x809c60556465a697188013268a2ad1702061556895da57098605a64552291208032aceab2717558404d2255a27120c0242ec9baabb50489008b819cc6ca88159e022a270122a9bec919db48a8046091771a54009c685ead2ad33]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48600 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 1, 0, 0, 4, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48601 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x10aa3c10cadb10a78c10a7522424fa10c9a2185a5625ae230ace1b2114bf2424fd14ca8214ca8310cbe023ae0810aa3b0115d22215dd2118262118251d4a0108165b2092531f3c091f3bf51e927308165a063dbe09a87c1d49fc1d49fd0817a009a88208165907dac11cdb33063d6007dab5063db4063d301b53321a761803891c13823c194a59194a6607d9a5185a5517544c0388ce0ace1a0ace1d0ace1900010416ca8416ca8515b34e09a88114ca8114ca8003890813822f12121712121811128111128211128310cbca0f07160c995f0e3ffd0bc01b0d9a1f0acd9c0c998a0bc02a063d350acd9d063d0309a80208179707daa8063cf90518e20518e40518e30419a00419a10419a30419a20419a50419a40388b80218e60115e0000117),
      (29, 0x10cb4a10a90410c9fb21165c2eca8d10a90310cadc10a78d10a7532424c710c9a3185a5725ab180ace1c2114c010a7512dbad80114832cc3f510a78b2b927b2aab24293c0a2892ac2424fc10cb2a27e8a910cbe126b2ec)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48602 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48603 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0x30b749311c9d30b6f230b73c311c9b30b6be2f1221041948041940041926)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48604 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48605 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (17, 0x3494993395e730b737311c9f30b6ae3395e63395e532b1770817a132b0f30115ec08182708182810a73601149910a6db0115eb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48606 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] 3 1 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (17, 0x3ba68b30b7403c0b093ba69d3a063134949e369ca3399f9010aa74369ca210a7f3388f6537074c34949f369ca4351e8b10aa73)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48607 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x10cbe25fac2e10aa3f2cc40a10a7963f094d3d8f6e3d8f2b62078e5828ec61b92e2cc4ee5828ef5dcc1f5ce88461c0e56021eb5fac3c5e9dee5829855dcc1e5ce897562e2d421c98421c97421c99421c93421c96421c92421c8e421c8d5b0cfc5a91555a9151590c5658290b57afa7422fbe57af9f562e3f10aa3e4fa84f553e38542633530c4a530c49530c4809a885440c54440c4d52dacf09a8843e09103d8f6f3d8f2c51078046d37046d37246d371506cae46d36f4faab409a890440c4c09a88e4faab54edbc84de93315b4274c2ab14852a74b67334a895449825f48528f46d36a47a51046d36c45465309a886440c5009a88f440c4b4223cd43a2524223cc09a88d4223d741a24903890a4081c53f093a3e08c23d8f6d3d8f2a3d8f29),
      (19, 0x5dcc245daac510cb4d10a9075828ac10cb2c63def510cbe35faafc10aa4010cae410a7975b0cfe5a91565a9152590c575828c010cb2b63d8d5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48608 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48609 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (9, 0x66a1f165b8b357af9765b82d65b81665b8ac65b7b730b6c1640b01)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48610 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (85, 0x10cb4710a8fc10cad610a7846bbb0110c99d185f7275c2232cc3f610a7826bbb022aab2574c2202da2f56bbb0510cb2873631110cbdd72c3fe10aa3810cad510a7836bbaff10c99c185f70712b226bbb0310cb2769e74810cbdc70330f10aa370115952215a12118092118080ace320816536e45da1d53ae1d53b46f45c108165209a8760ace3509a87a08165107dab869e74f15b35009a8794852ab69e74c03890613822e6e45d36e45d547a5451d53af45465510cbc96d0c3c6ae4df4eecc46cf2590acda30acdb66ae4ed6cf25a09a80107daa7063cf46bbb264851f96ae4cb10c9f710c99e07d99669e6b869e6be6851f80388b66732470115a5000114)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48611 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48612 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x30b6ef30b6bb311d26311d2b311d30311d32)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48613 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48614 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 2, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (42, 0x821deb81b7cb2215aa4fa9a98032b20818117f9b4e7d4c647c5c737c5c740acd377b6fda506cde7b6fd97ed6a50acd3c7d4d917c5d667b6fd67ae0fc79dacf09a80f09a80d4edbb44ec3904851f778e8654edb5377f3bf6851ff4a893049824c09a80e4223ea063cf64223f641a2454223f54223f77622660388bb000116)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48615 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] 6 55 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (41, 0x872c495dcbbd5daa0910ca0365b7bd311d4265b7bb311d405829845dcb9c86e8f7672fb95da84158290a57afa2422fb9422fb80115b865b83165b81a85cda75da9fa5da9e3579c9c311d3c30b6a90115b4081812063cf581b7e681b7ea5da83e843e370115cf0817ff0115ce0817fe4ec39b063cf38335d94fa9c1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48616 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48617 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48618 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (25, 0x8aa8ea5da82d843e3a8aa97901165e0818248b8f308887ef01166b081823063cf810a7340114c410a6d90116660116640818210818228aa8e85da851843e3b3a07493a0748890e868887f5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48619 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48620 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] 7 95 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x10a7350114c510a6da011665)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48621 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 4, 1, 0, 0, 4, 2, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48622 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 3, 5, 4, 1, 0, 0, 4, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48623 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 3, 5, 4, 1, 0, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48624 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 3, 5, 4, 1, 0, 0, 4, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48625 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 5, 4, 1, 0, 0, 4, 2, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48626 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 5, 4, 1, 0, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48627 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 5, 4, 1, 0, 0, 4, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48628 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 4, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48629 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48630 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 3, 5, 4, 1, 0, 0, 4, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48631 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 3, 5, 4, 1, 0, 0, 4, 2, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48632 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 5, 4, 1, 0, 0, 4, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48633 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 5, 4, 1, 0, 0, 4, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48634 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 5, 4, 1, 0, 0, 4, 2, 0, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48635 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 4, 5, 4, 1, 0, 0, 4, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48636 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 5, 4, 1, 0, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48637 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 5, 4, 1, 0, 0, 4, 2, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48638 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 5, 4, 1, 0, 0, 4, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48639 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 5, 4, 1, 0, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1215
