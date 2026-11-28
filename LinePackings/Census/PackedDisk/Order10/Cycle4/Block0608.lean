module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0608

private def images : List Nat := [
  0x120103366b2bc06209524bdb000886645e95cc04130ce9ad311200a232713bc041290f9b4f130050435e55cc02311915a5f21008853e276ce0e018489b4ab01844545af4cc04119107b57300082440ed5b804119d36ad3100004625633bc041224f5b4f10100c5450f38d42600903a66f2380c54d1138c06209524c5ed2018a9c4677a004138d09356930202435657cc4041a0d79573230135450f38e067008c1a66a838c0128ad9a48063a6938d700104c5464f3a4806095149df201142440ed9b8488008c3be6b8cd2c201c6129c02426938d6d00940238e98b40403a096ac6712900340ad9b802311935a62f0090453da78cd8e9808a19e28610127260b19c04031c982c6712140238f19b40471a131ada86380454d1138cd07008c1a66a9a5d0201423340a208d04cdaf9262e20142334807326958cf1008c474dab4c404309125b5f19a62e201423340411a137b56900944645e74cc0e218488c9ab0088674e295b4ce8004a2b6699c52c201c6129429008e3a62d019c0230698a880508ce4c66d40a00338ab9b080608d04ae6f019c0128ad8a402400ce2ae2c74d2c20206128114b0807184a000c0128ad7a4004b0807184a201861222f92c80509123bdb08cd8e2010232e337b080408cb008c4549317b4024008c3be2b045ec2010232e5163880408cb64e2e2010232e517b080408cb00082339315b402219937c52b001ed4088032c007b080408cb000035b0064140003080408cb0000d40966011cd9410259804018445412f9b4040090e3b62b0104a43da78cc00100cc2a5ea6cdf0409660124e6c10259804000823392b8b402311105b66f935f040966011af8c902598049c5ea201861220d7c902598049b5f040966012517a880618488b5f240966010403411253da5935f1409660100d7c502598040184464d698bd028008c3be6b20142440ed9ba327a880618487c9b040966011f28a880618486c9f04096601004508ce4c66d8cdea20186120107a8806184812200338ab9b004608d04ae6f6c1f240966011f06c90259804035f0409660100e6c10259804045ea201861220f6c9025980403e2a20186120006b90259804001ea20186121b27c50259804,
  0x90674d91595424008e3c66d7100c9a5633c406709524c5a5610128a5633bc80309524c5ed300824496d7c40462848849e71008684ded5a6127b080408cb2004664df14acc20490d8bcab1181072e692b4c20410d93cab33a00230699a84a9008e3a62d008c44496d7c4403288c9a62f71012626271ac00208d04adaf100c822a717b540208d04cdaf008c4441736bcc0111516bd331180e9ae292b440311524bdb00308e9a4e35c26e4b0808184a71a00128ad9a5328b880508cd6008e3411258c4a4008e3c66d3005074d89594d07004a2b669100ca64931794ce9004a2b629009046497179c4e800cc2a66a700903490d58c040322979c6b6100e9a6271ac04618488be4b031c0228678a0402221372da7008c4549af8a4460220d9acaf02882448ef6c26c8b880408cb64a2e2010232e507b080408cb8c9ec2010232c0c8b880408cb041ec2010232c06111915cd2f3004e64d51494440214f9c4ed]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24320 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 1, 0, 4, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24321 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 1, 0, 4, 5, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24322 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 4, 5, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24323 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 4, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24324 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 1, 0, 4, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24325 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 1, 0, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24326 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24327 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 4, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24328 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 1, 0, 4, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24329 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 0, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24330 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 2, 1, 0, 4, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24331 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 1, 0, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24332 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 1, 0, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24333 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 4, 5, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24334 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 4, 5, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24335 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 2, 0, 4, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24336 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24337 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24338 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 1] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24339 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 2, 0, 4, 5, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24340 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (25, 0xa43d813037c2607484a320088683108cd01e1e543a09206c63f0ce2961613342a17e82068903e2b0121e58203440406850762f00cc56c178a982068703e2ae04c2640784c000798)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24341 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (38, 0x8c38d91871a230e322519248c38b9105e921e1f24102687c38e0f871d1a8c8a321d64703930d46481e0f58381c94763330d46461a8c8e0ec5c81d8b882f1550762e00bc558703920e07231c0e44361c606a3220c8752190eb00ec5bc1d8b702f154180a422e1d68598bb0a8545)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24342 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (4, 0x1303bc22181c961bc123093)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24343 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] 3 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (4, 0x296114501a049c0371330e1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24344 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0xad84715308c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24345 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24346 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (26, 0x4c0e08981d53822ca6e49d8d842d98928e31251e624a343a0991808113010246a05dcd389599b18b3224d8602104c042118929731252a602110c494b1808432fe3725d0ab0b78581630a0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24347 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (25, 0xa43d913039226077452412098a4a148fd88d606c3a095a2e8f634e3141613382a18022608a4368388525650471b204b5f3fe58c7cc850f3a0e9eecc33ce83e77c2f0eb8691c9d2a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24348 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (75, 0xcf73fdbb2f136e4713dd8f0d88ea117481a358455b4634d67429ace85b59d094cb9068267099ee91b52a4d69c802d38fa1a0a5623d0e8580f30cf74a99ee93311e37665264cb62fd92ec231ea52625464c2290d823f5afe70457371c8d61182c269ad1ccd46b154a151557b1052ef3845c67628d5f142c71c854b5b5b563eb430e16885ba3573059987cb33010f39eb2b3338580eb4ae6e3d5999caad2d554b614a7667949496a8acc54b529496a5091ac5628545d4f5276906d252d4a4a72a364d544699a81d2d4a425a9404a38ac93a89120da423dce2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24349 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] 4 2 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x37f326)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24350 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0xe42c09c26683902b93ae1a6e2c301c21c99630a1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24351 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (41, 0x3fd3713dd8eefc68996d191b59d314cb54af82f59a71f3bec9bf7c17b2f64db996c5abd4bdf7a97cac229397f381aef383794786152d61e04e13b8bf13ce7aaab4b19d8cd8a9292e5159889ca8d1d6d233a1abb49d43c2607904c5290542fe4096ba77c2e44c0f01c116d3724eae6c434c893596f0af)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24352 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24353 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (68, 0x9939fd39b3097f480cdd8ae9dbb0332748a73660afe900993a4b32740e6ec57cd293c993a4f3274a6630654c52c297c2dac10f7182413c8a4738b97692d62ac3a4b0c988a6954f06c12124ff96c9e741b8bb8091740be52bbf074956931111240196452461ff2c990e62b1f78de38e9346b1768c97b317521a2aa56c0c51f801877104a42248b04412938825250311061440a4288158825230a204e2094c44129985108b0c1f661c940074965860fb50a1fd6143fa42324e8363030427660628f400ccc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24354 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] 6 62 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (75, 0x1d04d83a093074139b0ba616174aec71ed5bd34ab6c1a47bb2fed0c984b58c545d1d96d82f2d51fb5a193494b00566692ec8de0585d2eb1d73f5e4226c2e94d85d258fd4655e2f96b661dc3927e8724fb0e49feb83ec18928331250a601fdcc49421807f6ad95e55854568adcece6cc09bb09b453f3aa8a42d15b978ac7c75716b2ae2a2d51486a2b743453f4e8adcd4c60c76103a152a45aa30449f313ba784fc166706991e0d2e9903e643549cce68c28fc41289882519104a2e20945441294a29f945fc3ee8604e400390a093c13f1444d38c2cf00c2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24355 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24356 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24357 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24358 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 1, 0, 0, 2, 0, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24359 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 0, 2, 0, 4, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0608
