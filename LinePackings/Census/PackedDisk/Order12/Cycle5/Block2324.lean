module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2324

private def images : List Nat := [
  0x819d510092bad8981a572004eaad0d83a465de840090d5304871016a48d01024871a04552ed01046bd14c7411212006bd1528388c01046b314e84914201cc91a0255aa9331d5200569ad1033991100969a554548807de8811991548807d2c811991a29027da4401a0d0088ab38c895191550807cac811991558808d188119d3121d5200d0bad93a48807d94811991011d6408cca4e0b71aac942e02292371a6c85aa022923202d47314244a272028a732c244a27202f262a82441e7754804cd903095695c0482054530cea480482056530ce75804ac0d3628489580482054530ce758804cd9030954102547190455a0da284861016940ce5500492056638d0102d0619c444aab011c69d98a1221501206ab1ca122575580492054638d035191100969a54fa80c2bba045224d9a9028b2c401a8f8a804a2056638d2359931008eaa551700c2bc2445228d729029b2c401a9103a765118685523700c2ada045224d81a6cbbaa0229238a84861016a48ce71a2cada6022923a09c88de60229a770a089daa0229a7a280492056638d0b284861014940ce80a4875aa0229a70508a618579410eb0a0875260229a71215430092bbd911411230096ab54f151563008893d9112212200d4bb5cb5504861017940ce10206a224463aeb1411271817a288c342572004eaad0d35a152004e9ad0d629028da8401a4f5504861016940ce929027d2c401a0d0284861014940ce00948b38869519101848b308e849540104ab38cca49100308a8184eb51121491471810b288ca29028b2c401a4f81802ad9d24288c0114c8184eb511283804bc8d562848011cc408cab4e15b29028b28401a4f000c2aba045224d029028b28401a4f0280492054638d061a172004eaad12819931008eaa55633291100969a54f3399310096aa551aa8807de481199104a173090aa3da505ab3119cc8a56503af511a0c9a565b29027d24401a0d8a9027da8401a4d7a8808d2c8119938a8809d988119d5ba8807ca8811991051f722a28934e33399510090ba553928807d2c81199103ab72326682d231225730090ab54f011543090cb464f929027d6c401a0d12215200d2bb5cb0308a71856a491033a15200569ad0d01196408caa45d3a29027de4401a0d008d05118895dd514a17200c8a35cb928807de8811991a28808d988119d3009126114685e8f029027d24401a0d008cea288885993628808d2c8119d3a28807cac811991028807ca8811991028808d188119d3b48807d148119917d0808d94811993bc8807d14811991052ef1224a89da5012573090aa3e0d950807d9481199100a16511067564d048807d14811991,
  0x50804920d463a16bc2542b5077a8400184aac10e23257300486114e84a97008ce9220a232d5011428b28e32257b8806920907315490806a209073156b0806920907315400806920907315403ad511a0c9a565a8804820d2531d6b8806928904399404af5229e8834e390804820d4531d690806a289043996052f32322672d2301048a30d2541d634004a20527315600804820d2531d412806a3092441d6010469291463a160088c9215033a970088a7199044a970080692890439940121711a4eaa56d011d511a0c9a6ebb44809a988119d5b54048184e6291248eb79adc56c0c0202f5549e8834e385c4871812a288cb5448718109288c8d9027aa8401a4dbd1027aa4401a0d0128f1225689dab001d511a0c9a565054048184e6291200255229e8834e30028f1224a89da5bc0049184e62914bd0808a988119d3012d11228a99ded48ed49c5877a880202965322674d23050808a988119d3002932322672d23000808a988119d320048a30d2541d6a88049b8d042996b08049b8d042994008049b8d042994408049b8d682994b1ab063a601216540ab054ae0339a591af463a0012165338029d9958208a010c29d9cc522152018a9bac612291120c06ca14511d6010c29b1d452216340406c91671154338405d61661112010c28d192521d65480482057a30ce120807d152819962028a8b2c61224f120807c95681994011027c95461a163323475a6022923122f2742a0229a73491420050bb54f301029d9cc22a1534a1650808a388caa80482057930ce61af09baa01216561aae8da60121655484861015b40ceb01448b2861224f981448b2c61228f701449b2c612291a01447de461220d71ab065a601216580a486de860114f901447d6c61220d5484861014b40ce601448da861224f81af263aa0121650104ab40ce6511291ad06a282011cba01448b2c61224f40aca7ca86011910088ab41c64519390a886c2c60114f40a8a7cac601191601449bac612291001448b2861224facdd62ae034b0c030102aba0c22a57550487100cb48d0101c69220a232d530184ac1c812ad3101448224e332977a80492054b30d09280482054b30ceba80482052a30ce12804ac117930ce1215681812a308e0280482052a30ce0104ab38d46491010144ac10e33257508807de50419949280482057a30ce5500482052b30ce5300492054b38d0a280482052b30ce73004ac0d3b28481391030096ab552a1a2c75a6022923902f022a82435e781aae44ae02316340a8a84ae0231e7]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92960 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (21, 0x61c9c05147f051481051480071477051478051482061c9e051485041c3202179e02179d02179f02179c02179b02179a0217990309890217980189ac000103)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92961 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 6, 3, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x211dae204158211d9d2041a320416d1f16ec1e9d681f16b71e9d8f1e9d8d041b26041b25041d92041d91041d901016b30f3dbd1016e90f3d391c18340f3e9f1c182f1c17141c16cd0f3eae0f3e250f3dda1d34780f3ea80f3e1e0f3dd61c18331b1db21c182e1b1db51b1db71c16cc0f3dd90f3dd51c17131b32bd1b32bf0f3d0d0f3d931016b20f3dbc1016e80f3d380f3d6b1016af0f3dba1016e60f3d370f3d6a1a8866190f4b13aa2d13a7741016ae0f3db91016e50f3d360f3d6918a715170dc2160de30d824815a46710131214945213aa2c121c7710168a1016e71016b11136a40f3db30f3d5f1016b00f3dbb0eb12c0900da0d823e0d82410a182b0b3d3f0a16f20c16e10b3d2a0a182c0a16f609011c08033609011b08033e08033b),
      (43, 0x2b98cc22b76c22b7a122b79a2a18d12911db13a7581c136323a7732821e523a7fa1c136223a77223a7f923a7e510134313a75413a7a210134213a75513a7a31f134823a76823a7be271310261f121f16eb25970b1f16b6249dba249db922b79123a7dd22b790211b3822b76122b7731f134a1e9c2f1e9c2d211b37041c31041c30)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92962 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92963 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 3, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x4bbdd61b1db41b1db81b1db94a4b174a27fa1b32c04a27be3ddad75248043c295e3ddad6515aab3c296a5098d14f37914f379a4f37904a27dd4e91e54e91e64d059c2821e34c07084bbd0d4bbd934a27e542286015a46843313e13cb41424bd4424b1f422a2d490aae4805be13cb424706fc4228a74228f53bc9843bc98516092a3a024813cb1f13cbd446b1d14228f3458aae3ddad444a9703c297115a46515a466159f9d432e7a13cb1e13cbd3432864424bd213cb1d13cbd2419c77408dea3faaf33e9f9c3dd9a91130513ddac53ddacd3c29143bc9593bc95a1609220d83b13a024133d98f39c02534d9cf38c6b43746ab34d9e934d9cd34d9e5360d0135904434daf233d990323d2a315d6130cd862fdb852fdb842e04592d845c2c833b),
      (41, 0x4f37a12821e423cb172821e24bbdd523cb164a27f913caec42285e13caed4228a524b2c024b2bf591eb5259709249db8249db722d1924f37731e9c2e1e9c30041c2e041c2d585bbd57e08356c16d1e9d671e9d8e1e9d90041b24041d8e041d8d1d34775521e654623953e2403ddb2b3ddb503c296d4bbea84bbe1e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92964 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 3, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92965 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 3, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x6aa1e37511e674142372a9727314ad72a97372a97174142072a96b7314aa72a96c72a96a7314ac13a8f413a8f37314a913a8a613a8a513a8a713a8f574148774141f72a95f7314a872a96072a95e7314a713a85f13a85e13a86074140c74148974142274148874142172a9157314ab72a91672a9147017727017a37192657017737017a57017897017a47017886f3e986e07c06d16566c8e9d1488f30515db0515d36bbecb6bbecc5f296e5ebdbd64979e6abad242275865947f61cd2961cd275f295f5ebdb964979866cf4c66cf4b5f296b5ebdba649799699045688f4b67898966cf4a422755659478634d29634d2c5f29725ebdbc64979a634d2b4227546294775b550e61cd2e61cd286047075f29155ebdbb5d09ac5c47285b55415abe98),
      (38, 0x6bb4766bb4776bb4786aa1e46aa1e581eb237c5ad45ebd697d6cd57c5ad65ebd6a8031d1422774424aed4227a37f6b237c5ad75ebd6b424aec4227a27eaaf278dad37d6cd67c5acd7b312c7aa7a97acaf2793d4c78dadb77ecd174142472a96e7314af72a96f72a96d7691fc6aa1e16aa1e2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92966 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 9 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x848708839eb54805b8829f11829f12)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92967 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92968 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92969 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92970 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92971 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x854dc18896f287bd3f854dc78697a3854dc2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92972 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 4, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (11, 0x899487854dc0899488854db7854dbf8697a4854dc6899489854dc4854dc58697a5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92973 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 5 13 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92974 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92975 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92976 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92977 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 7, 4, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (22, 0x8edd3f854d929875d49746b49659cf9596e194ca70931265919833929dae1e9b269096ec9198349096eb8ff5c68edfe5360ced8d811c8b75a98c467b8b16898a75d1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92978 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 7, 4, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (91, 0xae18ccad11fc9196cc919362ac27159194a79194a9a38de3919713a885b8ab88d291982e929b38929b3790934aaa8b8e929d9dab88d01e9d92aa8b8d9096b79194afa388e9a98cf691982f9197149196cda98cf49096b69193639093489194a8a388f49194aaa388e8a724689194aca885bea44985a3892a9194ada388e2a72463a72462a72464a72466a72465a72467a60deaa585b43fb518a388b4854d809e555da388d8a3891ea4495aa389229194aba23517a235181608b48d80da9e5fe59a8ced854d789e5fe69a8d089e5d3fa154d1a0f2149e5f939e5b848edf93360cee9a8cee9f88dd854d7e854d869e5f949e5b859a8d0b9ddf9c9b5af29c10449659e59b59cd9a8d0187bd2a99807a8d811b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92979 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 7, 4, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92980 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 7, 4, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (40, 0x8994248996b3b491db89941f8996ae8994208996afb30866899342a449848994238996b28993433fb517854d90b2ef90a449598994218996b08a75c6854d87b175bdb07214854d8f97763b966cc19659e98697888996e98996e58996e68996e8af9310854d958994228996e78996b194c727854d94869789)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92981 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 4, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 5 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92982 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 4, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92983 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 4, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (37, 0xc38dc2bb0de7c238e8a22af2a22af3b9968aa71f9db99312c18de4c03be9bb0de8bebc1ac02706bebd4cbc5990bfbd2a88982c8896f6bb0de4bebc02bd27a9bc598f88982bbb0de6ba124dbb0de9ba1251b81a78b9940cb8199db81a79b78b12889773b6196d889772b598deb598df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92984 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 9 46 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xc41f9c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92985 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 0, 0, 4, 6, 4, 1] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92986 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 4, 1, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92987 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 1, 0, 0, 0, 4, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92988 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92989 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92990 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92991 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92992 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xc58bc5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92993 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92994 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92995 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92996 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92997 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0xc90741c7876cc88794c88770c88797c7876dc78767c6805e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92998 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 3, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0xe0917bdcad36df8d76db940bde3ab3dd31bcdc8f0fdb88addab9a6d9ad28d8b9a6d7ad28d60d76d58169d402dfd380d7d20169d13ab3ce0f0fd031bccd08adcf117bce2d36cd140bcc02dfcb00d7ca002a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92999 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 5, 4, 1, 0, 0, 0, 4, 6, 4, 1] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (44, 0xe48782f9d4bcf8f591f7538be5538b6f4e14f4c6e1f6d39cf5bc04f4c6faf20bc0f30aaaf30a8df309e6f20bc1f109b3f0008def9d57ef9d55ef9d56eec680ed45b32051d8ec932dec932bec932c041d5a041d58041d59ebc732ea45b60f4f44e91328e9132ae91329e81307e76980e6836be56915e4934be31989e29963e103610803c7)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2324
