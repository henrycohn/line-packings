module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0045

private def images : List Nat := [
  0x151563008c8a66e12212200ce5d6cc10206a2257595af141127180465aab34257200486be8a35a15200486be4a6ad2385eb3710069ad23756f16100600948b388c89e750104ab38c8836b31491471804646ebaad23836f37100681802ad9c464d2b0114c8184893ef5011cc408d0aaef2bad23836b371006000c2aba126956902d23836b37100661a172004893e8a819931008ab3e88332911008a7de48aa8807de4c8a467bad23756716100682d2375eb3610067a8808d2cc9a467ba8807ca8c8a467928807d2cc8a467122573008a7c68c01154309127b6f09ad23752f16100612215200ce5cecc01196408ce9aeb0aad2375a7161006008d05118eaa676928807de8c8a467a28808d98e9a467009126115479e3602d237567161006008cea288c9a637628808d2ce9a467a28807cacc8a467028807ca8c8a467028808d18e9a467b48807d14c8a46701257309106aeae950807d94c8a46700a165111269df4b9e4d8be881008aa8eeb8a66e3008c0384661148a5e3379e8d9c6c81008a502d47119138d33754804cd8ab44e3702d311a15595a81a5d79d586011517d0808d94c9a467122cf011519d586bc8807d14c8a467002926114f38d31048807d14c8a46700254309106956e339931008a8de8848e8f9c6ca200cc202ce5329348cf104a173090d2aeae05ab3119cb2b60803af511a0b2b6488a8486100675eb37d0049204685d6da01d0b288c48cf38a8809d98eaa4678a804a204695daf051f722a271a66c052ef1224d2ae06339951008a9c6c8a28049204685dafab8804cd8ab44e303ab72326919e2ab28486100675671bc804820467556d03a765118919e34ab804bc0c2449ab01296309127b570950048204675d6db3804ac0c2449ab02a9630912795b033a15200486de4a12212200ce5deac58e696deae200d048ed15d66c200ce48e715deac200ce48e715d6cc200ce202cc92a9148cef550486100675a7114a17200ce5a6ac00a926115679d31550486100675e7199ea97c6cc2004a0308a7184885eb375804ac0c2449ab91a97200486be2a530487100685eb398ed15a6ac200ce550049204685daf02848610067567104804820467556d952ef0090d2ae060104ab40c893db501848b308aa3e33010d0b2848a35f3121568180474ead0308a8184893ef583804bc8c2451abacd961a5c401a0bb38804cd8aa44e312004ada0674d6d0188c9204aa45f703804ac0c2449ab12004bca067556d12006bd14464e2f638804cecaa44e3038804cd8aa44e3010c29d9d0ab569010c2aba12bb5695584871006836b32018ea2ad348cf1740804d58ab4ce30280492046855af,
  0x408049b8cca5e2bb9e916be4a2004848e915cecc200ce99ed56be2a20048338029d984552292018a9bad489c69120c06ca0eb5565010c29b1d0b5569340406c90aa5de5338405d60895da5010c28d18eb4d69548048204675aad120807d14cb4e272028a8b2d279c69120807c94ca5e27011027c950b55a73b6157de481008a1a6d37c68c3008a349142004a7c6cc301029d9d0ab4ab34a1650804626afaa8048204675a6d69ed193e8a2004869e8f85e4a200485484861006752f1b01448b29279c69981448b2d479c69701449b2d489c69a01447de5069c6979e916de4a2004888e6965aab71804901447d6d069c695484861006756f1601448da9279c6989ed36be8a2004899ef1626af50804a01448b2d279c6948eeb74ead818040088ab41cc99d3598ea9646eb7180448eab74eed81804601449bad489c69001448b29279c69acdd62ae060090d30102aba12bb4ab5504871006836f3101c692216aacad30184ac1d69a46b1014482254bbced7a80492046856ed9280482046756edba8048204674ead12804ac10675a6d028048204674ead0104ab38c8855b310144ac112bbced508807de4ca4527928048204675aad550048204674eed5300492046856efa28048204674eed73004ac0c244aeb139103008a95e8ca9e0d7de481008a902f022a8f38d2c89e8f4ceca1008c48eab8cece3008c819d51008c4ceca81a57200486be8a8be6755aa9610021024871a176957501046bd148935f101046b3148a3e33201cc91a1548d77331d52004885e4a339911008aa5e48548807de8c8a467548807d2cc8a467aad2375e71610060088ab38cc8a675550807cacc8a467558808d18e9a467121d5200cc9c6caa48807d94c8a467011d6408d05b6b279e4d8de881008a202d47315138d332028a732d138d33202f262a8f38d3195c04820467556da48048204675d6d95804820467556d758804cd8aa44e3102547191069577a28486100675e71102d0619d559533011c69d990aac6901206ab1d2bac695580492046855af351911008a7de48a80c2bba126956992d23836f571006359931008a8be88700c2bc254695697ad23936f581006700c2ada126956989e4db3e881008a79e0da5e481008aa8de985a4c3008a78e2995e8c3008a88e697de8c3008a0508a6184875a71b8e297d64c3008a121543008c8cece141123008a7de8c]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1800 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1801 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (80, 0x29a46429a4622833492768ab262e82253349242864224bd3224b1e242e7a231452222a2c0f5d642136a30dcd2f20c7071f291607cdc01eef9007cd901c4d2e12d50e11d55d1d091e07cd801d08d81c4d2f1936a301dd64099a7807cdc61bb8e807cd950683cc045ad31a5ac51930511a59a918bdb31936a418bd5f17023e1681030f5d6207cdc11575d407cd921454e901dd6707cdbf13f63b07cd8f12d54111db8511df94100d0b07cd8607cd7e0f5d630f5d650e77a30dcd2d01dd6501dd630c996d07cdc7083c020b4a700a03ca099a7907cdc5083c1a07cd940683cb054aa9045adb035b85024d8601dd6100833e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1802 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0x2d1045224b4124313e2228f42c96562b4d272a3d341f2973)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1803 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (69, 0x3c376c3b9c9c423ad22e4e1f4221e134bdd94107c02c979c33ce213127723094800dcd2b22285f2308f32e4f4a2228a6400e9d3db2be3db2bd2c979b3f1f113e970a3d9db63d9db53966683c37613b9c9e379c33379c31379c32361c33361c2f3094853a55e639668d38c1a3379d69379d93379d91361b27361d93361d8f353ecc35421f2e4e1e33ce2233ce2333ce201f296f34beae34be2534bdda2c979d2c979f321db3321db6321dba33ce1f3127733094813232be3127683094820dcd2c2f48051f29602e4f4b2e4f491f296c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1804 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1805 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x481d46481d45481d444615e14615df498d103095e13095e23095e44615d84615d74615d6481d474615de3095e33095d83095da3095d93b9d444615e43b9d453b9d474615e24615e3478d103095df3095de4615d94615da3095d6440119458106440118430106)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1806 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (16, 0x5021e64fa9704edaab4ac8041d08e91d08e21d08e81d08f44d421f18bd394cbd3418bd364bcf4918bd374ac80518bd38)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1807 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (21, 0x481c9c46147f461481461480541477461478461482481c9e461485361c3252179e52179d52179f52179c52179b52179a5217995309895217985189ac440103)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1808 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 6, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x671dae394158671d9d3941a339416d6616ec379d686616b7379d8f379d8d361b26361b25361d92361d91361d905d16b35c3dbd5d16e95c3d396518345c3e9f65182f6517146516cd5c3eae5c3e255c3dda3534785c3ea85c3e1e5c3dd6651833321db265182e321db5321db76516cc5c3dd95c3dd56517133232bd3232bf5c3d0d5c3d935d16b25c3dbc5d16e85c3d385c3d6b5d16af5c3dba5d16e65c3d375c3d6a648866630f4b5f2a2d5f27745d16ae5c3db95d16e55c3d365c3d69622715610dc21d0de35a024829a4675d13126094525f2a2c5e1c775d168a5d16e75d16b12136a45c3db35c3d5f5d16b05c3dbb5bb12c5600da5a023e5a024157182b583d3f5716f25916e1583d2a57182c5716f656011c55033656011b55033e55033b),
      (43, 0x6d98cc68376c6837a168379a6c18d16b11db5f27586513636927734221e56927fa6513626927726927f96927e55d13435f27545f27a25d13425f27555f27a36613486927686927be6a13103f1f126616eb3e970b6616b63d9dba3d9db96837916927dd683790671b3868376168377366134a379c2f379c2d671b37361c31361c30)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1809 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1810 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x34bdd6321db4321db8321db9314b173127fa3232c03127be795ad72f48041f295e795ad6895aab1f296a8818d13c37913c379a3c37903127dd8711e58711e686859c4221e385870834bd0d34bd933127e522286029a4687e313e5f4b41224bd4224b1f222a2d848aae8305be5f4b428286fc2228a72228f57849847849851d092a1702485f4b1f5f4bd481b1d12228f3808aae795ad47fa9701f297129a46529a466299f9d7e2e7a5f4b1e5f4bd37e2864224bd25f4b1d5f4bd27d9c777c8dea7baaf37a9f9c7959a9213051795ac5795acd1f291478495978495a1d09225a03b117024173d98f77c0257459cf13c6b47646ab7459e97459cd7459e5100d01759044745af273d990723d2a0f5d6171cd86705b85705b846f04596e045c00833b),
      (41, 0x3c37a14221e4694b174221e234bdd5694b163127f95f4aec22285e5f4aed2228a53db2c03db2bf8f1eb53e97093d9db83d9db76851923c3773379c2e379c30361c2e361c2d8e5bbd8d608338c16d379d67379d8e379d90361b24361d8e361d8d3534778c21e68b62398a6240795b2b795b501f296d34bea834be1e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1811 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1812 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x9d21e3a711e6a61423a42972a514ada42973a42971a61420a4296ba514aaa4296ca4296aa514ac5f28f45f28f3a514a95f28a65f28a55f28a75f28f5a61487a6141fa4295fa514a8a42960a4295ea514a75f285f5f285e5f2860a6140ca61489a61422a61488a61421a42915a514aba42916a42914a21772a217a3a39265a21773a217a5a21789a217a4a21788a13e98a007c09f16569e8e9d6088f34615db4615d34d3ecb4d3ecc94296e18bdbd98979e9d3ad222275899947f96cd2996cd2794295f18bdb99897984bcf4c4bcf4b94296b18bdba9897999c90459b8f4b9a89894bcf4a2227559994781c4d291c4d2c94297218bdbc98979a1c4d2b22275497947791550e96cd2e96cd2895470794291518bdbb9309ac92472891554190be98),
      (38, 0x4d34764d34774d34789d21e49d21e5b16b231a5ad418bd69adecd51a5ad618bd6ab0b1d1222774224aed2227a3af6b231a5ad718bd6b224aec2227a2aeaaf2aadad3adecd61a5acdac312caba7a9abcaf2083d4caadadba9ecd1a61424a4296ea514afa4296fa4296da891fc9d21e19d21e2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1813 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 9 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0xb48708b31eb58305b8b29f11b29f12)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1814 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1815 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1816 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1817 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1818 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0xb54dc1b896f2b7bd3fb54dc7b697a3b54dc2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1819 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (11, 0xb99487b54dc0b99488b54db7b54dbfb697a4b54dc6b99489b54dc4b54dc5b697a5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1820 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 5 13 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1821 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1822 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1823 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1824 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 7, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (22, 0x11dd3fb54d92c775d4c646b4c559cfc496e1c3ca70c21265c09833c19dae379b26bf96ecc09834bf96ebbef5c611dfe5100cedbd811cbb75a9bc467bbb1689ba75d1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1825 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 7, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (91, 0xdc98ccdb91fcc096ccc09362da2715c094a7c094a9d18de3c09713d685b8d988d2c0982ec19b38c19b37bf934ad88b8ec19d9dd988d0379d92d88b8dbf96b7c094afd188e9d78cf6c0982fc09714c096cdd78cf4bf96b6c09363bf9348c094a8d188f4c094aad188e8d5a468c094acd685bed24985d1892ac094add188e2d5a463d5a462d5a464d5a466d5a465d5a467d48dead385b47bb518d188b4b54d80cdd55dd188d8d1891ed2495ad18922c094abd0b517d0b5181d08b4bd80dacddfe5c98cedb54d78cddfe6c98d08cddd3f1454d1cf7214cddf93cddb8411df93100ceec98ceece88ddb54d7eb54d86cddf94cddb85c98d0bccdf9ccadaf2cb9044c559e5cad9cdc98d01b7bd2ac8807abd811b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1826 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 7, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1827 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 7, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (40, 0xb99424b996b3e211dbb9941fb996aeb99420b996afe18866b99342d24984b99423b996b2b993437bb517b54d90e0ef90d24959b99421b996b0ba75c6b54d87df75bdde7214b54d8fc6763bc56cc1c559e9b69788b996e9b996e5b996e6b996e8dd9310b54d95b99422b996e7b996b1c3c727b54d94b69789)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1828 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 5 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1829 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1830 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (37, 0xf00dc2e90de7efb8e8d0aaf2d0aaf3e7968ad59f9de79312ee8de4053be9e90de8ecbc1a052706ecbd4cea5990edbd2ab8982cb896f6e90de4ecbc02eb27a9ea598fb8982be90de6e8124de90de9e81251e61a78e7940ce6199de61a79e58b12b89773e4196db89772e398dee398df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1831 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 9 46 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xf19f9c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1832 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 0, 0, 0, 0, 0, 0] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1833 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 4, 1, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1834 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 1, 0, 0, 0, 0, 0, 0, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1835 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1836 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1837 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1838 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1839 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xf28bc5)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0045
