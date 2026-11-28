module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0173

private def images : List Nat := [
  0x151563008f6453312212200cd72eb610206a224ebacad141127180a232d5342572004b435f435a152004b435f26ad2385ea79b8809ad23756e78b08000948b3894644f30104ab38d2441b5149147180a23237aad23836e79b88081802ad9ca232690114c81854449f7011cc408d385577bad23836a79b880000c2aba08934ab02d23836a79b88061a172004b449f48199310089559f4332911008953ef2aa8807de4664523bad23756678b08082d2375ea79b0807a8808d2c664d23ba8807ca8664523928807d2c664523122573008d53e34011543091193db79ad23752e78b08012215200cd72e7601196408d174d75aad2375a678b080008d05119775533928807de8664523a28808d98674d230091261157a3cf102d23756678b080008cea289664d31628808d2c674d23a28807cac664523028807ca8664523028808d18674d23b48807d14664523012573090f83575950807d9466452300a1651115934efb9e4d8be8b40804a8eeb8a66d718040384661152452f179e8d9c6cb40804502d47119289c69754804cd8255a27702d311a09aacad1a5d79d5903008a7d0808d94664d23122cf011478ceacbc8807d14664523002926115079c69048807d14664523002543090f834ab3399310089546f448e8f9c6cd51006202ce532909a46704a173090f6957505ab3119c9595b003af511a09595b28a8486101233af57d0049204c342eba01d0b2892624678a8809d986755238a804a204e34aed051f722a2d38d33052ef1224769570339951008954e36a28049204e342edab8804cd8255a2703ab72326b48cf1b28486101033ab3bc8048204c33aab03a765119548cf1ab804bc0ca1224d012963091193dab950048204c33aebb3804ac0ca1224d02a963091193cad33a152004b436f212212200cd72ef558e696deb17100648ed15d66f6100648e715deaf6100648e715d6cf61006202cc92a8e8a467550486101033ad314a17200cd72d3500a9261150b3ce9550486101033af399ea97c6cb610020308a71852442f575804ac0ca1224d91a972004b435f15304871012342f598ed15a6af61006550049204e342ed028486101033ab3048048204c33aab952ef00907695700104ab40d4449ed01848b3092551f1010d0b2852451af121568180c23a750308a81854449f783804bc8ca1228dacd961a5ca200d0b38804cd825522712004ada0c33a6b0188c920565522f03804ac0ca1224d12004bca0c33aab12006bd14e23271638804cec255227038804cd8255227010c29d9c8855ab010c2aba0895dab5584871012341b52018ea2ad09a467740804d58255a67028049204e342ad,
  0x408049b8ca652f1b9e916be495100248e915cecf6100699ed56be2951002338029d98822a912018a9bac8a44e3120c06ca0475aab010c29b1c885aab340406c904552ef338405d60444aed010c28d18875a6b548048204c33ad5120807d14665a712028a8b2c893ce3120807c946652f1011027c94685aad3b6157de4b408041a6d37c68b61804349142004d53e36301029d9ca855a534a165080e23135aa8048204c33ad369ed193e895100269e8f85e4951002548486101033a97b01448b28893ce3981448b2c8a3ce3701449b2c8a44e3a01447de48834e379e916de495100288e6965aa55b8c0901447d6c8834e3548486101033ab7601448da8893ce389ed36be895100299ef1626a57a840a01448b2c893ce348eeb74ea56c0c00088ab41d464ce998ea9646e55b8c048eab74ee56c0c0601449bac8a44e3001448b28893ce3acdd62ae0c3004830102aba0a95da55504871012341b7101c69220cb556530184ac1cab4d23101448224ca5de77a8049204c342b7928048204c33ab7ba8048204c33a7512804ac10c33ad3028048204c33a750104ab38d2442ad10144ac10c95de7508807de4665229928048204c33ad5550048204c33a77530049204e342b7a28048204c33a7773004ac0ca12257139103008d54af4a9e0d7de4b40804902f022a8d79c6989e8f4cecd5080448eab8cecd71804819d51008b6267681a572004b435f48be6755aa34b0801024871a14bb4ab01046bd150449af01046b3152451f1201cc91a16aa46b331d52004b442f23399110089552f2548807de8664523548807d2c664523aad2375e678b0800088ab38d464533550807cac664523558808d18674d23121d5200cb64e36a48807d94664523011d6408d382db579e4d8de8b40804202d47315289c692028a732d289c69202f262a9079c6995c048204c33aaba48048204c33aeb958048204c33aab758804cd82552271025471916834aba28486101033af3102d0619d2aaca9011c69d9888556301206ab1c895d63558049204e342ad351911008953ef2a80c2bba08934ab92d23836e7ab8803599310089545f4700c2bc248a34ab7ad23936e7ac080700c2ada08934ab89e4db3e8b4080479e0da5e4b40804a8de985a4b6180478e2995e8b6180488e697de8b618040508a6185043ad3b8e297d64b61804121543008f64676141123008d53ef4]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6920 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (80, 0x29a46429a4622833492768ab262e82253349242864224bd3224b1e242e7a231452222a2c0f5d642136a30dcd2f20c7071f291607cdc01eef9007cd901c4d2e12d50e11d55d1d091e07cd801d08d81c4d2f1936a301dd64099a7807cdc61bb8e807cd950683cc045ad31a5ac51930511a59a918bdb31936a418bd5f17023e1681030f5d6207cdc11575d407cd921454e901dd6707cdbf13f63b07cd8f12d54111db8511df94100d0b07cd8607cd7e0f5d630f5d650e77a30dcd2d01dd6501dd630c996d07cdc7083c020b4a700a03ca099a7907cdc5083c1a07cd940683cb054aa9045adb035b85024d8601dd6100833e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6921 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0x2d1045224b4124313e2228f42c96562b4d272a3d341f2973)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6922 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (69, 0x3c376c3b9c9c423ad22e4e1f4221e134bdd94107c02c979c33ce213127723094800dcd2b22285f2308f32e4f4a2228a6400e9d3db2be3db2bd2c979b3f1f113e970a3d9db63d9db53966683c37613b9c9e379c33379c31379c32361c33361c2f3094853a55e639668d38c1a3379d69379d93379d91361b27361d93361d8f353ecc35421f2e4e1e33ce2233ce2333ce201f296f34beae34be2534bdda2c979d2c979f321db3321db6321dba33ce1f3127733094813232be3127683094820dcd2c2f48051f29602e4f4b2e4f491f296c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6923 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6924 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x481d46481d45481d444615e14615df498d103095e13095e23095e44615d84615d74615d6481d474615de3095e33095d83095da3095d93b9d444615e43b9d453b9d474615e24615e3478d103095df3095de4615d94615da3095d6440119458106440118430106)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6925 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (16, 0x5021e64fa9704edaab4ac8041d08e91d08e21d08e81d08f44d421f18bd394cbd3418bd364bcf4918bd374ac80518bd38)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6926 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (21, 0x481c9c46147f461481461480541477461478461482481c9e461485361c3252179e52179d52179f52179c52179b52179a5217995309895217985189ac440103)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6927 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 6, 3, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x671dae394158671d9d3941a339416d6616ec379d686616b7379d8f379d8d361b26361b25361d92361d91361d905d16b35c3dbd5d16e95c3d396518345c3e9f65182f6517146516cd5c3eae5c3e255c3dda3534785c3ea85c3e1e5c3dd6651833321db265182e321db5321db76516cc5c3dd95c3dd56517133232bd3232bf5c3d0d5c3d935d16b25c3dbc5d16e85c3d385c3d6b5d16af5c3dba5d16e65c3d375c3d6a648866630f4b5f2a2d5f27745d16ae5c3db95d16e55c3d365c3d69622715610dc21d0de35a024829a4675d13126094525f2a2c5e1c775d168a5d16e75d16b12136a45c3db35c3d5f5d16b05c3dbb5bb12c5600da5a023e5a024157182b583d3f5716f25916e1583d2a57182c5716f656011c55033656011b55033e55033b),
      (43, 0x6d98cc68376c6837a168379a6c18d16b11db5f27586513636927734221e56927fa6513626927726927f96927e55d13435f27545f27a25d13425f27555f27a36613486927686927be6a13103f1f126616eb3e970b6616b63d9dba3d9db96837916927dd683790671b3868376168377366134a379c2f379c2d671b37361c31361c30)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6928 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6929 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 3, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x34bdd6321db4321db8321db9314b173127fa3232c03127be795ad72f48041f295e795ad6895aab1f296a8818d13c37913c379a3c37903127dd8711e58711e686859c4221e385870834bd0d34bd933127e522286029a4687e313e5f4b41224bd4224b1f222a2d848aae8305be5f4b428286fc2228a72228f57849847849851d092a1702485f4b1f5f4bd481b1d12228f3808aae795ad47fa9701f297129a46529a466299f9d7e2e7a5f4b1e5f4bd37e2864224bd25f4b1d5f4bd27d9c777c8dea7baaf37a9f9c7959a9213051795ac5795acd1f291478495978495a1d09225a03b117024173d98f77c0257459cf13c6b47646ab7459e97459cd7459e5100d01759044745af273d990723d2a0f5d6171cd86705b85705b846f04596e045c00833b),
      (41, 0x3c37a14221e4694b174221e234bdd5694b163127f95f4aec22285e5f4aed2228a53db2c03db2bf8f1eb53e97093d9db83d9db76851923c3773379c2e379c30361c2e361c2d8e5bbd8d608338c16d379d67379d8e379d90361b24361d8e361d8d3534778c21e68b62398a6240795b2b795b501f296d34bea834be1e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6930 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 3, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6931 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 3, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x9d21e3a711e6a61423a42972a514ada42973a42971a61420a4296ba514aaa4296ca4296aa514ac5f28f45f28f3a514a95f28a65f28a55f28a75f28f5a61487a6141fa4295fa514a8a42960a4295ea514a75f285f5f285e5f2860a6140ca61489a61422a61488a61421a42915a514aba42916a42914a21772a217a3a39265a21773a217a5a21789a217a4a21788a13e98a007c09f16569e8e9d6088f34615db4615d34d3ecb4d3ecc94296e18bdbd98979e9d3ad222275899947f96cd2996cd2794295f18bdb99897984bcf4c4bcf4b94296b18bdba9897999c90459b8f4b9a89894bcf4a2227559994781c4d291c4d2c94297218bdbc98979a1c4d2b22275497947791550e96cd2e96cd2895470794291518bdbb9309ac92472891554190be98),
      (38, 0x4d34764d34774d34789d21e49d21e5b16b231a5ad418bd69adecd51a5ad618bd6ab0b1d1222774224aed2227a3af6b231a5ad718bd6b224aec2227a2aeaaf2aadad3adecd61a5acdac312caba7a9abcaf2083d4caadadba9ecd1a61424a4296ea514afa4296fa4296da891fc9d21e19d21e2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6932 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 9 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0xb48708b31eb58305b8b29f11b29f12)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6933 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6934 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6935 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6936 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6937 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0xb54dc1b896f2b7bd3fb54dc7b697a3b54dc2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6938 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 4, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (11, 0xb99487b54dc0b99488b54db7b54dbfb697a4b54dc6b99489b54dc4b54dc5b697a5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6939 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 5 13 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6940 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6941 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6942 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6943 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 7, 4, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (22, 0x11dd3fb54d92c775d4c646b4c559cfc496e1c3ca70c21265c09833c19dae379b26bf96ecc09834bf96ebbef5c611dfe5100cedbd811cbb75a9bc467bbb1689ba75d1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6944 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 7, 4, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (91, 0xdc98ccdb91fcc096ccc09362da2715c094a7c094a9d18de3c09713d685b8d988d2c0982ec19b38c19b37bf934ad88b8ec19d9dd988d0379d92d88b8dbf96b7c094afd188e9d78cf6c0982fc09714c096cdd78cf4bf96b6c09363bf9348c094a8d188f4c094aad188e8d5a468c094acd685bed24985d1892ac094add188e2d5a463d5a462d5a464d5a466d5a465d5a467d48dead385b47bb518d188b4b54d80cdd55dd188d8d1891ed2495ad18922c094abd0b517d0b5181d08b4bd80dacddfe5c98cedb54d78cddfe6c98d08cddd3f1454d1cf7214cddf93cddb8411df93100ceec98ceece88ddb54d7eb54d86cddf94cddb85c98d0bccdf9ccadaf2cb9044c559e5cad9cdc98d01b7bd2ac8807abd811b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6945 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 7, 4, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6946 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 7, 4, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (40, 0xb99424b996b3e211dbb9941fb996aeb99420b996afe18866b99342d24984b99423b996b2b993437bb517b54d90e0ef90d24959b99421b996b0ba75c6b54d87df75bdde7214b54d8fc6763bc56cc1c559e9b69788b996e9b996e5b996e6b996e8dd9310b54d95b99422b996e7b996b1c3c727b54d94b69789)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6947 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 4, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 5 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6948 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 4, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6949 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 4, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (37, 0xf00dc2e90de7efb8e8d0aaf2d0aaf3e7968ad59f9de79312ee8de4053be9e90de8ecbc1a052706ecbd4cea5990edbd2ab8982cb896f6e90de4ecbc02eb27a9ea598fb8982be90de6e8124de90de9e81251e61a78e7940ce6199de61a79e58b12b89773e4196db89772e398dee398df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6950 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 9 46 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xf19f9c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6951 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 2, 2, 1, 1, 0, 0] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6952 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 4, 1, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6953 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 1, 0, 2, 2, 1, 1, 0, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6954 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6955 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6956 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6957 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6958 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xf28bc5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6959 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0173
