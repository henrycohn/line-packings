module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0828

private def images : List Nat := [
  0xc25520f2b51200940349954c08e0100ea4c4b6c0c803082341577c914bb5757c8602412711008550cf6de5002044550d19d98e018024488f8d14c008068548b4cdcc100d0449cd2aeb6300507590b2b6540008a1218f3c69301844659117d15220182451d75c8d00104c759133c5542014244997ac0ce0104aa5cd14cd8e0114233a976c1126dd757c8602412700082449955c0ce01182341577c91450ac0239156c0d200940239156c0d22014233a976c11220182341577c914035757c8602412700082339556c11200044651113bd52bce357a8e02312300044550d14cd8e001736c060239270104a659113be92012ae408d2532371228c200d683973a30698de40229e7730699da8022a27012f3718545220d0128e408d2532373428a20056921af33af2408146115120133b31c2342ab20131bd18233a6b9a404646e35d5c620237a298233a69122f57181251191122b77181251191012f58184c5224f122cc200d283975409afb524034165409b7a4a003396533a4a20056821b5abc0454ac76c10233ab04081661152012b37184c52217012f0408ca63a75122f161014919cb2022fbd14233269201f5b494233229201f1bd1461224d20233b31461228f012b78204a619d3012ef9204a61a15b30699ba8022a271228c30090929f7981757184c22217882f46184a221d358a75718104119698aab7181041196582b37184c2221700a6b7181041194982f16184a221d588af46180e41152702ab8184c22257602b37184a2221770af3618104115470a756181041156b0a6b7181041194a0af16180e41152b0a336180e41154b026b7184c22215a8a6b7181041196b02716184a221d598af16180e41154a8a336180e4115698a366180e4115430233b308812a8f80aab718124119661a4a200567221593c801228d3c6ca4cc04656e78bd4240aed81814511d340af5718125119101133b3982552271022fa2888332d3bcc0253eb13a5844d40474ee35b6064cc04646e35d5c6acc40232c93c5eab444022a933bda8332481008ea2a3733aca10090ab1336cc487d6c55c0c033a8a10090b313371a4a20056821b56dc48856477a8806d44885a477a8805c4ceacec34b080332881008e9aa3761a4a200547221671ad0408146115281aad408167115212aae30088b323393c02452ed3c54471ab040816611527dc486d6478a88040aad81812511d6bc4025526f3a58400ab371904542ed009b58190454aef01276719825522900a7671904542ad8dc0454aa77b5027d40454ac76c1025ccd06d6c34b88040a757181051196abc0244aed3c544101f7928883329112ace30088a3233,
  0x201ca64c51bd106010d674d834c68a51016646833be48a1016645433be480184e232095d6d24ac77ac1a0349e5ada6e48d903008a038861220d5de5502844859893cdd4301c2448978d14c10106754938d98a22816646833be4820182548d7ac10e612caa440f9204620182550cfbc910010ce855834ceca0104a95d874c68e100c895c8f8d14c0114244997ac0cebac754c1a0349e5611cab4c11a204610088550cf6de5000904550d19d98e011ca64c11a20460118aa440f9204662ac0240557c8c8008ca231117de923005095c8b4d5cc100ca450919d98e01014645433be4802980240557c8c802c754c1a0349e51009095ccb4d5cc100caa5c914cd8e6101674d433c688008c4659117d15215100232575b8d071190aa40bbc8c2612ce9a40bac0c202882342cd7c914700d6854834cd8a031c2348978d10a019c464c51bd1480118e9a40bac0c21014895cc56d60e000ce854834cd8a800ce95c834d58a2280c74ec33c688008c4759498d1926581474c833c54801282339576c1120104e859493cd940104ca5cc95cdd003890aa40b6c8c24d4779b960341a5024759b960341a50301474c833c5480104c759493c69273016854833cd48000c464c517d1480104e658c95d612acc778b12033965000734b960341a52004c759493c6920000c74c833c5481290034997ac08e2018eb4c4bac0c8010c24498f8d15650980241177c8d42380c55a071a6b2bc9b058e8e200c80088a658d17d1120188255a0f6d1120185095c8b4d5cc008ca450919d98e200c24498f8d156011ccb4c478d148100c4759498d192100c4659117d152200468598b4cdd4000823414d7c91400044751493c5920104e3418b4ced4302024508f9d94c10144650c99d9d00104c551c74ced0101068548b9d9cc00082550cf6c91010104550d19d98e008867590b6d61200044650c95cdd0100ca231117de9261016551c71a670008903390b6de5420186121d75d6132301674d433c68823016551c71a6700100c551c71a67001182550cfbc9100100c74d433c6880184ca448fbc9481010674c91bd18a100c88548fbc94c10088854cb9d9cc3080eb4c898d18a1180eb4c8dac10a100c895dc55d60c12010b54877c94c0104a95cc98d18e0000b6c060239270104a450d19d98e000023408d7c90a200c2551d76c9100118a122cf3c69330082441977c95410086759534c59420046659135d5d0308104488bad9cc008c4441977c9541180895c8f8d14c0288244997ac0ce3081095c8b4d5cc700903498b1a6b6100c85520f2b656008c4551d14cd9671010b544b6c8c80090465a513bd540008a121d13cd95]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33120 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 5, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x452d40452d50452e20452e318a45718bba71a75d50cd2d41964710cd37718a45618bba606245606245706245f06246018a45806245e1792210511f105120f05121016920d141b7715459b139210141b780f9b7713920f0511e90511ea0511f60511f71211bc1211f504537503c54f04537a03c59d0e11c10e11f90298420298410f98810f98800e11c00e11f80e12210da45c0da45d0da45e10cf420cd396113ba500cd040cd395113ba410cf410cd392113ba100cd030cd391113ba00da1040da1050da1060511be0511bf0511bc10cf4303c5b40e11ed0f98760f98750e11ec0da45a0da45b0468300cd3fa0be46f0a460c0467780953f808f5af0746070620ff0621000511b10511a30511a404682e03c60902983b02983a0175d200d0b1),
      (91, 0x2891f92891ed20d3e225d34118a45d18bba920e95525d33618a45518bba5279d261fc5f71212101fc5ec24c5911211bf1211f720d34020d341113ba719655725d3df18bba11fc58f1fc5911211ea20d4f325d4f42669b725d4d71fc6b91fc68324c68518a45b18a4501211a423d05720df2823d07c20eef91fd0591fcfcc1fd0511fcfb720d9e922763b21f2140175bd0775c620ecc11fc9841fc9591e6f901d35171391f11791f81791f91691f514188015459d1391f71418810cd37a1391f61c184115454f1391ea1c18420cd3751391e91791c01791c11691bc063ba6063ba70dbba80dbba918a45e0dbbaa0453770cd2e304537c04537d18a460113ba90be4710cd2e21b64770cd37c18a45f113ba8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33121 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 5, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33122 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] 8 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x3587b1348b34348b33370ed129908f29908e298ff3298ff2360a84370ed0370ed229907d29908229907c299081298fe1298fe6298fe0298fe5360a78360a833587ca348b46348b453587a83587ad348b2d348b32348b2c348b31370ed329908a299089298fee298fed360a8e3587b9348b3a348b39300d832f8e0e2f8e0c2f8dc62f8dc42e062a300d862f8e092f8e072f8dbf2f8dbd2e06282d85d82c86602c865e2d85af2c863e2c863c300d84338e04338e03338db9338db82e06263285a33186383186372f8dd9300d822f8e0d2f8e0b2f8dc52f8dc32e0629300d852f8e082f8e062f8dbe2f8dbc2e06272d85d72c865f2c865d2d85ae2c863d2c863b2b860818bba3298dec18a4522ac5e2113ba3298e2b113ba2298e2a0da107298dee),
      (42, 0x370ed829908c29908b298ff0298fef360a9e370ed7370ed929907a29907f29907929907e298fde298fe3298fdd298fe2360a98360a9d3587c8348b43348b423587a53587ab348b2a348b2f348b29348b2e370eda299087299086298feb298fea360aab3587b7348b37348b36370ed4299084299083298fe8298fe7360a90)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33123 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 5, 0, 5, 5, 4, 3, 1, 0] 6 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (36, 0x408c092f8dcb2f8dca3d8df13f0e2c3f0e2d2f8ddb2b86133d8e283d8df32b864d2f8dda2f8ddc2f8dc92b86122b86183d8def3d8da13d8e203d8e193d8de13e05cb3d8e243d8df03d8df23b0de33c8dec3c8ded3c8deb3b0e293b0e1b3b0e223a809e39064e3885a92b8640)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33124 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 5, 0, 5, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33125 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 5, 0, 5, 5, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (31, 0x48376b429ca1429cab471a00429ca8461255458b0f439495439498439492439410429da3429da5429d9a429da4429d99448d514396ca4396c94396aa429b3d429b3f429b34429b3e429b31448d4f43935f43935d43933f429afb419aec)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33126 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 0, 9, 8, 5, 0, 5, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (60, 0x500e2b4d9f8659aac9513d3f59aadb59aac858211258216656494c5759954596f144bd3e55d12755d12856494b55d1215131f651325251324c5132c35427ec44b0ec512d1d53ad4452ad6e52ad6d511d9a511da5511da3511dbd511dbb449d6a511b34511b3f511b3d500dec500ded500dee4d9f944d9f954f9cda4d9f884e94ea4d9f874c11af4c11a14b1e8d0298394a16aa4a16c94a16ca4a170c4a170d4a16864a133f4a135d4a135f4a17114a20eb498e29)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33127 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 9, 8, 5, 0, 5, 5, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33128 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 9, 8, 5, 0, 5, 5, 4, 3, 1, 0] 6 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x5f864e5e0db75d92fc5c9ad05b16f25a85ca)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33129 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 8, 5, 0, 5, 5, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33130 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 5, 0, 5, 5, 4, 3, 1, 0] 10 510 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33131 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 5, 5, 4, 3, 1, 0] 9 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33132 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 5, 4, 3, 1, 0] 6 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33133 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33134 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 3, 1, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33135 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33136 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33137 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33138 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33139 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (25, 0x721148700cee700d54713753701d9a6f9a006de1056e8b786de1046c01436b90d66b8d576adf9369852d68977367b24c679da366846e65811b64013b63721462813d618031618030601a79)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33140 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33141 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33142 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (36, 0x8f46018ec9c98dc5e38c12758b92778a3c1165808f89861a88d995871d6e863d3e856ccf8459908396e382efa56e982c811afa8084516685517f04077e046e7d849a75bd4c7c9d9c7bf3867316c47320d87a5129799af77483a678840477032d760de875bc1a7483ac730e1c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33143 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 5 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x700d52919d6a918d51908002)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33144 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x92f88b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33145 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x971251968634950de99498df939250)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33146 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x9b06349a18df999251981250)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33147 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33148 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33149 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33150 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0xa43c1aa3cd949d5040a29a79a14dc5a04ee19fcdc59e83cb9d63eb9c03d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33151 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 5 30 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x6897a5b65adb67b24667b252b5f209679d9f679da5b364f1b26405b11971b4e3ebb364ecb2691bb1276cb04b137e0551af833eae049c9fcd8fa7f63bad64e6acd541acd3eba04e9c9fcdbfabe405aae4f1a79971a93bf1a80570a79912a6a7449c03d2a5848d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33152 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (24, 0x72114b700d0b700d597239a4701d9f701da5701c89701cabbadd61be62906b8d59bde4e6bcd040bde4e1bcca7f9fcd7e6adf94bbe290badd63b977b6b87209b753eba04e93b76981)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33153 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (41, 0x721149700d01700d577239a2ce0c45701da3701ca1c51148cd8aeb6b8d54c51147c95f27c51149c959e5c5114bcc5f9fc5114a6897a4c3d99567b1f6679d9acbc94cca8451af833bca8452c95f28c51143c959e9c51146c8045cc700aec65057c51144c403b4c3d129c2117da14dbf67ce9cc10031c0505cbf0002)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33154 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33155 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (91, 0xf417a4f41788f249c9d03e98f6c601f51277f5149cf41773f417a5f41789f345e3f249eef24a6eefc6aef16904f063ebefc6bdeed129ed1d9ceeccc6ed1c7cec7386dd31e6eb6ccfdd1d6edaecd1dd31306b9d6edaeccfdc1af7dee954dd1d6cdc2d6bdd1d9add31f6ea5995e996c4dd1d99e994589c033be80451e703a6e703ac9c02cfe703a9dd1da3dd324ce6f386dd1d9ce53d4ce47209dd1da5dd1d9fe3dadbdd3252dd3246e2011be1846e9c033ee00551a80404df0d51ded3e1dd1da4dd1d9edc0f579c02e1db917ddbba84d9ca62dada82d9ca6ed9ca60dada86d9ca6dd74601d8be98d74600d69146d54aebd33becd33be7d483acd20370d153ebd15541d376eed20404d153ead04f46cf538f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33156 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33157 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0xd6914bf9f7b6f85d63e18551f77245)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33158 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 7 126 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (21, 0xf4182cff6fa5fe45e3f05040f0472bfd0b78ec6105dd0d54fc0aebd69148dd0d53dd0d57dd10d6fbd990fa6290dd0d59f85d61e0046efa6293dd0d58e2008f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33159 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0828
