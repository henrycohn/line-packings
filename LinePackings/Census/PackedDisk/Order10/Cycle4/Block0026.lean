module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0026

private def images : List Nat := [
  0x1400672d33611c62004a9452c4ce2c2004a79d82200d09ad2e9b12e200d058e324b080339630388c9a4678a9c06115289c692014c74d233c4114b080339632024a645233bc0c4b8803416300144645233bc04309127b5701200453e33618480118f8cd667b6324080451c4a011919a5c6010c24426d5b9239c5ec200cb9b22a2004879e337a880121a7045ea2004869c034c5ec200cb0110233a6b6c2517a880121a712080332717a804119915cdc850804645337184a200ce9a62c8c9c91ada6010043090e5ce2c0080672d31610061008a8bda8011023416d7c804309106ae6e200c2441ab9b800200ce58d2c2004853db3819020114f8cd86010466466b720803090e9ae2c008c0232295b804119d35b6080104893dab8180411a135b5e80012c200ce58c801224f6ae06001ea2004869c808184893dab201c6122136ac048204672db312184019cb8c84851006645f2011c8119915cd2363e3359804121ec200cb9c4047c9023416d121ea200cc9c4049c1023396d1224a200cc8bc409c10453ced0022e3090d2ac026100672d3140a703008e5b402510066452f9440453ced40848200ce9ae2c04984544e34ba209b8c2434ab048c2441a55ba408b8c2434ab90208119cb2b5c09c0c2434ab50984019d34c642510066452f44002549e7610c82004a93e2c61944009127c6029b8c02312b79d509b50201227549ed40804138803313192852200cc4be0a34002449af51193011513bd02120c0229f19b1e364a2959804619440090f8cc0363e29598040440453ced40850200ce5a66c019440090d7c4483008a93e2c128c0232299b8cc1008a8be4881a481008a7b44e200cc9a62a03802441a7510048b8c24357314c066452f511e29308032d31009ec200cb4c4523008a7a62c12186011527c450200ce9ad2c9b44883cea200ce51002436718344a93ce92004a7180462633331020114f9c04e51006626328344893cea20053200ce5a62c14880332297a9428b0803393333102011517c8d020048935ea121860114f8cdaf122513a880129c6011914cdd00199358d2450a4c200ce4c6710114f3b5026bc4a944e9201d30091069d440122c3090e5cc04930c243971,
  0x48200ce5ce2c010467466b6a2279bdaa10089648801220f3a9e78cdaa100892015283ce34b1238cd6e3008c2018a944e34b9634cdb03008e12880341b34ba514b080339639b5f04080451e0d7c90201147120c0232335b9e39452c3008a00e295b8c023000408ce595b05088033a698b0043090e9ae2c1010674d656c0c07119348d7010144645277c8006115138d2e000c2441a55b8022221369dea9c1c6011891ac078bdaa1008900046745656a04e3008a9452c041020114f3b40022a0f38d2c0080463e295984a011914cdc658e698b880334ce1008a8cda812006835737104a3008e4cdb0]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1040 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 1, 1, 0, 0, 0, 0] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1041 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 3, 0, 0, 1, 1, 0, 0, 0, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1042 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 0, 0, 1, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1043 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 1, 1, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1044 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 0, 0, 1, 1, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (18, 0x2611d04c23b09847c114ddc1e86201d86107a18a0c637c1483e0080e10101c40002841060481d8620290c202039c040740000a4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1045 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 0, 0, 1, 1, 0, 0, 0, 0] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (41, 0x7c9061591a22b2348564698ac8d51591a81f2384524d509d73b13ae78275ce8444b981488402910a05220c4ad0488899a1002a8200610400c987c9070e0a081a02882c58a058f3f04181a083030229bc06120303b0ba1847dc0ec2d8612040b171a163fc00a43f8148800538920a41d42a601854aa4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1046 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 0, 1, 1, 0, 0, 0, 0] 5 11 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (13, 0xe013c1b01ca342118658c90c40bb17810e2f02242c4f9058eaf0b15562c3aec040748000a5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1047 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 4, 0, 0, 1, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1048 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 4, 0, 0, 1, 1, 0, 0, 0, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1049 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 4, 0, 0, 1, 1, 0, 0, 0, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1050 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 5, 4, 0, 0, 1, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (47, 0x5c19acbc31a97067a2e0cf25c19ecb40ca1600731b016e3602ec6c05d1448462b93a8572fe8ae54c8888d9289030543288a864f13cc472a192c4f31209e87714c2a927989443439c2605808892b2890341f349c3e69313cc4926e3244ac71c8f8e2088971240a901302c48f8e29140d11881ca43154c805568f8d2d1113303c03a82605e0ef19b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1051 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 5, 4, 0, 0, 1, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1052 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 5, 4, 0, 0, 1, 1, 0, 0, 0, 0] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (72, 0x319440222360a864d98c9e93193d46327cc4449507cd243193d67a27d4f44fb07ccf913aee8275dd44ebb988897013aede6327b4c64f818caac0291040522044ad038889973c3436632a98c6554950ca00f9a4a4817007814b95ca983b96c4743a8ce455b9c0e8b378a6c6f14d4d005d1a00b93401766327d0c6758058b122a221054442cc64f618ceab0415d05452cc0ec4c81d8980b17146c50d00ec4918c9ee319d586327c4c675718caad2b9a5a6a154cd007281487e33d2a6153008c281a1969eb31954e613af0c6555184ebd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1053 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 4, 0, 0, 1, 1, 0, 0, 0, 0] 6 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (37, 0xd80b93a12c682c6e8e429a84c209098414130830a8a5881d89b0631c084080908100a101fa25638c82c884778ca20313e40627e80c500a61c61142353193e4633abcc6555984ebb1781022f02102c4f79b143303b1226327bc2c5541850323fd71a632aa0f98771f30f0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1054 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 4, 0, 0, 1, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1055 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 4, 0, 0, 1, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (65, 0x2500c84a01249121492241ba644fb488fac961419280502500ca4a01a2911f512c283a500a94a01989302a926055a4c0ac49819a93033926067a500874a01129402052804224c08a4981188a0d012242f2383fc4506608a0cf914198a2833f45068286055d0c0c3a181964686f68d0df1141c522838b4304248a0df5141bf2181f34687288d0e551210ba3439945070e8a0e591a1cda2838845072e8908bd0c102a1822b4507188608d51a1cd2283894507308908b912104218232)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1056 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 1, 1, 0, 0, 0, 0] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1057 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 1, 0, 0, 0, 0] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1058 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1059 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1060 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 1, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1061 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1062 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1063 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 1, 1, 0, 0, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1064 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 1, 1, 0, 0, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1065 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 1, 0, 0, 0, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1066 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 1, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1067 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 1, 0, 0, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1068 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 2, 0, 1, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1069 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 1, 1, 0, 0, 0, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1070 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 2, 0, 1, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1071 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 2, 0, 1, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1072 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 1, 1, 0, 0, 0, 0] 3 4 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (5, 0x2703994e07369c0e6934117a6822e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1073 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1074 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1075 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (14, 0x15215ba98cd1549600a2c30545861a803944fe156a50c254c661a94b6d516184a2c311401be27f0ac)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1076 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (28, 0x65072cca0e1d761ccb240cd548574c478998ef11b11e2361c136c0039d7d89f298cd4548aa8b8155170767aa4b035e64eabb335170581ad82ba5a6184b20c31621cb2c4387500732af039d58066aaf13e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1077 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1078 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (54, 0x212f0bc25e0f8341aed80ff208a30c0a3d16c07def46ea9ed2783d1ba67a3758ee0deded2a9ba81ec80c7a8ee1689dc1be3f85a47f0b46fda6e9f75103e2b6078b61cf693c5e8dd3bc9d8278b67ae41739dc8b63b8cc3766630ea2979d19df39b1cb679602e43349c619f38c3307087f8d82179bc9bc354c0d6ea406d53031b427db608376c10a4d752cdaa5742f31c469e38ed0c6499e543b349ad)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1079 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] 7 126 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (92, 0x650560ca0a027a7395205cf67853ecf0ae19411d328209678480a915467a720ae0ae55781c2a515a2767e94ecb6da38278e1214a80c42501882a031070426a688c63d0c8d2a030834060fe80c204f44dc9d8ad13f04f27a274cec3069d8613398c8268eddcda3909a34c93023866446a4c88d59911a732234a64468cc0cf96693eccd27d64ce5341145f8147c5267285ed2a84063cd7f0b4b26738e4c875499cdd93219b2f14ba08a304b403f95e612b80a86538e938c38a6f26ef2643124805535d4b184bc3d236939e8dd1c86a068f357ebcc8e63b8ef3b33528d639ee30df5aa604c6420269e38d176eb1e8dd24532e15306f713c6ea220a9c441528882a90ec71e1b8dd42f192)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0026
