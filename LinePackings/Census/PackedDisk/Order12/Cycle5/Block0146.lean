module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0146

private def images : List Nat := [
  0x3882b40d4449ab142487180a232d51490a8180c23ab7859c0ac8ca121a5101548191693cad41a542004d53e36848c0ad9ca2312380a56200cd72d350088e920d68556d01a122004b435f42280ea59909a46790a90200cd72d375005471192b44e91011271a14bb4ab000d0611d2aac690089471992b452b010ce40957656714d4736aef1710069dc715a6af61006010cc40955b4e2f04ce97c68b61002acce97c6cb6100212900bd19023a67011c2b315245227201ca8185444aed2018a71852442f5019c48205454aed0090a8180c23a750018471852442ab2014e408d3856ed9d4715a6ef61006001426101033a69100c4921566522f0088871a1495dab00886922167556d01882bd1d2441ab0104ea2990b4d2720182b38d2442ab5098881014349f750ac871012341b52018ea2050349770104c819d4b4d2b10106928966522f20186a285044aef0100a9b988a44e300082a38d2441ab30090b2852451af100cab389265229008c4b4114549ed00904b38d26522b000c2a3090549e912140bd24e341a571010b2992aa46701844b41d464d2b008c4921566522f01882b3a14449ab2015471852441b7040c0ac9ca231230008a81854449ed2300ea2ad09a4672300a9bac8a44e30100ea29909a4672018e408d3855777100a81854449b7b100a71852441b530044821d465a6b0184c82094549f70100a71852441b5059d511a09595b298082b3150451e705e8f22a2d38d3305e55122076956eb0082a3150449e705a932322b48cef0288c9204e342b7118086115595df10184c920965522f118105111595daf3004e9220cb556550082b3290449e7008c4b399255229100caac10c95de55101681854449ed00082a3150449e7100c8aba0a95da57540481856449abb4c0471854441aba5c0471852441ab01257122076aeae04c0471854441abab80481856449ab9d80471854441abb380481854449abb500471852441ab7580481854449ab0380481854449ab0500471852441ab01046921566522f0000471852441abb01d511a09595b2b0eb25b6083008eb828f22a2d38d33b0255122076956eb0a5501a056ad2eb82932322b48cef01882b31d2442ab301c2b309255229008868291475a6d0104c9214ea5e270104a819d465a692014c9204e342b70104a71992a5e2901142bd19033a693008ea285044aed3004ea289065a6901182bd150449e7008c4b3912542ad10088a30d075a6b00082a30d043a6b01142b31d2342a912980bd110349e501844821d465a6b2018a81854449f7019c4920565522d20142bd19033a6920182bd150449e7008c4bd190549e90104ab38d265229,
  0x122505100e332b71011261157a3cf1008cea289664d312019640953a44ef038c2b309255229]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5840 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5841 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x9685008ac3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5842 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x185bd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5843 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5844 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5845 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5846 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5847 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5848 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5849 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5850 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 1, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5851 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5852 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5853 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5854 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5855 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 2, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0x1645f2119daf119dbc13198d15c5f51491ff13199912c028118d5d10998c1099980f198c0ec6050d45f50c998d0b11ff0a1200090552084028050d5d07f243051daf06c5f2051dbc044605031998029999)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5856 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 2, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5857 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 2, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5858 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5859 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5860 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5861 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x1c9b101beda11a9b1019166f186da117166f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5862 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5863 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5864 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (30, 0x2a0d772a0d76210ce9290b722a0d7b290b762a0d7a290b75210ceb2808ac250d75250d74270b7520009a2600942600931f0077250d79240b74250d78240b73230cea2208ad210cec20009b1f00781e1687118d501e0ac51d0001)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5865 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5866 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x400d5a3f0b08400d5b3f0b0a3e92683d061b3c00903b9b153b9b173aaa2b3acbd1399b0f399b1138167138167037a70737caaa36167636167730cbe7358d3e31bc0130cb3034d38e330a8f328df931bc0330cb4e2f89122e538d2d4f452c82352c83ad2b0de5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5867 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 5 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5868 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5869 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (64, 0x57b9a35c45eb119c85119ca85512094853e1119d9e119da45b64ef15c5f65512395a46bd444d78596293585fe657914a118d08118d58444d8756e4ee5575bd54c72754c72b4684060f196351e98050e9150c99894f134b4e93075383c74d836152036b0f196f51d3ea50e4020c998f4f18e14e92384d85594cc0254cc02e050d5e4b5d6207f2450532ad4acaf2496403051db00532c3051dbd044728044606444db7484b4c4717a3468407450336444dc443cd9343cdc34203ca41cdc7054f2f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5870 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 5 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (7, 0x3196c02999703197502999b5f3be95e199d5d999e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5871 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5872 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5873 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5874 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 0, 1, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (41, 0x4853e0119b39119b3e5b644215c5f455124e5a46be6f5cfe118c596e6fd26d36996c4e1254c6fe0f196e51d3e350e4010c998e4f18e04e92376b84ff4cc02c660b10660b206aecf2673d3169720b68c02b6730e66616f34964ac66170c6545db64841163008162ce36613a3003197402999a56ccc760002f600026)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5875 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 1, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5876 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 1, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5877 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5878 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5879 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 4, 0, 1, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x840c5d83d00179d456824fef754e0382539e8175f773e9ee80cfc87f54e273d4f07ddbf07e8fe87b54317dc3c279deb17b54c073d4bf7c55d673d4ed7b54ee7830407aecb378304279d3d4782a1077d43b768267754e2f743a3273d4d3720f527104de708785)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0146
