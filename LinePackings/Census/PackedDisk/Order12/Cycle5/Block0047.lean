module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0047

private def images : List Nat := [
  0x12291200cc7de4a01257408cc5c68ebc923642af51006121d1200cca5e4a121d3200cc8de8a121d5200cc9c6ca01154408cc8cece122165100664aafbc52364aaf51006011548204674eed049447d6d069c69b19d4408045466d310028d152bb5e9310029b154bbe29310028b152b55e91100692154bc5ed30048a308a95df111804821d4bcd6d118049b994bc52b118048d192bbd2b02046a4a17595af11006a29969a62f619d52004885e4a30048b308a7c675999d640804542ad300487308ab46756008a7184885eb3819d64080454aadb19d4408045426d0288c952d148cef30804ac112bbdab30048b308aa3e339091471804646eb6008a8184893ef511804ac1d69a56daa8807de4c8a46774d23652f151006121d53008a85e4c122153008a7de4c5cd23752f161006100cc8208a93ef50452364aaf51006049447d2d069c69310029d98aa3e29310029b98aa5e29a008a8204674eed038c29b2d0aaca9030c28d2ce9aca9310028d18a95de9138c05d60cb4d25a89105100664aef11006bd14c9a62f5091261006756f19008a8204675aad509126100675eb19091051006652ef30804ada0893dab11804bca0eaa56da09126100672ef1bcd2372eb16100674d23656f151006ac52364eef510068b0809aaceaa467ba8807ca8c8a467bb0808aa8e9a4677a8808d2cc9a467b808c9204682eafa30808aace9a467928807d2cc8a467b09126100672eb1a09105100664eefa452364aef510069c523652ef510060115261848756f15cd2375eb161006928807de8c8a4675cd23756f1610060452364eaf51006008cea2888936f1a28807cacc8a467028807ca8c8a467030808aa8e9a46711006a214cb4e2facd2372ef16100630804aba0895dab118049220eb556d5008c92046856ef7808a92046856ed9008a82046756edb808a8204674ead0008a8204674ead008cc92888856ef11006bc94ca452f530808d2ce9a46711804ac10eb4d6d118049d9cca452b308049d9c8855ab100cebc9045522d11006ac10a95ded138068208a95ead]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1880 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] 8 30 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0x5cd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1881 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1882 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1883 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1884 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1885 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1886 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 1, 0, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1887 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0x10635)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1888 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1889 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1890 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 0, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (30, 0x8a7279130ec1e4fe818beb0817d68ea9061e333c373cbc326c9864dc31d969836cb0c6d9568b8bc2191a803234fc544e40b8bc315138a260238083b708861906249e1d17083270985c5c2090edc1218d418928020dfa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1891 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 0, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (63, 0x6c21d1305a9260b513610be6c2195304b21b06d248138aa03e0d38633a609653a12ca883501288a2a409c8461d788834fd0c75e060f1a3013847c2f0d008621710152e213a7c2f08f07c19d0b523a12c8183d60c04e0860f1b30137e6c1e8cd83d11c066d0c1de660245c3076f1809be360f346c1e6cd83ce9b079c340ba2643d6cc0458990f87321eb8602700c048c970f223012305c3d90b00300610e32816ee5626f43086b1010442816f0502750980471200ae)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1892 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 4, 0, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (68, 0x1b5a3aba245c6c779ac07a3620cda373321796a22e89185e1e44b01e71825a60dce9c60520c36c7d83169f0d8f1a5810e836b4406c76f062d3f1b1e36b01e8960432862d1d0c5a20363d616042f992d6d325b5464b5b8b96a2172d755e1ec8ac9fb0319568632c30c649818c918319292ab0ec0c63ec18c4c1744e12e89be5d137eba270560369064ced0c9990b4b5b9696d52e89195a1eb8ba2701687c3ac079d580f36ac66586e6e18dcd930c9e5e193b8556727864e9c525f5a36beb06d9290db246)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1893 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] 5 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1894 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1895 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (21, 0x2d2d6d5d1162b43d6d603cd3985d171333ce29fd06d926368b786d13a8a441106c86b3799966f4fd8da2ddc6c871b509bd67249ed018659c928328dfa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1896 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] 6 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1897 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1898 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1899 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1900 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 0, 4, 0, 6, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x301196602b94c0583060f103e171c7c2898f84a29f0afc3e164e7c2e35e077a9f09443e15f67c2c99e07341f0a252e1eb2602328c0572180b050c1e805c3d68f85119f094230118e602b84c0581860f123e14407c24fde078e1f0941781de87c24f9e07339b0ab97e183c6c2b34d83afbf0c387e183efc3074d855c1b0ab536156e6c2ad9f42c61b0acc360ebc6c2b24d85659b075b360eba6c2b28d83ae1b0ac836158c6c1d64d85569b0ac736155c6c1d69ec336ba0059360f426c1e78d83d01b079f380cd8601ddc307781808c63015c0602c0830764060eeb3e143e7c24f4307581f093c781c5cec1bb4c0464980ae33016085c3c80c0464180ae22e1ec65c3c84f84a03a004c2600be4c02409803d13008f),
      (51, 0x6c21d4d84399b08703610e46c21c4d84379b085e3610b66c2170d84321b08613610c66c2174d84311b08607e17a26c1b44d83681b06cf360d926c1b20d83669b06cc360d968830dcc03bd1f07993e0f30601de4c03bc1b06ce480eff001d29205842408d04815d0fc2f40d8369bf0bcf4418ae901e051062b220d5b4419ec883559205852408d24815d28835691067a220d55)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1901 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 0, 6, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1902 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 4, 0, 6, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (46, 0x248a4acb1e689229313e585a10e50ce27f49228813647126cf524c9c079228765cb5b248a1fc821089048c32c799e40fcdca9c789228a618b4664122cc81f8c892897245108b96a1c8210189412312516210e3e41a7060c63cd12643e48a494914320c997d20840a38f32c616138a290d12644a10e55c21c89875f5b08beb20e554864e93)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1903 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 6, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] 6 23 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (8, 0xa8161eec17d69c904c21ca884390b4b17ae8c3c15085a0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1904 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1905 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 6, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (14, 0x238f335985ca9228211c7992c107f579268ad34015aa41ab5e08b405d0680c36d0186aac92ab405f5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1906 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] 6 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1907 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1908 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (14, 0x2d8385da8738b80cd76c1bf2d8335940738b50f116c19a8a03c4140b11b515d6502374a0575da8b11)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1909 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 7, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (15, 0x180163af82d6db0739bb0b7d6c1ceaf82d65b06c1b60d857818e8c03a118073ebb0ba4601c9cc03a6140b12)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1910 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1911 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] 7 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1912 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 1, 0, 0, 0, 0, 0, 0, 0] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1913 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 0, 0, 0, 0, 0] 7 14 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (4, 0xc60b3b8c1637142cee10666)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1914 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1915 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1916 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1917 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1918 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1919 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0047
