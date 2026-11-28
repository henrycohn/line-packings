module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0350

private def images : List Nat := [
  0x83a42400ea23208989403b08e01146141ed9a5cc040d34156320146139b38a60e919801a48a00086139ab8a64e819801a48a000440316979c80518507b66940a00219f262d02500868cdcd011423223373402400867c58b341c20215269448800c45cd8f011823226b83c4a400c46cdd154844031c989c504180e64d6550a4021a297340c2184e82e69201423223373480609067ce0b20146131d38a5c6800446c949201823226b83c002184c72e299b5ea88924018485181074da502844031c989c805184e8366900002400ea23000009403a48c200c2521ed84d8402a423bd1030082429af94440219cc5a632200466392b9c0c20410e2ae6c008c4429af9440a209066cdd16008e34d634c4023114c7a6336100e9986b820402220a69df2018446292f940c203a0c2a66a11008540ed9b880509066cdd1011423226d83c00209066add1000823216d83cc0141c8595b201844521ed84c04009066add1201423226d83c000080851da50090c21a3372c4871010649478a46e92c80334488100a7498701148141d369e0403e4a48ced13a240219251cc01308e8cd2b1c56e9a4c0230f17b2491008b1a5709b8c02320e580869b0483004c23a514ac46036089acaf01853731654c40613a0c595333004c2464f4ac460220d9acaf0184c74d654c40614d915952f5a4709b48033c40240d24adaf99982039504154c980824c0cf0101153d233b5067081064945100ca222717b402329047c593419c204991515c241813645657198204152416466080e54105100903226b6bc403308a9a62f3004e242695b60670808649455100c74d233c4066080e54105100c82424f6ac40220d09adaf100ca24a297b6024180e64d6540946041d36940251910795b3009060399159440238d38a56d999c40315148c0a2464c38d2e919c40315148d402205074da792a202092e3354404d9148cef9101153d233b552889002b4ce619c404d5148d440464f48ced9a46e8ac803354241012745878008814dcb69e424100a7458790088141cb69c488180e64d6533222039524140c988c45c10f0246e8ac80335c68100c54d230114613213725c0240d3435635008814a0d79c10789002accc,
  0x6100a988ef440c02090a6be33008c4429af8cc04508c89b5f1000823216d7c480508c89b5f10000b1b0a8300000246c2acc0122040299279cc20410e6957330808541e56cc46021d0595b21180e641255c8c0130927a62b100ca2412f9b440320907b66b3004c23a299ad068080a649e56008613a0b9a60670808549a5000823222b734403208e8366b11008541e76cdd3889003a88c44a02500ec23846041d24956d74262400ea2304a400868cdcd12200219f262ded3c6491008b141003117363d2b1c66e3008c13a0031133535e91ca2c3008a008ca249af8a4ce8080a4cda50246f8b0c0228024100c5c5e711808849656bdd3819801a48a1101044de76ad424100c74e2701146131d38a4d0700446c949030823226b83cc8800447c98b0184462a698bc440215289ded009040299179c0232892835e93080e84da55a4002205072da7201823217383c00300446bd490006f4b0c0228003080a4bda500006139a55a4041290c79e339bdb151c0448c02500868a5cd00808241e76ac003080853da512010349656bcd002052795ab01882521ed84c8062a423bd10010c2429af944022198e4ae701200a24a277b6123080853da50104a449a77c440229883be5030050438ab9b0023118a4be5010088540ed9b80d3c1ea200488484603989595420309249e2f019c0209315344a020d2695f101844531e98cc041190e6ae710080a241277b404130d25a62f50a402193173542600864ce0f018825222f93502800c45cd8f12904031d389ded3ca2a2004830202428af9304041a0e2ae6c9ba22400ea23048041d2595a701888141ed9ac4a4100e6ce2720182520ef94004328526be29010ce831634ce2e989003a88c1201054d8779404331d358d3101142419b374402500864c5cd011823217383c023118a4c64f00904530f193806700446c149009003117163c488100c5cde701146139b38a40e889003a88c019c20293169402700c44c54d1214021a3373404909066add1129802193383dc6900824c54d011c23216d944805399038d3234100111f362c805324e38d30008c4731699c4ce800446c94900944638e99c20e989003a88c]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14000 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 1, 0, 0, 0, 0, 3, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14001 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 1, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14002 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (44, 0x4af8c14389c4e788070b20122a0c245408385910813c111164c046c8c287140813c00fae2418387c12be382584801a8a20e1af83466c068cd70e163e1c2c743466d870b1a0d19ba1a33701a12a811b5e0c1c3817253808dae811b5f0a1c4c035164264b48443bc070d7e0d1450158f282584703037e046d8006a270031a4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14003 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14004 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 1, 0, 1, 0, 0, 0, 0, 3, 1] 5 23 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (9, 0xbd70d1492a02d05145a0a18a494c15ae18292550524af8a4964)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14005 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 4, 1, 0, 1, 0, 0, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x39974639212c724149128f338c034717f986f4a19b032c3703446c0cb4d64c98e484a34b35e660944c806c9386522f0be06283d47241e18a0f33141e2273c2c9c3280911bb1223726255b4c28ae938653270ca25e17c448f40976bbd123cfe3920f48947f10a4522251f0429150409e289cf0a139e121a102c3420503425605625c5ac45cace901448012c51d44e195cac897159d481c90b255882c6f49f868ceb0d19d41a338434677068cf00d19de2479ec8f522891e7928900452a3c4a241110a450270cac4e1954982f712dc2f123cf848ae9448f3e91ea46123cf43921687241f1128fd1bd28e3921748522790a45120629a0ac7a8158f40f81791eb3fa3a688448f3f0e48581bd296348a7c678c88c4224),
      (30, 0x9c32a1785f22f0c4a4e19c8f6fcc1e27153ea3bc3920a0f6fcb9e27163c4e104e19c44ed699de5aa1682902d05305a0a51de5c216828c273c20e65d11447dc2951e04e1960982f7930620270ce674b89ce30239cd00e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14006 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 4, 1, 0, 1, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14007 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 1, 0, 0, 0, 0, 3, 1] 7 94 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (27, 0x860ff50c201a1840643080086101c3815f8702c30e05801c0b2c381630702cd070c000e18cd1663f8447ed4319d08610150c1ff8702c50e05928800750c673a18ce44209868304cd000189f8004)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14008 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 0, 0, 3, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14009 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14010 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14011 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x12aa3f2480c748622c8f2bd11e15723308d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14012 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (8, 0x4e05489c0af53858326c2a44c63a28f2c191e15ea5f1d1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14013 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (17, 0x2e9a2f5c388eb768bd684e6acc9cd5828fc97c4595e063ab0af75538fca9271d4ee3f26caf75297d6a2271d40294278beb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14014 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x138157270af4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14015 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] 3 2 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x17f846af7090)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14016 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14017 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (31, 0xeb08a5d6101a7023374a330e2519dce062b971147128cae25199c0298b7c29c6e47c0da7169b2298b5dc5a62c7c0d40a71859a530b2486701a6d3034da0185b380d0669d4acb2b8591877b1eebd62c7fac2cd2580157300af4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14018 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (8, 0x7b0276ec3f2de8c7c3cb0fc7831baeec289d81843b0b6b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14019 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (37, 0x45d0e58a159d13adda0aa34415469700a970f172db91f2b69c5b6c8a6110a6dd8b1e735029a616690c2c91e0a7eb414fd7829d4d0f46421b26742eba97021af096dda0d52a4149e281d498c7baf98b1c735029861668cc2c916024594048b17f919cfda531f4a283e1943)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14020 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] 6 62 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (57, 0x54da01a9b3f9518e198b1e4526ea6a747b70551adb91ee369c43a091554c687e7cd25529e33a4dd4b3969d28f197d1e3a7a2290f4321da0244cc04898a09152fda5627cd094f20d99d3c733969da56111cda4d96693c33071f66a43c4c93489839032e29e6275b5c1546c958a06d914be5b987c14fd98f1d3d2b29c2175d44a0bdb8293c7272f464b8ddc8b3136166870122d2404264048b38f12cd1dc65e3596e463102)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14021 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14022 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 3, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14023 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (38, 0x2fe86edf2b9bbd3458dc8fe6f0e235dda61aa14db478e9aea4e2d50a73b921997043b6de53fdbca8d9714fd6ca95a5b986daa3a19594dd682712cc5f4c8b316b2e8c717431ec688b582b706e47fd5bbc22bda18d763fa85d71ee0435612dbd56da2bac34c103a95ead986550226)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14024 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] 4 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (19, 0x9c0915385464ac227c994e991c29f1f84f6330bdb7848d8ac2a93811be25194c4bb14e5c441b91fee1aebdc2e6936f08e305889e030b1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14025 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 3, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14026 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 3, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (79, 0x1a875f3508c0e94b6fdf391da1a7ab5ee4a6a116ee690efc7225b8e44be58bb201bad7cba58f92129ebdcd701a2c3a8465806ec280d18ae3912a0375bc068b3701669e2a181c3083750ea4ee47c4d4227da551ab4c05fe6b10ad29fb1be435b80b37f01670d30165a52dc3723d96f9cd4ded275ba092b723e36a1d44dc8f8ba8449b3587fedc17bda30931e04d3678bf6c312dcb2059ac639b58c72ebd0ded631bd9c430f2b8876640c3d5042d9903132ca4165710fd43b13a8464f508cc695467d3018b9ac4534a7eae8cadbd0d7199e2b7338ec5671194cd622199031f2ca3f657116)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14027 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 5, 3, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (35, 0x1e8301bac56b79a9edea1fbdd43a9fc24cef58ad4f2b42de309d7c606df8499eeb15bfd43aa3ac56ef0166be183ddbda4e3723daa5f141ee0401b91edfbcd036e47b6d9e2f3b3c5f3b804ef6cadceb15b7d8ae33a87eaf58ae1ea1d4bd3c3bfa0042f38238)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14028 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] 6 46 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (16, 0x738196e702a1ce06820c231f50409ea08abd410720c21ff503de83075d060e1a0c1e1418467ea080fd4114a0c237)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14029 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14030 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 1, 0, 0, 0, 0, 3, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14031 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14032 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] 3 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x3db845fb708d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14033 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14034 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14035 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x12aa412480c448621ff12dafe21847bf090)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14036 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0x9c07b538530fd43074c6399f12dbbe21857cf1df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14037 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (17, 0x2e9a28fd3985f968fd684e72cc9d1582935f3c477ee06fab0a60553c02a926f94ee3ffd4b6c5297d8a2270d40294a78bf3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14038 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x270a5f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14039 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] 3 2 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x17f845fbf08f)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0350
