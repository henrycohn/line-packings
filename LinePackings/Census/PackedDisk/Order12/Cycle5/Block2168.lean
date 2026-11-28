module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2168

private def images : List Nat := [
  0xb4c4e300904514c75450300924594c04c4e300904514cb3850300924514cb504e300904494c0120244aeb69df403850300924514ca5c4e300904494c75850300924514c0504e300904494c20152408d4659d0010524299033ad40004e300904494c0104664e2b4bef40088c33a695d6d00008a646634d5c6100ce442a56de4a1008a442a76cece51016a45e33b6483004464eb14aeee300446466f4aeb660082342b75a66eb51f2408103308a0184e656654c6ca0184cb4e254be8a0100c54e233be880100aa45e33b648100c444aef6aeb01008674ea95b6f002896646634d5c650082442f569df220156646634d5c61011033aa55cecc0088674ea95b6f01490033af5595b00008c74ea34ae06100d044ae56be8aa5df2408103308a008c454ae97b6b01008885ea76ae6e0118244af579e2a008c4552f17b64800904652d19adc6051f2408103308aa59f2408103308a0090033ab3595b0bd1f2408103308a001f2408103308a01046652e98be4a002504080e3308a0104854ae77c68c0000233a655a62c01142442f569df230044652e98ae6e1180c74ea55de08100c4442cdaae6e3080eb56655a62c1180e856e55b6480008244aad79e2a008c4552ef8a66c95e904080e3308a056504080e3308a956f04080e3308a00082442ab69df2008c454aed7a6341100885ea76ae6e00886752cb9b6080104a956e77a62c0114233ad59a62cacaf04080e3308a008c454acfab60804ab04080e3308a952f04080e3308a2014233ad59a62cbcab04080e3308a0008233a8b9a62cb4ab04080e3308a002704080e3308a000104080e3308a]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86720 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86721 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86722 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 0, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86723 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86724 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 2, 1, 0, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86725 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 2, 1, 0, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86726 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 2, 1, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86727 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 2, 1, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86728 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 2, 1, 0, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86729 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 1, 0, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86730 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 1, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86731 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 6, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86732 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86733 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0x7889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86734 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86735 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (34, 0x48b5009169f042d26245a7810b49021691122662244cc064922841696082d2a2e491850b758616c70e0234244cbc4899708123c0c26b61c036030b8586170a0c2d90085a501099482132a042650184d7028584041671082ce00c01dc10b37810004)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86736 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (37, 0x1a8ae93511a46a2c28cc90318862b0601f05c17c880b4d90169a202d32405a5c80b4c161252202658404cacac54690169d202d38404cb490b848a09c5242d8c485b14a40531389b32426b4484d648806b901675202ce84059cc80b39101677202cec3e01e0742f98d0770)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86737 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] 5 14 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (7, 0x784cdce499e1e07673a0018740014e43b61b0005)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86738 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86739 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (34, 0x100ecb201d95403b1480765100ec4a01d83403654806ca500d90a01d8c403b08806c8c50b5b221da14602da806ca134d6d2519834932d68c051110edd221db6443b4480762d00d91201b20403634886cf028574201d66403abe8602bd00eb29f0011)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86740 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86741 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (45, 0x201d86403b0a8075fd10f31a21e62443cc28876dd10edaaf982e403638806c6d00d8c201d62403ac280757110f2c221e575c32e4b64d8548ec3a91d81523b00a46c7548d8ca91d88523b04a46c7910edc221db9591f06887681180b6201b1f443676ae02e548eb0291d63523abaa4756d54cc3a91d64523abc8c05a940903a71340)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86742 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (55, 0xf033d1e06aabc0d5a4d1d78f034fcd44e43b9a7d723658e07981c0eda318bc2523624ea4ac1c8d95b81e566e1780d8199148ebca91b13523af8a475ed48d8aa91d7e523af4a475f548d8ba91b1452362cd402f1a004d3309e6523ab4a4756148eaca30169650f2ec25add8c5c6b096ec523b1ca4763548d92291d92523b22a4764148d93291b25523b26a4763d48d93a91d671411a0a475a548eb40f80f9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86743 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] 5 14 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (26, 0x100eb9a21e5f443cbc8876c97cc19a01b0f82256488795604c6e291d75523ae8a46c4148ebb23016b7f0126a4755548eab3e92437a248e8c05a100ebba01d78443b66806c4500eab9f0010)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86744 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86745 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86746 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86747 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86748 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] 5 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86749 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86750 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86751 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86752 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86753 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86754 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86755 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86756 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86757 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86758 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (15, 0x11a33b25c6754a88ad9316eb22026e2c03c48809a8d19d71e22b234674c58077892d0f122b16186a8428001)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86759 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (15, 0x13635ea745bacd8d769d16e53635e2745b9cd8d749901273635e6745ba4d8d759b1af73a2dda6c6bbcc8094)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2168
