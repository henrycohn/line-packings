module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0955

private def images : List Nat := [
  0xbbab3010d16284891a161010e2315480912302ea231d541a161024e23154100ce51113646d4008d452091b4d8e12a9701113638d0409543024c23a17819d61024c2291412257019558388c9b080bd12253e2701a171208f9514c1008c8191772e543008c40a1453e5701196128cfa4910019d41020c2291203ab3010d16284801a141010e23152100cc4121453e570008a309d2436159a880bd222435e795102b29e023227bc902a29e023227a2880bca22435e702880aca22435e704902a29e023227b89123020a231d590048610d4559d0a008a30992441d61daa97320a200d232040a5a44545ed8aa9701053638c8059449d62c48cef140c09daa47256d138c09daa46452b13080ada6672d31020469428e595b70308a9c6af38d37b228d848455b8c001848bc1d2695751180483a4caa577789563010c2425445a4d854455b8c084aed450c57a8407008a30a144365679a57101102315469a171024e22914042d5934cb2bd029808a309d443616819d71024c2291491a171010e23154b19d51020c229120408e958cbab502532d301055740c83004a71216626b2a09563010c23a12a2ad101053638c801195838cbbc90225151658099b8c244a8d85c455b8c0100ce5111664692909143020a231d7008d252097a458e552cf448456c0c0452ed848455b8c044aed854455b8c01008c8191672e54552ef448456c0c001191128d7a490e0228d848455b8c002a9101053638c802a8f448456c0c0a99d61020c22912138c0bd2646262b138c0b52646262b142f5019137308a032d3118957410a142f52010e33152b8912201503399432040b4a0453ead02046bca90595af5008c40a8e34257a008a40a4c33a178aad301055638c862880bd222449e7b89102024e3315405d449d62c48cefb008c4094e3425432040bd244545ed909102028e33156040c2addc869573a0912201503399602046ac24e595b7010c284ae8a3dab120c0b3a0464eab120c083a44656eba5c4a3010c23a122026c8dd2aa3ce33380261268552d14504a3024c23a17010c2742a8936eb010c2b41c8936ab010c2849c8a36eb30250bd5ae48d6500984bd26a79e2900984b526a79e29128c094284726edbd4ce1020c22912a584a3010c23a1201942a4ac8695f185cce1024c2291495cd01010e23154128c0a49e4826ed5088063a6685ea965804309ca44a15950483020a231d734002612a853ed312006612d072eb350880b322675669858ce1024c22914a455601053638c82018ab526243e27958d01010e23154508807418695ea9ad8ce1020c22912bc55401053638c82028abca22435e700a06ade68795ab,
  0x9c480ad9267356313ef52011033152ade069b96023123a2880bc9e2441a733ab61020c2291220048b299479e3340804a5a4a89ded01154309d24361600956710d365608552f101053638c89228d85c455b8c033af51020c2291200914610d654dd00115430992441d6342f51010e2315240804bca0a79db5408049520a79db71225620150339940115440a4c33a17122162024e33154122172024e33154122572015033994011964094e3425432840a5a446262f04d848dd2aa3ce331002a298893ed132040951a4546ef9bab7010d162848140c0ad9a47266b3100262a68a3ed1a008a309d243616320409520453eedb89543010c23a12040c2ad96893da5138c0ad96464669130c0bd26453e29130c0b526453e29b09543010c23a121dd357320a200d230048612d453e3330804922eaa45ed68912302ea23a15689143024a23a176de46ac160239238d942ab2602392780912302ca231d51228f019579408c232697580bac0c2019d5120978494cada069b96023123019d51020c22912056069b960231235327501057740c89b880ad92683563a4902b29e02322711006b314eaa67102046a4af0595af02046a4ad0595af01848849d46957701848742f269575008ce822b3595b7abad3010d162848a9a161010e23152730809d922552271180483aec9a6ab6008a309d444a1730804822aa93eed62880b5222449e77008a30a14436577008a30ad24361562880bd26243e277d102b2a2023267a9a17009d24288c042e9754833cd8a9a880b5222435e79808a309d443617b808c11a5472d1083af5010d3628484b080b526253e27]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38200 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 7, 5, 2, 0, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38201 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 7, 5, 2, 0, 4, 1, 0, 0, 1] 7 95 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (79, 0x2244d71ceaef0d2cc40bb06d1138cc21b19020bab21138e707d01f106fc9142a7e02cfeb1fe8c51ceaf00d2cc30bb0691138bf07d013106fc3142a9302cfe61ee3a71d97000d1ac41cefa61b323318d76116a72f0bb0711137871a2c9f1939601137ab07c70f18d75116a6e017a6cd16a6e11138bb1138b91138b507d01407d01207d01115e007106fc0106fbd142a91142a8f02cfe702cfe413e8d812e3191138b707d017106fbe0fe1b9056af20e5f3b0d2cd40cb24a0baa220a68b4094fff0836f80836fa0836f907c70c07c70b07c70a06d632056fac0460b603279c03279f02c6d602c6d501c7b1006746)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38202 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 5, 2, 0, 4, 1, 0, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38203 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 5, 2, 0, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38204 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 5, 2, 0, 4, 1, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (35, 0x2a0959314cc228ad68288f54271d832e8fd72d89e42a0925314cbc28ad6a288f56301691244e372bb18c244e382b9d842f988f2e8fc72fa1d6240fd82e8fd12d8aa82cc73a2b9d782a0958293a2e28ad67288f5327318b2391d1260ba725220a2522092410e7239ead)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38205 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 8, 5, 2, 0, 4, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38206 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 8, 5, 2, 0, 4, 1, 0, 0, 1] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (7, 0x338e19340e1b338da1338e24338e20338e28320afa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38207 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 8, 5, 2, 0, 4, 1, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38208 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 8, 5, 2, 0, 4, 1, 0, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38209 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 8, 8, 5, 2, 0, 4, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (84, 0x65a092372a41649c7f63145d623454372a3d272f3a6133b8372a5f372a6160d06b60d06a5f51b95ee757372a1b5daa3a5daa39372a185c2a1a5c2a195b971723936c5b9718591a285ab4015ab3fe591a88582d9f57b9705143924af55b53423a52736551439547d0b756f3bb551abb51438f54f55a53423452736351439a50dee750dee84f235547d0b54e38ab47d0914d6fbb4c2a174bf13b4af55c49ea8f42ab7048e94f47d0b446e95d338b234419db4598ee4419dc441b70433106434e6342b5c141dc7b4065223f19d33e18fc3e18fd3da8343c64b53b45f83a01403983dd38049d3720df252208252207252205252206359ec2369ec0359ec3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38210 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 0, 8, 8, 5, 2, 0, 4, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (83, 0x8941ac86bcf48a423f8941ad86bcf688c23487424187423f86bcf381642480eec886bcf585625085625184b5d96bb59584b5da832399832396832397829ea581642581697747c7357730597736a981651d4ae9f078eb2b80eb2c773053816f2978eb2c7736c147c70d80ea187736bb7f63dd7f68fa7e6dc278ea187b4f337da5187c689d7730617b340f7b4f5d42b5da7ae25178eec879cfe078e869772a1976542f75e85574d43c73aaa6726862714ffd70022e6f04916e04c66d07f46c01c46bb4a16a239c6a239b6a239d6a239a6a23956a23986a23976a23966a239968a22568a22469223b68a22768a22868a2266601c56781bb6601c4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38211 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 8, 8, 5, 2, 0, 4, 1, 0, 0, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (38, 0x372782972dea95b30e96ae423727962fae4495b30b5ab3505ab3565ab3518d2b778ba3cc2ba31c8ba3ce7736ef582ef9943a0d932fb0929e8c6a2f97582efa6a2f9537278437278391641b8fe3f89067be8fe3fa8ecda942afbf8d2fa58c14943727978b9c8d2cc7382b9c1848e8f58b9c8f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38212 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 8, 8, 5, 2, 0, 4, 1, 0, 0, 1] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (71, 0x372a3f2cd0b848e8f3372a37a839e9a839e88d2f96a7ae95372a3e2baf3b6a2f96372a388fe3f98fe3fb8d2f9ea61cac372a408b9c922cd04e2b9c2448e8f28b9c94959dee2f9b96959def5ab4275ab42b5ab4284e38b358316b943a95a5c1b2514390a3f363a4c23fa3f36451439ba271fea271ff8323eb47d04a4e38ac47d01a4d6fbca26f46434cfca1a4cc9de7314e3404433101434e5e42b5c241dc7a9de726a061279fe4cc9ec64c3da82f9de7253b45f99c025f3983da9b84b29aeff1995af48735cb98251d6924e298251b98251c6924e1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38213 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 8, 8, 5, 2, 0, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38214 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 8, 5, 2, 0, 4, 1, 0, 0, 1] 5 22 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (56, 0x65a093372a42649c7e63145e906920611e3f271c23611e40372a60372a6260cfe260cfe1aee85eb76321372a1c5dcbdf5dcbde372a1a60cfdfb6cfe0372785b5a4feb43b073727d43727d6b36393b2d2b99067c2b2d2bab1a90db0224e42a3d865a09037279b649c8063145f90691caf17473013c9af17483727db3727dc60c6d436c536aee85c35c538ad0e9ead0ee3ad0ee2ac8f34aa87feab87deaa87ff372a1960cfe0a9e869)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38215 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 8, 5, 2, 0, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38216 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 8, 5, 2, 0, 4, 1, 0, 0, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (58, 0xc120b3c32a8dc29d1bc11590cce72fc32a9dc9a845c83e3c9825ca9825c89825c9cb9534cb9536cb9537c120afca277dc11565ca27d2c9ae14c83335c722f1c120b468a29fc29d1dc1159168a2a068a2e768a2e868a2e9c6e3ccc5d0b0c41b6fc32a8cc29d1cc1158fc06921be1740bf139ebe1741ba0954b94cc1b8ad4fb88f32bb0906bd2d12bd0ee2bc87ffbb090a68a34168a340b88f34b94e96b931ecb94d34ba0953b94cc0b8ad4eb88f31)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38217 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 5, 2, 0, 4, 1, 0, 0, 1] 10 94 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xcd0c47)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38218 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 4, 1, 0, 0, 1] 9 46 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0xca2a5bce4e86ce4e87)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38219 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 1, 0, 0, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38220 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38221 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 3, 4, 1, 0, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38222 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 4, 1, 0, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38223 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 4, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38224 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 4, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38225 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 4, 1, 0, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38226 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 3, 4, 1, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38227 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 3, 4, 1, 0, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38228 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 3, 4, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38229 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 4, 1, 0, 0, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38230 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 4, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38231 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38232 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38233 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38234 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38235 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38236 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38237 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38238 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38239 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0955
