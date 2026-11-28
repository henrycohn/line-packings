module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0818

private def images : List Nat := [
  0x202b03090c549f7012b2408d67416d1228a200d673271012b0408d663a6b33a081009462a579c40465aa34adc68bc0455a634d586acc04646e34adc69c40453ea34dd863414400917935f405a6c22a3479c69049c612214bb4ab348801228d7de2a1548033acb9c52c3494400917a35f150aac200d283ae9012ee30914941ab009f651110951a734c4022a91bbda8b8aac200d28396960aee200d49416934c4022a917dda8b0aac200d283969158c0232714d56ebbc04552234cd861a593addcb8180481a481009662a8f619440091584aefbd1af9204401a0b8d173b38c40090d50984019d0bd66950984019d0b56696c2979204e3008a83869ad98022a6780aae3009653269b51af9204401a0b7c40455a634d58633102011538bef43310201151a3ef2348801228d7c6ca340801224dbbe8a129c6011978a67515c8033a6baa62c3544022ad38bda833402452ef8cd445c069ad9c0232676cab782044019cb3310201153b45f4348801228dbbe2a8aa7661008119d5a440465a634adc612186011577c6751218601157a3e33ab8699d98022a27b2a7161008119d5129c601197a453314184019d7aad33b38699d18022a2791a881009662a2fa9a481009662a2f01a481009462a2fb82345118e9a4671b969ada00349a50448aa5de33b648b8a70300946392ba02365118e9a4671b973a5a00321a504c4675aa55b6086d2ef9204401a0b038699d18022a2733102011517d2f2340801224d7de8a129c6011914ceb77b697920503008a33102011538d9f48b2f45100e3091212186011577d2335440465a634d5c6a3c0455a234cd8603c04552234cd8613880332898de4a14480332897de4a14c80332898ddea13880332899de2a0444665a655d5c81218601157951f13310201151b51f29c575b38c40090d6194400917951f1]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32720 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 4, 2, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x2b13845271aca4e2f9c01ac369008696aacc84db9909b62e90a8639d58ba4299653552701544e02a4ac4e09589bf2938d25271a8a4e2e949c5e27052c4e0a5490a708f22c70137a02a2e28545b50b906d1720d62e41a0791610f22c1232b624280cc6d0a48da1521b4290368544791620f22c61e458a3c8b0c6d0958da1391b425a3684ec6d0970da13c1b42583684e870e6a8da5681b48ee3691ec6d2c70da59b1b48d63691c004de98da5a015170a2a2e1c545b20a8b671720ae2e41905c82f0b905515167e2e414c5c8268c87d1171f502e3ed85c7d80b8f9f171f242a282c545078a8a0a1300ce2601944c03188072a0e0b44181d7c2860f0485e6090bac1217501c2f302160d023eda047db808fb7809bda),
      (96, 0x179d102ec7545d8e9a728614e5150b8a425397759e2e573c5cac78b960f172c9e2e555527f29ca2f93945f9e2e5f5a6d00b2faecba41f8bce522e907c639d54ba4202bdc821761e02ec3bd549fb2a93f74e50d09ca2a939434a728ab4e5d009cbbb45d8b50bb1661762c82ec5a05d8a38bb13d01379c78b968545c30a8b881516ca2a2da05c8508b909f1516802e42705c84b0b90121720382e40685c8080b9008171ff42a2830545080a89811513049a3c2134784a390c0472182a46f5d45730272e794e5dd89cbbd139771272e81175cf2026f5cf173026ad304d5a628ec7051d8e1258c684912cc8e41c91c839a22efc434e147e3a68fc74b1f8e993f59c4809bfcfd6709e21e632136a788778e90c79380a8),
      (36, 0x6636822ec6d004de60a8b8b1516d62e42e85c8588a8b4117214e2e40f45c8198b90221514302a260d347852390bf6427349cbb8404deaa6ad324763802f3a285d8ec0a8b691721948e40f93945aa72ef3633a845c8dbc545c60b90ce47207ec256e17cfe317481a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32721 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 4, 2, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32722 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 2, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 4 9 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (88, 0x7b272c2a2dfc545b18a8b3e1721362e40445c8078b90061513fc2a25ee043e8a68f064d1e008e42f91c85ea68efa472178a46f545d770bd939a4d5a5e9ab4a91d8dfa3b1be7f22b8f892b91c838a390704720def2bdf9e57bfbe24973f1d307e3a5cfc74a9face03f59be7eb379c0a75b814ec7b27302a2df8545b10b90561720a82a2cf45c8290b8fa1171f322e3e30544fe8a89fc1512f4085819d8f763d93c31762ce2a2d705c84f0b90191512f29a3bfd1c85d8baef34d5a528ec6f51c8373caf807029e82a2d6c5c82c0b8faa763ddae87f785c8480b8ff4723f8ce053f45c823b791376f226ade44d9117ccb6aabf6b5f82d23255a463d348c80)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32723 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 2, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32724 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32725 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 2, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (40, 0x8f1a611e34c5a4632c4441b1763a911107d7148442306b8460d908c1b611837c2306e8c4cad08c1c211838c230721762cb08c2745d7768bae808460a26426e611827c53044270158562702118284530432705311110a45d86cc326638460e708c1d20d44e0bb08117608a260190303ad8485d5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32726 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 2, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (6, 0x24053cc80a7a150f7cde44e5bdccab48c63)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32727 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 2, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (60, 0x4720ee8ec348fc7539f8ea53f1d493e99e8fd6731face53f1d507e3aa4fd6739face8171f462a2818545008a8a00810f762a1efc10b2f9f8ea140598e2a28205d8b48a8b821721402e406c54504a68f07472184a2b97e74f1c23b1c34720ed3451aa6572f0a8b811720c22e3ece58f79b7913a6f227cde4501bc89fb7913d956ce0dee661bdccd37b999926816de44f1bc89db7b9976f732cd23251a4649348c9369192ed2323da4633348c64)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32728 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32729 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32730 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (95, 0x1581ebab03dd1f8eb33f1d627eb3b6bc759d607cd810f75021ebaac4a5d5894e810f527e3a72a0f4b1f8e9d902cac2a285c543e053908da721194e422e9c847d3908ea762a34ec5429d8a7d3b153a762a54ec522a08dad39088a7210f4e421a9c84053907fa720fd4e422a9c844d39082a721034ec5129d8a1d3b142a762754ec4e69d89c53b146a7628b4ec4f29d89dd3b132a7627d4a2d12945a1d28b42a5168d4a2d169459c528b37a5166d4a2cc294597d28b2ea516754a2ce694599528b31a720f74e41ea9c83cd3907da720f94ec4d69d89a53b133a7626f4ec4da9d898d28b2ba516554a2ca694596d28b2ca7210b4e42129c841d3b141a762814ec4fe9459ad28b34a516674645f68dd42508d5f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32731 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32732 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32733 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 1, 0, 4, 0, 5, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32734 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 1, 0, 4, 0, 5, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32735 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 1, 0, 4, 0, 5, 5, 4, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32736 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 4, 0, 5, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32737 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 4, 0, 5, 5, 4, 3, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32738 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 4, 0, 5, 5, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32739 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 4, 0, 5, 5, 4, 3, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32740 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 4, 0, 5, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32741 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 4, 0, 5, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32742 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 0, 5, 5, 4, 3, 1, 0] 4 9 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0x580c47)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32743 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32744 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32745 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32746 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32747 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32748 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32749 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32750 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32751 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32752 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 2, 0, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32753 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 2, 0, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32754 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32755 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32756 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32757 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] 7 78 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32758 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32759 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0818
