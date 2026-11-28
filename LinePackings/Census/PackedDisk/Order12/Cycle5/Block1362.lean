module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1362

private def images : List Nat := [
  0x6112e9d40bbc0c2a2a2023053b38c83398201217a2912650c400a568214f010d65098f922910188812a5165a8f010d450acd8224f742a0230d3b28480089033a4965aab34104009d7a299320190758c35d648448ca1029671191858c8102546114f83aa0230d3b28482322ab500f92046bbc92a2a060090d01282530cfbc9105522023053b38c85326023855b40c801aee848834d58a0326233895b410a02a2023053a38c81214601213b31d534240121d7a288c142a033913b308a122a034153b388c50a0401ac99b9941220401953b3994101d6511078b29275a60230d1a284800a4a221878d2ce1298601115b3a12012461218bac1d600a04019499b99462a6023855b40c8602b0238c35de4804954309ecb22250384c22a7445a27ac04e302765118901a024488fbd14c101d2341056de8a01282548cdbc10e00a4a450878d98e8484e302b651189b404e30274511890404e3027451189012ae341834ceca6122ab500f92046302a24408fbc94c10266758898d18a202e2548cdac10e002623388dac10a6112eb4c0bac0c200ae4651077c95000ae4548c98d18e012c23394dac112202c23394dac112436b0958455b8c06284e2029241a162466ca58095b8c28a84c20292419d664c4e202aa41a176584e2026a41a15a009640a2e62a67029e6122512b6978a857a49e0321a55c0d7ac9a0121e5132e6011155ba128a855bc9e0321a5b00d4509f0921a56090401af4941cb5c0d5b49a0121e512986012554ba1779eaa8cc49bb08050a4401994bc1c9009f2322b12b6eb63aa02404bbc8c850248119f0bd1a524e8a658117a0469b057a2a20321e550a0401ab2bb989a0208119aeb49659b2a02384bbc0c8b32602384bac0c8102a8349f05dda5102b2341ae4dd6573050202aa41a5714aa0341574b88c740cc202d24095473050202ca41a552464ab500f6a0469b8cc202d040954992ae658095c0c262ac023853ac0c8030ce242a244aeb8926ca58095b8c21494601208b31d59808e30acc52215532c023853ac0c883ac0230d3a284863ac02404bac8c85c1d3ad8602312790950302b6611c98a993a58e0239239901662a903090f6ca0bad86023927546c023053ab8c833282012177a91234a80121d78a88c74ec0230d1a284889014b2a4e3090d8a993bd0e02392312aa6012134b1d7051a61220f2ae5661a0400a969214f5c1d3b506023127919c81029661151059e2550d12b5128a84c202d2419d55468023053b38c889016a3268119cb14a0401949ab9966a056942a4019cb5328023853b40c89901663aa811a0b032b0238c35de486284e202d241a1504ec23388dac10a]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54480 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54481 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 7, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54482 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 0, 7, 5, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (55, 0x7748d0ee91e1dd22e33aece71c6a80a92a19d76837e676054920d691a1ad23c35a470675d98c38d40152602faece61c6a80a93217d7682de676054970ae34795c6a2239086498f9c8e422126903284de04ef6248e4211263e423908241c60c7d81b0e42121b4dd63348784a3648b3d8414e260251b4c3899688c6800e2d3a19479c38b4e063ab60b4dd61348782690d833d8405e260055000043b380876d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54483 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 0, 7, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54484 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 4, 0, 7, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54485 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 0, 7, 5, 2, 0, 1] 5 29 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (2, 0xf03b39e076d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54486 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 2, 2, 0, 4, 0, 7, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54487 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 2, 0, 4, 0, 7, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54488 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 2, 0, 4, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54489 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 2, 0, 4, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54490 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 2, 0, 4, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54491 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 0, 4, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54492 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 0, 7, 5, 2, 0, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54493 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 3, 0, 4, 0, 7, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (7, 0x8ef61116a00217130412d3a825a70fe8f39fbab6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54494 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 0, 4, 0, 7, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54495 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 4, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54496 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 4, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54497 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 4, 0, 7, 5, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x4fe342675ede03c3ea7f1a733af6cfdcfa53f8d23ed23462aecec55d99f691c1dd2643ba4c0fb48f1eb8d53d71a82b8d1c571a84931f11263e624d1f849a408a137793bd8a24c7be498f8de74b3baf1311f606e390864a137593bd842b8d92571b4dde90f3af1301b4ddee5a59d271ef8b3d8a14e262938f8c6d3782548414a90842cf625c38c1a4e3e46ad9f2df7061b7c3bb55c1824d200d1cba4ee9131c71a567e68ca15ed8e38d232f3e965e7d4c55da0ee92e30f33b5e606ebb08657981b2ec2125bdad693a2bd67372abf2e949d200ab0cc542bda2857b54fe34471c6813f8d4a973444fe34aa5cd1942bb3a857683ba4a87749213f8d526733b49c7c493a3f1271f324e9024a9086952111271f3a4e903),
      (18, 0x2136b5c166e56fd9f249a2bcee9199dd23b3ba45a675ed0e38d49c71a233af6acfcd113f8d019d7b850af6ea15ecccebd99c71a7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54498 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 4, 0, 7, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54499 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54500 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 4, 0, 7, 5, 2, 0, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (16, 0x2a4660548b40a91d81522602a4680548b80a91e09468e128d42251a3c4a3514626eb8aa43715487a24996c34680)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54501 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 7, 5, 2, 0, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54502 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 4, 0, 7, 5, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54503 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 0, 7, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54504 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 6, 4, 0, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54505 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 6, 4, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54506 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 6, 4, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54507 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 6, 4, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54508 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 4, 0, 7, 5, 2, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54509 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 4, 0, 7, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54510 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 4, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54511 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 4, 0, 7, 5, 2, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54512 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 0, 7, 5, 2, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54513 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 0, 7, 5, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54514 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 7, 4, 0, 7, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (12, 0xa29b8541384e7e2e14e124f9a8b8532017a5e6e14896899431bd2649364456b4796a7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54515 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 7, 4, 0, 7, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54516 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 0, 1, 0, 0, 7, 4, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54517 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 1, 0, 0, 7, 4, 0, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54518 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 0, 1, 0, 0, 7, 4, 0, 7, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (82, 0x3e8b76ffc855f931b5fb1ab2eea705dd4deedd3cf77a797a321de9ca69e8c9c7cc65a7e8b787464abf931b3ef68cfc38fcfa5a11f393a9e1cf2bbde1cf6e9e8ebdbabd190f34e5357464e4e632d5c9a603934c0e8bc04cca717c538537637d6ec6e1dba979834e7387ac8ef538bd70f05bb1aaf6ea68edd4e9d8bacfa637df45e02eb8da2d506d7a637e345e0368bc07ce1c399c3d5f329c7e54f46c8a0b98d7e43131d8e18d46c1a7bb7c2ab2f01ea5e02e1bba503774a16ee93edcf169b6c37f6b8182ce42ad9c856a9a1974f201ac6376d7b723a9a1955917869e402d5bd38a5070b5343329e403d28386)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54519 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 0, 7, 4, 0, 7, 5, 2, 0, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1362
