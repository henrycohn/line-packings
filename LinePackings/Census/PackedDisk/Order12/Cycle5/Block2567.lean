module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2567

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102680 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 0, 8, 7, 4, 0, 6, 7, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102681 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 8, 7, 4, 0, 6, 7, 6, 4, 1] 4 14 w = true :=
  ⟨unpackHints 5 15 76 [
      (83, 0x8cd20232c71aeaecad780916718159288ca71f8cd20232c71aeaecad2819d240815b308a22b19090c200d582dd61eab8cd20232c71aeaecc938cd20232c71aeaecc8f1a6b0badc79b0806d0a4095781812a308ee7a265a220114999df435456d220122c579e6abedb819d240815b308a22ae819d240815b308a2293819d240815b308a22941ceceaa5878a8802b641ceceaa5878a8802b431ceceaa5878a8802b424ce20232c33be8a649a80916718159288ca7217009581856629122cef4ce20232c33be8a649c75a620118b49e346e727009581856629122d1b4095781812a308ee7e765a220114999df435477009581856629122d1c6d220122c579e6abee8819d240815b308a22b2819d240815b308a22af819d240815b308a2297819d240815b308a22989090c200d582dd61eac331c8100959d9511bdd8091671812a288caa3464d2023ac71aeb0e732619ca20055bc1129610819d240815b308a20b3332c8100938d14f13bfac0cb9d9c81008ce6e0619ca20055bc1129609332c8100938d14f13b8322440094d7de91e73261a0a2004ebc9149b728091671812a288cb17e03ac811a0c9d565a28e41a1450812b388c6a5603ac811a0c9d565a299332c8100959c54f2de112a4e30090bd1899ed1619ca20055bc112a03a619ca20055bc112a032819d240815b308a20a061a0a2004ebc914ab0c05a8c22a2893ce3a44161a0a2004ebc914ae0e12a8e30092bc589c75e64d2023ac71aeb0d987919d440810b308a3554a4520232c71ae6ec946a4520232c71ae6ec944332c8100938d14f13b79204fbd1503008c2a3461a0a2004ebc9149b7199009ab1ca11a175ca5a4520232c71ae6ec94a64d2023ac71aeb0d99164d2023ac71aeb0d98803ac811a0c9d565a282332c8100959c54f2de0a4520232c71ae6ec94d890099d98a119d5512512a8e30092bc589a23ab900fac94c30910930d61a0a2004ebc914ab0b71a4a20050bb514c222052ec22a2893ce3bae3052ec22a2893ce3a31461a0a2004ebc914ae0d919d440810b308a2b278cd20232c71aeaed1231ceceaa5878a880349c1ceceaa5878a88035ae8cd20232c71aeaed122)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102682 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 8, 7, 4, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102683 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 7, 4, 0, 6, 7, 6, 4, 1] 6 46 w = true :=
  ⟨unpackHints 5 15 76 [
      (24, 0x60096718549291012e1819d240815b308a22ad8090c200d59add61e7f8090a200d59b99606157dea022a433b608121165e834c66033965120e652c34c66033965121530053ab0968214f9a746009371857a2910130054a077d2e0121a5c59c30053ab0968214f9a736009371857a291012ff951e0122c569e2a9de0652c34c66033965121d819d240815b308a2292bc9e01228569e2a9bf165e834c66033965121a8090c200d59add61e82bc9e01228569e2a9bf06009371857a29101349619ca20055b4112956080915718179288ca0768090a200d59b99606168090a200d3b39940633)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102684 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 4, 0, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102685 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 7, 4, 0, 6, 7, 6, 4, 1] 10 1023 w = true :=
  ⟨unpackHints 5 15 76 [
      (9, 0x121ca200d59d99105ea33ad040813a308a1ee2b45e022a833b648161201156718549410d1ed19204d7d6c401a0b9ac9121ca200d7acd91061d121ca200d5b4d9105d9121ca200d59d99105e8121ca200d59d99105eb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102686 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 4, 0, 6, 7, 6, 4, 1] 10 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102687 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 7, 6, 4, 1] 8 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102688 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 7, 6, 4, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102689 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 6, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102690 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 0, 1, 6, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102691 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 1, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102692 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 1, 0, 0, 2, 0, 0, 1, 6, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102693 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 1, 0, 0, 2, 0, 0, 1, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102694 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 2, 0, 0, 1, 6, 7, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102695 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 0, 1, 6, 7, 6, 4, 1] 6 47 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102696 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 1, 6, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102697 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 0, 1, 6, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102698 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 1, 6, 7, 6, 4, 1] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102699 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 6, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102700 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102701 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 1, 6, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102702 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 0, 1, 6, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102703 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 0, 1, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102704 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 1, 6, 7, 6, 4, 1] 7 94 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102705 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 6, 7, 6, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102706 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 6, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102707 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 3, 0, 1, 6, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102708 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 1, 6, 7, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102709 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 1, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102710 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 3, 0, 1, 6, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102711 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 3, 0, 1, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102712 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 3, 0, 1, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102713 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 1, 6, 7, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102714 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 3, 0, 1, 6, 7, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102715 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 3, 0, 1, 6, 7, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102716 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 3, 0, 1, 6, 7, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102717 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 1, 6, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102718 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 1, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102719 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 3, 0, 1, 6, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2567
