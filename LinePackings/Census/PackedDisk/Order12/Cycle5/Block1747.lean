module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1747

private def images : List Nat := [
  0x1490aa008fbc5861220a9008fbd18613ac03209464950341c89004dbd1441410eb00cbacd8433ac88004dac9441224e800cbad984019c24115585e4c54ae241015838cc41a020494e2329780906059ca23293742a2418179288c90906041ca232d54424670815b308a700861424d42eb6442a670813b308a12900240d3655d633a00220566515212a40220d4659d0122003289675192232803285674112041c2418159288c02202518159308e03a62418158288c0220670813a308a65a867004b9c10475a6660811a288883aa660813b288803a6660811a288894114b89477b08001142430d584dd612200238d25519612a80220d3659d0859d2a89076a880b51d0989076a88012200328937599484916a99c35b08080906055ca232d37008615a0d42e7444a14b89477b080819c20490c22a97051d0989076a880019c0130904495484ae24180fa288c3004e242c962eb2100ca24a8963ef0100ca2229163ef2100c82424f536b644ae251811a308e85a4670809ab08a011825190fa5e50032802184f5491000906041ca232930008613a0d42e740224251811a308e78a4402150332d4b8a040214e33292012461299043ad433ac0130904495400a040214e33292]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69880 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 4, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69881 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 4, 5, 2, 0, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69882 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 5, 2, 0, 0, 4, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69883 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 5, 2, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69884 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 5, 2, 0, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69885 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 1, 0, 4, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69886 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1, 0, 4, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69887 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 1, 0, 4, 5, 2, 0, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69888 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 4, 5, 2, 0, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69889 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 4, 5, 2, 0, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69890 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 4, 5, 2, 0, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69891 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 5, 2, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69892 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 0, 4, 5, 2, 0, 0, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69893 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 4, 5, 2, 0, 0, 4, 1] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69894 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 5, 2, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69895 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69896 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 5, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69897 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 4, 5, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69898 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 2, 0, 4, 5, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69899 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 2, 0, 4, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69900 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 2, 0, 4, 5, 2, 0, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69901 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 4, 5, 2, 0, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69902 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 4, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69903 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 4, 5, 2, 0, 0, 4, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69904 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 5, 2, 0, 0, 4, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69905 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 5, 2, 0, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69906 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 4, 5, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69907 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 5, 2, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69908 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 5, 2, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69909 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 4, 5, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69910 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 4, 5, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69911 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 4, 5, 2, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69912 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 4, 5, 2, 0, 0, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69913 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 5, 2, 0, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69914 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 5, 5, 2, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (7, 0x40d5a10356c30b080c2c282061b0649a000090)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69915 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 2, 0, 0, 0, 0, 0, 5, 5, 2, 0, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69916 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 0, 0, 0, 0, 0, 5, 5, 2, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69917 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 0, 3, 2, 0, 0, 0, 0, 0, 5, 5, 2, 0, 0, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (96, 0xc2514309451b91cbec467dbed42efaae1b92cbae5047b4d0dec4953b13edabcbcb721bc6a638ba719f4c0bc6a1181cd50ae9fd6bc7818b4603fe681331e07da5848b4603fa480ca8c0d8a286ed841bc2106f180304a00c13803051f00586a1e71a879a6a1e75a879b7b1635d06ed721bc14cbd25d8fb1bc72f6f1b6d6a466532f4d4ce504ca191328635a7e75a8bc96a2f19a8bc86a2f29a8bc76619a8c0bc96118318463d5341094cb1d3541097646f5342b94ccee5a91a56a46553410d4cb1e54840d4d0af5333bd32e704cb9e932e6f4a01307818e4603f1180fb426864be4bd4271e509c774271e8fe3ec391634d4bd2301e70be38b292f2c950802004cc781fb18066c5849e),
      (32, 0xe342031a451e3400932866dc5b68d4ceec6913f2688b4cb9fb09446b91b6efb503b926e2e4feedb18736c5c0d449be84615cdd6ab4c615c249bec45c0b11870fe46fcdd6bf1a45ac9a0c1520ffc99de132e774cb9cf19f8e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69918 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 3, 2, 0, 0, 0, 0, 0, 5, 5, 2, 0, 0, 4, 1] 5 30 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (29, 0x132e7cee496b09457beab36e4ae68029ca105f6ea5a3b09272c25166c49488417f132e754cb9c719f91c2517b0945fbeab8ae4be5b12ac200a738029d6105f78417e68467bcdd6a7906c792032df004b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69919 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 3, 2, 0, 0, 0, 0, 0, 5, 5, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1747
