module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box15.Bounds

/-! # Gram checks for row 27136 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27136_15_gram1_run : box27136_15_gram0_left.bind (run row27136Orientation.signs 0 0x0) = box27136_15_gram0_left :=
  run_from_zero row27136Orientation.signs 0 box27136_15_gram0_left

private def box27136_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram0_left 0 0 4 7 (-115022299923417) false).map Grid.toRows)
private def box27136_15_gram1_left : Option (Grid 12) := box27136_15_gram1_leftRows.map Grid.ofRows
private theorem box27136_15_gram1_left_eq : splitChild? row27136Orientation.signs box27136_15_gram0_left 0 0 4 7 (-115022299923417) false = box27136_15_gram1_left := by decide +kernel

private def box27136_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram0_left 0 0 4 7 (-115022299923417) true).map Grid.toRows)
private def box27136_15_gram1_right : Option (Grid 12) := box27136_15_gram1_rightRows.map Grid.ofRows
private theorem box27136_15_gram1_right_eq : splitChild? row27136Orientation.signs box27136_15_gram0_left 0 0 4 7 (-115022299923417) true = box27136_15_gram1_right := by decide +kernel

private def box27136_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram1_left.bind (run row27136Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box27136_15_gram2_run0 : Option (Grid 12) := box27136_15_gram2_run0Rows.map Grid.ofRows
private theorem box27136_15_gram2_run0_eq : (box27136_15_gram1_left.bind (run row27136Orientation.signs 1 0x97a4)) = box27136_15_gram2_run0 := by decide +kernel

private theorem box27136_15_gram2_run : box27136_15_gram1_left.bind (run row27136Orientation.signs 1 0x97a4) = box27136_15_gram2_run0 :=
  box27136_15_gram2_run0_eq

def box27136_15_gram2 : Tree 12 := .close 1 0x97a4
private theorem box27136_15_gram2_checked : box27136_15_gram2.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box27136_15_gram2_run (by decide +kernel)

private theorem box27136_15_gram3_run : box27136_15_gram1_right.bind (run row27136Orientation.signs 0 0x0) = box27136_15_gram1_right :=
  run_from_zero row27136Orientation.signs 0 box27136_15_gram1_right

private def box27136_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram1_right 0 0 3 7 (77740127095028) false).map Grid.toRows)
private def box27136_15_gram3_left : Option (Grid 12) := box27136_15_gram3_leftRows.map Grid.ofRows
private theorem box27136_15_gram3_left_eq : splitChild? row27136Orientation.signs box27136_15_gram1_right 0 0 3 7 (77740127095028) false = box27136_15_gram3_left := by decide +kernel

private def box27136_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram1_right 0 0 3 7 (77740127095028) true).map Grid.toRows)
private def box27136_15_gram3_right : Option (Grid 12) := box27136_15_gram3_rightRows.map Grid.ofRows
private theorem box27136_15_gram3_right_eq : splitChild? row27136Orientation.signs box27136_15_gram1_right 0 0 3 7 (77740127095028) true = box27136_15_gram3_right := by decide +kernel

private def box27136_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram3_left.bind (run row27136Orientation.signs 1 0x7183))).map Grid.toRows)
private def box27136_15_gram4_run0 : Option (Grid 12) := box27136_15_gram4_run0Rows.map Grid.ofRows
private theorem box27136_15_gram4_run0_eq : (box27136_15_gram3_left.bind (run row27136Orientation.signs 1 0x7183)) = box27136_15_gram4_run0 := by decide +kernel

private theorem box27136_15_gram4_run : box27136_15_gram3_left.bind (run row27136Orientation.signs 1 0x7183) = box27136_15_gram4_run0 :=
  box27136_15_gram4_run0_eq

private def box27136_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram4_run0 0 0 4 7 (-72449335938510) false).map Grid.toRows)
private def box27136_15_gram4_left : Option (Grid 12) := box27136_15_gram4_leftRows.map Grid.ofRows
private theorem box27136_15_gram4_left_eq : splitChild? row27136Orientation.signs box27136_15_gram4_run0 0 0 4 7 (-72449335938510) false = box27136_15_gram4_left := by decide +kernel

private def box27136_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram4_run0 0 0 4 7 (-72449335938510) true).map Grid.toRows)
private def box27136_15_gram4_right : Option (Grid 12) := box27136_15_gram4_rightRows.map Grid.ofRows
private theorem box27136_15_gram4_right_eq : splitChild? row27136Orientation.signs box27136_15_gram4_run0 0 0 4 7 (-72449335938510) true = box27136_15_gram4_right := by decide +kernel

private def box27136_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram4_left.bind (run row27136Orientation.signs 9 0x97a4a973a39797a4a973937171a4a194a974))).map Grid.toRows)
private def box27136_15_gram5_run0 : Option (Grid 12) := box27136_15_gram5_run0Rows.map Grid.ofRows
private theorem box27136_15_gram5_run0_eq : (box27136_15_gram4_left.bind (run row27136Orientation.signs 9 0x97a4a973a39797a4a973937171a4a194a974)) = box27136_15_gram5_run0 := by decide +kernel

private theorem box27136_15_gram5_run : box27136_15_gram4_left.bind (run row27136Orientation.signs 9 0x97a4a973a39797a4a973937171a4a194a974) = box27136_15_gram5_run0 :=
  box27136_15_gram5_run0_eq

def box27136_15_gram5 : Tree 12 := .close 9 0x97a4a973a39797a4a973937171a4a194a974
private theorem box27136_15_gram5_checked : box27136_15_gram5.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box27136_15_gram5_run (by decide +kernel)

private def box27136_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram4_right.bind (run row27136Orientation.signs 17 0x7451754154a07140743054307130732032102197a073507370437031739893747143))).map Grid.toRows)
private def box27136_15_gram6_run0 : Option (Grid 12) := box27136_15_gram6_run0Rows.map Grid.ofRows
private theorem box27136_15_gram6_run0_eq : (box27136_15_gram4_right.bind (run row27136Orientation.signs 17 0x7451754154a07140743054307130732032102197a073507370437031739893747143)) = box27136_15_gram6_run0 := by decide +kernel

private theorem box27136_15_gram6_run : box27136_15_gram4_right.bind (run row27136Orientation.signs 17 0x7451754154a07140743054307130732032102197a073507370437031739893747143) = box27136_15_gram6_run0 :=
  box27136_15_gram6_run0_eq

def box27136_15_gram6 : Tree 12 := .close 17 0x7451754154a07140743054307130732032102197a073507370437031739893747143
private theorem box27136_15_gram6_checked : box27136_15_gram6.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box27136_15_gram6_run (by decide +kernel)

def box27136_15_gram4 : Tree 12 := .split 1 0x7183 4 7 (-72449335938510) box27136_15_gram5 box27136_15_gram6
private theorem box27136_15_gram4_checked : box27136_15_gram4.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box27136_15_gram4_run box27136_15_gram4_left_eq box27136_15_gram4_right_eq box27136_15_gram5_checked box27136_15_gram6_checked

private theorem box27136_15_gram7_run : box27136_15_gram3_right.bind (run row27136Orientation.signs 0 0x0) = box27136_15_gram3_right :=
  run_from_zero row27136Orientation.signs 0 box27136_15_gram3_right

private def box27136_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram3_right 0 0 4 7 (-72449335938510) false).map Grid.toRows)
private def box27136_15_gram7_left : Option (Grid 12) := box27136_15_gram7_leftRows.map Grid.ofRows
private theorem box27136_15_gram7_left_eq : splitChild? row27136Orientation.signs box27136_15_gram3_right 0 0 4 7 (-72449335938510) false = box27136_15_gram7_left := by decide +kernel

private def box27136_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram3_right 0 0 4 7 (-72449335938510) true).map Grid.toRows)
private def box27136_15_gram7_right : Option (Grid 12) := box27136_15_gram7_rightRows.map Grid.ofRows
private theorem box27136_15_gram7_right_eq : splitChild? row27136Orientation.signs box27136_15_gram3_right 0 0 4 7 (-72449335938510) true = box27136_15_gram7_right := by decide +kernel

private def box27136_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram7_left.bind (run row27136Orientation.signs 7 0x904371a4a19471947094a9749374))).map Grid.toRows)
private def box27136_15_gram8_run0 : Option (Grid 12) := box27136_15_gram8_run0Rows.map Grid.ofRows
private theorem box27136_15_gram8_run0_eq : (box27136_15_gram7_left.bind (run row27136Orientation.signs 7 0x904371a4a19471947094a9749374)) = box27136_15_gram8_run0 := by decide +kernel

private theorem box27136_15_gram8_run : box27136_15_gram7_left.bind (run row27136Orientation.signs 7 0x904371a4a19471947094a9749374) = box27136_15_gram8_run0 :=
  box27136_15_gram8_run0_eq

private def box27136_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram8_run0 0 0 3 7 (99733248854096) false).map Grid.toRows)
private def box27136_15_gram8_left : Option (Grid 12) := box27136_15_gram8_leftRows.map Grid.ofRows
private theorem box27136_15_gram8_left_eq : splitChild? row27136Orientation.signs box27136_15_gram8_run0 0 0 3 7 (99733248854096) false = box27136_15_gram8_left := by decide +kernel

private def box27136_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram8_run0 0 0 3 7 (99733248854096) true).map Grid.toRows)
private def box27136_15_gram8_right : Option (Grid 12) := box27136_15_gram8_rightRows.map Grid.ofRows
private theorem box27136_15_gram8_right_eq : splitChild? row27136Orientation.signs box27136_15_gram8_run0 0 0 3 7 (99733248854096) true = box27136_15_gram8_right := by decide +kernel

private def box27136_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram8_left.bind (run row27136Orientation.signs 2 0xb783b973))).map Grid.toRows)
private def box27136_15_gram9_run0 : Option (Grid 12) := box27136_15_gram9_run0Rows.map Grid.ofRows
private theorem box27136_15_gram9_run0_eq : (box27136_15_gram8_left.bind (run row27136Orientation.signs 2 0xb783b973)) = box27136_15_gram9_run0 := by decide +kernel

private theorem box27136_15_gram9_run : box27136_15_gram8_left.bind (run row27136Orientation.signs 2 0xb783b973) = box27136_15_gram9_run0 :=
  box27136_15_gram9_run0_eq

private def box27136_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram9_run0 0 0 4 7 (-93735817930964) false).map Grid.toRows)
private def box27136_15_gram9_left : Option (Grid 12) := box27136_15_gram9_leftRows.map Grid.ofRows
private theorem box27136_15_gram9_left_eq : splitChild? row27136Orientation.signs box27136_15_gram9_run0 0 0 4 7 (-93735817930964) false = box27136_15_gram9_left := by decide +kernel

private def box27136_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram9_run0 0 0 4 7 (-93735817930964) true).map Grid.toRows)
private def box27136_15_gram9_right : Option (Grid 12) := box27136_15_gram9_rightRows.map Grid.ofRows
private theorem box27136_15_gram9_right_eq : splitChild? row27136Orientation.signs box27136_15_gram9_run0 0 0 4 7 (-93735817930964) true = box27136_15_gram9_right := by decide +kernel

private def box27136_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram9_left.bind (run row27136Orientation.signs 32 0xb2a3ba73a2733270b730b7a9b0a9b2a7a397a297b08770a4a974a0749074b9a3b7a397a3ba53804384919371ba517041b1988497a397a197a09797a471a4a1947194a0947094a974937491749074))).map Grid.toRows)
private def box27136_15_gram10_run0 : Option (Grid 12) := box27136_15_gram10_run0Rows.map Grid.ofRows
private theorem box27136_15_gram10_run0_eq : (box27136_15_gram9_left.bind (run row27136Orientation.signs 32 0xb2a3ba73a2733270b730b7a9b0a9b2a7a397a297b08770a4a974a0749074b9a3b7a397a3ba53804384919371ba517041b1988497a397a197a09797a471a4a1947194a0947094a974937491749074)) = box27136_15_gram10_run0 := by decide +kernel

private def box27136_15_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram10_run0.bind (run row27136Orientation.signs 7 0xb2a3ba73a2733270b730b7a9b0a9))).map Grid.toRows)
private def box27136_15_gram10_run32 : Option (Grid 12) := box27136_15_gram10_run32Rows.map Grid.ofRows
private theorem box27136_15_gram10_run32_eq : (box27136_15_gram10_run0.bind (run row27136Orientation.signs 7 0xb2a3ba73a2733270b730b7a9b0a9)) = box27136_15_gram10_run32 := by decide +kernel

private theorem box27136_15_gram10_run : box27136_15_gram9_left.bind (run row27136Orientation.signs 39 0xb2a3ba73a2733270b730b7a9b0a9b2a7a397a297b08770a4a974a0749074b9a3b7a397a3ba53804384919371ba517041b1988497a397a197a09797a471a4a1947194a0947094a974937491749074) = box27136_15_gram10_run32 :=
  run_from_eq row27136Orientation.signs 32 7 0xb2a3ba73a2733270b730b7a9b0a9b2a7a397a297b08770a4a974a0749074b9a3b7a397a3ba53804384919371ba517041b1988497a397a197a09797a471a4a1947194a0947094a974937491749074 box27136_15_gram10_run0_eq (box27136_15_gram10_run32_eq)

def box27136_15_gram10 : Tree 12 := .close 39 0xb2a3ba73a2733270b730b7a9b0a9b2a7a397a297b08770a4a974a0749074b9a3b7a397a3ba53804384919371ba517041b1988497a397a197a09797a471a4a1947194a0947094a974937491749074
private theorem box27136_15_gram10_checked : box27136_15_gram10.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box27136_15_gram10_run (by decide +kernel)

private def box27136_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram9_right.bind (run row27136Orientation.signs 14 0xa0737043734174a0a34070a4a0747043a0417041a19771a4a9747143))).map Grid.toRows)
private def box27136_15_gram11_run0 : Option (Grid 12) := box27136_15_gram11_run0Rows.map Grid.ofRows
private theorem box27136_15_gram11_run0_eq : (box27136_15_gram9_right.bind (run row27136Orientation.signs 14 0xa0737043734174a0a34070a4a0747043a0417041a19771a4a9747143)) = box27136_15_gram11_run0 := by decide +kernel

private theorem box27136_15_gram11_run : box27136_15_gram9_right.bind (run row27136Orientation.signs 14 0xa0737043734174a0a34070a4a0747043a0417041a19771a4a9747143) = box27136_15_gram11_run0 :=
  box27136_15_gram11_run0_eq

def box27136_15_gram11 : Tree 12 := .close 14 0xa0737043734174a0a34070a4a0747043a0417041a19771a4a9747143
private theorem box27136_15_gram11_checked : box27136_15_gram11.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram9_right = true :=
  Tree.checkToFrom_close_eq box27136_15_gram11_run (by decide +kernel)

def box27136_15_gram9 : Tree 12 := .split 2 0xb783b973 4 7 (-93735817930964) box27136_15_gram10 box27136_15_gram11
private theorem box27136_15_gram9_checked : box27136_15_gram9.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram8_left = true :=
  Tree.checkToFrom_split_eq box27136_15_gram9_run box27136_15_gram9_left_eq box27136_15_gram9_right_eq box27136_15_gram10_checked box27136_15_gram11_checked

private theorem box27136_15_gram12_run : box27136_15_gram8_right.bind (run row27136Orientation.signs 0 0x0) = box27136_15_gram8_right :=
  run_from_zero row27136Orientation.signs 0 box27136_15_gram8_right

private def box27136_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram8_right 0 0 4 7 (-93735817930964) false).map Grid.toRows)
private def box27136_15_gram12_left : Option (Grid 12) := box27136_15_gram12_leftRows.map Grid.ofRows
private theorem box27136_15_gram12_left_eq : splitChild? row27136Orientation.signs box27136_15_gram8_right 0 0 4 7 (-93735817930964) false = box27136_15_gram12_left := by decide +kernel

private def box27136_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram8_right 0 0 4 7 (-93735817930964) true).map Grid.toRows)
private def box27136_15_gram12_right : Option (Grid 12) := box27136_15_gram12_rightRows.map Grid.ofRows
private theorem box27136_15_gram12_right_eq : splitChild? row27136Orientation.signs box27136_15_gram8_right 0 0 4 7 (-93735817930964) true = box27136_15_gram12_right := by decide +kernel

private def box27136_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram12_left.bind (run row27136Orientation.signs 32 0x92bab2a992a7a29792a6b296a296a6b3b9a3ba53ba51a940a34063a9b198a697a297a974a174a07481437692b98284919270a097b1a597a4719470949374a17491749074847371437043))).map Grid.toRows)
private def box27136_15_gram13_run0 : Option (Grid 12) := box27136_15_gram13_run0Rows.map Grid.ofRows
private theorem box27136_15_gram13_run0_eq : (box27136_15_gram12_left.bind (run row27136Orientation.signs 32 0x92bab2a992a7a29792a6b296a296a6b3b9a3ba53ba51a940a34063a9b198a697a297a974a174a07481437692b98284919270a097b1a597a4719470949374a17491749074847371437043)) = box27136_15_gram13_run0 := by decide +kernel

private def box27136_15_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram13_run0.bind (run row27136Orientation.signs 5 0x92bab2a992a7a29792a6))).map Grid.toRows)
private def box27136_15_gram13_run32 : Option (Grid 12) := box27136_15_gram13_run32Rows.map Grid.ofRows
private theorem box27136_15_gram13_run32_eq : (box27136_15_gram13_run0.bind (run row27136Orientation.signs 5 0x92bab2a992a7a29792a6)) = box27136_15_gram13_run32 := by decide +kernel

private theorem box27136_15_gram13_run : box27136_15_gram12_left.bind (run row27136Orientation.signs 37 0x92bab2a992a7a29792a6b296a296a6b3b9a3ba53ba51a940a34063a9b198a697a297a974a174a07481437692b98284919270a097b1a597a4719470949374a17491749074847371437043) = box27136_15_gram13_run32 :=
  run_from_eq row27136Orientation.signs 32 5 0x92bab2a992a7a29792a6b296a296a6b3b9a3ba53ba51a940a34063a9b198a697a297a974a174a07481437692b98284919270a097b1a597a4719470949374a17491749074847371437043 box27136_15_gram13_run0_eq (box27136_15_gram13_run32_eq)

def box27136_15_gram13 : Tree 12 := .close 37 0x92bab2a992a7a29792a6b296a296a6b3b9a3ba53ba51a940a34063a9b198a697a297a974a174a07481437692b98284919270a097b1a597a4719470949374a17491749074847371437043
private theorem box27136_15_gram13_checked : box27136_15_gram13.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box27136_15_gram13_run (by decide +kernel)

private def box27136_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram12_right.bind (run row27136Orientation.signs 7 0xa041b1a5a17471a4a194a9749374))).map Grid.toRows)
private def box27136_15_gram14_run0 : Option (Grid 12) := box27136_15_gram14_run0Rows.map Grid.ofRows
private theorem box27136_15_gram14_run0_eq : (box27136_15_gram12_right.bind (run row27136Orientation.signs 7 0xa041b1a5a17471a4a194a9749374)) = box27136_15_gram14_run0 := by decide +kernel

private theorem box27136_15_gram14_run : box27136_15_gram12_right.bind (run row27136Orientation.signs 7 0xa041b1a5a17471a4a194a9749374) = box27136_15_gram14_run0 :=
  box27136_15_gram14_run0_eq

private def box27136_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram14_run0 0 0 3 7 (110729809733630) false).map Grid.toRows)
private def box27136_15_gram14_left : Option (Grid 12) := box27136_15_gram14_leftRows.map Grid.ofRows
private theorem box27136_15_gram14_left_eq : splitChild? row27136Orientation.signs box27136_15_gram14_run0 0 0 3 7 (110729809733630) false = box27136_15_gram14_left := by decide +kernel

private def box27136_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram14_run0 0 0 3 7 (110729809733630) true).map Grid.toRows)
private def box27136_15_gram14_right : Option (Grid 12) := box27136_15_gram14_rightRows.map Grid.ofRows
private theorem box27136_15_gram14_right_eq : splitChild? row27136Orientation.signs box27136_15_gram14_run0 0 0 3 7 (110729809733630) true = box27136_15_gram14_right := by decide +kernel

private def box27136_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram14_left.bind (run row27136Orientation.signs 6 0xb9a3ba53ba51b051b198b973))).map Grid.toRows)
private def box27136_15_gram15_run0 : Option (Grid 12) := box27136_15_gram15_run0Rows.map Grid.ofRows
private theorem box27136_15_gram15_run0_eq : (box27136_15_gram14_left.bind (run row27136Orientation.signs 6 0xb9a3ba53ba51b051b198b973)) = box27136_15_gram15_run0 := by decide +kernel

private theorem box27136_15_gram15_run : box27136_15_gram14_left.bind (run row27136Orientation.signs 6 0xb9a3ba53ba51b051b198b973) = box27136_15_gram15_run0 :=
  box27136_15_gram15_run0_eq

private def box27136_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram15_run0 0 0 4 7 (-83092576934737) false).map Grid.toRows)
private def box27136_15_gram15_left : Option (Grid 12) := box27136_15_gram15_leftRows.map Grid.ofRows
private theorem box27136_15_gram15_left_eq : splitChild? row27136Orientation.signs box27136_15_gram15_run0 0 0 4 7 (-83092576934737) false = box27136_15_gram15_left := by decide +kernel

private def box27136_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram15_run0 0 0 4 7 (-83092576934737) true).map Grid.toRows)
private def box27136_15_gram15_right : Option (Grid 12) := box27136_15_gram15_rightRows.map Grid.ofRows
private theorem box27136_15_gram15_right_eq : splitChild? row27136Orientation.signs box27136_15_gram15_run0 0 0 4 7 (-83092576934737) true = box27136_15_gram15_right := by decide +kernel

private def box27136_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram15_left.bind (run row27136Orientation.signs 18 0xb4a0b0a9b073ba53b783a341b49870a4a974a1749174a074907497a471a470a471947094))).map Grid.toRows)
private def box27136_15_gram16_run0 : Option (Grid 12) := box27136_15_gram16_run0Rows.map Grid.ofRows
private theorem box27136_15_gram16_run0_eq : (box27136_15_gram15_left.bind (run row27136Orientation.signs 18 0xb4a0b0a9b073ba53b783a341b49870a4a974a1749174a074907497a471a470a471947094)) = box27136_15_gram16_run0 := by decide +kernel

private theorem box27136_15_gram16_run : box27136_15_gram15_left.bind (run row27136Orientation.signs 18 0xb4a0b0a9b073ba53b783a341b49870a4a974a1749174a074907497a471a470a471947094) = box27136_15_gram16_run0 :=
  box27136_15_gram16_run0_eq

private def box27136_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram16_run0 0 0 3 7 (105231529293863) false).map Grid.toRows)
private def box27136_15_gram16_left : Option (Grid 12) := box27136_15_gram16_leftRows.map Grid.ofRows
private theorem box27136_15_gram16_left_eq : splitChild? row27136Orientation.signs box27136_15_gram16_run0 0 0 3 7 (105231529293863) false = box27136_15_gram16_left := by decide +kernel

private def box27136_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram16_run0 0 0 3 7 (105231529293863) true).map Grid.toRows)
private def box27136_15_gram16_right : Option (Grid 12) := box27136_15_gram16_rightRows.map Grid.ofRows
private theorem box27136_15_gram16_right_eq : splitChild? row27136Orientation.signs box27136_15_gram16_run0 0 0 3 7 (105231529293863) true = box27136_15_gram16_right := by decide +kernel

private def box27136_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram16_left.bind (run row27136Orientation.signs 7 0xb3a7ba97b7a397a3a973b9a0b740))).map Grid.toRows)
private def box27136_15_gram17_run0 : Option (Grid 12) := box27136_15_gram17_run0Rows.map Grid.ofRows
private theorem box27136_15_gram17_run0_eq : (box27136_15_gram16_left.bind (run row27136Orientation.signs 7 0xb3a7ba97b7a397a3a973b9a0b740)) = box27136_15_gram17_run0 := by decide +kernel

private theorem box27136_15_gram17_run : box27136_15_gram16_left.bind (run row27136Orientation.signs 7 0xb3a7ba97b7a397a3a973b9a0b740) = box27136_15_gram17_run0 :=
  box27136_15_gram17_run0_eq

def box27136_15_gram17 : Tree 12 := .close 7 0xb3a7ba97b7a397a3a973b9a0b740
private theorem box27136_15_gram17_checked : box27136_15_gram17.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box27136_15_gram17_run (by decide +kernel)

private def box27136_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram16_right.bind (run row27136Orientation.signs 23 0xb1a5ba74ba97b740b9a0b4a0b0a9b498b084a97497a3ba5380438491b4a0b398b1989374b48384738173b073b9a0))).map Grid.toRows)
private def box27136_15_gram18_run0 : Option (Grid 12) := box27136_15_gram18_run0Rows.map Grid.ofRows
private theorem box27136_15_gram18_run0_eq : (box27136_15_gram16_right.bind (run row27136Orientation.signs 23 0xb1a5ba74ba97b740b9a0b4a0b0a9b498b084a97497a3ba5380438491b4a0b398b1989374b48384738173b073b9a0)) = box27136_15_gram18_run0 := by decide +kernel

private theorem box27136_15_gram18_run : box27136_15_gram16_right.bind (run row27136Orientation.signs 23 0xb1a5ba74ba97b740b9a0b4a0b0a9b498b084a97497a3ba5380438491b4a0b398b1989374b48384738173b073b9a0) = box27136_15_gram18_run0 :=
  box27136_15_gram18_run0_eq

def box27136_15_gram18 : Tree 12 := .close 23 0xb1a5ba74ba97b740b9a0b4a0b0a9b498b084a97497a3ba5380438491b4a0b398b1989374b48384738173b073b9a0
private theorem box27136_15_gram18_checked : box27136_15_gram18.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram16_right = true :=
  Tree.checkToFrom_close_eq box27136_15_gram18_run (by decide +kernel)

def box27136_15_gram16 : Tree 12 := .split 18 0xb4a0b0a9b073ba53b783a341b49870a4a974a1749174a074907497a471a470a471947094 3 7 (105231529293863) box27136_15_gram17 box27136_15_gram18
private theorem box27136_15_gram16_checked : box27136_15_gram16.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram15_left = true :=
  Tree.checkToFrom_split_eq box27136_15_gram16_run box27136_15_gram16_left_eq box27136_15_gram16_right_eq box27136_15_gram17_checked box27136_15_gram18_checked

private def box27136_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram15_right.bind (run row27136Orientation.signs 24 0xba70b7a9b0a9a9749074b9a3b7a3b0a3b7819781ba51a340a140b198b1a571a470a4a974a1749174a074817371437043))).map Grid.toRows)
private def box27136_15_gram19_run0 : Option (Grid 12) := box27136_15_gram19_run0Rows.map Grid.ofRows
private theorem box27136_15_gram19_run0_eq : (box27136_15_gram15_right.bind (run row27136Orientation.signs 24 0xba70b7a9b0a9a9749074b9a3b7a3b0a3b7819781ba51a340a140b198b1a571a470a4a974a1749174a074817371437043)) = box27136_15_gram19_run0 := by decide +kernel

private theorem box27136_15_gram19_run : box27136_15_gram15_right.bind (run row27136Orientation.signs 24 0xba70b7a9b0a9a9749074b9a3b7a3b0a3b7819781ba51a340a140b198b1a571a470a4a974a1749174a074817371437043) = box27136_15_gram19_run0 :=
  box27136_15_gram19_run0_eq

def box27136_15_gram19 : Tree 12 := .close 24 0xba70b7a9b0a9a9749074b9a3b7a3b0a3b7819781ba51a340a140b198b1a571a470a4a974a1749174a074817371437043
private theorem box27136_15_gram19_checked : box27136_15_gram19.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box27136_15_gram19_run (by decide +kernel)

def box27136_15_gram15 : Tree 12 := .split 6 0xb9a3ba53ba51b051b198b973 4 7 (-83092576934737) box27136_15_gram16 box27136_15_gram19
private theorem box27136_15_gram15_checked : box27136_15_gram15.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box27136_15_gram15_run box27136_15_gram15_left_eq box27136_15_gram15_right_eq box27136_15_gram16_checked box27136_15_gram19_checked

private def box27136_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram14_right.bind (run row27136Orientation.signs 6 0xb051b198b9739374b7838473))).map Grid.toRows)
private def box27136_15_gram20_run0 : Option (Grid 12) := box27136_15_gram20_run0Rows.map Grid.ofRows
private theorem box27136_15_gram20_run0_eq : (box27136_15_gram14_right.bind (run row27136Orientation.signs 6 0xb051b198b9739374b7838473)) = box27136_15_gram20_run0 := by decide +kernel

private theorem box27136_15_gram20_run : box27136_15_gram14_right.bind (run row27136Orientation.signs 6 0xb051b198b9739374b7838473) = box27136_15_gram20_run0 :=
  box27136_15_gram20_run0_eq

private def box27136_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram20_run0 0 0 4 7 (-83092576934737) false).map Grid.toRows)
private def box27136_15_gram20_left : Option (Grid 12) := box27136_15_gram20_leftRows.map Grid.ofRows
private theorem box27136_15_gram20_left_eq : splitChild? row27136Orientation.signs box27136_15_gram20_run0 0 0 4 7 (-83092576934737) false = box27136_15_gram20_left := by decide +kernel

private def box27136_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram20_run0 0 0 4 7 (-83092576934737) true).map Grid.toRows)
private def box27136_15_gram20_right : Option (Grid 12) := box27136_15_gram20_rightRows.map Grid.ofRows
private theorem box27136_15_gram20_right_eq : splitChild? row27136Orientation.signs box27136_15_gram20_run0 0 0 4 7 (-83092576934737) true = box27136_15_gram20_right := by decide +kernel

private def box27136_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram20_left.bind (run row27136Orientation.signs 32 0xb1a5ba74b781b4a0b740b0a9b498b198b084ba5381438491a341b9a0b4a0b4a5a974a174a074ba5381439043804354a18491ba51b19897a471947094a1749174b47384738173b07371437043))).map Grid.toRows)
private def box27136_15_gram21_run0 : Option (Grid 12) := box27136_15_gram21_run0Rows.map Grid.ofRows
private theorem box27136_15_gram21_run0_eq : (box27136_15_gram20_left.bind (run row27136Orientation.signs 32 0xb1a5ba74b781b4a0b740b0a9b498b198b084ba5381438491a341b9a0b4a0b4a5a974a174a074ba5381439043804354a18491ba51b19897a471947094a1749174b47384738173b07371437043)) = box27136_15_gram21_run0 := by decide +kernel

private def box27136_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram21_run0.bind (run row27136Orientation.signs 6 0xb1a5ba74b781b4a0b740b0a9))).map Grid.toRows)
private def box27136_15_gram21_run32 : Option (Grid 12) := box27136_15_gram21_run32Rows.map Grid.ofRows
private theorem box27136_15_gram21_run32_eq : (box27136_15_gram21_run0.bind (run row27136Orientation.signs 6 0xb1a5ba74b781b4a0b740b0a9)) = box27136_15_gram21_run32 := by decide +kernel

private theorem box27136_15_gram21_run : box27136_15_gram20_left.bind (run row27136Orientation.signs 38 0xb1a5ba74b781b4a0b740b0a9b498b198b084ba5381438491a341b9a0b4a0b4a5a974a174a074ba5381439043804354a18491ba51b19897a471947094a1749174b47384738173b07371437043) = box27136_15_gram21_run32 :=
  run_from_eq row27136Orientation.signs 32 6 0xb1a5ba74b781b4a0b740b0a9b498b198b084ba5381438491a341b9a0b4a0b4a5a974a174a074ba5381439043804354a18491ba51b19897a471947094a1749174b47384738173b07371437043 box27136_15_gram21_run0_eq (box27136_15_gram21_run32_eq)

def box27136_15_gram21 : Tree 12 := .close 38 0xb1a5ba74b781b4a0b740b0a9b498b198b084ba5381438491a341b9a0b4a0b4a5a974a174a074ba5381439043804354a18491ba51b19897a471947094a1749174b47384738173b07371437043
private theorem box27136_15_gram21_checked : box27136_15_gram21.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box27136_15_gram21_run (by decide +kernel)

private def box27136_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram20_right.bind (run row27136Orientation.signs 13 0xb0a3ba53ba51b198b1a5917481438491ba51b19871a4a1749174))).map Grid.toRows)
private def box27136_15_gram22_run0 : Option (Grid 12) := box27136_15_gram22_run0Rows.map Grid.ofRows
private theorem box27136_15_gram22_run0_eq : (box27136_15_gram20_right.bind (run row27136Orientation.signs 13 0xb0a3ba53ba51b198b1a5917481438491ba51b19871a4a1749174)) = box27136_15_gram22_run0 := by decide +kernel

private theorem box27136_15_gram22_run : box27136_15_gram20_right.bind (run row27136Orientation.signs 13 0xb0a3ba53ba51b198b1a5917481438491ba51b19871a4a1749174) = box27136_15_gram22_run0 :=
  box27136_15_gram22_run0_eq

private def box27136_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram22_run0 0 0 3 7 (116228090173397) false).map Grid.toRows)
private def box27136_15_gram22_left : Option (Grid 12) := box27136_15_gram22_leftRows.map Grid.ofRows
private theorem box27136_15_gram22_left_eq : splitChild? row27136Orientation.signs box27136_15_gram22_run0 0 0 3 7 (116228090173397) false = box27136_15_gram22_left := by decide +kernel

private def box27136_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram22_run0 0 0 3 7 (116228090173397) true).map Grid.toRows)
private def box27136_15_gram22_right : Option (Grid 12) := box27136_15_gram22_rightRows.map Grid.ofRows
private theorem box27136_15_gram22_right_eq : splitChild? row27136Orientation.signs box27136_15_gram22_run0 0 0 3 7 (116228090173397) true = box27136_15_gram22_right := by decide +kernel

private def box27136_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram22_left.bind (run row27136Orientation.signs 4 0xb9a0b07370a47143))).map Grid.toRows)
private def box27136_15_gram23_run0 : Option (Grid 12) := box27136_15_gram23_run0Rows.map Grid.ofRows
private theorem box27136_15_gram23_run0_eq : (box27136_15_gram22_left.bind (run row27136Orientation.signs 4 0xb9a0b07370a47143)) = box27136_15_gram23_run0 := by decide +kernel

private theorem box27136_15_gram23_run : box27136_15_gram22_left.bind (run row27136Orientation.signs 4 0xb9a0b07370a47143) = box27136_15_gram23_run0 :=
  box27136_15_gram23_run0_eq

private def box27136_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram23_run0 0 0 4 7 (-77770956436624) false).map Grid.toRows)
private def box27136_15_gram23_left : Option (Grid 12) := box27136_15_gram23_leftRows.map Grid.ofRows
private theorem box27136_15_gram23_left_eq : splitChild? row27136Orientation.signs box27136_15_gram23_run0 0 0 4 7 (-77770956436624) false = box27136_15_gram23_left := by decide +kernel

private def box27136_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram23_run0 0 0 4 7 (-77770956436624) true).map Grid.toRows)
private def box27136_15_gram23_right : Option (Grid 12) := box27136_15_gram23_rightRows.map Grid.ofRows
private theorem box27136_15_gram23_right_eq : splitChild? row27136Orientation.signs box27136_15_gram23_run0 0 0 4 7 (-77770956436624) true = box27136_15_gram23_right := by decide +kernel

private def box27136_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram23_left.bind (run row27136Orientation.signs 28 0xb1a5ba74b783b740b0a9b498a974904384919781ba51b4a0b0a9b498b198b1a571a470a4a974a1749174a07484738173b073714370437041))).map Grid.toRows)
private def box27136_15_gram24_run0 : Option (Grid 12) := box27136_15_gram24_run0Rows.map Grid.ofRows
private theorem box27136_15_gram24_run0_eq : (box27136_15_gram23_left.bind (run row27136Orientation.signs 28 0xb1a5ba74b783b740b0a9b498a974904384919781ba51b4a0b0a9b498b198b1a571a470a4a974a1749174a07484738173b073714370437041)) = box27136_15_gram24_run0 := by decide +kernel

private theorem box27136_15_gram24_run : box27136_15_gram23_left.bind (run row27136Orientation.signs 28 0xb1a5ba74b783b740b0a9b498a974904384919781ba51b4a0b0a9b498b198b1a571a470a4a974a1749174a07484738173b073714370437041) = box27136_15_gram24_run0 :=
  box27136_15_gram24_run0_eq

def box27136_15_gram24 : Tree 12 := .close 28 0xb1a5ba74b783b740b0a9b498a974904384919781ba51b4a0b0a9b498b198b1a571a470a4a974a1749174a07484738173b073714370437041
private theorem box27136_15_gram24_checked : box27136_15_gram24.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram23_left = true :=
  Tree.checkToFrom_close_eq box27136_15_gram24_run (by decide +kernel)

private def box27136_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram23_right.bind (run row27136Orientation.signs 19 0xb05454b350a3b453b04350b154a153a1b4a0a340b498b198b1a5a174a0748473817371437043))).map Grid.toRows)
private def box27136_15_gram25_run0 : Option (Grid 12) := box27136_15_gram25_run0Rows.map Grid.ofRows
private theorem box27136_15_gram25_run0_eq : (box27136_15_gram23_right.bind (run row27136Orientation.signs 19 0xb05454b350a3b453b04350b154a153a1b4a0a340b498b198b1a5a174a0748473817371437043)) = box27136_15_gram25_run0 := by decide +kernel

private theorem box27136_15_gram25_run : box27136_15_gram23_right.bind (run row27136Orientation.signs 19 0xb05454b350a3b453b04350b154a153a1b4a0a340b498b198b1a5a174a0748473817371437043) = box27136_15_gram25_run0 :=
  box27136_15_gram25_run0_eq

def box27136_15_gram25 : Tree 12 := .close 19 0xb05454b350a3b453b04350b154a153a1b4a0a340b498b198b1a5a174a0748473817371437043
private theorem box27136_15_gram25_checked : box27136_15_gram25.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box27136_15_gram25_run (by decide +kernel)

def box27136_15_gram23 : Tree 12 := .split 4 0xb9a0b07370a47143 4 7 (-77770956436624) box27136_15_gram24 box27136_15_gram25
private theorem box27136_15_gram23_checked : box27136_15_gram23.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram22_left = true :=
  Tree.checkToFrom_split_eq box27136_15_gram23_run box27136_15_gram23_left_eq box27136_15_gram23_right_eq box27136_15_gram24_checked box27136_15_gram25_checked

private def box27136_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram22_right.bind (run row27136Orientation.signs 5 0xb4988491b9a0b0737043))).map Grid.toRows)
private def box27136_15_gram26_run0 : Option (Grid 12) := box27136_15_gram26_run0Rows.map Grid.ofRows
private theorem box27136_15_gram26_run0_eq : (box27136_15_gram22_right.bind (run row27136Orientation.signs 5 0xb4988491b9a0b0737043)) = box27136_15_gram26_run0 := by decide +kernel

private theorem box27136_15_gram26_run : box27136_15_gram22_right.bind (run row27136Orientation.signs 5 0xb4988491b9a0b0737043) = box27136_15_gram26_run0 :=
  box27136_15_gram26_run0_eq

private def box27136_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram26_run0 0 0 4 7 (-77770956436624) false).map Grid.toRows)
private def box27136_15_gram26_left : Option (Grid 12) := box27136_15_gram26_leftRows.map Grid.ofRows
private theorem box27136_15_gram26_left_eq : splitChild? row27136Orientation.signs box27136_15_gram26_run0 0 0 4 7 (-77770956436624) false = box27136_15_gram26_left := by decide +kernel

private def box27136_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram26_run0 0 0 4 7 (-77770956436624) true).map Grid.toRows)
private def box27136_15_gram26_right : Option (Grid 12) := box27136_15_gram26_rightRows.map Grid.ofRows
private theorem box27136_15_gram26_right_eq : splitChild? row27136Orientation.signs box27136_15_gram26_run0 0 0 4 7 (-77770956436624) true = box27136_15_gram26_right := by decide +kernel

private def box27136_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram26_left.bind (run row27136Orientation.signs 27 0xb1a5ba74b783b4a0b740b0a9b084a974a174a0749783b4a0b0a9b19871947094a9749374a0749074b48384738173b073807371437043))).map Grid.toRows)
private def box27136_15_gram27_run0 : Option (Grid 12) := box27136_15_gram27_run0Rows.map Grid.ofRows
private theorem box27136_15_gram27_run0_eq : (box27136_15_gram26_left.bind (run row27136Orientation.signs 27 0xb1a5ba74b783b4a0b740b0a9b084a974a174a0749783b4a0b0a9b19871947094a9749374a0749074b48384738173b073807371437043)) = box27136_15_gram27_run0 := by decide +kernel

private theorem box27136_15_gram27_run : box27136_15_gram26_left.bind (run row27136Orientation.signs 27 0xb1a5ba74b783b4a0b740b0a9b084a974a174a0749783b4a0b0a9b19871947094a9749374a0749074b48384738173b073807371437043) = box27136_15_gram27_run0 :=
  box27136_15_gram27_run0_eq

def box27136_15_gram27 : Tree 12 := .close 27 0xb1a5ba74b783b4a0b740b0a9b084a974a174a0749783b4a0b0a9b19871947094a9749374a0749074b48384738173b073807371437043
private theorem box27136_15_gram27_checked : box27136_15_gram27.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box27136_15_gram27_run (by decide +kernel)

private def box27136_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram26_right.bind (run row27136Orientation.signs 8 0x8491b4a0b4989174b9a3a07481737143))).map Grid.toRows)
private def box27136_15_gram28_run0 : Option (Grid 12) := box27136_15_gram28_run0Rows.map Grid.ofRows
private theorem box27136_15_gram28_run0_eq : (box27136_15_gram26_right.bind (run row27136Orientation.signs 8 0x8491b4a0b4989174b9a3a07481737143)) = box27136_15_gram28_run0 := by decide +kernel

private theorem box27136_15_gram28_run : box27136_15_gram26_right.bind (run row27136Orientation.signs 8 0x8491b4a0b4989174b9a3a07481737143) = box27136_15_gram28_run0 :=
  box27136_15_gram28_run0_eq

private def box27136_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram28_run0 0 0 3 7 (118977230393281) false).map Grid.toRows)
private def box27136_15_gram28_left : Option (Grid 12) := box27136_15_gram28_leftRows.map Grid.ofRows
private theorem box27136_15_gram28_left_eq : splitChild? row27136Orientation.signs box27136_15_gram28_run0 0 0 3 7 (118977230393281) false = box27136_15_gram28_left := by decide +kernel

private def box27136_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram28_run0 0 0 3 7 (118977230393281) true).map Grid.toRows)
private def box27136_15_gram28_right : Option (Grid 12) := box27136_15_gram28_rightRows.map Grid.ofRows
private theorem box27136_15_gram28_right_eq : splitChild? row27136Orientation.signs box27136_15_gram28_run0 0 0 3 7 (118977230393281) true = box27136_15_gram28_right := by decide +kernel

private def box27136_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram28_left.bind (run row27136Orientation.signs 18 0xb0a4b084ba518041b4a0b0a9b498b198b1a5b0849084a174a07484738173807371437043))).map Grid.toRows)
private def box27136_15_gram29_run0 : Option (Grid 12) := box27136_15_gram29_run0Rows.map Grid.ofRows
private theorem box27136_15_gram29_run0_eq : (box27136_15_gram28_left.bind (run row27136Orientation.signs 18 0xb0a4b084ba518041b4a0b0a9b498b198b1a5b0849084a174a07484738173807371437043)) = box27136_15_gram29_run0 := by decide +kernel

private theorem box27136_15_gram29_run : box27136_15_gram28_left.bind (run row27136Orientation.signs 18 0xb0a4b084ba518041b4a0b0a9b498b198b1a5b0849084a174a07484738173807371437043) = box27136_15_gram29_run0 :=
  box27136_15_gram29_run0_eq

def box27136_15_gram29 : Tree 12 := .close 18 0xb0a4b084ba518041b4a0b0a9b498b198b1a5b0849084a174a07484738173807371437043
private theorem box27136_15_gram29_checked : box27136_15_gram29.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box27136_15_gram29_run (by decide +kernel)

private def box27136_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram28_right.bind (run row27136Orientation.signs 22 0xb1a5ba74b4a0b498b784b084b4a0b7408430b0a9b498b198b084a974a174a074907484738173807371437043))).map Grid.toRows)
private def box27136_15_gram30_run0 : Option (Grid 12) := box27136_15_gram30_run0Rows.map Grid.ofRows
private theorem box27136_15_gram30_run0_eq : (box27136_15_gram28_right.bind (run row27136Orientation.signs 22 0xb1a5ba74b4a0b498b784b084b4a0b7408430b0a9b498b198b084a974a174a074907484738173807371437043)) = box27136_15_gram30_run0 := by decide +kernel

private theorem box27136_15_gram30_run : box27136_15_gram28_right.bind (run row27136Orientation.signs 22 0xb1a5ba74b4a0b498b784b084b4a0b7408430b0a9b498b198b084a974a174a074907484738173807371437043) = box27136_15_gram30_run0 :=
  box27136_15_gram30_run0_eq

def box27136_15_gram30 : Tree 12 := .close 22 0xb1a5ba74b4a0b498b784b084b4a0b7408430b0a9b498b198b084a974a174a074907484738173807371437043
private theorem box27136_15_gram30_checked : box27136_15_gram30.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box27136_15_gram30_run (by decide +kernel)

def box27136_15_gram28 : Tree 12 := .split 8 0x8491b4a0b4989174b9a3a07481737143 3 7 (118977230393281) box27136_15_gram29 box27136_15_gram30
private theorem box27136_15_gram28_checked : box27136_15_gram28.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box27136_15_gram28_run box27136_15_gram28_left_eq box27136_15_gram28_right_eq box27136_15_gram29_checked box27136_15_gram30_checked

def box27136_15_gram26 : Tree 12 := .split 5 0xb4988491b9a0b0737043 4 7 (-77770956436624) box27136_15_gram27 box27136_15_gram28
private theorem box27136_15_gram26_checked : box27136_15_gram26.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram22_right = true :=
  Tree.checkToFrom_split_eq box27136_15_gram26_run box27136_15_gram26_left_eq box27136_15_gram26_right_eq box27136_15_gram27_checked box27136_15_gram28_checked

def box27136_15_gram22 : Tree 12 := .split 13 0xb0a3ba53ba51b198b1a5917481438491ba51b19871a4a1749174 3 7 (116228090173397) box27136_15_gram23 box27136_15_gram26
private theorem box27136_15_gram22_checked : box27136_15_gram22.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box27136_15_gram22_run box27136_15_gram22_left_eq box27136_15_gram22_right_eq box27136_15_gram23_checked box27136_15_gram26_checked

def box27136_15_gram20 : Tree 12 := .split 6 0xb051b198b9739374b7838473 4 7 (-83092576934737) box27136_15_gram21 box27136_15_gram22
private theorem box27136_15_gram20_checked : box27136_15_gram20.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box27136_15_gram20_run box27136_15_gram20_left_eq box27136_15_gram20_right_eq box27136_15_gram21_checked box27136_15_gram22_checked

def box27136_15_gram14 : Tree 12 := .split 7 0xa041b1a5a17471a4a194a9749374 3 7 (110729809733630) box27136_15_gram15 box27136_15_gram20
private theorem box27136_15_gram14_checked : box27136_15_gram14.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box27136_15_gram14_run box27136_15_gram14_left_eq box27136_15_gram14_right_eq box27136_15_gram15_checked box27136_15_gram20_checked

def box27136_15_gram12 : Tree 12 := .split 0 0x0 4 7 (-93735817930964) box27136_15_gram13 box27136_15_gram14
private theorem box27136_15_gram12_checked : box27136_15_gram12.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box27136_15_gram12_run box27136_15_gram12_left_eq box27136_15_gram12_right_eq box27136_15_gram13_checked box27136_15_gram14_checked

def box27136_15_gram8 : Tree 12 := .split 7 0x904371a4a19471947094a9749374 3 7 (99733248854096) box27136_15_gram9 box27136_15_gram12
private theorem box27136_15_gram8_checked : box27136_15_gram8.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box27136_15_gram8_run box27136_15_gram8_left_eq box27136_15_gram8_right_eq box27136_15_gram9_checked box27136_15_gram12_checked

private theorem box27136_15_gram31_run : box27136_15_gram7_right.bind (run row27136Orientation.signs 0 0x0) = box27136_15_gram7_right :=
  run_from_zero row27136Orientation.signs 0 box27136_15_gram7_right

private def box27136_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram7_right 0 0 3 7 (99733248854096) false).map Grid.toRows)
private def box27136_15_gram31_left : Option (Grid 12) := box27136_15_gram31_leftRows.map Grid.ofRows
private theorem box27136_15_gram31_left_eq : splitChild? row27136Orientation.signs box27136_15_gram7_right 0 0 3 7 (99733248854096) false = box27136_15_gram31_left := by decide +kernel

private def box27136_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram7_right 0 0 3 7 (99733248854096) true).map Grid.toRows)
private def box27136_15_gram31_right : Option (Grid 12) := box27136_15_gram31_rightRows.map Grid.ofRows
private theorem box27136_15_gram31_right_eq : splitChild? row27136Orientation.signs box27136_15_gram7_right 0 0 3 7 (99733248854096) true = box27136_15_gram31_right := by decide +kernel

private def box27136_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram31_left.bind (run row27136Orientation.signs 8 0x21303210213032707043704171437183))).map Grid.toRows)
private def box27136_15_gram32_run0 : Option (Grid 12) := box27136_15_gram32_run0Rows.map Grid.ofRows
private theorem box27136_15_gram32_run0_eq : (box27136_15_gram31_left.bind (run row27136Orientation.signs 8 0x21303210213032707043704171437183)) = box27136_15_gram32_run0 := by decide +kernel

private theorem box27136_15_gram32_run : box27136_15_gram31_left.bind (run row27136Orientation.signs 8 0x21303210213032707043704171437183) = box27136_15_gram32_run0 :=
  box27136_15_gram32_run0_eq

private def box27136_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram32_run0 0 0 4 7 (-51162853946056) false).map Grid.toRows)
private def box27136_15_gram32_left : Option (Grid 12) := box27136_15_gram32_leftRows.map Grid.ofRows
private theorem box27136_15_gram32_left_eq : splitChild? row27136Orientation.signs box27136_15_gram32_run0 0 0 4 7 (-51162853946056) false = box27136_15_gram32_left := by decide +kernel

private def box27136_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram32_run0 0 0 4 7 (-51162853946056) true).map Grid.toRows)
private def box27136_15_gram32_right : Option (Grid 12) := box27136_15_gram32_rightRows.map Grid.ofRows
private theorem box27136_15_gram32_right_eq : splitChild? row27136Orientation.signs box27136_15_gram32_run0 0 0 4 7 (-51162853946056) true = box27136_15_gram32_right := by decide +kernel

private def box27136_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram32_left.bind (run row27136Orientation.signs 8 0xa09790a4a094a974a074a07370323210))).map Grid.toRows)
private def box27136_15_gram33_run0 : Option (Grid 12) := box27136_15_gram33_run0Rows.map Grid.ofRows
private theorem box27136_15_gram33_run0_eq : (box27136_15_gram32_left.bind (run row27136Orientation.signs 8 0xa09790a4a094a974a074a07370323210)) = box27136_15_gram33_run0 := by decide +kernel

private theorem box27136_15_gram33_run : box27136_15_gram32_left.bind (run row27136Orientation.signs 8 0xa09790a4a094a974a074a07370323210) = box27136_15_gram33_run0 :=
  box27136_15_gram33_run0_eq

def box27136_15_gram33 : Tree 12 := .close 8 0xa09790a4a094a974a074a07370323210
private theorem box27136_15_gram33_checked : box27136_15_gram33.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram32_left = true :=
  Tree.checkToFrom_close_eq box27136_15_gram33_run (by decide +kernel)

private def box27136_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram32_right.bind (run row27136Orientation.signs 3 0x732032107043))).map Grid.toRows)
private def box27136_15_gram34_run0 : Option (Grid 12) := box27136_15_gram34_run0Rows.map Grid.ofRows
private theorem box27136_15_gram34_run0_eq : (box27136_15_gram32_right.bind (run row27136Orientation.signs 3 0x732032107043)) = box27136_15_gram34_run0 := by decide +kernel

private theorem box27136_15_gram34_run : box27136_15_gram32_right.bind (run row27136Orientation.signs 3 0x732032107043) = box27136_15_gram34_run0 :=
  box27136_15_gram34_run0_eq

def box27136_15_gram34 : Tree 12 := .close 3 0x732032107043
private theorem box27136_15_gram34_checked : box27136_15_gram34.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box27136_15_gram34_run (by decide +kernel)

def box27136_15_gram32 : Tree 12 := .split 8 0x21303210213032707043704171437183 4 7 (-51162853946056) box27136_15_gram33 box27136_15_gram34
private theorem box27136_15_gram32_checked : box27136_15_gram32.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram31_left = true :=
  Tree.checkToFrom_split_eq box27136_15_gram32_run box27136_15_gram32_left_eq box27136_15_gram32_right_eq box27136_15_gram33_checked box27136_15_gram34_checked

private theorem box27136_15_gram35_run : box27136_15_gram31_right.bind (run row27136Orientation.signs 0 0x0) = box27136_15_gram31_right :=
  run_from_zero row27136Orientation.signs 0 box27136_15_gram31_right

private def box27136_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram31_right 0 0 4 7 (-51162853946056) false).map Grid.toRows)
private def box27136_15_gram35_left : Option (Grid 12) := box27136_15_gram35_leftRows.map Grid.ofRows
private theorem box27136_15_gram35_left_eq : splitChild? row27136Orientation.signs box27136_15_gram31_right 0 0 4 7 (-51162853946056) false = box27136_15_gram35_left := by decide +kernel

private def box27136_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram31_right 0 0 4 7 (-51162853946056) true).map Grid.toRows)
private def box27136_15_gram35_right : Option (Grid 12) := box27136_15_gram35_rightRows.map Grid.ofRows
private theorem box27136_15_gram35_right_eq : splitChild? row27136Orientation.signs box27136_15_gram31_right 0 0 4 7 (-51162853946056) true = box27136_15_gram35_right := by decide +kernel

private def box27136_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram35_left.bind (run row27136Orientation.signs 5 0x429771a4a1947194a974))).map Grid.toRows)
private def box27136_15_gram36_run0 : Option (Grid 12) := box27136_15_gram36_run0Rows.map Grid.ofRows
private theorem box27136_15_gram36_run0_eq : (box27136_15_gram35_left.bind (run row27136Orientation.signs 5 0x429771a4a1947194a974)) = box27136_15_gram36_run0 := by decide +kernel

private theorem box27136_15_gram36_run : box27136_15_gram35_left.bind (run row27136Orientation.signs 5 0x429771a4a1947194a974) = box27136_15_gram36_run0 :=
  box27136_15_gram36_run0_eq

private def box27136_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram36_run0 0 0 3 7 (110729809733630) false).map Grid.toRows)
private def box27136_15_gram36_left : Option (Grid 12) := box27136_15_gram36_leftRows.map Grid.ofRows
private theorem box27136_15_gram36_left_eq : splitChild? row27136Orientation.signs box27136_15_gram36_run0 0 0 3 7 (110729809733630) false = box27136_15_gram36_left := by decide +kernel

private def box27136_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram36_run0 0 0 3 7 (110729809733630) true).map Grid.toRows)
private def box27136_15_gram36_right : Option (Grid 12) := box27136_15_gram36_rightRows.map Grid.ofRows
private theorem box27136_15_gram36_right_eq : splitChild? row27136Orientation.signs box27136_15_gram36_run0 0 0 3 7 (110729809733630) true = box27136_15_gram36_right := by decide +kernel

private def box27136_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram36_left.bind (run row27136Orientation.signs 28 0xa073a340a074a072a280a870a2748273804342712180827042703270a097a974a874907484738073978184718271a0417041817371437043))).map Grid.toRows)
private def box27136_15_gram37_run0 : Option (Grid 12) := box27136_15_gram37_run0Rows.map Grid.ofRows
private theorem box27136_15_gram37_run0_eq : (box27136_15_gram36_left.bind (run row27136Orientation.signs 28 0xa073a340a074a072a280a870a2748273804342712180827042703270a097a974a874907484738073978184718271a0417041817371437043)) = box27136_15_gram37_run0 := by decide +kernel

private theorem box27136_15_gram37_run : box27136_15_gram36_left.bind (run row27136Orientation.signs 28 0xa073a340a074a072a280a870a2748273804342712180827042703270a097a974a874907484738073978184718271a0417041817371437043) = box27136_15_gram37_run0 :=
  box27136_15_gram37_run0_eq

def box27136_15_gram37 : Tree 12 := .close 28 0xa073a340a074a072a280a870a2748273804342712180827042703270a097a974a874907484738073978184718271a0417041817371437043
private theorem box27136_15_gram37_checked : box27136_15_gram37.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram36_left = true :=
  Tree.checkToFrom_close_eq box27136_15_gram37_run (by decide +kernel)

private def box27136_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram36_right.bind (run row27136Orientation.signs 1 0x8473))).map Grid.toRows)
private def box27136_15_gram38_run0 : Option (Grid 12) := box27136_15_gram38_run0Rows.map Grid.ofRows
private theorem box27136_15_gram38_run0_eq : (box27136_15_gram36_right.bind (run row27136Orientation.signs 1 0x8473)) = box27136_15_gram38_run0 := by decide +kernel

private theorem box27136_15_gram38_run : box27136_15_gram36_right.bind (run row27136Orientation.signs 1 0x8473) = box27136_15_gram38_run0 :=
  box27136_15_gram38_run0_eq

private def box27136_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram38_run0 0 0 4 7 (-61806094942283) false).map Grid.toRows)
private def box27136_15_gram38_left : Option (Grid 12) := box27136_15_gram38_leftRows.map Grid.ofRows
private theorem box27136_15_gram38_left_eq : splitChild? row27136Orientation.signs box27136_15_gram38_run0 0 0 4 7 (-61806094942283) false = box27136_15_gram38_left := by decide +kernel

private def box27136_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram38_run0 0 0 4 7 (-61806094942283) true).map Grid.toRows)
private def box27136_15_gram38_right : Option (Grid 12) := box27136_15_gram38_rightRows.map Grid.ofRows
private theorem box27136_15_gram38_right_eq : splitChild? row27136Orientation.signs box27136_15_gram38_run0 0 0 4 7 (-61806094942283) true = box27136_15_gram38_right := by decide +kernel

private def box27136_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram38_left.bind (run row27136Orientation.signs 25 0xa1b5ba40b1988143b043b498a074b9a38473b073ba5370438471ba51b051a0317031b198a174b9738173714371a471949374))).map Grid.toRows)
private def box27136_15_gram39_run0 : Option (Grid 12) := box27136_15_gram39_run0Rows.map Grid.ofRows
private theorem box27136_15_gram39_run0_eq : (box27136_15_gram38_left.bind (run row27136Orientation.signs 25 0xa1b5ba40b1988143b043b498a074b9a38473b073ba5370438471ba51b051a0317031b198a174b9738173714371a471949374)) = box27136_15_gram39_run0 := by decide +kernel

private theorem box27136_15_gram39_run : box27136_15_gram38_left.bind (run row27136Orientation.signs 25 0xa1b5ba40b1988143b043b498a074b9a38473b073ba5370438471ba51b051a0317031b198a174b9738173714371a471949374) = box27136_15_gram39_run0 :=
  box27136_15_gram39_run0_eq

def box27136_15_gram39 : Tree 12 := .close 25 0xa1b5ba40b1988143b043b498a074b9a38473b073ba5370438471ba51b051a0317031b198a174b9738173714371a471949374
private theorem box27136_15_gram39_checked : box27136_15_gram39.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram38_left = true :=
  Tree.checkToFrom_close_eq box27136_15_gram39_run (by decide +kernel)

private def box27136_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram38_right.bind (run row27136Orientation.signs 32 0xb3a4b3949374b4a39781ba51b498b398b198b4a5b1a5a37493749174b9a3ba53814354a19781ba51a341b198a174b973847381438471a19771a4a97493747143))).map Grid.toRows)
private def box27136_15_gram40_run0 : Option (Grid 12) := box27136_15_gram40_run0Rows.map Grid.ofRows
private theorem box27136_15_gram40_run0_eq : (box27136_15_gram38_right.bind (run row27136Orientation.signs 32 0xb3a4b3949374b4a39781ba51b498b398b198b4a5b1a5a37493749174b9a3ba53814354a19781ba51a341b198a174b973847381438471a19771a4a97493747143)) = box27136_15_gram40_run0 := by decide +kernel

private theorem box27136_15_gram40_run : box27136_15_gram38_right.bind (run row27136Orientation.signs 32 0xb3a4b3949374b4a39781ba51b498b398b198b4a5b1a5a37493749174b9a3ba53814354a19781ba51a341b198a174b973847381438471a19771a4a97493747143) = box27136_15_gram40_run0 :=
  box27136_15_gram40_run0_eq

def box27136_15_gram40 : Tree 12 := .close 32 0xb3a4b3949374b4a39781ba51b498b398b198b4a5b1a5a37493749174b9a3ba53814354a19781ba51a341b198a174b973847381438471a19771a4a97493747143
private theorem box27136_15_gram40_checked : box27136_15_gram40.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram38_right = true :=
  Tree.checkToFrom_close_eq box27136_15_gram40_run (by decide +kernel)

def box27136_15_gram38 : Tree 12 := .split 1 0x8473 4 7 (-61806094942283) box27136_15_gram39 box27136_15_gram40
private theorem box27136_15_gram38_checked : box27136_15_gram38.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram36_right = true :=
  Tree.checkToFrom_split_eq box27136_15_gram38_run box27136_15_gram38_left_eq box27136_15_gram38_right_eq box27136_15_gram39_checked box27136_15_gram40_checked

def box27136_15_gram36 : Tree 12 := .split 5 0x429771a4a1947194a974 3 7 (110729809733630) box27136_15_gram37 box27136_15_gram38
private theorem box27136_15_gram36_checked : box27136_15_gram36.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram35_left = true :=
  Tree.checkToFrom_split_eq box27136_15_gram36_run box27136_15_gram36_left_eq box27136_15_gram36_right_eq box27136_15_gram37_checked box27136_15_gram38_checked

private def box27136_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram35_right.bind (run row27136Orientation.signs 8 0x8143847332708430a974937480737043))).map Grid.toRows)
private def box27136_15_gram41_run0 : Option (Grid 12) := box27136_15_gram41_run0Rows.map Grid.ofRows
private theorem box27136_15_gram41_run0_eq : (box27136_15_gram35_right.bind (run row27136Orientation.signs 8 0x8143847332708430a974937480737043)) = box27136_15_gram41_run0 := by decide +kernel

private theorem box27136_15_gram41_run : box27136_15_gram35_right.bind (run row27136Orientation.signs 8 0x8143847332708430a974937480737043) = box27136_15_gram41_run0 :=
  box27136_15_gram41_run0_eq

private def box27136_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram41_run0 0 0 3 7 (110729809733630) false).map Grid.toRows)
private def box27136_15_gram41_left : Option (Grid 12) := box27136_15_gram41_leftRows.map Grid.ofRows
private theorem box27136_15_gram41_left_eq : splitChild? row27136Orientation.signs box27136_15_gram41_run0 0 0 3 7 (110729809733630) false = box27136_15_gram41_left := by decide +kernel

private def box27136_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram41_run0 0 0 3 7 (110729809733630) true).map Grid.toRows)
private def box27136_15_gram41_right : Option (Grid 12) := box27136_15_gram41_rightRows.map Grid.ofRows
private theorem box27136_15_gram41_right_eq : splitChild? row27136Orientation.signs box27136_15_gram41_run0 0 0 3 7 (110729809733630) true = box27136_15_gram41_right := by decide +kernel

private def box27136_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram41_left.bind (run row27136Orientation.signs 18 0x704370323270732032107032213032102174428382733270321084737143704321303210))).map Grid.toRows)
private def box27136_15_gram42_run0 : Option (Grid 12) := box27136_15_gram42_run0Rows.map Grid.ofRows
private theorem box27136_15_gram42_run0_eq : (box27136_15_gram41_left.bind (run row27136Orientation.signs 18 0x704370323270732032107032213032102174428382733270321084737143704321303210)) = box27136_15_gram42_run0 := by decide +kernel

private theorem box27136_15_gram42_run : box27136_15_gram41_left.bind (run row27136Orientation.signs 18 0x704370323270732032107032213032102174428382733270321084737143704321303210) = box27136_15_gram42_run0 :=
  box27136_15_gram42_run0_eq

def box27136_15_gram42 : Tree 12 := .close 18 0x704370323270732032107032213032102174428382733270321084737143704321303210
private theorem box27136_15_gram42_checked : box27136_15_gram42.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram41_left = true :=
  Tree.checkToFrom_close_eq box27136_15_gram42_run (by decide +kernel)

private def box27136_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram41_right.bind (run row27136Orientation.signs 32 0x60748273769264927032928142312180327032108273703221803270321092768273769270329281218032703210827370324280218032704230321082738143804370328271ba5121303210b198a1749174b97384737143327021303210))).map Grid.toRows)
private def box27136_15_gram43_run0 : Option (Grid 12) := box27136_15_gram43_run0Rows.map Grid.ofRows
private theorem box27136_15_gram43_run0_eq : (box27136_15_gram41_right.bind (run row27136Orientation.signs 32 0x60748273769264927032928142312180327032108273703221803270321092768273769270329281218032703210827370324280218032704230321082738143804370328271ba5121303210b198a1749174b97384737143327021303210)) = box27136_15_gram43_run0 := by decide +kernel

private def box27136_15_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram43_run0.bind (run row27136Orientation.signs 15 0x607482737692649270329281423121803270321082737032218032703210))).map Grid.toRows)
private def box27136_15_gram43_run32 : Option (Grid 12) := box27136_15_gram43_run32Rows.map Grid.ofRows
private theorem box27136_15_gram43_run32_eq : (box27136_15_gram43_run0.bind (run row27136Orientation.signs 15 0x607482737692649270329281423121803270321082737032218032703210)) = box27136_15_gram43_run32 := by decide +kernel

private theorem box27136_15_gram43_run : box27136_15_gram41_right.bind (run row27136Orientation.signs 47 0x60748273769264927032928142312180327032108273703221803270321092768273769270329281218032703210827370324280218032704230321082738143804370328271ba5121303210b198a1749174b97384737143327021303210) = box27136_15_gram43_run32 :=
  run_from_eq row27136Orientation.signs 32 15 0x60748273769264927032928142312180327032108273703221803270321092768273769270329281218032703210827370324280218032704230321082738143804370328271ba5121303210b198a1749174b97384737143327021303210 box27136_15_gram43_run0_eq (box27136_15_gram43_run32_eq)

private def box27136_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram43_run32 0 0 4 7 (-40519612949829) false).map Grid.toRows)
private def box27136_15_gram43_left : Option (Grid 12) := box27136_15_gram43_leftRows.map Grid.ofRows
private theorem box27136_15_gram43_left_eq : splitChild? row27136Orientation.signs box27136_15_gram43_run32 0 0 4 7 (-40519612949829) false = box27136_15_gram43_left := by decide +kernel

private def box27136_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram43_run32 0 0 4 7 (-40519612949829) true).map Grid.toRows)
private def box27136_15_gram43_right : Option (Grid 12) := box27136_15_gram43_rightRows.map Grid.ofRows
private theorem box27136_15_gram43_right_eq : splitChild? row27136Orientation.signs box27136_15_gram43_run32 0 0 4 7 (-40519612949829) true = box27136_15_gram43_right := by decide +kernel

private def box27136_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram43_left.bind (run row27136Orientation.signs 32 0xb15252b121805210b19852a7b29650a49174a07454b3b9a3ba53b453a072978192815471b39854a79374a274917454b3b9a3b473ba5381438043b482b742b7819781427175417041b498b39871a4a9749374b9a38473ba537143))).map Grid.toRows)
private def box27136_15_gram44_run0 : Option (Grid 12) := box27136_15_gram44_run0Rows.map Grid.ofRows
private theorem box27136_15_gram44_run0_eq : (box27136_15_gram43_left.bind (run row27136Orientation.signs 32 0xb15252b121805210b19852a7b29650a49174a07454b3b9a3ba53b453a072978192815471b39854a79374a274917454b3b9a3b473ba5381438043b482b742b7819781427175417041b498b39871a4a9749374b9a38473ba537143)) = box27136_15_gram44_run0 := by decide +kernel

private def box27136_15_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram44_run0.bind (run row27136Orientation.signs 13 0xb15252b121805210b19852a7b29650a49174a07454b3b9a3ba53))).map Grid.toRows)
private def box27136_15_gram44_run32 : Option (Grid 12) := box27136_15_gram44_run32Rows.map Grid.ofRows
private theorem box27136_15_gram44_run32_eq : (box27136_15_gram44_run0.bind (run row27136Orientation.signs 13 0xb15252b121805210b19852a7b29650a49174a07454b3b9a3ba53)) = box27136_15_gram44_run32 := by decide +kernel

private theorem box27136_15_gram44_run : box27136_15_gram43_left.bind (run row27136Orientation.signs 45 0xb15252b121805210b19852a7b29650a49174a07454b3b9a3ba53b453a072978192815471b39854a79374a274917454b3b9a3b473ba5381438043b482b742b7819781427175417041b498b39871a4a9749374b9a38473ba537143) = box27136_15_gram44_run32 :=
  run_from_eq row27136Orientation.signs 32 13 0xb15252b121805210b19852a7b29650a49174a07454b3b9a3ba53b453a072978192815471b39854a79374a274917454b3b9a3b473ba5381438043b482b742b7819781427175417041b498b39871a4a9749374b9a38473ba537143 box27136_15_gram44_run0_eq (box27136_15_gram44_run32_eq)

def box27136_15_gram44 : Tree 12 := .close 45 0xb15252b121805210b19852a7b29650a49174a07454b3b9a3ba53b453a072978192815471b39854a79374a274917454b3b9a3b473ba5381438043b482b742b7819781427175417041b498b39871a4a9749374b9a38473ba537143
private theorem box27136_15_gram44_checked : box27136_15_gram44.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram43_left = true :=
  Tree.checkToFrom_close_eq box27136_15_gram44_run (by decide +kernel)

private def box27136_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram43_right.bind (run row27136Orientation.signs 32 0x3276769463949374936464927642928182714271932164707140823042307130213063208120321097b8649792769174217460744283b9738273b743814380436492b482b7427642703292818271427121806470327071403210b498b398927691746074b9a34283847382738073ba5371437043649276427032928142714231932121806470327071403210))).map Grid.toRows)
private def box27136_15_gram45_run0 : Option (Grid 12) := box27136_15_gram45_run0Rows.map Grid.ofRows
private theorem box27136_15_gram45_run0_eq : (box27136_15_gram43_right.bind (run row27136Orientation.signs 32 0x3276769463949374936464927642928182714271932164707140823042307130213063208120321097b8649792769174217460744283b9738273b743814380436492b482b7427642703292818271427121806470327071403210b498b398927691746074b9a34283847382738073ba5371437043649276427032928142714231932121806470327071403210)) = box27136_15_gram45_run0 := by decide +kernel

private def box27136_15_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram45_run0.bind (run row27136Orientation.signs 32 0x3276769463949374936464927642928182714271932164707140823042307130213063208120321097b8649792769174217460744283b9738273b743814380436492b482b742764270329281))).map Grid.toRows)
private def box27136_15_gram45_run32 : Option (Grid 12) := box27136_15_gram45_run32Rows.map Grid.ofRows
private theorem box27136_15_gram45_run32_eq : (box27136_15_gram45_run0.bind (run row27136Orientation.signs 32 0x3276769463949374936464927642928182714271932164707140823042307130213063208120321097b8649792769174217460744283b9738273b743814380436492b482b742764270329281)) = box27136_15_gram45_run32 := by decide +kernel

private def box27136_15_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram45_run32.bind (run row27136Orientation.signs 6 0x327676946394937493646492))).map Grid.toRows)
private def box27136_15_gram45_run64 : Option (Grid 12) := box27136_15_gram45_run64Rows.map Grid.ofRows
private theorem box27136_15_gram45_run64_eq : (box27136_15_gram45_run32.bind (run row27136Orientation.signs 6 0x327676946394937493646492)) = box27136_15_gram45_run64 := by decide +kernel

private theorem box27136_15_gram45_run : box27136_15_gram43_right.bind (run row27136Orientation.signs 70 0x3276769463949374936464927642928182714271932164707140823042307130213063208120321097b8649792769174217460744283b9738273b743814380436492b482b7427642703292818271427121806470327071403210b498b398927691746074b9a34283847382738073ba5371437043649276427032928142714231932121806470327071403210) = box27136_15_gram45_run64 :=
  run_from_eq row27136Orientation.signs 32 38 0x3276769463949374936464927642928182714271932164707140823042307130213063208120321097b8649792769174217460744283b9738273b743814380436492b482b7427642703292818271427121806470327071403210b498b398927691746074b9a34283847382738073ba5371437043649276427032928142714231932121806470327071403210 box27136_15_gram45_run0_eq (run_from_eq row27136Orientation.signs 32 6 0x3276769463949374936464927642928182714271932164707140823042307130213063208120321097b8649792769174217460744283b9738273b743814380436492b482b742764270329281 box27136_15_gram45_run32_eq (box27136_15_gram45_run64_eq))

def box27136_15_gram45 : Tree 12 := .close 70 0x3276769463949374936464927642928182714271932164707140823042307130213063208120321097b8649792769174217460744283b9738273b743814380436492b482b7427642703292818271427121806470327071403210b498b398927691746074b9a34283847382738073ba5371437043649276427032928142714231932121806470327071403210
private theorem box27136_15_gram45_checked : box27136_15_gram45.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram43_right = true :=
  Tree.checkToFrom_close_eq box27136_15_gram45_run (by decide +kernel)

def box27136_15_gram43 : Tree 12 := .split 47 0x60748273769264927032928142312180327032108273703221803270321092768273769270329281218032703210827370324280218032704230321082738143804370328271ba5121303210b198a1749174b97384737143327021303210 4 7 (-40519612949829) box27136_15_gram44 box27136_15_gram45
private theorem box27136_15_gram43_checked : box27136_15_gram43.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram41_right = true :=
  Tree.checkToFrom_split_eq box27136_15_gram43_run box27136_15_gram43_left_eq box27136_15_gram43_right_eq box27136_15_gram44_checked box27136_15_gram45_checked

def box27136_15_gram41 : Tree 12 := .split 8 0x8143847332708430a974937480737043 3 7 (110729809733630) box27136_15_gram42 box27136_15_gram43
private theorem box27136_15_gram41_checked : box27136_15_gram41.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram35_right = true :=
  Tree.checkToFrom_split_eq box27136_15_gram41_run box27136_15_gram41_left_eq box27136_15_gram41_right_eq box27136_15_gram42_checked box27136_15_gram43_checked

def box27136_15_gram35 : Tree 12 := .split 0 0x0 4 7 (-51162853946056) box27136_15_gram36 box27136_15_gram41
private theorem box27136_15_gram35_checked : box27136_15_gram35.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram31_right = true :=
  Tree.checkToFrom_split_eq box27136_15_gram35_run box27136_15_gram35_left_eq box27136_15_gram35_right_eq box27136_15_gram36_checked box27136_15_gram41_checked

def box27136_15_gram31 : Tree 12 := .split 0 0x0 3 7 (99733248854096) box27136_15_gram32 box27136_15_gram35
private theorem box27136_15_gram31_checked : box27136_15_gram31.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box27136_15_gram31_run box27136_15_gram31_left_eq box27136_15_gram31_right_eq box27136_15_gram32_checked box27136_15_gram35_checked

def box27136_15_gram7 : Tree 12 := .split 0 0x0 4 7 (-72449335938510) box27136_15_gram8 box27136_15_gram31
private theorem box27136_15_gram7_checked : box27136_15_gram7.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box27136_15_gram7_run box27136_15_gram7_left_eq box27136_15_gram7_right_eq box27136_15_gram8_checked box27136_15_gram31_checked

def box27136_15_gram3 : Tree 12 := .split 0 0x0 3 7 (77740127095028) box27136_15_gram4 box27136_15_gram7
private theorem box27136_15_gram3_checked : box27136_15_gram3.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box27136_15_gram3_run box27136_15_gram3_left_eq box27136_15_gram3_right_eq box27136_15_gram4_checked box27136_15_gram7_checked

def box27136_15_gram1 : Tree 12 := .split 0 0x0 4 7 (-115022299923417) box27136_15_gram2 box27136_15_gram3
theorem box27136_15_gram1_checked : box27136_15_gram1.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27136_15_gram1_run box27136_15_gram1_left_eq box27136_15_gram1_right_eq box27136_15_gram2_checked box27136_15_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
