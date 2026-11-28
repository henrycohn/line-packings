module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box10.Bounds

/-! # Gram checks for row 6980 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram0_left.bind (run row6980Orientation.signs 1 0x7261))).map Grid.toRows)
private def box6980_10_gram1_run0 : Option (Grid 12) := box6980_10_gram1_run0Rows.map Grid.ofRows
private theorem box6980_10_gram1_run0_eq : (box6980_10_gram0_left.bind (run row6980Orientation.signs 1 0x7261)) = box6980_10_gram1_run0 := by decide +kernel

private theorem box6980_10_gram1_run : box6980_10_gram0_left.bind (run row6980Orientation.signs 1 0x7261) = box6980_10_gram1_run0 :=
  box6980_10_gram1_run0_eq

private def box6980_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram1_run0 0 0 3 4 (113685203772148) false).map Grid.toRows)
private def box6980_10_gram1_left : Option (Grid 12) := box6980_10_gram1_leftRows.map Grid.ofRows
private theorem box6980_10_gram1_left_eq : splitChild? row6980Orientation.signs box6980_10_gram1_run0 0 0 3 4 (113685203772148) false = box6980_10_gram1_left := by decide +kernel

private def box6980_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram1_run0 0 0 3 4 (113685203772148) true).map Grid.toRows)
private def box6980_10_gram1_right : Option (Grid 12) := box6980_10_gram1_rightRows.map Grid.ofRows
private theorem box6980_10_gram1_right_eq : splitChild? row6980Orientation.signs box6980_10_gram1_run0 0 0 3 4 (113685203772148) true = box6980_10_gram1_right := by decide +kernel

private def box6980_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram1_left.bind (run row6980Orientation.signs 2 0x64314031))).map Grid.toRows)
private def box6980_10_gram2_run0 : Option (Grid 12) := box6980_10_gram2_run0Rows.map Grid.ofRows
private theorem box6980_10_gram2_run0_eq : (box6980_10_gram1_left.bind (run row6980Orientation.signs 2 0x64314031)) = box6980_10_gram2_run0 := by decide +kernel

private theorem box6980_10_gram2_run : box6980_10_gram1_left.bind (run row6980Orientation.signs 2 0x64314031) = box6980_10_gram2_run0 :=
  box6980_10_gram2_run0_eq

private def box6980_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram2_run0 0 0 3 5 (-126264949736190) false).map Grid.toRows)
private def box6980_10_gram2_left : Option (Grid 12) := box6980_10_gram2_leftRows.map Grid.ofRows
private theorem box6980_10_gram2_left_eq : splitChild? row6980Orientation.signs box6980_10_gram2_run0 0 0 3 5 (-126264949736190) false = box6980_10_gram2_left := by decide +kernel

private def box6980_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram2_run0 0 0 3 5 (-126264949736190) true).map Grid.toRows)
private def box6980_10_gram2_right : Option (Grid 12) := box6980_10_gram2_rightRows.map Grid.ofRows
private theorem box6980_10_gram2_right_eq : splitChild? row6980Orientation.signs box6980_10_gram2_run0 0 0 3 5 (-126264949736190) true = box6980_10_gram2_right := by decide +kernel

private def box6980_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram2_left.bind (run row6980Orientation.signs 4 0x6185518365735163))).map Grid.toRows)
private def box6980_10_gram3_run0 : Option (Grid 12) := box6980_10_gram3_run0Rows.map Grid.ofRows
private theorem box6980_10_gram3_run0_eq : (box6980_10_gram2_left.bind (run row6980Orientation.signs 4 0x6185518365735163)) = box6980_10_gram3_run0 := by decide +kernel

private theorem box6980_10_gram3_run : box6980_10_gram2_left.bind (run row6980Orientation.signs 4 0x6185518365735163) = box6980_10_gram3_run0 :=
  box6980_10_gram3_run0_eq

def box6980_10_gram3 : Tree 12 := .close 4 0x6185518365735163
private theorem box6980_10_gram3_checked : box6980_10_gram3.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box6980_10_gram3_run (by decide +kernel)

private def box6980_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram2_right.bind (run row6980Orientation.signs 8 0x81755183537151835371518353715183537151835371))).map Grid.toRows)
private def box6980_10_gram4_run0 : Option (Grid 12) := box6980_10_gram4_run0Rows.map Grid.ofRows
private theorem box6980_10_gram4_run0_eq : (box6980_10_gram2_right.bind (run row6980Orientation.signs 8 0x81755183537151835371518353715183537151835371)) = box6980_10_gram4_run0 := by decide +kernel

private def box6980_10_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram4_run0.bind (run row6980Orientation.signs 3 0x817551835371))).map Grid.toRows)
private def box6980_10_gram4_run8 : Option (Grid 12) := box6980_10_gram4_run8Rows.map Grid.ofRows
private theorem box6980_10_gram4_run8_eq : (box6980_10_gram4_run0.bind (run row6980Orientation.signs 3 0x817551835371)) = box6980_10_gram4_run8 := by decide +kernel

private theorem box6980_10_gram4_run : box6980_10_gram2_right.bind (run row6980Orientation.signs 11 0x81755183537151835371518353715183537151835371) = box6980_10_gram4_run8 :=
  run_from_eq row6980Orientation.signs 8 3 0x81755183537151835371518353715183537151835371 box6980_10_gram4_run0_eq (box6980_10_gram4_run8_eq)

private def box6980_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram4_run8 0 0 3 4 (69045461318199) false).map Grid.toRows)
private def box6980_10_gram4_left : Option (Grid 12) := box6980_10_gram4_leftRows.map Grid.ofRows
private theorem box6980_10_gram4_left_eq : splitChild? row6980Orientation.signs box6980_10_gram4_run8 0 0 3 4 (69045461318199) false = box6980_10_gram4_left := by decide +kernel

private def box6980_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram4_run8 0 0 3 4 (69045461318199) true).map Grid.toRows)
private def box6980_10_gram4_right : Option (Grid 12) := box6980_10_gram4_rightRows.map Grid.ofRows
private theorem box6980_10_gram4_right_eq : splitChild? row6980Orientation.signs box6980_10_gram4_run8 0 0 3 4 (69045461318199) true = box6980_10_gram4_right := by decide +kernel

private theorem box6980_10_gram5_run : box6980_10_gram4_left.bind (run row6980Orientation.signs 0 0x0) = box6980_10_gram4_left :=
  run_from_zero row6980Orientation.signs 0 box6980_10_gram4_left

private def box6980_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram4_left 0 0 3 5 (-90087526732431) false).map Grid.toRows)
private def box6980_10_gram5_left : Option (Grid 12) := box6980_10_gram5_leftRows.map Grid.ofRows
private theorem box6980_10_gram5_left_eq : splitChild? row6980Orientation.signs box6980_10_gram4_left 0 0 3 5 (-90087526732431) false = box6980_10_gram5_left := by decide +kernel

private def box6980_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram4_left 0 0 3 5 (-90087526732431) true).map Grid.toRows)
private def box6980_10_gram5_right : Option (Grid 12) := box6980_10_gram5_rightRows.map Grid.ofRows
private theorem box6980_10_gram5_right_eq : splitChild? row6980Orientation.signs box6980_10_gram4_left 0 0 3 5 (-90087526732431) true = box6980_10_gram5_right := by decide +kernel

private def box6980_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram5_left.bind (run row6980Orientation.signs 8 0x8175725121708730706376517251217070636153765180317183518387538153))).map Grid.toRows)
private def box6980_10_gram6_run0 : Option (Grid 12) := box6980_10_gram6_run0Rows.map Grid.ofRows
private theorem box6980_10_gram6_run0_eq : (box6980_10_gram5_left.bind (run row6980Orientation.signs 8 0x8175725121708730706376517251217070636153765180317183518387538153)) = box6980_10_gram6_run0 := by decide +kernel

private def box6980_10_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram6_run0.bind (run row6980Orientation.signs 8 0x81757251217087307063765172512170))).map Grid.toRows)
private def box6980_10_gram6_run8 : Option (Grid 12) := box6980_10_gram6_run8Rows.map Grid.ofRows
private theorem box6980_10_gram6_run8_eq : (box6980_10_gram6_run0.bind (run row6980Orientation.signs 8 0x81757251217087307063765172512170)) = box6980_10_gram6_run8 := by decide +kernel

private theorem box6980_10_gram6_run : box6980_10_gram5_left.bind (run row6980Orientation.signs 16 0x8175725121708730706376517251217070636153765180317183518387538153) = box6980_10_gram6_run8 :=
  run_from_eq row6980Orientation.signs 8 8 0x8175725121708730706376517251217070636153765180317183518387538153 box6980_10_gram6_run0_eq (box6980_10_gram6_run8_eq)

private def box6980_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram6_run8 0 0 3 4 (46725590091224) false).map Grid.toRows)
private def box6980_10_gram6_left : Option (Grid 12) := box6980_10_gram6_leftRows.map Grid.ofRows
private theorem box6980_10_gram6_left_eq : splitChild? row6980Orientation.signs box6980_10_gram6_run8 0 0 3 4 (46725590091224) false = box6980_10_gram6_left := by decide +kernel

private def box6980_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram6_run8 0 0 3 4 (46725590091224) true).map Grid.toRows)
private def box6980_10_gram6_right : Option (Grid 12) := box6980_10_gram6_rightRows.map Grid.ofRows
private theorem box6980_10_gram6_right_eq : splitChild? row6980Orientation.signs box6980_10_gram6_run8 0 0 3 4 (46725590091224) true = box6980_10_gram6_right := by decide +kernel

private theorem box6980_10_gram7_run : box6980_10_gram6_left.bind (run row6980Orientation.signs 0 0x0) = box6980_10_gram6_left :=
  run_from_zero row6980Orientation.signs 0 box6980_10_gram6_left

private def box6980_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram6_left 0 0 3 5 (-108176238234311) false).map Grid.toRows)
private def box6980_10_gram7_left : Option (Grid 12) := box6980_10_gram7_leftRows.map Grid.ofRows
private theorem box6980_10_gram7_left_eq : splitChild? row6980Orientation.signs box6980_10_gram6_left 0 0 3 5 (-108176238234311) false = box6980_10_gram7_left := by decide +kernel

private def box6980_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram6_left 0 0 3 5 (-108176238234311) true).map Grid.toRows)
private def box6980_10_gram7_right : Option (Grid 12) := box6980_10_gram7_rightRows.map Grid.ofRows
private theorem box6980_10_gram7_right_eq : splitChild? row6980Orientation.signs box6980_10_gram6_left 0 0 3 5 (-108176238234311) true = box6980_10_gram7_right := by decide +kernel

private def box6980_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram7_left.bind (run row6980Orientation.signs 3 0x518351635381))).map Grid.toRows)
private def box6980_10_gram8_run0 : Option (Grid 12) := box6980_10_gram8_run0Rows.map Grid.ofRows
private theorem box6980_10_gram8_run0_eq : (box6980_10_gram7_left.bind (run row6980Orientation.signs 3 0x518351635381)) = box6980_10_gram8_run0 := by decide +kernel

private theorem box6980_10_gram8_run : box6980_10_gram7_left.bind (run row6980Orientation.signs 3 0x518351635381) = box6980_10_gram8_run0 :=
  box6980_10_gram8_run0_eq

def box6980_10_gram8 : Tree 12 := .close 3 0x518351635381
private theorem box6980_10_gram8_checked : box6980_10_gram8.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box6980_10_gram8_run (by decide +kernel)

private def box6980_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram7_right.bind (run row6980Orientation.signs 2 0x51835381))).map Grid.toRows)
private def box6980_10_gram9_run0 : Option (Grid 12) := box6980_10_gram9_run0Rows.map Grid.ofRows
private theorem box6980_10_gram9_run0_eq : (box6980_10_gram7_right.bind (run row6980Orientation.signs 2 0x51835381)) = box6980_10_gram9_run0 := by decide +kernel

private theorem box6980_10_gram9_run : box6980_10_gram7_right.bind (run row6980Orientation.signs 2 0x51835381) = box6980_10_gram9_run0 :=
  box6980_10_gram9_run0_eq

def box6980_10_gram9 : Tree 12 := .close 2 0x51835381
private theorem box6980_10_gram9_checked : box6980_10_gram9.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box6980_10_gram9_run (by decide +kernel)

def box6980_10_gram7 : Tree 12 := .split 0 0x0 3 5 (-108176238234311) box6980_10_gram8 box6980_10_gram9
private theorem box6980_10_gram7_checked : box6980_10_gram7.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box6980_10_gram7_run box6980_10_gram7_left_eq box6980_10_gram7_right_eq box6980_10_gram8_checked box6980_10_gram9_checked

private def box6980_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram6_right.bind (run row6980Orientation.signs 8 0x54835481849090439072978592859543907154989785938595435498725195415431827021709384918454839143904372519041843140312170))).map Grid.toRows)
private def box6980_10_gram10_run0 : Option (Grid 12) := box6980_10_gram10_run0Rows.map Grid.ofRows
private theorem box6980_10_gram10_run0_eq : (box6980_10_gram6_right.bind (run row6980Orientation.signs 8 0x54835481849090439072978592859543907154989785938595435498725195415431827021709384918454839143904372519041843140312170)) = box6980_10_gram10_run0 := by decide +kernel

private def box6980_10_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram10_run0.bind (run row6980Orientation.signs 8 0x548354818490904390729785928595439071549897859385954354987251954154318270217093849184))).map Grid.toRows)
private def box6980_10_gram10_run8 : Option (Grid 12) := box6980_10_gram10_run8Rows.map Grid.ofRows
private theorem box6980_10_gram10_run8_eq : (box6980_10_gram10_run0.bind (run row6980Orientation.signs 8 0x548354818490904390729785928595439071549897859385954354987251954154318270217093849184)) = box6980_10_gram10_run8 := by decide +kernel

private def box6980_10_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram10_run8.bind (run row6980Orientation.signs 8 0x5483548184909043907297859285954390715498978593859543))).map Grid.toRows)
private def box6980_10_gram10_run16 : Option (Grid 12) := box6980_10_gram10_run16Rows.map Grid.ofRows
private theorem box6980_10_gram10_run16_eq : (box6980_10_gram10_run8.bind (run row6980Orientation.signs 8 0x5483548184909043907297859285954390715498978593859543)) = box6980_10_gram10_run16 := by decide +kernel

private def box6980_10_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram10_run16.bind (run row6980Orientation.signs 5 0x54835481849090439072))).map Grid.toRows)
private def box6980_10_gram10_run24 : Option (Grid 12) := box6980_10_gram10_run24Rows.map Grid.ofRows
private theorem box6980_10_gram10_run24_eq : (box6980_10_gram10_run16.bind (run row6980Orientation.signs 5 0x54835481849090439072)) = box6980_10_gram10_run24 := by decide +kernel

private theorem box6980_10_gram10_run : box6980_10_gram6_right.bind (run row6980Orientation.signs 29 0x54835481849090439072978592859543907154989785938595435498725195415431827021709384918454839143904372519041843140312170) = box6980_10_gram10_run24 :=
  run_from_eq row6980Orientation.signs 8 21 0x54835481849090439072978592859543907154989785938595435498725195415431827021709384918454839143904372519041843140312170 box6980_10_gram10_run0_eq (run_from_eq row6980Orientation.signs 8 13 0x548354818490904390729785928595439071549897859385954354987251954154318270217093849184 box6980_10_gram10_run8_eq (run_from_eq row6980Orientation.signs 8 5 0x5483548184909043907297859285954390715498978593859543 box6980_10_gram10_run16_eq (box6980_10_gram10_run24_eq)))

def box6980_10_gram10 : Tree 12 := .close 29 0x54835481849090439072978592859543907154989785938595435498725195415431827021709384918454839143904372519041843140312170
private theorem box6980_10_gram10_checked : box6980_10_gram10.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box6980_10_gram10_run (by decide +kernel)

def box6980_10_gram6 : Tree 12 := .split 16 0x8175725121708730706376517251217070636153765180317183518387538153 3 4 (46725590091224) box6980_10_gram7 box6980_10_gram10
private theorem box6980_10_gram6_checked : box6980_10_gram6.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box6980_10_gram6_run box6980_10_gram6_left_eq box6980_10_gram6_right_eq box6980_10_gram7_checked box6980_10_gram10_checked

private def box6980_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram5_right.bind (run row6980Orientation.signs 8 0x5371817551838753715353715183715353715183))).map Grid.toRows)
private def box6980_10_gram11_run0 : Option (Grid 12) := box6980_10_gram11_run0Rows.map Grid.ofRows
private theorem box6980_10_gram11_run0_eq : (box6980_10_gram5_right.bind (run row6980Orientation.signs 8 0x5371817551838753715353715183715353715183)) = box6980_10_gram11_run0 := by decide +kernel

private def box6980_10_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram11_run0.bind (run row6980Orientation.signs 2 0x53718175))).map Grid.toRows)
private def box6980_10_gram11_run8 : Option (Grid 12) := box6980_10_gram11_run8Rows.map Grid.ofRows
private theorem box6980_10_gram11_run8_eq : (box6980_10_gram11_run0.bind (run row6980Orientation.signs 2 0x53718175)) = box6980_10_gram11_run8 := by decide +kernel

private theorem box6980_10_gram11_run : box6980_10_gram5_right.bind (run row6980Orientation.signs 10 0x5371817551838753715353715183715353715183) = box6980_10_gram11_run8 :=
  run_from_eq row6980Orientation.signs 8 2 0x5371817551838753715353715183715353715183 box6980_10_gram11_run0_eq (box6980_10_gram11_run8_eq)

private def box6980_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram11_run8 0 0 3 4 (46725590091224) false).map Grid.toRows)
private def box6980_10_gram11_left : Option (Grid 12) := box6980_10_gram11_leftRows.map Grid.ofRows
private theorem box6980_10_gram11_left_eq : splitChild? row6980Orientation.signs box6980_10_gram11_run8 0 0 3 4 (46725590091224) false = box6980_10_gram11_left := by decide +kernel

private def box6980_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram11_run8 0 0 3 4 (46725590091224) true).map Grid.toRows)
private def box6980_10_gram11_right : Option (Grid 12) := box6980_10_gram11_rightRows.map Grid.ofRows
private theorem box6980_10_gram11_right_eq : splitChild? row6980Orientation.signs box6980_10_gram11_run8 0 0 3 4 (46725590091224) true = box6980_10_gram11_right := by decide +kernel

private theorem box6980_10_gram12_run : box6980_10_gram11_left.bind (run row6980Orientation.signs 0 0x0) = box6980_10_gram11_left :=
  run_from_zero row6980Orientation.signs 0 box6980_10_gram11_left

private def box6980_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram11_left 0 0 3 5 (-75982299676725) false).map Grid.toRows)
private def box6980_10_gram12_left : Option (Grid 12) := box6980_10_gram12_leftRows.map Grid.ofRows
private theorem box6980_10_gram12_left_eq : splitChild? row6980Orientation.signs box6980_10_gram11_left 0 0 3 5 (-75982299676725) false = box6980_10_gram12_left := by decide +kernel

private def box6980_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram11_left 0 0 3 5 (-75982299676725) true).map Grid.toRows)
private def box6980_10_gram12_right : Option (Grid 12) := box6980_10_gram12_rightRows.map Grid.ofRows
private theorem box6980_10_gram12_right_eq : splitChild? row6980Orientation.signs box6980_10_gram11_left 0 0 3 5 (-75982299676725) true = box6980_10_gram12_right := by decide +kernel

private def box6980_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram12_left.bind (run row6980Orientation.signs 1 0x3185))).map Grid.toRows)
private def box6980_10_gram13_run0 : Option (Grid 12) := box6980_10_gram13_run0Rows.map Grid.ofRows
private theorem box6980_10_gram13_run0_eq : (box6980_10_gram12_left.bind (run row6980Orientation.signs 1 0x3185)) = box6980_10_gram13_run0 := by decide +kernel

private theorem box6980_10_gram13_run : box6980_10_gram12_left.bind (run row6980Orientation.signs 1 0x3185) = box6980_10_gram13_run0 :=
  box6980_10_gram13_run0_eq

def box6980_10_gram13 : Tree 12 := .close 1 0x3185
private theorem box6980_10_gram13_checked : box6980_10_gram13.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box6980_10_gram13_run (by decide +kernel)

private def box6980_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram12_right.bind (run row6980Orientation.signs 2 0x31855173))).map Grid.toRows)
private def box6980_10_gram14_run0 : Option (Grid 12) := box6980_10_gram14_run0Rows.map Grid.ofRows
private theorem box6980_10_gram14_run0_eq : (box6980_10_gram12_right.bind (run row6980Orientation.signs 2 0x31855173)) = box6980_10_gram14_run0 := by decide +kernel

private theorem box6980_10_gram14_run : box6980_10_gram12_right.bind (run row6980Orientation.signs 2 0x31855173) = box6980_10_gram14_run0 :=
  box6980_10_gram14_run0_eq

def box6980_10_gram14 : Tree 12 := .close 2 0x31855173
private theorem box6980_10_gram14_checked : box6980_10_gram14.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box6980_10_gram14_run (by decide +kernel)

def box6980_10_gram12 : Tree 12 := .split 0 0x0 3 5 (-75982299676725) box6980_10_gram13 box6980_10_gram14
private theorem box6980_10_gram12_checked : box6980_10_gram12.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box6980_10_gram12_run box6980_10_gram12_left_eq box6980_10_gram12_right_eq box6980_10_gram13_checked box6980_10_gram14_checked

private def box6980_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram11_right.bind (run row6980Orientation.signs 7 0x5394954354319384548354738431))).map Grid.toRows)
private def box6980_10_gram15_run0 : Option (Grid 12) := box6980_10_gram15_run0Rows.map Grid.ofRows
private theorem box6980_10_gram15_run0_eq : (box6980_10_gram11_right.bind (run row6980Orientation.signs 7 0x5394954354319384548354738431)) = box6980_10_gram15_run0 := by decide +kernel

private theorem box6980_10_gram15_run : box6980_10_gram11_right.bind (run row6980Orientation.signs 7 0x5394954354319384548354738431) = box6980_10_gram15_run0 :=
  box6980_10_gram15_run0_eq

def box6980_10_gram15 : Tree 12 := .close 7 0x5394954354319384548354738431
private theorem box6980_10_gram15_checked : box6980_10_gram15.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box6980_10_gram15_run (by decide +kernel)

def box6980_10_gram11 : Tree 12 := .split 10 0x5371817551838753715353715183715353715183 3 4 (46725590091224) box6980_10_gram12 box6980_10_gram15
private theorem box6980_10_gram11_checked : box6980_10_gram11.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box6980_10_gram11_run box6980_10_gram11_left_eq box6980_10_gram11_right_eq box6980_10_gram12_checked box6980_10_gram15_checked

def box6980_10_gram5 : Tree 12 := .split 0 0x0 3 5 (-90087526732431) box6980_10_gram6 box6980_10_gram11
private theorem box6980_10_gram5_checked : box6980_10_gram5.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box6980_10_gram5_run box6980_10_gram5_left_eq box6980_10_gram5_right_eq box6980_10_gram6_checked box6980_10_gram11_checked

private def box6980_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram4_right.bind (run row6980Orientation.signs 8 0x615351434351534154989543954191835183843181755374518353415431549854869384648184316430))).map Grid.toRows)
private def box6980_10_gram16_run0 : Option (Grid 12) := box6980_10_gram16_run0Rows.map Grid.ofRows
private theorem box6980_10_gram16_run0_eq : (box6980_10_gram4_right.bind (run row6980Orientation.signs 8 0x615351434351534154989543954191835183843181755374518353415431549854869384648184316430)) = box6980_10_gram16_run0 := by decide +kernel

private def box6980_10_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram16_run0.bind (run row6980Orientation.signs 8 0x6153514343515341549895439541918351838431817553745183))).map Grid.toRows)
private def box6980_10_gram16_run8 : Option (Grid 12) := box6980_10_gram16_run8Rows.map Grid.ofRows
private theorem box6980_10_gram16_run8_eq : (box6980_10_gram16_run0.bind (run row6980Orientation.signs 8 0x6153514343515341549895439541918351838431817553745183)) = box6980_10_gram16_run8 := by decide +kernel

private def box6980_10_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram16_run8.bind (run row6980Orientation.signs 5 0x61535143435153415498))).map Grid.toRows)
private def box6980_10_gram16_run16 : Option (Grid 12) := box6980_10_gram16_run16Rows.map Grid.ofRows
private theorem box6980_10_gram16_run16_eq : (box6980_10_gram16_run8.bind (run row6980Orientation.signs 5 0x61535143435153415498)) = box6980_10_gram16_run16 := by decide +kernel

private theorem box6980_10_gram16_run : box6980_10_gram4_right.bind (run row6980Orientation.signs 21 0x615351434351534154989543954191835183843181755374518353415431549854869384648184316430) = box6980_10_gram16_run16 :=
  run_from_eq row6980Orientation.signs 8 13 0x615351434351534154989543954191835183843181755374518353415431549854869384648184316430 box6980_10_gram16_run0_eq (run_from_eq row6980Orientation.signs 8 5 0x6153514343515341549895439541918351838431817553745183 box6980_10_gram16_run8_eq (box6980_10_gram16_run16_eq))

def box6980_10_gram16 : Tree 12 := .close 21 0x615351434351534154989543954191835183843181755374518353415431549854869384648184316430
private theorem box6980_10_gram16_checked : box6980_10_gram16.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box6980_10_gram16_run (by decide +kernel)

def box6980_10_gram4 : Tree 12 := .split 11 0x81755183537151835371518353715183537151835371 3 4 (69045461318199) box6980_10_gram5 box6980_10_gram16
private theorem box6980_10_gram4_checked : box6980_10_gram4.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box6980_10_gram4_run box6980_10_gram4_left_eq box6980_10_gram4_right_eq box6980_10_gram5_checked box6980_10_gram16_checked

def box6980_10_gram2 : Tree 12 := .split 2 0x64314031 3 5 (-126264949736190) box6980_10_gram3 box6980_10_gram4
private theorem box6980_10_gram2_checked : box6980_10_gram2.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box6980_10_gram2_run box6980_10_gram2_left_eq box6980_10_gram2_right_eq box6980_10_gram3_checked box6980_10_gram4_checked

private def box6980_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram1_right.bind (run row6980Orientation.signs 1 0x3041))).map Grid.toRows)
private def box6980_10_gram17_run0 : Option (Grid 12) := box6980_10_gram17_run0Rows.map Grid.ofRows
private theorem box6980_10_gram17_run0_eq : (box6980_10_gram1_right.bind (run row6980Orientation.signs 1 0x3041)) = box6980_10_gram17_run0 := by decide +kernel

private theorem box6980_10_gram17_run : box6980_10_gram1_right.bind (run row6980Orientation.signs 1 0x3041) = box6980_10_gram17_run0 :=
  box6980_10_gram17_run0_eq

def box6980_10_gram17 : Tree 12 := .close 1 0x3041
private theorem box6980_10_gram17_checked : box6980_10_gram17.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box6980_10_gram17_run (by decide +kernel)

def box6980_10_gram1 : Tree 12 := .split 1 0x7261 3 4 (113685203772148) box6980_10_gram2 box6980_10_gram17
theorem box6980_10_gram1_checked : box6980_10_gram1.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box6980_10_gram1_run box6980_10_gram1_left_eq box6980_10_gram1_right_eq box6980_10_gram2_checked box6980_10_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
