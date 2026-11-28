module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box10.Bounds

/-! # Gram checks for row 5620 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5620_10_gram93_run : box5620_10_gram92_left.bind (run row5620Orientation.signs 0 0x0) = box5620_10_gram92_left :=
  run_from_zero row5620Orientation.signs 0 box5620_10_gram92_left

private def box5620_10_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram92_left 0 0 1 9 (66115196030450) false).map Grid.toRows)
private def box5620_10_gram93_left : Option (Grid 12) := box5620_10_gram93_leftRows.map Grid.ofRows
private theorem box5620_10_gram93_left_eq : splitChild? row5620Orientation.signs box5620_10_gram92_left 0 0 1 9 (66115196030450) false = box5620_10_gram93_left := by decide +kernel

private def box5620_10_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram92_left 0 0 1 9 (66115196030450) true).map Grid.toRows)
private def box5620_10_gram93_right : Option (Grid 12) := box5620_10_gram93_rightRows.map Grid.ofRows
private theorem box5620_10_gram93_right_eq : splitChild? row5620Orientation.signs box5620_10_gram92_left 0 0 1 9 (66115196030450) true = box5620_10_gram93_right := by decide +kernel

private theorem box5620_10_gram94_run : box5620_10_gram93_left.bind (run row5620Orientation.signs 0 0x0) = box5620_10_gram93_left :=
  run_from_zero row5620Orientation.signs 0 box5620_10_gram93_left

private def box5620_10_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram93_left 0 0 3 9 (-168393114622709) false).map Grid.toRows)
private def box5620_10_gram94_left : Option (Grid 12) := box5620_10_gram94_leftRows.map Grid.ofRows
private theorem box5620_10_gram94_left_eq : splitChild? row5620Orientation.signs box5620_10_gram93_left 0 0 3 9 (-168393114622709) false = box5620_10_gram94_left := by decide +kernel

private def box5620_10_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram93_left 0 0 3 9 (-168393114622709) true).map Grid.toRows)
private def box5620_10_gram94_right : Option (Grid 12) := box5620_10_gram94_rightRows.map Grid.ofRows
private theorem box5620_10_gram94_right_eq : splitChild? row5620Orientation.signs box5620_10_gram93_left 0 0 3 9 (-168393114622709) true = box5620_10_gram94_right := by decide +kernel

private def box5620_10_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram94_left.bind (run row5620Orientation.signs 1 0x9063))).map Grid.toRows)
private def box5620_10_gram95_run0 : Option (Grid 12) := box5620_10_gram95_run0Rows.map Grid.ofRows
private theorem box5620_10_gram95_run0_eq : (box5620_10_gram94_left.bind (run row5620Orientation.signs 1 0x9063)) = box5620_10_gram95_run0 := by decide +kernel

private theorem box5620_10_gram95_run : box5620_10_gram94_left.bind (run row5620Orientation.signs 1 0x9063) = box5620_10_gram95_run0 :=
  box5620_10_gram95_run0_eq

private def box5620_10_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram95_run0 0 0 7 9 (-93197953583197) false).map Grid.toRows)
private def box5620_10_gram95_left : Option (Grid 12) := box5620_10_gram95_leftRows.map Grid.ofRows
private theorem box5620_10_gram95_left_eq : splitChild? row5620Orientation.signs box5620_10_gram95_run0 0 0 7 9 (-93197953583197) false = box5620_10_gram95_left := by decide +kernel

private def box5620_10_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram95_run0 0 0 7 9 (-93197953583197) true).map Grid.toRows)
private def box5620_10_gram95_right : Option (Grid 12) := box5620_10_gram95_rightRows.map Grid.ofRows
private theorem box5620_10_gram95_right_eq : splitChild? row5620Orientation.signs box5620_10_gram95_run0 0 0 7 9 (-93197953583197) true = box5620_10_gram95_right := by decide +kernel

private def box5620_10_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram95_left.bind (run row5620Orientation.signs 8 0xa29595a2a29772a5a29595a2a297a29595a27290a29790769043403172906097a173a063904343914031a697a397769391734391))).map Grid.toRows)
private def box5620_10_gram96_run0 : Option (Grid 12) := box5620_10_gram96_run0Rows.map Grid.ofRows
private theorem box5620_10_gram96_run0_eq : (box5620_10_gram95_left.bind (run row5620Orientation.signs 8 0xa29595a2a29772a5a29595a2a297a29595a27290a29790769043403172906097a173a063904343914031a697a397769391734391)) = box5620_10_gram96_run0 := by decide +kernel

private def box5620_10_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram96_run0.bind (run row5620Orientation.signs 8 0xa29595a2a29772a5a29595a2a297a29595a27290a29790769043403172906097a173a063))).map Grid.toRows)
private def box5620_10_gram96_run8 : Option (Grid 12) := box5620_10_gram96_run8Rows.map Grid.ofRows
private theorem box5620_10_gram96_run8_eq : (box5620_10_gram96_run0.bind (run row5620Orientation.signs 8 0xa29595a2a29772a5a29595a2a297a29595a27290a29790769043403172906097a173a063)) = box5620_10_gram96_run8 := by decide +kernel

private def box5620_10_gram96_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram96_run8.bind (run row5620Orientation.signs 8 0xa29595a2a29772a5a29595a2a297a29595a27290))).map Grid.toRows)
private def box5620_10_gram96_run16 : Option (Grid 12) := box5620_10_gram96_run16Rows.map Grid.ofRows
private theorem box5620_10_gram96_run16_eq : (box5620_10_gram96_run8.bind (run row5620Orientation.signs 8 0xa29595a2a29772a5a29595a2a297a29595a27290)) = box5620_10_gram96_run16 := by decide +kernel

private def box5620_10_gram96_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram96_run16.bind (run row5620Orientation.signs 2 0xa29595a2))).map Grid.toRows)
private def box5620_10_gram96_run24 : Option (Grid 12) := box5620_10_gram96_run24Rows.map Grid.ofRows
private theorem box5620_10_gram96_run24_eq : (box5620_10_gram96_run16.bind (run row5620Orientation.signs 2 0xa29595a2)) = box5620_10_gram96_run24 := by decide +kernel

private theorem box5620_10_gram96_run : box5620_10_gram95_left.bind (run row5620Orientation.signs 26 0xa29595a2a29772a5a29595a2a297a29595a27290a29790769043403172906097a173a063904343914031a697a397769391734391) = box5620_10_gram96_run24 :=
  run_from_eq row5620Orientation.signs 8 18 0xa29595a2a29772a5a29595a2a297a29595a27290a29790769043403172906097a173a063904343914031a697a397769391734391 box5620_10_gram96_run0_eq (run_from_eq row5620Orientation.signs 8 10 0xa29595a2a29772a5a29595a2a297a29595a27290a29790769043403172906097a173a063 box5620_10_gram96_run8_eq (run_from_eq row5620Orientation.signs 8 2 0xa29595a2a29772a5a29595a2a297a29595a27290 box5620_10_gram96_run16_eq (box5620_10_gram96_run24_eq)))

private def box5620_10_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram96_run24 0 0 3 9 (-188122396368742) false).map Grid.toRows)
private def box5620_10_gram96_left : Option (Grid 12) := box5620_10_gram96_leftRows.map Grid.ofRows
private theorem box5620_10_gram96_left_eq : splitChild? row5620Orientation.signs box5620_10_gram96_run24 0 0 3 9 (-188122396368742) false = box5620_10_gram96_left := by decide +kernel

private def box5620_10_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram96_run24 0 0 3 9 (-188122396368742) true).map Grid.toRows)
private def box5620_10_gram96_right : Option (Grid 12) := box5620_10_gram96_rightRows.map Grid.ofRows
private theorem box5620_10_gram96_right_eq : splitChild? row5620Orientation.signs box5620_10_gram96_run24 0 0 3 9 (-188122396368742) true = box5620_10_gram96_right := by decide +kernel

private def box5620_10_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram96_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_10_gram97_run0 : Option (Grid 12) := box5620_10_gram97_run0Rows.map Grid.ofRows
private theorem box5620_10_gram97_run0_eq : (box5620_10_gram96_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_10_gram97_run0 := by decide +kernel

private theorem box5620_10_gram97_run : box5620_10_gram96_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_10_gram97_run0 :=
  box5620_10_gram97_run0_eq

def box5620_10_gram97 : Tree 12 := .close 1 0x9031
private theorem box5620_10_gram97_checked : box5620_10_gram97.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram96_left = true :=
  Tree.checkToFrom_close_eq box5620_10_gram97_run (by decide +kernel)

private def box5620_10_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram96_right.bind (run row5620Orientation.signs 8 0xa29595a250a2a092a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a25062a2919261759072902190a29595a265925062a29192612190a29595a26592a29192612190a295904395a2a291926140312190a176a2957163904395a24391a29192612190a697a097a176769371934093917390639043))).map Grid.toRows)
private def box5620_10_gram98_run0 : Option (Grid 12) := box5620_10_gram98_run0Rows.map Grid.ofRows
private theorem box5620_10_gram98_run0_eq : (box5620_10_gram96_right.bind (run row5620Orientation.signs 8 0xa29595a250a2a092a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a25062a2919261759072902190a29595a265925062a29192612190a29595a26592a29192612190a295904395a2a291926140312190a176a2957163904395a24391a29192612190a697a097a176769371934093917390639043)) = box5620_10_gram98_run0 := by decide +kernel

private def box5620_10_gram98_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram98_run0.bind (run row5620Orientation.signs 8 0xa29595a250a2a092a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a25062a2919261759072902190a29595a265925062a29192612190a29595a26592a29192612190a295904395a2a291926140312190a176a2957163904395a24391a29192612190a697))).map Grid.toRows)
private def box5620_10_gram98_run8 : Option (Grid 12) := box5620_10_gram98_run8Rows.map Grid.ofRows
private theorem box5620_10_gram98_run8_eq : (box5620_10_gram98_run0.bind (run row5620Orientation.signs 8 0xa29595a250a2a092a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a25062a2919261759072902190a29595a265925062a29192612190a29595a26592a29192612190a295904395a2a291926140312190a176a2957163904395a24391a29192612190a697)) = box5620_10_gram98_run8 := by decide +kernel

private def box5620_10_gram98_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram98_run8.bind (run row5620Orientation.signs 8 0xa29595a250a2a092a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a25062a2919261759072902190a29595a265925062a29192612190a29595a26592a29192612190a295904395a2a291926140312190a176a295))).map Grid.toRows)
private def box5620_10_gram98_run16 : Option (Grid 12) := box5620_10_gram98_run16Rows.map Grid.ofRows
private theorem box5620_10_gram98_run16_eq : (box5620_10_gram98_run8.bind (run row5620Orientation.signs 8 0xa29595a250a2a092a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a25062a2919261759072902190a29595a265925062a29192612190a29595a26592a29192612190a295904395a2a291926140312190a176a295)) = box5620_10_gram98_run16 := by decide +kernel

private def box5620_10_gram98_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram98_run16.bind (run row5620Orientation.signs 8 0xa29595a250a2a092a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a25062a2919261759072902190a29595a265925062a29192612190a29595a26592a29192612190a295))).map Grid.toRows)
private def box5620_10_gram98_run24 : Option (Grid 12) := box5620_10_gram98_run24Rows.map Grid.ofRows
private theorem box5620_10_gram98_run24_eq : (box5620_10_gram98_run16.bind (run row5620Orientation.signs 8 0xa29595a250a2a092a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a25062a2919261759072902190a29595a265925062a29192612190a29595a26592a29192612190a295)) = box5620_10_gram98_run24 := by decide +kernel

private def box5620_10_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram98_run24.bind (run row5620Orientation.signs 8 0xa29595a250a2a092a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a25062a2919261759072902190a29595a265925062a2919261))).map Grid.toRows)
private def box5620_10_gram98_run32 : Option (Grid 12) := box5620_10_gram98_run32Rows.map Grid.ofRows
private theorem box5620_10_gram98_run32_eq : (box5620_10_gram98_run24.bind (run row5620Orientation.signs 8 0xa29595a250a2a092a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a25062a2919261759072902190a29595a265925062a2919261)) = box5620_10_gram98_run32 := by decide +kernel

private def box5620_10_gram98_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram98_run32.bind (run row5620Orientation.signs 8 0xa29595a250a2a092a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a25062a29192617590))).map Grid.toRows)
private def box5620_10_gram98_run40 : Option (Grid 12) := box5620_10_gram98_run40Rows.map Grid.ofRows
private theorem box5620_10_gram98_run40_eq : (box5620_10_gram98_run32.bind (run row5620Orientation.signs 8 0xa29595a250a2a092a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a25062a29192617590)) = box5620_10_gram98_run40 := by decide +kernel

private def box5620_10_gram98_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram98_run40.bind (run row5620Orientation.signs 8 0xa29595a250a2a092a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590))).map Grid.toRows)
private def box5620_10_gram98_run48 : Option (Grid 12) := box5620_10_gram98_run48Rows.map Grid.ofRows
private theorem box5620_10_gram98_run48_eq : (box5620_10_gram98_run40.bind (run row5620Orientation.signs 8 0xa29595a250a2a092a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590)) = box5620_10_gram98_run48 := by decide +kernel

private def box5620_10_gram98_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram98_run48.bind (run row5620Orientation.signs 8 0xa29595a250a2a092a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5))).map Grid.toRows)
private def box5620_10_gram98_run56 : Option (Grid 12) := box5620_10_gram98_run56Rows.map Grid.ofRows
private theorem box5620_10_gram98_run56_eq : (box5620_10_gram98_run48.bind (run row5620Orientation.signs 8 0xa29595a250a2a092a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5)) = box5620_10_gram98_run56 := by decide +kernel

private def box5620_10_gram98_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram98_run56.bind (run row5620Orientation.signs 8 0xa29595a250a2a092a29772a5a29595a27590a29772a5a29595a2))).map Grid.toRows)
private def box5620_10_gram98_run64 : Option (Grid 12) := box5620_10_gram98_run64Rows.map Grid.ofRows
private theorem box5620_10_gram98_run64_eq : (box5620_10_gram98_run56.bind (run row5620Orientation.signs 8 0xa29595a250a2a092a29772a5a29595a27590a29772a5a29595a2)) = box5620_10_gram98_run64 := by decide +kernel

private def box5620_10_gram98_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram98_run64.bind (run row5620Orientation.signs 5 0xa29595a250a2a092a297))).map Grid.toRows)
private def box5620_10_gram98_run72 : Option (Grid 12) := box5620_10_gram98_run72Rows.map Grid.ofRows
private theorem box5620_10_gram98_run72_eq : (box5620_10_gram98_run64.bind (run row5620Orientation.signs 5 0xa29595a250a2a092a297)) = box5620_10_gram98_run72 := by decide +kernel

private theorem box5620_10_gram98_run : box5620_10_gram96_right.bind (run row5620Orientation.signs 77 0xa29595a250a2a092a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a25062a2919261759072902190a29595a265925062a29192612190a29595a26592a29192612190a295904395a2a291926140312190a176a2957163904395a24391a29192612190a697a097a176769371934093917390639043) = box5620_10_gram98_run72 :=
  run_from_eq row5620Orientation.signs 8 69 0xa29595a250a2a092a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a25062a2919261759072902190a29595a265925062a29192612190a29595a26592a29192612190a295904395a2a291926140312190a176a2957163904395a24391a29192612190a697a097a176769371934093917390639043 box5620_10_gram98_run0_eq (run_from_eq row5620Orientation.signs 8 61 0xa29595a250a2a092a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a25062a2919261759072902190a29595a265925062a29192612190a29595a26592a29192612190a295904395a2a291926140312190a176a2957163904395a24391a29192612190a697 box5620_10_gram98_run8_eq (run_from_eq row5620Orientation.signs 8 53 0xa29595a250a2a092a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a25062a2919261759072902190a29595a265925062a29192612190a29595a26592a29192612190a295904395a2a291926140312190a176a295 box5620_10_gram98_run16_eq (run_from_eq row5620Orientation.signs 8 45 0xa29595a250a2a092a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a25062a2919261759072902190a29595a265925062a29192612190a29595a26592a29192612190a295 box5620_10_gram98_run24_eq (run_from_eq row5620Orientation.signs 8 37 0xa29595a250a2a092a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a25062a2919261759072902190a29595a265925062a2919261 box5620_10_gram98_run32_eq (run_from_eq row5620Orientation.signs 8 29 0xa29595a250a2a092a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a25062a29192617590 box5620_10_gram98_run40_eq (run_from_eq row5620Orientation.signs 8 21 0xa29595a250a2a092a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590 box5620_10_gram98_run48_eq (run_from_eq row5620Orientation.signs 8 13 0xa29595a250a2a092a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5 box5620_10_gram98_run56_eq (run_from_eq row5620Orientation.signs 8 5 0xa29595a250a2a092a29772a5a29595a27590a29772a5a29595a2 box5620_10_gram98_run64_eq (box5620_10_gram98_run72_eq)))))))))

private def box5620_10_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram98_run72 0 0 1 9 (36373717957716) false).map Grid.toRows)
private def box5620_10_gram98_left : Option (Grid 12) := box5620_10_gram98_leftRows.map Grid.ofRows
private theorem box5620_10_gram98_left_eq : splitChild? row5620Orientation.signs box5620_10_gram98_run72 0 0 1 9 (36373717957716) false = box5620_10_gram98_left := by decide +kernel

private def box5620_10_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram98_run72 0 0 1 9 (36373717957716) true).map Grid.toRows)
private def box5620_10_gram98_right : Option (Grid 12) := box5620_10_gram98_rightRows.map Grid.ofRows
private theorem box5620_10_gram98_right_eq : splitChild? row5620Orientation.signs box5620_10_gram98_run72 0 0 1 9 (36373717957716) true = box5620_10_gram98_right := by decide +kernel

private def box5620_10_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram98_left.bind (run row5620Orientation.signs 7 0x72a5a29595a2a291926175902190))).map Grid.toRows)
private def box5620_10_gram99_run0 : Option (Grid 12) := box5620_10_gram99_run0Rows.map Grid.ofRows
private theorem box5620_10_gram99_run0_eq : (box5620_10_gram98_left.bind (run row5620Orientation.signs 7 0x72a5a29595a2a291926175902190)) = box5620_10_gram99_run0 := by decide +kernel

private theorem box5620_10_gram99_run : box5620_10_gram98_left.bind (run row5620Orientation.signs 7 0x72a5a29595a2a291926175902190) = box5620_10_gram99_run0 :=
  box5620_10_gram99_run0_eq

def box5620_10_gram99 : Tree 12 := .close 7 0x72a5a29595a2a291926175902190
private theorem box5620_10_gram99_checked : box5620_10_gram99.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram98_left = true :=
  Tree.checkToFrom_close_eq box5620_10_gram99_run (by decide +kernel)

private def box5620_10_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram98_right.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_10_gram100_run0 : Option (Grid 12) := box5620_10_gram100_run0Rows.map Grid.ofRows
private theorem box5620_10_gram100_run0_eq : (box5620_10_gram98_right.bind (run row5620Orientation.signs 1 0x9031)) = box5620_10_gram100_run0 := by decide +kernel

private theorem box5620_10_gram100_run : box5620_10_gram98_right.bind (run row5620Orientation.signs 1 0x9031) = box5620_10_gram100_run0 :=
  box5620_10_gram100_run0_eq

def box5620_10_gram100 : Tree 12 := .close 1 0x9031
private theorem box5620_10_gram100_checked : box5620_10_gram100.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram98_right = true :=
  Tree.checkToFrom_close_eq box5620_10_gram100_run (by decide +kernel)

def box5620_10_gram98 : Tree 12 := .split 77 0xa29595a250a2a092a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a25062a2919261759072902190a29595a265925062a29192612190a29595a26592a29192612190a295904395a2a291926140312190a176a2957163904395a24391a29192612190a697a097a176769371934093917390639043 1 9 (36373717957716) box5620_10_gram99 box5620_10_gram100
private theorem box5620_10_gram98_checked : box5620_10_gram98.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram96_right = true :=
  Tree.checkToFrom_split_eq box5620_10_gram98_run box5620_10_gram98_left_eq box5620_10_gram98_right_eq box5620_10_gram99_checked box5620_10_gram100_checked

def box5620_10_gram96 : Tree 12 := .split 26 0xa29595a2a29772a5a29595a2a297a29595a27290a29790769043403172906097a173a063904343914031a697a397769391734391 3 9 (-188122396368742) box5620_10_gram97 box5620_10_gram98
private theorem box5620_10_gram96_checked : box5620_10_gram96.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram95_left = true :=
  Tree.checkToFrom_split_eq box5620_10_gram96_run box5620_10_gram96_left_eq box5620_10_gram96_right_eq box5620_10_gram97_checked box5620_10_gram98_checked

private def box5620_10_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram95_right.bind (run row5620Orientation.signs 8 0xa17690767193a173a697609776939310a397907676939073))).map Grid.toRows)
private def box5620_10_gram101_run0 : Option (Grid 12) := box5620_10_gram101_run0Rows.map Grid.ofRows
private theorem box5620_10_gram101_run0_eq : (box5620_10_gram95_right.bind (run row5620Orientation.signs 8 0xa17690767193a173a697609776939310a397907676939073)) = box5620_10_gram101_run0 := by decide +kernel

private def box5620_10_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram101_run0.bind (run row5620Orientation.signs 4 0xa17690767193a173))).map Grid.toRows)
private def box5620_10_gram101_run8 : Option (Grid 12) := box5620_10_gram101_run8Rows.map Grid.ofRows
private theorem box5620_10_gram101_run8_eq : (box5620_10_gram101_run0.bind (run row5620Orientation.signs 4 0xa17690767193a173)) = box5620_10_gram101_run8 := by decide +kernel

private theorem box5620_10_gram101_run : box5620_10_gram95_right.bind (run row5620Orientation.signs 12 0xa17690767193a173a697609776939310a397907676939073) = box5620_10_gram101_run8 :=
  run_from_eq row5620Orientation.signs 8 4 0xa17690767193a173a697609776939310a397907676939073 box5620_10_gram101_run0_eq (box5620_10_gram101_run8_eq)

private def box5620_10_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram101_run8 0 0 1 9 (39213682083681) false).map Grid.toRows)
private def box5620_10_gram101_left : Option (Grid 12) := box5620_10_gram101_leftRows.map Grid.ofRows
private theorem box5620_10_gram101_left_eq : splitChild? row5620Orientation.signs box5620_10_gram101_run8 0 0 1 9 (39213682083681) false = box5620_10_gram101_left := by decide +kernel

private def box5620_10_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram101_run8 0 0 1 9 (39213682083681) true).map Grid.toRows)
private def box5620_10_gram101_right : Option (Grid 12) := box5620_10_gram101_rightRows.map Grid.ofRows
private theorem box5620_10_gram101_right_eq : splitChild? row5620Orientation.signs box5620_10_gram101_run8 0 0 1 9 (39213682083681) true = box5620_10_gram101_right := by decide +kernel

private def box5620_10_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram101_left.bind (run row5620Orientation.signs 8 0x72a5a29595a2a29175907290a1977196907695a250927691a291926121906130))).map Grid.toRows)
private def box5620_10_gram102_run0 : Option (Grid 12) := box5620_10_gram102_run0Rows.map Grid.ofRows
private theorem box5620_10_gram102_run0_eq : (box5620_10_gram101_left.bind (run row5620Orientation.signs 8 0x72a5a29595a2a29175907290a1977196907695a250927691a291926121906130)) = box5620_10_gram102_run0 := by decide +kernel

private def box5620_10_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram102_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a2a29175907290a1977196))).map Grid.toRows)
private def box5620_10_gram102_run8 : Option (Grid 12) := box5620_10_gram102_run8Rows.map Grid.ofRows
private theorem box5620_10_gram102_run8_eq : (box5620_10_gram102_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a2a29175907290a1977196)) = box5620_10_gram102_run8 := by decide +kernel

private theorem box5620_10_gram102_run : box5620_10_gram101_left.bind (run row5620Orientation.signs 16 0x72a5a29595a2a29175907290a1977196907695a250927691a291926121906130) = box5620_10_gram102_run8 :=
  run_from_eq row5620Orientation.signs 8 8 0x72a5a29595a2a29175907290a1977196907695a250927691a291926121906130 box5620_10_gram102_run0_eq (box5620_10_gram102_run8_eq)

def box5620_10_gram102 : Tree 12 := .close 16 0x72a5a29595a2a29175907290a1977196907695a250927691a291926121906130
private theorem box5620_10_gram102_checked : box5620_10_gram102.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram101_left = true :=
  Tree.checkToFrom_close_eq box5620_10_gram102_run (by decide +kernel)

private def box5620_10_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram101_right.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_10_gram103_run0 : Option (Grid 12) := box5620_10_gram103_run0Rows.map Grid.ofRows
private theorem box5620_10_gram103_run0_eq : (box5620_10_gram101_right.bind (run row5620Orientation.signs 1 0x9031)) = box5620_10_gram103_run0 := by decide +kernel

private theorem box5620_10_gram103_run : box5620_10_gram101_right.bind (run row5620Orientation.signs 1 0x9031) = box5620_10_gram103_run0 :=
  box5620_10_gram103_run0_eq

def box5620_10_gram103 : Tree 12 := .close 1 0x9031
private theorem box5620_10_gram103_checked : box5620_10_gram103.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram101_right = true :=
  Tree.checkToFrom_close_eq box5620_10_gram103_run (by decide +kernel)

def box5620_10_gram101 : Tree 12 := .split 12 0xa17690767193a173a697609776939310a397907676939073 1 9 (39213682083681) box5620_10_gram102 box5620_10_gram103
private theorem box5620_10_gram101_checked : box5620_10_gram101.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram95_right = true :=
  Tree.checkToFrom_split_eq box5620_10_gram101_run box5620_10_gram101_left_eq box5620_10_gram101_right_eq box5620_10_gram102_checked box5620_10_gram103_checked

def box5620_10_gram95 : Tree 12 := .split 1 0x9063 7 9 (-93197953583197) box5620_10_gram96 box5620_10_gram101
private theorem box5620_10_gram95_checked : box5620_10_gram95.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram94_left = true :=
  Tree.checkToFrom_split_eq box5620_10_gram95_run box5620_10_gram95_left_eq box5620_10_gram95_right_eq box5620_10_gram96_checked box5620_10_gram101_checked

private def box5620_10_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram94_right.bind (run row5620Orientation.signs 1 0x9063))).map Grid.toRows)
private def box5620_10_gram104_run0 : Option (Grid 12) := box5620_10_gram104_run0Rows.map Grid.ofRows
private theorem box5620_10_gram104_run0_eq : (box5620_10_gram94_right.bind (run row5620Orientation.signs 1 0x9063)) = box5620_10_gram104_run0 := by decide +kernel

private theorem box5620_10_gram104_run : box5620_10_gram94_right.bind (run row5620Orientation.signs 1 0x9063) = box5620_10_gram104_run0 :=
  box5620_10_gram104_run0_eq

private def box5620_10_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram104_run0 0 0 7 9 (-93197953583197) false).map Grid.toRows)
private def box5620_10_gram104_left : Option (Grid 12) := box5620_10_gram104_leftRows.map Grid.ofRows
private theorem box5620_10_gram104_left_eq : splitChild? row5620Orientation.signs box5620_10_gram104_run0 0 0 7 9 (-93197953583197) false = box5620_10_gram104_left := by decide +kernel

private def box5620_10_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram104_run0 0 0 7 9 (-93197953583197) true).map Grid.toRows)
private def box5620_10_gram104_right : Option (Grid 12) := box5620_10_gram104_rightRows.map Grid.ofRows
private theorem box5620_10_gram104_right_eq : splitChild? row5620Orientation.signs box5620_10_gram104_run0 0 0 7 9 (-93197953583197) true = box5620_10_gram104_right := by decide +kernel

private def box5620_10_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram104_left.bind (run row5620Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5620_10_gram105_run0 : Option (Grid 12) := box5620_10_gram105_run0Rows.map Grid.ofRows
private theorem box5620_10_gram105_run0_eq : (box5620_10_gram104_left.bind (run row5620Orientation.signs 1 0xa397)) = box5620_10_gram105_run0 := by decide +kernel

private theorem box5620_10_gram105_run : box5620_10_gram104_left.bind (run row5620Orientation.signs 1 0xa397) = box5620_10_gram105_run0 :=
  box5620_10_gram105_run0_eq

private def box5620_10_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram105_run0 0 0 1 9 (45260457447350) false).map Grid.toRows)
private def box5620_10_gram105_left : Option (Grid 12) := box5620_10_gram105_leftRows.map Grid.ofRows
private theorem box5620_10_gram105_left_eq : splitChild? row5620Orientation.signs box5620_10_gram105_run0 0 0 1 9 (45260457447350) false = box5620_10_gram105_left := by decide +kernel

private def box5620_10_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram105_run0 0 0 1 9 (45260457447350) true).map Grid.toRows)
private def box5620_10_gram105_right : Option (Grid 12) := box5620_10_gram105_rightRows.map Grid.ofRows
private theorem box5620_10_gram105_right_eq : splitChild? row5620Orientation.signs box5620_10_gram105_run0 0 0 1 9 (45260457447350) true = box5620_10_gram105_right := by decide +kernel

private def box5620_10_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram105_left.bind (run row5620Orientation.signs 5 0xa295a17395a292617190))).map Grid.toRows)
private def box5620_10_gram106_run0 : Option (Grid 12) := box5620_10_gram106_run0Rows.map Grid.ofRows
private theorem box5620_10_gram106_run0_eq : (box5620_10_gram105_left.bind (run row5620Orientation.signs 5 0xa295a17395a292617190)) = box5620_10_gram106_run0 := by decide +kernel

private theorem box5620_10_gram106_run : box5620_10_gram105_left.bind (run row5620Orientation.signs 5 0xa295a17395a292617190) = box5620_10_gram106_run0 :=
  box5620_10_gram106_run0_eq

private def box5620_10_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram106_run0 0 0 3 9 (-148663832876677) false).map Grid.toRows)
private def box5620_10_gram106_left : Option (Grid 12) := box5620_10_gram106_leftRows.map Grid.ofRows
private theorem box5620_10_gram106_left_eq : splitChild? row5620Orientation.signs box5620_10_gram106_run0 0 0 3 9 (-148663832876677) false = box5620_10_gram106_left := by decide +kernel

private def box5620_10_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram106_run0 0 0 3 9 (-148663832876677) true).map Grid.toRows)
private def box5620_10_gram106_right : Option (Grid 12) := box5620_10_gram106_rightRows.map Grid.ofRows
private theorem box5620_10_gram106_right_eq : splitChild? row5620Orientation.signs box5620_10_gram106_run0 0 0 3 9 (-148663832876677) true = box5620_10_gram106_right := by decide +kernel

private def box5620_10_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram106_left.bind (run row5620Orientation.signs 8 0x907390729732926172902190927061303210329772a5a2959073906395a2709260726032a291926175902130321032a7a29772a5a295729395a250626032a291759021903210a29595a250626032a2919261326121903210a295a17395a26592a29192612190a397a176a693769390739063))).map Grid.toRows)
private def box5620_10_gram107_run0 : Option (Grid 12) := box5620_10_gram107_run0Rows.map Grid.ofRows
private theorem box5620_10_gram107_run0_eq : (box5620_10_gram106_left.bind (run row5620Orientation.signs 8 0x907390729732926172902190927061303210329772a5a2959073906395a2709260726032a291926175902130321032a7a29772a5a295729395a250626032a291759021903210a29595a250626032a2919261326121903210a295a17395a26592a29192612190a397a176a693769390739063)) = box5620_10_gram107_run0 := by decide +kernel

private def box5620_10_gram107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram107_run0.bind (run row5620Orientation.signs 8 0x907390729732926172902190927061303210329772a5a2959073906395a2709260726032a291926175902130321032a7a29772a5a295729395a250626032a291759021903210a29595a250626032a2919261326121903210a295a17395a26592a291))).map Grid.toRows)
private def box5620_10_gram107_run8 : Option (Grid 12) := box5620_10_gram107_run8Rows.map Grid.ofRows
private theorem box5620_10_gram107_run8_eq : (box5620_10_gram107_run0.bind (run row5620Orientation.signs 8 0x907390729732926172902190927061303210329772a5a2959073906395a2709260726032a291926175902130321032a7a29772a5a295729395a250626032a291759021903210a29595a250626032a2919261326121903210a295a17395a26592a291)) = box5620_10_gram107_run8 := by decide +kernel

private def box5620_10_gram107_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram107_run8.bind (run row5620Orientation.signs 8 0x907390729732926172902190927061303210329772a5a2959073906395a2709260726032a291926175902130321032a7a29772a5a295729395a250626032a291759021903210a29595a250626032a2919261))).map Grid.toRows)
private def box5620_10_gram107_run16 : Option (Grid 12) := box5620_10_gram107_run16Rows.map Grid.ofRows
private theorem box5620_10_gram107_run16_eq : (box5620_10_gram107_run8.bind (run row5620Orientation.signs 8 0x907390729732926172902190927061303210329772a5a2959073906395a2709260726032a291926175902130321032a7a29772a5a295729395a250626032a291759021903210a29595a250626032a2919261)) = box5620_10_gram107_run16 := by decide +kernel

private def box5620_10_gram107_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram107_run16.bind (run row5620Orientation.signs 8 0x907390729732926172902190927061303210329772a5a2959073906395a2709260726032a291926175902130321032a7a29772a5a295729395a250626032a2917590))).map Grid.toRows)
private def box5620_10_gram107_run24 : Option (Grid 12) := box5620_10_gram107_run24Rows.map Grid.ofRows
private theorem box5620_10_gram107_run24_eq : (box5620_10_gram107_run16.bind (run row5620Orientation.signs 8 0x907390729732926172902190927061303210329772a5a2959073906395a2709260726032a291926175902130321032a7a29772a5a295729395a250626032a2917590)) = box5620_10_gram107_run24 := by decide +kernel

private def box5620_10_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram107_run24.bind (run row5620Orientation.signs 8 0x907390729732926172902190927061303210329772a5a2959073906395a2709260726032a291926175902130321032a7a297))).map Grid.toRows)
private def box5620_10_gram107_run32 : Option (Grid 12) := box5620_10_gram107_run32Rows.map Grid.ofRows
private theorem box5620_10_gram107_run32_eq : (box5620_10_gram107_run24.bind (run row5620Orientation.signs 8 0x907390729732926172902190927061303210329772a5a2959073906395a2709260726032a291926175902130321032a7a297)) = box5620_10_gram107_run32 := by decide +kernel

private def box5620_10_gram107_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram107_run32.bind (run row5620Orientation.signs 8 0x907390729732926172902190927061303210329772a5a2959073906395a270926072))).map Grid.toRows)
private def box5620_10_gram107_run40 : Option (Grid 12) := box5620_10_gram107_run40Rows.map Grid.ofRows
private theorem box5620_10_gram107_run40_eq : (box5620_10_gram107_run32.bind (run row5620Orientation.signs 8 0x907390729732926172902190927061303210329772a5a2959073906395a270926072)) = box5620_10_gram107_run40 := by decide +kernel

private def box5620_10_gram107_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram107_run40.bind (run row5620Orientation.signs 8 0x907390729732926172902190927061303210))).map Grid.toRows)
private def box5620_10_gram107_run48 : Option (Grid 12) := box5620_10_gram107_run48Rows.map Grid.ofRows
private theorem box5620_10_gram107_run48_eq : (box5620_10_gram107_run40.bind (run row5620Orientation.signs 8 0x907390729732926172902190927061303210)) = box5620_10_gram107_run48 := by decide +kernel

private def box5620_10_gram107_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram107_run48.bind (run row5620Orientation.signs 1 0x9073))).map Grid.toRows)
private def box5620_10_gram107_run56 : Option (Grid 12) := box5620_10_gram107_run56Rows.map Grid.ofRows
private theorem box5620_10_gram107_run56_eq : (box5620_10_gram107_run48.bind (run row5620Orientation.signs 1 0x9073)) = box5620_10_gram107_run56 := by decide +kernel

private theorem box5620_10_gram107_run : box5620_10_gram106_left.bind (run row5620Orientation.signs 57 0x907390729732926172902190927061303210329772a5a2959073906395a2709260726032a291926175902130321032a7a29772a5a295729395a250626032a291759021903210a29595a250626032a2919261326121903210a295a17395a26592a29192612190a397a176a693769390739063) = box5620_10_gram107_run56 :=
  run_from_eq row5620Orientation.signs 8 49 0x907390729732926172902190927061303210329772a5a2959073906395a2709260726032a291926175902130321032a7a29772a5a295729395a250626032a291759021903210a29595a250626032a2919261326121903210a295a17395a26592a29192612190a397a176a693769390739063 box5620_10_gram107_run0_eq (run_from_eq row5620Orientation.signs 8 41 0x907390729732926172902190927061303210329772a5a2959073906395a2709260726032a291926175902130321032a7a29772a5a295729395a250626032a291759021903210a29595a250626032a2919261326121903210a295a17395a26592a291 box5620_10_gram107_run8_eq (run_from_eq row5620Orientation.signs 8 33 0x907390729732926172902190927061303210329772a5a2959073906395a2709260726032a291926175902130321032a7a29772a5a295729395a250626032a291759021903210a29595a250626032a2919261 box5620_10_gram107_run16_eq (run_from_eq row5620Orientation.signs 8 25 0x907390729732926172902190927061303210329772a5a2959073906395a2709260726032a291926175902130321032a7a29772a5a295729395a250626032a2917590 box5620_10_gram107_run24_eq (run_from_eq row5620Orientation.signs 8 17 0x907390729732926172902190927061303210329772a5a2959073906395a2709260726032a291926175902130321032a7a297 box5620_10_gram107_run32_eq (run_from_eq row5620Orientation.signs 8 9 0x907390729732926172902190927061303210329772a5a2959073906395a270926072 box5620_10_gram107_run40_eq (run_from_eq row5620Orientation.signs 8 1 0x907390729732926172902190927061303210 box5620_10_gram107_run48_eq (box5620_10_gram107_run56_eq)))))))

def box5620_10_gram107 : Tree 12 := .close 57 0x907390729732926172902190927061303210329772a5a2959073906395a2709260726032a291926175902130321032a7a29772a5a295729395a250626032a291759021903210a29595a250626032a2919261326121903210a295a17395a26592a29192612190a397a176a693769390739063
private theorem box5620_10_gram107_checked : box5620_10_gram107.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram106_left = true :=
  Tree.checkToFrom_close_eq box5620_10_gram107_run (by decide +kernel)

private def box5620_10_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram106_right.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a2919261759021303210906395a250626032a29121303210a1733291926190312130a3973296))).map Grid.toRows)
private def box5620_10_gram108_run0 : Option (Grid 12) := box5620_10_gram108_run0Rows.map Grid.ofRows
private theorem box5620_10_gram108_run0_eq : (box5620_10_gram106_right.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a2919261759021303210906395a250626032a29121303210a1733291926190312130a3973296)) = box5620_10_gram108_run0 := by decide +kernel

private def box5620_10_gram108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram108_run0.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a2919261759021303210906395a250626032a2912130))).map Grid.toRows)
private def box5620_10_gram108_run8 : Option (Grid 12) := box5620_10_gram108_run8Rows.map Grid.ofRows
private theorem box5620_10_gram108_run8_eq : (box5620_10_gram108_run0.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a2919261759021303210906395a250626032a2912130)) = box5620_10_gram108_run8 := by decide +kernel

private def box5620_10_gram108_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram108_run8.bind (run row5620Orientation.signs 7 0x72a5a295729395a2a29192617590))).map Grid.toRows)
private def box5620_10_gram108_run16 : Option (Grid 12) := box5620_10_gram108_run16Rows.map Grid.ofRows
private theorem box5620_10_gram108_run16_eq : (box5620_10_gram108_run8.bind (run row5620Orientation.signs 7 0x72a5a295729395a2a29192617590)) = box5620_10_gram108_run16 := by decide +kernel

private theorem box5620_10_gram108_run : box5620_10_gram106_right.bind (run row5620Orientation.signs 23 0x72a5a295729395a2a2919261759021303210906395a250626032a29121303210a1733291926190312130a3973296) = box5620_10_gram108_run16 :=
  run_from_eq row5620Orientation.signs 8 15 0x72a5a295729395a2a2919261759021303210906395a250626032a29121303210a1733291926190312130a3973296 box5620_10_gram108_run0_eq (run_from_eq row5620Orientation.signs 8 7 0x72a5a295729395a2a2919261759021303210906395a250626032a2912130 box5620_10_gram108_run8_eq (box5620_10_gram108_run16_eq))

def box5620_10_gram108 : Tree 12 := .close 23 0x72a5a295729395a2a2919261759021303210906395a250626032a29121303210a1733291926190312130a3973296
private theorem box5620_10_gram108_checked : box5620_10_gram108.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram106_right = true :=
  Tree.checkToFrom_close_eq box5620_10_gram108_run (by decide +kernel)

def box5620_10_gram106 : Tree 12 := .split 5 0xa295a17395a292617190 3 9 (-148663832876677) box5620_10_gram107 box5620_10_gram108
private theorem box5620_10_gram106_checked : box5620_10_gram106.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram105_left = true :=
  Tree.checkToFrom_split_eq box5620_10_gram106_run box5620_10_gram106_left_eq box5620_10_gram106_right_eq box5620_10_gram107_checked box5620_10_gram108_checked

private theorem box5620_10_gram109_run : box5620_10_gram105_right.bind (run row5620Orientation.signs 0 0x0) = box5620_10_gram105_right :=
  run_from_zero row5620Orientation.signs 0 box5620_10_gram105_right

private def box5620_10_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram105_right 0 0 3 9 (-148663832876677) false).map Grid.toRows)
private def box5620_10_gram109_left : Option (Grid 12) := box5620_10_gram109_leftRows.map Grid.ofRows
private theorem box5620_10_gram109_left_eq : splitChild? row5620Orientation.signs box5620_10_gram105_right 0 0 3 9 (-148663832876677) false = box5620_10_gram109_left := by decide +kernel

private def box5620_10_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram105_right 0 0 3 9 (-148663832876677) true).map Grid.toRows)
private def box5620_10_gram109_right : Option (Grid 12) := box5620_10_gram109_rightRows.map Grid.ofRows
private theorem box5620_10_gram109_right_eq : splitChild? row5620Orientation.signs box5620_10_gram105_right 0 0 3 9 (-148663832876677) true = box5620_10_gram109_right := by decide +kernel

private def box5620_10_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram109_left.bind (run row5620Orientation.signs 8 0x312032969286219442838291429198414290219081303210839632969286819480628291984181308043806243918291409180312190839681949173906398439031))).map Grid.toRows)
private def box5620_10_gram110_run0 : Option (Grid 12) := box5620_10_gram110_run0Rows.map Grid.ofRows
private theorem box5620_10_gram110_run0_eq : (box5620_10_gram109_left.bind (run row5620Orientation.signs 8 0x312032969286219442838291429198414290219081303210839632969286819480628291984181308043806243918291409180312190839681949173906398439031)) = box5620_10_gram110_run0 := by decide +kernel

private def box5620_10_gram110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram110_run0.bind (run row5620Orientation.signs 8 0x3120329692862194428382914291984142902190813032108396329692868194806282919841813080438062439182914091))).map Grid.toRows)
private def box5620_10_gram110_run8 : Option (Grid 12) := box5620_10_gram110_run8Rows.map Grid.ofRows
private theorem box5620_10_gram110_run8_eq : (box5620_10_gram110_run0.bind (run row5620Orientation.signs 8 0x3120329692862194428382914291984142902190813032108396329692868194806282919841813080438062439182914091)) = box5620_10_gram110_run8 := by decide +kernel

private def box5620_10_gram110_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram110_run8.bind (run row5620Orientation.signs 8 0x31203296928621944283829142919841429021908130321083963296928681948062))).map Grid.toRows)
private def box5620_10_gram110_run16 : Option (Grid 12) := box5620_10_gram110_run16Rows.map Grid.ofRows
private theorem box5620_10_gram110_run16_eq : (box5620_10_gram110_run8.bind (run row5620Orientation.signs 8 0x31203296928621944283829142919841429021908130321083963296928681948062)) = box5620_10_gram110_run16 := by decide +kernel

private def box5620_10_gram110_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram110_run16.bind (run row5620Orientation.signs 8 0x312032969286219442838291429198414290))).map Grid.toRows)
private def box5620_10_gram110_run24 : Option (Grid 12) := box5620_10_gram110_run24Rows.map Grid.ofRows
private theorem box5620_10_gram110_run24_eq : (box5620_10_gram110_run16.bind (run row5620Orientation.signs 8 0x312032969286219442838291429198414290)) = box5620_10_gram110_run24 := by decide +kernel

private def box5620_10_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram110_run24.bind (run row5620Orientation.signs 1 0x3120))).map Grid.toRows)
private def box5620_10_gram110_run32 : Option (Grid 12) := box5620_10_gram110_run32Rows.map Grid.ofRows
private theorem box5620_10_gram110_run32_eq : (box5620_10_gram110_run24.bind (run row5620Orientation.signs 1 0x3120)) = box5620_10_gram110_run32 := by decide +kernel

private theorem box5620_10_gram110_run : box5620_10_gram109_left.bind (run row5620Orientation.signs 33 0x312032969286219442838291429198414290219081303210839632969286819480628291984181308043806243918291409180312190839681949173906398439031) = box5620_10_gram110_run32 :=
  run_from_eq row5620Orientation.signs 8 25 0x312032969286219442838291429198414290219081303210839632969286819480628291984181308043806243918291409180312190839681949173906398439031 box5620_10_gram110_run0_eq (run_from_eq row5620Orientation.signs 8 17 0x3120329692862194428382914291984142902190813032108396329692868194806282919841813080438062439182914091 box5620_10_gram110_run8_eq (run_from_eq row5620Orientation.signs 8 9 0x31203296928621944283829142919841429021908130321083963296928681948062 box5620_10_gram110_run16_eq (run_from_eq row5620Orientation.signs 8 1 0x312032969286219442838291429198414290 box5620_10_gram110_run24_eq (box5620_10_gram110_run32_eq))))

def box5620_10_gram110 : Tree 12 := .close 33 0x312032969286219442838291429198414290219081303210839632969286819480628291984181308043806243918291409180312190839681949173906398439031
private theorem box5620_10_gram110_checked : box5620_10_gram110.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram109_left = true :=
  Tree.checkToFrom_close_eq box5620_10_gram110_run (by decide +kernel)

private def box5620_10_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram109_right.bind (run row5620Orientation.signs 8 0x9063506260323210a295729395a221303210a295a29395a221303210a2932130a3973296))).map Grid.toRows)
private def box5620_10_gram111_run0 : Option (Grid 12) := box5620_10_gram111_run0Rows.map Grid.ofRows
private theorem box5620_10_gram111_run0_eq : (box5620_10_gram109_right.bind (run row5620Orientation.signs 8 0x9063506260323210a295729395a221303210a295a29395a221303210a2932130a3973296)) = box5620_10_gram111_run0 := by decide +kernel

private def box5620_10_gram111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram111_run0.bind (run row5620Orientation.signs 8 0x9063506260323210a295729395a221303210a295))).map Grid.toRows)
private def box5620_10_gram111_run8 : Option (Grid 12) := box5620_10_gram111_run8Rows.map Grid.ofRows
private theorem box5620_10_gram111_run8_eq : (box5620_10_gram111_run0.bind (run row5620Orientation.signs 8 0x9063506260323210a295729395a221303210a295)) = box5620_10_gram111_run8 := by decide +kernel

private def box5620_10_gram111_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram111_run8.bind (run row5620Orientation.signs 2 0x90635062))).map Grid.toRows)
private def box5620_10_gram111_run16 : Option (Grid 12) := box5620_10_gram111_run16Rows.map Grid.ofRows
private theorem box5620_10_gram111_run16_eq : (box5620_10_gram111_run8.bind (run row5620Orientation.signs 2 0x90635062)) = box5620_10_gram111_run16 := by decide +kernel

private theorem box5620_10_gram111_run : box5620_10_gram109_right.bind (run row5620Orientation.signs 18 0x9063506260323210a295729395a221303210a295a29395a221303210a2932130a3973296) = box5620_10_gram111_run16 :=
  run_from_eq row5620Orientation.signs 8 10 0x9063506260323210a295729395a221303210a295a29395a221303210a2932130a3973296 box5620_10_gram111_run0_eq (run_from_eq row5620Orientation.signs 8 2 0x9063506260323210a295729395a221303210a295 box5620_10_gram111_run8_eq (box5620_10_gram111_run16_eq))

private def box5620_10_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram111_run16 0 0 7 9 (-104663326036355) false).map Grid.toRows)
private def box5620_10_gram111_left : Option (Grid 12) := box5620_10_gram111_leftRows.map Grid.ofRows
private theorem box5620_10_gram111_left_eq : splitChild? row5620Orientation.signs box5620_10_gram111_run16 0 0 7 9 (-104663326036355) false = box5620_10_gram111_left := by decide +kernel

private def box5620_10_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram111_run16 0 0 7 9 (-104663326036355) true).map Grid.toRows)
private def box5620_10_gram111_right : Option (Grid 12) := box5620_10_gram111_rightRows.map Grid.ofRows
private theorem box5620_10_gram111_right_eq : splitChild? row5620Orientation.signs box5620_10_gram111_run16 0 0 7 9 (-104663326036355) true = box5620_10_gram111_right := by decide +kernel

private def box5620_10_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram111_left.bind (run row5620Orientation.signs 8 0x31203297927672a5729375903210a297329772a5a295906395a250a2603275902130a297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29595a2a293a063a697a3977693))).map Grid.toRows)
private def box5620_10_gram112_run0 : Option (Grid 12) := box5620_10_gram112_run0Rows.map Grid.ofRows
private theorem box5620_10_gram112_run0_eq : (box5620_10_gram111_left.bind (run row5620Orientation.signs 8 0x31203297927672a5729375903210a297329772a5a295906395a250a2603275902130a297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29595a2a293a063a697a3977693)) = box5620_10_gram112_run0 := by decide +kernel

private def box5620_10_gram112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram112_run0.bind (run row5620Orientation.signs 8 0x31203297927672a5729375903210a297329772a5a295906395a250a2603275902130a297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a2))).map Grid.toRows)
private def box5620_10_gram112_run8 : Option (Grid 12) := box5620_10_gram112_run8Rows.map Grid.ofRows
private theorem box5620_10_gram112_run8_eq : (box5620_10_gram112_run0.bind (run row5620Orientation.signs 8 0x31203297927672a5729375903210a297329772a5a295906395a250a2603275902130a297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a2)) = box5620_10_gram112_run8 := by decide +kernel

private def box5620_10_gram112_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram112_run8.bind (run row5620Orientation.signs 8 0x31203297927672a5729375903210a297329772a5a295906395a250a2603275902130a297329772a5a29595a27590a297))).map Grid.toRows)
private def box5620_10_gram112_run16 : Option (Grid 12) := box5620_10_gram112_run16Rows.map Grid.ofRows
private theorem box5620_10_gram112_run16_eq : (box5620_10_gram112_run8.bind (run row5620Orientation.signs 8 0x31203297927672a5729375903210a297329772a5a295906395a250a2603275902130a297329772a5a29595a27590a297)) = box5620_10_gram112_run16 := by decide +kernel

private def box5620_10_gram112_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram112_run16.bind (run row5620Orientation.signs 8 0x31203297927672a5729375903210a297329772a5a295906395a250a260327590))).map Grid.toRows)
private def box5620_10_gram112_run24 : Option (Grid 12) := box5620_10_gram112_run24Rows.map Grid.ofRows
private theorem box5620_10_gram112_run24_eq : (box5620_10_gram112_run16.bind (run row5620Orientation.signs 8 0x31203297927672a5729375903210a297329772a5a295906395a250a260327590)) = box5620_10_gram112_run24 := by decide +kernel

private def box5620_10_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram112_run24.bind (run row5620Orientation.signs 8 0x31203297927672a5729375903210a297))).map Grid.toRows)
private def box5620_10_gram112_run32 : Option (Grid 12) := box5620_10_gram112_run32Rows.map Grid.ofRows
private theorem box5620_10_gram112_run32_eq : (box5620_10_gram112_run24.bind (run row5620Orientation.signs 8 0x31203297927672a5729375903210a297)) = box5620_10_gram112_run32 := by decide +kernel

private theorem box5620_10_gram112_run : box5620_10_gram111_left.bind (run row5620Orientation.signs 40 0x31203297927672a5729375903210a297329772a5a295906395a250a2603275902130a297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29595a2a293a063a697a3977693) = box5620_10_gram112_run32 :=
  run_from_eq row5620Orientation.signs 8 32 0x31203297927672a5729375903210a297329772a5a295906395a250a2603275902130a297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29595a2a293a063a697a3977693 box5620_10_gram112_run0_eq (run_from_eq row5620Orientation.signs 8 24 0x31203297927672a5729375903210a297329772a5a295906395a250a2603275902130a297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a2 box5620_10_gram112_run8_eq (run_from_eq row5620Orientation.signs 8 16 0x31203297927672a5729375903210a297329772a5a295906395a250a2603275902130a297329772a5a29595a27590a297 box5620_10_gram112_run16_eq (run_from_eq row5620Orientation.signs 8 8 0x31203297927672a5729375903210a297329772a5a295906395a250a260327590 box5620_10_gram112_run24_eq (box5620_10_gram112_run32_eq))))

def box5620_10_gram112 : Tree 12 := .close 40 0x31203297927672a5729375903210a297329772a5a295906395a250a2603275902130a297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29595a2a293a063a697a3977693
private theorem box5620_10_gram112_checked : box5620_10_gram112.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram111_left = true :=
  Tree.checkToFrom_close_eq box5620_10_gram112_run (by decide +kernel)

private def box5620_10_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram111_right.bind (run row5620Orientation.signs 8 0x72a5a29572937590321095a250a22130a297329772a5759095a2a29772a57590a29595a2a293a063a697a397769372939073))).map Grid.toRows)
private def box5620_10_gram113_run0 : Option (Grid 12) := box5620_10_gram113_run0Rows.map Grid.ofRows
private theorem box5620_10_gram113_run0_eq : (box5620_10_gram111_right.bind (run row5620Orientation.signs 8 0x72a5a29572937590321095a250a22130a297329772a5759095a2a29772a57590a29595a2a293a063a697a397769372939073)) = box5620_10_gram113_run0 := by decide +kernel

private def box5620_10_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram113_run0.bind (run row5620Orientation.signs 8 0x72a5a29572937590321095a250a22130a297329772a5759095a2a29772a57590a295))).map Grid.toRows)
private def box5620_10_gram113_run8 : Option (Grid 12) := box5620_10_gram113_run8Rows.map Grid.ofRows
private theorem box5620_10_gram113_run8_eq : (box5620_10_gram113_run0.bind (run row5620Orientation.signs 8 0x72a5a29572937590321095a250a22130a297329772a5759095a2a29772a57590a295)) = box5620_10_gram113_run8 := by decide +kernel

private def box5620_10_gram113_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram113_run8.bind (run row5620Orientation.signs 8 0x72a5a29572937590321095a250a22130a297))).map Grid.toRows)
private def box5620_10_gram113_run16 : Option (Grid 12) := box5620_10_gram113_run16Rows.map Grid.ofRows
private theorem box5620_10_gram113_run16_eq : (box5620_10_gram113_run8.bind (run row5620Orientation.signs 8 0x72a5a29572937590321095a250a22130a297)) = box5620_10_gram113_run16 := by decide +kernel

private def box5620_10_gram113_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram113_run16.bind (run row5620Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box5620_10_gram113_run24 : Option (Grid 12) := box5620_10_gram113_run24Rows.map Grid.ofRows
private theorem box5620_10_gram113_run24_eq : (box5620_10_gram113_run16.bind (run row5620Orientation.signs 1 0x72a5)) = box5620_10_gram113_run24 := by decide +kernel

private theorem box5620_10_gram113_run : box5620_10_gram111_right.bind (run row5620Orientation.signs 25 0x72a5a29572937590321095a250a22130a297329772a5759095a2a29772a57590a29595a2a293a063a697a397769372939073) = box5620_10_gram113_run24 :=
  run_from_eq row5620Orientation.signs 8 17 0x72a5a29572937590321095a250a22130a297329772a5759095a2a29772a57590a29595a2a293a063a697a397769372939073 box5620_10_gram113_run0_eq (run_from_eq row5620Orientation.signs 8 9 0x72a5a29572937590321095a250a22130a297329772a5759095a2a29772a57590a295 box5620_10_gram113_run8_eq (run_from_eq row5620Orientation.signs 8 1 0x72a5a29572937590321095a250a22130a297 box5620_10_gram113_run16_eq (box5620_10_gram113_run24_eq)))

def box5620_10_gram113 : Tree 12 := .close 25 0x72a5a29572937590321095a250a22130a297329772a5759095a2a29772a57590a29595a2a293a063a697a397769372939073
private theorem box5620_10_gram113_checked : box5620_10_gram113.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram111_right = true :=
  Tree.checkToFrom_close_eq box5620_10_gram113_run (by decide +kernel)

def box5620_10_gram111 : Tree 12 := .split 18 0x9063506260323210a295729395a221303210a295a29395a221303210a2932130a3973296 7 9 (-104663326036355) box5620_10_gram112 box5620_10_gram113
private theorem box5620_10_gram111_checked : box5620_10_gram111.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram109_right = true :=
  Tree.checkToFrom_split_eq box5620_10_gram111_run box5620_10_gram111_left_eq box5620_10_gram111_right_eq box5620_10_gram112_checked box5620_10_gram113_checked

def box5620_10_gram109 : Tree 12 := .split 0 0x0 3 9 (-148663832876677) box5620_10_gram110 box5620_10_gram111
private theorem box5620_10_gram109_checked : box5620_10_gram109.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram105_right = true :=
  Tree.checkToFrom_split_eq box5620_10_gram109_run box5620_10_gram109_left_eq box5620_10_gram109_right_eq box5620_10_gram110_checked box5620_10_gram111_checked

def box5620_10_gram105 : Tree 12 := .split 1 0xa397 1 9 (45260457447350) box5620_10_gram106 box5620_10_gram109
private theorem box5620_10_gram105_checked : box5620_10_gram105.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram104_left = true :=
  Tree.checkToFrom_split_eq box5620_10_gram105_run box5620_10_gram105_left_eq box5620_10_gram105_right_eq box5620_10_gram106_checked box5620_10_gram109_checked

private def box5620_10_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram104_right.bind (run row5620Orientation.signs 3 0xa39776939073))).map Grid.toRows)
private def box5620_10_gram114_run0 : Option (Grid 12) := box5620_10_gram114_run0Rows.map Grid.ofRows
private theorem box5620_10_gram114_run0_eq : (box5620_10_gram104_right.bind (run row5620Orientation.signs 3 0xa39776939073)) = box5620_10_gram114_run0 := by decide +kernel

private theorem box5620_10_gram114_run : box5620_10_gram104_right.bind (run row5620Orientation.signs 3 0xa39776939073) = box5620_10_gram114_run0 :=
  box5620_10_gram114_run0_eq

private def box5620_10_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram114_run0 0 0 1 9 (45260457447350) false).map Grid.toRows)
private def box5620_10_gram114_left : Option (Grid 12) := box5620_10_gram114_leftRows.map Grid.ofRows
private theorem box5620_10_gram114_left_eq : splitChild? row5620Orientation.signs box5620_10_gram114_run0 0 0 1 9 (45260457447350) false = box5620_10_gram114_left := by decide +kernel

private def box5620_10_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram114_run0 0 0 1 9 (45260457447350) true).map Grid.toRows)
private def box5620_10_gram114_right : Option (Grid 12) := box5620_10_gram114_rightRows.map Grid.ofRows
private theorem box5620_10_gram114_right_eq : splitChild? row5620Orientation.signs box5620_10_gram114_run0 0 0 1 9 (45260457447350) true = box5620_10_gram114_right := by decide +kernel

private def box5620_10_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram114_left.bind (run row5620Orientation.signs 8 0x95a2a29595a2659250626032a29192613210a1977196a17371902190))).map Grid.toRows)
private def box5620_10_gram115_run0 : Option (Grid 12) := box5620_10_gram115_run0Rows.map Grid.ofRows
private theorem box5620_10_gram115_run0_eq : (box5620_10_gram114_left.bind (run row5620Orientation.signs 8 0x95a2a29595a2659250626032a29192613210a1977196a17371902190)) = box5620_10_gram115_run0 := by decide +kernel

private def box5620_10_gram115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram115_run0.bind (run row5620Orientation.signs 6 0x95a2a29595a2659250626032))).map Grid.toRows)
private def box5620_10_gram115_run8 : Option (Grid 12) := box5620_10_gram115_run8Rows.map Grid.ofRows
private theorem box5620_10_gram115_run8_eq : (box5620_10_gram115_run0.bind (run row5620Orientation.signs 6 0x95a2a29595a2659250626032)) = box5620_10_gram115_run8 := by decide +kernel

private theorem box5620_10_gram115_run : box5620_10_gram114_left.bind (run row5620Orientation.signs 14 0x95a2a29595a2659250626032a29192613210a1977196a17371902190) = box5620_10_gram115_run8 :=
  run_from_eq row5620Orientation.signs 8 6 0x95a2a29595a2659250626032a29192613210a1977196a17371902190 box5620_10_gram115_run0_eq (box5620_10_gram115_run8_eq)

private def box5620_10_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram115_run8 0 0 3 9 (-148663832876677) false).map Grid.toRows)
private def box5620_10_gram115_left : Option (Grid 12) := box5620_10_gram115_leftRows.map Grid.ofRows
private theorem box5620_10_gram115_left_eq : splitChild? row5620Orientation.signs box5620_10_gram115_run8 0 0 3 9 (-148663832876677) false = box5620_10_gram115_left := by decide +kernel

private def box5620_10_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram115_run8 0 0 3 9 (-148663832876677) true).map Grid.toRows)
private def box5620_10_gram115_right : Option (Grid 12) := box5620_10_gram115_rightRows.map Grid.ofRows
private theorem box5620_10_gram115_right_eq : splitChild? row5620Orientation.signs box5620_10_gram115_run8 0 0 3 9 (-148663832876677) true = box5620_10_gram115_right := by decide +kernel

private def box5620_10_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram115_left.bind (run row5620Orientation.signs 8 0x972072a5759095a25062a29192612190609390739063))).map Grid.toRows)
private def box5620_10_gram116_run0 : Option (Grid 12) := box5620_10_gram116_run0Rows.map Grid.ofRows
private theorem box5620_10_gram116_run0_eq : (box5620_10_gram115_left.bind (run row5620Orientation.signs 8 0x972072a5759095a25062a29192612190609390739063)) = box5620_10_gram116_run0 := by decide +kernel

private def box5620_10_gram116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram116_run0.bind (run row5620Orientation.signs 3 0x972072a57590))).map Grid.toRows)
private def box5620_10_gram116_run8 : Option (Grid 12) := box5620_10_gram116_run8Rows.map Grid.ofRows
private theorem box5620_10_gram116_run8_eq : (box5620_10_gram116_run0.bind (run row5620Orientation.signs 3 0x972072a57590)) = box5620_10_gram116_run8 := by decide +kernel

private theorem box5620_10_gram116_run : box5620_10_gram115_left.bind (run row5620Orientation.signs 11 0x972072a5759095a25062a29192612190609390739063) = box5620_10_gram116_run8 :=
  run_from_eq row5620Orientation.signs 8 3 0x972072a5759095a25062a29192612190609390739063 box5620_10_gram116_run0_eq (box5620_10_gram116_run8_eq)

def box5620_10_gram116 : Tree 12 := .close 11 0x972072a5759095a25062a29192612190609390739063
private theorem box5620_10_gram116_checked : box5620_10_gram116.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram115_left = true :=
  Tree.checkToFrom_close_eq box5620_10_gram116_run (by decide +kernel)

private def box5620_10_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram115_right.bind (run row5620Orientation.signs 8 0x32103297219772a5a295a291729192617590219091739031))).map Grid.toRows)
private def box5620_10_gram117_run0 : Option (Grid 12) := box5620_10_gram117_run0Rows.map Grid.ofRows
private theorem box5620_10_gram117_run0_eq : (box5620_10_gram115_right.bind (run row5620Orientation.signs 8 0x32103297219772a5a295a291729192617590219091739031)) = box5620_10_gram117_run0 := by decide +kernel

private def box5620_10_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram117_run0.bind (run row5620Orientation.signs 4 0x32103297219772a5))).map Grid.toRows)
private def box5620_10_gram117_run8 : Option (Grid 12) := box5620_10_gram117_run8Rows.map Grid.ofRows
private theorem box5620_10_gram117_run8_eq : (box5620_10_gram117_run0.bind (run row5620Orientation.signs 4 0x32103297219772a5)) = box5620_10_gram117_run8 := by decide +kernel

private theorem box5620_10_gram117_run : box5620_10_gram115_right.bind (run row5620Orientation.signs 12 0x32103297219772a5a295a291729192617590219091739031) = box5620_10_gram117_run8 :=
  run_from_eq row5620Orientation.signs 8 4 0x32103297219772a5a295a291729192617590219091739031 box5620_10_gram117_run0_eq (box5620_10_gram117_run8_eq)

def box5620_10_gram117 : Tree 12 := .close 12 0x32103297219772a5a295a291729192617590219091739031
private theorem box5620_10_gram117_checked : box5620_10_gram117.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram115_right = true :=
  Tree.checkToFrom_close_eq box5620_10_gram117_run (by decide +kernel)

def box5620_10_gram115 : Tree 12 := .split 14 0x95a2a29595a2659250626032a29192613210a1977196a17371902190 3 9 (-148663832876677) box5620_10_gram116 box5620_10_gram117
private theorem box5620_10_gram115_checked : box5620_10_gram115.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram114_left = true :=
  Tree.checkToFrom_split_eq box5620_10_gram115_run box5620_10_gram115_left_eq box5620_10_gram115_right_eq box5620_10_gram116_checked box5620_10_gram117_checked

private theorem box5620_10_gram118_run : box5620_10_gram114_right.bind (run row5620Orientation.signs 0 0x0) = box5620_10_gram114_right :=
  run_from_zero row5620Orientation.signs 0 box5620_10_gram114_right

private def box5620_10_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram114_right 0 0 3 9 (-148663832876677) false).map Grid.toRows)
private def box5620_10_gram118_left : Option (Grid 12) := box5620_10_gram118_leftRows.map Grid.ofRows
private theorem box5620_10_gram118_left_eq : splitChild? row5620Orientation.signs box5620_10_gram114_right 0 0 3 9 (-148663832876677) false = box5620_10_gram118_left := by decide +kernel

private def box5620_10_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram114_right 0 0 3 9 (-148663832876677) true).map Grid.toRows)
private def box5620_10_gram118_right : Option (Grid 12) := box5620_10_gram118_rightRows.map Grid.ofRows
private theorem box5620_10_gram118_right_eq : splitChild? row5620Orientation.signs box5620_10_gram114_right 0 0 3 9 (-148663832876677) true = box5620_10_gram118_right := by decide +kernel

private def box5620_10_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram118_left.bind (run row5620Orientation.signs 8 0xb297928698b472b4b294b984b4834283b4927492b972b2914291b981984172902190813072b8b387879674968396329692868294b98487b34283b183b973b2438062829142919841429081303210b38787b3b48380438062829140912190b38787968396819480947693907390639843439140919031))).map Grid.toRows)
private def box5620_10_gram119_run0 : Option (Grid 12) := box5620_10_gram119_run0Rows.map Grid.ofRows
private theorem box5620_10_gram119_run0_eq : (box5620_10_gram118_left.bind (run row5620Orientation.signs 8 0xb297928698b472b4b294b984b4834283b4927492b972b2914291b981984172902190813072b8b387879674968396329692868294b98487b34283b183b973b2438062829142919841429081303210b38787b3b48380438062829140912190b38787968396819480947693907390639843439140919031)) = box5620_10_gram119_run0 := by decide +kernel

private def box5620_10_gram119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram119_run0.bind (run row5620Orientation.signs 8 0xb297928698b472b4b294b984b4834283b4927492b972b2914291b981984172902190813072b8b387879674968396329692868294b98487b34283b183b973b2438062829142919841429081303210b38787b3b48380438062829140912190b387879683968194))).map Grid.toRows)
private def box5620_10_gram119_run8 : Option (Grid 12) := box5620_10_gram119_run8Rows.map Grid.ofRows
private theorem box5620_10_gram119_run8_eq : (box5620_10_gram119_run0.bind (run row5620Orientation.signs 8 0xb297928698b472b4b294b984b4834283b4927492b972b2914291b981984172902190813072b8b387879674968396329692868294b98487b34283b183b973b2438062829142919841429081303210b38787b3b48380438062829140912190b387879683968194)) = box5620_10_gram119_run8 := by decide +kernel

private def box5620_10_gram119_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram119_run8.bind (run row5620Orientation.signs 8 0xb297928698b472b4b294b984b4834283b4927492b972b2914291b981984172902190813072b8b387879674968396329692868294b98487b34283b183b973b2438062829142919841429081303210b38787b3b4838043))).map Grid.toRows)
private def box5620_10_gram119_run16 : Option (Grid 12) := box5620_10_gram119_run16Rows.map Grid.ofRows
private theorem box5620_10_gram119_run16_eq : (box5620_10_gram119_run8.bind (run row5620Orientation.signs 8 0xb297928698b472b4b294b984b4834283b4927492b972b2914291b981984172902190813072b8b387879674968396329692868294b98487b34283b183b973b2438062829142919841429081303210b38787b3b4838043)) = box5620_10_gram119_run16 := by decide +kernel

private def box5620_10_gram119_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram119_run16.bind (run row5620Orientation.signs 8 0xb297928698b472b4b294b984b4834283b4927492b972b2914291b981984172902190813072b8b387879674968396329692868294b98487b34283b183b973b243806282914291))).map Grid.toRows)
private def box5620_10_gram119_run24 : Option (Grid 12) := box5620_10_gram119_run24Rows.map Grid.ofRows
private theorem box5620_10_gram119_run24_eq : (box5620_10_gram119_run16.bind (run row5620Orientation.signs 8 0xb297928698b472b4b294b984b4834283b4927492b972b2914291b981984172902190813072b8b387879674968396329692868294b98487b34283b183b973b243806282914291)) = box5620_10_gram119_run24 := by decide +kernel

private def box5620_10_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram119_run24.bind (run row5620Orientation.signs 8 0xb297928698b472b4b294b984b4834283b4927492b972b2914291b981984172902190813072b8b387879674968396329692868294b984))).map Grid.toRows)
private def box5620_10_gram119_run32 : Option (Grid 12) := box5620_10_gram119_run32Rows.map Grid.ofRows
private theorem box5620_10_gram119_run32_eq : (box5620_10_gram119_run24.bind (run row5620Orientation.signs 8 0xb297928698b472b4b294b984b4834283b4927492b972b2914291b981984172902190813072b8b387879674968396329692868294b984)) = box5620_10_gram119_run32 := by decide +kernel

private def box5620_10_gram119_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram119_run32.bind (run row5620Orientation.signs 8 0xb297928698b472b4b294b984b4834283b4927492b972b2914291b981984172902190813072b8))).map Grid.toRows)
private def box5620_10_gram119_run40 : Option (Grid 12) := box5620_10_gram119_run40Rows.map Grid.ofRows
private theorem box5620_10_gram119_run40_eq : (box5620_10_gram119_run32.bind (run row5620Orientation.signs 8 0xb297928698b472b4b294b984b4834283b4927492b972b2914291b981984172902190813072b8)) = box5620_10_gram119_run40 := by decide +kernel

private def box5620_10_gram119_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram119_run40.bind (run row5620Orientation.signs 8 0xb297928698b472b4b294b984b4834283b4927492b972))).map Grid.toRows)
private def box5620_10_gram119_run48 : Option (Grid 12) := box5620_10_gram119_run48Rows.map Grid.ofRows
private theorem box5620_10_gram119_run48_eq : (box5620_10_gram119_run40.bind (run row5620Orientation.signs 8 0xb297928698b472b4b294b984b4834283b4927492b972)) = box5620_10_gram119_run48 := by decide +kernel

private def box5620_10_gram119_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram119_run48.bind (run row5620Orientation.signs 3 0xb297928698b4))).map Grid.toRows)
private def box5620_10_gram119_run56 : Option (Grid 12) := box5620_10_gram119_run56Rows.map Grid.ofRows
private theorem box5620_10_gram119_run56_eq : (box5620_10_gram119_run48.bind (run row5620Orientation.signs 3 0xb297928698b4)) = box5620_10_gram119_run56 := by decide +kernel

private theorem box5620_10_gram119_run : box5620_10_gram118_left.bind (run row5620Orientation.signs 59 0xb297928698b472b4b294b984b4834283b4927492b972b2914291b981984172902190813072b8b387879674968396329692868294b98487b34283b183b973b2438062829142919841429081303210b38787b3b48380438062829140912190b38787968396819480947693907390639843439140919031) = box5620_10_gram119_run56 :=
  run_from_eq row5620Orientation.signs 8 51 0xb297928698b472b4b294b984b4834283b4927492b972b2914291b981984172902190813072b8b387879674968396329692868294b98487b34283b183b973b2438062829142919841429081303210b38787b3b48380438062829140912190b38787968396819480947693907390639843439140919031 box5620_10_gram119_run0_eq (run_from_eq row5620Orientation.signs 8 43 0xb297928698b472b4b294b984b4834283b4927492b972b2914291b981984172902190813072b8b387879674968396329692868294b98487b34283b183b973b2438062829142919841429081303210b38787b3b48380438062829140912190b387879683968194 box5620_10_gram119_run8_eq (run_from_eq row5620Orientation.signs 8 35 0xb297928698b472b4b294b984b4834283b4927492b972b2914291b981984172902190813072b8b387879674968396329692868294b98487b34283b183b973b2438062829142919841429081303210b38787b3b4838043 box5620_10_gram119_run16_eq (run_from_eq row5620Orientation.signs 8 27 0xb297928698b472b4b294b984b4834283b4927492b972b2914291b981984172902190813072b8b387879674968396329692868294b98487b34283b183b973b243806282914291 box5620_10_gram119_run24_eq (run_from_eq row5620Orientation.signs 8 19 0xb297928698b472b4b294b984b4834283b4927492b972b2914291b981984172902190813072b8b387879674968396329692868294b984 box5620_10_gram119_run32_eq (run_from_eq row5620Orientation.signs 8 11 0xb297928698b472b4b294b984b4834283b4927492b972b2914291b981984172902190813072b8 box5620_10_gram119_run40_eq (run_from_eq row5620Orientation.signs 8 3 0xb297928698b472b4b294b984b4834283b4927492b972 box5620_10_gram119_run48_eq (box5620_10_gram119_run56_eq)))))))

def box5620_10_gram119 : Tree 12 := .close 59 0xb297928698b472b4b294b984b4834283b4927492b972b2914291b981984172902190813072b8b387879674968396329692868294b98487b34283b183b973b2438062829142919841429081303210b38787b3b48380438062829140912190b38787968396819480947693907390639843439140919031
private theorem box5620_10_gram119_checked : box5620_10_gram119.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram118_left = true :=
  Tree.checkToFrom_close_eq box5620_10_gram119_run (by decide +kernel)

private def box5620_10_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram118_right.bind (run row5620Orientation.signs 8 0x81628062829181949832829132108396a295819495a22130321072a5a29595a2506298326032a2912130321021303210829321303210a1737163a0632130a697a39732969063))).map Grid.toRows)
private def box5620_10_gram120_run0 : Option (Grid 12) := box5620_10_gram120_run0Rows.map Grid.ofRows
private theorem box5620_10_gram120_run0_eq : (box5620_10_gram118_right.bind (run row5620Orientation.signs 8 0x81628062829181949832829132108396a295819495a22130321072a5a29595a2506298326032a2912130321021303210829321303210a1737163a0632130a697a39732969063)) = box5620_10_gram120_run0 := by decide +kernel

private def box5620_10_gram120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram120_run0.bind (run row5620Orientation.signs 8 0x81628062829181949832829132108396a295819495a22130321072a5a29595a2506298326032a2912130321021303210829321303210))).map Grid.toRows)
private def box5620_10_gram120_run8 : Option (Grid 12) := box5620_10_gram120_run8Rows.map Grid.ofRows
private theorem box5620_10_gram120_run8_eq : (box5620_10_gram120_run0.bind (run row5620Orientation.signs 8 0x81628062829181949832829132108396a295819495a22130321072a5a29595a2506298326032a2912130321021303210829321303210)) = box5620_10_gram120_run8 := by decide +kernel

private def box5620_10_gram120_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram120_run8.bind (run row5620Orientation.signs 8 0x81628062829181949832829132108396a295819495a22130321072a5a29595a2506298326032))).map Grid.toRows)
private def box5620_10_gram120_run16 : Option (Grid 12) := box5620_10_gram120_run16Rows.map Grid.ofRows
private theorem box5620_10_gram120_run16_eq : (box5620_10_gram120_run8.bind (run row5620Orientation.signs 8 0x81628062829181949832829132108396a295819495a22130321072a5a29595a2506298326032)) = box5620_10_gram120_run16 := by decide +kernel

private def box5620_10_gram120_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram120_run16.bind (run row5620Orientation.signs 8 0x81628062829181949832829132108396a295819495a2))).map Grid.toRows)
private def box5620_10_gram120_run24 : Option (Grid 12) := box5620_10_gram120_run24Rows.map Grid.ofRows
private theorem box5620_10_gram120_run24_eq : (box5620_10_gram120_run16.bind (run row5620Orientation.signs 8 0x81628062829181949832829132108396a295819495a2)) = box5620_10_gram120_run24 := by decide +kernel

private def box5620_10_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram120_run24.bind (run row5620Orientation.signs 3 0x816280628291))).map Grid.toRows)
private def box5620_10_gram120_run32 : Option (Grid 12) := box5620_10_gram120_run32Rows.map Grid.ofRows
private theorem box5620_10_gram120_run32_eq : (box5620_10_gram120_run24.bind (run row5620Orientation.signs 3 0x816280628291)) = box5620_10_gram120_run32 := by decide +kernel

private theorem box5620_10_gram120_run : box5620_10_gram118_right.bind (run row5620Orientation.signs 35 0x81628062829181949832829132108396a295819495a22130321072a5a29595a2506298326032a2912130321021303210829321303210a1737163a0632130a697a39732969063) = box5620_10_gram120_run32 :=
  run_from_eq row5620Orientation.signs 8 27 0x81628062829181949832829132108396a295819495a22130321072a5a29595a2506298326032a2912130321021303210829321303210a1737163a0632130a697a39732969063 box5620_10_gram120_run0_eq (run_from_eq row5620Orientation.signs 8 19 0x81628062829181949832829132108396a295819495a22130321072a5a29595a2506298326032a2912130321021303210829321303210 box5620_10_gram120_run8_eq (run_from_eq row5620Orientation.signs 8 11 0x81628062829181949832829132108396a295819495a22130321072a5a29595a2506298326032 box5620_10_gram120_run16_eq (run_from_eq row5620Orientation.signs 8 3 0x81628062829181949832829132108396a295819495a2 box5620_10_gram120_run24_eq (box5620_10_gram120_run32_eq))))

private def box5620_10_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram120_run32 0 0 7 9 (-81732581130039) false).map Grid.toRows)
private def box5620_10_gram120_left : Option (Grid 12) := box5620_10_gram120_leftRows.map Grid.ofRows
private theorem box5620_10_gram120_left_eq : splitChild? row5620Orientation.signs box5620_10_gram120_run32 0 0 7 9 (-81732581130039) false = box5620_10_gram120_left := by decide +kernel

private def box5620_10_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram120_run32 0 0 7 9 (-81732581130039) true).map Grid.toRows)
private def box5620_10_gram120_right : Option (Grid 12) := box5620_10_gram120_rightRows.map Grid.ofRows
private theorem box5620_10_gram120_right_eq : splitChild? row5620Orientation.signs box5620_10_gram120_run32 0 0 7 9 (-81732581130039) true = box5620_10_gram120_right := by decide +kernel

private def box5620_10_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram120_left.bind (run row5620Orientation.signs 8 0xa297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29595a2a29595a2a29595a2a291a295a173a06395a2a697a397a297a09776937293))).map Grid.toRows)
private def box5620_10_gram121_run0 : Option (Grid 12) := box5620_10_gram121_run0Rows.map Grid.ofRows
private theorem box5620_10_gram121_run0_eq : (box5620_10_gram120_left.bind (run row5620Orientation.signs 8 0xa297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29595a2a29595a2a29595a2a291a295a173a06395a2a697a397a297a09776937293)) = box5620_10_gram121_run0 := by decide +kernel

private def box5620_10_gram121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram121_run0.bind (run row5620Orientation.signs 8 0xa297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29595a2a29595a2a29595a2a291a295a173))).map Grid.toRows)
private def box5620_10_gram121_run8 : Option (Grid 12) := box5620_10_gram121_run8Rows.map Grid.ofRows
private theorem box5620_10_gram121_run8_eq : (box5620_10_gram121_run0.bind (run row5620Orientation.signs 8 0xa297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29595a2a29595a2a29595a2a291a295a173)) = box5620_10_gram121_run8 := by decide +kernel

private def box5620_10_gram121_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram121_run8.bind (run row5620Orientation.signs 8 0xa297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a295))).map Grid.toRows)
private def box5620_10_gram121_run16 : Option (Grid 12) := box5620_10_gram121_run16Rows.map Grid.ofRows
private theorem box5620_10_gram121_run16_eq : (box5620_10_gram121_run8.bind (run row5620Orientation.signs 8 0xa297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a295)) = box5620_10_gram121_run16 := by decide +kernel

private def box5620_10_gram121_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram121_run16.bind (run row5620Orientation.signs 8 0xa297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a295))).map Grid.toRows)
private def box5620_10_gram121_run24 : Option (Grid 12) := box5620_10_gram121_run24Rows.map Grid.ofRows
private theorem box5620_10_gram121_run24_eq : (box5620_10_gram121_run16.bind (run row5620Orientation.signs 8 0xa297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a295)) = box5620_10_gram121_run24 := by decide +kernel

private def box5620_10_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram121_run24.bind (run row5620Orientation.signs 8 0xa297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590))).map Grid.toRows)
private def box5620_10_gram121_run32 : Option (Grid 12) := box5620_10_gram121_run32Rows.map Grid.ofRows
private theorem box5620_10_gram121_run32_eq : (box5620_10_gram121_run24.bind (run row5620Orientation.signs 8 0xa297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590)) = box5620_10_gram121_run32 := by decide +kernel

private def box5620_10_gram121_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram121_run32.bind (run row5620Orientation.signs 8 0xa297329772a5a29595a27590a29772a5a29595a27590a29772a5))).map Grid.toRows)
private def box5620_10_gram121_run40 : Option (Grid 12) := box5620_10_gram121_run40Rows.map Grid.ofRows
private theorem box5620_10_gram121_run40_eq : (box5620_10_gram121_run32.bind (run row5620Orientation.signs 8 0xa297329772a5a29595a27590a29772a5a29595a27590a29772a5)) = box5620_10_gram121_run40 := by decide +kernel

private def box5620_10_gram121_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram121_run40.bind (run row5620Orientation.signs 5 0xa297329772a5a29595a2))).map Grid.toRows)
private def box5620_10_gram121_run48 : Option (Grid 12) := box5620_10_gram121_run48Rows.map Grid.ofRows
private theorem box5620_10_gram121_run48_eq : (box5620_10_gram121_run40.bind (run row5620Orientation.signs 5 0xa297329772a5a29595a2)) = box5620_10_gram121_run48 := by decide +kernel

private theorem box5620_10_gram121_run : box5620_10_gram120_left.bind (run row5620Orientation.signs 53 0xa297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29595a2a29595a2a29595a2a291a295a173a06395a2a697a397a297a09776937293) = box5620_10_gram121_run48 :=
  run_from_eq row5620Orientation.signs 8 45 0xa297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29595a2a29595a2a29595a2a291a295a173a06395a2a697a397a297a09776937293 box5620_10_gram121_run0_eq (run_from_eq row5620Orientation.signs 8 37 0xa297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29595a2a29595a2a29595a2a291a295a173 box5620_10_gram121_run8_eq (run_from_eq row5620Orientation.signs 8 29 0xa297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a295 box5620_10_gram121_run16_eq (run_from_eq row5620Orientation.signs 8 21 0xa297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a295 box5620_10_gram121_run24_eq (run_from_eq row5620Orientation.signs 8 13 0xa297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590 box5620_10_gram121_run32_eq (run_from_eq row5620Orientation.signs 8 5 0xa297329772a5a29595a27590a29772a5a29595a27590a29772a5 box5620_10_gram121_run40_eq (box5620_10_gram121_run48_eq))))))

private def box5620_10_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram121_run48 0 0 1 9 (55687826738900) false).map Grid.toRows)
private def box5620_10_gram121_left : Option (Grid 12) := box5620_10_gram121_leftRows.map Grid.ofRows
private theorem box5620_10_gram121_left_eq : splitChild? row5620Orientation.signs box5620_10_gram121_run48 0 0 1 9 (55687826738900) false = box5620_10_gram121_left := by decide +kernel

private def box5620_10_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram121_run48 0 0 1 9 (55687826738900) true).map Grid.toRows)
private def box5620_10_gram121_right : Option (Grid 12) := box5620_10_gram121_rightRows.map Grid.ofRows
private theorem box5620_10_gram121_right_eq : splitChild? row5620Orientation.signs box5620_10_gram121_run48 0 0 1 9 (55687826738900) true = box5620_10_gram121_right := by decide +kernel

private def box5620_10_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram121_left.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a291926175902130321032a772a5a29595a250a2a291926175902130))).map Grid.toRows)
private def box5620_10_gram122_run0 : Option (Grid 12) := box5620_10_gram122_run0Rows.map Grid.ofRows
private theorem box5620_10_gram122_run0_eq : (box5620_10_gram121_left.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a291926175902130321032a772a5a29595a250a2a291926175902130)) = box5620_10_gram122_run0 := by decide +kernel

private def box5620_10_gram122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram122_run0.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a291926175902130321032a7))).map Grid.toRows)
private def box5620_10_gram122_run8 : Option (Grid 12) := box5620_10_gram122_run8Rows.map Grid.ofRows
private theorem box5620_10_gram122_run8_eq : (box5620_10_gram122_run0.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a291926175902130321032a7)) = box5620_10_gram122_run8 := by decide +kernel

private def box5620_10_gram122_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram122_run8.bind (run row5620Orientation.signs 2 0x72a5a295))).map Grid.toRows)
private def box5620_10_gram122_run16 : Option (Grid 12) := box5620_10_gram122_run16Rows.map Grid.ofRows
private theorem box5620_10_gram122_run16_eq : (box5620_10_gram122_run8.bind (run row5620Orientation.signs 2 0x72a5a295)) = box5620_10_gram122_run16 := by decide +kernel

private theorem box5620_10_gram122_run : box5620_10_gram121_left.bind (run row5620Orientation.signs 18 0x72a5a295729395a2a291926175902130321032a772a5a29595a250a2a291926175902130) = box5620_10_gram122_run16 :=
  run_from_eq row5620Orientation.signs 8 10 0x72a5a295729395a2a291926175902130321032a772a5a29595a250a2a291926175902130 box5620_10_gram122_run0_eq (run_from_eq row5620Orientation.signs 8 2 0x72a5a295729395a2a291926175902130321032a7 box5620_10_gram122_run8_eq (box5620_10_gram122_run16_eq))

def box5620_10_gram122 : Tree 12 := .close 18 0x72a5a295729395a2a291926175902130321032a772a5a29595a250a2a291926175902130
private theorem box5620_10_gram122_checked : box5620_10_gram122.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram121_left = true :=
  Tree.checkToFrom_close_eq box5620_10_gram122_run (by decide +kernel)

private def box5620_10_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram121_right.bind (run row5620Orientation.signs 8 0x91626132928132819841982181302130321032978396928672a5a2958194804395a2806298324391829180914091984175902130))).map Grid.toRows)
private def box5620_10_gram123_run0 : Option (Grid 12) := box5620_10_gram123_run0Rows.map Grid.ofRows
private theorem box5620_10_gram123_run0_eq : (box5620_10_gram121_right.bind (run row5620Orientation.signs 8 0x91626132928132819841982181302130321032978396928672a5a2958194804395a2806298324391829180914091984175902130)) = box5620_10_gram123_run0 := by decide +kernel

private def box5620_10_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram123_run0.bind (run row5620Orientation.signs 8 0x91626132928132819841982181302130321032978396928672a5a2958194804395a28062))).map Grid.toRows)
private def box5620_10_gram123_run8 : Option (Grid 12) := box5620_10_gram123_run8Rows.map Grid.ofRows
private theorem box5620_10_gram123_run8_eq : (box5620_10_gram123_run0.bind (run row5620Orientation.signs 8 0x91626132928132819841982181302130321032978396928672a5a2958194804395a28062)) = box5620_10_gram123_run8 := by decide +kernel

private def box5620_10_gram123_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram123_run8.bind (run row5620Orientation.signs 8 0x9162613292813281984198218130213032103297))).map Grid.toRows)
private def box5620_10_gram123_run16 : Option (Grid 12) := box5620_10_gram123_run16Rows.map Grid.ofRows
private theorem box5620_10_gram123_run16_eq : (box5620_10_gram123_run8.bind (run row5620Orientation.signs 8 0x9162613292813281984198218130213032103297)) = box5620_10_gram123_run16 := by decide +kernel

private def box5620_10_gram123_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram123_run16.bind (run row5620Orientation.signs 2 0x91626132))).map Grid.toRows)
private def box5620_10_gram123_run24 : Option (Grid 12) := box5620_10_gram123_run24Rows.map Grid.ofRows
private theorem box5620_10_gram123_run24_eq : (box5620_10_gram123_run16.bind (run row5620Orientation.signs 2 0x91626132)) = box5620_10_gram123_run24 := by decide +kernel

private theorem box5620_10_gram123_run : box5620_10_gram121_right.bind (run row5620Orientation.signs 26 0x91626132928132819841982181302130321032978396928672a5a2958194804395a2806298324391829180914091984175902130) = box5620_10_gram123_run24 :=
  run_from_eq row5620Orientation.signs 8 18 0x91626132928132819841982181302130321032978396928672a5a2958194804395a2806298324391829180914091984175902130 box5620_10_gram123_run0_eq (run_from_eq row5620Orientation.signs 8 10 0x91626132928132819841982181302130321032978396928672a5a2958194804395a28062 box5620_10_gram123_run8_eq (run_from_eq row5620Orientation.signs 8 2 0x9162613292813281984198218130213032103297 box5620_10_gram123_run16_eq (box5620_10_gram123_run24_eq)))

def box5620_10_gram123 : Tree 12 := .close 26 0x91626132928132819841982181302130321032978396928672a5a2958194804395a2806298324391829180914091984175902130
private theorem box5620_10_gram123_checked : box5620_10_gram123.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram121_right = true :=
  Tree.checkToFrom_close_eq box5620_10_gram123_run (by decide +kernel)

def box5620_10_gram121 : Tree 12 := .split 53 0xa297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29595a2a29595a2a29595a2a291a295a173a06395a2a697a397a297a09776937293 1 9 (55687826738900) box5620_10_gram122 box5620_10_gram123
private theorem box5620_10_gram121_checked : box5620_10_gram121.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram120_left = true :=
  Tree.checkToFrom_split_eq box5620_10_gram121_run box5620_10_gram121_left_eq box5620_10_gram121_right_eq box5620_10_gram122_checked box5620_10_gram123_checked

private def box5620_10_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram120_right.bind (run row5620Orientation.signs 8 0x2097928672a5a29595a2983282919841759092702130a297329772a5a295819495a290728162983282917590213032a7a29772a5a29595a27590a29772a5a29595a2a2917590a295a17395a25062a291729065a7a697a397a1976097719676939073))).map Grid.toRows)
private def box5620_10_gram124_run0 : Option (Grid 12) := box5620_10_gram124_run0Rows.map Grid.ofRows
private theorem box5620_10_gram124_run0_eq : (box5620_10_gram120_right.bind (run row5620Orientation.signs 8 0x2097928672a5a29595a2983282919841759092702130a297329772a5a295819495a290728162983282917590213032a7a29772a5a29595a27590a29772a5a29595a2a2917590a295a17395a25062a291729065a7a697a397a1976097719676939073)) = box5620_10_gram124_run0 := by decide +kernel

private def box5620_10_gram124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram124_run0.bind (run row5620Orientation.signs 8 0x2097928672a5a29595a2983282919841759092702130a297329772a5a295819495a290728162983282917590213032a7a29772a5a29595a27590a29772a5a29595a2a2917590a295a17395a25062a2917290))).map Grid.toRows)
private def box5620_10_gram124_run8 : Option (Grid 12) := box5620_10_gram124_run8Rows.map Grid.ofRows
private theorem box5620_10_gram124_run8_eq : (box5620_10_gram124_run0.bind (run row5620Orientation.signs 8 0x2097928672a5a29595a2983282919841759092702130a297329772a5a295819495a290728162983282917590213032a7a29772a5a29595a27590a29772a5a29595a2a2917590a295a17395a25062a2917290)) = box5620_10_gram124_run8 := by decide +kernel

private def box5620_10_gram124_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram124_run8.bind (run row5620Orientation.signs 8 0x2097928672a5a29595a2983282919841759092702130a297329772a5a295819495a290728162983282917590213032a7a29772a5a29595a27590a29772a5a29595a2))).map Grid.toRows)
private def box5620_10_gram124_run16 : Option (Grid 12) := box5620_10_gram124_run16Rows.map Grid.ofRows
private theorem box5620_10_gram124_run16_eq : (box5620_10_gram124_run8.bind (run row5620Orientation.signs 8 0x2097928672a5a29595a2983282919841759092702130a297329772a5a295819495a290728162983282917590213032a7a29772a5a29595a27590a29772a5a29595a2)) = box5620_10_gram124_run16 := by decide +kernel

private def box5620_10_gram124_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram124_run16.bind (run row5620Orientation.signs 8 0x2097928672a5a29595a2983282919841759092702130a297329772a5a295819495a290728162983282917590213032a7a297))).map Grid.toRows)
private def box5620_10_gram124_run24 : Option (Grid 12) := box5620_10_gram124_run24Rows.map Grid.ofRows
private theorem box5620_10_gram124_run24_eq : (box5620_10_gram124_run16.bind (run row5620Orientation.signs 8 0x2097928672a5a29595a2983282919841759092702130a297329772a5a295819495a290728162983282917590213032a7a297)) = box5620_10_gram124_run24 := by decide +kernel

private def box5620_10_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram124_run24.bind (run row5620Orientation.signs 8 0x2097928672a5a29595a2983282919841759092702130a297329772a5a295819495a2))).map Grid.toRows)
private def box5620_10_gram124_run32 : Option (Grid 12) := box5620_10_gram124_run32Rows.map Grid.ofRows
private theorem box5620_10_gram124_run32_eq : (box5620_10_gram124_run24.bind (run row5620Orientation.signs 8 0x2097928672a5a29595a2983282919841759092702130a297329772a5a295819495a2)) = box5620_10_gram124_run32 := by decide +kernel

private def box5620_10_gram124_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram124_run32.bind (run row5620Orientation.signs 8 0x2097928672a5a29595a29832829198417590))).map Grid.toRows)
private def box5620_10_gram124_run40 : Option (Grid 12) := box5620_10_gram124_run40Rows.map Grid.ofRows
private theorem box5620_10_gram124_run40_eq : (box5620_10_gram124_run32.bind (run row5620Orientation.signs 8 0x2097928672a5a29595a29832829198417590)) = box5620_10_gram124_run40 := by decide +kernel

private def box5620_10_gram124_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram124_run40.bind (run row5620Orientation.signs 1 0x2097))).map Grid.toRows)
private def box5620_10_gram124_run48 : Option (Grid 12) := box5620_10_gram124_run48Rows.map Grid.ofRows
private theorem box5620_10_gram124_run48_eq : (box5620_10_gram124_run40.bind (run row5620Orientation.signs 1 0x2097)) = box5620_10_gram124_run48 := by decide +kernel

private theorem box5620_10_gram124_run : box5620_10_gram120_right.bind (run row5620Orientation.signs 49 0x2097928672a5a29595a2983282919841759092702130a297329772a5a295819495a290728162983282917590213032a7a29772a5a29595a27590a29772a5a29595a2a2917590a295a17395a25062a291729065a7a697a397a1976097719676939073) = box5620_10_gram124_run48 :=
  run_from_eq row5620Orientation.signs 8 41 0x2097928672a5a29595a2983282919841759092702130a297329772a5a295819495a290728162983282917590213032a7a29772a5a29595a27590a29772a5a29595a2a2917590a295a17395a25062a291729065a7a697a397a1976097719676939073 box5620_10_gram124_run0_eq (run_from_eq row5620Orientation.signs 8 33 0x2097928672a5a29595a2983282919841759092702130a297329772a5a295819495a290728162983282917590213032a7a29772a5a29595a27590a29772a5a29595a2a2917590a295a17395a25062a2917290 box5620_10_gram124_run8_eq (run_from_eq row5620Orientation.signs 8 25 0x2097928672a5a29595a2983282919841759092702130a297329772a5a295819495a290728162983282917590213032a7a29772a5a29595a27590a29772a5a29595a2 box5620_10_gram124_run16_eq (run_from_eq row5620Orientation.signs 8 17 0x2097928672a5a29595a2983282919841759092702130a297329772a5a295819495a290728162983282917590213032a7a297 box5620_10_gram124_run24_eq (run_from_eq row5620Orientation.signs 8 9 0x2097928672a5a29595a2983282919841759092702130a297329772a5a295819495a2 box5620_10_gram124_run32_eq (run_from_eq row5620Orientation.signs 8 1 0x2097928672a5a29595a29832829198417590 box5620_10_gram124_run40_eq (box5620_10_gram124_run48_eq))))))

def box5620_10_gram124 : Tree 12 := .close 49 0x2097928672a5a29595a2983282919841759092702130a297329772a5a295819495a290728162983282917590213032a7a29772a5a29595a27590a29772a5a29595a2a2917590a295a17395a25062a291729065a7a697a397a1976097719676939073
private theorem box5620_10_gram124_checked : box5620_10_gram124.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram120_right = true :=
  Tree.checkToFrom_close_eq box5620_10_gram124_run (by decide +kernel)

def box5620_10_gram120 : Tree 12 := .split 35 0x81628062829181949832829132108396a295819495a22130321072a5a29595a2506298326032a2912130321021303210829321303210a1737163a0632130a697a39732969063 7 9 (-81732581130039) box5620_10_gram121 box5620_10_gram124
private theorem box5620_10_gram120_checked : box5620_10_gram120.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram118_right = true :=
  Tree.checkToFrom_split_eq box5620_10_gram120_run box5620_10_gram120_left_eq box5620_10_gram120_right_eq box5620_10_gram121_checked box5620_10_gram124_checked

def box5620_10_gram118 : Tree 12 := .split 0 0x0 3 9 (-148663832876677) box5620_10_gram119 box5620_10_gram120
private theorem box5620_10_gram118_checked : box5620_10_gram118.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram114_right = true :=
  Tree.checkToFrom_split_eq box5620_10_gram118_run box5620_10_gram118_left_eq box5620_10_gram118_right_eq box5620_10_gram119_checked box5620_10_gram120_checked

def box5620_10_gram114 : Tree 12 := .split 3 0xa39776939073 1 9 (45260457447350) box5620_10_gram115 box5620_10_gram118
private theorem box5620_10_gram114_checked : box5620_10_gram114.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram104_right = true :=
  Tree.checkToFrom_split_eq box5620_10_gram114_run box5620_10_gram114_left_eq box5620_10_gram114_right_eq box5620_10_gram115_checked box5620_10_gram118_checked

def box5620_10_gram104 : Tree 12 := .split 1 0x9063 7 9 (-93197953583197) box5620_10_gram105 box5620_10_gram114
private theorem box5620_10_gram104_checked : box5620_10_gram104.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram94_right = true :=
  Tree.checkToFrom_split_eq box5620_10_gram104_run box5620_10_gram104_left_eq box5620_10_gram104_right_eq box5620_10_gram105_checked box5620_10_gram114_checked

def box5620_10_gram94 : Tree 12 := .split 0 0x0 3 9 (-168393114622709) box5620_10_gram95 box5620_10_gram104
private theorem box5620_10_gram94_checked : box5620_10_gram94.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram93_left = true :=
  Tree.checkToFrom_split_eq box5620_10_gram94_run box5620_10_gram94_left_eq box5620_10_gram94_right_eq box5620_10_gram95_checked box5620_10_gram104_checked

private def box5620_10_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram93_right.bind (run row5620Orientation.signs 8 0x321032969286218681949384438182619841982181302130321083969286218680628291984180318130806282918031839681949321))).map Grid.toRows)
private def box5620_10_gram125_run0 : Option (Grid 12) := box5620_10_gram125_run0Rows.map Grid.ofRows
private theorem box5620_10_gram125_run0_eq : (box5620_10_gram93_right.bind (run row5620Orientation.signs 8 0x321032969286218681949384438182619841982181302130321083969286218680628291984180318130806282918031839681949321)) = box5620_10_gram125_run0 := by decide +kernel

private def box5620_10_gram125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram125_run0.bind (run row5620Orientation.signs 8 0x3210329692862186819493844381826198419821813021303210839692862186806282919841))).map Grid.toRows)
private def box5620_10_gram125_run8 : Option (Grid 12) := box5620_10_gram125_run8Rows.map Grid.ofRows
private theorem box5620_10_gram125_run8_eq : (box5620_10_gram125_run0.bind (run row5620Orientation.signs 8 0x3210329692862186819493844381826198419821813021303210839692862186806282919841)) = box5620_10_gram125_run8 := by decide +kernel

private def box5620_10_gram125_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram125_run8.bind (run row5620Orientation.signs 8 0x32103296928621868194938443818261984198218130))).map Grid.toRows)
private def box5620_10_gram125_run16 : Option (Grid 12) := box5620_10_gram125_run16Rows.map Grid.ofRows
private theorem box5620_10_gram125_run16_eq : (box5620_10_gram125_run8.bind (run row5620Orientation.signs 8 0x32103296928621868194938443818261984198218130)) = box5620_10_gram125_run16 := by decide +kernel

private def box5620_10_gram125_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram125_run16.bind (run row5620Orientation.signs 3 0x321032969286))).map Grid.toRows)
private def box5620_10_gram125_run24 : Option (Grid 12) := box5620_10_gram125_run24Rows.map Grid.ofRows
private theorem box5620_10_gram125_run24_eq : (box5620_10_gram125_run16.bind (run row5620Orientation.signs 3 0x321032969286)) = box5620_10_gram125_run24 := by decide +kernel

private theorem box5620_10_gram125_run : box5620_10_gram93_right.bind (run row5620Orientation.signs 27 0x321032969286218681949384438182619841982181302130321083969286218680628291984180318130806282918031839681949321) = box5620_10_gram125_run24 :=
  run_from_eq row5620Orientation.signs 8 19 0x321032969286218681949384438182619841982181302130321083969286218680628291984180318130806282918031839681949321 box5620_10_gram125_run0_eq (run_from_eq row5620Orientation.signs 8 11 0x3210329692862186819493844381826198419821813021303210839692862186806282919841 box5620_10_gram125_run8_eq (run_from_eq row5620Orientation.signs 8 3 0x32103296928621868194938443818261984198218130 box5620_10_gram125_run16_eq (box5620_10_gram125_run24_eq)))

def box5620_10_gram125 : Tree 12 := .close 27 0x321032969286218681949384438182619841982181302130321083969286218680628291984180318130806282918031839681949321
private theorem box5620_10_gram125_checked : box5620_10_gram125.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram93_right = true :=
  Tree.checkToFrom_close_eq box5620_10_gram125_run (by decide +kernel)

def box5620_10_gram93 : Tree 12 := .split 0 0x0 1 9 (66115196030450) box5620_10_gram94 box5620_10_gram125
theorem box5620_10_gram93_checked : box5620_10_gram93.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram92_left = true :=
  Tree.checkToFrom_split_eq box5620_10_gram93_run box5620_10_gram93_left_eq box5620_10_gram93_right_eq box5620_10_gram94_checked box5620_10_gram125_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
