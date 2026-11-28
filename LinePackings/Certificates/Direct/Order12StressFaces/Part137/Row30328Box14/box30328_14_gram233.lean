module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.Bounds

/-! # Gram checks for row 30328 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_14_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram232_left.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_14_gram233_run0 : Option (Grid 12) := box30328_14_gram233_run0Rows.map Grid.ofRows
private theorem box30328_14_gram233_run0_eq : (box30328_14_gram232_left.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_14_gram233_run0 := by decide +kernel

private theorem box30328_14_gram233_run : box30328_14_gram232_left.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_14_gram233_run0 :=
  box30328_14_gram233_run0_eq

private def box30328_14_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram233_run0 0 0 0 5 (183382146069542) false).map Grid.toRows)
private def box30328_14_gram233_left : Option (Grid 12) := box30328_14_gram233_leftRows.map Grid.ofRows
private theorem box30328_14_gram233_left_eq : splitChild? row30328Orientation.signs box30328_14_gram233_run0 0 0 0 5 (183382146069542) false = box30328_14_gram233_left := by decide +kernel

private def box30328_14_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram233_run0 0 0 0 5 (183382146069542) true).map Grid.toRows)
private def box30328_14_gram233_right : Option (Grid 12) := box30328_14_gram233_rightRows.map Grid.ofRows
private theorem box30328_14_gram233_right_eq : splitChild? row30328Orientation.signs box30328_14_gram233_run0 0 0 0 5 (183382146069542) true = box30328_14_gram233_right := by decide +kernel

private def box30328_14_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram233_left.bind (run row30328Orientation.signs 2 0x61202150))).map Grid.toRows)
private def box30328_14_gram234_run0 : Option (Grid 12) := box30328_14_gram234_run0Rows.map Grid.ofRows
private theorem box30328_14_gram234_run0_eq : (box30328_14_gram233_left.bind (run row30328Orientation.signs 2 0x61202150)) = box30328_14_gram234_run0 := by decide +kernel

private theorem box30328_14_gram234_run : box30328_14_gram233_left.bind (run row30328Orientation.signs 2 0x61202150) = box30328_14_gram234_run0 :=
  box30328_14_gram234_run0_eq

private def box30328_14_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram234_run0 0 0 0 7 (90676120585678) false).map Grid.toRows)
private def box30328_14_gram234_left : Option (Grid 12) := box30328_14_gram234_leftRows.map Grid.ofRows
private theorem box30328_14_gram234_left_eq : splitChild? row30328Orientation.signs box30328_14_gram234_run0 0 0 0 7 (90676120585678) false = box30328_14_gram234_left := by decide +kernel

private def box30328_14_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram234_run0 0 0 0 7 (90676120585678) true).map Grid.toRows)
private def box30328_14_gram234_right : Option (Grid 12) := box30328_14_gram234_rightRows.map Grid.ofRows
private theorem box30328_14_gram234_right_eq : splitChild? row30328Orientation.signs box30328_14_gram234_run0 0 0 0 7 (90676120585678) true = box30328_14_gram234_right := by decide +kernel

private theorem box30328_14_gram235_run : box30328_14_gram234_left.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram234_left :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram234_left

private def box30328_14_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram234_left 0 0 5 7 (-184730199710416) false).map Grid.toRows)
private def box30328_14_gram235_left : Option (Grid 12) := box30328_14_gram235_leftRows.map Grid.ofRows
private theorem box30328_14_gram235_left_eq : splitChild? row30328Orientation.signs box30328_14_gram234_left 0 0 5 7 (-184730199710416) false = box30328_14_gram235_left := by decide +kernel

private def box30328_14_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram234_left 0 0 5 7 (-184730199710416) true).map Grid.toRows)
private def box30328_14_gram235_right : Option (Grid 12) := box30328_14_gram235_rightRows.map Grid.ofRows
private theorem box30328_14_gram235_right_eq : splitChild? row30328Orientation.signs box30328_14_gram234_left 0 0 5 7 (-184730199710416) true = box30328_14_gram235_right := by decide +kernel

private def box30328_14_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram235_left.bind (run row30328Orientation.signs 21 0x637272b5a0b571a5b0a5a172b052b271a051a1b0327072b5a0b571a5b0a5ba75a172b052b27172507150))).map Grid.toRows)
private def box30328_14_gram236_run0 : Option (Grid 12) := box30328_14_gram236_run0Rows.map Grid.ofRows
private theorem box30328_14_gram236_run0_eq : (box30328_14_gram235_left.bind (run row30328Orientation.signs 21 0x637272b5a0b571a5b0a5a172b052b271a051a1b0327072b5a0b571a5b0a5ba75a172b052b27172507150)) = box30328_14_gram236_run0 := by decide +kernel

private theorem box30328_14_gram236_run : box30328_14_gram235_left.bind (run row30328Orientation.signs 21 0x637272b5a0b571a5b0a5a172b052b271a051a1b0327072b5a0b571a5b0a5ba75a172b052b27172507150) = box30328_14_gram236_run0 :=
  box30328_14_gram236_run0_eq

private def box30328_14_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram236_run0 0 0 0 5 (171793892884059) false).map Grid.toRows)
private def box30328_14_gram236_left : Option (Grid 12) := box30328_14_gram236_leftRows.map Grid.ofRows
private theorem box30328_14_gram236_left_eq : splitChild? row30328Orientation.signs box30328_14_gram236_run0 0 0 0 5 (171793892884059) false = box30328_14_gram236_left := by decide +kernel

private def box30328_14_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram236_run0 0 0 0 5 (171793892884059) true).map Grid.toRows)
private def box30328_14_gram236_right : Option (Grid 12) := box30328_14_gram236_rightRows.map Grid.ofRows
private theorem box30328_14_gram236_right_eq : splitChild? row30328Orientation.signs box30328_14_gram236_run0 0 0 0 5 (171793892884059) true = box30328_14_gram236_right := by decide +kernel

private def box30328_14_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram236_left.bind (run row30328Orientation.signs 32 0x6187718681949872867291728172617287508730805282b692a68653825363b886738073875365b297a2a672531061a963b892a6a2b572b563703170312086baa853a6b0b2a032a053b7a2b5a672a372b2a032a0b37071a5b0a5a37291726072b052a051ba21a1b0b2a032a0a2b572b5a0b5b1a597a2a372b052a051ba21a1b0b2a082a032a092a6a2b572b5a0b5b1a5b0a5a853a372b052a051ba21a6b0a1b0b2a032a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b3a0b2a0a3708230a8b7a0b5b0a5807387536072b052b271a051ba21a1b05370725071502150))).map Grid.toRows)
private def box30328_14_gram237_run0 : Option (Grid 12) := box30328_14_gram237_run0Rows.map Grid.ofRows
private theorem box30328_14_gram237_run0_eq : (box30328_14_gram236_left.bind (run row30328Orientation.signs 32 0x6187718681949872867291728172617287508730805282b692a68653825363b886738073875365b297a2a672531061a963b892a6a2b572b563703170312086baa853a6b0b2a032a053b7a2b5a672a372b2a032a0b37071a5b0a5a37291726072b052a051ba21a1b0b2a032a0a2b572b5a0b5b1a597a2a372b052a051ba21a1b0b2a082a032a092a6a2b572b5a0b5b1a5b0a5a853a372b052a051ba21a6b0a1b0b2a032a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b3a0b2a0a3708230a8b7a0b5b0a5807387536072b052b271a051ba21a1b05370725071502150)) = box30328_14_gram237_run0 := by decide +kernel

private def box30328_14_gram237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram237_run0.bind (run row30328Orientation.signs 32 0x6187718681949872867291728172617287508730805282b692a68653825363b886738073875365b297a2a672531061a963b892a6a2b572b563703170312086baa853a6b0b2a032a053b7a2b5a672a372b2a032a0b37071a5b0a5a37291726072b052a051ba21a1b0b2a032a0a2b572b5a0b5b1a597a2a372b052a051ba21a1b0b2a082a032a092a6a2b572b5a0b5b1a5b0a5a853a372b052a051))).map Grid.toRows)
private def box30328_14_gram237_run32 : Option (Grid 12) := box30328_14_gram237_run32Rows.map Grid.ofRows
private theorem box30328_14_gram237_run32_eq : (box30328_14_gram237_run0.bind (run row30328Orientation.signs 32 0x6187718681949872867291728172617287508730805282b692a68653825363b886738073875365b297a2a672531061a963b892a6a2b572b563703170312086baa853a6b0b2a032a053b7a2b5a672a372b2a032a0b37071a5b0a5a37291726072b052a051ba21a1b0b2a032a0a2b572b5a0b5b1a597a2a372b052a051ba21a1b0b2a082a032a092a6a2b572b5a0b5b1a5b0a5a853a372b052a051)) = box30328_14_gram237_run32 := by decide +kernel

private def box30328_14_gram237_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram237_run32.bind (run row30328Orientation.signs 32 0x6187718681949872867291728172617287508730805282b692a68653825363b886738073875365b297a2a672531061a963b892a6a2b572b563703170312086baa853a6b0b2a032a053b7a2b5a672a372b2a032a0b37071a5b0a5))).map Grid.toRows)
private def box30328_14_gram237_run64 : Option (Grid 12) := box30328_14_gram237_run64Rows.map Grid.ofRows
private theorem box30328_14_gram237_run64_eq : (box30328_14_gram237_run32.bind (run row30328Orientation.signs 32 0x6187718681949872867291728172617287508730805282b692a68653825363b886738073875365b297a2a672531061a963b892a6a2b572b563703170312086baa853a6b0b2a032a053b7a2b5a672a372b2a032a0b37071a5b0a5)) = box30328_14_gram237_run64 := by decide +kernel

private def box30328_14_gram237_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram237_run64.bind (run row30328Orientation.signs 13 0x6187718681949872867291728172617287508730805282b692a6))).map Grid.toRows)
private def box30328_14_gram237_run96 : Option (Grid 12) := box30328_14_gram237_run96Rows.map Grid.ofRows
private theorem box30328_14_gram237_run96_eq : (box30328_14_gram237_run64.bind (run row30328Orientation.signs 13 0x6187718681949872867291728172617287508730805282b692a6)) = box30328_14_gram237_run96 := by decide +kernel

private theorem box30328_14_gram237_run : box30328_14_gram236_left.bind (run row30328Orientation.signs 109 0x6187718681949872867291728172617287508730805282b692a68653825363b886738073875365b297a2a672531061a963b892a6a2b572b563703170312086baa853a6b0b2a032a053b7a2b5a672a372b2a032a0b37071a5b0a5a37291726072b052a051ba21a1b0b2a032a0a2b572b5a0b5b1a597a2a372b052a051ba21a1b0b2a082a032a092a6a2b572b5a0b5b1a5b0a5a853a372b052a051ba21a6b0a1b0b2a032a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b3a0b2a0a3708230a8b7a0b5b0a5807387536072b052b271a051ba21a1b05370725071502150) = box30328_14_gram237_run96 :=
  run_from_eq row30328Orientation.signs 32 77 0x6187718681949872867291728172617287508730805282b692a68653825363b886738073875365b297a2a672531061a963b892a6a2b572b563703170312086baa853a6b0b2a032a053b7a2b5a672a372b2a032a0b37071a5b0a5a37291726072b052a051ba21a1b0b2a032a0a2b572b5a0b5b1a597a2a372b052a051ba21a1b0b2a082a032a092a6a2b572b5a0b5b1a5b0a5a853a372b052a051ba21a6b0a1b0b2a032a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b3a0b2a0a3708230a8b7a0b5b0a5807387536072b052b271a051ba21a1b05370725071502150 box30328_14_gram237_run0_eq (run_from_eq row30328Orientation.signs 32 45 0x6187718681949872867291728172617287508730805282b692a68653825363b886738073875365b297a2a672531061a963b892a6a2b572b563703170312086baa853a6b0b2a032a053b7a2b5a672a372b2a032a0b37071a5b0a5a37291726072b052a051ba21a1b0b2a032a0a2b572b5a0b5b1a597a2a372b052a051ba21a1b0b2a082a032a092a6a2b572b5a0b5b1a5b0a5a853a372b052a051 box30328_14_gram237_run32_eq (run_from_eq row30328Orientation.signs 32 13 0x6187718681949872867291728172617287508730805282b692a68653825363b886738073875365b297a2a672531061a963b892a6a2b572b563703170312086baa853a6b0b2a032a053b7a2b5a672a372b2a032a0b37071a5b0a5 box30328_14_gram237_run64_eq (box30328_14_gram237_run96_eq)))

def box30328_14_gram237 : Tree 12 := .close 109 0x6187718681949872867291728172617287508730805282b692a68653825363b886738073875365b297a2a672531061a963b892a6a2b572b563703170312086baa853a6b0b2a032a053b7a2b5a672a372b2a032a0b37071a5b0a5a37291726072b052a051ba21a1b0b2a032a0a2b572b5a0b5b1a597a2a372b052a051ba21a1b0b2a082a032a092a6a2b572b5a0b5b1a5b0a5a853a372b052a051ba21a6b0a1b0b2a032a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b3a0b2a0a3708230a8b7a0b5b0a5807387536072b052b271a051ba21a1b05370725071502150
private theorem box30328_14_gram237_checked : box30328_14_gram237.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram236_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram237_run (by decide +kernel)

private def box30328_14_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram236_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_14_gram238_run0 : Option (Grid 12) := box30328_14_gram238_run0Rows.map Grid.ofRows
private theorem box30328_14_gram238_run0_eq : (box30328_14_gram236_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_14_gram238_run0 := by decide +kernel

private theorem box30328_14_gram238_run : box30328_14_gram236_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_14_gram238_run0 :=
  box30328_14_gram238_run0_eq

def box30328_14_gram238 : Tree 12 := .close 1 0x7150
private theorem box30328_14_gram238_checked : box30328_14_gram238.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram236_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram238_run (by decide +kernel)

def box30328_14_gram236 : Tree 12 := .split 21 0x637272b5a0b571a5b0a5a172b052b271a051a1b0327072b5a0b571a5b0a5ba75a172b052b27172507150 0 5 (171793892884059) box30328_14_gram237 box30328_14_gram238
private theorem box30328_14_gram236_checked : box30328_14_gram236.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram235_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram236_run box30328_14_gram236_left_eq box30328_14_gram236_right_eq box30328_14_gram237_checked box30328_14_gram238_checked

private def box30328_14_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram235_right.bind (run row30328Orientation.signs 32 0xa072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a072b571a56372a072b052b071a051a1b071b0b2a072a0327072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_14_gram239_run0 : Option (Grid 12) := box30328_14_gram239_run0Rows.map Grid.ofRows
private theorem box30328_14_gram239_run0_eq : (box30328_14_gram235_right.bind (run row30328Orientation.signs 32 0xa072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a072b571a56372a072b052b071a051a1b071b0b2a072a0327072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_14_gram239_run0 := by decide +kernel

private def box30328_14_gram239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram239_run0.bind (run row30328Orientation.signs 17 0xa072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a072b5))).map Grid.toRows)
private def box30328_14_gram239_run32 : Option (Grid 12) := box30328_14_gram239_run32Rows.map Grid.ofRows
private theorem box30328_14_gram239_run32_eq : (box30328_14_gram239_run0.bind (run row30328Orientation.signs 17 0xa072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a072b5)) = box30328_14_gram239_run32 := by decide +kernel

private theorem box30328_14_gram239_run : box30328_14_gram235_right.bind (run row30328Orientation.signs 49 0xa072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a072b571a56372a072b052b071a051a1b071b0b2a072a0327072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_14_gram239_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0xa072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a072b571a56372a072b052b071a051a1b071b0b2a072a0327072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 box30328_14_gram239_run0_eq (box30328_14_gram239_run32_eq)

private def box30328_14_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram239_run32 0 0 0 5 (171793892884059) false).map Grid.toRows)
private def box30328_14_gram239_left : Option (Grid 12) := box30328_14_gram239_leftRows.map Grid.ofRows
private theorem box30328_14_gram239_left_eq : splitChild? row30328Orientation.signs box30328_14_gram239_run32 0 0 0 5 (171793892884059) false = box30328_14_gram239_left := by decide +kernel

private def box30328_14_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram239_run32 0 0 0 5 (171793892884059) true).map Grid.toRows)
private def box30328_14_gram239_right : Option (Grid 12) := box30328_14_gram239_rightRows.map Grid.ofRows
private theorem box30328_14_gram239_right_eq : splitChild? row30328Orientation.signs box30328_14_gram239_run32 0 0 0 5 (171793892884059) true = box30328_14_gram239_right := by decide +kernel

private def box30328_14_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram239_left.bind (run row30328Orientation.signs 32 0x708676856085876565837083807386535382637260728762805287328532653272a032a063b882b68653a2538253a372a072a05165b065a072a032a0637063b853b7867382738753a372a172a0726072b052b271b071a051a6b071b072a032a0b3706370531063b8a372a172a0726072b05286b1b271b071a05171b0b3a072a032a03170a372a17261723172a072b052b271b071a051ba21a1b071b072a032a0a372a072b052a051a1b0b2a072a032702150))).map Grid.toRows)
private def box30328_14_gram240_run0 : Option (Grid 12) := box30328_14_gram240_run0Rows.map Grid.ofRows
private theorem box30328_14_gram240_run0_eq : (box30328_14_gram239_left.bind (run row30328Orientation.signs 32 0x708676856085876565837083807386535382637260728762805287328532653272a032a063b882b68653a2538253a372a072a05165b065a072a032a0637063b853b7867382738753a372a172a0726072b052b271b071a051a6b071b072a032a0b3706370531063b8a372a172a0726072b05286b1b271b071a05171b0b3a072a032a03170a372a17261723172a072b052b271b071a051ba21a1b071b072a032a0a372a072b052a051a1b0b2a072a032702150)) = box30328_14_gram240_run0 := by decide +kernel

private def box30328_14_gram240_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram240_run0.bind (run row30328Orientation.signs 32 0x708676856085876565837083807386535382637260728762805287328532653272a032a063b882b68653a2538253a372a072a05165b065a072a032a0637063b853b7867382738753a372a172a0726072b052b271b071a051a6b071b072a032a0b3706370531063b8a372a172a0726072b052))).map Grid.toRows)
private def box30328_14_gram240_run32 : Option (Grid 12) := box30328_14_gram240_run32Rows.map Grid.ofRows
private theorem box30328_14_gram240_run32_eq : (box30328_14_gram240_run0.bind (run row30328Orientation.signs 32 0x708676856085876565837083807386535382637260728762805287328532653272a032a063b882b68653a2538253a372a072a05165b065a072a032a0637063b853b7867382738753a372a172a0726072b052b271b071a051a6b071b072a032a0b3706370531063b8a372a172a0726072b052)) = box30328_14_gram240_run32 := by decide +kernel

private def box30328_14_gram240_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram240_run32.bind (run row30328Orientation.signs 25 0x708676856085876565837083807386535382637260728762805287328532653272a032a063b882b68653a2538253a372a072))).map Grid.toRows)
private def box30328_14_gram240_run64 : Option (Grid 12) := box30328_14_gram240_run64Rows.map Grid.ofRows
private theorem box30328_14_gram240_run64_eq : (box30328_14_gram240_run32.bind (run row30328Orientation.signs 25 0x708676856085876565837083807386535382637260728762805287328532653272a032a063b882b68653a2538253a372a072)) = box30328_14_gram240_run64 := by decide +kernel

private theorem box30328_14_gram240_run : box30328_14_gram239_left.bind (run row30328Orientation.signs 89 0x708676856085876565837083807386535382637260728762805287328532653272a032a063b882b68653a2538253a372a072a05165b065a072a032a0637063b853b7867382738753a372a172a0726072b052b271b071a051a6b071b072a032a0b3706370531063b8a372a172a0726072b05286b1b271b071a05171b0b3a072a032a03170a372a17261723172a072b052b271b071a051ba21a1b071b072a032a0a372a072b052a051a1b0b2a072a032702150) = box30328_14_gram240_run64 :=
  run_from_eq row30328Orientation.signs 32 57 0x708676856085876565837083807386535382637260728762805287328532653272a032a063b882b68653a2538253a372a072a05165b065a072a032a0637063b853b7867382738753a372a172a0726072b052b271b071a051a6b071b072a032a0b3706370531063b8a372a172a0726072b05286b1b271b071a05171b0b3a072a032a03170a372a17261723172a072b052b271b071a051ba21a1b071b072a032a0a372a072b052a051a1b0b2a072a032702150 box30328_14_gram240_run0_eq (run_from_eq row30328Orientation.signs 32 25 0x708676856085876565837083807386535382637260728762805287328532653272a032a063b882b68653a2538253a372a072a05165b065a072a032a0637063b853b7867382738753a372a172a0726072b052b271b071a051a6b071b072a032a0b3706370531063b8a372a172a0726072b052 box30328_14_gram240_run32_eq (box30328_14_gram240_run64_eq))

def box30328_14_gram240 : Tree 12 := .close 89 0x708676856085876565837083807386535382637260728762805287328532653272a032a063b882b68653a2538253a372a072a05165b065a072a032a0637063b853b7867382738753a372a172a0726072b052b271b071a051a6b071b072a032a0b3706370531063b8a372a172a0726072b05286b1b271b071a05171b0b3a072a032a03170a372a17261723172a072b052b271b071a051ba21a1b071b072a032a0a372a072b052a051a1b0b2a072a032702150
private theorem box30328_14_gram240_checked : box30328_14_gram240.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram239_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram240_run (by decide +kernel)

private def box30328_14_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram239_right.bind (run row30328Orientation.signs 32 0x61a99184987291728172873282b68653825397a263b853b786738273875332a0b37063706520b310531063b83170b310a372317271b072a032a092a6a2b5a0b5b1a5b0a5a372b05286b1a051ba21a6b0a1b0b2a072a032a0a2b5a0b5b1a5b0a5a37261726072b052b2a072a032a0a051ba21a1b0a2b5a0b5b1a5b0a5a372b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5b0a5a672a372b052a051ba21a1b0b2a072a03270a0b5b0a5b052b271a051a1b072a02150))).map Grid.toRows)
private def box30328_14_gram241_run0 : Option (Grid 12) := box30328_14_gram241_run0Rows.map Grid.ofRows
private theorem box30328_14_gram241_run0_eq : (box30328_14_gram239_right.bind (run row30328Orientation.signs 32 0x61a99184987291728172873282b68653825397a263b853b786738273875332a0b37063706520b310531063b83170b310a372317271b072a032a092a6a2b5a0b5b1a5b0a5a372b05286b1a051ba21a6b0a1b0b2a072a032a0a2b5a0b5b1a5b0a5a37261726072b052b2a072a032a0a051ba21a1b0a2b5a0b5b1a5b0a5a372b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5b0a5a672a372b052a051ba21a1b0b2a072a03270a0b5b0a5b052b271a051a1b072a02150)) = box30328_14_gram241_run0 := by decide +kernel

private def box30328_14_gram241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram241_run0.bind (run row30328Orientation.signs 32 0x61a99184987291728172873282b68653825397a263b853b786738273875332a0b37063706520b310531063b83170b310a372317271b072a032a092a6a2b5a0b5b1a5b0a5a372b05286b1a051ba21a6b0a1b0b2a072a032a0a2b5a0b5b1a5b0a5a37261726072b052b2a072a032a0a051ba21a1b0a2b5))).map Grid.toRows)
private def box30328_14_gram241_run32 : Option (Grid 12) := box30328_14_gram241_run32Rows.map Grid.ofRows
private theorem box30328_14_gram241_run32_eq : (box30328_14_gram241_run0.bind (run row30328Orientation.signs 32 0x61a99184987291728172873282b68653825397a263b853b786738273875332a0b37063706520b310531063b83170b310a372317271b072a032a092a6a2b5a0b5b1a5b0a5a372b05286b1a051ba21a6b0a1b0b2a072a032a0a2b5a0b5b1a5b0a5a37261726072b052b2a072a032a0a051ba21a1b0a2b5)) = box30328_14_gram241_run32 := by decide +kernel

private def box30328_14_gram241_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram241_run32.bind (run row30328Orientation.signs 27 0x61a99184987291728172873282b68653825397a263b853b786738273875332a0b37063706520b310531063b83170b310a372317271b0))).map Grid.toRows)
private def box30328_14_gram241_run64 : Option (Grid 12) := box30328_14_gram241_run64Rows.map Grid.ofRows
private theorem box30328_14_gram241_run64_eq : (box30328_14_gram241_run32.bind (run row30328Orientation.signs 27 0x61a99184987291728172873282b68653825397a263b853b786738273875332a0b37063706520b310531063b83170b310a372317271b0)) = box30328_14_gram241_run64 := by decide +kernel

private theorem box30328_14_gram241_run : box30328_14_gram239_right.bind (run row30328Orientation.signs 91 0x61a99184987291728172873282b68653825397a263b853b786738273875332a0b37063706520b310531063b83170b310a372317271b072a032a092a6a2b5a0b5b1a5b0a5a372b05286b1a051ba21a6b0a1b0b2a072a032a0a2b5a0b5b1a5b0a5a37261726072b052b2a072a032a0a051ba21a1b0a2b5a0b5b1a5b0a5a372b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5b0a5a672a372b052a051ba21a1b0b2a072a03270a0b5b0a5b052b271a051a1b072a02150) = box30328_14_gram241_run64 :=
  run_from_eq row30328Orientation.signs 32 59 0x61a99184987291728172873282b68653825397a263b853b786738273875332a0b37063706520b310531063b83170b310a372317271b072a032a092a6a2b5a0b5b1a5b0a5a372b05286b1a051ba21a6b0a1b0b2a072a032a0a2b5a0b5b1a5b0a5a37261726072b052b2a072a032a0a051ba21a1b0a2b5a0b5b1a5b0a5a372b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5b0a5a672a372b052a051ba21a1b0b2a072a03270a0b5b0a5b052b271a051a1b072a02150 box30328_14_gram241_run0_eq (run_from_eq row30328Orientation.signs 32 27 0x61a99184987291728172873282b68653825397a263b853b786738273875332a0b37063706520b310531063b83170b310a372317271b072a032a092a6a2b5a0b5b1a5b0a5a372b05286b1a051ba21a6b0a1b0b2a072a032a0a2b5a0b5b1a5b0a5a37261726072b052b2a072a032a0a051ba21a1b0a2b5 box30328_14_gram241_run32_eq (box30328_14_gram241_run64_eq))

def box30328_14_gram241 : Tree 12 := .close 91 0x61a99184987291728172873282b68653825397a263b853b786738273875332a0b37063706520b310531063b83170b310a372317271b072a032a092a6a2b5a0b5b1a5b0a5a372b05286b1a051ba21a6b0a1b0b2a072a032a0a2b5a0b5b1a5b0a5a37261726072b052b2a072a032a0a051ba21a1b0a2b5a0b5b1a5b0a5a372b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5b0a5a672a372b052a051ba21a1b0b2a072a03270a0b5b0a5b052b271a051a1b072a02150
private theorem box30328_14_gram241_checked : box30328_14_gram241.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram239_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram241_run (by decide +kernel)

def box30328_14_gram239 : Tree 12 := .split 49 0xa072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a072b571a56372a072b052b071a051a1b071b0b2a072a0327072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (171793892884059) box30328_14_gram240 box30328_14_gram241
private theorem box30328_14_gram239_checked : box30328_14_gram239.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram235_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram239_run box30328_14_gram239_left_eq box30328_14_gram239_right_eq box30328_14_gram240_checked box30328_14_gram241_checked

def box30328_14_gram235 : Tree 12 := .split 0 0x0 5 7 (-184730199710416) box30328_14_gram236 box30328_14_gram239
private theorem box30328_14_gram235_checked : box30328_14_gram235.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram234_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram235_run box30328_14_gram235_left_eq box30328_14_gram235_right_eq box30328_14_gram236_checked box30328_14_gram239_checked

private theorem box30328_14_gram242_run : box30328_14_gram234_right.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram234_right :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram234_right

private def box30328_14_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram234_right 0 0 5 7 (-184730199710416) false).map Grid.toRows)
private def box30328_14_gram242_left : Option (Grid 12) := box30328_14_gram242_leftRows.map Grid.ofRows
private theorem box30328_14_gram242_left_eq : splitChild? row30328Orientation.signs box30328_14_gram234_right 0 0 5 7 (-184730199710416) false = box30328_14_gram242_left := by decide +kernel

private def box30328_14_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram234_right 0 0 5 7 (-184730199710416) true).map Grid.toRows)
private def box30328_14_gram242_right : Option (Grid 12) := box30328_14_gram242_rightRows.map Grid.ofRows
private theorem box30328_14_gram242_right_eq : splitChild? row30328Orientation.signs box30328_14_gram234_right 0 0 5 7 (-184730199710416) true = box30328_14_gram242_right := by decide +kernel

private def box30328_14_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram242_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_14_gram243_run0 : Option (Grid 12) := box30328_14_gram243_run0Rows.map Grid.ofRows
private theorem box30328_14_gram243_run0_eq : (box30328_14_gram242_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_14_gram243_run0 := by decide +kernel

private theorem box30328_14_gram243_run : box30328_14_gram242_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_14_gram243_run0 :=
  box30328_14_gram243_run0_eq

def box30328_14_gram243 : Tree 12 := .close 1 0x7150
private theorem box30328_14_gram243_checked : box30328_14_gram243.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram242_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram243_run (by decide +kernel)

private def box30328_14_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram242_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_14_gram244_run0 : Option (Grid 12) := box30328_14_gram244_run0Rows.map Grid.ofRows
private theorem box30328_14_gram244_run0_eq : (box30328_14_gram242_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_14_gram244_run0 := by decide +kernel

private theorem box30328_14_gram244_run : box30328_14_gram242_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_14_gram244_run0 :=
  box30328_14_gram244_run0_eq

private def box30328_14_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram244_run0 0 0 0 5 (171793892884059) false).map Grid.toRows)
private def box30328_14_gram244_left : Option (Grid 12) := box30328_14_gram244_leftRows.map Grid.ofRows
private theorem box30328_14_gram244_left_eq : splitChild? row30328Orientation.signs box30328_14_gram244_run0 0 0 0 5 (171793892884059) false = box30328_14_gram244_left := by decide +kernel

private def box30328_14_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram244_run0 0 0 0 5 (171793892884059) true).map Grid.toRows)
private def box30328_14_gram244_right : Option (Grid 12) := box30328_14_gram244_rightRows.map Grid.ofRows
private theorem box30328_14_gram244_right_eq : splitChild? row30328Orientation.signs box30328_14_gram244_run0 0 0 0 5 (171793892884059) true = box30328_14_gram244_right := by decide +kernel

private def box30328_14_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram244_left.bind (run row30328Orientation.signs 32 0x3172b3a032a0a37232a0a8b772b5a372b2a032a072b5a0b571a5b0a5a37232a0a372b052b2a032a0a37232a0a372a051ba2187b0a1b072b5a0b5b052b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a051a1b08230a0b5b0a580738753b0525370327072502150))).map Grid.toRows)
private def box30328_14_gram245_run0 : Option (Grid 12) := box30328_14_gram245_run0Rows.map Grid.ofRows
private theorem box30328_14_gram245_run0_eq : (box30328_14_gram244_left.bind (run row30328Orientation.signs 32 0x3172b3a032a0a37232a0a8b772b5a372b2a032a072b5a0b571a5b0a5a37232a0a372b052b2a032a0a37232a0a372a051ba2187b0a1b072b5a0b5b052b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a051a1b08230a0b5b0a580738753b0525370327072502150)) = box30328_14_gram245_run0 := by decide +kernel

private def box30328_14_gram245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram245_run0.bind (run row30328Orientation.signs 23 0x3172b3a032a0a37232a0a8b772b5a372b2a032a072b5a0b571a5b0a5a37232a0a372b052b2a032a0a37232a0a372))).map Grid.toRows)
private def box30328_14_gram245_run32 : Option (Grid 12) := box30328_14_gram245_run32Rows.map Grid.ofRows
private theorem box30328_14_gram245_run32_eq : (box30328_14_gram245_run0.bind (run row30328Orientation.signs 23 0x3172b3a032a0a37232a0a8b772b5a372b2a032a072b5a0b571a5b0a5a37232a0a372b052b2a032a0a37232a0a372)) = box30328_14_gram245_run32 := by decide +kernel

private theorem box30328_14_gram245_run : box30328_14_gram244_left.bind (run row30328Orientation.signs 55 0x3172b3a032a0a37232a0a8b772b5a372b2a032a072b5a0b571a5b0a5a37232a0a372b052b2a032a0a37232a0a372a051ba2187b0a1b072b5a0b5b052b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a051a1b08230a0b5b0a580738753b0525370327072502150) = box30328_14_gram245_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x3172b3a032a0a37232a0a8b772b5a372b2a032a072b5a0b571a5b0a5a37232a0a372b052b2a032a0a37232a0a372a051ba2187b0a1b072b5a0b5b052b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a051a1b08230a0b5b0a580738753b0525370327072502150 box30328_14_gram245_run0_eq (box30328_14_gram245_run32_eq)

private def box30328_14_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram245_run32 0 0 0 7 (102264373771161) false).map Grid.toRows)
private def box30328_14_gram245_left : Option (Grid 12) := box30328_14_gram245_leftRows.map Grid.ofRows
private theorem box30328_14_gram245_left_eq : splitChild? row30328Orientation.signs box30328_14_gram245_run32 0 0 0 7 (102264373771161) false = box30328_14_gram245_left := by decide +kernel

private def box30328_14_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram245_run32 0 0 0 7 (102264373771161) true).map Grid.toRows)
private def box30328_14_gram245_right : Option (Grid 12) := box30328_14_gram245_rightRows.map Grid.ofRows
private theorem box30328_14_gram245_right_eq : splitChild? row30328Orientation.signs box30328_14_gram245_run32 0 0 0 7 (102264373771161) true = box30328_14_gram245_right := by decide +kernel

private def box30328_14_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram245_left.bind (run row30328Orientation.signs 29 0x852082b680738762805286a082b68073a8538753825386a082a05310321053b78073a8538753a672a372607272a032a0b370a370537031707150))).map Grid.toRows)
private def box30328_14_gram246_run0 : Option (Grid 12) := box30328_14_gram246_run0Rows.map Grid.ofRows
private theorem box30328_14_gram246_run0_eq : (box30328_14_gram245_left.bind (run row30328Orientation.signs 29 0x852082b680738762805286a082b68073a8538753825386a082a05310321053b78073a8538753a672a372607272a032a0b370a370537031707150)) = box30328_14_gram246_run0 := by decide +kernel

private theorem box30328_14_gram246_run : box30328_14_gram245_left.bind (run row30328Orientation.signs 29 0x852082b680738762805286a082b68073a8538753825386a082a05310321053b78073a8538753a672a372607272a032a0b370a370537031707150) = box30328_14_gram246_run0 :=
  box30328_14_gram246_run0_eq

def box30328_14_gram246 : Tree 12 := .close 29 0x852082b680738762805286a082b68073a8538753825386a082a05310321053b78073a8538753a672a372607272a032a0b370a370537031707150
private theorem box30328_14_gram246_checked : box30328_14_gram246.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram245_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram246_run (by decide +kernel)

private def box30328_14_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram245_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_14_gram247_run0 : Option (Grid 12) := box30328_14_gram247_run0Rows.map Grid.ofRows
private theorem box30328_14_gram247_run0_eq : (box30328_14_gram245_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_14_gram247_run0 := by decide +kernel

private theorem box30328_14_gram247_run : box30328_14_gram245_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_14_gram247_run0 :=
  box30328_14_gram247_run0_eq

def box30328_14_gram247 : Tree 12 := .close 1 0x7150
private theorem box30328_14_gram247_checked : box30328_14_gram247.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram245_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram247_run (by decide +kernel)

def box30328_14_gram245 : Tree 12 := .split 55 0x3172b3a032a0a37232a0a8b772b5a372b2a032a072b5a0b571a5b0a5a37232a0a372b052b2a032a0a37232a0a372a051ba2187b0a1b072b5a0b5b052b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a051a1b08230a0b5b0a580738753b0525370327072502150 0 7 (102264373771161) box30328_14_gram246 box30328_14_gram247
private theorem box30328_14_gram245_checked : box30328_14_gram245.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram244_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram245_run box30328_14_gram245_left_eq box30328_14_gram245_right_eq box30328_14_gram246_checked box30328_14_gram247_checked

private def box30328_14_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram244_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_14_gram248_run0 : Option (Grid 12) := box30328_14_gram248_run0Rows.map Grid.ofRows
private theorem box30328_14_gram248_run0_eq : (box30328_14_gram244_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_14_gram248_run0 := by decide +kernel

private theorem box30328_14_gram248_run : box30328_14_gram244_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_14_gram248_run0 :=
  box30328_14_gram248_run0_eq

def box30328_14_gram248 : Tree 12 := .close 1 0x7150
private theorem box30328_14_gram248_checked : box30328_14_gram248.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram244_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram248_run (by decide +kernel)

def box30328_14_gram244 : Tree 12 := .split 1 0xba75 0 5 (171793892884059) box30328_14_gram245 box30328_14_gram248
private theorem box30328_14_gram244_checked : box30328_14_gram244.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram242_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram244_run box30328_14_gram244_left_eq box30328_14_gram244_right_eq box30328_14_gram245_checked box30328_14_gram248_checked

def box30328_14_gram242 : Tree 12 := .split 0 0x0 5 7 (-184730199710416) box30328_14_gram243 box30328_14_gram244
private theorem box30328_14_gram242_checked : box30328_14_gram242.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram234_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram242_run box30328_14_gram242_left_eq box30328_14_gram242_right_eq box30328_14_gram243_checked box30328_14_gram244_checked

def box30328_14_gram234 : Tree 12 := .split 2 0x61202150 0 7 (90676120585678) box30328_14_gram235 box30328_14_gram242
private theorem box30328_14_gram234_checked : box30328_14_gram234.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram233_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram234_run box30328_14_gram234_left_eq box30328_14_gram234_right_eq box30328_14_gram235_checked box30328_14_gram242_checked

private def box30328_14_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram233_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_14_gram249_run0 : Option (Grid 12) := box30328_14_gram249_run0Rows.map Grid.ofRows
private theorem box30328_14_gram249_run0_eq : (box30328_14_gram233_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_14_gram249_run0 := by decide +kernel

private theorem box30328_14_gram249_run : box30328_14_gram233_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_14_gram249_run0 :=
  box30328_14_gram249_run0_eq

private def box30328_14_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram249_run0 0 0 0 7 (90676120585678) false).map Grid.toRows)
private def box30328_14_gram249_left : Option (Grid 12) := box30328_14_gram249_leftRows.map Grid.ofRows
private theorem box30328_14_gram249_left_eq : splitChild? row30328Orientation.signs box30328_14_gram249_run0 0 0 0 7 (90676120585678) false = box30328_14_gram249_left := by decide +kernel

private def box30328_14_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram249_run0 0 0 0 7 (90676120585678) true).map Grid.toRows)
private def box30328_14_gram249_right : Option (Grid 12) := box30328_14_gram249_rightRows.map Grid.ofRows
private theorem box30328_14_gram249_right_eq : splitChild? row30328Orientation.signs box30328_14_gram249_run0 0 0 0 7 (90676120585678) true = box30328_14_gram249_right := by decide +kernel

private def box30328_14_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram249_left.bind (run row30328Orientation.signs 7 0xb27172b571a5a172327072507150))).map Grid.toRows)
private def box30328_14_gram250_run0 : Option (Grid 12) := box30328_14_gram250_run0Rows.map Grid.ofRows
private theorem box30328_14_gram250_run0_eq : (box30328_14_gram249_left.bind (run row30328Orientation.signs 7 0xb27172b571a5a172327072507150)) = box30328_14_gram250_run0 := by decide +kernel

private theorem box30328_14_gram250_run : box30328_14_gram249_left.bind (run row30328Orientation.signs 7 0xb27172b571a5a172327072507150) = box30328_14_gram250_run0 :=
  box30328_14_gram250_run0_eq

private def box30328_14_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram250_run0 0 0 5 7 (-184730199710416) false).map Grid.toRows)
private def box30328_14_gram250_left : Option (Grid 12) := box30328_14_gram250_leftRows.map Grid.ofRows
private theorem box30328_14_gram250_left_eq : splitChild? row30328Orientation.signs box30328_14_gram250_run0 0 0 5 7 (-184730199710416) false = box30328_14_gram250_left := by decide +kernel

private def box30328_14_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram250_run0 0 0 5 7 (-184730199710416) true).map Grid.toRows)
private def box30328_14_gram250_right : Option (Grid 12) := box30328_14_gram250_rightRows.map Grid.ofRows
private theorem box30328_14_gram250_right_eq : splitChild? row30328Orientation.signs box30328_14_gram250_run0 0 0 5 7 (-184730199710416) true = box30328_14_gram250_right := by decide +kernel

private def box30328_14_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram250_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_14_gram251_run0 : Option (Grid 12) := box30328_14_gram251_run0Rows.map Grid.ofRows
private theorem box30328_14_gram251_run0_eq : (box30328_14_gram250_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_14_gram251_run0 := by decide +kernel

private theorem box30328_14_gram251_run : box30328_14_gram250_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_14_gram251_run0 :=
  box30328_14_gram251_run0_eq

def box30328_14_gram251 : Tree 12 := .close 1 0x7150
private theorem box30328_14_gram251_checked : box30328_14_gram251.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram250_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram251_run (by decide +kernel)

private def box30328_14_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram250_right.bind (run row30328Orientation.signs 32 0x7086708380736072805276807280867082708760873082b680738052867082708750873082b68073805286708750873082b68073805286708750873082b68673807380528750873063b882b68653b3a28052ba2121ba63b882b68653867263b882b6b3a2a172b2718670637065208253a3726372607282a032708230a8b772b5a0b571a5ba75b0758073a85387535370))).map Grid.toRows)
private def box30328_14_gram252_run0 : Option (Grid 12) := box30328_14_gram252_run0Rows.map Grid.ofRows
private theorem box30328_14_gram252_run0_eq : (box30328_14_gram250_right.bind (run row30328Orientation.signs 32 0x7086708380736072805276807280867082708760873082b680738052867082708750873082b68073805286708750873082b68073805286708750873082b68673807380528750873063b882b68653b3a28052ba2121ba63b882b68653867263b882b6b3a2a172b2718670637065208253a3726372607282a032708230a8b772b5a0b571a5ba75b0758073a85387535370)) = box30328_14_gram252_run0 := by decide +kernel

private def box30328_14_gram252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram252_run0.bind (run row30328Orientation.signs 32 0x7086708380736072805276807280867082708760873082b680738052867082708750873082b68073805286708750873082b68073805286708750873082b68673807380528750873063b882b68653b3a2))).map Grid.toRows)
private def box30328_14_gram252_run32 : Option (Grid 12) := box30328_14_gram252_run32Rows.map Grid.ofRows
private theorem box30328_14_gram252_run32_eq : (box30328_14_gram252_run0.bind (run row30328Orientation.signs 32 0x7086708380736072805276807280867082708760873082b680738052867082708750873082b68073805286708750873082b68073805286708750873082b68673807380528750873063b882b68653b3a2)) = box30328_14_gram252_run32 := by decide +kernel

private def box30328_14_gram252_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram252_run32.bind (run row30328Orientation.signs 8 0x70867083807360728052768072808670))).map Grid.toRows)
private def box30328_14_gram252_run64 : Option (Grid 12) := box30328_14_gram252_run64Rows.map Grid.ofRows
private theorem box30328_14_gram252_run64_eq : (box30328_14_gram252_run32.bind (run row30328Orientation.signs 8 0x70867083807360728052768072808670)) = box30328_14_gram252_run64 := by decide +kernel

private theorem box30328_14_gram252_run : box30328_14_gram250_right.bind (run row30328Orientation.signs 72 0x7086708380736072805276807280867082708760873082b680738052867082708750873082b68073805286708750873082b68073805286708750873082b68673807380528750873063b882b68653b3a28052ba2121ba63b882b68653867263b882b6b3a2a172b2718670637065208253a3726372607282a032708230a8b772b5a0b571a5ba75b0758073a85387535370) = box30328_14_gram252_run64 :=
  run_from_eq row30328Orientation.signs 32 40 0x7086708380736072805276807280867082708760873082b680738052867082708750873082b68073805286708750873082b68073805286708750873082b68673807380528750873063b882b68653b3a28052ba2121ba63b882b68653867263b882b6b3a2a172b2718670637065208253a3726372607282a032708230a8b772b5a0b571a5ba75b0758073a85387535370 box30328_14_gram252_run0_eq (run_from_eq row30328Orientation.signs 32 8 0x7086708380736072805276807280867082708760873082b680738052867082708750873082b68073805286708750873082b68073805286708750873082b68673807380528750873063b882b68653b3a2 box30328_14_gram252_run32_eq (box30328_14_gram252_run64_eq))

def box30328_14_gram252 : Tree 12 := .close 72 0x7086708380736072805276807280867082708760873082b680738052867082708750873082b68073805286708750873082b68073805286708750873082b68673807380528750873063b882b68653b3a28052ba2121ba63b882b68653867263b882b6b3a2a172b2718670637065208253a3726372607282a032708230a8b772b5a0b571a5ba75b0758073a85387535370
private theorem box30328_14_gram252_checked : box30328_14_gram252.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram250_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram252_run (by decide +kernel)

def box30328_14_gram250 : Tree 12 := .split 7 0xb27172b571a5a172327072507150 5 7 (-184730199710416) box30328_14_gram251 box30328_14_gram252
private theorem box30328_14_gram250_checked : box30328_14_gram250.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram249_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram250_run box30328_14_gram250_left_eq box30328_14_gram250_right_eq box30328_14_gram251_checked box30328_14_gram252_checked

private def box30328_14_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram249_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_14_gram253_run0 : Option (Grid 12) := box30328_14_gram253_run0Rows.map Grid.ofRows
private theorem box30328_14_gram253_run0_eq : (box30328_14_gram249_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_14_gram253_run0 := by decide +kernel

private theorem box30328_14_gram253_run : box30328_14_gram249_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_14_gram253_run0 :=
  box30328_14_gram253_run0_eq

def box30328_14_gram253 : Tree 12 := .close 1 0x7150
private theorem box30328_14_gram253_checked : box30328_14_gram253.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram249_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram253_run (by decide +kernel)

def box30328_14_gram249 : Tree 12 := .split 1 0x2150 0 7 (90676120585678) box30328_14_gram250 box30328_14_gram253
private theorem box30328_14_gram249_checked : box30328_14_gram249.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram233_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram249_run box30328_14_gram249_left_eq box30328_14_gram249_right_eq box30328_14_gram250_checked box30328_14_gram253_checked

def box30328_14_gram233 : Tree 12 := .split 2 0xb2a5ba75 0 5 (183382146069542) box30328_14_gram234 box30328_14_gram249
theorem box30328_14_gram233_checked : box30328_14_gram233.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram232_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram233_run box30328_14_gram233_left_eq box30328_14_gram233_right_eq box30328_14_gram234_checked box30328_14_gram249_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
