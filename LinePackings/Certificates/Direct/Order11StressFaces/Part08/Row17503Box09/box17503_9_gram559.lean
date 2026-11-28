module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_9_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram558_left.bind (run row17503Orientation.signs 8 0x904191a44031a98043109041403143104031431091a4a983a071a3414031438170818731))).map Grid.toRows)
private def box17503_9_gram559_run0 : Option (Grid 11) := box17503_9_gram559_run0Rows.map Grid.ofRows
private theorem box17503_9_gram559_run0_eq : (box17503_9_gram558_left.bind (run row17503Orientation.signs 8 0x904191a44031a98043109041403143104031431091a4a983a071a3414031438170818731)) = box17503_9_gram559_run0 := by decide +kernel

private def box17503_9_gram559_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram559_run0.bind (run row17503Orientation.signs 8 0x904191a44031a980431090414031431040314310))).map Grid.toRows)
private def box17503_9_gram559_run8 : Option (Grid 11) := box17503_9_gram559_run8Rows.map Grid.ofRows
private theorem box17503_9_gram559_run8_eq : (box17503_9_gram559_run0.bind (run row17503Orientation.signs 8 0x904191a44031a980431090414031431040314310)) = box17503_9_gram559_run8 := by decide +kernel

private def box17503_9_gram559_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram559_run8.bind (run row17503Orientation.signs 2 0x904191a4))).map Grid.toRows)
private def box17503_9_gram559_run16 : Option (Grid 11) := box17503_9_gram559_run16Rows.map Grid.ofRows
private theorem box17503_9_gram559_run16_eq : (box17503_9_gram559_run8.bind (run row17503Orientation.signs 2 0x904191a4)) = box17503_9_gram559_run16 := by decide +kernel

private theorem box17503_9_gram559_run : box17503_9_gram558_left.bind (run row17503Orientation.signs 18 0x904191a44031a98043109041403143104031431091a4a983a071a3414031438170818731) = box17503_9_gram559_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x904191a44031a98043109041403143104031431091a4a983a071a3414031438170818731 box17503_9_gram559_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x904191a44031a980431090414031431040314310 box17503_9_gram559_run8_eq (box17503_9_gram559_run16_eq))

private def box17503_9_gram559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram559_run16 0 0 1 10 (173368048372834) false).map Grid.toRows)
private def box17503_9_gram559_left : Option (Grid 11) := box17503_9_gram559_leftRows.map Grid.ofRows
private theorem box17503_9_gram559_left_eq : splitChild? row17503Orientation.signs box17503_9_gram559_run16 0 0 1 10 (173368048372834) false = box17503_9_gram559_left := by decide +kernel

private def box17503_9_gram559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram559_run16 0 0 1 10 (173368048372834) true).map Grid.toRows)
private def box17503_9_gram559_right : Option (Grid 11) := box17503_9_gram559_rightRows.map Grid.ofRows
private theorem box17503_9_gram559_right_eq : splitChild? row17503Orientation.signs box17503_9_gram559_run16 0 0 1 10 (173368048372834) true = box17503_9_gram559_right := by decide +kernel

private def box17503_9_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram559_left.bind (run row17503Orientation.signs 2 0xa0718431))).map Grid.toRows)
private def box17503_9_gram560_run0 : Option (Grid 11) := box17503_9_gram560_run0Rows.map Grid.ofRows
private theorem box17503_9_gram560_run0_eq : (box17503_9_gram559_left.bind (run row17503Orientation.signs 2 0xa0718431)) = box17503_9_gram560_run0 := by decide +kernel

private theorem box17503_9_gram560_run : box17503_9_gram559_left.bind (run row17503Orientation.signs 2 0xa0718431) = box17503_9_gram560_run0 :=
  box17503_9_gram560_run0_eq

private def box17503_9_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram560_run0 0 0 8 10 (-123071375937893) false).map Grid.toRows)
private def box17503_9_gram560_left : Option (Grid 11) := box17503_9_gram560_leftRows.map Grid.ofRows
private theorem box17503_9_gram560_left_eq : splitChild? row17503Orientation.signs box17503_9_gram560_run0 0 0 8 10 (-123071375937893) false = box17503_9_gram560_left := by decide +kernel

private def box17503_9_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram560_run0 0 0 8 10 (-123071375937893) true).map Grid.toRows)
private def box17503_9_gram560_right : Option (Grid 11) := box17503_9_gram560_rightRows.map Grid.ofRows
private theorem box17503_9_gram560_right_eq : splitChild? row17503Orientation.signs box17503_9_gram560_run0 0 0 8 10 (-123071375937893) true = box17503_9_gram560_right := by decide +kernel

private def box17503_9_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram560_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_9_gram561_run0 : Option (Grid 11) := box17503_9_gram561_run0Rows.map Grid.ofRows
private theorem box17503_9_gram561_run0_eq : (box17503_9_gram560_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_9_gram561_run0 := by decide +kernel

private theorem box17503_9_gram561_run : box17503_9_gram560_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_9_gram561_run0 :=
  box17503_9_gram561_run0_eq

private def box17503_9_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram561_run0 0 0 1 8 (27789340888157) false).map Grid.toRows)
private def box17503_9_gram561_left : Option (Grid 11) := box17503_9_gram561_leftRows.map Grid.ofRows
private theorem box17503_9_gram561_left_eq : splitChild? row17503Orientation.signs box17503_9_gram561_run0 0 0 1 8 (27789340888157) false = box17503_9_gram561_left := by decide +kernel

private def box17503_9_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram561_run0 0 0 1 8 (27789340888157) true).map Grid.toRows)
private def box17503_9_gram561_right : Option (Grid 11) := box17503_9_gram561_rightRows.map Grid.ofRows
private theorem box17503_9_gram561_right_eq : splitChild? row17503Orientation.signs box17503_9_gram561_run0 0 0 1 8 (27789340888157) true = box17503_9_gram561_right := by decide +kernel

private def box17503_9_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram561_left.bind (run row17503Orientation.signs 8 0x8041403184a080a14381a08140818041))).map Grid.toRows)
private def box17503_9_gram562_run0 : Option (Grid 11) := box17503_9_gram562_run0Rows.map Grid.ofRows
private theorem box17503_9_gram562_run0_eq : (box17503_9_gram561_left.bind (run row17503Orientation.signs 8 0x8041403184a080a14381a08140818041)) = box17503_9_gram562_run0 := by decide +kernel

private theorem box17503_9_gram562_run : box17503_9_gram561_left.bind (run row17503Orientation.signs 8 0x8041403184a080a14381a08140818041) = box17503_9_gram562_run0 :=
  box17503_9_gram562_run0_eq

def box17503_9_gram562 : Tree 11 := .close 8 0x8041403184a080a14381a08140818041
private theorem box17503_9_gram562_checked : box17503_9_gram562.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram561_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram562_run (by decide +kernel)

private def box17503_9_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram561_right.bind (run row17503Orientation.signs 8 0x90a2a0929062908192a0a9409076a28591849084608460524081867184a082a050a89781a0819081708140818031))).map Grid.toRows)
private def box17503_9_gram563_run0 : Option (Grid 11) := box17503_9_gram563_run0Rows.map Grid.ofRows
private theorem box17503_9_gram563_run0_eq : (box17503_9_gram561_right.bind (run row17503Orientation.signs 8 0x90a2a0929062908192a0a9409076a28591849084608460524081867184a082a050a89781a0819081708140818031)) = box17503_9_gram563_run0 := by decide +kernel

private def box17503_9_gram563_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram563_run0.bind (run row17503Orientation.signs 8 0x90a2a0929062908192a0a9409076a28591849084608460524081867184a0))).map Grid.toRows)
private def box17503_9_gram563_run8 : Option (Grid 11) := box17503_9_gram563_run8Rows.map Grid.ofRows
private theorem box17503_9_gram563_run8_eq : (box17503_9_gram563_run0.bind (run row17503Orientation.signs 8 0x90a2a0929062908192a0a9409076a28591849084608460524081867184a0)) = box17503_9_gram563_run8 := by decide +kernel

private def box17503_9_gram563_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram563_run8.bind (run row17503Orientation.signs 7 0x90a2a0929062908192a0a9409076))).map Grid.toRows)
private def box17503_9_gram563_run16 : Option (Grid 11) := box17503_9_gram563_run16Rows.map Grid.ofRows
private theorem box17503_9_gram563_run16_eq : (box17503_9_gram563_run8.bind (run row17503Orientation.signs 7 0x90a2a0929062908192a0a9409076)) = box17503_9_gram563_run16 := by decide +kernel

private theorem box17503_9_gram563_run : box17503_9_gram561_right.bind (run row17503Orientation.signs 23 0x90a2a0929062908192a0a9409076a28591849084608460524081867184a082a050a89781a0819081708140818031) = box17503_9_gram563_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x90a2a0929062908192a0a9409076a28591849084608460524081867184a082a050a89781a0819081708140818031 box17503_9_gram563_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x90a2a0929062908192a0a9409076a28591849084608460524081867184a0 box17503_9_gram563_run8_eq (box17503_9_gram563_run16_eq))

def box17503_9_gram563 : Tree 11 := .close 23 0x90a2a0929062908192a0a9409076a28591849084608460524081867184a082a050a89781a0819081708140818031
private theorem box17503_9_gram563_checked : box17503_9_gram563.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram561_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram563_run (by decide +kernel)

def box17503_9_gram561 : Tree 11 := .split 1 0xa285 1 8 (27789340888157) box17503_9_gram562 box17503_9_gram563
private theorem box17503_9_gram561_checked : box17503_9_gram561.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram560_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram561_run box17503_9_gram561_left_eq box17503_9_gram561_right_eq box17503_9_gram562_checked box17503_9_gram563_checked

private def box17503_9_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram560_right.bind (run row17503Orientation.signs 8 0x8041403184a0431043814081804184a040a1a081))).map Grid.toRows)
private def box17503_9_gram564_run0 : Option (Grid 11) := box17503_9_gram564_run0Rows.map Grid.ofRows
private theorem box17503_9_gram564_run0_eq : (box17503_9_gram560_right.bind (run row17503Orientation.signs 8 0x8041403184a0431043814081804184a040a1a081)) = box17503_9_gram564_run0 := by decide +kernel

private def box17503_9_gram564_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram564_run0.bind (run row17503Orientation.signs 2 0x80414031))).map Grid.toRows)
private def box17503_9_gram564_run8 : Option (Grid 11) := box17503_9_gram564_run8Rows.map Grid.ofRows
private theorem box17503_9_gram564_run8_eq : (box17503_9_gram564_run0.bind (run row17503Orientation.signs 2 0x80414031)) = box17503_9_gram564_run8 := by decide +kernel

private theorem box17503_9_gram564_run : box17503_9_gram560_right.bind (run row17503Orientation.signs 10 0x8041403184a0431043814081804184a040a1a081) = box17503_9_gram564_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x8041403184a0431043814081804184a040a1a081 box17503_9_gram564_run0_eq (box17503_9_gram564_run8_eq)

def box17503_9_gram564 : Tree 11 := .close 10 0x8041403184a0431043814081804184a040a1a081
private theorem box17503_9_gram564_checked : box17503_9_gram564.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram560_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram564_run (by decide +kernel)

def box17503_9_gram560 : Tree 11 := .split 2 0xa0718431 8 10 (-123071375937893) box17503_9_gram561 box17503_9_gram564
private theorem box17503_9_gram560_checked : box17503_9_gram560.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram559_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram560_run box17503_9_gram560_left_eq box17503_9_gram560_right_eq box17503_9_gram561_checked box17503_9_gram564_checked

private def box17503_9_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram559_right.bind (run row17503Orientation.signs 5 0x91a4a980a071a0418431))).map Grid.toRows)
private def box17503_9_gram565_run0 : Option (Grid 11) := box17503_9_gram565_run0Rows.map Grid.ofRows
private theorem box17503_9_gram565_run0_eq : (box17503_9_gram559_right.bind (run row17503Orientation.signs 5 0x91a4a980a071a0418431)) = box17503_9_gram565_run0 := by decide +kernel

private theorem box17503_9_gram565_run : box17503_9_gram559_right.bind (run row17503Orientation.signs 5 0x91a4a980a071a0418431) = box17503_9_gram565_run0 :=
  box17503_9_gram565_run0_eq

private def box17503_9_gram565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram565_run0 0 0 8 10 (-123071375937893) false).map Grid.toRows)
private def box17503_9_gram565_left : Option (Grid 11) := box17503_9_gram565_leftRows.map Grid.ofRows
private theorem box17503_9_gram565_left_eq : splitChild? row17503Orientation.signs box17503_9_gram565_run0 0 0 8 10 (-123071375937893) false = box17503_9_gram565_left := by decide +kernel

private def box17503_9_gram565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram565_run0 0 0 8 10 (-123071375937893) true).map Grid.toRows)
private def box17503_9_gram565_right : Option (Grid 11) := box17503_9_gram565_rightRows.map Grid.ofRows
private theorem box17503_9_gram565_right_eq : splitChild? row17503Orientation.signs box17503_9_gram565_run0 0 0 8 10 (-123071375937893) true = box17503_9_gram565_right := by decide +kernel

private def box17503_9_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram565_left.bind (run row17503Orientation.signs 8 0x619491a454a1518350739081a98075a853a882a5a285))).map Grid.toRows)
private def box17503_9_gram566_run0 : Option (Grid 11) := box17503_9_gram566_run0Rows.map Grid.ofRows
private theorem box17503_9_gram566_run0_eq : (box17503_9_gram565_left.bind (run row17503Orientation.signs 8 0x619491a454a1518350739081a98075a853a882a5a285)) = box17503_9_gram566_run0 := by decide +kernel

private def box17503_9_gram566_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram566_run0.bind (run row17503Orientation.signs 3 0x619491a454a1))).map Grid.toRows)
private def box17503_9_gram566_run8 : Option (Grid 11) := box17503_9_gram566_run8Rows.map Grid.ofRows
private theorem box17503_9_gram566_run8_eq : (box17503_9_gram566_run0.bind (run row17503Orientation.signs 3 0x619491a454a1)) = box17503_9_gram566_run8 := by decide +kernel

private theorem box17503_9_gram566_run : box17503_9_gram565_left.bind (run row17503Orientation.signs 11 0x619491a454a1518350739081a98075a853a882a5a285) = box17503_9_gram566_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x619491a454a1518350739081a98075a853a882a5a285 box17503_9_gram566_run0_eq (box17503_9_gram566_run8_eq)

private def box17503_9_gram566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram566_run8 0 0 1 8 (27789340888157) false).map Grid.toRows)
private def box17503_9_gram566_left : Option (Grid 11) := box17503_9_gram566_leftRows.map Grid.ofRows
private theorem box17503_9_gram566_left_eq : splitChild? row17503Orientation.signs box17503_9_gram566_run8 0 0 1 8 (27789340888157) false = box17503_9_gram566_left := by decide +kernel

private def box17503_9_gram566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram566_run8 0 0 1 8 (27789340888157) true).map Grid.toRows)
private def box17503_9_gram566_right : Option (Grid 11) := box17503_9_gram566_rightRows.map Grid.ofRows
private theorem box17503_9_gram566_right_eq : splitChild? row17503Orientation.signs box17503_9_gram566_run8 0 0 1 8 (27789340888157) true = box17503_9_gram566_right := by decide +kernel

private def box17503_9_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram566_left.bind (run row17503Orientation.signs 8 0x9084906260529281408192718041843184a082a02180431050a891a460849781a08140818671804187318431a980))).map Grid.toRows)
private def box17503_9_gram567_run0 : Option (Grid 11) := box17503_9_gram567_run0Rows.map Grid.ofRows
private theorem box17503_9_gram567_run0_eq : (box17503_9_gram566_left.bind (run row17503Orientation.signs 8 0x9084906260529281408192718041843184a082a02180431050a891a460849781a08140818671804187318431a980)) = box17503_9_gram567_run0 := by decide +kernel

private def box17503_9_gram567_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram567_run0.bind (run row17503Orientation.signs 8 0x9084906260529281408192718041843184a082a02180431050a891a46084))).map Grid.toRows)
private def box17503_9_gram567_run8 : Option (Grid 11) := box17503_9_gram567_run8Rows.map Grid.ofRows
private theorem box17503_9_gram567_run8_eq : (box17503_9_gram567_run0.bind (run row17503Orientation.signs 8 0x9084906260529281408192718041843184a082a02180431050a891a46084)) = box17503_9_gram567_run8 := by decide +kernel

private def box17503_9_gram567_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram567_run8.bind (run row17503Orientation.signs 7 0x9084906260529281408192718041))).map Grid.toRows)
private def box17503_9_gram567_run16 : Option (Grid 11) := box17503_9_gram567_run16Rows.map Grid.ofRows
private theorem box17503_9_gram567_run16_eq : (box17503_9_gram567_run8.bind (run row17503Orientation.signs 7 0x9084906260529281408192718041)) = box17503_9_gram567_run16 := by decide +kernel

private theorem box17503_9_gram567_run : box17503_9_gram566_left.bind (run row17503Orientation.signs 23 0x9084906260529281408192718041843184a082a02180431050a891a460849781a08140818671804187318431a980) = box17503_9_gram567_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x9084906260529281408192718041843184a082a02180431050a891a460849781a08140818671804187318431a980 box17503_9_gram567_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x9084906260529281408192718041843184a082a02180431050a891a46084 box17503_9_gram567_run8_eq (box17503_9_gram567_run16_eq))

def box17503_9_gram567 : Tree 11 := .close 23 0x9084906260529281408192718041843184a082a02180431050a891a460849781a08140818671804187318431a980
private theorem box17503_9_gram567_checked : box17503_9_gram567.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram566_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram567_run (by decide +kernel)

private def box17503_9_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram566_right.bind (run row17503Orientation.signs 8 0x1083805250428240429654a392814081a341849064802180431082a3a2539062605242814081867192718431612043104210321050a891a461946084978172814081a0718431a9802180431053a891a4a381438190817081408186718031a980))).map Grid.toRows)
private def box17503_9_gram568_run0 : Option (Grid 11) := box17503_9_gram568_run0Rows.map Grid.ofRows
private theorem box17503_9_gram568_run0_eq : (box17503_9_gram566_right.bind (run row17503Orientation.signs 8 0x1083805250428240429654a392814081a341849064802180431082a3a2539062605242814081867192718431612043104210321050a891a461946084978172814081a0718431a9802180431053a891a4a381438190817081408186718031a980)) = box17503_9_gram568_run0 := by decide +kernel

private def box17503_9_gram568_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram568_run0.bind (run row17503Orientation.signs 8 0x1083805250428240429654a392814081a341849064802180431082a3a2539062605242814081867192718431612043104210321050a891a461946084978172814081a0718431a9802180431053a891a4))).map Grid.toRows)
private def box17503_9_gram568_run8 : Option (Grid 11) := box17503_9_gram568_run8Rows.map Grid.ofRows
private theorem box17503_9_gram568_run8_eq : (box17503_9_gram568_run0.bind (run row17503Orientation.signs 8 0x1083805250428240429654a392814081a341849064802180431082a3a2539062605242814081867192718431612043104210321050a891a461946084978172814081a0718431a9802180431053a891a4)) = box17503_9_gram568_run8 := by decide +kernel

private def box17503_9_gram568_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram568_run8.bind (run row17503Orientation.signs 8 0x1083805250428240429654a392814081a341849064802180431082a3a2539062605242814081867192718431612043104210321050a891a46194608497817281))).map Grid.toRows)
private def box17503_9_gram568_run16 : Option (Grid 11) := box17503_9_gram568_run16Rows.map Grid.ofRows
private theorem box17503_9_gram568_run16_eq : (box17503_9_gram568_run8.bind (run row17503Orientation.signs 8 0x1083805250428240429654a392814081a341849064802180431082a3a2539062605242814081867192718431612043104210321050a891a46194608497817281)) = box17503_9_gram568_run16 := by decide +kernel

private def box17503_9_gram568_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram568_run16.bind (run row17503Orientation.signs 8 0x1083805250428240429654a392814081a341849064802180431082a3a253906260524281408186719271843161204310))).map Grid.toRows)
private def box17503_9_gram568_run24 : Option (Grid 11) := box17503_9_gram568_run24Rows.map Grid.ofRows
private theorem box17503_9_gram568_run24_eq : (box17503_9_gram568_run16.bind (run row17503Orientation.signs 8 0x1083805250428240429654a392814081a341849064802180431082a3a253906260524281408186719271843161204310)) = box17503_9_gram568_run24 := by decide +kernel

private def box17503_9_gram568_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram568_run24.bind (run row17503Orientation.signs 8 0x1083805250428240429654a392814081a341849064802180431082a3a2539062))).map Grid.toRows)
private def box17503_9_gram568_run32 : Option (Grid 11) := box17503_9_gram568_run32Rows.map Grid.ofRows
private theorem box17503_9_gram568_run32_eq : (box17503_9_gram568_run24.bind (run row17503Orientation.signs 8 0x1083805250428240429654a392814081a341849064802180431082a3a2539062)) = box17503_9_gram568_run32 := by decide +kernel

private def box17503_9_gram568_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram568_run32.bind (run row17503Orientation.signs 8 0x1083805250428240429654a392814081))).map Grid.toRows)
private def box17503_9_gram568_run40 : Option (Grid 11) := box17503_9_gram568_run40Rows.map Grid.ofRows
private theorem box17503_9_gram568_run40_eq : (box17503_9_gram568_run32.bind (run row17503Orientation.signs 8 0x1083805250428240429654a392814081)) = box17503_9_gram568_run40 := by decide +kernel

private theorem box17503_9_gram568_run : box17503_9_gram566_right.bind (run row17503Orientation.signs 48 0x1083805250428240429654a392814081a341849064802180431082a3a2539062605242814081867192718431612043104210321050a891a461946084978172814081a0718431a9802180431053a891a4a381438190817081408186718031a980) = box17503_9_gram568_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x1083805250428240429654a392814081a341849064802180431082a3a2539062605242814081867192718431612043104210321050a891a461946084978172814081a0718431a9802180431053a891a4a381438190817081408186718031a980 box17503_9_gram568_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x1083805250428240429654a392814081a341849064802180431082a3a2539062605242814081867192718431612043104210321050a891a461946084978172814081a0718431a9802180431053a891a4 box17503_9_gram568_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x1083805250428240429654a392814081a341849064802180431082a3a2539062605242814081867192718431612043104210321050a891a46194608497817281 box17503_9_gram568_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x1083805250428240429654a392814081a341849064802180431082a3a253906260524281408186719271843161204310 box17503_9_gram568_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x1083805250428240429654a392814081a341849064802180431082a3a2539062 box17503_9_gram568_run32_eq (box17503_9_gram568_run40_eq)))))

def box17503_9_gram568 : Tree 11 := .close 48 0x1083805250428240429654a392814081a341849064802180431082a3a2539062605242814081867192718431612043104210321050a891a461946084978172814081a0718431a9802180431053a891a4a381438190817081408186718031a980
private theorem box17503_9_gram568_checked : box17503_9_gram568.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram566_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram568_run (by decide +kernel)

def box17503_9_gram566 : Tree 11 := .split 11 0x619491a454a1518350739081a98075a853a882a5a285 1 8 (27789340888157) box17503_9_gram567 box17503_9_gram568
private theorem box17503_9_gram566_checked : box17503_9_gram566.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram565_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram566_run box17503_9_gram566_left_eq box17503_9_gram566_right_eq box17503_9_gram567_checked box17503_9_gram568_checked

private def box17503_9_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram565_right.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a253a341403182a042a032a0a9806480431053a8a2859384908460524381a0819081408186718041843184a082a0a310431050a8619440a1a081))).map Grid.toRows)
private def box17503_9_gram569_run0 : Option (Grid 11) := box17503_9_gram569_run0Rows.map Grid.ofRows
private theorem box17503_9_gram569_run0_eq : (box17503_9_gram565_right.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a253a341403182a042a032a0a9806480431053a8a2859384908460524381a0819081408186718041843184a082a0a310431050a8619440a1a081)) = box17503_9_gram569_run0 := by decide +kernel

private def box17503_9_gram569_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram569_run0.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a253a341403182a042a032a0a9806480431053a8a2859384908460524381a08190814081867180418431))).map Grid.toRows)
private def box17503_9_gram569_run8 : Option (Grid 11) := box17503_9_gram569_run8Rows.map Grid.ofRows
private theorem box17503_9_gram569_run8_eq : (box17503_9_gram569_run0.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a253a341403182a042a032a0a9806480431053a8a2859384908460524381a08190814081867180418431)) = box17503_9_gram569_run8 := by decide +kernel

private def box17503_9_gram569_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram569_run8.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a253a341403182a042a032a0a9806480431053a8a28593849084))).map Grid.toRows)
private def box17503_9_gram569_run16 : Option (Grid 11) := box17503_9_gram569_run16Rows.map Grid.ofRows
private theorem box17503_9_gram569_run16_eq : (box17503_9_gram569_run8.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a253a341403182a042a032a0a9806480431053a8a28593849084)) = box17503_9_gram569_run16 := by decide +kernel

private def box17503_9_gram569_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram569_run16.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a253a341403182a042a0))).map Grid.toRows)
private def box17503_9_gram569_run24 : Option (Grid 11) := box17503_9_gram569_run24Rows.map Grid.ofRows
private theorem box17503_9_gram569_run24_eq : (box17503_9_gram569_run16.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a253a341403182a042a0)) = box17503_9_gram569_run24 := by decide +kernel

private def box17503_9_gram569_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram569_run24.bind (run row17503Orientation.signs 1 0xa240))).map Grid.toRows)
private def box17503_9_gram569_run32 : Option (Grid 11) := box17503_9_gram569_run32Rows.map Grid.ofRows
private theorem box17503_9_gram569_run32_eq : (box17503_9_gram569_run24.bind (run row17503Orientation.signs 1 0xa240)) = box17503_9_gram569_run32 := by decide +kernel

private theorem box17503_9_gram569_run : box17503_9_gram565_right.bind (run row17503Orientation.signs 33 0xa2404296a28592a3a253a341403182a042a032a0a9806480431053a8a2859384908460524381a0819081408186718041843184a082a0a310431050a8619440a1a081) = box17503_9_gram569_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa2404296a28592a3a253a341403182a042a032a0a9806480431053a8a2859384908460524381a0819081408186718041843184a082a0a310431050a8619440a1a081 box17503_9_gram569_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa2404296a28592a3a253a341403182a042a032a0a9806480431053a8a2859384908460524381a08190814081867180418431 box17503_9_gram569_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa2404296a28592a3a253a341403182a042a032a0a9806480431053a8a28593849084 box17503_9_gram569_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa2404296a28592a3a253a341403182a042a0 box17503_9_gram569_run24_eq (box17503_9_gram569_run32_eq))))

def box17503_9_gram569 : Tree 11 := .close 33 0xa2404296a28592a3a253a341403182a042a032a0a9806480431053a8a2859384908460524381a0819081408186718041843184a082a0a310431050a8619440a1a081
private theorem box17503_9_gram569_checked : box17503_9_gram569.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram565_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram569_run (by decide +kernel)

def box17503_9_gram565 : Tree 11 := .split 5 0x91a4a980a071a0418431 8 10 (-123071375937893) box17503_9_gram566 box17503_9_gram569
private theorem box17503_9_gram565_checked : box17503_9_gram565.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram559_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram565_run box17503_9_gram565_left_eq box17503_9_gram565_right_eq box17503_9_gram566_checked box17503_9_gram569_checked

def box17503_9_gram559 : Tree 11 := .split 18 0x904191a44031a98043109041403143104031431091a4a983a071a3414031438170818731 1 10 (173368048372834) box17503_9_gram560 box17503_9_gram565
theorem box17503_9_gram559_checked : box17503_9_gram559.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram558_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram559_run box17503_9_gram559_left_eq box17503_9_gram559_right_eq box17503_9_gram560_checked box17503_9_gram565_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
