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
private theorem box17503_9_gram81_run : box17503_9_gram35_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram35_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram35_right

private def box17503_9_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram35_right 0 0 1 8 (149737229246834) false).map Grid.toRows)
private def box17503_9_gram81_left : Option (Grid 11) := box17503_9_gram81_leftRows.map Grid.ofRows
private theorem box17503_9_gram81_left_eq : splitChild? row17503Orientation.signs box17503_9_gram35_right 0 0 1 8 (149737229246834) false = box17503_9_gram81_left := by decide +kernel

private def box17503_9_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram35_right 0 0 1 8 (149737229246834) true).map Grid.toRows)
private def box17503_9_gram81_right : Option (Grid 11) := box17503_9_gram81_rightRows.map Grid.ofRows
private theorem box17503_9_gram81_right_eq : splitChild? row17503Orientation.signs box17503_9_gram35_right 0 0 1 8 (149737229246834) true = box17503_9_gram81_right := by decide +kernel

private theorem box17503_9_gram82_run : box17503_9_gram81_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram81_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram81_left

private def box17503_9_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram81_left 0 0 8 10 (-123071375937893) false).map Grid.toRows)
private def box17503_9_gram82_left : Option (Grid 11) := box17503_9_gram82_leftRows.map Grid.ofRows
private theorem box17503_9_gram82_left_eq : splitChild? row17503Orientation.signs box17503_9_gram81_left 0 0 8 10 (-123071375937893) false = box17503_9_gram82_left := by decide +kernel

private def box17503_9_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram81_left 0 0 8 10 (-123071375937893) true).map Grid.toRows)
private def box17503_9_gram82_right : Option (Grid 11) := box17503_9_gram82_rightRows.map Grid.ofRows
private theorem box17503_9_gram82_right_eq : splitChild? row17503Orientation.signs box17503_9_gram81_left 0 0 8 10 (-123071375937893) true = box17503_9_gram82_right := by decide +kernel

private theorem box17503_9_gram83_run : box17503_9_gram82_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram82_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram82_left

private def box17503_9_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram82_left 0 0 1 10 (22478031068008) false).map Grid.toRows)
private def box17503_9_gram83_left : Option (Grid 11) := box17503_9_gram83_leftRows.map Grid.ofRows
private theorem box17503_9_gram83_left_eq : splitChild? row17503Orientation.signs box17503_9_gram82_left 0 0 1 10 (22478031068008) false = box17503_9_gram83_left := by decide +kernel

private def box17503_9_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram82_left 0 0 1 10 (22478031068008) true).map Grid.toRows)
private def box17503_9_gram83_right : Option (Grid 11) := box17503_9_gram83_rightRows.map Grid.ofRows
private theorem box17503_9_gram83_right_eq : splitChild? row17503Orientation.signs box17503_9_gram82_left 0 0 1 10 (22478031068008) true = box17503_9_gram83_right := by decide +kernel

private def box17503_9_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram83_left.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_9_gram84_run0 : Option (Grid 11) := box17503_9_gram84_run0Rows.map Grid.ofRows
private theorem box17503_9_gram84_run0_eq : (box17503_9_gram83_left.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_9_gram84_run0 := by decide +kernel

private theorem box17503_9_gram84_run : box17503_9_gram83_left.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_9_gram84_run0 :=
  box17503_9_gram84_run0_eq

def box17503_9_gram84 : Tree 11 := .close 2 0x817387a1
private theorem box17503_9_gram84_checked : box17503_9_gram84.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram83_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram84_run (by decide +kernel)

private def box17503_9_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram83_right.bind (run row17503Orientation.signs 6 0x82a1a28582a1a28582a1a285))).map Grid.toRows)
private def box17503_9_gram85_run0 : Option (Grid 11) := box17503_9_gram85_run0Rows.map Grid.ofRows
private theorem box17503_9_gram85_run0_eq : (box17503_9_gram83_right.bind (run row17503Orientation.signs 6 0x82a1a28582a1a28582a1a285)) = box17503_9_gram85_run0 := by decide +kernel

private theorem box17503_9_gram85_run : box17503_9_gram83_right.bind (run row17503Orientation.signs 6 0x82a1a28582a1a28582a1a285) = box17503_9_gram85_run0 :=
  box17503_9_gram85_run0_eq

private def box17503_9_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram85_run0 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram85_left : Option (Grid 11) := box17503_9_gram85_leftRows.map Grid.ofRows
private theorem box17503_9_gram85_left_eq : splitChild? row17503Orientation.signs box17503_9_gram85_run0 0 0 1 8 (125347651575098) false = box17503_9_gram85_left := by decide +kernel

private def box17503_9_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram85_run0 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram85_right : Option (Grid 11) := box17503_9_gram85_rightRows.map Grid.ofRows
private theorem box17503_9_gram85_right_eq : splitChild? row17503Orientation.signs box17503_9_gram85_run0 0 0 1 8 (125347651575098) true = box17503_9_gram85_right := by decide +kernel

private def box17503_9_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram85_left.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_9_gram86_run0 : Option (Grid 11) := box17503_9_gram86_run0Rows.map Grid.ofRows
private theorem box17503_9_gram86_run0_eq : (box17503_9_gram85_left.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_9_gram86_run0 := by decide +kernel

private theorem box17503_9_gram86_run : box17503_9_gram85_left.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_9_gram86_run0 :=
  box17503_9_gram86_run0_eq

def box17503_9_gram86 : Tree 11 := .close 2 0x817387a1
private theorem box17503_9_gram86_checked : box17503_9_gram86.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram85_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram86_run (by decide +kernel)

private def box17503_9_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram85_right.bind (run row17503Orientation.signs 8 0x9276976292a172a1978121a0a980a087a285718390837083a07387a1918487a384a1a38193818031))).map Grid.toRows)
private def box17503_9_gram87_run0 : Option (Grid 11) := box17503_9_gram87_run0Rows.map Grid.ofRows
private theorem box17503_9_gram87_run0_eq : (box17503_9_gram85_right.bind (run row17503Orientation.signs 8 0x9276976292a172a1978121a0a980a087a285718390837083a07387a1918487a384a1a38193818031)) = box17503_9_gram87_run0 := by decide +kernel

private def box17503_9_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram87_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a1978121a0a980a087a285718390837083))).map Grid.toRows)
private def box17503_9_gram87_run8 : Option (Grid 11) := box17503_9_gram87_run8Rows.map Grid.ofRows
private theorem box17503_9_gram87_run8_eq : (box17503_9_gram87_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a1978121a0a980a087a285718390837083)) = box17503_9_gram87_run8 := by decide +kernel

private def box17503_9_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram87_run8.bind (run row17503Orientation.signs 4 0x9276976292a172a1))).map Grid.toRows)
private def box17503_9_gram87_run16 : Option (Grid 11) := box17503_9_gram87_run16Rows.map Grid.ofRows
private theorem box17503_9_gram87_run16_eq : (box17503_9_gram87_run8.bind (run row17503Orientation.signs 4 0x9276976292a172a1)) = box17503_9_gram87_run16 := by decide +kernel

private theorem box17503_9_gram87_run : box17503_9_gram85_right.bind (run row17503Orientation.signs 20 0x9276976292a172a1978121a0a980a087a285718390837083a07387a1918487a384a1a38193818031) = box17503_9_gram87_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x9276976292a172a1978121a0a980a087a285718390837083a07387a1918487a384a1a38193818031 box17503_9_gram87_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x9276976292a172a1978121a0a980a087a285718390837083 box17503_9_gram87_run8_eq (box17503_9_gram87_run16_eq))

def box17503_9_gram87 : Tree 11 := .close 20 0x9276976292a172a1978121a0a980a087a285718390837083a07387a1918487a384a1a38193818031
private theorem box17503_9_gram87_checked : box17503_9_gram87.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram85_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram87_run (by decide +kernel)

def box17503_9_gram85 : Tree 11 := .split 6 0x82a1a28582a1a28582a1a285 1 8 (125347651575098) box17503_9_gram86 box17503_9_gram87
private theorem box17503_9_gram85_checked : box17503_9_gram85.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram83_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram85_run box17503_9_gram85_left_eq box17503_9_gram85_right_eq box17503_9_gram86_checked box17503_9_gram87_checked

def box17503_9_gram83 : Tree 11 := .split 0 0x0 1 10 (22478031068008) box17503_9_gram84 box17503_9_gram85
private theorem box17503_9_gram83_checked : box17503_9_gram83.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram82_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram83_run box17503_9_gram83_left_eq box17503_9_gram83_right_eq box17503_9_gram84_checked box17503_9_gram85_checked

private def box17503_9_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram82_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_9_gram88_run0 : Option (Grid 11) := box17503_9_gram88_run0Rows.map Grid.ofRows
private theorem box17503_9_gram88_run0_eq : (box17503_9_gram82_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_9_gram88_run0 := by decide +kernel

private theorem box17503_9_gram88_run : box17503_9_gram82_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_9_gram88_run0 :=
  box17503_9_gram88_run0_eq

def box17503_9_gram88 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_9_gram88_checked : box17503_9_gram88.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram82_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram88_run (by decide +kernel)

def box17503_9_gram82 : Tree 11 := .split 0 0x0 8 10 (-123071375937893) box17503_9_gram83 box17503_9_gram88
private theorem box17503_9_gram82_checked : box17503_9_gram82.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram81_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram82_run box17503_9_gram82_left_eq box17503_9_gram82_right_eq box17503_9_gram83_checked box17503_9_gram88_checked

private def box17503_9_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram81_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_9_gram89_run0 : Option (Grid 11) := box17503_9_gram89_run0Rows.map Grid.ofRows
private theorem box17503_9_gram89_run0_eq : (box17503_9_gram81_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_9_gram89_run0 := by decide +kernel

private theorem box17503_9_gram89_run : box17503_9_gram81_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_9_gram89_run0 :=
  box17503_9_gram89_run0_eq

private def box17503_9_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram89_run0 0 0 8 10 (-123071375937893) false).map Grid.toRows)
private def box17503_9_gram89_left : Option (Grid 11) := box17503_9_gram89_leftRows.map Grid.ofRows
private theorem box17503_9_gram89_left_eq : splitChild? row17503Orientation.signs box17503_9_gram89_run0 0 0 8 10 (-123071375937893) false = box17503_9_gram89_left := by decide +kernel

private def box17503_9_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram89_run0 0 0 8 10 (-123071375937893) true).map Grid.toRows)
private def box17503_9_gram89_right : Option (Grid 11) := box17503_9_gram89_rightRows.map Grid.ofRows
private theorem box17503_9_gram89_right_eq : splitChild? row17503Orientation.signs box17503_9_gram89_run0 0 0 8 10 (-123071375937893) true = box17503_9_gram89_right := by decide +kernel

private def box17503_9_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram89_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_9_gram90_run0 : Option (Grid 11) := box17503_9_gram90_run0Rows.map Grid.ofRows
private theorem box17503_9_gram90_run0_eq : (box17503_9_gram89_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_9_gram90_run0 := by decide +kernel

private theorem box17503_9_gram90_run : box17503_9_gram89_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_9_gram90_run0 :=
  box17503_9_gram90_run0_eq

private def box17503_9_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram90_run0 0 0 1 10 (22478031068008) false).map Grid.toRows)
private def box17503_9_gram90_left : Option (Grid 11) := box17503_9_gram90_leftRows.map Grid.ofRows
private theorem box17503_9_gram90_left_eq : splitChild? row17503Orientation.signs box17503_9_gram90_run0 0 0 1 10 (22478031068008) false = box17503_9_gram90_left := by decide +kernel

private def box17503_9_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram90_run0 0 0 1 10 (22478031068008) true).map Grid.toRows)
private def box17503_9_gram90_right : Option (Grid 11) := box17503_9_gram90_rightRows.map Grid.ofRows
private theorem box17503_9_gram90_right_eq : splitChild? row17503Orientation.signs box17503_9_gram90_run0 0 0 1 10 (22478031068008) true = box17503_9_gram90_right := by decide +kernel

private def box17503_9_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram90_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_9_gram91_run0 : Option (Grid 11) := box17503_9_gram91_run0Rows.map Grid.ofRows
private theorem box17503_9_gram91_run0_eq : (box17503_9_gram90_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_9_gram91_run0 := by decide +kernel

private theorem box17503_9_gram91_run : box17503_9_gram90_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_9_gram91_run0 :=
  box17503_9_gram91_run0_eq

private def box17503_9_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram91_run0 0 0 1 8 (174126806918569) false).map Grid.toRows)
private def box17503_9_gram91_left : Option (Grid 11) := box17503_9_gram91_leftRows.map Grid.ofRows
private theorem box17503_9_gram91_left_eq : splitChild? row17503Orientation.signs box17503_9_gram91_run0 0 0 1 8 (174126806918569) false = box17503_9_gram91_left := by decide +kernel

private def box17503_9_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram91_run0 0 0 1 8 (174126806918569) true).map Grid.toRows)
private def box17503_9_gram91_right : Option (Grid 11) := box17503_9_gram91_rightRows.map Grid.ofRows
private theorem box17503_9_gram91_right_eq : splitChild? row17503Orientation.signs box17503_9_gram91_run0 0 0 1 8 (174126806918569) true = box17503_9_gram91_right := by decide +kernel

private def box17503_9_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram91_left.bind (run row17503Orientation.signs 8 0x7296728575a192a182a19781a25121a0a9805187a087a2857183708387a182a175a8a285918487a382a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram92_run0 : Option (Grid 11) := box17503_9_gram92_run0Rows.map Grid.ofRows
private theorem box17503_9_gram92_run0_eq : (box17503_9_gram91_left.bind (run row17503Orientation.signs 8 0x7296728575a192a182a19781a25121a0a9805187a087a2857183708387a182a175a8a285918487a382a1a381a0818031)) = box17503_9_gram92_run0 := by decide +kernel

private def box17503_9_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram92_run0.bind (run row17503Orientation.signs 8 0x7296728575a192a182a19781a25121a0a9805187a087a2857183708387a182a1))).map Grid.toRows)
private def box17503_9_gram92_run8 : Option (Grid 11) := box17503_9_gram92_run8Rows.map Grid.ofRows
private theorem box17503_9_gram92_run8_eq : (box17503_9_gram92_run0.bind (run row17503Orientation.signs 8 0x7296728575a192a182a19781a25121a0a9805187a087a2857183708387a182a1)) = box17503_9_gram92_run8 := by decide +kernel

private def box17503_9_gram92_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram92_run8.bind (run row17503Orientation.signs 8 0x7296728575a192a182a19781a25121a0))).map Grid.toRows)
private def box17503_9_gram92_run16 : Option (Grid 11) := box17503_9_gram92_run16Rows.map Grid.ofRows
private theorem box17503_9_gram92_run16_eq : (box17503_9_gram92_run8.bind (run row17503Orientation.signs 8 0x7296728575a192a182a19781a25121a0)) = box17503_9_gram92_run16 := by decide +kernel

private theorem box17503_9_gram92_run : box17503_9_gram91_left.bind (run row17503Orientation.signs 24 0x7296728575a192a182a19781a25121a0a9805187a087a2857183708387a182a175a8a285918487a382a1a381a0818031) = box17503_9_gram92_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x7296728575a192a182a19781a25121a0a9805187a087a2857183708387a182a175a8a285918487a382a1a381a0818031 box17503_9_gram92_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x7296728575a192a182a19781a25121a0a9805187a087a2857183708387a182a1 box17503_9_gram92_run8_eq (box17503_9_gram92_run16_eq))

def box17503_9_gram92 : Tree 11 := .close 24 0x7296728575a192a182a19781a25121a0a9805187a087a2857183708387a182a175a8a285918487a382a1a381a0818031
private theorem box17503_9_gram92_checked : box17503_9_gram92.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram91_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram92_run (by decide +kernel)

private def box17503_9_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram91_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251904121a05187927675a172a140a1a25121a05187a07397a175a19781a251a041403151a85187708387a175a1512075a850a85198a984918487a384a1a3814381a08184318031))).map Grid.toRows)
private def box17503_9_gram93_run0 : Option (Grid 11) := box17503_9_gram93_run0Rows.map Grid.ofRows
private theorem box17503_9_gram93_run0_eq : (box17503_9_gram91_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251904121a05187927675a172a140a1a25121a05187a07397a175a19781a251a041403151a85187708387a175a1512075a850a85198a984918487a384a1a3814381a08184318031)) = box17503_9_gram93_run0 := by decide +kernel

private def box17503_9_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram93_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251904121a05187927675a172a140a1a25121a05187a07397a175a19781a251a041403151a85187708387a175a1512075a850a85198a984))).map Grid.toRows)
private def box17503_9_gram93_run8 : Option (Grid 11) := box17503_9_gram93_run8Rows.map Grid.ofRows
private theorem box17503_9_gram93_run8_eq : (box17503_9_gram93_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251904121a05187927675a172a140a1a25121a05187a07397a175a19781a251a041403151a85187708387a175a1512075a850a85198a984)) = box17503_9_gram93_run8 := by decide +kernel

private def box17503_9_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram93_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251904121a05187927675a172a140a1a25121a05187a07397a175a19781a251a041403151a85187))).map Grid.toRows)
private def box17503_9_gram93_run16 : Option (Grid 11) := box17503_9_gram93_run16Rows.map Grid.ofRows
private theorem box17503_9_gram93_run16_eq : (box17503_9_gram93_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251904121a05187927675a172a140a1a25121a05187a07397a175a19781a251a041403151a85187)) = box17503_9_gram93_run16 := by decide +kernel

private def box17503_9_gram93_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram93_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251904121a05187927675a172a140a1a25121a05187a073))).map Grid.toRows)
private def box17503_9_gram93_run24 : Option (Grid 11) := box17503_9_gram93_run24Rows.map Grid.ofRows
private theorem box17503_9_gram93_run24_eq : (box17503_9_gram93_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251904121a05187927675a172a140a1a25121a05187a073)) = box17503_9_gram93_run24 := by decide +kernel

private def box17503_9_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram93_run24.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251904121a05187))).map Grid.toRows)
private def box17503_9_gram93_run32 : Option (Grid 11) := box17503_9_gram93_run32Rows.map Grid.ofRows
private theorem box17503_9_gram93_run32_eq : (box17503_9_gram93_run24.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251904121a05187)) = box17503_9_gram93_run32 := by decide +kernel

private theorem box17503_9_gram93_run : box17503_9_gram91_right.bind (run row17503Orientation.signs 40 0x809490a2905292a1a251904121a05187927675a172a140a1a25121a05187a07397a175a19781a251a041403151a85187708387a175a1512075a850a85198a984918487a384a1a3814381a08184318031) = box17503_9_gram93_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x809490a2905292a1a251904121a05187927675a172a140a1a25121a05187a07397a175a19781a251a041403151a85187708387a175a1512075a850a85198a984918487a384a1a3814381a08184318031 box17503_9_gram93_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x809490a2905292a1a251904121a05187927675a172a140a1a25121a05187a07397a175a19781a251a041403151a85187708387a175a1512075a850a85198a984 box17503_9_gram93_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x809490a2905292a1a251904121a05187927675a172a140a1a25121a05187a07397a175a19781a251a041403151a85187 box17503_9_gram93_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x809490a2905292a1a251904121a05187927675a172a140a1a25121a05187a073 box17503_9_gram93_run24_eq (box17503_9_gram93_run32_eq))))

def box17503_9_gram93 : Tree 11 := .close 40 0x809490a2905292a1a251904121a05187927675a172a140a1a25121a05187a07397a175a19781a251a041403151a85187708387a175a1512075a850a85198a984918487a384a1a3814381a08184318031
private theorem box17503_9_gram93_checked : box17503_9_gram93.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram91_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram93_run (by decide +kernel)

def box17503_9_gram91 : Tree 11 := .split 4 0xa0414031438184a1 1 8 (174126806918569) box17503_9_gram92 box17503_9_gram93
private theorem box17503_9_gram91_checked : box17503_9_gram91.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram90_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram91_run box17503_9_gram91_left_eq box17503_9_gram91_right_eq box17503_9_gram92_checked box17503_9_gram93_checked

private def box17503_9_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram90_right.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_9_gram94_run0 : Option (Grid 11) := box17503_9_gram94_run0Rows.map Grid.ofRows
private theorem box17503_9_gram94_run0_eq : (box17503_9_gram90_right.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_9_gram94_run0 := by decide +kernel

private theorem box17503_9_gram94_run : box17503_9_gram90_right.bind (run row17503Orientation.signs 1 0x84a1) = box17503_9_gram94_run0 :=
  box17503_9_gram94_run0_eq

private def box17503_9_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram94_run0 0 0 1 8 (174126806918569) false).map Grid.toRows)
private def box17503_9_gram94_left : Option (Grid 11) := box17503_9_gram94_leftRows.map Grid.ofRows
private theorem box17503_9_gram94_left_eq : splitChild? row17503Orientation.signs box17503_9_gram94_run0 0 0 1 8 (174126806918569) false = box17503_9_gram94_left := by decide +kernel

private def box17503_9_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram94_run0 0 0 1 8 (174126806918569) true).map Grid.toRows)
private def box17503_9_gram94_right : Option (Grid 11) := box17503_9_gram94_rightRows.map Grid.ofRows
private theorem box17503_9_gram94_right_eq : splitChild? row17503Orientation.signs box17503_9_gram94_run0 0 0 1 8 (174126806918569) true = box17503_9_gram94_right := by decide +kernel

private def box17503_9_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram94_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a941a92121a09276a28591a2a251725182a021a0a980927675a1a2517251518775a1978151a85187a0875183708387a1a081a0419041403175a853a8918487a384a1a38143818031))).map Grid.toRows)
private def box17503_9_gram95_run0 : Option (Grid 11) := box17503_9_gram95_run0Rows.map Grid.ofRows
private theorem box17503_9_gram95_run0_eq : (box17503_9_gram94_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a941a92121a09276a28591a2a251725182a021a0a980927675a1a2517251518775a1978151a85187a0875183708387a1a081a0419041403175a853a8918487a384a1a38143818031)) = box17503_9_gram95_run0 := by decide +kernel

private def box17503_9_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram95_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a941a92121a09276a28591a2a251725182a021a0a980927675a1a2517251518775a1978151a85187a0875183708387a1a081a04190414031))).map Grid.toRows)
private def box17503_9_gram95_run8 : Option (Grid 11) := box17503_9_gram95_run8Rows.map Grid.ofRows
private theorem box17503_9_gram95_run8_eq : (box17503_9_gram95_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a941a92121a09276a28591a2a251725182a021a0a980927675a1a2517251518775a1978151a85187a0875183708387a1a081a04190414031)) = box17503_9_gram95_run8 := by decide +kernel

private def box17503_9_gram95_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram95_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a941a92121a09276a28591a2a251725182a021a0a980927675a1a2517251518775a1978151a85187))).map Grid.toRows)
private def box17503_9_gram95_run16 : Option (Grid 11) := box17503_9_gram95_run16Rows.map Grid.ofRows
private theorem box17503_9_gram95_run16_eq : (box17503_9_gram95_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a941a92121a09276a28591a2a251725182a021a0a980927675a1a2517251518775a1978151a85187)) = box17503_9_gram95_run16 := by decide +kernel

private def box17503_9_gram95_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram95_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a941a92121a09276a28591a2a251725182a021a0a9809276))).map Grid.toRows)
private def box17503_9_gram95_run24 : Option (Grid 11) := box17503_9_gram95_run24Rows.map Grid.ofRows
private theorem box17503_9_gram95_run24_eq : (box17503_9_gram95_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a941a92121a09276a28591a2a251725182a021a0a9809276)) = box17503_9_gram95_run24 := by decide +kernel

private def box17503_9_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram95_run24.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a941a92121a09276))).map Grid.toRows)
private def box17503_9_gram95_run32 : Option (Grid 11) := box17503_9_gram95_run32Rows.map Grid.ofRows
private theorem box17503_9_gram95_run32_eq : (box17503_9_gram95_run24.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a941a92121a09276)) = box17503_9_gram95_run32 := by decide +kernel

private def box17503_9_gram95_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram95_run32.bind (run row17503Orientation.signs 1 0x9762))).map Grid.toRows)
private def box17503_9_gram95_run40 : Option (Grid 11) := box17503_9_gram95_run40Rows.map Grid.ofRows
private theorem box17503_9_gram95_run40_eq : (box17503_9_gram95_run32.bind (run row17503Orientation.signs 1 0x9762)) = box17503_9_gram95_run40 := by decide +kernel

private theorem box17503_9_gram95_run : box17503_9_gram94_left.bind (run row17503Orientation.signs 41 0x976297a192a172a1a251a941a92121a09276a28591a2a251725182a021a0a980927675a1a2517251518775a1978151a85187a0875183708387a1a081a0419041403175a853a8918487a384a1a38143818031) = box17503_9_gram95_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x976297a192a172a1a251a941a92121a09276a28591a2a251725182a021a0a980927675a1a2517251518775a1978151a85187a0875183708387a1a081a0419041403175a853a8918487a384a1a38143818031 box17503_9_gram95_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x976297a192a172a1a251a941a92121a09276a28591a2a251725182a021a0a980927675a1a2517251518775a1978151a85187a0875183708387a1a081a04190414031 box17503_9_gram95_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x976297a192a172a1a251a941a92121a09276a28591a2a251725182a021a0a980927675a1a2517251518775a1978151a85187 box17503_9_gram95_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x976297a192a172a1a251a941a92121a09276a28591a2a251725182a021a0a9809276 box17503_9_gram95_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x976297a192a172a1a251a941a92121a09276 box17503_9_gram95_run32_eq (box17503_9_gram95_run40_eq)))))

def box17503_9_gram95 : Tree 11 := .close 41 0x976297a192a172a1a251a941a92121a09276a28591a2a251725182a021a0a980927675a1a2517251518775a1978151a85187a0875183708387a1a081a0419041403175a853a8918487a384a1a38143818031
private theorem box17503_9_gram95_checked : box17503_9_gram95.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram94_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram95_run (by decide +kernel)

private def box17503_9_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram94_right.bind (run row17503Orientation.signs 3 0xa08184318031))).map Grid.toRows)
private def box17503_9_gram96_run0 : Option (Grid 11) := box17503_9_gram96_run0Rows.map Grid.ofRows
private theorem box17503_9_gram96_run0_eq : (box17503_9_gram94_right.bind (run row17503Orientation.signs 3 0xa08184318031)) = box17503_9_gram96_run0 := by decide +kernel

private theorem box17503_9_gram96_run : box17503_9_gram94_right.bind (run row17503Orientation.signs 3 0xa08184318031) = box17503_9_gram96_run0 :=
  box17503_9_gram96_run0_eq

private def box17503_9_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram96_run0 0 0 1 10 (35052199176743) false).map Grid.toRows)
private def box17503_9_gram96_left : Option (Grid 11) := box17503_9_gram96_leftRows.map Grid.ofRows
private theorem box17503_9_gram96_left_eq : splitChild? row17503Orientation.signs box17503_9_gram96_run0 0 0 1 10 (35052199176743) false = box17503_9_gram96_left := by decide +kernel

private def box17503_9_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram96_run0 0 0 1 10 (35052199176743) true).map Grid.toRows)
private def box17503_9_gram96_right : Option (Grid 11) := box17503_9_gram96_rightRows.map Grid.ofRows
private theorem box17503_9_gram96_right_eq : splitChild? row17503Orientation.signs box17503_9_gram96_run0 0 0 1 10 (35052199176743) true = box17503_9_gram96_right := by decide +kernel

private def box17503_9_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram96_left.bind (run row17503Orientation.signs 8 0x75a1512050a8a0414031438151a884a1))).map Grid.toRows)
private def box17503_9_gram97_run0 : Option (Grid 11) := box17503_9_gram97_run0Rows.map Grid.ofRows
private theorem box17503_9_gram97_run0_eq : (box17503_9_gram96_left.bind (run row17503Orientation.signs 8 0x75a1512050a8a0414031438151a884a1)) = box17503_9_gram97_run0 := by decide +kernel

private theorem box17503_9_gram97_run : box17503_9_gram96_left.bind (run row17503Orientation.signs 8 0x75a1512050a8a0414031438151a884a1) = box17503_9_gram97_run0 :=
  box17503_9_gram97_run0_eq

private def box17503_9_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram97_run0 0 0 8 10 (-135645544046629) false).map Grid.toRows)
private def box17503_9_gram97_left : Option (Grid 11) := box17503_9_gram97_leftRows.map Grid.ofRows
private theorem box17503_9_gram97_left_eq : splitChild? row17503Orientation.signs box17503_9_gram97_run0 0 0 8 10 (-135645544046629) false = box17503_9_gram97_left := by decide +kernel

private def box17503_9_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram97_run0 0 0 8 10 (-135645544046629) true).map Grid.toRows)
private def box17503_9_gram97_right : Option (Grid 11) := box17503_9_gram97_rightRows.map Grid.ofRows
private theorem box17503_9_gram97_right_eq : splitChild? row17503Orientation.signs box17503_9_gram97_run0 0 0 8 10 (-135645544046629) true = box17503_9_gram97_right := by decide +kernel

private def box17503_9_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram97_left.bind (run row17503Orientation.signs 8 0x312021a99276a28532544293976292a172a1a251425182a021a0321021a94298927654a172a1a251a041403151a897a14381512053a850a882a5a9849384918484a1a381a081))).map Grid.toRows)
private def box17503_9_gram98_run0 : Option (Grid 11) := box17503_9_gram98_run0Rows.map Grid.ofRows
private theorem box17503_9_gram98_run0_eq : (box17503_9_gram97_left.bind (run row17503Orientation.signs 8 0x312021a99276a28532544293976292a172a1a251425182a021a0321021a94298927654a172a1a251a041403151a897a14381512053a850a882a5a9849384918484a1a381a081)) = box17503_9_gram98_run0 := by decide +kernel

private def box17503_9_gram98_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram98_run0.bind (run row17503Orientation.signs 8 0x312021a99276a28532544293976292a172a1a251425182a021a0321021a94298927654a172a1a251a041403151a897a14381512053a8))).map Grid.toRows)
private def box17503_9_gram98_run8 : Option (Grid 11) := box17503_9_gram98_run8Rows.map Grid.ofRows
private theorem box17503_9_gram98_run8_eq : (box17503_9_gram98_run0.bind (run row17503Orientation.signs 8 0x312021a99276a28532544293976292a172a1a251425182a021a0321021a94298927654a172a1a251a041403151a897a14381512053a8)) = box17503_9_gram98_run8 := by decide +kernel

private def box17503_9_gram98_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram98_run8.bind (run row17503Orientation.signs 8 0x312021a99276a28532544293976292a172a1a251425182a021a0321021a94298927654a172a1))).map Grid.toRows)
private def box17503_9_gram98_run16 : Option (Grid 11) := box17503_9_gram98_run16Rows.map Grid.ofRows
private theorem box17503_9_gram98_run16_eq : (box17503_9_gram98_run8.bind (run row17503Orientation.signs 8 0x312021a99276a28532544293976292a172a1a251425182a021a0321021a94298927654a172a1)) = box17503_9_gram98_run16 := by decide +kernel

private def box17503_9_gram98_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram98_run16.bind (run row17503Orientation.signs 8 0x312021a99276a28532544293976292a172a1a2514251))).map Grid.toRows)
private def box17503_9_gram98_run24 : Option (Grid 11) := box17503_9_gram98_run24Rows.map Grid.ofRows
private theorem box17503_9_gram98_run24_eq : (box17503_9_gram98_run16.bind (run row17503Orientation.signs 8 0x312021a99276a28532544293976292a172a1a2514251)) = box17503_9_gram98_run24 := by decide +kernel

private def box17503_9_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram98_run24.bind (run row17503Orientation.signs 3 0x312021a99276))).map Grid.toRows)
private def box17503_9_gram98_run32 : Option (Grid 11) := box17503_9_gram98_run32Rows.map Grid.ofRows
private theorem box17503_9_gram98_run32_eq : (box17503_9_gram98_run24.bind (run row17503Orientation.signs 3 0x312021a99276)) = box17503_9_gram98_run32 := by decide +kernel

private theorem box17503_9_gram98_run : box17503_9_gram97_left.bind (run row17503Orientation.signs 35 0x312021a99276a28532544293976292a172a1a251425182a021a0321021a94298927654a172a1a251a041403151a897a14381512053a850a882a5a9849384918484a1a381a081) = box17503_9_gram98_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x312021a99276a28532544293976292a172a1a251425182a021a0321021a94298927654a172a1a251a041403151a897a14381512053a850a882a5a9849384918484a1a381a081 box17503_9_gram98_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x312021a99276a28532544293976292a172a1a251425182a021a0321021a94298927654a172a1a251a041403151a897a14381512053a8 box17503_9_gram98_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x312021a99276a28532544293976292a172a1a251425182a021a0321021a94298927654a172a1 box17503_9_gram98_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x312021a99276a28532544293976292a172a1a2514251 box17503_9_gram98_run24_eq (box17503_9_gram98_run32_eq))))

def box17503_9_gram98 : Tree 11 := .close 35 0x312021a99276a28532544293976292a172a1a251425182a021a0321021a94298927654a172a1a251a041403151a897a14381512053a850a882a5a9849384918484a1a381a081
private theorem box17503_9_gram98_checked : box17503_9_gram98.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram97_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram98_run (by decide +kernel)

private def box17503_9_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram97_right.bind (run row17503Orientation.signs 8 0xa291a25121a0512021a99276a97497a174a197817451a251725121a05187a0875087708387a175a154a1a25151a85187a984918487a384a1a381))).map Grid.toRows)
private def box17503_9_gram99_run0 : Option (Grid 11) := box17503_9_gram99_run0Rows.map Grid.ofRows
private theorem box17503_9_gram99_run0_eq : (box17503_9_gram97_right.bind (run row17503Orientation.signs 8 0xa291a25121a0512021a99276a97497a174a197817451a251725121a05187a0875087708387a175a154a1a25151a85187a984918487a384a1a381)) = box17503_9_gram99_run0 := by decide +kernel

private def box17503_9_gram99_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram99_run0.bind (run row17503Orientation.signs 8 0xa291a25121a0512021a99276a97497a174a197817451a251725121a05187a0875087708387a175a154a1))).map Grid.toRows)
private def box17503_9_gram99_run8 : Option (Grid 11) := box17503_9_gram99_run8Rows.map Grid.ofRows
private theorem box17503_9_gram99_run8_eq : (box17503_9_gram99_run0.bind (run row17503Orientation.signs 8 0xa291a25121a0512021a99276a97497a174a197817451a251725121a05187a0875087708387a175a154a1)) = box17503_9_gram99_run8 := by decide +kernel

private def box17503_9_gram99_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram99_run8.bind (run row17503Orientation.signs 8 0xa291a25121a0512021a99276a97497a174a197817451a2517251))).map Grid.toRows)
private def box17503_9_gram99_run16 : Option (Grid 11) := box17503_9_gram99_run16Rows.map Grid.ofRows
private theorem box17503_9_gram99_run16_eq : (box17503_9_gram99_run8.bind (run row17503Orientation.signs 8 0xa291a25121a0512021a99276a97497a174a197817451a2517251)) = box17503_9_gram99_run16 := by decide +kernel

private def box17503_9_gram99_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram99_run16.bind (run row17503Orientation.signs 5 0xa291a25121a0512021a9))).map Grid.toRows)
private def box17503_9_gram99_run24 : Option (Grid 11) := box17503_9_gram99_run24Rows.map Grid.ofRows
private theorem box17503_9_gram99_run24_eq : (box17503_9_gram99_run16.bind (run row17503Orientation.signs 5 0xa291a25121a0512021a9)) = box17503_9_gram99_run24 := by decide +kernel

private theorem box17503_9_gram99_run : box17503_9_gram97_right.bind (run row17503Orientation.signs 29 0xa291a25121a0512021a99276a97497a174a197817451a251725121a05187a0875087708387a175a154a1a25151a85187a984918487a384a1a381) = box17503_9_gram99_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa291a25121a0512021a99276a97497a174a197817451a251725121a05187a0875087708387a175a154a1a25151a85187a984918487a384a1a381 box17503_9_gram99_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa291a25121a0512021a99276a97497a174a197817451a251725121a05187a0875087708387a175a154a1 box17503_9_gram99_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa291a25121a0512021a99276a97497a174a197817451a2517251 box17503_9_gram99_run16_eq (box17503_9_gram99_run24_eq)))

def box17503_9_gram99 : Tree 11 := .close 29 0xa291a25121a0512021a99276a97497a174a197817451a251725121a05187a0875087708387a175a154a1a25151a85187a984918487a384a1a381
private theorem box17503_9_gram99_checked : box17503_9_gram99.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram97_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram99_run (by decide +kernel)

def box17503_9_gram97 : Tree 11 := .split 8 0x75a1512050a8a0414031438151a884a1 8 10 (-135645544046629) box17503_9_gram98 box17503_9_gram99
private theorem box17503_9_gram97_checked : box17503_9_gram97.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram96_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram97_run box17503_9_gram97_left_eq box17503_9_gram97_right_eq box17503_9_gram98_checked box17503_9_gram99_checked

private def box17503_9_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram96_right.bind (run row17503Orientation.signs 5 0xa0414031438184a1a081))).map Grid.toRows)
private def box17503_9_gram100_run0 : Option (Grid 11) := box17503_9_gram100_run0Rows.map Grid.ofRows
private theorem box17503_9_gram100_run0_eq : (box17503_9_gram96_right.bind (run row17503Orientation.signs 5 0xa0414031438184a1a081)) = box17503_9_gram100_run0 := by decide +kernel

private theorem box17503_9_gram100_run : box17503_9_gram96_right.bind (run row17503Orientation.signs 5 0xa0414031438184a1a081) = box17503_9_gram100_run0 :=
  box17503_9_gram100_run0_eq

private def box17503_9_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram100_run0 0 0 8 10 (-135645544046629) false).map Grid.toRows)
private def box17503_9_gram100_left : Option (Grid 11) := box17503_9_gram100_leftRows.map Grid.ofRows
private theorem box17503_9_gram100_left_eq : splitChild? row17503Orientation.signs box17503_9_gram100_run0 0 0 8 10 (-135645544046629) false = box17503_9_gram100_left := by decide +kernel

private def box17503_9_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram100_run0 0 0 8 10 (-135645544046629) true).map Grid.toRows)
private def box17503_9_gram100_right : Option (Grid 11) := box17503_9_gram100_rightRows.map Grid.ofRows
private theorem box17503_9_gram100_right_eq : splitChild? row17503Orientation.signs box17503_9_gram100_run0 0 0 8 10 (-135645544046629) true = box17503_9_gram100_right := by decide +kernel

private def box17503_9_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram100_left.bind (run row17503Orientation.signs 8 0x50929582905292a150a1a251a0518231502121a0a9805120321021a99276908497a190a1a251725121a0a98050a8954375a154a190a1a251a0414031a98051a843819041512053a850a882a593849184904384a140a1a081))).map Grid.toRows)
private def box17503_9_gram101_run0 : Option (Grid 11) := box17503_9_gram101_run0Rows.map Grid.ofRows
private theorem box17503_9_gram101_run0_eq : (box17503_9_gram100_left.bind (run row17503Orientation.signs 8 0x50929582905292a150a1a251a0518231502121a0a9805120321021a99276908497a190a1a251725121a0a98050a8954375a154a190a1a251a0414031a98051a843819041512053a850a882a593849184904384a140a1a081)) = box17503_9_gram101_run0 := by decide +kernel

private def box17503_9_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram101_run0.bind (run row17503Orientation.signs 8 0x50929582905292a150a1a251a0518231502121a0a9805120321021a99276908497a190a1a251725121a0a98050a8954375a154a190a1a251a0414031a98051a843819041512053a8))).map Grid.toRows)
private def box17503_9_gram101_run8 : Option (Grid 11) := box17503_9_gram101_run8Rows.map Grid.ofRows
private theorem box17503_9_gram101_run8_eq : (box17503_9_gram101_run0.bind (run row17503Orientation.signs 8 0x50929582905292a150a1a251a0518231502121a0a9805120321021a99276908497a190a1a251725121a0a98050a8954375a154a190a1a251a0414031a98051a843819041512053a8)) = box17503_9_gram101_run8 := by decide +kernel

private def box17503_9_gram101_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram101_run8.bind (run row17503Orientation.signs 8 0x50929582905292a150a1a251a0518231502121a0a9805120321021a99276908497a190a1a251725121a0a98050a8954375a154a190a1a251))).map Grid.toRows)
private def box17503_9_gram101_run16 : Option (Grid 11) := box17503_9_gram101_run16Rows.map Grid.ofRows
private theorem box17503_9_gram101_run16_eq : (box17503_9_gram101_run8.bind (run row17503Orientation.signs 8 0x50929582905292a150a1a251a0518231502121a0a9805120321021a99276908497a190a1a251725121a0a98050a8954375a154a190a1a251)) = box17503_9_gram101_run16 := by decide +kernel

private def box17503_9_gram101_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram101_run16.bind (run row17503Orientation.signs 8 0x50929582905292a150a1a251a0518231502121a0a9805120321021a99276908497a190a1a2517251))).map Grid.toRows)
private def box17503_9_gram101_run24 : Option (Grid 11) := box17503_9_gram101_run24Rows.map Grid.ofRows
private theorem box17503_9_gram101_run24_eq : (box17503_9_gram101_run16.bind (run row17503Orientation.signs 8 0x50929582905292a150a1a251a0518231502121a0a9805120321021a99276908497a190a1a2517251)) = box17503_9_gram101_run24 := by decide +kernel

private def box17503_9_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram101_run24.bind (run row17503Orientation.signs 8 0x50929582905292a150a1a251a0518231502121a0a9805120))).map Grid.toRows)
private def box17503_9_gram101_run32 : Option (Grid 11) := box17503_9_gram101_run32Rows.map Grid.ofRows
private theorem box17503_9_gram101_run32_eq : (box17503_9_gram101_run24.bind (run row17503Orientation.signs 8 0x50929582905292a150a1a251a0518231502121a0a9805120)) = box17503_9_gram101_run32 := by decide +kernel

private def box17503_9_gram101_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram101_run32.bind (run row17503Orientation.signs 4 0x50929582905292a1))).map Grid.toRows)
private def box17503_9_gram101_run40 : Option (Grid 11) := box17503_9_gram101_run40Rows.map Grid.ofRows
private theorem box17503_9_gram101_run40_eq : (box17503_9_gram101_run32.bind (run row17503Orientation.signs 4 0x50929582905292a1)) = box17503_9_gram101_run40 := by decide +kernel

private theorem box17503_9_gram101_run : box17503_9_gram100_left.bind (run row17503Orientation.signs 44 0x50929582905292a150a1a251a0518231502121a0a9805120321021a99276908497a190a1a251725121a0a98050a8954375a154a190a1a251a0414031a98051a843819041512053a850a882a593849184904384a140a1a081) = box17503_9_gram101_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x50929582905292a150a1a251a0518231502121a0a9805120321021a99276908497a190a1a251725121a0a98050a8954375a154a190a1a251a0414031a98051a843819041512053a850a882a593849184904384a140a1a081 box17503_9_gram101_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x50929582905292a150a1a251a0518231502121a0a9805120321021a99276908497a190a1a251725121a0a98050a8954375a154a190a1a251a0414031a98051a843819041512053a8 box17503_9_gram101_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x50929582905292a150a1a251a0518231502121a0a9805120321021a99276908497a190a1a251725121a0a98050a8954375a154a190a1a251 box17503_9_gram101_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x50929582905292a150a1a251a0518231502121a0a9805120321021a99276908497a190a1a2517251 box17503_9_gram101_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x50929582905292a150a1a251a0518231502121a0a9805120 box17503_9_gram101_run32_eq (box17503_9_gram101_run40_eq)))))

def box17503_9_gram101 : Tree 11 := .close 44 0x50929582905292a150a1a251a0518231502121a0a9805120321021a99276908497a190a1a251725121a0a98050a8954375a154a190a1a251a0414031a98051a843819041512053a850a882a593849184904384a140a1a081
private theorem box17503_9_gram101_checked : box17503_9_gram101.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram100_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram101_run (by decide +kernel)

private def box17503_9_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram100_right.bind (run row17503Orientation.signs 8 0x9276976297a192a1a2517251a94121a0a28591a2a25182a021a09276a251725121a0a25121a0518797a487a174a17451a25121a087a575a154a1a25151a8512050a8a98484a1))).map Grid.toRows)
private def box17503_9_gram102_run0 : Option (Grid 11) := box17503_9_gram102_run0Rows.map Grid.ofRows
private theorem box17503_9_gram102_run0_eq : (box17503_9_gram100_right.bind (run row17503Orientation.signs 8 0x9276976297a192a1a2517251a94121a0a28591a2a25182a021a09276a251725121a0a25121a0518797a487a174a17451a25121a087a575a154a1a25151a8512050a8a98484a1)) = box17503_9_gram102_run0 := by decide +kernel

private def box17503_9_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram102_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a1a2517251a94121a0a28591a2a25182a021a09276a251725121a0a25121a0518797a487a174a17451a25121a087a5))).map Grid.toRows)
private def box17503_9_gram102_run8 : Option (Grid 11) := box17503_9_gram102_run8Rows.map Grid.ofRows
private theorem box17503_9_gram102_run8_eq : (box17503_9_gram102_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a1a2517251a94121a0a28591a2a25182a021a09276a251725121a0a25121a0518797a487a174a17451a25121a087a5)) = box17503_9_gram102_run8 := by decide +kernel

private def box17503_9_gram102_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram102_run8.bind (run row17503Orientation.signs 8 0x9276976297a192a1a2517251a94121a0a28591a2a25182a021a09276a251725121a0a25121a0))).map Grid.toRows)
private def box17503_9_gram102_run16 : Option (Grid 11) := box17503_9_gram102_run16Rows.map Grid.ofRows
private theorem box17503_9_gram102_run16_eq : (box17503_9_gram102_run8.bind (run row17503Orientation.signs 8 0x9276976297a192a1a2517251a94121a0a28591a2a25182a021a09276a251725121a0a25121a0)) = box17503_9_gram102_run16 := by decide +kernel

private def box17503_9_gram102_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram102_run16.bind (run row17503Orientation.signs 8 0x9276976297a192a1a2517251a94121a0a28591a2a251))).map Grid.toRows)
private def box17503_9_gram102_run24 : Option (Grid 11) := box17503_9_gram102_run24Rows.map Grid.ofRows
private theorem box17503_9_gram102_run24_eq : (box17503_9_gram102_run16.bind (run row17503Orientation.signs 8 0x9276976297a192a1a2517251a94121a0a28591a2a251)) = box17503_9_gram102_run24 := by decide +kernel

private def box17503_9_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram102_run24.bind (run row17503Orientation.signs 3 0x9276976297a1))).map Grid.toRows)
private def box17503_9_gram102_run32 : Option (Grid 11) := box17503_9_gram102_run32Rows.map Grid.ofRows
private theorem box17503_9_gram102_run32_eq : (box17503_9_gram102_run24.bind (run row17503Orientation.signs 3 0x9276976297a1)) = box17503_9_gram102_run32 := by decide +kernel

private theorem box17503_9_gram102_run : box17503_9_gram100_right.bind (run row17503Orientation.signs 35 0x9276976297a192a1a2517251a94121a0a28591a2a25182a021a09276a251725121a0a25121a0518797a487a174a17451a25121a087a575a154a1a25151a8512050a8a98484a1) = box17503_9_gram102_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x9276976297a192a1a2517251a94121a0a28591a2a25182a021a09276a251725121a0a25121a0518797a487a174a17451a25121a087a575a154a1a25151a8512050a8a98484a1 box17503_9_gram102_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x9276976297a192a1a2517251a94121a0a28591a2a25182a021a09276a251725121a0a25121a0518797a487a174a17451a25121a087a5 box17503_9_gram102_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x9276976297a192a1a2517251a94121a0a28591a2a25182a021a09276a251725121a0a25121a0 box17503_9_gram102_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x9276976297a192a1a2517251a94121a0a28591a2a251 box17503_9_gram102_run24_eq (box17503_9_gram102_run32_eq))))

def box17503_9_gram102 : Tree 11 := .close 35 0x9276976297a192a1a2517251a94121a0a28591a2a25182a021a09276a251725121a0a25121a0518797a487a174a17451a25121a087a575a154a1a25151a8512050a8a98484a1
private theorem box17503_9_gram102_checked : box17503_9_gram102.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram100_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram102_run (by decide +kernel)

def box17503_9_gram100 : Tree 11 := .split 5 0xa0414031438184a1a081 8 10 (-135645544046629) box17503_9_gram101 box17503_9_gram102
private theorem box17503_9_gram100_checked : box17503_9_gram100.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram96_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram100_run box17503_9_gram100_left_eq box17503_9_gram100_right_eq box17503_9_gram101_checked box17503_9_gram102_checked

def box17503_9_gram96 : Tree 11 := .split 3 0xa08184318031 1 10 (35052199176743) box17503_9_gram97 box17503_9_gram100
private theorem box17503_9_gram96_checked : box17503_9_gram96.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram94_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram96_run box17503_9_gram96_left_eq box17503_9_gram96_right_eq box17503_9_gram97_checked box17503_9_gram100_checked

def box17503_9_gram94 : Tree 11 := .split 1 0x84a1 1 8 (174126806918569) box17503_9_gram95 box17503_9_gram96
private theorem box17503_9_gram94_checked : box17503_9_gram94.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram90_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram94_run box17503_9_gram94_left_eq box17503_9_gram94_right_eq box17503_9_gram95_checked box17503_9_gram96_checked

def box17503_9_gram90 : Tree 11 := .split 1 0xa285 1 10 (22478031068008) box17503_9_gram91 box17503_9_gram94
private theorem box17503_9_gram90_checked : box17503_9_gram90.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram89_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram90_run box17503_9_gram90_left_eq box17503_9_gram90_right_eq box17503_9_gram91_checked box17503_9_gram94_checked

private theorem box17503_9_gram103_run : box17503_9_gram89_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram89_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram89_right

private def box17503_9_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram89_right 0 0 1 10 (22478031068008) false).map Grid.toRows)
private def box17503_9_gram103_left : Option (Grid 11) := box17503_9_gram103_leftRows.map Grid.ofRows
private theorem box17503_9_gram103_left_eq : splitChild? row17503Orientation.signs box17503_9_gram89_right 0 0 1 10 (22478031068008) false = box17503_9_gram103_left := by decide +kernel

private def box17503_9_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram89_right 0 0 1 10 (22478031068008) true).map Grid.toRows)
private def box17503_9_gram103_right : Option (Grid 11) := box17503_9_gram103_rightRows.map Grid.ofRows
private theorem box17503_9_gram103_right_eq : splitChild? row17503Orientation.signs box17503_9_gram89_right 0 0 1 10 (22478031068008) true = box17503_9_gram103_right := by decide +kernel

private def box17503_9_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram103_left.bind (run row17503Orientation.signs 8 0x519795875187976275a192a172a1a25121a0a98081a751879276a073904375a172a140a14381a251904184318031403121a071a881a7a3875187a0877083a07387a175a184a14381a2518431803151a881a787a575a1518353a884a1a381))).map Grid.toRows)
private def box17503_9_gram104_run0 : Option (Grid 11) := box17503_9_gram104_run0Rows.map Grid.ofRows
private theorem box17503_9_gram104_run0_eq : (box17503_9_gram103_left.bind (run row17503Orientation.signs 8 0x519795875187976275a192a172a1a25121a0a98081a751879276a073904375a172a140a14381a251904184318031403121a071a881a7a3875187a0877083a07387a175a184a14381a2518431803151a881a787a575a1518353a884a1a381)) = box17503_9_gram104_run0 := by decide +kernel

private def box17503_9_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram104_run0.bind (run row17503Orientation.signs 8 0x519795875187976275a192a172a1a25121a0a98081a751879276a073904375a172a140a14381a251904184318031403121a071a881a7a3875187a0877083a07387a175a184a14381a25184318031))).map Grid.toRows)
private def box17503_9_gram104_run8 : Option (Grid 11) := box17503_9_gram104_run8Rows.map Grid.ofRows
private theorem box17503_9_gram104_run8_eq : (box17503_9_gram104_run0.bind (run row17503Orientation.signs 8 0x519795875187976275a192a172a1a25121a0a98081a751879276a073904375a172a140a14381a251904184318031403121a071a881a7a3875187a0877083a07387a175a184a14381a25184318031)) = box17503_9_gram104_run8 := by decide +kernel

private def box17503_9_gram104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram104_run8.bind (run row17503Orientation.signs 8 0x519795875187976275a192a172a1a25121a0a98081a751879276a073904375a172a140a14381a251904184318031403121a071a881a7a3875187a0877083))).map Grid.toRows)
private def box17503_9_gram104_run16 : Option (Grid 11) := box17503_9_gram104_run16Rows.map Grid.ofRows
private theorem box17503_9_gram104_run16_eq : (box17503_9_gram104_run8.bind (run row17503Orientation.signs 8 0x519795875187976275a192a172a1a25121a0a98081a751879276a073904375a172a140a14381a251904184318031403121a071a881a7a3875187a0877083)) = box17503_9_gram104_run16 := by decide +kernel

private def box17503_9_gram104_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram104_run16.bind (run row17503Orientation.signs 8 0x519795875187976275a192a172a1a25121a0a98081a751879276a073904375a172a140a14381a251904184318031))).map Grid.toRows)
private def box17503_9_gram104_run24 : Option (Grid 11) := box17503_9_gram104_run24Rows.map Grid.ofRows
private theorem box17503_9_gram104_run24_eq : (box17503_9_gram104_run16.bind (run row17503Orientation.signs 8 0x519795875187976275a192a172a1a25121a0a98081a751879276a073904375a172a140a14381a251904184318031)) = box17503_9_gram104_run24 := by decide +kernel

private def box17503_9_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram104_run24.bind (run row17503Orientation.signs 8 0x519795875187976275a192a172a1a25121a0a98081a751879276a0739043))).map Grid.toRows)
private def box17503_9_gram104_run32 : Option (Grid 11) := box17503_9_gram104_run32Rows.map Grid.ofRows
private theorem box17503_9_gram104_run32_eq : (box17503_9_gram104_run24.bind (run row17503Orientation.signs 8 0x519795875187976275a192a172a1a25121a0a98081a751879276a0739043)) = box17503_9_gram104_run32 := by decide +kernel

private def box17503_9_gram104_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram104_run32.bind (run row17503Orientation.signs 7 0x519795875187976275a192a172a1))).map Grid.toRows)
private def box17503_9_gram104_run40 : Option (Grid 11) := box17503_9_gram104_run40Rows.map Grid.ofRows
private theorem box17503_9_gram104_run40_eq : (box17503_9_gram104_run32.bind (run row17503Orientation.signs 7 0x519795875187976275a192a172a1)) = box17503_9_gram104_run40 := by decide +kernel

private theorem box17503_9_gram104_run : box17503_9_gram103_left.bind (run row17503Orientation.signs 47 0x519795875187976275a192a172a1a25121a0a98081a751879276a073904375a172a140a14381a251904184318031403121a071a881a7a3875187a0877083a07387a175a184a14381a2518431803151a881a787a575a1518353a884a1a381) = box17503_9_gram104_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x519795875187976275a192a172a1a25121a0a98081a751879276a073904375a172a140a14381a251904184318031403121a071a881a7a3875187a0877083a07387a175a184a14381a2518431803151a881a787a575a1518353a884a1a381 box17503_9_gram104_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x519795875187976275a192a172a1a25121a0a98081a751879276a073904375a172a140a14381a251904184318031403121a071a881a7a3875187a0877083a07387a175a184a14381a25184318031 box17503_9_gram104_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x519795875187976275a192a172a1a25121a0a98081a751879276a073904375a172a140a14381a251904184318031403121a071a881a7a3875187a0877083 box17503_9_gram104_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x519795875187976275a192a172a1a25121a0a98081a751879276a073904375a172a140a14381a251904184318031 box17503_9_gram104_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x519795875187976275a192a172a1a25121a0a98081a751879276a0739043 box17503_9_gram104_run32_eq (box17503_9_gram104_run40_eq)))))

def box17503_9_gram104 : Tree 11 := .close 47 0x519795875187976275a192a172a1a25121a0a98081a751879276a073904375a172a140a14381a251904184318031403121a071a881a7a3875187a0877083a07387a175a184a14381a2518431803151a881a787a575a1518353a884a1a381
private theorem box17503_9_gram104_checked : box17503_9_gram104.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram103_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram104_run (by decide +kernel)

private theorem box17503_9_gram105_run : box17503_9_gram103_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram103_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram103_right

private def box17503_9_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram103_right 0 0 1 8 (174126806918569) false).map Grid.toRows)
private def box17503_9_gram105_left : Option (Grid 11) := box17503_9_gram105_leftRows.map Grid.ofRows
private theorem box17503_9_gram105_left_eq : splitChild? row17503Orientation.signs box17503_9_gram103_right 0 0 1 8 (174126806918569) false = box17503_9_gram105_left := by decide +kernel

private def box17503_9_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram103_right 0 0 1 8 (174126806918569) true).map Grid.toRows)
private def box17503_9_gram105_right : Option (Grid 11) := box17503_9_gram105_rightRows.map Grid.ofRows
private theorem box17503_9_gram105_right_eq : splitChild? row17503Orientation.signs box17503_9_gram103_right 0 0 1 8 (174126806918569) true = box17503_9_gram105_right := by decide +kernel

private def box17503_9_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram105_left.bind (run row17503Orientation.signs 8 0x729697a474a192a172a17451a251a92121a0a9805187927675a154a172a19781a25151a85187a0879183708387a1a08175a871a887a3a083a38193818031))).map Grid.toRows)
private def box17503_9_gram106_run0 : Option (Grid 11) := box17503_9_gram106_run0Rows.map Grid.ofRows
private theorem box17503_9_gram106_run0_eq : (box17503_9_gram105_left.bind (run row17503Orientation.signs 8 0x729697a474a192a172a17451a251a92121a0a9805187927675a154a172a19781a25151a85187a0879183708387a1a08175a871a887a3a083a38193818031)) = box17503_9_gram106_run0 := by decide +kernel

private def box17503_9_gram106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram106_run0.bind (run row17503Orientation.signs 8 0x729697a474a192a172a17451a251a92121a0a9805187927675a154a172a19781a25151a85187a0879183708387a1))).map Grid.toRows)
private def box17503_9_gram106_run8 : Option (Grid 11) := box17503_9_gram106_run8Rows.map Grid.ofRows
private theorem box17503_9_gram106_run8_eq : (box17503_9_gram106_run0.bind (run row17503Orientation.signs 8 0x729697a474a192a172a17451a251a92121a0a9805187927675a154a172a19781a25151a85187a0879183708387a1)) = box17503_9_gram106_run8 := by decide +kernel

private def box17503_9_gram106_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram106_run8.bind (run row17503Orientation.signs 8 0x729697a474a192a172a17451a251a92121a0a9805187927675a154a172a1))).map Grid.toRows)
private def box17503_9_gram106_run16 : Option (Grid 11) := box17503_9_gram106_run16Rows.map Grid.ofRows
private theorem box17503_9_gram106_run16_eq : (box17503_9_gram106_run8.bind (run row17503Orientation.signs 8 0x729697a474a192a172a17451a251a92121a0a9805187927675a154a172a1)) = box17503_9_gram106_run16 := by decide +kernel

private def box17503_9_gram106_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram106_run16.bind (run row17503Orientation.signs 7 0x729697a474a192a172a17451a251))).map Grid.toRows)
private def box17503_9_gram106_run24 : Option (Grid 11) := box17503_9_gram106_run24Rows.map Grid.ofRows
private theorem box17503_9_gram106_run24_eq : (box17503_9_gram106_run16.bind (run row17503Orientation.signs 7 0x729697a474a192a172a17451a251)) = box17503_9_gram106_run24 := by decide +kernel

private theorem box17503_9_gram106_run : box17503_9_gram105_left.bind (run row17503Orientation.signs 31 0x729697a474a192a172a17451a251a92121a0a9805187927675a154a172a19781a25151a85187a0879183708387a1a08175a871a887a3a083a38193818031) = box17503_9_gram106_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x729697a474a192a172a17451a251a92121a0a9805187927675a154a172a19781a25151a85187a0879183708387a1a08175a871a887a3a083a38193818031 box17503_9_gram106_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x729697a474a192a172a17451a251a92121a0a9805187927675a154a172a19781a25151a85187a0879183708387a1 box17503_9_gram106_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x729697a474a192a172a17451a251a92121a0a9805187927675a154a172a1 box17503_9_gram106_run16_eq (box17503_9_gram106_run24_eq)))

def box17503_9_gram106 : Tree 11 := .close 31 0x729697a474a192a172a17451a251a92121a0a9805187927675a154a172a19781a25151a85187a0879183708387a1a08175a871a887a3a083a38193818031
private theorem box17503_9_gram106_checked : box17503_9_gram106.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram105_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram106_run (by decide +kernel)

private def box17503_9_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram105_right.bind (run row17503Orientation.signs 8 0x5183a041403153a8a381438184318031))).map Grid.toRows)
private def box17503_9_gram107_run0 : Option (Grid 11) := box17503_9_gram107_run0Rows.map Grid.ofRows
private theorem box17503_9_gram107_run0_eq : (box17503_9_gram105_right.bind (run row17503Orientation.signs 8 0x5183a041403153a8a381438184318031)) = box17503_9_gram107_run0 := by decide +kernel

private theorem box17503_9_gram107_run : box17503_9_gram105_right.bind (run row17503Orientation.signs 8 0x5183a041403153a8a381438184318031) = box17503_9_gram107_run0 :=
  box17503_9_gram107_run0_eq

private def box17503_9_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram107_run0 0 0 1 10 (35052199176743) false).map Grid.toRows)
private def box17503_9_gram107_left : Option (Grid 11) := box17503_9_gram107_leftRows.map Grid.ofRows
private theorem box17503_9_gram107_left_eq : splitChild? row17503Orientation.signs box17503_9_gram107_run0 0 0 1 10 (35052199176743) false = box17503_9_gram107_left := by decide +kernel

private def box17503_9_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram107_run0 0 0 1 10 (35052199176743) true).map Grid.toRows)
private def box17503_9_gram107_right : Option (Grid 11) := box17503_9_gram107_rightRows.map Grid.ofRows
private theorem box17503_9_gram107_right_eq : splitChild? row17503Orientation.signs box17503_9_gram107_run0 0 0 1 10 (35052199176743) true = box17503_9_gram107_right := by decide +kernel

private def box17503_9_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram107_left.bind (run row17503Orientation.signs 8 0xa94242a1a2514251a92121a092769781a251725121a05187a087708387a175a154a1a25151a8a984918487a384a1a381a081a041))).map Grid.toRows)
private def box17503_9_gram108_run0 : Option (Grid 11) := box17503_9_gram108_run0Rows.map Grid.ofRows
private theorem box17503_9_gram108_run0_eq : (box17503_9_gram107_left.bind (run row17503Orientation.signs 8 0xa94242a1a2514251a92121a092769781a251725121a05187a087708387a175a154a1a25151a8a984918487a384a1a381a081a041)) = box17503_9_gram108_run0 := by decide +kernel

private def box17503_9_gram108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram108_run0.bind (run row17503Orientation.signs 8 0xa94242a1a2514251a92121a092769781a251725121a05187a087708387a175a154a1a251))).map Grid.toRows)
private def box17503_9_gram108_run8 : Option (Grid 11) := box17503_9_gram108_run8Rows.map Grid.ofRows
private theorem box17503_9_gram108_run8_eq : (box17503_9_gram108_run0.bind (run row17503Orientation.signs 8 0xa94242a1a2514251a92121a092769781a251725121a05187a087708387a175a154a1a251)) = box17503_9_gram108_run8 := by decide +kernel

private def box17503_9_gram108_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram108_run8.bind (run row17503Orientation.signs 8 0xa94242a1a2514251a92121a092769781a2517251))).map Grid.toRows)
private def box17503_9_gram108_run16 : Option (Grid 11) := box17503_9_gram108_run16Rows.map Grid.ofRows
private theorem box17503_9_gram108_run16_eq : (box17503_9_gram108_run8.bind (run row17503Orientation.signs 8 0xa94242a1a2514251a92121a092769781a2517251)) = box17503_9_gram108_run16 := by decide +kernel

private def box17503_9_gram108_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram108_run16.bind (run row17503Orientation.signs 2 0xa94242a1))).map Grid.toRows)
private def box17503_9_gram108_run24 : Option (Grid 11) := box17503_9_gram108_run24Rows.map Grid.ofRows
private theorem box17503_9_gram108_run24_eq : (box17503_9_gram108_run16.bind (run row17503Orientation.signs 2 0xa94242a1)) = box17503_9_gram108_run24 := by decide +kernel

private theorem box17503_9_gram108_run : box17503_9_gram107_left.bind (run row17503Orientation.signs 26 0xa94242a1a2514251a92121a092769781a251725121a05187a087708387a175a154a1a25151a8a984918487a384a1a381a081a041) = box17503_9_gram108_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa94242a1a2514251a92121a092769781a251725121a05187a087708387a175a154a1a25151a8a984918487a384a1a381a081a041 box17503_9_gram108_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa94242a1a2514251a92121a092769781a251725121a05187a087708387a175a154a1a251 box17503_9_gram108_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa94242a1a2514251a92121a092769781a2517251 box17503_9_gram108_run16_eq (box17503_9_gram108_run24_eq)))

def box17503_9_gram108 : Tree 11 := .close 26 0xa94242a1a2514251a92121a092769781a251725121a05187a087708387a175a154a1a25151a8a984918487a384a1a381a081a041
private theorem box17503_9_gram108_checked : box17503_9_gram108.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram107_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram108_run (by decide +kernel)

private def box17503_9_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram107_right.bind (run row17503Orientation.signs 4 0x518353a887a3a381))).map Grid.toRows)
private def box17503_9_gram109_run0 : Option (Grid 11) := box17503_9_gram109_run0Rows.map Grid.ofRows
private theorem box17503_9_gram109_run0_eq : (box17503_9_gram107_right.bind (run row17503Orientation.signs 4 0x518353a887a3a381)) = box17503_9_gram109_run0 := by decide +kernel

private theorem box17503_9_gram109_run : box17503_9_gram107_right.bind (run row17503Orientation.signs 4 0x518353a887a3a381) = box17503_9_gram109_run0 :=
  box17503_9_gram109_run0_eq

private def box17503_9_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram109_run0 0 0 8 10 (-110497207829158) false).map Grid.toRows)
private def box17503_9_gram109_left : Option (Grid 11) := box17503_9_gram109_leftRows.map Grid.ofRows
private theorem box17503_9_gram109_left_eq : splitChild? row17503Orientation.signs box17503_9_gram109_run0 0 0 8 10 (-110497207829158) false = box17503_9_gram109_left := by decide +kernel

private def box17503_9_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram109_run0 0 0 8 10 (-110497207829158) true).map Grid.toRows)
private def box17503_9_gram109_right : Option (Grid 11) := box17503_9_gram109_rightRows.map Grid.ofRows
private theorem box17503_9_gram109_right_eq : splitChild? row17503Orientation.signs box17503_9_gram109_run0 0 0 8 10 (-110497207829158) true = box17503_9_gram109_right := by decide +kernel

private def box17503_9_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram109_left.bind (run row17503Orientation.signs 8 0x9276976297a192a1a2517251a94121a091a2a25121a09276a251725121a0518775a19781a25151a8a087a9849184708387a184a1a081))).map Grid.toRows)
private def box17503_9_gram110_run0 : Option (Grid 11) := box17503_9_gram110_run0Rows.map Grid.ofRows
private theorem box17503_9_gram110_run0_eq : (box17503_9_gram109_left.bind (run row17503Orientation.signs 8 0x9276976297a192a1a2517251a94121a091a2a25121a09276a251725121a0518775a19781a25151a8a087a9849184708387a184a1a081)) = box17503_9_gram110_run0 := by decide +kernel

private def box17503_9_gram110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram110_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a1a2517251a94121a091a2a25121a09276a251725121a0518775a19781a251))).map Grid.toRows)
private def box17503_9_gram110_run8 : Option (Grid 11) := box17503_9_gram110_run8Rows.map Grid.ofRows
private theorem box17503_9_gram110_run8_eq : (box17503_9_gram110_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a1a2517251a94121a091a2a25121a09276a251725121a0518775a19781a251)) = box17503_9_gram110_run8 := by decide +kernel

private def box17503_9_gram110_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram110_run8.bind (run row17503Orientation.signs 8 0x9276976297a192a1a2517251a94121a091a2a25121a0))).map Grid.toRows)
private def box17503_9_gram110_run16 : Option (Grid 11) := box17503_9_gram110_run16Rows.map Grid.ofRows
private theorem box17503_9_gram110_run16_eq : (box17503_9_gram110_run8.bind (run row17503Orientation.signs 8 0x9276976297a192a1a2517251a94121a091a2a25121a0)) = box17503_9_gram110_run16 := by decide +kernel

private def box17503_9_gram110_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram110_run16.bind (run row17503Orientation.signs 3 0x9276976297a1))).map Grid.toRows)
private def box17503_9_gram110_run24 : Option (Grid 11) := box17503_9_gram110_run24Rows.map Grid.ofRows
private theorem box17503_9_gram110_run24_eq : (box17503_9_gram110_run16.bind (run row17503Orientation.signs 3 0x9276976297a1)) = box17503_9_gram110_run24 := by decide +kernel

private theorem box17503_9_gram110_run : box17503_9_gram109_left.bind (run row17503Orientation.signs 27 0x9276976297a192a1a2517251a94121a091a2a25121a09276a251725121a0518775a19781a25151a8a087a9849184708387a184a1a081) = box17503_9_gram110_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x9276976297a192a1a2517251a94121a091a2a25121a09276a251725121a0518775a19781a25151a8a087a9849184708387a184a1a081 box17503_9_gram110_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x9276976297a192a1a2517251a94121a091a2a25121a09276a251725121a0518775a19781a251 box17503_9_gram110_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x9276976297a192a1a2517251a94121a091a2a25121a0 box17503_9_gram110_run16_eq (box17503_9_gram110_run24_eq)))

def box17503_9_gram110 : Tree 11 := .close 27 0x9276976297a192a1a2517251a94121a091a2a25121a09276a251725121a0518775a19781a25151a8a087a9849184708387a184a1a081
private theorem box17503_9_gram110_checked : box17503_9_gram110.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram109_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram110_run (by decide +kernel)

private def box17503_9_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram109_right.bind (run row17503Orientation.signs 8 0xa94242a1a2514251a92121a0a9804298927654a1a2517251904182a021a0518775a19781a25151a8a087918487a184a1a081))).map Grid.toRows)
private def box17503_9_gram111_run0 : Option (Grid 11) := box17503_9_gram111_run0Rows.map Grid.ofRows
private theorem box17503_9_gram111_run0_eq : (box17503_9_gram109_right.bind (run row17503Orientation.signs 8 0xa94242a1a2514251a92121a0a9804298927654a1a2517251904182a021a0518775a19781a25151a8a087918487a184a1a081)) = box17503_9_gram111_run0 := by decide +kernel

private def box17503_9_gram111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram111_run0.bind (run row17503Orientation.signs 8 0xa94242a1a2514251a92121a0a9804298927654a1a2517251904182a021a0518775a1))).map Grid.toRows)
private def box17503_9_gram111_run8 : Option (Grid 11) := box17503_9_gram111_run8Rows.map Grid.ofRows
private theorem box17503_9_gram111_run8_eq : (box17503_9_gram111_run0.bind (run row17503Orientation.signs 8 0xa94242a1a2514251a92121a0a9804298927654a1a2517251904182a021a0518775a1)) = box17503_9_gram111_run8 := by decide +kernel

private def box17503_9_gram111_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram111_run8.bind (run row17503Orientation.signs 8 0xa94242a1a2514251a92121a0a98042989276))).map Grid.toRows)
private def box17503_9_gram111_run16 : Option (Grid 11) := box17503_9_gram111_run16Rows.map Grid.ofRows
private theorem box17503_9_gram111_run16_eq : (box17503_9_gram111_run8.bind (run row17503Orientation.signs 8 0xa94242a1a2514251a92121a0a98042989276)) = box17503_9_gram111_run16 := by decide +kernel

private def box17503_9_gram111_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram111_run16.bind (run row17503Orientation.signs 1 0xa942))).map Grid.toRows)
private def box17503_9_gram111_run24 : Option (Grid 11) := box17503_9_gram111_run24Rows.map Grid.ofRows
private theorem box17503_9_gram111_run24_eq : (box17503_9_gram111_run16.bind (run row17503Orientation.signs 1 0xa942)) = box17503_9_gram111_run24 := by decide +kernel

private theorem box17503_9_gram111_run : box17503_9_gram109_right.bind (run row17503Orientation.signs 25 0xa94242a1a2514251a92121a0a9804298927654a1a2517251904182a021a0518775a19781a25151a8a087918487a184a1a081) = box17503_9_gram111_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa94242a1a2514251a92121a0a9804298927654a1a2517251904182a021a0518775a19781a25151a8a087918487a184a1a081 box17503_9_gram111_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa94242a1a2514251a92121a0a9804298927654a1a2517251904182a021a0518775a1 box17503_9_gram111_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa94242a1a2514251a92121a0a98042989276 box17503_9_gram111_run16_eq (box17503_9_gram111_run24_eq)))

def box17503_9_gram111 : Tree 11 := .close 25 0xa94242a1a2514251a92121a0a9804298927654a1a2517251904182a021a0518775a19781a25151a8a087918487a184a1a081
private theorem box17503_9_gram111_checked : box17503_9_gram111.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram109_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram111_run (by decide +kernel)

def box17503_9_gram109 : Tree 11 := .split 4 0x518353a887a3a381 8 10 (-110497207829158) box17503_9_gram110 box17503_9_gram111
private theorem box17503_9_gram109_checked : box17503_9_gram109.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram107_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram109_run box17503_9_gram109_left_eq box17503_9_gram109_right_eq box17503_9_gram110_checked box17503_9_gram111_checked

def box17503_9_gram107 : Tree 11 := .split 8 0x5183a041403153a8a381438184318031 1 10 (35052199176743) box17503_9_gram108 box17503_9_gram109
private theorem box17503_9_gram107_checked : box17503_9_gram107.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram105_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram107_run box17503_9_gram107_left_eq box17503_9_gram107_right_eq box17503_9_gram108_checked box17503_9_gram109_checked

def box17503_9_gram105 : Tree 11 := .split 0 0x0 1 8 (174126806918569) box17503_9_gram106 box17503_9_gram107
private theorem box17503_9_gram105_checked : box17503_9_gram105.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram103_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram105_run box17503_9_gram105_left_eq box17503_9_gram105_right_eq box17503_9_gram106_checked box17503_9_gram107_checked

def box17503_9_gram103 : Tree 11 := .split 0 0x0 1 10 (22478031068008) box17503_9_gram104 box17503_9_gram105
private theorem box17503_9_gram103_checked : box17503_9_gram103.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram89_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram103_run box17503_9_gram103_left_eq box17503_9_gram103_right_eq box17503_9_gram104_checked box17503_9_gram105_checked

def box17503_9_gram89 : Tree 11 := .split 1 0x8431 8 10 (-123071375937893) box17503_9_gram90 box17503_9_gram103
private theorem box17503_9_gram89_checked : box17503_9_gram89.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram81_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram89_run box17503_9_gram89_left_eq box17503_9_gram89_right_eq box17503_9_gram90_checked box17503_9_gram103_checked

def box17503_9_gram81 : Tree 11 := .split 0 0x0 1 8 (149737229246834) box17503_9_gram82 box17503_9_gram89
theorem box17503_9_gram81_checked : box17503_9_gram81.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram35_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram81_run box17503_9_gram81_left_eq box17503_9_gram81_right_eq box17503_9_gram82_checked box17503_9_gram89_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
