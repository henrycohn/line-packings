module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box15.Bounds

/-! # Gram checks for row 30373 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30373_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram85_left.bind (run row30373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30373_15_gram86_run0 : Option (Grid 12) := box30373_15_gram86_run0Rows.map Grid.ofRows
private theorem box30373_15_gram86_run0_eq : (box30373_15_gram85_left.bind (run row30373Orientation.signs 1 0x2150)) = box30373_15_gram86_run0 := by decide +kernel

private theorem box30373_15_gram86_run : box30373_15_gram85_left.bind (run row30373Orientation.signs 1 0x2150) = box30373_15_gram86_run0 :=
  box30373_15_gram86_run0_eq

private def box30373_15_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram86_run0 0 0 0 9 (199812808190388) false).map Grid.toRows)
private def box30373_15_gram86_left : Option (Grid 12) := box30373_15_gram86_leftRows.map Grid.ofRows
private theorem box30373_15_gram86_left_eq : splitChild? row30373Orientation.signs box30373_15_gram86_run0 0 0 0 9 (199812808190388) false = box30373_15_gram86_left := by decide +kernel

private def box30373_15_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram86_run0 0 0 0 9 (199812808190388) true).map Grid.toRows)
private def box30373_15_gram86_right : Option (Grid 12) := box30373_15_gram86_rightRows.map Grid.ofRows
private theorem box30373_15_gram86_right_eq : splitChild? row30373Orientation.signs box30373_15_gram86_run0 0 0 0 9 (199812808190388) true = box30373_15_gram86_right := by decide +kernel

private def box30373_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram86_left.bind (run row30373Orientation.signs 6 0x958398539152987095109210))).map Grid.toRows)
private def box30373_15_gram87_run0 : Option (Grid 12) := box30373_15_gram87_run0Rows.map Grid.ofRows
private theorem box30373_15_gram87_run0_eq : (box30373_15_gram86_left.bind (run row30373Orientation.signs 6 0x958398539152987095109210)) = box30373_15_gram87_run0 := by decide +kernel

private theorem box30373_15_gram87_run : box30373_15_gram86_left.bind (run row30373Orientation.signs 6 0x958398539152987095109210) = box30373_15_gram87_run0 :=
  box30373_15_gram87_run0_eq

private def box30373_15_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram87_run0 0 0 0 5 (110034935388790) false).map Grid.toRows)
private def box30373_15_gram87_left : Option (Grid 12) := box30373_15_gram87_leftRows.map Grid.ofRows
private theorem box30373_15_gram87_left_eq : splitChild? row30373Orientation.signs box30373_15_gram87_run0 0 0 0 5 (110034935388790) false = box30373_15_gram87_left := by decide +kernel

private def box30373_15_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram87_run0 0 0 0 5 (110034935388790) true).map Grid.toRows)
private def box30373_15_gram87_right : Option (Grid 12) := box30373_15_gram87_rightRows.map Grid.ofRows
private theorem box30373_15_gram87_right_eq : splitChild? row30373Orientation.signs box30373_15_gram87_run0 0 0 0 5 (110034935388790) true = box30373_15_gram87_right := by decide +kernel

private def box30373_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram87_left.bind (run row30373Orientation.signs 3 0x905191509530))).map Grid.toRows)
private def box30373_15_gram88_run0 : Option (Grid 12) := box30373_15_gram88_run0Rows.map Grid.ofRows
private theorem box30373_15_gram88_run0_eq : (box30373_15_gram87_left.bind (run row30373Orientation.signs 3 0x905191509530)) = box30373_15_gram88_run0 := by decide +kernel

private theorem box30373_15_gram88_run : box30373_15_gram87_left.bind (run row30373Orientation.signs 3 0x905191509530) = box30373_15_gram88_run0 :=
  box30373_15_gram88_run0_eq

def box30373_15_gram88 : Tree 12 := .close 3 0x905191509530
private theorem box30373_15_gram88_checked : box30373_15_gram88.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram87_left = true :=
  Tree.checkToFrom_close_eq box30373_15_gram88_run (by decide +kernel)

private def box30373_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram87_right.bind (run row30373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30373_15_gram89_run0 : Option (Grid 12) := box30373_15_gram89_run0Rows.map Grid.ofRows
private theorem box30373_15_gram89_run0_eq : (box30373_15_gram87_right.bind (run row30373Orientation.signs 1 0x2150)) = box30373_15_gram89_run0 := by decide +kernel

private theorem box30373_15_gram89_run : box30373_15_gram87_right.bind (run row30373Orientation.signs 1 0x2150) = box30373_15_gram89_run0 :=
  box30373_15_gram89_run0_eq

private def box30373_15_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram89_run0 0 0 0 9 (194869783460863) false).map Grid.toRows)
private def box30373_15_gram89_left : Option (Grid 12) := box30373_15_gram89_leftRows.map Grid.ofRows
private theorem box30373_15_gram89_left_eq : splitChild? row30373Orientation.signs box30373_15_gram89_run0 0 0 0 9 (194869783460863) false = box30373_15_gram89_left := by decide +kernel

private def box30373_15_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram89_run0 0 0 0 9 (194869783460863) true).map Grid.toRows)
private def box30373_15_gram89_right : Option (Grid 12) := box30373_15_gram89_rightRows.map Grid.ofRows
private theorem box30373_15_gram89_right_eq : splitChild? row30373Orientation.signs box30373_15_gram89_run0 0 0 0 9 (194869783460863) true = box30373_15_gram89_right := by decide +kernel

private def box30373_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram89_left.bind (run row30373Orientation.signs 32 0xa297a2b6a954a573a3424391543142315490ba80a58032503150b098a597a397b297b097a097a276769572953295a08484938093709340939783985343914091319092509150953095109210))).map Grid.toRows)
private def box30373_15_gram90_run0 : Option (Grid 12) := box30373_15_gram90_run0Rows.map Grid.ofRows
private theorem box30373_15_gram90_run0_eq : (box30373_15_gram89_left.bind (run row30373Orientation.signs 32 0xa297a2b6a954a573a3424391543142315490ba80a58032503150b098a597a397b297b097a097a276769572953295a08484938093709340939783985343914091319092509150953095109210)) = box30373_15_gram90_run0 := by decide +kernel

private def box30373_15_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram90_run0.bind (run row30373Orientation.signs 6 0xa297a2b6a954a573a3424391))).map Grid.toRows)
private def box30373_15_gram90_run32 : Option (Grid 12) := box30373_15_gram90_run32Rows.map Grid.ofRows
private theorem box30373_15_gram90_run32_eq : (box30373_15_gram90_run0.bind (run row30373Orientation.signs 6 0xa297a2b6a954a573a3424391)) = box30373_15_gram90_run32 := by decide +kernel

private theorem box30373_15_gram90_run : box30373_15_gram89_left.bind (run row30373Orientation.signs 38 0xa297a2b6a954a573a3424391543142315490ba80a58032503150b098a597a397b297b097a097a276769572953295a08484938093709340939783985343914091319092509150953095109210) = box30373_15_gram90_run32 :=
  run_from_eq row30373Orientation.signs 32 6 0xa297a2b6a954a573a3424391543142315490ba80a58032503150b098a597a397b297b097a097a276769572953295a08484938093709340939783985343914091319092509150953095109210 box30373_15_gram90_run0_eq (box30373_15_gram90_run32_eq)

def box30373_15_gram90 : Tree 12 := .close 38 0xa297a2b6a954a573a3424391543142315490ba80a58032503150b098a597a397b297b097a097a276769572953295a08484938093709340939783985343914091319092509150953095109210
private theorem box30373_15_gram90_checked : box30373_15_gram90.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram89_left = true :=
  Tree.checkToFrom_close_eq box30373_15_gram90_run (by decide +kernel)

private theorem box30373_15_gram91_run : box30373_15_gram89_right.bind (run row30373Orientation.signs 0 0x0) = box30373_15_gram89_right :=
  run_from_zero row30373Orientation.signs 0 box30373_15_gram89_right

private def box30373_15_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram89_right 0 0 0 5 (113831136163460) false).map Grid.toRows)
private def box30373_15_gram91_left : Option (Grid 12) := box30373_15_gram91_leftRows.map Grid.ofRows
private theorem box30373_15_gram91_left_eq : splitChild? row30373Orientation.signs box30373_15_gram89_right 0 0 0 5 (113831136163460) false = box30373_15_gram91_left := by decide +kernel

private def box30373_15_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram89_right 0 0 0 5 (113831136163460) true).map Grid.toRows)
private def box30373_15_gram91_right : Option (Grid 12) := box30373_15_gram91_rightRows.map Grid.ofRows
private theorem box30373_15_gram91_right_eq : splitChild? row30373Orientation.signs box30373_15_gram89_right 0 0 0 5 (113831136163460) true = box30373_15_gram91_right := by decide +kernel

private def box30373_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram91_left.bind (run row30373Orientation.signs 2 0x95309510))).map Grid.toRows)
private def box30373_15_gram92_run0 : Option (Grid 12) := box30373_15_gram92_run0Rows.map Grid.ofRows
private theorem box30373_15_gram92_run0_eq : (box30373_15_gram91_left.bind (run row30373Orientation.signs 2 0x95309510)) = box30373_15_gram92_run0 := by decide +kernel

private theorem box30373_15_gram92_run : box30373_15_gram91_left.bind (run row30373Orientation.signs 2 0x95309510) = box30373_15_gram92_run0 :=
  box30373_15_gram92_run0_eq

def box30373_15_gram92 : Tree 12 := .close 2 0x95309510
private theorem box30373_15_gram92_checked : box30373_15_gram92.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram91_left = true :=
  Tree.checkToFrom_close_eq box30373_15_gram92_run (by decide +kernel)

private def box30373_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram91_right.bind (run row30373Orientation.signs 2 0x90539510))).map Grid.toRows)
private def box30373_15_gram93_run0 : Option (Grid 12) := box30373_15_gram93_run0Rows.map Grid.ofRows
private theorem box30373_15_gram93_run0_eq : (box30373_15_gram91_right.bind (run row30373Orientation.signs 2 0x90539510)) = box30373_15_gram93_run0 := by decide +kernel

private theorem box30373_15_gram93_run : box30373_15_gram91_right.bind (run row30373Orientation.signs 2 0x90539510) = box30373_15_gram93_run0 :=
  box30373_15_gram93_run0_eq

private def box30373_15_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram93_run0 0 0 0 9 (197499778565763) false).map Grid.toRows)
private def box30373_15_gram93_left : Option (Grid 12) := box30373_15_gram93_leftRows.map Grid.ofRows
private theorem box30373_15_gram93_left_eq : splitChild? row30373Orientation.signs box30373_15_gram93_run0 0 0 0 9 (197499778565763) false = box30373_15_gram93_left := by decide +kernel

private def box30373_15_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram93_run0 0 0 0 9 (197499778565763) true).map Grid.toRows)
private def box30373_15_gram93_right : Option (Grid 12) := box30373_15_gram93_rightRows.map Grid.ofRows
private theorem box30373_15_gram93_right_eq : splitChild? row30373Orientation.signs box30373_15_gram93_run0 0 0 0 9 (197499778565763) true = box30373_15_gram93_right := by decide +kernel

private def box30373_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram93_left.bind (run row30373Orientation.signs 2 0x95309510))).map Grid.toRows)
private def box30373_15_gram94_run0 : Option (Grid 12) := box30373_15_gram94_run0Rows.map Grid.ofRows
private theorem box30373_15_gram94_run0_eq : (box30373_15_gram93_left.bind (run row30373Orientation.signs 2 0x95309510)) = box30373_15_gram94_run0 := by decide +kernel

private theorem box30373_15_gram94_run : box30373_15_gram93_left.bind (run row30373Orientation.signs 2 0x95309510) = box30373_15_gram94_run0 :=
  box30373_15_gram94_run0_eq

def box30373_15_gram94 : Tree 12 := .close 2 0x95309510
private theorem box30373_15_gram94_checked : box30373_15_gram94.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram93_left = true :=
  Tree.checkToFrom_close_eq box30373_15_gram94_run (by decide +kernel)

private def box30373_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram93_right.bind (run row30373Orientation.signs 2 0x93509530))).map Grid.toRows)
private def box30373_15_gram95_run0 : Option (Grid 12) := box30373_15_gram95_run0Rows.map Grid.ofRows
private theorem box30373_15_gram95_run0_eq : (box30373_15_gram93_right.bind (run row30373Orientation.signs 2 0x93509530)) = box30373_15_gram95_run0 := by decide +kernel

private theorem box30373_15_gram95_run : box30373_15_gram93_right.bind (run row30373Orientation.signs 2 0x93509530) = box30373_15_gram95_run0 :=
  box30373_15_gram95_run0_eq

def box30373_15_gram95 : Tree 12 := .close 2 0x93509530
private theorem box30373_15_gram95_checked : box30373_15_gram95.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram93_right = true :=
  Tree.checkToFrom_close_eq box30373_15_gram95_run (by decide +kernel)

def box30373_15_gram93 : Tree 12 := .split 2 0x90539510 0 9 (197499778565763) box30373_15_gram94 box30373_15_gram95
private theorem box30373_15_gram93_checked : box30373_15_gram93.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram91_right = true :=
  Tree.checkToFrom_split_eq box30373_15_gram93_run box30373_15_gram93_left_eq box30373_15_gram93_right_eq box30373_15_gram94_checked box30373_15_gram95_checked

def box30373_15_gram91 : Tree 12 := .split 0 0x0 0 5 (113831136163460) box30373_15_gram92 box30373_15_gram93
private theorem box30373_15_gram91_checked : box30373_15_gram91.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram89_right = true :=
  Tree.checkToFrom_split_eq box30373_15_gram91_run box30373_15_gram91_left_eq box30373_15_gram91_right_eq box30373_15_gram92_checked box30373_15_gram93_checked

def box30373_15_gram89 : Tree 12 := .split 1 0x2150 0 9 (194869783460863) box30373_15_gram90 box30373_15_gram91
private theorem box30373_15_gram89_checked : box30373_15_gram89.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram87_right = true :=
  Tree.checkToFrom_split_eq box30373_15_gram89_run box30373_15_gram89_left_eq box30373_15_gram89_right_eq box30373_15_gram90_checked box30373_15_gram91_checked

def box30373_15_gram87 : Tree 12 := .split 6 0x958398539152987095109210 0 5 (110034935388790) box30373_15_gram88 box30373_15_gram89
private theorem box30373_15_gram87_checked : box30373_15_gram87.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram86_left = true :=
  Tree.checkToFrom_split_eq box30373_15_gram87_run box30373_15_gram87_left_eq box30373_15_gram87_right_eq box30373_15_gram88_checked box30373_15_gram89_checked

private def box30373_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram86_right.bind (run row30373Orientation.signs 2 0x92109130))).map Grid.toRows)
private def box30373_15_gram96_run0 : Option (Grid 12) := box30373_15_gram96_run0Rows.map Grid.ofRows
private theorem box30373_15_gram96_run0_eq : (box30373_15_gram86_right.bind (run row30373Orientation.signs 2 0x92109130)) = box30373_15_gram96_run0 := by decide +kernel

private theorem box30373_15_gram96_run : box30373_15_gram86_right.bind (run row30373Orientation.signs 2 0x92109130) = box30373_15_gram96_run0 :=
  box30373_15_gram96_run0_eq

private def box30373_15_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram96_run0 0 0 0 5 (110034935388790) false).map Grid.toRows)
private def box30373_15_gram96_left : Option (Grid 12) := box30373_15_gram96_leftRows.map Grid.ofRows
private theorem box30373_15_gram96_left_eq : splitChild? row30373Orientation.signs box30373_15_gram96_run0 0 0 0 5 (110034935388790) false = box30373_15_gram96_left := by decide +kernel

private def box30373_15_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram96_run0 0 0 0 5 (110034935388790) true).map Grid.toRows)
private def box30373_15_gram96_right : Option (Grid 12) := box30373_15_gram96_rightRows.map Grid.ofRows
private theorem box30373_15_gram96_right_eq : splitChild? row30373Orientation.signs box30373_15_gram96_run0 0 0 0 5 (110034935388790) true = box30373_15_gram96_right := by decide +kernel

private def box30373_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram96_left.bind (run row30373Orientation.signs 2 0x95309510))).map Grid.toRows)
private def box30373_15_gram97_run0 : Option (Grid 12) := box30373_15_gram97_run0Rows.map Grid.ofRows
private theorem box30373_15_gram97_run0_eq : (box30373_15_gram96_left.bind (run row30373Orientation.signs 2 0x95309510)) = box30373_15_gram97_run0 := by decide +kernel

private theorem box30373_15_gram97_run : box30373_15_gram96_left.bind (run row30373Orientation.signs 2 0x95309510) = box30373_15_gram97_run0 :=
  box30373_15_gram97_run0_eq

def box30373_15_gram97 : Tree 12 := .close 2 0x95309510
private theorem box30373_15_gram97_checked : box30373_15_gram97.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram96_left = true :=
  Tree.checkToFrom_close_eq box30373_15_gram97_run (by decide +kernel)

private def box30373_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram96_right.bind (run row30373Orientation.signs 5 0x98709150915221509510))).map Grid.toRows)
private def box30373_15_gram98_run0 : Option (Grid 12) := box30373_15_gram98_run0Rows.map Grid.ofRows
private theorem box30373_15_gram98_run0_eq : (box30373_15_gram96_right.bind (run row30373Orientation.signs 5 0x98709150915221509510)) = box30373_15_gram98_run0 := by decide +kernel

private theorem box30373_15_gram98_run : box30373_15_gram96_right.bind (run row30373Orientation.signs 5 0x98709150915221509510) = box30373_15_gram98_run0 :=
  box30373_15_gram98_run0_eq

private def box30373_15_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram98_run0 0 0 0 9 (204755832919913) false).map Grid.toRows)
private def box30373_15_gram98_left : Option (Grid 12) := box30373_15_gram98_leftRows.map Grid.ofRows
private theorem box30373_15_gram98_left_eq : splitChild? row30373Orientation.signs box30373_15_gram98_run0 0 0 0 9 (204755832919913) false = box30373_15_gram98_left := by decide +kernel

private def box30373_15_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram98_run0 0 0 0 9 (204755832919913) true).map Grid.toRows)
private def box30373_15_gram98_right : Option (Grid 12) := box30373_15_gram98_rightRows.map Grid.ofRows
private theorem box30373_15_gram98_right_eq : splitChild? row30373Orientation.signs box30373_15_gram98_run0 0 0 0 9 (204755832919913) true = box30373_15_gram98_right := by decide +kernel

private def box30373_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram98_left.bind (run row30373Orientation.signs 3 0x921042104093))).map Grid.toRows)
private def box30373_15_gram99_run0 : Option (Grid 12) := box30373_15_gram99_run0Rows.map Grid.ofRows
private theorem box30373_15_gram99_run0_eq : (box30373_15_gram98_left.bind (run row30373Orientation.signs 3 0x921042104093)) = box30373_15_gram99_run0 := by decide +kernel

private theorem box30373_15_gram99_run : box30373_15_gram98_left.bind (run row30373Orientation.signs 3 0x921042104093) = box30373_15_gram99_run0 :=
  box30373_15_gram99_run0_eq

private def box30373_15_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram99_run0 0 0 0 5 (113831136163460) false).map Grid.toRows)
private def box30373_15_gram99_left : Option (Grid 12) := box30373_15_gram99_leftRows.map Grid.ofRows
private theorem box30373_15_gram99_left_eq : splitChild? row30373Orientation.signs box30373_15_gram99_run0 0 0 0 5 (113831136163460) false = box30373_15_gram99_left := by decide +kernel

private def box30373_15_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram99_run0 0 0 0 5 (113831136163460) true).map Grid.toRows)
private def box30373_15_gram99_right : Option (Grid 12) := box30373_15_gram99_rightRows.map Grid.ofRows
private theorem box30373_15_gram99_right_eq : splitChild? row30373Orientation.signs box30373_15_gram99_run0 0 0 0 5 (113831136163460) true = box30373_15_gram99_right := by decide +kernel

private def box30373_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram99_left.bind (run row30373Orientation.signs 1 0x9530))).map Grid.toRows)
private def box30373_15_gram100_run0 : Option (Grid 12) := box30373_15_gram100_run0Rows.map Grid.ofRows
private theorem box30373_15_gram100_run0_eq : (box30373_15_gram99_left.bind (run row30373Orientation.signs 1 0x9530)) = box30373_15_gram100_run0 := by decide +kernel

private theorem box30373_15_gram100_run : box30373_15_gram99_left.bind (run row30373Orientation.signs 1 0x9530) = box30373_15_gram100_run0 :=
  box30373_15_gram100_run0_eq

def box30373_15_gram100 : Tree 12 := .close 1 0x9530
private theorem box30373_15_gram100_checked : box30373_15_gram100.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram99_left = true :=
  Tree.checkToFrom_close_eq box30373_15_gram100_run (by decide +kernel)

private def box30373_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram99_right.bind (run row30373Orientation.signs 30 0x72a6a274745376b27492439254314231b780325031509210b297b0977295809370939853975343924291325142313190925032509150215095309510))).map Grid.toRows)
private def box30373_15_gram101_run0 : Option (Grid 12) := box30373_15_gram101_run0Rows.map Grid.ofRows
private theorem box30373_15_gram101_run0_eq : (box30373_15_gram99_right.bind (run row30373Orientation.signs 30 0x72a6a274745376b27492439254314231b780325031509210b297b0977295809370939853975343924291325142313190925032509150215095309510)) = box30373_15_gram101_run0 := by decide +kernel

private theorem box30373_15_gram101_run : box30373_15_gram99_right.bind (run row30373Orientation.signs 30 0x72a6a274745376b27492439254314231b780325031509210b297b0977295809370939853975343924291325142313190925032509150215095309510) = box30373_15_gram101_run0 :=
  box30373_15_gram101_run0_eq

def box30373_15_gram101 : Tree 12 := .close 30 0x72a6a274745376b27492439254314231b780325031509210b297b0977295809370939853975343924291325142313190925032509150215095309510
private theorem box30373_15_gram101_checked : box30373_15_gram101.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram99_right = true :=
  Tree.checkToFrom_close_eq box30373_15_gram101_run (by decide +kernel)

def box30373_15_gram99 : Tree 12 := .split 3 0x921042104093 0 5 (113831136163460) box30373_15_gram100 box30373_15_gram101
private theorem box30373_15_gram99_checked : box30373_15_gram99.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram98_left = true :=
  Tree.checkToFrom_split_eq box30373_15_gram99_run box30373_15_gram99_left_eq box30373_15_gram99_right_eq box30373_15_gram100_checked box30373_15_gram101_checked

private def box30373_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram98_right.bind (run row30373Orientation.signs 28 0x42a7a2b672954295749254314231ba703250315054109210b798b297b097a097729532957093409398539753439131909250915095309510))).map Grid.toRows)
private def box30373_15_gram102_run0 : Option (Grid 12) := box30373_15_gram102_run0Rows.map Grid.ofRows
private theorem box30373_15_gram102_run0_eq : (box30373_15_gram98_right.bind (run row30373Orientation.signs 28 0x42a7a2b672954295749254314231ba703250315054109210b798b297b097a097729532957093409398539753439131909250915095309510)) = box30373_15_gram102_run0 := by decide +kernel

private theorem box30373_15_gram102_run : box30373_15_gram98_right.bind (run row30373Orientation.signs 28 0x42a7a2b672954295749254314231ba703250315054109210b798b297b097a097729532957093409398539753439131909250915095309510) = box30373_15_gram102_run0 :=
  box30373_15_gram102_run0_eq

def box30373_15_gram102 : Tree 12 := .close 28 0x42a7a2b672954295749254314231ba703250315054109210b798b297b097a097729532957093409398539753439131909250915095309510
private theorem box30373_15_gram102_checked : box30373_15_gram102.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram98_right = true :=
  Tree.checkToFrom_close_eq box30373_15_gram102_run (by decide +kernel)

def box30373_15_gram98 : Tree 12 := .split 5 0x98709150915221509510 0 9 (204755832919913) box30373_15_gram99 box30373_15_gram102
private theorem box30373_15_gram98_checked : box30373_15_gram98.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram96_right = true :=
  Tree.checkToFrom_split_eq box30373_15_gram98_run box30373_15_gram98_left_eq box30373_15_gram98_right_eq box30373_15_gram99_checked box30373_15_gram102_checked

def box30373_15_gram96 : Tree 12 := .split 2 0x92109130 0 5 (110034935388790) box30373_15_gram97 box30373_15_gram98
private theorem box30373_15_gram96_checked : box30373_15_gram96.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram86_right = true :=
  Tree.checkToFrom_split_eq box30373_15_gram96_run box30373_15_gram96_left_eq box30373_15_gram96_right_eq box30373_15_gram97_checked box30373_15_gram98_checked

def box30373_15_gram86 : Tree 12 := .split 1 0x2150 0 9 (199812808190388) box30373_15_gram87 box30373_15_gram96
theorem box30373_15_gram86_checked : box30373_15_gram86.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram85_left = true :=
  Tree.checkToFrom_split_eq box30373_15_gram86_run box30373_15_gram86_left_eq box30373_15_gram86_right_eq box30373_15_gram87_checked box30373_15_gram96_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
