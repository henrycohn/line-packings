module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

/-! # Gram checks for row 17503 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_0_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram429_right.bind (run row17503Orientation.signs 1 0x75a8))).map Grid.toRows)
private def box17503_0_gram449_run0 : Option (Grid 11) := box17503_0_gram449_run0Rows.map Grid.ofRows
private theorem box17503_0_gram449_run0_eq : (box17503_0_gram429_right.bind (run row17503Orientation.signs 1 0x75a8)) = box17503_0_gram449_run0 := by decide +kernel

private theorem box17503_0_gram449_run : box17503_0_gram429_right.bind (run row17503Orientation.signs 1 0x75a8) = box17503_0_gram449_run0 :=
  box17503_0_gram449_run0_eq

private def box17503_0_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram449_run0 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram449_left : Option (Grid 11) := box17503_0_gram449_leftRows.map Grid.ofRows
private theorem box17503_0_gram449_left_eq : splitChild? row17503Orientation.signs box17503_0_gram449_run0 0 0 1 8 (169508286910362) false = box17503_0_gram449_left := by decide +kernel

private def box17503_0_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram449_run0 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram449_right : Option (Grid 11) := box17503_0_gram449_rightRows.map Grid.ofRows
private theorem box17503_0_gram449_right_eq : splitChild? row17503Orientation.signs box17503_0_gram449_run0 0 0 1 8 (169508286910362) true = box17503_0_gram449_right := by decide +kernel

private def box17503_0_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram449_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_0_gram450_run0 : Option (Grid 11) := box17503_0_gram450_run0Rows.map Grid.ofRows
private theorem box17503_0_gram450_run0_eq : (box17503_0_gram449_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_0_gram450_run0 := by decide +kernel

private theorem box17503_0_gram450_run : box17503_0_gram449_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_0_gram450_run0 :=
  box17503_0_gram450_run0_eq

private def box17503_0_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram450_run0 0 0 1 10 (103602928984982) false).map Grid.toRows)
private def box17503_0_gram450_left : Option (Grid 11) := box17503_0_gram450_leftRows.map Grid.ofRows
private theorem box17503_0_gram450_left_eq : splitChild? row17503Orientation.signs box17503_0_gram450_run0 0 0 1 10 (103602928984982) false = box17503_0_gram450_left := by decide +kernel

private def box17503_0_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram450_run0 0 0 1 10 (103602928984982) true).map Grid.toRows)
private def box17503_0_gram450_right : Option (Grid 11) := box17503_0_gram450_rightRows.map Grid.ofRows
private theorem box17503_0_gram450_right_eq : splitChild? row17503Orientation.signs box17503_0_gram450_run0 0 0 1 10 (103602928984982) true = box17503_0_gram450_right := by decide +kernel

private def box17503_0_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram450_left.bind (run row17503Orientation.signs 5 0x54a1a03151a8a381a371))).map Grid.toRows)
private def box17503_0_gram451_run0 : Option (Grid 11) := box17503_0_gram451_run0Rows.map Grid.ofRows
private theorem box17503_0_gram451_run0_eq : (box17503_0_gram450_left.bind (run row17503Orientation.signs 5 0x54a1a03151a8a381a371)) = box17503_0_gram451_run0 := by decide +kernel

private theorem box17503_0_gram451_run : box17503_0_gram450_left.bind (run row17503Orientation.signs 5 0x54a1a03151a8a381a371) = box17503_0_gram451_run0 :=
  box17503_0_gram451_run0_eq

private def box17503_0_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram451_run0 0 0 8 10 (-103602928984983) false).map Grid.toRows)
private def box17503_0_gram451_left : Option (Grid 11) := box17503_0_gram451_leftRows.map Grid.ofRows
private theorem box17503_0_gram451_left_eq : splitChild? row17503Orientation.signs box17503_0_gram451_run0 0 0 8 10 (-103602928984983) false = box17503_0_gram451_left := by decide +kernel

private def box17503_0_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram451_run0 0 0 8 10 (-103602928984983) true).map Grid.toRows)
private def box17503_0_gram451_right : Option (Grid 11) := box17503_0_gram451_rightRows.map Grid.ofRows
private theorem box17503_0_gram451_right_eq : splitChild? row17503Orientation.signs box17503_0_gram451_run0 0 0 8 10 (-103602928984983) true = box17503_0_gram451_right := by decide +kernel

private def box17503_0_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram451_left.bind (run row17503Orientation.signs 8 0x312021a932a89276a285a97474a19781a3717251873182a087a571a4745375a154a14381a081a251a03153a891a851a882a584a1a381))).map Grid.toRows)
private def box17503_0_gram452_run0 : Option (Grid 11) := box17503_0_gram452_run0Rows.map Grid.ofRows
private theorem box17503_0_gram452_run0_eq : (box17503_0_gram451_left.bind (run row17503Orientation.signs 8 0x312021a932a89276a285a97474a19781a3717251873182a087a571a4745375a154a14381a081a251a03153a891a851a882a584a1a381)) = box17503_0_gram452_run0 := by decide +kernel

private def box17503_0_gram452_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram452_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a285a97474a19781a3717251873182a087a571a4745375a154a14381a081))).map Grid.toRows)
private def box17503_0_gram452_run8 : Option (Grid 11) := box17503_0_gram452_run8Rows.map Grid.ofRows
private theorem box17503_0_gram452_run8_eq : (box17503_0_gram452_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a285a97474a19781a3717251873182a087a571a4745375a154a14381a081)) = box17503_0_gram452_run8 := by decide +kernel

private def box17503_0_gram452_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram452_run8.bind (run row17503Orientation.signs 8 0x312021a932a89276a285a97474a19781a37172518731))).map Grid.toRows)
private def box17503_0_gram452_run16 : Option (Grid 11) := box17503_0_gram452_run16Rows.map Grid.ofRows
private theorem box17503_0_gram452_run16_eq : (box17503_0_gram452_run8.bind (run row17503Orientation.signs 8 0x312021a932a89276a285a97474a19781a37172518731)) = box17503_0_gram452_run16 := by decide +kernel

private def box17503_0_gram452_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram452_run16.bind (run row17503Orientation.signs 3 0x312021a932a8))).map Grid.toRows)
private def box17503_0_gram452_run24 : Option (Grid 11) := box17503_0_gram452_run24Rows.map Grid.ofRows
private theorem box17503_0_gram452_run24_eq : (box17503_0_gram452_run16.bind (run row17503Orientation.signs 3 0x312021a932a8)) = box17503_0_gram452_run24 := by decide +kernel

private theorem box17503_0_gram452_run : box17503_0_gram451_left.bind (run row17503Orientation.signs 27 0x312021a932a89276a285a97474a19781a3717251873182a087a571a4745375a154a14381a081a251a03153a891a851a882a584a1a381) = box17503_0_gram452_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x312021a932a89276a285a97474a19781a3717251873182a087a571a4745375a154a14381a081a251a03153a891a851a882a584a1a381 box17503_0_gram452_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x312021a932a89276a285a97474a19781a3717251873182a087a571a4745375a154a14381a081 box17503_0_gram452_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x312021a932a89276a285a97474a19781a37172518731 box17503_0_gram452_run16_eq (box17503_0_gram452_run24_eq)))

def box17503_0_gram452 : Tree 11 := .close 27 0x312021a932a89276a285a97474a19781a3717251873182a087a571a4745375a154a14381a081a251a03153a891a851a882a584a1a381
private theorem box17503_0_gram452_checked : box17503_0_gram452.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram451_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram452_run (by decide +kernel)

private def box17503_0_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram451_right.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285a97475a1873182a097a471a474a17451a25175a851a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_0_gram453_run0 : Option (Grid 11) := box17503_0_gram453_run0Rows.map Grid.ofRows
private theorem box17503_0_gram453_run0_eq : (box17503_0_gram451_right.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285a97475a1873182a097a471a474a17451a25175a851a8918487a384a1a381a081)) = box17503_0_gram453_run0 := by decide +kernel

private def box17503_0_gram453_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram453_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285a97475a1873182a097a471a474a17451))).map Grid.toRows)
private def box17503_0_gram453_run8 : Option (Grid 11) := box17503_0_gram453_run8Rows.map Grid.ofRows
private theorem box17503_0_gram453_run8_eq : (box17503_0_gram453_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285a97475a1873182a097a471a474a17451)) = box17503_0_gram453_run8 := by decide +kernel

private def box17503_0_gram453_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram453_run8.bind (run row17503Orientation.signs 6 0xa21021a9a0879276a2857285))).map Grid.toRows)
private def box17503_0_gram453_run16 : Option (Grid 11) := box17503_0_gram453_run16Rows.map Grid.ofRows
private theorem box17503_0_gram453_run16_eq : (box17503_0_gram453_run8.bind (run row17503Orientation.signs 6 0xa21021a9a0879276a2857285)) = box17503_0_gram453_run16 := by decide +kernel

private theorem box17503_0_gram453_run : box17503_0_gram451_right.bind (run row17503Orientation.signs 22 0xa21021a9a0879276a2857285a97475a1873182a097a471a474a17451a25175a851a8918487a384a1a381a081) = box17503_0_gram453_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa21021a9a0879276a2857285a97475a1873182a097a471a474a17451a25175a851a8918487a384a1a381a081 box17503_0_gram453_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa21021a9a0879276a2857285a97475a1873182a097a471a474a17451 box17503_0_gram453_run8_eq (box17503_0_gram453_run16_eq))

def box17503_0_gram453 : Tree 11 := .close 22 0xa21021a9a0879276a2857285a97475a1873182a097a471a474a17451a25175a851a8918487a384a1a381a081
private theorem box17503_0_gram453_checked : box17503_0_gram453.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram451_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram453_run (by decide +kernel)

def box17503_0_gram451 : Tree 11 := .split 5 0x54a1a03151a8a381a371 8 10 (-103602928984983) box17503_0_gram452 box17503_0_gram453
private theorem box17503_0_gram451_checked : box17503_0_gram451.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram450_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram451_run box17503_0_gram451_left_eq box17503_0_gram451_right_eq box17503_0_gram452_checked box17503_0_gram453_checked

private def box17503_0_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram450_right.bind (run row17503Orientation.signs 5 0x54a151a891a451a4a371))).map Grid.toRows)
private def box17503_0_gram454_run0 : Option (Grid 11) := box17503_0_gram454_run0Rows.map Grid.ofRows
private theorem box17503_0_gram454_run0_eq : (box17503_0_gram450_right.bind (run row17503Orientation.signs 5 0x54a151a891a451a4a371)) = box17503_0_gram454_run0 := by decide +kernel

private theorem box17503_0_gram454_run : box17503_0_gram450_right.bind (run row17503Orientation.signs 5 0x54a151a891a451a4a371) = box17503_0_gram454_run0 :=
  box17503_0_gram454_run0_eq

private def box17503_0_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram454_run0 0 0 8 10 (-103602928984983) false).map Grid.toRows)
private def box17503_0_gram454_left : Option (Grid 11) := box17503_0_gram454_leftRows.map Grid.ofRows
private theorem box17503_0_gram454_left_eq : splitChild? row17503Orientation.signs box17503_0_gram454_run0 0 0 8 10 (-103602928984983) false = box17503_0_gram454_left := by decide +kernel

private def box17503_0_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram454_run0 0 0 8 10 (-103602928984983) true).map Grid.toRows)
private def box17503_0_gram454_right : Option (Grid 11) := box17503_0_gram454_rightRows.map Grid.ofRows
private theorem box17503_0_gram454_right_eq : splitChild? row17503Orientation.signs box17503_0_gram454_run0 0 0 8 10 (-103602928984983) true = box17503_0_gram454_right := by decide +kernel

private def box17503_0_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram454_left.bind (run row17503Orientation.signs 8 0x71a474a1745375a154a14381a03153a851a884a1a381))).map Grid.toRows)
private def box17503_0_gram455_run0 : Option (Grid 11) := box17503_0_gram455_run0Rows.map Grid.ofRows
private theorem box17503_0_gram455_run0_eq : (box17503_0_gram454_left.bind (run row17503Orientation.signs 8 0x71a474a1745375a154a14381a03153a851a884a1a381)) = box17503_0_gram455_run0 := by decide +kernel

private def box17503_0_gram455_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram455_run0.bind (run row17503Orientation.signs 3 0x71a474a17453))).map Grid.toRows)
private def box17503_0_gram455_run8 : Option (Grid 11) := box17503_0_gram455_run8Rows.map Grid.ofRows
private theorem box17503_0_gram455_run8_eq : (box17503_0_gram455_run0.bind (run row17503Orientation.signs 3 0x71a474a17453)) = box17503_0_gram455_run8 := by decide +kernel

private theorem box17503_0_gram455_run : box17503_0_gram454_left.bind (run row17503Orientation.signs 11 0x71a474a1745375a154a14381a03153a851a884a1a381) = box17503_0_gram455_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x71a474a1745375a154a14381a03153a851a884a1a381 box17503_0_gram455_run0_eq (box17503_0_gram455_run8_eq)

private def box17503_0_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram455_run8 0 0 1 8 (156938630867369) false).map Grid.toRows)
private def box17503_0_gram455_left : Option (Grid 11) := box17503_0_gram455_leftRows.map Grid.ofRows
private theorem box17503_0_gram455_left_eq : splitChild? row17503Orientation.signs box17503_0_gram455_run8 0 0 1 8 (156938630867369) false = box17503_0_gram455_left := by decide +kernel

private def box17503_0_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram455_run8 0 0 1 8 (156938630867369) true).map Grid.toRows)
private def box17503_0_gram455_right : Option (Grid 11) := box17503_0_gram455_rightRows.map Grid.ofRows
private theorem box17503_0_gram455_right_eq : splitChild? row17503Orientation.signs box17503_0_gram455_run8 0 0 1 8 (156938630867369) true = box17503_0_gram455_right := by decide +kernel

private def box17503_0_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram455_left.bind (run row17503Orientation.signs 8 0x927692a1a9819781a25172518731215075a851a850a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_0_gram456_run0 : Option (Grid 11) := box17503_0_gram456_run0Rows.map Grid.ofRows
private theorem box17503_0_gram456_run0_eq : (box17503_0_gram455_left.bind (run row17503Orientation.signs 8 0x927692a1a9819781a25172518731215075a851a850a8918487a384a1a381a0818031)) = box17503_0_gram456_run0 := by decide +kernel

private def box17503_0_gram456_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram456_run0.bind (run row17503Orientation.signs 8 0x927692a1a9819781a25172518731215075a8))).map Grid.toRows)
private def box17503_0_gram456_run8 : Option (Grid 11) := box17503_0_gram456_run8Rows.map Grid.ofRows
private theorem box17503_0_gram456_run8_eq : (box17503_0_gram456_run0.bind (run row17503Orientation.signs 8 0x927692a1a9819781a25172518731215075a8)) = box17503_0_gram456_run8 := by decide +kernel

private def box17503_0_gram456_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram456_run8.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_0_gram456_run16 : Option (Grid 11) := box17503_0_gram456_run16Rows.map Grid.ofRows
private theorem box17503_0_gram456_run16_eq : (box17503_0_gram456_run8.bind (run row17503Orientation.signs 1 0x9276)) = box17503_0_gram456_run16 := by decide +kernel

private theorem box17503_0_gram456_run : box17503_0_gram455_left.bind (run row17503Orientation.signs 17 0x927692a1a9819781a25172518731215075a851a850a8918487a384a1a381a0818031) = box17503_0_gram456_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x927692a1a9819781a25172518731215075a851a850a8918487a384a1a381a0818031 box17503_0_gram456_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x927692a1a9819781a25172518731215075a8 box17503_0_gram456_run8_eq (box17503_0_gram456_run16_eq))

def box17503_0_gram456 : Tree 11 := .close 17 0x927692a1a9819781a25172518731215075a851a850a8918487a384a1a381a0818031
private theorem box17503_0_gram456_checked : box17503_0_gram456.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram455_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram456_run (by decide +kernel)

private def box17503_0_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram455_right.bind (run row17503Orientation.signs 8 0x312032a921a99276a985a943954397a193814381a2517251a941215075a853a891a851a850a887a387a184a1a381a0818031))).map Grid.toRows)
private def box17503_0_gram457_run0 : Option (Grid 11) := box17503_0_gram457_run0Rows.map Grid.ofRows
private theorem box17503_0_gram457_run0_eq : (box17503_0_gram455_right.bind (run row17503Orientation.signs 8 0x312032a921a99276a985a943954397a193814381a2517251a941215075a853a891a851a850a887a387a184a1a381a0818031)) = box17503_0_gram457_run0 := by decide +kernel

private def box17503_0_gram457_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram457_run0.bind (run row17503Orientation.signs 8 0x312032a921a99276a985a943954397a193814381a2517251a941215075a853a891a8))).map Grid.toRows)
private def box17503_0_gram457_run8 : Option (Grid 11) := box17503_0_gram457_run8Rows.map Grid.ofRows
private theorem box17503_0_gram457_run8_eq : (box17503_0_gram457_run0.bind (run row17503Orientation.signs 8 0x312032a921a99276a985a943954397a193814381a2517251a941215075a853a891a8)) = box17503_0_gram457_run8 := by decide +kernel

private def box17503_0_gram457_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram457_run8.bind (run row17503Orientation.signs 8 0x312032a921a99276a985a943954397a19381))).map Grid.toRows)
private def box17503_0_gram457_run16 : Option (Grid 11) := box17503_0_gram457_run16Rows.map Grid.ofRows
private theorem box17503_0_gram457_run16_eq : (box17503_0_gram457_run8.bind (run row17503Orientation.signs 8 0x312032a921a99276a985a943954397a19381)) = box17503_0_gram457_run16 := by decide +kernel

private def box17503_0_gram457_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram457_run16.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_0_gram457_run24 : Option (Grid 11) := box17503_0_gram457_run24Rows.map Grid.ofRows
private theorem box17503_0_gram457_run24_eq : (box17503_0_gram457_run16.bind (run row17503Orientation.signs 1 0x3120)) = box17503_0_gram457_run24 := by decide +kernel

private theorem box17503_0_gram457_run : box17503_0_gram455_right.bind (run row17503Orientation.signs 25 0x312032a921a99276a985a943954397a193814381a2517251a941215075a853a891a851a850a887a387a184a1a381a0818031) = box17503_0_gram457_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x312032a921a99276a985a943954397a193814381a2517251a941215075a853a891a851a850a887a387a184a1a381a0818031 box17503_0_gram457_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x312032a921a99276a985a943954397a193814381a2517251a941215075a853a891a8 box17503_0_gram457_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x312032a921a99276a985a943954397a19381 box17503_0_gram457_run16_eq (box17503_0_gram457_run24_eq)))

def box17503_0_gram457 : Tree 11 := .close 25 0x312032a921a99276a985a943954397a193814381a2517251a941215075a853a891a851a850a887a387a184a1a381a0818031
private theorem box17503_0_gram457_checked : box17503_0_gram457.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram455_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram457_run (by decide +kernel)

def box17503_0_gram455 : Tree 11 := .split 11 0x71a474a1745375a154a14381a03153a851a884a1a381 1 8 (156938630867369) box17503_0_gram456 box17503_0_gram457
private theorem box17503_0_gram455_checked : box17503_0_gram455.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram454_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram455_run box17503_0_gram455_left_eq box17503_0_gram455_right_eq box17503_0_gram456_checked box17503_0_gram457_checked

private def box17503_0_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram454_right.bind (run row17503Orientation.signs 8 0x9183934242a12130321021a942969276a285a974978172514251873182a087a571a475a174a14381a0817451a251a03175a891a851a887a384a1a381))).map Grid.toRows)
private def box17503_0_gram458_run0 : Option (Grid 11) := box17503_0_gram458_run0Rows.map Grid.ofRows
private theorem box17503_0_gram458_run0_eq : (box17503_0_gram454_right.bind (run row17503Orientation.signs 8 0x9183934242a12130321021a942969276a285a974978172514251873182a087a571a475a174a14381a0817451a251a03175a891a851a887a384a1a381)) = box17503_0_gram458_run0 := by decide +kernel

private def box17503_0_gram458_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram458_run0.bind (run row17503Orientation.signs 8 0x9183934242a12130321021a942969276a285a974978172514251873182a087a571a475a174a14381a0817451))).map Grid.toRows)
private def box17503_0_gram458_run8 : Option (Grid 11) := box17503_0_gram458_run8Rows.map Grid.ofRows
private theorem box17503_0_gram458_run8_eq : (box17503_0_gram458_run0.bind (run row17503Orientation.signs 8 0x9183934242a12130321021a942969276a285a974978172514251873182a087a571a475a174a14381a0817451)) = box17503_0_gram458_run8 := by decide +kernel

private def box17503_0_gram458_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram458_run8.bind (run row17503Orientation.signs 8 0x9183934242a12130321021a942969276a285a9749781725142518731))).map Grid.toRows)
private def box17503_0_gram458_run16 : Option (Grid 11) := box17503_0_gram458_run16Rows.map Grid.ofRows
private theorem box17503_0_gram458_run16_eq : (box17503_0_gram458_run8.bind (run row17503Orientation.signs 8 0x9183934242a12130321021a942969276a285a9749781725142518731)) = box17503_0_gram458_run16 := by decide +kernel

private def box17503_0_gram458_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram458_run16.bind (run row17503Orientation.signs 6 0x9183934242a12130321021a9))).map Grid.toRows)
private def box17503_0_gram458_run24 : Option (Grid 11) := box17503_0_gram458_run24Rows.map Grid.ofRows
private theorem box17503_0_gram458_run24_eq : (box17503_0_gram458_run16.bind (run row17503Orientation.signs 6 0x9183934242a12130321021a9)) = box17503_0_gram458_run24 := by decide +kernel

private theorem box17503_0_gram458_run : box17503_0_gram454_right.bind (run row17503Orientation.signs 30 0x9183934242a12130321021a942969276a285a974978172514251873182a087a571a475a174a14381a0817451a251a03175a891a851a887a384a1a381) = box17503_0_gram458_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x9183934242a12130321021a942969276a285a974978172514251873182a087a571a475a174a14381a0817451a251a03175a891a851a887a384a1a381 box17503_0_gram458_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x9183934242a12130321021a942969276a285a974978172514251873182a087a571a475a174a14381a0817451 box17503_0_gram458_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x9183934242a12130321021a942969276a285a9749781725142518731 box17503_0_gram458_run16_eq (box17503_0_gram458_run24_eq)))

def box17503_0_gram458 : Tree 11 := .close 30 0x9183934242a12130321021a942969276a285a974978172514251873182a087a571a475a174a14381a0817451a251a03175a891a851a887a384a1a381
private theorem box17503_0_gram458_checked : box17503_0_gram458.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram454_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram458_run (by decide +kernel)

def box17503_0_gram454 : Tree 11 := .split 5 0x54a151a891a451a4a371 8 10 (-103602928984983) box17503_0_gram455 box17503_0_gram458
private theorem box17503_0_gram454_checked : box17503_0_gram454.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram450_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram454_run box17503_0_gram454_left_eq box17503_0_gram454_right_eq box17503_0_gram455_checked box17503_0_gram458_checked

def box17503_0_gram450 : Tree 11 := .split 1 0x8031 1 10 (103602928984982) box17503_0_gram451 box17503_0_gram454
private theorem box17503_0_gram450_checked : box17503_0_gram450.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram449_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram450_run box17503_0_gram450_left_eq box17503_0_gram450_right_eq box17503_0_gram451_checked box17503_0_gram454_checked

private def box17503_0_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram449_right.bind (run row17503Orientation.signs 3 0x51a884318031))).map Grid.toRows)
private def box17503_0_gram459_run0 : Option (Grid 11) := box17503_0_gram459_run0Rows.map Grid.ofRows
private theorem box17503_0_gram459_run0_eq : (box17503_0_gram449_right.bind (run row17503Orientation.signs 3 0x51a884318031)) = box17503_0_gram459_run0 := by decide +kernel

private theorem box17503_0_gram459_run : box17503_0_gram449_right.bind (run row17503Orientation.signs 3 0x51a884318031) = box17503_0_gram459_run0 :=
  box17503_0_gram459_run0_eq

private def box17503_0_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram459_run0 0 0 1 10 (103602928984982) false).map Grid.toRows)
private def box17503_0_gram459_left : Option (Grid 11) := box17503_0_gram459_leftRows.map Grid.ofRows
private theorem box17503_0_gram459_left_eq : splitChild? row17503Orientation.signs box17503_0_gram459_run0 0 0 1 10 (103602928984982) false = box17503_0_gram459_left := by decide +kernel

private def box17503_0_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram459_run0 0 0 1 10 (103602928984982) true).map Grid.toRows)
private def box17503_0_gram459_right : Option (Grid 11) := box17503_0_gram459_rightRows.map Grid.ofRows
private theorem box17503_0_gram459_right_eq : splitChild? row17503Orientation.signs box17503_0_gram459_run0 0 0 1 10 (103602928984982) true = box17503_0_gram459_right := by decide +kernel

private def box17503_0_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram459_left.bind (run row17503Orientation.signs 8 0x745354a1438153a851a875a184a1a371))).map Grid.toRows)
private def box17503_0_gram460_run0 : Option (Grid 11) := box17503_0_gram460_run0Rows.map Grid.ofRows
private theorem box17503_0_gram460_run0_eq : (box17503_0_gram459_left.bind (run row17503Orientation.signs 8 0x745354a1438153a851a875a184a1a371)) = box17503_0_gram460_run0 := by decide +kernel

private theorem box17503_0_gram460_run : box17503_0_gram459_left.bind (run row17503Orientation.signs 8 0x745354a1438153a851a875a184a1a371) = box17503_0_gram460_run0 :=
  box17503_0_gram460_run0_eq

private def box17503_0_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram460_run0 0 0 8 10 (-103602928984983) false).map Grid.toRows)
private def box17503_0_gram460_left : Option (Grid 11) := box17503_0_gram460_leftRows.map Grid.ofRows
private theorem box17503_0_gram460_left_eq : splitChild? row17503Orientation.signs box17503_0_gram460_run0 0 0 8 10 (-103602928984983) false = box17503_0_gram460_left := by decide +kernel

private def box17503_0_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram460_run0 0 0 8 10 (-103602928984983) true).map Grid.toRows)
private def box17503_0_gram460_right : Option (Grid 11) := box17503_0_gram460_rightRows.map Grid.ofRows
private theorem box17503_0_gram460_right_eq : splitChild? row17503Orientation.signs box17503_0_gram460_run0 0 0 8 10 (-103602928984983) true = box17503_0_gram460_right := by decide +kernel

private def box17503_0_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram460_left.bind (run row17503Orientation.signs 8 0x619453a864a774a1a37171a474a154a1745191a851a884a1))).map Grid.toRows)
private def box17503_0_gram461_run0 : Option (Grid 11) := box17503_0_gram461_run0Rows.map Grid.ofRows
private theorem box17503_0_gram461_run0_eq : (box17503_0_gram460_left.bind (run row17503Orientation.signs 8 0x619453a864a774a1a37171a474a154a1745191a851a884a1)) = box17503_0_gram461_run0 := by decide +kernel

private def box17503_0_gram461_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram461_run0.bind (run row17503Orientation.signs 4 0x619453a864a774a1))).map Grid.toRows)
private def box17503_0_gram461_run8 : Option (Grid 11) := box17503_0_gram461_run8Rows.map Grid.ofRows
private theorem box17503_0_gram461_run8_eq : (box17503_0_gram461_run0.bind (run row17503Orientation.signs 4 0x619453a864a774a1)) = box17503_0_gram461_run8 := by decide +kernel

private theorem box17503_0_gram461_run : box17503_0_gram460_left.bind (run row17503Orientation.signs 12 0x619453a864a774a1a37171a474a154a1745191a851a884a1) = box17503_0_gram461_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x619453a864a774a1a37171a474a154a1745191a851a884a1 box17503_0_gram461_run0_eq (box17503_0_gram461_run8_eq)

private def box17503_0_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram461_run8 0 0 1 8 (182077942953354) false).map Grid.toRows)
private def box17503_0_gram461_left : Option (Grid 11) := box17503_0_gram461_leftRows.map Grid.ofRows
private theorem box17503_0_gram461_left_eq : splitChild? row17503Orientation.signs box17503_0_gram461_run8 0 0 1 8 (182077942953354) false = box17503_0_gram461_left := by decide +kernel

private def box17503_0_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram461_run8 0 0 1 8 (182077942953354) true).map Grid.toRows)
private def box17503_0_gram461_right : Option (Grid 11) := box17503_0_gram461_rightRows.map Grid.ofRows
private theorem box17503_0_gram461_right_eq : splitChild? row17503Orientation.signs box17503_0_gram461_run8 0 0 1 8 (182077942953354) true = box17503_0_gram461_right := by decide +kernel

private def box17503_0_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram461_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a4a083a081a371a2517251a94151a85198a9859543a38193814381))).map Grid.toRows)
private def box17503_0_gram462_run0 : Option (Grid 11) := box17503_0_gram462_run0Rows.map Grid.ofRows
private theorem box17503_0_gram462_run0_eq : (box17503_0_gram461_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a4a083a081a371a2517251a94151a85198a9859543a38193814381)) = box17503_0_gram462_run0 := by decide +kernel

private def box17503_0_gram462_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram462_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a4a083a081a371a2517251))).map Grid.toRows)
private def box17503_0_gram462_run8 : Option (Grid 11) := box17503_0_gram462_run8Rows.map Grid.ofRows
private theorem box17503_0_gram462_run8_eq : (box17503_0_gram462_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a4a083a081a371a2517251)) = box17503_0_gram462_run8 := by decide +kernel

private def box17503_0_gram462_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram462_run8.bind (run row17503Orientation.signs 2 0xa21021a9))).map Grid.toRows)
private def box17503_0_gram462_run16 : Option (Grid 11) := box17503_0_gram462_run16Rows.map Grid.ofRows
private theorem box17503_0_gram462_run16_eq : (box17503_0_gram462_run8.bind (run row17503Orientation.signs 2 0xa21021a9)) = box17503_0_gram462_run16 := by decide +kernel

private theorem box17503_0_gram462_run : box17503_0_gram461_left.bind (run row17503Orientation.signs 18 0xa21021a9927697a491a4a083a081a371a2517251a94151a85198a9859543a38193814381) = box17503_0_gram462_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa21021a9927697a491a4a083a081a371a2517251a94151a85198a9859543a38193814381 box17503_0_gram462_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa21021a9927697a491a4a083a081a371a2517251 box17503_0_gram462_run8_eq (box17503_0_gram462_run16_eq))

def box17503_0_gram462 : Tree 11 := .close 18 0xa21021a9927697a491a4a083a081a371a2517251a94151a85198a9859543a38193814381
private theorem box17503_0_gram462_checked : box17503_0_gram462.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram461_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram462_run (by decide +kernel)

private def box17503_0_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram461_right.bind (run row17503Orientation.signs 8 0x9062605292a160a19081a6716571a251612061a95198a697a98597a491a4619490849543605290a193816571a941a04190414031215053a891a851a850a8a98595435043a38193814381a08184318031))).map Grid.toRows)
private def box17503_0_gram463_run0 : Option (Grid 11) := box17503_0_gram463_run0Rows.map Grid.ofRows
private theorem box17503_0_gram463_run0_eq : (box17503_0_gram461_right.bind (run row17503Orientation.signs 8 0x9062605292a160a19081a6716571a251612061a95198a697a98597a491a4619490849543605290a193816571a941a04190414031215053a891a851a850a8a98595435043a38193814381a08184318031)) = box17503_0_gram463_run0 := by decide +kernel

private def box17503_0_gram463_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram463_run0.bind (run row17503Orientation.signs 8 0x9062605292a160a19081a6716571a251612061a95198a697a98597a491a4619490849543605290a193816571a941a04190414031215053a891a851a850a8a985))).map Grid.toRows)
private def box17503_0_gram463_run8 : Option (Grid 11) := box17503_0_gram463_run8Rows.map Grid.ofRows
private theorem box17503_0_gram463_run8_eq : (box17503_0_gram463_run0.bind (run row17503Orientation.signs 8 0x9062605292a160a19081a6716571a251612061a95198a697a98597a491a4619490849543605290a193816571a941a04190414031215053a891a851a850a8a985)) = box17503_0_gram463_run8 := by decide +kernel

private def box17503_0_gram463_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram463_run8.bind (run row17503Orientation.signs 8 0x9062605292a160a19081a6716571a251612061a95198a697a98597a491a4619490849543605290a193816571a941a041))).map Grid.toRows)
private def box17503_0_gram463_run16 : Option (Grid 11) := box17503_0_gram463_run16Rows.map Grid.ofRows
private theorem box17503_0_gram463_run16_eq : (box17503_0_gram463_run8.bind (run row17503Orientation.signs 8 0x9062605292a160a19081a6716571a251612061a95198a697a98597a491a4619490849543605290a193816571a941a041)) = box17503_0_gram463_run16 := by decide +kernel

private def box17503_0_gram463_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram463_run16.bind (run row17503Orientation.signs 8 0x9062605292a160a19081a6716571a251612061a95198a697a98597a491a46194))).map Grid.toRows)
private def box17503_0_gram463_run24 : Option (Grid 11) := box17503_0_gram463_run24Rows.map Grid.ofRows
private theorem box17503_0_gram463_run24_eq : (box17503_0_gram463_run16.bind (run row17503Orientation.signs 8 0x9062605292a160a19081a6716571a251612061a95198a697a98597a491a46194)) = box17503_0_gram463_run24 := by decide +kernel

private def box17503_0_gram463_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram463_run24.bind (run row17503Orientation.signs 8 0x9062605292a160a19081a6716571a251))).map Grid.toRows)
private def box17503_0_gram463_run32 : Option (Grid 11) := box17503_0_gram463_run32Rows.map Grid.ofRows
private theorem box17503_0_gram463_run32_eq : (box17503_0_gram463_run24.bind (run row17503Orientation.signs 8 0x9062605292a160a19081a6716571a251)) = box17503_0_gram463_run32 := by decide +kernel

private theorem box17503_0_gram463_run : box17503_0_gram461_right.bind (run row17503Orientation.signs 40 0x9062605292a160a19081a6716571a251612061a95198a697a98597a491a4619490849543605290a193816571a941a04190414031215053a891a851a850a8a98595435043a38193814381a08184318031) = box17503_0_gram463_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x9062605292a160a19081a6716571a251612061a95198a697a98597a491a4619490849543605290a193816571a941a04190414031215053a891a851a850a8a98595435043a38193814381a08184318031 box17503_0_gram463_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x9062605292a160a19081a6716571a251612061a95198a697a98597a491a4619490849543605290a193816571a941a04190414031215053a891a851a850a8a985 box17503_0_gram463_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x9062605292a160a19081a6716571a251612061a95198a697a98597a491a4619490849543605290a193816571a941a041 box17503_0_gram463_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x9062605292a160a19081a6716571a251612061a95198a697a98597a491a46194 box17503_0_gram463_run24_eq (box17503_0_gram463_run32_eq))))

def box17503_0_gram463 : Tree 11 := .close 40 0x9062605292a160a19081a6716571a251612061a95198a697a98597a491a4619490849543605290a193816571a941a04190414031215053a891a851a850a8a98595435043a38193814381a08184318031
private theorem box17503_0_gram463_checked : box17503_0_gram463.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram461_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram463_run (by decide +kernel)

def box17503_0_gram461 : Tree 11 := .split 12 0x619453a864a774a1a37171a474a154a1745191a851a884a1 1 8 (182077942953354) box17503_0_gram462 box17503_0_gram463
private theorem box17503_0_gram461_checked : box17503_0_gram461.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram460_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram461_run box17503_0_gram461_left_eq box17503_0_gram461_right_eq box17503_0_gram462_checked box17503_0_gram463_checked

private def box17503_0_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram460_right.bind (run row17503Orientation.signs 8 0x74a1a041403171a474a14381745151a884a1))).map Grid.toRows)
private def box17503_0_gram464_run0 : Option (Grid 11) := box17503_0_gram464_run0Rows.map Grid.ofRows
private theorem box17503_0_gram464_run0_eq : (box17503_0_gram460_right.bind (run row17503Orientation.signs 8 0x74a1a041403171a474a14381745151a884a1)) = box17503_0_gram464_run0 := by decide +kernel

private def box17503_0_gram464_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram464_run0.bind (run row17503Orientation.signs 1 0x74a1))).map Grid.toRows)
private def box17503_0_gram464_run8 : Option (Grid 11) := box17503_0_gram464_run8Rows.map Grid.ofRows
private theorem box17503_0_gram464_run8_eq : (box17503_0_gram464_run0.bind (run row17503Orientation.signs 1 0x74a1)) = box17503_0_gram464_run8 := by decide +kernel

private theorem box17503_0_gram464_run : box17503_0_gram460_right.bind (run row17503Orientation.signs 9 0x74a1a041403171a474a14381745151a884a1) = box17503_0_gram464_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x74a1a041403171a474a14381745151a884a1 box17503_0_gram464_run0_eq (box17503_0_gram464_run8_eq)

private def box17503_0_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram464_run8 0 0 1 8 (182077942953354) false).map Grid.toRows)
private def box17503_0_gram464_left : Option (Grid 11) := box17503_0_gram464_leftRows.map Grid.ofRows
private theorem box17503_0_gram464_left_eq : splitChild? row17503Orientation.signs box17503_0_gram464_run8 0 0 1 8 (182077942953354) false = box17503_0_gram464_left := by decide +kernel

private def box17503_0_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram464_run8 0 0 1 8 (182077942953354) true).map Grid.toRows)
private def box17503_0_gram464_right : Option (Grid 11) := box17503_0_gram464_rightRows.map Grid.ofRows
private theorem box17503_0_gram464_right_eq : splitChild? row17503Orientation.signs box17503_0_gram464_run8 0 0 1 8 (182077942953354) true = box17503_0_gram464_right := by decide +kernel

private def box17503_0_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram464_left.bind (run row17503Orientation.signs 8 0x92769785954375a154a192a193814381a2517251a9418731215075a891a851a850a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_0_gram465_run0 : Option (Grid 11) := box17503_0_gram465_run0Rows.map Grid.ofRows
private theorem box17503_0_gram465_run0_eq : (box17503_0_gram464_left.bind (run row17503Orientation.signs 8 0x92769785954375a154a192a193814381a2517251a9418731215075a891a851a850a8918487a384a1a381a0818031)) = box17503_0_gram465_run0 := by decide +kernel

private def box17503_0_gram465_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram465_run0.bind (run row17503Orientation.signs 8 0x92769785954375a154a192a193814381a2517251a9418731215075a891a8))).map Grid.toRows)
private def box17503_0_gram465_run8 : Option (Grid 11) := box17503_0_gram465_run8Rows.map Grid.ofRows
private theorem box17503_0_gram465_run8_eq : (box17503_0_gram465_run0.bind (run row17503Orientation.signs 8 0x92769785954375a154a192a193814381a2517251a9418731215075a891a8)) = box17503_0_gram465_run8 := by decide +kernel

private def box17503_0_gram465_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram465_run8.bind (run row17503Orientation.signs 7 0x92769785954375a154a192a19381))).map Grid.toRows)
private def box17503_0_gram465_run16 : Option (Grid 11) := box17503_0_gram465_run16Rows.map Grid.ofRows
private theorem box17503_0_gram465_run16_eq : (box17503_0_gram465_run8.bind (run row17503Orientation.signs 7 0x92769785954375a154a192a19381)) = box17503_0_gram465_run16 := by decide +kernel

private theorem box17503_0_gram465_run : box17503_0_gram464_left.bind (run row17503Orientation.signs 23 0x92769785954375a154a192a193814381a2517251a9418731215075a891a851a850a8918487a384a1a381a0818031) = box17503_0_gram465_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x92769785954375a154a192a193814381a2517251a9418731215075a891a851a850a8918487a384a1a381a0818031 box17503_0_gram465_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x92769785954375a154a192a193814381a2517251a9418731215075a891a8 box17503_0_gram465_run8_eq (box17503_0_gram465_run16_eq))

def box17503_0_gram465 : Tree 11 := .close 23 0x92769785954375a154a192a193814381a2517251a9418731215075a891a851a850a8918487a384a1a381a0818031
private theorem box17503_0_gram465_checked : box17503_0_gram465.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram464_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram465_run (by decide +kernel)

private def box17503_0_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram464_right.bind (run row17503Orientation.signs 8 0x21a9a2977296927697a491a492a1a2517251a941215091a851a850a85198a985954354a193814381a08153a891a851a8a08384a1a3818031))).map Grid.toRows)
private def box17503_0_gram466_run0 : Option (Grid 11) := box17503_0_gram466_run0Rows.map Grid.ofRows
private theorem box17503_0_gram466_run0_eq : (box17503_0_gram464_right.bind (run row17503Orientation.signs 8 0x21a9a2977296927697a491a492a1a2517251a941215091a851a850a85198a985954354a193814381a08153a891a851a8a08384a1a3818031)) = box17503_0_gram466_run0 := by decide +kernel

private def box17503_0_gram466_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram466_run0.bind (run row17503Orientation.signs 8 0x21a9a2977296927697a491a492a1a2517251a941215091a851a850a85198a985954354a193814381))).map Grid.toRows)
private def box17503_0_gram466_run8 : Option (Grid 11) := box17503_0_gram466_run8Rows.map Grid.ofRows
private theorem box17503_0_gram466_run8_eq : (box17503_0_gram466_run0.bind (run row17503Orientation.signs 8 0x21a9a2977296927697a491a492a1a2517251a941215091a851a850a85198a985954354a193814381)) = box17503_0_gram466_run8 := by decide +kernel

private def box17503_0_gram466_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram466_run8.bind (run row17503Orientation.signs 8 0x21a9a2977296927697a491a492a1a2517251a941215091a8))).map Grid.toRows)
private def box17503_0_gram466_run16 : Option (Grid 11) := box17503_0_gram466_run16Rows.map Grid.ofRows
private theorem box17503_0_gram466_run16_eq : (box17503_0_gram466_run8.bind (run row17503Orientation.signs 8 0x21a9a2977296927697a491a492a1a2517251a941215091a8)) = box17503_0_gram466_run16 := by decide +kernel

private def box17503_0_gram466_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram466_run16.bind (run row17503Orientation.signs 4 0x21a9a29772969276))).map Grid.toRows)
private def box17503_0_gram466_run24 : Option (Grid 11) := box17503_0_gram466_run24Rows.map Grid.ofRows
private theorem box17503_0_gram466_run24_eq : (box17503_0_gram466_run16.bind (run row17503Orientation.signs 4 0x21a9a29772969276)) = box17503_0_gram466_run24 := by decide +kernel

private theorem box17503_0_gram466_run : box17503_0_gram464_right.bind (run row17503Orientation.signs 28 0x21a9a2977296927697a491a492a1a2517251a941215091a851a850a85198a985954354a193814381a08153a891a851a8a08384a1a3818031) = box17503_0_gram466_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x21a9a2977296927697a491a492a1a2517251a941215091a851a850a85198a985954354a193814381a08153a891a851a8a08384a1a3818031 box17503_0_gram466_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x21a9a2977296927697a491a492a1a2517251a941215091a851a850a85198a985954354a193814381 box17503_0_gram466_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x21a9a2977296927697a491a492a1a2517251a941215091a8 box17503_0_gram466_run16_eq (box17503_0_gram466_run24_eq)))

def box17503_0_gram466 : Tree 11 := .close 28 0x21a9a2977296927697a491a492a1a2517251a941215091a851a850a85198a985954354a193814381a08153a891a851a8a08384a1a3818031
private theorem box17503_0_gram466_checked : box17503_0_gram466.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram464_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram466_run (by decide +kernel)

def box17503_0_gram464 : Tree 11 := .split 9 0x74a1a041403171a474a14381745151a884a1 1 8 (182077942953354) box17503_0_gram465 box17503_0_gram466
private theorem box17503_0_gram464_checked : box17503_0_gram464.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram460_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram464_run box17503_0_gram464_left_eq box17503_0_gram464_right_eq box17503_0_gram465_checked box17503_0_gram466_checked

def box17503_0_gram460 : Tree 11 := .split 8 0x745354a1438153a851a875a184a1a371 8 10 (-103602928984983) box17503_0_gram461 box17503_0_gram464
private theorem box17503_0_gram460_checked : box17503_0_gram460.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram459_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram460_run box17503_0_gram460_left_eq box17503_0_gram460_right_eq box17503_0_gram461_checked box17503_0_gram464_checked

private def box17503_0_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram459_right.bind (run row17503Orientation.signs 8 0x504353a864a774a1a37171a474a174514031519875a154a1438191a891a451a484a1a081))).map Grid.toRows)
private def box17503_0_gram467_run0 : Option (Grid 11) := box17503_0_gram467_run0Rows.map Grid.ofRows
private theorem box17503_0_gram467_run0_eq : (box17503_0_gram459_right.bind (run row17503Orientation.signs 8 0x504353a864a774a1a37171a474a174514031519875a154a1438191a891a451a484a1a081)) = box17503_0_gram467_run0 := by decide +kernel

private def box17503_0_gram467_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram467_run0.bind (run row17503Orientation.signs 8 0x504353a864a774a1a37171a474a1745140315198))).map Grid.toRows)
private def box17503_0_gram467_run8 : Option (Grid 11) := box17503_0_gram467_run8Rows.map Grid.ofRows
private theorem box17503_0_gram467_run8_eq : (box17503_0_gram467_run0.bind (run row17503Orientation.signs 8 0x504353a864a774a1a37171a474a1745140315198)) = box17503_0_gram467_run8 := by decide +kernel

private def box17503_0_gram467_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram467_run8.bind (run row17503Orientation.signs 2 0x504353a8))).map Grid.toRows)
private def box17503_0_gram467_run16 : Option (Grid 11) := box17503_0_gram467_run16Rows.map Grid.ofRows
private theorem box17503_0_gram467_run16_eq : (box17503_0_gram467_run8.bind (run row17503Orientation.signs 2 0x504353a8)) = box17503_0_gram467_run16 := by decide +kernel

private theorem box17503_0_gram467_run : box17503_0_gram459_right.bind (run row17503Orientation.signs 18 0x504353a864a774a1a37171a474a174514031519875a154a1438191a891a451a484a1a081) = box17503_0_gram467_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x504353a864a774a1a37171a474a174514031519875a154a1438191a891a451a484a1a081 box17503_0_gram467_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x504353a864a774a1a37171a474a1745140315198 box17503_0_gram467_run8_eq (box17503_0_gram467_run16_eq))

private def box17503_0_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram467_run16 0 0 8 10 (-103602928984983) false).map Grid.toRows)
private def box17503_0_gram467_left : Option (Grid 11) := box17503_0_gram467_leftRows.map Grid.ofRows
private theorem box17503_0_gram467_left_eq : splitChild? row17503Orientation.signs box17503_0_gram467_run16 0 0 8 10 (-103602928984983) false = box17503_0_gram467_left := by decide +kernel

private def box17503_0_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram467_run16 0 0 8 10 (-103602928984983) true).map Grid.toRows)
private def box17503_0_gram467_right : Option (Grid 11) := box17503_0_gram467_rightRows.map Grid.ofRows
private theorem box17503_0_gram467_right_eq : splitChild? row17503Orientation.signs box17503_0_gram467_run16 0 0 8 10 (-103602928984983) true = box17503_0_gram467_right := by decide +kernel

private def box17503_0_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram467_left.bind (run row17503Orientation.signs 8 0x9062605292a160a1a67165719031612061a9a69797a491a460526571a94191a8a9856194954354a19381438153a891a851a850a884a1a081))).map Grid.toRows)
private def box17503_0_gram468_run0 : Option (Grid 11) := box17503_0_gram468_run0Rows.map Grid.ofRows
private theorem box17503_0_gram468_run0_eq : (box17503_0_gram467_left.bind (run row17503Orientation.signs 8 0x9062605292a160a1a67165719031612061a9a69797a491a460526571a94191a8a9856194954354a19381438153a891a851a850a884a1a081)) = box17503_0_gram468_run0 := by decide +kernel

private def box17503_0_gram468_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram468_run0.bind (run row17503Orientation.signs 8 0x9062605292a160a1a67165719031612061a9a69797a491a460526571a94191a8a9856194954354a1))).map Grid.toRows)
private def box17503_0_gram468_run8 : Option (Grid 11) := box17503_0_gram468_run8Rows.map Grid.ofRows
private theorem box17503_0_gram468_run8_eq : (box17503_0_gram468_run0.bind (run row17503Orientation.signs 8 0x9062605292a160a1a67165719031612061a9a69797a491a460526571a94191a8a9856194954354a1)) = box17503_0_gram468_run8 := by decide +kernel

private def box17503_0_gram468_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram468_run8.bind (run row17503Orientation.signs 8 0x9062605292a160a1a67165719031612061a9a69797a491a4))).map Grid.toRows)
private def box17503_0_gram468_run16 : Option (Grid 11) := box17503_0_gram468_run16Rows.map Grid.ofRows
private theorem box17503_0_gram468_run16_eq : (box17503_0_gram468_run8.bind (run row17503Orientation.signs 8 0x9062605292a160a1a67165719031612061a9a69797a491a4)) = box17503_0_gram468_run16 := by decide +kernel

private def box17503_0_gram468_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram468_run16.bind (run row17503Orientation.signs 4 0x9062605292a160a1))).map Grid.toRows)
private def box17503_0_gram468_run24 : Option (Grid 11) := box17503_0_gram468_run24Rows.map Grid.ofRows
private theorem box17503_0_gram468_run24_eq : (box17503_0_gram468_run16.bind (run row17503Orientation.signs 4 0x9062605292a160a1)) = box17503_0_gram468_run24 := by decide +kernel

private theorem box17503_0_gram468_run : box17503_0_gram467_left.bind (run row17503Orientation.signs 28 0x9062605292a160a1a67165719031612061a9a69797a491a460526571a94191a8a9856194954354a19381438153a891a851a850a884a1a081) = box17503_0_gram468_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x9062605292a160a1a67165719031612061a9a69797a491a460526571a94191a8a9856194954354a19381438153a891a851a850a884a1a081 box17503_0_gram468_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x9062605292a160a1a67165719031612061a9a69797a491a460526571a94191a8a9856194954354a1 box17503_0_gram468_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x9062605292a160a1a67165719031612061a9a69797a491a4 box17503_0_gram468_run16_eq (box17503_0_gram468_run24_eq)))

def box17503_0_gram468 : Tree 11 := .close 28 0x9062605292a160a1a67165719031612061a9a69797a491a460526571a94191a8a9856194954354a19381438153a891a851a850a884a1a081
private theorem box17503_0_gram468_checked : box17503_0_gram468.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram467_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram468_run (by decide +kernel)

private def box17503_0_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram467_right.bind (run row17503Orientation.signs 8 0x70a6a0967096907697a47062605260a1a6716571a9419031612091a8a6977296a98591a46194605297a192a193816571a941612095a891a8a98591a461949543605293816571a94191a8a98591a4619495439381a98591a49543938191a8a985954354a1938153a891a851a850a8))).map Grid.toRows)
private def box17503_0_gram469_run0 : Option (Grid 11) := box17503_0_gram469_run0Rows.map Grid.ofRows
private theorem box17503_0_gram469_run0_eq : (box17503_0_gram467_right.bind (run row17503Orientation.signs 8 0x70a6a0967096907697a47062605260a1a6716571a9419031612091a8a6977296a98591a46194605297a192a193816571a941612095a891a8a98591a461949543605293816571a94191a8a98591a4619495439381a98591a49543938191a8a985954354a1938153a891a851a850a8)) = box17503_0_gram469_run0 := by decide +kernel

private def box17503_0_gram469_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram469_run0.bind (run row17503Orientation.signs 8 0x70a6a0967096907697a47062605260a1a6716571a9419031612091a8a6977296a98591a46194605297a192a193816571a941612095a891a8a98591a461949543605293816571a94191a8a98591a4619495439381a98591a49543938191a8))).map Grid.toRows)
private def box17503_0_gram469_run8 : Option (Grid 11) := box17503_0_gram469_run8Rows.map Grid.ofRows
private theorem box17503_0_gram469_run8_eq : (box17503_0_gram469_run0.bind (run row17503Orientation.signs 8 0x70a6a0967096907697a47062605260a1a6716571a9419031612091a8a6977296a98591a46194605297a192a193816571a941612095a891a8a98591a461949543605293816571a94191a8a98591a4619495439381a98591a49543938191a8)) = box17503_0_gram469_run8 := by decide +kernel

private def box17503_0_gram469_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram469_run8.bind (run row17503Orientation.signs 8 0x70a6a0967096907697a47062605260a1a6716571a9419031612091a8a6977296a98591a46194605297a192a193816571a941612095a891a8a98591a461949543605293816571a94191a8a98591a4))).map Grid.toRows)
private def box17503_0_gram469_run16 : Option (Grid 11) := box17503_0_gram469_run16Rows.map Grid.ofRows
private theorem box17503_0_gram469_run16_eq : (box17503_0_gram469_run8.bind (run row17503Orientation.signs 8 0x70a6a0967096907697a47062605260a1a6716571a9419031612091a8a6977296a98591a46194605297a192a193816571a941612095a891a8a98591a461949543605293816571a94191a8a98591a4)) = box17503_0_gram469_run16 := by decide +kernel

private def box17503_0_gram469_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram469_run16.bind (run row17503Orientation.signs 8 0x70a6a0967096907697a47062605260a1a6716571a9419031612091a8a6977296a98591a46194605297a192a193816571a941612095a891a8a98591a46194))).map Grid.toRows)
private def box17503_0_gram469_run24 : Option (Grid 11) := box17503_0_gram469_run24Rows.map Grid.ofRows
private theorem box17503_0_gram469_run24_eq : (box17503_0_gram469_run16.bind (run row17503Orientation.signs 8 0x70a6a0967096907697a47062605260a1a6716571a9419031612091a8a6977296a98591a46194605297a192a193816571a941612095a891a8a98591a46194)) = box17503_0_gram469_run24 := by decide +kernel

private def box17503_0_gram469_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram469_run24.bind (run row17503Orientation.signs 8 0x70a6a0967096907697a47062605260a1a6716571a9419031612091a8a6977296a98591a46194605297a192a19381))).map Grid.toRows)
private def box17503_0_gram469_run32 : Option (Grid 11) := box17503_0_gram469_run32Rows.map Grid.ofRows
private theorem box17503_0_gram469_run32_eq : (box17503_0_gram469_run24.bind (run row17503Orientation.signs 8 0x70a6a0967096907697a47062605260a1a6716571a9419031612091a8a6977296a98591a46194605297a192a19381)) = box17503_0_gram469_run32 := by decide +kernel

private def box17503_0_gram469_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram469_run32.bind (run row17503Orientation.signs 8 0x70a6a0967096907697a47062605260a1a6716571a9419031612091a8a697))).map Grid.toRows)
private def box17503_0_gram469_run40 : Option (Grid 11) := box17503_0_gram469_run40Rows.map Grid.ofRows
private theorem box17503_0_gram469_run40_eq : (box17503_0_gram469_run32.bind (run row17503Orientation.signs 8 0x70a6a0967096907697a47062605260a1a6716571a9419031612091a8a697)) = box17503_0_gram469_run40 := by decide +kernel

private def box17503_0_gram469_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram469_run40.bind (run row17503Orientation.signs 7 0x70a6a0967096907697a470626052))).map Grid.toRows)
private def box17503_0_gram469_run48 : Option (Grid 11) := box17503_0_gram469_run48Rows.map Grid.ofRows
private theorem box17503_0_gram469_run48_eq : (box17503_0_gram469_run40.bind (run row17503Orientation.signs 7 0x70a6a0967096907697a470626052)) = box17503_0_gram469_run48 := by decide +kernel

private theorem box17503_0_gram469_run : box17503_0_gram467_right.bind (run row17503Orientation.signs 55 0x70a6a0967096907697a47062605260a1a6716571a9419031612091a8a6977296a98591a46194605297a192a193816571a941612095a891a8a98591a461949543605293816571a94191a8a98591a4619495439381a98591a49543938191a8a985954354a1938153a891a851a850a8) = box17503_0_gram469_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x70a6a0967096907697a47062605260a1a6716571a9419031612091a8a6977296a98591a46194605297a192a193816571a941612095a891a8a98591a461949543605293816571a94191a8a98591a4619495439381a98591a49543938191a8a985954354a1938153a891a851a850a8 box17503_0_gram469_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x70a6a0967096907697a47062605260a1a6716571a9419031612091a8a6977296a98591a46194605297a192a193816571a941612095a891a8a98591a461949543605293816571a94191a8a98591a4619495439381a98591a49543938191a8 box17503_0_gram469_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x70a6a0967096907697a47062605260a1a6716571a9419031612091a8a6977296a98591a46194605297a192a193816571a941612095a891a8a98591a461949543605293816571a94191a8a98591a4 box17503_0_gram469_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x70a6a0967096907697a47062605260a1a6716571a9419031612091a8a6977296a98591a46194605297a192a193816571a941612095a891a8a98591a46194 box17503_0_gram469_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x70a6a0967096907697a47062605260a1a6716571a9419031612091a8a6977296a98591a46194605297a192a19381 box17503_0_gram469_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x70a6a0967096907697a47062605260a1a6716571a9419031612091a8a697 box17503_0_gram469_run40_eq (box17503_0_gram469_run48_eq))))))

def box17503_0_gram469 : Tree 11 := .close 55 0x70a6a0967096907697a47062605260a1a6716571a9419031612091a8a6977296a98591a46194605297a192a193816571a941612095a891a8a98591a461949543605293816571a94191a8a98591a4619495439381a98591a49543938191a8a985954354a1938153a891a851a850a8
private theorem box17503_0_gram469_checked : box17503_0_gram469.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram467_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram469_run (by decide +kernel)

def box17503_0_gram467 : Tree 11 := .split 18 0x504353a864a774a1a37171a474a174514031519875a154a1438191a891a451a484a1a081 8 10 (-103602928984983) box17503_0_gram468 box17503_0_gram469
private theorem box17503_0_gram467_checked : box17503_0_gram467.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram459_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram467_run box17503_0_gram467_left_eq box17503_0_gram467_right_eq box17503_0_gram468_checked box17503_0_gram469_checked

def box17503_0_gram459 : Tree 11 := .split 3 0x51a884318031 1 10 (103602928984982) box17503_0_gram460 box17503_0_gram467
private theorem box17503_0_gram459_checked : box17503_0_gram459.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram449_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram459_run box17503_0_gram459_left_eq box17503_0_gram459_right_eq box17503_0_gram460_checked box17503_0_gram467_checked

def box17503_0_gram449 : Tree 11 := .split 1 0x75a8 1 8 (169508286910362) box17503_0_gram450 box17503_0_gram459
theorem box17503_0_gram449_checked : box17503_0_gram449.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram429_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram449_run box17503_0_gram449_left_eq box17503_0_gram449_right_eq box17503_0_gram450_checked box17503_0_gram459_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
