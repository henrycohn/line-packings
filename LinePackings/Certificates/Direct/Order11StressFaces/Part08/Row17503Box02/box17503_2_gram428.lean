module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

/-! # Gram checks for row 17503 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_2_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram427_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_2_gram428_run0 : Option (Grid 11) := box17503_2_gram428_run0Rows.map Grid.ofRows
private theorem box17503_2_gram428_run0_eq : (box17503_2_gram427_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_2_gram428_run0 := by decide +kernel

private theorem box17503_2_gram428_run : box17503_2_gram427_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_2_gram428_run0 :=
  box17503_2_gram428_run0_eq

private def box17503_2_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram428_run0 0 0 8 10 (-118038431887948) false).map Grid.toRows)
private def box17503_2_gram428_left : Option (Grid 11) := box17503_2_gram428_leftRows.map Grid.ofRows
private theorem box17503_2_gram428_left_eq : splitChild? row17503Orientation.signs box17503_2_gram428_run0 0 0 8 10 (-118038431887948) false = box17503_2_gram428_left := by decide +kernel

private def box17503_2_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram428_run0 0 0 8 10 (-118038431887948) true).map Grid.toRows)
private def box17503_2_gram428_right : Option (Grid 11) := box17503_2_gram428_rightRows.map Grid.ofRows
private theorem box17503_2_gram428_right_eq : splitChild? row17503Orientation.signs box17503_2_gram428_run0 0 0 8 10 (-118038431887948) true = box17503_2_gram428_right := by decide +kernel

private def box17503_2_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram428_left.bind (run row17503Orientation.signs 1 0x82a5))).map Grid.toRows)
private def box17503_2_gram429_run0 : Option (Grid 11) := box17503_2_gram429_run0Rows.map Grid.ofRows
private theorem box17503_2_gram429_run0_eq : (box17503_2_gram428_left.bind (run row17503Orientation.signs 1 0x82a5)) = box17503_2_gram429_run0 := by decide +kernel

private theorem box17503_2_gram429_run : box17503_2_gram428_left.bind (run row17503Orientation.signs 1 0x82a5) = box17503_2_gram429_run0 :=
  box17503_2_gram429_run0_eq

private def box17503_2_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram429_run0 0 0 1 8 (120579426961502) false).map Grid.toRows)
private def box17503_2_gram429_left : Option (Grid 11) := box17503_2_gram429_leftRows.map Grid.ofRows
private theorem box17503_2_gram429_left_eq : splitChild? row17503Orientation.signs box17503_2_gram429_run0 0 0 1 8 (120579426961502) false = box17503_2_gram429_left := by decide +kernel

private def box17503_2_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram429_run0 0 0 1 8 (120579426961502) true).map Grid.toRows)
private def box17503_2_gram429_right : Option (Grid 11) := box17503_2_gram429_rightRows.map Grid.ofRows
private theorem box17503_2_gram429_right_eq : splitChild? row17503Orientation.signs box17503_2_gram429_run0 0 0 1 8 (120579426961502) true = box17503_2_gram429_right := by decide +kernel

private def box17503_2_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram429_left.bind (run row17503Orientation.signs 8 0x408184a05183a081408153a8a08384a1a3818031))).map Grid.toRows)
private def box17503_2_gram430_run0 : Option (Grid 11) := box17503_2_gram430_run0Rows.map Grid.ofRows
private theorem box17503_2_gram430_run0_eq : (box17503_2_gram429_left.bind (run row17503Orientation.signs 8 0x408184a05183a081408153a8a08384a1a3818031)) = box17503_2_gram430_run0 := by decide +kernel

private def box17503_2_gram430_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram430_run0.bind (run row17503Orientation.signs 2 0x408184a0))).map Grid.toRows)
private def box17503_2_gram430_run8 : Option (Grid 11) := box17503_2_gram430_run8Rows.map Grid.ofRows
private theorem box17503_2_gram430_run8_eq : (box17503_2_gram430_run0.bind (run row17503Orientation.signs 2 0x408184a0)) = box17503_2_gram430_run8 := by decide +kernel

private theorem box17503_2_gram430_run : box17503_2_gram429_left.bind (run row17503Orientation.signs 10 0x408184a05183a081408153a8a08384a1a3818031) = box17503_2_gram430_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x408184a05183a081408153a8a08384a1a3818031 box17503_2_gram430_run0_eq (box17503_2_gram430_run8_eq)

private def box17503_2_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram430_run8 0 0 1 10 (105126949014548) false).map Grid.toRows)
private def box17503_2_gram430_left : Option (Grid 11) := box17503_2_gram430_leftRows.map Grid.ofRows
private theorem box17503_2_gram430_left_eq : splitChild? row17503Orientation.signs box17503_2_gram430_run8 0 0 1 10 (105126949014548) false = box17503_2_gram430_left := by decide +kernel

private def box17503_2_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram430_run8 0 0 1 10 (105126949014548) true).map Grid.toRows)
private def box17503_2_gram430_right : Option (Grid 11) := box17503_2_gram430_rightRows.map Grid.ofRows
private theorem box17503_2_gram430_right_eq : splitChild? row17503Orientation.signs box17503_2_gram430_run8 0 0 1 10 (105126949014548) true = box17503_2_gram430_right := by decide +kernel

private def box17503_2_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram430_left.bind (run row17503Orientation.signs 8 0x312021a99276a2859184a97497818271725184a05187a087918487a175a140818731703184a075a851a870a871a484a174a17481a08184a0))).map Grid.toRows)
private def box17503_2_gram431_run0 : Option (Grid 11) := box17503_2_gram431_run0Rows.map Grid.ofRows
private theorem box17503_2_gram431_run0_eq : (box17503_2_gram430_left.bind (run row17503Orientation.signs 8 0x312021a99276a2859184a97497818271725184a05187a087918487a175a140818731703184a075a851a870a871a484a174a17481a08184a0)) = box17503_2_gram431_run0 := by decide +kernel

private def box17503_2_gram431_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram431_run0.bind (run row17503Orientation.signs 8 0x312021a99276a2859184a97497818271725184a05187a087918487a175a140818731703184a075a8))).map Grid.toRows)
private def box17503_2_gram431_run8 : Option (Grid 11) := box17503_2_gram431_run8Rows.map Grid.ofRows
private theorem box17503_2_gram431_run8_eq : (box17503_2_gram431_run0.bind (run row17503Orientation.signs 8 0x312021a99276a2859184a97497818271725184a05187a087918487a175a140818731703184a075a8)) = box17503_2_gram431_run8 := by decide +kernel

private def box17503_2_gram431_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram431_run8.bind (run row17503Orientation.signs 8 0x312021a99276a2859184a97497818271725184a05187a087))).map Grid.toRows)
private def box17503_2_gram431_run16 : Option (Grid 11) := box17503_2_gram431_run16Rows.map Grid.ofRows
private theorem box17503_2_gram431_run16_eq : (box17503_2_gram431_run8.bind (run row17503Orientation.signs 8 0x312021a99276a2859184a97497818271725184a05187a087)) = box17503_2_gram431_run16 := by decide +kernel

private def box17503_2_gram431_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram431_run16.bind (run row17503Orientation.signs 4 0x312021a99276a285))).map Grid.toRows)
private def box17503_2_gram431_run24 : Option (Grid 11) := box17503_2_gram431_run24Rows.map Grid.ofRows
private theorem box17503_2_gram431_run24_eq : (box17503_2_gram431_run16.bind (run row17503Orientation.signs 4 0x312021a99276a285)) = box17503_2_gram431_run24 := by decide +kernel

private theorem box17503_2_gram431_run : box17503_2_gram430_left.bind (run row17503Orientation.signs 28 0x312021a99276a2859184a97497818271725184a05187a087918487a175a140818731703184a075a851a870a871a484a174a17481a08184a0) = box17503_2_gram431_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x312021a99276a2859184a97497818271725184a05187a087918487a175a140818731703184a075a851a870a871a484a174a17481a08184a0 box17503_2_gram431_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x312021a99276a2859184a97497818271725184a05187a087918487a175a140818731703184a075a8 box17503_2_gram431_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x312021a99276a2859184a97497818271725184a05187a087 box17503_2_gram431_run16_eq (box17503_2_gram431_run24_eq)))

def box17503_2_gram431 : Tree 11 := .close 28 0x312021a99276a2859184a97497818271725184a05187a087918487a175a140818731703184a075a851a870a871a484a174a17481a08184a0
private theorem box17503_2_gram431_checked : box17503_2_gram431.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram430_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram431_run (by decide +kernel)

private def box17503_2_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram430_right.bind (run row17503Orientation.signs 8 0x4081904164a787a171a470a4918487a384a174a17481a081a37184a0))).map Grid.toRows)
private def box17503_2_gram432_run0 : Option (Grid 11) := box17503_2_gram432_run0Rows.map Grid.ofRows
private theorem box17503_2_gram432_run0_eq : (box17503_2_gram430_right.bind (run row17503Orientation.signs 8 0x4081904164a787a171a470a4918487a384a174a17481a081a37184a0)) = box17503_2_gram432_run0 := by decide +kernel

private def box17503_2_gram432_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram432_run0.bind (run row17503Orientation.signs 6 0x4081904164a787a171a470a4))).map Grid.toRows)
private def box17503_2_gram432_run8 : Option (Grid 11) := box17503_2_gram432_run8Rows.map Grid.ofRows
private theorem box17503_2_gram432_run8_eq : (box17503_2_gram432_run0.bind (run row17503Orientation.signs 6 0x4081904164a787a171a470a4)) = box17503_2_gram432_run8 := by decide +kernel

private theorem box17503_2_gram432_run : box17503_2_gram430_right.bind (run row17503Orientation.signs 14 0x4081904164a787a171a470a4918487a384a174a17481a081a37184a0) = box17503_2_gram432_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x4081904164a787a171a470a4918487a384a174a17481a081a37184a0 box17503_2_gram432_run0_eq (box17503_2_gram432_run8_eq)

private def box17503_2_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram432_run8 0 0 8 10 (-130949914761346) false).map Grid.toRows)
private def box17503_2_gram432_left : Option (Grid 11) := box17503_2_gram432_leftRows.map Grid.ofRows
private theorem box17503_2_gram432_left_eq : splitChild? row17503Orientation.signs box17503_2_gram432_run8 0 0 8 10 (-130949914761346) false = box17503_2_gram432_left := by decide +kernel

private def box17503_2_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram432_run8 0 0 8 10 (-130949914761346) true).map Grid.toRows)
private def box17503_2_gram432_right : Option (Grid 11) := box17503_2_gram432_rightRows.map Grid.ofRows
private theorem box17503_2_gram432_right_eq : splitChild? row17503Orientation.signs box17503_2_gram432_run8 0 0 8 10 (-130949914761346) true = box17503_2_gram432_right := by decide +kernel

private def box17503_2_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram432_left.bind (run row17503Orientation.signs 8 0x927692a197817281a251a980218051a882a59184a08184a0))).map Grid.toRows)
private def box17503_2_gram433_run0 : Option (Grid 11) := box17503_2_gram433_run0Rows.map Grid.ofRows
private theorem box17503_2_gram433_run0_eq : (box17503_2_gram432_left.bind (run row17503Orientation.signs 8 0x927692a197817281a251a980218051a882a59184a08184a0)) = box17503_2_gram433_run0 := by decide +kernel

private def box17503_2_gram433_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram433_run0.bind (run row17503Orientation.signs 4 0x927692a197817281))).map Grid.toRows)
private def box17503_2_gram433_run8 : Option (Grid 11) := box17503_2_gram433_run8Rows.map Grid.ofRows
private theorem box17503_2_gram433_run8_eq : (box17503_2_gram433_run0.bind (run row17503Orientation.signs 4 0x927692a197817281)) = box17503_2_gram433_run8 := by decide +kernel

private theorem box17503_2_gram433_run : box17503_2_gram432_left.bind (run row17503Orientation.signs 12 0x927692a197817281a251a980218051a882a59184a08184a0) = box17503_2_gram433_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x927692a197817281a251a980218051a882a59184a08184a0 box17503_2_gram433_run0_eq (box17503_2_gram433_run8_eq)

def box17503_2_gram433 : Tree 11 := .close 12 0x927692a197817281a251a980218051a882a59184a08184a0
private theorem box17503_2_gram433_checked : box17503_2_gram433.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram432_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram433_run (by decide +kernel)

private def box17503_2_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram432_right.bind (run row17503Orientation.signs 8 0x90769084608486929762605292a182a1a9819781a28172818271a25184a02180215051a850a8918487a184a1a081408184a0))).map Grid.toRows)
private def box17503_2_gram434_run0 : Option (Grid 11) := box17503_2_gram434_run0Rows.map Grid.ofRows
private theorem box17503_2_gram434_run0_eq : (box17503_2_gram432_right.bind (run row17503Orientation.signs 8 0x90769084608486929762605292a182a1a9819781a28172818271a25184a02180215051a850a8918487a184a1a081408184a0)) = box17503_2_gram434_run0 := by decide +kernel

private def box17503_2_gram434_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram434_run0.bind (run row17503Orientation.signs 8 0x90769084608486929762605292a182a1a9819781a28172818271a25184a021802150))).map Grid.toRows)
private def box17503_2_gram434_run8 : Option (Grid 11) := box17503_2_gram434_run8Rows.map Grid.ofRows
private theorem box17503_2_gram434_run8_eq : (box17503_2_gram434_run0.bind (run row17503Orientation.signs 8 0x90769084608486929762605292a182a1a9819781a28172818271a25184a021802150)) = box17503_2_gram434_run8 := by decide +kernel

private def box17503_2_gram434_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram434_run8.bind (run row17503Orientation.signs 8 0x90769084608486929762605292a182a1a981))).map Grid.toRows)
private def box17503_2_gram434_run16 : Option (Grid 11) := box17503_2_gram434_run16Rows.map Grid.ofRows
private theorem box17503_2_gram434_run16_eq : (box17503_2_gram434_run8.bind (run row17503Orientation.signs 8 0x90769084608486929762605292a182a1a981)) = box17503_2_gram434_run16 := by decide +kernel

private def box17503_2_gram434_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram434_run16.bind (run row17503Orientation.signs 1 0x9076))).map Grid.toRows)
private def box17503_2_gram434_run24 : Option (Grid 11) := box17503_2_gram434_run24Rows.map Grid.ofRows
private theorem box17503_2_gram434_run24_eq : (box17503_2_gram434_run16.bind (run row17503Orientation.signs 1 0x9076)) = box17503_2_gram434_run24 := by decide +kernel

private theorem box17503_2_gram434_run : box17503_2_gram432_right.bind (run row17503Orientation.signs 25 0x90769084608486929762605292a182a1a9819781a28172818271a25184a02180215051a850a8918487a184a1a081408184a0) = box17503_2_gram434_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x90769084608486929762605292a182a1a9819781a28172818271a25184a02180215051a850a8918487a184a1a081408184a0 box17503_2_gram434_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x90769084608486929762605292a182a1a9819781a28172818271a25184a021802150 box17503_2_gram434_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x90769084608486929762605292a182a1a981 box17503_2_gram434_run16_eq (box17503_2_gram434_run24_eq)))

def box17503_2_gram434 : Tree 11 := .close 25 0x90769084608486929762605292a182a1a9819781a28172818271a25184a02180215051a850a8918487a184a1a081408184a0
private theorem box17503_2_gram434_checked : box17503_2_gram434.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram432_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram434_run (by decide +kernel)

def box17503_2_gram432 : Tree 11 := .split 14 0x4081904164a787a171a470a4918487a384a174a17481a081a37184a0 8 10 (-130949914761346) box17503_2_gram433 box17503_2_gram434
private theorem box17503_2_gram432_checked : box17503_2_gram432.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram430_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram432_run box17503_2_gram432_left_eq box17503_2_gram432_right_eq box17503_2_gram433_checked box17503_2_gram434_checked

def box17503_2_gram430 : Tree 11 := .split 10 0x408184a05183a081408153a8a08384a1a3818031 1 10 (105126949014548) box17503_2_gram431 box17503_2_gram432
private theorem box17503_2_gram430_checked : box17503_2_gram430.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram429_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram430_run box17503_2_gram430_left_eq box17503_2_gram430_right_eq box17503_2_gram431_checked box17503_2_gram432_checked

private def box17503_2_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram429_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_2_gram435_run0 : Option (Grid 11) := box17503_2_gram435_run0Rows.map Grid.ofRows
private theorem box17503_2_gram435_run0_eq : (box17503_2_gram429_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_2_gram435_run0 := by decide +kernel

private theorem box17503_2_gram435_run : box17503_2_gram429_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_2_gram435_run0 :=
  box17503_2_gram435_run0_eq

private def box17503_2_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram435_run0 0 0 1 10 (105126949014548) false).map Grid.toRows)
private def box17503_2_gram435_left : Option (Grid 11) := box17503_2_gram435_leftRows.map Grid.ofRows
private theorem box17503_2_gram435_left_eq : splitChild? row17503Orientation.signs box17503_2_gram435_run0 0 0 1 10 (105126949014548) false = box17503_2_gram435_left := by decide +kernel

private def box17503_2_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram435_run0 0 0 1 10 (105126949014548) true).map Grid.toRows)
private def box17503_2_gram435_right : Option (Grid 11) := box17503_2_gram435_rightRows.map Grid.ofRows
private theorem box17503_2_gram435_right_eq : splitChild? row17503Orientation.signs box17503_2_gram435_run0 0 0 1 10 (105126949014548) true = box17503_2_gram435_right := by decide +kernel

private def box17503_2_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram435_left.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_2_gram436_run0 : Option (Grid 11) := box17503_2_gram436_run0Rows.map Grid.ofRows
private theorem box17503_2_gram436_run0_eq : (box17503_2_gram435_left.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_2_gram436_run0 := by decide +kernel

private theorem box17503_2_gram436_run : box17503_2_gram435_left.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_2_gram436_run0 :=
  box17503_2_gram436_run0_eq

private def box17503_2_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram436_run0 0 0 8 10 (-130949914761346) false).map Grid.toRows)
private def box17503_2_gram436_left : Option (Grid 11) := box17503_2_gram436_leftRows.map Grid.ofRows
private theorem box17503_2_gram436_left_eq : splitChild? row17503Orientation.signs box17503_2_gram436_run0 0 0 8 10 (-130949914761346) false = box17503_2_gram436_left := by decide +kernel

private def box17503_2_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram436_run0 0 0 8 10 (-130949914761346) true).map Grid.toRows)
private def box17503_2_gram436_right : Option (Grid 11) := box17503_2_gram436_rightRows.map Grid.ofRows
private theorem box17503_2_gram436_right_eq : splitChild? row17503Orientation.signs box17503_2_gram436_run0 0 0 8 10 (-130949914761346) true = box17503_2_gram436_right := by decide +kernel

private def box17503_2_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram436_left.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a985a28582a097a4954375a174a154a1a371a251215051a871a4745375a154a193814381512075a853a851a850a882a584a1a081))).map Grid.toRows)
private def box17503_2_gram437_run0 : Option (Grid 11) := box17503_2_gram437_run0Rows.map Grid.ofRows
private theorem box17503_2_gram437_run0_eq : (box17503_2_gram436_left.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a985a28582a097a4954375a174a154a1a371a251215051a871a4745375a154a193814381512075a853a851a850a882a584a1a081)) = box17503_2_gram437_run0 := by decide +kernel

private def box17503_2_gram437_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram437_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a985a28582a097a4954375a174a154a1a371a251215051a871a4745375a154a193814381))).map Grid.toRows)
private def box17503_2_gram437_run8 : Option (Grid 11) := box17503_2_gram437_run8Rows.map Grid.ofRows
private theorem box17503_2_gram437_run8_eq : (box17503_2_gram437_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a985a28582a097a4954375a174a154a1a371a251215051a871a4745375a154a193814381)) = box17503_2_gram437_run8 := by decide +kernel

private def box17503_2_gram437_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram437_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a985a28582a097a4954375a174a154a1a371a251))).map Grid.toRows)
private def box17503_2_gram437_run16 : Option (Grid 11) := box17503_2_gram437_run16Rows.map Grid.ofRows
private theorem box17503_2_gram437_run16_eq : (box17503_2_gram437_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a985a28582a097a4954375a174a154a1a371a251)) = box17503_2_gram437_run16 := by decide +kernel

private def box17503_2_gram437_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram437_run16.bind (run row17503Orientation.signs 7 0x312021a932a8927672a5a985a285))).map Grid.toRows)
private def box17503_2_gram437_run24 : Option (Grid 11) := box17503_2_gram437_run24Rows.map Grid.ofRows
private theorem box17503_2_gram437_run24_eq : (box17503_2_gram437_run16.bind (run row17503Orientation.signs 7 0x312021a932a8927672a5a985a285)) = box17503_2_gram437_run24 := by decide +kernel

private theorem box17503_2_gram437_run : box17503_2_gram436_left.bind (run row17503Orientation.signs 31 0x312021a932a8927672a5a985a28582a097a4954375a174a154a1a371a251215051a871a4745375a154a193814381512075a853a851a850a882a584a1a081) = box17503_2_gram437_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x312021a932a8927672a5a985a28582a097a4954375a174a154a1a371a251215051a871a4745375a154a193814381512075a853a851a850a882a584a1a081 box17503_2_gram437_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x312021a932a8927672a5a985a28582a097a4954375a174a154a1a371a251215051a871a4745375a154a193814381 box17503_2_gram437_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x312021a932a8927672a5a985a28582a097a4954375a174a154a1a371a251 box17503_2_gram437_run16_eq (box17503_2_gram437_run24_eq)))

def box17503_2_gram437 : Tree 11 := .close 31 0x312021a932a8927672a5a985a28582a097a4954375a174a154a1a371a251215051a871a4745375a154a193814381512075a853a851a850a882a584a1a081
private theorem box17503_2_gram437_checked : box17503_2_gram437.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram436_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram437_run (by decide +kernel)

private def box17503_2_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram436_right.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592857285a974954375a19781438184a082a071a487a174a154a1748193814081a251215053a851a850a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_2_gram438_run0 : Option (Grid 11) := box17503_2_gram438_run0Rows.map Grid.ofRows
private theorem box17503_2_gram438_run0_eq : (box17503_2_gram436_right.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592857285a974954375a19781438184a082a071a487a174a154a1748193814081a251215053a851a850a8918487a384a1a381a081)) = box17503_2_gram438_run0 := by decide +kernel

private def box17503_2_gram438_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram438_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592857285a974954375a19781438184a082a071a487a174a154a1748193814081a2512150))).map Grid.toRows)
private def box17503_2_gram438_run8 : Option (Grid 11) := box17503_2_gram438_run8Rows.map Grid.ofRows
private theorem box17503_2_gram438_run8_eq : (box17503_2_gram438_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592857285a974954375a19781438184a082a071a487a174a154a1748193814081a2512150)) = box17503_2_gram438_run8 := by decide +kernel

private def box17503_2_gram438_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram438_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592857285a974954375a19781438184a082a071a4))).map Grid.toRows)
private def box17503_2_gram438_run16 : Option (Grid 11) := box17503_2_gram438_run16Rows.map Grid.ofRows
private theorem box17503_2_gram438_run16_eq : (box17503_2_gram438_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592857285a974954375a19781438184a082a071a4)) = box17503_2_gram438_run16 := by decide +kernel

private def box17503_2_gram438_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram438_run16.bind (run row17503Orientation.signs 7 0x21a921a772969276a28592857285))).map Grid.toRows)
private def box17503_2_gram438_run24 : Option (Grid 11) := box17503_2_gram438_run24Rows.map Grid.ofRows
private theorem box17503_2_gram438_run24_eq : (box17503_2_gram438_run16.bind (run row17503Orientation.signs 7 0x21a921a772969276a28592857285)) = box17503_2_gram438_run24 := by decide +kernel

private theorem box17503_2_gram438_run : box17503_2_gram436_right.bind (run row17503Orientation.signs 31 0x21a921a772969276a28592857285a974954375a19781438184a082a071a487a174a154a1748193814081a251215053a851a850a8918487a384a1a381a081) = box17503_2_gram438_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x21a921a772969276a28592857285a974954375a19781438184a082a071a487a174a154a1748193814081a251215053a851a850a8918487a384a1a381a081 box17503_2_gram438_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x21a921a772969276a28592857285a974954375a19781438184a082a071a487a174a154a1748193814081a2512150 box17503_2_gram438_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x21a921a772969276a28592857285a974954375a19781438184a082a071a4 box17503_2_gram438_run16_eq (box17503_2_gram438_run24_eq)))

def box17503_2_gram438 : Tree 11 := .close 31 0x21a921a772969276a28592857285a974954375a19781438184a082a071a487a174a154a1748193814081a251215053a851a850a8918487a384a1a381a081
private theorem box17503_2_gram438_checked : box17503_2_gram438.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram436_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram438_run (by decide +kernel)

def box17503_2_gram436 : Tree 11 := .split 2 0xa031a381 8 10 (-130949914761346) box17503_2_gram437 box17503_2_gram438
private theorem box17503_2_gram436_checked : box17503_2_gram436.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram435_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram436_run box17503_2_gram436_left_eq box17503_2_gram436_right_eq box17503_2_gram437_checked box17503_2_gram438_checked

private def box17503_2_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram435_right.bind (run row17503Orientation.signs 8 0xa0419041a9814381408191a451a484a1))).map Grid.toRows)
private def box17503_2_gram439_run0 : Option (Grid 11) := box17503_2_gram439_run0Rows.map Grid.ofRows
private theorem box17503_2_gram439_run0_eq : (box17503_2_gram435_right.bind (run row17503Orientation.signs 8 0xa0419041a9814381408191a451a484a1)) = box17503_2_gram439_run0 := by decide +kernel

private theorem box17503_2_gram439_run : box17503_2_gram435_right.bind (run row17503Orientation.signs 8 0xa0419041a9814381408191a451a484a1) = box17503_2_gram439_run0 :=
  box17503_2_gram439_run0_eq

private def box17503_2_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram439_run0 0 0 8 10 (-130949914761346) false).map Grid.toRows)
private def box17503_2_gram439_left : Option (Grid 11) := box17503_2_gram439_leftRows.map Grid.ofRows
private theorem box17503_2_gram439_left_eq : splitChild? row17503Orientation.signs box17503_2_gram439_run0 0 0 8 10 (-130949914761346) false = box17503_2_gram439_left := by decide +kernel

private def box17503_2_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram439_run0 0 0 8 10 (-130949914761346) true).map Grid.toRows)
private def box17503_2_gram439_right : Option (Grid 11) := box17503_2_gram439_rightRows.map Grid.ofRows
private theorem box17503_2_gram439_right_eq : splitChild? row17503Orientation.signs box17503_2_gram439_run0 0 0 8 10 (-130949914761346) true = box17503_2_gram439_right := by decide +kernel

private def box17503_2_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram439_left.bind (run row17503Orientation.signs 6 0x91a882a5a285748387a184a1))).map Grid.toRows)
private def box17503_2_gram440_run0 : Option (Grid 11) := box17503_2_gram440_run0Rows.map Grid.ofRows
private theorem box17503_2_gram440_run0_eq : (box17503_2_gram439_left.bind (run row17503Orientation.signs 6 0x91a882a5a285748387a184a1)) = box17503_2_gram440_run0 := by decide +kernel

private theorem box17503_2_gram440_run : box17503_2_gram439_left.bind (run row17503Orientation.signs 6 0x91a882a5a285748387a184a1) = box17503_2_gram440_run0 :=
  box17503_2_gram440_run0_eq

private def box17503_2_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram440_run0 0 0 1 8 (133067410655974) false).map Grid.toRows)
private def box17503_2_gram440_left : Option (Grid 11) := box17503_2_gram440_leftRows.map Grid.ofRows
private theorem box17503_2_gram440_left_eq : splitChild? row17503Orientation.signs box17503_2_gram440_run0 0 0 1 8 (133067410655974) false = box17503_2_gram440_left := by decide +kernel

private def box17503_2_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram440_run0 0 0 1 8 (133067410655974) true).map Grid.toRows)
private def box17503_2_gram440_right : Option (Grid 11) := box17503_2_gram440_rightRows.map Grid.ofRows
private theorem box17503_2_gram440_right_eq : splitChild? row17503Orientation.signs box17503_2_gram440_run0 0 0 1 8 (133067410655974) true = box17503_2_gram440_right := by decide +kernel

private def box17503_2_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram440_left.bind (run row17503Orientation.signs 8 0x9076608486929762605292a19781728190814081a2518731703182a0a980218051a850a871a49184908487a384a174a190a170a17481a381a0818031))).map Grid.toRows)
private def box17503_2_gram441_run0 : Option (Grid 11) := box17503_2_gram441_run0Rows.map Grid.ofRows
private theorem box17503_2_gram441_run0_eq : (box17503_2_gram440_left.bind (run row17503Orientation.signs 8 0x9076608486929762605292a19781728190814081a2518731703182a0a980218051a850a871a49184908487a384a174a190a170a17481a381a0818031)) = box17503_2_gram441_run0 := by decide +kernel

private def box17503_2_gram441_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram441_run0.bind (run row17503Orientation.signs 8 0x9076608486929762605292a19781728190814081a2518731703182a0a980218051a850a871a49184908487a3))).map Grid.toRows)
private def box17503_2_gram441_run8 : Option (Grid 11) := box17503_2_gram441_run8Rows.map Grid.ofRows
private theorem box17503_2_gram441_run8_eq : (box17503_2_gram441_run0.bind (run row17503Orientation.signs 8 0x9076608486929762605292a19781728190814081a2518731703182a0a980218051a850a871a49184908487a3)) = box17503_2_gram441_run8 := by decide +kernel

private def box17503_2_gram441_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram441_run8.bind (run row17503Orientation.signs 8 0x9076608486929762605292a19781728190814081a2518731703182a0))).map Grid.toRows)
private def box17503_2_gram441_run16 : Option (Grid 11) := box17503_2_gram441_run16Rows.map Grid.ofRows
private theorem box17503_2_gram441_run16_eq : (box17503_2_gram441_run8.bind (run row17503Orientation.signs 8 0x9076608486929762605292a19781728190814081a2518731703182a0)) = box17503_2_gram441_run16 := by decide +kernel

private def box17503_2_gram441_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram441_run16.bind (run row17503Orientation.signs 6 0x9076608486929762605292a1))).map Grid.toRows)
private def box17503_2_gram441_run24 : Option (Grid 11) := box17503_2_gram441_run24Rows.map Grid.ofRows
private theorem box17503_2_gram441_run24_eq : (box17503_2_gram441_run16.bind (run row17503Orientation.signs 6 0x9076608486929762605292a1)) = box17503_2_gram441_run24 := by decide +kernel

private theorem box17503_2_gram441_run : box17503_2_gram440_left.bind (run row17503Orientation.signs 30 0x9076608486929762605292a19781728190814081a2518731703182a0a980218051a850a871a49184908487a384a174a190a170a17481a381a0818031) = box17503_2_gram441_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x9076608486929762605292a19781728190814081a2518731703182a0a980218051a850a871a49184908487a384a174a190a170a17481a381a0818031 box17503_2_gram441_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x9076608486929762605292a19781728190814081a2518731703182a0a980218051a850a871a49184908487a3 box17503_2_gram441_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x9076608486929762605292a19781728190814081a2518731703182a0 box17503_2_gram441_run16_eq (box17503_2_gram441_run24_eq)))

def box17503_2_gram441 : Tree 11 := .close 30 0x9076608486929762605292a19781728190814081a2518731703182a0a980218051a850a871a49184908487a384a174a190a170a17481a381a0818031
private theorem box17503_2_gram441_checked : box17503_2_gram441.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram440_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram441_run (by decide +kernel)

private def box17503_2_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram440_right.bind (run row17503Orientation.signs 8 0xa852a2718271873121a77296a285718397a187a192a1a251725182a021a0a980512075a891a851a850a871a4908487a384a174a190a140a17481a381a0818031))).map Grid.toRows)
private def box17503_2_gram442_run0 : Option (Grid 11) := box17503_2_gram442_run0Rows.map Grid.ofRows
private theorem box17503_2_gram442_run0_eq : (box17503_2_gram440_right.bind (run row17503Orientation.signs 8 0xa852a2718271873121a77296a285718397a187a192a1a251725182a021a0a980512075a891a851a850a871a4908487a384a174a190a140a17481a381a0818031)) = box17503_2_gram442_run0 := by decide +kernel

private def box17503_2_gram442_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram442_run0.bind (run row17503Orientation.signs 8 0xa852a2718271873121a77296a285718397a187a192a1a251725182a021a0a980512075a891a851a850a871a4908487a3))).map Grid.toRows)
private def box17503_2_gram442_run8 : Option (Grid 11) := box17503_2_gram442_run8Rows.map Grid.ofRows
private theorem box17503_2_gram442_run8_eq : (box17503_2_gram442_run0.bind (run row17503Orientation.signs 8 0xa852a2718271873121a77296a285718397a187a192a1a251725182a021a0a980512075a891a851a850a871a4908487a3)) = box17503_2_gram442_run8 := by decide +kernel

private def box17503_2_gram442_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram442_run8.bind (run row17503Orientation.signs 8 0xa852a2718271873121a77296a285718397a187a192a1a251725182a021a0a980))).map Grid.toRows)
private def box17503_2_gram442_run16 : Option (Grid 11) := box17503_2_gram442_run16Rows.map Grid.ofRows
private theorem box17503_2_gram442_run16_eq : (box17503_2_gram442_run8.bind (run row17503Orientation.signs 8 0xa852a2718271873121a77296a285718397a187a192a1a251725182a021a0a980)) = box17503_2_gram442_run16 := by decide +kernel

private def box17503_2_gram442_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram442_run16.bind (run row17503Orientation.signs 8 0xa852a2718271873121a77296a2857183))).map Grid.toRows)
private def box17503_2_gram442_run24 : Option (Grid 11) := box17503_2_gram442_run24Rows.map Grid.ofRows
private theorem box17503_2_gram442_run24_eq : (box17503_2_gram442_run16.bind (run row17503Orientation.signs 8 0xa852a2718271873121a77296a2857183)) = box17503_2_gram442_run24 := by decide +kernel

private theorem box17503_2_gram442_run : box17503_2_gram440_right.bind (run row17503Orientation.signs 32 0xa852a2718271873121a77296a285718397a187a192a1a251725182a021a0a980512075a891a851a850a871a4908487a384a174a190a140a17481a381a0818031) = box17503_2_gram442_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa852a2718271873121a77296a285718397a187a192a1a251725182a021a0a980512075a891a851a850a871a4908487a384a174a190a140a17481a381a0818031 box17503_2_gram442_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa852a2718271873121a77296a285718397a187a192a1a251725182a021a0a980512075a891a851a850a871a4908487a3 box17503_2_gram442_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa852a2718271873121a77296a285718397a187a192a1a251725182a021a0a980 box17503_2_gram442_run16_eq (box17503_2_gram442_run24_eq)))

def box17503_2_gram442 : Tree 11 := .close 32 0xa852a2718271873121a77296a285718397a187a192a1a251725182a021a0a980512075a891a851a850a871a4908487a384a174a190a140a17481a381a0818031
private theorem box17503_2_gram442_checked : box17503_2_gram442.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram440_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram442_run (by decide +kernel)

def box17503_2_gram440 : Tree 11 := .split 6 0x91a882a5a285748387a184a1 1 8 (133067410655974) box17503_2_gram441 box17503_2_gram442
private theorem box17503_2_gram440_checked : box17503_2_gram440.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram439_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram440_run box17503_2_gram440_left_eq box17503_2_gram440_right_eq box17503_2_gram441_checked box17503_2_gram442_checked

private def box17503_2_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram439_right.bind (run row17503Orientation.signs 8 0x219772969276976292a172a197818731213032a89276a28597a487a174a1a371725182a087a571a4745375a154a1a081a251a03175a853a891a851a8a381))).map Grid.toRows)
private def box17503_2_gram443_run0 : Option (Grid 11) := box17503_2_gram443_run0Rows.map Grid.ofRows
private theorem box17503_2_gram443_run0_eq : (box17503_2_gram439_right.bind (run row17503Orientation.signs 8 0x219772969276976292a172a197818731213032a89276a28597a487a174a1a371725182a087a571a4745375a154a1a081a251a03175a853a891a851a8a381)) = box17503_2_gram443_run0 := by decide +kernel

private def box17503_2_gram443_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram443_run0.bind (run row17503Orientation.signs 8 0x219772969276976292a172a197818731213032a89276a28597a487a174a1a371725182a087a571a4745375a154a1))).map Grid.toRows)
private def box17503_2_gram443_run8 : Option (Grid 11) := box17503_2_gram443_run8Rows.map Grid.ofRows
private theorem box17503_2_gram443_run8_eq : (box17503_2_gram443_run0.bind (run row17503Orientation.signs 8 0x219772969276976292a172a197818731213032a89276a28597a487a174a1a371725182a087a571a4745375a154a1)) = box17503_2_gram443_run8 := by decide +kernel

private def box17503_2_gram443_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram443_run8.bind (run row17503Orientation.signs 8 0x219772969276976292a172a197818731213032a89276a28597a487a174a1))).map Grid.toRows)
private def box17503_2_gram443_run16 : Option (Grid 11) := box17503_2_gram443_run16Rows.map Grid.ofRows
private theorem box17503_2_gram443_run16_eq : (box17503_2_gram443_run8.bind (run row17503Orientation.signs 8 0x219772969276976292a172a197818731213032a89276a28597a487a174a1)) = box17503_2_gram443_run16 := by decide +kernel

private def box17503_2_gram443_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram443_run16.bind (run row17503Orientation.signs 7 0x219772969276976292a172a19781))).map Grid.toRows)
private def box17503_2_gram443_run24 : Option (Grid 11) := box17503_2_gram443_run24Rows.map Grid.ofRows
private theorem box17503_2_gram443_run24_eq : (box17503_2_gram443_run16.bind (run row17503Orientation.signs 7 0x219772969276976292a172a19781)) = box17503_2_gram443_run24 := by decide +kernel

private theorem box17503_2_gram443_run : box17503_2_gram439_right.bind (run row17503Orientation.signs 31 0x219772969276976292a172a197818731213032a89276a28597a487a174a1a371725182a087a571a4745375a154a1a081a251a03175a853a891a851a8a381) = box17503_2_gram443_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x219772969276976292a172a197818731213032a89276a28597a487a174a1a371725182a087a571a4745375a154a1a081a251a03175a853a891a851a8a381 box17503_2_gram443_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x219772969276976292a172a197818731213032a89276a28597a487a174a1a371725182a087a571a4745375a154a1 box17503_2_gram443_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x219772969276976292a172a197818731213032a89276a28597a487a174a1 box17503_2_gram443_run16_eq (box17503_2_gram443_run24_eq)))

def box17503_2_gram443 : Tree 11 := .close 31 0x219772969276976292a172a197818731213032a89276a28597a487a174a1a371725182a087a571a4745375a154a1a081a251a03175a853a891a851a8a381
private theorem box17503_2_gram443_checked : box17503_2_gram443.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram439_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram443_run (by decide +kernel)

def box17503_2_gram439 : Tree 11 := .split 8 0xa0419041a9814381408191a451a484a1 8 10 (-130949914761346) box17503_2_gram440 box17503_2_gram443
private theorem box17503_2_gram439_checked : box17503_2_gram439.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram435_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram439_run box17503_2_gram439_left_eq box17503_2_gram439_right_eq box17503_2_gram440_checked box17503_2_gram443_checked

def box17503_2_gram435 : Tree 11 := .split 1 0x8031 1 10 (105126949014548) box17503_2_gram436 box17503_2_gram439
private theorem box17503_2_gram435_checked : box17503_2_gram435.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram429_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram435_run box17503_2_gram435_left_eq box17503_2_gram435_right_eq box17503_2_gram436_checked box17503_2_gram439_checked

def box17503_2_gram429 : Tree 11 := .split 1 0x82a5 1 8 (120579426961502) box17503_2_gram430 box17503_2_gram435
private theorem box17503_2_gram429_checked : box17503_2_gram429.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram428_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram429_run box17503_2_gram429_left_eq box17503_2_gram429_right_eq box17503_2_gram430_checked box17503_2_gram435_checked

private theorem box17503_2_gram444_run : box17503_2_gram428_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram428_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram428_right

private def box17503_2_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram428_right 0 0 1 8 (120579426961502) false).map Grid.toRows)
private def box17503_2_gram444_left : Option (Grid 11) := box17503_2_gram444_leftRows.map Grid.ofRows
private theorem box17503_2_gram444_left_eq : splitChild? row17503Orientation.signs box17503_2_gram428_right 0 0 1 8 (120579426961502) false = box17503_2_gram444_left := by decide +kernel

private def box17503_2_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram428_right 0 0 1 8 (120579426961502) true).map Grid.toRows)
private def box17503_2_gram444_right : Option (Grid 11) := box17503_2_gram444_rightRows.map Grid.ofRows
private theorem box17503_2_gram444_right_eq : splitChild? row17503Orientation.signs box17503_2_gram428_right 0 0 1 8 (120579426961502) true = box17503_2_gram444_right := by decide +kernel

private def box17503_2_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram444_left.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a174a19781748182717251873184a075a851a85187a087718387a1a081408175a8918487a3a08384a1a3818031))).map Grid.toRows)
private def box17503_2_gram445_run0 : Option (Grid 11) := box17503_2_gram445_run0Rows.map Grid.ofRows
private theorem box17503_2_gram445_run0_eq : (box17503_2_gram444_left.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a174a19781748182717251873184a075a851a85187a087718387a1a081408175a8918487a3a08384a1a3818031)) = box17503_2_gram445_run0 := by decide +kernel

private def box17503_2_gram445_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram445_run0.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a174a19781748182717251873184a075a851a85187a087718387a1a081))).map Grid.toRows)
private def box17503_2_gram445_run8 : Option (Grid 11) := box17503_2_gram445_run8Rows.map Grid.ofRows
private theorem box17503_2_gram445_run8_eq : (box17503_2_gram445_run0.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a174a19781748182717251873184a075a851a85187a087718387a1a081)) = box17503_2_gram445_run8 := by decide +kernel

private def box17503_2_gram445_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram445_run8.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a174a197817481827172518731))).map Grid.toRows)
private def box17503_2_gram445_run16 : Option (Grid 11) := box17503_2_gram445_run16Rows.map Grid.ofRows
private theorem box17503_2_gram445_run16_eq : (box17503_2_gram445_run8.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a174a197817481827172518731)) = box17503_2_gram445_run16 := by decide +kernel

private def box17503_2_gram445_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram445_run16.bind (run row17503Orientation.signs 6 0x312021a99276a28572859184))).map Grid.toRows)
private def box17503_2_gram445_run24 : Option (Grid 11) := box17503_2_gram445_run24Rows.map Grid.ofRows
private theorem box17503_2_gram445_run24_eq : (box17503_2_gram445_run16.bind (run row17503Orientation.signs 6 0x312021a99276a28572859184)) = box17503_2_gram445_run24 := by decide +kernel

private theorem box17503_2_gram445_run : box17503_2_gram444_left.bind (run row17503Orientation.signs 30 0x312021a99276a28572859184a97475a174a19781748182717251873184a075a851a85187a087718387a1a081408175a8918487a3a08384a1a3818031) = box17503_2_gram445_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x312021a99276a28572859184a97475a174a19781748182717251873184a075a851a85187a087718387a1a081408175a8918487a3a08384a1a3818031 box17503_2_gram445_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x312021a99276a28572859184a97475a174a19781748182717251873184a075a851a85187a087718387a1a081 box17503_2_gram445_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x312021a99276a28572859184a97475a174a197817481827172518731 box17503_2_gram445_run16_eq (box17503_2_gram445_run24_eq)))

def box17503_2_gram445 : Tree 11 := .close 30 0x312021a99276a28572859184a97475a174a19781748182717251873184a075a851a85187a087718387a1a081408175a8918487a3a08384a1a3818031
private theorem box17503_2_gram445_checked : box17503_2_gram445.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram444_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram445_run (by decide +kernel)

private def box17503_2_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram444_right.bind (run row17503Orientation.signs 5 0x4081a08384a1a3818031))).map Grid.toRows)
private def box17503_2_gram446_run0 : Option (Grid 11) := box17503_2_gram446_run0Rows.map Grid.ofRows
private theorem box17503_2_gram446_run0_eq : (box17503_2_gram444_right.bind (run row17503Orientation.signs 5 0x4081a08384a1a3818031)) = box17503_2_gram446_run0 := by decide +kernel

private theorem box17503_2_gram446_run : box17503_2_gram444_right.bind (run row17503Orientation.signs 5 0x4081a08384a1a3818031) = box17503_2_gram446_run0 :=
  box17503_2_gram446_run0_eq

private def box17503_2_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram446_run0 0 0 8 10 (-105126949014550) false).map Grid.toRows)
private def box17503_2_gram446_left : Option (Grid 11) := box17503_2_gram446_leftRows.map Grid.ofRows
private theorem box17503_2_gram446_left_eq : splitChild? row17503Orientation.signs box17503_2_gram446_run0 0 0 8 10 (-105126949014550) false = box17503_2_gram446_left := by decide +kernel

private def box17503_2_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram446_run0 0 0 8 10 (-105126949014550) true).map Grid.toRows)
private def box17503_2_gram446_right : Option (Grid 11) := box17503_2_gram446_rightRows.map Grid.ofRows
private theorem box17503_2_gram446_right_eq : splitChild? row17503Orientation.signs box17503_2_gram446_run0 0 0 8 10 (-105126949014550) true = box17503_2_gram446_right := by decide +kernel

private def box17503_2_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram446_left.bind (run row17503Orientation.signs 8 0x71a487a174a1745187a575a154a151a8518375a853a8))).map Grid.toRows)
private def box17503_2_gram447_run0 : Option (Grid 11) := box17503_2_gram447_run0Rows.map Grid.ofRows
private theorem box17503_2_gram447_run0_eq : (box17503_2_gram446_left.bind (run row17503Orientation.signs 8 0x71a487a174a1745187a575a154a151a8518375a853a8)) = box17503_2_gram447_run0 := by decide +kernel

private def box17503_2_gram447_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram447_run0.bind (run row17503Orientation.signs 3 0x71a487a174a1))).map Grid.toRows)
private def box17503_2_gram447_run8 : Option (Grid 11) := box17503_2_gram447_run8Rows.map Grid.ofRows
private theorem box17503_2_gram447_run8_eq : (box17503_2_gram447_run0.bind (run row17503Orientation.signs 3 0x71a487a174a1)) = box17503_2_gram447_run8 := by decide +kernel

private theorem box17503_2_gram447_run : box17503_2_gram446_left.bind (run row17503Orientation.signs 11 0x71a487a174a1745187a575a154a151a8518375a853a8) = box17503_2_gram447_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x71a487a174a1745187a575a154a151a8518375a853a8 box17503_2_gram447_run0_eq (box17503_2_gram447_run8_eq)

private def box17503_2_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram447_run8 0 0 1 10 (105126949014548) false).map Grid.toRows)
private def box17503_2_gram447_left : Option (Grid 11) := box17503_2_gram447_leftRows.map Grid.ofRows
private theorem box17503_2_gram447_left_eq : splitChild? row17503Orientation.signs box17503_2_gram447_run8 0 0 1 10 (105126949014548) false = box17503_2_gram447_left := by decide +kernel

private def box17503_2_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram447_run8 0 0 1 10 (105126949014548) true).map Grid.toRows)
private def box17503_2_gram447_right : Option (Grid 11) := box17503_2_gram447_rightRows.map Grid.ofRows
private theorem box17503_2_gram447_right_eq : splitChild? row17503Orientation.signs box17503_2_gram447_run8 0 0 1 10 (105126949014548) true = box17503_2_gram447_right := by decide +kernel

private def box17503_2_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram447_left.bind (run row17503Orientation.signs 8 0x21a77296a28592857285954354a197819381438184a082a053a851a8918487a184a1a081a371a251))).map Grid.toRows)
private def box17503_2_gram448_run0 : Option (Grid 11) := box17503_2_gram448_run0Rows.map Grid.ofRows
private theorem box17503_2_gram448_run0_eq : (box17503_2_gram447_left.bind (run row17503Orientation.signs 8 0x21a77296a28592857285954354a197819381438184a082a053a851a8918487a184a1a081a371a251)) = box17503_2_gram448_run0 := by decide +kernel

private def box17503_2_gram448_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram448_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592857285954354a197819381438184a082a0))).map Grid.toRows)
private def box17503_2_gram448_run8 : Option (Grid 11) := box17503_2_gram448_run8Rows.map Grid.ofRows
private theorem box17503_2_gram448_run8_eq : (box17503_2_gram448_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592857285954354a197819381438184a082a0)) = box17503_2_gram448_run8 := by decide +kernel

private def box17503_2_gram448_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram448_run8.bind (run row17503Orientation.signs 4 0x21a77296a2859285))).map Grid.toRows)
private def box17503_2_gram448_run16 : Option (Grid 11) := box17503_2_gram448_run16Rows.map Grid.ofRows
private theorem box17503_2_gram448_run16_eq : (box17503_2_gram448_run8.bind (run row17503Orientation.signs 4 0x21a77296a2859285)) = box17503_2_gram448_run16 := by decide +kernel

private theorem box17503_2_gram448_run : box17503_2_gram447_left.bind (run row17503Orientation.signs 20 0x21a77296a28592857285954354a197819381438184a082a053a851a8918487a184a1a081a371a251) = box17503_2_gram448_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x21a77296a28592857285954354a197819381438184a082a053a851a8918487a184a1a081a371a251 box17503_2_gram448_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x21a77296a28592857285954354a197819381438184a082a0 box17503_2_gram448_run8_eq (box17503_2_gram448_run16_eq))

def box17503_2_gram448 : Tree 11 := .close 20 0x21a77296a28592857285954354a197819381438184a082a053a851a8918487a184a1a081a371a251
private theorem box17503_2_gram448_checked : box17503_2_gram448.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram447_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram448_run (by decide +kernel)

private def box17503_2_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram447_right.bind (run row17503Orientation.signs 8 0xa24142a02130321021a932a842989276a2859285954354a1a981978193814381725182a0215053a851a850a882a571a4918475a184a1a081a371a251))).map Grid.toRows)
private def box17503_2_gram449_run0 : Option (Grid 11) := box17503_2_gram449_run0Rows.map Grid.ofRows
private theorem box17503_2_gram449_run0_eq : (box17503_2_gram447_right.bind (run row17503Orientation.signs 8 0xa24142a02130321021a932a842989276a2859285954354a1a981978193814381725182a0215053a851a850a882a571a4918475a184a1a081a371a251)) = box17503_2_gram449_run0 := by decide +kernel

private def box17503_2_gram449_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram449_run0.bind (run row17503Orientation.signs 8 0xa24142a02130321021a932a842989276a2859285954354a1a981978193814381725182a0215053a851a850a8))).map Grid.toRows)
private def box17503_2_gram449_run8 : Option (Grid 11) := box17503_2_gram449_run8Rows.map Grid.ofRows
private theorem box17503_2_gram449_run8_eq : (box17503_2_gram449_run0.bind (run row17503Orientation.signs 8 0xa24142a02130321021a932a842989276a2859285954354a1a981978193814381725182a0215053a851a850a8)) = box17503_2_gram449_run8 := by decide +kernel

private def box17503_2_gram449_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram449_run8.bind (run row17503Orientation.signs 8 0xa24142a02130321021a932a842989276a2859285954354a1a9819781))).map Grid.toRows)
private def box17503_2_gram449_run16 : Option (Grid 11) := box17503_2_gram449_run16Rows.map Grid.ofRows
private theorem box17503_2_gram449_run16_eq : (box17503_2_gram449_run8.bind (run row17503Orientation.signs 8 0xa24142a02130321021a932a842989276a2859285954354a1a9819781)) = box17503_2_gram449_run16 := by decide +kernel

private def box17503_2_gram449_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram449_run16.bind (run row17503Orientation.signs 6 0xa24142a02130321021a932a8))).map Grid.toRows)
private def box17503_2_gram449_run24 : Option (Grid 11) := box17503_2_gram449_run24Rows.map Grid.ofRows
private theorem box17503_2_gram449_run24_eq : (box17503_2_gram449_run16.bind (run row17503Orientation.signs 6 0xa24142a02130321021a932a8)) = box17503_2_gram449_run24 := by decide +kernel

private theorem box17503_2_gram449_run : box17503_2_gram447_right.bind (run row17503Orientation.signs 30 0xa24142a02130321021a932a842989276a2859285954354a1a981978193814381725182a0215053a851a850a882a571a4918475a184a1a081a371a251) = box17503_2_gram449_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa24142a02130321021a932a842989276a2859285954354a1a981978193814381725182a0215053a851a850a882a571a4918475a184a1a081a371a251 box17503_2_gram449_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa24142a02130321021a932a842989276a2859285954354a1a981978193814381725182a0215053a851a850a8 box17503_2_gram449_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa24142a02130321021a932a842989276a2859285954354a1a9819781 box17503_2_gram449_run16_eq (box17503_2_gram449_run24_eq)))

def box17503_2_gram449 : Tree 11 := .close 30 0xa24142a02130321021a932a842989276a2859285954354a1a981978193814381725182a0215053a851a850a882a571a4918475a184a1a081a371a251
private theorem box17503_2_gram449_checked : box17503_2_gram449.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram447_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram449_run (by decide +kernel)

def box17503_2_gram447 : Tree 11 := .split 11 0x71a487a174a1745187a575a154a151a8518375a853a8 1 10 (105126949014548) box17503_2_gram448 box17503_2_gram449
private theorem box17503_2_gram447_checked : box17503_2_gram447.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram446_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram447_run box17503_2_gram447_left_eq box17503_2_gram447_right_eq box17503_2_gram448_checked box17503_2_gram449_checked

private def box17503_2_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram446_right.bind (run row17503Orientation.signs 8 0x8541542142a021a0512021a942989276a28572859184a97475a174a154a19781748184a082a050a8a087918487a14081a25184a075a851a887a384a1a381a081))).map Grid.toRows)
private def box17503_2_gram450_run0 : Option (Grid 11) := box17503_2_gram450_run0Rows.map Grid.ofRows
private theorem box17503_2_gram450_run0_eq : (box17503_2_gram446_right.bind (run row17503Orientation.signs 8 0x8541542142a021a0512021a942989276a28572859184a97475a174a154a19781748184a082a050a8a087918487a14081a25184a075a851a887a384a1a381a081)) = box17503_2_gram450_run0 := by decide +kernel

private def box17503_2_gram450_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram450_run0.bind (run row17503Orientation.signs 8 0x8541542142a021a0512021a942989276a28572859184a97475a174a154a19781748184a082a050a8a087918487a14081))).map Grid.toRows)
private def box17503_2_gram450_run8 : Option (Grid 11) := box17503_2_gram450_run8Rows.map Grid.ofRows
private theorem box17503_2_gram450_run8_eq : (box17503_2_gram450_run0.bind (run row17503Orientation.signs 8 0x8541542142a021a0512021a942989276a28572859184a97475a174a154a19781748184a082a050a8a087918487a14081)) = box17503_2_gram450_run8 := by decide +kernel

private def box17503_2_gram450_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram450_run8.bind (run row17503Orientation.signs 8 0x8541542142a021a0512021a942989276a28572859184a97475a174a154a19781))).map Grid.toRows)
private def box17503_2_gram450_run16 : Option (Grid 11) := box17503_2_gram450_run16Rows.map Grid.ofRows
private theorem box17503_2_gram450_run16_eq : (box17503_2_gram450_run8.bind (run row17503Orientation.signs 8 0x8541542142a021a0512021a942989276a28572859184a97475a174a154a19781)) = box17503_2_gram450_run16 := by decide +kernel

private def box17503_2_gram450_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram450_run16.bind (run row17503Orientation.signs 8 0x8541542142a021a0512021a942989276))).map Grid.toRows)
private def box17503_2_gram450_run24 : Option (Grid 11) := box17503_2_gram450_run24Rows.map Grid.ofRows
private theorem box17503_2_gram450_run24_eq : (box17503_2_gram450_run16.bind (run row17503Orientation.signs 8 0x8541542142a021a0512021a942989276)) = box17503_2_gram450_run24 := by decide +kernel

private theorem box17503_2_gram450_run : box17503_2_gram446_right.bind (run row17503Orientation.signs 32 0x8541542142a021a0512021a942989276a28572859184a97475a174a154a19781748184a082a050a8a087918487a14081a25184a075a851a887a384a1a381a081) = box17503_2_gram450_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x8541542142a021a0512021a942989276a28572859184a97475a174a154a19781748184a082a050a8a087918487a14081a25184a075a851a887a384a1a381a081 box17503_2_gram450_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x8541542142a021a0512021a942989276a28572859184a97475a174a154a19781748184a082a050a8a087918487a14081 box17503_2_gram450_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x8541542142a021a0512021a942989276a28572859184a97475a174a154a19781 box17503_2_gram450_run16_eq (box17503_2_gram450_run24_eq)))

def box17503_2_gram450 : Tree 11 := .close 32 0x8541542142a021a0512021a942989276a28572859184a97475a174a154a19781748184a082a050a8a087918487a14081a25184a075a851a887a384a1a381a081
private theorem box17503_2_gram450_checked : box17503_2_gram450.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram446_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram450_run (by decide +kernel)

def box17503_2_gram446 : Tree 11 := .split 5 0x4081a08384a1a3818031 8 10 (-105126949014550) box17503_2_gram447 box17503_2_gram450
private theorem box17503_2_gram446_checked : box17503_2_gram446.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram444_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram446_run box17503_2_gram446_left_eq box17503_2_gram446_right_eq box17503_2_gram447_checked box17503_2_gram450_checked

def box17503_2_gram444 : Tree 11 := .split 0 0x0 1 8 (120579426961502) box17503_2_gram445 box17503_2_gram446
private theorem box17503_2_gram444_checked : box17503_2_gram444.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram428_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram444_run box17503_2_gram444_left_eq box17503_2_gram444_right_eq box17503_2_gram445_checked box17503_2_gram446_checked

def box17503_2_gram428 : Tree 11 := .split 1 0xa371 8 10 (-118038431887948) box17503_2_gram429 box17503_2_gram444
theorem box17503_2_gram428_checked : box17503_2_gram428.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram427_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram428_run box17503_2_gram428_left_eq box17503_2_gram428_right_eq box17503_2_gram429_checked box17503_2_gram444_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
