module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram2523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2469_right.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_15_gram2523_run0 : Option (Grid 11) := box17503_15_gram2523_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2523_run0_eq : (box17503_15_gram2469_right.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_15_gram2523_run0 := by decide +kernel

private theorem box17503_15_gram2523_run : box17503_15_gram2469_right.bind (run row17503Orientation.signs 1 0x87a1) = box17503_15_gram2523_run0 :=
  box17503_15_gram2523_run0_eq

private def box17503_15_gram2523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2523_run0 0 0 8 10 (-78309170554478) false).map Grid.toRows)
private def box17503_15_gram2523_left : Option (Grid 11) := box17503_15_gram2523_leftRows.map Grid.ofRows
private theorem box17503_15_gram2523_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2523_run0 0 0 8 10 (-78309170554478) false = box17503_15_gram2523_left := by decide +kernel

private def box17503_15_gram2523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2523_run0 0 0 8 10 (-78309170554478) true).map Grid.toRows)
private def box17503_15_gram2523_right : Option (Grid 11) := box17503_15_gram2523_rightRows.map Grid.ofRows
private theorem box17503_15_gram2523_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2523_run0 0 0 8 10 (-78309170554478) true = box17503_15_gram2523_right := by decide +kernel

private def box17503_15_gram2524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2523_left.bind (run row17503Orientation.signs 1 0x83a1))).map Grid.toRows)
private def box17503_15_gram2524_run0 : Option (Grid 11) := box17503_15_gram2524_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2524_run0_eq : (box17503_15_gram2523_left.bind (run row17503Orientation.signs 1 0x83a1)) = box17503_15_gram2524_run0 := by decide +kernel

private theorem box17503_15_gram2524_run : box17503_15_gram2523_left.bind (run row17503Orientation.signs 1 0x83a1) = box17503_15_gram2524_run0 :=
  box17503_15_gram2524_run0_eq

def box17503_15_gram2524 : Tree 11 := .close 1 0x83a1
private theorem box17503_15_gram2524_checked : box17503_15_gram2524.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2523_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2524_run (by decide +kernel)

private def box17503_15_gram2525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2523_right.bind (run row17503Orientation.signs 8 0xa03186a7a69791a451a487a3a18354a1a39197a875a893a8a94191a451a454a1a941519891a451a487a3a183a941a31091a891a4a081a031))).map Grid.toRows)
private def box17503_15_gram2525_run0 : Option (Grid 11) := box17503_15_gram2525_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2525_run0_eq : (box17503_15_gram2523_right.bind (run row17503Orientation.signs 8 0xa03186a7a69791a451a487a3a18354a1a39197a875a893a8a94191a451a454a1a941519891a451a487a3a183a941a31091a891a4a081a031)) = box17503_15_gram2525_run0 := by decide +kernel

private def box17503_15_gram2525_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2525_run0.bind (run row17503Orientation.signs 8 0xa03186a7a69791a451a487a3a18354a1a39197a875a893a8a94191a451a454a1a941519891a451a4))).map Grid.toRows)
private def box17503_15_gram2525_run8 : Option (Grid 11) := box17503_15_gram2525_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2525_run8_eq : (box17503_15_gram2525_run0.bind (run row17503Orientation.signs 8 0xa03186a7a69791a451a487a3a18354a1a39197a875a893a8a94191a451a454a1a941519891a451a4)) = box17503_15_gram2525_run8 := by decide +kernel

private def box17503_15_gram2525_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2525_run8.bind (run row17503Orientation.signs 8 0xa03186a7a69791a451a487a3a18354a1a39197a875a893a8))).map Grid.toRows)
private def box17503_15_gram2525_run16 : Option (Grid 11) := box17503_15_gram2525_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2525_run16_eq : (box17503_15_gram2525_run8.bind (run row17503Orientation.signs 8 0xa03186a7a69791a451a487a3a18354a1a39197a875a893a8)) = box17503_15_gram2525_run16 := by decide +kernel

private def box17503_15_gram2525_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2525_run16.bind (run row17503Orientation.signs 4 0xa03186a7a69791a4))).map Grid.toRows)
private def box17503_15_gram2525_run24 : Option (Grid 11) := box17503_15_gram2525_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2525_run24_eq : (box17503_15_gram2525_run16.bind (run row17503Orientation.signs 4 0xa03186a7a69791a4)) = box17503_15_gram2525_run24 := by decide +kernel

private theorem box17503_15_gram2525_run : box17503_15_gram2523_right.bind (run row17503Orientation.signs 28 0xa03186a7a69791a451a487a3a18354a1a39197a875a893a8a94191a451a454a1a941519891a451a487a3a183a941a31091a891a4a081a031) = box17503_15_gram2525_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa03186a7a69791a451a487a3a18354a1a39197a875a893a8a94191a451a454a1a941519891a451a487a3a183a941a31091a891a4a081a031 box17503_15_gram2525_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa03186a7a69791a451a487a3a18354a1a39197a875a893a8a94191a451a454a1a941519891a451a4 box17503_15_gram2525_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa03186a7a69791a451a487a3a18354a1a39197a875a893a8 box17503_15_gram2525_run16_eq (box17503_15_gram2525_run24_eq)))

private def box17503_15_gram2525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2525_run24 0 0 1 8 (175229480921120) false).map Grid.toRows)
private def box17503_15_gram2525_left : Option (Grid 11) := box17503_15_gram2525_leftRows.map Grid.ofRows
private theorem box17503_15_gram2525_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2525_run24 0 0 1 8 (175229480921120) false = box17503_15_gram2525_left := by decide +kernel

private def box17503_15_gram2525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2525_run24 0 0 1 8 (175229480921120) true).map Grid.toRows)
private def box17503_15_gram2525_right : Option (Grid 11) := box17503_15_gram2525_rightRows.map Grid.ofRows
private theorem box17503_15_gram2525_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2525_run24 0 0 1 8 (175229480921120) true = box17503_15_gram2525_right := by decide +kernel

private def box17503_15_gram2526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2525_left.bind (run row17503Orientation.signs 8 0x312032a8219882a5a28591a492a382a3a293a253a941324053a84296a18343819271a251725142516480a31051986084718384a140a18491a0818031))).map Grid.toRows)
private def box17503_15_gram2526_run0 : Option (Grid 11) := box17503_15_gram2526_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2526_run0_eq : (box17503_15_gram2525_left.bind (run row17503Orientation.signs 8 0x312032a8219882a5a28591a492a382a3a293a253a941324053a84296a18343819271a251725142516480a31051986084718384a140a18491a0818031)) = box17503_15_gram2526_run0 := by decide +kernel

private def box17503_15_gram2526_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2526_run0.bind (run row17503Orientation.signs 8 0x312032a8219882a5a28591a492a382a3a293a253a941324053a84296a18343819271a251725142516480a310))).map Grid.toRows)
private def box17503_15_gram2526_run8 : Option (Grid 11) := box17503_15_gram2526_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2526_run8_eq : (box17503_15_gram2526_run0.bind (run row17503Orientation.signs 8 0x312032a8219882a5a28591a492a382a3a293a253a941324053a84296a18343819271a251725142516480a310)) = box17503_15_gram2526_run8 := by decide +kernel

private def box17503_15_gram2526_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2526_run8.bind (run row17503Orientation.signs 8 0x312032a8219882a5a28591a492a382a3a293a253a941324053a84296))).map Grid.toRows)
private def box17503_15_gram2526_run16 : Option (Grid 11) := box17503_15_gram2526_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2526_run16_eq : (box17503_15_gram2526_run8.bind (run row17503Orientation.signs 8 0x312032a8219882a5a28591a492a382a3a293a253a941324053a84296)) = box17503_15_gram2526_run16 := by decide +kernel

private def box17503_15_gram2526_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2526_run16.bind (run row17503Orientation.signs 6 0x312032a8219882a5a28591a4))).map Grid.toRows)
private def box17503_15_gram2526_run24 : Option (Grid 11) := box17503_15_gram2526_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2526_run24_eq : (box17503_15_gram2526_run16.bind (run row17503Orientation.signs 6 0x312032a8219882a5a28591a4)) = box17503_15_gram2526_run24 := by decide +kernel

private theorem box17503_15_gram2526_run : box17503_15_gram2525_left.bind (run row17503Orientation.signs 30 0x312032a8219882a5a28591a492a382a3a293a253a941324053a84296a18343819271a251725142516480a31051986084718384a140a18491a0818031) = box17503_15_gram2526_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x312032a8219882a5a28591a492a382a3a293a253a941324053a84296a18343819271a251725142516480a31051986084718384a140a18491a0818031 box17503_15_gram2526_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x312032a8219882a5a28591a492a382a3a293a253a941324053a84296a18343819271a251725142516480a310 box17503_15_gram2526_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x312032a8219882a5a28591a492a382a3a293a253a941324053a84296 box17503_15_gram2526_run16_eq (box17503_15_gram2526_run24_eq)))

def box17503_15_gram2526 : Tree 11 := .close 30 0x312032a8219882a5a28591a492a382a3a293a253a941324053a84296a18343819271a251725142516480a31051986084718384a140a18491a0818031
private theorem box17503_15_gram2526_checked : box17503_15_gram2526.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2525_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2526_run (by decide +kernel)

private def box17503_15_gram2527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2525_right.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_15_gram2527_run0 : Option (Grid 11) := box17503_15_gram2527_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2527_run0_eq : (box17503_15_gram2525_right.bind (run row17503Orientation.signs 1 0x8051)) = box17503_15_gram2527_run0 := by decide +kernel

private theorem box17503_15_gram2527_run : box17503_15_gram2525_right.bind (run row17503Orientation.signs 1 0x8051) = box17503_15_gram2527_run0 :=
  box17503_15_gram2527_run0_eq

def box17503_15_gram2527 : Tree 11 := .close 1 0x8051
private theorem box17503_15_gram2527_checked : box17503_15_gram2527.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2525_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2527_run (by decide +kernel)

def box17503_15_gram2525 : Tree 11 := .split 28 0xa03186a7a69791a451a487a3a18354a1a39197a875a893a8a94191a451a454a1a941519891a451a487a3a183a941a31091a891a4a081a031 1 8 (175229480921120) box17503_15_gram2526 box17503_15_gram2527
private theorem box17503_15_gram2525_checked : box17503_15_gram2525.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2523_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2525_run box17503_15_gram2525_left_eq box17503_15_gram2525_right_eq box17503_15_gram2526_checked box17503_15_gram2527_checked

def box17503_15_gram2523 : Tree 11 := .split 1 0x87a1 8 10 (-78309170554478) box17503_15_gram2524 box17503_15_gram2525
theorem box17503_15_gram2523_checked : box17503_15_gram2523.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2469_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2523_run box17503_15_gram2523_left_eq box17503_15_gram2523_right_eq box17503_15_gram2524_checked box17503_15_gram2525_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
