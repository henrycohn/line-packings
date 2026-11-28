module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14.Bounds

/-! # Gram checks for row 29512 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_14_gram76_run : box29512_14_gram75_left.bind (run row29512Orientation.signs 0 0x0) = box29512_14_gram75_left :=
  run_from_zero row29512Orientation.signs 0 box29512_14_gram75_left

private def box29512_14_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram75_left 0 0 0 8 (187252933878527) false).map Grid.toRows)
private def box29512_14_gram76_left : Option (Grid 12) := box29512_14_gram76_leftRows.map Grid.ofRows
private theorem box29512_14_gram76_left_eq : splitChild? row29512Orientation.signs box29512_14_gram75_left 0 0 0 8 (187252933878527) false = box29512_14_gram76_left := by decide +kernel

private def box29512_14_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram75_left 0 0 0 8 (187252933878527) true).map Grid.toRows)
private def box29512_14_gram76_right : Option (Grid 12) := box29512_14_gram76_rightRows.map Grid.ofRows
private theorem box29512_14_gram76_right_eq : splitChild? row29512Orientation.signs box29512_14_gram75_left 0 0 0 8 (187252933878527) true = box29512_14_gram76_right := by decide +kernel

private def box29512_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram76_left.bind (run row29512Orientation.signs 1 0x8130))).map Grid.toRows)
private def box29512_14_gram77_run0 : Option (Grid 12) := box29512_14_gram77_run0Rows.map Grid.ofRows
private theorem box29512_14_gram77_run0_eq : (box29512_14_gram76_left.bind (run row29512Orientation.signs 1 0x8130)) = box29512_14_gram77_run0 := by decide +kernel

private theorem box29512_14_gram77_run : box29512_14_gram76_left.bind (run row29512Orientation.signs 1 0x8130) = box29512_14_gram77_run0 :=
  box29512_14_gram77_run0_eq

private def box29512_14_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram77_run0 0 0 4 8 (-107769450782871) false).map Grid.toRows)
private def box29512_14_gram77_left : Option (Grid 12) := box29512_14_gram77_leftRows.map Grid.ofRows
private theorem box29512_14_gram77_left_eq : splitChild? row29512Orientation.signs box29512_14_gram77_run0 0 0 4 8 (-107769450782871) false = box29512_14_gram77_left := by decide +kernel

private def box29512_14_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram77_run0 0 0 4 8 (-107769450782871) true).map Grid.toRows)
private def box29512_14_gram77_right : Option (Grid 12) := box29512_14_gram77_rightRows.map Grid.ofRows
private theorem box29512_14_gram77_right_eq : splitChild? row29512Orientation.signs box29512_14_gram77_run0 0 0 4 8 (-107769450782871) true = box29512_14_gram77_right := by decide +kernel

private def box29512_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram77_left.bind (run row29512Orientation.signs 3 0x879183408140))).map Grid.toRows)
private def box29512_14_gram78_run0 : Option (Grid 12) := box29512_14_gram78_run0Rows.map Grid.ofRows
private theorem box29512_14_gram78_run0_eq : (box29512_14_gram77_left.bind (run row29512Orientation.signs 3 0x879183408140)) = box29512_14_gram78_run0 := by decide +kernel

private theorem box29512_14_gram78_run : box29512_14_gram77_left.bind (run row29512Orientation.signs 3 0x879183408140) = box29512_14_gram78_run0 :=
  box29512_14_gram78_run0_eq

private def box29512_14_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram78_run0 0 0 0 8 (176214689946537) false).map Grid.toRows)
private def box29512_14_gram78_left : Option (Grid 12) := box29512_14_gram78_leftRows.map Grid.ofRows
private theorem box29512_14_gram78_left_eq : splitChild? row29512Orientation.signs box29512_14_gram78_run0 0 0 0 8 (176214689946537) false = box29512_14_gram78_left := by decide +kernel

private def box29512_14_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram78_run0 0 0 0 8 (176214689946537) true).map Grid.toRows)
private def box29512_14_gram78_right : Option (Grid 12) := box29512_14_gram78_rightRows.map Grid.ofRows
private theorem box29512_14_gram78_right_eq : splitChild? row29512Orientation.signs box29512_14_gram78_run0 0 0 0 8 (176214689946537) true = box29512_14_gram78_right := by decide +kernel

private def box29512_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram78_left.bind (run row29512Orientation.signs 21 0xa65161a5a6516184647276816481a140618761a5a685a184a0846420a187a087a7844280874081408130))).map Grid.toRows)
private def box29512_14_gram79_run0 : Option (Grid 12) := box29512_14_gram79_run0Rows.map Grid.ofRows
private theorem box29512_14_gram79_run0_eq : (box29512_14_gram78_left.bind (run row29512Orientation.signs 21 0xa65161a5a6516184647276816481a140618761a5a685a184a0846420a187a087a7844280874081408130)) = box29512_14_gram79_run0 := by decide +kernel

private theorem box29512_14_gram79_run : box29512_14_gram78_left.bind (run row29512Orientation.signs 21 0xa65161a5a6516184647276816481a140618761a5a685a184a0846420a187a087a7844280874081408130) = box29512_14_gram79_run0 :=
  box29512_14_gram79_run0_eq

private def box29512_14_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram79_run0 0 0 4 8 (-113411671391740) false).map Grid.toRows)
private def box29512_14_gram79_left : Option (Grid 12) := box29512_14_gram79_leftRows.map Grid.ofRows
private theorem box29512_14_gram79_left_eq : splitChild? row29512Orientation.signs box29512_14_gram79_run0 0 0 4 8 (-113411671391740) false = box29512_14_gram79_left := by decide +kernel

private def box29512_14_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram79_run0 0 0 4 8 (-113411671391740) true).map Grid.toRows)
private def box29512_14_gram79_right : Option (Grid 12) := box29512_14_gram79_rightRows.map Grid.ofRows
private theorem box29512_14_gram79_right_eq : splitChild? row29512Orientation.signs box29512_14_gram79_run0 0 0 4 8 (-113411671391740) true = box29512_14_gram79_right := by decide +kernel

private def box29512_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram79_left.bind (run row29512Orientation.signs 32 0x7064605450a360a2708254a153a17681648186718761a651a04161a5a165a68476846184a28386426481a651a34061a5a284a18471846184a084647242803280874083408140))).map Grid.toRows)
private def box29512_14_gram80_run0 : Option (Grid 12) := box29512_14_gram80_run0Rows.map Grid.ofRows
private theorem box29512_14_gram80_run0_eq : (box29512_14_gram79_left.bind (run row29512Orientation.signs 32 0x7064605450a360a2708254a153a17681648186718761a651a04161a5a165a68476846184a28386426481a651a34061a5a284a18471846184a084647242803280874083408140)) = box29512_14_gram80_run0 := by decide +kernel

private def box29512_14_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram80_run0.bind (run row29512Orientation.signs 3 0x7064605450a3))).map Grid.toRows)
private def box29512_14_gram80_run32 : Option (Grid 12) := box29512_14_gram80_run32Rows.map Grid.ofRows
private theorem box29512_14_gram80_run32_eq : (box29512_14_gram80_run0.bind (run row29512Orientation.signs 3 0x7064605450a3)) = box29512_14_gram80_run32 := by decide +kernel

private theorem box29512_14_gram80_run : box29512_14_gram79_left.bind (run row29512Orientation.signs 35 0x7064605450a360a2708254a153a17681648186718761a651a04161a5a165a68476846184a28386426481a651a34061a5a284a18471846184a084647242803280874083408140) = box29512_14_gram80_run32 :=
  run_from_eq row29512Orientation.signs 32 3 0x7064605450a360a2708254a153a17681648186718761a651a04161a5a165a68476846184a28386426481a651a34061a5a284a18471846184a084647242803280874083408140 box29512_14_gram80_run0_eq (box29512_14_gram80_run32_eq)

def box29512_14_gram80 : Tree 12 := .close 35 0x7064605450a360a2708254a153a17681648186718761a651a04161a5a165a68476846184a28386426481a651a34061a5a284a18471846184a084647242803280874083408140
private theorem box29512_14_gram80_checked : box29512_14_gram80.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram79_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram80_run (by decide +kernel)

private def box29512_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram79_right.bind (run row29512Orientation.signs 15 0xa165a68461848642648161a586426481a65161a5a1846184647242808140))).map Grid.toRows)
private def box29512_14_gram81_run0 : Option (Grid 12) := box29512_14_gram81_run0Rows.map Grid.ofRows
private theorem box29512_14_gram81_run0_eq : (box29512_14_gram79_right.bind (run row29512Orientation.signs 15 0xa165a68461848642648161a586426481a65161a5a1846184647242808140)) = box29512_14_gram81_run0 := by decide +kernel

private theorem box29512_14_gram81_run : box29512_14_gram79_right.bind (run row29512Orientation.signs 15 0xa165a68461848642648161a586426481a65161a5a1846184647242808140) = box29512_14_gram81_run0 :=
  box29512_14_gram81_run0_eq

def box29512_14_gram81 : Tree 12 := .close 15 0xa165a68461848642648161a586426481a65161a5a1846184647242808140
private theorem box29512_14_gram81_checked : box29512_14_gram81.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram79_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram81_run (by decide +kernel)

def box29512_14_gram79 : Tree 12 := .split 21 0xa65161a5a6516184647276816481a140618761a5a685a184a0846420a187a087a7844280874081408130 4 8 (-113411671391740) box29512_14_gram80 box29512_14_gram81
private theorem box29512_14_gram79_checked : box29512_14_gram79.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram78_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram79_run box29512_14_gram79_left_eq box29512_14_gram79_right_eq box29512_14_gram80_checked box29512_14_gram81_checked

private def box29512_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram78_right.bind (run row29512Orientation.signs 8 0x61a5a184a1322130a284428032808130))).map Grid.toRows)
private def box29512_14_gram82_run0 : Option (Grid 12) := box29512_14_gram82_run0Rows.map Grid.ofRows
private theorem box29512_14_gram82_run0_eq : (box29512_14_gram78_right.bind (run row29512Orientation.signs 8 0x61a5a184a1322130a284428032808130)) = box29512_14_gram82_run0 := by decide +kernel

private theorem box29512_14_gram82_run : box29512_14_gram78_right.bind (run row29512Orientation.signs 8 0x61a5a184a1322130a284428032808130) = box29512_14_gram82_run0 :=
  box29512_14_gram82_run0_eq

private def box29512_14_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram82_run0 0 0 4 8 (-113411671391740) false).map Grid.toRows)
private def box29512_14_gram82_left : Option (Grid 12) := box29512_14_gram82_leftRows.map Grid.ofRows
private theorem box29512_14_gram82_left_eq : splitChild? row29512Orientation.signs box29512_14_gram82_run0 0 0 4 8 (-113411671391740) false = box29512_14_gram82_left := by decide +kernel

private def box29512_14_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram82_run0 0 0 4 8 (-113411671391740) true).map Grid.toRows)
private def box29512_14_gram82_right : Option (Grid 12) := box29512_14_gram82_rightRows.map Grid.ofRows
private theorem box29512_14_gram82_right_eq : splitChild? row29512Orientation.signs box29512_14_gram82_run0 0 0 4 8 (-113411671391740) true = box29512_14_gram82_right := by decide +kernel

private def box29512_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram82_left.bind (run row29512Orientation.signs 8 0x61a5a651a18461846472768187408140))).map Grid.toRows)
private def box29512_14_gram83_run0 : Option (Grid 12) := box29512_14_gram83_run0Rows.map Grid.ofRows
private theorem box29512_14_gram83_run0_eq : (box29512_14_gram82_left.bind (run row29512Orientation.signs 8 0x61a5a651a18461846472768187408140)) = box29512_14_gram83_run0 := by decide +kernel

private theorem box29512_14_gram83_run : box29512_14_gram82_left.bind (run row29512Orientation.signs 8 0x61a5a651a18461846472768187408140) = box29512_14_gram83_run0 :=
  box29512_14_gram83_run0_eq

private def box29512_14_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram83_run0 0 0 0 8 (181733811912532) false).map Grid.toRows)
private def box29512_14_gram83_left : Option (Grid 12) := box29512_14_gram83_leftRows.map Grid.ofRows
private theorem box29512_14_gram83_left_eq : splitChild? row29512Orientation.signs box29512_14_gram83_run0 0 0 0 8 (181733811912532) false = box29512_14_gram83_left := by decide +kernel

private def box29512_14_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram83_run0 0 0 0 8 (181733811912532) true).map Grid.toRows)
private def box29512_14_gram83_right : Option (Grid 12) := box29512_14_gram83_rightRows.map Grid.ofRows
private theorem box29512_14_gram83_right_eq : splitChild? row29512Orientation.signs box29512_14_gram83_run0 0 0 0 8 (181733811912532) true = box29512_14_gram83_right := by decide +kernel

private def box29512_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram83_left.bind (run row29512Orientation.signs 6 0xa165a6846184647264814280))).map Grid.toRows)
private def box29512_14_gram84_run0 : Option (Grid 12) := box29512_14_gram84_run0Rows.map Grid.ofRows
private theorem box29512_14_gram84_run0_eq : (box29512_14_gram83_left.bind (run row29512Orientation.signs 6 0xa165a6846184647264814280)) = box29512_14_gram84_run0 := by decide +kernel

private theorem box29512_14_gram84_run : box29512_14_gram83_left.bind (run row29512Orientation.signs 6 0xa165a6846184647264814280) = box29512_14_gram84_run0 :=
  box29512_14_gram84_run0_eq

def box29512_14_gram84 : Tree 12 := .close 6 0xa165a6846184647264814280
private theorem box29512_14_gram84_checked : box29512_14_gram84.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram83_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram84_run (by decide +kernel)

private def box29512_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram83_right.bind (run row29512Orientation.signs 6 0xa165a6846184647264814280))).map Grid.toRows)
private def box29512_14_gram85_run0 : Option (Grid 12) := box29512_14_gram85_run0Rows.map Grid.ofRows
private theorem box29512_14_gram85_run0_eq : (box29512_14_gram83_right.bind (run row29512Orientation.signs 6 0xa165a6846184647264814280)) = box29512_14_gram85_run0 := by decide +kernel

private theorem box29512_14_gram85_run : box29512_14_gram83_right.bind (run row29512Orientation.signs 6 0xa165a6846184647264814280) = box29512_14_gram85_run0 :=
  box29512_14_gram85_run0_eq

def box29512_14_gram85 : Tree 12 := .close 6 0xa165a6846184647264814280
private theorem box29512_14_gram85_checked : box29512_14_gram85.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram83_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram85_run (by decide +kernel)

def box29512_14_gram83 : Tree 12 := .split 8 0x61a5a651a18461846472768187408140 0 8 (181733811912532) box29512_14_gram84 box29512_14_gram85
private theorem box29512_14_gram83_checked : box29512_14_gram83.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram82_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram83_run box29512_14_gram83_left_eq box29512_14_gram83_right_eq box29512_14_gram84_checked box29512_14_gram85_checked

private def box29512_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram82_right.bind (run row29512Orientation.signs 7 0x61a5a65161846472768187408140))).map Grid.toRows)
private def box29512_14_gram86_run0 : Option (Grid 12) := box29512_14_gram86_run0Rows.map Grid.ofRows
private theorem box29512_14_gram86_run0_eq : (box29512_14_gram82_right.bind (run row29512Orientation.signs 7 0x61a5a65161846472768187408140)) = box29512_14_gram86_run0 := by decide +kernel

private theorem box29512_14_gram86_run : box29512_14_gram82_right.bind (run row29512Orientation.signs 7 0x61a5a65161846472768187408140) = box29512_14_gram86_run0 :=
  box29512_14_gram86_run0_eq

private def box29512_14_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram86_run0 0 0 0 8 (181733811912532) false).map Grid.toRows)
private def box29512_14_gram86_left : Option (Grid 12) := box29512_14_gram86_leftRows.map Grid.ofRows
private theorem box29512_14_gram86_left_eq : splitChild? row29512Orientation.signs box29512_14_gram86_run0 0 0 0 8 (181733811912532) false = box29512_14_gram86_left := by decide +kernel

private def box29512_14_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram86_run0 0 0 0 8 (181733811912532) true).map Grid.toRows)
private def box29512_14_gram86_right : Option (Grid 12) := box29512_14_gram86_rightRows.map Grid.ofRows
private theorem box29512_14_gram86_right_eq : splitChild? row29512Orientation.signs box29512_14_gram86_run0 0 0 0 8 (181733811912532) true = box29512_14_gram86_right := by decide +kernel

private def box29512_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram86_left.bind (run row29512Orientation.signs 8 0xa165a684a18461846472864264814280))).map Grid.toRows)
private def box29512_14_gram87_run0 : Option (Grid 12) := box29512_14_gram87_run0Rows.map Grid.ofRows
private theorem box29512_14_gram87_run0_eq : (box29512_14_gram86_left.bind (run row29512Orientation.signs 8 0xa165a684a18461846472864264814280)) = box29512_14_gram87_run0 := by decide +kernel

private theorem box29512_14_gram87_run : box29512_14_gram86_left.bind (run row29512Orientation.signs 8 0xa165a684a18461846472864264814280) = box29512_14_gram87_run0 :=
  box29512_14_gram87_run0_eq

def box29512_14_gram87 : Tree 12 := .close 8 0xa165a684a18461846472864264814280
private theorem box29512_14_gram87_checked : box29512_14_gram87.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram86_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram87_run (by decide +kernel)

private def box29512_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram86_right.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140))).map Grid.toRows)
private def box29512_14_gram88_run0 : Option (Grid 12) := box29512_14_gram88_run0Rows.map Grid.ofRows
private theorem box29512_14_gram88_run0_eq : (box29512_14_gram86_right.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140)) = box29512_14_gram88_run0 := by decide +kernel

private theorem box29512_14_gram88_run : box29512_14_gram86_right.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140) = box29512_14_gram88_run0 :=
  box29512_14_gram88_run0_eq

def box29512_14_gram88 : Tree 12 := .close 9 0xa165a684a184618464728642648142808140
private theorem box29512_14_gram88_checked : box29512_14_gram88.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram86_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram88_run (by decide +kernel)

def box29512_14_gram86 : Tree 12 := .split 7 0x61a5a65161846472768187408140 0 8 (181733811912532) box29512_14_gram87 box29512_14_gram88
private theorem box29512_14_gram86_checked : box29512_14_gram86.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram82_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram86_run box29512_14_gram86_left_eq box29512_14_gram86_right_eq box29512_14_gram87_checked box29512_14_gram88_checked

def box29512_14_gram82 : Tree 12 := .split 8 0x61a5a184a1322130a284428032808130 4 8 (-113411671391740) box29512_14_gram83 box29512_14_gram86
private theorem box29512_14_gram82_checked : box29512_14_gram82.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram78_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram82_run box29512_14_gram82_left_eq box29512_14_gram82_right_eq box29512_14_gram83_checked box29512_14_gram86_checked

def box29512_14_gram78 : Tree 12 := .split 3 0x879183408140 0 8 (176214689946537) box29512_14_gram79 box29512_14_gram82
private theorem box29512_14_gram78_checked : box29512_14_gram78.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram77_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram78_run box29512_14_gram78_left_eq box29512_14_gram78_right_eq box29512_14_gram79_checked box29512_14_gram82_checked

private def box29512_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram77_right.bind (run row29512Orientation.signs 2 0x87918140))).map Grid.toRows)
private def box29512_14_gram89_run0 : Option (Grid 12) := box29512_14_gram89_run0Rows.map Grid.ofRows
private theorem box29512_14_gram89_run0_eq : (box29512_14_gram77_right.bind (run row29512Orientation.signs 2 0x87918140)) = box29512_14_gram89_run0 := by decide +kernel

private theorem box29512_14_gram89_run : box29512_14_gram77_right.bind (run row29512Orientation.signs 2 0x87918140) = box29512_14_gram89_run0 :=
  box29512_14_gram89_run0_eq

private def box29512_14_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram89_run0 0 0 0 8 (176214689946537) false).map Grid.toRows)
private def box29512_14_gram89_left : Option (Grid 12) := box29512_14_gram89_leftRows.map Grid.ofRows
private theorem box29512_14_gram89_left_eq : splitChild? row29512Orientation.signs box29512_14_gram89_run0 0 0 0 8 (176214689946537) false = box29512_14_gram89_left := by decide +kernel

private def box29512_14_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram89_run0 0 0 0 8 (176214689946537) true).map Grid.toRows)
private def box29512_14_gram89_right : Option (Grid 12) := box29512_14_gram89_rightRows.map Grid.ofRows
private theorem box29512_14_gram89_right_eq : splitChild? row29512Orientation.signs box29512_14_gram89_run0 0 0 0 8 (176214689946537) true = box29512_14_gram89_right := by decide +kernel

private def box29512_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram89_left.bind (run row29512Orientation.signs 20 0xa65161a56184647276816481a651a140618761a5a184a084a187a087a685a7846482428087408140))).map Grid.toRows)
private def box29512_14_gram90_run0 : Option (Grid 12) := box29512_14_gram90_run0Rows.map Grid.ofRows
private theorem box29512_14_gram90_run0_eq : (box29512_14_gram89_left.bind (run row29512Orientation.signs 20 0xa65161a56184647276816481a651a140618761a5a184a084a187a087a685a7846482428087408140)) = box29512_14_gram90_run0 := by decide +kernel

private theorem box29512_14_gram90_run : box29512_14_gram89_left.bind (run row29512Orientation.signs 20 0xa65161a56184647276816481a651a140618761a5a184a084a187a087a685a7846482428087408140) = box29512_14_gram90_run0 :=
  box29512_14_gram90_run0_eq

private def box29512_14_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram90_run0 0 0 4 8 (-102127230174003) false).map Grid.toRows)
private def box29512_14_gram90_left : Option (Grid 12) := box29512_14_gram90_leftRows.map Grid.ofRows
private theorem box29512_14_gram90_left_eq : splitChild? row29512Orientation.signs box29512_14_gram90_run0 0 0 4 8 (-102127230174003) false = box29512_14_gram90_left := by decide +kernel

private def box29512_14_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram90_run0 0 0 4 8 (-102127230174003) true).map Grid.toRows)
private def box29512_14_gram90_right : Option (Grid 12) := box29512_14_gram90_rightRows.map Grid.ofRows
private theorem box29512_14_gram90_right_eq : splitChild? row29512Orientation.signs box29512_14_gram90_run0 0 0 4 8 (-102127230174003) true = box29512_14_gram90_right := by decide +kernel

private def box29512_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram90_left.bind (run row29512Orientation.signs 32 0xa165a6846184863264816381a14063a761a581a47684864264816381a651a041a740a340a14061a5a165618486426481a651a04161a5a165a1846184a08464724280328083408140))).map Grid.toRows)
private def box29512_14_gram91_run0 : Option (Grid 12) := box29512_14_gram91_run0Rows.map Grid.ofRows
private theorem box29512_14_gram91_run0_eq : (box29512_14_gram90_left.bind (run row29512Orientation.signs 32 0xa165a6846184863264816381a14063a761a581a47684864264816381a651a041a740a340a14061a5a165618486426481a651a04161a5a165a1846184a08464724280328083408140)) = box29512_14_gram91_run0 := by decide +kernel

private def box29512_14_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram91_run0.bind (run row29512Orientation.signs 4 0xa165a68461848632))).map Grid.toRows)
private def box29512_14_gram91_run32 : Option (Grid 12) := box29512_14_gram91_run32Rows.map Grid.ofRows
private theorem box29512_14_gram91_run32_eq : (box29512_14_gram91_run0.bind (run row29512Orientation.signs 4 0xa165a68461848632)) = box29512_14_gram91_run32 := by decide +kernel

private theorem box29512_14_gram91_run : box29512_14_gram90_left.bind (run row29512Orientation.signs 36 0xa165a6846184863264816381a14063a761a581a47684864264816381a651a041a740a340a14061a5a165618486426481a651a04161a5a165a1846184a08464724280328083408140) = box29512_14_gram91_run32 :=
  run_from_eq row29512Orientation.signs 32 4 0xa165a6846184863264816381a14063a761a581a47684864264816381a651a041a740a340a14061a5a165618486426481a651a04161a5a165a1846184a08464724280328083408140 box29512_14_gram91_run0_eq (box29512_14_gram91_run32_eq)

def box29512_14_gram91 : Tree 12 := .close 36 0xa165a6846184863264816381a14063a761a581a47684864264816381a651a041a740a340a14061a5a165618486426481a651a04161a5a165a1846184a08464724280328083408140
private theorem box29512_14_gram91_checked : box29512_14_gram91.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram90_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram91_run (by decide +kernel)

private def box29512_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram90_right.bind (run row29512Orientation.signs 19 0x876464818671876161a581a486426481a65161a5a165a1847184618464728721428087408140))).map Grid.toRows)
private def box29512_14_gram92_run0 : Option (Grid 12) := box29512_14_gram92_run0Rows.map Grid.ofRows
private theorem box29512_14_gram92_run0_eq : (box29512_14_gram90_right.bind (run row29512Orientation.signs 19 0x876464818671876161a581a486426481a65161a5a165a1847184618464728721428087408140)) = box29512_14_gram92_run0 := by decide +kernel

private theorem box29512_14_gram92_run : box29512_14_gram90_right.bind (run row29512Orientation.signs 19 0x876464818671876161a581a486426481a65161a5a165a1847184618464728721428087408140) = box29512_14_gram92_run0 :=
  box29512_14_gram92_run0_eq

def box29512_14_gram92 : Tree 12 := .close 19 0x876464818671876161a581a486426481a65161a5a165a1847184618464728721428087408140
private theorem box29512_14_gram92_checked : box29512_14_gram92.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram90_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram92_run (by decide +kernel)

def box29512_14_gram90 : Tree 12 := .split 20 0xa65161a56184647276816481a651a140618761a5a184a084a187a087a685a7846482428087408140 4 8 (-102127230174003) box29512_14_gram91 box29512_14_gram92
private theorem box29512_14_gram90_checked : box29512_14_gram90.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram89_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram90_run box29512_14_gram90_left_eq box29512_14_gram90_right_eq box29512_14_gram91_checked box29512_14_gram92_checked

private def box29512_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram89_right.bind (run row29512Orientation.signs 7 0x6420a1876187a784874242808140))).map Grid.toRows)
private def box29512_14_gram93_run0 : Option (Grid 12) := box29512_14_gram93_run0Rows.map Grid.ofRows
private theorem box29512_14_gram93_run0_eq : (box29512_14_gram89_right.bind (run row29512Orientation.signs 7 0x6420a1876187a784874242808140)) = box29512_14_gram93_run0 := by decide +kernel

private theorem box29512_14_gram93_run : box29512_14_gram89_right.bind (run row29512Orientation.signs 7 0x6420a1876187a784874242808140) = box29512_14_gram93_run0 :=
  box29512_14_gram93_run0_eq

private def box29512_14_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram93_run0 0 0 4 8 (-102127230174003) false).map Grid.toRows)
private def box29512_14_gram93_left : Option (Grid 12) := box29512_14_gram93_leftRows.map Grid.ofRows
private theorem box29512_14_gram93_left_eq : splitChild? row29512Orientation.signs box29512_14_gram93_run0 0 0 4 8 (-102127230174003) false = box29512_14_gram93_left := by decide +kernel

private def box29512_14_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram93_run0 0 0 4 8 (-102127230174003) true).map Grid.toRows)
private def box29512_14_gram93_right : Option (Grid 12) := box29512_14_gram93_rightRows.map Grid.ofRows
private theorem box29512_14_gram93_right_eq : splitChild? row29512Orientation.signs box29512_14_gram93_run0 0 0 4 8 (-102127230174003) true = box29512_14_gram93_right := by decide +kernel

private def box29512_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram93_left.bind (run row29512Orientation.signs 9 0x61a576846481a65161a5a65161a5a1848140))).map Grid.toRows)
private def box29512_14_gram94_run0 : Option (Grid 12) := box29512_14_gram94_run0Rows.map Grid.ofRows
private theorem box29512_14_gram94_run0_eq : (box29512_14_gram93_left.bind (run row29512Orientation.signs 9 0x61a576846481a65161a5a65161a5a1848140)) = box29512_14_gram94_run0 := by decide +kernel

private theorem box29512_14_gram94_run : box29512_14_gram93_left.bind (run row29512Orientation.signs 9 0x61a576846481a65161a5a65161a5a1848140) = box29512_14_gram94_run0 :=
  box29512_14_gram94_run0_eq

private def box29512_14_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram94_run0 0 0 0 8 (181733811912532) false).map Grid.toRows)
private def box29512_14_gram94_left : Option (Grid 12) := box29512_14_gram94_leftRows.map Grid.ofRows
private theorem box29512_14_gram94_left_eq : splitChild? row29512Orientation.signs box29512_14_gram94_run0 0 0 0 8 (181733811912532) false = box29512_14_gram94_left := by decide +kernel

private def box29512_14_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram94_run0 0 0 0 8 (181733811912532) true).map Grid.toRows)
private def box29512_14_gram94_right : Option (Grid 12) := box29512_14_gram94_rightRows.map Grid.ofRows
private theorem box29512_14_gram94_right_eq : splitChild? row29512Orientation.signs box29512_14_gram94_run0 0 0 0 8 (181733811912532) true = box29512_14_gram94_right := by decide +kernel

private def box29512_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram94_left.bind (run row29512Orientation.signs 7 0xa165a68461846472864264814280))).map Grid.toRows)
private def box29512_14_gram95_run0 : Option (Grid 12) := box29512_14_gram95_run0Rows.map Grid.ofRows
private theorem box29512_14_gram95_run0_eq : (box29512_14_gram94_left.bind (run row29512Orientation.signs 7 0xa165a68461846472864264814280)) = box29512_14_gram95_run0 := by decide +kernel

private theorem box29512_14_gram95_run : box29512_14_gram94_left.bind (run row29512Orientation.signs 7 0xa165a68461846472864264814280) = box29512_14_gram95_run0 :=
  box29512_14_gram95_run0_eq

def box29512_14_gram95 : Tree 12 := .close 7 0xa165a68461846472864264814280
private theorem box29512_14_gram95_checked : box29512_14_gram95.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram94_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram95_run (by decide +kernel)

private def box29512_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram94_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140))).map Grid.toRows)
private def box29512_14_gram96_run0 : Option (Grid 12) := box29512_14_gram96_run0Rows.map Grid.ofRows
private theorem box29512_14_gram96_run0_eq : (box29512_14_gram94_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140)) = box29512_14_gram96_run0 := by decide +kernel

private theorem box29512_14_gram96_run : box29512_14_gram94_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140) = box29512_14_gram96_run0 :=
  box29512_14_gram96_run0_eq

def box29512_14_gram96 : Tree 12 := .close 8 0xa165a684618464728642648142808140
private theorem box29512_14_gram96_checked : box29512_14_gram96.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram94_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram96_run (by decide +kernel)

def box29512_14_gram94 : Tree 12 := .split 9 0x61a576846481a65161a5a65161a5a1848140 0 8 (181733811912532) box29512_14_gram95 box29512_14_gram96
private theorem box29512_14_gram94_checked : box29512_14_gram94.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram93_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram94_run box29512_14_gram94_left_eq box29512_14_gram94_right_eq box29512_14_gram95_checked box29512_14_gram96_checked

private def box29512_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram93_right.bind (run row29512Orientation.signs 8 0x768461a56481a65161a5a18464727681))).map Grid.toRows)
private def box29512_14_gram97_run0 : Option (Grid 12) := box29512_14_gram97_run0Rows.map Grid.ofRows
private theorem box29512_14_gram97_run0_eq : (box29512_14_gram93_right.bind (run row29512Orientation.signs 8 0x768461a56481a65161a5a18464727681)) = box29512_14_gram97_run0 := by decide +kernel

private theorem box29512_14_gram97_run : box29512_14_gram93_right.bind (run row29512Orientation.signs 8 0x768461a56481a65161a5a18464727681) = box29512_14_gram97_run0 :=
  box29512_14_gram97_run0_eq

private def box29512_14_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram97_run0 0 0 0 8 (181733811912532) false).map Grid.toRows)
private def box29512_14_gram97_left : Option (Grid 12) := box29512_14_gram97_leftRows.map Grid.ofRows
private theorem box29512_14_gram97_left_eq : splitChild? row29512Orientation.signs box29512_14_gram97_run0 0 0 0 8 (181733811912532) false = box29512_14_gram97_left := by decide +kernel

private def box29512_14_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram97_run0 0 0 0 8 (181733811912532) true).map Grid.toRows)
private def box29512_14_gram97_right : Option (Grid 12) := box29512_14_gram97_rightRows.map Grid.ofRows
private theorem box29512_14_gram97_right_eq : splitChild? row29512Orientation.signs box29512_14_gram97_run0 0 0 0 8 (181733811912532) true = box29512_14_gram97_right := by decide +kernel

private def box29512_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram97_left.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140))).map Grid.toRows)
private def box29512_14_gram98_run0 : Option (Grid 12) := box29512_14_gram98_run0Rows.map Grid.ofRows
private theorem box29512_14_gram98_run0_eq : (box29512_14_gram97_left.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140)) = box29512_14_gram98_run0 := by decide +kernel

private theorem box29512_14_gram98_run : box29512_14_gram97_left.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140) = box29512_14_gram98_run0 :=
  box29512_14_gram98_run0_eq

def box29512_14_gram98 : Tree 12 := .close 8 0xa165a684618464728642648142808140
private theorem box29512_14_gram98_checked : box29512_14_gram98.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram97_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram98_run (by decide +kernel)

private def box29512_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram97_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140))).map Grid.toRows)
private def box29512_14_gram99_run0 : Option (Grid 12) := box29512_14_gram99_run0Rows.map Grid.ofRows
private theorem box29512_14_gram99_run0_eq : (box29512_14_gram97_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140)) = box29512_14_gram99_run0 := by decide +kernel

private theorem box29512_14_gram99_run : box29512_14_gram97_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140) = box29512_14_gram99_run0 :=
  box29512_14_gram99_run0_eq

def box29512_14_gram99 : Tree 12 := .close 8 0xa165a684618464728642648142808140
private theorem box29512_14_gram99_checked : box29512_14_gram99.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram97_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram99_run (by decide +kernel)

def box29512_14_gram97 : Tree 12 := .split 8 0x768461a56481a65161a5a18464727681 0 8 (181733811912532) box29512_14_gram98 box29512_14_gram99
private theorem box29512_14_gram97_checked : box29512_14_gram97.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram93_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram97_run box29512_14_gram97_left_eq box29512_14_gram97_right_eq box29512_14_gram98_checked box29512_14_gram99_checked

def box29512_14_gram93 : Tree 12 := .split 7 0x6420a1876187a784874242808140 4 8 (-102127230174003) box29512_14_gram94 box29512_14_gram97
private theorem box29512_14_gram93_checked : box29512_14_gram93.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram89_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram93_run box29512_14_gram93_left_eq box29512_14_gram93_right_eq box29512_14_gram94_checked box29512_14_gram97_checked

def box29512_14_gram89 : Tree 12 := .split 2 0x87918140 0 8 (176214689946537) box29512_14_gram90 box29512_14_gram93
private theorem box29512_14_gram89_checked : box29512_14_gram89.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram77_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram89_run box29512_14_gram89_left_eq box29512_14_gram89_right_eq box29512_14_gram90_checked box29512_14_gram93_checked

def box29512_14_gram77 : Tree 12 := .split 1 0x8130 4 8 (-107769450782871) box29512_14_gram78 box29512_14_gram89
private theorem box29512_14_gram77_checked : box29512_14_gram77.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram76_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram77_run box29512_14_gram77_left_eq box29512_14_gram77_right_eq box29512_14_gram78_checked box29512_14_gram89_checked

private def box29512_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram76_right.bind (run row29512Orientation.signs 2 0x81308320))).map Grid.toRows)
private def box29512_14_gram100_run0 : Option (Grid 12) := box29512_14_gram100_run0Rows.map Grid.ofRows
private theorem box29512_14_gram100_run0_eq : (box29512_14_gram76_right.bind (run row29512Orientation.signs 2 0x81308320)) = box29512_14_gram100_run0 := by decide +kernel

private theorem box29512_14_gram100_run : box29512_14_gram76_right.bind (run row29512Orientation.signs 2 0x81308320) = box29512_14_gram100_run0 :=
  box29512_14_gram100_run0_eq

private def box29512_14_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram100_run0 0 0 4 8 (-107769450782871) false).map Grid.toRows)
private def box29512_14_gram100_left : Option (Grid 12) := box29512_14_gram100_leftRows.map Grid.ofRows
private theorem box29512_14_gram100_left_eq : splitChild? row29512Orientation.signs box29512_14_gram100_run0 0 0 4 8 (-107769450782871) false = box29512_14_gram100_left := by decide +kernel

private def box29512_14_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram100_run0 0 0 4 8 (-107769450782871) true).map Grid.toRows)
private def box29512_14_gram100_right : Option (Grid 12) := box29512_14_gram100_rightRows.map Grid.ofRows
private theorem box29512_14_gram100_right_eq : splitChild? row29512Orientation.signs box29512_14_gram100_run0 0 0 4 8 (-107769450782871) true = box29512_14_gram100_right := by decide +kernel

private theorem box29512_14_gram101_run : box29512_14_gram100_left.bind (run row29512Orientation.signs 0 0x0) = box29512_14_gram100_left :=
  run_from_zero row29512Orientation.signs 0 box29512_14_gram100_left

private def box29512_14_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram100_left 0 0 0 8 (198291177810516) false).map Grid.toRows)
private def box29512_14_gram101_left : Option (Grid 12) := box29512_14_gram101_leftRows.map Grid.ofRows
private theorem box29512_14_gram101_left_eq : splitChild? row29512Orientation.signs box29512_14_gram100_left 0 0 0 8 (198291177810516) false = box29512_14_gram101_left := by decide +kernel

private def box29512_14_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram100_left 0 0 0 8 (198291177810516) true).map Grid.toRows)
private def box29512_14_gram101_right : Option (Grid 12) := box29512_14_gram101_rightRows.map Grid.ofRows
private theorem box29512_14_gram101_right_eq : splitChild? row29512Orientation.signs box29512_14_gram100_left 0 0 0 8 (198291177810516) true = box29512_14_gram101_right := by decide +kernel

private def box29512_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram101_left.bind (run row29512Orientation.signs 11 0x61a5a685a184a1322130a28487424280328081408130))).map Grid.toRows)
private def box29512_14_gram102_run0 : Option (Grid 12) := box29512_14_gram102_run0Rows.map Grid.ofRows
private theorem box29512_14_gram102_run0_eq : (box29512_14_gram101_left.bind (run row29512Orientation.signs 11 0x61a5a685a184a1322130a28487424280328081408130)) = box29512_14_gram102_run0 := by decide +kernel

private theorem box29512_14_gram102_run : box29512_14_gram101_left.bind (run row29512Orientation.signs 11 0x61a5a685a184a1322130a28487424280328081408130) = box29512_14_gram102_run0 :=
  box29512_14_gram102_run0_eq

private def box29512_14_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram102_run0 0 0 4 8 (-113411671391740) false).map Grid.toRows)
private def box29512_14_gram102_left : Option (Grid 12) := box29512_14_gram102_leftRows.map Grid.ofRows
private theorem box29512_14_gram102_left_eq : splitChild? row29512Orientation.signs box29512_14_gram102_run0 0 0 4 8 (-113411671391740) false = box29512_14_gram102_left := by decide +kernel

private def box29512_14_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram102_run0 0 0 4 8 (-113411671391740) true).map Grid.toRows)
private def box29512_14_gram102_right : Option (Grid 12) := box29512_14_gram102_rightRows.map Grid.ofRows
private theorem box29512_14_gram102_right_eq : splitChild? row29512Orientation.signs box29512_14_gram102_run0 0 0 4 8 (-113411671391740) true = box29512_14_gram102_right := by decide +kernel

private def box29512_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram102_left.bind (run row29512Orientation.signs 30 0x6184708286728740648776847082867276816481874071406487708286726172768187407140213061a5a18421837082647276813280874083408140))).map Grid.toRows)
private def box29512_14_gram103_run0 : Option (Grid 12) := box29512_14_gram103_run0Rows.map Grid.ofRows
private theorem box29512_14_gram103_run0_eq : (box29512_14_gram102_left.bind (run row29512Orientation.signs 30 0x6184708286728740648776847082867276816481874071406487708286726172768187407140213061a5a18421837082647276813280874083408140)) = box29512_14_gram103_run0 := by decide +kernel

private theorem box29512_14_gram103_run : box29512_14_gram102_left.bind (run row29512Orientation.signs 30 0x6184708286728740648776847082867276816481874071406487708286726172768187407140213061a5a18421837082647276813280874083408140) = box29512_14_gram103_run0 :=
  box29512_14_gram103_run0_eq

private def box29512_14_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram103_run0 0 0 0 8 (192772055844521) false).map Grid.toRows)
private def box29512_14_gram103_left : Option (Grid 12) := box29512_14_gram103_leftRows.map Grid.ofRows
private theorem box29512_14_gram103_left_eq : splitChild? row29512Orientation.signs box29512_14_gram103_run0 0 0 0 8 (192772055844521) false = box29512_14_gram103_left := by decide +kernel

private def box29512_14_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram103_run0 0 0 0 8 (192772055844521) true).map Grid.toRows)
private def box29512_14_gram103_right : Option (Grid 12) := box29512_14_gram103_rightRows.map Grid.ofRows
private theorem box29512_14_gram103_right_eq : splitChild? row29512Orientation.signs box29512_14_gram103_run0 0 0 0 8 (192772055844521) true = box29512_14_gram103_right := by decide +kernel

private def box29512_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram103_left.bind (run row29512Orientation.signs 10 0xa165a684a1846184867264727681648142808140))).map Grid.toRows)
private def box29512_14_gram104_run0 : Option (Grid 12) := box29512_14_gram104_run0Rows.map Grid.ofRows
private theorem box29512_14_gram104_run0_eq : (box29512_14_gram103_left.bind (run row29512Orientation.signs 10 0xa165a684a1846184867264727681648142808140)) = box29512_14_gram104_run0 := by decide +kernel

private theorem box29512_14_gram104_run : box29512_14_gram103_left.bind (run row29512Orientation.signs 10 0xa165a684a1846184867264727681648142808140) = box29512_14_gram104_run0 :=
  box29512_14_gram104_run0_eq

def box29512_14_gram104 : Tree 12 := .close 10 0xa165a684a1846184867264727681648142808140
private theorem box29512_14_gram104_checked : box29512_14_gram104.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram103_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram104_run (by decide +kernel)

private def box29512_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram103_right.bind (run row29512Orientation.signs 26 0x6271762171402130718661a5a165a6847684a18461842183708286726472874276816481a6514280328087408340814071408320))).map Grid.toRows)
private def box29512_14_gram105_run0 : Option (Grid 12) := box29512_14_gram105_run0Rows.map Grid.ofRows
private theorem box29512_14_gram105_run0_eq : (box29512_14_gram103_right.bind (run row29512Orientation.signs 26 0x6271762171402130718661a5a165a6847684a18461842183708286726472874276816481a6514280328087408340814071408320)) = box29512_14_gram105_run0 := by decide +kernel

private theorem box29512_14_gram105_run : box29512_14_gram103_right.bind (run row29512Orientation.signs 26 0x6271762171402130718661a5a165a6847684a18461842183708286726472874276816481a6514280328087408340814071408320) = box29512_14_gram105_run0 :=
  box29512_14_gram105_run0_eq

def box29512_14_gram105 : Tree 12 := .close 26 0x6271762171402130718661a5a165a6847684a18461842183708286726472874276816481a6514280328087408340814071408320
private theorem box29512_14_gram105_checked : box29512_14_gram105.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram103_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram105_run (by decide +kernel)

def box29512_14_gram103 : Tree 12 := .split 30 0x6184708286728740648776847082867276816481874071406487708286726172768187407140213061a5a18421837082647276813280874083408140 0 8 (192772055844521) box29512_14_gram104 box29512_14_gram105
private theorem box29512_14_gram103_checked : box29512_14_gram103.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram102_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram103_run box29512_14_gram103_left_eq box29512_14_gram103_right_eq box29512_14_gram104_checked box29512_14_gram105_checked

private def box29512_14_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram102_right.bind (run row29512Orientation.signs 18 0x648761a57684a651874061a56184708264818740a1846184708264727681428087408140))).map Grid.toRows)
private def box29512_14_gram106_run0 : Option (Grid 12) := box29512_14_gram106_run0Rows.map Grid.ofRows
private theorem box29512_14_gram106_run0_eq : (box29512_14_gram102_right.bind (run row29512Orientation.signs 18 0x648761a57684a651874061a56184708264818740a1846184708264727681428087408140)) = box29512_14_gram106_run0 := by decide +kernel

private theorem box29512_14_gram106_run : box29512_14_gram102_right.bind (run row29512Orientation.signs 18 0x648761a57684a651874061a56184708264818740a1846184708264727681428087408140) = box29512_14_gram106_run0 :=
  box29512_14_gram106_run0_eq

private def box29512_14_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram106_run0 0 0 0 8 (192772055844521) false).map Grid.toRows)
private def box29512_14_gram106_left : Option (Grid 12) := box29512_14_gram106_leftRows.map Grid.ofRows
private theorem box29512_14_gram106_left_eq : splitChild? row29512Orientation.signs box29512_14_gram106_run0 0 0 0 8 (192772055844521) false = box29512_14_gram106_left := by decide +kernel

private def box29512_14_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram106_run0 0 0 0 8 (192772055844521) true).map Grid.toRows)
private def box29512_14_gram106_right : Option (Grid 12) := box29512_14_gram106_rightRows.map Grid.ofRows
private theorem box29512_14_gram106_right_eq : splitChild? row29512Orientation.signs box29512_14_gram106_run0 0 0 0 8 (192772055844521) true = box29512_14_gram106_right := by decide +kernel

private def box29512_14_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram106_left.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140))).map Grid.toRows)
private def box29512_14_gram107_run0 : Option (Grid 12) := box29512_14_gram107_run0Rows.map Grid.ofRows
private theorem box29512_14_gram107_run0_eq : (box29512_14_gram106_left.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140)) = box29512_14_gram107_run0 := by decide +kernel

private theorem box29512_14_gram107_run : box29512_14_gram106_left.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140) = box29512_14_gram107_run0 :=
  box29512_14_gram107_run0_eq

def box29512_14_gram107 : Tree 12 := .close 9 0xa165a684a184618464728642648142808140
private theorem box29512_14_gram107_checked : box29512_14_gram107.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram106_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram107_run (by decide +kernel)

private def box29512_14_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram106_right.bind (run row29512Orientation.signs 14 0xa165a68461848642648161a5a684a184867264726481428087408140))).map Grid.toRows)
private def box29512_14_gram108_run0 : Option (Grid 12) := box29512_14_gram108_run0Rows.map Grid.ofRows
private theorem box29512_14_gram108_run0_eq : (box29512_14_gram106_right.bind (run row29512Orientation.signs 14 0xa165a68461848642648161a5a684a184867264726481428087408140)) = box29512_14_gram108_run0 := by decide +kernel

private theorem box29512_14_gram108_run : box29512_14_gram106_right.bind (run row29512Orientation.signs 14 0xa165a68461848642648161a5a684a184867264726481428087408140) = box29512_14_gram108_run0 :=
  box29512_14_gram108_run0_eq

def box29512_14_gram108 : Tree 12 := .close 14 0xa165a68461848642648161a5a684a184867264726481428087408140
private theorem box29512_14_gram108_checked : box29512_14_gram108.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram106_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram108_run (by decide +kernel)

def box29512_14_gram106 : Tree 12 := .split 18 0x648761a57684a651874061a56184708264818740a1846184708264727681428087408140 0 8 (192772055844521) box29512_14_gram107 box29512_14_gram108
private theorem box29512_14_gram106_checked : box29512_14_gram106.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram102_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram106_run box29512_14_gram106_left_eq box29512_14_gram106_right_eq box29512_14_gram107_checked box29512_14_gram108_checked

def box29512_14_gram102 : Tree 12 := .split 11 0x61a5a685a184a1322130a28487424280328081408130 4 8 (-113411671391740) box29512_14_gram103 box29512_14_gram106
private theorem box29512_14_gram102_checked : box29512_14_gram102.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram101_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram102_run box29512_14_gram102_left_eq box29512_14_gram102_right_eq box29512_14_gram103_checked box29512_14_gram106_checked

private def box29512_14_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram101_right.bind (run row29512Orientation.signs 11 0x21303210879181302130218332808740834081408320))).map Grid.toRows)
private def box29512_14_gram109_run0 : Option (Grid 12) := box29512_14_gram109_run0Rows.map Grid.ofRows
private theorem box29512_14_gram109_run0_eq : (box29512_14_gram101_right.bind (run row29512Orientation.signs 11 0x21303210879181302130218332808740834081408320)) = box29512_14_gram109_run0 := by decide +kernel

private theorem box29512_14_gram109_run : box29512_14_gram101_right.bind (run row29512Orientation.signs 11 0x21303210879181302130218332808740834081408320) = box29512_14_gram109_run0 :=
  box29512_14_gram109_run0_eq

private def box29512_14_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram109_run0 0 0 4 8 (-113411671391740) false).map Grid.toRows)
private def box29512_14_gram109_left : Option (Grid 12) := box29512_14_gram109_leftRows.map Grid.ofRows
private theorem box29512_14_gram109_left_eq : splitChild? row29512Orientation.signs box29512_14_gram109_run0 0 0 4 8 (-113411671391740) false = box29512_14_gram109_left := by decide +kernel

private def box29512_14_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram109_run0 0 0 4 8 (-113411671391740) true).map Grid.toRows)
private def box29512_14_gram109_right : Option (Grid 12) := box29512_14_gram109_rightRows.map Grid.ofRows
private theorem box29512_14_gram109_right_eq : splitChild? row29512Orientation.signs box29512_14_gram109_run0 0 0 4 8 (-113411671391740) true = box29512_14_gram109_right := by decide +kernel

private def box29512_14_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram109_left.bind (run row29512Orientation.signs 32 0xa165a1848143a6726172768171402130321061a5a784a284a184a2834283218370828721428083408140714021303210a38421838143708280328721874083408140))).map Grid.toRows)
private def box29512_14_gram110_run0 : Option (Grid 12) := box29512_14_gram110_run0Rows.map Grid.ofRows
private theorem box29512_14_gram110_run0_eq : (box29512_14_gram109_left.bind (run row29512Orientation.signs 32 0xa165a1848143a6726172768171402130321061a5a784a284a184a2834283218370828721428083408140714021303210a38421838143708280328721874083408140)) = box29512_14_gram110_run0 := by decide +kernel

private def box29512_14_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram110_run0.bind (run row29512Orientation.signs 1 0xa165))).map Grid.toRows)
private def box29512_14_gram110_run32 : Option (Grid 12) := box29512_14_gram110_run32Rows.map Grid.ofRows
private theorem box29512_14_gram110_run32_eq : (box29512_14_gram110_run0.bind (run row29512Orientation.signs 1 0xa165)) = box29512_14_gram110_run32 := by decide +kernel

private theorem box29512_14_gram110_run : box29512_14_gram109_left.bind (run row29512Orientation.signs 33 0xa165a1848143a6726172768171402130321061a5a784a284a184a2834283218370828721428083408140714021303210a38421838143708280328721874083408140) = box29512_14_gram110_run32 :=
  run_from_eq row29512Orientation.signs 32 1 0xa165a1848143a6726172768171402130321061a5a784a284a184a2834283218370828721428083408140714021303210a38421838143708280328721874083408140 box29512_14_gram110_run0_eq (box29512_14_gram110_run32_eq)

def box29512_14_gram110 : Tree 12 := .close 33 0xa165a1848143a6726172768171402130321061a5a784a284a184a2834283218370828721428083408140714021303210a38421838143708280328721874083408140
private theorem box29512_14_gram110_checked : box29512_14_gram110.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram109_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram110_run (by decide +kernel)

private def box29512_14_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram109_right.bind (run row29512Orientation.signs 16 0x21307140321070828721714021303210a6857082872171402183708287218140))).map Grid.toRows)
private def box29512_14_gram111_run0 : Option (Grid 12) := box29512_14_gram111_run0Rows.map Grid.ofRows
private theorem box29512_14_gram111_run0_eq : (box29512_14_gram109_right.bind (run row29512Orientation.signs 16 0x21307140321070828721714021303210a6857082872171402183708287218140)) = box29512_14_gram111_run0 := by decide +kernel

private theorem box29512_14_gram111_run : box29512_14_gram109_right.bind (run row29512Orientation.signs 16 0x21307140321070828721714021303210a6857082872171402183708287218140) = box29512_14_gram111_run0 :=
  box29512_14_gram111_run0_eq

private def box29512_14_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram111_run0 0 0 0 8 (203810299776511) false).map Grid.toRows)
private def box29512_14_gram111_left : Option (Grid 12) := box29512_14_gram111_leftRows.map Grid.ofRows
private theorem box29512_14_gram111_left_eq : splitChild? row29512Orientation.signs box29512_14_gram111_run0 0 0 0 8 (203810299776511) false = box29512_14_gram111_left := by decide +kernel

private def box29512_14_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram111_run0 0 0 0 8 (203810299776511) true).map Grid.toRows)
private def box29512_14_gram111_right : Option (Grid 12) := box29512_14_gram111_rightRows.map Grid.ofRows
private theorem box29512_14_gram111_right_eq : splitChild? row29512Orientation.signs box29512_14_gram111_run0 0 0 0 8 (203810299776511) true = box29512_14_gram111_right := by decide +kernel

private def box29512_14_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram111_left.bind (run row29512Orientation.signs 27 0x627176217140718661a5a1657082a6728672617276818721a7407140213061a5a784a284a184a0842183708287214280328083408140))).map Grid.toRows)
private def box29512_14_gram112_run0 : Option (Grid 12) := box29512_14_gram112_run0Rows.map Grid.ofRows
private theorem box29512_14_gram112_run0_eq : (box29512_14_gram111_left.bind (run row29512Orientation.signs 27 0x627176217140718661a5a1657082a6728672617276818721a7407140213061a5a784a284a184a0842183708287214280328083408140)) = box29512_14_gram112_run0 := by decide +kernel

private theorem box29512_14_gram112_run : box29512_14_gram111_left.bind (run row29512Orientation.signs 27 0x627176217140718661a5a1657082a6728672617276818721a7407140213061a5a784a284a184a0842183708287214280328083408140) = box29512_14_gram112_run0 :=
  box29512_14_gram112_run0_eq

def box29512_14_gram112 : Tree 12 := .close 27 0x627176217140718661a5a1657082a6728672617276818721a7407140213061a5a784a284a184a0842183708287214280328083408140
private theorem box29512_14_gram112_checked : box29512_14_gram112.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram111_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram112_run (by decide +kernel)

private def box29512_14_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram111_right.bind (run row29512Orientation.signs 3 0x408383408320))).map Grid.toRows)
private def box29512_14_gram113_run0 : Option (Grid 12) := box29512_14_gram113_run0Rows.map Grid.ofRows
private theorem box29512_14_gram113_run0_eq : (box29512_14_gram111_right.bind (run row29512Orientation.signs 3 0x408383408320)) = box29512_14_gram113_run0 := by decide +kernel

private theorem box29512_14_gram113_run : box29512_14_gram111_right.bind (run row29512Orientation.signs 3 0x408383408320) = box29512_14_gram113_run0 :=
  box29512_14_gram113_run0_eq

def box29512_14_gram113 : Tree 12 := .close 3 0x408383408320
private theorem box29512_14_gram113_checked : box29512_14_gram113.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram111_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram113_run (by decide +kernel)

def box29512_14_gram111 : Tree 12 := .split 16 0x21307140321070828721714021303210a6857082872171402183708287218140 0 8 (203810299776511) box29512_14_gram112 box29512_14_gram113
private theorem box29512_14_gram111_checked : box29512_14_gram111.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram109_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram111_run box29512_14_gram111_left_eq box29512_14_gram111_right_eq box29512_14_gram112_checked box29512_14_gram113_checked

def box29512_14_gram109 : Tree 12 := .split 11 0x21303210879181302130218332808740834081408320 4 8 (-113411671391740) box29512_14_gram110 box29512_14_gram111
private theorem box29512_14_gram109_checked : box29512_14_gram109.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram101_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram109_run box29512_14_gram109_left_eq box29512_14_gram109_right_eq box29512_14_gram110_checked box29512_14_gram111_checked

def box29512_14_gram101 : Tree 12 := .split 0 0x0 0 8 (198291177810516) box29512_14_gram102 box29512_14_gram109
private theorem box29512_14_gram101_checked : box29512_14_gram101.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram100_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram101_run box29512_14_gram101_left_eq box29512_14_gram101_right_eq box29512_14_gram102_checked box29512_14_gram109_checked

private theorem box29512_14_gram114_run : box29512_14_gram100_right.bind (run row29512Orientation.signs 0 0x0) = box29512_14_gram100_right :=
  run_from_zero row29512Orientation.signs 0 box29512_14_gram100_right

private def box29512_14_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram100_right 0 0 0 8 (198291177810516) false).map Grid.toRows)
private def box29512_14_gram114_left : Option (Grid 12) := box29512_14_gram114_leftRows.map Grid.ofRows
private theorem box29512_14_gram114_left_eq : splitChild? row29512Orientation.signs box29512_14_gram100_right 0 0 0 8 (198291177810516) false = box29512_14_gram114_left := by decide +kernel

private def box29512_14_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram100_right 0 0 0 8 (198291177810516) true).map Grid.toRows)
private def box29512_14_gram114_right : Option (Grid 12) := box29512_14_gram114_rightRows.map Grid.ofRows
private theorem box29512_14_gram114_right_eq : splitChild? row29512Orientation.signs box29512_14_gram100_right 0 0 0 8 (198291177810516) true = box29512_14_gram114_right := by decide +kernel

private def box29512_14_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram114_left.bind (run row29512Orientation.signs 13 0x6472768161a5a685a184a1322130a28487424280328083408140))).map Grid.toRows)
private def box29512_14_gram115_run0 : Option (Grid 12) := box29512_14_gram115_run0Rows.map Grid.ofRows
private theorem box29512_14_gram115_run0_eq : (box29512_14_gram114_left.bind (run row29512Orientation.signs 13 0x6472768161a5a685a184a1322130a28487424280328083408140)) = box29512_14_gram115_run0 := by decide +kernel

private theorem box29512_14_gram115_run : box29512_14_gram114_left.bind (run row29512Orientation.signs 13 0x6472768161a5a685a184a1322130a28487424280328083408140) = box29512_14_gram115_run0 :=
  box29512_14_gram115_run0_eq

private def box29512_14_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram115_run0 0 0 4 8 (-102127230174003) false).map Grid.toRows)
private def box29512_14_gram115_left : Option (Grid 12) := box29512_14_gram115_leftRows.map Grid.ofRows
private theorem box29512_14_gram115_left_eq : splitChild? row29512Orientation.signs box29512_14_gram115_run0 0 0 4 8 (-102127230174003) false = box29512_14_gram115_left := by decide +kernel

private def box29512_14_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram115_run0 0 0 4 8 (-102127230174003) true).map Grid.toRows)
private def box29512_14_gram115_right : Option (Grid 12) := box29512_14_gram115_rightRows.map Grid.ofRows
private theorem box29512_14_gram115_right_eq : splitChild? row29512Orientation.signs box29512_14_gram115_run0 0 0 4 8 (-102127230174003) true = box29512_14_gram115_right := by decide +kernel

private def box29512_14_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram115_left.bind (run row29512Orientation.signs 7 0x61a5a684a1846472648142808140))).map Grid.toRows)
private def box29512_14_gram116_run0 : Option (Grid 12) := box29512_14_gram116_run0Rows.map Grid.ofRows
private theorem box29512_14_gram116_run0_eq : (box29512_14_gram115_left.bind (run row29512Orientation.signs 7 0x61a5a684a1846472648142808140)) = box29512_14_gram116_run0 := by decide +kernel

private theorem box29512_14_gram116_run : box29512_14_gram115_left.bind (run row29512Orientation.signs 7 0x61a5a684a1846472648142808140) = box29512_14_gram116_run0 :=
  box29512_14_gram116_run0_eq

private def box29512_14_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram116_run0 0 0 0 8 (192772055844521) false).map Grid.toRows)
private def box29512_14_gram116_left : Option (Grid 12) := box29512_14_gram116_leftRows.map Grid.ofRows
private theorem box29512_14_gram116_left_eq : splitChild? row29512Orientation.signs box29512_14_gram116_run0 0 0 0 8 (192772055844521) false = box29512_14_gram116_left := by decide +kernel

private def box29512_14_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram116_run0 0 0 0 8 (192772055844521) true).map Grid.toRows)
private def box29512_14_gram116_right : Option (Grid 12) := box29512_14_gram116_rightRows.map Grid.ofRows
private theorem box29512_14_gram116_right_eq : splitChild? row29512Orientation.signs box29512_14_gram116_run0 0 0 0 8 (192772055844521) true = box29512_14_gram116_right := by decide +kernel

private def box29512_14_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram116_left.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140))).map Grid.toRows)
private def box29512_14_gram117_run0 : Option (Grid 12) := box29512_14_gram117_run0Rows.map Grid.ofRows
private theorem box29512_14_gram117_run0_eq : (box29512_14_gram116_left.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140)) = box29512_14_gram117_run0 := by decide +kernel

private theorem box29512_14_gram117_run : box29512_14_gram116_left.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140) = box29512_14_gram117_run0 :=
  box29512_14_gram117_run0_eq

def box29512_14_gram117 : Tree 12 := .close 9 0xa165a684a184618464728642648142808140
private theorem box29512_14_gram117_checked : box29512_14_gram117.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram116_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram117_run (by decide +kernel)

private def box29512_14_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram116_right.bind (run row29512Orientation.signs 12 0xa165a68461848642648161a5a68464728642648142808140))).map Grid.toRows)
private def box29512_14_gram118_run0 : Option (Grid 12) := box29512_14_gram118_run0Rows.map Grid.ofRows
private theorem box29512_14_gram118_run0_eq : (box29512_14_gram116_right.bind (run row29512Orientation.signs 12 0xa165a68461848642648161a5a68464728642648142808140)) = box29512_14_gram118_run0 := by decide +kernel

private theorem box29512_14_gram118_run : box29512_14_gram116_right.bind (run row29512Orientation.signs 12 0xa165a68461848642648161a5a68464728642648142808140) = box29512_14_gram118_run0 :=
  box29512_14_gram118_run0_eq

def box29512_14_gram118 : Tree 12 := .close 12 0xa165a68461848642648161a5a68464728642648142808140
private theorem box29512_14_gram118_checked : box29512_14_gram118.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram116_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram118_run (by decide +kernel)

def box29512_14_gram116 : Tree 12 := .split 7 0x61a5a684a1846472648142808140 0 8 (192772055844521) box29512_14_gram117 box29512_14_gram118
private theorem box29512_14_gram116_checked : box29512_14_gram116.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram115_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram116_run box29512_14_gram116_left_eq box29512_14_gram116_right_eq box29512_14_gram117_checked box29512_14_gram118_checked

private def box29512_14_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram115_right.bind (run row29512Orientation.signs 10 0xa65161a5a65161a5a18461846472648142808140))).map Grid.toRows)
private def box29512_14_gram119_run0 : Option (Grid 12) := box29512_14_gram119_run0Rows.map Grid.ofRows
private theorem box29512_14_gram119_run0_eq : (box29512_14_gram115_right.bind (run row29512Orientation.signs 10 0xa65161a5a65161a5a18461846472648142808140)) = box29512_14_gram119_run0 := by decide +kernel

private theorem box29512_14_gram119_run : box29512_14_gram115_right.bind (run row29512Orientation.signs 10 0xa65161a5a65161a5a18461846472648142808140) = box29512_14_gram119_run0 :=
  box29512_14_gram119_run0_eq

private def box29512_14_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram119_run0 0 0 0 8 (192772055844521) false).map Grid.toRows)
private def box29512_14_gram119_left : Option (Grid 12) := box29512_14_gram119_leftRows.map Grid.ofRows
private theorem box29512_14_gram119_left_eq : splitChild? row29512Orientation.signs box29512_14_gram119_run0 0 0 0 8 (192772055844521) false = box29512_14_gram119_left := by decide +kernel

private def box29512_14_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram119_run0 0 0 0 8 (192772055844521) true).map Grid.toRows)
private def box29512_14_gram119_right : Option (Grid 12) := box29512_14_gram119_rightRows.map Grid.ofRows
private theorem box29512_14_gram119_right_eq : splitChild? row29512Orientation.signs box29512_14_gram119_run0 0 0 0 8 (192772055844521) true = box29512_14_gram119_right := by decide +kernel

private def box29512_14_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram119_left.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140))).map Grid.toRows)
private def box29512_14_gram120_run0 : Option (Grid 12) := box29512_14_gram120_run0Rows.map Grid.ofRows
private theorem box29512_14_gram120_run0_eq : (box29512_14_gram119_left.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140)) = box29512_14_gram120_run0 := by decide +kernel

private theorem box29512_14_gram120_run : box29512_14_gram119_left.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140) = box29512_14_gram120_run0 :=
  box29512_14_gram120_run0_eq

def box29512_14_gram120 : Tree 12 := .close 9 0xa165a684a184618464728642648142808140
private theorem box29512_14_gram120_checked : box29512_14_gram120.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram119_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram120_run (by decide +kernel)

private def box29512_14_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram119_right.bind (run row29512Orientation.signs 22 0x41a8817661a5a165a6847684618486426481a65161a5a684a184718461846472874286426481428087408140))).map Grid.toRows)
private def box29512_14_gram121_run0 : Option (Grid 12) := box29512_14_gram121_run0Rows.map Grid.ofRows
private theorem box29512_14_gram121_run0_eq : (box29512_14_gram119_right.bind (run row29512Orientation.signs 22 0x41a8817661a5a165a6847684618486426481a65161a5a684a184718461846472874286426481428087408140)) = box29512_14_gram121_run0 := by decide +kernel

private theorem box29512_14_gram121_run : box29512_14_gram119_right.bind (run row29512Orientation.signs 22 0x41a8817661a5a165a6847684618486426481a65161a5a684a184718461846472874286426481428087408140) = box29512_14_gram121_run0 :=
  box29512_14_gram121_run0_eq

def box29512_14_gram121 : Tree 12 := .close 22 0x41a8817661a5a165a6847684618486426481a65161a5a684a184718461846472874286426481428087408140
private theorem box29512_14_gram121_checked : box29512_14_gram121.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram119_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram121_run (by decide +kernel)

def box29512_14_gram119 : Tree 12 := .split 10 0xa65161a5a65161a5a18461846472648142808140 0 8 (192772055844521) box29512_14_gram120 box29512_14_gram121
private theorem box29512_14_gram119_checked : box29512_14_gram119.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram115_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram119_run box29512_14_gram119_left_eq box29512_14_gram119_right_eq box29512_14_gram120_checked box29512_14_gram121_checked

def box29512_14_gram115 : Tree 12 := .split 13 0x6472768161a5a685a184a1322130a28487424280328083408140 4 8 (-102127230174003) box29512_14_gram116 box29512_14_gram119
private theorem box29512_14_gram115_checked : box29512_14_gram115.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram114_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram115_run box29512_14_gram115_left_eq box29512_14_gram115_right_eq box29512_14_gram116_checked box29512_14_gram119_checked

private def box29512_14_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram114_right.bind (run row29512Orientation.signs 13 0xa03161a5a184a13221306320a284879142803280834081408130))).map Grid.toRows)
private def box29512_14_gram122_run0 : Option (Grid 12) := box29512_14_gram122_run0Rows.map Grid.ofRows
private theorem box29512_14_gram122_run0_eq : (box29512_14_gram114_right.bind (run row29512Orientation.signs 13 0xa03161a5a184a13221306320a284879142803280834081408130)) = box29512_14_gram122_run0 := by decide +kernel

private theorem box29512_14_gram122_run : box29512_14_gram114_right.bind (run row29512Orientation.signs 13 0xa03161a5a184a13221306320a284879142803280834081408130) = box29512_14_gram122_run0 :=
  box29512_14_gram122_run0_eq

private def box29512_14_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram122_run0 0 0 4 8 (-102127230174003) false).map Grid.toRows)
private def box29512_14_gram122_left : Option (Grid 12) := box29512_14_gram122_leftRows.map Grid.ofRows
private theorem box29512_14_gram122_left_eq : splitChild? row29512Orientation.signs box29512_14_gram122_run0 0 0 4 8 (-102127230174003) false = box29512_14_gram122_left := by decide +kernel

private def box29512_14_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram122_run0 0 0 4 8 (-102127230174003) true).map Grid.toRows)
private def box29512_14_gram122_right : Option (Grid 12) := box29512_14_gram122_rightRows.map Grid.ofRows
private theorem box29512_14_gram122_right_eq : splitChild? row29512Orientation.signs box29512_14_gram122_run0 0 0 4 8 (-102127230174003) true = box29512_14_gram122_right := by decide +kernel

private theorem box29512_14_gram123_run : box29512_14_gram122_left.bind (run row29512Orientation.signs 0 0x0) = box29512_14_gram122_left :=
  run_from_zero row29512Orientation.signs 0 box29512_14_gram122_left

private def box29512_14_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram122_left 0 0 0 8 (203810299776511) false).map Grid.toRows)
private def box29512_14_gram123_left : Option (Grid 12) := box29512_14_gram123_leftRows.map Grid.ofRows
private theorem box29512_14_gram123_left_eq : splitChild? row29512Orientation.signs box29512_14_gram122_left 0 0 0 8 (203810299776511) false = box29512_14_gram123_left := by decide +kernel

private def box29512_14_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram122_left 0 0 0 8 (203810299776511) true).map Grid.toRows)
private def box29512_14_gram123_right : Option (Grid 12) := box29512_14_gram123_rightRows.map Grid.ofRows
private theorem box29512_14_gram123_right_eq : splitChild? row29512Orientation.signs box29512_14_gram122_left 0 0 0 8 (203810299776511) true = box29512_14_gram123_right := by decide +kernel

private def box29512_14_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram123_left.bind (run row29512Orientation.signs 32 0x6271714061a5a165a684768486426481a65161a561847082a672867276816481a651a74087407140213061a5a685a284a1846184a0842183708264728742768142803280874083408140))).map Grid.toRows)
private def box29512_14_gram124_run0 : Option (Grid 12) := box29512_14_gram124_run0Rows.map Grid.ofRows
private theorem box29512_14_gram124_run0_eq : (box29512_14_gram123_left.bind (run row29512Orientation.signs 32 0x6271714061a5a165a684768486426481a65161a561847082a672867276816481a651a74087407140213061a5a685a284a1846184a0842183708264728742768142803280874083408140)) = box29512_14_gram124_run0 := by decide +kernel

private def box29512_14_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram124_run0.bind (run row29512Orientation.signs 5 0x6271714061a5a165a684))).map Grid.toRows)
private def box29512_14_gram124_run32 : Option (Grid 12) := box29512_14_gram124_run32Rows.map Grid.ofRows
private theorem box29512_14_gram124_run32_eq : (box29512_14_gram124_run0.bind (run row29512Orientation.signs 5 0x6271714061a5a165a684)) = box29512_14_gram124_run32 := by decide +kernel

private theorem box29512_14_gram124_run : box29512_14_gram123_left.bind (run row29512Orientation.signs 37 0x6271714061a5a165a684768486426481a65161a561847082a672867276816481a651a74087407140213061a5a685a284a1846184a0842183708264728742768142803280874083408140) = box29512_14_gram124_run32 :=
  run_from_eq row29512Orientation.signs 32 5 0x6271714061a5a165a684768486426481a65161a561847082a672867276816481a651a74087407140213061a5a685a284a1846184a0842183708264728742768142803280874083408140 box29512_14_gram124_run0_eq (box29512_14_gram124_run32_eq)

def box29512_14_gram124 : Tree 12 := .close 37 0x6271714061a5a165a684768486426481a65161a561847082a672867276816481a651a74087407140213061a5a685a284a1846184a0842183708264728742768142803280874083408140
private theorem box29512_14_gram124_checked : box29512_14_gram124.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram123_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram124_run (by decide +kernel)

private def box29512_14_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram123_right.bind (run row29512Orientation.signs 32 0x817661a5a165a684768486727681648187217140648761a57082a6728672617276818721714021303210a784a284708242318721a7407140213061a5a184a0842183708264728742428032808740834081408320))).map Grid.toRows)
private def box29512_14_gram125_run0 : Option (Grid 12) := box29512_14_gram125_run0Rows.map Grid.ofRows
private theorem box29512_14_gram125_run0_eq : (box29512_14_gram123_right.bind (run row29512Orientation.signs 32 0x817661a5a165a684768486727681648187217140648761a57082a6728672617276818721714021303210a784a284708242318721a7407140213061a5a184a0842183708264728742428032808740834081408320)) = box29512_14_gram125_run0 := by decide +kernel

private def box29512_14_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram125_run0.bind (run row29512Orientation.signs 10 0x817661a5a165a684768486727681648187217140))).map Grid.toRows)
private def box29512_14_gram125_run32 : Option (Grid 12) := box29512_14_gram125_run32Rows.map Grid.ofRows
private theorem box29512_14_gram125_run32_eq : (box29512_14_gram125_run0.bind (run row29512Orientation.signs 10 0x817661a5a165a684768486727681648187217140)) = box29512_14_gram125_run32 := by decide +kernel

private theorem box29512_14_gram125_run : box29512_14_gram123_right.bind (run row29512Orientation.signs 42 0x817661a5a165a684768486727681648187217140648761a57082a6728672617276818721714021303210a784a284708242318721a7407140213061a5a184a0842183708264728742428032808740834081408320) = box29512_14_gram125_run32 :=
  run_from_eq row29512Orientation.signs 32 10 0x817661a5a165a684768486727681648187217140648761a57082a6728672617276818721714021303210a784a284708242318721a7407140213061a5a184a0842183708264728742428032808740834081408320 box29512_14_gram125_run0_eq (box29512_14_gram125_run32_eq)

def box29512_14_gram125 : Tree 12 := .close 42 0x817661a5a165a684768486727681648187217140648761a57082a6728672617276818721714021303210a784a284708242318721a7407140213061a5a184a0842183708264728742428032808740834081408320
private theorem box29512_14_gram125_checked : box29512_14_gram125.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram123_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram125_run (by decide +kernel)

def box29512_14_gram123 : Tree 12 := .split 0 0x0 0 8 (203810299776511) box29512_14_gram124 box29512_14_gram125
private theorem box29512_14_gram123_checked : box29512_14_gram123.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram122_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram123_run box29512_14_gram123_left_eq box29512_14_gram123_right_eq box29512_14_gram124_checked box29512_14_gram125_checked

private def box29512_14_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram122_right.bind (run row29512Orientation.signs 3 0x643276816381))).map Grid.toRows)
private def box29512_14_gram126_run0 : Option (Grid 12) := box29512_14_gram126_run0Rows.map Grid.ofRows
private theorem box29512_14_gram126_run0_eq : (box29512_14_gram122_right.bind (run row29512Orientation.signs 3 0x643276816381)) = box29512_14_gram126_run0 := by decide +kernel

private theorem box29512_14_gram126_run : box29512_14_gram122_right.bind (run row29512Orientation.signs 3 0x643276816381) = box29512_14_gram126_run0 :=
  box29512_14_gram126_run0_eq

private def box29512_14_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram126_run0 0 0 0 8 (203810299776511) false).map Grid.toRows)
private def box29512_14_gram126_left : Option (Grid 12) := box29512_14_gram126_leftRows.map Grid.ofRows
private theorem box29512_14_gram126_left_eq : splitChild? row29512Orientation.signs box29512_14_gram126_run0 0 0 0 8 (203810299776511) false = box29512_14_gram126_left := by decide +kernel

private def box29512_14_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram126_run0 0 0 0 8 (203810299776511) true).map Grid.toRows)
private def box29512_14_gram126_right : Option (Grid 12) := box29512_14_gram126_rightRows.map Grid.ofRows
private theorem box29512_14_gram126_right_eq : splitChild? row29512Orientation.signs box29512_14_gram126_run0 0 0 0 8 (203810299776511) true = box29512_14_gram126_right := by decide +kernel

private def box29512_14_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram126_left.bind (run row29512Orientation.signs 18 0x86426481a65161a586426481a65161a561846481a651a184618464727681428087408140))).map Grid.toRows)
private def box29512_14_gram127_run0 : Option (Grid 12) := box29512_14_gram127_run0Rows.map Grid.ofRows
private theorem box29512_14_gram127_run0_eq : (box29512_14_gram126_left.bind (run row29512Orientation.signs 18 0x86426481a65161a586426481a65161a561846481a651a184618464727681428087408140)) = box29512_14_gram127_run0 := by decide +kernel

private theorem box29512_14_gram127_run : box29512_14_gram126_left.bind (run row29512Orientation.signs 18 0x86426481a65161a586426481a65161a561846481a651a184618464727681428087408140) = box29512_14_gram127_run0 :=
  box29512_14_gram127_run0_eq

private def box29512_14_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram127_run0 0 0 4 8 (-99306119869569) false).map Grid.toRows)
private def box29512_14_gram127_left : Option (Grid 12) := box29512_14_gram127_leftRows.map Grid.ofRows
private theorem box29512_14_gram127_left_eq : splitChild? row29512Orientation.signs box29512_14_gram127_run0 0 0 4 8 (-99306119869569) false = box29512_14_gram127_left := by decide +kernel

private def box29512_14_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram127_run0 0 0 4 8 (-99306119869569) true).map Grid.toRows)
private def box29512_14_gram127_right : Option (Grid 12) := box29512_14_gram127_rightRows.map Grid.ofRows
private theorem box29512_14_gram127_right_eq : splitChild? row29512Orientation.signs box29512_14_gram127_run0 0 0 4 8 (-99306119869569) true = box29512_14_gram127_right := by decide +kernel

private def box29512_14_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram127_left.bind (run row29512Orientation.signs 12 0xa651a64161a5a165a684a184618464728642648142808140))).map Grid.toRows)
private def box29512_14_gram128_run0 : Option (Grid 12) := box29512_14_gram128_run0Rows.map Grid.ofRows
private theorem box29512_14_gram128_run0_eq : (box29512_14_gram127_left.bind (run row29512Orientation.signs 12 0xa651a64161a5a165a684a184618464728642648142808140)) = box29512_14_gram128_run0 := by decide +kernel

private theorem box29512_14_gram128_run : box29512_14_gram127_left.bind (run row29512Orientation.signs 12 0xa651a64161a5a165a684a184618464728642648142808140) = box29512_14_gram128_run0 :=
  box29512_14_gram128_run0_eq

def box29512_14_gram128 : Tree 12 := .close 12 0xa651a64161a5a165a684a184618464728642648142808140
private theorem box29512_14_gram128_checked : box29512_14_gram128.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram127_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram128_run (by decide +kernel)

private def box29512_14_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram127_right.bind (run row29512Orientation.signs 15 0xa651a641648761a5a165a6847684a1846184647287428642648142808140))).map Grid.toRows)
private def box29512_14_gram129_run0 : Option (Grid 12) := box29512_14_gram129_run0Rows.map Grid.ofRows
private theorem box29512_14_gram129_run0_eq : (box29512_14_gram127_right.bind (run row29512Orientation.signs 15 0xa651a641648761a5a165a6847684a1846184647287428642648142808140)) = box29512_14_gram129_run0 := by decide +kernel

private theorem box29512_14_gram129_run : box29512_14_gram127_right.bind (run row29512Orientation.signs 15 0xa651a641648761a5a165a6847684a1846184647287428642648142808140) = box29512_14_gram129_run0 :=
  box29512_14_gram129_run0_eq

def box29512_14_gram129 : Tree 12 := .close 15 0xa651a641648761a5a165a6847684a1846184647287428642648142808140
private theorem box29512_14_gram129_checked : box29512_14_gram129.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram127_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram129_run (by decide +kernel)

def box29512_14_gram127 : Tree 12 := .split 18 0x86426481a65161a586426481a65161a561846481a651a184618464727681428087408140 4 8 (-99306119869569) box29512_14_gram128 box29512_14_gram129
private theorem box29512_14_gram127_checked : box29512_14_gram127.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram126_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram127_run box29512_14_gram127_left_eq box29512_14_gram127_right_eq box29512_14_gram128_checked box29512_14_gram129_checked

private def box29512_14_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram126_right.bind (run row29512Orientation.signs 3 0x618464724280))).map Grid.toRows)
private def box29512_14_gram130_run0 : Option (Grid 12) := box29512_14_gram130_run0Rows.map Grid.ofRows
private theorem box29512_14_gram130_run0_eq : (box29512_14_gram126_right.bind (run row29512Orientation.signs 3 0x618464724280)) = box29512_14_gram130_run0 := by decide +kernel

private theorem box29512_14_gram130_run : box29512_14_gram126_right.bind (run row29512Orientation.signs 3 0x618464724280) = box29512_14_gram130_run0 :=
  box29512_14_gram130_run0_eq

private def box29512_14_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram130_run0 0 0 4 8 (-99306119869569) false).map Grid.toRows)
private def box29512_14_gram130_left : Option (Grid 12) := box29512_14_gram130_leftRows.map Grid.ofRows
private theorem box29512_14_gram130_left_eq : splitChild? row29512Orientation.signs box29512_14_gram130_run0 0 0 4 8 (-99306119869569) false = box29512_14_gram130_left := by decide +kernel

private def box29512_14_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram130_run0 0 0 4 8 (-99306119869569) true).map Grid.toRows)
private def box29512_14_gram130_right : Option (Grid 12) := box29512_14_gram130_rightRows.map Grid.ofRows
private theorem box29512_14_gram130_right_eq : splitChild? row29512Orientation.signs box29512_14_gram130_run0 0 0 4 8 (-99306119869569) true = box29512_14_gram130_right := by decide +kernel

private def box29512_14_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram130_left.bind (run row29512Orientation.signs 26 0x6271762171402130718661a57082a6728672a74087407684a284a1846184a0842183708264728742648142803280874083408140))).map Grid.toRows)
private def box29512_14_gram131_run0 : Option (Grid 12) := box29512_14_gram131_run0Rows.map Grid.ofRows
private theorem box29512_14_gram131_run0_eq : (box29512_14_gram130_left.bind (run row29512Orientation.signs 26 0x6271762171402130718661a57082a6728672a74087407684a284a1846184a0842183708264728742648142803280874083408140)) = box29512_14_gram131_run0 := by decide +kernel

private theorem box29512_14_gram131_run : box29512_14_gram130_left.bind (run row29512Orientation.signs 26 0x6271762171402130718661a57082a6728672a74087407684a284a1846184a0842183708264728742648142803280874083408140) = box29512_14_gram131_run0 :=
  box29512_14_gram131_run0_eq

def box29512_14_gram131 : Tree 12 := .close 26 0x6271762171402130718661a57082a6728672a74087407684a284a1846184a0842183708264728742648142803280874083408140
private theorem box29512_14_gram131_checked : box29512_14_gram131.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram130_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram131_run (by decide +kernel)

private def box29512_14_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram130_right.bind (run row29512Orientation.signs 28 0xa165a684618486746481867187407140648761a57082a67286426481a740874061a57684a284a1846184a084708287426481428087408140))).map Grid.toRows)
private def box29512_14_gram132_run0 : Option (Grid 12) := box29512_14_gram132_run0Rows.map Grid.ofRows
private theorem box29512_14_gram132_run0_eq : (box29512_14_gram130_right.bind (run row29512Orientation.signs 28 0xa165a684618486746481867187407140648761a57082a67286426481a740874061a57684a284a1846184a084708287426481428087408140)) = box29512_14_gram132_run0 := by decide +kernel

private theorem box29512_14_gram132_run : box29512_14_gram130_right.bind (run row29512Orientation.signs 28 0xa165a684618486746481867187407140648761a57082a67286426481a740874061a57684a284a1846184a084708287426481428087408140) = box29512_14_gram132_run0 :=
  box29512_14_gram132_run0_eq

def box29512_14_gram132 : Tree 12 := .close 28 0xa165a684618486746481867187407140648761a57082a67286426481a740874061a57684a284a1846184a084708287426481428087408140
private theorem box29512_14_gram132_checked : box29512_14_gram132.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram130_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram132_run (by decide +kernel)

def box29512_14_gram130 : Tree 12 := .split 3 0x618464724280 4 8 (-99306119869569) box29512_14_gram131 box29512_14_gram132
private theorem box29512_14_gram130_checked : box29512_14_gram130.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram126_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram130_run box29512_14_gram130_left_eq box29512_14_gram130_right_eq box29512_14_gram131_checked box29512_14_gram132_checked

def box29512_14_gram126 : Tree 12 := .split 3 0x643276816381 0 8 (203810299776511) box29512_14_gram127 box29512_14_gram130
private theorem box29512_14_gram126_checked : box29512_14_gram126.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram122_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram126_run box29512_14_gram126_left_eq box29512_14_gram126_right_eq box29512_14_gram127_checked box29512_14_gram130_checked

def box29512_14_gram122 : Tree 12 := .split 13 0xa03161a5a184a13221306320a284879142803280834081408130 4 8 (-102127230174003) box29512_14_gram123 box29512_14_gram126
private theorem box29512_14_gram122_checked : box29512_14_gram122.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram114_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram122_run box29512_14_gram122_left_eq box29512_14_gram122_right_eq box29512_14_gram123_checked box29512_14_gram126_checked

def box29512_14_gram114 : Tree 12 := .split 0 0x0 0 8 (198291177810516) box29512_14_gram115 box29512_14_gram122
private theorem box29512_14_gram114_checked : box29512_14_gram114.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram100_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram114_run box29512_14_gram114_left_eq box29512_14_gram114_right_eq box29512_14_gram115_checked box29512_14_gram122_checked

def box29512_14_gram100 : Tree 12 := .split 2 0x81308320 4 8 (-107769450782871) box29512_14_gram101 box29512_14_gram114
private theorem box29512_14_gram100_checked : box29512_14_gram100.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram76_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram100_run box29512_14_gram100_left_eq box29512_14_gram100_right_eq box29512_14_gram101_checked box29512_14_gram114_checked

def box29512_14_gram76 : Tree 12 := .split 0 0x0 0 8 (187252933878527) box29512_14_gram77 box29512_14_gram100
theorem box29512_14_gram76_checked : box29512_14_gram76.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram75_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram76_run box29512_14_gram76_left_eq box29512_14_gram76_right_eq box29512_14_gram77_checked box29512_14_gram100_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
