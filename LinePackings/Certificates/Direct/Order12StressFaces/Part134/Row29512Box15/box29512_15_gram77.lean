module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15.Bounds

/-! # Gram checks for row 29512 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_15_gram77_run : box29512_15_gram76_left.bind (run row29512Orientation.signs 0 0x0) = box29512_15_gram76_left :=
  run_from_zero row29512Orientation.signs 0 box29512_15_gram76_left

private def box29512_15_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram76_left 0 0 4 8 (-108548709445532) false).map Grid.toRows)
private def box29512_15_gram77_left : Option (Grid 12) := box29512_15_gram77_leftRows.map Grid.ofRows
private theorem box29512_15_gram77_left_eq : splitChild? row29512Orientation.signs box29512_15_gram76_left 0 0 4 8 (-108548709445532) false = box29512_15_gram77_left := by decide +kernel

private def box29512_15_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram76_left 0 0 4 8 (-108548709445532) true).map Grid.toRows)
private def box29512_15_gram77_right : Option (Grid 12) := box29512_15_gram77_rightRows.map Grid.ofRows
private theorem box29512_15_gram77_right_eq : splitChild? row29512Orientation.signs box29512_15_gram76_left 0 0 4 8 (-108548709445532) true = box29512_15_gram77_right := by decide +kernel

private def box29512_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram77_left.bind (run row29512Orientation.signs 3 0x879183408140))).map Grid.toRows)
private def box29512_15_gram78_run0 : Option (Grid 12) := box29512_15_gram78_run0Rows.map Grid.ofRows
private theorem box29512_15_gram78_run0_eq : (box29512_15_gram77_left.bind (run row29512Orientation.signs 3 0x879183408140)) = box29512_15_gram78_run0 := by decide +kernel

private theorem box29512_15_gram78_run : box29512_15_gram77_left.bind (run row29512Orientation.signs 3 0x879183408140) = box29512_15_gram78_run0 :=
  box29512_15_gram78_run0_eq

private def box29512_15_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram78_run0 0 0 0 8 (176709175010836) false).map Grid.toRows)
private def box29512_15_gram78_left : Option (Grid 12) := box29512_15_gram78_leftRows.map Grid.ofRows
private theorem box29512_15_gram78_left_eq : splitChild? row29512Orientation.signs box29512_15_gram78_run0 0 0 0 8 (176709175010836) false = box29512_15_gram78_left := by decide +kernel

private def box29512_15_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram78_run0 0 0 0 8 (176709175010836) true).map Grid.toRows)
private def box29512_15_gram78_right : Option (Grid 12) := box29512_15_gram78_rightRows.map Grid.ofRows
private theorem box29512_15_gram78_right_eq : splitChild? row29512Orientation.signs box29512_15_gram78_run0 0 0 0 8 (176709175010836) true = box29512_15_gram78_right := by decide +kernel

private def box29512_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram78_left.bind (run row29512Orientation.signs 8 0xa1876187a78464824280874081408130))).map Grid.toRows)
private def box29512_15_gram79_run0 : Option (Grid 12) := box29512_15_gram79_run0Rows.map Grid.ofRows
private theorem box29512_15_gram79_run0_eq : (box29512_15_gram78_left.bind (run row29512Orientation.signs 8 0xa1876187a78464824280874081408130)) = box29512_15_gram79_run0 := by decide +kernel

private theorem box29512_15_gram79_run : box29512_15_gram78_left.bind (run row29512Orientation.signs 8 0xa1876187a78464824280874081408130) = box29512_15_gram79_run0 :=
  box29512_15_gram79_run0_eq

private def box29512_15_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram79_run0 0 0 4 8 (-114168162123527) false).map Grid.toRows)
private def box29512_15_gram79_left : Option (Grid 12) := box29512_15_gram79_leftRows.map Grid.ofRows
private theorem box29512_15_gram79_left_eq : splitChild? row29512Orientation.signs box29512_15_gram79_run0 0 0 4 8 (-114168162123527) false = box29512_15_gram79_left := by decide +kernel

private def box29512_15_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram79_run0 0 0 4 8 (-114168162123527) true).map Grid.toRows)
private def box29512_15_gram79_right : Option (Grid 12) := box29512_15_gram79_rightRows.map Grid.ofRows
private theorem box29512_15_gram79_right_eq : splitChild? row29512Orientation.signs box29512_15_gram79_run0 0 0 4 8 (-114168162123527) true = box29512_15_gram79_right := by decide +kernel

private def box29512_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram79_left.bind (run row29512Orientation.signs 7 0x7684648161a5a65161a5a1848140))).map Grid.toRows)
private def box29512_15_gram80_run0 : Option (Grid 12) := box29512_15_gram80_run0Rows.map Grid.ofRows
private theorem box29512_15_gram80_run0_eq : (box29512_15_gram79_left.bind (run row29512Orientation.signs 7 0x7684648161a5a65161a5a1848140)) = box29512_15_gram80_run0 := by decide +kernel

private theorem box29512_15_gram80_run : box29512_15_gram79_left.bind (run row29512Orientation.signs 7 0x7684648161a5a65161a5a1848140) = box29512_15_gram80_run0 :=
  box29512_15_gram80_run0_eq

private def box29512_15_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram80_run0 0 0 0 8 (171210894571069) false).map Grid.toRows)
private def box29512_15_gram80_left : Option (Grid 12) := box29512_15_gram80_leftRows.map Grid.ofRows
private theorem box29512_15_gram80_left_eq : splitChild? row29512Orientation.signs box29512_15_gram80_run0 0 0 0 8 (171210894571069) false = box29512_15_gram80_left := by decide +kernel

private def box29512_15_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram80_run0 0 0 0 8 (171210894571069) true).map Grid.toRows)
private def box29512_15_gram80_right : Option (Grid 12) := box29512_15_gram80_rightRows.map Grid.ofRows
private theorem box29512_15_gram80_right_eq : splitChild? row29512Orientation.signs box29512_15_gram80_run0 0 0 0 8 (171210894571069) true = box29512_15_gram80_right := by decide +kernel

private def box29512_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram80_left.bind (run row29512Orientation.signs 5 0xa165a684618464724280))).map Grid.toRows)
private def box29512_15_gram81_run0 : Option (Grid 12) := box29512_15_gram81_run0Rows.map Grid.ofRows
private theorem box29512_15_gram81_run0_eq : (box29512_15_gram80_left.bind (run row29512Orientation.signs 5 0xa165a684618464724280)) = box29512_15_gram81_run0 := by decide +kernel

private theorem box29512_15_gram81_run : box29512_15_gram80_left.bind (run row29512Orientation.signs 5 0xa165a684618464724280) = box29512_15_gram81_run0 :=
  box29512_15_gram81_run0_eq

def box29512_15_gram81 : Tree 12 := .close 5 0xa165a684618464724280
private theorem box29512_15_gram81_checked : box29512_15_gram81.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram80_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram81_run (by decide +kernel)

private def box29512_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram80_right.bind (run row29512Orientation.signs 5 0xa165a684618464724280))).map Grid.toRows)
private def box29512_15_gram82_run0 : Option (Grid 12) := box29512_15_gram82_run0Rows.map Grid.ofRows
private theorem box29512_15_gram82_run0_eq : (box29512_15_gram80_right.bind (run row29512Orientation.signs 5 0xa165a684618464724280)) = box29512_15_gram82_run0 := by decide +kernel

private theorem box29512_15_gram82_run : box29512_15_gram80_right.bind (run row29512Orientation.signs 5 0xa165a684618464724280) = box29512_15_gram82_run0 :=
  box29512_15_gram82_run0_eq

def box29512_15_gram82 : Tree 12 := .close 5 0xa165a684618464724280
private theorem box29512_15_gram82_checked : box29512_15_gram82.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram80_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram82_run (by decide +kernel)

def box29512_15_gram80 : Tree 12 := .split 7 0x7684648161a5a65161a5a1848140 0 8 (171210894571069) box29512_15_gram81 box29512_15_gram82
private theorem box29512_15_gram80_checked : box29512_15_gram80.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram79_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram80_run box29512_15_gram80_left_eq box29512_15_gram80_right_eq box29512_15_gram81_checked box29512_15_gram82_checked

private def box29512_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram79_right.bind (run row29512Orientation.signs 6 0x61a5a65161a5a18464727681))).map Grid.toRows)
private def box29512_15_gram83_run0 : Option (Grid 12) := box29512_15_gram83_run0Rows.map Grid.ofRows
private theorem box29512_15_gram83_run0_eq : (box29512_15_gram79_right.bind (run row29512Orientation.signs 6 0x61a5a65161a5a18464727681)) = box29512_15_gram83_run0 := by decide +kernel

private theorem box29512_15_gram83_run : box29512_15_gram79_right.bind (run row29512Orientation.signs 6 0x61a5a65161a5a18464727681) = box29512_15_gram83_run0 :=
  box29512_15_gram83_run0_eq

private def box29512_15_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram83_run0 0 0 0 8 (171210894571069) false).map Grid.toRows)
private def box29512_15_gram83_left : Option (Grid 12) := box29512_15_gram83_leftRows.map Grid.ofRows
private theorem box29512_15_gram83_left_eq : splitChild? row29512Orientation.signs box29512_15_gram83_run0 0 0 0 8 (171210894571069) false = box29512_15_gram83_left := by decide +kernel

private def box29512_15_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram83_run0 0 0 0 8 (171210894571069) true).map Grid.toRows)
private def box29512_15_gram83_right : Option (Grid 12) := box29512_15_gram83_rightRows.map Grid.ofRows
private theorem box29512_15_gram83_right_eq : splitChild? row29512Orientation.signs box29512_15_gram83_run0 0 0 0 8 (171210894571069) true = box29512_15_gram83_right := by decide +kernel

private def box29512_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram83_left.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140))).map Grid.toRows)
private def box29512_15_gram84_run0 : Option (Grid 12) := box29512_15_gram84_run0Rows.map Grid.ofRows
private theorem box29512_15_gram84_run0_eq : (box29512_15_gram83_left.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140)) = box29512_15_gram84_run0 := by decide +kernel

private theorem box29512_15_gram84_run : box29512_15_gram83_left.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140) = box29512_15_gram84_run0 :=
  box29512_15_gram84_run0_eq

def box29512_15_gram84 : Tree 12 := .close 8 0xa165a684618464728642648142808140
private theorem box29512_15_gram84_checked : box29512_15_gram84.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram83_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram84_run (by decide +kernel)

private def box29512_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram83_right.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140))).map Grid.toRows)
private def box29512_15_gram85_run0 : Option (Grid 12) := box29512_15_gram85_run0Rows.map Grid.ofRows
private theorem box29512_15_gram85_run0_eq : (box29512_15_gram83_right.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140)) = box29512_15_gram85_run0 := by decide +kernel

private theorem box29512_15_gram85_run : box29512_15_gram83_right.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140) = box29512_15_gram85_run0 :=
  box29512_15_gram85_run0_eq

def box29512_15_gram85 : Tree 12 := .close 9 0xa165a684a184618464728642648142808140
private theorem box29512_15_gram85_checked : box29512_15_gram85.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram83_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram85_run (by decide +kernel)

def box29512_15_gram83 : Tree 12 := .split 6 0x61a5a65161a5a18464727681 0 8 (171210894571069) box29512_15_gram84 box29512_15_gram85
private theorem box29512_15_gram83_checked : box29512_15_gram83.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram79_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram83_run box29512_15_gram83_left_eq box29512_15_gram83_right_eq box29512_15_gram84_checked box29512_15_gram85_checked

def box29512_15_gram79 : Tree 12 := .split 8 0xa1876187a78464824280874081408130 4 8 (-114168162123527) box29512_15_gram80 box29512_15_gram83
private theorem box29512_15_gram79_checked : box29512_15_gram79.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram78_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram79_run box29512_15_gram79_left_eq box29512_15_gram79_right_eq box29512_15_gram80_checked box29512_15_gram83_checked

private def box29512_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram78_right.bind (run row29512Orientation.signs 8 0x61a5a184a1322130a284428032808130))).map Grid.toRows)
private def box29512_15_gram86_run0 : Option (Grid 12) := box29512_15_gram86_run0Rows.map Grid.ofRows
private theorem box29512_15_gram86_run0_eq : (box29512_15_gram78_right.bind (run row29512Orientation.signs 8 0x61a5a184a1322130a284428032808130)) = box29512_15_gram86_run0 := by decide +kernel

private theorem box29512_15_gram86_run : box29512_15_gram78_right.bind (run row29512Orientation.signs 8 0x61a5a184a1322130a284428032808130) = box29512_15_gram86_run0 :=
  box29512_15_gram86_run0_eq

private def box29512_15_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram86_run0 0 0 4 8 (-114168162123527) false).map Grid.toRows)
private def box29512_15_gram86_left : Option (Grid 12) := box29512_15_gram86_leftRows.map Grid.ofRows
private theorem box29512_15_gram86_left_eq : splitChild? row29512Orientation.signs box29512_15_gram86_run0 0 0 4 8 (-114168162123527) false = box29512_15_gram86_left := by decide +kernel

private def box29512_15_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram86_run0 0 0 4 8 (-114168162123527) true).map Grid.toRows)
private def box29512_15_gram86_right : Option (Grid 12) := box29512_15_gram86_rightRows.map Grid.ofRows
private theorem box29512_15_gram86_right_eq : splitChild? row29512Orientation.signs box29512_15_gram86_run0 0 0 4 8 (-114168162123527) true = box29512_15_gram86_right := by decide +kernel

private def box29512_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram86_left.bind (run row29512Orientation.signs 8 0x61a5a685a18461846472768187408140))).map Grid.toRows)
private def box29512_15_gram87_run0 : Option (Grid 12) := box29512_15_gram87_run0Rows.map Grid.ofRows
private theorem box29512_15_gram87_run0_eq : (box29512_15_gram86_left.bind (run row29512Orientation.signs 8 0x61a5a685a18461846472768187408140)) = box29512_15_gram87_run0 := by decide +kernel

private theorem box29512_15_gram87_run : box29512_15_gram86_left.bind (run row29512Orientation.signs 8 0x61a5a685a18461846472768187408140) = box29512_15_gram87_run0 :=
  box29512_15_gram87_run0_eq

private def box29512_15_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram87_run0 0 0 0 8 (182207455450603) false).map Grid.toRows)
private def box29512_15_gram87_left : Option (Grid 12) := box29512_15_gram87_leftRows.map Grid.ofRows
private theorem box29512_15_gram87_left_eq : splitChild? row29512Orientation.signs box29512_15_gram87_run0 0 0 0 8 (182207455450603) false = box29512_15_gram87_left := by decide +kernel

private def box29512_15_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram87_run0 0 0 0 8 (182207455450603) true).map Grid.toRows)
private def box29512_15_gram87_right : Option (Grid 12) := box29512_15_gram87_rightRows.map Grid.ofRows
private theorem box29512_15_gram87_right_eq : splitChild? row29512Orientation.signs box29512_15_gram87_run0 0 0 0 8 (182207455450603) true = box29512_15_gram87_right := by decide +kernel

private def box29512_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram87_left.bind (run row29512Orientation.signs 7 0xa165a68461846472648142808140))).map Grid.toRows)
private def box29512_15_gram88_run0 : Option (Grid 12) := box29512_15_gram88_run0Rows.map Grid.ofRows
private theorem box29512_15_gram88_run0_eq : (box29512_15_gram87_left.bind (run row29512Orientation.signs 7 0xa165a68461846472648142808140)) = box29512_15_gram88_run0 := by decide +kernel

private theorem box29512_15_gram88_run : box29512_15_gram87_left.bind (run row29512Orientation.signs 7 0xa165a68461846472648142808140) = box29512_15_gram88_run0 :=
  box29512_15_gram88_run0_eq

def box29512_15_gram88 : Tree 12 := .close 7 0xa165a68461846472648142808140
private theorem box29512_15_gram88_checked : box29512_15_gram88.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram87_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram88_run (by decide +kernel)

private def box29512_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram87_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140))).map Grid.toRows)
private def box29512_15_gram89_run0 : Option (Grid 12) := box29512_15_gram89_run0Rows.map Grid.ofRows
private theorem box29512_15_gram89_run0_eq : (box29512_15_gram87_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140)) = box29512_15_gram89_run0 := by decide +kernel

private theorem box29512_15_gram89_run : box29512_15_gram87_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140) = box29512_15_gram89_run0 :=
  box29512_15_gram89_run0_eq

def box29512_15_gram89 : Tree 12 := .close 8 0xa165a684618464728642648142808140
private theorem box29512_15_gram89_checked : box29512_15_gram89.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram87_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram89_run (by decide +kernel)

def box29512_15_gram87 : Tree 12 := .split 8 0x61a5a685a18461846472768187408140 0 8 (182207455450603) box29512_15_gram88 box29512_15_gram89
private theorem box29512_15_gram87_checked : box29512_15_gram87.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram86_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram87_run box29512_15_gram87_left_eq box29512_15_gram87_right_eq box29512_15_gram88_checked box29512_15_gram89_checked

private def box29512_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram86_right.bind (run row29512Orientation.signs 9 0x61a5a651a184618464727681428087408140))).map Grid.toRows)
private def box29512_15_gram90_run0 : Option (Grid 12) := box29512_15_gram90_run0Rows.map Grid.ofRows
private theorem box29512_15_gram90_run0_eq : (box29512_15_gram86_right.bind (run row29512Orientation.signs 9 0x61a5a651a184618464727681428087408140)) = box29512_15_gram90_run0 := by decide +kernel

private theorem box29512_15_gram90_run : box29512_15_gram86_right.bind (run row29512Orientation.signs 9 0x61a5a651a184618464727681428087408140) = box29512_15_gram90_run0 :=
  box29512_15_gram90_run0_eq

private def box29512_15_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram90_run0 0 0 0 8 (182207455450603) false).map Grid.toRows)
private def box29512_15_gram90_left : Option (Grid 12) := box29512_15_gram90_leftRows.map Grid.ofRows
private theorem box29512_15_gram90_left_eq : splitChild? row29512Orientation.signs box29512_15_gram90_run0 0 0 0 8 (182207455450603) false = box29512_15_gram90_left := by decide +kernel

private def box29512_15_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram90_run0 0 0 0 8 (182207455450603) true).map Grid.toRows)
private def box29512_15_gram90_right : Option (Grid 12) := box29512_15_gram90_rightRows.map Grid.ofRows
private theorem box29512_15_gram90_right_eq : splitChild? row29512Orientation.signs box29512_15_gram90_run0 0 0 0 8 (182207455450603) true = box29512_15_gram90_right := by decide +kernel

private def box29512_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram90_left.bind (run row29512Orientation.signs 7 0xa165a68461846472864264814280))).map Grid.toRows)
private def box29512_15_gram91_run0 : Option (Grid 12) := box29512_15_gram91_run0Rows.map Grid.ofRows
private theorem box29512_15_gram91_run0_eq : (box29512_15_gram90_left.bind (run row29512Orientation.signs 7 0xa165a68461846472864264814280)) = box29512_15_gram91_run0 := by decide +kernel

private theorem box29512_15_gram91_run : box29512_15_gram90_left.bind (run row29512Orientation.signs 7 0xa165a68461846472864264814280) = box29512_15_gram91_run0 :=
  box29512_15_gram91_run0_eq

def box29512_15_gram91 : Tree 12 := .close 7 0xa165a68461846472864264814280
private theorem box29512_15_gram91_checked : box29512_15_gram91.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram90_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram91_run (by decide +kernel)

private def box29512_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram90_right.bind (run row29512Orientation.signs 7 0xa165a68461846472864264814280))).map Grid.toRows)
private def box29512_15_gram92_run0 : Option (Grid 12) := box29512_15_gram92_run0Rows.map Grid.ofRows
private theorem box29512_15_gram92_run0_eq : (box29512_15_gram90_right.bind (run row29512Orientation.signs 7 0xa165a68461846472864264814280)) = box29512_15_gram92_run0 := by decide +kernel

private theorem box29512_15_gram92_run : box29512_15_gram90_right.bind (run row29512Orientation.signs 7 0xa165a68461846472864264814280) = box29512_15_gram92_run0 :=
  box29512_15_gram92_run0_eq

def box29512_15_gram92 : Tree 12 := .close 7 0xa165a68461846472864264814280
private theorem box29512_15_gram92_checked : box29512_15_gram92.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram90_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram92_run (by decide +kernel)

def box29512_15_gram90 : Tree 12 := .split 9 0x61a5a651a184618464727681428087408140 0 8 (182207455450603) box29512_15_gram91 box29512_15_gram92
private theorem box29512_15_gram90_checked : box29512_15_gram90.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram86_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram90_run box29512_15_gram90_left_eq box29512_15_gram90_right_eq box29512_15_gram91_checked box29512_15_gram92_checked

def box29512_15_gram86 : Tree 12 := .split 8 0x61a5a184a1322130a284428032808130 4 8 (-114168162123527) box29512_15_gram87 box29512_15_gram90
private theorem box29512_15_gram86_checked : box29512_15_gram86.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram78_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram86_run box29512_15_gram86_left_eq box29512_15_gram86_right_eq box29512_15_gram87_checked box29512_15_gram90_checked

def box29512_15_gram78 : Tree 12 := .split 3 0x879183408140 0 8 (176709175010836) box29512_15_gram79 box29512_15_gram86
private theorem box29512_15_gram78_checked : box29512_15_gram78.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram77_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram78_run box29512_15_gram78_left_eq box29512_15_gram78_right_eq box29512_15_gram79_checked box29512_15_gram86_checked

private def box29512_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram77_right.bind (run row29512Orientation.signs 2 0x87918140))).map Grid.toRows)
private def box29512_15_gram93_run0 : Option (Grid 12) := box29512_15_gram93_run0Rows.map Grid.ofRows
private theorem box29512_15_gram93_run0_eq : (box29512_15_gram77_right.bind (run row29512Orientation.signs 2 0x87918140)) = box29512_15_gram93_run0 := by decide +kernel

private theorem box29512_15_gram93_run : box29512_15_gram77_right.bind (run row29512Orientation.signs 2 0x87918140) = box29512_15_gram93_run0 :=
  box29512_15_gram93_run0_eq

private def box29512_15_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram93_run0 0 0 0 8 (176709175010836) false).map Grid.toRows)
private def box29512_15_gram93_left : Option (Grid 12) := box29512_15_gram93_leftRows.map Grid.ofRows
private theorem box29512_15_gram93_left_eq : splitChild? row29512Orientation.signs box29512_15_gram93_run0 0 0 0 8 (176709175010836) false = box29512_15_gram93_left := by decide +kernel

private def box29512_15_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram93_run0 0 0 0 8 (176709175010836) true).map Grid.toRows)
private def box29512_15_gram93_right : Option (Grid 12) := box29512_15_gram93_rightRows.map Grid.ofRows
private theorem box29512_15_gram93_right_eq : splitChild? row29512Orientation.signs box29512_15_gram93_run0 0 0 0 8 (176709175010836) true = box29512_15_gram93_right := by decide +kernel

private def box29512_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram93_left.bind (run row29512Orientation.signs 7 0x6420a1876187a784428087408130))).map Grid.toRows)
private def box29512_15_gram94_run0 : Option (Grid 12) := box29512_15_gram94_run0Rows.map Grid.ofRows
private theorem box29512_15_gram94_run0_eq : (box29512_15_gram93_left.bind (run row29512Orientation.signs 7 0x6420a1876187a784428087408130)) = box29512_15_gram94_run0 := by decide +kernel

private theorem box29512_15_gram94_run : box29512_15_gram93_left.bind (run row29512Orientation.signs 7 0x6420a1876187a784428087408130) = box29512_15_gram94_run0 :=
  box29512_15_gram94_run0_eq

private def box29512_15_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram94_run0 0 0 4 8 (-102929256767537) false).map Grid.toRows)
private def box29512_15_gram94_left : Option (Grid 12) := box29512_15_gram94_leftRows.map Grid.ofRows
private theorem box29512_15_gram94_left_eq : splitChild? row29512Orientation.signs box29512_15_gram94_run0 0 0 4 8 (-102929256767537) false = box29512_15_gram94_left := by decide +kernel

private def box29512_15_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram94_run0 0 0 4 8 (-102929256767537) true).map Grid.toRows)
private def box29512_15_gram94_right : Option (Grid 12) := box29512_15_gram94_rightRows.map Grid.ofRows
private theorem box29512_15_gram94_right_eq : splitChild? row29512Orientation.signs box29512_15_gram94_run0 0 0 4 8 (-102929256767537) true = box29512_15_gram94_right := by decide +kernel

private def box29512_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram94_left.bind (run row29512Orientation.signs 7 0x61a576846481a65161a5a1848140))).map Grid.toRows)
private def box29512_15_gram95_run0 : Option (Grid 12) := box29512_15_gram95_run0Rows.map Grid.ofRows
private theorem box29512_15_gram95_run0_eq : (box29512_15_gram94_left.bind (run row29512Orientation.signs 7 0x61a576846481a65161a5a1848140)) = box29512_15_gram95_run0 := by decide +kernel

private theorem box29512_15_gram95_run : box29512_15_gram94_left.bind (run row29512Orientation.signs 7 0x61a576846481a65161a5a1848140) = box29512_15_gram95_run0 :=
  box29512_15_gram95_run0_eq

private def box29512_15_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram95_run0 0 0 0 8 (171210894571069) false).map Grid.toRows)
private def box29512_15_gram95_left : Option (Grid 12) := box29512_15_gram95_leftRows.map Grid.ofRows
private theorem box29512_15_gram95_left_eq : splitChild? row29512Orientation.signs box29512_15_gram95_run0 0 0 0 8 (171210894571069) false = box29512_15_gram95_left := by decide +kernel

private def box29512_15_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram95_run0 0 0 0 8 (171210894571069) true).map Grid.toRows)
private def box29512_15_gram95_right : Option (Grid 12) := box29512_15_gram95_rightRows.map Grid.ofRows
private theorem box29512_15_gram95_right_eq : splitChild? row29512Orientation.signs box29512_15_gram95_run0 0 0 0 8 (171210894571069) true = box29512_15_gram95_right := by decide +kernel

private def box29512_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram95_left.bind (run row29512Orientation.signs 6 0xa165a6846184647264814280))).map Grid.toRows)
private def box29512_15_gram96_run0 : Option (Grid 12) := box29512_15_gram96_run0Rows.map Grid.ofRows
private theorem box29512_15_gram96_run0_eq : (box29512_15_gram95_left.bind (run row29512Orientation.signs 6 0xa165a6846184647264814280)) = box29512_15_gram96_run0 := by decide +kernel

private theorem box29512_15_gram96_run : box29512_15_gram95_left.bind (run row29512Orientation.signs 6 0xa165a6846184647264814280) = box29512_15_gram96_run0 :=
  box29512_15_gram96_run0_eq

def box29512_15_gram96 : Tree 12 := .close 6 0xa165a6846184647264814280
private theorem box29512_15_gram96_checked : box29512_15_gram96.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram95_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram96_run (by decide +kernel)

private def box29512_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram95_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140))).map Grid.toRows)
private def box29512_15_gram97_run0 : Option (Grid 12) := box29512_15_gram97_run0Rows.map Grid.ofRows
private theorem box29512_15_gram97_run0_eq : (box29512_15_gram95_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140)) = box29512_15_gram97_run0 := by decide +kernel

private theorem box29512_15_gram97_run : box29512_15_gram95_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140) = box29512_15_gram97_run0 :=
  box29512_15_gram97_run0_eq

def box29512_15_gram97 : Tree 12 := .close 8 0xa165a684618464728642648142808140
private theorem box29512_15_gram97_checked : box29512_15_gram97.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram95_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram97_run (by decide +kernel)

def box29512_15_gram95 : Tree 12 := .split 7 0x61a576846481a65161a5a1848140 0 8 (171210894571069) box29512_15_gram96 box29512_15_gram97
private theorem box29512_15_gram95_checked : box29512_15_gram95.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram94_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram95_run box29512_15_gram95_left_eq box29512_15_gram95_right_eq box29512_15_gram96_checked box29512_15_gram97_checked

private def box29512_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram94_right.bind (run row29512Orientation.signs 7 0x61a576846481a65161a5a1848140))).map Grid.toRows)
private def box29512_15_gram98_run0 : Option (Grid 12) := box29512_15_gram98_run0Rows.map Grid.ofRows
private theorem box29512_15_gram98_run0_eq : (box29512_15_gram94_right.bind (run row29512Orientation.signs 7 0x61a576846481a65161a5a1848140)) = box29512_15_gram98_run0 := by decide +kernel

private theorem box29512_15_gram98_run : box29512_15_gram94_right.bind (run row29512Orientation.signs 7 0x61a576846481a65161a5a1848140) = box29512_15_gram98_run0 :=
  box29512_15_gram98_run0_eq

private def box29512_15_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram98_run0 0 0 0 8 (171210894571069) false).map Grid.toRows)
private def box29512_15_gram98_left : Option (Grid 12) := box29512_15_gram98_leftRows.map Grid.ofRows
private theorem box29512_15_gram98_left_eq : splitChild? row29512Orientation.signs box29512_15_gram98_run0 0 0 0 8 (171210894571069) false = box29512_15_gram98_left := by decide +kernel

private def box29512_15_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram98_run0 0 0 0 8 (171210894571069) true).map Grid.toRows)
private def box29512_15_gram98_right : Option (Grid 12) := box29512_15_gram98_rightRows.map Grid.ofRows
private theorem box29512_15_gram98_right_eq : splitChild? row29512Orientation.signs box29512_15_gram98_run0 0 0 0 8 (171210894571069) true = box29512_15_gram98_right := by decide +kernel

private def box29512_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram98_left.bind (run row29512Orientation.signs 6 0xa165a1846184647242808140))).map Grid.toRows)
private def box29512_15_gram99_run0 : Option (Grid 12) := box29512_15_gram99_run0Rows.map Grid.ofRows
private theorem box29512_15_gram99_run0_eq : (box29512_15_gram98_left.bind (run row29512Orientation.signs 6 0xa165a1846184647242808140)) = box29512_15_gram99_run0 := by decide +kernel

private theorem box29512_15_gram99_run : box29512_15_gram98_left.bind (run row29512Orientation.signs 6 0xa165a1846184647242808140) = box29512_15_gram99_run0 :=
  box29512_15_gram99_run0_eq

def box29512_15_gram99 : Tree 12 := .close 6 0xa165a1846184647242808140
private theorem box29512_15_gram99_checked : box29512_15_gram99.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram98_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram99_run (by decide +kernel)

private def box29512_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram98_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140))).map Grid.toRows)
private def box29512_15_gram100_run0 : Option (Grid 12) := box29512_15_gram100_run0Rows.map Grid.ofRows
private theorem box29512_15_gram100_run0_eq : (box29512_15_gram98_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140)) = box29512_15_gram100_run0 := by decide +kernel

private theorem box29512_15_gram100_run : box29512_15_gram98_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140) = box29512_15_gram100_run0 :=
  box29512_15_gram100_run0_eq

def box29512_15_gram100 : Tree 12 := .close 8 0xa165a684618464728642648142808140
private theorem box29512_15_gram100_checked : box29512_15_gram100.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram98_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram100_run (by decide +kernel)

def box29512_15_gram98 : Tree 12 := .split 7 0x61a576846481a65161a5a1848140 0 8 (171210894571069) box29512_15_gram99 box29512_15_gram100
private theorem box29512_15_gram98_checked : box29512_15_gram98.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram94_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram98_run box29512_15_gram98_left_eq box29512_15_gram98_right_eq box29512_15_gram99_checked box29512_15_gram100_checked

def box29512_15_gram94 : Tree 12 := .split 7 0x6420a1876187a784428087408130 4 8 (-102929256767537) box29512_15_gram95 box29512_15_gram98
private theorem box29512_15_gram94_checked : box29512_15_gram94.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram93_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram94_run box29512_15_gram94_left_eq box29512_15_gram94_right_eq box29512_15_gram95_checked box29512_15_gram98_checked

private def box29512_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram93_right.bind (run row29512Orientation.signs 12 0xa1327681874021406420a284879142803280834081408130))).map Grid.toRows)
private def box29512_15_gram101_run0 : Option (Grid 12) := box29512_15_gram101_run0Rows.map Grid.ofRows
private theorem box29512_15_gram101_run0_eq : (box29512_15_gram93_right.bind (run row29512Orientation.signs 12 0xa1327681874021406420a284879142803280834081408130)) = box29512_15_gram101_run0 := by decide +kernel

private theorem box29512_15_gram101_run : box29512_15_gram93_right.bind (run row29512Orientation.signs 12 0xa1327681874021406420a284879142803280834081408130) = box29512_15_gram101_run0 :=
  box29512_15_gram101_run0_eq

private def box29512_15_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram101_run0 0 0 4 8 (-102929256767537) false).map Grid.toRows)
private def box29512_15_gram101_left : Option (Grid 12) := box29512_15_gram101_leftRows.map Grid.ofRows
private theorem box29512_15_gram101_left_eq : splitChild? row29512Orientation.signs box29512_15_gram101_run0 0 0 4 8 (-102929256767537) false = box29512_15_gram101_left := by decide +kernel

private def box29512_15_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram101_run0 0 0 4 8 (-102929256767537) true).map Grid.toRows)
private def box29512_15_gram101_right : Option (Grid 12) := box29512_15_gram101_rightRows.map Grid.ofRows
private theorem box29512_15_gram101_right_eq : splitChild? row29512Orientation.signs box29512_15_gram101_run0 0 0 4 8 (-102929256767537) true = box29512_15_gram101_right := by decide +kernel

private def box29512_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram101_left.bind (run row29512Orientation.signs 10 0x61a576846481a65161a5a1846184647242808140))).map Grid.toRows)
private def box29512_15_gram102_run0 : Option (Grid 12) := box29512_15_gram102_run0Rows.map Grid.ofRows
private theorem box29512_15_gram102_run0_eq : (box29512_15_gram101_left.bind (run row29512Orientation.signs 10 0x61a576846481a65161a5a1846184647242808140)) = box29512_15_gram102_run0 := by decide +kernel

private theorem box29512_15_gram102_run : box29512_15_gram101_left.bind (run row29512Orientation.signs 10 0x61a576846481a65161a5a1846184647242808140) = box29512_15_gram102_run0 :=
  box29512_15_gram102_run0_eq

private def box29512_15_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram102_run0 0 0 0 8 (182207455450603) false).map Grid.toRows)
private def box29512_15_gram102_left : Option (Grid 12) := box29512_15_gram102_leftRows.map Grid.ofRows
private theorem box29512_15_gram102_left_eq : splitChild? row29512Orientation.signs box29512_15_gram102_run0 0 0 0 8 (182207455450603) false = box29512_15_gram102_left := by decide +kernel

private def box29512_15_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram102_run0 0 0 0 8 (182207455450603) true).map Grid.toRows)
private def box29512_15_gram102_right : Option (Grid 12) := box29512_15_gram102_rightRows.map Grid.ofRows
private theorem box29512_15_gram102_right_eq : splitChild? row29512Orientation.signs box29512_15_gram102_run0 0 0 0 8 (182207455450603) true = box29512_15_gram102_right := by decide +kernel

private def box29512_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram102_left.bind (run row29512Orientation.signs 7 0xa165a68461846472864264814280))).map Grid.toRows)
private def box29512_15_gram103_run0 : Option (Grid 12) := box29512_15_gram103_run0Rows.map Grid.ofRows
private theorem box29512_15_gram103_run0_eq : (box29512_15_gram102_left.bind (run row29512Orientation.signs 7 0xa165a68461846472864264814280)) = box29512_15_gram103_run0 := by decide +kernel

private theorem box29512_15_gram103_run : box29512_15_gram102_left.bind (run row29512Orientation.signs 7 0xa165a68461846472864264814280) = box29512_15_gram103_run0 :=
  box29512_15_gram103_run0_eq

def box29512_15_gram103 : Tree 12 := .close 7 0xa165a68461846472864264814280
private theorem box29512_15_gram103_checked : box29512_15_gram103.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram102_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram103_run (by decide +kernel)

private def box29512_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram102_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140))).map Grid.toRows)
private def box29512_15_gram104_run0 : Option (Grid 12) := box29512_15_gram104_run0Rows.map Grid.ofRows
private theorem box29512_15_gram104_run0_eq : (box29512_15_gram102_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140)) = box29512_15_gram104_run0 := by decide +kernel

private theorem box29512_15_gram104_run : box29512_15_gram102_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140) = box29512_15_gram104_run0 :=
  box29512_15_gram104_run0_eq

def box29512_15_gram104 : Tree 12 := .close 8 0xa165a684618464728642648142808140
private theorem box29512_15_gram104_checked : box29512_15_gram104.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram102_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram104_run (by decide +kernel)

def box29512_15_gram102 : Tree 12 := .split 10 0x61a576846481a65161a5a1846184647242808140 0 8 (182207455450603) box29512_15_gram103 box29512_15_gram104
private theorem box29512_15_gram102_checked : box29512_15_gram102.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram101_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram102_run box29512_15_gram102_left_eq box29512_15_gram102_right_eq box29512_15_gram103_checked box29512_15_gram104_checked

private def box29512_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram101_right.bind (run row29512Orientation.signs 12 0x61a576846481a65161a5a184618464727681428087408140))).map Grid.toRows)
private def box29512_15_gram105_run0 : Option (Grid 12) := box29512_15_gram105_run0Rows.map Grid.ofRows
private theorem box29512_15_gram105_run0_eq : (box29512_15_gram101_right.bind (run row29512Orientation.signs 12 0x61a576846481a65161a5a184618464727681428087408140)) = box29512_15_gram105_run0 := by decide +kernel

private theorem box29512_15_gram105_run : box29512_15_gram101_right.bind (run row29512Orientation.signs 12 0x61a576846481a65161a5a184618464727681428087408140) = box29512_15_gram105_run0 :=
  box29512_15_gram105_run0_eq

private def box29512_15_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram105_run0 0 0 0 8 (182207455450603) false).map Grid.toRows)
private def box29512_15_gram105_left : Option (Grid 12) := box29512_15_gram105_leftRows.map Grid.ofRows
private theorem box29512_15_gram105_left_eq : splitChild? row29512Orientation.signs box29512_15_gram105_run0 0 0 0 8 (182207455450603) false = box29512_15_gram105_left := by decide +kernel

private def box29512_15_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram105_run0 0 0 0 8 (182207455450603) true).map Grid.toRows)
private def box29512_15_gram105_right : Option (Grid 12) := box29512_15_gram105_rightRows.map Grid.ofRows
private theorem box29512_15_gram105_right_eq : splitChild? row29512Orientation.signs box29512_15_gram105_run0 0 0 0 8 (182207455450603) true = box29512_15_gram105_right := by decide +kernel

private def box29512_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram105_left.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140))).map Grid.toRows)
private def box29512_15_gram106_run0 : Option (Grid 12) := box29512_15_gram106_run0Rows.map Grid.ofRows
private theorem box29512_15_gram106_run0_eq : (box29512_15_gram105_left.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140)) = box29512_15_gram106_run0 := by decide +kernel

private theorem box29512_15_gram106_run : box29512_15_gram105_left.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140) = box29512_15_gram106_run0 :=
  box29512_15_gram106_run0_eq

def box29512_15_gram106 : Tree 12 := .close 8 0xa165a684618464728642648142808140
private theorem box29512_15_gram106_checked : box29512_15_gram106.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram105_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram106_run (by decide +kernel)

private def box29512_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram105_right.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140))).map Grid.toRows)
private def box29512_15_gram107_run0 : Option (Grid 12) := box29512_15_gram107_run0Rows.map Grid.ofRows
private theorem box29512_15_gram107_run0_eq : (box29512_15_gram105_right.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140)) = box29512_15_gram107_run0 := by decide +kernel

private theorem box29512_15_gram107_run : box29512_15_gram105_right.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140) = box29512_15_gram107_run0 :=
  box29512_15_gram107_run0_eq

def box29512_15_gram107 : Tree 12 := .close 9 0xa165a684a184618464728642648142808140
private theorem box29512_15_gram107_checked : box29512_15_gram107.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram105_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram107_run (by decide +kernel)

def box29512_15_gram105 : Tree 12 := .split 12 0x61a576846481a65161a5a184618464727681428087408140 0 8 (182207455450603) box29512_15_gram106 box29512_15_gram107
private theorem box29512_15_gram105_checked : box29512_15_gram105.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram101_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram105_run box29512_15_gram105_left_eq box29512_15_gram105_right_eq box29512_15_gram106_checked box29512_15_gram107_checked

def box29512_15_gram101 : Tree 12 := .split 12 0xa1327681874021406420a284879142803280834081408130 4 8 (-102929256767537) box29512_15_gram102 box29512_15_gram105
private theorem box29512_15_gram101_checked : box29512_15_gram101.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram93_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram101_run box29512_15_gram101_left_eq box29512_15_gram101_right_eq box29512_15_gram102_checked box29512_15_gram105_checked

def box29512_15_gram93 : Tree 12 := .split 2 0x87918140 0 8 (176709175010836) box29512_15_gram94 box29512_15_gram101
private theorem box29512_15_gram93_checked : box29512_15_gram93.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram77_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram93_run box29512_15_gram93_left_eq box29512_15_gram93_right_eq box29512_15_gram94_checked box29512_15_gram101_checked

def box29512_15_gram77 : Tree 12 := .split 0 0x0 4 8 (-108548709445532) box29512_15_gram78 box29512_15_gram93
theorem box29512_15_gram77_checked : box29512_15_gram77.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram76_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram77_run box29512_15_gram77_left_eq box29512_15_gram77_right_eq box29512_15_gram78_checked box29512_15_gram93_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
