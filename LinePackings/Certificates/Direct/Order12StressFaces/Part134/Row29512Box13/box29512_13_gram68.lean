module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box13.Bounds

/-! # Gram checks for row 29512 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_13_gram68_run : box29512_13_gram67_left.bind (run row29512Orientation.signs 0 0x0) = box29512_13_gram67_left :=
  run_from_zero row29512Orientation.signs 0 box29512_13_gram67_left

private def box29512_13_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram67_left 0 0 0 8 (186800457873884) false).map Grid.toRows)
private def box29512_13_gram68_left : Option (Grid 12) := box29512_13_gram68_leftRows.map Grid.ofRows
private theorem box29512_13_gram68_left_eq : splitChild? row29512Orientation.signs box29512_13_gram67_left 0 0 0 8 (186800457873884) false = box29512_13_gram68_left := by decide +kernel

private def box29512_13_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram67_left 0 0 0 8 (186800457873884) true).map Grid.toRows)
private def box29512_13_gram68_right : Option (Grid 12) := box29512_13_gram68_rightRows.map Grid.ofRows
private theorem box29512_13_gram68_right_eq : splitChild? row29512Orientation.signs box29512_13_gram67_left 0 0 0 8 (186800457873884) true = box29512_13_gram68_right := by decide +kernel

private def box29512_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram68_left.bind (run row29512Orientation.signs 1 0x8130))).map Grid.toRows)
private def box29512_13_gram69_run0 : Option (Grid 12) := box29512_13_gram69_run0Rows.map Grid.ofRows
private theorem box29512_13_gram69_run0_eq : (box29512_13_gram68_left.bind (run row29512Orientation.signs 1 0x8130)) = box29512_13_gram69_run0 := by decide +kernel

private theorem box29512_13_gram69_run : box29512_13_gram68_left.bind (run row29512Orientation.signs 1 0x8130) = box29512_13_gram69_run0 :=
  box29512_13_gram69_run0_eq

private def box29512_13_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram69_run0 0 0 4 8 (-106991283110624) false).map Grid.toRows)
private def box29512_13_gram69_left : Option (Grid 12) := box29512_13_gram69_leftRows.map Grid.ofRows
private theorem box29512_13_gram69_left_eq : splitChild? row29512Orientation.signs box29512_13_gram69_run0 0 0 4 8 (-106991283110624) false = box29512_13_gram69_left := by decide +kernel

private def box29512_13_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram69_run0 0 0 4 8 (-106991283110624) true).map Grid.toRows)
private def box29512_13_gram69_right : Option (Grid 12) := box29512_13_gram69_rightRows.map Grid.ofRows
private theorem box29512_13_gram69_right_eq : splitChild? row29512Orientation.signs box29512_13_gram69_run0 0 0 4 8 (-106991283110624) true = box29512_13_gram69_right := by decide +kernel

private def box29512_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram69_left.bind (run row29512Orientation.signs 2 0x87918140))).map Grid.toRows)
private def box29512_13_gram70_run0 : Option (Grid 12) := box29512_13_gram70_run0Rows.map Grid.ofRows
private theorem box29512_13_gram70_run0_eq : (box29512_13_gram69_left.bind (run row29512Orientation.signs 2 0x87918140)) = box29512_13_gram70_run0 := by decide +kernel

private theorem box29512_13_gram70_run : box29512_13_gram69_left.bind (run row29512Orientation.signs 2 0x87918140) = box29512_13_gram70_run0 :=
  box29512_13_gram70_run0_eq

private def box29512_13_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram70_run0 0 0 0 8 (175720693893040) false).map Grid.toRows)
private def box29512_13_gram70_left : Option (Grid 12) := box29512_13_gram70_leftRows.map Grid.ofRows
private theorem box29512_13_gram70_left_eq : splitChild? row29512Orientation.signs box29512_13_gram70_run0 0 0 0 8 (175720693893040) false = box29512_13_gram70_left := by decide +kernel

private def box29512_13_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram70_run0 0 0 0 8 (175720693893040) true).map Grid.toRows)
private def box29512_13_gram70_right : Option (Grid 12) := box29512_13_gram70_rightRows.map Grid.ofRows
private theorem box29512_13_gram70_right_eq : splitChild? row29512Orientation.signs box29512_13_gram70_run0 0 0 0 8 (175720693893040) true = box29512_13_gram70_right := by decide +kernel

private def box29512_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram70_left.bind (run row29512Orientation.signs 21 0x61a5a65161a56184647276816481a651a14061a5a184a0846420a1876187a087a7844280874081408130))).map Grid.toRows)
private def box29512_13_gram71_run0 : Option (Grid 12) := box29512_13_gram71_run0Rows.map Grid.ofRows
private theorem box29512_13_gram71_run0_eq : (box29512_13_gram70_left.bind (run row29512Orientation.signs 21 0x61a5a65161a56184647276816481a651a14061a5a184a0846420a1876187a087a7844280874081408130)) = box29512_13_gram71_run0 := by decide +kernel

private theorem box29512_13_gram71_run : box29512_13_gram70_left.bind (run row29512Orientation.signs 21 0x61a5a65161a56184647276816481a651a14061a5a184a0846420a1876187a087a7844280874081408130) = box29512_13_gram71_run0 :=
  box29512_13_gram71_run0_eq

private def box29512_13_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram71_run0 0 0 4 8 (-112656211039788) false).map Grid.toRows)
private def box29512_13_gram71_left : Option (Grid 12) := box29512_13_gram71_leftRows.map Grid.ofRows
private theorem box29512_13_gram71_left_eq : splitChild? row29512Orientation.signs box29512_13_gram71_run0 0 0 4 8 (-112656211039788) false = box29512_13_gram71_left := by decide +kernel

private def box29512_13_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram71_run0 0 0 4 8 (-112656211039788) true).map Grid.toRows)
private def box29512_13_gram71_right : Option (Grid 12) := box29512_13_gram71_rightRows.map Grid.ofRows
private theorem box29512_13_gram71_right_eq : splitChild? row29512Orientation.signs box29512_13_gram71_run0 0 0 4 8 (-112656211039788) true = box29512_13_gram71_right := by decide +kernel

private def box29512_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram71_left.bind (run row29512Orientation.signs 8 0xa165a684a18461846472864264814280))).map Grid.toRows)
private def box29512_13_gram72_run0 : Option (Grid 12) := box29512_13_gram72_run0Rows.map Grid.ofRows
private theorem box29512_13_gram72_run0_eq : (box29512_13_gram71_left.bind (run row29512Orientation.signs 8 0xa165a684a18461846472864264814280)) = box29512_13_gram72_run0 := by decide +kernel

private theorem box29512_13_gram72_run : box29512_13_gram71_left.bind (run row29512Orientation.signs 8 0xa165a684a18461846472864264814280) = box29512_13_gram72_run0 :=
  box29512_13_gram72_run0_eq

def box29512_13_gram72 : Tree 12 := .close 8 0xa165a684a18461846472864264814280
private theorem box29512_13_gram72_checked : box29512_13_gram72.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram71_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram72_run (by decide +kernel)

private def box29512_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram71_right.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140))).map Grid.toRows)
private def box29512_13_gram73_run0 : Option (Grid 12) := box29512_13_gram73_run0Rows.map Grid.ofRows
private theorem box29512_13_gram73_run0_eq : (box29512_13_gram71_right.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140)) = box29512_13_gram73_run0 := by decide +kernel

private theorem box29512_13_gram73_run : box29512_13_gram71_right.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140) = box29512_13_gram73_run0 :=
  box29512_13_gram73_run0_eq

def box29512_13_gram73 : Tree 12 := .close 9 0xa165a684a184618464728642648142808140
private theorem box29512_13_gram73_checked : box29512_13_gram73.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram71_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram73_run (by decide +kernel)

def box29512_13_gram71 : Tree 12 := .split 21 0x61a5a65161a56184647276816481a651a14061a5a184a0846420a1876187a087a7844280874081408130 4 8 (-112656211039788) box29512_13_gram72 box29512_13_gram73
private theorem box29512_13_gram71_checked : box29512_13_gram71.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram70_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram71_run box29512_13_gram71_left_eq box29512_13_gram71_right_eq box29512_13_gram72_checked box29512_13_gram73_checked

private def box29512_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram70_right.bind (run row29512Orientation.signs 7 0x6420a187a7848742428081408130))).map Grid.toRows)
private def box29512_13_gram74_run0 : Option (Grid 12) := box29512_13_gram74_run0Rows.map Grid.ofRows
private theorem box29512_13_gram74_run0_eq : (box29512_13_gram70_right.bind (run row29512Orientation.signs 7 0x6420a187a7848742428081408130)) = box29512_13_gram74_run0 := by decide +kernel

private theorem box29512_13_gram74_run : box29512_13_gram70_right.bind (run row29512Orientation.signs 7 0x6420a187a7848742428081408130) = box29512_13_gram74_run0 :=
  box29512_13_gram74_run0_eq

private def box29512_13_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram74_run0 0 0 4 8 (-112656211039788) false).map Grid.toRows)
private def box29512_13_gram74_left : Option (Grid 12) := box29512_13_gram74_leftRows.map Grid.ofRows
private theorem box29512_13_gram74_left_eq : splitChild? row29512Orientation.signs box29512_13_gram74_run0 0 0 4 8 (-112656211039788) false = box29512_13_gram74_left := by decide +kernel

private def box29512_13_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram74_run0 0 0 4 8 (-112656211039788) true).map Grid.toRows)
private def box29512_13_gram74_right : Option (Grid 12) := box29512_13_gram74_rightRows.map Grid.ofRows
private theorem box29512_13_gram74_right_eq : splitChild? row29512Orientation.signs box29512_13_gram74_run0 0 0 4 8 (-112656211039788) true = box29512_13_gram74_right := by decide +kernel

private def box29512_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram74_left.bind (run row29512Orientation.signs 9 0x61a5a65161a5a18461846472768142808740))).map Grid.toRows)
private def box29512_13_gram75_run0 : Option (Grid 12) := box29512_13_gram75_run0Rows.map Grid.ofRows
private theorem box29512_13_gram75_run0_eq : (box29512_13_gram74_left.bind (run row29512Orientation.signs 9 0x61a5a65161a5a18461846472768142808740)) = box29512_13_gram75_run0 := by decide +kernel

private theorem box29512_13_gram75_run : box29512_13_gram74_left.bind (run row29512Orientation.signs 9 0x61a5a65161a5a18461846472768142808740) = box29512_13_gram75_run0 :=
  box29512_13_gram75_run0_eq

private def box29512_13_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram75_run0 0 0 0 8 (181260575883462) false).map Grid.toRows)
private def box29512_13_gram75_left : Option (Grid 12) := box29512_13_gram75_leftRows.map Grid.ofRows
private theorem box29512_13_gram75_left_eq : splitChild? row29512Orientation.signs box29512_13_gram75_run0 0 0 0 8 (181260575883462) false = box29512_13_gram75_left := by decide +kernel

private def box29512_13_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram75_run0 0 0 0 8 (181260575883462) true).map Grid.toRows)
private def box29512_13_gram75_right : Option (Grid 12) := box29512_13_gram75_rightRows.map Grid.ofRows
private theorem box29512_13_gram75_right_eq : splitChild? row29512Orientation.signs box29512_13_gram75_run0 0 0 0 8 (181260575883462) true = box29512_13_gram75_right := by decide +kernel

private def box29512_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram75_left.bind (run row29512Orientation.signs 7 0xa165a68461846472648142808140))).map Grid.toRows)
private def box29512_13_gram76_run0 : Option (Grid 12) := box29512_13_gram76_run0Rows.map Grid.ofRows
private theorem box29512_13_gram76_run0_eq : (box29512_13_gram75_left.bind (run row29512Orientation.signs 7 0xa165a68461846472648142808140)) = box29512_13_gram76_run0 := by decide +kernel

private theorem box29512_13_gram76_run : box29512_13_gram75_left.bind (run row29512Orientation.signs 7 0xa165a68461846472648142808140) = box29512_13_gram76_run0 :=
  box29512_13_gram76_run0_eq

def box29512_13_gram76 : Tree 12 := .close 7 0xa165a68461846472648142808140
private theorem box29512_13_gram76_checked : box29512_13_gram76.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram75_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram76_run (by decide +kernel)

private def box29512_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram75_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140))).map Grid.toRows)
private def box29512_13_gram77_run0 : Option (Grid 12) := box29512_13_gram77_run0Rows.map Grid.ofRows
private theorem box29512_13_gram77_run0_eq : (box29512_13_gram75_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140)) = box29512_13_gram77_run0 := by decide +kernel

private theorem box29512_13_gram77_run : box29512_13_gram75_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140) = box29512_13_gram77_run0 :=
  box29512_13_gram77_run0_eq

def box29512_13_gram77 : Tree 12 := .close 8 0xa165a684618464728642648142808140
private theorem box29512_13_gram77_checked : box29512_13_gram77.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram75_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram77_run (by decide +kernel)

def box29512_13_gram75 : Tree 12 := .split 9 0x61a5a65161a5a18461846472768142808740 0 8 (181260575883462) box29512_13_gram76 box29512_13_gram77
private theorem box29512_13_gram75_checked : box29512_13_gram75.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram74_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram75_run box29512_13_gram75_left_eq box29512_13_gram75_right_eq box29512_13_gram76_checked box29512_13_gram77_checked

private def box29512_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram74_right.bind (run row29512Orientation.signs 9 0x61a5a65161a5a65161a5a184618464727681))).map Grid.toRows)
private def box29512_13_gram78_run0 : Option (Grid 12) := box29512_13_gram78_run0Rows.map Grid.ofRows
private theorem box29512_13_gram78_run0_eq : (box29512_13_gram74_right.bind (run row29512Orientation.signs 9 0x61a5a65161a5a65161a5a184618464727681)) = box29512_13_gram78_run0 := by decide +kernel

private theorem box29512_13_gram78_run : box29512_13_gram74_right.bind (run row29512Orientation.signs 9 0x61a5a65161a5a65161a5a184618464727681) = box29512_13_gram78_run0 :=
  box29512_13_gram78_run0_eq

private def box29512_13_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram78_run0 0 0 0 8 (181260575883462) false).map Grid.toRows)
private def box29512_13_gram78_left : Option (Grid 12) := box29512_13_gram78_leftRows.map Grid.ofRows
private theorem box29512_13_gram78_left_eq : splitChild? row29512Orientation.signs box29512_13_gram78_run0 0 0 0 8 (181260575883462) false = box29512_13_gram78_left := by decide +kernel

private def box29512_13_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram78_run0 0 0 0 8 (181260575883462) true).map Grid.toRows)
private def box29512_13_gram78_right : Option (Grid 12) := box29512_13_gram78_rightRows.map Grid.ofRows
private theorem box29512_13_gram78_right_eq : splitChild? row29512Orientation.signs box29512_13_gram78_run0 0 0 0 8 (181260575883462) true = box29512_13_gram78_right := by decide +kernel

private def box29512_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram78_left.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140))).map Grid.toRows)
private def box29512_13_gram79_run0 : Option (Grid 12) := box29512_13_gram79_run0Rows.map Grid.ofRows
private theorem box29512_13_gram79_run0_eq : (box29512_13_gram78_left.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140)) = box29512_13_gram79_run0 := by decide +kernel

private theorem box29512_13_gram79_run : box29512_13_gram78_left.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140) = box29512_13_gram79_run0 :=
  box29512_13_gram79_run0_eq

def box29512_13_gram79 : Tree 12 := .close 8 0xa165a684618464728642648142808140
private theorem box29512_13_gram79_checked : box29512_13_gram79.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram78_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram79_run (by decide +kernel)

private def box29512_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram78_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140))).map Grid.toRows)
private def box29512_13_gram80_run0 : Option (Grid 12) := box29512_13_gram80_run0Rows.map Grid.ofRows
private theorem box29512_13_gram80_run0_eq : (box29512_13_gram78_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140)) = box29512_13_gram80_run0 := by decide +kernel

private theorem box29512_13_gram80_run : box29512_13_gram78_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140) = box29512_13_gram80_run0 :=
  box29512_13_gram80_run0_eq

def box29512_13_gram80 : Tree 12 := .close 8 0xa165a684618464728642648142808140
private theorem box29512_13_gram80_checked : box29512_13_gram80.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram78_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram80_run (by decide +kernel)

def box29512_13_gram78 : Tree 12 := .split 9 0x61a5a65161a5a65161a5a184618464727681 0 8 (181260575883462) box29512_13_gram79 box29512_13_gram80
private theorem box29512_13_gram78_checked : box29512_13_gram78.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram74_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram78_run box29512_13_gram78_left_eq box29512_13_gram78_right_eq box29512_13_gram79_checked box29512_13_gram80_checked

def box29512_13_gram74 : Tree 12 := .split 7 0x6420a187a7848742428081408130 4 8 (-112656211039788) box29512_13_gram75 box29512_13_gram78
private theorem box29512_13_gram74_checked : box29512_13_gram74.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram70_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram74_run box29512_13_gram74_left_eq box29512_13_gram74_right_eq box29512_13_gram75_checked box29512_13_gram78_checked

def box29512_13_gram70 : Tree 12 := .split 2 0x87918140 0 8 (175720693893040) box29512_13_gram71 box29512_13_gram74
private theorem box29512_13_gram70_checked : box29512_13_gram70.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram69_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram70_run box29512_13_gram70_left_eq box29512_13_gram70_right_eq box29512_13_gram71_checked box29512_13_gram74_checked

private def box29512_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram69_right.bind (run row29512Orientation.signs 2 0x87918140))).map Grid.toRows)
private def box29512_13_gram81_run0 : Option (Grid 12) := box29512_13_gram81_run0Rows.map Grid.ofRows
private theorem box29512_13_gram81_run0_eq : (box29512_13_gram69_right.bind (run row29512Orientation.signs 2 0x87918140)) = box29512_13_gram81_run0 := by decide +kernel

private theorem box29512_13_gram81_run : box29512_13_gram69_right.bind (run row29512Orientation.signs 2 0x87918140) = box29512_13_gram81_run0 :=
  box29512_13_gram81_run0_eq

private def box29512_13_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram81_run0 0 0 0 8 (175720693893040) false).map Grid.toRows)
private def box29512_13_gram81_left : Option (Grid 12) := box29512_13_gram81_leftRows.map Grid.ofRows
private theorem box29512_13_gram81_left_eq : splitChild? row29512Orientation.signs box29512_13_gram81_run0 0 0 0 8 (175720693893040) false = box29512_13_gram81_left := by decide +kernel

private def box29512_13_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram81_run0 0 0 0 8 (175720693893040) true).map Grid.toRows)
private def box29512_13_gram81_right : Option (Grid 12) := box29512_13_gram81_rightRows.map Grid.ofRows
private theorem box29512_13_gram81_right_eq : splitChild? row29512Orientation.signs box29512_13_gram81_run0 0 0 0 8 (175720693893040) true = box29512_13_gram81_right := by decide +kernel

private def box29512_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram81_left.bind (run row29512Orientation.signs 22 0x61a57684a65161a5a65161a561846481a651a140618761a5a08464727681a1876187a087a784428087408140))).map Grid.toRows)
private def box29512_13_gram82_run0 : Option (Grid 12) := box29512_13_gram82_run0Rows.map Grid.ofRows
private theorem box29512_13_gram82_run0_eq : (box29512_13_gram81_left.bind (run row29512Orientation.signs 22 0x61a57684a65161a5a65161a561846481a651a140618761a5a08464727681a1876187a087a784428087408140)) = box29512_13_gram82_run0 := by decide +kernel

private theorem box29512_13_gram82_run : box29512_13_gram81_left.bind (run row29512Orientation.signs 22 0x61a57684a65161a5a65161a561846481a651a140618761a5a08464727681a1876187a087a784428087408140) = box29512_13_gram82_run0 :=
  box29512_13_gram82_run0_eq

private def box29512_13_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram82_run0 0 0 4 8 (-101326355181460) false).map Grid.toRows)
private def box29512_13_gram82_left : Option (Grid 12) := box29512_13_gram82_leftRows.map Grid.ofRows
private theorem box29512_13_gram82_left_eq : splitChild? row29512Orientation.signs box29512_13_gram82_run0 0 0 4 8 (-101326355181460) false = box29512_13_gram82_left := by decide +kernel

private def box29512_13_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram82_run0 0 0 4 8 (-101326355181460) true).map Grid.toRows)
private def box29512_13_gram82_right : Option (Grid 12) := box29512_13_gram82_rightRows.map Grid.ofRows
private theorem box29512_13_gram82_right_eq : splitChild? row29512Orientation.signs box29512_13_gram82_run0 0 0 4 8 (-101326355181460) true = box29512_13_gram82_right := by decide +kernel

private def box29512_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram82_left.bind (run row29512Orientation.signs 14 0xa165a68461848642648161a5a1846184647286426481a65142808140))).map Grid.toRows)
private def box29512_13_gram83_run0 : Option (Grid 12) := box29512_13_gram83_run0Rows.map Grid.ofRows
private theorem box29512_13_gram83_run0_eq : (box29512_13_gram82_left.bind (run row29512Orientation.signs 14 0xa165a68461848642648161a5a1846184647286426481a65142808140)) = box29512_13_gram83_run0 := by decide +kernel

private theorem box29512_13_gram83_run : box29512_13_gram82_left.bind (run row29512Orientation.signs 14 0xa165a68461848642648161a5a1846184647286426481a65142808140) = box29512_13_gram83_run0 :=
  box29512_13_gram83_run0_eq

def box29512_13_gram83 : Tree 12 := .close 14 0xa165a68461848642648161a5a1846184647286426481a65142808140
private theorem box29512_13_gram83_checked : box29512_13_gram83.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram82_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram83_run (by decide +kernel)

private def box29512_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram82_right.bind (run row29512Orientation.signs 15 0x817661a581a476846481a65161a5a165a184718461846472872142808140))).map Grid.toRows)
private def box29512_13_gram84_run0 : Option (Grid 12) := box29512_13_gram84_run0Rows.map Grid.ofRows
private theorem box29512_13_gram84_run0_eq : (box29512_13_gram82_right.bind (run row29512Orientation.signs 15 0x817661a581a476846481a65161a5a165a184718461846472872142808140)) = box29512_13_gram84_run0 := by decide +kernel

private theorem box29512_13_gram84_run : box29512_13_gram82_right.bind (run row29512Orientation.signs 15 0x817661a581a476846481a65161a5a165a184718461846472872142808140) = box29512_13_gram84_run0 :=
  box29512_13_gram84_run0_eq

def box29512_13_gram84 : Tree 12 := .close 15 0x817661a581a476846481a65161a5a165a184718461846472872142808140
private theorem box29512_13_gram84_checked : box29512_13_gram84.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram82_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram84_run (by decide +kernel)

def box29512_13_gram82 : Tree 12 := .split 22 0x61a57684a65161a5a65161a561846481a651a140618761a5a08464727681a1876187a087a784428087408140 4 8 (-101326355181460) box29512_13_gram83 box29512_13_gram84
private theorem box29512_13_gram82_checked : box29512_13_gram82.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram81_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram82_run box29512_13_gram82_left_eq box29512_13_gram82_right_eq box29512_13_gram83_checked box29512_13_gram84_checked

private def box29512_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram81_right.bind (run row29512Orientation.signs 6 0x7681a187a784648287424280))).map Grid.toRows)
private def box29512_13_gram85_run0 : Option (Grid 12) := box29512_13_gram85_run0Rows.map Grid.ofRows
private theorem box29512_13_gram85_run0_eq : (box29512_13_gram81_right.bind (run row29512Orientation.signs 6 0x7681a187a784648287424280)) = box29512_13_gram85_run0 := by decide +kernel

private theorem box29512_13_gram85_run : box29512_13_gram81_right.bind (run row29512Orientation.signs 6 0x7681a187a784648287424280) = box29512_13_gram85_run0 :=
  box29512_13_gram85_run0_eq

private def box29512_13_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram85_run0 0 0 4 8 (-101326355181460) false).map Grid.toRows)
private def box29512_13_gram85_left : Option (Grid 12) := box29512_13_gram85_leftRows.map Grid.ofRows
private theorem box29512_13_gram85_left_eq : splitChild? row29512Orientation.signs box29512_13_gram85_run0 0 0 4 8 (-101326355181460) false = box29512_13_gram85_left := by decide +kernel

private def box29512_13_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram85_run0 0 0 4 8 (-101326355181460) true).map Grid.toRows)
private def box29512_13_gram85_right : Option (Grid 12) := box29512_13_gram85_rightRows.map Grid.ofRows
private theorem box29512_13_gram85_right_eq : splitChild? row29512Orientation.signs box29512_13_gram85_run0 0 0 4 8 (-101326355181460) true = box29512_13_gram85_right := by decide +kernel

private def box29512_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram85_left.bind (run row29512Orientation.signs 7 0x7684648161a5a651a18461846472))).map Grid.toRows)
private def box29512_13_gram86_run0 : Option (Grid 12) := box29512_13_gram86_run0Rows.map Grid.ofRows
private theorem box29512_13_gram86_run0_eq : (box29512_13_gram85_left.bind (run row29512Orientation.signs 7 0x7684648161a5a651a18461846472)) = box29512_13_gram86_run0 := by decide +kernel

private theorem box29512_13_gram86_run : box29512_13_gram85_left.bind (run row29512Orientation.signs 7 0x7684648161a5a651a18461846472) = box29512_13_gram86_run0 :=
  box29512_13_gram86_run0_eq

private def box29512_13_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram86_run0 0 0 0 8 (181260575883462) false).map Grid.toRows)
private def box29512_13_gram86_left : Option (Grid 12) := box29512_13_gram86_leftRows.map Grid.ofRows
private theorem box29512_13_gram86_left_eq : splitChild? row29512Orientation.signs box29512_13_gram86_run0 0 0 0 8 (181260575883462) false = box29512_13_gram86_left := by decide +kernel

private def box29512_13_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram86_run0 0 0 0 8 (181260575883462) true).map Grid.toRows)
private def box29512_13_gram86_right : Option (Grid 12) := box29512_13_gram86_rightRows.map Grid.ofRows
private theorem box29512_13_gram86_right_eq : splitChild? row29512Orientation.signs box29512_13_gram86_run0 0 0 0 8 (181260575883462) true = box29512_13_gram86_right := by decide +kernel

private def box29512_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram86_left.bind (run row29512Orientation.signs 7 0xa165a684a1846184647242808140))).map Grid.toRows)
private def box29512_13_gram87_run0 : Option (Grid 12) := box29512_13_gram87_run0Rows.map Grid.ofRows
private theorem box29512_13_gram87_run0_eq : (box29512_13_gram86_left.bind (run row29512Orientation.signs 7 0xa165a684a1846184647242808140)) = box29512_13_gram87_run0 := by decide +kernel

private theorem box29512_13_gram87_run : box29512_13_gram86_left.bind (run row29512Orientation.signs 7 0xa165a684a1846184647242808140) = box29512_13_gram87_run0 :=
  box29512_13_gram87_run0_eq

def box29512_13_gram87 : Tree 12 := .close 7 0xa165a684a1846184647242808140
private theorem box29512_13_gram87_checked : box29512_13_gram87.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram86_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram87_run (by decide +kernel)

private def box29512_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram86_right.bind (run row29512Orientation.signs 8 0xa165a684a18461846472648142808140))).map Grid.toRows)
private def box29512_13_gram88_run0 : Option (Grid 12) := box29512_13_gram88_run0Rows.map Grid.ofRows
private theorem box29512_13_gram88_run0_eq : (box29512_13_gram86_right.bind (run row29512Orientation.signs 8 0xa165a684a18461846472648142808140)) = box29512_13_gram88_run0 := by decide +kernel

private theorem box29512_13_gram88_run : box29512_13_gram86_right.bind (run row29512Orientation.signs 8 0xa165a684a18461846472648142808140) = box29512_13_gram88_run0 :=
  box29512_13_gram88_run0_eq

def box29512_13_gram88 : Tree 12 := .close 8 0xa165a684a18461846472648142808140
private theorem box29512_13_gram88_checked : box29512_13_gram88.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram86_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram88_run (by decide +kernel)

def box29512_13_gram86 : Tree 12 := .split 7 0x7684648161a5a651a18461846472 0 8 (181260575883462) box29512_13_gram87 box29512_13_gram88
private theorem box29512_13_gram86_checked : box29512_13_gram86.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram85_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram86_run box29512_13_gram86_left_eq box29512_13_gram86_right_eq box29512_13_gram87_checked box29512_13_gram88_checked

private def box29512_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram85_right.bind (run row29512Orientation.signs 8 0x768461a56481a65161a5a18461846472))).map Grid.toRows)
private def box29512_13_gram89_run0 : Option (Grid 12) := box29512_13_gram89_run0Rows.map Grid.ofRows
private theorem box29512_13_gram89_run0_eq : (box29512_13_gram85_right.bind (run row29512Orientation.signs 8 0x768461a56481a65161a5a18461846472)) = box29512_13_gram89_run0 := by decide +kernel

private theorem box29512_13_gram89_run : box29512_13_gram85_right.bind (run row29512Orientation.signs 8 0x768461a56481a65161a5a18461846472) = box29512_13_gram89_run0 :=
  box29512_13_gram89_run0_eq

private def box29512_13_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram89_run0 0 0 0 8 (181260575883462) false).map Grid.toRows)
private def box29512_13_gram89_left : Option (Grid 12) := box29512_13_gram89_leftRows.map Grid.ofRows
private theorem box29512_13_gram89_left_eq : splitChild? row29512Orientation.signs box29512_13_gram89_run0 0 0 0 8 (181260575883462) false = box29512_13_gram89_left := by decide +kernel

private def box29512_13_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram89_run0 0 0 0 8 (181260575883462) true).map Grid.toRows)
private def box29512_13_gram89_right : Option (Grid 12) := box29512_13_gram89_rightRows.map Grid.ofRows
private theorem box29512_13_gram89_right_eq : splitChild? row29512Orientation.signs box29512_13_gram89_run0 0 0 0 8 (181260575883462) true = box29512_13_gram89_right := by decide +kernel

private def box29512_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram89_left.bind (run row29512Orientation.signs 7 0xa165a68461846472864264814280))).map Grid.toRows)
private def box29512_13_gram90_run0 : Option (Grid 12) := box29512_13_gram90_run0Rows.map Grid.ofRows
private theorem box29512_13_gram90_run0_eq : (box29512_13_gram89_left.bind (run row29512Orientation.signs 7 0xa165a68461846472864264814280)) = box29512_13_gram90_run0 := by decide +kernel

private theorem box29512_13_gram90_run : box29512_13_gram89_left.bind (run row29512Orientation.signs 7 0xa165a68461846472864264814280) = box29512_13_gram90_run0 :=
  box29512_13_gram90_run0_eq

def box29512_13_gram90 : Tree 12 := .close 7 0xa165a68461846472864264814280
private theorem box29512_13_gram90_checked : box29512_13_gram90.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram89_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram90_run (by decide +kernel)

private def box29512_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram89_right.bind (run row29512Orientation.signs 7 0xa165a68461846472864264814280))).map Grid.toRows)
private def box29512_13_gram91_run0 : Option (Grid 12) := box29512_13_gram91_run0Rows.map Grid.ofRows
private theorem box29512_13_gram91_run0_eq : (box29512_13_gram89_right.bind (run row29512Orientation.signs 7 0xa165a68461846472864264814280)) = box29512_13_gram91_run0 := by decide +kernel

private theorem box29512_13_gram91_run : box29512_13_gram89_right.bind (run row29512Orientation.signs 7 0xa165a68461846472864264814280) = box29512_13_gram91_run0 :=
  box29512_13_gram91_run0_eq

def box29512_13_gram91 : Tree 12 := .close 7 0xa165a68461846472864264814280
private theorem box29512_13_gram91_checked : box29512_13_gram91.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram89_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram91_run (by decide +kernel)

def box29512_13_gram89 : Tree 12 := .split 8 0x768461a56481a65161a5a18461846472 0 8 (181260575883462) box29512_13_gram90 box29512_13_gram91
private theorem box29512_13_gram89_checked : box29512_13_gram89.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram85_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram89_run box29512_13_gram89_left_eq box29512_13_gram89_right_eq box29512_13_gram90_checked box29512_13_gram91_checked

def box29512_13_gram85 : Tree 12 := .split 6 0x7681a187a784648287424280 4 8 (-101326355181460) box29512_13_gram86 box29512_13_gram89
private theorem box29512_13_gram85_checked : box29512_13_gram85.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram81_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram85_run box29512_13_gram85_left_eq box29512_13_gram85_right_eq box29512_13_gram86_checked box29512_13_gram89_checked

def box29512_13_gram81 : Tree 12 := .split 2 0x87918140 0 8 (175720693893040) box29512_13_gram82 box29512_13_gram85
private theorem box29512_13_gram81_checked : box29512_13_gram81.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram69_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram81_run box29512_13_gram81_left_eq box29512_13_gram81_right_eq box29512_13_gram82_checked box29512_13_gram85_checked

def box29512_13_gram69 : Tree 12 := .split 1 0x8130 4 8 (-106991283110624) box29512_13_gram70 box29512_13_gram81
private theorem box29512_13_gram69_checked : box29512_13_gram69.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram68_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram69_run box29512_13_gram69_left_eq box29512_13_gram69_right_eq box29512_13_gram70_checked box29512_13_gram81_checked

private def box29512_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram68_right.bind (run row29512Orientation.signs 1 0x8320))).map Grid.toRows)
private def box29512_13_gram92_run0 : Option (Grid 12) := box29512_13_gram92_run0Rows.map Grid.ofRows
private theorem box29512_13_gram92_run0_eq : (box29512_13_gram68_right.bind (run row29512Orientation.signs 1 0x8320)) = box29512_13_gram92_run0 := by decide +kernel

private theorem box29512_13_gram92_run : box29512_13_gram68_right.bind (run row29512Orientation.signs 1 0x8320) = box29512_13_gram92_run0 :=
  box29512_13_gram92_run0_eq

private def box29512_13_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram92_run0 0 0 4 8 (-106991283110624) false).map Grid.toRows)
private def box29512_13_gram92_left : Option (Grid 12) := box29512_13_gram92_leftRows.map Grid.ofRows
private theorem box29512_13_gram92_left_eq : splitChild? row29512Orientation.signs box29512_13_gram92_run0 0 0 4 8 (-106991283110624) false = box29512_13_gram92_left := by decide +kernel

private def box29512_13_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram92_run0 0 0 4 8 (-106991283110624) true).map Grid.toRows)
private def box29512_13_gram92_right : Option (Grid 12) := box29512_13_gram92_rightRows.map Grid.ofRows
private theorem box29512_13_gram92_right_eq : splitChild? row29512Orientation.signs box29512_13_gram92_run0 0 0 4 8 (-106991283110624) true = box29512_13_gram92_right := by decide +kernel

private def box29512_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram92_left.bind (run row29512Orientation.signs 1 0xa284))).map Grid.toRows)
private def box29512_13_gram93_run0 : Option (Grid 12) := box29512_13_gram93_run0Rows.map Grid.ofRows
private theorem box29512_13_gram93_run0_eq : (box29512_13_gram92_left.bind (run row29512Orientation.signs 1 0xa284)) = box29512_13_gram93_run0 := by decide +kernel

private theorem box29512_13_gram93_run : box29512_13_gram92_left.bind (run row29512Orientation.signs 1 0xa284) = box29512_13_gram93_run0 :=
  box29512_13_gram93_run0_eq

private def box29512_13_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram93_run0 0 0 0 8 (197880221854728) false).map Grid.toRows)
private def box29512_13_gram93_left : Option (Grid 12) := box29512_13_gram93_leftRows.map Grid.ofRows
private theorem box29512_13_gram93_left_eq : splitChild? row29512Orientation.signs box29512_13_gram93_run0 0 0 0 8 (197880221854728) false = box29512_13_gram93_left := by decide +kernel

private def box29512_13_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram93_run0 0 0 0 8 (197880221854728) true).map Grid.toRows)
private def box29512_13_gram93_right : Option (Grid 12) := box29512_13_gram93_rightRows.map Grid.ofRows
private theorem box29512_13_gram93_right_eq : splitChild? row29512Orientation.signs box29512_13_gram93_run0 0 0 0 8 (197880221854728) true = box29512_13_gram93_right := by decide +kernel

private def box29512_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram93_left.bind (run row29512Orientation.signs 17 0x6432638161a5a685a184a074a13221306320a784a284874242803280834081408130))).map Grid.toRows)
private def box29512_13_gram94_run0 : Option (Grid 12) := box29512_13_gram94_run0Rows.map Grid.ofRows
private theorem box29512_13_gram94_run0_eq : (box29512_13_gram93_left.bind (run row29512Orientation.signs 17 0x6432638161a5a685a184a074a13221306320a784a284874242803280834081408130)) = box29512_13_gram94_run0 := by decide +kernel

private theorem box29512_13_gram94_run : box29512_13_gram93_left.bind (run row29512Orientation.signs 17 0x6432638161a5a685a184a074a13221306320a784a284874242803280834081408130) = box29512_13_gram94_run0 :=
  box29512_13_gram94_run0_eq

private def box29512_13_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram94_run0 0 0 4 8 (-112656211039788) false).map Grid.toRows)
private def box29512_13_gram94_left : Option (Grid 12) := box29512_13_gram94_leftRows.map Grid.ofRows
private theorem box29512_13_gram94_left_eq : splitChild? row29512Orientation.signs box29512_13_gram94_run0 0 0 4 8 (-112656211039788) false = box29512_13_gram94_left := by decide +kernel

private def box29512_13_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram94_run0 0 0 4 8 (-112656211039788) true).map Grid.toRows)
private def box29512_13_gram94_right : Option (Grid 12) := box29512_13_gram94_rightRows.map Grid.ofRows
private theorem box29512_13_gram94_right_eq : splitChild? row29512Orientation.signs box29512_13_gram94_run0 0 0 4 8 (-112656211039788) true = box29512_13_gram94_right := by decide +kernel

private def box29512_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram94_left.bind (run row29512Orientation.signs 10 0x7082867276818740714061a5a184708287408140))).map Grid.toRows)
private def box29512_13_gram95_run0 : Option (Grid 12) := box29512_13_gram95_run0Rows.map Grid.ofRows
private theorem box29512_13_gram95_run0_eq : (box29512_13_gram94_left.bind (run row29512Orientation.signs 10 0x7082867276818740714061a5a184708287408140)) = box29512_13_gram95_run0 := by decide +kernel

private theorem box29512_13_gram95_run : box29512_13_gram94_left.bind (run row29512Orientation.signs 10 0x7082867276818740714061a5a184708287408140) = box29512_13_gram95_run0 :=
  box29512_13_gram95_run0_eq

private def box29512_13_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram95_run0 0 0 0 8 (192340339864306) false).map Grid.toRows)
private def box29512_13_gram95_left : Option (Grid 12) := box29512_13_gram95_leftRows.map Grid.ofRows
private theorem box29512_13_gram95_left_eq : splitChild? row29512Orientation.signs box29512_13_gram95_run0 0 0 0 8 (192340339864306) false = box29512_13_gram95_left := by decide +kernel

private def box29512_13_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram95_run0 0 0 0 8 (192340339864306) true).map Grid.toRows)
private def box29512_13_gram95_right : Option (Grid 12) := box29512_13_gram95_rightRows.map Grid.ofRows
private theorem box29512_13_gram95_right_eq : splitChild? row29512Orientation.signs box29512_13_gram95_run0 0 0 0 8 (192340339864306) true = box29512_13_gram95_right := by decide +kernel

private def box29512_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram95_left.bind (run row29512Orientation.signs 7 0xa165a68461846472648142808140))).map Grid.toRows)
private def box29512_13_gram96_run0 : Option (Grid 12) := box29512_13_gram96_run0Rows.map Grid.ofRows
private theorem box29512_13_gram96_run0_eq : (box29512_13_gram95_left.bind (run row29512Orientation.signs 7 0xa165a68461846472648142808140)) = box29512_13_gram96_run0 := by decide +kernel

private theorem box29512_13_gram96_run : box29512_13_gram95_left.bind (run row29512Orientation.signs 7 0xa165a68461846472648142808140) = box29512_13_gram96_run0 :=
  box29512_13_gram96_run0_eq

def box29512_13_gram96 : Tree 12 := .close 7 0xa165a68461846472648142808140
private theorem box29512_13_gram96_checked : box29512_13_gram96.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram95_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram96_run (by decide +kernel)

private def box29512_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram95_right.bind (run row29512Orientation.signs 14 0xa410a165a684a1846184a08486726472768164814280874081407140))).map Grid.toRows)
private def box29512_13_gram97_run0 : Option (Grid 12) := box29512_13_gram97_run0Rows.map Grid.ofRows
private theorem box29512_13_gram97_run0_eq : (box29512_13_gram95_right.bind (run row29512Orientation.signs 14 0xa410a165a684a1846184a08486726472768164814280874081407140)) = box29512_13_gram97_run0 := by decide +kernel

private theorem box29512_13_gram97_run : box29512_13_gram95_right.bind (run row29512Orientation.signs 14 0xa410a165a684a1846184a08486726472768164814280874081407140) = box29512_13_gram97_run0 :=
  box29512_13_gram97_run0_eq

def box29512_13_gram97 : Tree 12 := .close 14 0xa410a165a684a1846184a08486726472768164814280874081407140
private theorem box29512_13_gram97_checked : box29512_13_gram97.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram95_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram97_run (by decide +kernel)

def box29512_13_gram95 : Tree 12 := .split 10 0x7082867276818740714061a5a184708287408140 0 8 (192340339864306) box29512_13_gram96 box29512_13_gram97
private theorem box29512_13_gram95_checked : box29512_13_gram95.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram94_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram95_run box29512_13_gram95_left_eq box29512_13_gram95_right_eq box29512_13_gram96_checked box29512_13_gram97_checked

private def box29512_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram94_right.bind (run row29512Orientation.signs 18 0x7684874061a570826481a651874061a5a651a18461847082647276816481428087408140))).map Grid.toRows)
private def box29512_13_gram98_run0 : Option (Grid 12) := box29512_13_gram98_run0Rows.map Grid.ofRows
private theorem box29512_13_gram98_run0_eq : (box29512_13_gram94_right.bind (run row29512Orientation.signs 18 0x7684874061a570826481a651874061a5a651a18461847082647276816481428087408140)) = box29512_13_gram98_run0 := by decide +kernel

private theorem box29512_13_gram98_run : box29512_13_gram94_right.bind (run row29512Orientation.signs 18 0x7684874061a570826481a651874061a5a651a18461847082647276816481428087408140) = box29512_13_gram98_run0 :=
  box29512_13_gram98_run0_eq

private def box29512_13_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram98_run0 0 0 0 8 (192340339864306) false).map Grid.toRows)
private def box29512_13_gram98_left : Option (Grid 12) := box29512_13_gram98_leftRows.map Grid.ofRows
private theorem box29512_13_gram98_left_eq : splitChild? row29512Orientation.signs box29512_13_gram98_run0 0 0 0 8 (192340339864306) false = box29512_13_gram98_left := by decide +kernel

private def box29512_13_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram98_run0 0 0 0 8 (192340339864306) true).map Grid.toRows)
private def box29512_13_gram98_right : Option (Grid 12) := box29512_13_gram98_rightRows.map Grid.ofRows
private theorem box29512_13_gram98_right_eq : splitChild? row29512Orientation.signs box29512_13_gram98_run0 0 0 0 8 (192340339864306) true = box29512_13_gram98_right := by decide +kernel

private def box29512_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram98_left.bind (run row29512Orientation.signs 7 0xa165a68461846472864242808140))).map Grid.toRows)
private def box29512_13_gram99_run0 : Option (Grid 12) := box29512_13_gram99_run0Rows.map Grid.ofRows
private theorem box29512_13_gram99_run0_eq : (box29512_13_gram98_left.bind (run row29512Orientation.signs 7 0xa165a68461846472864242808140)) = box29512_13_gram99_run0 := by decide +kernel

private theorem box29512_13_gram99_run : box29512_13_gram98_left.bind (run row29512Orientation.signs 7 0xa165a68461846472864242808140) = box29512_13_gram99_run0 :=
  box29512_13_gram99_run0_eq

def box29512_13_gram99 : Tree 12 := .close 7 0xa165a68461846472864242808140
private theorem box29512_13_gram99_checked : box29512_13_gram99.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram98_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram99_run (by decide +kernel)

private def box29512_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram98_right.bind (run row29512Orientation.signs 14 0xa651a64161a5a165a684a18461848672647287426481428087408140))).map Grid.toRows)
private def box29512_13_gram100_run0 : Option (Grid 12) := box29512_13_gram100_run0Rows.map Grid.ofRows
private theorem box29512_13_gram100_run0_eq : (box29512_13_gram98_right.bind (run row29512Orientation.signs 14 0xa651a64161a5a165a684a18461848672647287426481428087408140)) = box29512_13_gram100_run0 := by decide +kernel

private theorem box29512_13_gram100_run : box29512_13_gram98_right.bind (run row29512Orientation.signs 14 0xa651a64161a5a165a684a18461848672647287426481428087408140) = box29512_13_gram100_run0 :=
  box29512_13_gram100_run0_eq

def box29512_13_gram100 : Tree 12 := .close 14 0xa651a64161a5a165a684a18461848672647287426481428087408140
private theorem box29512_13_gram100_checked : box29512_13_gram100.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram98_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram100_run (by decide +kernel)

def box29512_13_gram98 : Tree 12 := .split 18 0x7684874061a570826481a651874061a5a651a18461847082647276816481428087408140 0 8 (192340339864306) box29512_13_gram99 box29512_13_gram100
private theorem box29512_13_gram98_checked : box29512_13_gram98.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram94_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram98_run box29512_13_gram98_left_eq box29512_13_gram98_right_eq box29512_13_gram99_checked box29512_13_gram100_checked

def box29512_13_gram94 : Tree 12 := .split 17 0x6432638161a5a685a184a074a13221306320a784a284874242803280834081408130 4 8 (-112656211039788) box29512_13_gram95 box29512_13_gram98
private theorem box29512_13_gram94_checked : box29512_13_gram94.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram93_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram94_run box29512_13_gram94_left_eq box29512_13_gram94_right_eq box29512_13_gram95_checked box29512_13_gram98_checked

private def box29512_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram93_right.bind (run row29512Orientation.signs 19 0x421021303210a098a984a932a132928121309084a28321838791948132808340814081308320))).map Grid.toRows)
private def box29512_13_gram101_run0 : Option (Grid 12) := box29512_13_gram101_run0Rows.map Grid.ofRows
private theorem box29512_13_gram101_run0_eq : (box29512_13_gram93_right.bind (run row29512Orientation.signs 19 0x421021303210a098a984a932a132928121309084a28321838791948132808340814081308320)) = box29512_13_gram101_run0 := by decide +kernel

private theorem box29512_13_gram101_run : box29512_13_gram93_right.bind (run row29512Orientation.signs 19 0x421021303210a098a984a932a132928121309084a28321838791948132808340814081308320) = box29512_13_gram101_run0 :=
  box29512_13_gram101_run0_eq

private def box29512_13_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram101_run0 0 0 4 8 (-112656211039788) false).map Grid.toRows)
private def box29512_13_gram101_left : Option (Grid 12) := box29512_13_gram101_leftRows.map Grid.ofRows
private theorem box29512_13_gram101_left_eq : splitChild? row29512Orientation.signs box29512_13_gram101_run0 0 0 4 8 (-112656211039788) false = box29512_13_gram101_left := by decide +kernel

private def box29512_13_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram101_run0 0 0 4 8 (-112656211039788) true).map Grid.toRows)
private def box29512_13_gram101_right : Option (Grid 12) := box29512_13_gram101_rightRows.map Grid.ofRows
private theorem box29512_13_gram101_right_eq : splitChild? row29512Orientation.signs box29512_13_gram101_run0 0 0 4 8 (-112656211039788) true = box29512_13_gram101_right := by decide +kernel

private def box29512_13_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram101_left.bind (run row29512Orientation.signs 32 0x8210817661a5a165a684a18486726172813280327681648187218140714021303210648761a5a184837421837082a672867261728132803276816481872183407340814071402130321061a5a685a784a284a184a28321837082867280327681423187214280a7408340814071402130321061a5a384a184a0842183814370828742803242803280874083408140))).map Grid.toRows)
private def box29512_13_gram102_run0 : Option (Grid 12) := box29512_13_gram102_run0Rows.map Grid.ofRows
private theorem box29512_13_gram102_run0_eq : (box29512_13_gram101_left.bind (run row29512Orientation.signs 32 0x8210817661a5a165a684a18486726172813280327681648187218140714021303210648761a5a184837421837082a672867261728132803276816481872183407340814071402130321061a5a685a784a284a184a28321837082867280327681423187214280a7408340814071402130321061a5a384a184a0842183814370828742803242803280874083408140)) = box29512_13_gram102_run0 := by decide +kernel

private def box29512_13_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram102_run0.bind (run row29512Orientation.signs 32 0x8210817661a5a165a684a18486726172813280327681648187218140714021303210648761a5a184837421837082a672867261728132803276816481872183407340814071402130321061a5a685))).map Grid.toRows)
private def box29512_13_gram102_run32 : Option (Grid 12) := box29512_13_gram102_run32Rows.map Grid.ofRows
private theorem box29512_13_gram102_run32_eq : (box29512_13_gram102_run0.bind (run row29512Orientation.signs 32 0x8210817661a5a165a684a18486726172813280327681648187218140714021303210648761a5a184837421837082a672867261728132803276816481872183407340814071402130321061a5a685)) = box29512_13_gram102_run32 := by decide +kernel

private def box29512_13_gram102_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram102_run32.bind (run row29512Orientation.signs 7 0x8210817661a5a165a684a1848672))).map Grid.toRows)
private def box29512_13_gram102_run64 : Option (Grid 12) := box29512_13_gram102_run64Rows.map Grid.ofRows
private theorem box29512_13_gram102_run64_eq : (box29512_13_gram102_run32.bind (run row29512Orientation.signs 7 0x8210817661a5a165a684a1848672)) = box29512_13_gram102_run64 := by decide +kernel

private theorem box29512_13_gram102_run : box29512_13_gram101_left.bind (run row29512Orientation.signs 71 0x8210817661a5a165a684a18486726172813280327681648187218140714021303210648761a5a184837421837082a672867261728132803276816481872183407340814071402130321061a5a685a784a284a184a28321837082867280327681423187214280a7408340814071402130321061a5a384a184a0842183814370828742803242803280874083408140) = box29512_13_gram102_run64 :=
  run_from_eq row29512Orientation.signs 32 39 0x8210817661a5a165a684a18486726172813280327681648187218140714021303210648761a5a184837421837082a672867261728132803276816481872183407340814071402130321061a5a685a784a284a184a28321837082867280327681423187214280a7408340814071402130321061a5a384a184a0842183814370828742803242803280874083408140 box29512_13_gram102_run0_eq (run_from_eq row29512Orientation.signs 32 7 0x8210817661a5a165a684a18486726172813280327681648187218140714021303210648761a5a184837421837082a672867261728132803276816481872183407340814071402130321061a5a685 box29512_13_gram102_run32_eq (box29512_13_gram102_run64_eq))

def box29512_13_gram102 : Tree 12 := .close 71 0x8210817661a5a165a684a18486726172813280327681648187218140714021303210648761a5a184837421837082a672867261728132803276816481872183407340814071402130321061a5a685a784a284a184a28321837082867280327681423187214280a7408340814071402130321061a5a384a184a0842183814370828742803242803280874083408140
private theorem box29512_13_gram102_checked : box29512_13_gram102.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram101_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram102_run (by decide +kernel)

private def box29512_13_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram101_right.bind (run row29512Orientation.signs 20 0x7082a651872171407082617276818721714021303210708287402130321061a5a184218387218140))).map Grid.toRows)
private def box29512_13_gram103_run0 : Option (Grid 12) := box29512_13_gram103_run0Rows.map Grid.ofRows
private theorem box29512_13_gram103_run0_eq : (box29512_13_gram101_right.bind (run row29512Orientation.signs 20 0x7082a651872171407082617276818721714021303210708287402130321061a5a184218387218140)) = box29512_13_gram103_run0 := by decide +kernel

private theorem box29512_13_gram103_run : box29512_13_gram101_right.bind (run row29512Orientation.signs 20 0x7082a651872171407082617276818721714021303210708287402130321061a5a184218387218140) = box29512_13_gram103_run0 :=
  box29512_13_gram103_run0_eq

private def box29512_13_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram103_run0 0 0 0 8 (203420103845150) false).map Grid.toRows)
private def box29512_13_gram103_left : Option (Grid 12) := box29512_13_gram103_leftRows.map Grid.ofRows
private theorem box29512_13_gram103_left_eq : splitChild? row29512Orientation.signs box29512_13_gram103_run0 0 0 0 8 (203420103845150) false = box29512_13_gram103_left := by decide +kernel

private def box29512_13_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram103_run0 0 0 0 8 (203420103845150) true).map Grid.toRows)
private def box29512_13_gram103_right : Option (Grid 12) := box29512_13_gram103_rightRows.map Grid.ofRows
private theorem box29512_13_gram103_right_eq : splitChild? row29512Orientation.signs box29512_13_gram103_run0 0 0 0 8 (203420103845150) true = box29512_13_gram103_right := by decide +kernel

private def box29512_13_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram103_left.bind (run row29512Orientation.signs 30 0x7041718661a5a1657684a6728672617276816481a6518721a7407140213061a5a284a1846184a0842183708286726472768142803280874083408140))).map Grid.toRows)
private def box29512_13_gram104_run0 : Option (Grid 12) := box29512_13_gram104_run0Rows.map Grid.ofRows
private theorem box29512_13_gram104_run0_eq : (box29512_13_gram103_left.bind (run row29512Orientation.signs 30 0x7041718661a5a1657684a6728672617276816481a6518721a7407140213061a5a284a1846184a0842183708286726472768142803280874083408140)) = box29512_13_gram104_run0 := by decide +kernel

private theorem box29512_13_gram104_run : box29512_13_gram103_left.bind (run row29512Orientation.signs 30 0x7041718661a5a1657684a6728672617276816481a6518721a7407140213061a5a284a1846184a0842183708286726472768142803280874083408140) = box29512_13_gram104_run0 :=
  box29512_13_gram104_run0_eq

def box29512_13_gram104 : Tree 12 := .close 30 0x7041718661a5a1657684a6728672617276816481a6518721a7407140213061a5a284a1846184a0842183708286726472768142803280874083408140
private theorem box29512_13_gram104_checked : box29512_13_gram104.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram103_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram104_run (by decide +kernel)

private def box29512_13_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram103_right.bind (run row29512Orientation.signs 18 0xa165a672617271402130a784a284a1844283218381437082428032808740834081408320))).map Grid.toRows)
private def box29512_13_gram105_run0 : Option (Grid 12) := box29512_13_gram105_run0Rows.map Grid.ofRows
private theorem box29512_13_gram105_run0_eq : (box29512_13_gram103_right.bind (run row29512Orientation.signs 18 0xa165a672617271402130a784a284a1844283218381437082428032808740834081408320)) = box29512_13_gram105_run0 := by decide +kernel

private theorem box29512_13_gram105_run : box29512_13_gram103_right.bind (run row29512Orientation.signs 18 0xa165a672617271402130a784a284a1844283218381437082428032808740834081408320) = box29512_13_gram105_run0 :=
  box29512_13_gram105_run0_eq

def box29512_13_gram105 : Tree 12 := .close 18 0xa165a672617271402130a784a284a1844283218381437082428032808740834081408320
private theorem box29512_13_gram105_checked : box29512_13_gram105.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram103_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram105_run (by decide +kernel)

def box29512_13_gram103 : Tree 12 := .split 20 0x7082a651872171407082617276818721714021303210708287402130321061a5a184218387218140 0 8 (203420103845150) box29512_13_gram104 box29512_13_gram105
private theorem box29512_13_gram103_checked : box29512_13_gram103.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram101_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram103_run box29512_13_gram103_left_eq box29512_13_gram103_right_eq box29512_13_gram104_checked box29512_13_gram105_checked

def box29512_13_gram101 : Tree 12 := .split 19 0x421021303210a098a984a932a132928121309084a28321838791948132808340814081308320 4 8 (-112656211039788) box29512_13_gram102 box29512_13_gram103
private theorem box29512_13_gram101_checked : box29512_13_gram101.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram93_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram101_run box29512_13_gram101_left_eq box29512_13_gram101_right_eq box29512_13_gram102_checked box29512_13_gram103_checked

def box29512_13_gram93 : Tree 12 := .split 1 0xa284 0 8 (197880221854728) box29512_13_gram94 box29512_13_gram101
private theorem box29512_13_gram93_checked : box29512_13_gram93.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram92_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram93_run box29512_13_gram93_left_eq box29512_13_gram93_right_eq box29512_13_gram94_checked box29512_13_gram101_checked

private theorem box29512_13_gram106_run : box29512_13_gram92_right.bind (run row29512Orientation.signs 0 0x0) = box29512_13_gram92_right :=
  run_from_zero row29512Orientation.signs 0 box29512_13_gram92_right

private def box29512_13_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram92_right 0 0 0 8 (197880221854728) false).map Grid.toRows)
private def box29512_13_gram106_left : Option (Grid 12) := box29512_13_gram106_leftRows.map Grid.ofRows
private theorem box29512_13_gram106_left_eq : splitChild? row29512Orientation.signs box29512_13_gram92_right 0 0 0 8 (197880221854728) false = box29512_13_gram106_left := by decide +kernel

private def box29512_13_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram92_right 0 0 0 8 (197880221854728) true).map Grid.toRows)
private def box29512_13_gram106_right : Option (Grid 12) := box29512_13_gram106_rightRows.map Grid.ofRows
private theorem box29512_13_gram106_right_eq : splitChild? row29512Orientation.signs box29512_13_gram92_right 0 0 0 8 (197880221854728) true = box29512_13_gram106_right := by decide +kernel

private def box29512_13_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram106_left.bind (run row29512Orientation.signs 14 0x6432638161a5a685a184a13221306320a28442803280834081408130))).map Grid.toRows)
private def box29512_13_gram107_run0 : Option (Grid 12) := box29512_13_gram107_run0Rows.map Grid.ofRows
private theorem box29512_13_gram107_run0_eq : (box29512_13_gram106_left.bind (run row29512Orientation.signs 14 0x6432638161a5a685a184a13221306320a28442803280834081408130)) = box29512_13_gram107_run0 := by decide +kernel

private theorem box29512_13_gram107_run : box29512_13_gram106_left.bind (run row29512Orientation.signs 14 0x6432638161a5a685a184a13221306320a28442803280834081408130) = box29512_13_gram107_run0 :=
  box29512_13_gram107_run0_eq

private def box29512_13_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram107_run0 0 0 4 8 (-101326355181460) false).map Grid.toRows)
private def box29512_13_gram107_left : Option (Grid 12) := box29512_13_gram107_leftRows.map Grid.ofRows
private theorem box29512_13_gram107_left_eq : splitChild? row29512Orientation.signs box29512_13_gram107_run0 0 0 4 8 (-101326355181460) false = box29512_13_gram107_left := by decide +kernel

private def box29512_13_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram107_run0 0 0 4 8 (-101326355181460) true).map Grid.toRows)
private def box29512_13_gram107_right : Option (Grid 12) := box29512_13_gram107_rightRows.map Grid.ofRows
private theorem box29512_13_gram107_right_eq : splitChild? row29512Orientation.signs box29512_13_gram107_run0 0 0 4 8 (-101326355181460) true = box29512_13_gram107_right := by decide +kernel

private def box29512_13_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram107_left.bind (run row29512Orientation.signs 11 0x61a57684a651a1846184647276816481428087408140))).map Grid.toRows)
private def box29512_13_gram108_run0 : Option (Grid 12) := box29512_13_gram108_run0Rows.map Grid.ofRows
private theorem box29512_13_gram108_run0_eq : (box29512_13_gram107_left.bind (run row29512Orientation.signs 11 0x61a57684a651a1846184647276816481428087408140)) = box29512_13_gram108_run0 := by decide +kernel

private theorem box29512_13_gram108_run : box29512_13_gram107_left.bind (run row29512Orientation.signs 11 0x61a57684a651a1846184647276816481428087408140) = box29512_13_gram108_run0 :=
  box29512_13_gram108_run0_eq

private def box29512_13_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram108_run0 0 0 0 8 (192340339864306) false).map Grid.toRows)
private def box29512_13_gram108_left : Option (Grid 12) := box29512_13_gram108_leftRows.map Grid.ofRows
private theorem box29512_13_gram108_left_eq : splitChild? row29512Orientation.signs box29512_13_gram108_run0 0 0 0 8 (192340339864306) false = box29512_13_gram108_left := by decide +kernel

private def box29512_13_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram108_run0 0 0 0 8 (192340339864306) true).map Grid.toRows)
private def box29512_13_gram108_right : Option (Grid 12) := box29512_13_gram108_rightRows.map Grid.ofRows
private theorem box29512_13_gram108_right_eq : splitChild? row29512Orientation.signs box29512_13_gram108_run0 0 0 0 8 (192340339864306) true = box29512_13_gram108_right := by decide +kernel

private def box29512_13_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram108_left.bind (run row29512Orientation.signs 7 0xa165a68461846472864264814280))).map Grid.toRows)
private def box29512_13_gram109_run0 : Option (Grid 12) := box29512_13_gram109_run0Rows.map Grid.ofRows
private theorem box29512_13_gram109_run0_eq : (box29512_13_gram108_left.bind (run row29512Orientation.signs 7 0xa165a68461846472864264814280)) = box29512_13_gram109_run0 := by decide +kernel

private theorem box29512_13_gram109_run : box29512_13_gram108_left.bind (run row29512Orientation.signs 7 0xa165a68461846472864264814280) = box29512_13_gram109_run0 :=
  box29512_13_gram109_run0_eq

def box29512_13_gram109 : Tree 12 := .close 7 0xa165a68461846472864264814280
private theorem box29512_13_gram109_checked : box29512_13_gram109.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram108_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram109_run (by decide +kernel)

private def box29512_13_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram108_right.bind (run row29512Orientation.signs 15 0x41a8817661a5a165a6847684718461846472874286426481428087408140))).map Grid.toRows)
private def box29512_13_gram110_run0 : Option (Grid 12) := box29512_13_gram110_run0Rows.map Grid.ofRows
private theorem box29512_13_gram110_run0_eq : (box29512_13_gram108_right.bind (run row29512Orientation.signs 15 0x41a8817661a5a165a6847684718461846472874286426481428087408140)) = box29512_13_gram110_run0 := by decide +kernel

private theorem box29512_13_gram110_run : box29512_13_gram108_right.bind (run row29512Orientation.signs 15 0x41a8817661a5a165a6847684718461846472874286426481428087408140) = box29512_13_gram110_run0 :=
  box29512_13_gram110_run0_eq

def box29512_13_gram110 : Tree 12 := .close 15 0x41a8817661a5a165a6847684718461846472874286426481428087408140
private theorem box29512_13_gram110_checked : box29512_13_gram110.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram108_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram110_run (by decide +kernel)

def box29512_13_gram108 : Tree 12 := .split 11 0x61a57684a651a1846184647276816481428087408140 0 8 (192340339864306) box29512_13_gram109 box29512_13_gram110
private theorem box29512_13_gram108_checked : box29512_13_gram108.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram107_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram108_run box29512_13_gram108_left_eq box29512_13_gram108_right_eq box29512_13_gram109_checked box29512_13_gram110_checked

private def box29512_13_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram107_right.bind (run row29512Orientation.signs 13 0x768461a56481a65161a5a651a184618464727681648142808140))).map Grid.toRows)
private def box29512_13_gram111_run0 : Option (Grid 12) := box29512_13_gram111_run0Rows.map Grid.ofRows
private theorem box29512_13_gram111_run0_eq : (box29512_13_gram107_right.bind (run row29512Orientation.signs 13 0x768461a56481a65161a5a651a184618464727681648142808140)) = box29512_13_gram111_run0 := by decide +kernel

private theorem box29512_13_gram111_run : box29512_13_gram107_right.bind (run row29512Orientation.signs 13 0x768461a56481a65161a5a651a184618464727681648142808140) = box29512_13_gram111_run0 :=
  box29512_13_gram111_run0_eq

private def box29512_13_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram111_run0 0 0 0 8 (192340339864306) false).map Grid.toRows)
private def box29512_13_gram111_left : Option (Grid 12) := box29512_13_gram111_leftRows.map Grid.ofRows
private theorem box29512_13_gram111_left_eq : splitChild? row29512Orientation.signs box29512_13_gram111_run0 0 0 0 8 (192340339864306) false = box29512_13_gram111_left := by decide +kernel

private def box29512_13_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram111_run0 0 0 0 8 (192340339864306) true).map Grid.toRows)
private def box29512_13_gram111_right : Option (Grid 12) := box29512_13_gram111_rightRows.map Grid.ofRows
private theorem box29512_13_gram111_right_eq : splitChild? row29512Orientation.signs box29512_13_gram111_run0 0 0 0 8 (192340339864306) true = box29512_13_gram111_right := by decide +kernel

private def box29512_13_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram111_left.bind (run row29512Orientation.signs 6 0xa165a6846184647286424280))).map Grid.toRows)
private def box29512_13_gram112_run0 : Option (Grid 12) := box29512_13_gram112_run0Rows.map Grid.ofRows
private theorem box29512_13_gram112_run0_eq : (box29512_13_gram111_left.bind (run row29512Orientation.signs 6 0xa165a6846184647286424280)) = box29512_13_gram112_run0 := by decide +kernel

private theorem box29512_13_gram112_run : box29512_13_gram111_left.bind (run row29512Orientation.signs 6 0xa165a6846184647286424280) = box29512_13_gram112_run0 :=
  box29512_13_gram112_run0_eq

def box29512_13_gram112 : Tree 12 := .close 6 0xa165a6846184647286424280
private theorem box29512_13_gram112_checked : box29512_13_gram112.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram111_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram112_run (by decide +kernel)

private def box29512_13_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram111_right.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140))).map Grid.toRows)
private def box29512_13_gram113_run0 : Option (Grid 12) := box29512_13_gram113_run0Rows.map Grid.ofRows
private theorem box29512_13_gram113_run0_eq : (box29512_13_gram111_right.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140)) = box29512_13_gram113_run0 := by decide +kernel

private theorem box29512_13_gram113_run : box29512_13_gram111_right.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140) = box29512_13_gram113_run0 :=
  box29512_13_gram113_run0_eq

def box29512_13_gram113 : Tree 12 := .close 9 0xa165a684a184618464728642648142808140
private theorem box29512_13_gram113_checked : box29512_13_gram113.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram111_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram113_run (by decide +kernel)

def box29512_13_gram111 : Tree 12 := .split 13 0x768461a56481a65161a5a651a184618464727681648142808140 0 8 (192340339864306) box29512_13_gram112 box29512_13_gram113
private theorem box29512_13_gram111_checked : box29512_13_gram111.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram107_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram111_run box29512_13_gram111_left_eq box29512_13_gram111_right_eq box29512_13_gram112_checked box29512_13_gram113_checked

def box29512_13_gram107 : Tree 12 := .split 14 0x6432638161a5a685a184a13221306320a28442803280834081408130 4 8 (-101326355181460) box29512_13_gram108 box29512_13_gram111
private theorem box29512_13_gram107_checked : box29512_13_gram107.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram106_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram107_run box29512_13_gram107_left_eq box29512_13_gram107_right_eq box29512_13_gram108_checked box29512_13_gram111_checked

private def box29512_13_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram106_right.bind (run row29512Orientation.signs 15 0x64326381a03161a5a184a13221306320a284879142803280834081408130))).map Grid.toRows)
private def box29512_13_gram114_run0 : Option (Grid 12) := box29512_13_gram114_run0Rows.map Grid.ofRows
private theorem box29512_13_gram114_run0_eq : (box29512_13_gram106_right.bind (run row29512Orientation.signs 15 0x64326381a03161a5a184a13221306320a284879142803280834081408130)) = box29512_13_gram114_run0 := by decide +kernel

private theorem box29512_13_gram114_run : box29512_13_gram106_right.bind (run row29512Orientation.signs 15 0x64326381a03161a5a184a13221306320a284879142803280834081408130) = box29512_13_gram114_run0 :=
  box29512_13_gram114_run0_eq

private def box29512_13_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram114_run0 0 0 4 8 (-101326355181460) false).map Grid.toRows)
private def box29512_13_gram114_left : Option (Grid 12) := box29512_13_gram114_leftRows.map Grid.ofRows
private theorem box29512_13_gram114_left_eq : splitChild? row29512Orientation.signs box29512_13_gram114_run0 0 0 4 8 (-101326355181460) false = box29512_13_gram114_left := by decide +kernel

private def box29512_13_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram114_run0 0 0 4 8 (-101326355181460) true).map Grid.toRows)
private def box29512_13_gram114_right : Option (Grid 12) := box29512_13_gram114_rightRows.map Grid.ofRows
private theorem box29512_13_gram114_right_eq : splitChild? row29512Orientation.signs box29512_13_gram114_run0 0 0 4 8 (-101326355181460) true = box29512_13_gram114_right := by decide +kernel

private def box29512_13_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram114_left.bind (run row29512Orientation.signs 2 0x61a5a685))).map Grid.toRows)
private def box29512_13_gram115_run0 : Option (Grid 12) := box29512_13_gram115_run0Rows.map Grid.ofRows
private theorem box29512_13_gram115_run0_eq : (box29512_13_gram114_left.bind (run row29512Orientation.signs 2 0x61a5a685)) = box29512_13_gram115_run0 := by decide +kernel

private theorem box29512_13_gram115_run : box29512_13_gram114_left.bind (run row29512Orientation.signs 2 0x61a5a685) = box29512_13_gram115_run0 :=
  box29512_13_gram115_run0_eq

private def box29512_13_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram115_run0 0 0 0 8 (203420103845150) false).map Grid.toRows)
private def box29512_13_gram115_left : Option (Grid 12) := box29512_13_gram115_leftRows.map Grid.ofRows
private theorem box29512_13_gram115_left_eq : splitChild? row29512Orientation.signs box29512_13_gram115_run0 0 0 0 8 (203420103845150) false = box29512_13_gram115_left := by decide +kernel

private def box29512_13_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram115_run0 0 0 0 8 (203420103845150) true).map Grid.toRows)
private def box29512_13_gram115_right : Option (Grid 12) := box29512_13_gram115_rightRows.map Grid.ofRows
private theorem box29512_13_gram115_right_eq : splitChild? row29512Orientation.signs box29512_13_gram115_run0 0 0 0 8 (203420103845150) true = box29512_13_gram115_right := by decide +kernel

private def box29512_13_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram115_left.bind (run row29512Orientation.signs 32 0x6074708276816481867187616041602161a5a165768461846084a6726481a651a740714061a5a284a1846184a084218370826472874276814280874083408140))).map Grid.toRows)
private def box29512_13_gram116_run0 : Option (Grid 12) := box29512_13_gram116_run0Rows.map Grid.ofRows
private theorem box29512_13_gram116_run0_eq : (box29512_13_gram115_left.bind (run row29512Orientation.signs 32 0x6074708276816481867187616041602161a5a165768461846084a6726481a651a740714061a5a284a1846184a084218370826472874276814280874083408140)) = box29512_13_gram116_run0 := by decide +kernel

private theorem box29512_13_gram116_run : box29512_13_gram115_left.bind (run row29512Orientation.signs 32 0x6074708276816481867187616041602161a5a165768461846084a6726481a651a740714061a5a284a1846184a084218370826472874276814280874083408140) = box29512_13_gram116_run0 :=
  box29512_13_gram116_run0_eq

def box29512_13_gram116 : Tree 12 := .close 32 0x6074708276816481867187616041602161a5a165768461846084a6726481a651a740714061a5a284a1846184a084218370826472874276814280874083408140
private theorem box29512_13_gram116_checked : box29512_13_gram116.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram115_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram116_run (by decide +kernel)

private def box29512_13_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram115_right.bind (run row29512Orientation.signs 32 0x706170416041714076b996b7648797b6718661a5a165a68476846084708286726172968176816481872197407140648761a57082a6728672617276818721a74071409430213061a5a284a184a084918321839083708264728742428032808740834081408320))).map Grid.toRows)
private def box29512_13_gram117_run0 : Option (Grid 12) := box29512_13_gram117_run0Rows.map Grid.ofRows
private theorem box29512_13_gram117_run0_eq : (box29512_13_gram115_right.bind (run row29512Orientation.signs 32 0x706170416041714076b996b7648797b6718661a5a165a68476846084708286726172968176816481872197407140648761a57082a6728672617276818721a74071409430213061a5a284a184a084918321839083708264728742428032808740834081408320)) = box29512_13_gram117_run0 := by decide +kernel

private def box29512_13_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram117_run0.bind (run row29512Orientation.signs 19 0x706170416041714076b996b7648797b6718661a5a165a6847684608470828672617296817681))).map Grid.toRows)
private def box29512_13_gram117_run32 : Option (Grid 12) := box29512_13_gram117_run32Rows.map Grid.ofRows
private theorem box29512_13_gram117_run32_eq : (box29512_13_gram117_run0.bind (run row29512Orientation.signs 19 0x706170416041714076b996b7648797b6718661a5a165a6847684608470828672617296817681)) = box29512_13_gram117_run32 := by decide +kernel

private theorem box29512_13_gram117_run : box29512_13_gram115_right.bind (run row29512Orientation.signs 51 0x706170416041714076b996b7648797b6718661a5a165a68476846084708286726172968176816481872197407140648761a57082a6728672617276818721a74071409430213061a5a284a184a084918321839083708264728742428032808740834081408320) = box29512_13_gram117_run32 :=
  run_from_eq row29512Orientation.signs 32 19 0x706170416041714076b996b7648797b6718661a5a165a68476846084708286726172968176816481872197407140648761a57082a6728672617276818721a74071409430213061a5a284a184a084918321839083708264728742428032808740834081408320 box29512_13_gram117_run0_eq (box29512_13_gram117_run32_eq)

def box29512_13_gram117 : Tree 12 := .close 51 0x706170416041714076b996b7648797b6718661a5a165a68476846084708286726172968176816481872197407140648761a57082a6728672617276818721a74071409430213061a5a284a184a084918321839083708264728742428032808740834081408320
private theorem box29512_13_gram117_checked : box29512_13_gram117.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram115_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram117_run (by decide +kernel)

def box29512_13_gram115 : Tree 12 := .split 2 0x61a5a685 0 8 (203420103845150) box29512_13_gram116 box29512_13_gram117
private theorem box29512_13_gram115_checked : box29512_13_gram115.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram114_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram115_run box29512_13_gram115_left_eq box29512_13_gram115_right_eq box29512_13_gram116_checked box29512_13_gram117_checked

private def box29512_13_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram114_right.bind (run row29512Orientation.signs 7 0x61a5a685a1846472768142808140))).map Grid.toRows)
private def box29512_13_gram118_run0 : Option (Grid 12) := box29512_13_gram118_run0Rows.map Grid.ofRows
private theorem box29512_13_gram118_run0_eq : (box29512_13_gram114_right.bind (run row29512Orientation.signs 7 0x61a5a685a1846472768142808140)) = box29512_13_gram118_run0 := by decide +kernel

private theorem box29512_13_gram118_run : box29512_13_gram114_right.bind (run row29512Orientation.signs 7 0x61a5a685a1846472768142808140) = box29512_13_gram118_run0 :=
  box29512_13_gram118_run0_eq

private def box29512_13_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram118_run0 0 0 0 8 (203420103845150) false).map Grid.toRows)
private def box29512_13_gram118_left : Option (Grid 12) := box29512_13_gram118_leftRows.map Grid.ofRows
private theorem box29512_13_gram118_left_eq : splitChild? row29512Orientation.signs box29512_13_gram118_run0 0 0 0 8 (203420103845150) false = box29512_13_gram118_left := by decide +kernel

private def box29512_13_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram118_run0 0 0 0 8 (203420103845150) true).map Grid.toRows)
private def box29512_13_gram118_right : Option (Grid 12) := box29512_13_gram118_rightRows.map Grid.ofRows
private theorem box29512_13_gram118_right_eq : splitChild? row29512Orientation.signs box29512_13_gram118_run0 0 0 0 8 (203420103845150) true = box29512_13_gram118_right := by decide +kernel

private def box29512_13_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram118_left.bind (run row29512Orientation.signs 26 0x7041718661a5a165a684768486426481a65161a5a68486426481a65161a5a684a184618464728742864276816481428087408140))).map Grid.toRows)
private def box29512_13_gram119_run0 : Option (Grid 12) := box29512_13_gram119_run0Rows.map Grid.ofRows
private theorem box29512_13_gram119_run0_eq : (box29512_13_gram118_left.bind (run row29512Orientation.signs 26 0x7041718661a5a165a684768486426481a65161a5a68486426481a65161a5a684a184618464728742864276816481428087408140)) = box29512_13_gram119_run0 := by decide +kernel

private theorem box29512_13_gram119_run : box29512_13_gram118_left.bind (run row29512Orientation.signs 26 0x7041718661a5a165a684768486426481a65161a5a68486426481a65161a5a684a184618464728742864276816481428087408140) = box29512_13_gram119_run0 :=
  box29512_13_gram119_run0_eq

def box29512_13_gram119 : Tree 12 := .close 26 0x7041718661a5a165a684768486426481a65161a5a68486426481a65161a5a684a184618464728742864276816481428087408140
private theorem box29512_13_gram119_checked : box29512_13_gram119.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram118_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram119_run (by decide +kernel)

private def box29512_13_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram118_right.bind (run row29512Orientation.signs 5 0x76846481618464724280))).map Grid.toRows)
private def box29512_13_gram120_run0 : Option (Grid 12) := box29512_13_gram120_run0Rows.map Grid.ofRows
private theorem box29512_13_gram120_run0_eq : (box29512_13_gram118_right.bind (run row29512Orientation.signs 5 0x76846481618464724280)) = box29512_13_gram120_run0 := by decide +kernel

private theorem box29512_13_gram120_run : box29512_13_gram118_right.bind (run row29512Orientation.signs 5 0x76846481618464724280) = box29512_13_gram120_run0 :=
  box29512_13_gram120_run0_eq

private def box29512_13_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram120_run0 0 0 4 8 (-98493891216878) false).map Grid.toRows)
private def box29512_13_gram120_left : Option (Grid 12) := box29512_13_gram120_leftRows.map Grid.ofRows
private theorem box29512_13_gram120_left_eq : splitChild? row29512Orientation.signs box29512_13_gram120_run0 0 0 4 8 (-98493891216878) false = box29512_13_gram120_left := by decide +kernel

private def box29512_13_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram120_run0 0 0 4 8 (-98493891216878) true).map Grid.toRows)
private def box29512_13_gram120_right : Option (Grid 12) := box29512_13_gram120_rightRows.map Grid.ofRows
private theorem box29512_13_gram120_right_eq : splitChild? row29512Orientation.signs box29512_13_gram120_run0 0 0 4 8 (-98493891216878) true = box29512_13_gram120_right := by decide +kernel

private def box29512_13_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram120_left.bind (run row29512Orientation.signs 13 0xa165a68461848642648161a5a684a18464728642648142808140))).map Grid.toRows)
private def box29512_13_gram121_run0 : Option (Grid 12) := box29512_13_gram121_run0Rows.map Grid.ofRows
private theorem box29512_13_gram121_run0_eq : (box29512_13_gram120_left.bind (run row29512Orientation.signs 13 0xa165a68461848642648161a5a684a18464728642648142808140)) = box29512_13_gram121_run0 := by decide +kernel

private theorem box29512_13_gram121_run : box29512_13_gram120_left.bind (run row29512Orientation.signs 13 0xa165a68461848642648161a5a684a18464728642648142808140) = box29512_13_gram121_run0 :=
  box29512_13_gram121_run0_eq

def box29512_13_gram121 : Tree 12 := .close 13 0xa165a68461848642648161a5a684a18464728642648142808140
private theorem box29512_13_gram121_checked : box29512_13_gram121.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram120_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram121_run (by decide +kernel)

private def box29512_13_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram120_right.bind (run row29512Orientation.signs 13 0xa165a68461848642648161a5a684a18464728642648142808140))).map Grid.toRows)
private def box29512_13_gram122_run0 : Option (Grid 12) := box29512_13_gram122_run0Rows.map Grid.ofRows
private theorem box29512_13_gram122_run0_eq : (box29512_13_gram120_right.bind (run row29512Orientation.signs 13 0xa165a68461848642648161a5a684a18464728642648142808140)) = box29512_13_gram122_run0 := by decide +kernel

private theorem box29512_13_gram122_run : box29512_13_gram120_right.bind (run row29512Orientation.signs 13 0xa165a68461848642648161a5a684a18464728642648142808140) = box29512_13_gram122_run0 :=
  box29512_13_gram122_run0_eq

def box29512_13_gram122 : Tree 12 := .close 13 0xa165a68461848642648161a5a684a18464728642648142808140
private theorem box29512_13_gram122_checked : box29512_13_gram122.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram120_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram122_run (by decide +kernel)

def box29512_13_gram120 : Tree 12 := .split 5 0x76846481618464724280 4 8 (-98493891216878) box29512_13_gram121 box29512_13_gram122
private theorem box29512_13_gram120_checked : box29512_13_gram120.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram118_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram120_run box29512_13_gram120_left_eq box29512_13_gram120_right_eq box29512_13_gram121_checked box29512_13_gram122_checked

def box29512_13_gram118 : Tree 12 := .split 7 0x61a5a685a1846472768142808140 0 8 (203420103845150) box29512_13_gram119 box29512_13_gram120
private theorem box29512_13_gram118_checked : box29512_13_gram118.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram114_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram118_run box29512_13_gram118_left_eq box29512_13_gram118_right_eq box29512_13_gram119_checked box29512_13_gram120_checked

def box29512_13_gram114 : Tree 12 := .split 15 0x64326381a03161a5a184a13221306320a284879142803280834081408130 4 8 (-101326355181460) box29512_13_gram115 box29512_13_gram118
private theorem box29512_13_gram114_checked : box29512_13_gram114.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram106_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram114_run box29512_13_gram114_left_eq box29512_13_gram114_right_eq box29512_13_gram115_checked box29512_13_gram118_checked

def box29512_13_gram106 : Tree 12 := .split 0 0x0 0 8 (197880221854728) box29512_13_gram107 box29512_13_gram114
private theorem box29512_13_gram106_checked : box29512_13_gram106.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram92_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram106_run box29512_13_gram106_left_eq box29512_13_gram106_right_eq box29512_13_gram107_checked box29512_13_gram114_checked

def box29512_13_gram92 : Tree 12 := .split 1 0x8320 4 8 (-106991283110624) box29512_13_gram93 box29512_13_gram106
private theorem box29512_13_gram92_checked : box29512_13_gram92.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram68_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram92_run box29512_13_gram92_left_eq box29512_13_gram92_right_eq box29512_13_gram93_checked box29512_13_gram106_checked

def box29512_13_gram68 : Tree 12 := .split 0 0x0 0 8 (186800457873884) box29512_13_gram69 box29512_13_gram92
theorem box29512_13_gram68_checked : box29512_13_gram68.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram67_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram68_run box29512_13_gram68_left_eq box29512_13_gram68_right_eq box29512_13_gram69_checked box29512_13_gram92_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
