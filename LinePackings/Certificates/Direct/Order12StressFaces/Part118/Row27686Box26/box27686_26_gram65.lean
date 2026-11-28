module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_26_gram65_run : box27686_26_gram33_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram33_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram33_right

private def box27686_26_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram33_right 0 0 1 10 (72955536047272) false).map Grid.toRows)
private def box27686_26_gram65_left : Option (Grid 12) := box27686_26_gram65_leftRows.map Grid.ofRows
private theorem box27686_26_gram65_left_eq : splitChild? row27686Orientation.signs box27686_26_gram33_right 0 0 1 10 (72955536047272) false = box27686_26_gram65_left := by decide +kernel

private def box27686_26_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram33_right 0 0 1 10 (72955536047272) true).map Grid.toRows)
private def box27686_26_gram65_right : Option (Grid 12) := box27686_26_gram65_rightRows.map Grid.ofRows
private theorem box27686_26_gram65_right_eq : splitChild? row27686Orientation.signs box27686_26_gram33_right 0 0 1 10 (72955536047272) true = box27686_26_gram65_right := by decide +kernel

private theorem box27686_26_gram66_run : box27686_26_gram65_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram65_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram65_left

private def box27686_26_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram65_left 0 0 1 7 (-160859968683999) false).map Grid.toRows)
private def box27686_26_gram66_left : Option (Grid 12) := box27686_26_gram66_leftRows.map Grid.ofRows
private theorem box27686_26_gram66_left_eq : splitChild? row27686Orientation.signs box27686_26_gram65_left 0 0 1 7 (-160859968683999) false = box27686_26_gram66_left := by decide +kernel

private def box27686_26_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram65_left 0 0 1 7 (-160859968683999) true).map Grid.toRows)
private def box27686_26_gram66_right : Option (Grid 12) := box27686_26_gram66_rightRows.map Grid.ofRows
private theorem box27686_26_gram66_right_eq : splitChild? row27686Orientation.signs box27686_26_gram65_left 0 0 1 7 (-160859968683999) true = box27686_26_gram66_right := by decide +kernel

private def box27686_26_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram66_left.bind (run row27686Orientation.signs 10 0xa15252a1a271a25171302130321021a732717031))).map Grid.toRows)
private def box27686_26_gram67_run0 : Option (Grid 12) := box27686_26_gram67_run0Rows.map Grid.ofRows
private theorem box27686_26_gram67_run0_eq : (box27686_26_gram66_left.bind (run row27686Orientation.signs 10 0xa15252a1a271a25171302130321021a732717031)) = box27686_26_gram67_run0 := by decide +kernel

private theorem box27686_26_gram67_run : box27686_26_gram66_left.bind (run row27686Orientation.signs 10 0xa15252a1a271a25171302130321021a732717031) = box27686_26_gram67_run0 :=
  box27686_26_gram67_run0_eq

def box27686_26_gram67 : Tree 12 := .close 10 0xa15252a1a271a25171302130321021a732717031
private theorem box27686_26_gram67_checked : box27686_26_gram67.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram66_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram67_run (by decide +kernel)

private theorem box27686_26_gram68_run : box27686_26_gram66_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram66_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram66_right

private def box27686_26_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram66_right 0 0 3 7 (-3476440849032) false).map Grid.toRows)
private def box27686_26_gram68_left : Option (Grid 12) := box27686_26_gram68_leftRows.map Grid.ofRows
private theorem box27686_26_gram68_left_eq : splitChild? row27686Orientation.signs box27686_26_gram66_right 0 0 3 7 (-3476440849032) false = box27686_26_gram68_left := by decide +kernel

private def box27686_26_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram66_right 0 0 3 7 (-3476440849032) true).map Grid.toRows)
private def box27686_26_gram68_right : Option (Grid 12) := box27686_26_gram68_rightRows.map Grid.ofRows
private theorem box27686_26_gram68_right_eq : splitChild? row27686Orientation.signs box27686_26_gram66_right 0 0 3 7 (-3476440849032) true = box27686_26_gram68_right := by decide +kernel

private theorem box27686_26_gram69_run : box27686_26_gram68_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram68_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram68_left

private def box27686_26_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram68_left 0 0 1 10 (50318914074800) false).map Grid.toRows)
private def box27686_26_gram69_left : Option (Grid 12) := box27686_26_gram69_leftRows.map Grid.ofRows
private theorem box27686_26_gram69_left_eq : splitChild? row27686Orientation.signs box27686_26_gram68_left 0 0 1 10 (50318914074800) false = box27686_26_gram69_left := by decide +kernel

private def box27686_26_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram68_left 0 0 1 10 (50318914074800) true).map Grid.toRows)
private def box27686_26_gram69_right : Option (Grid 12) := box27686_26_gram69_rightRows.map Grid.ofRows
private theorem box27686_26_gram69_right_eq : splitChild? row27686Orientation.signs box27686_26_gram68_left 0 0 1 10 (50318914074800) true = box27686_26_gram69_right := by decide +kernel

private def box27686_26_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram69_left.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box27686_26_gram70_run0 : Option (Grid 12) := box27686_26_gram70_run0Rows.map Grid.ofRows
private theorem box27686_26_gram70_run0_eq : (box27686_26_gram69_left.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_26_gram70_run0 := by decide +kernel

private theorem box27686_26_gram70_run : box27686_26_gram69_left.bind (run row27686Orientation.signs 1 0x54a1) = box27686_26_gram70_run0 :=
  box27686_26_gram70_run0_eq

private def box27686_26_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram70_run0 0 0 1 7 (-139544374338108) false).map Grid.toRows)
private def box27686_26_gram70_left : Option (Grid 12) := box27686_26_gram70_leftRows.map Grid.ofRows
private theorem box27686_26_gram70_left_eq : splitChild? row27686Orientation.signs box27686_26_gram70_run0 0 0 1 7 (-139544374338108) false = box27686_26_gram70_left := by decide +kernel

private def box27686_26_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram70_run0 0 0 1 7 (-139544374338108) true).map Grid.toRows)
private def box27686_26_gram70_right : Option (Grid 12) := box27686_26_gram70_rightRows.map Grid.ofRows
private theorem box27686_26_gram70_right_eq : splitChild? row27686Orientation.signs box27686_26_gram70_run0 0 0 1 7 (-139544374338108) true = box27686_26_gram70_right := by decide +kernel

private def box27686_26_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram70_left.bind (run row27686Orientation.signs 2 0x705275a1))).map Grid.toRows)
private def box27686_26_gram71_run0 : Option (Grid 12) := box27686_26_gram71_run0Rows.map Grid.ofRows
private theorem box27686_26_gram71_run0_eq : (box27686_26_gram70_left.bind (run row27686Orientation.signs 2 0x705275a1)) = box27686_26_gram71_run0 := by decide +kernel

private theorem box27686_26_gram71_run : box27686_26_gram70_left.bind (run row27686Orientation.signs 2 0x705275a1) = box27686_26_gram71_run0 :=
  box27686_26_gram71_run0_eq

def box27686_26_gram71 : Tree 12 := .close 2 0x705275a1
private theorem box27686_26_gram71_checked : box27686_26_gram71.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram70_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram71_run (by decide +kernel)

private def box27686_26_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram70_right.bind (run row27686Orientation.signs 20 0xa8418490987084a78173807387a1974087a39741a3414031849391434371437575a1a47154717031))).map Grid.toRows)
private def box27686_26_gram72_run0 : Option (Grid 12) := box27686_26_gram72_run0Rows.map Grid.ofRows
private theorem box27686_26_gram72_run0_eq : (box27686_26_gram70_right.bind (run row27686Orientation.signs 20 0xa8418490987084a78173807387a1974087a39741a3414031849391434371437575a1a47154717031)) = box27686_26_gram72_run0 := by decide +kernel

private theorem box27686_26_gram72_run : box27686_26_gram70_right.bind (run row27686Orientation.signs 20 0xa8418490987084a78173807387a1974087a39741a3414031849391434371437575a1a47154717031) = box27686_26_gram72_run0 :=
  box27686_26_gram72_run0_eq

def box27686_26_gram72 : Tree 12 := .close 20 0xa8418490987084a78173807387a1974087a39741a3414031849391434371437575a1a47154717031
private theorem box27686_26_gram72_checked : box27686_26_gram72.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram70_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram72_run (by decide +kernel)

def box27686_26_gram70 : Tree 12 := .split 1 0x54a1 1 7 (-139544374338108) box27686_26_gram71 box27686_26_gram72
private theorem box27686_26_gram70_checked : box27686_26_gram70.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram69_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram70_run box27686_26_gram70_left_eq box27686_26_gram70_right_eq box27686_26_gram71_checked box27686_26_gram72_checked

private theorem box27686_26_gram73_run : box27686_26_gram69_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram69_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram69_right

private def box27686_26_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram69_right 0 0 1 7 (-139544374338108) false).map Grid.toRows)
private def box27686_26_gram73_left : Option (Grid 12) := box27686_26_gram73_leftRows.map Grid.ofRows
private theorem box27686_26_gram73_left_eq : splitChild? row27686Orientation.signs box27686_26_gram69_right 0 0 1 7 (-139544374338108) false = box27686_26_gram73_left := by decide +kernel

private def box27686_26_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram69_right 0 0 1 7 (-139544374338108) true).map Grid.toRows)
private def box27686_26_gram73_right : Option (Grid 12) := box27686_26_gram73_rightRows.map Grid.ofRows
private theorem box27686_26_gram73_right_eq : splitChild? row27686Orientation.signs box27686_26_gram69_right 0 0 1 7 (-139544374338108) true = box27686_26_gram73_right := by decide +kernel

private def box27686_26_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram73_left.bind (run row27686Orientation.signs 16 0x987387a19870974087a380a3a341a04140314371435154a1a471a07197417031))).map Grid.toRows)
private def box27686_26_gram74_run0 : Option (Grid 12) := box27686_26_gram74_run0Rows.map Grid.ofRows
private theorem box27686_26_gram74_run0_eq : (box27686_26_gram73_left.bind (run row27686Orientation.signs 16 0x987387a19870974087a380a3a341a04140314371435154a1a471a07197417031)) = box27686_26_gram74_run0 := by decide +kernel

private theorem box27686_26_gram74_run : box27686_26_gram73_left.bind (run row27686Orientation.signs 16 0x987387a19870974087a380a3a341a04140314371435154a1a471a07197417031) = box27686_26_gram74_run0 :=
  box27686_26_gram74_run0_eq

def box27686_26_gram74 : Tree 12 := .close 16 0x987387a19870974087a380a3a341a04140314371435154a1a471a07197417031
private theorem box27686_26_gram74_checked : box27686_26_gram74.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram73_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram74_run (by decide +kernel)

private def box27686_26_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram73_right.bind (run row27686Orientation.signs 17 0x9074978387a19871817387a1974087a39741a34191434371437575a154a1a4717031))).map Grid.toRows)
private def box27686_26_gram75_run0 : Option (Grid 12) := box27686_26_gram75_run0Rows.map Grid.ofRows
private theorem box27686_26_gram75_run0_eq : (box27686_26_gram73_right.bind (run row27686Orientation.signs 17 0x9074978387a19871817387a1974087a39741a34191434371437575a154a1a4717031)) = box27686_26_gram75_run0 := by decide +kernel

private theorem box27686_26_gram75_run : box27686_26_gram73_right.bind (run row27686Orientation.signs 17 0x9074978387a19871817387a1974087a39741a34191434371437575a154a1a4717031) = box27686_26_gram75_run0 :=
  box27686_26_gram75_run0_eq

def box27686_26_gram75 : Tree 12 := .close 17 0x9074978387a19871817387a1974087a39741a34191434371437575a154a1a4717031
private theorem box27686_26_gram75_checked : box27686_26_gram75.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram73_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram75_run (by decide +kernel)

def box27686_26_gram73 : Tree 12 := .split 0 0x0 1 7 (-139544374338108) box27686_26_gram74 box27686_26_gram75
private theorem box27686_26_gram73_checked : box27686_26_gram73.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram69_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram73_run box27686_26_gram73_left_eq box27686_26_gram73_right_eq box27686_26_gram74_checked box27686_26_gram75_checked

def box27686_26_gram69 : Tree 12 := .split 0 0x0 1 10 (50318914074800) box27686_26_gram70 box27686_26_gram73
private theorem box27686_26_gram69_checked : box27686_26_gram69.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram68_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram69_run box27686_26_gram69_left_eq box27686_26_gram69_right_eq box27686_26_gram70_checked box27686_26_gram73_checked

private def box27686_26_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram68_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_26_gram76_run0 : Option (Grid 12) := box27686_26_gram76_run0Rows.map Grid.ofRows
private theorem box27686_26_gram76_run0_eq : (box27686_26_gram68_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_26_gram76_run0 := by decide +kernel

private theorem box27686_26_gram76_run : box27686_26_gram68_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_26_gram76_run0 :=
  box27686_26_gram76_run0_eq

private def box27686_26_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram76_run0 0 0 1 10 (50318914074800) false).map Grid.toRows)
private def box27686_26_gram76_left : Option (Grid 12) := box27686_26_gram76_leftRows.map Grid.ofRows
private theorem box27686_26_gram76_left_eq : splitChild? row27686Orientation.signs box27686_26_gram76_run0 0 0 1 10 (50318914074800) false = box27686_26_gram76_left := by decide +kernel

private def box27686_26_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram76_run0 0 0 1 10 (50318914074800) true).map Grid.toRows)
private def box27686_26_gram76_right : Option (Grid 12) := box27686_26_gram76_rightRows.map Grid.ofRows
private theorem box27686_26_gram76_right_eq : splitChild? row27686Orientation.signs box27686_26_gram76_run0 0 0 1 10 (50318914074800) true = box27686_26_gram76_right := by decide +kernel

private def box27686_26_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram76_left.bind (run row27686Orientation.signs 14 0x21a7a25121a7a25121a7a25121a7a25121a7a25121a7a25121a754a1))).map Grid.toRows)
private def box27686_26_gram77_run0 : Option (Grid 12) := box27686_26_gram77_run0Rows.map Grid.ofRows
private theorem box27686_26_gram77_run0_eq : (box27686_26_gram76_left.bind (run row27686Orientation.signs 14 0x21a7a25121a7a25121a7a25121a7a25121a7a25121a7a25121a754a1)) = box27686_26_gram77_run0 := by decide +kernel

private theorem box27686_26_gram77_run : box27686_26_gram76_left.bind (run row27686Orientation.signs 14 0x21a7a25121a7a25121a7a25121a7a25121a7a25121a7a25121a754a1) = box27686_26_gram77_run0 :=
  box27686_26_gram77_run0_eq

private def box27686_26_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram77_run0 0 0 1 7 (-139544374338108) false).map Grid.toRows)
private def box27686_26_gram77_left : Option (Grid 12) := box27686_26_gram77_leftRows.map Grid.ofRows
private theorem box27686_26_gram77_left_eq : splitChild? row27686Orientation.signs box27686_26_gram77_run0 0 0 1 7 (-139544374338108) false = box27686_26_gram77_left := by decide +kernel

private def box27686_26_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram77_run0 0 0 1 7 (-139544374338108) true).map Grid.toRows)
private def box27686_26_gram77_right : Option (Grid 12) := box27686_26_gram77_rightRows.map Grid.ofRows
private theorem box27686_26_gram77_right_eq : splitChild? row27686Orientation.signs box27686_26_gram77_run0 0 0 1 7 (-139544374338108) true = box27686_26_gram77_right := by decide +kernel

private def box27686_26_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram77_left.bind (run row27686Orientation.signs 2 0x705275a1))).map Grid.toRows)
private def box27686_26_gram78_run0 : Option (Grid 12) := box27686_26_gram78_run0Rows.map Grid.ofRows
private theorem box27686_26_gram78_run0_eq : (box27686_26_gram77_left.bind (run row27686Orientation.signs 2 0x705275a1)) = box27686_26_gram78_run0 := by decide +kernel

private theorem box27686_26_gram78_run : box27686_26_gram77_left.bind (run row27686Orientation.signs 2 0x705275a1) = box27686_26_gram78_run0 :=
  box27686_26_gram78_run0_eq

def box27686_26_gram78 : Tree 12 := .close 2 0x705275a1
private theorem box27686_26_gram78_checked : box27686_26_gram78.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram77_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram78_run (by decide +kernel)

private def box27686_26_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram77_right.bind (run row27686Orientation.signs 30 0x87418490984084a78493807387a187a3a34143714375756354716375756363706320321021a76072a25121a76375765375a1a471a251703163203210))).map Grid.toRows)
private def box27686_26_gram79_run0 : Option (Grid 12) := box27686_26_gram79_run0Rows.map Grid.ofRows
private theorem box27686_26_gram79_run0_eq : (box27686_26_gram77_right.bind (run row27686Orientation.signs 30 0x87418490984084a78493807387a187a3a34143714375756354716375756363706320321021a76072a25121a76375765375a1a471a251703163203210)) = box27686_26_gram79_run0 := by decide +kernel

private theorem box27686_26_gram79_run : box27686_26_gram77_right.bind (run row27686Orientation.signs 30 0x87418490984084a78493807387a187a3a34143714375756354716375756363706320321021a76072a25121a76375765375a1a471a251703163203210) = box27686_26_gram79_run0 :=
  box27686_26_gram79_run0_eq

def box27686_26_gram79 : Tree 12 := .close 30 0x87418490984084a78493807387a187a3a34143714375756354716375756363706320321021a76072a25121a76375765375a1a471a251703163203210
private theorem box27686_26_gram79_checked : box27686_26_gram79.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram77_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram79_run (by decide +kernel)

def box27686_26_gram77 : Tree 12 := .split 14 0x21a7a25121a7a25121a7a25121a7a25121a7a25121a7a25121a754a1 1 7 (-139544374338108) box27686_26_gram78 box27686_26_gram79
private theorem box27686_26_gram77_checked : box27686_26_gram77.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram76_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram77_run box27686_26_gram77_left_eq box27686_26_gram77_right_eq box27686_26_gram78_checked box27686_26_gram79_checked

private theorem box27686_26_gram80_run : box27686_26_gram76_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram76_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram76_right

private def box27686_26_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram76_right 0 0 1 7 (-139544374338108) false).map Grid.toRows)
private def box27686_26_gram80_left : Option (Grid 12) := box27686_26_gram80_leftRows.map Grid.ofRows
private theorem box27686_26_gram80_left_eq : splitChild? row27686Orientation.signs box27686_26_gram76_right 0 0 1 7 (-139544374338108) false = box27686_26_gram80_left := by decide +kernel

private def box27686_26_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram76_right 0 0 1 7 (-139544374338108) true).map Grid.toRows)
private def box27686_26_gram80_right : Option (Grid 12) := box27686_26_gram80_rightRows.map Grid.ofRows
private theorem box27686_26_gram80_right_eq : splitChild? row27686Orientation.signs box27686_26_gram76_right 0 0 1 7 (-139544374338108) true = box27686_26_gram80_right := by decide +kernel

private def box27686_26_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram80_left.bind (run row27686Orientation.signs 15 0x987387a19870974087a380a3a341a04140314370a4714371a07197417031))).map Grid.toRows)
private def box27686_26_gram81_run0 : Option (Grid 12) := box27686_26_gram81_run0Rows.map Grid.ofRows
private theorem box27686_26_gram81_run0_eq : (box27686_26_gram80_left.bind (run row27686Orientation.signs 15 0x987387a19870974087a380a3a341a04140314370a4714371a07197417031)) = box27686_26_gram81_run0 := by decide +kernel

private theorem box27686_26_gram81_run : box27686_26_gram80_left.bind (run row27686Orientation.signs 15 0x987387a19870974087a380a3a341a04140314370a4714371a07197417031) = box27686_26_gram81_run0 :=
  box27686_26_gram81_run0_eq

def box27686_26_gram81 : Tree 12 := .close 15 0x987387a19870974087a380a3a341a04140314370a4714371a07197417031
private theorem box27686_26_gram81_checked : box27686_26_gram81.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram80_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram81_run (by decide +kernel)

private def box27686_26_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram80_right.bind (run row27686Orientation.signs 5 0x435154a1a47197417031))).map Grid.toRows)
private def box27686_26_gram82_run0 : Option (Grid 12) := box27686_26_gram82_run0Rows.map Grid.ofRows
private theorem box27686_26_gram82_run0_eq : (box27686_26_gram80_right.bind (run row27686Orientation.signs 5 0x435154a1a47197417031)) = box27686_26_gram82_run0 := by decide +kernel

private theorem box27686_26_gram82_run : box27686_26_gram80_right.bind (run row27686Orientation.signs 5 0x435154a1a47197417031) = box27686_26_gram82_run0 :=
  box27686_26_gram82_run0_eq

private def box27686_26_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram82_run0 0 0 3 7 (8315320747142) false).map Grid.toRows)
private def box27686_26_gram82_left : Option (Grid 12) := box27686_26_gram82_leftRows.map Grid.ofRows
private theorem box27686_26_gram82_left_eq : splitChild? row27686Orientation.signs box27686_26_gram82_run0 0 0 3 7 (8315320747142) false = box27686_26_gram82_left := by decide +kernel

private def box27686_26_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram82_run0 0 0 3 7 (8315320747142) true).map Grid.toRows)
private def box27686_26_gram82_right : Option (Grid 12) := box27686_26_gram82_rightRows.map Grid.ofRows
private theorem box27686_26_gram82_right_eq : splitChild? row27686Orientation.signs box27686_26_gram82_run0 0 0 3 7 (8315320747142) true = box27686_26_gram82_right := by decide +kernel

private def box27686_26_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram82_left.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3419143a37143717031))).map Grid.toRows)
private def box27686_26_gram83_run0 : Option (Grid 12) := box27686_26_gram83_run0Rows.map Grid.ofRows
private theorem box27686_26_gram83_run0_eq : (box27686_26_gram82_left.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3419143a37143717031)) = box27686_26_gram83_run0 := by decide +kernel

private theorem box27686_26_gram83_run : box27686_26_gram82_left.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3419143a37143717031) = box27686_26_gram83_run0 :=
  box27686_26_gram83_run0_eq

def box27686_26_gram83 : Tree 12 := .close 10 0x987387a19871974087a3a3419143a37143717031
private theorem box27686_26_gram83_checked : box27686_26_gram83.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram82_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram83_run (by decide +kernel)

private def box27686_26_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram82_right.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a371a34170314370))).map Grid.toRows)
private def box27686_26_gram84_run0 : Option (Grid 12) := box27686_26_gram84_run0Rows.map Grid.ofRows
private theorem box27686_26_gram84_run0_eq : (box27686_26_gram82_right.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a371a34170314370)) = box27686_26_gram84_run0 := by decide +kernel

private theorem box27686_26_gram84_run : box27686_26_gram82_right.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a371a34170314370) = box27686_26_gram84_run0 :=
  box27686_26_gram84_run0_eq

def box27686_26_gram84 : Tree 12 := .close 10 0x90839873807387a1974087a3a371a34170314370
private theorem box27686_26_gram84_checked : box27686_26_gram84.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram82_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram84_run (by decide +kernel)

def box27686_26_gram82 : Tree 12 := .split 5 0x435154a1a47197417031 3 7 (8315320747142) box27686_26_gram83 box27686_26_gram84
private theorem box27686_26_gram82_checked : box27686_26_gram82.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram80_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram82_run box27686_26_gram82_left_eq box27686_26_gram82_right_eq box27686_26_gram83_checked box27686_26_gram84_checked

def box27686_26_gram80 : Tree 12 := .split 0 0x0 1 7 (-139544374338108) box27686_26_gram81 box27686_26_gram82
private theorem box27686_26_gram80_checked : box27686_26_gram80.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram76_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram80_run box27686_26_gram80_left_eq box27686_26_gram80_right_eq box27686_26_gram81_checked box27686_26_gram82_checked

def box27686_26_gram76 : Tree 12 := .split 1 0x9173 1 10 (50318914074800) box27686_26_gram77 box27686_26_gram80
private theorem box27686_26_gram76_checked : box27686_26_gram76.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram68_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram76_run box27686_26_gram76_left_eq box27686_26_gram76_right_eq box27686_26_gram77_checked box27686_26_gram80_checked

def box27686_26_gram68 : Tree 12 := .split 0 0x0 3 7 (-3476440849032) box27686_26_gram69 box27686_26_gram76
private theorem box27686_26_gram68_checked : box27686_26_gram68.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram66_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram68_run box27686_26_gram68_left_eq box27686_26_gram68_right_eq box27686_26_gram69_checked box27686_26_gram76_checked

def box27686_26_gram66 : Tree 12 := .split 0 0x0 1 7 (-160859968683999) box27686_26_gram67 box27686_26_gram68
private theorem box27686_26_gram66_checked : box27686_26_gram66.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram65_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram66_run box27686_26_gram66_left_eq box27686_26_gram66_right_eq box27686_26_gram67_checked box27686_26_gram68_checked

private theorem box27686_26_gram85_run : box27686_26_gram65_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram65_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram65_right

private def box27686_26_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram65_right 0 0 1 7 (-160859968683999) false).map Grid.toRows)
private def box27686_26_gram85_left : Option (Grid 12) := box27686_26_gram85_leftRows.map Grid.ofRows
private theorem box27686_26_gram85_left_eq : splitChild? row27686Orientation.signs box27686_26_gram65_right 0 0 1 7 (-160859968683999) false = box27686_26_gram85_left := by decide +kernel

private def box27686_26_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram65_right 0 0 1 7 (-160859968683999) true).map Grid.toRows)
private def box27686_26_gram85_right : Option (Grid 12) := box27686_26_gram85_rightRows.map Grid.ofRows
private theorem box27686_26_gram85_right_eq : splitChild? row27686Orientation.signs box27686_26_gram65_right 0 0 1 7 (-160859968683999) true = box27686_26_gram85_right := by decide +kernel

private def box27686_26_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram85_left.bind (run row27686Orientation.signs 32 0xa983a372a271a25198217321a9709740713021303210927391739073826352637321632153217021974071302130632061203210a071a051a9415031532170216021502192302130321061a721a7a47182713271))).map Grid.toRows)
private def box27686_26_gram86_run0 : Option (Grid 12) := box27686_26_gram86_run0Rows.map Grid.ofRows
private theorem box27686_26_gram86_run0_eq : (box27686_26_gram85_left.bind (run row27686Orientation.signs 32 0xa983a372a271a25198217321a9709740713021303210927391739073826352637321632153217021974071302130632061203210a071a051a9415031532170216021502192302130321061a721a7a47182713271)) = box27686_26_gram86_run0 := by decide +kernel

private def box27686_26_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram86_run0.bind (run row27686Orientation.signs 10 0xa983a372a271a25198217321a970974071302130))).map Grid.toRows)
private def box27686_26_gram86_run32 : Option (Grid 12) := box27686_26_gram86_run32Rows.map Grid.ofRows
private theorem box27686_26_gram86_run32_eq : (box27686_26_gram86_run0.bind (run row27686Orientation.signs 10 0xa983a372a271a25198217321a970974071302130)) = box27686_26_gram86_run32 := by decide +kernel

private theorem box27686_26_gram86_run : box27686_26_gram85_left.bind (run row27686Orientation.signs 42 0xa983a372a271a25198217321a9709740713021303210927391739073826352637321632153217021974071302130632061203210a071a051a9415031532170216021502192302130321061a721a7a47182713271) = box27686_26_gram86_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xa983a372a271a25198217321a9709740713021303210927391739073826352637321632153217021974071302130632061203210a071a051a9415031532170216021502192302130321061a721a7a47182713271 box27686_26_gram86_run0_eq (box27686_26_gram86_run32_eq)

def box27686_26_gram86 : Tree 12 := .close 42 0xa983a372a271a25198217321a9709740713021303210927391739073826352637321632153217021974071302130632061203210a071a051a9415031532170216021502192302130321061a721a7a47182713271
private theorem box27686_26_gram86_checked : box27686_26_gram86.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram85_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram86_run (by decide +kernel)

private def box27686_26_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram85_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_26_gram87_run0 : Option (Grid 12) := box27686_26_gram87_run0Rows.map Grid.ofRows
private theorem box27686_26_gram87_run0_eq : (box27686_26_gram85_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_26_gram87_run0 := by decide +kernel

private theorem box27686_26_gram87_run : box27686_26_gram85_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_26_gram87_run0 :=
  box27686_26_gram87_run0_eq

private def box27686_26_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram87_run0 0 0 3 7 (-3476440849032) false).map Grid.toRows)
private def box27686_26_gram87_left : Option (Grid 12) := box27686_26_gram87_leftRows.map Grid.ofRows
private theorem box27686_26_gram87_left_eq : splitChild? row27686Orientation.signs box27686_26_gram87_run0 0 0 3 7 (-3476440849032) false = box27686_26_gram87_left := by decide +kernel

private def box27686_26_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram87_run0 0 0 3 7 (-3476440849032) true).map Grid.toRows)
private def box27686_26_gram87_right : Option (Grid 12) := box27686_26_gram87_rightRows.map Grid.ofRows
private theorem box27686_26_gram87_right_eq : splitChild? row27686Orientation.signs box27686_26_gram87_run0 0 0 3 7 (-3476440849032) true = box27686_26_gram87_right := by decide +kernel

private theorem box27686_26_gram88_run : box27686_26_gram87_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram87_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram87_left

private def box27686_26_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram87_left 0 0 1 10 (95592158019744) false).map Grid.toRows)
private def box27686_26_gram88_left : Option (Grid 12) := box27686_26_gram88_leftRows.map Grid.ofRows
private theorem box27686_26_gram88_left_eq : splitChild? row27686Orientation.signs box27686_26_gram87_left 0 0 1 10 (95592158019744) false = box27686_26_gram88_left := by decide +kernel

private def box27686_26_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram87_left 0 0 1 10 (95592158019744) true).map Grid.toRows)
private def box27686_26_gram88_right : Option (Grid 12) := box27686_26_gram88_rightRows.map Grid.ofRows
private theorem box27686_26_gram88_right_eq : splitChild? row27686Orientation.signs box27686_26_gram87_left 0 0 1 10 (95592158019744) true = box27686_26_gram88_right := by decide +kernel

private def box27686_26_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram88_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471))).map Grid.toRows)
private def box27686_26_gram89_run0 : Option (Grid 12) := box27686_26_gram89_run0Rows.map Grid.ofRows
private theorem box27686_26_gram89_run0_eq : (box27686_26_gram88_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471)) = box27686_26_gram89_run0 := by decide +kernel

private theorem box27686_26_gram89_run : box27686_26_gram88_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471) = box27686_26_gram89_run0 :=
  box27686_26_gram89_run0_eq

private def box27686_26_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram89_run0 0 0 1 7 (-139544374338108) false).map Grid.toRows)
private def box27686_26_gram89_left : Option (Grid 12) := box27686_26_gram89_leftRows.map Grid.ofRows
private theorem box27686_26_gram89_left_eq : splitChild? row27686Orientation.signs box27686_26_gram89_run0 0 0 1 7 (-139544374338108) false = box27686_26_gram89_left := by decide +kernel

private def box27686_26_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram89_run0 0 0 1 7 (-139544374338108) true).map Grid.toRows)
private def box27686_26_gram89_right : Option (Grid 12) := box27686_26_gram89_rightRows.map Grid.ofRows
private theorem box27686_26_gram89_right_eq : splitChild? row27686Orientation.signs box27686_26_gram89_run0 0 0 1 7 (-139544374338108) true = box27686_26_gram89_right := by decide +kernel

private def box27686_26_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram89_left.bind (run row27686Orientation.signs 19 0xa19791a4a98391739870a940974087a380a3a0739073a341a04140319740a471437197417031))).map Grid.toRows)
private def box27686_26_gram90_run0 : Option (Grid 12) := box27686_26_gram90_run0Rows.map Grid.ofRows
private theorem box27686_26_gram90_run0_eq : (box27686_26_gram89_left.bind (run row27686Orientation.signs 19 0xa19791a4a98391739870a940974087a380a3a0739073a341a04140319740a471437197417031)) = box27686_26_gram90_run0 := by decide +kernel

private theorem box27686_26_gram90_run : box27686_26_gram89_left.bind (run row27686Orientation.signs 19 0xa19791a4a98391739870a940974087a380a3a0739073a341a04140319740a471437197417031) = box27686_26_gram90_run0 :=
  box27686_26_gram90_run0_eq

def box27686_26_gram90 : Tree 12 := .close 19 0xa19791a4a98391739870a940974087a380a3a0739073a341a04140319740a471437197417031
private theorem box27686_26_gram90_checked : box27686_26_gram90.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram89_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram90_run (by decide +kernel)

private def box27686_26_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram89_right.bind (run row27686Orientation.signs 21 0xa18481748493a48184718490987084938473807387a19871974087a39741a34140319143a47143717031))).map Grid.toRows)
private def box27686_26_gram91_run0 : Option (Grid 12) := box27686_26_gram91_run0Rows.map Grid.ofRows
private theorem box27686_26_gram91_run0_eq : (box27686_26_gram89_right.bind (run row27686Orientation.signs 21 0xa18481748493a48184718490987084938473807387a19871974087a39741a34140319143a47143717031)) = box27686_26_gram91_run0 := by decide +kernel

private theorem box27686_26_gram91_run : box27686_26_gram89_right.bind (run row27686Orientation.signs 21 0xa18481748493a48184718490987084938473807387a19871974087a39741a34140319143a47143717031) = box27686_26_gram91_run0 :=
  box27686_26_gram91_run0_eq

def box27686_26_gram91 : Tree 12 := .close 21 0xa18481748493a48184718490987084938473807387a19871974087a39741a34140319143a47143717031
private theorem box27686_26_gram91_checked : box27686_26_gram91.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram89_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram91_run (by decide +kernel)

def box27686_26_gram89 : Tree 12 := .split 4 0x4351a94154a1a471 1 7 (-139544374338108) box27686_26_gram90 box27686_26_gram91
private theorem box27686_26_gram89_checked : box27686_26_gram89.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram88_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram89_run box27686_26_gram89_left_eq box27686_26_gram89_right_eq box27686_26_gram90_checked box27686_26_gram91_checked

private def box27686_26_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram88_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941))).map Grid.toRows)
private def box27686_26_gram92_run0 : Option (Grid 12) := box27686_26_gram92_run0Rows.map Grid.ofRows
private theorem box27686_26_gram92_run0_eq : (box27686_26_gram88_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941)) = box27686_26_gram92_run0 := by decide +kernel

private theorem box27686_26_gram92_run : box27686_26_gram88_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941) = box27686_26_gram92_run0 :=
  box27686_26_gram92_run0_eq

private def box27686_26_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram92_run0 0 0 1 7 (-139544374338108) false).map Grid.toRows)
private def box27686_26_gram92_left : Option (Grid 12) := box27686_26_gram92_leftRows.map Grid.ofRows
private theorem box27686_26_gram92_left_eq : splitChild? row27686Orientation.signs box27686_26_gram92_run0 0 0 1 7 (-139544374338108) false = box27686_26_gram92_left := by decide +kernel

private def box27686_26_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram92_run0 0 0 1 7 (-139544374338108) true).map Grid.toRows)
private def box27686_26_gram92_right : Option (Grid 12) := box27686_26_gram92_rightRows.map Grid.ofRows
private theorem box27686_26_gram92_right_eq : splitChild? row27686Orientation.signs box27686_26_gram92_run0 0 0 1 7 (-139544374338108) true = box27686_26_gram92_right := by decide +kernel

private def box27686_26_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram92_left.bind (run row27686Orientation.signs 12 0x974080a3a051a341a04150414031a4715471437197417031))).map Grid.toRows)
private def box27686_26_gram93_run0 : Option (Grid 12) := box27686_26_gram93_run0Rows.map Grid.ofRows
private theorem box27686_26_gram93_run0_eq : (box27686_26_gram92_left.bind (run row27686Orientation.signs 12 0x974080a3a051a341a04150414031a4715471437197417031)) = box27686_26_gram93_run0 := by decide +kernel

private theorem box27686_26_gram93_run : box27686_26_gram92_left.bind (run row27686Orientation.signs 12 0x974080a3a051a341a04150414031a4715471437197417031) = box27686_26_gram93_run0 :=
  box27686_26_gram93_run0_eq

private def box27686_26_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram93_run0 0 0 3 7 (-15268202445207) false).map Grid.toRows)
private def box27686_26_gram93_left : Option (Grid 12) := box27686_26_gram93_leftRows.map Grid.ofRows
private theorem box27686_26_gram93_left_eq : splitChild? row27686Orientation.signs box27686_26_gram93_run0 0 0 3 7 (-15268202445207) false = box27686_26_gram93_left := by decide +kernel

private def box27686_26_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram93_run0 0 0 3 7 (-15268202445207) true).map Grid.toRows)
private def box27686_26_gram93_right : Option (Grid 12) := box27686_26_gram93_rightRows.map Grid.ofRows
private theorem box27686_26_gram93_right_eq : splitChild? row27686Orientation.signs box27686_26_gram93_run0 0 0 3 7 (-15268202445207) true = box27686_26_gram93_right := by decide +kernel

private def box27686_26_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram93_left.bind (run row27686Orientation.signs 30 0x73a88793a341a490987087a380a3a983a0838091a341a4909870a9409740a983917390738091a341a04140319870974087a391739073807343717031))).map Grid.toRows)
private def box27686_26_gram94_run0 : Option (Grid 12) := box27686_26_gram94_run0Rows.map Grid.ofRows
private theorem box27686_26_gram94_run0_eq : (box27686_26_gram93_left.bind (run row27686Orientation.signs 30 0x73a88793a341a490987087a380a3a983a0838091a341a4909870a9409740a983917390738091a341a04140319870974087a391739073807343717031)) = box27686_26_gram94_run0 := by decide +kernel

private theorem box27686_26_gram94_run : box27686_26_gram93_left.bind (run row27686Orientation.signs 30 0x73a88793a341a490987087a380a3a983a0838091a341a4909870a9409740a983917390738091a341a04140319870974087a391739073807343717031) = box27686_26_gram94_run0 :=
  box27686_26_gram94_run0_eq

def box27686_26_gram94 : Tree 12 := .close 30 0x73a88793a341a490987087a380a3a983a0838091a341a4909870a9409740a983917390738091a341a04140319870974087a391739073807343717031
private theorem box27686_26_gram94_checked : box27686_26_gram94.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram93_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram94_run (by decide +kernel)

private def box27686_26_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram93_right.bind (run row27686Orientation.signs 9 0x73a88793987090738073974087a390737031))).map Grid.toRows)
private def box27686_26_gram95_run0 : Option (Grid 12) := box27686_26_gram95_run0Rows.map Grid.ofRows
private theorem box27686_26_gram95_run0_eq : (box27686_26_gram93_right.bind (run row27686Orientation.signs 9 0x73a88793987090738073974087a390737031)) = box27686_26_gram95_run0 := by decide +kernel

private theorem box27686_26_gram95_run : box27686_26_gram93_right.bind (run row27686Orientation.signs 9 0x73a88793987090738073974087a390737031) = box27686_26_gram95_run0 :=
  box27686_26_gram95_run0_eq

def box27686_26_gram95 : Tree 12 := .close 9 0x73a88793987090738073974087a390737031
private theorem box27686_26_gram95_checked : box27686_26_gram95.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram93_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram95_run (by decide +kernel)

def box27686_26_gram93 : Tree 12 := .split 12 0x974080a3a051a341a04150414031a4715471437197417031 3 7 (-15268202445207) box27686_26_gram94 box27686_26_gram95
private theorem box27686_26_gram93_checked : box27686_26_gram93.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram92_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram93_run box27686_26_gram93_left_eq box27686_26_gram93_right_eq box27686_26_gram94_checked box27686_26_gram95_checked

private def box27686_26_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram92_right.bind (run row27686Orientation.signs 5 0x974140319143a4714371))).map Grid.toRows)
private def box27686_26_gram96_run0 : Option (Grid 12) := box27686_26_gram96_run0Rows.map Grid.ofRows
private theorem box27686_26_gram96_run0_eq : (box27686_26_gram92_right.bind (run row27686Orientation.signs 5 0x974140319143a4714371)) = box27686_26_gram96_run0 := by decide +kernel

private theorem box27686_26_gram96_run : box27686_26_gram92_right.bind (run row27686Orientation.signs 5 0x974140319143a4714371) = box27686_26_gram96_run0 :=
  box27686_26_gram96_run0_eq

private def box27686_26_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram96_run0 0 0 3 7 (-15268202445207) false).map Grid.toRows)
private def box27686_26_gram96_left : Option (Grid 12) := box27686_26_gram96_leftRows.map Grid.ofRows
private theorem box27686_26_gram96_left_eq : splitChild? row27686Orientation.signs box27686_26_gram96_run0 0 0 3 7 (-15268202445207) false = box27686_26_gram96_left := by decide +kernel

private def box27686_26_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram96_run0 0 0 3 7 (-15268202445207) true).map Grid.toRows)
private def box27686_26_gram96_right : Option (Grid 12) := box27686_26_gram96_rightRows.map Grid.ofRows
private theorem box27686_26_gram96_right_eq : splitChild? row27686Orientation.signs box27686_26_gram96_run0 0 0 3 7 (-15268202445207) true = box27686_26_gram96_right := by decide +kernel

private def box27686_26_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram96_left.bind (run row27686Orientation.signs 6 0x917380919740914343717031))).map Grid.toRows)
private def box27686_26_gram97_run0 : Option (Grid 12) := box27686_26_gram97_run0Rows.map Grid.ofRows
private theorem box27686_26_gram97_run0_eq : (box27686_26_gram96_left.bind (run row27686Orientation.signs 6 0x917380919740914343717031)) = box27686_26_gram97_run0 := by decide +kernel

private theorem box27686_26_gram97_run : box27686_26_gram96_left.bind (run row27686Orientation.signs 6 0x917380919740914343717031) = box27686_26_gram97_run0 :=
  box27686_26_gram97_run0_eq

private def box27686_26_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram97_run0 0 0 1 10 (106910469005980) false).map Grid.toRows)
private def box27686_26_gram97_left : Option (Grid 12) := box27686_26_gram97_leftRows.map Grid.ofRows
private theorem box27686_26_gram97_left_eq : splitChild? row27686Orientation.signs box27686_26_gram97_run0 0 0 1 10 (106910469005980) false = box27686_26_gram97_left := by decide +kernel

private def box27686_26_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram97_run0 0 0 1 10 (106910469005980) true).map Grid.toRows)
private def box27686_26_gram97_right : Option (Grid 12) := box27686_26_gram97_rightRows.map Grid.ofRows
private theorem box27686_26_gram97_right_eq : splitChild? row27686Orientation.signs box27686_26_gram97_run0 0 0 1 10 (106910469005980) true = box27686_26_gram97_right := by decide +kernel

private def box27686_26_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram97_left.bind (run row27686Orientation.signs 12 0xa094a9839873a341a041987087a380a3a083a471a341a041))).map Grid.toRows)
private def box27686_26_gram98_run0 : Option (Grid 12) := box27686_26_gram98_run0Rows.map Grid.ofRows
private theorem box27686_26_gram98_run0_eq : (box27686_26_gram97_left.bind (run row27686Orientation.signs 12 0xa094a9839873a341a041987087a380a3a083a471a341a041)) = box27686_26_gram98_run0 := by decide +kernel

private theorem box27686_26_gram98_run : box27686_26_gram97_left.bind (run row27686Orientation.signs 12 0xa094a9839873a341a041987087a380a3a083a471a341a041) = box27686_26_gram98_run0 :=
  box27686_26_gram98_run0_eq

def box27686_26_gram98 : Tree 12 := .close 12 0xa094a9839873a341a041987087a380a3a083a471a341a041
private theorem box27686_26_gram98_checked : box27686_26_gram98.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram97_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram98_run (by decide +kernel)

private def box27686_26_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram97_right.bind (run row27686Orientation.signs 16 0xa094a983a341a490a940981080a3a983a08380919871a341a04187a3a471a341))).map Grid.toRows)
private def box27686_26_gram99_run0 : Option (Grid 12) := box27686_26_gram99_run0Rows.map Grid.ofRows
private theorem box27686_26_gram99_run0_eq : (box27686_26_gram97_right.bind (run row27686Orientation.signs 16 0xa094a983a341a490a940981080a3a983a08380919871a341a04187a3a471a341)) = box27686_26_gram99_run0 := by decide +kernel

private theorem box27686_26_gram99_run : box27686_26_gram97_right.bind (run row27686Orientation.signs 16 0xa094a983a341a490a940981080a3a983a08380919871a341a04187a3a471a341) = box27686_26_gram99_run0 :=
  box27686_26_gram99_run0_eq

def box27686_26_gram99 : Tree 12 := .close 16 0xa094a983a341a490a940981080a3a983a08380919871a341a04187a3a471a341
private theorem box27686_26_gram99_checked : box27686_26_gram99.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram97_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram99_run (by decide +kernel)

def box27686_26_gram97 : Tree 12 := .split 6 0x917380919740914343717031 1 10 (106910469005980) box27686_26_gram98 box27686_26_gram99
private theorem box27686_26_gram97_checked : box27686_26_gram97.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram96_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram97_run box27686_26_gram97_left_eq box27686_26_gram97_right_eq box27686_26_gram98_checked box27686_26_gram99_checked

private def box27686_26_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram96_right.bind (run row27686Orientation.signs 2 0x97407031))).map Grid.toRows)
private def box27686_26_gram100_run0 : Option (Grid 12) := box27686_26_gram100_run0Rows.map Grid.ofRows
private theorem box27686_26_gram100_run0_eq : (box27686_26_gram96_right.bind (run row27686Orientation.signs 2 0x97407031)) = box27686_26_gram100_run0 := by decide +kernel

private theorem box27686_26_gram100_run : box27686_26_gram96_right.bind (run row27686Orientation.signs 2 0x97407031) = box27686_26_gram100_run0 :=
  box27686_26_gram100_run0_eq

private def box27686_26_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram100_run0 0 0 1 10 (106910469005980) false).map Grid.toRows)
private def box27686_26_gram100_left : Option (Grid 12) := box27686_26_gram100_leftRows.map Grid.ofRows
private theorem box27686_26_gram100_left_eq : splitChild? row27686Orientation.signs box27686_26_gram100_run0 0 0 1 10 (106910469005980) false = box27686_26_gram100_left := by decide +kernel

private def box27686_26_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram100_run0 0 0 1 10 (106910469005980) true).map Grid.toRows)
private def box27686_26_gram100_right : Option (Grid 12) := box27686_26_gram100_rightRows.map Grid.ofRows
private theorem box27686_26_gram100_right_eq : splitChild? row27686Orientation.signs box27686_26_gram100_run0 0 0 1 10 (106910469005980) true = box27686_26_gram100_right := by decide +kernel

private def box27686_26_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram100_left.bind (run row27686Orientation.signs 11 0xa094a9839873a07387a19871a341a04187a3a471a341))).map Grid.toRows)
private def box27686_26_gram101_run0 : Option (Grid 12) := box27686_26_gram101_run0Rows.map Grid.ofRows
private theorem box27686_26_gram101_run0_eq : (box27686_26_gram100_left.bind (run row27686Orientation.signs 11 0xa094a9839873a07387a19871a341a04187a3a471a341)) = box27686_26_gram101_run0 := by decide +kernel

private theorem box27686_26_gram101_run : box27686_26_gram100_left.bind (run row27686Orientation.signs 11 0xa094a9839873a07387a19871a341a04187a3a471a341) = box27686_26_gram101_run0 :=
  box27686_26_gram101_run0_eq

def box27686_26_gram101 : Tree 12 := .close 11 0xa094a9839873a07387a19871a341a04187a3a471a341
private theorem box27686_26_gram101_checked : box27686_26_gram101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram100_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram101_run (by decide +kernel)

private def box27686_26_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram100_right.bind (run row27686Orientation.signs 16 0x80a7a09470948793a98397839873807387a1987087a380a3a341a041a471a051))).map Grid.toRows)
private def box27686_26_gram102_run0 : Option (Grid 12) := box27686_26_gram102_run0Rows.map Grid.ofRows
private theorem box27686_26_gram102_run0_eq : (box27686_26_gram100_right.bind (run row27686Orientation.signs 16 0x80a7a09470948793a98397839873807387a1987087a380a3a341a041a471a051)) = box27686_26_gram102_run0 := by decide +kernel

private theorem box27686_26_gram102_run : box27686_26_gram100_right.bind (run row27686Orientation.signs 16 0x80a7a09470948793a98397839873807387a1987087a380a3a341a041a471a051) = box27686_26_gram102_run0 :=
  box27686_26_gram102_run0_eq

def box27686_26_gram102 : Tree 12 := .close 16 0x80a7a09470948793a98397839873807387a1987087a380a3a341a041a471a051
private theorem box27686_26_gram102_checked : box27686_26_gram102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram100_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram102_run (by decide +kernel)

def box27686_26_gram100 : Tree 12 := .split 2 0x97407031 1 10 (106910469005980) box27686_26_gram101 box27686_26_gram102
private theorem box27686_26_gram100_checked : box27686_26_gram100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram96_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram100_run box27686_26_gram100_left_eq box27686_26_gram100_right_eq box27686_26_gram101_checked box27686_26_gram102_checked

def box27686_26_gram96 : Tree 12 := .split 5 0x974140319143a4714371 3 7 (-15268202445207) box27686_26_gram97 box27686_26_gram100
private theorem box27686_26_gram96_checked : box27686_26_gram96.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram92_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram96_run box27686_26_gram96_left_eq box27686_26_gram96_right_eq box27686_26_gram97_checked box27686_26_gram100_checked

def box27686_26_gram92 : Tree 12 := .split 4 0x437575a154a1a941 1 7 (-139544374338108) box27686_26_gram93 box27686_26_gram96
private theorem box27686_26_gram92_checked : box27686_26_gram92.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram88_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram92_run box27686_26_gram92_left_eq box27686_26_gram92_right_eq box27686_26_gram93_checked box27686_26_gram96_checked

def box27686_26_gram88 : Tree 12 := .split 0 0x0 1 10 (95592158019744) box27686_26_gram89 box27686_26_gram92
private theorem box27686_26_gram88_checked : box27686_26_gram88.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram87_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram88_run box27686_26_gram88_left_eq box27686_26_gram88_right_eq box27686_26_gram89_checked box27686_26_gram92_checked

private def box27686_26_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram87_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_26_gram103_run0 : Option (Grid 12) := box27686_26_gram103_run0Rows.map Grid.ofRows
private theorem box27686_26_gram103_run0_eq : (box27686_26_gram87_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_26_gram103_run0 := by decide +kernel

private theorem box27686_26_gram103_run : box27686_26_gram87_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_26_gram103_run0 :=
  box27686_26_gram103_run0_eq

private def box27686_26_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram103_run0 0 0 1 10 (95592158019744) false).map Grid.toRows)
private def box27686_26_gram103_left : Option (Grid 12) := box27686_26_gram103_leftRows.map Grid.ofRows
private theorem box27686_26_gram103_left_eq : splitChild? row27686Orientation.signs box27686_26_gram103_run0 0 0 1 10 (95592158019744) false = box27686_26_gram103_left := by decide +kernel

private def box27686_26_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram103_run0 0 0 1 10 (95592158019744) true).map Grid.toRows)
private def box27686_26_gram103_right : Option (Grid 12) := box27686_26_gram103_rightRows.map Grid.ofRows
private theorem box27686_26_gram103_right_eq : splitChild? row27686Orientation.signs box27686_26_gram103_run0 0 0 1 10 (95592158019744) true = box27686_26_gram103_right := by decide +kernel

private def box27686_26_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram103_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_26_gram104_run0 : Option (Grid 12) := box27686_26_gram104_run0Rows.map Grid.ofRows
private theorem box27686_26_gram104_run0_eq : (box27686_26_gram103_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_26_gram104_run0 := by decide +kernel

private theorem box27686_26_gram104_run : box27686_26_gram103_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_26_gram104_run0 :=
  box27686_26_gram104_run0_eq

private def box27686_26_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram104_run0 0 0 1 7 (-139544374338108) false).map Grid.toRows)
private def box27686_26_gram104_left : Option (Grid 12) := box27686_26_gram104_leftRows.map Grid.ofRows
private theorem box27686_26_gram104_left_eq : splitChild? row27686Orientation.signs box27686_26_gram104_run0 0 0 1 7 (-139544374338108) false = box27686_26_gram104_left := by decide +kernel

private def box27686_26_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram104_run0 0 0 1 7 (-139544374338108) true).map Grid.toRows)
private def box27686_26_gram104_right : Option (Grid 12) := box27686_26_gram104_rightRows.map Grid.ofRows
private theorem box27686_26_gram104_right_eq : splitChild? row27686Orientation.signs box27686_26_gram104_run0 0 0 1 7 (-139544374338108) true = box27686_26_gram104_right := by decide +kernel

private def box27686_26_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram104_left.bind (run row27686Orientation.signs 19 0xa094a983a07398708073a3414031974087a390734371a941a34143709740a471437197417031))).map Grid.toRows)
private def box27686_26_gram105_run0 : Option (Grid 12) := box27686_26_gram105_run0Rows.map Grid.ofRows
private theorem box27686_26_gram105_run0_eq : (box27686_26_gram104_left.bind (run row27686Orientation.signs 19 0xa094a983a07398708073a3414031974087a390734371a941a34143709740a471437197417031)) = box27686_26_gram105_run0 := by decide +kernel

private theorem box27686_26_gram105_run : box27686_26_gram104_left.bind (run row27686Orientation.signs 19 0xa094a983a07398708073a3414031974087a390734371a941a34143709740a471437197417031) = box27686_26_gram105_run0 :=
  box27686_26_gram105_run0_eq

def box27686_26_gram105 : Tree 12 := .close 19 0xa094a983a07398708073a3414031974087a390734371a941a34143709740a471437197417031
private theorem box27686_26_gram105_checked : box27686_26_gram105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram104_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram105_run (by decide +kernel)

private def box27686_26_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram104_right.bind (run row27686Orientation.signs 7 0x974087a3a341a471437197417031))).map Grid.toRows)
private def box27686_26_gram106_run0 : Option (Grid 12) := box27686_26_gram106_run0Rows.map Grid.ofRows
private theorem box27686_26_gram106_run0_eq : (box27686_26_gram104_right.bind (run row27686Orientation.signs 7 0x974087a3a341a471437197417031)) = box27686_26_gram106_run0 := by decide +kernel

private theorem box27686_26_gram106_run : box27686_26_gram104_right.bind (run row27686Orientation.signs 7 0x974087a3a341a471437197417031) = box27686_26_gram106_run0 :=
  box27686_26_gram106_run0_eq

private def box27686_26_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram106_run0 0 0 3 7 (8315320747142) false).map Grid.toRows)
private def box27686_26_gram106_left : Option (Grid 12) := box27686_26_gram106_leftRows.map Grid.ofRows
private theorem box27686_26_gram106_left_eq : splitChild? row27686Orientation.signs box27686_26_gram106_run0 0 0 3 7 (8315320747142) false = box27686_26_gram106_left := by decide +kernel

private def box27686_26_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram106_run0 0 0 3 7 (8315320747142) true).map Grid.toRows)
private def box27686_26_gram106_right : Option (Grid 12) := box27686_26_gram106_rightRows.map Grid.ofRows
private theorem box27686_26_gram106_right_eq : splitChild? row27686Orientation.signs box27686_26_gram106_run0 0 0 3 7 (8315320747142) true = box27686_26_gram106_right := by decide +kernel

private def box27686_26_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram106_left.bind (run row27686Orientation.signs 11 0x90749783987387a19870974087a390738073a3717031))).map Grid.toRows)
private def box27686_26_gram107_run0 : Option (Grid 12) := box27686_26_gram107_run0Rows.map Grid.ofRows
private theorem box27686_26_gram107_run0_eq : (box27686_26_gram106_left.bind (run row27686Orientation.signs 11 0x90749783987387a19870974087a390738073a3717031)) = box27686_26_gram107_run0 := by decide +kernel

private theorem box27686_26_gram107_run : box27686_26_gram106_left.bind (run row27686Orientation.signs 11 0x90749783987387a19870974087a390738073a3717031) = box27686_26_gram107_run0 :=
  box27686_26_gram107_run0_eq

def box27686_26_gram107 : Tree 12 := .close 11 0x90749783987387a19870974087a390738073a3717031
private theorem box27686_26_gram107_checked : box27686_26_gram107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram106_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram107_run (by decide +kernel)

private def box27686_26_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram106_right.bind (run row27686Orientation.signs 9 0x90749783987387a19870974087a380737031))).map Grid.toRows)
private def box27686_26_gram108_run0 : Option (Grid 12) := box27686_26_gram108_run0Rows.map Grid.ofRows
private theorem box27686_26_gram108_run0_eq : (box27686_26_gram106_right.bind (run row27686Orientation.signs 9 0x90749783987387a19870974087a380737031)) = box27686_26_gram108_run0 := by decide +kernel

private theorem box27686_26_gram108_run : box27686_26_gram106_right.bind (run row27686Orientation.signs 9 0x90749783987387a19870974087a380737031) = box27686_26_gram108_run0 :=
  box27686_26_gram108_run0_eq

def box27686_26_gram108 : Tree 12 := .close 9 0x90749783987387a19870974087a380737031
private theorem box27686_26_gram108_checked : box27686_26_gram108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram106_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram108_run (by decide +kernel)

def box27686_26_gram106 : Tree 12 := .split 7 0x974087a3a341a471437197417031 3 7 (8315320747142) box27686_26_gram107 box27686_26_gram108
private theorem box27686_26_gram106_checked : box27686_26_gram106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram104_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram106_run box27686_26_gram106_left_eq box27686_26_gram106_right_eq box27686_26_gram107_checked box27686_26_gram108_checked

def box27686_26_gram104 : Tree 12 := .split 3 0x435154a1a471 1 7 (-139544374338108) box27686_26_gram105 box27686_26_gram106
private theorem box27686_26_gram104_checked : box27686_26_gram104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram103_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram104_run box27686_26_gram104_left_eq box27686_26_gram104_right_eq box27686_26_gram105_checked box27686_26_gram106_checked

private def box27686_26_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram103_right.bind (run row27686Orientation.signs 3 0x435154a1a941))).map Grid.toRows)
private def box27686_26_gram109_run0 : Option (Grid 12) := box27686_26_gram109_run0Rows.map Grid.ofRows
private theorem box27686_26_gram109_run0_eq : (box27686_26_gram103_right.bind (run row27686Orientation.signs 3 0x435154a1a941)) = box27686_26_gram109_run0 := by decide +kernel

private theorem box27686_26_gram109_run : box27686_26_gram103_right.bind (run row27686Orientation.signs 3 0x435154a1a941) = box27686_26_gram109_run0 :=
  box27686_26_gram109_run0_eq

private def box27686_26_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram109_run0 0 0 1 7 (-139544374338108) false).map Grid.toRows)
private def box27686_26_gram109_left : Option (Grid 12) := box27686_26_gram109_leftRows.map Grid.ofRows
private theorem box27686_26_gram109_left_eq : splitChild? row27686Orientation.signs box27686_26_gram109_run0 0 0 1 7 (-139544374338108) false = box27686_26_gram109_left := by decide +kernel

private def box27686_26_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram109_run0 0 0 1 7 (-139544374338108) true).map Grid.toRows)
private def box27686_26_gram109_right : Option (Grid 12) := box27686_26_gram109_rightRows.map Grid.ofRows
private theorem box27686_26_gram109_right_eq : splitChild? row27686Orientation.signs box27686_26_gram109_run0 0 0 1 7 (-139544374338108) true = box27686_26_gram109_right := by decide +kernel

private def box27686_26_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram109_left.bind (run row27686Orientation.signs 11 0x974087a3a051a3414031507375a1a471437197417031))).map Grid.toRows)
private def box27686_26_gram110_run0 : Option (Grid 12) := box27686_26_gram110_run0Rows.map Grid.ofRows
private theorem box27686_26_gram110_run0_eq : (box27686_26_gram109_left.bind (run row27686Orientation.signs 11 0x974087a3a051a3414031507375a1a471437197417031)) = box27686_26_gram110_run0 := by decide +kernel

private theorem box27686_26_gram110_run : box27686_26_gram109_left.bind (run row27686Orientation.signs 11 0x974087a3a051a3414031507375a1a471437197417031) = box27686_26_gram110_run0 :=
  box27686_26_gram110_run0_eq

private def box27686_26_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram110_run0 0 0 3 7 (8315320747142) false).map Grid.toRows)
private def box27686_26_gram110_left : Option (Grid 12) := box27686_26_gram110_leftRows.map Grid.ofRows
private theorem box27686_26_gram110_left_eq : splitChild? row27686Orientation.signs box27686_26_gram110_run0 0 0 3 7 (8315320747142) false = box27686_26_gram110_left := by decide +kernel

private def box27686_26_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram110_run0 0 0 3 7 (8315320747142) true).map Grid.toRows)
private def box27686_26_gram110_right : Option (Grid 12) := box27686_26_gram110_rightRows.map Grid.ofRows
private theorem box27686_26_gram110_right_eq : splitChild? row27686Orientation.signs box27686_26_gram110_run0 0 0 3 7 (8315320747142) true = box27686_26_gram110_right := by decide +kernel

private def box27686_26_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram110_left.bind (run row27686Orientation.signs 19 0xa094a983a073a341a4909870a94087a3a9838073a3419870974087a3a0739073807343717031))).map Grid.toRows)
private def box27686_26_gram111_run0 : Option (Grid 12) := box27686_26_gram111_run0Rows.map Grid.ofRows
private theorem box27686_26_gram111_run0_eq : (box27686_26_gram110_left.bind (run row27686Orientation.signs 19 0xa094a983a073a341a4909870a94087a3a9838073a3419870974087a3a0739073807343717031)) = box27686_26_gram111_run0 := by decide +kernel

private theorem box27686_26_gram111_run : box27686_26_gram110_left.bind (run row27686Orientation.signs 19 0xa094a983a073a341a4909870a94087a3a9838073a3419870974087a3a0739073807343717031) = box27686_26_gram111_run0 :=
  box27686_26_gram111_run0_eq

def box27686_26_gram111 : Tree 12 := .close 19 0xa094a983a073a341a4909870a94087a3a9838073a3419870974087a3a0739073807343717031
private theorem box27686_26_gram111_checked : box27686_26_gram111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram110_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram111_run (by decide +kernel)

private def box27686_26_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram110_right.bind (run row27686Orientation.signs 10 0x73a88793a3419870974087a39073807343717031))).map Grid.toRows)
private def box27686_26_gram112_run0 : Option (Grid 12) := box27686_26_gram112_run0Rows.map Grid.ofRows
private theorem box27686_26_gram112_run0_eq : (box27686_26_gram110_right.bind (run row27686Orientation.signs 10 0x73a88793a3419870974087a39073807343717031)) = box27686_26_gram112_run0 := by decide +kernel

private theorem box27686_26_gram112_run : box27686_26_gram110_right.bind (run row27686Orientation.signs 10 0x73a88793a3419870974087a39073807343717031) = box27686_26_gram112_run0 :=
  box27686_26_gram112_run0_eq

def box27686_26_gram112 : Tree 12 := .close 10 0x73a88793a3419870974087a39073807343717031
private theorem box27686_26_gram112_checked : box27686_26_gram112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram110_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram112_run (by decide +kernel)

def box27686_26_gram110 : Tree 12 := .split 11 0x974087a3a051a3414031507375a1a471437197417031 3 7 (8315320747142) box27686_26_gram111 box27686_26_gram112
private theorem box27686_26_gram110_checked : box27686_26_gram110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram109_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram110_run box27686_26_gram110_left_eq box27686_26_gram110_right_eq box27686_26_gram111_checked box27686_26_gram112_checked

private def box27686_26_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram109_right.bind (run row27686Orientation.signs 4 0xa34175a1a4719741))).map Grid.toRows)
private def box27686_26_gram113_run0 : Option (Grid 12) := box27686_26_gram113_run0Rows.map Grid.ofRows
private theorem box27686_26_gram113_run0_eq : (box27686_26_gram109_right.bind (run row27686Orientation.signs 4 0xa34175a1a4719741)) = box27686_26_gram113_run0 := by decide +kernel

private theorem box27686_26_gram113_run : box27686_26_gram109_right.bind (run row27686Orientation.signs 4 0xa34175a1a4719741) = box27686_26_gram113_run0 :=
  box27686_26_gram113_run0_eq

private def box27686_26_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram113_run0 0 0 3 7 (8315320747142) false).map Grid.toRows)
private def box27686_26_gram113_left : Option (Grid 12) := box27686_26_gram113_leftRows.map Grid.ofRows
private theorem box27686_26_gram113_left_eq : splitChild? row27686Orientation.signs box27686_26_gram113_run0 0 0 3 7 (8315320747142) false = box27686_26_gram113_left := by decide +kernel

private def box27686_26_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram113_run0 0 0 3 7 (8315320747142) true).map Grid.toRows)
private def box27686_26_gram113_right : Option (Grid 12) := box27686_26_gram113_rightRows.map Grid.ofRows
private theorem box27686_26_gram113_right_eq : splitChild? row27686Orientation.signs box27686_26_gram113_run0 0 0 3 7 (8315320747142) true = box27686_26_gram113_right := by decide +kernel

private def box27686_26_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram113_left.bind (run row27686Orientation.signs 5 0x90739740403143717031))).map Grid.toRows)
private def box27686_26_gram114_run0 : Option (Grid 12) := box27686_26_gram114_run0Rows.map Grid.ofRows
private theorem box27686_26_gram114_run0_eq : (box27686_26_gram113_left.bind (run row27686Orientation.signs 5 0x90739740403143717031)) = box27686_26_gram114_run0 := by decide +kernel

private theorem box27686_26_gram114_run : box27686_26_gram113_left.bind (run row27686Orientation.signs 5 0x90739740403143717031) = box27686_26_gram114_run0 :=
  box27686_26_gram114_run0_eq

private def box27686_26_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram114_run0 0 0 1 10 (106910469005980) false).map Grid.toRows)
private def box27686_26_gram114_left : Option (Grid 12) := box27686_26_gram114_leftRows.map Grid.ofRows
private theorem box27686_26_gram114_left_eq : splitChild? row27686Orientation.signs box27686_26_gram114_run0 0 0 1 10 (106910469005980) false = box27686_26_gram114_left := by decide +kernel

private def box27686_26_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram114_run0 0 0 1 10 (106910469005980) true).map Grid.toRows)
private def box27686_26_gram114_right : Option (Grid 12) := box27686_26_gram114_rightRows.map Grid.ofRows
private theorem box27686_26_gram114_right_eq : splitChild? row27686Orientation.signs box27686_26_gram114_run0 0 0 1 10 (106910469005980) true = box27686_26_gram114_right := by decide +kernel

private def box27686_26_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram114_left.bind (run row27686Orientation.signs 12 0xa094a983987387a1a341a041987087a380a3a073a471a341))).map Grid.toRows)
private def box27686_26_gram115_run0 : Option (Grid 12) := box27686_26_gram115_run0Rows.map Grid.ofRows
private theorem box27686_26_gram115_run0_eq : (box27686_26_gram114_left.bind (run row27686Orientation.signs 12 0xa094a983987387a1a341a041987087a380a3a073a471a341)) = box27686_26_gram115_run0 := by decide +kernel

private theorem box27686_26_gram115_run : box27686_26_gram114_left.bind (run row27686Orientation.signs 12 0xa094a983987387a1a341a041987087a380a3a073a471a341) = box27686_26_gram115_run0 :=
  box27686_26_gram115_run0_eq

def box27686_26_gram115 : Tree 12 := .close 12 0xa094a983987387a1a341a041987087a380a3a073a471a341
private theorem box27686_26_gram115_checked : box27686_26_gram115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram114_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram115_run (by decide +kernel)

private def box27686_26_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram114_right.bind (run row27686Orientation.signs 18 0x30a7a387a09470948793a9839783987387a1987087a38073a341a04187a3a471a051a341))).map Grid.toRows)
private def box27686_26_gram116_run0 : Option (Grid 12) := box27686_26_gram116_run0Rows.map Grid.ofRows
private theorem box27686_26_gram116_run0_eq : (box27686_26_gram114_right.bind (run row27686Orientation.signs 18 0x30a7a387a09470948793a9839783987387a1987087a38073a341a04187a3a471a051a341)) = box27686_26_gram116_run0 := by decide +kernel

private theorem box27686_26_gram116_run : box27686_26_gram114_right.bind (run row27686Orientation.signs 18 0x30a7a387a09470948793a9839783987387a1987087a38073a341a04187a3a471a051a341) = box27686_26_gram116_run0 :=
  box27686_26_gram116_run0_eq

def box27686_26_gram116 : Tree 12 := .close 18 0x30a7a387a09470948793a9839783987387a1987087a38073a341a04187a3a471a051a341
private theorem box27686_26_gram116_checked : box27686_26_gram116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram114_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram116_run (by decide +kernel)

def box27686_26_gram114 : Tree 12 := .split 5 0x90739740403143717031 1 10 (106910469005980) box27686_26_gram115 box27686_26_gram116
private theorem box27686_26_gram114_checked : box27686_26_gram114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram113_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram114_run box27686_26_gram114_left_eq box27686_26_gram114_right_eq box27686_26_gram115_checked box27686_26_gram116_checked

private def box27686_26_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram113_right.bind (run row27686Orientation.signs 26 0x73a88793a34198a0a4909870a9409740a983907380739870974087a3a07390738073a051a3414031974087a35073a37143717031))).map Grid.toRows)
private def box27686_26_gram117_run0 : Option (Grid 12) := box27686_26_gram117_run0Rows.map Grid.ofRows
private theorem box27686_26_gram117_run0_eq : (box27686_26_gram113_right.bind (run row27686Orientation.signs 26 0x73a88793a34198a0a4909870a9409740a983907380739870974087a3a07390738073a051a3414031974087a35073a37143717031)) = box27686_26_gram117_run0 := by decide +kernel

private theorem box27686_26_gram117_run : box27686_26_gram113_right.bind (run row27686Orientation.signs 26 0x73a88793a34198a0a4909870a9409740a983907380739870974087a3a07390738073a051a3414031974087a35073a37143717031) = box27686_26_gram117_run0 :=
  box27686_26_gram117_run0_eq

def box27686_26_gram117 : Tree 12 := .close 26 0x73a88793a34198a0a4909870a9409740a983907380739870974087a3a07390738073a051a3414031974087a35073a37143717031
private theorem box27686_26_gram117_checked : box27686_26_gram117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram113_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram117_run (by decide +kernel)

def box27686_26_gram113 : Tree 12 := .split 4 0xa34175a1a4719741 3 7 (8315320747142) box27686_26_gram114 box27686_26_gram117
private theorem box27686_26_gram113_checked : box27686_26_gram113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram109_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram113_run box27686_26_gram113_left_eq box27686_26_gram113_right_eq box27686_26_gram114_checked box27686_26_gram117_checked

def box27686_26_gram109 : Tree 12 := .split 3 0x435154a1a941 1 7 (-139544374338108) box27686_26_gram110 box27686_26_gram113
private theorem box27686_26_gram109_checked : box27686_26_gram109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram103_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram109_run box27686_26_gram109_left_eq box27686_26_gram109_right_eq box27686_26_gram110_checked box27686_26_gram113_checked

def box27686_26_gram103 : Tree 12 := .split 1 0x9173 1 10 (95592158019744) box27686_26_gram104 box27686_26_gram109
private theorem box27686_26_gram103_checked : box27686_26_gram103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram87_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram103_run box27686_26_gram103_left_eq box27686_26_gram103_right_eq box27686_26_gram104_checked box27686_26_gram109_checked

def box27686_26_gram87 : Tree 12 := .split 1 0xa471 3 7 (-3476440849032) box27686_26_gram88 box27686_26_gram103
private theorem box27686_26_gram87_checked : box27686_26_gram87.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram85_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram87_run box27686_26_gram87_left_eq box27686_26_gram87_right_eq box27686_26_gram88_checked box27686_26_gram103_checked

def box27686_26_gram85 : Tree 12 := .split 0 0x0 1 7 (-160859968683999) box27686_26_gram86 box27686_26_gram87
private theorem box27686_26_gram85_checked : box27686_26_gram85.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram65_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram85_run box27686_26_gram85_left_eq box27686_26_gram85_right_eq box27686_26_gram86_checked box27686_26_gram87_checked

def box27686_26_gram65 : Tree 12 := .split 0 0x0 1 10 (72955536047272) box27686_26_gram66 box27686_26_gram85
theorem box27686_26_gram65_checked : box27686_26_gram65.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram33_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram65_run box27686_26_gram65_left_eq box27686_26_gram65_right_eq box27686_26_gram66_checked box27686_26_gram85_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
