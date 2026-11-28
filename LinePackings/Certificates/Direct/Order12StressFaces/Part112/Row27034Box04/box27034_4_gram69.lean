module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box04.Bounds

/-! # Gram checks for row 27034 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_4_gram69_run : box27034_4_gram7_right.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram7_right :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram7_right

private def box27034_4_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram7_right 0 0 0 6 (85958733782075) false).map Grid.toRows)
private def box27034_4_gram69_left : Option (Grid 12) := box27034_4_gram69_leftRows.map Grid.ofRows
private theorem box27034_4_gram69_left_eq : splitChild? row27034Orientation.signs box27034_4_gram7_right 0 0 0 6 (85958733782075) false = box27034_4_gram69_left := by decide +kernel

private def box27034_4_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram7_right 0 0 0 6 (85958733782075) true).map Grid.toRows)
private def box27034_4_gram69_right : Option (Grid 12) := box27034_4_gram69_rightRows.map Grid.ofRows
private theorem box27034_4_gram69_right_eq : splitChild? row27034Orientation.signs box27034_4_gram7_right 0 0 0 6 (85958733782075) true = box27034_4_gram69_right := by decide +kernel

private def box27034_4_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram69_left.bind (run row27034Orientation.signs 2 0x90626140))).map Grid.toRows)
private def box27034_4_gram70_run0 : Option (Grid 12) := box27034_4_gram70_run0Rows.map Grid.ofRows
private theorem box27034_4_gram70_run0_eq : (box27034_4_gram69_left.bind (run row27034Orientation.signs 2 0x90626140)) = box27034_4_gram70_run0 := by decide +kernel

private theorem box27034_4_gram70_run : box27034_4_gram69_left.bind (run row27034Orientation.signs 2 0x90626140) = box27034_4_gram70_run0 :=
  box27034_4_gram70_run0_eq

private def box27034_4_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram70_run0 0 0 0 11 (-31864332070739) false).map Grid.toRows)
private def box27034_4_gram70_left : Option (Grid 12) := box27034_4_gram70_leftRows.map Grid.ofRows
private theorem box27034_4_gram70_left_eq : splitChild? row27034Orientation.signs box27034_4_gram70_run0 0 0 0 11 (-31864332070739) false = box27034_4_gram70_left := by decide +kernel

private def box27034_4_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram70_run0 0 0 0 11 (-31864332070739) true).map Grid.toRows)
private def box27034_4_gram70_right : Option (Grid 12) := box27034_4_gram70_rightRows.map Grid.ofRows
private theorem box27034_4_gram70_right_eq : splitChild? row27034Orientation.signs box27034_4_gram70_run0 0 0 0 11 (-31864332070739) true = box27034_4_gram70_right := by decide +kernel

private def box27034_4_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram70_left.bind (run row27034Orientation.signs 8 0x4230321021306310321061b021b0b410))).map Grid.toRows)
private def box27034_4_gram71_run0 : Option (Grid 12) := box27034_4_gram71_run0Rows.map Grid.ofRows
private theorem box27034_4_gram71_run0_eq : (box27034_4_gram70_left.bind (run row27034Orientation.signs 8 0x4230321021306310321061b021b0b410)) = box27034_4_gram71_run0 := by decide +kernel

private theorem box27034_4_gram71_run : box27034_4_gram70_left.bind (run row27034Orientation.signs 8 0x4230321021306310321061b021b0b410) = box27034_4_gram71_run0 :=
  box27034_4_gram71_run0_eq

private def box27034_4_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram71_run0 0 0 4 6 (-64837470614227) false).map Grid.toRows)
private def box27034_4_gram71_left : Option (Grid 12) := box27034_4_gram71_leftRows.map Grid.ofRows
private theorem box27034_4_gram71_left_eq : splitChild? row27034Orientation.signs box27034_4_gram71_run0 0 0 4 6 (-64837470614227) false = box27034_4_gram71_left := by decide +kernel

private def box27034_4_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram71_run0 0 0 4 6 (-64837470614227) true).map Grid.toRows)
private def box27034_4_gram71_right : Option (Grid 12) := box27034_4_gram71_rightRows.map Grid.ofRows
private theorem box27034_4_gram71_right_eq : splitChild? row27034Orientation.signs box27034_4_gram71_run0 0 0 4 6 (-64837470614227) true = box27034_4_gram71_right := by decide +kernel

private def box27034_4_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram71_left.bind (run row27034Orientation.signs 3 0x631061436340))).map Grid.toRows)
private def box27034_4_gram72_run0 : Option (Grid 12) := box27034_4_gram72_run0Rows.map Grid.ofRows
private theorem box27034_4_gram72_run0_eq : (box27034_4_gram71_left.bind (run row27034Orientation.signs 3 0x631061436340)) = box27034_4_gram72_run0 := by decide +kernel

private theorem box27034_4_gram72_run : box27034_4_gram71_left.bind (run row27034Orientation.signs 3 0x631061436340) = box27034_4_gram72_run0 :=
  box27034_4_gram72_run0_eq

private def box27034_4_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram72_run0 0 0 0 6 (51931836854992) false).map Grid.toRows)
private def box27034_4_gram72_left : Option (Grid 12) := box27034_4_gram72_leftRows.map Grid.ofRows
private theorem box27034_4_gram72_left_eq : splitChild? row27034Orientation.signs box27034_4_gram72_run0 0 0 0 6 (51931836854992) false = box27034_4_gram72_left := by decide +kernel

private def box27034_4_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram72_run0 0 0 0 6 (51931836854992) true).map Grid.toRows)
private def box27034_4_gram72_right : Option (Grid 12) := box27034_4_gram72_rightRows.map Grid.ofRows
private theorem box27034_4_gram72_right_eq : splitChild? row27034Orientation.signs box27034_4_gram72_run0 0 0 0 6 (51931836854992) true = box27034_4_gram72_right := by decide +kernel

private def box27034_4_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram72_left.bind (run row27034Orientation.signs 13 0x2140429692314231213032109143213032109364216063406140))).map Grid.toRows)
private def box27034_4_gram73_run0 : Option (Grid 12) := box27034_4_gram73_run0Rows.map Grid.ofRows
private theorem box27034_4_gram73_run0_eq : (box27034_4_gram72_left.bind (run row27034Orientation.signs 13 0x2140429692314231213032109143213032109364216063406140)) = box27034_4_gram73_run0 := by decide +kernel

private theorem box27034_4_gram73_run : box27034_4_gram72_left.bind (run row27034Orientation.signs 13 0x2140429692314231213032109143213032109364216063406140) = box27034_4_gram73_run0 :=
  box27034_4_gram73_run0_eq

def box27034_4_gram73 : Tree 12 := .close 13 0x2140429692314231213032109143213032109364216063406140
private theorem box27034_4_gram73_checked : box27034_4_gram73.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram72_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram73_run (by decide +kernel)

private def box27034_4_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram72_right.bind (run row27034Orientation.signs 15 0x8043321084b32130b320321042602130321093644231b460216063406140))).map Grid.toRows)
private def box27034_4_gram74_run0 : Option (Grid 12) := box27034_4_gram74_run0Rows.map Grid.ofRows
private theorem box27034_4_gram74_run0_eq : (box27034_4_gram72_right.bind (run row27034Orientation.signs 15 0x8043321084b32130b320321042602130321093644231b460216063406140)) = box27034_4_gram74_run0 := by decide +kernel

private theorem box27034_4_gram74_run : box27034_4_gram72_right.bind (run row27034Orientation.signs 15 0x8043321084b32130b320321042602130321093644231b460216063406140) = box27034_4_gram74_run0 :=
  box27034_4_gram74_run0_eq

private def box27034_4_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram74_run0 0 0 0 11 (-55614271545131) false).map Grid.toRows)
private def box27034_4_gram74_left : Option (Grid 12) := box27034_4_gram74_leftRows.map Grid.ofRows
private theorem box27034_4_gram74_left_eq : splitChild? row27034Orientation.signs box27034_4_gram74_run0 0 0 0 11 (-55614271545131) false = box27034_4_gram74_left := by decide +kernel

private def box27034_4_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram74_run0 0 0 0 11 (-55614271545131) true).map Grid.toRows)
private def box27034_4_gram74_right : Option (Grid 12) := box27034_4_gram74_rightRows.map Grid.ofRows
private theorem box27034_4_gram74_right_eq : splitChild? row27034Orientation.signs box27034_4_gram74_run0 0 0 0 11 (-55614271545131) true = box27034_4_gram74_right := by decide +kernel

private def box27034_4_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram74_left.bind (run row27034Orientation.signs 13 0x804384b184b0b480b140843080b484b3b48384b0b340b483b320))).map Grid.toRows)
private def box27034_4_gram75_run0 : Option (Grid 12) := box27034_4_gram75_run0Rows.map Grid.ofRows
private theorem box27034_4_gram75_run0_eq : (box27034_4_gram74_left.bind (run row27034Orientation.signs 13 0x804384b184b0b480b140843080b484b3b48384b0b340b483b320)) = box27034_4_gram75_run0 := by decide +kernel

private theorem box27034_4_gram75_run : box27034_4_gram74_left.bind (run row27034Orientation.signs 13 0x804384b184b0b480b140843080b484b3b48384b0b340b483b320) = box27034_4_gram75_run0 :=
  box27034_4_gram75_run0_eq

def box27034_4_gram75 : Tree 12 := .close 13 0x804384b184b0b480b140843080b484b3b48384b0b340b483b320
private theorem box27034_4_gram75_checked : box27034_4_gram75.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram74_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram75_run (by decide +kernel)

private def box27034_4_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram74_right.bind (run row27034Orientation.signs 18 0x2140429692b3b350b964b450504154b0504154b0546065b050b1b340b140b460b260b130))).map Grid.toRows)
private def box27034_4_gram76_run0 : Option (Grid 12) := box27034_4_gram76_run0Rows.map Grid.ofRows
private theorem box27034_4_gram76_run0_eq : (box27034_4_gram74_right.bind (run row27034Orientation.signs 18 0x2140429692b3b350b964b450504154b0504154b0546065b050b1b340b140b460b260b130)) = box27034_4_gram76_run0 := by decide +kernel

private theorem box27034_4_gram76_run : box27034_4_gram74_right.bind (run row27034Orientation.signs 18 0x2140429692b3b350b964b450504154b0504154b0546065b050b1b340b140b460b260b130) = box27034_4_gram76_run0 :=
  box27034_4_gram76_run0_eq

def box27034_4_gram76 : Tree 12 := .close 18 0x2140429692b3b350b964b450504154b0504154b0546065b050b1b340b140b460b260b130
private theorem box27034_4_gram76_checked : box27034_4_gram76.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram74_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram76_run (by decide +kernel)

def box27034_4_gram74 : Tree 12 := .split 15 0x8043321084b32130b320321042602130321093644231b460216063406140 0 11 (-55614271545131) box27034_4_gram75 box27034_4_gram76
private theorem box27034_4_gram74_checked : box27034_4_gram74.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram72_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram74_run box27034_4_gram74_left_eq box27034_4_gram74_right_eq box27034_4_gram75_checked box27034_4_gram76_checked

def box27034_4_gram72 : Tree 12 := .split 3 0x631061436340 0 6 (51931836854992) box27034_4_gram73 box27034_4_gram74
private theorem box27034_4_gram72_checked : box27034_4_gram72.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram71_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram72_run box27034_4_gram72_left_eq box27034_4_gram72_right_eq box27034_4_gram73_checked box27034_4_gram74_checked

private def box27034_4_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram71_right.bind (run row27034Orientation.signs 20 0x91439341213032109143903193419041213032109143934121303210914321606140936461436340))).map Grid.toRows)
private def box27034_4_gram77_run0 : Option (Grid 12) := box27034_4_gram77_run0Rows.map Grid.ofRows
private theorem box27034_4_gram77_run0_eq : (box27034_4_gram71_right.bind (run row27034Orientation.signs 20 0x91439341213032109143903193419041213032109143934121303210914321606140936461436340)) = box27034_4_gram77_run0 := by decide +kernel

private theorem box27034_4_gram77_run : box27034_4_gram71_right.bind (run row27034Orientation.signs 20 0x91439341213032109143903193419041213032109143934121303210914321606140936461436340) = box27034_4_gram77_run0 :=
  box27034_4_gram77_run0_eq

private def box27034_4_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram77_run0 0 0 0 6 (51931836854992) false).map Grid.toRows)
private def box27034_4_gram77_left : Option (Grid 12) := box27034_4_gram77_leftRows.map Grid.ofRows
private theorem box27034_4_gram77_left_eq : splitChild? row27034Orientation.signs box27034_4_gram77_run0 0 0 0 6 (51931836854992) false = box27034_4_gram77_left := by decide +kernel

private def box27034_4_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram77_run0 0 0 0 6 (51931836854992) true).map Grid.toRows)
private def box27034_4_gram77_right : Option (Grid 12) := box27034_4_gram77_rightRows.map Grid.ofRows
private theorem box27034_4_gram77_right_eq : splitChild? row27034Orientation.signs box27034_4_gram77_run0 0 0 0 6 (51931836854992) true = box27034_4_gram77_right := by decide +kernel

private def box27034_4_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram77_left.bind (run row27034Orientation.signs 5 0x60416021216061406120))).map Grid.toRows)
private def box27034_4_gram78_run0 : Option (Grid 12) := box27034_4_gram78_run0Rows.map Grid.ofRows
private theorem box27034_4_gram78_run0_eq : (box27034_4_gram77_left.bind (run row27034Orientation.signs 5 0x60416021216061406120)) = box27034_4_gram78_run0 := by decide +kernel

private theorem box27034_4_gram78_run : box27034_4_gram77_left.bind (run row27034Orientation.signs 5 0x60416021216061406120) = box27034_4_gram78_run0 :=
  box27034_4_gram78_run0_eq

def box27034_4_gram78 : Tree 12 := .close 5 0x60416021216061406120
private theorem box27034_4_gram78_checked : box27034_4_gram78.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram77_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram78_run (by decide +kernel)

private def box27034_4_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram77_right.bind (run row27034Orientation.signs 6 0x913093109043906293419231))).map Grid.toRows)
private def box27034_4_gram79_run0 : Option (Grid 12) := box27034_4_gram79_run0Rows.map Grid.ofRows
private theorem box27034_4_gram79_run0_eq : (box27034_4_gram77_right.bind (run row27034Orientation.signs 6 0x913093109043906293419231)) = box27034_4_gram79_run0 := by decide +kernel

private theorem box27034_4_gram79_run : box27034_4_gram77_right.bind (run row27034Orientation.signs 6 0x913093109043906293419231) = box27034_4_gram79_run0 :=
  box27034_4_gram79_run0_eq

def box27034_4_gram79 : Tree 12 := .close 6 0x913093109043906293419231
private theorem box27034_4_gram79_checked : box27034_4_gram79.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram77_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram79_run (by decide +kernel)

def box27034_4_gram77 : Tree 12 := .split 20 0x91439341213032109143903193419041213032109143934121303210914321606140936461436340 0 6 (51931836854992) box27034_4_gram78 box27034_4_gram79
private theorem box27034_4_gram77_checked : box27034_4_gram77.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram71_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram77_run box27034_4_gram77_left_eq box27034_4_gram77_right_eq box27034_4_gram78_checked box27034_4_gram79_checked

def box27034_4_gram71 : Tree 12 := .split 8 0x4230321021306310321061b021b0b410 4 6 (-64837470614227) box27034_4_gram72 box27034_4_gram77
private theorem box27034_4_gram71_checked : box27034_4_gram71.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram70_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram71_run box27034_4_gram71_left_eq box27034_4_gram71_right_eq box27034_4_gram72_checked box27034_4_gram77_checked

private def box27034_4_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram70_right.bind (run row27034Orientation.signs 4 0x65b050b1b260b410))).map Grid.toRows)
private def box27034_4_gram80_run0 : Option (Grid 12) := box27034_4_gram80_run0Rows.map Grid.ofRows
private theorem box27034_4_gram80_run0_eq : (box27034_4_gram70_right.bind (run row27034Orientation.signs 4 0x65b050b1b260b410)) = box27034_4_gram80_run0 := by decide +kernel

private theorem box27034_4_gram80_run : box27034_4_gram70_right.bind (run row27034Orientation.signs 4 0x65b050b1b260b410) = box27034_4_gram80_run0 :=
  box27034_4_gram80_run0_eq

private def box27034_4_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram80_run0 0 0 4 6 (-64837470614227) false).map Grid.toRows)
private def box27034_4_gram80_left : Option (Grid 12) := box27034_4_gram80_leftRows.map Grid.ofRows
private theorem box27034_4_gram80_left_eq : splitChild? row27034Orientation.signs box27034_4_gram80_run0 0 0 4 6 (-64837470614227) false = box27034_4_gram80_left := by decide +kernel

private def box27034_4_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram80_run0 0 0 4 6 (-64837470614227) true).map Grid.toRows)
private def box27034_4_gram80_right : Option (Grid 12) := box27034_4_gram80_rightRows.map Grid.ofRows
private theorem box27034_4_gram80_right_eq : splitChild? row27034Orientation.signs box27034_4_gram80_run0 0 0 4 6 (-64837470614227) true = box27034_4_gram80_right := by decide +kernel

private def box27034_4_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram80_left.bind (run row27034Orientation.signs 32 0x964264b092b042b0b290b260b450b92092b690b460b4b964b264b06490645041423164b054b0b45032505261504165b054b052b0b45061406143504154b054606340423021306310321050b161b021b0b140b49642b0b460))).map Grid.toRows)
private def box27034_4_gram81_run0 : Option (Grid 12) := box27034_4_gram81_run0Rows.map Grid.ofRows
private theorem box27034_4_gram81_run0_eq : (box27034_4_gram80_left.bind (run row27034Orientation.signs 32 0x964264b092b042b0b290b260b450b92092b690b460b4b964b264b06490645041423164b054b0b45032505261504165b054b052b0b45061406143504154b054606340423021306310321050b161b021b0b140b49642b0b460)) = box27034_4_gram81_run0 := by decide +kernel

private def box27034_4_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram81_run0.bind (run row27034Orientation.signs 12 0x964264b092b042b0b290b260b450b92092b690b460b4b964))).map Grid.toRows)
private def box27034_4_gram81_run32 : Option (Grid 12) := box27034_4_gram81_run32Rows.map Grid.ofRows
private theorem box27034_4_gram81_run32_eq : (box27034_4_gram81_run0.bind (run row27034Orientation.signs 12 0x964264b092b042b0b290b260b450b92092b690b460b4b964)) = box27034_4_gram81_run32 := by decide +kernel

private theorem box27034_4_gram81_run : box27034_4_gram80_left.bind (run row27034Orientation.signs 44 0x964264b092b042b0b290b260b450b92092b690b460b4b964b264b06490645041423164b054b0b45032505261504165b054b052b0b45061406143504154b054606340423021306310321050b161b021b0b140b49642b0b460) = box27034_4_gram81_run32 :=
  run_from_eq row27034Orientation.signs 32 12 0x964264b092b042b0b290b260b450b92092b690b460b4b964b264b06490645041423164b054b0b45032505261504165b054b052b0b45061406143504154b054606340423021306310321050b161b021b0b140b49642b0b460 box27034_4_gram81_run0_eq (box27034_4_gram81_run32_eq)

def box27034_4_gram81 : Tree 12 := .close 44 0x964264b092b042b0b290b260b450b92092b690b460b4b964b264b06490645041423164b054b0b45032505261504165b054b052b0b45061406143504154b054606340423021306310321050b161b021b0b140b49642b0b460
private theorem box27034_4_gram81_checked : box27034_4_gram81.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram80_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram81_run (by decide +kernel)

private def box27034_4_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram80_right.bind (run row27034Orientation.signs 11 0xb05450b3b053504154b05460b3405041b46054606540))).map Grid.toRows)
private def box27034_4_gram82_run0 : Option (Grid 12) := box27034_4_gram82_run0Rows.map Grid.ofRows
private theorem box27034_4_gram82_run0_eq : (box27034_4_gram80_right.bind (run row27034Orientation.signs 11 0xb05450b3b053504154b05460b3405041b46054606540)) = box27034_4_gram82_run0 := by decide +kernel

private theorem box27034_4_gram82_run : box27034_4_gram80_right.bind (run row27034Orientation.signs 11 0xb05450b3b053504154b05460b3405041b46054606540) = box27034_4_gram82_run0 :=
  box27034_4_gram82_run0_eq

def box27034_4_gram82 : Tree 12 := .close 11 0xb05450b3b053504154b05460b3405041b46054606540
private theorem box27034_4_gram82_checked : box27034_4_gram82.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram80_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram82_run (by decide +kernel)

def box27034_4_gram80 : Tree 12 := .split 4 0x65b050b1b260b410 4 6 (-64837470614227) box27034_4_gram81 box27034_4_gram82
private theorem box27034_4_gram80_checked : box27034_4_gram80.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram70_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram80_run box27034_4_gram80_left_eq box27034_4_gram80_right_eq box27034_4_gram81_checked box27034_4_gram82_checked

def box27034_4_gram70 : Tree 12 := .split 2 0x90626140 0 11 (-31864332070739) box27034_4_gram71 box27034_4_gram80
private theorem box27034_4_gram70_checked : box27034_4_gram70.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram69_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram70_run box27034_4_gram70_left_eq box27034_4_gram70_right_eq box27034_4_gram71_checked box27034_4_gram80_checked

private theorem box27034_4_gram83_run : box27034_4_gram69_right.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram69_right :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram69_right

private def box27034_4_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram69_right 0 0 0 11 (-31864332070739) false).map Grid.toRows)
private def box27034_4_gram83_left : Option (Grid 12) := box27034_4_gram83_leftRows.map Grid.ofRows
private theorem box27034_4_gram83_left_eq : splitChild? row27034Orientation.signs box27034_4_gram69_right 0 0 0 11 (-31864332070739) false = box27034_4_gram83_left := by decide +kernel

private def box27034_4_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram69_right 0 0 0 11 (-31864332070739) true).map Grid.toRows)
private def box27034_4_gram83_right : Option (Grid 12) := box27034_4_gram83_rightRows.map Grid.ofRows
private theorem box27034_4_gram83_right_eq : splitChild? row27034Orientation.signs box27034_4_gram69_right 0 0 0 11 (-31864332070739) true = box27034_4_gram83_right := by decide +kernel

private def box27034_4_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram83_left.bind (run row27034Orientation.signs 12 0x42303210213032102130631032102130321060b261b021b0))).map Grid.toRows)
private def box27034_4_gram84_run0 : Option (Grid 12) := box27034_4_gram84_run0Rows.map Grid.ofRows
private theorem box27034_4_gram84_run0_eq : (box27034_4_gram83_left.bind (run row27034Orientation.signs 12 0x42303210213032102130631032102130321060b261b021b0)) = box27034_4_gram84_run0 := by decide +kernel

private theorem box27034_4_gram84_run : box27034_4_gram83_left.bind (run row27034Orientation.signs 12 0x42303210213032102130631032102130321060b261b021b0) = box27034_4_gram84_run0 :=
  box27034_4_gram84_run0_eq

private def box27034_4_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram84_run0 0 0 4 6 (-64837470614227) false).map Grid.toRows)
private def box27034_4_gram84_left : Option (Grid 12) := box27034_4_gram84_leftRows.map Grid.ofRows
private theorem box27034_4_gram84_left_eq : splitChild? row27034Orientation.signs box27034_4_gram84_run0 0 0 4 6 (-64837470614227) false = box27034_4_gram84_left := by decide +kernel

private def box27034_4_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram84_run0 0 0 4 6 (-64837470614227) true).map Grid.toRows)
private def box27034_4_gram84_right : Option (Grid 12) := box27034_4_gram84_rightRows.map Grid.ofRows
private theorem box27034_4_gram84_right_eq : splitChild? row27034Orientation.signs box27034_4_gram84_run0 0 0 4 6 (-64837470614227) true = box27034_4_gram84_right := by decide +kernel

private def box27034_4_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram84_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_4_gram85_run0 : Option (Grid 12) := box27034_4_gram85_run0Rows.map Grid.ofRows
private theorem box27034_4_gram85_run0_eq : (box27034_4_gram84_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_4_gram85_run0 := by decide +kernel

private theorem box27034_4_gram85_run : box27034_4_gram84_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_4_gram85_run0 :=
  box27034_4_gram85_run0_eq

private def box27034_4_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram85_run0 0 0 0 11 (-55614271545131) false).map Grid.toRows)
private def box27034_4_gram85_left : Option (Grid 12) := box27034_4_gram85_leftRows.map Grid.ofRows
private theorem box27034_4_gram85_left_eq : splitChild? row27034Orientation.signs box27034_4_gram85_run0 0 0 0 11 (-55614271545131) false = box27034_4_gram85_left := by decide +kernel

private def box27034_4_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram85_run0 0 0 0 11 (-55614271545131) true).map Grid.toRows)
private def box27034_4_gram85_right : Option (Grid 12) := box27034_4_gram85_rightRows.map Grid.ofRows
private theorem box27034_4_gram85_right_eq : splitChild? row27034Orientation.signs box27034_4_gram85_run0 0 0 0 11 (-55614271545131) true = box27034_4_gram85_right := by decide +kernel

private def box27034_4_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram85_left.bind (run row27034Orientation.signs 28 0xb48384b0b46064204296b4834260b34092b6b964b48360b2b260b340b48360b2b260b340b48360b2b260b34060b2423121b0b460b260b410))).map Grid.toRows)
private def box27034_4_gram86_run0 : Option (Grid 12) := box27034_4_gram86_run0Rows.map Grid.ofRows
private theorem box27034_4_gram86_run0_eq : (box27034_4_gram85_left.bind (run row27034Orientation.signs 28 0xb48384b0b46064204296b4834260b34092b6b964b48360b2b260b340b48360b2b260b340b48360b2b260b34060b2423121b0b460b260b410)) = box27034_4_gram86_run0 := by decide +kernel

private theorem box27034_4_gram86_run : box27034_4_gram85_left.bind (run row27034Orientation.signs 28 0xb48384b0b46064204296b4834260b34092b6b964b48360b2b260b340b48360b2b260b340b48360b2b260b34060b2423121b0b460b260b410) = box27034_4_gram86_run0 :=
  box27034_4_gram86_run0_eq

def box27034_4_gram86 : Tree 12 := .close 28 0xb48384b0b46064204296b4834260b34092b6b964b48360b2b260b340b48360b2b260b340b48360b2b260b34060b2423121b0b460b260b410
private theorem box27034_4_gram86_checked : box27034_4_gram86.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram85_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram86_run (by decide +kernel)

private def box27034_4_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram85_right.bind (run row27034Orientation.signs 6 0x42b0b460b26060b2b260b410))).map Grid.toRows)
private def box27034_4_gram87_run0 : Option (Grid 12) := box27034_4_gram87_run0Rows.map Grid.ofRows
private theorem box27034_4_gram87_run0_eq : (box27034_4_gram85_right.bind (run row27034Orientation.signs 6 0x42b0b460b26060b2b260b410)) = box27034_4_gram87_run0 := by decide +kernel

private theorem box27034_4_gram87_run : box27034_4_gram85_right.bind (run row27034Orientation.signs 6 0x42b0b460b26060b2b260b410) = box27034_4_gram87_run0 :=
  box27034_4_gram87_run0_eq

private def box27034_4_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram87_run0 0 0 4 6 (-88303735957386) false).map Grid.toRows)
private def box27034_4_gram87_left : Option (Grid 12) := box27034_4_gram87_leftRows.map Grid.ofRows
private theorem box27034_4_gram87_left_eq : splitChild? row27034Orientation.signs box27034_4_gram87_run0 0 0 4 6 (-88303735957386) false = box27034_4_gram87_left := by decide +kernel

private def box27034_4_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram87_run0 0 0 4 6 (-88303735957386) true).map Grid.toRows)
private def box27034_4_gram87_right : Option (Grid 12) := box27034_4_gram87_rightRows.map Grid.ofRows
private theorem box27034_4_gram87_right_eq : splitChild? row27034Orientation.signs box27034_4_gram87_run0 0 0 4 6 (-88303735957386) true = box27034_4_gram87_right := by decide +kernel

private def box27034_4_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram87_left.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_4_gram88_run0 : Option (Grid 12) := box27034_4_gram88_run0Rows.map Grid.ofRows
private theorem box27034_4_gram88_run0_eq : (box27034_4_gram87_left.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_4_gram88_run0 := by decide +kernel

private theorem box27034_4_gram88_run : box27034_4_gram87_left.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_4_gram88_run0 :=
  box27034_4_gram88_run0_eq

def box27034_4_gram88 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_4_gram88_checked : box27034_4_gram88.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram87_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram88_run (by decide +kernel)

private def box27034_4_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram87_right.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_4_gram89_run0 : Option (Grid 12) := box27034_4_gram89_run0Rows.map Grid.ofRows
private theorem box27034_4_gram89_run0_eq : (box27034_4_gram87_right.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_4_gram89_run0 := by decide +kernel

private theorem box27034_4_gram89_run : box27034_4_gram87_right.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_4_gram89_run0 :=
  box27034_4_gram89_run0_eq

def box27034_4_gram89 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_4_gram89_checked : box27034_4_gram89.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram87_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram89_run (by decide +kernel)

def box27034_4_gram87 : Tree 12 := .split 6 0x42b0b460b26060b2b260b410 4 6 (-88303735957386) box27034_4_gram88 box27034_4_gram89
private theorem box27034_4_gram87_checked : box27034_4_gram87.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram85_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram87_run box27034_4_gram87_left_eq box27034_4_gram87_right_eq box27034_4_gram88_checked box27034_4_gram89_checked

def box27034_4_gram85 : Tree 12 := .split 1 0x4296 0 11 (-55614271545131) box27034_4_gram86 box27034_4_gram87
private theorem box27034_4_gram85_checked : box27034_4_gram85.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram84_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram85_run box27034_4_gram85_left_eq box27034_4_gram85_right_eq box27034_4_gram86_checked box27034_4_gram87_checked

private theorem box27034_4_gram90_run : box27034_4_gram84_right.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram84_right :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram84_right

private def box27034_4_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram84_right 0 0 0 11 (-55614271545131) false).map Grid.toRows)
private def box27034_4_gram90_left : Option (Grid 12) := box27034_4_gram90_leftRows.map Grid.ofRows
private theorem box27034_4_gram90_left_eq : splitChild? row27034Orientation.signs box27034_4_gram84_right 0 0 0 11 (-55614271545131) false = box27034_4_gram90_left := by decide +kernel

private def box27034_4_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram84_right 0 0 0 11 (-55614271545131) true).map Grid.toRows)
private def box27034_4_gram90_right : Option (Grid 12) := box27034_4_gram90_rightRows.map Grid.ofRows
private theorem box27034_4_gram90_right_eq : splitChild? row27034Orientation.signs box27034_4_gram84_right 0 0 0 11 (-55614271545131) true = box27034_4_gram90_right := by decide +kernel

private def box27034_4_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram90_left.bind (run row27034Orientation.signs 32 0x843084b680b484b3b4838643804184b0b460b3406340b483804360b2b460b260b34084b3b48360b2b460b260b340b48360b2b260b320321060b221b0b260b410))).map Grid.toRows)
private def box27034_4_gram91_run0 : Option (Grid 12) := box27034_4_gram91_run0Rows.map Grid.ofRows
private theorem box27034_4_gram91_run0_eq : (box27034_4_gram90_left.bind (run row27034Orientation.signs 32 0x843084b680b484b3b4838643804184b0b460b3406340b483804360b2b460b260b34084b3b48360b2b460b260b340b48360b2b260b320321060b221b0b260b410)) = box27034_4_gram91_run0 := by decide +kernel

private theorem box27034_4_gram91_run : box27034_4_gram90_left.bind (run row27034Orientation.signs 32 0x843084b680b484b3b4838643804184b0b460b3406340b483804360b2b460b260b34084b3b48360b2b460b260b340b48360b2b260b320321060b221b0b260b410) = box27034_4_gram91_run0 :=
  box27034_4_gram91_run0_eq

def box27034_4_gram91 : Tree 12 := .close 32 0x843084b680b484b3b4838643804184b0b460b3406340b483804360b2b460b260b34084b3b48360b2b460b260b340b48360b2b260b320321060b221b0b260b410
private theorem box27034_4_gram91_checked : box27034_4_gram91.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram90_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram91_run (by decide +kernel)

private def box27034_4_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram90_right.bind (run row27034Orientation.signs 13 0x32b0b340b46060b24231b2602130b320321060b221b0b260b410))).map Grid.toRows)
private def box27034_4_gram92_run0 : Option (Grid 12) := box27034_4_gram92_run0Rows.map Grid.ofRows
private theorem box27034_4_gram92_run0_eq : (box27034_4_gram90_right.bind (run row27034Orientation.signs 13 0x32b0b340b46060b24231b2602130b320321060b221b0b260b410)) = box27034_4_gram92_run0 := by decide +kernel

private theorem box27034_4_gram92_run : box27034_4_gram90_right.bind (run row27034Orientation.signs 13 0x32b0b340b46060b24231b2602130b320321060b221b0b260b410) = box27034_4_gram92_run0 :=
  box27034_4_gram92_run0_eq

private def box27034_4_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram92_run0 0 0 4 6 (-41371205271069) false).map Grid.toRows)
private def box27034_4_gram92_left : Option (Grid 12) := box27034_4_gram92_leftRows.map Grid.ofRows
private theorem box27034_4_gram92_left_eq : splitChild? row27034Orientation.signs box27034_4_gram92_run0 0 0 4 6 (-41371205271069) false = box27034_4_gram92_left := by decide +kernel

private def box27034_4_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram92_run0 0 0 4 6 (-41371205271069) true).map Grid.toRows)
private def box27034_4_gram92_right : Option (Grid 12) := box27034_4_gram92_rightRows.map Grid.ofRows
private theorem box27034_4_gram92_right_eq : splitChild? row27034Orientation.signs box27034_4_gram92_run0 0 0 4 6 (-41371205271069) true = box27034_4_gram92_right := by decide +kernel

private def box27034_4_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram92_left.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_4_gram93_run0 : Option (Grid 12) := box27034_4_gram93_run0Rows.map Grid.ofRows
private theorem box27034_4_gram93_run0_eq : (box27034_4_gram92_left.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_4_gram93_run0 := by decide +kernel

private theorem box27034_4_gram93_run : box27034_4_gram92_left.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_4_gram93_run0 :=
  box27034_4_gram93_run0_eq

def box27034_4_gram93 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_4_gram93_checked : box27034_4_gram93.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram92_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram93_run (by decide +kernel)

private def box27034_4_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram92_right.bind (run row27034Orientation.signs 7 0x3194936232404296926442606340))).map Grid.toRows)
private def box27034_4_gram94_run0 : Option (Grid 12) := box27034_4_gram94_run0Rows.map Grid.ofRows
private theorem box27034_4_gram94_run0_eq : (box27034_4_gram92_right.bind (run row27034Orientation.signs 7 0x3194936232404296926442606340)) = box27034_4_gram94_run0 := by decide +kernel

private theorem box27034_4_gram94_run : box27034_4_gram92_right.bind (run row27034Orientation.signs 7 0x3194936232404296926442606340) = box27034_4_gram94_run0 :=
  box27034_4_gram94_run0_eq

def box27034_4_gram94 : Tree 12 := .close 7 0x3194936232404296926442606340
private theorem box27034_4_gram94_checked : box27034_4_gram94.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram92_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram94_run (by decide +kernel)

def box27034_4_gram92 : Tree 12 := .split 13 0x32b0b340b46060b24231b2602130b320321060b221b0b260b410 4 6 (-41371205271069) box27034_4_gram93 box27034_4_gram94
private theorem box27034_4_gram92_checked : box27034_4_gram92.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram90_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram92_run box27034_4_gram92_left_eq box27034_4_gram92_right_eq box27034_4_gram93_checked box27034_4_gram94_checked

def box27034_4_gram90 : Tree 12 := .split 0 0x0 0 11 (-55614271545131) box27034_4_gram91 box27034_4_gram92
private theorem box27034_4_gram90_checked : box27034_4_gram90.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram84_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram90_run box27034_4_gram90_left_eq box27034_4_gram90_right_eq box27034_4_gram91_checked box27034_4_gram92_checked

def box27034_4_gram84 : Tree 12 := .split 12 0x42303210213032102130631032102130321060b261b021b0 4 6 (-64837470614227) box27034_4_gram85 box27034_4_gram90
private theorem box27034_4_gram84_checked : box27034_4_gram84.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram83_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram84_run box27034_4_gram84_left_eq box27034_4_gram84_right_eq box27034_4_gram85_checked box27034_4_gram90_checked

private def box27034_4_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram83_right.bind (run row27034Orientation.signs 4 0x60b261b0b130b410))).map Grid.toRows)
private def box27034_4_gram95_run0 : Option (Grid 12) := box27034_4_gram95_run0Rows.map Grid.ofRows
private theorem box27034_4_gram95_run0_eq : (box27034_4_gram83_right.bind (run row27034Orientation.signs 4 0x60b261b0b130b410)) = box27034_4_gram95_run0 := by decide +kernel

private theorem box27034_4_gram95_run : box27034_4_gram83_right.bind (run row27034Orientation.signs 4 0x60b261b0b130b410) = box27034_4_gram95_run0 :=
  box27034_4_gram95_run0_eq

private def box27034_4_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram95_run0 0 0 4 6 (-64837470614227) false).map Grid.toRows)
private def box27034_4_gram95_left : Option (Grid 12) := box27034_4_gram95_leftRows.map Grid.ofRows
private theorem box27034_4_gram95_left_eq : splitChild? row27034Orientation.signs box27034_4_gram95_run0 0 0 4 6 (-64837470614227) false = box27034_4_gram95_left := by decide +kernel

private def box27034_4_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram95_run0 0 0 4 6 (-64837470614227) true).map Grid.toRows)
private def box27034_4_gram95_right : Option (Grid 12) := box27034_4_gram95_rightRows.map Grid.ofRows
private theorem box27034_4_gram95_right_eq : splitChild? row27034Orientation.signs box27034_4_gram95_run0 0 0 4 6 (-64837470614227) true = box27034_4_gram95_right := by decide +kernel

private def box27034_4_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram95_left.bind (run row27034Orientation.signs 2 0x42966140))).map Grid.toRows)
private def box27034_4_gram96_run0 : Option (Grid 12) := box27034_4_gram96_run0Rows.map Grid.ofRows
private theorem box27034_4_gram96_run0_eq : (box27034_4_gram95_left.bind (run row27034Orientation.signs 2 0x42966140)) = box27034_4_gram96_run0 := by decide +kernel

private theorem box27034_4_gram96_run : box27034_4_gram95_left.bind (run row27034Orientation.signs 2 0x42966140) = box27034_4_gram96_run0 :=
  box27034_4_gram96_run0_eq

private def box27034_4_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram96_run0 0 0 0 6 (119286636049816) false).map Grid.toRows)
private def box27034_4_gram96_left : Option (Grid 12) := box27034_4_gram96_leftRows.map Grid.ofRows
private theorem box27034_4_gram96_left_eq : splitChild? row27034Orientation.signs box27034_4_gram96_run0 0 0 0 6 (119286636049816) false = box27034_4_gram96_left := by decide +kernel

private def box27034_4_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram96_run0 0 0 0 6 (119286636049816) true).map Grid.toRows)
private def box27034_4_gram96_right : Option (Grid 12) := box27034_4_gram96_rightRows.map Grid.ofRows
private theorem box27034_4_gram96_right_eq : splitChild? row27034Orientation.signs box27034_4_gram96_run0 0 0 0 6 (119286636049816) true = box27034_4_gram96_right := by decide +kernel

private def box27034_4_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram96_left.bind (run row27034Orientation.signs 6 0x936442b0b460b26063406310))).map Grid.toRows)
private def box27034_4_gram97_run0 : Option (Grid 12) := box27034_4_gram97_run0Rows.map Grid.ofRows
private theorem box27034_4_gram97_run0_eq : (box27034_4_gram96_left.bind (run row27034Orientation.signs 6 0x936442b0b460b26063406310)) = box27034_4_gram97_run0 := by decide +kernel

private theorem box27034_4_gram97_run : box27034_4_gram96_left.bind (run row27034Orientation.signs 6 0x936442b0b460b26063406310) = box27034_4_gram97_run0 :=
  box27034_4_gram97_run0_eq

private def box27034_4_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram97_run0 0 0 0 11 (-8114392596348) false).map Grid.toRows)
private def box27034_4_gram97_left : Option (Grid 12) := box27034_4_gram97_leftRows.map Grid.ofRows
private theorem box27034_4_gram97_left_eq : splitChild? row27034Orientation.signs box27034_4_gram97_run0 0 0 0 11 (-8114392596348) false = box27034_4_gram97_left := by decide +kernel

private def box27034_4_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram97_run0 0 0 0 11 (-8114392596348) true).map Grid.toRows)
private def box27034_4_gram97_right : Option (Grid 12) := box27034_4_gram97_rightRows.map Grid.ofRows
private theorem box27034_4_gram97_right_eq : splitChild? row27034Orientation.signs box27034_4_gram97_run0 0 0 0 11 (-8114392596348) true = box27034_4_gram97_right := by decide +kernel

private def box27034_4_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram97_left.bind (run row27034Orientation.signs 7 0x6420429692b3b96332b0b260b340))).map Grid.toRows)
private def box27034_4_gram98_run0 : Option (Grid 12) := box27034_4_gram98_run0Rows.map Grid.ofRows
private theorem box27034_4_gram98_run0_eq : (box27034_4_gram97_left.bind (run row27034Orientation.signs 7 0x6420429692b3b96332b0b260b340)) = box27034_4_gram98_run0 := by decide +kernel

private theorem box27034_4_gram98_run : box27034_4_gram97_left.bind (run row27034Orientation.signs 7 0x6420429692b3b96332b0b260b340) = box27034_4_gram98_run0 :=
  box27034_4_gram98_run0_eq

def box27034_4_gram98 : Tree 12 := .close 7 0x6420429692b3b96332b0b260b340
private theorem box27034_4_gram98_checked : box27034_4_gram98.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram97_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram98_run (by decide +kernel)

private def box27034_4_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram97_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96332b0b340))).map Grid.toRows)
private def box27034_4_gram99_run0 : Option (Grid 12) := box27034_4_gram99_run0Rows.map Grid.ofRows
private theorem box27034_4_gram99_run0_eq : (box27034_4_gram97_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96332b0b340)) = box27034_4_gram99_run0 := by decide +kernel

private theorem box27034_4_gram99_run : box27034_4_gram97_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96332b0b340) = box27034_4_gram99_run0 :=
  box27034_4_gram99_run0_eq

def box27034_4_gram99 : Tree 12 := .close 6 0x6420429692b3b96332b0b340
private theorem box27034_4_gram99_checked : box27034_4_gram99.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram97_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram99_run (by decide +kernel)

def box27034_4_gram97 : Tree 12 := .split 6 0x936442b0b460b26063406310 0 11 (-8114392596348) box27034_4_gram98 box27034_4_gram99
private theorem box27034_4_gram97_checked : box27034_4_gram97.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram96_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram97_run box27034_4_gram97_left_eq box27034_4_gram97_right_eq box27034_4_gram98_checked box27034_4_gram99_checked

private def box27034_4_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram96_right.bind (run row27034Orientation.signs 11 0x42314210321060b2b2602160614363406140631061b0))).map Grid.toRows)
private def box27034_4_gram100_run0 : Option (Grid 12) := box27034_4_gram100_run0Rows.map Grid.ofRows
private theorem box27034_4_gram100_run0_eq : (box27034_4_gram96_right.bind (run row27034Orientation.signs 11 0x42314210321060b2b2602160614363406140631061b0)) = box27034_4_gram100_run0 := by decide +kernel

private theorem box27034_4_gram100_run : box27034_4_gram96_right.bind (run row27034Orientation.signs 11 0x42314210321060b2b2602160614363406140631061b0) = box27034_4_gram100_run0 :=
  box27034_4_gram100_run0_eq

private def box27034_4_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram100_run0 0 0 0 11 (-8114392596348) false).map Grid.toRows)
private def box27034_4_gram100_left : Option (Grid 12) := box27034_4_gram100_leftRows.map Grid.ofRows
private theorem box27034_4_gram100_left_eq : splitChild? row27034Orientation.signs box27034_4_gram100_run0 0 0 0 11 (-8114392596348) false = box27034_4_gram100_left := by decide +kernel

private def box27034_4_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram100_run0 0 0 0 11 (-8114392596348) true).map Grid.toRows)
private def box27034_4_gram100_right : Option (Grid 12) := box27034_4_gram100_rightRows.map Grid.ofRows
private theorem box27034_4_gram100_right_eq : splitChild? row27034Orientation.signs box27034_4_gram100_run0 0 0 0 11 (-8114392596348) true = box27034_4_gram100_right := by decide +kernel

private def box27034_4_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram100_left.bind (run row27034Orientation.signs 5 0x642042969264426060b2))).map Grid.toRows)
private def box27034_4_gram101_run0 : Option (Grid 12) := box27034_4_gram101_run0Rows.map Grid.ofRows
private theorem box27034_4_gram101_run0_eq : (box27034_4_gram100_left.bind (run row27034Orientation.signs 5 0x642042969264426060b2)) = box27034_4_gram101_run0 := by decide +kernel

private theorem box27034_4_gram101_run : box27034_4_gram100_left.bind (run row27034Orientation.signs 5 0x642042969264426060b2) = box27034_4_gram101_run0 :=
  box27034_4_gram101_run0_eq

def box27034_4_gram101 : Tree 12 := .close 5 0x642042969264426060b2
private theorem box27034_4_gram101_checked : box27034_4_gram101.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram100_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram101_run (by decide +kernel)

private def box27034_4_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram100_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260))).map Grid.toRows)
private def box27034_4_gram102_run0 : Option (Grid 12) := box27034_4_gram102_run0Rows.map Grid.ofRows
private theorem box27034_4_gram102_run0_eq : (box27034_4_gram100_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260)) = box27034_4_gram102_run0 := by decide +kernel

private theorem box27034_4_gram102_run : box27034_4_gram100_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260) = box27034_4_gram102_run0 :=
  box27034_4_gram102_run0_eq

def box27034_4_gram102 : Tree 12 := .close 6 0x64204296926442b0b460b260
private theorem box27034_4_gram102_checked : box27034_4_gram102.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram100_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram102_run (by decide +kernel)

def box27034_4_gram100 : Tree 12 := .split 11 0x42314210321060b2b2602160614363406140631061b0 0 11 (-8114392596348) box27034_4_gram101 box27034_4_gram102
private theorem box27034_4_gram100_checked : box27034_4_gram100.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram96_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram100_run box27034_4_gram100_left_eq box27034_4_gram100_right_eq box27034_4_gram101_checked box27034_4_gram102_checked

def box27034_4_gram96 : Tree 12 := .split 2 0x42966140 0 6 (119286636049816) box27034_4_gram97 box27034_4_gram100
private theorem box27034_4_gram96_checked : box27034_4_gram96.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram95_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram96_run box27034_4_gram96_left_eq box27034_4_gram96_right_eq box27034_4_gram97_checked box27034_4_gram100_checked

private theorem box27034_4_gram103_run : box27034_4_gram95_right.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram95_right :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram95_right

private def box27034_4_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram95_right 0 0 0 6 (119286636049816) false).map Grid.toRows)
private def box27034_4_gram103_left : Option (Grid 12) := box27034_4_gram103_leftRows.map Grid.ofRows
private theorem box27034_4_gram103_left_eq : splitChild? row27034Orientation.signs box27034_4_gram95_right 0 0 0 6 (119286636049816) false = box27034_4_gram103_left := by decide +kernel

private def box27034_4_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram95_right 0 0 0 6 (119286636049816) true).map Grid.toRows)
private def box27034_4_gram103_right : Option (Grid 12) := box27034_4_gram103_rightRows.map Grid.ofRows
private theorem box27034_4_gram103_right_eq : splitChild? row27034Orientation.signs box27034_4_gram95_right 0 0 0 6 (119286636049816) true = box27034_4_gram103_right := by decide +kernel

private def box27034_4_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram103_left.bind (run row27034Orientation.signs 18 0xb054504154b0b450504154b0506165b0b460b4105061b451b16061405463614363406310))).map Grid.toRows)
private def box27034_4_gram104_run0 : Option (Grid 12) := box27034_4_gram104_run0Rows.map Grid.ofRows
private theorem box27034_4_gram104_run0_eq : (box27034_4_gram103_left.bind (run row27034Orientation.signs 18 0xb054504154b0b450504154b0506165b0b460b4105061b451b16061405463614363406310)) = box27034_4_gram104_run0 := by decide +kernel

private theorem box27034_4_gram104_run : box27034_4_gram103_left.bind (run row27034Orientation.signs 18 0xb054504154b0b450504154b0506165b0b460b4105061b451b16061405463614363406310) = box27034_4_gram104_run0 :=
  box27034_4_gram104_run0_eq

def box27034_4_gram104 : Tree 12 := .close 18 0xb054504154b0b450504154b0506165b0b460b4105061b451b16061405463614363406310
private theorem box27034_4_gram104_checked : box27034_4_gram104.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram103_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram104_run (by decide +kernel)

private def box27034_4_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram103_right.bind (run row27034Orientation.signs 11 0x4210506121606140614360b2b26063406310906461b0))).map Grid.toRows)
private def box27034_4_gram105_run0 : Option (Grid 12) := box27034_4_gram105_run0Rows.map Grid.ofRows
private theorem box27034_4_gram105_run0_eq : (box27034_4_gram103_right.bind (run row27034Orientation.signs 11 0x4210506121606140614360b2b26063406310906461b0)) = box27034_4_gram105_run0 := by decide +kernel

private theorem box27034_4_gram105_run : box27034_4_gram103_right.bind (run row27034Orientation.signs 11 0x4210506121606140614360b2b26063406310906461b0) = box27034_4_gram105_run0 :=
  box27034_4_gram105_run0_eq

private def box27034_4_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram105_run0 0 0 0 11 (-8114392596348) false).map Grid.toRows)
private def box27034_4_gram105_left : Option (Grid 12) := box27034_4_gram105_leftRows.map Grid.ofRows
private theorem box27034_4_gram105_left_eq : splitChild? row27034Orientation.signs box27034_4_gram105_run0 0 0 0 11 (-8114392596348) false = box27034_4_gram105_left := by decide +kernel

private def box27034_4_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram105_run0 0 0 0 11 (-8114392596348) true).map Grid.toRows)
private def box27034_4_gram105_right : Option (Grid 12) := box27034_4_gram105_rightRows.map Grid.ofRows
private theorem box27034_4_gram105_right_eq : splitChild? row27034Orientation.signs box27034_4_gram105_run0 0 0 0 11 (-8114392596348) true = box27034_4_gram105_right := by decide +kernel

private def box27034_4_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram105_left.bind (run row27034Orientation.signs 24 0x904393629062934190316340914360b29362934132b0b260b34092649164b46042606340614060b242b0b460b260b410))).map Grid.toRows)
private def box27034_4_gram106_run0 : Option (Grid 12) := box27034_4_gram106_run0Rows.map Grid.ofRows
private theorem box27034_4_gram106_run0_eq : (box27034_4_gram105_left.bind (run row27034Orientation.signs 24 0x904393629062934190316340914360b29362934132b0b260b34092649164b46042606340614060b242b0b460b260b410)) = box27034_4_gram106_run0 := by decide +kernel

private theorem box27034_4_gram106_run : box27034_4_gram105_left.bind (run row27034Orientation.signs 24 0x904393629062934190316340914360b29362934132b0b260b34092649164b46042606340614060b242b0b460b260b410) = box27034_4_gram106_run0 :=
  box27034_4_gram106_run0_eq

def box27034_4_gram106 : Tree 12 := .close 24 0x904393629062934190316340914360b29362934132b0b260b34092649164b46042606340614060b242b0b460b260b410
private theorem box27034_4_gram106_checked : box27034_4_gram106.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram105_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram106_run (by decide +kernel)

private def box27034_4_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram105_right.bind (run row27034Orientation.signs 14 0x4296926464b042b0b450504154b0b460b260b4105463506165b0b160))).map Grid.toRows)
private def box27034_4_gram107_run0 : Option (Grid 12) := box27034_4_gram107_run0Rows.map Grid.ofRows
private theorem box27034_4_gram107_run0_eq : (box27034_4_gram105_right.bind (run row27034Orientation.signs 14 0x4296926464b042b0b450504154b0b460b260b4105463506165b0b160)) = box27034_4_gram107_run0 := by decide +kernel

private theorem box27034_4_gram107_run : box27034_4_gram105_right.bind (run row27034Orientation.signs 14 0x4296926464b042b0b450504154b0b460b260b4105463506165b0b160) = box27034_4_gram107_run0 :=
  box27034_4_gram107_run0_eq

def box27034_4_gram107 : Tree 12 := .close 14 0x4296926464b042b0b450504154b0b460b260b4105463506165b0b160
private theorem box27034_4_gram107_checked : box27034_4_gram107.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram105_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram107_run (by decide +kernel)

def box27034_4_gram105 : Tree 12 := .split 11 0x4210506121606140614360b2b26063406310906461b0 0 11 (-8114392596348) box27034_4_gram106 box27034_4_gram107
private theorem box27034_4_gram105_checked : box27034_4_gram105.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram103_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram105_run box27034_4_gram105_left_eq box27034_4_gram105_right_eq box27034_4_gram106_checked box27034_4_gram107_checked

def box27034_4_gram103 : Tree 12 := .split 0 0x0 0 6 (119286636049816) box27034_4_gram104 box27034_4_gram105
private theorem box27034_4_gram103_checked : box27034_4_gram103.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram95_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram103_run box27034_4_gram103_left_eq box27034_4_gram103_right_eq box27034_4_gram104_checked box27034_4_gram105_checked

def box27034_4_gram95 : Tree 12 := .split 4 0x60b261b0b130b410 4 6 (-64837470614227) box27034_4_gram96 box27034_4_gram103
private theorem box27034_4_gram95_checked : box27034_4_gram95.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram83_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram95_run box27034_4_gram95_left_eq box27034_4_gram95_right_eq box27034_4_gram96_checked box27034_4_gram103_checked

def box27034_4_gram83 : Tree 12 := .split 0 0x0 0 11 (-31864332070739) box27034_4_gram84 box27034_4_gram95
private theorem box27034_4_gram83_checked : box27034_4_gram83.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram69_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram83_run box27034_4_gram83_left_eq box27034_4_gram83_right_eq box27034_4_gram84_checked box27034_4_gram95_checked

def box27034_4_gram69 : Tree 12 := .split 0 0x0 0 6 (85958733782075) box27034_4_gram70 box27034_4_gram83
theorem box27034_4_gram69_checked : box27034_4_gram69.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram69_run box27034_4_gram69_left_eq box27034_4_gram69_right_eq box27034_4_gram70_checked box27034_4_gram83_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
