module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

/-! # Gram checks for row 36647 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_11_gram566_run : box36647_11_gram468_right.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram468_right :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram468_right

private def box36647_11_gram566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram468_right 0 0 5 6 (149470853236539) false).map Grid.toRows)
private def box36647_11_gram566_left : Option (Grid 11) := box36647_11_gram566_leftRows.map Grid.ofRows
private theorem box36647_11_gram566_left_eq : splitChild? row36647Orientation.signs box36647_11_gram468_right 0 0 5 6 (149470853236539) false = box36647_11_gram566_left := by decide +kernel

private def box36647_11_gram566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram468_right 0 0 5 6 (149470853236539) true).map Grid.toRows)
private def box36647_11_gram566_right : Option (Grid 11) := box36647_11_gram566_rightRows.map Grid.ofRows
private theorem box36647_11_gram566_right_eq : splitChild? row36647Orientation.signs box36647_11_gram468_right 0 0 5 6 (149470853236539) true = box36647_11_gram566_right := by decide +kernel

private def box36647_11_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram566_left.bind (run row36647Orientation.signs 3 0x615221a5a265))).map Grid.toRows)
private def box36647_11_gram567_run0 : Option (Grid 11) := box36647_11_gram567_run0Rows.map Grid.ofRows
private theorem box36647_11_gram567_run0_eq : (box36647_11_gram566_left.bind (run row36647Orientation.signs 3 0x615221a5a265)) = box36647_11_gram567_run0 := by decide +kernel

private theorem box36647_11_gram567_run : box36647_11_gram566_left.bind (run row36647Orientation.signs 3 0x615221a5a265) = box36647_11_gram567_run0 :=
  box36647_11_gram567_run0_eq

private def box36647_11_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram567_run0 0 0 4 5 (74612961007904) false).map Grid.toRows)
private def box36647_11_gram567_left : Option (Grid 11) := box36647_11_gram567_leftRows.map Grid.ofRows
private theorem box36647_11_gram567_left_eq : splitChild? row36647Orientation.signs box36647_11_gram567_run0 0 0 4 5 (74612961007904) false = box36647_11_gram567_left := by decide +kernel

private def box36647_11_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram567_run0 0 0 4 5 (74612961007904) true).map Grid.toRows)
private def box36647_11_gram567_right : Option (Grid 11) := box36647_11_gram567_rightRows.map Grid.ofRows
private theorem box36647_11_gram567_right_eq : splitChild? row36647Orientation.signs box36647_11_gram567_run0 0 0 4 5 (74612961007904) true = box36647_11_gram567_right := by decide +kernel

private theorem box36647_11_gram568_run : box36647_11_gram567_left.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram567_left :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram567_left

private def box36647_11_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram567_left 0 0 4 6 (-124518222493662) false).map Grid.toRows)
private def box36647_11_gram568_left : Option (Grid 11) := box36647_11_gram568_leftRows.map Grid.ofRows
private theorem box36647_11_gram568_left_eq : splitChild? row36647Orientation.signs box36647_11_gram567_left 0 0 4 6 (-124518222493662) false = box36647_11_gram568_left := by decide +kernel

private def box36647_11_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram567_left 0 0 4 6 (-124518222493662) true).map Grid.toRows)
private def box36647_11_gram568_right : Option (Grid 11) := box36647_11_gram568_rightRows.map Grid.ofRows
private theorem box36647_11_gram568_right_eq : splitChild? row36647Orientation.signs box36647_11_gram567_left 0 0 4 6 (-124518222493662) true = box36647_11_gram568_right := by decide +kernel

private def box36647_11_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram568_left.bind (run row36647Orientation.signs 4 0x6194915442a69564))).map Grid.toRows)
private def box36647_11_gram569_run0 : Option (Grid 11) := box36647_11_gram569_run0Rows.map Grid.ofRows
private theorem box36647_11_gram569_run0_eq : (box36647_11_gram568_left.bind (run row36647Orientation.signs 4 0x6194915442a69564)) = box36647_11_gram569_run0 := by decide +kernel

private theorem box36647_11_gram569_run : box36647_11_gram568_left.bind (run row36647Orientation.signs 4 0x6194915442a69564) = box36647_11_gram569_run0 :=
  box36647_11_gram569_run0_eq

private def box36647_11_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram569_run0 0 0 5 6 (124518222493661) false).map Grid.toRows)
private def box36647_11_gram569_left : Option (Grid 11) := box36647_11_gram569_leftRows.map Grid.ofRows
private theorem box36647_11_gram569_left_eq : splitChild? row36647Orientation.signs box36647_11_gram569_run0 0 0 5 6 (124518222493661) false = box36647_11_gram569_left := by decide +kernel

private def box36647_11_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram569_run0 0 0 5 6 (124518222493661) true).map Grid.toRows)
private def box36647_11_gram569_right : Option (Grid 11) := box36647_11_gram569_rightRows.map Grid.ofRows
private theorem box36647_11_gram569_right_eq : splitChild? row36647Orientation.signs box36647_11_gram569_run0 0 0 5 6 (124518222493661) true = box36647_11_gram569_right := by decide +kernel

private def box36647_11_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram569_left.bind (run row36647Orientation.signs 5 0x425121a6a26542656152))).map Grid.toRows)
private def box36647_11_gram570_run0 : Option (Grid 11) := box36647_11_gram570_run0Rows.map Grid.ofRows
private theorem box36647_11_gram570_run0_eq : (box36647_11_gram569_left.bind (run row36647Orientation.signs 5 0x425121a6a26542656152)) = box36647_11_gram570_run0 := by decide +kernel

private theorem box36647_11_gram570_run : box36647_11_gram569_left.bind (run row36647Orientation.signs 5 0x425121a6a26542656152) = box36647_11_gram570_run0 :=
  box36647_11_gram570_run0_eq

def box36647_11_gram570 : Tree 11 := .close 5 0x425121a6a26542656152
private theorem box36647_11_gram570_checked : box36647_11_gram570.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram569_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram570_run (by decide +kernel)

private def box36647_11_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram569_right.bind (run row36647Orientation.signs 5 0x6542425121a6a2654265))).map Grid.toRows)
private def box36647_11_gram571_run0 : Option (Grid 11) := box36647_11_gram571_run0Rows.map Grid.ofRows
private theorem box36647_11_gram571_run0_eq : (box36647_11_gram569_right.bind (run row36647Orientation.signs 5 0x6542425121a6a2654265)) = box36647_11_gram571_run0 := by decide +kernel

private theorem box36647_11_gram571_run : box36647_11_gram569_right.bind (run row36647Orientation.signs 5 0x6542425121a6a2654265) = box36647_11_gram571_run0 :=
  box36647_11_gram571_run0_eq

def box36647_11_gram571 : Tree 11 := .close 5 0x6542425121a6a2654265
private theorem box36647_11_gram571_checked : box36647_11_gram571.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram569_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram571_run (by decide +kernel)

def box36647_11_gram569 : Tree 11 := .split 4 0x6194915442a69564 5 6 (124518222493661) box36647_11_gram570 box36647_11_gram571
private theorem box36647_11_gram569_checked : box36647_11_gram569.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram568_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram569_run box36647_11_gram569_left_eq box36647_11_gram569_right_eq box36647_11_gram570_checked box36647_11_gram571_checked

private def box36647_11_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram568_right.bind (run row36647Orientation.signs 7 0x6542425121a66194915442a69564))).map Grid.toRows)
private def box36647_11_gram572_run0 : Option (Grid 11) := box36647_11_gram572_run0Rows.map Grid.ofRows
private theorem box36647_11_gram572_run0_eq : (box36647_11_gram568_right.bind (run row36647Orientation.signs 7 0x6542425121a66194915442a69564)) = box36647_11_gram572_run0 := by decide +kernel

private theorem box36647_11_gram572_run : box36647_11_gram568_right.bind (run row36647Orientation.signs 7 0x6542425121a66194915442a69564) = box36647_11_gram572_run0 :=
  box36647_11_gram572_run0_eq

def box36647_11_gram572 : Tree 11 := .close 7 0x6542425121a66194915442a69564
private theorem box36647_11_gram572_checked : box36647_11_gram572.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram568_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram572_run (by decide +kernel)

def box36647_11_gram568 : Tree 11 := .split 0 0x0 4 6 (-124518222493662) box36647_11_gram569 box36647_11_gram572
private theorem box36647_11_gram568_checked : box36647_11_gram568.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram567_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram568_run box36647_11_gram568_left_eq box36647_11_gram568_right_eq box36647_11_gram569_checked box36647_11_gram572_checked

private theorem box36647_11_gram573_run : box36647_11_gram567_right.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram567_right :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram567_right

private def box36647_11_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram567_right 0 0 4 6 (-124518222493662) false).map Grid.toRows)
private def box36647_11_gram573_left : Option (Grid 11) := box36647_11_gram573_leftRows.map Grid.ofRows
private theorem box36647_11_gram573_left_eq : splitChild? row36647Orientation.signs box36647_11_gram567_right 0 0 4 6 (-124518222493662) false = box36647_11_gram573_left := by decide +kernel

private def box36647_11_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram567_right 0 0 4 6 (-124518222493662) true).map Grid.toRows)
private def box36647_11_gram573_right : Option (Grid 11) := box36647_11_gram573_rightRows.map Grid.ofRows
private theorem box36647_11_gram573_right_eq : splitChild? row36647Orientation.signs box36647_11_gram567_right 0 0 4 6 (-124518222493662) true = box36647_11_gram573_right := by decide +kernel

private theorem box36647_11_gram574_run : box36647_11_gram573_left.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram573_left :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram573_left

private def box36647_11_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram573_left 0 0 5 6 (124518222493661) false).map Grid.toRows)
private def box36647_11_gram574_left : Option (Grid 11) := box36647_11_gram574_leftRows.map Grid.ofRows
private theorem box36647_11_gram574_left_eq : splitChild? row36647Orientation.signs box36647_11_gram573_left 0 0 5 6 (124518222493661) false = box36647_11_gram574_left := by decide +kernel

private def box36647_11_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram573_left 0 0 5 6 (124518222493661) true).map Grid.toRows)
private def box36647_11_gram574_right : Option (Grid 11) := box36647_11_gram574_rightRows.map Grid.ofRows
private theorem box36647_11_gram574_right_eq : splitChild? row36647Orientation.signs box36647_11_gram573_left 0 0 5 6 (124518222493661) true = box36647_11_gram574_right := by decide +kernel

private def box36647_11_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram574_left.bind (run row36647Orientation.signs 8 0x425121a642656194915442a6a2659564))).map Grid.toRows)
private def box36647_11_gram575_run0 : Option (Grid 11) := box36647_11_gram575_run0Rows.map Grid.ofRows
private theorem box36647_11_gram575_run0_eq : (box36647_11_gram574_left.bind (run row36647Orientation.signs 8 0x425121a642656194915442a6a2659564)) = box36647_11_gram575_run0 := by decide +kernel

private theorem box36647_11_gram575_run : box36647_11_gram574_left.bind (run row36647Orientation.signs 8 0x425121a642656194915442a6a2659564) = box36647_11_gram575_run0 :=
  box36647_11_gram575_run0_eq

def box36647_11_gram575 : Tree 11 := .close 8 0x425121a642656194915442a6a2659564
private theorem box36647_11_gram575_checked : box36647_11_gram575.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram574_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram575_run (by decide +kernel)

private def box36647_11_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram574_right.bind (run row36647Orientation.signs 8 0x52645462645265424265429692a1a964a45242a69154a452425142a621a5a2659564))).map Grid.toRows)
private def box36647_11_gram576_run0 : Option (Grid 11) := box36647_11_gram576_run0Rows.map Grid.ofRows
private theorem box36647_11_gram576_run0_eq : (box36647_11_gram574_right.bind (run row36647Orientation.signs 8 0x52645462645265424265429692a1a964a45242a69154a452425142a621a5a2659564)) = box36647_11_gram576_run0 := by decide +kernel

private def box36647_11_gram576_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram576_run0.bind (run row36647Orientation.signs 8 0x52645462645265424265429692a1a964a452))).map Grid.toRows)
private def box36647_11_gram576_run8 : Option (Grid 11) := box36647_11_gram576_run8Rows.map Grid.ofRows
private theorem box36647_11_gram576_run8_eq : (box36647_11_gram576_run0.bind (run row36647Orientation.signs 8 0x52645462645265424265429692a1a964a452)) = box36647_11_gram576_run8 := by decide +kernel

private def box36647_11_gram576_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram576_run8.bind (run row36647Orientation.signs 1 0x5264))).map Grid.toRows)
private def box36647_11_gram576_run16 : Option (Grid 11) := box36647_11_gram576_run16Rows.map Grid.ofRows
private theorem box36647_11_gram576_run16_eq : (box36647_11_gram576_run8.bind (run row36647Orientation.signs 1 0x5264)) = box36647_11_gram576_run16 := by decide +kernel

private theorem box36647_11_gram576_run : box36647_11_gram574_right.bind (run row36647Orientation.signs 17 0x52645462645265424265429692a1a964a45242a69154a452425142a621a5a2659564) = box36647_11_gram576_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x52645462645265424265429692a1a964a45242a69154a452425142a621a5a2659564 box36647_11_gram576_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x52645462645265424265429692a1a964a452 box36647_11_gram576_run8_eq (box36647_11_gram576_run16_eq))

def box36647_11_gram576 : Tree 11 := .close 17 0x52645462645265424265429692a1a964a45242a69154a452425142a621a5a2659564
private theorem box36647_11_gram576_checked : box36647_11_gram576.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram574_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram576_run (by decide +kernel)

def box36647_11_gram574 : Tree 11 := .split 0 0x0 5 6 (124518222493661) box36647_11_gram575 box36647_11_gram576
private theorem box36647_11_gram574_checked : box36647_11_gram574.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram573_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram574_run box36647_11_gram574_left_eq box36647_11_gram574_right_eq box36647_11_gram575_checked box36647_11_gram576_checked

private def box36647_11_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram573_right.bind (run row36647Orientation.signs 4 0x6194915442a69564))).map Grid.toRows)
private def box36647_11_gram577_run0 : Option (Grid 11) := box36647_11_gram577_run0Rows.map Grid.ofRows
private theorem box36647_11_gram577_run0_eq : (box36647_11_gram573_right.bind (run row36647Orientation.signs 4 0x6194915442a69564)) = box36647_11_gram577_run0 := by decide +kernel

private theorem box36647_11_gram577_run : box36647_11_gram573_right.bind (run row36647Orientation.signs 4 0x6194915442a69564) = box36647_11_gram577_run0 :=
  box36647_11_gram577_run0_eq

private def box36647_11_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram577_run0 0 0 5 6 (124518222493661) false).map Grid.toRows)
private def box36647_11_gram577_left : Option (Grid 11) := box36647_11_gram577_leftRows.map Grid.ofRows
private theorem box36647_11_gram577_left_eq : splitChild? row36647Orientation.signs box36647_11_gram577_run0 0 0 5 6 (124518222493661) false = box36647_11_gram577_left := by decide +kernel

private def box36647_11_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram577_run0 0 0 5 6 (124518222493661) true).map Grid.toRows)
private def box36647_11_gram577_right : Option (Grid 11) := box36647_11_gram577_rightRows.map Grid.ofRows
private theorem box36647_11_gram577_right_eq : splitChild? row36647Orientation.signs box36647_11_gram577_run0 0 0 5 6 (124518222493661) true = box36647_11_gram577_right := by decide +kernel

private def box36647_11_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram577_left.bind (run row36647Orientation.signs 4 0x425121a6a2654265))).map Grid.toRows)
private def box36647_11_gram578_run0 : Option (Grid 11) := box36647_11_gram578_run0Rows.map Grid.ofRows
private theorem box36647_11_gram578_run0_eq : (box36647_11_gram577_left.bind (run row36647Orientation.signs 4 0x425121a6a2654265)) = box36647_11_gram578_run0 := by decide +kernel

private theorem box36647_11_gram578_run : box36647_11_gram577_left.bind (run row36647Orientation.signs 4 0x425121a6a2654265) = box36647_11_gram578_run0 :=
  box36647_11_gram578_run0_eq

def box36647_11_gram578 : Tree 11 := .close 4 0x425121a6a2654265
private theorem box36647_11_gram578_checked : box36647_11_gram578.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram577_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram578_run (by decide +kernel)

private def box36647_11_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram577_right.bind (run row36647Orientation.signs 4 0x425121a5a2654265))).map Grid.toRows)
private def box36647_11_gram579_run0 : Option (Grid 11) := box36647_11_gram579_run0Rows.map Grid.ofRows
private theorem box36647_11_gram579_run0_eq : (box36647_11_gram577_right.bind (run row36647Orientation.signs 4 0x425121a5a2654265)) = box36647_11_gram579_run0 := by decide +kernel

private theorem box36647_11_gram579_run : box36647_11_gram577_right.bind (run row36647Orientation.signs 4 0x425121a5a2654265) = box36647_11_gram579_run0 :=
  box36647_11_gram579_run0_eq

def box36647_11_gram579 : Tree 11 := .close 4 0x425121a5a2654265
private theorem box36647_11_gram579_checked : box36647_11_gram579.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram577_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram579_run (by decide +kernel)

def box36647_11_gram577 : Tree 11 := .split 4 0x6194915442a69564 5 6 (124518222493661) box36647_11_gram578 box36647_11_gram579
private theorem box36647_11_gram577_checked : box36647_11_gram577.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram573_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram577_run box36647_11_gram577_left_eq box36647_11_gram577_right_eq box36647_11_gram578_checked box36647_11_gram579_checked

def box36647_11_gram573 : Tree 11 := .split 0 0x0 4 6 (-124518222493662) box36647_11_gram574 box36647_11_gram577
private theorem box36647_11_gram573_checked : box36647_11_gram573.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram567_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram573_run box36647_11_gram573_left_eq box36647_11_gram573_right_eq box36647_11_gram574_checked box36647_11_gram577_checked

def box36647_11_gram567 : Tree 11 := .split 3 0x615221a5a265 4 5 (74612961007904) box36647_11_gram568 box36647_11_gram573
private theorem box36647_11_gram567_checked : box36647_11_gram567.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram566_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram567_run box36647_11_gram567_left_eq box36647_11_gram567_right_eq box36647_11_gram568_checked box36647_11_gram573_checked

private def box36647_11_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram566_right.bind (run row36647Orientation.signs 8 0x215050626052506260529276a265506276526052))).map Grid.toRows)
private def box36647_11_gram580_run0 : Option (Grid 11) := box36647_11_gram580_run0Rows.map Grid.ofRows
private theorem box36647_11_gram580_run0_eq : (box36647_11_gram566_right.bind (run row36647Orientation.signs 8 0x215050626052506260529276a265506276526052)) = box36647_11_gram580_run0 := by decide +kernel

private def box36647_11_gram580_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram580_run0.bind (run row36647Orientation.signs 2 0x21505062))).map Grid.toRows)
private def box36647_11_gram580_run8 : Option (Grid 11) := box36647_11_gram580_run8Rows.map Grid.ofRows
private theorem box36647_11_gram580_run8_eq : (box36647_11_gram580_run0.bind (run row36647Orientation.signs 2 0x21505062)) = box36647_11_gram580_run8 := by decide +kernel

private theorem box36647_11_gram580_run : box36647_11_gram566_right.bind (run row36647Orientation.signs 10 0x215050626052506260529276a265506276526052) = box36647_11_gram580_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x215050626052506260529276a265506276526052 box36647_11_gram580_run0_eq (box36647_11_gram580_run8_eq)

private def box36647_11_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram580_run8 0 0 4 5 (74612961007904) false).map Grid.toRows)
private def box36647_11_gram580_left : Option (Grid 11) := box36647_11_gram580_leftRows.map Grid.ofRows
private theorem box36647_11_gram580_left_eq : splitChild? row36647Orientation.signs box36647_11_gram580_run8 0 0 4 5 (74612961007904) false = box36647_11_gram580_left := by decide +kernel

private def box36647_11_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram580_run8 0 0 4 5 (74612961007904) true).map Grid.toRows)
private def box36647_11_gram580_right : Option (Grid 11) := box36647_11_gram580_rightRows.map Grid.ofRows
private theorem box36647_11_gram580_right_eq : splitChild? row36647Orientation.signs box36647_11_gram580_run8 0 0 4 5 (74612961007904) true = box36647_11_gram580_right := by decide +kernel

private def box36647_11_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram580_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_11_gram581_run0 : Option (Grid 11) := box36647_11_gram581_run0Rows.map Grid.ofRows
private theorem box36647_11_gram581_run0_eq : (box36647_11_gram580_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_11_gram581_run0 := by decide +kernel

private theorem box36647_11_gram581_run : box36647_11_gram580_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_11_gram581_run0 :=
  box36647_11_gram581_run0_eq

private def box36647_11_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram581_run0 0 0 4 6 (-124518222493662) false).map Grid.toRows)
private def box36647_11_gram581_left : Option (Grid 11) := box36647_11_gram581_leftRows.map Grid.ofRows
private theorem box36647_11_gram581_left_eq : splitChild? row36647Orientation.signs box36647_11_gram581_run0 0 0 4 6 (-124518222493662) false = box36647_11_gram581_left := by decide +kernel

private def box36647_11_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram581_run0 0 0 4 6 (-124518222493662) true).map Grid.toRows)
private def box36647_11_gram581_right : Option (Grid 11) := box36647_11_gram581_rightRows.map Grid.ofRows
private theorem box36647_11_gram581_right_eq : splitChild? row36647Orientation.signs box36647_11_gram581_run0 0 0 4 6 (-124518222493662) true = box36647_11_gram581_right := by decide +kernel

private def box36647_11_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram581_left.bind (run row36647Orientation.signs 3 0x9154a9649564))).map Grid.toRows)
private def box36647_11_gram582_run0 : Option (Grid 11) := box36647_11_gram582_run0Rows.map Grid.ofRows
private theorem box36647_11_gram582_run0_eq : (box36647_11_gram581_left.bind (run row36647Orientation.signs 3 0x9154a9649564)) = box36647_11_gram582_run0 := by decide +kernel

private theorem box36647_11_gram582_run : box36647_11_gram581_left.bind (run row36647Orientation.signs 3 0x9154a9649564) = box36647_11_gram582_run0 :=
  box36647_11_gram582_run0_eq

private def box36647_11_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram582_run0 0 0 5 6 (174423483979417) false).map Grid.toRows)
private def box36647_11_gram582_left : Option (Grid 11) := box36647_11_gram582_leftRows.map Grid.ofRows
private theorem box36647_11_gram582_left_eq : splitChild? row36647Orientation.signs box36647_11_gram582_run0 0 0 5 6 (174423483979417) false = box36647_11_gram582_left := by decide +kernel

private def box36647_11_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram582_run0 0 0 5 6 (174423483979417) true).map Grid.toRows)
private def box36647_11_gram582_right : Option (Grid 11) := box36647_11_gram582_rightRows.map Grid.ofRows
private theorem box36647_11_gram582_right_eq : splitChild? row36647Orientation.signs box36647_11_gram582_run0 0 0 5 6 (174423483979417) true = box36647_11_gram582_right := by decide +kernel

private def box36647_11_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram582_left.bind (run row36647Orientation.signs 8 0x52645462426564526542426542969254429692a1425121a5a265))).map Grid.toRows)
private def box36647_11_gram583_run0 : Option (Grid 11) := box36647_11_gram583_run0Rows.map Grid.ofRows
private theorem box36647_11_gram583_run0_eq : (box36647_11_gram582_left.bind (run row36647Orientation.signs 8 0x52645462426564526542426542969254429692a1425121a5a265)) = box36647_11_gram583_run0 := by decide +kernel

private def box36647_11_gram583_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram583_run0.bind (run row36647Orientation.signs 5 0x52645462426564526542))).map Grid.toRows)
private def box36647_11_gram583_run8 : Option (Grid 11) := box36647_11_gram583_run8Rows.map Grid.ofRows
private theorem box36647_11_gram583_run8_eq : (box36647_11_gram583_run0.bind (run row36647Orientation.signs 5 0x52645462426564526542)) = box36647_11_gram583_run8 := by decide +kernel

private theorem box36647_11_gram583_run : box36647_11_gram582_left.bind (run row36647Orientation.signs 13 0x52645462426564526542426542969254429692a1425121a5a265) = box36647_11_gram583_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x52645462426564526542426542969254429692a1425121a5a265 box36647_11_gram583_run0_eq (box36647_11_gram583_run8_eq)

def box36647_11_gram583 : Tree 11 := .close 13 0x52645462426564526542426542969254429692a1425121a5a265
private theorem box36647_11_gram583_checked : box36647_11_gram583.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram582_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram583_run (by decide +kernel)

private def box36647_11_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram582_right.bind (run row36647Orientation.signs 8 0x429692649254429692a1a9649154a4524251429621a5a2659564))).map Grid.toRows)
private def box36647_11_gram584_run0 : Option (Grid 11) := box36647_11_gram584_run0Rows.map Grid.ofRows
private theorem box36647_11_gram584_run0_eq : (box36647_11_gram582_right.bind (run row36647Orientation.signs 8 0x429692649254429692a1a9649154a4524251429621a5a2659564)) = box36647_11_gram584_run0 := by decide +kernel

private def box36647_11_gram584_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram584_run0.bind (run row36647Orientation.signs 5 0x429692649254429692a1))).map Grid.toRows)
private def box36647_11_gram584_run8 : Option (Grid 11) := box36647_11_gram584_run8Rows.map Grid.ofRows
private theorem box36647_11_gram584_run8_eq : (box36647_11_gram584_run0.bind (run row36647Orientation.signs 5 0x429692649254429692a1)) = box36647_11_gram584_run8 := by decide +kernel

private theorem box36647_11_gram584_run : box36647_11_gram582_right.bind (run row36647Orientation.signs 13 0x429692649254429692a1a9649154a4524251429621a5a2659564) = box36647_11_gram584_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x429692649254429692a1a9649154a4524251429621a5a2659564 box36647_11_gram584_run0_eq (box36647_11_gram584_run8_eq)

def box36647_11_gram584 : Tree 11 := .close 13 0x429692649254429692a1a9649154a4524251429621a5a2659564
private theorem box36647_11_gram584_checked : box36647_11_gram584.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram582_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram584_run (by decide +kernel)

def box36647_11_gram582 : Tree 11 := .split 3 0x9154a9649564 5 6 (174423483979417) box36647_11_gram583 box36647_11_gram584
private theorem box36647_11_gram582_checked : box36647_11_gram582.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram581_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram582_run box36647_11_gram582_left_eq box36647_11_gram582_right_eq box36647_11_gram583_checked box36647_11_gram584_checked

private def box36647_11_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram581_right.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_11_gram585_run0 : Option (Grid 11) := box36647_11_gram585_run0Rows.map Grid.ofRows
private theorem box36647_11_gram585_run0_eq : (box36647_11_gram581_right.bind (run row36647Orientation.signs 1 0x4296)) = box36647_11_gram585_run0 := by decide +kernel

private theorem box36647_11_gram585_run : box36647_11_gram581_right.bind (run row36647Orientation.signs 1 0x4296) = box36647_11_gram585_run0 :=
  box36647_11_gram585_run0_eq

private def box36647_11_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram585_run0 0 0 5 6 (174423483979417) false).map Grid.toRows)
private def box36647_11_gram585_left : Option (Grid 11) := box36647_11_gram585_leftRows.map Grid.ofRows
private theorem box36647_11_gram585_left_eq : splitChild? row36647Orientation.signs box36647_11_gram585_run0 0 0 5 6 (174423483979417) false = box36647_11_gram585_left := by decide +kernel

private def box36647_11_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram585_run0 0 0 5 6 (174423483979417) true).map Grid.toRows)
private def box36647_11_gram585_right : Option (Grid 11) := box36647_11_gram585_rightRows.map Grid.ofRows
private theorem box36647_11_gram585_right_eq : splitChild? row36647Orientation.signs box36647_11_gram585_run0 0 0 5 6 (174423483979417) true = box36647_11_gram585_right := by decide +kernel

private def box36647_11_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram585_left.bind (run row36647Orientation.signs 4 0x654242a6a465a265))).map Grid.toRows)
private def box36647_11_gram586_run0 : Option (Grid 11) := box36647_11_gram586_run0Rows.map Grid.ofRows
private theorem box36647_11_gram586_run0_eq : (box36647_11_gram585_left.bind (run row36647Orientation.signs 4 0x654242a6a465a265)) = box36647_11_gram586_run0 := by decide +kernel

private theorem box36647_11_gram586_run : box36647_11_gram585_left.bind (run row36647Orientation.signs 4 0x654242a6a465a265) = box36647_11_gram586_run0 :=
  box36647_11_gram586_run0_eq

def box36647_11_gram586 : Tree 11 := .close 4 0x654242a6a465a265
private theorem box36647_11_gram586_checked : box36647_11_gram586.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram585_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram586_run (by decide +kernel)

private def box36647_11_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram585_right.bind (run row36647Orientation.signs 8 0x62545462645265424251427621a5a26574627652))).map Grid.toRows)
private def box36647_11_gram587_run0 : Option (Grid 11) := box36647_11_gram587_run0Rows.map Grid.ofRows
private theorem box36647_11_gram587_run0_eq : (box36647_11_gram585_right.bind (run row36647Orientation.signs 8 0x62545462645265424251427621a5a26574627652)) = box36647_11_gram587_run0 := by decide +kernel

private def box36647_11_gram587_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram587_run0.bind (run row36647Orientation.signs 2 0x62545462))).map Grid.toRows)
private def box36647_11_gram587_run8 : Option (Grid 11) := box36647_11_gram587_run8Rows.map Grid.ofRows
private theorem box36647_11_gram587_run8_eq : (box36647_11_gram587_run0.bind (run row36647Orientation.signs 2 0x62545462)) = box36647_11_gram587_run8 := by decide +kernel

private theorem box36647_11_gram587_run : box36647_11_gram585_right.bind (run row36647Orientation.signs 10 0x62545462645265424251427621a5a26574627652) = box36647_11_gram587_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x62545462645265424251427621a5a26574627652 box36647_11_gram587_run0_eq (box36647_11_gram587_run8_eq)

def box36647_11_gram587 : Tree 11 := .close 10 0x62545462645265424251427621a5a26574627652
private theorem box36647_11_gram587_checked : box36647_11_gram587.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram585_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram587_run (by decide +kernel)

def box36647_11_gram585 : Tree 11 := .split 1 0x4296 5 6 (174423483979417) box36647_11_gram586 box36647_11_gram587
private theorem box36647_11_gram585_checked : box36647_11_gram585.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram581_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram585_run box36647_11_gram585_left_eq box36647_11_gram585_right_eq box36647_11_gram586_checked box36647_11_gram587_checked

def box36647_11_gram581 : Tree 11 := .split 1 0x4251 4 6 (-124518222493662) box36647_11_gram582 box36647_11_gram585
private theorem box36647_11_gram581_checked : box36647_11_gram581.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram580_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram581_run box36647_11_gram581_left_eq box36647_11_gram581_right_eq box36647_11_gram582_checked box36647_11_gram585_checked

private def box36647_11_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram580_right.bind (run row36647Orientation.signs 2 0xa4514251))).map Grid.toRows)
private def box36647_11_gram588_run0 : Option (Grid 11) := box36647_11_gram588_run0Rows.map Grid.ofRows
private theorem box36647_11_gram588_run0_eq : (box36647_11_gram580_right.bind (run row36647Orientation.signs 2 0xa4514251)) = box36647_11_gram588_run0 := by decide +kernel

private theorem box36647_11_gram588_run : box36647_11_gram580_right.bind (run row36647Orientation.signs 2 0xa4514251) = box36647_11_gram588_run0 :=
  box36647_11_gram588_run0_eq

private def box36647_11_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram588_run0 0 0 4 6 (-124518222493662) false).map Grid.toRows)
private def box36647_11_gram588_left : Option (Grid 11) := box36647_11_gram588_leftRows.map Grid.ofRows
private theorem box36647_11_gram588_left_eq : splitChild? row36647Orientation.signs box36647_11_gram588_run0 0 0 4 6 (-124518222493662) false = box36647_11_gram588_left := by decide +kernel

private def box36647_11_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram588_run0 0 0 4 6 (-124518222493662) true).map Grid.toRows)
private def box36647_11_gram588_right : Option (Grid 11) := box36647_11_gram588_rightRows.map Grid.ofRows
private theorem box36647_11_gram588_right_eq : splitChild? row36647Orientation.signs box36647_11_gram588_run0 0 0 4 6 (-124518222493662) true = box36647_11_gram588_right := by decide +kernel

private def box36647_11_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram588_left.bind (run row36647Orientation.signs 8 0x21a94296a964925491549562a452425121a94296a9649254a452425121a94296a9649254a45242969254429692544296925492a1a964a452429692a1a964a452429692a19154a9649564))).map Grid.toRows)
private def box36647_11_gram589_run0 : Option (Grid 11) := box36647_11_gram589_run0Rows.map Grid.ofRows
private theorem box36647_11_gram589_run0_eq : (box36647_11_gram588_left.bind (run row36647Orientation.signs 8 0x21a94296a964925491549562a452425121a94296a9649254a452425121a94296a9649254a45242969254429692544296925492a1a964a452429692a1a964a452429692a19154a9649564)) = box36647_11_gram589_run0 := by decide +kernel

private def box36647_11_gram589_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram589_run0.bind (run row36647Orientation.signs 8 0x21a94296a964925491549562a452425121a94296a9649254a452425121a94296a9649254a45242969254429692544296925492a1a964a4524296))).map Grid.toRows)
private def box36647_11_gram589_run8 : Option (Grid 11) := box36647_11_gram589_run8Rows.map Grid.ofRows
private theorem box36647_11_gram589_run8_eq : (box36647_11_gram589_run0.bind (run row36647Orientation.signs 8 0x21a94296a964925491549562a452425121a94296a9649254a452425121a94296a9649254a45242969254429692544296925492a1a964a4524296)) = box36647_11_gram589_run8 := by decide +kernel

private def box36647_11_gram589_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram589_run8.bind (run row36647Orientation.signs 8 0x21a94296a964925491549562a452425121a94296a9649254a452425121a94296a9649254a45242969254))).map Grid.toRows)
private def box36647_11_gram589_run16 : Option (Grid 11) := box36647_11_gram589_run16Rows.map Grid.ofRows
private theorem box36647_11_gram589_run16_eq : (box36647_11_gram589_run8.bind (run row36647Orientation.signs 8 0x21a94296a964925491549562a452425121a94296a9649254a452425121a94296a9649254a45242969254)) = box36647_11_gram589_run16 := by decide +kernel

private def box36647_11_gram589_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram589_run16.bind (run row36647Orientation.signs 8 0x21a94296a964925491549562a452425121a94296a9649254a452))).map Grid.toRows)
private def box36647_11_gram589_run24 : Option (Grid 11) := box36647_11_gram589_run24Rows.map Grid.ofRows
private theorem box36647_11_gram589_run24_eq : (box36647_11_gram589_run16.bind (run row36647Orientation.signs 8 0x21a94296a964925491549562a452425121a94296a9649254a452)) = box36647_11_gram589_run24 := by decide +kernel

private def box36647_11_gram589_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram589_run24.bind (run row36647Orientation.signs 5 0x21a94296a96492549154))).map Grid.toRows)
private def box36647_11_gram589_run32 : Option (Grid 11) := box36647_11_gram589_run32Rows.map Grid.ofRows
private theorem box36647_11_gram589_run32_eq : (box36647_11_gram589_run24.bind (run row36647Orientation.signs 5 0x21a94296a96492549154)) = box36647_11_gram589_run32 := by decide +kernel

private theorem box36647_11_gram589_run : box36647_11_gram588_left.bind (run row36647Orientation.signs 37 0x21a94296a964925491549562a452425121a94296a9649254a452425121a94296a9649254a45242969254429692544296925492a1a964a452429692a1a964a452429692a19154a9649564) = box36647_11_gram589_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x21a94296a964925491549562a452425121a94296a9649254a452425121a94296a9649254a45242969254429692544296925492a1a964a452429692a1a964a452429692a19154a9649564 box36647_11_gram589_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x21a94296a964925491549562a452425121a94296a9649254a452425121a94296a9649254a45242969254429692544296925492a1a964a4524296 box36647_11_gram589_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x21a94296a964925491549562a452425121a94296a9649254a452425121a94296a9649254a45242969254 box36647_11_gram589_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x21a94296a964925491549562a452425121a94296a9649254a452 box36647_11_gram589_run24_eq (box36647_11_gram589_run32_eq))))

private def box36647_11_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram589_run32 0 0 5 6 (174423483979417) false).map Grid.toRows)
private def box36647_11_gram589_left : Option (Grid 11) := box36647_11_gram589_leftRows.map Grid.ofRows
private theorem box36647_11_gram589_left_eq : splitChild? row36647Orientation.signs box36647_11_gram589_run32 0 0 5 6 (174423483979417) false = box36647_11_gram589_left := by decide +kernel

private def box36647_11_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram589_run32 0 0 5 6 (174423483979417) true).map Grid.toRows)
private def box36647_11_gram589_right : Option (Grid 11) := box36647_11_gram589_rightRows.map Grid.ofRows
private theorem box36647_11_gram589_right_eq : splitChild? row36647Orientation.signs box36647_11_gram589_run32 0 0 5 6 (174423483979417) true = box36647_11_gram589_right := by decide +kernel

private def box36647_11_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram589_left.bind (run row36647Orientation.signs 6 0x429692649254956295424251))).map Grid.toRows)
private def box36647_11_gram590_run0 : Option (Grid 11) := box36647_11_gram590_run0Rows.map Grid.ofRows
private theorem box36647_11_gram590_run0_eq : (box36647_11_gram589_left.bind (run row36647Orientation.signs 6 0x429692649254956295424251)) = box36647_11_gram590_run0 := by decide +kernel

private theorem box36647_11_gram590_run : box36647_11_gram589_left.bind (run row36647Orientation.signs 6 0x429692649254956295424251) = box36647_11_gram590_run0 :=
  box36647_11_gram590_run0_eq

def box36647_11_gram590 : Tree 11 := .close 6 0x429692649254956295424251
private theorem box36647_11_gram590_checked : box36647_11_gram590.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram589_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram590_run (by decide +kernel)

private def box36647_11_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram589_right.bind (run row36647Orientation.signs 5 0x42969264925495624251))).map Grid.toRows)
private def box36647_11_gram591_run0 : Option (Grid 11) := box36647_11_gram591_run0Rows.map Grid.ofRows
private theorem box36647_11_gram591_run0_eq : (box36647_11_gram589_right.bind (run row36647Orientation.signs 5 0x42969264925495624251)) = box36647_11_gram591_run0 := by decide +kernel

private theorem box36647_11_gram591_run : box36647_11_gram589_right.bind (run row36647Orientation.signs 5 0x42969264925495624251) = box36647_11_gram591_run0 :=
  box36647_11_gram591_run0_eq

def box36647_11_gram591 : Tree 11 := .close 5 0x42969264925495624251
private theorem box36647_11_gram591_checked : box36647_11_gram591.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram589_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram591_run (by decide +kernel)

def box36647_11_gram589 : Tree 11 := .split 37 0x21a94296a964925491549562a452425121a94296a9649254a452425121a94296a9649254a45242969254429692544296925492a1a964a452429692a1a964a452429692a19154a9649564 5 6 (174423483979417) box36647_11_gram590 box36647_11_gram591
private theorem box36647_11_gram589_checked : box36647_11_gram589.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram588_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram589_run box36647_11_gram589_left_eq box36647_11_gram589_right_eq box36647_11_gram590_checked box36647_11_gram591_checked

private def box36647_11_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram588_right.bind (run row36647Orientation.signs 2 0xa4524296))).map Grid.toRows)
private def box36647_11_gram592_run0 : Option (Grid 11) := box36647_11_gram592_run0Rows.map Grid.ofRows
private theorem box36647_11_gram592_run0_eq : (box36647_11_gram588_right.bind (run row36647Orientation.signs 2 0xa4524296)) = box36647_11_gram592_run0 := by decide +kernel

private theorem box36647_11_gram592_run : box36647_11_gram588_right.bind (run row36647Orientation.signs 2 0xa4524296) = box36647_11_gram592_run0 :=
  box36647_11_gram592_run0_eq

private def box36647_11_gram592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram592_run0 0 0 5 6 (174423483979417) false).map Grid.toRows)
private def box36647_11_gram592_left : Option (Grid 11) := box36647_11_gram592_leftRows.map Grid.ofRows
private theorem box36647_11_gram592_left_eq : splitChild? row36647Orientation.signs box36647_11_gram592_run0 0 0 5 6 (174423483979417) false = box36647_11_gram592_left := by decide +kernel

private def box36647_11_gram592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram592_run0 0 0 5 6 (174423483979417) true).map Grid.toRows)
private def box36647_11_gram592_right : Option (Grid 11) := box36647_11_gram592_rightRows.map Grid.ofRows
private theorem box36647_11_gram592_right_eq : splitChild? row36647Orientation.signs box36647_11_gram592_run0 0 0 5 6 (174423483979417) true = box36647_11_gram592_right := by decide +kernel

private def box36647_11_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram592_left.bind (run row36647Orientation.signs 8 0x429692a4a964a462a452425142a621a5a465a265))).map Grid.toRows)
private def box36647_11_gram593_run0 : Option (Grid 11) := box36647_11_gram593_run0Rows.map Grid.ofRows
private theorem box36647_11_gram593_run0_eq : (box36647_11_gram592_left.bind (run row36647Orientation.signs 8 0x429692a4a964a462a452425142a621a5a465a265)) = box36647_11_gram593_run0 := by decide +kernel

private def box36647_11_gram593_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram593_run0.bind (run row36647Orientation.signs 2 0x429692a4))).map Grid.toRows)
private def box36647_11_gram593_run8 : Option (Grid 11) := box36647_11_gram593_run8Rows.map Grid.ofRows
private theorem box36647_11_gram593_run8_eq : (box36647_11_gram593_run0.bind (run row36647Orientation.signs 2 0x429692a4)) = box36647_11_gram593_run8 := by decide +kernel

private theorem box36647_11_gram593_run : box36647_11_gram592_left.bind (run row36647Orientation.signs 10 0x429692a4a964a462a452425142a621a5a465a265) = box36647_11_gram593_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x429692a4a964a462a452425142a621a5a465a265 box36647_11_gram593_run0_eq (box36647_11_gram593_run8_eq)

def box36647_11_gram593 : Tree 11 := .close 10 0x429692a4a964a462a452425142a621a5a465a265
private theorem box36647_11_gram593_checked : box36647_11_gram593.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram592_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram593_run (by decide +kernel)

private def box36647_11_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram592_right.bind (run row36647Orientation.signs 7 0x72644251427621a5a26574627652))).map Grid.toRows)
private def box36647_11_gram594_run0 : Option (Grid 11) := box36647_11_gram594_run0Rows.map Grid.ofRows
private theorem box36647_11_gram594_run0_eq : (box36647_11_gram592_right.bind (run row36647Orientation.signs 7 0x72644251427621a5a26574627652)) = box36647_11_gram594_run0 := by decide +kernel

private theorem box36647_11_gram594_run : box36647_11_gram592_right.bind (run row36647Orientation.signs 7 0x72644251427621a5a26574627652) = box36647_11_gram594_run0 :=
  box36647_11_gram594_run0_eq

def box36647_11_gram594 : Tree 11 := .close 7 0x72644251427621a5a26574627652
private theorem box36647_11_gram594_checked : box36647_11_gram594.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram592_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram594_run (by decide +kernel)

def box36647_11_gram592 : Tree 11 := .split 2 0xa4524296 5 6 (174423483979417) box36647_11_gram593 box36647_11_gram594
private theorem box36647_11_gram592_checked : box36647_11_gram592.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram588_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram592_run box36647_11_gram592_left_eq box36647_11_gram592_right_eq box36647_11_gram593_checked box36647_11_gram594_checked

def box36647_11_gram588 : Tree 11 := .split 2 0xa4514251 4 6 (-124518222493662) box36647_11_gram589 box36647_11_gram592
private theorem box36647_11_gram588_checked : box36647_11_gram588.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram580_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram588_run box36647_11_gram588_left_eq box36647_11_gram588_right_eq box36647_11_gram589_checked box36647_11_gram592_checked

def box36647_11_gram580 : Tree 11 := .split 10 0x215050626052506260529276a265506276526052 4 5 (74612961007904) box36647_11_gram581 box36647_11_gram588
private theorem box36647_11_gram580_checked : box36647_11_gram580.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram566_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram580_run box36647_11_gram580_left_eq box36647_11_gram580_right_eq box36647_11_gram581_checked box36647_11_gram588_checked

def box36647_11_gram566 : Tree 11 := .split 0 0x0 5 6 (149470853236539) box36647_11_gram567 box36647_11_gram580
theorem box36647_11_gram566_checked : box36647_11_gram566.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram468_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram566_run box36647_11_gram566_left_eq box36647_11_gram566_right_eq box36647_11_gram567_checked box36647_11_gram580_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
