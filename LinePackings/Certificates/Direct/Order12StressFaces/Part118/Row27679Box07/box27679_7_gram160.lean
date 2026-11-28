module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box07.Bounds

/-! # Gram checks for row 27679 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_7_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram82_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27679_7_gram160_run0 : Option (Grid 12) := box27679_7_gram160_run0Rows.map Grid.ofRows
private theorem box27679_7_gram160_run0_eq : (box27679_7_gram82_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_7_gram160_run0 := by decide +kernel

private theorem box27679_7_gram160_run : box27679_7_gram82_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_7_gram160_run0 :=
  box27679_7_gram160_run0_eq

private def box27679_7_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram160_run0 0 0 1 7 (-60549685251280) false).map Grid.toRows)
private def box27679_7_gram160_left : Option (Grid 12) := box27679_7_gram160_leftRows.map Grid.ofRows
private theorem box27679_7_gram160_left_eq : splitChild? row27679Orientation.signs box27679_7_gram160_run0 0 0 1 7 (-60549685251280) false = box27679_7_gram160_left := by decide +kernel

private def box27679_7_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram160_run0 0 0 1 7 (-60549685251280) true).map Grid.toRows)
private def box27679_7_gram160_right : Option (Grid 12) := box27679_7_gram160_rightRows.map Grid.ofRows
private theorem box27679_7_gram160_right_eq : splitChild? row27679Orientation.signs box27679_7_gram160_run0 0 0 1 7 (-60549685251280) true = box27679_7_gram160_right := by decide +kernel

private theorem box27679_7_gram161_run : box27679_7_gram160_left.bind (run row27679Orientation.signs 0 0x0) = box27679_7_gram160_left :=
  run_from_zero row27679Orientation.signs 0 box27679_7_gram160_left

private def box27679_7_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram160_left 0 0 3 4 (186652304045031) false).map Grid.toRows)
private def box27679_7_gram161_left : Option (Grid 12) := box27679_7_gram161_leftRows.map Grid.ofRows
private theorem box27679_7_gram161_left_eq : splitChild? row27679Orientation.signs box27679_7_gram160_left 0 0 3 4 (186652304045031) false = box27679_7_gram161_left := by decide +kernel

private def box27679_7_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram160_left 0 0 3 4 (186652304045031) true).map Grid.toRows)
private def box27679_7_gram161_right : Option (Grid 12) := box27679_7_gram161_rightRows.map Grid.ofRows
private theorem box27679_7_gram161_right_eq : splitChild? row27679Orientation.signs box27679_7_gram160_left 0 0 3 4 (186652304045031) true = box27679_7_gram161_right := by decide +kernel

private theorem box27679_7_gram162_run : box27679_7_gram161_left.bind (run row27679Orientation.signs 0 0x0) = box27679_7_gram161_left :=
  run_from_zero row27679Orientation.signs 0 box27679_7_gram161_left

private def box27679_7_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram161_left 0 0 1 7 (-80251227140530) false).map Grid.toRows)
private def box27679_7_gram162_left : Option (Grid 12) := box27679_7_gram162_leftRows.map Grid.ofRows
private theorem box27679_7_gram162_left_eq : splitChild? row27679Orientation.signs box27679_7_gram161_left 0 0 1 7 (-80251227140530) false = box27679_7_gram162_left := by decide +kernel

private def box27679_7_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram161_left 0 0 1 7 (-80251227140530) true).map Grid.toRows)
private def box27679_7_gram162_right : Option (Grid 12) := box27679_7_gram162_rightRows.map Grid.ofRows
private theorem box27679_7_gram162_right_eq : splitChild? row27679Orientation.signs box27679_7_gram161_left 0 0 1 7 (-80251227140530) true = box27679_7_gram162_right := by decide +kernel

private def box27679_7_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram162_left.bind (run row27679Orientation.signs 2 0xb7837341))).map Grid.toRows)
private def box27679_7_gram163_run0 : Option (Grid 12) := box27679_7_gram163_run0Rows.map Grid.ofRows
private theorem box27679_7_gram163_run0_eq : (box27679_7_gram162_left.bind (run row27679Orientation.signs 2 0xb7837341)) = box27679_7_gram163_run0 := by decide +kernel

private theorem box27679_7_gram163_run : box27679_7_gram162_left.bind (run row27679Orientation.signs 2 0xb7837341) = box27679_7_gram163_run0 :=
  box27679_7_gram163_run0_eq

private def box27679_7_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram163_run0 0 0 3 4 (176606770870559) false).map Grid.toRows)
private def box27679_7_gram163_left : Option (Grid 12) := box27679_7_gram163_leftRows.map Grid.ofRows
private theorem box27679_7_gram163_left_eq : splitChild? row27679Orientation.signs box27679_7_gram163_run0 0 0 3 4 (176606770870559) false = box27679_7_gram163_left := by decide +kernel

private def box27679_7_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram163_run0 0 0 3 4 (176606770870559) true).map Grid.toRows)
private def box27679_7_gram163_right : Option (Grid 12) := box27679_7_gram163_rightRows.map Grid.ofRows
private theorem box27679_7_gram163_right_eq : splitChild? row27679Orientation.signs box27679_7_gram163_run0 0 0 3 4 (176606770870559) true = box27679_7_gram163_right := by decide +kernel

private def box27679_7_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram163_left.bind (run row27679Orientation.signs 11 0xb084983191408430b193819398439143904380434031))).map Grid.toRows)
private def box27679_7_gram164_run0 : Option (Grid 12) := box27679_7_gram164_run0Rows.map Grid.ofRows
private theorem box27679_7_gram164_run0_eq : (box27679_7_gram163_left.bind (run row27679Orientation.signs 11 0xb084983191408430b193819398439143904380434031)) = box27679_7_gram164_run0 := by decide +kernel

private theorem box27679_7_gram164_run : box27679_7_gram163_left.bind (run row27679Orientation.signs 11 0xb084983191408430b193819398439143904380434031) = box27679_7_gram164_run0 :=
  box27679_7_gram164_run0_eq

private def box27679_7_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram164_run0 0 0 1 7 (-90101998085155) false).map Grid.toRows)
private def box27679_7_gram164_left : Option (Grid 12) := box27679_7_gram164_leftRows.map Grid.ofRows
private theorem box27679_7_gram164_left_eq : splitChild? row27679Orientation.signs box27679_7_gram164_run0 0 0 1 7 (-90101998085155) false = box27679_7_gram164_left := by decide +kernel

private def box27679_7_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram164_run0 0 0 1 7 (-90101998085155) true).map Grid.toRows)
private def box27679_7_gram164_right : Option (Grid 12) := box27679_7_gram164_rightRows.map Grid.ofRows
private theorem box27679_7_gram164_right_eq : splitChild? row27679Orientation.signs box27679_7_gram164_run0 0 0 1 7 (-90101998085155) true = box27679_7_gram164_right := by decide +kernel

private def box27679_7_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram164_left.bind (run row27679Orientation.signs 32 0x75ba85a7b781b57175bab571b19075bab084b781b571b490b19075bab084b571b490b08475637632b781b490b1903270b0847031b490a897b184b0848473b543547197417341))).map Grid.toRows)
private def box27679_7_gram165_run0 : Option (Grid 12) := box27679_7_gram165_run0Rows.map Grid.ofRows
private theorem box27679_7_gram165_run0_eq : (box27679_7_gram164_left.bind (run row27679Orientation.signs 32 0x75ba85a7b781b57175bab571b19075bab084b781b571b490b19075bab084b571b490b08475637632b781b490b1903270b0847031b490a897b184b0848473b543547197417341)) = box27679_7_gram165_run0 := by decide +kernel

private def box27679_7_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram165_run0.bind (run row27679Orientation.signs 3 0x75ba85a7b781))).map Grid.toRows)
private def box27679_7_gram165_run32 : Option (Grid 12) := box27679_7_gram165_run32Rows.map Grid.ofRows
private theorem box27679_7_gram165_run32_eq : (box27679_7_gram165_run0.bind (run row27679Orientation.signs 3 0x75ba85a7b781)) = box27679_7_gram165_run32 := by decide +kernel

private theorem box27679_7_gram165_run : box27679_7_gram164_left.bind (run row27679Orientation.signs 35 0x75ba85a7b781b57175bab571b19075bab084b781b571b490b19075bab084b571b490b08475637632b781b490b1903270b0847031b490a897b184b0848473b543547197417341) = box27679_7_gram165_run32 :=
  run_from_eq row27679Orientation.signs 32 3 0x75ba85a7b781b57175bab571b19075bab084b781b571b490b19075bab084b571b490b08475637632b781b490b1903270b0847031b490a897b184b0848473b543547197417341 box27679_7_gram165_run0_eq (box27679_7_gram165_run32_eq)

private def box27679_7_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram165_run32 0 0 3 4 (171584004283323) false).map Grid.toRows)
private def box27679_7_gram165_left : Option (Grid 12) := box27679_7_gram165_leftRows.map Grid.ofRows
private theorem box27679_7_gram165_left_eq : splitChild? row27679Orientation.signs box27679_7_gram165_run32 0 0 3 4 (171584004283323) false = box27679_7_gram165_left := by decide +kernel

private def box27679_7_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram165_run32 0 0 3 4 (171584004283323) true).map Grid.toRows)
private def box27679_7_gram165_right : Option (Grid 12) := box27679_7_gram165_rightRows.map Grid.ofRows
private theorem box27679_7_gram165_right_eq : splitChild? row27679Orientation.signs box27679_7_gram165_run32 0 0 3 4 (171584004283323) true = box27679_7_gram165_right := by decide +kernel

private def box27679_7_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram165_left.bind (run row27679Orientation.signs 30 0x71baa17575325371b790b19075ba75965296b0847632b57195719741b790b490b19092703270974075bab08484735273914390438043b57170414031))).map Grid.toRows)
private def box27679_7_gram166_run0 : Option (Grid 12) := box27679_7_gram166_run0Rows.map Grid.ofRows
private theorem box27679_7_gram166_run0_eq : (box27679_7_gram165_left.bind (run row27679Orientation.signs 30 0x71baa17575325371b790b19075ba75965296b0847632b57195719741b790b490b19092703270974075bab08484735273914390438043b57170414031)) = box27679_7_gram166_run0 := by decide +kernel

private theorem box27679_7_gram166_run : box27679_7_gram165_left.bind (run row27679Orientation.signs 30 0x71baa17575325371b790b19075ba75965296b0847632b57195719741b790b490b19092703270974075bab08484735273914390438043b57170414031) = box27679_7_gram166_run0 :=
  box27679_7_gram166_run0_eq

def box27679_7_gram166 : Tree 12 := .close 30 0x71baa17575325371b790b19075ba75965296b0847632b57195719741b790b490b19092703270974075bab08484735273914390438043b57170414031
private theorem box27679_7_gram166_checked : box27679_7_gram166.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram165_left = true :=
  Tree.checkToFrom_close_eq box27679_7_gram166_run (by decide +kernel)

private def box27679_7_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram165_right.bind (run row27679Orientation.signs 26 0x75bab5a775967632b781b57195719741b190327075bab784b584b084819384737563984391439043804385715471734170414031))).map Grid.toRows)
private def box27679_7_gram167_run0 : Option (Grid 12) := box27679_7_gram167_run0Rows.map Grid.ofRows
private theorem box27679_7_gram167_run0_eq : (box27679_7_gram165_right.bind (run row27679Orientation.signs 26 0x75bab5a775967632b781b57195719741b190327075bab784b584b084819384737563984391439043804385715471734170414031)) = box27679_7_gram167_run0 := by decide +kernel

private theorem box27679_7_gram167_run : box27679_7_gram165_right.bind (run row27679Orientation.signs 26 0x75bab5a775967632b781b57195719741b190327075bab784b584b084819384737563984391439043804385715471734170414031) = box27679_7_gram167_run0 :=
  box27679_7_gram167_run0_eq

def box27679_7_gram167 : Tree 12 := .close 26 0x75bab5a775967632b781b57195719741b190327075bab784b584b084819384737563984391439043804385715471734170414031
private theorem box27679_7_gram167_checked : box27679_7_gram167.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram165_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram167_run (by decide +kernel)

def box27679_7_gram165 : Tree 12 := .split 35 0x75ba85a7b781b57175bab571b19075bab084b781b571b490b19075bab084b571b490b08475637632b781b490b1903270b0847031b490a897b184b0848473b543547197417341 3 4 (171584004283323) box27679_7_gram166 box27679_7_gram167
private theorem box27679_7_gram165_checked : box27679_7_gram165.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram164_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram165_run box27679_7_gram165_left_eq box27679_7_gram165_right_eq box27679_7_gram166_checked box27679_7_gram167_checked

private def box27679_7_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram164_right.bind (run row27679Orientation.signs 32 0x70627691976160b9b6a561a5a673a371a187a165a854a6738571a4715471a37175ba85a7a165a673a1737563b571537175baa3657563b781b5715371b19075bab0847563b5715371b49075bab57175bab781b571b19075bab084a132b781b571b490b19075bab084a6736173217375637632b781b571b490b1903270b08475637632b7817031b4903270a897a397a387b184b0848473974173417041b490))).map Grid.toRows)
private def box27679_7_gram168_run0 : Option (Grid 12) := box27679_7_gram168_run0Rows.map Grid.ofRows
private theorem box27679_7_gram168_run0_eq : (box27679_7_gram164_right.bind (run row27679Orientation.signs 32 0x70627691976160b9b6a561a5a673a371a187a165a854a6738571a4715471a37175ba85a7a165a673a1737563b571537175baa3657563b781b5715371b19075bab0847563b5715371b49075bab57175bab781b571b19075bab084a132b781b571b490b19075bab084a6736173217375637632b781b571b490b1903270b08475637632b7817031b4903270a897a397a387b184b0848473974173417041b490)) = box27679_7_gram168_run0 := by decide +kernel

private def box27679_7_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram168_run0.bind (run row27679Orientation.signs 32 0x70627691976160b9b6a561a5a673a371a187a165a854a6738571a4715471a37175ba85a7a165a673a1737563b571537175baa3657563b781b5715371b19075bab0847563b5715371b49075bab57175bab781b571b19075bab084a132b781))).map Grid.toRows)
private def box27679_7_gram168_run32 : Option (Grid 12) := box27679_7_gram168_run32Rows.map Grid.ofRows
private theorem box27679_7_gram168_run32_eq : (box27679_7_gram168_run0.bind (run row27679Orientation.signs 32 0x70627691976160b9b6a561a5a673a371a187a165a854a6738571a4715471a37175ba85a7a165a673a1737563b571537175baa3657563b781b5715371b19075bab0847563b5715371b49075bab57175bab781b571b19075bab084a132b781)) = box27679_7_gram168_run32 := by decide +kernel

private def box27679_7_gram168_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram168_run32.bind (run row27679Orientation.signs 15 0x70627691976160b9b6a561a5a673a371a187a165a854a6738571a4715471))).map Grid.toRows)
private def box27679_7_gram168_run64 : Option (Grid 12) := box27679_7_gram168_run64Rows.map Grid.ofRows
private theorem box27679_7_gram168_run64_eq : (box27679_7_gram168_run32.bind (run row27679Orientation.signs 15 0x70627691976160b9b6a561a5a673a371a187a165a854a6738571a4715471)) = box27679_7_gram168_run64 := by decide +kernel

private theorem box27679_7_gram168_run : box27679_7_gram164_right.bind (run row27679Orientation.signs 79 0x70627691976160b9b6a561a5a673a371a187a165a854a6738571a4715471a37175ba85a7a165a673a1737563b571537175baa3657563b781b5715371b19075bab0847563b5715371b49075bab57175bab781b571b19075bab084a132b781b571b490b19075bab084a6736173217375637632b781b571b490b1903270b08475637632b7817031b4903270a897a397a387b184b0848473974173417041b490) = box27679_7_gram168_run64 :=
  run_from_eq row27679Orientation.signs 32 47 0x70627691976160b9b6a561a5a673a371a187a165a854a6738571a4715471a37175ba85a7a165a673a1737563b571537175baa3657563b781b5715371b19075bab0847563b5715371b49075bab57175bab781b571b19075bab084a132b781b571b490b19075bab084a6736173217375637632b781b571b490b1903270b08475637632b7817031b4903270a897a397a387b184b0848473974173417041b490 box27679_7_gram168_run0_eq (run_from_eq row27679Orientation.signs 32 15 0x70627691976160b9b6a561a5a673a371a187a165a854a6738571a4715471a37175ba85a7a165a673a1737563b571537175baa3657563b781b5715371b19075bab0847563b5715371b49075bab57175bab781b571b19075bab084a132b781 box27679_7_gram168_run32_eq (box27679_7_gram168_run64_eq))

def box27679_7_gram168 : Tree 12 := .close 79 0x70627691976160b9b6a561a5a673a371a187a165a854a6738571a4715471a37175ba85a7a165a673a1737563b571537175baa3657563b781b5715371b19075bab0847563b5715371b49075bab57175bab781b571b19075bab084a132b781b571b490b19075bab084a6736173217375637632b781b571b490b1903270b08475637632b7817031b4903270a897a397a387b184b0848473974173417041b490
private theorem box27679_7_gram168_checked : box27679_7_gram168.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram164_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram168_run (by decide +kernel)

def box27679_7_gram164 : Tree 12 := .split 11 0xb084983191408430b193819398439143904380434031 1 7 (-90101998085155) box27679_7_gram165 box27679_7_gram168
private theorem box27679_7_gram164_checked : box27679_7_gram164.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram163_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram164_run box27679_7_gram164_left_eq box27679_7_gram164_right_eq box27679_7_gram165_checked box27679_7_gram168_checked

private def box27679_7_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram163_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_7_gram169_run0 : Option (Grid 12) := box27679_7_gram169_run0Rows.map Grid.ofRows
private theorem box27679_7_gram169_run0_eq : (box27679_7_gram163_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_7_gram169_run0 := by decide +kernel

private theorem box27679_7_gram169_run : box27679_7_gram163_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_7_gram169_run0 :=
  box27679_7_gram169_run0_eq

def box27679_7_gram169 : Tree 12 := .close 1 0x7043
private theorem box27679_7_gram169_checked : box27679_7_gram169.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram163_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram169_run (by decide +kernel)

def box27679_7_gram163 : Tree 12 := .split 2 0xb7837341 3 4 (176606770870559) box27679_7_gram164 box27679_7_gram169
private theorem box27679_7_gram163_checked : box27679_7_gram163.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram162_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram163_run box27679_7_gram163_left_eq box27679_7_gram163_right_eq box27679_7_gram164_checked box27679_7_gram169_checked

private def box27679_7_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram162_right.bind (run row27679Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27679_7_gram170_run0 : Option (Grid 12) := box27679_7_gram170_run0Rows.map Grid.ofRows
private theorem box27679_7_gram170_run0_eq : (box27679_7_gram162_right.bind (run row27679Orientation.signs 1 0x7341)) = box27679_7_gram170_run0 := by decide +kernel

private theorem box27679_7_gram170_run : box27679_7_gram162_right.bind (run row27679Orientation.signs 1 0x7341) = box27679_7_gram170_run0 :=
  box27679_7_gram170_run0_eq

private def box27679_7_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram170_run0 0 0 3 4 (176606770870559) false).map Grid.toRows)
private def box27679_7_gram170_left : Option (Grid 12) := box27679_7_gram170_leftRows.map Grid.ofRows
private theorem box27679_7_gram170_left_eq : splitChild? row27679Orientation.signs box27679_7_gram170_run0 0 0 3 4 (176606770870559) false = box27679_7_gram170_left := by decide +kernel

private def box27679_7_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram170_run0 0 0 3 4 (176606770870559) true).map Grid.toRows)
private def box27679_7_gram170_right : Option (Grid 12) := box27679_7_gram170_rightRows.map Grid.ofRows
private theorem box27679_7_gram170_right_eq : splitChild? row27679Orientation.signs box27679_7_gram170_run0 0 0 3 4 (176606770870559) true = box27679_7_gram170_right := by decide +kernel

private def box27679_7_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram170_left.bind (run row27679Orientation.signs 15 0xa8b7b781b190b084b490b184b1938193b083847398439143904380434031))).map Grid.toRows)
private def box27679_7_gram171_run0 : Option (Grid 12) := box27679_7_gram171_run0Rows.map Grid.ofRows
private theorem box27679_7_gram171_run0_eq : (box27679_7_gram170_left.bind (run row27679Orientation.signs 15 0xa8b7b781b190b084b490b184b1938193b083847398439143904380434031)) = box27679_7_gram171_run0 := by decide +kernel

private theorem box27679_7_gram171_run : box27679_7_gram170_left.bind (run row27679Orientation.signs 15 0xa8b7b781b190b084b490b184b1938193b083847398439143904380434031) = box27679_7_gram171_run0 :=
  box27679_7_gram171_run0_eq

private def box27679_7_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram171_run0 0 0 1 7 (-70400456195905) false).map Grid.toRows)
private def box27679_7_gram171_left : Option (Grid 12) := box27679_7_gram171_leftRows.map Grid.ofRows
private theorem box27679_7_gram171_left_eq : splitChild? row27679Orientation.signs box27679_7_gram171_run0 0 0 1 7 (-70400456195905) false = box27679_7_gram171_left := by decide +kernel

private def box27679_7_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram171_run0 0 0 1 7 (-70400456195905) true).map Grid.toRows)
private def box27679_7_gram171_right : Option (Grid 12) := box27679_7_gram171_rightRows.map Grid.ofRows
private theorem box27679_7_gram171_right_eq : splitChild? row27679Orientation.signs box27679_7_gram171_run0 0 0 1 7 (-70400456195905) true = box27679_7_gram171_right := by decide +kernel

private def box27679_7_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram171_left.bind (run row27679Orientation.signs 26 0x719661a5a673a371a187a165a673a173617376323270a8b7a365a6737632b78170313270a397a387b18484739741734170417031))).map Grid.toRows)
private def box27679_7_gram172_run0 : Option (Grid 12) := box27679_7_gram172_run0Rows.map Grid.ofRows
private theorem box27679_7_gram172_run0_eq : (box27679_7_gram171_left.bind (run row27679Orientation.signs 26 0x719661a5a673a371a187a165a673a173617376323270a8b7a365a6737632b78170313270a397a387b18484739741734170417031)) = box27679_7_gram172_run0 := by decide +kernel

private theorem box27679_7_gram172_run : box27679_7_gram171_left.bind (run row27679Orientation.signs 26 0x719661a5a673a371a187a165a673a173617376323270a8b7a365a6737632b78170313270a397a387b18484739741734170417031) = box27679_7_gram172_run0 :=
  box27679_7_gram172_run0_eq

def box27679_7_gram172 : Tree 12 := .close 26 0x719661a5a673a371a187a165a673a173617376323270a8b7a365a6737632b78170313270a397a387b18484739741734170417031
private theorem box27679_7_gram172_checked : box27679_7_gram172.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram171_left = true :=
  Tree.checkToFrom_close_eq box27679_7_gram172_run (by decide +kernel)

private def box27679_7_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram171_right.bind (run row27679Orientation.signs 22 0x706276a1a671a65160b9a18761a5a165b673a67361737632a37170313270a8b7a397a187b781974173417031))).map Grid.toRows)
private def box27679_7_gram173_run0 : Option (Grid 12) := box27679_7_gram173_run0Rows.map Grid.ofRows
private theorem box27679_7_gram173_run0_eq : (box27679_7_gram171_right.bind (run row27679Orientation.signs 22 0x706276a1a671a65160b9a18761a5a165b673a67361737632a37170313270a8b7a397a187b781974173417031)) = box27679_7_gram173_run0 := by decide +kernel

private theorem box27679_7_gram173_run : box27679_7_gram171_right.bind (run row27679Orientation.signs 22 0x706276a1a671a65160b9a18761a5a165b673a67361737632a37170313270a8b7a397a187b781974173417031) = box27679_7_gram173_run0 :=
  box27679_7_gram173_run0_eq

def box27679_7_gram173 : Tree 12 := .close 22 0x706276a1a671a65160b9a18761a5a165b673a67361737632a37170313270a8b7a397a187b781974173417031
private theorem box27679_7_gram173_checked : box27679_7_gram173.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram171_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram173_run (by decide +kernel)

def box27679_7_gram171 : Tree 12 := .split 15 0xa8b7b781b190b084b490b184b1938193b083847398439143904380434031 1 7 (-70400456195905) box27679_7_gram172 box27679_7_gram173
private theorem box27679_7_gram171_checked : box27679_7_gram171.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram170_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram171_run box27679_7_gram171_left_eq box27679_7_gram171_right_eq box27679_7_gram172_checked box27679_7_gram173_checked

private def box27679_7_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram170_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_7_gram174_run0 : Option (Grid 12) := box27679_7_gram174_run0Rows.map Grid.ofRows
private theorem box27679_7_gram174_run0_eq : (box27679_7_gram170_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_7_gram174_run0 := by decide +kernel

private theorem box27679_7_gram174_run : box27679_7_gram170_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_7_gram174_run0 :=
  box27679_7_gram174_run0_eq

def box27679_7_gram174 : Tree 12 := .close 1 0x7043
private theorem box27679_7_gram174_checked : box27679_7_gram174.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram170_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram174_run (by decide +kernel)

def box27679_7_gram170 : Tree 12 := .split 1 0x7341 3 4 (176606770870559) box27679_7_gram171 box27679_7_gram174
private theorem box27679_7_gram170_checked : box27679_7_gram170.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram162_right = true :=
  Tree.checkToFrom_split_eq box27679_7_gram170_run box27679_7_gram170_left_eq box27679_7_gram170_right_eq box27679_7_gram171_checked box27679_7_gram174_checked

def box27679_7_gram162 : Tree 12 := .split 0 0x0 1 7 (-80251227140530) box27679_7_gram163 box27679_7_gram170
private theorem box27679_7_gram162_checked : box27679_7_gram162.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram161_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram162_run box27679_7_gram162_left_eq box27679_7_gram162_right_eq box27679_7_gram163_checked box27679_7_gram170_checked

private def box27679_7_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram161_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_7_gram175_run0 : Option (Grid 12) := box27679_7_gram175_run0Rows.map Grid.ofRows
private theorem box27679_7_gram175_run0_eq : (box27679_7_gram161_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_7_gram175_run0 := by decide +kernel

private theorem box27679_7_gram175_run : box27679_7_gram161_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_7_gram175_run0 :=
  box27679_7_gram175_run0_eq

def box27679_7_gram175 : Tree 12 := .close 1 0x7043
private theorem box27679_7_gram175_checked : box27679_7_gram175.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram161_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram175_run (by decide +kernel)

def box27679_7_gram161 : Tree 12 := .split 0 0x0 3 4 (186652304045031) box27679_7_gram162 box27679_7_gram175
private theorem box27679_7_gram161_checked : box27679_7_gram161.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram160_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram161_run box27679_7_gram161_left_eq box27679_7_gram161_right_eq box27679_7_gram162_checked box27679_7_gram175_checked

private def box27679_7_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram160_right.bind (run row27679Orientation.signs 4 0x2130327070317341))).map Grid.toRows)
private def box27679_7_gram176_run0 : Option (Grid 12) := box27679_7_gram176_run0Rows.map Grid.ofRows
private theorem box27679_7_gram176_run0_eq : (box27679_7_gram160_right.bind (run row27679Orientation.signs 4 0x2130327070317341)) = box27679_7_gram176_run0 := by decide +kernel

private theorem box27679_7_gram176_run : box27679_7_gram160_right.bind (run row27679Orientation.signs 4 0x2130327070317341) = box27679_7_gram176_run0 :=
  box27679_7_gram176_run0_eq

private def box27679_7_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram176_run0 0 0 1 7 (-40848143362030) false).map Grid.toRows)
private def box27679_7_gram176_left : Option (Grid 12) := box27679_7_gram176_leftRows.map Grid.ofRows
private theorem box27679_7_gram176_left_eq : splitChild? row27679Orientation.signs box27679_7_gram176_run0 0 0 1 7 (-40848143362030) false = box27679_7_gram176_left := by decide +kernel

private def box27679_7_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram176_run0 0 0 1 7 (-40848143362030) true).map Grid.toRows)
private def box27679_7_gram176_right : Option (Grid 12) := box27679_7_gram176_rightRows.map Grid.ofRows
private theorem box27679_7_gram176_right_eq : splitChild? row27679Orientation.signs box27679_7_gram176_run0 0 0 1 7 (-40848143362030) true = box27679_7_gram176_right := by decide +kernel

private def box27679_7_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram176_left.bind (run row27679Orientation.signs 30 0x71656173763275a13210a187a165a67361732173763221303210a3b8a8b7a3972173b781b7419741973121303210b184b19381732173914343717341))).map Grid.toRows)
private def box27679_7_gram177_run0 : Option (Grid 12) := box27679_7_gram177_run0Rows.map Grid.ofRows
private theorem box27679_7_gram177_run0_eq : (box27679_7_gram176_left.bind (run row27679Orientation.signs 30 0x71656173763275a13210a187a165a67361732173763221303210a3b8a8b7a3972173b781b7419741973121303210b184b19381732173914343717341)) = box27679_7_gram177_run0 := by decide +kernel

private theorem box27679_7_gram177_run : box27679_7_gram176_left.bind (run row27679Orientation.signs 30 0x71656173763275a13210a187a165a67361732173763221303210a3b8a8b7a3972173b781b7419741973121303210b184b19381732173914343717341) = box27679_7_gram177_run0 :=
  box27679_7_gram177_run0_eq

def box27679_7_gram177 : Tree 12 := .close 30 0x71656173763275a13210a187a165a67361732173763221303210a3b8a8b7a3972173b781b7419741973121303210b184b19381732173914343717341
private theorem box27679_7_gram177_checked : box27679_7_gram177.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram176_left = true :=
  Tree.checkToFrom_close_eq box27679_7_gram177_run (by decide +kernel)

private def box27679_7_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram176_right.bind (run row27679Orientation.signs 2 0x41838471))).map Grid.toRows)
private def box27679_7_gram178_run0 : Option (Grid 12) := box27679_7_gram178_run0Rows.map Grid.ofRows
private theorem box27679_7_gram178_run0_eq : (box27679_7_gram176_right.bind (run row27679Orientation.signs 2 0x41838471)) = box27679_7_gram178_run0 := by decide +kernel

private theorem box27679_7_gram178_run : box27679_7_gram176_right.bind (run row27679Orientation.signs 2 0x41838471) = box27679_7_gram178_run0 :=
  box27679_7_gram178_run0_eq

def box27679_7_gram178 : Tree 12 := .close 2 0x41838471
private theorem box27679_7_gram178_checked : box27679_7_gram178.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram176_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram178_run (by decide +kernel)

def box27679_7_gram176 : Tree 12 := .split 4 0x2130327070317341 1 7 (-40848143362030) box27679_7_gram177 box27679_7_gram178
private theorem box27679_7_gram176_checked : box27679_7_gram176.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram160_right = true :=
  Tree.checkToFrom_split_eq box27679_7_gram176_run box27679_7_gram176_left_eq box27679_7_gram176_right_eq box27679_7_gram177_checked box27679_7_gram178_checked

def box27679_7_gram160 : Tree 12 := .split 1 0xb384 1 7 (-60549685251280) box27679_7_gram161 box27679_7_gram176
theorem box27679_7_gram160_checked : box27679_7_gram160.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram82_right = true :=
  Tree.checkToFrom_split_eq box27679_7_gram160_run box27679_7_gram160_left_eq box27679_7_gram160_right_eq box27679_7_gram161_checked box27679_7_gram176_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
