module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12157 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12157_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12157Pattern row12157Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box12157_0_start : Option (Grid 12) := box12157_0_startRows.map Grid.ofRows
private theorem box12157_0_start_eq : (some (angleStart row12157Pattern row12157Cuts (203787883138514, 204157319045446))) = box12157_0_start := by decide +kernel

private def box12157_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_0_start.bind (run row12157Orientation.signs 14 0x3210605221303210a3755062605221303210b2965062403121303210))).map Grid.toRows)
private def box12157_0_gram0_run0 : Option (Grid 12) := box12157_0_gram0_run0Rows.map Grid.ofRows
private theorem box12157_0_gram0_run0_eq : (box12157_0_start.bind (run row12157Orientation.signs 14 0x3210605221303210a3755062605221303210b2965062403121303210)) = box12157_0_gram0_run0 := by decide +kernel

private theorem box12157_0_gram0_run : box12157_0_start.bind (run row12157Orientation.signs 14 0x3210605221303210a3755062605221303210b2965062403121303210) = box12157_0_gram0_run0 :=
  box12157_0_gram0_run0_eq

private def box12157_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_0_gram0_run0 0 0 5 11 (-115063007060516) false).map Grid.toRows)
private def box12157_0_gram0_left : Option (Grid 12) := box12157_0_gram0_leftRows.map Grid.ofRows
private theorem box12157_0_gram0_left_eq : splitChild? row12157Orientation.signs box12157_0_gram0_run0 0 0 5 11 (-115063007060516) false = box12157_0_gram0_left := by decide +kernel

private def box12157_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_0_gram0_run0 0 0 5 11 (-115063007060516) true).map Grid.toRows)
private def box12157_0_gram0_right : Option (Grid 12) := box12157_0_gram0_rightRows.map Grid.ofRows
private theorem box12157_0_gram0_right_eq : splitChild? row12157Orientation.signs box12157_0_gram0_run0 0 0 5 11 (-115063007060516) true = box12157_0_gram0_right := by decide +kernel

private def box12157_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_0_gram0_left.bind (run row12157Orientation.signs 1 0xb375))).map Grid.toRows)
private def box12157_0_gram1_run0 : Option (Grid 12) := box12157_0_gram1_run0Rows.map Grid.ofRows
private theorem box12157_0_gram1_run0_eq : (box12157_0_gram0_left.bind (run row12157Orientation.signs 1 0xb375)) = box12157_0_gram1_run0 := by decide +kernel

private theorem box12157_0_gram1_run : box12157_0_gram0_left.bind (run row12157Orientation.signs 1 0xb375) = box12157_0_gram1_run0 :=
  box12157_0_gram1_run0_eq

private def box12157_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_0_gram1_run0 0 0 6 11 (75900152553020) false).map Grid.toRows)
private def box12157_0_gram1_left : Option (Grid 12) := box12157_0_gram1_leftRows.map Grid.ofRows
private theorem box12157_0_gram1_left_eq : splitChild? row12157Orientation.signs box12157_0_gram1_run0 0 0 6 11 (75900152553020) false = box12157_0_gram1_left := by decide +kernel

private def box12157_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_0_gram1_run0 0 0 6 11 (75900152553020) true).map Grid.toRows)
private def box12157_0_gram1_right : Option (Grid 12) := box12157_0_gram1_rightRows.map Grid.ofRows
private theorem box12157_0_gram1_right_eq : splitChild? row12157Orientation.signs box12157_0_gram1_run0 0 0 6 11 (75900152553020) true = box12157_0_gram1_right := by decide +kernel

private def box12157_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_0_gram1_left.bind (run row12157Orientation.signs 2 0x729697b6))).map Grid.toRows)
private def box12157_0_gram2_run0 : Option (Grid 12) := box12157_0_gram2_run0Rows.map Grid.ofRows
private theorem box12157_0_gram2_run0_eq : (box12157_0_gram1_left.bind (run row12157Orientation.signs 2 0x729697b6)) = box12157_0_gram2_run0 := by decide +kernel

private theorem box12157_0_gram2_run : box12157_0_gram1_left.bind (run row12157Orientation.signs 2 0x729697b6) = box12157_0_gram2_run0 :=
  box12157_0_gram2_run0_eq

private def box12157_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_0_gram2_run0 0 0 5 11 (-159610163052981) false).map Grid.toRows)
private def box12157_0_gram2_left : Option (Grid 12) := box12157_0_gram2_leftRows.map Grid.ofRows
private theorem box12157_0_gram2_left_eq : splitChild? row12157Orientation.signs box12157_0_gram2_run0 0 0 5 11 (-159610163052981) false = box12157_0_gram2_left := by decide +kernel

private def box12157_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_0_gram2_run0 0 0 5 11 (-159610163052981) true).map Grid.toRows)
private def box12157_0_gram2_right : Option (Grid 12) := box12157_0_gram2_rightRows.map Grid.ofRows
private theorem box12157_0_gram2_right_eq : splitChild? row12157Orientation.signs box12157_0_gram2_run0 0 0 5 11 (-159610163052981) true = box12157_0_gram2_right := by decide +kernel

private def box12157_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_0_gram2_left.bind (run row12157Orientation.signs 32 0x53213290923051302130932053205120321032b850989075b2939083705393829362506260329021213032109182917263522130321032b8b2a5a285213032b895b6a8b5b375b265))).map Grid.toRows)
private def box12157_0_gram3_run0 : Option (Grid 12) := box12157_0_gram3_run0Rows.map Grid.ofRows
private theorem box12157_0_gram3_run0_eq : (box12157_0_gram2_left.bind (run row12157Orientation.signs 32 0x53213290923051302130932053205120321032b850989075b2939083705393829362506260329021213032109182917263522130321032b8b2a5a285213032b895b6a8b5b375b265)) = box12157_0_gram3_run0 := by decide +kernel

private def box12157_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_0_gram3_run0.bind (run row12157Orientation.signs 4 0x5321329092305130))).map Grid.toRows)
private def box12157_0_gram3_run32 : Option (Grid 12) := box12157_0_gram3_run32Rows.map Grid.ofRows
private theorem box12157_0_gram3_run32_eq : (box12157_0_gram3_run0.bind (run row12157Orientation.signs 4 0x5321329092305130)) = box12157_0_gram3_run32 := by decide +kernel

private theorem box12157_0_gram3_run : box12157_0_gram2_left.bind (run row12157Orientation.signs 36 0x53213290923051302130932053205120321032b850989075b2939083705393829362506260329021213032109182917263522130321032b8b2a5a285213032b895b6a8b5b375b265) = box12157_0_gram3_run32 :=
  run_from_eq row12157Orientation.signs 32 4 0x53213290923051302130932053205120321032b850989075b2939083705393829362506260329021213032109182917263522130321032b8b2a5a285213032b895b6a8b5b375b265 box12157_0_gram3_run0_eq (box12157_0_gram3_run32_eq)

def box12157_0_gram3 : Tree 12 := .close 36 0x53213290923051302130932053205120321032b850989075b2939083705393829362506260329021213032109182917263522130321032b8b2a5a285213032b895b6a8b5b375b265
private theorem box12157_0_gram3_checked : box12157_0_gram3.checkToFrom row12157Orientation.signs (fun _ => false) box12157_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box12157_0_gram3_run (by decide +kernel)

private theorem box12157_0_gram4_run : box12157_0_gram2_right.bind (run row12157Orientation.signs 0 0x0) = box12157_0_gram2_right :=
  run_from_zero row12157Orientation.signs 0 box12157_0_gram2_right

private def box12157_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_0_gram2_right 0 0 6 11 (44755015313465) false).map Grid.toRows)
private def box12157_0_gram4_left : Option (Grid 12) := box12157_0_gram4_leftRows.map Grid.ofRows
private theorem box12157_0_gram4_left_eq : splitChild? row12157Orientation.signs box12157_0_gram2_right 0 0 6 11 (44755015313465) false = box12157_0_gram4_left := by decide +kernel

private def box12157_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_0_gram2_right 0 0 6 11 (44755015313465) true).map Grid.toRows)
private def box12157_0_gram4_right : Option (Grid 12) := box12157_0_gram4_rightRows.map Grid.ofRows
private theorem box12157_0_gram4_right_eq : splitChild? row12157Orientation.signs box12157_0_gram2_right 0 0 6 11 (44755015313465) true = box12157_0_gram4_right := by decide +kernel

private theorem box12157_0_gram5_run : box12157_0_gram4_left.bind (run row12157Orientation.signs 0 0x0) = box12157_0_gram4_left :=
  run_from_zero row12157Orientation.signs 0 box12157_0_gram4_left

private def box12157_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_0_gram4_left 0 0 5 11 (-137336585056749) false).map Grid.toRows)
private def box12157_0_gram5_left : Option (Grid 12) := box12157_0_gram5_leftRows.map Grid.ofRows
private theorem box12157_0_gram5_left_eq : splitChild? row12157Orientation.signs box12157_0_gram4_left 0 0 5 11 (-137336585056749) false = box12157_0_gram5_left := by decide +kernel

private def box12157_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_0_gram4_left 0 0 5 11 (-137336585056749) true).map Grid.toRows)
private def box12157_0_gram5_right : Option (Grid 12) := box12157_0_gram5_rightRows.map Grid.ofRows
private theorem box12157_0_gram5_right_eq : splitChild? row12157Orientation.signs box12157_0_gram4_left 0 0 5 11 (-137336585056749) true = box12157_0_gram5_right := by decide +kernel

private def box12157_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_0_gram5_left.bind (run row12157Orientation.signs 6 0xb2a5a285a3b853b8a8b5b375))).map Grid.toRows)
private def box12157_0_gram6_run0 : Option (Grid 12) := box12157_0_gram6_run0Rows.map Grid.ofRows
private theorem box12157_0_gram6_run0_eq : (box12157_0_gram5_left.bind (run row12157Orientation.signs 6 0xb2a5a285a3b853b8a8b5b375)) = box12157_0_gram6_run0 := by decide +kernel

private theorem box12157_0_gram6_run : box12157_0_gram5_left.bind (run row12157Orientation.signs 6 0xb2a5a285a3b853b8a8b5b375) = box12157_0_gram6_run0 :=
  box12157_0_gram6_run0_eq

private def box12157_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_0_gram6_run0 0 0 6 11 (29182446693687) false).map Grid.toRows)
private def box12157_0_gram6_left : Option (Grid 12) := box12157_0_gram6_leftRows.map Grid.ofRows
private theorem box12157_0_gram6_left_eq : splitChild? row12157Orientation.signs box12157_0_gram6_run0 0 0 6 11 (29182446693687) false = box12157_0_gram6_left := by decide +kernel

private def box12157_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_0_gram6_run0 0 0 6 11 (29182446693687) true).map Grid.toRows)
private def box12157_0_gram6_right : Option (Grid 12) := box12157_0_gram6_rightRows.map Grid.ofRows
private theorem box12157_0_gram6_right_eq : splitChild? row12157Orientation.signs box12157_0_gram6_run0 0 0 6 11 (29182446693687) true = box12157_0_gram6_right := by decide +kernel

private def box12157_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_0_gram6_left.bind (run row12157Orientation.signs 14 0x32412130432042b9329842b6b4a642a593b264a9a9b6a2b692b6b265))).map Grid.toRows)
private def box12157_0_gram7_run0 : Option (Grid 12) := box12157_0_gram7_run0Rows.map Grid.ofRows
private theorem box12157_0_gram7_run0_eq : (box12157_0_gram6_left.bind (run row12157Orientation.signs 14 0x32412130432042b9329842b6b4a642a593b264a9a9b6a2b692b6b265)) = box12157_0_gram7_run0 := by decide +kernel

private theorem box12157_0_gram7_run : box12157_0_gram6_left.bind (run row12157Orientation.signs 14 0x32412130432042b9329842b6b4a642a593b264a9a9b6a2b692b6b265) = box12157_0_gram7_run0 :=
  box12157_0_gram7_run0_eq

def box12157_0_gram7 : Tree 12 := .close 14 0x32412130432042b9329842b6b4a642a593b264a9a9b6a2b692b6b265
private theorem box12157_0_gram7_checked : box12157_0_gram7.checkToFrom row12157Orientation.signs (fun _ => false) box12157_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box12157_0_gram7_run (by decide +kernel)

private def box12157_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_0_gram6_right.bind (run row12157Orientation.signs 9 0xa3929382a35232102197a9b697b6a2b6b276))).map Grid.toRows)
private def box12157_0_gram8_run0 : Option (Grid 12) := box12157_0_gram8_run0Rows.map Grid.ofRows
private theorem box12157_0_gram8_run0_eq : (box12157_0_gram6_right.bind (run row12157Orientation.signs 9 0xa3929382a35232102197a9b697b6a2b6b276)) = box12157_0_gram8_run0 := by decide +kernel

private theorem box12157_0_gram8_run : box12157_0_gram6_right.bind (run row12157Orientation.signs 9 0xa3929382a35232102197a9b697b6a2b6b276) = box12157_0_gram8_run0 :=
  box12157_0_gram8_run0_eq

def box12157_0_gram8 : Tree 12 := .close 9 0xa3929382a35232102197a9b697b6a2b6b276
private theorem box12157_0_gram8_checked : box12157_0_gram8.checkToFrom row12157Orientation.signs (fun _ => false) box12157_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box12157_0_gram8_run (by decide +kernel)

def box12157_0_gram6 : Tree 12 := .split 6 0xb2a5a285a3b853b8a8b5b375 6 11 (29182446693687) box12157_0_gram7 box12157_0_gram8
private theorem box12157_0_gram6_checked : box12157_0_gram6.checkToFrom row12157Orientation.signs (fun _ => false) box12157_0_gram5_left = true :=
  Tree.checkToFrom_split_eq box12157_0_gram6_run box12157_0_gram6_left_eq box12157_0_gram6_right_eq box12157_0_gram7_checked box12157_0_gram8_checked

private def box12157_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_0_gram5_right.bind (run row12157Orientation.signs 15 0x92719731923193212130321092b6b265918291722130329893b5b29595b6))).map Grid.toRows)
private def box12157_0_gram9_run0 : Option (Grid 12) := box12157_0_gram9_run0Rows.map Grid.ofRows
private theorem box12157_0_gram9_run0_eq : (box12157_0_gram5_right.bind (run row12157Orientation.signs 15 0x92719731923193212130321092b6b265918291722130329893b5b29595b6)) = box12157_0_gram9_run0 := by decide +kernel

private theorem box12157_0_gram9_run : box12157_0_gram5_right.bind (run row12157Orientation.signs 15 0x92719731923193212130321092b6b265918291722130329893b5b29595b6) = box12157_0_gram9_run0 :=
  box12157_0_gram9_run0_eq

def box12157_0_gram9 : Tree 12 := .close 15 0x92719731923193212130321092b6b265918291722130329893b5b29595b6
private theorem box12157_0_gram9_checked : box12157_0_gram9.checkToFrom row12157Orientation.signs (fun _ => false) box12157_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box12157_0_gram9_run (by decide +kernel)

def box12157_0_gram5 : Tree 12 := .split 0 0x0 5 11 (-137336585056749) box12157_0_gram6 box12157_0_gram9
private theorem box12157_0_gram5_checked : box12157_0_gram5.checkToFrom row12157Orientation.signs (fun _ => false) box12157_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box12157_0_gram5_run box12157_0_gram5_left_eq box12157_0_gram5_right_eq box12157_0_gram6_checked box12157_0_gram9_checked

private def box12157_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_0_gram4_right.bind (run row12157Orientation.signs 7 0xb39293823210219797b6b296b276))).map Grid.toRows)
private def box12157_0_gram10_run0 : Option (Grid 12) := box12157_0_gram10_run0Rows.map Grid.ofRows
private theorem box12157_0_gram10_run0_eq : (box12157_0_gram4_right.bind (run row12157Orientation.signs 7 0xb39293823210219797b6b296b276)) = box12157_0_gram10_run0 := by decide +kernel

private theorem box12157_0_gram10_run : box12157_0_gram4_right.bind (run row12157Orientation.signs 7 0xb39293823210219797b6b296b276) = box12157_0_gram10_run0 :=
  box12157_0_gram10_run0_eq

def box12157_0_gram10 : Tree 12 := .close 7 0xb39293823210219797b6b296b276
private theorem box12157_0_gram10_checked : box12157_0_gram10.checkToFrom row12157Orientation.signs (fun _ => false) box12157_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box12157_0_gram10_run (by decide +kernel)

def box12157_0_gram4 : Tree 12 := .split 0 0x0 6 11 (44755015313465) box12157_0_gram5 box12157_0_gram10
private theorem box12157_0_gram4_checked : box12157_0_gram4.checkToFrom row12157Orientation.signs (fun _ => false) box12157_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box12157_0_gram4_run box12157_0_gram4_left_eq box12157_0_gram4_right_eq box12157_0_gram5_checked box12157_0_gram10_checked

def box12157_0_gram2 : Tree 12 := .split 2 0x729697b6 5 11 (-159610163052981) box12157_0_gram3 box12157_0_gram4
private theorem box12157_0_gram2_checked : box12157_0_gram2.checkToFrom row12157Orientation.signs (fun _ => false) box12157_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box12157_0_gram2_run box12157_0_gram2_left_eq box12157_0_gram2_right_eq box12157_0_gram3_checked box12157_0_gram4_checked

private def box12157_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_0_gram1_right.bind (run row12157Orientation.signs 7 0x3120219797b63265b6a963b7a9b6))).map Grid.toRows)
private def box12157_0_gram11_run0 : Option (Grid 12) := box12157_0_gram11_run0Rows.map Grid.ofRows
private theorem box12157_0_gram11_run0_eq : (box12157_0_gram1_right.bind (run row12157Orientation.signs 7 0x3120219797b63265b6a963b7a9b6)) = box12157_0_gram11_run0 := by decide +kernel

private theorem box12157_0_gram11_run : box12157_0_gram1_right.bind (run row12157Orientation.signs 7 0x3120219797b63265b6a963b7a9b6) = box12157_0_gram11_run0 :=
  box12157_0_gram11_run0_eq

def box12157_0_gram11 : Tree 12 := .close 7 0x3120219797b63265b6a963b7a9b6
private theorem box12157_0_gram11_checked : box12157_0_gram11.checkToFrom row12157Orientation.signs (fun _ => false) box12157_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box12157_0_gram11_run (by decide +kernel)

def box12157_0_gram1 : Tree 12 := .split 1 0xb375 6 11 (75900152553020) box12157_0_gram2 box12157_0_gram11
private theorem box12157_0_gram1_checked : box12157_0_gram1.checkToFrom row12157Orientation.signs (fun _ => false) box12157_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box12157_0_gram1_run box12157_0_gram1_left_eq box12157_0_gram1_right_eq box12157_0_gram2_checked box12157_0_gram11_checked

private def box12157_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_0_gram0_right.bind (run row12157Orientation.signs 5 0x3120329893b793b5b375))).map Grid.toRows)
private def box12157_0_gram12_run0 : Option (Grid 12) := box12157_0_gram12_run0Rows.map Grid.ofRows
private theorem box12157_0_gram12_run0_eq : (box12157_0_gram0_right.bind (run row12157Orientation.signs 5 0x3120329893b793b5b375)) = box12157_0_gram12_run0 := by decide +kernel

private theorem box12157_0_gram12_run : box12157_0_gram0_right.bind (run row12157Orientation.signs 5 0x3120329893b793b5b375) = box12157_0_gram12_run0 :=
  box12157_0_gram12_run0_eq

def box12157_0_gram12 : Tree 12 := .close 5 0x3120329893b793b5b375
private theorem box12157_0_gram12_checked : box12157_0_gram12.checkToFrom row12157Orientation.signs (fun _ => false) box12157_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box12157_0_gram12_run (by decide +kernel)

def box12157_0_gram0 : Tree 12 := .split 14 0x3210605221303210a3755062605221303210b2965062403121303210 5 11 (-115063007060516) box12157_0_gram1 box12157_0_gram12
private theorem box12157_0_gram0_checked : box12157_0_gram0.checkToFrom row12157Orientation.signs (fun _ => false) box12157_0_start = true :=
  Tree.checkToFrom_split_eq box12157_0_gram0_run box12157_0_gram0_left_eq box12157_0_gram0_right_eq box12157_0_gram1_checked box12157_0_gram12_checked

def box12157_0 : CoherenceTree 12 := .box box12157_0_gram0

theorem box12157_0_checked : box12157_0.withAngles row12157Pattern row12157Orientation.signs row12157Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12157Pattern) (s := row12157Orientation.signs) (cuts := row12157Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box12157_0_gram0)
    box12157_0_start_eq box12157_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
