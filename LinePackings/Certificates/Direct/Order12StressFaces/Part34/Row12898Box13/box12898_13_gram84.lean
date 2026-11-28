module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box13.Bounds

/-! # Gram checks for row 12898 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12898_13_gram84_run : box12898_13_gram38_right.bind (run row12898Orientation.signs 0 0x0) = box12898_13_gram38_right :=
  run_from_zero row12898Orientation.signs 0 box12898_13_gram38_right

private def box12898_13_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram38_right 0 0 6 7 (50103980188107) false).map Grid.toRows)
private def box12898_13_gram84_left : Option (Grid 12) := box12898_13_gram84_leftRows.map Grid.ofRows
private theorem box12898_13_gram84_left_eq : splitChild? row12898Orientation.signs box12898_13_gram38_right 0 0 6 7 (50103980188107) false = box12898_13_gram84_left := by decide +kernel

private def box12898_13_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram38_right 0 0 6 7 (50103980188107) true).map Grid.toRows)
private def box12898_13_gram84_right : Option (Grid 12) := box12898_13_gram84_rightRows.map Grid.ofRows
private theorem box12898_13_gram84_right_eq : splitChild? row12898Orientation.signs box12898_13_gram38_right 0 0 6 7 (50103980188107) true = box12898_13_gram84_right := by decide +kernel

private def box12898_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram84_left.bind (run row12898Orientation.signs 2 0x9786a876))).map Grid.toRows)
private def box12898_13_gram85_run0 : Option (Grid 12) := box12898_13_gram85_run0Rows.map Grid.ofRows
private theorem box12898_13_gram85_run0_eq : (box12898_13_gram84_left.bind (run row12898Orientation.signs 2 0x9786a876)) = box12898_13_gram85_run0 := by decide +kernel

private theorem box12898_13_gram85_run : box12898_13_gram84_left.bind (run row12898Orientation.signs 2 0x9786a876) = box12898_13_gram85_run0 :=
  box12898_13_gram85_run0_eq

private def box12898_13_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram85_run0 0 0 7 8 (181356286078583) false).map Grid.toRows)
private def box12898_13_gram85_left : Option (Grid 12) := box12898_13_gram85_leftRows.map Grid.ofRows
private theorem box12898_13_gram85_left_eq : splitChild? row12898Orientation.signs box12898_13_gram85_run0 0 0 7 8 (181356286078583) false = box12898_13_gram85_left := by decide +kernel

private def box12898_13_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram85_run0 0 0 7 8 (181356286078583) true).map Grid.toRows)
private def box12898_13_gram85_right : Option (Grid 12) := box12898_13_gram85_rightRows.map Grid.ofRows
private theorem box12898_13_gram85_right_eq : splitChild? row12898Orientation.signs box12898_13_gram85_run0 0 0 7 8 (181356286078583) true = box12898_13_gram85_right := by decide +kernel

private def box12898_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram85_left.bind (run row12898Orientation.signs 32 0x64a86498849664a86498849664a86498849664a86498849664a8649884966498849664a864988496213064a8649884966498849697838273326072b964a8649893b684969783b68393b863b864a8b687b387))).map Grid.toRows)
private def box12898_13_gram86_run0 : Option (Grid 12) := box12898_13_gram86_run0Rows.map Grid.ofRows
private theorem box12898_13_gram86_run0_eq : (box12898_13_gram85_left.bind (run row12898Orientation.signs 32 0x64a86498849664a86498849664a86498849664a86498849664a8649884966498849664a864988496213064a8649884966498849697838273326072b964a8649893b684969783b68393b863b864a8b687b387)) = box12898_13_gram86_run0 := by decide +kernel

private def box12898_13_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram86_run0.bind (run row12898Orientation.signs 9 0x64a86498849664a86498849664a864988496))).map Grid.toRows)
private def box12898_13_gram86_run32 : Option (Grid 12) := box12898_13_gram86_run32Rows.map Grid.ofRows
private theorem box12898_13_gram86_run32_eq : (box12898_13_gram86_run0.bind (run row12898Orientation.signs 9 0x64a86498849664a86498849664a864988496)) = box12898_13_gram86_run32 := by decide +kernel

private theorem box12898_13_gram86_run : box12898_13_gram85_left.bind (run row12898Orientation.signs 41 0x64a86498849664a86498849664a86498849664a86498849664a8649884966498849664a864988496213064a8649884966498849697838273326072b964a8649893b684969783b68393b863b864a8b687b387) = box12898_13_gram86_run32 :=
  run_from_eq row12898Orientation.signs 32 9 0x64a86498849664a86498849664a86498849664a86498849664a8649884966498849664a864988496213064a8649884966498849697838273326072b964a8649893b684969783b68393b863b864a8b687b387 box12898_13_gram86_run0_eq (box12898_13_gram86_run32_eq)

private def box12898_13_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram86_run32 0 0 6 7 (38893136145217) false).map Grid.toRows)
private def box12898_13_gram86_left : Option (Grid 12) := box12898_13_gram86_leftRows.map Grid.ofRows
private theorem box12898_13_gram86_left_eq : splitChild? row12898Orientation.signs box12898_13_gram86_run32 0 0 6 7 (38893136145217) false = box12898_13_gram86_left := by decide +kernel

private def box12898_13_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram86_run32 0 0 6 7 (38893136145217) true).map Grid.toRows)
private def box12898_13_gram86_right : Option (Grid 12) := box12898_13_gram86_rightRows.map Grid.ofRows
private theorem box12898_13_gram86_right_eq : splitChild? row12898Orientation.signs box12898_13_gram86_run32 0 0 6 7 (38893136145217) true = box12898_13_gram86_right := by decide +kernel

private def box12898_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram86_left.bind (run row12898Orientation.signs 32 0x763272612130321072b9b297927621766194978372632130321072b964a86498219772a6849693769176a2946194978372b963b864a842a8649861a7b6878496a9869786a8769376a276))).map Grid.toRows)
private def box12898_13_gram87_run0 : Option (Grid 12) := box12898_13_gram87_run0Rows.map Grid.ofRows
private theorem box12898_13_gram87_run0_eq : (box12898_13_gram86_left.bind (run row12898Orientation.signs 32 0x763272612130321072b9b297927621766194978372632130321072b964a86498219772a6849693769176a2946194978372b963b864a842a8649861a7b6878496a9869786a8769376a276)) = box12898_13_gram87_run0 := by decide +kernel

private def box12898_13_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram87_run0.bind (run row12898Orientation.signs 5 0x763272612130321072b9))).map Grid.toRows)
private def box12898_13_gram87_run32 : Option (Grid 12) := box12898_13_gram87_run32Rows.map Grid.ofRows
private theorem box12898_13_gram87_run32_eq : (box12898_13_gram87_run0.bind (run row12898Orientation.signs 5 0x763272612130321072b9)) = box12898_13_gram87_run32 := by decide +kernel

private theorem box12898_13_gram87_run : box12898_13_gram86_left.bind (run row12898Orientation.signs 37 0x763272612130321072b9b297927621766194978372632130321072b964a86498219772a6849693769176a2946194978372b963b864a842a8649861a7b6878496a9869786a8769376a276) = box12898_13_gram87_run32 :=
  run_from_eq row12898Orientation.signs 32 5 0x763272612130321072b9b297927621766194978372632130321072b964a86498219772a6849693769176a2946194978372b963b864a842a8649861a7b6878496a9869786a8769376a276 box12898_13_gram87_run0_eq (box12898_13_gram87_run32_eq)

def box12898_13_gram87 : Tree 12 := .close 37 0x763272612130321072b9b297927621766194978372632130321072b964a86498219772a6849693769176a2946194978372b963b864a842a8649861a7b6878496a9869786a8769376a276
private theorem box12898_13_gram87_checked : box12898_13_gram87.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram86_left = true :=
  Tree.checkToFrom_close_eq box12898_13_gram87_run (by decide +kernel)

private def box12898_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram86_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_13_gram88_run0 : Option (Grid 12) := box12898_13_gram88_run0Rows.map Grid.ofRows
private theorem box12898_13_gram88_run0_eq : (box12898_13_gram86_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_13_gram88_run0 := by decide +kernel

private theorem box12898_13_gram88_run : box12898_13_gram86_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_13_gram88_run0 :=
  box12898_13_gram88_run0_eq

def box12898_13_gram88 : Tree 12 := .close 1 0x8076
private theorem box12898_13_gram88_checked : box12898_13_gram88.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram86_right = true :=
  Tree.checkToFrom_close_eq box12898_13_gram88_run (by decide +kernel)

def box12898_13_gram86 : Tree 12 := .split 41 0x64a86498849664a86498849664a86498849664a86498849664a8649884966498849664a864988496213064a8649884966498849697838273326072b964a8649893b684969783b68393b863b864a8b687b387 6 7 (38893136145217) box12898_13_gram87 box12898_13_gram88
private theorem box12898_13_gram86_checked : box12898_13_gram86.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram85_left = true :=
  Tree.checkToFrom_split_eq box12898_13_gram86_run box12898_13_gram86_left_eq box12898_13_gram86_right_eq box12898_13_gram87_checked box12898_13_gram88_checked

private def box12898_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram85_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_13_gram89_run0 : Option (Grid 12) := box12898_13_gram89_run0Rows.map Grid.ofRows
private theorem box12898_13_gram89_run0_eq : (box12898_13_gram85_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_13_gram89_run0 := by decide +kernel

private theorem box12898_13_gram89_run : box12898_13_gram85_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_13_gram89_run0 :=
  box12898_13_gram89_run0_eq

def box12898_13_gram89 : Tree 12 := .close 1 0x8076
private theorem box12898_13_gram89_checked : box12898_13_gram89.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram85_right = true :=
  Tree.checkToFrom_close_eq box12898_13_gram89_run (by decide +kernel)

def box12898_13_gram85 : Tree 12 := .split 2 0x9786a876 7 8 (181356286078583) box12898_13_gram86 box12898_13_gram89
private theorem box12898_13_gram85_checked : box12898_13_gram85.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram84_left = true :=
  Tree.checkToFrom_split_eq box12898_13_gram85_run box12898_13_gram85_left_eq box12898_13_gram85_right_eq box12898_13_gram86_checked box12898_13_gram89_checked

private def box12898_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram84_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_13_gram90_run0 : Option (Grid 12) := box12898_13_gram90_run0Rows.map Grid.ofRows
private theorem box12898_13_gram90_run0_eq : (box12898_13_gram84_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_13_gram90_run0 := by decide +kernel

private theorem box12898_13_gram90_run : box12898_13_gram84_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_13_gram90_run0 :=
  box12898_13_gram90_run0_eq

def box12898_13_gram90 : Tree 12 := .close 1 0x8076
private theorem box12898_13_gram90_checked : box12898_13_gram90.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram84_right = true :=
  Tree.checkToFrom_close_eq box12898_13_gram90_run (by decide +kernel)

def box12898_13_gram84 : Tree 12 := .split 0 0x0 6 7 (50103980188107) box12898_13_gram85 box12898_13_gram90
theorem box12898_13_gram84_checked : box12898_13_gram84.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram38_right = true :=
  Tree.checkToFrom_split_eq box12898_13_gram84_run box12898_13_gram84_left_eq box12898_13_gram84_right_eq box12898_13_gram85_checked box12898_13_gram90_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
