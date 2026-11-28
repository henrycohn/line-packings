module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box12.Bounds

/-! # Gram checks for row 30327 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30327_12_gram15_run : box30327_12_gram14_left.bind (run row30327Orientation.signs 0 0x0) = box30327_12_gram14_left :=
  run_from_zero row30327Orientation.signs 0 box30327_12_gram14_left

private def box30327_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram14_left 0 0 0 5 (163089952817594) false).map Grid.toRows)
private def box30327_12_gram15_left : Option (Grid 12) := box30327_12_gram15_leftRows.map Grid.ofRows
private theorem box30327_12_gram15_left_eq : splitChild? row30327Orientation.signs box30327_12_gram14_left 0 0 0 5 (163089952817594) false = box30327_12_gram15_left := by decide +kernel

private def box30327_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram14_left 0 0 0 5 (163089952817594) true).map Grid.toRows)
private def box30327_12_gram15_right : Option (Grid 12) := box30327_12_gram15_rightRows.map Grid.ofRows
private theorem box30327_12_gram15_right_eq : splitChild? row30327Orientation.signs box30327_12_gram14_left 0 0 0 5 (163089952817594) true = box30327_12_gram15_right := by decide +kernel

private def box30327_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram15_left.bind (run row30327Orientation.signs 4 0x2085508282102150))).map Grid.toRows)
private def box30327_12_gram16_run0 : Option (Grid 12) := box30327_12_gram16_run0Rows.map Grid.ofRows
private theorem box30327_12_gram16_run0_eq : (box30327_12_gram15_left.bind (run row30327Orientation.signs 4 0x2085508282102150)) = box30327_12_gram16_run0 := by decide +kernel

private theorem box30327_12_gram16_run : box30327_12_gram15_left.bind (run row30327Orientation.signs 4 0x2085508282102150) = box30327_12_gram16_run0 :=
  box30327_12_gram16_run0_eq

def box30327_12_gram16 : Tree 12 := .close 4 0x2085508282102150
private theorem box30327_12_gram16_checked : box30327_12_gram16.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box30327_12_gram16_run (by decide +kernel)

private def box30327_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram15_right.bind (run row30327Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30327_12_gram17_run0 : Option (Grid 12) := box30327_12_gram17_run0Rows.map Grid.ofRows
private theorem box30327_12_gram17_run0_eq : (box30327_12_gram15_right.bind (run row30327Orientation.signs 1 0x2150)) = box30327_12_gram17_run0 := by decide +kernel

private theorem box30327_12_gram17_run : box30327_12_gram15_right.bind (run row30327Orientation.signs 1 0x2150) = box30327_12_gram17_run0 :=
  box30327_12_gram17_run0_eq

private def box30327_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram17_run0 0 0 0 8 (72088758595503) false).map Grid.toRows)
private def box30327_12_gram17_left : Option (Grid 12) := box30327_12_gram17_leftRows.map Grid.ofRows
private theorem box30327_12_gram17_left_eq : splitChild? row30327Orientation.signs box30327_12_gram17_run0 0 0 0 8 (72088758595503) false = box30327_12_gram17_left := by decide +kernel

private def box30327_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram17_run0 0 0 0 8 (72088758595503) true).map Grid.toRows)
private def box30327_12_gram17_right : Option (Grid 12) := box30327_12_gram17_rightRows.map Grid.ofRows
private theorem box30327_12_gram17_right_eq : splitChild? row30327Orientation.signs box30327_12_gram17_run0 0 0 0 8 (72088758595503) true = box30327_12_gram17_right := by decide +kernel

private def box30327_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram17_left.bind (run row30327Orientation.signs 2 0x85208210))).map Grid.toRows)
private def box30327_12_gram18_run0 : Option (Grid 12) := box30327_12_gram18_run0Rows.map Grid.ofRows
private theorem box30327_12_gram18_run0_eq : (box30327_12_gram17_left.bind (run row30327Orientation.signs 2 0x85208210)) = box30327_12_gram18_run0 := by decide +kernel

private theorem box30327_12_gram18_run : box30327_12_gram17_left.bind (run row30327Orientation.signs 2 0x85208210) = box30327_12_gram18_run0 :=
  box30327_12_gram18_run0_eq

def box30327_12_gram18 : Tree 12 := .close 2 0x85208210
private theorem box30327_12_gram18_checked : box30327_12_gram18.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box30327_12_gram18_run (by decide +kernel)

private theorem box30327_12_gram19_run : box30327_12_gram17_right.bind (run row30327Orientation.signs 0 0x0) = box30327_12_gram17_right :=
  run_from_zero row30327Orientation.signs 0 box30327_12_gram17_right

private def box30327_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram17_right 0 0 0 5 (185840251373117) false).map Grid.toRows)
private def box30327_12_gram19_left : Option (Grid 12) := box30327_12_gram19_leftRows.map Grid.ofRows
private theorem box30327_12_gram19_left_eq : splitChild? row30327Orientation.signs box30327_12_gram17_right 0 0 0 5 (185840251373117) false = box30327_12_gram19_left := by decide +kernel

private def box30327_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram17_right 0 0 0 5 (185840251373117) true).map Grid.toRows)
private def box30327_12_gram19_right : Option (Grid 12) := box30327_12_gram19_rightRows.map Grid.ofRows
private theorem box30327_12_gram19_right_eq : splitChild? row30327Orientation.signs box30327_12_gram17_right 0 0 0 5 (185840251373117) true = box30327_12_gram19_right := by decide +kernel

private def box30327_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram19_left.bind (run row30327Orientation.signs 4 0x5280825082102150))).map Grid.toRows)
private def box30327_12_gram20_run0 : Option (Grid 12) := box30327_12_gram20_run0Rows.map Grid.ofRows
private theorem box30327_12_gram20_run0_eq : (box30327_12_gram19_left.bind (run row30327Orientation.signs 4 0x5280825082102150)) = box30327_12_gram20_run0 := by decide +kernel

private theorem box30327_12_gram20_run : box30327_12_gram19_left.bind (run row30327Orientation.signs 4 0x5280825082102150) = box30327_12_gram20_run0 :=
  box30327_12_gram20_run0_eq

def box30327_12_gram20 : Tree 12 := .close 4 0x5280825082102150
private theorem box30327_12_gram20_checked : box30327_12_gram20.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box30327_12_gram20_run (by decide +kernel)

private def box30327_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram19_right.bind (run row30327Orientation.signs 22 0x54828152421042a664a240a28210421040a28152405182104210815254a1a051821042a6a085a15240512150))).map Grid.toRows)
private def box30327_12_gram21_run0 : Option (Grid 12) := box30327_12_gram21_run0Rows.map Grid.ofRows
private theorem box30327_12_gram21_run0_eq : (box30327_12_gram19_right.bind (run row30327Orientation.signs 22 0x54828152421042a664a240a28210421040a28152405182104210815254a1a051821042a6a085a15240512150)) = box30327_12_gram21_run0 := by decide +kernel

private theorem box30327_12_gram21_run : box30327_12_gram19_right.bind (run row30327Orientation.signs 22 0x54828152421042a664a240a28210421040a28152405182104210815254a1a051821042a6a085a15240512150) = box30327_12_gram21_run0 :=
  box30327_12_gram21_run0_eq

private def box30327_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram21_run0 0 0 0 8 (94839057151026) false).map Grid.toRows)
private def box30327_12_gram21_left : Option (Grid 12) := box30327_12_gram21_leftRows.map Grid.ofRows
private theorem box30327_12_gram21_left_eq : splitChild? row30327Orientation.signs box30327_12_gram21_run0 0 0 0 8 (94839057151026) false = box30327_12_gram21_left := by decide +kernel

private def box30327_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram21_run0 0 0 0 8 (94839057151026) true).map Grid.toRows)
private def box30327_12_gram21_right : Option (Grid 12) := box30327_12_gram21_rightRows.map Grid.ofRows
private theorem box30327_12_gram21_right_eq : splitChild? row30327Orientation.signs box30327_12_gram21_run0 0 0 0 8 (94839057151026) true = box30327_12_gram21_right := by decide +kernel

private def box30327_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram21_left.bind (run row30327Orientation.signs 2 0x82508210))).map Grid.toRows)
private def box30327_12_gram22_run0 : Option (Grid 12) := box30327_12_gram22_run0Rows.map Grid.ofRows
private theorem box30327_12_gram22_run0_eq : (box30327_12_gram21_left.bind (run row30327Orientation.signs 2 0x82508210)) = box30327_12_gram22_run0 := by decide +kernel

private theorem box30327_12_gram22_run : box30327_12_gram21_left.bind (run row30327Orientation.signs 2 0x82508210) = box30327_12_gram22_run0 :=
  box30327_12_gram22_run0_eq

def box30327_12_gram22 : Tree 12 := .close 2 0x82508210
private theorem box30327_12_gram22_checked : box30327_12_gram22.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box30327_12_gram22_run (by decide +kernel)

private def box30327_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram21_right.bind (run row30327Orientation.signs 32 0x5280825050828250821021a5a1548120541040a2a05140515410421042a6a2b5b2852185a15464a240a2a1528152a0514051218054108210421042a6a2b582b5b28564a240a2a1528152a05140512180541082104210b2a842a664a240a2a1528152a051405121808210421042a6a1852185a08564a240a25482a15281524051218081508210))).map Grid.toRows)
private def box30327_12_gram23_run0 : Option (Grid 12) := box30327_12_gram23_run0Rows.map Grid.ofRows
private theorem box30327_12_gram23_run0_eq : (box30327_12_gram21_right.bind (run row30327Orientation.signs 32 0x5280825050828250821021a5a1548120541040a2a05140515410421042a6a2b5b2852185a15464a240a2a1528152a0514051218054108210421042a6a2b582b5b28564a240a2a1528152a05140512180541082104210b2a842a664a240a2a1528152a051405121808210421042a6a1852185a08564a240a25482a15281524051218081508210)) = box30327_12_gram23_run0 := by decide +kernel

private def box30327_12_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram23_run0.bind (run row30327Orientation.signs 32 0x5280825050828250821021a5a1548120541040a2a05140515410421042a6a2b5b2852185a15464a240a2a1528152a0514051218054108210421042a6a2b582b5b28564a240a2))).map Grid.toRows)
private def box30327_12_gram23_run32 : Option (Grid 12) := box30327_12_gram23_run32Rows.map Grid.ofRows
private theorem box30327_12_gram23_run32_eq : (box30327_12_gram23_run0.bind (run row30327Orientation.signs 32 0x5280825050828250821021a5a1548120541040a2a05140515410421042a6a2b5b2852185a15464a240a2a1528152a0514051218054108210421042a6a2b582b5b28564a240a2)) = box30327_12_gram23_run32 := by decide +kernel

private def box30327_12_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram23_run32.bind (run row30327Orientation.signs 3 0x528082505082))).map Grid.toRows)
private def box30327_12_gram23_run64 : Option (Grid 12) := box30327_12_gram23_run64Rows.map Grid.ofRows
private theorem box30327_12_gram23_run64_eq : (box30327_12_gram23_run32.bind (run row30327Orientation.signs 3 0x528082505082)) = box30327_12_gram23_run64 := by decide +kernel

private theorem box30327_12_gram23_run : box30327_12_gram21_right.bind (run row30327Orientation.signs 67 0x5280825050828250821021a5a1548120541040a2a05140515410421042a6a2b5b2852185a15464a240a2a1528152a0514051218054108210421042a6a2b582b5b28564a240a2a1528152a05140512180541082104210b2a842a664a240a2a1528152a051405121808210421042a6a1852185a08564a240a25482a15281524051218081508210) = box30327_12_gram23_run64 :=
  run_from_eq row30327Orientation.signs 32 35 0x5280825050828250821021a5a1548120541040a2a05140515410421042a6a2b5b2852185a15464a240a2a1528152a0514051218054108210421042a6a2b582b5b28564a240a2a1528152a05140512180541082104210b2a842a664a240a2a1528152a051405121808210421042a6a1852185a08564a240a25482a15281524051218081508210 box30327_12_gram23_run0_eq (run_from_eq row30327Orientation.signs 32 3 0x5280825050828250821021a5a1548120541040a2a05140515410421042a6a2b5b2852185a15464a240a2a1528152a0514051218054108210421042a6a2b582b5b28564a240a2 box30327_12_gram23_run32_eq (box30327_12_gram23_run64_eq))

def box30327_12_gram23 : Tree 12 := .close 67 0x5280825050828250821021a5a1548120541040a2a05140515410421042a6a2b5b2852185a15464a240a2a1528152a0514051218054108210421042a6a2b582b5b28564a240a2a1528152a05140512180541082104210b2a842a664a240a2a1528152a051405121808210421042a6a1852185a08564a240a25482a15281524051218081508210
private theorem box30327_12_gram23_checked : box30327_12_gram23.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box30327_12_gram23_run (by decide +kernel)

def box30327_12_gram21 : Tree 12 := .split 22 0x54828152421042a664a240a28210421040a28152405182104210815254a1a051821042a6a085a15240512150 0 8 (94839057151026) box30327_12_gram22 box30327_12_gram23
private theorem box30327_12_gram21_checked : box30327_12_gram21.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram19_right = true :=
  Tree.checkToFrom_split_eq box30327_12_gram21_run box30327_12_gram21_left_eq box30327_12_gram21_right_eq box30327_12_gram22_checked box30327_12_gram23_checked

def box30327_12_gram19 : Tree 12 := .split 0 0x0 0 5 (185840251373117) box30327_12_gram20 box30327_12_gram21
private theorem box30327_12_gram19_checked : box30327_12_gram19.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box30327_12_gram19_run box30327_12_gram19_left_eq box30327_12_gram19_right_eq box30327_12_gram20_checked box30327_12_gram21_checked

def box30327_12_gram17 : Tree 12 := .split 1 0x2150 0 8 (72088758595503) box30327_12_gram18 box30327_12_gram19
private theorem box30327_12_gram17_checked : box30327_12_gram17.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram15_right = true :=
  Tree.checkToFrom_split_eq box30327_12_gram17_run box30327_12_gram17_left_eq box30327_12_gram17_right_eq box30327_12_gram18_checked box30327_12_gram19_checked

def box30327_12_gram15 : Tree 12 := .split 0 0x0 0 5 (163089952817594) box30327_12_gram16 box30327_12_gram17
theorem box30327_12_gram15_checked : box30327_12_gram15.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box30327_12_gram15_run box30327_12_gram15_left_eq box30327_12_gram15_right_eq box30327_12_gram16_checked box30327_12_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
