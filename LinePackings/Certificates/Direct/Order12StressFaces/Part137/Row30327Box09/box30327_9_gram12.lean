module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box09.Bounds

/-! # Gram checks for row 30327 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30327_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram0_right.bind (run row30327Orientation.signs 1 0x4051))).map Grid.toRows)
private def box30327_9_gram12_run0 : Option (Grid 12) := box30327_9_gram12_run0Rows.map Grid.ofRows
private theorem box30327_9_gram12_run0_eq : (box30327_9_gram0_right.bind (run row30327Orientation.signs 1 0x4051)) = box30327_9_gram12_run0 := by decide +kernel

private theorem box30327_9_gram12_run : box30327_9_gram0_right.bind (run row30327Orientation.signs 1 0x4051) = box30327_9_gram12_run0 :=
  box30327_9_gram12_run0_eq

private def box30327_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_9_gram12_run0 0 0 0 8 (115399824534877) false).map Grid.toRows)
private def box30327_9_gram12_left : Option (Grid 12) := box30327_9_gram12_leftRows.map Grid.ofRows
private theorem box30327_9_gram12_left_eq : splitChild? row30327Orientation.signs box30327_9_gram12_run0 0 0 0 8 (115399824534877) false = box30327_9_gram12_left := by decide +kernel

private def box30327_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_9_gram12_run0 0 0 0 8 (115399824534877) true).map Grid.toRows)
private def box30327_9_gram12_right : Option (Grid 12) := box30327_9_gram12_rightRows.map Grid.ofRows
private theorem box30327_9_gram12_right_eq : splitChild? row30327Orientation.signs box30327_9_gram12_run0 0 0 0 8 (115399824534877) true = box30327_9_gram12_right := by decide +kernel

private theorem box30327_9_gram13_run : box30327_9_gram12_left.bind (run row30327Orientation.signs 0 0x0) = box30327_9_gram12_left :=
  run_from_zero row30327Orientation.signs 0 box30327_9_gram12_left

private def box30327_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_9_gram12_left 0 0 0 5 (161441033371359) false).map Grid.toRows)
private def box30327_9_gram13_left : Option (Grid 12) := box30327_9_gram13_leftRows.map Grid.ofRows
private theorem box30327_9_gram13_left_eq : splitChild? row30327Orientation.signs box30327_9_gram12_left 0 0 0 5 (161441033371359) false = box30327_9_gram13_left := by decide +kernel

private def box30327_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_9_gram12_left 0 0 0 5 (161441033371359) true).map Grid.toRows)
private def box30327_9_gram13_right : Option (Grid 12) := box30327_9_gram13_rightRows.map Grid.ofRows
private theorem box30327_9_gram13_right_eq : splitChild? row30327Orientation.signs box30327_9_gram12_left 0 0 0 5 (161441033371359) true = box30327_9_gram13_right := by decide +kernel

private def box30327_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram13_left.bind (run row30327Orientation.signs 3 0x508282102150))).map Grid.toRows)
private def box30327_9_gram14_run0 : Option (Grid 12) := box30327_9_gram14_run0Rows.map Grid.ofRows
private theorem box30327_9_gram14_run0_eq : (box30327_9_gram13_left.bind (run row30327Orientation.signs 3 0x508282102150)) = box30327_9_gram14_run0 := by decide +kernel

private theorem box30327_9_gram14_run : box30327_9_gram13_left.bind (run row30327Orientation.signs 3 0x508282102150) = box30327_9_gram14_run0 :=
  box30327_9_gram14_run0_eq

def box30327_9_gram14 : Tree 12 := .close 3 0x508282102150
private theorem box30327_9_gram14_checked : box30327_9_gram14.checkToFrom row30327Orientation.signs (fun _ => false) box30327_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box30327_9_gram14_run (by decide +kernel)

private def box30327_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram13_right.bind (run row30327Orientation.signs 2 0x60522150))).map Grid.toRows)
private def box30327_9_gram15_run0 : Option (Grid 12) := box30327_9_gram15_run0Rows.map Grid.ofRows
private theorem box30327_9_gram15_run0_eq : (box30327_9_gram13_right.bind (run row30327Orientation.signs 2 0x60522150)) = box30327_9_gram15_run0 := by decide +kernel

private theorem box30327_9_gram15_run : box30327_9_gram13_right.bind (run row30327Orientation.signs 2 0x60522150) = box30327_9_gram15_run0 :=
  box30327_9_gram15_run0_eq

private def box30327_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_9_gram15_run0 0 0 0 8 (69358615698395) false).map Grid.toRows)
private def box30327_9_gram15_left : Option (Grid 12) := box30327_9_gram15_leftRows.map Grid.ofRows
private theorem box30327_9_gram15_left_eq : splitChild? row30327Orientation.signs box30327_9_gram15_run0 0 0 0 8 (69358615698395) false = box30327_9_gram15_left := by decide +kernel

private def box30327_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_9_gram15_run0 0 0 0 8 (69358615698395) true).map Grid.toRows)
private def box30327_9_gram15_right : Option (Grid 12) := box30327_9_gram15_rightRows.map Grid.ofRows
private theorem box30327_9_gram15_right_eq : splitChild? row30327Orientation.signs box30327_9_gram15_run0 0 0 0 8 (69358615698395) true = box30327_9_gram15_right := by decide +kernel

private def box30327_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram15_left.bind (run row30327Orientation.signs 2 0x85208210))).map Grid.toRows)
private def box30327_9_gram16_run0 : Option (Grid 12) := box30327_9_gram16_run0Rows.map Grid.ofRows
private theorem box30327_9_gram16_run0_eq : (box30327_9_gram15_left.bind (run row30327Orientation.signs 2 0x85208210)) = box30327_9_gram16_run0 := by decide +kernel

private theorem box30327_9_gram16_run : box30327_9_gram15_left.bind (run row30327Orientation.signs 2 0x85208210) = box30327_9_gram16_run0 :=
  box30327_9_gram16_run0_eq

def box30327_9_gram16 : Tree 12 := .close 2 0x85208210
private theorem box30327_9_gram16_checked : box30327_9_gram16.checkToFrom row30327Orientation.signs (fun _ => false) box30327_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box30327_9_gram16_run (by decide +kernel)

private def box30327_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram15_right.bind (run row30327Orientation.signs 1 0x8210))).map Grid.toRows)
private def box30327_9_gram17_run0 : Option (Grid 12) := box30327_9_gram17_run0Rows.map Grid.ofRows
private theorem box30327_9_gram17_run0_eq : (box30327_9_gram15_right.bind (run row30327Orientation.signs 1 0x8210)) = box30327_9_gram17_run0 := by decide +kernel

private theorem box30327_9_gram17_run : box30327_9_gram15_right.bind (run row30327Orientation.signs 1 0x8210) = box30327_9_gram17_run0 :=
  box30327_9_gram17_run0_eq

private def box30327_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_9_gram17_run0 0 0 0 5 (184461637789600) false).map Grid.toRows)
private def box30327_9_gram17_left : Option (Grid 12) := box30327_9_gram17_leftRows.map Grid.ofRows
private theorem box30327_9_gram17_left_eq : splitChild? row30327Orientation.signs box30327_9_gram17_run0 0 0 0 5 (184461637789600) false = box30327_9_gram17_left := by decide +kernel

private def box30327_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_9_gram17_run0 0 0 0 5 (184461637789600) true).map Grid.toRows)
private def box30327_9_gram17_right : Option (Grid 12) := box30327_9_gram17_rightRows.map Grid.ofRows
private theorem box30327_9_gram17_right_eq : splitChild? row30327Orientation.signs box30327_9_gram17_run0 0 0 0 5 (184461637789600) true = box30327_9_gram17_right := by decide +kernel

private def box30327_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram17_left.bind (run row30327Orientation.signs 2 0x80528250))).map Grid.toRows)
private def box30327_9_gram18_run0 : Option (Grid 12) := box30327_9_gram18_run0Rows.map Grid.ofRows
private theorem box30327_9_gram18_run0_eq : (box30327_9_gram17_left.bind (run row30327Orientation.signs 2 0x80528250)) = box30327_9_gram18_run0 := by decide +kernel

private theorem box30327_9_gram18_run : box30327_9_gram17_left.bind (run row30327Orientation.signs 2 0x80528250) = box30327_9_gram18_run0 :=
  box30327_9_gram18_run0_eq

def box30327_9_gram18 : Tree 12 := .close 2 0x80528250
private theorem box30327_9_gram18_checked : box30327_9_gram18.checkToFrom row30327Orientation.signs (fun _ => false) box30327_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box30327_9_gram18_run (by decide +kernel)

private def box30327_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram17_right.bind (run row30327Orientation.signs 32 0x5041542042a664a2405240515410421042a621a5a15464a240a2a051405121805410421042a621a5a15464a240a2a1528142a051405121805410421042a6a15464a240a2a1528142a0514051218054108210421042a664a240a2a15281424051218054108210421042a664a240a28152a0518210421042a640a6a1852185a08564a2a1528152605242514051815021506520))).map Grid.toRows)
private def box30327_9_gram19_run0 : Option (Grid 12) := box30327_9_gram19_run0Rows.map Grid.ofRows
private theorem box30327_9_gram19_run0_eq : (box30327_9_gram17_right.bind (run row30327Orientation.signs 32 0x5041542042a664a2405240515410421042a621a5a15464a240a2a051405121805410421042a621a5a15464a240a2a1528142a051405121805410421042a6a15464a240a2a1528142a0514051218054108210421042a664a240a2a15281424051218054108210421042a664a240a28152a0518210421042a640a6a1852185a08564a2a1528152605242514051815021506520)) = box30327_9_gram19_run0 := by decide +kernel

private def box30327_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram19_run0.bind (run row30327Orientation.signs 32 0x5041542042a664a2405240515410421042a621a5a15464a240a2a051405121805410421042a621a5a15464a240a2a1528142a051405121805410421042a6a15464a240a2a1528142a0514051218054108210))).map Grid.toRows)
private def box30327_9_gram19_run32 : Option (Grid 12) := box30327_9_gram19_run32Rows.map Grid.ofRows
private theorem box30327_9_gram19_run32_eq : (box30327_9_gram19_run0.bind (run row30327Orientation.signs 32 0x5041542042a664a2405240515410421042a621a5a15464a240a2a051405121805410421042a621a5a15464a240a2a1528142a051405121805410421042a6a15464a240a2a1528142a0514051218054108210)) = box30327_9_gram19_run32 := by decide +kernel

private def box30327_9_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram19_run32.bind (run row30327Orientation.signs 9 0x5041542042a664a2405240515410421042a6))).map Grid.toRows)
private def box30327_9_gram19_run64 : Option (Grid 12) := box30327_9_gram19_run64Rows.map Grid.ofRows
private theorem box30327_9_gram19_run64_eq : (box30327_9_gram19_run32.bind (run row30327Orientation.signs 9 0x5041542042a664a2405240515410421042a6)) = box30327_9_gram19_run64 := by decide +kernel

private theorem box30327_9_gram19_run : box30327_9_gram17_right.bind (run row30327Orientation.signs 73 0x5041542042a664a2405240515410421042a621a5a15464a240a2a051405121805410421042a621a5a15464a240a2a1528142a051405121805410421042a6a15464a240a2a1528142a0514051218054108210421042a664a240a2a15281424051218054108210421042a664a240a28152a0518210421042a640a6a1852185a08564a2a1528152605242514051815021506520) = box30327_9_gram19_run64 :=
  run_from_eq row30327Orientation.signs 32 41 0x5041542042a664a2405240515410421042a621a5a15464a240a2a051405121805410421042a621a5a15464a240a2a1528142a051405121805410421042a6a15464a240a2a1528142a0514051218054108210421042a664a240a2a15281424051218054108210421042a664a240a28152a0518210421042a640a6a1852185a08564a2a1528152605242514051815021506520 box30327_9_gram19_run0_eq (run_from_eq row30327Orientation.signs 32 9 0x5041542042a664a2405240515410421042a621a5a15464a240a2a051405121805410421042a621a5a15464a240a2a1528142a051405121805410421042a6a15464a240a2a1528142a0514051218054108210 box30327_9_gram19_run32_eq (box30327_9_gram19_run64_eq))

def box30327_9_gram19 : Tree 12 := .close 73 0x5041542042a664a2405240515410421042a621a5a15464a240a2a051405121805410421042a621a5a15464a240a2a1528142a051405121805410421042a6a15464a240a2a1528142a0514051218054108210421042a664a240a2a15281424051218054108210421042a664a240a28152a0518210421042a640a6a1852185a08564a2a1528152605242514051815021506520
private theorem box30327_9_gram19_checked : box30327_9_gram19.checkToFrom row30327Orientation.signs (fun _ => false) box30327_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box30327_9_gram19_run (by decide +kernel)

def box30327_9_gram17 : Tree 12 := .split 1 0x8210 0 5 (184461637789600) box30327_9_gram18 box30327_9_gram19
private theorem box30327_9_gram17_checked : box30327_9_gram17.checkToFrom row30327Orientation.signs (fun _ => false) box30327_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box30327_9_gram17_run box30327_9_gram17_left_eq box30327_9_gram17_right_eq box30327_9_gram18_checked box30327_9_gram19_checked

def box30327_9_gram15 : Tree 12 := .split 2 0x60522150 0 8 (69358615698395) box30327_9_gram16 box30327_9_gram17
private theorem box30327_9_gram15_checked : box30327_9_gram15.checkToFrom row30327Orientation.signs (fun _ => false) box30327_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box30327_9_gram15_run box30327_9_gram15_left_eq box30327_9_gram15_right_eq box30327_9_gram16_checked box30327_9_gram17_checked

def box30327_9_gram13 : Tree 12 := .split 0 0x0 0 5 (161441033371359) box30327_9_gram14 box30327_9_gram15
private theorem box30327_9_gram13_checked : box30327_9_gram13.checkToFrom row30327Orientation.signs (fun _ => false) box30327_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box30327_9_gram13_run box30327_9_gram13_left_eq box30327_9_gram13_right_eq box30327_9_gram14_checked box30327_9_gram15_checked

private theorem box30327_9_gram20_run : box30327_9_gram12_right.bind (run row30327Orientation.signs 0 0x0) = box30327_9_gram12_right :=
  run_from_zero row30327Orientation.signs 0 box30327_9_gram12_right

private def box30327_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_9_gram12_right 0 0 0 5 (161441033371359) false).map Grid.toRows)
private def box30327_9_gram20_left : Option (Grid 12) := box30327_9_gram20_leftRows.map Grid.ofRows
private theorem box30327_9_gram20_left_eq : splitChild? row30327Orientation.signs box30327_9_gram12_right 0 0 0 5 (161441033371359) false = box30327_9_gram20_left := by decide +kernel

private def box30327_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_9_gram12_right 0 0 0 5 (161441033371359) true).map Grid.toRows)
private def box30327_9_gram20_right : Option (Grid 12) := box30327_9_gram20_rightRows.map Grid.ofRows
private theorem box30327_9_gram20_right_eq : splitChild? row30327Orientation.signs box30327_9_gram12_right 0 0 0 5 (161441033371359) true = box30327_9_gram20_right := by decide +kernel

private def box30327_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram20_left.bind (run row30327Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30327_9_gram21_run0 : Option (Grid 12) := box30327_9_gram21_run0Rows.map Grid.ofRows
private theorem box30327_9_gram21_run0_eq : (box30327_9_gram20_left.bind (run row30327Orientation.signs 1 0x6052)) = box30327_9_gram21_run0 := by decide +kernel

private theorem box30327_9_gram21_run : box30327_9_gram20_left.bind (run row30327Orientation.signs 1 0x6052) = box30327_9_gram21_run0 :=
  box30327_9_gram21_run0_eq

private def box30327_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_9_gram21_run0 0 0 0 8 (161441033371359) false).map Grid.toRows)
private def box30327_9_gram21_left : Option (Grid 12) := box30327_9_gram21_leftRows.map Grid.ofRows
private theorem box30327_9_gram21_left_eq : splitChild? row30327Orientation.signs box30327_9_gram21_run0 0 0 0 8 (161441033371359) false = box30327_9_gram21_left := by decide +kernel

private def box30327_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_9_gram21_run0 0 0 0 8 (161441033371359) true).map Grid.toRows)
private def box30327_9_gram21_right : Option (Grid 12) := box30327_9_gram21_rightRows.map Grid.ofRows
private theorem box30327_9_gram21_right_eq : splitChild? row30327Orientation.signs box30327_9_gram21_run0 0 0 0 8 (161441033371359) true = box30327_9_gram21_right := by decide +kernel

private theorem box30327_9_gram22_run : box30327_9_gram21_left.bind (run row30327Orientation.signs 0 0x0) = box30327_9_gram21_left :=
  run_from_zero row30327Orientation.signs 0 box30327_9_gram21_left

private def box30327_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_9_gram21_left 0 0 0 5 (138420428953118) false).map Grid.toRows)
private def box30327_9_gram22_left : Option (Grid 12) := box30327_9_gram22_leftRows.map Grid.ofRows
private theorem box30327_9_gram22_left_eq : splitChild? row30327Orientation.signs box30327_9_gram21_left 0 0 0 5 (138420428953118) false = box30327_9_gram22_left := by decide +kernel

private def box30327_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_9_gram21_left 0 0 0 5 (138420428953118) true).map Grid.toRows)
private def box30327_9_gram22_right : Option (Grid 12) := box30327_9_gram22_rightRows.map Grid.ofRows
private theorem box30327_9_gram22_right_eq : splitChild? row30327Orientation.signs box30327_9_gram21_left 0 0 0 5 (138420428953118) true = box30327_9_gram22_right := by decide +kernel

private def box30327_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram22_left.bind (run row30327Orientation.signs 7 0x5280825050828052825082102150))).map Grid.toRows)
private def box30327_9_gram23_run0 : Option (Grid 12) := box30327_9_gram23_run0Rows.map Grid.ofRows
private theorem box30327_9_gram23_run0_eq : (box30327_9_gram22_left.bind (run row30327Orientation.signs 7 0x5280825050828052825082102150)) = box30327_9_gram23_run0 := by decide +kernel

private theorem box30327_9_gram23_run : box30327_9_gram22_left.bind (run row30327Orientation.signs 7 0x5280825050828052825082102150) = box30327_9_gram23_run0 :=
  box30327_9_gram23_run0_eq

def box30327_9_gram23 : Tree 12 := .close 7 0x5280825050828052825082102150
private theorem box30327_9_gram23_checked : box30327_9_gram23.checkToFrom row30327Orientation.signs (fun _ => false) box30327_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box30327_9_gram23_run (by decide +kernel)

private def box30327_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram22_right.bind (run row30327Orientation.signs 32 0x64977496769464a2a482a6b076b0b7a074a0421074a942a640a6a2b5b285b085a08570b3a083a982a482b052a0528052a3b131808250815042a682b5b2a5a28564a2a08281528052b2a182508210421040a6a185a0856052405181502150))).map Grid.toRows)
private def box30327_9_gram24_run0 : Option (Grid 12) := box30327_9_gram24_run0Rows.map Grid.ofRows
private theorem box30327_9_gram24_run0_eq : (box30327_9_gram22_right.bind (run row30327Orientation.signs 32 0x64977496769464a2a482a6b076b0b7a074a0421074a942a640a6a2b5b285b085a08570b3a083a982a482b052a0528052a3b131808250815042a682b5b2a5a28564a2a08281528052b2a182508210421040a6a185a0856052405181502150)) = box30327_9_gram24_run0 := by decide +kernel

private def box30327_9_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram24_run0.bind (run row30327Orientation.signs 15 0x64977496769464a2a482a6b076b0b7a074a0421074a942a640a6a2b5b285))).map Grid.toRows)
private def box30327_9_gram24_run32 : Option (Grid 12) := box30327_9_gram24_run32Rows.map Grid.ofRows
private theorem box30327_9_gram24_run32_eq : (box30327_9_gram24_run0.bind (run row30327Orientation.signs 15 0x64977496769464a2a482a6b076b0b7a074a0421074a942a640a6a2b5b285)) = box30327_9_gram24_run32 := by decide +kernel

private theorem box30327_9_gram24_run : box30327_9_gram22_right.bind (run row30327Orientation.signs 47 0x64977496769464a2a482a6b076b0b7a074a0421074a942a640a6a2b5b285b085a08570b3a083a982a482b052a0528052a3b131808250815042a682b5b2a5a28564a2a08281528052b2a182508210421040a6a185a0856052405181502150) = box30327_9_gram24_run32 :=
  run_from_eq row30327Orientation.signs 32 15 0x64977496769464a2a482a6b076b0b7a074a0421074a942a640a6a2b5b285b085a08570b3a083a982a482b052a0528052a3b131808250815042a682b5b2a5a28564a2a08281528052b2a182508210421040a6a185a0856052405181502150 box30327_9_gram24_run0_eq (box30327_9_gram24_run32_eq)

def box30327_9_gram24 : Tree 12 := .close 47 0x64977496769464a2a482a6b076b0b7a074a0421074a942a640a6a2b5b285b085a08570b3a083a982a482b052a0528052a3b131808250815042a682b5b2a5a28564a2a08281528052b2a182508210421040a6a185a0856052405181502150
private theorem box30327_9_gram24_checked : box30327_9_gram24.checkToFrom row30327Orientation.signs (fun _ => false) box30327_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box30327_9_gram24_run (by decide +kernel)

def box30327_9_gram22 : Tree 12 := .split 0 0x0 0 5 (138420428953118) box30327_9_gram23 box30327_9_gram24
private theorem box30327_9_gram22_checked : box30327_9_gram22.checkToFrom row30327Orientation.signs (fun _ => false) box30327_9_gram21_left = true :=
  Tree.checkToFrom_split_eq box30327_9_gram22_run box30327_9_gram22_left_eq box30327_9_gram22_right_eq box30327_9_gram23_checked box30327_9_gram24_checked

private theorem box30327_9_gram25_run : box30327_9_gram21_right.bind (run row30327Orientation.signs 0 0x0) = box30327_9_gram21_right :=
  run_from_zero row30327Orientation.signs 0 box30327_9_gram21_right

private def box30327_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_9_gram21_right 0 0 0 5 (138420428953118) false).map Grid.toRows)
private def box30327_9_gram25_left : Option (Grid 12) := box30327_9_gram25_leftRows.map Grid.ofRows
private theorem box30327_9_gram25_left_eq : splitChild? row30327Orientation.signs box30327_9_gram21_right 0 0 0 5 (138420428953118) false = box30327_9_gram25_left := by decide +kernel

private def box30327_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_9_gram21_right 0 0 0 5 (138420428953118) true).map Grid.toRows)
private def box30327_9_gram25_right : Option (Grid 12) := box30327_9_gram25_rightRows.map Grid.ofRows
private theorem box30327_9_gram25_right_eq : splitChild? row30327Orientation.signs box30327_9_gram21_right 0 0 0 5 (138420428953118) true = box30327_9_gram25_right := by decide +kernel

private theorem box30327_9_gram26_run : box30327_9_gram25_left.bind (run row30327Orientation.signs 0 0x0) = box30327_9_gram25_left :=
  run_from_zero row30327Orientation.signs 0 box30327_9_gram25_left

private def box30327_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_9_gram25_left 0 0 0 8 (184461637789600) false).map Grid.toRows)
private def box30327_9_gram26_left : Option (Grid 12) := box30327_9_gram26_leftRows.map Grid.ofRows
private theorem box30327_9_gram26_left_eq : splitChild? row30327Orientation.signs box30327_9_gram25_left 0 0 0 8 (184461637789600) false = box30327_9_gram26_left := by decide +kernel

private def box30327_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_9_gram25_left 0 0 0 8 (184461637789600) true).map Grid.toRows)
private def box30327_9_gram26_right : Option (Grid 12) := box30327_9_gram26_rightRows.map Grid.ofRows
private theorem box30327_9_gram26_right_eq : splitChild? row30327Orientation.signs box30327_9_gram25_left 0 0 0 8 (184461637789600) true = box30327_9_gram26_right := by decide +kernel

private def box30327_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram26_left.bind (run row30327Orientation.signs 9 0x835053805310315053103150531031808150))).map Grid.toRows)
private def box30327_9_gram27_run0 : Option (Grid 12) := box30327_9_gram27_run0Rows.map Grid.ofRows
private theorem box30327_9_gram27_run0_eq : (box30327_9_gram26_left.bind (run row30327Orientation.signs 9 0x835053805310315053103150531031808150)) = box30327_9_gram27_run0 := by decide +kernel

private theorem box30327_9_gram27_run : box30327_9_gram26_left.bind (run row30327Orientation.signs 9 0x835053805310315053103150531031808150) = box30327_9_gram27_run0 :=
  box30327_9_gram27_run0_eq

def box30327_9_gram27 : Tree 12 := .close 9 0x835053805310315053103150531031808150
private theorem box30327_9_gram27_checked : box30327_9_gram27.checkToFrom row30327Orientation.signs (fun _ => false) box30327_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box30327_9_gram27_run (by decide +kernel)

private def box30327_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram26_right.bind (run row30327Orientation.signs 11 0xa3b55310543131505310438031505310408531808130))).map Grid.toRows)
private def box30327_9_gram28_run0 : Option (Grid 12) := box30327_9_gram28_run0Rows.map Grid.ofRows
private theorem box30327_9_gram28_run0_eq : (box30327_9_gram26_right.bind (run row30327Orientation.signs 11 0xa3b55310543131505310438031505310408531808130)) = box30327_9_gram28_run0 := by decide +kernel

private theorem box30327_9_gram28_run : box30327_9_gram26_right.bind (run row30327Orientation.signs 11 0xa3b55310543131505310438031505310408531808130) = box30327_9_gram28_run0 :=
  box30327_9_gram28_run0_eq

private def box30327_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_9_gram28_run0 0 0 0 5 (126910126743997) false).map Grid.toRows)
private def box30327_9_gram28_left : Option (Grid 12) := box30327_9_gram28_leftRows.map Grid.ofRows
private theorem box30327_9_gram28_left_eq : splitChild? row30327Orientation.signs box30327_9_gram28_run0 0 0 0 5 (126910126743997) false = box30327_9_gram28_left := by decide +kernel

private def box30327_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_9_gram28_run0 0 0 0 5 (126910126743997) true).map Grid.toRows)
private def box30327_9_gram28_right : Option (Grid 12) := box30327_9_gram28_rightRows.map Grid.ofRows
private theorem box30327_9_gram28_right_eq : splitChild? row30327Orientation.signs box30327_9_gram28_run0 0 0 0 5 (126910126743997) true = box30327_9_gram28_right := by decide +kernel

private def box30327_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram28_left.bind (run row30327Orientation.signs 32 0xa6424210a4b86497a2b574a5b485b2854285769475b374b3405364a25431423176a0823053203120421074a9a4b8b3a8a2b5b485a3854385b285a05470b3a083b0534053b052a9425431b2313250823053203120821042103210a4b842a6b485a3853251b4314350315021505310))).map Grid.toRows)
private def box30327_9_gram29_run0 : Option (Grid 12) := box30327_9_gram29_run0Rows.map Grid.ofRows
private theorem box30327_9_gram29_run0_eq : (box30327_9_gram28_left.bind (run row30327Orientation.signs 32 0xa6424210a4b86497a2b574a5b485b2854285769475b374b3405364a25431423176a0823053203120421074a9a4b8b3a8a2b5b485a3854385b285a05470b3a083b0534053b052a9425431b2313250823053203120821042103210a4b842a6b485a3853251b4314350315021505310)) = box30327_9_gram29_run0 := by decide +kernel

private def box30327_9_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram29_run0.bind (run row30327Orientation.signs 23 0xa6424210a4b86497a2b574a5b485b2854285769475b374b3405364a25431423176a0823053203120421074a9a4b8))).map Grid.toRows)
private def box30327_9_gram29_run32 : Option (Grid 12) := box30327_9_gram29_run32Rows.map Grid.ofRows
private theorem box30327_9_gram29_run32_eq : (box30327_9_gram29_run0.bind (run row30327Orientation.signs 23 0xa6424210a4b86497a2b574a5b485b2854285769475b374b3405364a25431423176a0823053203120421074a9a4b8)) = box30327_9_gram29_run32 := by decide +kernel

private theorem box30327_9_gram29_run : box30327_9_gram28_left.bind (run row30327Orientation.signs 55 0xa6424210a4b86497a2b574a5b485b2854285769475b374b3405364a25431423176a0823053203120421074a9a4b8b3a8a2b5b485a3854385b285a05470b3a083b0534053b052a9425431b2313250823053203120821042103210a4b842a6b485a3853251b4314350315021505310) = box30327_9_gram29_run32 :=
  run_from_eq row30327Orientation.signs 32 23 0xa6424210a4b86497a2b574a5b485b2854285769475b374b3405364a25431423176a0823053203120421074a9a4b8b3a8a2b5b485a3854385b285a05470b3a083b0534053b052a9425431b2313250823053203120821042103210a4b842a6b485a3853251b4314350315021505310 box30327_9_gram29_run0_eq (box30327_9_gram29_run32_eq)

def box30327_9_gram29 : Tree 12 := .close 55 0xa6424210a4b86497a2b574a5b485b2854285769475b374b3405364a25431423176a0823053203120421074a9a4b8b3a8a2b5b485a3854385b285a05470b3a083b0534053b052a9425431b2313250823053203120821042103210a4b842a6b485a3853251b4314350315021505310
private theorem box30327_9_gram29_checked : box30327_9_gram29.checkToFrom row30327Orientation.signs (fun _ => false) box30327_9_gram28_left = true :=
  Tree.checkToFrom_close_eq box30327_9_gram29_run (by decide +kernel)

private def box30327_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram28_right.bind (run row30327Orientation.signs 32 0x6497749674a5769475b364a2543176a074a05310421074a9a4b8b3a842a6a2b5b485a3854385b285a05470b3a083405360a2a982b0525431823053203120a4b8a2b5b485a3854385b285b4315431b231435032508230532082103210a085408532514051815031502150))).map Grid.toRows)
private def box30327_9_gram30_run0 : Option (Grid 12) := box30327_9_gram30_run0Rows.map Grid.ofRows
private theorem box30327_9_gram30_run0_eq : (box30327_9_gram28_right.bind (run row30327Orientation.signs 32 0x6497749674a5769475b364a2543176a074a05310421074a9a4b8b3a842a6a2b5b485a3854385b285a05470b3a083405360a2a982b0525431823053203120a4b8a2b5b485a3854385b285b4315431b231435032508230532082103210a085408532514051815031502150)) = box30327_9_gram30_run0 := by decide +kernel

private def box30327_9_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram30_run0.bind (run row30327Orientation.signs 21 0x6497749674a5769475b364a2543176a074a05310421074a9a4b8b3a842a6a2b5b485a3854385b285a054))).map Grid.toRows)
private def box30327_9_gram30_run32 : Option (Grid 12) := box30327_9_gram30_run32Rows.map Grid.ofRows
private theorem box30327_9_gram30_run32_eq : (box30327_9_gram30_run0.bind (run row30327Orientation.signs 21 0x6497749674a5769475b364a2543176a074a05310421074a9a4b8b3a842a6a2b5b485a3854385b285a054)) = box30327_9_gram30_run32 := by decide +kernel

private theorem box30327_9_gram30_run : box30327_9_gram28_right.bind (run row30327Orientation.signs 53 0x6497749674a5769475b364a2543176a074a05310421074a9a4b8b3a842a6a2b5b485a3854385b285a05470b3a083405360a2a982b0525431823053203120a4b8a2b5b485a3854385b285b4315431b231435032508230532082103210a085408532514051815031502150) = box30327_9_gram30_run32 :=
  run_from_eq row30327Orientation.signs 32 21 0x6497749674a5769475b364a2543176a074a05310421074a9a4b8b3a842a6a2b5b485a3854385b285a05470b3a083405360a2a982b0525431823053203120a4b8a2b5b485a3854385b285b4315431b231435032508230532082103210a085408532514051815031502150 box30327_9_gram30_run0_eq (box30327_9_gram30_run32_eq)

def box30327_9_gram30 : Tree 12 := .close 53 0x6497749674a5769475b364a2543176a074a05310421074a9a4b8b3a842a6a2b5b485a3854385b285a05470b3a083405360a2a982b0525431823053203120a4b8a2b5b485a3854385b285b4315431b231435032508230532082103210a085408532514051815031502150
private theorem box30327_9_gram30_checked : box30327_9_gram30.checkToFrom row30327Orientation.signs (fun _ => false) box30327_9_gram28_right = true :=
  Tree.checkToFrom_close_eq box30327_9_gram30_run (by decide +kernel)

def box30327_9_gram28 : Tree 12 := .split 11 0xa3b55310543131505310438031505310408531808130 0 5 (126910126743997) box30327_9_gram29 box30327_9_gram30
private theorem box30327_9_gram28_checked : box30327_9_gram28.checkToFrom row30327Orientation.signs (fun _ => false) box30327_9_gram26_right = true :=
  Tree.checkToFrom_split_eq box30327_9_gram28_run box30327_9_gram28_left_eq box30327_9_gram28_right_eq box30327_9_gram29_checked box30327_9_gram30_checked

def box30327_9_gram26 : Tree 12 := .split 0 0x0 0 8 (184461637789600) box30327_9_gram27 box30327_9_gram28
private theorem box30327_9_gram26_checked : box30327_9_gram26.checkToFrom row30327Orientation.signs (fun _ => false) box30327_9_gram25_left = true :=
  Tree.checkToFrom_split_eq box30327_9_gram26_run box30327_9_gram26_left_eq box30327_9_gram26_right_eq box30327_9_gram27_checked box30327_9_gram28_checked

private def box30327_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram25_right.bind (run row30327Orientation.signs 7 0x42a664a242104085605240512150))).map Grid.toRows)
private def box30327_9_gram31_run0 : Option (Grid 12) := box30327_9_gram31_run0Rows.map Grid.ofRows
private theorem box30327_9_gram31_run0_eq : (box30327_9_gram25_right.bind (run row30327Orientation.signs 7 0x42a664a242104085605240512150)) = box30327_9_gram31_run0 := by decide +kernel

private theorem box30327_9_gram31_run : box30327_9_gram25_right.bind (run row30327Orientation.signs 7 0x42a664a242104085605240512150) = box30327_9_gram31_run0 :=
  box30327_9_gram31_run0_eq

private def box30327_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_9_gram31_run0 0 0 0 8 (184461637789600) false).map Grid.toRows)
private def box30327_9_gram31_left : Option (Grid 12) := box30327_9_gram31_leftRows.map Grid.ofRows
private theorem box30327_9_gram31_left_eq : splitChild? row30327Orientation.signs box30327_9_gram31_run0 0 0 0 8 (184461637789600) false = box30327_9_gram31_left := by decide +kernel

private def box30327_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_9_gram31_run0 0 0 0 8 (184461637789600) true).map Grid.toRows)
private def box30327_9_gram31_right : Option (Grid 12) := box30327_9_gram31_rightRows.map Grid.ofRows
private theorem box30327_9_gram31_right_eq : splitChild? row30327Orientation.signs box30327_9_gram31_run0 0 0 0 8 (184461637789600) true = box30327_9_gram31_right := by decide +kernel

private def box30327_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram31_left.bind (run row30327Orientation.signs 10 0x543163705340438570b3543131b0b08543803180))).map Grid.toRows)
private def box30327_9_gram32_run0 : Option (Grid 12) := box30327_9_gram32_run0Rows.map Grid.ofRows
private theorem box30327_9_gram32_run0_eq : (box30327_9_gram31_left.bind (run row30327Orientation.signs 10 0x543163705340438570b3543131b0b08543803180)) = box30327_9_gram32_run0 := by decide +kernel

private theorem box30327_9_gram32_run : box30327_9_gram31_left.bind (run row30327Orientation.signs 10 0x543163705340438570b3543131b0b08543803180) = box30327_9_gram32_run0 :=
  box30327_9_gram32_run0_eq

private def box30327_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_9_gram32_run0 0 0 0 5 (149930731162238) false).map Grid.toRows)
private def box30327_9_gram32_left : Option (Grid 12) := box30327_9_gram32_leftRows.map Grid.ofRows
private theorem box30327_9_gram32_left_eq : splitChild? row30327Orientation.signs box30327_9_gram32_run0 0 0 0 5 (149930731162238) false = box30327_9_gram32_left := by decide +kernel

private def box30327_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_9_gram32_run0 0 0 0 5 (149930731162238) true).map Grid.toRows)
private def box30327_9_gram32_right : Option (Grid 12) := box30327_9_gram32_rightRows.map Grid.ofRows
private theorem box30327_9_gram32_right_eq : splitChild? row30327Orientation.signs box30327_9_gram32_run0 0 0 0 5 (149930731162238) true = box30327_9_gram32_right := by decide +kernel

private def box30327_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram32_left.bind (run row30327Orientation.signs 32 0x64977496769464a276a074a0421074a9a4b842a6a2b5b485b285b28470b3a083b0524052a9425431b23182503150821042103210a4b8b3a8b485a3854385a354b453815354315380315021505340))).map Grid.toRows)
private def box30327_9_gram33_run0 : Option (Grid 12) := box30327_9_gram33_run0Rows.map Grid.ofRows
private theorem box30327_9_gram33_run0_eq : (box30327_9_gram32_left.bind (run row30327Orientation.signs 32 0x64977496769464a276a074a0421074a9a4b842a6a2b5b485b285b28470b3a083b0524052a9425431b23182503150821042103210a4b8b3a8b485a3854385a354b453815354315380315021505340)) = box30327_9_gram33_run0 := by decide +kernel

private def box30327_9_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram33_run0.bind (run row30327Orientation.signs 7 0x64977496769464a276a074a04210))).map Grid.toRows)
private def box30327_9_gram33_run32 : Option (Grid 12) := box30327_9_gram33_run32Rows.map Grid.ofRows
private theorem box30327_9_gram33_run32_eq : (box30327_9_gram33_run0.bind (run row30327Orientation.signs 7 0x64977496769464a276a074a04210)) = box30327_9_gram33_run32 := by decide +kernel

private theorem box30327_9_gram33_run : box30327_9_gram32_left.bind (run row30327Orientation.signs 39 0x64977496769464a276a074a0421074a9a4b842a6a2b5b485b285b28470b3a083b0524052a9425431b23182503150821042103210a4b8b3a8b485a3854385a354b453815354315380315021505340) = box30327_9_gram33_run32 :=
  run_from_eq row30327Orientation.signs 32 7 0x64977496769464a276a074a0421074a9a4b842a6a2b5b485b285b28470b3a083b0524052a9425431b23182503150821042103210a4b8b3a8b485a3854385a354b453815354315380315021505340 box30327_9_gram33_run0_eq (box30327_9_gram33_run32_eq)

def box30327_9_gram33 : Tree 12 := .close 39 0x64977496769464a276a074a0421074a9a4b842a6a2b5b485b285b28470b3a083b0524052a9425431b23182503150821042103210a4b8b3a8b485a3854385a354b453815354315380315021505340
private theorem box30327_9_gram33_checked : box30327_9_gram33.checkToFrom row30327Orientation.signs (fun _ => false) box30327_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box30327_9_gram33_run (by decide +kernel)

private def box30327_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram32_right.bind (run row30327Orientation.signs 32 0xa96464a2a462a642a9704210a4b890a7649742a674969076a2b5b485b2857694a9648254a05490b370b3906364a2b052405290415431402176b063b031b074a043805340421074a9a4b8b3a893a742a6a2b5b485a3854385b28563a491a4b964a9648254a05470b364a2b05260524052a942a142543131b04380534065204210a4b853a842a6a3b5b2a5b485a4854385b2a4a254b04364a260524052b4a04380534054104210b4854385b085a08540854051542121505410))).map Grid.toRows)
private def box30327_9_gram34_run0 : Option (Grid 12) := box30327_9_gram34_run0Rows.map Grid.ofRows
private theorem box30327_9_gram34_run0_eq : (box30327_9_gram32_right.bind (run row30327Orientation.signs 32 0xa96464a2a462a642a9704210a4b890a7649742a674969076a2b5b485b2857694a9648254a05490b370b3906364a2b052405290415431402176b063b031b074a043805340421074a9a4b8b3a893a742a6a2b5b485a3854385b28563a491a4b964a9648254a05470b364a2b05260524052a942a142543131b04380534065204210a4b853a842a6a3b5b2a5b485a4854385b2a4a254b04364a260524052b4a04380534054104210b4854385b085a08540854051542121505410)) = box30327_9_gram34_run0 := by decide +kernel

private def box30327_9_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram34_run0.bind (run row30327Orientation.signs 32 0xa96464a2a462a642a9704210a4b890a7649742a674969076a2b5b485b2857694a9648254a05490b370b3906364a2b052405290415431402176b063b031b074a043805340421074a9a4b8b3a893a742a6a2b5b485a3854385b28563a491a4b964a9648254a05470b364a2b05260524052a942a142543131b0))).map Grid.toRows)
private def box30327_9_gram34_run32 : Option (Grid 12) := box30327_9_gram34_run32Rows.map Grid.ofRows
private theorem box30327_9_gram34_run32_eq : (box30327_9_gram34_run0.bind (run row30327Orientation.signs 32 0xa96464a2a462a642a9704210a4b890a7649742a674969076a2b5b485b2857694a9648254a05490b370b3906364a2b052405290415431402176b063b031b074a043805340421074a9a4b8b3a893a742a6a2b5b485a3854385b28563a491a4b964a9648254a05470b364a2b05260524052a942a142543131b0)) = box30327_9_gram34_run32 := by decide +kernel

private def box30327_9_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram34_run32.bind (run row30327Orientation.signs 28 0xa96464a2a462a642a9704210a4b890a7649742a674969076a2b5b485b2857694a9648254a05490b370b3906364a2b0524052904154314021))).map Grid.toRows)
private def box30327_9_gram34_run64 : Option (Grid 12) := box30327_9_gram34_run64Rows.map Grid.ofRows
private theorem box30327_9_gram34_run64_eq : (box30327_9_gram34_run32.bind (run row30327Orientation.signs 28 0xa96464a2a462a642a9704210a4b890a7649742a674969076a2b5b485b2857694a9648254a05490b370b3906364a2b0524052904154314021)) = box30327_9_gram34_run64 := by decide +kernel

private theorem box30327_9_gram34_run : box30327_9_gram32_right.bind (run row30327Orientation.signs 92 0xa96464a2a462a642a9704210a4b890a7649742a674969076a2b5b485b2857694a9648254a05490b370b3906364a2b052405290415431402176b063b031b074a043805340421074a9a4b8b3a893a742a6a2b5b485a3854385b28563a491a4b964a9648254a05470b364a2b05260524052a942a142543131b04380534065204210a4b853a842a6a3b5b2a5b485a4854385b2a4a254b04364a260524052b4a04380534054104210b4854385b085a08540854051542121505410) = box30327_9_gram34_run64 :=
  run_from_eq row30327Orientation.signs 32 60 0xa96464a2a462a642a9704210a4b890a7649742a674969076a2b5b485b2857694a9648254a05490b370b3906364a2b052405290415431402176b063b031b074a043805340421074a9a4b8b3a893a742a6a2b5b485a3854385b28563a491a4b964a9648254a05470b364a2b05260524052a942a142543131b04380534065204210a4b853a842a6a3b5b2a5b485a4854385b2a4a254b04364a260524052b4a04380534054104210b4854385b085a08540854051542121505410 box30327_9_gram34_run0_eq (run_from_eq row30327Orientation.signs 32 28 0xa96464a2a462a642a9704210a4b890a7649742a674969076a2b5b485b2857694a9648254a05490b370b3906364a2b052405290415431402176b063b031b074a043805340421074a9a4b8b3a893a742a6a2b5b485a3854385b28563a491a4b964a9648254a05470b364a2b05260524052a942a142543131b0 box30327_9_gram34_run32_eq (box30327_9_gram34_run64_eq))

def box30327_9_gram34 : Tree 12 := .close 92 0xa96464a2a462a642a9704210a4b890a7649742a674969076a2b5b485b2857694a9648254a05490b370b3906364a2b052405290415431402176b063b031b074a043805340421074a9a4b8b3a893a742a6a2b5b485a3854385b28563a491a4b964a9648254a05470b364a2b05260524052a942a142543131b04380534065204210a4b853a842a6a3b5b2a5b485a4854385b2a4a254b04364a260524052b4a04380534054104210b4854385b085a08540854051542121505410
private theorem box30327_9_gram34_checked : box30327_9_gram34.checkToFrom row30327Orientation.signs (fun _ => false) box30327_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box30327_9_gram34_run (by decide +kernel)

def box30327_9_gram32 : Tree 12 := .split 10 0x543163705340438570b3543131b0b08543803180 0 5 (149930731162238) box30327_9_gram33 box30327_9_gram34
private theorem box30327_9_gram32_checked : box30327_9_gram32.checkToFrom row30327Orientation.signs (fun _ => false) box30327_9_gram31_left = true :=
  Tree.checkToFrom_split_eq box30327_9_gram32_run box30327_9_gram32_left_eq box30327_9_gram32_right_eq box30327_9_gram33_checked box30327_9_gram34_checked

private def box30327_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram31_right.bind (run row30327Orientation.signs 32 0xa0767694a074605276b074a064977496769470b365a264a260a2b05276a074a074a9b3a842a6a2b5a385b285b2a4a384a084a97470b3b04374a9a4b8b4854385825443805340b4305410821042104385b085a0854085548043808150))).map Grid.toRows)
private def box30327_9_gram35_run0 : Option (Grid 12) := box30327_9_gram35_run0Rows.map Grid.ofRows
private theorem box30327_9_gram35_run0_eq : (box30327_9_gram31_right.bind (run row30327Orientation.signs 32 0xa0767694a074605276b074a064977496769470b365a264a260a2b05276a074a074a9b3a842a6a2b5a385b285b2a4a384a084a97470b3b04374a9a4b8b4854385825443805340b4305410821042104385b085a0854085548043808150)) = box30327_9_gram35_run0 := by decide +kernel

private def box30327_9_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram35_run0.bind (run row30327Orientation.signs 14 0xa0767694a074605276b074a064977496769470b365a264a260a2b052))).map Grid.toRows)
private def box30327_9_gram35_run32 : Option (Grid 12) := box30327_9_gram35_run32Rows.map Grid.ofRows
private theorem box30327_9_gram35_run32_eq : (box30327_9_gram35_run0.bind (run row30327Orientation.signs 14 0xa0767694a074605276b074a064977496769470b365a264a260a2b052)) = box30327_9_gram35_run32 := by decide +kernel

private theorem box30327_9_gram35_run : box30327_9_gram31_right.bind (run row30327Orientation.signs 46 0xa0767694a074605276b074a064977496769470b365a264a260a2b05276a074a074a9b3a842a6a2b5a385b285b2a4a384a084a97470b3b04374a9a4b8b4854385825443805340b4305410821042104385b085a0854085548043808150) = box30327_9_gram35_run32 :=
  run_from_eq row30327Orientation.signs 32 14 0xa0767694a074605276b074a064977496769470b365a264a260a2b05276a074a074a9b3a842a6a2b5a385b285b2a4a384a084a97470b3b04374a9a4b8b4854385825443805340b4305410821042104385b085a0854085548043808150 box30327_9_gram35_run0_eq (box30327_9_gram35_run32_eq)

def box30327_9_gram35 : Tree 12 := .close 46 0xa0767694a074605276b074a064977496769470b365a264a260a2b05276a074a074a9b3a842a6a2b5a385b285b2a4a384a084a97470b3b04374a9a4b8b4854385825443805340b4305410821042104385b085a0854085548043808150
private theorem box30327_9_gram35_checked : box30327_9_gram35.checkToFrom row30327Orientation.signs (fun _ => false) box30327_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box30327_9_gram35_run (by decide +kernel)

def box30327_9_gram31 : Tree 12 := .split 7 0x42a664a242104085605240512150 0 8 (184461637789600) box30327_9_gram32 box30327_9_gram35
private theorem box30327_9_gram31_checked : box30327_9_gram31.checkToFrom row30327Orientation.signs (fun _ => false) box30327_9_gram25_right = true :=
  Tree.checkToFrom_split_eq box30327_9_gram31_run box30327_9_gram31_left_eq box30327_9_gram31_right_eq box30327_9_gram32_checked box30327_9_gram35_checked

def box30327_9_gram25 : Tree 12 := .split 0 0x0 0 5 (138420428953118) box30327_9_gram26 box30327_9_gram31
private theorem box30327_9_gram25_checked : box30327_9_gram25.checkToFrom row30327Orientation.signs (fun _ => false) box30327_9_gram21_right = true :=
  Tree.checkToFrom_split_eq box30327_9_gram25_run box30327_9_gram25_left_eq box30327_9_gram25_right_eq box30327_9_gram26_checked box30327_9_gram31_checked

def box30327_9_gram21 : Tree 12 := .split 1 0x6052 0 8 (161441033371359) box30327_9_gram22 box30327_9_gram25
private theorem box30327_9_gram21_checked : box30327_9_gram21.checkToFrom row30327Orientation.signs (fun _ => false) box30327_9_gram20_left = true :=
  Tree.checkToFrom_split_eq box30327_9_gram21_run box30327_9_gram21_left_eq box30327_9_gram21_right_eq box30327_9_gram22_checked box30327_9_gram25_checked

private theorem box30327_9_gram36_run : box30327_9_gram20_right.bind (run row30327Orientation.signs 0 0x0) = box30327_9_gram20_right :=
  run_from_zero row30327Orientation.signs 0 box30327_9_gram20_right

private def box30327_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_9_gram20_right 0 0 0 8 (161441033371359) false).map Grid.toRows)
private def box30327_9_gram36_left : Option (Grid 12) := box30327_9_gram36_leftRows.map Grid.ofRows
private theorem box30327_9_gram36_left_eq : splitChild? row30327Orientation.signs box30327_9_gram20_right 0 0 0 8 (161441033371359) false = box30327_9_gram36_left := by decide +kernel

private def box30327_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_9_gram20_right 0 0 0 8 (161441033371359) true).map Grid.toRows)
private def box30327_9_gram36_right : Option (Grid 12) := box30327_9_gram36_rightRows.map Grid.ofRows
private theorem box30327_9_gram36_right_eq : splitChild? row30327Orientation.signs box30327_9_gram20_right 0 0 0 8 (161441033371359) true = box30327_9_gram36_right := by decide +kernel

private theorem box30327_9_gram37_run : box30327_9_gram36_left.bind (run row30327Orientation.signs 0 0x0) = box30327_9_gram36_left :=
  run_from_zero row30327Orientation.signs 0 box30327_9_gram36_left

private def box30327_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_9_gram36_left 0 0 0 5 (184461637789600) false).map Grid.toRows)
private def box30327_9_gram37_left : Option (Grid 12) := box30327_9_gram37_leftRows.map Grid.ofRows
private theorem box30327_9_gram37_left_eq : splitChild? row30327Orientation.signs box30327_9_gram36_left 0 0 0 5 (184461637789600) false = box30327_9_gram37_left := by decide +kernel

private def box30327_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_9_gram36_left 0 0 0 5 (184461637789600) true).map Grid.toRows)
private def box30327_9_gram37_right : Option (Grid 12) := box30327_9_gram37_rightRows.map Grid.ofRows
private theorem box30327_9_gram37_right_eq : splitChild? row30327Orientation.signs box30327_9_gram36_left 0 0 0 5 (184461637789600) true = box30327_9_gram37_right := by decide +kernel

private def box30327_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram37_left.bind (run row30327Orientation.signs 10 0x815282545410421042a640a660a2a08540512150))).map Grid.toRows)
private def box30327_9_gram38_run0 : Option (Grid 12) := box30327_9_gram38_run0Rows.map Grid.ofRows
private theorem box30327_9_gram38_run0_eq : (box30327_9_gram37_left.bind (run row30327Orientation.signs 10 0x815282545410421042a640a660a2a08540512150)) = box30327_9_gram38_run0 := by decide +kernel

private theorem box30327_9_gram38_run : box30327_9_gram37_left.bind (run row30327Orientation.signs 10 0x815282545410421042a640a660a2a08540512150) = box30327_9_gram38_run0 :=
  box30327_9_gram38_run0_eq

private def box30327_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_9_gram38_run0 0 0 0 8 (138420428953118) false).map Grid.toRows)
private def box30327_9_gram38_left : Option (Grid 12) := box30327_9_gram38_leftRows.map Grid.ofRows
private theorem box30327_9_gram38_left_eq : splitChild? row30327Orientation.signs box30327_9_gram38_run0 0 0 0 8 (138420428953118) false = box30327_9_gram38_left := by decide +kernel

private def box30327_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_9_gram38_run0 0 0 0 8 (138420428953118) true).map Grid.toRows)
private def box30327_9_gram38_right : Option (Grid 12) := box30327_9_gram38_rightRows.map Grid.ofRows
private theorem box30327_9_gram38_right_eq : splitChild? row30327Orientation.signs box30327_9_gram38_run0 0 0 0 8 (138420428953118) true = box30327_9_gram38_right := by decide +kernel

private def box30327_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram38_left.bind (run row30327Orientation.signs 3 0x528082508210))).map Grid.toRows)
private def box30327_9_gram39_run0 : Option (Grid 12) := box30327_9_gram39_run0Rows.map Grid.ofRows
private theorem box30327_9_gram39_run0_eq : (box30327_9_gram38_left.bind (run row30327Orientation.signs 3 0x528082508210)) = box30327_9_gram39_run0 := by decide +kernel

private theorem box30327_9_gram39_run : box30327_9_gram38_left.bind (run row30327Orientation.signs 3 0x528082508210) = box30327_9_gram39_run0 :=
  box30327_9_gram39_run0_eq

def box30327_9_gram39 : Tree 12 := .close 3 0x528082508210
private theorem box30327_9_gram39_checked : box30327_9_gram39.checkToFrom row30327Orientation.signs (fun _ => false) box30327_9_gram38_left = true :=
  Tree.checkToFrom_close_eq box30327_9_gram39_run (by decide +kernel)

private def box30327_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram38_right.bind (run row30327Orientation.signs 32 0x709490b3b05240529041504191b074a07490b960b3a8b0a893a790a7a385a96490b370b3a08364a260a2b0524052a04240519041504142a0b9605340541074a9a9b8a4b8b3a893a742a6a2b5b485a3854385b28590a4a964a3548254a054a08364a260a29182b0524052a94298424051904142a04380534081405410a4b892b642a6a2b5b485b28591a4a384a9648254a054a08364a24052a142405142a043805410a4b842a6a2b5b485b28598b4a384b9648254a05464a24052405142a043805410a4b842a6a2b582b5b485a4854385b2858254a05464a24052405154104210b2a842a6b4a5a485a254825464a24052405154104210a254405240515410421042a664a2405240515410421042a664a2405240515410421042a640a664a260a240515410421040a6a085))).map Grid.toRows)
private def box30327_9_gram40_run0 : Option (Grid 12) := box30327_9_gram40_run0Rows.map Grid.ofRows
private theorem box30327_9_gram40_run0_eq : (box30327_9_gram38_right.bind (run row30327Orientation.signs 32 0x709490b3b05240529041504191b074a07490b960b3a8b0a893a790a7a385a96490b370b3a08364a260a2b0524052a04240519041504142a0b9605340541074a9a9b8a4b8b3a893a742a6a2b5b485a3854385b28590a4a964a3548254a054a08364a260a29182b0524052a94298424051904142a04380534081405410a4b892b642a6a2b5b485b28591a4a384a9648254a054a08364a24052a142405142a043805410a4b842a6a2b5b485b28598b4a384b9648254a05464a24052405142a043805410a4b842a6a2b582b5b485a4854385b2858254a05464a24052405154104210b2a842a6b4a5a485a254825464a24052405154104210a254405240515410421042a664a2405240515410421042a664a2405240515410421042a640a664a260a240515410421040a6a085)) = box30327_9_gram40_run0 := by decide +kernel

private def box30327_9_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram40_run0.bind (run row30327Orientation.signs 32 0x709490b3b05240529041504191b074a07490b960b3a8b0a893a790a7a385a96490b370b3a08364a260a2b0524052a04240519041504142a0b9605340541074a9a9b8a4b8b3a893a742a6a2b5b485a3854385b28590a4a964a3548254a054a08364a260a29182b0524052a94298424051904142a04380534081405410a4b892b642a6a2b5b485b28591a4a384a9648254a054a08364a24052a142405142a043805410a4b842a6a2b5b485b28598b4a384b9648254a05464a24052405142a043805410a4b842a6a2b582b5b485a4854385b2858254a05464a24052405154104210b2a842a6b4a5a485a254))).map Grid.toRows)
private def box30327_9_gram40_run32 : Option (Grid 12) := box30327_9_gram40_run32Rows.map Grid.ofRows
private theorem box30327_9_gram40_run32_eq : (box30327_9_gram40_run0.bind (run row30327Orientation.signs 32 0x709490b3b05240529041504191b074a07490b960b3a8b0a893a790a7a385a96490b370b3a08364a260a2b0524052a04240519041504142a0b9605340541074a9a9b8a4b8b3a893a742a6a2b5b485a3854385b28590a4a964a3548254a054a08364a260a29182b0524052a94298424051904142a04380534081405410a4b892b642a6a2b5b485b28591a4a384a9648254a054a08364a24052a142405142a043805410a4b842a6a2b5b485b28598b4a384b9648254a05464a24052405142a043805410a4b842a6a2b582b5b485a4854385b2858254a05464a24052405154104210b2a842a6b4a5a485a254)) = box30327_9_gram40_run32 := by decide +kernel

private def box30327_9_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram40_run32.bind (run row30327Orientation.signs 32 0x709490b3b05240529041504191b074a07490b960b3a8b0a893a790a7a385a96490b370b3a08364a260a2b0524052a04240519041504142a0b9605340541074a9a9b8a4b8b3a893a742a6a2b5b485a3854385b28590a4a964a3548254a054a08364a260a29182b0524052a94298424051904142a04380534081405410a4b892b642a6a2b5b485b28591a4a384a9648254a054a08364a24052a142405142a043805410a4b842a6a2b5b485))).map Grid.toRows)
private def box30327_9_gram40_run64 : Option (Grid 12) := box30327_9_gram40_run64Rows.map Grid.ofRows
private theorem box30327_9_gram40_run64_eq : (box30327_9_gram40_run32.bind (run row30327Orientation.signs 32 0x709490b3b05240529041504191b074a07490b960b3a8b0a893a790a7a385a96490b370b3a08364a260a2b0524052a04240519041504142a0b9605340541074a9a9b8a4b8b3a893a742a6a2b5b485a3854385b28590a4a964a3548254a054a08364a260a29182b0524052a94298424051904142a04380534081405410a4b892b642a6a2b5b485b28591a4a384a9648254a054a08364a24052a142405142a043805410a4b842a6a2b5b485)) = box30327_9_gram40_run64 := by decide +kernel

private def box30327_9_gram40_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram40_run64.bind (run row30327Orientation.signs 32 0x709490b3b05240529041504191b074a07490b960b3a8b0a893a790a7a385a96490b370b3a08364a260a2b0524052a04240519041504142a0b9605340541074a9a9b8a4b8b3a893a742a6a2b5b485a3854385b28590a4a964a3548254a054a08364a260a29182b0524052))).map Grid.toRows)
private def box30327_9_gram40_run96 : Option (Grid 12) := box30327_9_gram40_run96Rows.map Grid.ofRows
private theorem box30327_9_gram40_run96_eq : (box30327_9_gram40_run64.bind (run row30327Orientation.signs 32 0x709490b3b05240529041504191b074a07490b960b3a8b0a893a790a7a385a96490b370b3a08364a260a2b0524052a04240519041504142a0b9605340541074a9a9b8a4b8b3a893a742a6a2b5b485a3854385b28590a4a964a3548254a054a08364a260a29182b0524052)) = box30327_9_gram40_run96 := by decide +kernel

private def box30327_9_gram40_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram40_run96.bind (run row30327Orientation.signs 21 0x709490b3b05240529041504191b074a07490b960b3a8b0a893a790a7a385a96490b370b3a08364a260a2))).map Grid.toRows)
private def box30327_9_gram40_run128 : Option (Grid 12) := box30327_9_gram40_run128Rows.map Grid.ofRows
private theorem box30327_9_gram40_run128_eq : (box30327_9_gram40_run96.bind (run row30327Orientation.signs 21 0x709490b3b05240529041504191b074a07490b960b3a8b0a893a790a7a385a96490b370b3a08364a260a2)) = box30327_9_gram40_run128 := by decide +kernel

private theorem box30327_9_gram40_run : box30327_9_gram38_right.bind (run row30327Orientation.signs 149 0x709490b3b05240529041504191b074a07490b960b3a8b0a893a790a7a385a96490b370b3a08364a260a2b0524052a04240519041504142a0b9605340541074a9a9b8a4b8b3a893a742a6a2b5b485a3854385b28590a4a964a3548254a054a08364a260a29182b0524052a94298424051904142a04380534081405410a4b892b642a6a2b5b485b28591a4a384a9648254a054a08364a24052a142405142a043805410a4b842a6a2b5b485b28598b4a384b9648254a05464a24052405142a043805410a4b842a6a2b582b5b485a4854385b2858254a05464a24052405154104210b2a842a6b4a5a485a254825464a24052405154104210a254405240515410421042a664a2405240515410421042a664a2405240515410421042a640a664a260a240515410421040a6a085) = box30327_9_gram40_run128 :=
  run_from_eq row30327Orientation.signs 32 117 0x709490b3b05240529041504191b074a07490b960b3a8b0a893a790a7a385a96490b370b3a08364a260a2b0524052a04240519041504142a0b9605340541074a9a9b8a4b8b3a893a742a6a2b5b485a3854385b28590a4a964a3548254a054a08364a260a29182b0524052a94298424051904142a04380534081405410a4b892b642a6a2b5b485b28591a4a384a9648254a054a08364a24052a142405142a043805410a4b842a6a2b5b485b28598b4a384b9648254a05464a24052405142a043805410a4b842a6a2b582b5b485a4854385b2858254a05464a24052405154104210b2a842a6b4a5a485a254825464a24052405154104210a254405240515410421042a664a2405240515410421042a664a2405240515410421042a640a664a260a240515410421040a6a085 box30327_9_gram40_run0_eq (run_from_eq row30327Orientation.signs 32 85 0x709490b3b05240529041504191b074a07490b960b3a8b0a893a790a7a385a96490b370b3a08364a260a2b0524052a04240519041504142a0b9605340541074a9a9b8a4b8b3a893a742a6a2b5b485a3854385b28590a4a964a3548254a054a08364a260a29182b0524052a94298424051904142a04380534081405410a4b892b642a6a2b5b485b28591a4a384a9648254a054a08364a24052a142405142a043805410a4b842a6a2b5b485b28598b4a384b9648254a05464a24052405142a043805410a4b842a6a2b582b5b485a4854385b2858254a05464a24052405154104210b2a842a6b4a5a485a254 box30327_9_gram40_run32_eq (run_from_eq row30327Orientation.signs 32 53 0x709490b3b05240529041504191b074a07490b960b3a8b0a893a790a7a385a96490b370b3a08364a260a2b0524052a04240519041504142a0b9605340541074a9a9b8a4b8b3a893a742a6a2b5b485a3854385b28590a4a964a3548254a054a08364a260a29182b0524052a94298424051904142a04380534081405410a4b892b642a6a2b5b485b28591a4a384a9648254a054a08364a24052a142405142a043805410a4b842a6a2b5b485 box30327_9_gram40_run64_eq (run_from_eq row30327Orientation.signs 32 21 0x709490b3b05240529041504191b074a07490b960b3a8b0a893a790a7a385a96490b370b3a08364a260a2b0524052a04240519041504142a0b9605340541074a9a9b8a4b8b3a893a742a6a2b5b485a3854385b28590a4a964a3548254a054a08364a260a29182b0524052 box30327_9_gram40_run96_eq (box30327_9_gram40_run128_eq))))

def box30327_9_gram40 : Tree 12 := .close 149 0x709490b3b05240529041504191b074a07490b960b3a8b0a893a790a7a385a96490b370b3a08364a260a2b0524052a04240519041504142a0b9605340541074a9a9b8a4b8b3a893a742a6a2b5b485a3854385b28590a4a964a3548254a054a08364a260a29182b0524052a94298424051904142a04380534081405410a4b892b642a6a2b5b485b28591a4a384a9648254a054a08364a24052a142405142a043805410a4b842a6a2b5b485b28598b4a384b9648254a05464a24052405142a043805410a4b842a6a2b582b5b485a4854385b2858254a05464a24052405154104210b2a842a6b4a5a485a254825464a24052405154104210a254405240515410421042a664a2405240515410421042a664a2405240515410421042a640a664a260a240515410421040a6a085
private theorem box30327_9_gram40_checked : box30327_9_gram40.checkToFrom row30327Orientation.signs (fun _ => false) box30327_9_gram38_right = true :=
  Tree.checkToFrom_close_eq box30327_9_gram40_run (by decide +kernel)

def box30327_9_gram38 : Tree 12 := .split 10 0x815282545410421042a640a660a2a08540512150 0 8 (138420428953118) box30327_9_gram39 box30327_9_gram40
private theorem box30327_9_gram38_checked : box30327_9_gram38.checkToFrom row30327Orientation.signs (fun _ => false) box30327_9_gram37_left = true :=
  Tree.checkToFrom_split_eq box30327_9_gram38_run box30327_9_gram38_left_eq box30327_9_gram38_right_eq box30327_9_gram39_checked box30327_9_gram40_checked

private def box30327_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram37_right.bind (run row30327Orientation.signs 32 0x50415420405240515410421042a621a5a15464a2405240515410421042a621a5a15464a240a240515410421042a664a240a240515410421042a6a085408540512150))).map Grid.toRows)
private def box30327_9_gram41_run0 : Option (Grid 12) := box30327_9_gram41_run0Rows.map Grid.ofRows
private theorem box30327_9_gram41_run0_eq : (box30327_9_gram37_right.bind (run row30327Orientation.signs 32 0x50415420405240515410421042a621a5a15464a2405240515410421042a621a5a15464a240a240515410421042a664a240a240515410421042a6a085408540512150)) = box30327_9_gram41_run0 := by decide +kernel

private def box30327_9_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram41_run0.bind (run row30327Orientation.signs 1 0x5041))).map Grid.toRows)
private def box30327_9_gram41_run32 : Option (Grid 12) := box30327_9_gram41_run32Rows.map Grid.ofRows
private theorem box30327_9_gram41_run32_eq : (box30327_9_gram41_run0.bind (run row30327Orientation.signs 1 0x5041)) = box30327_9_gram41_run32 := by decide +kernel

private theorem box30327_9_gram41_run : box30327_9_gram37_right.bind (run row30327Orientation.signs 33 0x50415420405240515410421042a621a5a15464a2405240515410421042a621a5a15464a240a240515410421042a664a240a240515410421042a6a085408540512150) = box30327_9_gram41_run32 :=
  run_from_eq row30327Orientation.signs 32 1 0x50415420405240515410421042a621a5a15464a2405240515410421042a621a5a15464a240a240515410421042a664a240a240515410421042a6a085408540512150 box30327_9_gram41_run0_eq (box30327_9_gram41_run32_eq)

def box30327_9_gram41 : Tree 12 := .close 33 0x50415420405240515410421042a621a5a15464a2405240515410421042a621a5a15464a240a240515410421042a664a240a240515410421042a6a085408540512150
private theorem box30327_9_gram41_checked : box30327_9_gram41.checkToFrom row30327Orientation.signs (fun _ => false) box30327_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box30327_9_gram41_run (by decide +kernel)

def box30327_9_gram37 : Tree 12 := .split 0 0x0 0 5 (184461637789600) box30327_9_gram38 box30327_9_gram41
private theorem box30327_9_gram37_checked : box30327_9_gram37.checkToFrom row30327Orientation.signs (fun _ => false) box30327_9_gram36_left = true :=
  Tree.checkToFrom_split_eq box30327_9_gram37_run box30327_9_gram37_left_eq box30327_9_gram37_right_eq box30327_9_gram38_checked box30327_9_gram41_checked

private def box30327_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram36_right.bind (run row30327Orientation.signs 32 0xa642a460a64064977496769464a276a074a042a060a2a052a04274a9a4b842a6a2b5b485b285b2a4a084825464a2a94242a05410a4b842a6b48570b34051b4a05410b085a085a084405150415410421040854051))).map Grid.toRows)
private def box30327_9_gram42_run0 : Option (Grid 12) := box30327_9_gram42_run0Rows.map Grid.ofRows
private theorem box30327_9_gram42_run0_eq : (box30327_9_gram36_right.bind (run row30327Orientation.signs 32 0xa642a460a64064977496769464a276a074a042a060a2a052a04274a9a4b842a6a2b5b485b285b2a4a084825464a2a94242a05410a4b842a6b48570b34051b4a05410b085a085a084405150415410421040854051)) = box30327_9_gram42_run0 := by decide +kernel

private def box30327_9_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_gram42_run0.bind (run row30327Orientation.signs 10 0xa642a460a64064977496769464a276a074a042a0))).map Grid.toRows)
private def box30327_9_gram42_run32 : Option (Grid 12) := box30327_9_gram42_run32Rows.map Grid.ofRows
private theorem box30327_9_gram42_run32_eq : (box30327_9_gram42_run0.bind (run row30327Orientation.signs 10 0xa642a460a64064977496769464a276a074a042a0)) = box30327_9_gram42_run32 := by decide +kernel

private theorem box30327_9_gram42_run : box30327_9_gram36_right.bind (run row30327Orientation.signs 42 0xa642a460a64064977496769464a276a074a042a060a2a052a04274a9a4b842a6a2b5b485b285b2a4a084825464a2a94242a05410a4b842a6b48570b34051b4a05410b085a085a084405150415410421040854051) = box30327_9_gram42_run32 :=
  run_from_eq row30327Orientation.signs 32 10 0xa642a460a64064977496769464a276a074a042a060a2a052a04274a9a4b842a6a2b5b485b285b2a4a084825464a2a94242a05410a4b842a6b48570b34051b4a05410b085a085a084405150415410421040854051 box30327_9_gram42_run0_eq (box30327_9_gram42_run32_eq)

def box30327_9_gram42 : Tree 12 := .close 42 0xa642a460a64064977496769464a276a074a042a060a2a052a04274a9a4b842a6a2b5b485b285b2a4a084825464a2a94242a05410a4b842a6b48570b34051b4a05410b085a085a084405150415410421040854051
private theorem box30327_9_gram42_checked : box30327_9_gram42.checkToFrom row30327Orientation.signs (fun _ => false) box30327_9_gram36_right = true :=
  Tree.checkToFrom_close_eq box30327_9_gram42_run (by decide +kernel)

def box30327_9_gram36 : Tree 12 := .split 0 0x0 0 8 (161441033371359) box30327_9_gram37 box30327_9_gram42
private theorem box30327_9_gram36_checked : box30327_9_gram36.checkToFrom row30327Orientation.signs (fun _ => false) box30327_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box30327_9_gram36_run box30327_9_gram36_left_eq box30327_9_gram36_right_eq box30327_9_gram37_checked box30327_9_gram42_checked

def box30327_9_gram20 : Tree 12 := .split 0 0x0 0 5 (161441033371359) box30327_9_gram21 box30327_9_gram36
private theorem box30327_9_gram20_checked : box30327_9_gram20.checkToFrom row30327Orientation.signs (fun _ => false) box30327_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box30327_9_gram20_run box30327_9_gram20_left_eq box30327_9_gram20_right_eq box30327_9_gram21_checked box30327_9_gram36_checked

def box30327_9_gram12 : Tree 12 := .split 1 0x4051 0 8 (115399824534877) box30327_9_gram13 box30327_9_gram20
theorem box30327_9_gram12_checked : box30327_9_gram12.checkToFrom row30327Orientation.signs (fun _ => false) box30327_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box30327_9_gram12_run box30327_9_gram12_left_eq box30327_9_gram12_right_eq box30327_9_gram13_checked box30327_9_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
