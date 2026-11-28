module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box12.Bounds

/-! # Gram checks for row 10458 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10458_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram11_left.bind (run row10458Orientation.signs 2 0x21309083))).map Grid.toRows)
private def box10458_12_gram12_run0 : Option (Grid 12) := box10458_12_gram12_run0Rows.map Grid.ofRows
private theorem box10458_12_gram12_run0_eq : (box10458_12_gram11_left.bind (run row10458Orientation.signs 2 0x21309083)) = box10458_12_gram12_run0 := by decide +kernel

private theorem box10458_12_gram12_run : box10458_12_gram11_left.bind (run row10458Orientation.signs 2 0x21309083) = box10458_12_gram12_run0 :=
  box10458_12_gram12_run0_eq

private def box10458_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram12_run0 0 0 3 4 (76313238617805) false).map Grid.toRows)
private def box10458_12_gram12_left : Option (Grid 12) := box10458_12_gram12_leftRows.map Grid.ofRows
private theorem box10458_12_gram12_left_eq : splitChild? row10458Orientation.signs box10458_12_gram12_run0 0 0 3 4 (76313238617805) false = box10458_12_gram12_left := by decide +kernel

private def box10458_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram12_run0 0 0 3 4 (76313238617805) true).map Grid.toRows)
private def box10458_12_gram12_right : Option (Grid 12) := box10458_12_gram12_rightRows.map Grid.ofRows
private theorem box10458_12_gram12_right_eq : splitChild? row10458Orientation.signs box10458_12_gram12_run0 0 0 3 4 (76313238617805) true = box10458_12_gram12_right := by decide +kernel

private def box10458_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram12_left.bind (run row10458Orientation.signs 31 0xb184b084b4a3b3a8a397b0a6a094907380434380a74060a8a098a08480437043a0428291824190414380427021709840a384408390739843814380437043))).map Grid.toRows)
private def box10458_12_gram13_run0 : Option (Grid 12) := box10458_12_gram13_run0Rows.map Grid.ofRows
private theorem box10458_12_gram13_run0_eq : (box10458_12_gram12_left.bind (run row10458Orientation.signs 31 0xb184b084b4a3b3a8a397b0a6a094907380434380a74060a8a098a08480437043a0428291824190414380427021709840a384408390739843814380437043)) = box10458_12_gram13_run0 := by decide +kernel

private theorem box10458_12_gram13_run : box10458_12_gram12_left.bind (run row10458Orientation.signs 31 0xb184b084b4a3b3a8a397b0a6a094907380434380a74060a8a098a08480437043a0428291824190414380427021709840a384408390739843814380437043) = box10458_12_gram13_run0 :=
  box10458_12_gram13_run0_eq

private def box10458_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram13_run0 0 0 3 9 (-107768652374050) false).map Grid.toRows)
private def box10458_12_gram13_left : Option (Grid 12) := box10458_12_gram13_leftRows.map Grid.ofRows
private theorem box10458_12_gram13_left_eq : splitChild? row10458Orientation.signs box10458_12_gram13_run0 0 0 3 9 (-107768652374050) false = box10458_12_gram13_left := by decide +kernel

private def box10458_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram13_run0 0 0 3 9 (-107768652374050) true).map Grid.toRows)
private def box10458_12_gram13_right : Option (Grid 12) := box10458_12_gram13_rightRows.map Grid.ofRows
private theorem box10458_12_gram13_right_eq : splitChild? row10458Orientation.signs box10458_12_gram13_run0 0 0 3 9 (-107768652374050) true = box10458_12_gram13_right := by decide +kernel

private def box10458_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram13_left.bind (run row10458Orientation.signs 30 0xa084957450747083b291803154a0b19882b6928650748143b29154a08270b19882b6b9a38743a0435043b29143802170b3a8b198a397a084b9a39840))).map Grid.toRows)
private def box10458_12_gram14_run0 : Option (Grid 12) := box10458_12_gram14_run0Rows.map Grid.ofRows
private theorem box10458_12_gram14_run0_eq : (box10458_12_gram13_left.bind (run row10458Orientation.signs 30 0xa084957450747083b291803154a0b19882b6928650748143b29154a08270b19882b6b9a38743a0435043b29143802170b3a8b198a397a084b9a39840)) = box10458_12_gram14_run0 := by decide +kernel

private theorem box10458_12_gram14_run : box10458_12_gram13_left.bind (run row10458Orientation.signs 30 0xa084957450747083b291803154a0b19882b6928650748143b29154a08270b19882b6b9a38743a0435043b29143802170b3a8b198a397a084b9a39840) = box10458_12_gram14_run0 :=
  box10458_12_gram14_run0_eq

private def box10458_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram14_run0 0 0 3 9 (-117924729310896) false).map Grid.toRows)
private def box10458_12_gram14_left : Option (Grid 12) := box10458_12_gram14_leftRows.map Grid.ofRows
private theorem box10458_12_gram14_left_eq : splitChild? row10458Orientation.signs box10458_12_gram14_run0 0 0 3 9 (-117924729310896) false = box10458_12_gram14_left := by decide +kernel

private def box10458_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram14_run0 0 0 3 9 (-117924729310896) true).map Grid.toRows)
private def box10458_12_gram14_right : Option (Grid 12) := box10458_12_gram14_rightRows.map Grid.ofRows
private theorem box10458_12_gram14_right_eq : splitChild? row10458Orientation.signs box10458_12_gram14_run0 0 0 3 9 (-117924729310896) true = box10458_12_gram14_right := by decide +kernel

private def box10458_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram14_left.bind (run row10458Orientation.signs 12 0xa0b8b052507454a35374a04354a0b0a8a3975397a0949083))).map Grid.toRows)
private def box10458_12_gram15_run0 : Option (Grid 12) := box10458_12_gram15_run0Rows.map Grid.ofRows
private theorem box10458_12_gram15_run0_eq : (box10458_12_gram14_left.bind (run row10458Orientation.signs 12 0xa0b8b052507454a35374a04354a0b0a8a3975397a0949083)) = box10458_12_gram15_run0 := by decide +kernel

private theorem box10458_12_gram15_run : box10458_12_gram14_left.bind (run row10458Orientation.signs 12 0xa0b8b052507454a35374a04354a0b0a8a3975397a0949083) = box10458_12_gram15_run0 :=
  box10458_12_gram15_run0_eq

def box10458_12_gram15 : Tree 12 := .close 12 0xa0b8b052507454a35374a04354a0b0a8a3975397a0949083
private theorem box10458_12_gram15_checked : box10458_12_gram15.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box10458_12_gram15_run (by decide +kernel)

private def box10458_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram14_right.bind (run row10458Orientation.signs 30 0xa2808240a2304230321082b921b9b9a8b298b1984296928632b598a45374a254b9a354a3a253a843a043827042708740b3a85397a394957487937493))).map Grid.toRows)
private def box10458_12_gram16_run0 : Option (Grid 12) := box10458_12_gram16_run0Rows.map Grid.ofRows
private theorem box10458_12_gram16_run0_eq : (box10458_12_gram14_right.bind (run row10458Orientation.signs 30 0xa2808240a2304230321082b921b9b9a8b298b1984296928632b598a45374a254b9a354a3a253a843a043827042708740b3a85397a394957487937493)) = box10458_12_gram16_run0 := by decide +kernel

private theorem box10458_12_gram16_run : box10458_12_gram14_right.bind (run row10458Orientation.signs 30 0xa2808240a2304230321082b921b9b9a8b298b1984296928632b598a45374a254b9a354a3a253a843a043827042708740b3a85397a394957487937493) = box10458_12_gram16_run0 :=
  box10458_12_gram16_run0_eq

def box10458_12_gram16 : Tree 12 := .close 30 0xa2808240a2304230321082b921b9b9a8b298b1984296928632b598a45374a254b9a354a3a253a843a043827042708740b3a85397a394957487937493
private theorem box10458_12_gram16_checked : box10458_12_gram16.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box10458_12_gram16_run (by decide +kernel)

def box10458_12_gram14 : Tree 12 := .split 30 0xa084957450747083b291803154a0b19882b6928650748143b29154a08270b19882b6b9a38743a0435043b29143802170b3a8b198a397a084b9a39840 3 9 (-117924729310896) box10458_12_gram15 box10458_12_gram16
private theorem box10458_12_gram14_checked : box10458_12_gram14.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box10458_12_gram14_run box10458_12_gram14_left_eq box10458_12_gram14_right_eq box10458_12_gram15_checked box10458_12_gram16_checked

private def box10458_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram13_right.bind (run row10458Orientation.signs 3 0x907390439031))).map Grid.toRows)
private def box10458_12_gram17_run0 : Option (Grid 12) := box10458_12_gram17_run0Rows.map Grid.ofRows
private theorem box10458_12_gram17_run0_eq : (box10458_12_gram13_right.bind (run row10458Orientation.signs 3 0x907390439031)) = box10458_12_gram17_run0 := by decide +kernel

private theorem box10458_12_gram17_run : box10458_12_gram13_right.bind (run row10458Orientation.signs 3 0x907390439031) = box10458_12_gram17_run0 :=
  box10458_12_gram17_run0_eq

def box10458_12_gram17 : Tree 12 := .close 3 0x907390439031
private theorem box10458_12_gram17_checked : box10458_12_gram17.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box10458_12_gram17_run (by decide +kernel)

def box10458_12_gram13 : Tree 12 := .split 31 0xb184b084b4a3b3a8a397b0a6a094907380434380a74060a8a098a08480437043a0428291824190414380427021709840a384408390739843814380437043 3 9 (-107768652374050) box10458_12_gram14 box10458_12_gram17
private theorem box10458_12_gram13_checked : box10458_12_gram13.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box10458_12_gram13_run box10458_12_gram13_left_eq box10458_12_gram13_right_eq box10458_12_gram14_checked box10458_12_gram17_checked

private def box10458_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram12_right.bind (run row10458Orientation.signs 5 0x87438740814370434031))).map Grid.toRows)
private def box10458_12_gram18_run0 : Option (Grid 12) := box10458_12_gram18_run0Rows.map Grid.ofRows
private theorem box10458_12_gram18_run0_eq : (box10458_12_gram12_right.bind (run row10458Orientation.signs 5 0x87438740814370434031)) = box10458_12_gram18_run0 := by decide +kernel

private theorem box10458_12_gram18_run : box10458_12_gram12_right.bind (run row10458Orientation.signs 5 0x87438740814370434031) = box10458_12_gram18_run0 :=
  box10458_12_gram18_run0_eq

private def box10458_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram18_run0 0 0 3 9 (-107768652374050) false).map Grid.toRows)
private def box10458_12_gram18_left : Option (Grid 12) := box10458_12_gram18_leftRows.map Grid.ofRows
private theorem box10458_12_gram18_left_eq : splitChild? row10458Orientation.signs box10458_12_gram18_run0 0 0 3 9 (-107768652374050) false = box10458_12_gram18_left := by decide +kernel

private def box10458_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram18_run0 0 0 3 9 (-107768652374050) true).map Grid.toRows)
private def box10458_12_gram18_right : Option (Grid 12) := box10458_12_gram18_rightRows.map Grid.ofRows
private theorem box10458_12_gram18_right_eq : splitChild? row10458Orientation.signs box10458_12_gram18_run0 0 0 3 9 (-107768652374050) true = box10458_12_gram18_right := by decide +kernel

private def box10458_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram18_left.bind (run row10458Orientation.signs 25 0xb3a8a183a341a397a183a741a397a183a741a341a183a397a741a183a341a397a741a183a397a7417183a341a19887939873))).map Grid.toRows)
private def box10458_12_gram19_run0 : Option (Grid 12) := box10458_12_gram19_run0Rows.map Grid.ofRows
private theorem box10458_12_gram19_run0_eq : (box10458_12_gram18_left.bind (run row10458Orientation.signs 25 0xb3a8a183a341a397a183a741a397a183a741a341a183a397a741a183a341a397a741a183a397a7417183a341a19887939873)) = box10458_12_gram19_run0 := by decide +kernel

private theorem box10458_12_gram19_run : box10458_12_gram18_left.bind (run row10458Orientation.signs 25 0xb3a8a183a341a397a183a741a397a183a741a341a183a397a741a183a341a397a741a183a397a7417183a341a19887939873) = box10458_12_gram19_run0 :=
  box10458_12_gram19_run0_eq

private def box10458_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram19_run0 0 0 3 4 (88189266827792) false).map Grid.toRows)
private def box10458_12_gram19_left : Option (Grid 12) := box10458_12_gram19_leftRows.map Grid.ofRows
private theorem box10458_12_gram19_left_eq : splitChild? row10458Orientation.signs box10458_12_gram19_run0 0 0 3 4 (88189266827792) false = box10458_12_gram19_left := by decide +kernel

private def box10458_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram19_run0 0 0 3 4 (88189266827792) true).map Grid.toRows)
private def box10458_12_gram19_right : Option (Grid 12) := box10458_12_gram19_rightRows.map Grid.ofRows
private theorem box10458_12_gram19_right_eq : splitChild? row10458Orientation.signs box10458_12_gram19_run0 0 0 3 4 (88189266827792) true = box10458_12_gram19_right := by decide +kernel

private def box10458_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram19_left.bind (run row10458Orientation.signs 26 0xb084b4a38231b3a8a397b0a6a043a741a3418241427032702170a14060a8a39771838743a043804370435043a741a341a0414031))).map Grid.toRows)
private def box10458_12_gram20_run0 : Option (Grid 12) := box10458_12_gram20_run0Rows.map Grid.ofRows
private theorem box10458_12_gram20_run0_eq : (box10458_12_gram19_left.bind (run row10458Orientation.signs 26 0xb084b4a38231b3a8a397b0a6a043a741a3418241427032702170a14060a8a39771838743a043804370435043a741a341a0414031)) = box10458_12_gram20_run0 := by decide +kernel

private theorem box10458_12_gram20_run : box10458_12_gram19_left.bind (run row10458Orientation.signs 26 0xb084b4a38231b3a8a397b0a6a043a741a3418241427032702170a14060a8a39771838743a043804370435043a741a341a0414031) = box10458_12_gram20_run0 :=
  box10458_12_gram20_run0_eq

private def box10458_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram20_run0 0 0 3 9 (-117924729310896) false).map Grid.toRows)
private def box10458_12_gram20_left : Option (Grid 12) := box10458_12_gram20_leftRows.map Grid.ofRows
private theorem box10458_12_gram20_left_eq : splitChild? row10458Orientation.signs box10458_12_gram20_run0 0 0 3 9 (-117924729310896) false = box10458_12_gram20_left := by decide +kernel

private def box10458_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram20_run0 0 0 3 9 (-117924729310896) true).map Grid.toRows)
private def box10458_12_gram20_right : Option (Grid 12) := box10458_12_gram20_rightRows.map Grid.ofRows
private theorem box10458_12_gram20_right_eq : splitChild? row10458Orientation.signs box10458_12_gram20_run0 0 0 3 9 (-117924729310896) true = box10458_12_gram20_right := by decide +kernel

private def box10458_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram20_left.bind (run row10458Orientation.signs 6 0x54a0a397a094b9a387939083))).map Grid.toRows)
private def box10458_12_gram21_run0 : Option (Grid 12) := box10458_12_gram21_run0Rows.map Grid.ofRows
private theorem box10458_12_gram21_run0_eq : (box10458_12_gram20_left.bind (run row10458Orientation.signs 6 0x54a0a397a094b9a387939083)) = box10458_12_gram21_run0 := by decide +kernel

private theorem box10458_12_gram21_run : box10458_12_gram20_left.bind (run row10458Orientation.signs 6 0x54a0a397a094b9a387939083) = box10458_12_gram21_run0 :=
  box10458_12_gram21_run0_eq

private def box10458_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram21_run0 0 0 3 4 (82251252722798) false).map Grid.toRows)
private def box10458_12_gram21_left : Option (Grid 12) := box10458_12_gram21_leftRows.map Grid.ofRows
private theorem box10458_12_gram21_left_eq : splitChild? row10458Orientation.signs box10458_12_gram21_run0 0 0 3 4 (82251252722798) false = box10458_12_gram21_left := by decide +kernel

private def box10458_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram21_run0 0 0 3 4 (82251252722798) true).map Grid.toRows)
private def box10458_12_gram21_right : Option (Grid 12) := box10458_12_gram21_rightRows.map Grid.ofRows
private theorem box10458_12_gram21_right_eq : splitChild? row10458Orientation.signs box10458_12_gram21_run0 0 0 3 4 (82251252722798) true = box10458_12_gram21_right := by decide +kernel

private def box10458_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram21_left.bind (run row10458Orientation.signs 31 0xba80a840a0b8b052b2989286507454a354a0b0a8539782b695745074b9a3a043b29154a08270b198a394a094749398738143a04390438043704350434031))).map Grid.toRows)
private def box10458_12_gram22_run0 : Option (Grid 12) := box10458_12_gram22_run0Rows.map Grid.ofRows
private theorem box10458_12_gram22_run0_eq : (box10458_12_gram21_left.bind (run row10458Orientation.signs 31 0xba80a840a0b8b052b2989286507454a354a0b0a8539782b695745074b9a3a043b29154a08270b198a394a094749398738143a04390438043704350434031)) = box10458_12_gram22_run0 := by decide +kernel

private theorem box10458_12_gram22_run : box10458_12_gram21_left.bind (run row10458Orientation.signs 31 0xba80a840a0b8b052b2989286507454a354a0b0a8539782b695745074b9a3a043b29154a08270b198a394a094749398738143a04390438043704350434031) = box10458_12_gram22_run0 :=
  box10458_12_gram22_run0_eq

def box10458_12_gram22 : Tree 12 := .close 31 0xba80a840a0b8b052b2989286507454a354a0b0a8539782b695745074b9a3a043b29154a08270b198a394a094749398738143a04390438043704350434031
private theorem box10458_12_gram22_checked : box10458_12_gram22.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box10458_12_gram22_run (by decide +kernel)

private def box10458_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram21_right.bind (run row10458Orientation.signs 19 0xa0b8b052a840507454a3b2a3a243a043704354a032905397a394a09495747493904380434031))).map Grid.toRows)
private def box10458_12_gram23_run0 : Option (Grid 12) := box10458_12_gram23_run0Rows.map Grid.ofRows
private theorem box10458_12_gram23_run0_eq : (box10458_12_gram21_right.bind (run row10458Orientation.signs 19 0xa0b8b052a840507454a3b2a3a243a043704354a032905397a394a09495747493904380434031)) = box10458_12_gram23_run0 := by decide +kernel

private theorem box10458_12_gram23_run : box10458_12_gram21_right.bind (run row10458Orientation.signs 19 0xa0b8b052a840507454a3b2a3a243a043704354a032905397a394a09495747493904380434031) = box10458_12_gram23_run0 :=
  box10458_12_gram23_run0_eq

def box10458_12_gram23 : Tree 12 := .close 19 0xa0b8b052a840507454a3b2a3a243a043704354a032905397a394a09495747493904380434031
private theorem box10458_12_gram23_checked : box10458_12_gram23.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box10458_12_gram23_run (by decide +kernel)

def box10458_12_gram21 : Tree 12 := .split 6 0x54a0a397a094b9a387939083 3 4 (82251252722798) box10458_12_gram22 box10458_12_gram23
private theorem box10458_12_gram21_checked : box10458_12_gram21.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box10458_12_gram21_run box10458_12_gram21_left_eq box10458_12_gram21_right_eq box10458_12_gram22_checked box10458_12_gram23_checked

private def box10458_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram20_right.bind (run row10458Orientation.signs 1 0xa397))).map Grid.toRows)
private def box10458_12_gram24_run0 : Option (Grid 12) := box10458_12_gram24_run0Rows.map Grid.ofRows
private theorem box10458_12_gram24_run0_eq : (box10458_12_gram20_right.bind (run row10458Orientation.signs 1 0xa397)) = box10458_12_gram24_run0 := by decide +kernel

private theorem box10458_12_gram24_run : box10458_12_gram20_right.bind (run row10458Orientation.signs 1 0xa397) = box10458_12_gram24_run0 :=
  box10458_12_gram24_run0_eq

private def box10458_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram24_run0 0 0 3 4 (82251252722798) false).map Grid.toRows)
private def box10458_12_gram24_left : Option (Grid 12) := box10458_12_gram24_leftRows.map Grid.ofRows
private theorem box10458_12_gram24_left_eq : splitChild? row10458Orientation.signs box10458_12_gram24_run0 0 0 3 4 (82251252722798) false = box10458_12_gram24_left := by decide +kernel

private def box10458_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram24_run0 0 0 3 4 (82251252722798) true).map Grid.toRows)
private def box10458_12_gram24_right : Option (Grid 12) := box10458_12_gram24_rightRows.map Grid.ofRows
private theorem box10458_12_gram24_right_eq : splitChild? row10458Orientation.signs box10458_12_gram24_run0 0 0 3 4 (82251252722798) true = box10458_12_gram24_right := by decide +kernel

private def box10458_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram24_left.bind (run row10458Orientation.signs 18 0x957454a082b65074b27154a02170b198b9a3987387438143a043804370435043a3414031))).map Grid.toRows)
private def box10458_12_gram25_run0 : Option (Grid 12) := box10458_12_gram25_run0Rows.map Grid.ofRows
private theorem box10458_12_gram25_run0_eq : (box10458_12_gram24_left.bind (run row10458Orientation.signs 18 0x957454a082b65074b27154a02170b198b9a3987387438143a043804370435043a3414031)) = box10458_12_gram25_run0 := by decide +kernel

private theorem box10458_12_gram25_run : box10458_12_gram24_left.bind (run row10458Orientation.signs 18 0x957454a082b65074b27154a02170b198b9a3987387438143a043804370435043a3414031) = box10458_12_gram25_run0 :=
  box10458_12_gram25_run0_eq

private def box10458_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram25_run0 0 0 3 9 (-112846690842473) false).map Grid.toRows)
private def box10458_12_gram25_left : Option (Grid 12) := box10458_12_gram25_leftRows.map Grid.ofRows
private theorem box10458_12_gram25_left_eq : splitChild? row10458Orientation.signs box10458_12_gram25_run0 0 0 3 9 (-112846690842473) false = box10458_12_gram25_left := by decide +kernel

private def box10458_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram25_run0 0 0 3 9 (-112846690842473) true).map Grid.toRows)
private def box10458_12_gram25_right : Option (Grid 12) := box10458_12_gram25_rightRows.map Grid.ofRows
private theorem box10458_12_gram25_right_eq : splitChild? row10458Orientation.signs box10458_12_gram25_run0 0 0 3 9 (-112846690842473) true = box10458_12_gram25_right := by decide +kernel

private def box10458_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram25_left.bind (run row10458Orientation.signs 10 0xa0b8b052b298507454a38270b0a8537453978793))).map Grid.toRows)
private def box10458_12_gram26_run0 : Option (Grid 12) := box10458_12_gram26_run0Rows.map Grid.ofRows
private theorem box10458_12_gram26_run0_eq : (box10458_12_gram25_left.bind (run row10458Orientation.signs 10 0xa0b8b052b298507454a38270b0a8537453978793)) = box10458_12_gram26_run0 := by decide +kernel

private theorem box10458_12_gram26_run : box10458_12_gram25_left.bind (run row10458Orientation.signs 10 0xa0b8b052b298507454a38270b0a8537453978793) = box10458_12_gram26_run0 :=
  box10458_12_gram26_run0_eq

def box10458_12_gram26 : Tree 12 := .close 10 0xa0b8b052b298507454a38270b0a8537453978793
private theorem box10458_12_gram26_checked : box10458_12_gram26.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box10458_12_gram26_run (by decide +kernel)

private def box10458_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram25_right.bind (run row10458Orientation.signs 10 0x90b898a4b9a3a8439043b052a394507474939073))).map Grid.toRows)
private def box10458_12_gram27_run0 : Option (Grid 12) := box10458_12_gram27_run0Rows.map Grid.ofRows
private theorem box10458_12_gram27_run0_eq : (box10458_12_gram25_right.bind (run row10458Orientation.signs 10 0x90b898a4b9a3a8439043b052a394507474939073)) = box10458_12_gram27_run0 := by decide +kernel

private theorem box10458_12_gram27_run : box10458_12_gram25_right.bind (run row10458Orientation.signs 10 0x90b898a4b9a3a8439043b052a394507474939073) = box10458_12_gram27_run0 :=
  box10458_12_gram27_run0_eq

def box10458_12_gram27 : Tree 12 := .close 10 0x90b898a4b9a3a8439043b052a394507474939073
private theorem box10458_12_gram27_checked : box10458_12_gram27.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box10458_12_gram27_run (by decide +kernel)

def box10458_12_gram25 : Tree 12 := .split 18 0x957454a082b65074b27154a02170b198b9a3987387438143a043804370435043a3414031 3 9 (-112846690842473) box10458_12_gram26 box10458_12_gram27
private theorem box10458_12_gram25_checked : box10458_12_gram25.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box10458_12_gram25_run box10458_12_gram25_left_eq box10458_12_gram25_right_eq box10458_12_gram26_checked box10458_12_gram27_checked

private def box10458_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram24_right.bind (run row10458Orientation.signs 20 0x5340507454a05074b27154a0b19891a4b9a3718398738743a1438143a043804370435043a3414031))).map Grid.toRows)
private def box10458_12_gram28_run0 : Option (Grid 12) := box10458_12_gram28_run0Rows.map Grid.ofRows
private theorem box10458_12_gram28_run0_eq : (box10458_12_gram24_right.bind (run row10458Orientation.signs 20 0x5340507454a05074b27154a0b19891a4b9a3718398738743a1438143a043804370435043a3414031)) = box10458_12_gram28_run0 := by decide +kernel

private theorem box10458_12_gram28_run : box10458_12_gram24_right.bind (run row10458Orientation.signs 20 0x5340507454a05074b27154a0b19891a4b9a3718398738743a1438143a043804370435043a3414031) = box10458_12_gram28_run0 :=
  box10458_12_gram28_run0_eq

private def box10458_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram28_run0 0 0 3 9 (-112846690842473) false).map Grid.toRows)
private def box10458_12_gram28_left : Option (Grid 12) := box10458_12_gram28_leftRows.map Grid.ofRows
private theorem box10458_12_gram28_left_eq : splitChild? row10458Orientation.signs box10458_12_gram28_run0 0 0 3 9 (-112846690842473) false = box10458_12_gram28_left := by decide +kernel

private def box10458_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram28_run0 0 0 3 9 (-112846690842473) true).map Grid.toRows)
private def box10458_12_gram28_right : Option (Grid 12) := box10458_12_gram28_rightRows.map Grid.ofRows
private theorem box10458_12_gram28_right_eq : splitChild? row10458Orientation.signs box10458_12_gram28_run0 0 0 3 9 (-112846690842473) true = box10458_12_gram28_right := by decide +kernel

private def box10458_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram28_left.bind (run row10458Orientation.signs 9 0xba80a840a0b8b052b0a8507454a353747493))).map Grid.toRows)
private def box10458_12_gram29_run0 : Option (Grid 12) := box10458_12_gram29_run0Rows.map Grid.ofRows
private theorem box10458_12_gram29_run0_eq : (box10458_12_gram28_left.bind (run row10458Orientation.signs 9 0xba80a840a0b8b052b0a8507454a353747493)) = box10458_12_gram29_run0 := by decide +kernel

private theorem box10458_12_gram29_run : box10458_12_gram28_left.bind (run row10458Orientation.signs 9 0xba80a840a0b8b052b0a8507454a353747493) = box10458_12_gram29_run0 :=
  box10458_12_gram29_run0_eq

def box10458_12_gram29 : Tree 12 := .close 9 0xba80a840a0b8b052b0a8507454a353747493
private theorem box10458_12_gram29_checked : box10458_12_gram29.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram28_left = true :=
  Tree.checkToFrom_close_eq box10458_12_gram29_run (by decide +kernel)

private def box10458_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram28_right.bind (run row10458Orientation.signs 13 0xba80a840a0b8b052507454a3537454a074a9b0a8a793a043a397))).map Grid.toRows)
private def box10458_12_gram30_run0 : Option (Grid 12) := box10458_12_gram30_run0Rows.map Grid.ofRows
private theorem box10458_12_gram30_run0_eq : (box10458_12_gram28_right.bind (run row10458Orientation.signs 13 0xba80a840a0b8b052507454a3537454a074a9b0a8a793a043a397)) = box10458_12_gram30_run0 := by decide +kernel

private theorem box10458_12_gram30_run : box10458_12_gram28_right.bind (run row10458Orientation.signs 13 0xba80a840a0b8b052507454a3537454a074a9b0a8a793a043a397) = box10458_12_gram30_run0 :=
  box10458_12_gram30_run0_eq

def box10458_12_gram30 : Tree 12 := .close 13 0xba80a840a0b8b052507454a3537454a074a9b0a8a793a043a397
private theorem box10458_12_gram30_checked : box10458_12_gram30.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box10458_12_gram30_run (by decide +kernel)

def box10458_12_gram28 : Tree 12 := .split 20 0x5340507454a05074b27154a0b19891a4b9a3718398738743a1438143a043804370435043a3414031 3 9 (-112846690842473) box10458_12_gram29 box10458_12_gram30
private theorem box10458_12_gram28_checked : box10458_12_gram28.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box10458_12_gram28_run box10458_12_gram28_left_eq box10458_12_gram28_right_eq box10458_12_gram29_checked box10458_12_gram30_checked

def box10458_12_gram24 : Tree 12 := .split 1 0xa397 3 4 (82251252722798) box10458_12_gram25 box10458_12_gram28
private theorem box10458_12_gram24_checked : box10458_12_gram24.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box10458_12_gram24_run box10458_12_gram24_left_eq box10458_12_gram24_right_eq box10458_12_gram25_checked box10458_12_gram28_checked

def box10458_12_gram20 : Tree 12 := .split 26 0xb084b4a38231b3a8a397b0a6a043a741a3418241427032702170a14060a8a39771838743a043804370435043a741a341a0414031 3 9 (-117924729310896) box10458_12_gram21 box10458_12_gram24
private theorem box10458_12_gram20_checked : box10458_12_gram20.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram19_left = true :=
  Tree.checkToFrom_split_eq box10458_12_gram20_run box10458_12_gram20_left_eq box10458_12_gram20_right_eq box10458_12_gram21_checked box10458_12_gram24_checked

private def box10458_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram19_right.bind (run row10458Orientation.signs 22 0xb0a6a0438231213060a8a3978273a741a341329090a4a094b183a183718387438143a04390438043a0414031))).map Grid.toRows)
private def box10458_12_gram31_run0 : Option (Grid 12) := box10458_12_gram31_run0Rows.map Grid.ofRows
private theorem box10458_12_gram31_run0_eq : (box10458_12_gram19_right.bind (run row10458Orientation.signs 22 0xb0a6a0438231213060a8a3978273a741a341329090a4a094b183a183718387438143a04390438043a0414031)) = box10458_12_gram31_run0 := by decide +kernel

private theorem box10458_12_gram31_run : box10458_12_gram19_right.bind (run row10458Orientation.signs 22 0xb0a6a0438231213060a8a3978273a741a341329090a4a094b183a183718387438143a04390438043a0414031) = box10458_12_gram31_run0 :=
  box10458_12_gram31_run0_eq

private def box10458_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram31_run0 0 0 3 9 (-117924729310896) false).map Grid.toRows)
private def box10458_12_gram31_left : Option (Grid 12) := box10458_12_gram31_leftRows.map Grid.ofRows
private theorem box10458_12_gram31_left_eq : splitChild? row10458Orientation.signs box10458_12_gram31_run0 0 0 3 9 (-117924729310896) false = box10458_12_gram31_left := by decide +kernel

private def box10458_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram31_run0 0 0 3 9 (-117924729310896) true).map Grid.toRows)
private def box10458_12_gram31_right : Option (Grid 12) := box10458_12_gram31_rightRows.map Grid.ofRows
private theorem box10458_12_gram31_right_eq : splitChild? row10458Orientation.signs box10458_12_gram31_run0 0 0 3 9 (-117924729310896) true = box10458_12_gram31_right := by decide +kernel

private def box10458_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram31_left.bind (run row10458Orientation.signs 1 0x9043))).map Grid.toRows)
private def box10458_12_gram32_run0 : Option (Grid 12) := box10458_12_gram32_run0Rows.map Grid.ofRows
private theorem box10458_12_gram32_run0_eq : (box10458_12_gram31_left.bind (run row10458Orientation.signs 1 0x9043)) = box10458_12_gram32_run0 := by decide +kernel

private theorem box10458_12_gram32_run : box10458_12_gram31_left.bind (run row10458Orientation.signs 1 0x9043) = box10458_12_gram32_run0 :=
  box10458_12_gram32_run0_eq

def box10458_12_gram32 : Tree 12 := .close 1 0x9043
private theorem box10458_12_gram32_checked : box10458_12_gram32.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram31_left = true :=
  Tree.checkToFrom_close_eq box10458_12_gram32_run (by decide +kernel)

private def box10458_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram31_right.bind (run row10458Orientation.signs 19 0x329082b6b271b791b198927690a4b084b9a3b4a3769371832130b3a863a8a397879398433290))).map Grid.toRows)
private def box10458_12_gram33_run0 : Option (Grid 12) := box10458_12_gram33_run0Rows.map Grid.ofRows
private theorem box10458_12_gram33_run0_eq : (box10458_12_gram31_right.bind (run row10458Orientation.signs 19 0x329082b6b271b791b198927690a4b084b9a3b4a3769371832130b3a863a8a397879398433290)) = box10458_12_gram33_run0 := by decide +kernel

private theorem box10458_12_gram33_run : box10458_12_gram31_right.bind (run row10458Orientation.signs 19 0x329082b6b271b791b198927690a4b084b9a3b4a3769371832130b3a863a8a397879398433290) = box10458_12_gram33_run0 :=
  box10458_12_gram33_run0_eq

private def box10458_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram33_run0 0 0 3 4 (94127280932786) false).map Grid.toRows)
private def box10458_12_gram33_left : Option (Grid 12) := box10458_12_gram33_leftRows.map Grid.ofRows
private theorem box10458_12_gram33_left_eq : splitChild? row10458Orientation.signs box10458_12_gram33_run0 0 0 3 4 (94127280932786) false = box10458_12_gram33_left := by decide +kernel

private def box10458_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram33_run0 0 0 3 4 (94127280932786) true).map Grid.toRows)
private def box10458_12_gram33_right : Option (Grid 12) := box10458_12_gram33_rightRows.map Grid.ofRows
private theorem box10458_12_gram33_right_eq : splitChild? row10458Orientation.signs box10458_12_gram33_run0 0 0 3 4 (94127280932786) true = box10458_12_gram33_right := by decide +kernel

private def box10458_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram33_left.bind (run row10458Orientation.signs 32 0xb43242b0b480b2403240b420b3a8b0a842b6b062b2714231b4a03290ba80b480a8402130a0b89286b062b2713290213082b6928664a3b791b271639032908270b0a860a8b19882b6928691a490a4b9a3718398438743a1438143a043904380437043b2718271a34140312130))).map Grid.toRows)
private def box10458_12_gram34_run0 : Option (Grid 12) := box10458_12_gram34_run0Rows.map Grid.ofRows
private theorem box10458_12_gram34_run0_eq : (box10458_12_gram33_left.bind (run row10458Orientation.signs 32 0xb43242b0b480b2403240b420b3a8b0a842b6b062b2714231b4a03290ba80b480a8402130a0b89286b062b2713290213082b6928664a3b791b271639032908270b0a860a8b19882b6928691a490a4b9a3718398438743a1438143a043904380437043b2718271a34140312130)) = box10458_12_gram34_run0 := by decide +kernel

private def box10458_12_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram34_run0.bind (run row10458Orientation.signs 22 0xb43242b0b480b2403240b420b3a8b0a842b6b062b2714231b4a03290ba80b480a8402130a0b89286b062b271))).map Grid.toRows)
private def box10458_12_gram34_run32 : Option (Grid 12) := box10458_12_gram34_run32Rows.map Grid.ofRows
private theorem box10458_12_gram34_run32_eq : (box10458_12_gram34_run0.bind (run row10458Orientation.signs 22 0xb43242b0b480b2403240b420b3a8b0a842b6b062b2714231b4a03290ba80b480a8402130a0b89286b062b271)) = box10458_12_gram34_run32 := by decide +kernel

private theorem box10458_12_gram34_run : box10458_12_gram33_left.bind (run row10458Orientation.signs 54 0xb43242b0b480b2403240b420b3a8b0a842b6b062b2714231b4a03290ba80b480a8402130a0b89286b062b2713290213082b6928664a3b791b271639032908270b0a860a8b19882b6928691a490a4b9a3718398438743a1438143a043904380437043b2718271a34140312130) = box10458_12_gram34_run32 :=
  run_from_eq row10458Orientation.signs 32 22 0xb43242b0b480b2403240b420b3a8b0a842b6b062b2714231b4a03290ba80b480a8402130a0b89286b062b2713290213082b6928664a3b791b271639032908270b0a860a8b19882b6928691a490a4b9a3718398438743a1438143a043904380437043b2718271a34140312130 box10458_12_gram34_run0_eq (box10458_12_gram34_run32_eq)

def box10458_12_gram34 : Tree 12 := .close 54 0xb43242b0b480b2403240b420b3a8b0a842b6b062b2714231b4a03290ba80b480a8402130a0b89286b062b2713290213082b6928664a3b791b271639032908270b0a860a8b19882b6928691a490a4b9a3718398438743a1438143a043904380437043b2718271a34140312130
private theorem box10458_12_gram34_checked : box10458_12_gram34.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box10458_12_gram34_run (by decide +kernel)

private def box10458_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram33_right.bind (run row10458Orientation.signs 17 0x40b8b498b062b2909230b920b9a8b0a8a894a094984390438043b062b27140312130))).map Grid.toRows)
private def box10458_12_gram35_run0 : Option (Grid 12) := box10458_12_gram35_run0Rows.map Grid.ofRows
private theorem box10458_12_gram35_run0_eq : (box10458_12_gram33_right.bind (run row10458Orientation.signs 17 0x40b8b498b062b2909230b920b9a8b0a8a894a094984390438043b062b27140312130)) = box10458_12_gram35_run0 := by decide +kernel

private theorem box10458_12_gram35_run : box10458_12_gram33_right.bind (run row10458Orientation.signs 17 0x40b8b498b062b2909230b920b9a8b0a8a894a094984390438043b062b27140312130) = box10458_12_gram35_run0 :=
  box10458_12_gram35_run0_eq

def box10458_12_gram35 : Tree 12 := .close 17 0x40b8b498b062b2909230b920b9a8b0a8a894a094984390438043b062b27140312130
private theorem box10458_12_gram35_checked : box10458_12_gram35.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box10458_12_gram35_run (by decide +kernel)

def box10458_12_gram33 : Tree 12 := .split 19 0x329082b6b271b791b198927690a4b084b9a3b4a3769371832130b3a863a8a397879398433290 3 4 (94127280932786) box10458_12_gram34 box10458_12_gram35
private theorem box10458_12_gram33_checked : box10458_12_gram33.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram31_right = true :=
  Tree.checkToFrom_split_eq box10458_12_gram33_run box10458_12_gram33_left_eq box10458_12_gram33_right_eq box10458_12_gram34_checked box10458_12_gram35_checked

def box10458_12_gram31 : Tree 12 := .split 22 0xb0a6a0438231213060a8a3978273a741a341329090a4a094b183a183718387438143a04390438043a0414031 3 9 (-117924729310896) box10458_12_gram32 box10458_12_gram33
private theorem box10458_12_gram31_checked : box10458_12_gram31.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram19_right = true :=
  Tree.checkToFrom_split_eq box10458_12_gram31_run box10458_12_gram31_left_eq box10458_12_gram31_right_eq box10458_12_gram32_checked box10458_12_gram33_checked

def box10458_12_gram19 : Tree 12 := .split 25 0xb3a8a183a341a397a183a741a397a183a741a341a183a397a741a183a341a397a741a183a397a7417183a341a19887939873 3 4 (88189266827792) box10458_12_gram20 box10458_12_gram31
private theorem box10458_12_gram19_checked : box10458_12_gram19.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box10458_12_gram19_run box10458_12_gram19_left_eq box10458_12_gram19_right_eq box10458_12_gram20_checked box10458_12_gram31_checked

private theorem box10458_12_gram36_run : box10458_12_gram18_right.bind (run row10458Orientation.signs 0 0x0) = box10458_12_gram18_right :=
  run_from_zero row10458Orientation.signs 0 box10458_12_gram18_right

private def box10458_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram18_right 0 0 3 4 (88189266827792) false).map Grid.toRows)
private def box10458_12_gram36_left : Option (Grid 12) := box10458_12_gram36_leftRows.map Grid.ofRows
private theorem box10458_12_gram36_left_eq : splitChild? row10458Orientation.signs box10458_12_gram18_right 0 0 3 4 (88189266827792) false = box10458_12_gram36_left := by decide +kernel

private def box10458_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram18_right 0 0 3 4 (88189266827792) true).map Grid.toRows)
private def box10458_12_gram36_right : Option (Grid 12) := box10458_12_gram36_rightRows.map Grid.ofRows
private theorem box10458_12_gram36_right_eq : splitChild? row10458Orientation.signs box10458_12_gram18_right 0 0 3 4 (88189266827792) true = box10458_12_gram36_right := by decide +kernel

private def box10458_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram36_left.bind (run row10458Orientation.signs 10 0xa741a3415480a198718398738743814380437043))).map Grid.toRows)
private def box10458_12_gram37_run0 : Option (Grid 12) := box10458_12_gram37_run0Rows.map Grid.ofRows
private theorem box10458_12_gram37_run0_eq : (box10458_12_gram36_left.bind (run row10458Orientation.signs 10 0xa741a3415480a198718398738743814380437043)) = box10458_12_gram37_run0 := by decide +kernel

private theorem box10458_12_gram37_run : box10458_12_gram36_left.bind (run row10458Orientation.signs 10 0xa741a3415480a198718398738743814380437043) = box10458_12_gram37_run0 :=
  box10458_12_gram37_run0_eq

private def box10458_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram37_run0 0 0 3 9 (-97612575437205) false).map Grid.toRows)
private def box10458_12_gram37_left : Option (Grid 12) := box10458_12_gram37_leftRows.map Grid.ofRows
private theorem box10458_12_gram37_left_eq : splitChild? row10458Orientation.signs box10458_12_gram37_run0 0 0 3 9 (-97612575437205) false = box10458_12_gram37_left := by decide +kernel

private def box10458_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram37_run0 0 0 3 9 (-97612575437205) true).map Grid.toRows)
private def box10458_12_gram37_right : Option (Grid 12) := box10458_12_gram37_rightRows.map Grid.ofRows
private theorem box10458_12_gram37_right_eq : splitChild? row10458Orientation.signs box10458_12_gram37_run0 0 0 3 9 (-97612575437205) true = box10458_12_gram37_right := by decide +kernel

private def box10458_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram37_left.bind (run row10458Orientation.signs 21 0x432032b542a55374a2b354a3b2a3a2533270b3a8a3945374704354a9a3975397a7949574749370939031))).map Grid.toRows)
private def box10458_12_gram38_run0 : Option (Grid 12) := box10458_12_gram38_run0Rows.map Grid.ofRows
private theorem box10458_12_gram38_run0_eq : (box10458_12_gram37_left.bind (run row10458Orientation.signs 21 0x432032b542a55374a2b354a3b2a3a2533270b3a8a3945374704354a9a3975397a7949574749370939031)) = box10458_12_gram38_run0 := by decide +kernel

private theorem box10458_12_gram38_run : box10458_12_gram37_left.bind (run row10458Orientation.signs 21 0x432032b542a55374a2b354a3b2a3a2533270b3a8a3945374704354a9a3975397a7949574749370939031) = box10458_12_gram38_run0 :=
  box10458_12_gram38_run0_eq

def box10458_12_gram38 : Tree 12 := .close 21 0x432032b542a55374a2b354a3b2a3a2533270b3a8a3945374704354a9a3975397a7949574749370939031
private theorem box10458_12_gram38_checked : box10458_12_gram38.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box10458_12_gram38_run (by decide +kernel)

private def box10458_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram37_right.bind (run row10458Orientation.signs 3 0x907390439031))).map Grid.toRows)
private def box10458_12_gram39_run0 : Option (Grid 12) := box10458_12_gram39_run0Rows.map Grid.ofRows
private theorem box10458_12_gram39_run0_eq : (box10458_12_gram37_right.bind (run row10458Orientation.signs 3 0x907390439031)) = box10458_12_gram39_run0 := by decide +kernel

private theorem box10458_12_gram39_run : box10458_12_gram37_right.bind (run row10458Orientation.signs 3 0x907390439031) = box10458_12_gram39_run0 :=
  box10458_12_gram39_run0_eq

def box10458_12_gram39 : Tree 12 := .close 3 0x907390439031
private theorem box10458_12_gram39_checked : box10458_12_gram39.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box10458_12_gram39_run (by decide +kernel)

def box10458_12_gram37 : Tree 12 := .split 10 0xa741a3415480a198718398738743814380437043 3 9 (-97612575437205) box10458_12_gram38 box10458_12_gram39
private theorem box10458_12_gram37_checked : box10458_12_gram37.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram36_left = true :=
  Tree.checkToFrom_split_eq box10458_12_gram37_run box10458_12_gram37_left_eq box10458_12_gram37_right_eq box10458_12_gram38_checked box10458_12_gram39_checked

private def box10458_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram36_right.bind (run row10458Orientation.signs 27 0x82312130b0a6b18382733290b3a860a8a39790a4a043a741a341a098a397a197a741a041a19871839873907387438143804370434031))).map Grid.toRows)
private def box10458_12_gram40_run0 : Option (Grid 12) := box10458_12_gram40_run0Rows.map Grid.ofRows
private theorem box10458_12_gram40_run0_eq : (box10458_12_gram36_right.bind (run row10458Orientation.signs 27 0x82312130b0a6b18382733290b3a860a8a39790a4a043a741a341a098a397a197a741a041a19871839873907387438143804370434031)) = box10458_12_gram40_run0 := by decide +kernel

private theorem box10458_12_gram40_run : box10458_12_gram36_right.bind (run row10458Orientation.signs 27 0x82312130b0a6b18382733290b3a860a8a39790a4a043a741a341a098a397a197a741a041a19871839873907387438143804370434031) = box10458_12_gram40_run0 :=
  box10458_12_gram40_run0_eq

private def box10458_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram40_run0 0 0 3 9 (-97612575437205) false).map Grid.toRows)
private def box10458_12_gram40_left : Option (Grid 12) := box10458_12_gram40_leftRows.map Grid.ofRows
private theorem box10458_12_gram40_left_eq : splitChild? row10458Orientation.signs box10458_12_gram40_run0 0 0 3 9 (-97612575437205) false = box10458_12_gram40_left := by decide +kernel

private def box10458_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram40_run0 0 0 3 9 (-97612575437205) true).map Grid.toRows)
private def box10458_12_gram40_right : Option (Grid 12) := box10458_12_gram40_rightRows.map Grid.ofRows
private theorem box10458_12_gram40_right_eq : splitChild? row10458Orientation.signs box10458_12_gram40_run0 0 0 3 9 (-97612575437205) true = box10458_12_gram40_right := by decide +kernel

private def box10458_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram40_left.bind (run row10458Orientation.signs 19 0x8271213032909031927691a490a4b084b4a3b79376937183a143a04363bab3a863a8a3978793))).map Grid.toRows)
private def box10458_12_gram41_run0 : Option (Grid 12) := box10458_12_gram41_run0Rows.map Grid.ofRows
private theorem box10458_12_gram41_run0_eq : (box10458_12_gram40_left.bind (run row10458Orientation.signs 19 0x8271213032909031927691a490a4b084b4a3b79376937183a143a04363bab3a863a8a3978793)) = box10458_12_gram41_run0 := by decide +kernel

private theorem box10458_12_gram41_run : box10458_12_gram40_left.bind (run row10458Orientation.signs 19 0x8271213032909031927691a490a4b084b4a3b79376937183a143a04363bab3a863a8a3978793) = box10458_12_gram41_run0 :=
  box10458_12_gram41_run0_eq

private def box10458_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram41_run0 0 0 3 4 (94127280932786) false).map Grid.toRows)
private def box10458_12_gram41_left : Option (Grid 12) := box10458_12_gram41_leftRows.map Grid.ofRows
private theorem box10458_12_gram41_left_eq : splitChild? row10458Orientation.signs box10458_12_gram41_run0 0 0 3 4 (94127280932786) false = box10458_12_gram41_left := by decide +kernel

private def box10458_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram41_run0 0 0 3 4 (94127280932786) true).map Grid.toRows)
private def box10458_12_gram41_right : Option (Grid 12) := box10458_12_gram41_rightRows.map Grid.ofRows
private theorem box10458_12_gram41_right_eq : splitChild? row10458Orientation.signs box10458_12_gram41_run0 0 0 3 4 (94127280932786) true = box10458_12_gram41_right := by decide +kernel

private def box10458_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram41_left.bind (run row10458Orientation.signs 20 0x928682b6b27154a0827060a8b19890a4b9a371839873907387438143a043804370435043a3414031))).map Grid.toRows)
private def box10458_12_gram42_run0 : Option (Grid 12) := box10458_12_gram42_run0Rows.map Grid.ofRows
private theorem box10458_12_gram42_run0_eq : (box10458_12_gram41_left.bind (run row10458Orientation.signs 20 0x928682b6b27154a0827060a8b19890a4b9a371839873907387438143a043804370435043a3414031)) = box10458_12_gram42_run0 := by decide +kernel

private theorem box10458_12_gram42_run : box10458_12_gram41_left.bind (run row10458Orientation.signs 20 0x928682b6b27154a0827060a8b19890a4b9a371839873907387438143a043804370435043a3414031) = box10458_12_gram42_run0 :=
  box10458_12_gram42_run0_eq

private def box10458_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram42_run0 0 0 3 9 (-102690613905628) false).map Grid.toRows)
private def box10458_12_gram42_left : Option (Grid 12) := box10458_12_gram42_leftRows.map Grid.ofRows
private theorem box10458_12_gram42_left_eq : splitChild? row10458Orientation.signs box10458_12_gram42_run0 0 0 3 9 (-102690613905628) false = box10458_12_gram42_left := by decide +kernel

private def box10458_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram42_run0 0 0 3 9 (-102690613905628) true).map Grid.toRows)
private def box10458_12_gram42_right : Option (Grid 12) := box10458_12_gram42_rightRows.map Grid.ofRows
private theorem box10458_12_gram42_right_eq : splitChild? row10458Orientation.signs box10458_12_gram42_run0 0 0 3 9 (-102690613905628) true = box10458_12_gram42_right := by decide +kernel

private def box10458_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram42_left.bind (run row10458Orientation.signs 32 0x431040baa0b8ba75b793a793b062b480ba40a840b740b340b240a0b842b6b062b2714231b4a0b480b0a8b198b9a3b7937183a043b062b2712130b3a8b198a397b9a3b793879398733290))).map Grid.toRows)
private def box10458_12_gram43_run0 : Option (Grid 12) := box10458_12_gram43_run0Rows.map Grid.ofRows
private theorem box10458_12_gram43_run0_eq : (box10458_12_gram42_left.bind (run row10458Orientation.signs 32 0x431040baa0b8ba75b793a793b062b480ba40a840b740b340b240a0b842b6b062b2714231b4a0b480b0a8b198b9a3b7937183a043b062b2712130b3a8b198a397b9a3b793879398733290)) = box10458_12_gram43_run0 := by decide +kernel

private def box10458_12_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram43_run0.bind (run row10458Orientation.signs 5 0x431040baa0b8ba75b793))).map Grid.toRows)
private def box10458_12_gram43_run32 : Option (Grid 12) := box10458_12_gram43_run32Rows.map Grid.ofRows
private theorem box10458_12_gram43_run32_eq : (box10458_12_gram43_run0.bind (run row10458Orientation.signs 5 0x431040baa0b8ba75b793)) = box10458_12_gram43_run32 := by decide +kernel

private theorem box10458_12_gram43_run : box10458_12_gram42_left.bind (run row10458Orientation.signs 37 0x431040baa0b8ba75b793a793b062b480ba40a840b740b340b240a0b842b6b062b2714231b4a0b480b0a8b198b9a3b7937183a043b062b2712130b3a8b198a397b9a3b793879398733290) = box10458_12_gram43_run32 :=
  run_from_eq row10458Orientation.signs 32 5 0x431040baa0b8ba75b793a793b062b480ba40a840b740b340b240a0b842b6b062b2714231b4a0b480b0a8b198b9a3b7937183a043b062b2712130b3a8b198a397b9a3b793879398733290 box10458_12_gram43_run0_eq (box10458_12_gram43_run32_eq)

def box10458_12_gram43 : Tree 12 := .close 37 0x431040baa0b8ba75b793a793b062b480ba40a840b740b340b240a0b842b6b062b2714231b4a0b480b0a8b198b9a3b7937183a043b062b2712130b3a8b198a397b9a3b793879398733290
private theorem box10458_12_gram43_checked : box10458_12_gram43.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram42_left = true :=
  Tree.checkToFrom_close_eq box10458_12_gram43_run (by decide +kernel)

private def box10458_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram42_right.bind (run row10458Orientation.signs 14 0xa0b8b098a09490737043b052b27121305074b7937493709390313290))).map Grid.toRows)
private def box10458_12_gram44_run0 : Option (Grid 12) := box10458_12_gram44_run0Rows.map Grid.ofRows
private theorem box10458_12_gram44_run0_eq : (box10458_12_gram42_right.bind (run row10458Orientation.signs 14 0xa0b8b098a09490737043b052b27121305074b7937493709390313290)) = box10458_12_gram44_run0 := by decide +kernel

private theorem box10458_12_gram44_run : box10458_12_gram42_right.bind (run row10458Orientation.signs 14 0xa0b8b098a09490737043b052b27121305074b7937493709390313290) = box10458_12_gram44_run0 :=
  box10458_12_gram44_run0_eq

def box10458_12_gram44 : Tree 12 := .close 14 0xa0b8b098a09490737043b052b27121305074b7937493709390313290
private theorem box10458_12_gram44_checked : box10458_12_gram44.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram42_right = true :=
  Tree.checkToFrom_close_eq box10458_12_gram44_run (by decide +kernel)

def box10458_12_gram42 : Tree 12 := .split 20 0x928682b6b27154a0827060a8b19890a4b9a371839873907387438143a043804370435043a3414031 3 9 (-102690613905628) box10458_12_gram43 box10458_12_gram44
private theorem box10458_12_gram42_checked : box10458_12_gram42.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram41_left = true :=
  Tree.checkToFrom_split_eq box10458_12_gram42_run box10458_12_gram42_left_eq box10458_12_gram42_right_eq box10458_12_gram43_checked box10458_12_gram44_checked

private def box10458_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram41_right.bind (run row10458Orientation.signs 32 0xb0a4b062a042a2b042b0b4a0b2a042a0ba80b480a840a240a0b8b0a8b062b2714231a8402130a0b8b062b791b2713290a840b0a860a8b19891a490a4b9a3718398738743a1438143a0438043a3414031))).map Grid.toRows)
private def box10458_12_gram45_run0 : Option (Grid 12) := box10458_12_gram45_run0Rows.map Grid.ofRows
private theorem box10458_12_gram45_run0_eq : (box10458_12_gram41_right.bind (run row10458Orientation.signs 32 0xb0a4b062a042a2b042b0b4a0b2a042a0ba80b480a840a240a0b8b0a8b062b2714231a8402130a0b8b062b791b2713290a840b0a860a8b19891a490a4b9a3718398738743a1438143a0438043a3414031)) = box10458_12_gram45_run0 := by decide +kernel

private def box10458_12_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram45_run0.bind (run row10458Orientation.signs 8 0xb0a4b062a042a2b042b0b4a0b2a042a0))).map Grid.toRows)
private def box10458_12_gram45_run32 : Option (Grid 12) := box10458_12_gram45_run32Rows.map Grid.ofRows
private theorem box10458_12_gram45_run32_eq : (box10458_12_gram45_run0.bind (run row10458Orientation.signs 8 0xb0a4b062a042a2b042b0b4a0b2a042a0)) = box10458_12_gram45_run32 := by decide +kernel

private theorem box10458_12_gram45_run : box10458_12_gram41_right.bind (run row10458Orientation.signs 40 0xb0a4b062a042a2b042b0b4a0b2a042a0ba80b480a840a240a0b8b0a8b062b2714231a8402130a0b8b062b791b2713290a840b0a860a8b19891a490a4b9a3718398738743a1438143a0438043a3414031) = box10458_12_gram45_run32 :=
  run_from_eq row10458Orientation.signs 32 8 0xb0a4b062a042a2b042b0b4a0b2a042a0ba80b480a840a240a0b8b0a8b062b2714231a8402130a0b8b062b791b2713290a840b0a860a8b19891a490a4b9a3718398738743a1438143a0438043a3414031 box10458_12_gram45_run0_eq (box10458_12_gram45_run32_eq)

def box10458_12_gram45 : Tree 12 := .close 40 0xb0a4b062a042a2b042b0b4a0b2a042a0ba80b480a840a240a0b8b0a8b062b2714231a8402130a0b8b062b791b2713290a840b0a860a8b19891a490a4b9a3718398738743a1438143a0438043a3414031
private theorem box10458_12_gram45_checked : box10458_12_gram45.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram41_right = true :=
  Tree.checkToFrom_close_eq box10458_12_gram45_run (by decide +kernel)

def box10458_12_gram41 : Tree 12 := .split 19 0x8271213032909031927691a490a4b084b4a3b79376937183a143a04363bab3a863a8a3978793 3 4 (94127280932786) box10458_12_gram42 box10458_12_gram45
private theorem box10458_12_gram41_checked : box10458_12_gram41.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram40_left = true :=
  Tree.checkToFrom_split_eq box10458_12_gram41_run box10458_12_gram41_left_eq box10458_12_gram41_right_eq box10458_12_gram42_checked box10458_12_gram45_checked

private def box10458_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram40_right.bind (run row10458Orientation.signs 20 0xb062b2a3a24342312130329092733290b084b4a39273b07363903290b3a8a397b793709390739031))).map Grid.toRows)
private def box10458_12_gram46_run0 : Option (Grid 12) := box10458_12_gram46_run0Rows.map Grid.ofRows
private theorem box10458_12_gram46_run0_eq : (box10458_12_gram40_right.bind (run row10458Orientation.signs 20 0xb062b2a3a24342312130329092733290b084b4a39273b07363903290b3a8a397b793709390739031)) = box10458_12_gram46_run0 := by decide +kernel

private theorem box10458_12_gram46_run : box10458_12_gram40_right.bind (run row10458Orientation.signs 20 0xb062b2a3a24342312130329092733290b084b4a39273b07363903290b3a8a397b793709390739031) = box10458_12_gram46_run0 :=
  box10458_12_gram46_run0_eq

private def box10458_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram46_run0 0 0 3 4 (94127280932786) false).map Grid.toRows)
private def box10458_12_gram46_left : Option (Grid 12) := box10458_12_gram46_leftRows.map Grid.ofRows
private theorem box10458_12_gram46_left_eq : splitChild? row10458Orientation.signs box10458_12_gram46_run0 0 0 3 4 (94127280932786) false = box10458_12_gram46_left := by decide +kernel

private def box10458_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram46_run0 0 0 3 4 (94127280932786) true).map Grid.toRows)
private def box10458_12_gram46_right : Option (Grid 12) := box10458_12_gram46_rightRows.map Grid.ofRows
private theorem box10458_12_gram46_right_eq : splitChild? row10458Orientation.signs box10458_12_gram46_run0 0 0 3 4 (94127280932786) true = box10458_12_gram46_right := by decide +kernel

private def box10458_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram46_left.bind (run row10458Orientation.signs 3 0x907390437043))).map Grid.toRows)
private def box10458_12_gram47_run0 : Option (Grid 12) := box10458_12_gram47_run0Rows.map Grid.ofRows
private theorem box10458_12_gram47_run0_eq : (box10458_12_gram46_left.bind (run row10458Orientation.signs 3 0x907390437043)) = box10458_12_gram47_run0 := by decide +kernel

private theorem box10458_12_gram47_run : box10458_12_gram46_left.bind (run row10458Orientation.signs 3 0x907390437043) = box10458_12_gram47_run0 :=
  box10458_12_gram47_run0_eq

def box10458_12_gram47 : Tree 12 := .close 3 0x907390437043
private theorem box10458_12_gram47_checked : box10458_12_gram47.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram46_left = true :=
  Tree.checkToFrom_close_eq box10458_12_gram47_run (by decide +kernel)

private def box10458_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram46_right.bind (run row10458Orientation.signs 21 0xb480b420b0a842b6a0b4b084b062b4a0ba80b480a840a0b8b0a860a864a3b2a3a243a043804342314031))).map Grid.toRows)
private def box10458_12_gram48_run0 : Option (Grid 12) := box10458_12_gram48_run0Rows.map Grid.ofRows
private theorem box10458_12_gram48_run0_eq : (box10458_12_gram46_right.bind (run row10458Orientation.signs 21 0xb480b420b0a842b6a0b4b084b062b4a0ba80b480a840a0b8b0a860a864a3b2a3a243a043804342314031)) = box10458_12_gram48_run0 := by decide +kernel

private theorem box10458_12_gram48_run : box10458_12_gram46_right.bind (run row10458Orientation.signs 21 0xb480b420b0a842b6a0b4b084b062b4a0ba80b480a840a0b8b0a860a864a3b2a3a243a043804342314031) = box10458_12_gram48_run0 :=
  box10458_12_gram48_run0_eq

def box10458_12_gram48 : Tree 12 := .close 21 0xb480b420b0a842b6a0b4b084b062b4a0ba80b480a840a0b8b0a860a864a3b2a3a243a043804342314031
private theorem box10458_12_gram48_checked : box10458_12_gram48.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram46_right = true :=
  Tree.checkToFrom_close_eq box10458_12_gram48_run (by decide +kernel)

def box10458_12_gram46 : Tree 12 := .split 20 0xb062b2a3a24342312130329092733290b084b4a39273b07363903290b3a8a397b793709390739031 3 4 (94127280932786) box10458_12_gram47 box10458_12_gram48
private theorem box10458_12_gram46_checked : box10458_12_gram46.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram40_right = true :=
  Tree.checkToFrom_split_eq box10458_12_gram46_run box10458_12_gram46_left_eq box10458_12_gram46_right_eq box10458_12_gram47_checked box10458_12_gram48_checked

def box10458_12_gram40 : Tree 12 := .split 27 0x82312130b0a6b18382733290b3a860a8a39790a4a043a741a341a098a397a197a741a041a19871839873907387438143804370434031 3 9 (-97612575437205) box10458_12_gram41 box10458_12_gram46
private theorem box10458_12_gram40_checked : box10458_12_gram40.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram36_right = true :=
  Tree.checkToFrom_split_eq box10458_12_gram40_run box10458_12_gram40_left_eq box10458_12_gram40_right_eq box10458_12_gram41_checked box10458_12_gram46_checked

def box10458_12_gram36 : Tree 12 := .split 0 0x0 3 4 (88189266827792) box10458_12_gram37 box10458_12_gram40
private theorem box10458_12_gram36_checked : box10458_12_gram36.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box10458_12_gram36_run box10458_12_gram36_left_eq box10458_12_gram36_right_eq box10458_12_gram37_checked box10458_12_gram40_checked

def box10458_12_gram18 : Tree 12 := .split 5 0x87438740814370434031 3 9 (-107768652374050) box10458_12_gram19 box10458_12_gram36
private theorem box10458_12_gram18_checked : box10458_12_gram18.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box10458_12_gram18_run box10458_12_gram18_left_eq box10458_12_gram18_right_eq box10458_12_gram19_checked box10458_12_gram36_checked

def box10458_12_gram12 : Tree 12 := .split 2 0x21309083 3 4 (76313238617805) box10458_12_gram13 box10458_12_gram18
theorem box10458_12_gram12_checked : box10458_12_gram12.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box10458_12_gram12_run box10458_12_gram12_left_eq box10458_12_gram12_right_eq box10458_12_gram13_checked box10458_12_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
