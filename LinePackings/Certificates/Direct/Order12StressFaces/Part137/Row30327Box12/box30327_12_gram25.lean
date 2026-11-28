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
private theorem box30327_12_gram25_run : box30327_12_gram24_left.bind (run row30327Orientation.signs 0 0x0) = box30327_12_gram24_left :=
  run_from_zero row30327Orientation.signs 0 box30327_12_gram24_left

private def box30327_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram24_left 0 0 0 8 (163089952817594) false).map Grid.toRows)
private def box30327_12_gram25_left : Option (Grid 12) := box30327_12_gram25_leftRows.map Grid.ofRows
private theorem box30327_12_gram25_left_eq : splitChild? row30327Orientation.signs box30327_12_gram24_left 0 0 0 8 (163089952817594) false = box30327_12_gram25_left := by decide +kernel

private def box30327_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram24_left 0 0 0 8 (163089952817594) true).map Grid.toRows)
private def box30327_12_gram25_right : Option (Grid 12) := box30327_12_gram25_rightRows.map Grid.ofRows
private theorem box30327_12_gram25_right_eq : splitChild? row30327Orientation.signs box30327_12_gram24_left 0 0 0 8 (163089952817594) true = box30327_12_gram25_right := by decide +kernel

private theorem box30327_12_gram26_run : box30327_12_gram25_left.bind (run row30327Orientation.signs 0 0x0) = box30327_12_gram25_left :=
  run_from_zero row30327Orientation.signs 0 box30327_12_gram25_left

private def box30327_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram25_left 0 0 0 5 (140339654262071) false).map Grid.toRows)
private def box30327_12_gram26_left : Option (Grid 12) := box30327_12_gram26_leftRows.map Grid.ofRows
private theorem box30327_12_gram26_left_eq : splitChild? row30327Orientation.signs box30327_12_gram25_left 0 0 0 5 (140339654262071) false = box30327_12_gram26_left := by decide +kernel

private def box30327_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram25_left 0 0 0 5 (140339654262071) true).map Grid.toRows)
private def box30327_12_gram26_right : Option (Grid 12) := box30327_12_gram26_rightRows.map Grid.ofRows
private theorem box30327_12_gram26_right_eq : splitChild? row30327Orientation.signs box30327_12_gram25_left 0 0 0 5 (140339654262071) true = box30327_12_gram26_right := by decide +kernel

private def box30327_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram26_left.bind (run row30327Orientation.signs 9 0x80535380532032a880528250821032102150))).map Grid.toRows)
private def box30327_12_gram27_run0 : Option (Grid 12) := box30327_12_gram27_run0Rows.map Grid.ofRows
private theorem box30327_12_gram27_run0_eq : (box30327_12_gram26_left.bind (run row30327Orientation.signs 9 0x80535380532032a880528250821032102150)) = box30327_12_gram27_run0 := by decide +kernel

private theorem box30327_12_gram27_run : box30327_12_gram26_left.bind (run row30327Orientation.signs 9 0x80535380532032a880528250821032102150) = box30327_12_gram27_run0 :=
  box30327_12_gram27_run0_eq

def box30327_12_gram27 : Tree 12 := .close 9 0x80535380532032a880528250821032102150
private theorem box30327_12_gram27_checked : box30327_12_gram27.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box30327_12_gram27_run (by decide +kernel)

private def box30327_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram26_right.bind (run row30327Orientation.signs 23 0x40a6b28580526052a3b1821081b3a08331b0b052a2b582b5b28564a25482b2a882104210a1854051318081502150))).map Grid.toRows)
private def box30327_12_gram28_run0 : Option (Grid 12) := box30327_12_gram28_run0Rows.map Grid.ofRows
private theorem box30327_12_gram28_run0_eq : (box30327_12_gram26_right.bind (run row30327Orientation.signs 23 0x40a6b28580526052a3b1821081b3a08331b0b052a2b582b5b28564a25482b2a882104210a1854051318081502150)) = box30327_12_gram28_run0 := by decide +kernel

private theorem box30327_12_gram28_run : box30327_12_gram26_right.bind (run row30327Orientation.signs 23 0x40a6b28580526052a3b1821081b3a08331b0b052a2b582b5b28564a25482b2a882104210a1854051318081502150) = box30327_12_gram28_run0 :=
  box30327_12_gram28_run0_eq

private def box30327_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram28_run0 0 0 0 8 (141015804524748) false).map Grid.toRows)
private def box30327_12_gram28_left : Option (Grid 12) := box30327_12_gram28_leftRows.map Grid.ofRows
private theorem box30327_12_gram28_left_eq : splitChild? row30327Orientation.signs box30327_12_gram28_run0 0 0 0 8 (141015804524748) false = box30327_12_gram28_left := by decide +kernel

private def box30327_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram28_run0 0 0 0 8 (141015804524748) true).map Grid.toRows)
private def box30327_12_gram28_right : Option (Grid 12) := box30327_12_gram28_rightRows.map Grid.ofRows
private theorem box30327_12_gram28_right_eq : splitChild? row30327Orientation.signs box30327_12_gram28_run0 0 0 0 8 (141015804524748) true = box30327_12_gram28_right := by decide +kernel

private def box30327_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram28_left.bind (run row30327Orientation.signs 2 0x52808250))).map Grid.toRows)
private def box30327_12_gram29_run0 : Option (Grid 12) := box30327_12_gram29_run0Rows.map Grid.ofRows
private theorem box30327_12_gram29_run0_eq : (box30327_12_gram28_left.bind (run row30327Orientation.signs 2 0x52808250)) = box30327_12_gram29_run0 := by decide +kernel

private theorem box30327_12_gram29_run : box30327_12_gram28_left.bind (run row30327Orientation.signs 2 0x52808250) = box30327_12_gram29_run0 :=
  box30327_12_gram29_run0_eq

def box30327_12_gram29 : Tree 12 := .close 2 0x52808250
private theorem box30327_12_gram29_checked : box30327_12_gram29.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram28_left = true :=
  Tree.checkToFrom_close_eq box30327_12_gram29_run (by decide +kernel)

private def box30327_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram28_right.bind (run row30327Orientation.signs 32 0x70b670a6b076a0767694a08364a260a2a6b076b0b7a074a042a0a4b842a640a67496b485a485a38570b3a08364a260a25431a6b076b031b0b7a0b4a042a0a38053804380532053a832a842a640a64385b085a08570b3a08364a260a2b052a052a3b1543131b04380421042a640a6a2b5b285a185a08364a2a082b0528250815053104210))).map Grid.toRows)
private def box30327_12_gram30_run0 : Option (Grid 12) := box30327_12_gram30_run0Rows.map Grid.ofRows
private theorem box30327_12_gram30_run0_eq : (box30327_12_gram28_right.bind (run row30327Orientation.signs 32 0x70b670a6b076a0767694a08364a260a2a6b076b0b7a074a042a0a4b842a640a67496b485a485a38570b3a08364a260a25431a6b076b031b0b7a0b4a042a0a38053804380532053a832a842a640a64385b085a08570b3a08364a260a2b052a052a3b1543131b04380421042a640a6a2b5b285a185a08364a2a082b0528250815053104210)) = box30327_12_gram30_run0 := by decide +kernel

private def box30327_12_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram30_run0.bind (run row30327Orientation.signs 32 0x70b670a6b076a0767694a08364a260a2a6b076b0b7a074a042a0a4b842a640a67496b485a485a38570b3a08364a260a25431a6b076b031b0b7a0b4a042a0a38053804380))).map Grid.toRows)
private def box30327_12_gram30_run32 : Option (Grid 12) := box30327_12_gram30_run32Rows.map Grid.ofRows
private theorem box30327_12_gram30_run32_eq : (box30327_12_gram30_run0.bind (run row30327Orientation.signs 32 0x70b670a6b076a0767694a08364a260a2a6b076b0b7a074a042a0a4b842a640a67496b485a485a38570b3a08364a260a25431a6b076b031b0b7a0b4a042a0a38053804380)) = box30327_12_gram30_run32 := by decide +kernel

private def box30327_12_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram30_run32.bind (run row30327Orientation.signs 2 0x70b670a6))).map Grid.toRows)
private def box30327_12_gram30_run64 : Option (Grid 12) := box30327_12_gram30_run64Rows.map Grid.ofRows
private theorem box30327_12_gram30_run64_eq : (box30327_12_gram30_run32.bind (run row30327Orientation.signs 2 0x70b670a6)) = box30327_12_gram30_run64 := by decide +kernel

private theorem box30327_12_gram30_run : box30327_12_gram28_right.bind (run row30327Orientation.signs 66 0x70b670a6b076a0767694a08364a260a2a6b076b0b7a074a042a0a4b842a640a67496b485a485a38570b3a08364a260a25431a6b076b031b0b7a0b4a042a0a38053804380532053a832a842a640a64385b085a08570b3a08364a260a2b052a052a3b1543131b04380421042a640a6a2b5b285a185a08364a2a082b0528250815053104210) = box30327_12_gram30_run64 :=
  run_from_eq row30327Orientation.signs 32 34 0x70b670a6b076a0767694a08364a260a2a6b076b0b7a074a042a0a4b842a640a67496b485a485a38570b3a08364a260a25431a6b076b031b0b7a0b4a042a0a38053804380532053a832a842a640a64385b085a08570b3a08364a260a2b052a052a3b1543131b04380421042a640a6a2b5b285a185a08364a2a082b0528250815053104210 box30327_12_gram30_run0_eq (run_from_eq row30327Orientation.signs 32 2 0x70b670a6b076a0767694a08364a260a2a6b076b0b7a074a042a0a4b842a640a67496b485a485a38570b3a08364a260a25431a6b076b031b0b7a0b4a042a0a38053804380 box30327_12_gram30_run32_eq (box30327_12_gram30_run64_eq))

def box30327_12_gram30 : Tree 12 := .close 66 0x70b670a6b076a0767694a08364a260a2a6b076b0b7a074a042a0a4b842a640a67496b485a485a38570b3a08364a260a25431a6b076b031b0b7a0b4a042a0a38053804380532053a832a842a640a64385b085a08570b3a08364a260a2b052a052a3b1543131b04380421042a640a6a2b5b285a185a08364a2a082b0528250815053104210
private theorem box30327_12_gram30_checked : box30327_12_gram30.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box30327_12_gram30_run (by decide +kernel)

def box30327_12_gram28 : Tree 12 := .split 23 0x40a6b28580526052a3b1821081b3a08331b0b052a2b582b5b28564a25482b2a882104210a1854051318081502150 0 8 (141015804524748) box30327_12_gram29 box30327_12_gram30
private theorem box30327_12_gram28_checked : box30327_12_gram28.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram26_right = true :=
  Tree.checkToFrom_split_eq box30327_12_gram28_run box30327_12_gram28_left_eq box30327_12_gram28_right_eq box30327_12_gram29_checked box30327_12_gram30_checked

def box30327_12_gram26 : Tree 12 := .split 0 0x0 0 5 (140339654262071) box30327_12_gram27 box30327_12_gram28
private theorem box30327_12_gram26_checked : box30327_12_gram26.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box30327_12_gram26_run box30327_12_gram26_left_eq box30327_12_gram26_right_eq box30327_12_gram27_checked box30327_12_gram28_checked

private def box30327_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram25_right.bind (run row30327Orientation.signs 2 0x54a18130))).map Grid.toRows)
private def box30327_12_gram31_run0 : Option (Grid 12) := box30327_12_gram31_run0Rows.map Grid.ofRows
private theorem box30327_12_gram31_run0_eq : (box30327_12_gram25_right.bind (run row30327Orientation.signs 2 0x54a18130)) = box30327_12_gram31_run0 := by decide +kernel

private theorem box30327_12_gram31_run : box30327_12_gram25_right.bind (run row30327Orientation.signs 2 0x54a18130) = box30327_12_gram31_run0 :=
  box30327_12_gram31_run0_eq

private def box30327_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram31_run0 0 0 0 8 (185840251373117) false).map Grid.toRows)
private def box30327_12_gram31_left : Option (Grid 12) := box30327_12_gram31_leftRows.map Grid.ofRows
private theorem box30327_12_gram31_left_eq : splitChild? row30327Orientation.signs box30327_12_gram31_run0 0 0 0 8 (185840251373117) false = box30327_12_gram31_left := by decide +kernel

private def box30327_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram31_run0 0 0 0 8 (185840251373117) true).map Grid.toRows)
private def box30327_12_gram31_right : Option (Grid 12) := box30327_12_gram31_rightRows.map Grid.ofRows
private theorem box30327_12_gram31_right_eq : splitChild? row30327Orientation.signs box30327_12_gram31_run0 0 0 0 8 (185840251373117) true = box30327_12_gram31_right := by decide +kernel

private theorem box30327_12_gram32_run : box30327_12_gram31_left.bind (run row30327Orientation.signs 0 0x0) = box30327_12_gram31_left :=
  run_from_zero row30327Orientation.signs 0 box30327_12_gram31_left

private def box30327_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram31_left 0 0 0 5 (140339654262071) false).map Grid.toRows)
private def box30327_12_gram32_left : Option (Grid 12) := box30327_12_gram32_leftRows.map Grid.ofRows
private theorem box30327_12_gram32_left_eq : splitChild? row30327Orientation.signs box30327_12_gram31_left 0 0 0 5 (140339654262071) false = box30327_12_gram32_left := by decide +kernel

private def box30327_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram31_left 0 0 0 5 (140339654262071) true).map Grid.toRows)
private def box30327_12_gram32_right : Option (Grid 12) := box30327_12_gram32_rightRows.map Grid.ofRows
private theorem box30327_12_gram32_right_eq : splitChild? row30327Orientation.signs box30327_12_gram31_left 0 0 0 5 (140339654262071) true = box30327_12_gram32_right := by decide +kernel

private def box30327_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram32_left.bind (run row30327Orientation.signs 4 0x5310318081502150))).map Grid.toRows)
private def box30327_12_gram33_run0 : Option (Grid 12) := box30327_12_gram33_run0Rows.map Grid.ofRows
private theorem box30327_12_gram33_run0_eq : (box30327_12_gram32_left.bind (run row30327Orientation.signs 4 0x5310318081502150)) = box30327_12_gram33_run0 := by decide +kernel

private theorem box30327_12_gram33_run : box30327_12_gram32_left.bind (run row30327Orientation.signs 4 0x5310318081502150) = box30327_12_gram33_run0 :=
  box30327_12_gram33_run0_eq

private def box30327_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram33_run0 0 0 0 8 (174465102095355) false).map Grid.toRows)
private def box30327_12_gram33_left : Option (Grid 12) := box30327_12_gram33_leftRows.map Grid.ofRows
private theorem box30327_12_gram33_left_eq : splitChild? row30327Orientation.signs box30327_12_gram33_run0 0 0 0 8 (174465102095355) false = box30327_12_gram33_left := by decide +kernel

private def box30327_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram33_run0 0 0 0 8 (174465102095355) true).map Grid.toRows)
private def box30327_12_gram33_right : Option (Grid 12) := box30327_12_gram33_rightRows.map Grid.ofRows
private theorem box30327_12_gram33_right_eq : splitChild? row30327Orientation.signs box30327_12_gram33_run0 0 0 0 8 (174465102095355) true = box30327_12_gram33_right := by decide +kernel

private def box30327_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram33_left.bind (run row30327Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box30327_12_gram34_run0 : Option (Grid 12) := box30327_12_gram34_run0Rows.map Grid.ofRows
private theorem box30327_12_gram34_run0_eq : (box30327_12_gram33_left.bind (run row30327Orientation.signs 2 0x80535380)) = box30327_12_gram34_run0 := by decide +kernel

private theorem box30327_12_gram34_run : box30327_12_gram33_left.bind (run row30327Orientation.signs 2 0x80535380) = box30327_12_gram34_run0 :=
  box30327_12_gram34_run0_eq

def box30327_12_gram34 : Tree 12 := .close 2 0x80535380
private theorem box30327_12_gram34_checked : box30327_12_gram34.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box30327_12_gram34_run (by decide +kernel)

private def box30327_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram33_right.bind (run row30327Orientation.signs 32 0x769464a2a6b076b0b7a074a0421074a9a4b8b485a285b085a085408570b3b083a0835083b453b053405360a2a982b052605254315380825031502150b3a853a8a3854385a0835083a3b1b2a154315380438053108210a1854085318081508130))).map Grid.toRows)
private def box30327_12_gram35_run0 : Option (Grid 12) := box30327_12_gram35_run0Rows.map Grid.ofRows
private theorem box30327_12_gram35_run0_eq : (box30327_12_gram33_right.bind (run row30327Orientation.signs 32 0x769464a2a6b076b0b7a074a0421074a9a4b8b485a285b085a085408570b3b083a0835083b453b053405360a2a982b052605254315380825031502150b3a853a8a3854385a0835083a3b1b2a154315380438053108210a1854085318081508130)) = box30327_12_gram35_run0 := by decide +kernel

private def box30327_12_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram35_run0.bind (run row30327Orientation.signs 16 0x769464a2a6b076b0b7a074a0421074a9a4b8b485a285b085a085408570b3b083))).map Grid.toRows)
private def box30327_12_gram35_run32 : Option (Grid 12) := box30327_12_gram35_run32Rows.map Grid.ofRows
private theorem box30327_12_gram35_run32_eq : (box30327_12_gram35_run0.bind (run row30327Orientation.signs 16 0x769464a2a6b076b0b7a074a0421074a9a4b8b485a285b085a085408570b3b083)) = box30327_12_gram35_run32 := by decide +kernel

private theorem box30327_12_gram35_run : box30327_12_gram33_right.bind (run row30327Orientation.signs 48 0x769464a2a6b076b0b7a074a0421074a9a4b8b485a285b085a085408570b3b083a0835083b453b053405360a2a982b052605254315380825031502150b3a853a8a3854385a0835083a3b1b2a154315380438053108210a1854085318081508130) = box30327_12_gram35_run32 :=
  run_from_eq row30327Orientation.signs 32 16 0x769464a2a6b076b0b7a074a0421074a9a4b8b485a285b085a085408570b3b083a0835083b453b053405360a2a982b052605254315380825031502150b3a853a8a3854385a0835083a3b1b2a154315380438053108210a1854085318081508130 box30327_12_gram35_run0_eq (box30327_12_gram35_run32_eq)

def box30327_12_gram35 : Tree 12 := .close 48 0x769464a2a6b076b0b7a074a0421074a9a4b8b485a285b085a085408570b3b083a0835083b453b053405360a2a982b052605254315380825031502150b3a853a8a3854385a0835083a3b1b2a154315380438053108210a1854085318081508130
private theorem box30327_12_gram35_checked : box30327_12_gram35.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box30327_12_gram35_run (by decide +kernel)

def box30327_12_gram33 : Tree 12 := .split 4 0x5310318081502150 0 8 (174465102095355) box30327_12_gram34 box30327_12_gram35
private theorem box30327_12_gram33_checked : box30327_12_gram33.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram32_left = true :=
  Tree.checkToFrom_split_eq box30327_12_gram33_run box30327_12_gram33_left_eq box30327_12_gram33_right_eq box30327_12_gram34_checked box30327_12_gram35_checked

private def box30327_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram32_right.bind (run row30327Orientation.signs 7 0x438543805410531042a640854051))).map Grid.toRows)
private def box30327_12_gram36_run0 : Option (Grid 12) := box30327_12_gram36_run0Rows.map Grid.ofRows
private theorem box30327_12_gram36_run0_eq : (box30327_12_gram32_right.bind (run row30327Orientation.signs 7 0x438543805410531042a640854051)) = box30327_12_gram36_run0 := by decide +kernel

private theorem box30327_12_gram36_run : box30327_12_gram32_right.bind (run row30327Orientation.signs 7 0x438543805410531042a640854051) = box30327_12_gram36_run0 :=
  box30327_12_gram36_run0_eq

private def box30327_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram36_run0 0 0 0 5 (151714803539832) false).map Grid.toRows)
private def box30327_12_gram36_left : Option (Grid 12) := box30327_12_gram36_leftRows.map Grid.ofRows
private theorem box30327_12_gram36_left_eq : splitChild? row30327Orientation.signs box30327_12_gram36_run0 0 0 0 5 (151714803539832) false = box30327_12_gram36_left := by decide +kernel

private def box30327_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram36_run0 0 0 0 5 (151714803539832) true).map Grid.toRows)
private def box30327_12_gram36_right : Option (Grid 12) := box30327_12_gram36_rightRows.map Grid.ofRows
private theorem box30327_12_gram36_right_eq : splitChild? row30327Orientation.signs box30327_12_gram36_run0 0 0 0 5 (151714803539832) true = box30327_12_gram36_right := by decide +kernel

private def box30327_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram36_left.bind (run row30327Orientation.signs 32 0x74a9a052a94242a6a2b5a3854385b28582505340a4b8b485825470b3a083b431543131b064a2b052b2853120b3a8b2a8a3854385a25482544210a3b5215053405410))).map Grid.toRows)
private def box30327_12_gram37_run0 : Option (Grid 12) := box30327_12_gram37_run0Rows.map Grid.ofRows
private theorem box30327_12_gram37_run0_eq : (box30327_12_gram36_left.bind (run row30327Orientation.signs 32 0x74a9a052a94242a6a2b5a3854385b28582505340a4b8b485825470b3a083b431543131b064a2b052b2853120b3a8b2a8a3854385a25482544210a3b5215053405410)) = box30327_12_gram37_run0 := by decide +kernel

private def box30327_12_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram37_run0.bind (run row30327Orientation.signs 1 0x74a9))).map Grid.toRows)
private def box30327_12_gram37_run32 : Option (Grid 12) := box30327_12_gram37_run32Rows.map Grid.ofRows
private theorem box30327_12_gram37_run32_eq : (box30327_12_gram37_run0.bind (run row30327Orientation.signs 1 0x74a9)) = box30327_12_gram37_run32 := by decide +kernel

private theorem box30327_12_gram37_run : box30327_12_gram36_left.bind (run row30327Orientation.signs 33 0x74a9a052a94242a6a2b5a3854385b28582505340a4b8b485825470b3a083b431543131b064a2b052b2853120b3a8b2a8a3854385a25482544210a3b5215053405410) = box30327_12_gram37_run32 :=
  run_from_eq row30327Orientation.signs 32 1 0x74a9a052a94242a6a2b5a3854385b28582505340a4b8b485825470b3a083b431543131b064a2b052b2853120b3a8b2a8a3854385a25482544210a3b5215053405410 box30327_12_gram37_run0_eq (box30327_12_gram37_run32_eq)

private def box30327_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram37_run32 0 0 0 8 (174465102095355) false).map Grid.toRows)
private def box30327_12_gram37_left : Option (Grid 12) := box30327_12_gram37_leftRows.map Grid.ofRows
private theorem box30327_12_gram37_left_eq : splitChild? row30327Orientation.signs box30327_12_gram37_run32 0 0 0 8 (174465102095355) false = box30327_12_gram37_left := by decide +kernel

private def box30327_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram37_run32 0 0 0 8 (174465102095355) true).map Grid.toRows)
private def box30327_12_gram37_right : Option (Grid 12) := box30327_12_gram37_rightRows.map Grid.ofRows
private theorem box30327_12_gram37_right_eq : splitChild? row30327Orientation.signs box30327_12_gram37_run32 0 0 0 8 (174465102095355) true = box30327_12_gram37_right := by decide +kernel

private def box30327_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram37_left.bind (run row30327Orientation.signs 32 0xa076769470b3a08364a260a26052a6b076b065b0b7a074a0421074a9a4b8b3a842a6a2b5b485a385b285b085a085a974a08364a260a24052543174a0538043808250))).map Grid.toRows)
private def box30327_12_gram38_run0 : Option (Grid 12) := box30327_12_gram38_run0Rows.map Grid.ofRows
private theorem box30327_12_gram38_run0_eq : (box30327_12_gram37_left.bind (run row30327Orientation.signs 32 0xa076769470b3a08364a260a26052a6b076b065b0b7a074a0421074a9a4b8b3a842a6a2b5b485a385b285b085a085a974a08364a260a24052543174a0538043808250)) = box30327_12_gram38_run0 := by decide +kernel

private def box30327_12_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram38_run0.bind (run row30327Orientation.signs 1 0xa076))).map Grid.toRows)
private def box30327_12_gram38_run32 : Option (Grid 12) := box30327_12_gram38_run32Rows.map Grid.ofRows
private theorem box30327_12_gram38_run32_eq : (box30327_12_gram38_run0.bind (run row30327Orientation.signs 1 0xa076)) = box30327_12_gram38_run32 := by decide +kernel

private theorem box30327_12_gram38_run : box30327_12_gram37_left.bind (run row30327Orientation.signs 33 0xa076769470b3a08364a260a26052a6b076b065b0b7a074a0421074a9a4b8b3a842a6a2b5b485a385b285b085a085a974a08364a260a24052543174a0538043808250) = box30327_12_gram38_run32 :=
  run_from_eq row30327Orientation.signs 32 1 0xa076769470b3a08364a260a26052a6b076b065b0b7a074a0421074a9a4b8b3a842a6a2b5b485a385b285b085a085a974a08364a260a24052543174a0538043808250 box30327_12_gram38_run0_eq (box30327_12_gram38_run32_eq)

def box30327_12_gram38 : Tree 12 := .close 33 0xa076769470b3a08364a260a26052a6b076b065b0b7a074a0421074a9a4b8b3a842a6a2b5b485a385b285b085a085a974a08364a260a24052543174a0538043808250
private theorem box30327_12_gram38_checked : box30327_12_gram38.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box30327_12_gram38_run (by decide +kernel)

private def box30327_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram37_right.bind (run row30327Orientation.signs 29 0x64977496769464a2a6b076b0b7a074a0a4b8a2b5b485b28570b3a08360a2b052543182104210b385a385b285b085408553804380825081505340))).map Grid.toRows)
private def box30327_12_gram39_run0 : Option (Grid 12) := box30327_12_gram39_run0Rows.map Grid.ofRows
private theorem box30327_12_gram39_run0_eq : (box30327_12_gram37_right.bind (run row30327Orientation.signs 29 0x64977496769464a2a6b076b0b7a074a0a4b8a2b5b485b28570b3a08360a2b052543182104210b385a385b285b085408553804380825081505340)) = box30327_12_gram39_run0 := by decide +kernel

private theorem box30327_12_gram39_run : box30327_12_gram37_right.bind (run row30327Orientation.signs 29 0x64977496769464a2a6b076b0b7a074a0a4b8a2b5b485b28570b3a08360a2b052543182104210b385a385b285b085408553804380825081505340) = box30327_12_gram39_run0 :=
  box30327_12_gram39_run0_eq

def box30327_12_gram39 : Tree 12 := .close 29 0x64977496769464a2a6b076b0b7a074a0a4b8a2b5b485b28570b3a08360a2b052543182104210b385a385b285b085408553804380825081505340
private theorem box30327_12_gram39_checked : box30327_12_gram39.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box30327_12_gram39_run (by decide +kernel)

def box30327_12_gram37 : Tree 12 := .split 33 0x74a9a052a94242a6a2b5a3854385b28582505340a4b8b485825470b3a083b431543131b064a2b052b2853120b3a8b2a8a3854385a25482544210a3b5215053405410 0 8 (174465102095355) box30327_12_gram38 box30327_12_gram39
private theorem box30327_12_gram37_checked : box30327_12_gram37.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram36_left = true :=
  Tree.checkToFrom_split_eq box30327_12_gram37_run box30327_12_gram37_left_eq box30327_12_gram37_right_eq box30327_12_gram38_checked box30327_12_gram39_checked

private def box30327_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram36_right.bind (run row30327Orientation.signs 32 0xa642649742a67496769474a0a4b864977496b485769470b364a2543176b031b074a0534074a9b3a842a6a385a982b052a052a4b853a892b6a3b5a2b5b4854385b285b2a4825470b364a2b4a04380534054104210b485b085a0854085605240512150))).map Grid.toRows)
private def box30327_12_gram40_run0 : Option (Grid 12) := box30327_12_gram40_run0Rows.map Grid.ofRows
private theorem box30327_12_gram40_run0_eq : (box30327_12_gram36_right.bind (run row30327Orientation.signs 32 0xa642649742a67496769474a0a4b864977496b485769470b364a2543176b031b074a0534074a9b3a842a6a385a982b052a052a4b853a892b6a3b5a2b5b4854385b285b2a4825470b364a2b4a04380534054104210b485b085a0854085605240512150)) = box30327_12_gram40_run0 := by decide +kernel

private def box30327_12_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram40_run0.bind (run row30327Orientation.signs 17 0xa642649742a67496769474a0a4b864977496b485769470b364a2543176b031b074a0))).map Grid.toRows)
private def box30327_12_gram40_run32 : Option (Grid 12) := box30327_12_gram40_run32Rows.map Grid.ofRows
private theorem box30327_12_gram40_run32_eq : (box30327_12_gram40_run0.bind (run row30327Orientation.signs 17 0xa642649742a67496769474a0a4b864977496b485769470b364a2543176b031b074a0)) = box30327_12_gram40_run32 := by decide +kernel

private theorem box30327_12_gram40_run : box30327_12_gram36_right.bind (run row30327Orientation.signs 49 0xa642649742a67496769474a0a4b864977496b485769470b364a2543176b031b074a0534074a9b3a842a6a385a982b052a052a4b853a892b6a3b5a2b5b4854385b285b2a4825470b364a2b4a04380534054104210b485b085a0854085605240512150) = box30327_12_gram40_run32 :=
  run_from_eq row30327Orientation.signs 32 17 0xa642649742a67496769474a0a4b864977496b485769470b364a2543176b031b074a0534074a9b3a842a6a385a982b052a052a4b853a892b6a3b5a2b5b4854385b285b2a4825470b364a2b4a04380534054104210b485b085a0854085605240512150 box30327_12_gram40_run0_eq (box30327_12_gram40_run32_eq)

def box30327_12_gram40 : Tree 12 := .close 49 0xa642649742a67496769474a0a4b864977496b485769470b364a2543176b031b074a0534074a9b3a842a6a385a982b052a052a4b853a892b6a3b5a2b5b4854385b285b2a4825470b364a2b4a04380534054104210b485b085a0854085605240512150
private theorem box30327_12_gram40_checked : box30327_12_gram40.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box30327_12_gram40_run (by decide +kernel)

def box30327_12_gram36 : Tree 12 := .split 7 0x438543805410531042a640854051 0 5 (151714803539832) box30327_12_gram37 box30327_12_gram40
private theorem box30327_12_gram36_checked : box30327_12_gram36.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram32_right = true :=
  Tree.checkToFrom_split_eq box30327_12_gram36_run box30327_12_gram36_left_eq box30327_12_gram36_right_eq box30327_12_gram37_checked box30327_12_gram40_checked

def box30327_12_gram32 : Tree 12 := .split 0 0x0 0 5 (140339654262071) box30327_12_gram33 box30327_12_gram36
private theorem box30327_12_gram32_checked : box30327_12_gram32.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram31_left = true :=
  Tree.checkToFrom_split_eq box30327_12_gram32_run box30327_12_gram32_left_eq box30327_12_gram32_right_eq box30327_12_gram33_checked box30327_12_gram36_checked

private def box30327_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram31_right.bind (run row30327Orientation.signs 3 0xa18540858130))).map Grid.toRows)
private def box30327_12_gram41_run0 : Option (Grid 12) := box30327_12_gram41_run0Rows.map Grid.ofRows
private theorem box30327_12_gram41_run0_eq : (box30327_12_gram31_right.bind (run row30327Orientation.signs 3 0xa18540858130)) = box30327_12_gram41_run0 := by decide +kernel

private theorem box30327_12_gram41_run : box30327_12_gram31_right.bind (run row30327Orientation.signs 3 0xa18540858130) = box30327_12_gram41_run0 :=
  box30327_12_gram41_run0_eq

private def box30327_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram41_run0 0 0 0 5 (140339654262071) false).map Grid.toRows)
private def box30327_12_gram41_left : Option (Grid 12) := box30327_12_gram41_leftRows.map Grid.ofRows
private theorem box30327_12_gram41_left_eq : splitChild? row30327Orientation.signs box30327_12_gram41_run0 0 0 0 5 (140339654262071) false = box30327_12_gram41_left := by decide +kernel

private def box30327_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram41_run0 0 0 0 5 (140339654262071) true).map Grid.toRows)
private def box30327_12_gram41_right : Option (Grid 12) := box30327_12_gram41_rightRows.map Grid.ofRows
private theorem box30327_12_gram41_right_eq : splitChild? row30327Orientation.signs box30327_12_gram41_run0 0 0 0 5 (140339654262071) true = box30327_12_gram41_right := by decide +kernel

private def box30327_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram41_left.bind (run row30327Orientation.signs 3 0x321081502150))).map Grid.toRows)
private def box30327_12_gram42_run0 : Option (Grid 12) := box30327_12_gram42_run0Rows.map Grid.ofRows
private theorem box30327_12_gram42_run0_eq : (box30327_12_gram41_left.bind (run row30327Orientation.signs 3 0x321081502150)) = box30327_12_gram42_run0 := by decide +kernel

private theorem box30327_12_gram42_run : box30327_12_gram41_left.bind (run row30327Orientation.signs 3 0x321081502150) = box30327_12_gram42_run0 :=
  box30327_12_gram42_run0_eq

private def box30327_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram42_run0 0 0 0 8 (197215400650878) false).map Grid.toRows)
private def box30327_12_gram42_left : Option (Grid 12) := box30327_12_gram42_leftRows.map Grid.ofRows
private theorem box30327_12_gram42_left_eq : splitChild? row30327Orientation.signs box30327_12_gram42_run0 0 0 0 8 (197215400650878) false = box30327_12_gram42_left := by decide +kernel

private def box30327_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram42_run0 0 0 0 8 (197215400650878) true).map Grid.toRows)
private def box30327_12_gram42_right : Option (Grid 12) := box30327_12_gram42_rightRows.map Grid.ofRows
private theorem box30327_12_gram42_right_eq : splitChild? row30327Orientation.signs box30327_12_gram42_run0 0 0 0 8 (197215400650878) true = box30327_12_gram42_right := by decide +kernel

private def box30327_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram42_left.bind (run row30327Orientation.signs 12 0x3120a385328553a8a3b53251b43153104380318081508210))).map Grid.toRows)
private def box30327_12_gram43_run0 : Option (Grid 12) := box30327_12_gram43_run0Rows.map Grid.ofRows
private theorem box30327_12_gram43_run0_eq : (box30327_12_gram42_left.bind (run row30327Orientation.signs 12 0x3120a385328553a8a3b53251b43153104380318081508210)) = box30327_12_gram43_run0 := by decide +kernel

private theorem box30327_12_gram43_run : box30327_12_gram42_left.bind (run row30327Orientation.signs 12 0x3120a385328553a8a3b53251b43153104380318081508210) = box30327_12_gram43_run0 :=
  box30327_12_gram43_run0_eq

private def box30327_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram43_run0 0 0 0 5 (128964504984310) false).map Grid.toRows)
private def box30327_12_gram43_left : Option (Grid 12) := box30327_12_gram43_leftRows.map Grid.ofRows
private theorem box30327_12_gram43_left_eq : splitChild? row30327Orientation.signs box30327_12_gram43_run0 0 0 0 5 (128964504984310) false = box30327_12_gram43_left := by decide +kernel

private def box30327_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram43_run0 0 0 0 5 (128964504984310) true).map Grid.toRows)
private def box30327_12_gram43_right : Option (Grid 12) := box30327_12_gram43_rightRows.map Grid.ofRows
private theorem box30327_12_gram43_right_eq : splitChild? row30327Orientation.signs box30327_12_gram43_run0 0 0 0 5 (128964504984310) true = box30327_12_gram43_right := by decide +kernel

private def box30327_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram43_left.bind (run row30327Orientation.signs 2 0x83505310))).map Grid.toRows)
private def box30327_12_gram44_run0 : Option (Grid 12) := box30327_12_gram44_run0Rows.map Grid.ofRows
private theorem box30327_12_gram44_run0_eq : (box30327_12_gram43_left.bind (run row30327Orientation.signs 2 0x83505310)) = box30327_12_gram44_run0 := by decide +kernel

private theorem box30327_12_gram44_run : box30327_12_gram43_left.bind (run row30327Orientation.signs 2 0x83505310) = box30327_12_gram44_run0 :=
  box30327_12_gram44_run0_eq

def box30327_12_gram44 : Tree 12 := .close 2 0x83505310
private theorem box30327_12_gram44_checked : box30327_12_gram44.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram43_left = true :=
  Tree.checkToFrom_close_eq box30327_12_gram44_run (by decide +kernel)

private def box30327_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram43_right.bind (run row30327Orientation.signs 32 0xb076769464a260a2a6b076b0b7a074a0a4b864977496b4857694a05470b3a08364a260a2b0525431b7a076a074a074a9a4b8b3a8a2b5b485a3854385b2854285a05470b3a08360a2a982b0525431435082305320312042103210a4b8b3a8a2b5b485a3854385b285b0854085a083b2a140515431325021505320))).map Grid.toRows)
private def box30327_12_gram45_run0 : Option (Grid 12) := box30327_12_gram45_run0Rows.map Grid.ofRows
private theorem box30327_12_gram45_run0_eq : (box30327_12_gram43_right.bind (run row30327Orientation.signs 32 0xb076769464a260a2a6b076b0b7a074a0a4b864977496b4857694a05470b3a08364a260a2b0525431b7a076a074a074a9a4b8b3a8a2b5b485a3854385b2854285a05470b3a08360a2a982b0525431435082305320312042103210a4b8b3a8a2b5b485a3854385b285b0854085a083b2a140515431325021505320)) = box30327_12_gram45_run0 := by decide +kernel

private def box30327_12_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram45_run0.bind (run row30327Orientation.signs 29 0xb076769464a260a2a6b076b0b7a074a0a4b864977496b4857694a05470b3a08364a260a2b0525431b7a076a074a074a9a4b8b3a8a2b5b485a385))).map Grid.toRows)
private def box30327_12_gram45_run32 : Option (Grid 12) := box30327_12_gram45_run32Rows.map Grid.ofRows
private theorem box30327_12_gram45_run32_eq : (box30327_12_gram45_run0.bind (run row30327Orientation.signs 29 0xb076769464a260a2a6b076b0b7a074a0a4b864977496b4857694a05470b3a08364a260a2b0525431b7a076a074a074a9a4b8b3a8a2b5b485a385)) = box30327_12_gram45_run32 := by decide +kernel

private theorem box30327_12_gram45_run : box30327_12_gram43_right.bind (run row30327Orientation.signs 61 0xb076769464a260a2a6b076b0b7a074a0a4b864977496b4857694a05470b3a08364a260a2b0525431b7a076a074a074a9a4b8b3a8a2b5b485a3854385b2854285a05470b3a08360a2a982b0525431435082305320312042103210a4b8b3a8a2b5b485a3854385b285b0854085a083b2a140515431325021505320) = box30327_12_gram45_run32 :=
  run_from_eq row30327Orientation.signs 32 29 0xb076769464a260a2a6b076b0b7a074a0a4b864977496b4857694a05470b3a08364a260a2b0525431b7a076a074a074a9a4b8b3a8a2b5b485a3854385b2854285a05470b3a08360a2a982b0525431435082305320312042103210a4b8b3a8a2b5b485a3854385b285b0854085a083b2a140515431325021505320 box30327_12_gram45_run0_eq (box30327_12_gram45_run32_eq)

def box30327_12_gram45 : Tree 12 := .close 61 0xb076769464a260a2a6b076b0b7a074a0a4b864977496b4857694a05470b3a08364a260a2b0525431b7a076a074a074a9a4b8b3a8a2b5b485a3854385b2854285a05470b3a08360a2a982b0525431435082305320312042103210a4b8b3a8a2b5b485a3854385b285b0854085a083b2a140515431325021505320
private theorem box30327_12_gram45_checked : box30327_12_gram45.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram43_right = true :=
  Tree.checkToFrom_close_eq box30327_12_gram45_run (by decide +kernel)

def box30327_12_gram43 : Tree 12 := .split 12 0x3120a385328553a8a3b53251b43153104380318081508210 0 5 (128964504984310) box30327_12_gram44 box30327_12_gram45
private theorem box30327_12_gram43_checked : box30327_12_gram43.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram42_left = true :=
  Tree.checkToFrom_split_eq box30327_12_gram43_run box30327_12_gram43_left_eq box30327_12_gram43_right_eq box30327_12_gram44_checked box30327_12_gram45_checked

private def box30327_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram42_right.bind (run row30327Orientation.signs 32 0x74a9b7a0a4b8b4854385a974543174a074a9a4b8b485438570b3a08360525431b3a8a385438565a2a982b05254315310a2b5b2858230312032503285b2a132515310821053a8b0854085a3b1b4314380318081508130))).map Grid.toRows)
private def box30327_12_gram46_run0 : Option (Grid 12) := box30327_12_gram46_run0Rows.map Grid.ofRows
private theorem box30327_12_gram46_run0_eq : (box30327_12_gram42_right.bind (run row30327Orientation.signs 32 0x74a9b7a0a4b8b4854385a974543174a074a9a4b8b485438570b3a08360525431b3a8a385438565a2a982b05254315310a2b5b2858230312032503285b2a132515310821053a8b0854085a3b1b4314380318081508130)) = box30327_12_gram46_run0 := by decide +kernel

private def box30327_12_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram46_run0.bind (run row30327Orientation.signs 11 0x74a9b7a0a4b8b4854385a974543174a074a9a4b8b485))).map Grid.toRows)
private def box30327_12_gram46_run32 : Option (Grid 12) := box30327_12_gram46_run32Rows.map Grid.ofRows
private theorem box30327_12_gram46_run32_eq : (box30327_12_gram46_run0.bind (run row30327Orientation.signs 11 0x74a9b7a0a4b8b4854385a974543174a074a9a4b8b485)) = box30327_12_gram46_run32 := by decide +kernel

private theorem box30327_12_gram46_run : box30327_12_gram42_right.bind (run row30327Orientation.signs 43 0x74a9b7a0a4b8b4854385a974543174a074a9a4b8b485438570b3a08360525431b3a8a385438565a2a982b05254315310a2b5b2858230312032503285b2a132515310821053a8b0854085a3b1b4314380318081508130) = box30327_12_gram46_run32 :=
  run_from_eq row30327Orientation.signs 32 11 0x74a9b7a0a4b8b4854385a974543174a074a9a4b8b485438570b3a08360525431b3a8a385438565a2a982b05254315310a2b5b2858230312032503285b2a132515310821053a8b0854085a3b1b4314380318081508130 box30327_12_gram46_run0_eq (box30327_12_gram46_run32_eq)

private def box30327_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram46_run32 0 0 0 5 (128964504984310) false).map Grid.toRows)
private def box30327_12_gram46_left : Option (Grid 12) := box30327_12_gram46_leftRows.map Grid.ofRows
private theorem box30327_12_gram46_left_eq : splitChild? row30327Orientation.signs box30327_12_gram46_run32 0 0 0 5 (128964504984310) false = box30327_12_gram46_left := by decide +kernel

private def box30327_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram46_run32 0 0 0 5 (128964504984310) true).map Grid.toRows)
private def box30327_12_gram46_right : Option (Grid 12) := box30327_12_gram46_rightRows.map Grid.ofRows
private theorem box30327_12_gram46_right_eq : splitChild? row30327Orientation.signs box30327_12_gram46_run32 0 0 0 5 (128964504984310) true = box30327_12_gram46_right := by decide +kernel

private def box30327_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram46_left.bind (run row30327Orientation.signs 32 0xa964a97364a2a462a64293414210a4b893a791a764977496a2b574a5b485a3854385b2854285a185769475b374b371b3b153405364a2543176b0b7a082307130532031204210321074a9a4b8b3a8b485a3854385b085a974a05470b34053b0525431325021505310))).map Grid.toRows)
private def box30327_12_gram47_run0 : Option (Grid 12) := box30327_12_gram47_run0Rows.map Grid.ofRows
private theorem box30327_12_gram47_run0_eq : (box30327_12_gram46_left.bind (run row30327Orientation.signs 32 0xa964a97364a2a462a64293414210a4b893a791a764977496a2b574a5b485a3854385b2854285a185769475b374b371b3b153405364a2543176b0b7a082307130532031204210321074a9a4b8b3a8b485a3854385b085a974a05470b34053b0525431325021505310)) = box30327_12_gram47_run0 := by decide +kernel

private def box30327_12_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram47_run0.bind (run row30327Orientation.signs 20 0xa964a97364a2a462a64293414210a4b893a791a764977496a2b574a5b485a3854385b2854285a185))).map Grid.toRows)
private def box30327_12_gram47_run32 : Option (Grid 12) := box30327_12_gram47_run32Rows.map Grid.ofRows
private theorem box30327_12_gram47_run32_eq : (box30327_12_gram47_run0.bind (run row30327Orientation.signs 20 0xa964a97364a2a462a64293414210a4b893a791a764977496a2b574a5b485a3854385b2854285a185)) = box30327_12_gram47_run32 := by decide +kernel

private theorem box30327_12_gram47_run : box30327_12_gram46_left.bind (run row30327Orientation.signs 52 0xa964a97364a2a462a64293414210a4b893a791a764977496a2b574a5b485a3854385b2854285a185769475b374b371b3b153405364a2543176b0b7a082307130532031204210321074a9a4b8b3a8b485a3854385b085a974a05470b34053b0525431325021505310) = box30327_12_gram47_run32 :=
  run_from_eq row30327Orientation.signs 32 20 0xa964a97364a2a462a64293414210a4b893a791a764977496a2b574a5b485a3854385b2854285a185769475b374b371b3b153405364a2543176b0b7a082307130532031204210321074a9a4b8b3a8b485a3854385b085a974a05470b34053b0525431325021505310 box30327_12_gram47_run0_eq (box30327_12_gram47_run32_eq)

def box30327_12_gram47 : Tree 12 := .close 52 0xa964a97364a2a462a64293414210a4b893a791a764977496a2b574a5b485a3854385b2854285a185769475b374b371b3b153405364a2543176b0b7a082307130532031204210321074a9a4b8b3a8b485a3854385b085a974a05470b34053b0525431325021505310
private theorem box30327_12_gram47_checked : box30327_12_gram47.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram46_left = true :=
  Tree.checkToFrom_close_eq box30327_12_gram47_run (by decide +kernel)

private def box30327_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram46_right.bind (run row30327Orientation.signs 25 0x74b67496b485769464a25431a6b076b0b7a074a0438031204210321074a9b085a0854085a084a974b0526052405132502150))).map Grid.toRows)
private def box30327_12_gram48_run0 : Option (Grid 12) := box30327_12_gram48_run0Rows.map Grid.ofRows
private theorem box30327_12_gram48_run0_eq : (box30327_12_gram46_right.bind (run row30327Orientation.signs 25 0x74b67496b485769464a25431a6b076b0b7a074a0438031204210321074a9b085a0854085a084a974b0526052405132502150)) = box30327_12_gram48_run0 := by decide +kernel

private theorem box30327_12_gram48_run : box30327_12_gram46_right.bind (run row30327Orientation.signs 25 0x74b67496b485769464a25431a6b076b0b7a074a0438031204210321074a9b085a0854085a084a974b0526052405132502150) = box30327_12_gram48_run0 :=
  box30327_12_gram48_run0_eq

def box30327_12_gram48 : Tree 12 := .close 25 0x74b67496b485769464a25431a6b076b0b7a074a0438031204210321074a9b085a0854085a084a974b0526052405132502150
private theorem box30327_12_gram48_checked : box30327_12_gram48.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram46_right = true :=
  Tree.checkToFrom_close_eq box30327_12_gram48_run (by decide +kernel)

def box30327_12_gram46 : Tree 12 := .split 43 0x74a9b7a0a4b8b4854385a974543174a074a9a4b8b485438570b3a08360525431b3a8a385438565a2a982b05254315310a2b5b2858230312032503285b2a132515310821053a8b0854085a3b1b4314380318081508130 0 5 (128964504984310) box30327_12_gram47 box30327_12_gram48
private theorem box30327_12_gram46_checked : box30327_12_gram46.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram42_right = true :=
  Tree.checkToFrom_split_eq box30327_12_gram46_run box30327_12_gram46_left_eq box30327_12_gram46_right_eq box30327_12_gram47_checked box30327_12_gram48_checked

def box30327_12_gram42 : Tree 12 := .split 3 0x321081502150 0 8 (197215400650878) box30327_12_gram43 box30327_12_gram46
private theorem box30327_12_gram42_checked : box30327_12_gram42.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram41_left = true :=
  Tree.checkToFrom_split_eq box30327_12_gram42_run box30327_12_gram42_left_eq box30327_12_gram42_right_eq box30327_12_gram43_checked box30327_12_gram46_checked

private def box30327_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram41_right.bind (run row30327Orientation.signs 29 0x64977496769464a276b0b7a074a074a942a6a08470b3b0526052a4b8a2b5b485b2858254b430541082104210b085a0854085b2a1405181502150))).map Grid.toRows)
private def box30327_12_gram49_run0 : Option (Grid 12) := box30327_12_gram49_run0Rows.map Grid.ofRows
private theorem box30327_12_gram49_run0_eq : (box30327_12_gram41_right.bind (run row30327Orientation.signs 29 0x64977496769464a276b0b7a074a074a942a6a08470b3b0526052a4b8a2b5b485b2858254b430541082104210b085a0854085b2a1405181502150)) = box30327_12_gram49_run0 := by decide +kernel

private theorem box30327_12_gram49_run : box30327_12_gram41_right.bind (run row30327Orientation.signs 29 0x64977496769464a276b0b7a074a074a942a6a08470b3b0526052a4b8a2b5b485b2858254b430541082104210b085a0854085b2a1405181502150) = box30327_12_gram49_run0 :=
  box30327_12_gram49_run0_eq

def box30327_12_gram49 : Tree 12 := .close 29 0x64977496769464a276b0b7a074a074a942a6a08470b3b0526052a4b8a2b5b485b2858254b430541082104210b085a0854085b2a1405181502150
private theorem box30327_12_gram49_checked : box30327_12_gram49.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram41_right = true :=
  Tree.checkToFrom_close_eq box30327_12_gram49_run (by decide +kernel)

def box30327_12_gram41 : Tree 12 := .split 3 0xa18540858130 0 5 (140339654262071) box30327_12_gram42 box30327_12_gram49
private theorem box30327_12_gram41_checked : box30327_12_gram41.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram31_right = true :=
  Tree.checkToFrom_split_eq box30327_12_gram41_run box30327_12_gram41_left_eq box30327_12_gram41_right_eq box30327_12_gram42_checked box30327_12_gram49_checked

def box30327_12_gram31 : Tree 12 := .split 2 0x54a18130 0 8 (185840251373117) box30327_12_gram32 box30327_12_gram41
private theorem box30327_12_gram31_checked : box30327_12_gram31.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram25_right = true :=
  Tree.checkToFrom_split_eq box30327_12_gram31_run box30327_12_gram31_left_eq box30327_12_gram31_right_eq box30327_12_gram32_checked box30327_12_gram41_checked

def box30327_12_gram25 : Tree 12 := .split 0 0x0 0 8 (163089952817594) box30327_12_gram26 box30327_12_gram31
theorem box30327_12_gram25_checked : box30327_12_gram25.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box30327_12_gram25_run box30327_12_gram25_left_eq box30327_12_gram25_right_eq box30327_12_gram26_checked box30327_12_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
