module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box13.Bounds

/-! # Gram checks for row 30327 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30327_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram0_left.bind (run row30327Orientation.signs 2 0x61522150))).map Grid.toRows)
private def box30327_13_gram1_run0 : Option (Grid 12) := box30327_13_gram1_run0Rows.map Grid.ofRows
private theorem box30327_13_gram1_run0_eq : (box30327_13_gram0_left.bind (run row30327Orientation.signs 2 0x61522150)) = box30327_13_gram1_run0 := by decide +kernel

private theorem box30327_13_gram1_run : box30327_13_gram0_left.bind (run row30327Orientation.signs 2 0x61522150) = box30327_13_gram1_run0 :=
  box30327_13_gram1_run0_eq

private def box30327_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram1_run0 0 0 0 8 (118321138968950) false).map Grid.toRows)
private def box30327_13_gram1_left : Option (Grid 12) := box30327_13_gram1_leftRows.map Grid.ofRows
private theorem box30327_13_gram1_left_eq : splitChild? row30327Orientation.signs box30327_13_gram1_run0 0 0 0 8 (118321138968950) false = box30327_13_gram1_left := by decide +kernel

private def box30327_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram1_run0 0 0 0 8 (118321138968950) true).map Grid.toRows)
private def box30327_13_gram1_right : Option (Grid 12) := box30327_13_gram1_rightRows.map Grid.ofRows
private theorem box30327_13_gram1_right_eq : splitChild? row30327Orientation.signs box30327_13_gram1_run0 0 0 0 8 (118321138968950) true = box30327_13_gram1_right := by decide +kernel

private theorem box30327_13_gram2_run : box30327_13_gram1_left.bind (run row30327Orientation.signs 0 0x0) = box30327_13_gram1_left :=
  run_from_zero row30327Orientation.signs 0 box30327_13_gram1_left

private def box30327_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram1_left 0 0 0 8 (73001715535639) false).map Grid.toRows)
private def box30327_13_gram2_left : Option (Grid 12) := box30327_13_gram2_leftRows.map Grid.ofRows
private theorem box30327_13_gram2_left_eq : splitChild? row30327Orientation.signs box30327_13_gram1_left 0 0 0 8 (73001715535639) false = box30327_13_gram2_left := by decide +kernel

private def box30327_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram1_left 0 0 0 8 (73001715535639) true).map Grid.toRows)
private def box30327_13_gram2_right : Option (Grid 12) := box30327_13_gram2_rightRows.map Grid.ofRows
private theorem box30327_13_gram2_right_eq : splitChild? row30327Orientation.signs box30327_13_gram1_left 0 0 0 8 (73001715535639) true = box30327_13_gram2_right := by decide +kernel

private def box30327_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram2_left.bind (run row30327Orientation.signs 3 0x805181208210))).map Grid.toRows)
private def box30327_13_gram3_run0 : Option (Grid 12) := box30327_13_gram3_run0Rows.map Grid.ofRows
private theorem box30327_13_gram3_run0_eq : (box30327_13_gram2_left.bind (run row30327Orientation.signs 3 0x805181208210)) = box30327_13_gram3_run0 := by decide +kernel

private theorem box30327_13_gram3_run : box30327_13_gram2_left.bind (run row30327Orientation.signs 3 0x805181208210) = box30327_13_gram3_run0 :=
  box30327_13_gram3_run0_eq

def box30327_13_gram3 : Tree 12 := .close 3 0x805181208210
private theorem box30327_13_gram3_checked : box30327_13_gram3.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box30327_13_gram3_run (by decide +kernel)

private def box30327_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram2_right.bind (run row30327Orientation.signs 7 0x8530532032105082318081208210))).map Grid.toRows)
private def box30327_13_gram4_run0 : Option (Grid 12) := box30327_13_gram4_run0Rows.map Grid.ofRows
private theorem box30327_13_gram4_run0_eq : (box30327_13_gram2_right.bind (run row30327Orientation.signs 7 0x8530532032105082318081208210)) = box30327_13_gram4_run0 := by decide +kernel

private theorem box30327_13_gram4_run : box30327_13_gram2_right.bind (run row30327Orientation.signs 7 0x8530532032105082318081208210) = box30327_13_gram4_run0 :=
  box30327_13_gram4_run0_eq

def box30327_13_gram4 : Tree 12 := .close 7 0x8530532032105082318081208210
private theorem box30327_13_gram4_checked : box30327_13_gram4.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram2_right = true :=
  Tree.checkToFrom_close_eq box30327_13_gram4_run (by decide +kernel)

def box30327_13_gram2 : Tree 12 := .split 0 0x0 0 8 (73001715535639) box30327_13_gram3 box30327_13_gram4
private theorem box30327_13_gram2_checked : box30327_13_gram2.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box30327_13_gram2_run box30327_13_gram2_left_eq box30327_13_gram2_right_eq box30327_13_gram3_checked box30327_13_gram4_checked

private theorem box30327_13_gram5_run : box30327_13_gram1_right.bind (run row30327Orientation.signs 0 0x0) = box30327_13_gram1_right :=
  run_from_zero row30327Orientation.signs 0 box30327_13_gram1_right

private def box30327_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram1_right 0 0 0 8 (163640562402261) false).map Grid.toRows)
private def box30327_13_gram5_left : Option (Grid 12) := box30327_13_gram5_leftRows.map Grid.ofRows
private theorem box30327_13_gram5_left_eq : splitChild? row30327Orientation.signs box30327_13_gram1_right 0 0 0 8 (163640562402261) false = box30327_13_gram5_left := by decide +kernel

private def box30327_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram1_right 0 0 0 8 (163640562402261) true).map Grid.toRows)
private def box30327_13_gram5_right : Option (Grid 12) := box30327_13_gram5_rightRows.map Grid.ofRows
private theorem box30327_13_gram5_right_eq : splitChild? row30327Orientation.signs box30327_13_gram1_right 0 0 0 8 (163640562402261) true = box30327_13_gram5_right := by decide +kernel

private def box30327_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram5_left.bind (run row30327Orientation.signs 12 0x308550838053531031b0b052b28550835310b2a831808210))).map Grid.toRows)
private def box30327_13_gram6_run0 : Option (Grid 12) := box30327_13_gram6_run0Rows.map Grid.ofRows
private theorem box30327_13_gram6_run0_eq : (box30327_13_gram5_left.bind (run row30327Orientation.signs 12 0x308550838053531031b0b052b28550835310b2a831808210)) = box30327_13_gram6_run0 := by decide +kernel

private theorem box30327_13_gram6_run : box30327_13_gram5_left.bind (run row30327Orientation.signs 12 0x308550838053531031b0b052b28550835310b2a831808210) = box30327_13_gram6_run0 :=
  box30327_13_gram6_run0_eq

def box30327_13_gram6 : Tree 12 := .close 12 0x308550838053531031b0b052b28550835310b2a831808210
private theorem box30327_13_gram6_checked : box30327_13_gram6.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box30327_13_gram6_run (by decide +kernel)

private def box30327_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram5_right.bind (run row30327Orientation.signs 2 0x31808130))).map Grid.toRows)
private def box30327_13_gram7_run0 : Option (Grid 12) := box30327_13_gram7_run0Rows.map Grid.ofRows
private theorem box30327_13_gram7_run0_eq : (box30327_13_gram5_right.bind (run row30327Orientation.signs 2 0x31808130)) = box30327_13_gram7_run0 := by decide +kernel

private theorem box30327_13_gram7_run : box30327_13_gram5_right.bind (run row30327Orientation.signs 2 0x31808130) = box30327_13_gram7_run0 :=
  box30327_13_gram7_run0_eq

private def box30327_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram7_run0 0 0 0 5 (73001715535639) false).map Grid.toRows)
private def box30327_13_gram7_left : Option (Grid 12) := box30327_13_gram7_leftRows.map Grid.ofRows
private theorem box30327_13_gram7_left_eq : splitChild? row30327Orientation.signs box30327_13_gram7_run0 0 0 0 5 (73001715535639) false = box30327_13_gram7_left := by decide +kernel

private def box30327_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram7_run0 0 0 0 5 (73001715535639) true).map Grid.toRows)
private def box30327_13_gram7_right : Option (Grid 12) := box30327_13_gram7_rightRows.map Grid.ofRows
private theorem box30327_13_gram7_right_eq : splitChild? row30327Orientation.signs box30327_13_gram7_run0 0 0 0 5 (73001715535639) true = box30327_13_gram7_right := by decide +kernel

private def box30327_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram7_left.bind (run row30327Orientation.signs 14 0x50323251502153803180815021508130532032108053502121505310))).map Grid.toRows)
private def box30327_13_gram8_run0 : Option (Grid 12) := box30327_13_gram8_run0Rows.map Grid.ofRows
private theorem box30327_13_gram8_run0_eq : (box30327_13_gram7_left.bind (run row30327Orientation.signs 14 0x50323251502153803180815021508130532032108053502121505310)) = box30327_13_gram8_run0 := by decide +kernel

private theorem box30327_13_gram8_run : box30327_13_gram7_left.bind (run row30327Orientation.signs 14 0x50323251502153803180815021508130532032108053502121505310) = box30327_13_gram8_run0 :=
  box30327_13_gram8_run0_eq

def box30327_13_gram8 : Tree 12 := .close 14 0x50323251502153803180815021508130532032108053502121505310
private theorem box30327_13_gram8_checked : box30327_13_gram8.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box30327_13_gram8_run (by decide +kernel)

private theorem box30327_13_gram9_run : box30327_13_gram7_right.bind (run row30327Orientation.signs 0 0x0) = box30327_13_gram7_right :=
  run_from_zero row30327Orientation.signs 0 box30327_13_gram7_right

private def box30327_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram7_right 0 0 0 8 (186300274118917) false).map Grid.toRows)
private def box30327_13_gram9_left : Option (Grid 12) := box30327_13_gram9_leftRows.map Grid.ofRows
private theorem box30327_13_gram9_left_eq : splitChild? row30327Orientation.signs box30327_13_gram7_right 0 0 0 8 (186300274118917) false = box30327_13_gram9_left := by decide +kernel

private def box30327_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram7_right 0 0 0 8 (186300274118917) true).map Grid.toRows)
private def box30327_13_gram9_right : Option (Grid 12) := box30327_13_gram9_rightRows.map Grid.ofRows
private theorem box30327_13_gram9_right_eq : splitChild? row30327Orientation.signs box30327_13_gram7_right 0 0 0 8 (186300274118917) true = box30327_13_gram9_right := by decide +kernel

private def box30327_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram9_left.bind (run row30327Orientation.signs 2 0x53103180))).map Grid.toRows)
private def box30327_13_gram10_run0 : Option (Grid 12) := box30327_13_gram10_run0Rows.map Grid.ofRows
private theorem box30327_13_gram10_run0_eq : (box30327_13_gram9_left.bind (run row30327Orientation.signs 2 0x53103180)) = box30327_13_gram10_run0 := by decide +kernel

private theorem box30327_13_gram10_run : box30327_13_gram9_left.bind (run row30327Orientation.signs 2 0x53103180) = box30327_13_gram10_run0 :=
  box30327_13_gram10_run0_eq

private def box30327_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram10_run0 0 0 0 5 (98555895906280) false).map Grid.toRows)
private def box30327_13_gram10_left : Option (Grid 12) := box30327_13_gram10_leftRows.map Grid.ofRows
private theorem box30327_13_gram10_left_eq : splitChild? row30327Orientation.signs box30327_13_gram10_run0 0 0 0 5 (98555895906280) false = box30327_13_gram10_left := by decide +kernel

private def box30327_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram10_run0 0 0 0 5 (98555895906280) true).map Grid.toRows)
private def box30327_13_gram10_right : Option (Grid 12) := box30327_13_gram10_rightRows.map Grid.ofRows
private theorem box30327_13_gram10_right_eq : splitChild? row30327Orientation.signs box30327_13_gram10_run0 0 0 0 5 (98555895906280) true = box30327_13_gram10_right := by decide +kernel

private def box30327_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram10_left.bind (run row30327Orientation.signs 2 0x85305310))).map Grid.toRows)
private def box30327_13_gram11_run0 : Option (Grid 12) := box30327_13_gram11_run0Rows.map Grid.ofRows
private theorem box30327_13_gram11_run0_eq : (box30327_13_gram10_left.bind (run row30327Orientation.signs 2 0x85305310)) = box30327_13_gram11_run0 := by decide +kernel

private theorem box30327_13_gram11_run : box30327_13_gram10_left.bind (run row30327Orientation.signs 2 0x85305310) = box30327_13_gram11_run0 :=
  box30327_13_gram11_run0_eq

def box30327_13_gram11 : Tree 12 := .close 2 0x85305310
private theorem box30327_13_gram11_checked : box30327_13_gram11.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box30327_13_gram11_run (by decide +kernel)

private def box30327_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram10_right.bind (run row30327Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box30327_13_gram12_run0 : Option (Grid 12) := box30327_13_gram12_run0Rows.map Grid.ofRows
private theorem box30327_13_gram12_run0_eq : (box30327_13_gram10_right.bind (run row30327Orientation.signs 2 0x80535380)) = box30327_13_gram12_run0 := by decide +kernel

private theorem box30327_13_gram12_run : box30327_13_gram10_right.bind (run row30327Orientation.signs 2 0x80535380) = box30327_13_gram12_run0 :=
  box30327_13_gram12_run0_eq

def box30327_13_gram12 : Tree 12 := .close 2 0x80535380
private theorem box30327_13_gram12_checked : box30327_13_gram12.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box30327_13_gram12_run (by decide +kernel)

def box30327_13_gram10 : Tree 12 := .split 2 0x53103180 0 5 (98555895906280) box30327_13_gram11 box30327_13_gram12
private theorem box30327_13_gram10_checked : box30327_13_gram10.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box30327_13_gram10_run box30327_13_gram10_left_eq box30327_13_gram10_right_eq box30327_13_gram11_checked box30327_13_gram12_checked

private def box30327_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram9_right.bind (run row30327Orientation.signs 5 0x54a15310a18531808130))).map Grid.toRows)
private def box30327_13_gram13_run0 : Option (Grid 12) := box30327_13_gram13_run0Rows.map Grid.ofRows
private theorem box30327_13_gram13_run0_eq : (box30327_13_gram9_right.bind (run row30327Orientation.signs 5 0x54a15310a18531808130)) = box30327_13_gram13_run0 := by decide +kernel

private theorem box30327_13_gram13_run : box30327_13_gram9_right.bind (run row30327Orientation.signs 5 0x54a15310a18531808130) = box30327_13_gram13_run0 :=
  box30327_13_gram13_run0_eq

private def box30327_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram13_run0 0 0 0 5 (95661427252294) false).map Grid.toRows)
private def box30327_13_gram13_left : Option (Grid 12) := box30327_13_gram13_leftRows.map Grid.ofRows
private theorem box30327_13_gram13_left_eq : splitChild? row30327Orientation.signs box30327_13_gram13_run0 0 0 0 5 (95661427252294) false = box30327_13_gram13_left := by decide +kernel

private def box30327_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram13_run0 0 0 0 5 (95661427252294) true).map Grid.toRows)
private def box30327_13_gram13_right : Option (Grid 12) := box30327_13_gram13_rightRows.map Grid.ofRows
private theorem box30327_13_gram13_right_eq : splitChild? row30327Orientation.signs box30327_13_gram13_run0 0 0 0 5 (95661427252294) true = box30327_13_gram13_right := by decide +kernel

private def box30327_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram13_left.bind (run row30327Orientation.signs 1 0x5380))).map Grid.toRows)
private def box30327_13_gram14_run0 : Option (Grid 12) := box30327_13_gram14_run0Rows.map Grid.ofRows
private theorem box30327_13_gram14_run0_eq : (box30327_13_gram13_left.bind (run row30327Orientation.signs 1 0x5380)) = box30327_13_gram14_run0 := by decide +kernel

private theorem box30327_13_gram14_run : box30327_13_gram13_left.bind (run row30327Orientation.signs 1 0x5380) = box30327_13_gram14_run0 :=
  box30327_13_gram14_run0_eq

def box30327_13_gram14 : Tree 12 := .close 1 0x5380
private theorem box30327_13_gram14_checked : box30327_13_gram14.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box30327_13_gram14_run (by decide +kernel)

private def box30327_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram13_right.bind (run row30327Orientation.signs 32 0xb964b97364a29341a6b0b7a031203210b3a893a791a76497a2b574a5b485a3854385b2854285a185b085a0857694a97475b374b371b370b3a0835083b1538153b053805364a260a2b0525431b7a076a032502150823071203120531074a9a4b8a2b5b485b385a3854385b285428570b3b083a0835083b453b053805360a2a982603263b142515431b2318230213053203120b3a8a3854385b083a0835431538032505320312053a8a3854385a3b13251543143806320532031203210408561a2325131502150))).map Grid.toRows)
private def box30327_13_gram15_run0 : Option (Grid 12) := box30327_13_gram15_run0Rows.map Grid.ofRows
private theorem box30327_13_gram15_run0_eq : (box30327_13_gram13_right.bind (run row30327Orientation.signs 32 0xb964b97364a29341a6b0b7a031203210b3a893a791a76497a2b574a5b485a3854385b2854285a185b085a0857694a97475b374b371b370b3a0835083b1538153b053805364a260a2b0525431b7a076a032502150823071203120531074a9a4b8a2b5b485b385a3854385b285428570b3b083a0835083b453b053805360a2a982603263b142515431b2318230213053203120b3a8a3854385b083a0835431538032505320312053a8a3854385a3b13251543143806320532031203210408561a2325131502150)) = box30327_13_gram15_run0 := by decide +kernel

private def box30327_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram15_run0.bind (run row30327Orientation.signs 32 0xb964b97364a29341a6b0b7a031203210b3a893a791a76497a2b574a5b485a3854385b2854285a185b085a0857694a97475b374b371b370b3a0835083b1538153b053805364a260a2b0525431b7a076a032502150823071203120531074a9a4b8a2b5b485b385a3854385b285428570b3b083a0835083b453b053805360a2a982603263b14251))).map Grid.toRows)
private def box30327_13_gram15_run32 : Option (Grid 12) := box30327_13_gram15_run32Rows.map Grid.ofRows
private theorem box30327_13_gram15_run32_eq : (box30327_13_gram15_run0.bind (run row30327Orientation.signs 32 0xb964b97364a29341a6b0b7a031203210b3a893a791a76497a2b574a5b485a3854385b2854285a185b085a0857694a97475b374b371b370b3a0835083b1538153b053805364a260a2b0525431b7a076a032502150823071203120531074a9a4b8a2b5b485b385a3854385b285428570b3b083a0835083b453b053805360a2a982603263b14251)) = box30327_13_gram15_run32 := by decide +kernel

private def box30327_13_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram15_run32.bind (run row30327Orientation.signs 32 0xb964b97364a29341a6b0b7a031203210b3a893a791a76497a2b574a5b485a3854385b2854285a185b085a0857694a97475b374b371b370b3a0835083b1538153b053805364a2))).map Grid.toRows)
private def box30327_13_gram15_run64 : Option (Grid 12) := box30327_13_gram15_run64Rows.map Grid.ofRows
private theorem box30327_13_gram15_run64_eq : (box30327_13_gram15_run32.bind (run row30327Orientation.signs 32 0xb964b97364a29341a6b0b7a031203210b3a893a791a76497a2b574a5b485a3854385b2854285a185b085a0857694a97475b374b371b370b3a0835083b1538153b053805364a2)) = box30327_13_gram15_run64 := by decide +kernel

private def box30327_13_gram15_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram15_run64.bind (run row30327Orientation.signs 3 0xb964b97364a2))).map Grid.toRows)
private def box30327_13_gram15_run96 : Option (Grid 12) := box30327_13_gram15_run96Rows.map Grid.ofRows
private theorem box30327_13_gram15_run96_eq : (box30327_13_gram15_run64.bind (run row30327Orientation.signs 3 0xb964b97364a2)) = box30327_13_gram15_run96 := by decide +kernel

private theorem box30327_13_gram15_run : box30327_13_gram13_right.bind (run row30327Orientation.signs 99 0xb964b97364a29341a6b0b7a031203210b3a893a791a76497a2b574a5b485a3854385b2854285a185b085a0857694a97475b374b371b370b3a0835083b1538153b053805364a260a2b0525431b7a076a032502150823071203120531074a9a4b8a2b5b485b385a3854385b285428570b3b083a0835083b453b053805360a2a982603263b142515431b2318230213053203120b3a8a3854385b083a0835431538032505320312053a8a3854385a3b13251543143806320532031203210408561a2325131502150) = box30327_13_gram15_run96 :=
  run_from_eq row30327Orientation.signs 32 67 0xb964b97364a29341a6b0b7a031203210b3a893a791a76497a2b574a5b485a3854385b2854285a185b085a0857694a97475b374b371b370b3a0835083b1538153b053805364a260a2b0525431b7a076a032502150823071203120531074a9a4b8a2b5b485b385a3854385b285428570b3b083a0835083b453b053805360a2a982603263b142515431b2318230213053203120b3a8a3854385b083a0835431538032505320312053a8a3854385a3b13251543143806320532031203210408561a2325131502150 box30327_13_gram15_run0_eq (run_from_eq row30327Orientation.signs 32 35 0xb964b97364a29341a6b0b7a031203210b3a893a791a76497a2b574a5b485a3854385b2854285a185b085a0857694a97475b374b371b370b3a0835083b1538153b053805364a260a2b0525431b7a076a032502150823071203120531074a9a4b8a2b5b485b385a3854385b285428570b3b083a0835083b453b053805360a2a982603263b14251 box30327_13_gram15_run32_eq (run_from_eq row30327Orientation.signs 32 3 0xb964b97364a29341a6b0b7a031203210b3a893a791a76497a2b574a5b485a3854385b2854285a185b085a0857694a97475b374b371b370b3a0835083b1538153b053805364a2 box30327_13_gram15_run64_eq (box30327_13_gram15_run96_eq)))

def box30327_13_gram15 : Tree 12 := .close 99 0xb964b97364a29341a6b0b7a031203210b3a893a791a76497a2b574a5b485a3854385b2854285a185b085a0857694a97475b374b371b370b3a0835083b1538153b053805364a260a2b0525431b7a076a032502150823071203120531074a9a4b8a2b5b485b385a3854385b285428570b3b083a0835083b453b053805360a2a982603263b142515431b2318230213053203120b3a8a3854385b083a0835431538032505320312053a8a3854385a3b13251543143806320532031203210408561a2325131502150
private theorem box30327_13_gram15_checked : box30327_13_gram15.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box30327_13_gram15_run (by decide +kernel)

def box30327_13_gram13 : Tree 12 := .split 5 0x54a15310a18531808130 0 5 (95661427252294) box30327_13_gram14 box30327_13_gram15
private theorem box30327_13_gram13_checked : box30327_13_gram13.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box30327_13_gram13_run box30327_13_gram13_left_eq box30327_13_gram13_right_eq box30327_13_gram14_checked box30327_13_gram15_checked

def box30327_13_gram9 : Tree 12 := .split 0 0x0 0 8 (186300274118917) box30327_13_gram10 box30327_13_gram13
private theorem box30327_13_gram9_checked : box30327_13_gram9.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box30327_13_gram9_run box30327_13_gram9_left_eq box30327_13_gram9_right_eq box30327_13_gram10_checked box30327_13_gram13_checked

def box30327_13_gram7 : Tree 12 := .split 2 0x31808130 0 5 (73001715535639) box30327_13_gram8 box30327_13_gram9
private theorem box30327_13_gram7_checked : box30327_13_gram7.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box30327_13_gram7_run box30327_13_gram7_left_eq box30327_13_gram7_right_eq box30327_13_gram8_checked box30327_13_gram9_checked

def box30327_13_gram5 : Tree 12 := .split 0 0x0 0 8 (163640562402261) box30327_13_gram6 box30327_13_gram7
private theorem box30327_13_gram5_checked : box30327_13_gram5.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box30327_13_gram5_run box30327_13_gram5_left_eq box30327_13_gram5_right_eq box30327_13_gram6_checked box30327_13_gram7_checked

def box30327_13_gram1 : Tree 12 := .split 2 0x61522150 0 8 (118321138968950) box30327_13_gram2 box30327_13_gram5
theorem box30327_13_gram1_checked : box30327_13_gram1.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box30327_13_gram1_run box30327_13_gram1_left_eq box30327_13_gram1_right_eq box30327_13_gram2_checked box30327_13_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
