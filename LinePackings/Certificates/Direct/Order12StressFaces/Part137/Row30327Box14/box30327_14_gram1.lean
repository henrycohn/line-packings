module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box14.Bounds

/-! # Gram checks for row 30327 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30327_14_gram1_run : box30327_14_gram0_left.bind (run row30327Orientation.signs 0 0x0) = box30327_14_gram0_left :=
  run_from_zero row30327Orientation.signs 0 box30327_14_gram0_left

private def box30327_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram0_left 0 0 0 8 (119053892000608) false).map Grid.toRows)
private def box30327_14_gram1_left : Option (Grid 12) := box30327_14_gram1_leftRows.map Grid.ofRows
private theorem box30327_14_gram1_left_eq : splitChild? row30327Orientation.signs box30327_14_gram0_left 0 0 0 8 (119053892000608) false = box30327_14_gram1_left := by decide +kernel

private def box30327_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram0_left 0 0 0 8 (119053892000608) true).map Grid.toRows)
private def box30327_14_gram1_right : Option (Grid 12) := box30327_14_gram1_rightRows.map Grid.ofRows
private theorem box30327_14_gram1_right_eq : splitChild? row30327Orientation.signs box30327_14_gram0_left 0 0 0 8 (119053892000608) true = box30327_14_gram1_right := by decide +kernel

private def box30327_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram1_left.bind (run row30327Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30327_14_gram2_run0 : Option (Grid 12) := box30327_14_gram2_run0Rows.map Grid.ofRows
private theorem box30327_14_gram2_run0_eq : (box30327_14_gram1_left.bind (run row30327Orientation.signs 1 0x2150)) = box30327_14_gram2_run0 := by decide +kernel

private theorem box30327_14_gram2_run : box30327_14_gram1_left.bind (run row30327Orientation.signs 1 0x2150) = box30327_14_gram2_run0 :=
  box30327_14_gram2_run0_eq

private def box30327_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram2_run0 0 0 0 8 (73916127129659) false).map Grid.toRows)
private def box30327_14_gram2_left : Option (Grid 12) := box30327_14_gram2_leftRows.map Grid.ofRows
private theorem box30327_14_gram2_left_eq : splitChild? row30327Orientation.signs box30327_14_gram2_run0 0 0 0 8 (73916127129659) false = box30327_14_gram2_left := by decide +kernel

private def box30327_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram2_run0 0 0 0 8 (73916127129659) true).map Grid.toRows)
private def box30327_14_gram2_right : Option (Grid 12) := box30327_14_gram2_rightRows.map Grid.ofRows
private theorem box30327_14_gram2_right_eq : splitChild? row30327Orientation.signs box30327_14_gram2_run0 0 0 0 8 (73916127129659) true = box30327_14_gram2_right := by decide +kernel

private def box30327_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram2_left.bind (run row30327Orientation.signs 3 0x805181208210))).map Grid.toRows)
private def box30327_14_gram3_run0 : Option (Grid 12) := box30327_14_gram3_run0Rows.map Grid.ofRows
private theorem box30327_14_gram3_run0_eq : (box30327_14_gram2_left.bind (run row30327Orientation.signs 3 0x805181208210)) = box30327_14_gram3_run0 := by decide +kernel

private theorem box30327_14_gram3_run : box30327_14_gram2_left.bind (run row30327Orientation.signs 3 0x805181208210) = box30327_14_gram3_run0 :=
  box30327_14_gram3_run0_eq

def box30327_14_gram3 : Tree 12 := .close 3 0x805181208210
private theorem box30327_14_gram3_checked : box30327_14_gram3.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box30327_14_gram3_run (by decide +kernel)

private def box30327_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram2_right.bind (run row30327Orientation.signs 7 0x8530532032105082318081208210))).map Grid.toRows)
private def box30327_14_gram4_run0 : Option (Grid 12) := box30327_14_gram4_run0Rows.map Grid.ofRows
private theorem box30327_14_gram4_run0_eq : (box30327_14_gram2_right.bind (run row30327Orientation.signs 7 0x8530532032105082318081208210)) = box30327_14_gram4_run0 := by decide +kernel

private theorem box30327_14_gram4_run : box30327_14_gram2_right.bind (run row30327Orientation.signs 7 0x8530532032105082318081208210) = box30327_14_gram4_run0 :=
  box30327_14_gram4_run0_eq

def box30327_14_gram4 : Tree 12 := .close 7 0x8530532032105082318081208210
private theorem box30327_14_gram4_checked : box30327_14_gram4.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram2_right = true :=
  Tree.checkToFrom_close_eq box30327_14_gram4_run (by decide +kernel)

def box30327_14_gram2 : Tree 12 := .split 1 0x2150 0 8 (73916127129659) box30327_14_gram3 box30327_14_gram4
private theorem box30327_14_gram2_checked : box30327_14_gram2.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box30327_14_gram2_run box30327_14_gram2_left_eq box30327_14_gram2_right_eq box30327_14_gram3_checked box30327_14_gram4_checked

private theorem box30327_14_gram5_run : box30327_14_gram1_right.bind (run row30327Orientation.signs 0 0x0) = box30327_14_gram1_right :=
  run_from_zero row30327Orientation.signs 0 box30327_14_gram1_right

private def box30327_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram1_right 0 0 0 5 (73916127129659) false).map Grid.toRows)
private def box30327_14_gram5_left : Option (Grid 12) := box30327_14_gram5_leftRows.map Grid.ofRows
private theorem box30327_14_gram5_left_eq : splitChild? row30327Orientation.signs box30327_14_gram1_right 0 0 0 5 (73916127129659) false = box30327_14_gram5_left := by decide +kernel

private def box30327_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram1_right 0 0 0 5 (73916127129659) true).map Grid.toRows)
private def box30327_14_gram5_right : Option (Grid 12) := box30327_14_gram5_rightRows.map Grid.ofRows
private theorem box30327_14_gram5_right_eq : splitChild? row30327Orientation.signs box30327_14_gram1_right 0 0 0 5 (73916127129659) true = box30327_14_gram5_right := by decide +kernel

private def box30327_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram5_left.bind (run row30327Orientation.signs 11 0x85305320321080535021215053203120321050212150))).map Grid.toRows)
private def box30327_14_gram6_run0 : Option (Grid 12) := box30327_14_gram6_run0Rows.map Grid.ofRows
private theorem box30327_14_gram6_run0_eq : (box30327_14_gram5_left.bind (run row30327Orientation.signs 11 0x85305320321080535021215053203120321050212150)) = box30327_14_gram6_run0 := by decide +kernel

private theorem box30327_14_gram6_run : box30327_14_gram5_left.bind (run row30327Orientation.signs 11 0x85305320321080535021215053203120321050212150) = box30327_14_gram6_run0 :=
  box30327_14_gram6_run0_eq

def box30327_14_gram6 : Tree 12 := .close 11 0x85305320321080535021215053203120321050212150
private theorem box30327_14_gram6_checked : box30327_14_gram6.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box30327_14_gram6_run (by decide +kernel)

private def box30327_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram5_right.bind (run row30327Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30327_14_gram7_run0 : Option (Grid 12) := box30327_14_gram7_run0Rows.map Grid.ofRows
private theorem box30327_14_gram7_run0_eq : (box30327_14_gram5_right.bind (run row30327Orientation.signs 1 0x2150)) = box30327_14_gram7_run0 := by decide +kernel

private theorem box30327_14_gram7_run : box30327_14_gram5_right.bind (run row30327Orientation.signs 1 0x2150) = box30327_14_gram7_run0 :=
  box30327_14_gram7_run0_eq

private def box30327_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram7_run0 0 0 0 8 (164191656871557) false).map Grid.toRows)
private def box30327_14_gram7_left : Option (Grid 12) := box30327_14_gram7_leftRows.map Grid.ofRows
private theorem box30327_14_gram7_left_eq : splitChild? row30327Orientation.signs box30327_14_gram7_run0 0 0 0 8 (164191656871557) false = box30327_14_gram7_left := by decide +kernel

private def box30327_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram7_run0 0 0 0 8 (164191656871557) true).map Grid.toRows)
private def box30327_14_gram7_right : Option (Grid 12) := box30327_14_gram7_rightRows.map Grid.ofRows
private theorem box30327_14_gram7_right_eq : splitChild? row30327Orientation.signs box30327_14_gram7_run0 0 0 0 8 (164191656871557) true = box30327_14_gram7_right := by decide +kernel

private def box30327_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram7_left.bind (run row30327Orientation.signs 10 0x308550838053531031b0b0523180b285b2a88210))).map Grid.toRows)
private def box30327_14_gram8_run0 : Option (Grid 12) := box30327_14_gram8_run0Rows.map Grid.ofRows
private theorem box30327_14_gram8_run0_eq : (box30327_14_gram7_left.bind (run row30327Orientation.signs 10 0x308550838053531031b0b0523180b285b2a88210)) = box30327_14_gram8_run0 := by decide +kernel

private theorem box30327_14_gram8_run : box30327_14_gram7_left.bind (run row30327Orientation.signs 10 0x308550838053531031b0b0523180b285b2a88210) = box30327_14_gram8_run0 :=
  box30327_14_gram8_run0_eq

def box30327_14_gram8 : Tree 12 := .close 10 0x308550838053531031b0b0523180b285b2a88210
private theorem box30327_14_gram8_checked : box30327_14_gram8.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box30327_14_gram8_run (by decide +kernel)

private def box30327_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram7_right.bind (run row30327Orientation.signs 2 0x31808130))).map Grid.toRows)
private def box30327_14_gram9_run0 : Option (Grid 12) := box30327_14_gram9_run0Rows.map Grid.ofRows
private theorem box30327_14_gram9_run0_eq : (box30327_14_gram7_right.bind (run row30327Orientation.signs 2 0x31808130)) = box30327_14_gram9_run0 := by decide +kernel

private theorem box30327_14_gram9_run : box30327_14_gram7_right.bind (run row30327Orientation.signs 2 0x31808130) = box30327_14_gram9_run0 :=
  box30327_14_gram9_run0_eq

private def box30327_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram9_run0 0 0 0 5 (96485009565133) false).map Grid.toRows)
private def box30327_14_gram9_left : Option (Grid 12) := box30327_14_gram9_leftRows.map Grid.ofRows
private theorem box30327_14_gram9_left_eq : splitChild? row30327Orientation.signs box30327_14_gram9_run0 0 0 0 5 (96485009565133) false = box30327_14_gram9_left := by decide +kernel

private def box30327_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram9_run0 0 0 0 5 (96485009565133) true).map Grid.toRows)
private def box30327_14_gram9_right : Option (Grid 12) := box30327_14_gram9_rightRows.map Grid.ofRows
private theorem box30327_14_gram9_right_eq : splitChild? row30327Orientation.signs box30327_14_gram9_run0 0 0 0 5 (96485009565133) true = box30327_14_gram9_right := by decide +kernel

private def box30327_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram9_left.bind (run row30327Orientation.signs 3 0x321021505310))).map Grid.toRows)
private def box30327_14_gram10_run0 : Option (Grid 12) := box30327_14_gram10_run0Rows.map Grid.ofRows
private theorem box30327_14_gram10_run0_eq : (box30327_14_gram9_left.bind (run row30327Orientation.signs 3 0x321021505310)) = box30327_14_gram10_run0 := by decide +kernel

private theorem box30327_14_gram10_run : box30327_14_gram9_left.bind (run row30327Orientation.signs 3 0x321021505310) = box30327_14_gram10_run0 :=
  box30327_14_gram10_run0_eq

private def box30327_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram10_run0 0 0 0 8 (186760539307031) false).map Grid.toRows)
private def box30327_14_gram10_left : Option (Grid 12) := box30327_14_gram10_leftRows.map Grid.ofRows
private theorem box30327_14_gram10_left_eq : splitChild? row30327Orientation.signs box30327_14_gram10_run0 0 0 0 8 (186760539307031) false = box30327_14_gram10_left := by decide +kernel

private def box30327_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram10_run0 0 0 0 8 (186760539307031) true).map Grid.toRows)
private def box30327_14_gram10_right : Option (Grid 12) := box30327_14_gram10_rightRows.map Grid.ofRows
private theorem box30327_14_gram10_right_eq : splitChild? row30327Orientation.signs box30327_14_gram10_run0 0 0 0 8 (186760539307031) true = box30327_14_gram10_right := by decide +kernel

private def box30327_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram10_left.bind (run row30327Orientation.signs 4 0x3251538031808150))).map Grid.toRows)
private def box30327_14_gram11_run0 : Option (Grid 12) := box30327_14_gram11_run0Rows.map Grid.ofRows
private theorem box30327_14_gram11_run0_eq : (box30327_14_gram10_left.bind (run row30327Orientation.signs 4 0x3251538031808150)) = box30327_14_gram11_run0 := by decide +kernel

private theorem box30327_14_gram11_run : box30327_14_gram10_left.bind (run row30327Orientation.signs 4 0x3251538031808150) = box30327_14_gram11_run0 :=
  box30327_14_gram11_run0_eq

def box30327_14_gram11 : Tree 12 := .close 4 0x3251538031808150
private theorem box30327_14_gram11_checked : box30327_14_gram11.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box30327_14_gram11_run (by decide +kernel)

private def box30327_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram10_right.bind (run row30327Orientation.signs 7 0x8530532032103251318081508130))).map Grid.toRows)
private def box30327_14_gram12_run0 : Option (Grid 12) := box30327_14_gram12_run0Rows.map Grid.ofRows
private theorem box30327_14_gram12_run0_eq : (box30327_14_gram10_right.bind (run row30327Orientation.signs 7 0x8530532032103251318081508130)) = box30327_14_gram12_run0 := by decide +kernel

private theorem box30327_14_gram12_run : box30327_14_gram10_right.bind (run row30327Orientation.signs 7 0x8530532032103251318081508130) = box30327_14_gram12_run0 :=
  box30327_14_gram12_run0_eq

def box30327_14_gram12 : Tree 12 := .close 7 0x8530532032103251318081508130
private theorem box30327_14_gram12_checked : box30327_14_gram12.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box30327_14_gram12_run (by decide +kernel)

def box30327_14_gram10 : Tree 12 := .split 3 0x321021505310 0 8 (186760539307031) box30327_14_gram11 box30327_14_gram12
private theorem box30327_14_gram10_checked : box30327_14_gram10.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box30327_14_gram10_run box30327_14_gram10_left_eq box30327_14_gram10_right_eq box30327_14_gram11_checked box30327_14_gram12_checked

private def box30327_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram9_right.bind (run row30327Orientation.signs 3 0x321060522150))).map Grid.toRows)
private def box30327_14_gram13_run0 : Option (Grid 12) := box30327_14_gram13_run0Rows.map Grid.ofRows
private theorem box30327_14_gram13_run0_eq : (box30327_14_gram9_right.bind (run row30327Orientation.signs 3 0x321060522150)) = box30327_14_gram13_run0 := by decide +kernel

private theorem box30327_14_gram13_run : box30327_14_gram9_right.bind (run row30327Orientation.signs 3 0x321060522150) = box30327_14_gram13_run0 :=
  box30327_14_gram13_run0_eq

private def box30327_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram13_run0 0 0 0 8 (186760539307031) false).map Grid.toRows)
private def box30327_14_gram13_left : Option (Grid 12) := box30327_14_gram13_leftRows.map Grid.ofRows
private theorem box30327_14_gram13_left_eq : splitChild? row30327Orientation.signs box30327_14_gram13_run0 0 0 0 8 (186760539307031) false = box30327_14_gram13_left := by decide +kernel

private def box30327_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram13_run0 0 0 0 8 (186760539307031) true).map Grid.toRows)
private def box30327_14_gram13_right : Option (Grid 12) := box30327_14_gram13_rightRows.map Grid.ofRows
private theorem box30327_14_gram13_right_eq : splitChild? row30327Orientation.signs box30327_14_gram13_run0 0 0 0 8 (186760539307031) true = box30327_14_gram13_right := by decide +kernel

private def box30327_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram13_left.bind (run row30327Orientation.signs 4 0x8053538053103180))).map Grid.toRows)
private def box30327_14_gram14_run0 : Option (Grid 12) := box30327_14_gram14_run0Rows.map Grid.ofRows
private theorem box30327_14_gram14_run0_eq : (box30327_14_gram13_left.bind (run row30327Orientation.signs 4 0x8053538053103180)) = box30327_14_gram14_run0 := by decide +kernel

private theorem box30327_14_gram14_run : box30327_14_gram13_left.bind (run row30327Orientation.signs 4 0x8053538053103180) = box30327_14_gram14_run0 :=
  box30327_14_gram14_run0_eq

def box30327_14_gram14 : Tree 12 := .close 4 0x8053538053103180
private theorem box30327_14_gram14_checked : box30327_14_gram14.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box30327_14_gram14_run (by decide +kernel)

private def box30327_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram13_right.bind (run row30327Orientation.signs 32 0xa076a6b576946594957475b374b370b3a08395739563b05365b264a260a263b19341543176b061b0b7a031205310321074a9a4b875a8b3a893a791a76497a2b587a574a5b485a3854385b2854285a185b08595a47694a97475b374b371b370b3a0835083b1538153b053805364a261a260a2b0525431b7a076a032502150823071203120531074a9a4b8b3a8a2b5b485a3854385b2854285a185b083a08350838153b0538053a14360a2a982543182302130532031204210a4b8b3a8a2b5b485a3854385b285b4315431b2314350325082305320312070b3b083a083b153b05340533251543153203120b3a8a38543853251543163205320312053a8a3b532514380315053104085b083318081508130))).map Grid.toRows)
private def box30327_14_gram15_run0 : Option (Grid 12) := box30327_14_gram15_run0Rows.map Grid.ofRows
private theorem box30327_14_gram15_run0_eq : (box30327_14_gram13_right.bind (run row30327Orientation.signs 32 0xa076a6b576946594957475b374b370b3a08395739563b05365b264a260a263b19341543176b061b0b7a031205310321074a9a4b875a8b3a893a791a76497a2b587a574a5b485a3854385b2854285a185b08595a47694a97475b374b371b370b3a0835083b1538153b053805364a261a260a2b0525431b7a076a032502150823071203120531074a9a4b8b3a8a2b5b485a3854385b2854285a185b083a08350838153b0538053a14360a2a982543182302130532031204210a4b8b3a8a2b5b485a3854385b285b4315431b2314350325082305320312070b3b083a083b153b05340533251543153203120b3a8a38543853251543163205320312053a8a3b532514380315053104085b083318081508130)) = box30327_14_gram15_run0 := by decide +kernel

private def box30327_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram15_run0.bind (run row30327Orientation.signs 32 0xa076a6b576946594957475b374b370b3a08395739563b05365b264a260a263b19341543176b061b0b7a031205310321074a9a4b875a8b3a893a791a76497a2b587a574a5b485a3854385b2854285a185b08595a47694a97475b374b371b370b3a0835083b1538153b053805364a261a260a2b0525431b7a076a032502150823071203120531074a9a4b8b3a8a2b5b485a3854385b2854285a185b083a08350838153b0538053a14360a2a982543182302130532031204210a4b8b3a8a2b5b485a3854385b285b4315431b23143503250))).map Grid.toRows)
private def box30327_14_gram15_run32 : Option (Grid 12) := box30327_14_gram15_run32Rows.map Grid.ofRows
private theorem box30327_14_gram15_run32_eq : (box30327_14_gram15_run0.bind (run row30327Orientation.signs 32 0xa076a6b576946594957475b374b370b3a08395739563b05365b264a260a263b19341543176b061b0b7a031205310321074a9a4b875a8b3a893a791a76497a2b587a574a5b485a3854385b2854285a185b08595a47694a97475b374b371b370b3a0835083b1538153b053805364a261a260a2b0525431b7a076a032502150823071203120531074a9a4b8b3a8a2b5b485a3854385b2854285a185b083a08350838153b0538053a14360a2a982543182302130532031204210a4b8b3a8a2b5b485a3854385b285b4315431b23143503250)) = box30327_14_gram15_run32 := by decide +kernel

private def box30327_14_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram15_run32.bind (run row30327Orientation.signs 32 0xa076a6b576946594957475b374b370b3a08395739563b05365b264a260a263b19341543176b061b0b7a031205310321074a9a4b875a8b3a893a791a76497a2b587a574a5b485a3854385b2854285a185b08595a47694a97475b374b371b370b3a0835083b1538153b053805364a261a260a2b0525431b7a076a032502150823071203120531074a9a4b8b3a8a2b5b485))).map Grid.toRows)
private def box30327_14_gram15_run64 : Option (Grid 12) := box30327_14_gram15_run64Rows.map Grid.ofRows
private theorem box30327_14_gram15_run64_eq : (box30327_14_gram15_run32.bind (run row30327Orientation.signs 32 0xa076a6b576946594957475b374b370b3a08395739563b05365b264a260a263b19341543176b061b0b7a031205310321074a9a4b875a8b3a893a791a76497a2b587a574a5b485a3854385b2854285a185b08595a47694a97475b374b371b370b3a0835083b1538153b053805364a261a260a2b0525431b7a076a032502150823071203120531074a9a4b8b3a8a2b5b485)) = box30327_14_gram15_run64 := by decide +kernel

private def box30327_14_gram15_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram15_run64.bind (run row30327Orientation.signs 32 0xa076a6b576946594957475b374b370b3a08395739563b05365b264a260a263b19341543176b061b0b7a031205310321074a9a4b875a8b3a893a791a76497a2b587a574a5b485a3854385b2854285a185))).map Grid.toRows)
private def box30327_14_gram15_run96 : Option (Grid 12) := box30327_14_gram15_run96Rows.map Grid.ofRows
private theorem box30327_14_gram15_run96_eq : (box30327_14_gram15_run64.bind (run row30327Orientation.signs 32 0xa076a6b576946594957475b374b370b3a08395739563b05365b264a260a263b19341543176b061b0b7a031205310321074a9a4b875a8b3a893a791a76497a2b587a574a5b485a3854385b2854285a185)) = box30327_14_gram15_run96 := by decide +kernel

private def box30327_14_gram15_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram15_run96.bind (run row30327Orientation.signs 8 0xa076a6b576946594957475b374b370b3))).map Grid.toRows)
private def box30327_14_gram15_run128 : Option (Grid 12) := box30327_14_gram15_run128Rows.map Grid.ofRows
private theorem box30327_14_gram15_run128_eq : (box30327_14_gram15_run96.bind (run row30327Orientation.signs 8 0xa076a6b576946594957475b374b370b3)) = box30327_14_gram15_run128 := by decide +kernel

private theorem box30327_14_gram15_run : box30327_14_gram13_right.bind (run row30327Orientation.signs 136 0xa076a6b576946594957475b374b370b3a08395739563b05365b264a260a263b19341543176b061b0b7a031205310321074a9a4b875a8b3a893a791a76497a2b587a574a5b485a3854385b2854285a185b08595a47694a97475b374b371b370b3a0835083b1538153b053805364a261a260a2b0525431b7a076a032502150823071203120531074a9a4b8b3a8a2b5b485a3854385b2854285a185b083a08350838153b0538053a14360a2a982543182302130532031204210a4b8b3a8a2b5b485a3854385b285b4315431b2314350325082305320312070b3b083a083b153b05340533251543153203120b3a8a38543853251543163205320312053a8a3b532514380315053104085b083318081508130) = box30327_14_gram15_run128 :=
  run_from_eq row30327Orientation.signs 32 104 0xa076a6b576946594957475b374b370b3a08395739563b05365b264a260a263b19341543176b061b0b7a031205310321074a9a4b875a8b3a893a791a76497a2b587a574a5b485a3854385b2854285a185b08595a47694a97475b374b371b370b3a0835083b1538153b053805364a261a260a2b0525431b7a076a032502150823071203120531074a9a4b8b3a8a2b5b485a3854385b2854285a185b083a08350838153b0538053a14360a2a982543182302130532031204210a4b8b3a8a2b5b485a3854385b285b4315431b2314350325082305320312070b3b083a083b153b05340533251543153203120b3a8a38543853251543163205320312053a8a3b532514380315053104085b083318081508130 box30327_14_gram15_run0_eq (run_from_eq row30327Orientation.signs 32 72 0xa076a6b576946594957475b374b370b3a08395739563b05365b264a260a263b19341543176b061b0b7a031205310321074a9a4b875a8b3a893a791a76497a2b587a574a5b485a3854385b2854285a185b08595a47694a97475b374b371b370b3a0835083b1538153b053805364a261a260a2b0525431b7a076a032502150823071203120531074a9a4b8b3a8a2b5b485a3854385b2854285a185b083a08350838153b0538053a14360a2a982543182302130532031204210a4b8b3a8a2b5b485a3854385b285b4315431b23143503250 box30327_14_gram15_run32_eq (run_from_eq row30327Orientation.signs 32 40 0xa076a6b576946594957475b374b370b3a08395739563b05365b264a260a263b19341543176b061b0b7a031205310321074a9a4b875a8b3a893a791a76497a2b587a574a5b485a3854385b2854285a185b08595a47694a97475b374b371b370b3a0835083b1538153b053805364a261a260a2b0525431b7a076a032502150823071203120531074a9a4b8b3a8a2b5b485 box30327_14_gram15_run64_eq (run_from_eq row30327Orientation.signs 32 8 0xa076a6b576946594957475b374b370b3a08395739563b05365b264a260a263b19341543176b061b0b7a031205310321074a9a4b875a8b3a893a791a76497a2b587a574a5b485a3854385b2854285a185 box30327_14_gram15_run96_eq (box30327_14_gram15_run128_eq))))

def box30327_14_gram15 : Tree 12 := .close 136 0xa076a6b576946594957475b374b370b3a08395739563b05365b264a260a263b19341543176b061b0b7a031205310321074a9a4b875a8b3a893a791a76497a2b587a574a5b485a3854385b2854285a185b08595a47694a97475b374b371b370b3a0835083b1538153b053805364a261a260a2b0525431b7a076a032502150823071203120531074a9a4b8b3a8a2b5b485a3854385b2854285a185b083a08350838153b0538053a14360a2a982543182302130532031204210a4b8b3a8a2b5b485a3854385b285b4315431b2314350325082305320312070b3b083a083b153b05340533251543153203120b3a8a38543853251543163205320312053a8a3b532514380315053104085b083318081508130
private theorem box30327_14_gram15_checked : box30327_14_gram15.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box30327_14_gram15_run (by decide +kernel)

def box30327_14_gram13 : Tree 12 := .split 3 0x321060522150 0 8 (186760539307031) box30327_14_gram14 box30327_14_gram15
private theorem box30327_14_gram13_checked : box30327_14_gram13.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box30327_14_gram13_run box30327_14_gram13_left_eq box30327_14_gram13_right_eq box30327_14_gram14_checked box30327_14_gram15_checked

def box30327_14_gram9 : Tree 12 := .split 2 0x31808130 0 5 (96485009565133) box30327_14_gram10 box30327_14_gram13
private theorem box30327_14_gram9_checked : box30327_14_gram9.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box30327_14_gram9_run box30327_14_gram9_left_eq box30327_14_gram9_right_eq box30327_14_gram10_checked box30327_14_gram13_checked

def box30327_14_gram7 : Tree 12 := .split 1 0x2150 0 8 (164191656871557) box30327_14_gram8 box30327_14_gram9
private theorem box30327_14_gram7_checked : box30327_14_gram7.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box30327_14_gram7_run box30327_14_gram7_left_eq box30327_14_gram7_right_eq box30327_14_gram8_checked box30327_14_gram9_checked

def box30327_14_gram5 : Tree 12 := .split 0 0x0 0 5 (73916127129659) box30327_14_gram6 box30327_14_gram7
private theorem box30327_14_gram5_checked : box30327_14_gram5.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box30327_14_gram5_run box30327_14_gram5_left_eq box30327_14_gram5_right_eq box30327_14_gram6_checked box30327_14_gram7_checked

def box30327_14_gram1 : Tree 12 := .split 0 0x0 0 8 (119053892000608) box30327_14_gram2 box30327_14_gram5
theorem box30327_14_gram1_checked : box30327_14_gram1.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box30327_14_gram1_run box30327_14_gram1_left_eq box30327_14_gram1_right_eq box30327_14_gram2_checked box30327_14_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
