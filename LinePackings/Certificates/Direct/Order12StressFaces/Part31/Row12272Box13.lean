module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12272Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12272Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12272 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12272_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12272Pattern row12272Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box12272_13_start : Option (Grid 12) := box12272_13_startRows.map Grid.ofRows
private theorem box12272_13_start_eq : (some (angleStart row12272Pattern row12272Cuts (208590549928640, 208959985835573))) = box12272_13_start := by decide +kernel

private def box12272_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_13_start.bind (run row12272Orientation.signs 15 0x90412130321091a4a194213091a4a19491a4a194a2b591a4a194a0414031))).map Grid.toRows)
private def box12272_13_gram0_run0 : Option (Grid 12) := box12272_13_gram0_run0Rows.map Grid.ofRows
private theorem box12272_13_gram0_run0_eq : (box12272_13_start.bind (run row12272Orientation.signs 15 0x90412130321091a4a194213091a4a19491a4a194a2b591a4a194a0414031)) = box12272_13_gram0_run0 := by decide +kernel

private theorem box12272_13_gram0_run : box12272_13_start.bind (run row12272Orientation.signs 15 0x90412130321091a4a194213091a4a19491a4a194a2b591a4a194a0414031) = box12272_13_gram0_run0 :=
  box12272_13_gram0_run0_eq

private def box12272_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_13_gram0_run0 0 0 0 9 (-18690902339032) false).map Grid.toRows)
private def box12272_13_gram0_left : Option (Grid 12) := box12272_13_gram0_leftRows.map Grid.ofRows
private theorem box12272_13_gram0_left_eq : splitChild? row12272Orientation.signs box12272_13_gram0_run0 0 0 0 9 (-18690902339032) false = box12272_13_gram0_left := by decide +kernel

private def box12272_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_13_gram0_run0 0 0 0 9 (-18690902339032) true).map Grid.toRows)
private def box12272_13_gram0_right : Option (Grid 12) := box12272_13_gram0_rightRows.map Grid.ofRows
private theorem box12272_13_gram0_right_eq : splitChild? row12272Orientation.signs box12272_13_gram0_run0 0 0 0 9 (-18690902339032) true = box12272_13_gram0_right := by decide +kernel

private theorem box12272_13_gram1_run : box12272_13_gram0_left.bind (run row12272Orientation.signs 0 0x0) = box12272_13_gram0_left :=
  run_from_zero row12272Orientation.signs 0 box12272_13_gram0_left

private def box12272_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_13_gram0_left 0 0 0 9 (-103634740146466) false).map Grid.toRows)
private def box12272_13_gram1_left : Option (Grid 12) := box12272_13_gram1_leftRows.map Grid.ofRows
private theorem box12272_13_gram1_left_eq : splitChild? row12272Orientation.signs box12272_13_gram0_left 0 0 0 9 (-103634740146466) false = box12272_13_gram1_left := by decide +kernel

private def box12272_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_13_gram0_left 0 0 0 9 (-103634740146466) true).map Grid.toRows)
private def box12272_13_gram1_right : Option (Grid 12) := box12272_13_gram1_rightRows.map Grid.ofRows
private theorem box12272_13_gram1_right_eq : splitChild? row12272Orientation.signs box12272_13_gram0_left 0 0 0 9 (-103634740146466) true = box12272_13_gram1_right := by decide +kernel

private def box12272_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_13_gram1_left.bind (run row12272Orientation.signs 1 0xa098))).map Grid.toRows)
private def box12272_13_gram2_run0 : Option (Grid 12) := box12272_13_gram2_run0Rows.map Grid.ofRows
private theorem box12272_13_gram2_run0_eq : (box12272_13_gram1_left.bind (run row12272Orientation.signs 1 0xa098)) = box12272_13_gram2_run0 := by decide +kernel

private theorem box12272_13_gram2_run : box12272_13_gram1_left.bind (run row12272Orientation.signs 1 0xa098) = box12272_13_gram2_run0 :=
  box12272_13_gram2_run0_eq

private def box12272_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_13_gram2_run0 0 0 1 9 (91611540559708) false).map Grid.toRows)
private def box12272_13_gram2_left : Option (Grid 12) := box12272_13_gram2_leftRows.map Grid.ofRows
private theorem box12272_13_gram2_left_eq : splitChild? row12272Orientation.signs box12272_13_gram2_run0 0 0 1 9 (91611540559708) false = box12272_13_gram2_left := by decide +kernel

private def box12272_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_13_gram2_run0 0 0 1 9 (91611540559708) true).map Grid.toRows)
private def box12272_13_gram2_right : Option (Grid 12) := box12272_13_gram2_rightRows.map Grid.ofRows
private theorem box12272_13_gram2_right_eq : splitChild? row12272Orientation.signs box12272_13_gram2_run0 0 0 1 9 (91611540559708) true = box12272_13_gram2_right := by decide +kernel

private def box12272_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_13_gram2_left.bind (run row12272Orientation.signs 1 0x6194))).map Grid.toRows)
private def box12272_13_gram3_run0 : Option (Grid 12) := box12272_13_gram3_run0Rows.map Grid.ofRows
private theorem box12272_13_gram3_run0_eq : (box12272_13_gram2_left.bind (run row12272Orientation.signs 1 0x6194)) = box12272_13_gram3_run0 := by decide +kernel

private theorem box12272_13_gram3_run : box12272_13_gram2_left.bind (run row12272Orientation.signs 1 0x6194) = box12272_13_gram3_run0 :=
  box12272_13_gram3_run0_eq

private def box12272_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_13_gram3_run0 0 0 1 2 (91611540559708) false).map Grid.toRows)
private def box12272_13_gram3_left : Option (Grid 12) := box12272_13_gram3_leftRows.map Grid.ofRows
private theorem box12272_13_gram3_left_eq : splitChild? row12272Orientation.signs box12272_13_gram3_run0 0 0 1 2 (91611540559708) false = box12272_13_gram3_left := by decide +kernel

private def box12272_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_13_gram3_run0 0 0 1 2 (91611540559708) true).map Grid.toRows)
private def box12272_13_gram3_right : Option (Grid 12) := box12272_13_gram3_rightRows.map Grid.ofRows
private theorem box12272_13_gram3_right_eq : splitChild? row12272Orientation.signs box12272_13_gram3_run0 0 0 1 2 (91611540559708) true = box12272_13_gram3_right := by decide +kernel

private def box12272_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_13_gram3_left.bind (run row12272Orientation.signs 1 0x3210))).map Grid.toRows)
private def box12272_13_gram4_run0 : Option (Grid 12) := box12272_13_gram4_run0Rows.map Grid.ofRows
private theorem box12272_13_gram4_run0_eq : (box12272_13_gram3_left.bind (run row12272Orientation.signs 1 0x3210)) = box12272_13_gram4_run0 := by decide +kernel

private theorem box12272_13_gram4_run : box12272_13_gram3_left.bind (run row12272Orientation.signs 1 0x3210) = box12272_13_gram4_run0 :=
  box12272_13_gram4_run0_eq

private def box12272_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_13_gram4_run0 0 0 0 9 (-135893184197596) false).map Grid.toRows)
private def box12272_13_gram4_left : Option (Grid 12) := box12272_13_gram4_leftRows.map Grid.ofRows
private theorem box12272_13_gram4_left_eq : splitChild? row12272Orientation.signs box12272_13_gram4_run0 0 0 0 9 (-135893184197596) false = box12272_13_gram4_left := by decide +kernel

private def box12272_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_13_gram4_run0 0 0 0 9 (-135893184197596) true).map Grid.toRows)
private def box12272_13_gram4_right : Option (Grid 12) := box12272_13_gram4_rightRows.map Grid.ofRows
private theorem box12272_13_gram4_right_eq : splitChild? row12272Orientation.signs box12272_13_gram4_run0 0 0 0 9 (-135893184197596) true = box12272_13_gram4_right := by decide +kernel

private def box12272_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_13_gram4_left.bind (run row12272Orientation.signs 4 0x9062923193106093))).map Grid.toRows)
private def box12272_13_gram5_run0 : Option (Grid 12) := box12272_13_gram5_run0Rows.map Grid.ofRows
private theorem box12272_13_gram5_run0_eq : (box12272_13_gram4_left.bind (run row12272Orientation.signs 4 0x9062923193106093)) = box12272_13_gram5_run0 := by decide +kernel

private theorem box12272_13_gram5_run : box12272_13_gram4_left.bind (run row12272Orientation.signs 4 0x9062923193106093) = box12272_13_gram5_run0 :=
  box12272_13_gram5_run0_eq

def box12272_13_gram5 : Tree 12 := .close 4 0x9062923193106093
private theorem box12272_13_gram5_checked : box12272_13_gram5.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box12272_13_gram5_run (by decide +kernel)

private def box12272_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_13_gram4_right.bind (run row12272Orientation.signs 2 0x431040a9))).map Grid.toRows)
private def box12272_13_gram6_run0 : Option (Grid 12) := box12272_13_gram6_run0Rows.map Grid.ofRows
private theorem box12272_13_gram6_run0_eq : (box12272_13_gram4_right.bind (run row12272Orientation.signs 2 0x431040a9)) = box12272_13_gram6_run0 := by decide +kernel

private theorem box12272_13_gram6_run : box12272_13_gram4_right.bind (run row12272Orientation.signs 2 0x431040a9) = box12272_13_gram6_run0 :=
  box12272_13_gram6_run0_eq

private def box12272_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_13_gram6_run0 0 0 1 9 (59646916331018) false).map Grid.toRows)
private def box12272_13_gram6_left : Option (Grid 12) := box12272_13_gram6_leftRows.map Grid.ofRows
private theorem box12272_13_gram6_left_eq : splitChild? row12272Orientation.signs box12272_13_gram6_run0 0 0 1 9 (59646916331018) false = box12272_13_gram6_left := by decide +kernel

private def box12272_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_13_gram6_run0 0 0 1 9 (59646916331018) true).map Grid.toRows)
private def box12272_13_gram6_right : Option (Grid 12) := box12272_13_gram6_rightRows.map Grid.ofRows
private theorem box12272_13_gram6_right_eq : splitChild? row12272Orientation.signs box12272_13_gram6_run0 0 0 1 9 (59646916331018) true = box12272_13_gram6_right := by decide +kernel

private def box12272_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_13_gram6_left.bind (run row12272Orientation.signs 32 0x973272a1a791a291329192319721932132a0a240a14042302130a3203210a296a69363727291329172619341213061204310321061a97296a394a094a6933291934192314031a240a140423021304310a394a0943291934142314031431040314310421040316194a39143919731))).map Grid.toRows)
private def box12272_13_gram7_run0 : Option (Grid 12) := box12272_13_gram7_run0Rows.map Grid.ofRows
private theorem box12272_13_gram7_run0_eq : (box12272_13_gram6_left.bind (run row12272Orientation.signs 32 0x973272a1a791a291329192319721932132a0a240a14042302130a3203210a296a69363727291329172619341213061204310321061a97296a394a094a6933291934192314031a240a140423021304310a394a0943291934142314031431040314310421040316194a39143919731)) = box12272_13_gram7_run0 := by decide +kernel

private def box12272_13_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_13_gram7_run0.bind (run row12272Orientation.signs 23 0x973272a1a791a291329192319721932132a0a240a14042302130a3203210a296a693637272913291726193412130))).map Grid.toRows)
private def box12272_13_gram7_run32 : Option (Grid 12) := box12272_13_gram7_run32Rows.map Grid.ofRows
private theorem box12272_13_gram7_run32_eq : (box12272_13_gram7_run0.bind (run row12272Orientation.signs 23 0x973272a1a791a291329192319721932132a0a240a14042302130a3203210a296a693637272913291726193412130)) = box12272_13_gram7_run32 := by decide +kernel

private theorem box12272_13_gram7_run : box12272_13_gram6_left.bind (run row12272Orientation.signs 55 0x973272a1a791a291329192319721932132a0a240a14042302130a3203210a296a69363727291329172619341213061204310321061a97296a394a094a6933291934192314031a240a140423021304310a394a0943291934142314031431040314310421040316194a39143919731) = box12272_13_gram7_run32 :=
  run_from_eq row12272Orientation.signs 32 23 0x973272a1a791a291329192319721932132a0a240a14042302130a3203210a296a69363727291329172619341213061204310321061a97296a394a094a6933291934192314031a240a140423021304310a394a0943291934142314031431040314310421040316194a39143919731 box12272_13_gram7_run0_eq (box12272_13_gram7_run32_eq)

def box12272_13_gram7 : Tree 12 := .close 55 0x973272a1a791a291329192319721932132a0a240a14042302130a3203210a296a69363727291329172619341213061204310321061a97296a394a094a6933291934192314031a240a140423021304310a394a0943291934142314031431040314310421040316194a39143919731
private theorem box12272_13_gram7_checked : box12272_13_gram7.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box12272_13_gram7_run (by decide +kernel)

private def box12272_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_13_gram6_right.bind (run row12272Orientation.signs 8 0x61a9a693a3917296a394a19492319310))).map Grid.toRows)
private def box12272_13_gram8_run0 : Option (Grid 12) := box12272_13_gram8_run0Rows.map Grid.ofRows
private theorem box12272_13_gram8_run0_eq : (box12272_13_gram6_right.bind (run row12272Orientation.signs 8 0x61a9a693a3917296a394a19492319310)) = box12272_13_gram8_run0 := by decide +kernel

private theorem box12272_13_gram8_run : box12272_13_gram6_right.bind (run row12272Orientation.signs 8 0x61a9a693a3917296a394a19492319310) = box12272_13_gram8_run0 :=
  box12272_13_gram8_run0_eq

private def box12272_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_13_gram8_run0 0 0 1 2 (59646916331018) false).map Grid.toRows)
private def box12272_13_gram8_left : Option (Grid 12) := box12272_13_gram8_leftRows.map Grid.ofRows
private theorem box12272_13_gram8_left_eq : splitChild? row12272Orientation.signs box12272_13_gram8_run0 0 0 1 2 (59646916331018) false = box12272_13_gram8_left := by decide +kernel

private def box12272_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_13_gram8_run0 0 0 1 2 (59646916331018) true).map Grid.toRows)
private def box12272_13_gram8_right : Option (Grid 12) := box12272_13_gram8_rightRows.map Grid.ofRows
private theorem box12272_13_gram8_right_eq : splitChild? row12272Orientation.signs box12272_13_gram8_run0 0 0 1 2 (59646916331018) true = box12272_13_gram8_right := by decide +kernel

private def box12272_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_13_gram8_left.bind (run row12272Orientation.signs 9 0x2173716272a1a29132917261923161203210))).map Grid.toRows)
private def box12272_13_gram9_run0 : Option (Grid 12) := box12272_13_gram9_run0Rows.map Grid.ofRows
private theorem box12272_13_gram9_run0_eq : (box12272_13_gram8_left.bind (run row12272Orientation.signs 9 0x2173716272a1a29132917261923161203210)) = box12272_13_gram9_run0 := by decide +kernel

private theorem box12272_13_gram9_run : box12272_13_gram8_left.bind (run row12272Orientation.signs 9 0x2173716272a1a29132917261923161203210) = box12272_13_gram9_run0 :=
  box12272_13_gram9_run0_eq

def box12272_13_gram9 : Tree 12 := .close 9 0x2173716272a1a29132917261923161203210
private theorem box12272_13_gram9_checked : box12272_13_gram9.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box12272_13_gram9_run (by decide +kernel)

private def box12272_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_13_gram8_right.bind (run row12272Orientation.signs 4 0x9062603292313210))).map Grid.toRows)
private def box12272_13_gram10_run0 : Option (Grid 12) := box12272_13_gram10_run0Rows.map Grid.ofRows
private theorem box12272_13_gram10_run0_eq : (box12272_13_gram8_right.bind (run row12272Orientation.signs 4 0x9062603292313210)) = box12272_13_gram10_run0 := by decide +kernel

private theorem box12272_13_gram10_run : box12272_13_gram8_right.bind (run row12272Orientation.signs 4 0x9062603292313210) = box12272_13_gram10_run0 :=
  box12272_13_gram10_run0_eq

def box12272_13_gram10 : Tree 12 := .close 4 0x9062603292313210
private theorem box12272_13_gram10_checked : box12272_13_gram10.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box12272_13_gram10_run (by decide +kernel)

def box12272_13_gram8 : Tree 12 := .split 8 0x61a9a693a3917296a394a19492319310 1 2 (59646916331018) box12272_13_gram9 box12272_13_gram10
private theorem box12272_13_gram8_checked : box12272_13_gram8.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box12272_13_gram8_run box12272_13_gram8_left_eq box12272_13_gram8_right_eq box12272_13_gram9_checked box12272_13_gram10_checked

def box12272_13_gram6 : Tree 12 := .split 2 0x431040a9 1 9 (59646916331018) box12272_13_gram7 box12272_13_gram8
private theorem box12272_13_gram6_checked : box12272_13_gram6.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box12272_13_gram6_run box12272_13_gram6_left_eq box12272_13_gram6_right_eq box12272_13_gram7_checked box12272_13_gram8_checked

def box12272_13_gram4 : Tree 12 := .split 1 0x3210 0 9 (-135893184197596) box12272_13_gram5 box12272_13_gram6
private theorem box12272_13_gram4_checked : box12272_13_gram4.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box12272_13_gram4_run box12272_13_gram4_left_eq box12272_13_gram4_right_eq box12272_13_gram5_checked box12272_13_gram6_checked

private def box12272_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_13_gram3_right.bind (run row12272Orientation.signs 10 0x9062603292319310321090626032923021303210))).map Grid.toRows)
private def box12272_13_gram11_run0 : Option (Grid 12) := box12272_13_gram11_run0Rows.map Grid.ofRows
private theorem box12272_13_gram11_run0_eq : (box12272_13_gram3_right.bind (run row12272Orientation.signs 10 0x9062603292319310321090626032923021303210)) = box12272_13_gram11_run0 := by decide +kernel

private theorem box12272_13_gram11_run : box12272_13_gram3_right.bind (run row12272Orientation.signs 10 0x9062603292319310321090626032923021303210) = box12272_13_gram11_run0 :=
  box12272_13_gram11_run0_eq

def box12272_13_gram11 : Tree 12 := .close 10 0x9062603292319310321090626032923021303210
private theorem box12272_13_gram11_checked : box12272_13_gram11.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box12272_13_gram11_run (by decide +kernel)

def box12272_13_gram3 : Tree 12 := .split 1 0x6194 1 2 (91611540559708) box12272_13_gram4 box12272_13_gram11
private theorem box12272_13_gram3_checked : box12272_13_gram3.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box12272_13_gram3_run box12272_13_gram3_left_eq box12272_13_gram3_right_eq box12272_13_gram4_checked box12272_13_gram11_checked

private def box12272_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_13_gram2_right.bind (run row12272Orientation.signs 32 0x6130631061a960a9a096a69463946390643060a9a0966394a693a0934093a391439163716190931061a960a991a4a194a67190316190931061a960a991a4a194a693a3919031931091a4a394a194619443919031931091a4a194))).map Grid.toRows)
private def box12272_13_gram12_run0 : Option (Grid 12) := box12272_13_gram12_run0Rows.map Grid.ofRows
private theorem box12272_13_gram12_run0_eq : (box12272_13_gram2_right.bind (run row12272Orientation.signs 32 0x6130631061a960a9a096a69463946390643060a9a0966394a693a0934093a391439163716190931061a960a991a4a194a67190316190931061a960a991a4a194a693a3919031931091a4a394a194619443919031931091a4a194)) = box12272_13_gram12_run0 := by decide +kernel

private def box12272_13_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_13_gram12_run0.bind (run row12272Orientation.signs 13 0x6130631061a960a9a096a69463946390643060a9a0966394a693))).map Grid.toRows)
private def box12272_13_gram12_run32 : Option (Grid 12) := box12272_13_gram12_run32Rows.map Grid.ofRows
private theorem box12272_13_gram12_run32_eq : (box12272_13_gram12_run0.bind (run row12272Orientation.signs 13 0x6130631061a960a9a096a69463946390643060a9a0966394a693)) = box12272_13_gram12_run32 := by decide +kernel

private theorem box12272_13_gram12_run : box12272_13_gram2_right.bind (run row12272Orientation.signs 45 0x6130631061a960a9a096a69463946390643060a9a0966394a693a0934093a391439163716190931061a960a991a4a194a67190316190931061a960a991a4a194a693a3919031931091a4a394a194619443919031931091a4a194) = box12272_13_gram12_run32 :=
  run_from_eq row12272Orientation.signs 32 13 0x6130631061a960a9a096a69463946390643060a9a0966394a693a0934093a391439163716190931061a960a991a4a194a67190316190931061a960a991a4a194a693a3919031931091a4a394a194619443919031931091a4a194 box12272_13_gram12_run0_eq (box12272_13_gram12_run32_eq)

def box12272_13_gram12 : Tree 12 := .close 45 0x6130631061a960a9a096a69463946390643060a9a0966394a693a0934093a391439163716190931061a960a991a4a194a67190316190931061a960a991a4a194a693a3919031931091a4a394a194619443919031931091a4a194
private theorem box12272_13_gram12_checked : box12272_13_gram12.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_gram2_right = true :=
  Tree.checkToFrom_close_eq box12272_13_gram12_run (by decide +kernel)

def box12272_13_gram2 : Tree 12 := .split 1 0xa098 1 9 (91611540559708) box12272_13_gram3 box12272_13_gram12
private theorem box12272_13_gram2_checked : box12272_13_gram2.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box12272_13_gram2_run box12272_13_gram2_left_eq box12272_13_gram2_right_eq box12272_13_gram3_checked box12272_13_gram12_checked

private theorem box12272_13_gram13_run : box12272_13_gram1_right.bind (run row12272Orientation.signs 0 0x0) = box12272_13_gram1_right :=
  run_from_zero row12272Orientation.signs 0 box12272_13_gram1_right

private def box12272_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_13_gram1_right 0 0 1 9 (91611540559708) false).map Grid.toRows)
private def box12272_13_gram13_left : Option (Grid 12) := box12272_13_gram13_leftRows.map Grid.ofRows
private theorem box12272_13_gram13_left_eq : splitChild? row12272Orientation.signs box12272_13_gram1_right 0 0 1 9 (91611540559708) false = box12272_13_gram13_left := by decide +kernel

private def box12272_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_13_gram1_right 0 0 1 9 (91611540559708) true).map Grid.toRows)
private def box12272_13_gram13_right : Option (Grid 12) := box12272_13_gram13_rightRows.map Grid.ofRows
private theorem box12272_13_gram13_right_eq : splitChild? row12272Orientation.signs box12272_13_gram1_right 0 0 1 9 (91611540559708) true = box12272_13_gram13_right := by decide +kernel

private def box12272_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_13_gram13_left.bind (run row12272Orientation.signs 9 0x40314310403143104031a194619443919371))).map Grid.toRows)
private def box12272_13_gram14_run0 : Option (Grid 12) := box12272_13_gram14_run0Rows.map Grid.ofRows
private theorem box12272_13_gram14_run0_eq : (box12272_13_gram13_left.bind (run row12272Orientation.signs 9 0x40314310403143104031a194619443919371)) = box12272_13_gram14_run0 := by decide +kernel

private theorem box12272_13_gram14_run : box12272_13_gram13_left.bind (run row12272Orientation.signs 9 0x40314310403143104031a194619443919371) = box12272_13_gram14_run0 :=
  box12272_13_gram14_run0_eq

private def box12272_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_13_gram14_run0 0 0 1 2 (91611540559708) false).map Grid.toRows)
private def box12272_13_gram14_left : Option (Grid 12) := box12272_13_gram14_leftRows.map Grid.ofRows
private theorem box12272_13_gram14_left_eq : splitChild? row12272Orientation.signs box12272_13_gram14_run0 0 0 1 2 (91611540559708) false = box12272_13_gram14_left := by decide +kernel

private def box12272_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_13_gram14_run0 0 0 1 2 (91611540559708) true).map Grid.toRows)
private def box12272_13_gram14_right : Option (Grid 12) := box12272_13_gram14_rightRows.map Grid.ofRows
private theorem box12272_13_gram14_right_eq : splitChild? row12272Orientation.signs box12272_13_gram14_run0 0 0 1 2 (91611540559708) true = box12272_13_gram14_right := by decide +kernel

private def box12272_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_13_gram14_left.bind (run row12272Orientation.signs 4 0x4310403161204310))).map Grid.toRows)
private def box12272_13_gram15_run0 : Option (Grid 12) := box12272_13_gram15_run0Rows.map Grid.ofRows
private theorem box12272_13_gram15_run0_eq : (box12272_13_gram14_left.bind (run row12272Orientation.signs 4 0x4310403161204310)) = box12272_13_gram15_run0 := by decide +kernel

private theorem box12272_13_gram15_run : box12272_13_gram14_left.bind (run row12272Orientation.signs 4 0x4310403161204310) = box12272_13_gram15_run0 :=
  box12272_13_gram15_run0_eq

private def box12272_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_13_gram15_run0 0 0 0 9 (-61162821242749) false).map Grid.toRows)
private def box12272_13_gram15_left : Option (Grid 12) := box12272_13_gram15_leftRows.map Grid.ofRows
private theorem box12272_13_gram15_left_eq : splitChild? row12272Orientation.signs box12272_13_gram15_run0 0 0 0 9 (-61162821242749) false = box12272_13_gram15_left := by decide +kernel

private def box12272_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_13_gram15_run0 0 0 0 9 (-61162821242749) true).map Grid.toRows)
private def box12272_13_gram15_right : Option (Grid 12) := box12272_13_gram15_rightRows.map Grid.ofRows
private theorem box12272_13_gram15_right_eq : splitChild? row12272Orientation.signs box12272_13_gram15_run0 0 0 0 9 (-61162821242749) true = box12272_13_gram15_right := by decide +kernel

private theorem box12272_13_gram16_run : box12272_13_gram15_left.bind (run row12272Orientation.signs 0 0x0) = box12272_13_gram15_left :=
  run_from_zero row12272Orientation.signs 0 box12272_13_gram15_left

private def box12272_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_13_gram15_left 0 0 1 9 (59646916331018) false).map Grid.toRows)
private def box12272_13_gram16_left : Option (Grid 12) := box12272_13_gram16_leftRows.map Grid.ofRows
private theorem box12272_13_gram16_left_eq : splitChild? row12272Orientation.signs box12272_13_gram15_left 0 0 1 9 (59646916331018) false = box12272_13_gram16_left := by decide +kernel

private def box12272_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_13_gram15_left 0 0 1 9 (59646916331018) true).map Grid.toRows)
private def box12272_13_gram16_right : Option (Grid 12) := box12272_13_gram16_rightRows.map Grid.ofRows
private theorem box12272_13_gram16_right_eq : splitChild? row12272Orientation.signs box12272_13_gram15_left 0 0 1 9 (59646916331018) true = box12272_13_gram16_right := by decide +kernel

private def box12272_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_13_gram16_left.bind (run row12272Orientation.signs 8 0x90414031431040314310403143919310))).map Grid.toRows)
private def box12272_13_gram17_run0 : Option (Grid 12) := box12272_13_gram17_run0Rows.map Grid.ofRows
private theorem box12272_13_gram17_run0_eq : (box12272_13_gram16_left.bind (run row12272Orientation.signs 8 0x90414031431040314310403143919310)) = box12272_13_gram17_run0 := by decide +kernel

private theorem box12272_13_gram17_run : box12272_13_gram16_left.bind (run row12272Orientation.signs 8 0x90414031431040314310403143919310) = box12272_13_gram17_run0 :=
  box12272_13_gram17_run0_eq

def box12272_13_gram17 : Tree 12 := .close 8 0x90414031431040314310403143919310
private theorem box12272_13_gram17_checked : box12272_13_gram17.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box12272_13_gram17_run (by decide +kernel)

private def box12272_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_13_gram16_right.bind (run row12272Orientation.signs 6 0xa3414310a2914031a1944391))).map Grid.toRows)
private def box12272_13_gram18_run0 : Option (Grid 12) := box12272_13_gram18_run0Rows.map Grid.ofRows
private theorem box12272_13_gram18_run0_eq : (box12272_13_gram16_right.bind (run row12272Orientation.signs 6 0xa3414310a2914031a1944391)) = box12272_13_gram18_run0 := by decide +kernel

private theorem box12272_13_gram18_run : box12272_13_gram16_right.bind (run row12272Orientation.signs 6 0xa3414310a2914031a1944391) = box12272_13_gram18_run0 :=
  box12272_13_gram18_run0_eq

private def box12272_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_13_gram18_run0 0 0 1 2 (59646916331018) false).map Grid.toRows)
private def box12272_13_gram18_left : Option (Grid 12) := box12272_13_gram18_leftRows.map Grid.ofRows
private theorem box12272_13_gram18_left_eq : splitChild? row12272Orientation.signs box12272_13_gram18_run0 0 0 1 2 (59646916331018) false = box12272_13_gram18_left := by decide +kernel

private def box12272_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_13_gram18_run0 0 0 1 2 (59646916331018) true).map Grid.toRows)
private def box12272_13_gram18_right : Option (Grid 12) := box12272_13_gram18_rightRows.map Grid.ofRows
private theorem box12272_13_gram18_right_eq : splitChild? row12272Orientation.signs box12272_13_gram18_run0 0 0 1 2 (59646916331018) true = box12272_13_gram18_right := by decide +kernel

private def box12272_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_13_gram18_left.bind (run row12272Orientation.signs 10 0x61a9a6934031a321a29197319231932161203210))).map Grid.toRows)
private def box12272_13_gram19_run0 : Option (Grid 12) := box12272_13_gram19_run0Rows.map Grid.ofRows
private theorem box12272_13_gram19_run0_eq : (box12272_13_gram18_left.bind (run row12272Orientation.signs 10 0x61a9a6934031a321a29197319231932161203210)) = box12272_13_gram19_run0 := by decide +kernel

private theorem box12272_13_gram19_run : box12272_13_gram18_left.bind (run row12272Orientation.signs 10 0x61a9a6934031a321a29197319231932161203210) = box12272_13_gram19_run0 :=
  box12272_13_gram19_run0_eq

private def box12272_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_13_gram19_run0 0 0 0 9 (-82398780694608) false).map Grid.toRows)
private def box12272_13_gram19_left : Option (Grid 12) := box12272_13_gram19_leftRows.map Grid.ofRows
private theorem box12272_13_gram19_left_eq : splitChild? row12272Orientation.signs box12272_13_gram19_run0 0 0 0 9 (-82398780694608) false = box12272_13_gram19_left := by decide +kernel

private def box12272_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_13_gram19_run0 0 0 0 9 (-82398780694608) true).map Grid.toRows)
private def box12272_13_gram19_right : Option (Grid 12) := box12272_13_gram19_rightRows.map Grid.ofRows
private theorem box12272_13_gram19_right_eq : splitChild? row12272Orientation.signs box12272_13_gram19_run0 0 0 0 9 (-82398780694608) true = box12272_13_gram19_right := by decide +kernel

private def box12272_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_13_gram19_left.bind (run row12272Orientation.signs 17 0x716272a1a291927172619721a21061a9a296a693a0937261a3217296a29392319310))).map Grid.toRows)
private def box12272_13_gram20_run0 : Option (Grid 12) := box12272_13_gram20_run0Rows.map Grid.ofRows
private theorem box12272_13_gram20_run0_eq : (box12272_13_gram19_left.bind (run row12272Orientation.signs 17 0x716272a1a291927172619721a21061a9a296a693a0937261a3217296a29392319310)) = box12272_13_gram20_run0 := by decide +kernel

private theorem box12272_13_gram20_run : box12272_13_gram19_left.bind (run row12272Orientation.signs 17 0x716272a1a291927172619721a21061a9a296a693a0937261a3217296a29392319310) = box12272_13_gram20_run0 :=
  box12272_13_gram20_run0_eq

def box12272_13_gram20 : Tree 12 := .close 17 0x716272a1a291927172619721a21061a9a296a693a0937261a3217296a29392319310
private theorem box12272_13_gram20_checked : box12272_13_gram20.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box12272_13_gram20_run (by decide +kernel)

private def box12272_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_13_gram19_right.bind (run row12272Orientation.signs 18 0xa271a2617261a2414231421061a9a697a296a69397a1a791439197319231403193104310))).map Grid.toRows)
private def box12272_13_gram21_run0 : Option (Grid 12) := box12272_13_gram21_run0Rows.map Grid.ofRows
private theorem box12272_13_gram21_run0_eq : (box12272_13_gram19_right.bind (run row12272Orientation.signs 18 0xa271a2617261a2414231421061a9a697a296a69397a1a791439197319231403193104310)) = box12272_13_gram21_run0 := by decide +kernel

private theorem box12272_13_gram21_run : box12272_13_gram19_right.bind (run row12272Orientation.signs 18 0xa271a2617261a2414231421061a9a697a296a69397a1a791439197319231403193104310) = box12272_13_gram21_run0 :=
  box12272_13_gram21_run0_eq

def box12272_13_gram21 : Tree 12 := .close 18 0xa271a2617261a2414231421061a9a697a296a69397a1a791439197319231403193104310
private theorem box12272_13_gram21_checked : box12272_13_gram21.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box12272_13_gram21_run (by decide +kernel)

def box12272_13_gram19 : Tree 12 := .split 10 0x61a9a6934031a321a29197319231932161203210 0 9 (-82398780694608) box12272_13_gram20 box12272_13_gram21
private theorem box12272_13_gram19_checked : box12272_13_gram19.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box12272_13_gram19_run box12272_13_gram19_left_eq box12272_13_gram19_right_eq box12272_13_gram20_checked box12272_13_gram21_checked

private def box12272_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_13_gram18_right.bind (run row12272Orientation.signs 14 0x62a1a691a291a27192617261612061a9a693a29360329231a3213210))).map Grid.toRows)
private def box12272_13_gram22_run0 : Option (Grid 12) := box12272_13_gram22_run0Rows.map Grid.ofRows
private theorem box12272_13_gram22_run0_eq : (box12272_13_gram18_right.bind (run row12272Orientation.signs 14 0x62a1a691a291a27192617261612061a9a693a29360329231a3213210)) = box12272_13_gram22_run0 := by decide +kernel

private theorem box12272_13_gram22_run : box12272_13_gram18_right.bind (run row12272Orientation.signs 14 0x62a1a691a291a27192617261612061a9a693a29360329231a3213210) = box12272_13_gram22_run0 :=
  box12272_13_gram22_run0_eq

def box12272_13_gram22 : Tree 12 := .close 14 0x62a1a691a291a27192617261612061a9a693a29360329231a3213210
private theorem box12272_13_gram22_checked : box12272_13_gram22.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box12272_13_gram22_run (by decide +kernel)

def box12272_13_gram18 : Tree 12 := .split 6 0xa3414310a2914031a1944391 1 2 (59646916331018) box12272_13_gram19 box12272_13_gram22
private theorem box12272_13_gram18_checked : box12272_13_gram18.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box12272_13_gram18_run box12272_13_gram18_left_eq box12272_13_gram18_right_eq box12272_13_gram19_checked box12272_13_gram22_checked

def box12272_13_gram16 : Tree 12 := .split 0 0x0 1 9 (59646916331018) box12272_13_gram17 box12272_13_gram18
private theorem box12272_13_gram16_checked : box12272_13_gram16.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box12272_13_gram16_run box12272_13_gram16_left_eq box12272_13_gram16_right_eq box12272_13_gram17_checked box12272_13_gram18_checked

private def box12272_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_13_gram15_right.bind (run row12272Orientation.signs 32 0x612061a921a7a296a794a194a6939172607297a172a1a27192717261a140a320a21061a9a2967296a794a0949764a69390419731403174907430a320931043107496a296a094a684439170919271904197314031849093104310a084a0419041403184904310403174a9a791439197319310))).map Grid.toRows)
private def box12272_13_gram23_run0 : Option (Grid 12) := box12272_13_gram23_run0Rows.map Grid.ofRows
private theorem box12272_13_gram23_run0_eq : (box12272_13_gram15_right.bind (run row12272Orientation.signs 32 0x612061a921a7a296a794a194a6939172607297a172a1a27192717261a140a320a21061a9a2967296a794a0949764a69390419731403174907430a320931043107496a296a094a684439170919271904197314031849093104310a084a0419041403184904310403174a9a791439197319310)) = box12272_13_gram23_run0 := by decide +kernel

private def box12272_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_13_gram23_run0.bind (run row12272Orientation.signs 25 0x612061a921a7a296a794a194a6939172607297a172a1a27192717261a140a320a21061a9a2967296a794a0949764a6939041))).map Grid.toRows)
private def box12272_13_gram23_run32 : Option (Grid 12) := box12272_13_gram23_run32Rows.map Grid.ofRows
private theorem box12272_13_gram23_run32_eq : (box12272_13_gram23_run0.bind (run row12272Orientation.signs 25 0x612061a921a7a296a794a194a6939172607297a172a1a27192717261a140a320a21061a9a2967296a794a0949764a6939041)) = box12272_13_gram23_run32 := by decide +kernel

private theorem box12272_13_gram23_run : box12272_13_gram15_right.bind (run row12272Orientation.signs 57 0x612061a921a7a296a794a194a6939172607297a172a1a27192717261a140a320a21061a9a2967296a794a0949764a69390419731403174907430a320931043107496a296a094a684439170919271904197314031849093104310a084a0419041403184904310403174a9a791439197319310) = box12272_13_gram23_run32 :=
  run_from_eq row12272Orientation.signs 32 25 0x612061a921a7a296a794a194a6939172607297a172a1a27192717261a140a320a21061a9a2967296a794a0949764a69390419731403174907430a320931043107496a296a094a684439170919271904197314031849093104310a084a0419041403184904310403174a9a791439197319310 box12272_13_gram23_run0_eq (box12272_13_gram23_run32_eq)

def box12272_13_gram23 : Tree 12 := .close 57 0x612061a921a7a296a794a194a6939172607297a172a1a27192717261a140a320a21061a9a2967296a794a0949764a69390419731403174907430a320931043107496a296a094a684439170919271904197314031849093104310a084a0419041403184904310403174a9a791439197319310
private theorem box12272_13_gram23_checked : box12272_13_gram23.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box12272_13_gram23_run (by decide +kernel)

def box12272_13_gram15 : Tree 12 := .split 4 0x4310403161204310 0 9 (-61162821242749) box12272_13_gram16 box12272_13_gram23
private theorem box12272_13_gram15_checked : box12272_13_gram15.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box12272_13_gram15_run box12272_13_gram15_left_eq box12272_13_gram15_right_eq box12272_13_gram16_checked box12272_13_gram23_checked

private def box12272_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_13_gram14_right.bind (run row12272Orientation.signs 27 0x934143214293426393419231632143212130612032104263603263214321213061204310321060324291923140312130431042103210))).map Grid.toRows)
private def box12272_13_gram24_run0 : Option (Grid 12) := box12272_13_gram24_run0Rows.map Grid.ofRows
private theorem box12272_13_gram24_run0_eq : (box12272_13_gram14_right.bind (run row12272Orientation.signs 27 0x934143214293426393419231632143212130612032104263603263214321213061204310321060324291923140312130431042103210)) = box12272_13_gram24_run0 := by decide +kernel

private theorem box12272_13_gram24_run : box12272_13_gram14_right.bind (run row12272Orientation.signs 27 0x934143214293426393419231632143212130612032104263603263214321213061204310321060324291923140312130431042103210) = box12272_13_gram24_run0 :=
  box12272_13_gram24_run0_eq

def box12272_13_gram24 : Tree 12 := .close 27 0x934143214293426393419231632143212130612032104263603263214321213061204310321060324291923140312130431042103210
private theorem box12272_13_gram24_checked : box12272_13_gram24.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box12272_13_gram24_run (by decide +kernel)

def box12272_13_gram14 : Tree 12 := .split 9 0x40314310403143104031a194619443919371 1 2 (91611540559708) box12272_13_gram15 box12272_13_gram24
private theorem box12272_13_gram14_checked : box12272_13_gram14.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box12272_13_gram14_run box12272_13_gram14_left_eq box12272_13_gram14_right_eq box12272_13_gram15_checked box12272_13_gram24_checked

private def box12272_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_13_gram13_right.bind (run row12272Orientation.signs 12 0x91a4a1946194a2919371a34191a4a1944391937191a4a194))).map Grid.toRows)
private def box12272_13_gram25_run0 : Option (Grid 12) := box12272_13_gram25_run0Rows.map Grid.ofRows
private theorem box12272_13_gram25_run0_eq : (box12272_13_gram13_right.bind (run row12272Orientation.signs 12 0x91a4a1946194a2919371a34191a4a1944391937191a4a194)) = box12272_13_gram25_run0 := by decide +kernel

private theorem box12272_13_gram25_run : box12272_13_gram13_right.bind (run row12272Orientation.signs 12 0x91a4a1946194a2919371a34191a4a1944391937191a4a194) = box12272_13_gram25_run0 :=
  box12272_13_gram25_run0_eq

private def box12272_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_13_gram25_run0 0 0 1 2 (91611540559708) false).map Grid.toRows)
private def box12272_13_gram25_left : Option (Grid 12) := box12272_13_gram25_leftRows.map Grid.ofRows
private theorem box12272_13_gram25_left_eq : splitChild? row12272Orientation.signs box12272_13_gram25_run0 0 0 1 2 (91611540559708) false = box12272_13_gram25_left := by decide +kernel

private def box12272_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_13_gram25_run0 0 0 1 2 (91611540559708) true).map Grid.toRows)
private def box12272_13_gram25_right : Option (Grid 12) := box12272_13_gram25_rightRows.map Grid.ofRows
private theorem box12272_13_gram25_right_eq : splitChild? row12272Orientation.signs box12272_13_gram25_run0 0 0 1 2 (91611540559708) true = box12272_13_gram25_right := by decide +kernel

private def box12272_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_13_gram25_left.bind (run row12272Orientation.signs 1 0x3210))).map Grid.toRows)
private def box12272_13_gram26_run0 : Option (Grid 12) := box12272_13_gram26_run0Rows.map Grid.ofRows
private theorem box12272_13_gram26_run0_eq : (box12272_13_gram25_left.bind (run row12272Orientation.signs 1 0x3210)) = box12272_13_gram26_run0 := by decide +kernel

private theorem box12272_13_gram26_run : box12272_13_gram25_left.bind (run row12272Orientation.signs 1 0x3210) = box12272_13_gram26_run0 :=
  box12272_13_gram26_run0_eq

private def box12272_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_13_gram26_run0 0 0 0 9 (-61162821242749) false).map Grid.toRows)
private def box12272_13_gram26_left : Option (Grid 12) := box12272_13_gram26_leftRows.map Grid.ofRows
private theorem box12272_13_gram26_left_eq : splitChild? row12272Orientation.signs box12272_13_gram26_run0 0 0 0 9 (-61162821242749) false = box12272_13_gram26_left := by decide +kernel

private def box12272_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_13_gram26_run0 0 0 0 9 (-61162821242749) true).map Grid.toRows)
private def box12272_13_gram26_right : Option (Grid 12) := box12272_13_gram26_rightRows.map Grid.ofRows
private theorem box12272_13_gram26_right_eq : splitChild? row12272Orientation.signs box12272_13_gram26_run0 0 0 0 9 (-61162821242749) true = box12272_13_gram26_right := by decide +kernel

private def box12272_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_13_gram26_left.bind (run row12272Orientation.signs 3 0xa29192319310))).map Grid.toRows)
private def box12272_13_gram27_run0 : Option (Grid 12) := box12272_13_gram27_run0Rows.map Grid.ofRows
private theorem box12272_13_gram27_run0_eq : (box12272_13_gram26_left.bind (run row12272Orientation.signs 3 0xa29192319310)) = box12272_13_gram27_run0 := by decide +kernel

private theorem box12272_13_gram27_run : box12272_13_gram26_left.bind (run row12272Orientation.signs 3 0xa29192319310) = box12272_13_gram27_run0 :=
  box12272_13_gram27_run0_eq

private def box12272_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_13_gram27_run0 0 0 1 2 (59646916331018) false).map Grid.toRows)
private def box12272_13_gram27_left : Option (Grid 12) := box12272_13_gram27_leftRows.map Grid.ofRows
private theorem box12272_13_gram27_left_eq : splitChild? row12272Orientation.signs box12272_13_gram27_run0 0 0 1 2 (59646916331018) false = box12272_13_gram27_left := by decide +kernel

private def box12272_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_13_gram27_run0 0 0 1 2 (59646916331018) true).map Grid.toRows)
private def box12272_13_gram27_right : Option (Grid 12) := box12272_13_gram27_rightRows.map Grid.ofRows
private theorem box12272_13_gram27_right_eq : splitChild? row12272Orientation.signs box12272_13_gram27_run0 0 0 1 2 (59646916331018) true = box12272_13_gram27_right := by decide +kernel

private def box12272_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_13_gram27_left.bind (run row12272Orientation.signs 10 0x716272a1a291923161a9a69393a1a32161203210))).map Grid.toRows)
private def box12272_13_gram28_run0 : Option (Grid 12) := box12272_13_gram28_run0Rows.map Grid.ofRows
private theorem box12272_13_gram28_run0_eq : (box12272_13_gram27_left.bind (run row12272Orientation.signs 10 0x716272a1a291923161a9a69393a1a32161203210)) = box12272_13_gram28_run0 := by decide +kernel

private theorem box12272_13_gram28_run : box12272_13_gram27_left.bind (run row12272Orientation.signs 10 0x716272a1a291923161a9a69393a1a32161203210) = box12272_13_gram28_run0 :=
  box12272_13_gram28_run0_eq

def box12272_13_gram28 : Tree 12 := .close 10 0x716272a1a291923161a9a69393a1a32161203210
private theorem box12272_13_gram28_checked : box12272_13_gram28.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_gram27_left = true :=
  Tree.checkToFrom_close_eq box12272_13_gram28_run (by decide +kernel)

private def box12272_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_13_gram27_right.bind (run row12272Orientation.signs 13 0xa271a2617261a621612061a9a296a693a29360329231a3213210))).map Grid.toRows)
private def box12272_13_gram29_run0 : Option (Grid 12) := box12272_13_gram29_run0Rows.map Grid.ofRows
private theorem box12272_13_gram29_run0_eq : (box12272_13_gram27_right.bind (run row12272Orientation.signs 13 0xa271a2617261a621612061a9a296a693a29360329231a3213210)) = box12272_13_gram29_run0 := by decide +kernel

private theorem box12272_13_gram29_run : box12272_13_gram27_right.bind (run row12272Orientation.signs 13 0xa271a2617261a621612061a9a296a693a29360329231a3213210) = box12272_13_gram29_run0 :=
  box12272_13_gram29_run0_eq

def box12272_13_gram29 : Tree 12 := .close 13 0xa271a2617261a621612061a9a296a693a29360329231a3213210
private theorem box12272_13_gram29_checked : box12272_13_gram29.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_gram27_right = true :=
  Tree.checkToFrom_close_eq box12272_13_gram29_run (by decide +kernel)

def box12272_13_gram27 : Tree 12 := .split 3 0xa29192319310 1 2 (59646916331018) box12272_13_gram28 box12272_13_gram29
private theorem box12272_13_gram27_checked : box12272_13_gram27.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_gram26_left = true :=
  Tree.checkToFrom_split_eq box12272_13_gram27_run box12272_13_gram27_left_eq box12272_13_gram27_right_eq box12272_13_gram28_checked box12272_13_gram29_checked

private def box12272_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_13_gram26_right.bind (run row12272Orientation.signs 6 0x749697a174a1a79197319310))).map Grid.toRows)
private def box12272_13_gram30_run0 : Option (Grid 12) := box12272_13_gram30_run0Rows.map Grid.ofRows
private theorem box12272_13_gram30_run0_eq : (box12272_13_gram26_right.bind (run row12272Orientation.signs 6 0x749697a174a1a79197319310)) = box12272_13_gram30_run0 := by decide +kernel

private theorem box12272_13_gram30_run : box12272_13_gram26_right.bind (run row12272Orientation.signs 6 0x749697a174a1a79197319310) = box12272_13_gram30_run0 :=
  box12272_13_gram30_run0_eq

def box12272_13_gram30 : Tree 12 := .close 6 0x749697a174a1a79197319310
private theorem box12272_13_gram30_checked : box12272_13_gram30.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box12272_13_gram30_run (by decide +kernel)

def box12272_13_gram26 : Tree 12 := .split 1 0x3210 0 9 (-61162821242749) box12272_13_gram27 box12272_13_gram30
private theorem box12272_13_gram26_checked : box12272_13_gram26.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_gram25_left = true :=
  Tree.checkToFrom_split_eq box12272_13_gram26_run box12272_13_gram26_left_eq box12272_13_gram26_right_eq box12272_13_gram27_checked box12272_13_gram30_checked

private def box12272_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_13_gram25_right.bind (run row12272Orientation.signs 18 0xa062a0326032a691a271726121306120321061a9a296a6936032a2919231a32121303210))).map Grid.toRows)
private def box12272_13_gram31_run0 : Option (Grid 12) := box12272_13_gram31_run0Rows.map Grid.ofRows
private theorem box12272_13_gram31_run0_eq : (box12272_13_gram25_right.bind (run row12272Orientation.signs 18 0xa062a0326032a691a271726121306120321061a9a296a6936032a2919231a32121303210)) = box12272_13_gram31_run0 := by decide +kernel

private theorem box12272_13_gram31_run : box12272_13_gram25_right.bind (run row12272Orientation.signs 18 0xa062a0326032a691a271726121306120321061a9a296a6936032a2919231a32121303210) = box12272_13_gram31_run0 :=
  box12272_13_gram31_run0_eq

def box12272_13_gram31 : Tree 12 := .close 18 0xa062a0326032a691a271726121306120321061a9a296a6936032a2919231a32121303210
private theorem box12272_13_gram31_checked : box12272_13_gram31.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box12272_13_gram31_run (by decide +kernel)

def box12272_13_gram25 : Tree 12 := .split 12 0x91a4a1946194a2919371a34191a4a1944391937191a4a194 1 2 (91611540559708) box12272_13_gram26 box12272_13_gram31
private theorem box12272_13_gram25_checked : box12272_13_gram25.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box12272_13_gram25_run box12272_13_gram25_left_eq box12272_13_gram25_right_eq box12272_13_gram26_checked box12272_13_gram31_checked

def box12272_13_gram13 : Tree 12 := .split 0 0x0 1 9 (91611540559708) box12272_13_gram14 box12272_13_gram25
private theorem box12272_13_gram13_checked : box12272_13_gram13.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box12272_13_gram13_run box12272_13_gram13_left_eq box12272_13_gram13_right_eq box12272_13_gram14_checked box12272_13_gram25_checked

def box12272_13_gram1 : Tree 12 := .split 0 0x0 0 9 (-103634740146466) box12272_13_gram2 box12272_13_gram13
private theorem box12272_13_gram1_checked : box12272_13_gram1.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box12272_13_gram1_run box12272_13_gram1_left_eq box12272_13_gram1_right_eq box12272_13_gram2_checked box12272_13_gram13_checked

private theorem box12272_13_gram32_run : box12272_13_gram0_right.bind (run row12272Orientation.signs 0 0x0) = box12272_13_gram0_right :=
  run_from_zero row12272Orientation.signs 0 box12272_13_gram0_right

private def box12272_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_13_gram0_right 0 0 0 9 (66252935468402) false).map Grid.toRows)
private def box12272_13_gram32_left : Option (Grid 12) := box12272_13_gram32_leftRows.map Grid.ofRows
private theorem box12272_13_gram32_left_eq : splitChild? row12272Orientation.signs box12272_13_gram0_right 0 0 0 9 (66252935468402) false = box12272_13_gram32_left := by decide +kernel

private def box12272_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_13_gram0_right 0 0 0 9 (66252935468402) true).map Grid.toRows)
private def box12272_13_gram32_right : Option (Grid 12) := box12272_13_gram32_rightRows.map Grid.ofRows
private theorem box12272_13_gram32_right_eq : splitChild? row12272Orientation.signs box12272_13_gram0_right 0 0 0 9 (66252935468402) true = box12272_13_gram32_right := by decide +kernel

private theorem box12272_13_gram33_run : box12272_13_gram32_left.bind (run row12272Orientation.signs 0 0x0) = box12272_13_gram32_left :=
  run_from_zero row12272Orientation.signs 0 box12272_13_gram32_left

private def box12272_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_13_gram32_left 0 0 1 9 (91611540559708) false).map Grid.toRows)
private def box12272_13_gram33_left : Option (Grid 12) := box12272_13_gram33_leftRows.map Grid.ofRows
private theorem box12272_13_gram33_left_eq : splitChild? row12272Orientation.signs box12272_13_gram32_left 0 0 1 9 (91611540559708) false = box12272_13_gram33_left := by decide +kernel

private def box12272_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_13_gram32_left 0 0 1 9 (91611540559708) true).map Grid.toRows)
private def box12272_13_gram33_right : Option (Grid 12) := box12272_13_gram33_rightRows.map Grid.ofRows
private theorem box12272_13_gram33_right_eq : splitChild? row12272Orientation.signs box12272_13_gram32_left 0 0 1 9 (91611540559708) true = box12272_13_gram33_right := by decide +kernel

private def box12272_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_13_gram33_left.bind (run row12272Orientation.signs 9 0x908180414031819091808193439193719310))).map Grid.toRows)
private def box12272_13_gram34_run0 : Option (Grid 12) := box12272_13_gram34_run0Rows.map Grid.ofRows
private theorem box12272_13_gram34_run0_eq : (box12272_13_gram33_left.bind (run row12272Orientation.signs 9 0x908180414031819091808193439193719310)) = box12272_13_gram34_run0 := by decide +kernel

private theorem box12272_13_gram34_run : box12272_13_gram33_left.bind (run row12272Orientation.signs 9 0x908180414031819091808193439193719310) = box12272_13_gram34_run0 :=
  box12272_13_gram34_run0_eq

def box12272_13_gram34 : Tree 12 := .close 9 0x908180414031819091808193439193719310
private theorem box12272_13_gram34_checked : box12272_13_gram34.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_gram33_left = true :=
  Tree.checkToFrom_close_eq box12272_13_gram34_run (by decide +kernel)

private def box12272_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_13_gram33_right.bind (run row12272Orientation.signs 12 0x403143104097749674a1a791439197319031931091a4a194))).map Grid.toRows)
private def box12272_13_gram35_run0 : Option (Grid 12) := box12272_13_gram35_run0Rows.map Grid.ofRows
private theorem box12272_13_gram35_run0_eq : (box12272_13_gram33_right.bind (run row12272Orientation.signs 12 0x403143104097749674a1a791439197319031931091a4a194)) = box12272_13_gram35_run0 := by decide +kernel

private theorem box12272_13_gram35_run : box12272_13_gram33_right.bind (run row12272Orientation.signs 12 0x403143104097749674a1a791439197319031931091a4a194) = box12272_13_gram35_run0 :=
  box12272_13_gram35_run0_eq

def box12272_13_gram35 : Tree 12 := .close 12 0x403143104097749674a1a791439197319031931091a4a194
private theorem box12272_13_gram35_checked : box12272_13_gram35.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box12272_13_gram35_run (by decide +kernel)

def box12272_13_gram33 : Tree 12 := .split 0 0x0 1 9 (91611540559708) box12272_13_gram34 box12272_13_gram35
private theorem box12272_13_gram33_checked : box12272_13_gram33.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_gram32_left = true :=
  Tree.checkToFrom_split_eq box12272_13_gram33_run box12272_13_gram33_left_eq box12272_13_gram33_right_eq box12272_13_gram34_checked box12272_13_gram35_checked

private def box12272_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_13_gram32_right.bind (run row12272Orientation.signs 7 0x9031913091a4a194917393109380))).map Grid.toRows)
private def box12272_13_gram36_run0 : Option (Grid 12) := box12272_13_gram36_run0Rows.map Grid.ofRows
private theorem box12272_13_gram36_run0_eq : (box12272_13_gram32_right.bind (run row12272Orientation.signs 7 0x9031913091a4a194917393109380)) = box12272_13_gram36_run0 := by decide +kernel

private theorem box12272_13_gram36_run : box12272_13_gram32_right.bind (run row12272Orientation.signs 7 0x9031913091a4a194917393109380) = box12272_13_gram36_run0 :=
  box12272_13_gram36_run0_eq

def box12272_13_gram36 : Tree 12 := .close 7 0x9031913091a4a194917393109380
private theorem box12272_13_gram36_checked : box12272_13_gram36.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box12272_13_gram36_run (by decide +kernel)

def box12272_13_gram32 : Tree 12 := .split 0 0x0 0 9 (66252935468402) box12272_13_gram33 box12272_13_gram36
private theorem box12272_13_gram32_checked : box12272_13_gram32.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box12272_13_gram32_run box12272_13_gram32_left_eq box12272_13_gram32_right_eq box12272_13_gram33_checked box12272_13_gram36_checked

def box12272_13_gram0 : Tree 12 := .split 15 0x90412130321091a4a194213091a4a19491a4a194a2b591a4a194a0414031 0 9 (-18690902339032) box12272_13_gram1 box12272_13_gram32
private theorem box12272_13_gram0_checked : box12272_13_gram0.checkToFrom row12272Orientation.signs (fun _ => false) box12272_13_start = true :=
  Tree.checkToFrom_split_eq box12272_13_gram0_run box12272_13_gram0_left_eq box12272_13_gram0_right_eq box12272_13_gram1_checked box12272_13_gram32_checked

def box12272_13 : CoherenceTree 12 := .box box12272_13_gram0

theorem box12272_13_checked : box12272_13.withAngles row12272Pattern row12272Orientation.signs row12272Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12272Pattern) (s := row12272Orientation.signs) (cuts := row12272Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box12272_13_gram0)
    box12272_13_start_eq box12272_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
