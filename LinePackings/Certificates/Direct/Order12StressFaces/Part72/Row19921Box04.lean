module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19921 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19921_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19921Pattern row19921Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box19921_4_start : Option (Grid 12) := box19921_4_startRows.map Grid.ofRows
private theorem box19921_4_start_eq : (some (angleStart row19921Pattern row19921Cuts (205265626766245, 205635062673177))) = box19921_4_start := by decide +kernel

private def box19921_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_4_start.bind (run row19921Orientation.signs 32 0xb3a7215321303210a3b7b3a7215321303210a3b7b3a721303210a3b7b3a7723021303210a3b7b3a7b265215342517051502121303210b3a8a3b7b3a763a721535471325121303210))).map Grid.toRows)
private def box19921_4_gram0_run0 : Option (Grid 12) := box19921_4_gram0_run0Rows.map Grid.ofRows
private theorem box19921_4_gram0_run0_eq : (box19921_4_start.bind (run row19921Orientation.signs 32 0xb3a7215321303210a3b7b3a7215321303210a3b7b3a721303210a3b7b3a7723021303210a3b7b3a7b265215342517051502121303210b3a8a3b7b3a763a721535471325121303210)) = box19921_4_gram0_run0 := by decide +kernel

private def box19921_4_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_4_gram0_run0.bind (run row19921Orientation.signs 4 0xb3a7215321303210))).map Grid.toRows)
private def box19921_4_gram0_run32 : Option (Grid 12) := box19921_4_gram0_run32Rows.map Grid.ofRows
private theorem box19921_4_gram0_run32_eq : (box19921_4_gram0_run0.bind (run row19921Orientation.signs 4 0xb3a7215321303210)) = box19921_4_gram0_run32 := by decide +kernel

private theorem box19921_4_gram0_run : box19921_4_start.bind (run row19921Orientation.signs 36 0xb3a7215321303210a3b7b3a7215321303210a3b7b3a721303210a3b7b3a7723021303210a3b7b3a7b265215342517051502121303210b3a8a3b7b3a763a721535471325121303210) = box19921_4_gram0_run32 :=
  run_from_eq row19921Orientation.signs 32 4 0xb3a7215321303210a3b7b3a7215321303210a3b7b3a721303210a3b7b3a7723021303210a3b7b3a7b265215342517051502121303210b3a8a3b7b3a763a721535471325121303210 box19921_4_gram0_run0_eq (box19921_4_gram0_run32_eq)

private def box19921_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_4_gram0_run32 0 0 1 11 (111770001300543) false).map Grid.toRows)
private def box19921_4_gram0_left : Option (Grid 12) := box19921_4_gram0_leftRows.map Grid.ofRows
private theorem box19921_4_gram0_left_eq : splitChild? row19921Orientation.signs box19921_4_gram0_run32 0 0 1 11 (111770001300543) false = box19921_4_gram0_left := by decide +kernel

private def box19921_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_4_gram0_run32 0 0 1 11 (111770001300543) true).map Grid.toRows)
private def box19921_4_gram0_right : Option (Grid 12) := box19921_4_gram0_rightRows.map Grid.ofRows
private theorem box19921_4_gram0_right_eq : splitChild? row19921Orientation.signs box19921_4_gram0_run32 0 0 1 11 (111770001300543) true = box19921_4_gram0_right := by decide +kernel

private def box19921_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_4_gram0_left.bind (run row19921Orientation.signs 18 0x6052502121303210215321303210b2532153213032102153213032102153b45121303210))).map Grid.toRows)
private def box19921_4_gram1_run0 : Option (Grid 12) := box19921_4_gram1_run0Rows.map Grid.ofRows
private theorem box19921_4_gram1_run0_eq : (box19921_4_gram0_left.bind (run row19921Orientation.signs 18 0x6052502121303210215321303210b2532153213032102153213032102153b45121303210)) = box19921_4_gram1_run0 := by decide +kernel

private theorem box19921_4_gram1_run : box19921_4_gram0_left.bind (run row19921Orientation.signs 18 0x6052502121303210215321303210b2532153213032102153213032102153b45121303210) = box19921_4_gram1_run0 :=
  box19921_4_gram1_run0_eq

private def box19921_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_4_gram1_run0 0 0 1 11 (64837470614226) false).map Grid.toRows)
private def box19921_4_gram1_left : Option (Grid 12) := box19921_4_gram1_leftRows.map Grid.ofRows
private theorem box19921_4_gram1_left_eq : splitChild? row19921Orientation.signs box19921_4_gram1_run0 0 0 1 11 (64837470614226) false = box19921_4_gram1_left := by decide +kernel

private def box19921_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_4_gram1_run0 0 0 1 11 (64837470614226) true).map Grid.toRows)
private def box19921_4_gram1_right : Option (Grid 12) := box19921_4_gram1_rightRows.map Grid.ofRows
private theorem box19921_4_gram1_right_eq : splitChild? row19921Orientation.signs box19921_4_gram1_run0 0 0 1 11 (64837470614226) true = box19921_4_gram1_right := by decide +kernel

private def box19921_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_4_gram1_left.bind (run row19921Orientation.signs 7 0x10b3b073b352b052b13232b1b231))).map Grid.toRows)
private def box19921_4_gram2_run0 : Option (Grid 12) := box19921_4_gram2_run0Rows.map Grid.ofRows
private theorem box19921_4_gram2_run0_eq : (box19921_4_gram1_left.bind (run row19921Orientation.signs 7 0x10b3b073b352b052b13232b1b231)) = box19921_4_gram2_run0 := by decide +kernel

private theorem box19921_4_gram2_run : box19921_4_gram1_left.bind (run row19921Orientation.signs 7 0x10b3b073b352b052b13232b1b231) = box19921_4_gram2_run0 :=
  box19921_4_gram2_run0_eq

def box19921_4_gram2 : Tree 12 := .close 7 0x10b3b073b352b052b13232b1b231
private theorem box19921_4_gram2_checked : box19921_4_gram2.checkToFrom row19921Orientation.signs (fun _ => false) box19921_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box19921_4_gram2_run (by decide +kernel)

private def box19921_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_4_gram1_right.bind (run row19921Orientation.signs 2 0xa1b7b051))).map Grid.toRows)
private def box19921_4_gram3_run0 : Option (Grid 12) := box19921_4_gram3_run0Rows.map Grid.ofRows
private theorem box19921_4_gram3_run0_eq : (box19921_4_gram1_right.bind (run row19921Orientation.signs 2 0xa1b7b051)) = box19921_4_gram3_run0 := by decide +kernel

private theorem box19921_4_gram3_run : box19921_4_gram1_right.bind (run row19921Orientation.signs 2 0xa1b7b051) = box19921_4_gram3_run0 :=
  box19921_4_gram3_run0_eq

private def box19921_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_4_gram3_run0 0 0 3 11 (-80557046380886) false).map Grid.toRows)
private def box19921_4_gram3_left : Option (Grid 12) := box19921_4_gram3_leftRows.map Grid.ofRows
private theorem box19921_4_gram3_left_eq : splitChild? row19921Orientation.signs box19921_4_gram3_run0 0 0 3 11 (-80557046380886) false = box19921_4_gram3_left := by decide +kernel

private def box19921_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_4_gram3_run0 0 0 3 11 (-80557046380886) true).map Grid.toRows)
private def box19921_4_gram3_right : Option (Grid 12) := box19921_4_gram3_rightRows.map Grid.ofRows
private theorem box19921_4_gram3_right_eq : splitChild? row19921Orientation.signs box19921_4_gram3_run0 0 0 3 11 (-80557046380886) true = box19921_4_gram3_right := by decide +kernel

private def box19921_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_4_gram3_left.bind (run row19921Orientation.signs 32 0xb172b1627132b26172414231742172402130321021b642a661a4a2b372b370b3b253a25361b2b261423164b021303210a3b7b3a721b6a1b561a4a5b3b073b25361b260b2615264b021303210a3b7b3a7a1b521b543a5a5b3b073b253a3b7b3a765b2a3b7))).map Grid.toRows)
private def box19921_4_gram4_run0 : Option (Grid 12) := box19921_4_gram4_run0Rows.map Grid.ofRows
private theorem box19921_4_gram4_run0_eq : (box19921_4_gram3_left.bind (run row19921Orientation.signs 32 0xb172b1627132b26172414231742172402130321021b642a661a4a2b372b370b3b253a25361b2b261423164b021303210a3b7b3a721b6a1b561a4a5b3b073b25361b260b2615264b021303210a3b7b3a7a1b521b543a5a5b3b073b253a3b7b3a765b2a3b7)) = box19921_4_gram4_run0 := by decide +kernel

private def box19921_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_4_gram4_run0.bind (run row19921Orientation.signs 18 0xb172b1627132b26172414231742172402130321021b642a661a4a2b372b370b3b253a253))).map Grid.toRows)
private def box19921_4_gram4_run32 : Option (Grid 12) := box19921_4_gram4_run32Rows.map Grid.ofRows
private theorem box19921_4_gram4_run32_eq : (box19921_4_gram4_run0.bind (run row19921Orientation.signs 18 0xb172b1627132b26172414231742172402130321021b642a661a4a2b372b370b3b253a253)) = box19921_4_gram4_run32 := by decide +kernel

private theorem box19921_4_gram4_run : box19921_4_gram3_left.bind (run row19921Orientation.signs 50 0xb172b1627132b26172414231742172402130321021b642a661a4a2b372b370b3b253a25361b2b261423164b021303210a3b7b3a721b6a1b561a4a5b3b073b25361b260b2615264b021303210a3b7b3a7a1b521b543a5a5b3b073b253a3b7b3a765b2a3b7) = box19921_4_gram4_run32 :=
  run_from_eq row19921Orientation.signs 32 18 0xb172b1627132b26172414231742172402130321021b642a661a4a2b372b370b3b253a25361b2b261423164b021303210a3b7b3a721b6a1b561a4a5b3b073b25361b260b2615264b021303210a3b7b3a7a1b521b543a5a5b3b073b253a3b7b3a765b2a3b7 box19921_4_gram4_run0_eq (box19921_4_gram4_run32_eq)

def box19921_4_gram4 : Tree 12 := .close 50 0xb172b1627132b26172414231742172402130321021b642a661a4a2b372b370b3b253a25361b2b261423164b021303210a3b7b3a721b6a1b561a4a5b3b073b25361b260b2615264b021303210a3b7b3a7a1b521b543a5a5b3b073b253a3b7b3a765b2a3b7
private theorem box19921_4_gram4_checked : box19921_4_gram4.checkToFrom row19921Orientation.signs (fun _ => false) box19921_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box19921_4_gram4_run (by decide +kernel)

private def box19921_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_4_gram3_right.bind (run row19921Orientation.signs 6 0xb152b2312130321021b5b253))).map Grid.toRows)
private def box19921_4_gram5_run0 : Option (Grid 12) := box19921_4_gram5_run0Rows.map Grid.ofRows
private theorem box19921_4_gram5_run0_eq : (box19921_4_gram3_right.bind (run row19921Orientation.signs 6 0xb152b2312130321021b5b253)) = box19921_4_gram5_run0 := by decide +kernel

private theorem box19921_4_gram5_run : box19921_4_gram3_right.bind (run row19921Orientation.signs 6 0xb152b2312130321021b5b253) = box19921_4_gram5_run0 :=
  box19921_4_gram5_run0_eq

def box19921_4_gram5 : Tree 12 := .close 6 0xb152b2312130321021b5b253
private theorem box19921_4_gram5_checked : box19921_4_gram5.checkToFrom row19921Orientation.signs (fun _ => false) box19921_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box19921_4_gram5_run (by decide +kernel)

def box19921_4_gram3 : Tree 12 := .split 2 0xa1b7b051 3 11 (-80557046380886) box19921_4_gram4 box19921_4_gram5
private theorem box19921_4_gram3_checked : box19921_4_gram3.checkToFrom row19921Orientation.signs (fun _ => false) box19921_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box19921_4_gram3_run box19921_4_gram3_left_eq box19921_4_gram3_right_eq box19921_4_gram4_checked box19921_4_gram5_checked

def box19921_4_gram1 : Tree 12 := .split 18 0x6052502121303210215321303210b2532153213032102153213032102153b45121303210 1 11 (64837470614226) box19921_4_gram2 box19921_4_gram3
private theorem box19921_4_gram1_checked : box19921_4_gram1.checkToFrom row19921Orientation.signs (fun _ => false) box19921_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box19921_4_gram1_run box19921_4_gram1_left_eq box19921_4_gram1_right_eq box19921_4_gram2_checked box19921_4_gram3_checked

private def box19921_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_4_gram0_right.bind (run row19921Orientation.signs 13 0x7253321021532130321021536052213032102153502121303210))).map Grid.toRows)
private def box19921_4_gram6_run0 : Option (Grid 12) := box19921_4_gram6_run0Rows.map Grid.ofRows
private theorem box19921_4_gram6_run0_eq : (box19921_4_gram0_right.bind (run row19921Orientation.signs 13 0x7253321021532130321021536052213032102153502121303210)) = box19921_4_gram6_run0 := by decide +kernel

private theorem box19921_4_gram6_run : box19921_4_gram0_right.bind (run row19921Orientation.signs 13 0x7253321021532130321021536052213032102153502121303210) = box19921_4_gram6_run0 :=
  box19921_4_gram6_run0_eq

private def box19921_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_4_gram6_run0 0 0 1 11 (158702531986860) false).map Grid.toRows)
private def box19921_4_gram6_left : Option (Grid 12) := box19921_4_gram6_leftRows.map Grid.ofRows
private theorem box19921_4_gram6_left_eq : splitChild? row19921Orientation.signs box19921_4_gram6_run0 0 0 1 11 (158702531986860) false = box19921_4_gram6_left := by decide +kernel

private def box19921_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_4_gram6_run0 0 0 1 11 (158702531986860) true).map Grid.toRows)
private def box19921_4_gram6_right : Option (Grid 12) := box19921_4_gram6_rightRows.map Grid.ofRows
private theorem box19921_4_gram6_right_eq : splitChild? row19921Orientation.signs box19921_4_gram6_run0 0 0 1 11 (158702531986860) true = box19921_4_gram6_right := by decide +kernel

private def box19921_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_4_gram6_left.bind (run row19921Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19921_4_gram7_run0 : Option (Grid 12) := box19921_4_gram7_run0Rows.map Grid.ofRows
private theorem box19921_4_gram7_run0_eq : (box19921_4_gram6_left.bind (run row19921Orientation.signs 1 0xb051)) = box19921_4_gram7_run0 := by decide +kernel

private theorem box19921_4_gram7_run : box19921_4_gram6_left.bind (run row19921Orientation.signs 1 0xb051) = box19921_4_gram7_run0 :=
  box19921_4_gram7_run0_eq

private def box19921_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_4_gram7_run0 0 0 3 11 (-80557046380886) false).map Grid.toRows)
private def box19921_4_gram7_left : Option (Grid 12) := box19921_4_gram7_leftRows.map Grid.ofRows
private theorem box19921_4_gram7_left_eq : splitChild? row19921Orientation.signs box19921_4_gram7_run0 0 0 3 11 (-80557046380886) false = box19921_4_gram7_left := by decide +kernel

private def box19921_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_4_gram7_run0 0 0 3 11 (-80557046380886) true).map Grid.toRows)
private def box19921_4_gram7_right : Option (Grid 12) := box19921_4_gram7_rightRows.map Grid.ofRows
private theorem box19921_4_gram7_right_eq : splitChild? row19921Orientation.signs box19921_4_gram7_run0 0 0 3 11 (-80557046380886) true = box19921_4_gram7_right := by decide +kernel

private def box19921_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_4_gram7_left.bind (run row19921Orientation.signs 32 0x70627642704260427432427172414031742143212130321042a62174647271424231742172402130321042a6217472b376a3b253a25363b264b0b4802130632032102174a5b372b37240a3b7b3a742a6a25360b28471423164b0b48081b543a587b3a5b370b385a3b0738073b25360b28471a3b7b3a781b587b3a5b385a3b073b253a3b7b3a7a5b3a3b7))).map Grid.toRows)
private def box19921_4_gram8_run0 : Option (Grid 12) := box19921_4_gram8_run0Rows.map Grid.ofRows
private theorem box19921_4_gram8_run0_eq : (box19921_4_gram7_left.bind (run row19921Orientation.signs 32 0x70627642704260427432427172414031742143212130321042a62174647271424231742172402130321042a6217472b376a3b253a25363b264b0b4802130632032102174a5b372b37240a3b7b3a742a6a25360b28471423164b0b48081b543a587b3a5b370b385a3b0738073b25360b28471a3b7b3a781b587b3a5b385a3b073b253a3b7b3a7a5b3a3b7)) = box19921_4_gram8_run0 := by decide +kernel

private def box19921_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_4_gram8_run0.bind (run row19921Orientation.signs 32 0x70627642704260427432427172414031742143212130321042a62174647271424231742172402130321042a6217472b376a3b253a25363b264b0b4802130632032102174a5b372b37240))).map Grid.toRows)
private def box19921_4_gram8_run32 : Option (Grid 12) := box19921_4_gram8_run32Rows.map Grid.ofRows
private theorem box19921_4_gram8_run32_eq : (box19921_4_gram8_run0.bind (run row19921Orientation.signs 32 0x70627642704260427432427172414031742143212130321042a62174647271424231742172402130321042a6217472b376a3b253a25363b264b0b4802130632032102174a5b372b37240)) = box19921_4_gram8_run32 := by decide +kernel

private def box19921_4_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_4_gram8_run32.bind (run row19921Orientation.signs 5 0x70627642704260427432))).map Grid.toRows)
private def box19921_4_gram8_run64 : Option (Grid 12) := box19921_4_gram8_run64Rows.map Grid.ofRows
private theorem box19921_4_gram8_run64_eq : (box19921_4_gram8_run32.bind (run row19921Orientation.signs 5 0x70627642704260427432)) = box19921_4_gram8_run64 := by decide +kernel

private theorem box19921_4_gram8_run : box19921_4_gram7_left.bind (run row19921Orientation.signs 69 0x70627642704260427432427172414031742143212130321042a62174647271424231742172402130321042a6217472b376a3b253a25363b264b0b4802130632032102174a5b372b37240a3b7b3a742a6a25360b28471423164b0b48081b543a587b3a5b370b385a3b0738073b25360b28471a3b7b3a781b587b3a5b385a3b073b253a3b7b3a7a5b3a3b7) = box19921_4_gram8_run64 :=
  run_from_eq row19921Orientation.signs 32 37 0x70627642704260427432427172414031742143212130321042a62174647271424231742172402130321042a6217472b376a3b253a25363b264b0b4802130632032102174a5b372b37240a3b7b3a742a6a25360b28471423164b0b48081b543a587b3a5b370b385a3b0738073b25360b28471a3b7b3a781b587b3a5b385a3b073b253a3b7b3a7a5b3a3b7 box19921_4_gram8_run0_eq (run_from_eq row19921Orientation.signs 32 5 0x70627642704260427432427172414031742143212130321042a62174647271424231742172402130321042a6217472b376a3b253a25363b264b0b4802130632032102174a5b372b37240 box19921_4_gram8_run32_eq (box19921_4_gram8_run64_eq))

def box19921_4_gram8 : Tree 12 := .close 69 0x70627642704260427432427172414031742143212130321042a62174647271424231742172402130321042a6217472b376a3b253a25363b264b0b4802130632032102174a5b372b37240a3b7b3a742a6a25360b28471423164b0b48081b543a587b3a5b370b385a3b0738073b25360b28471a3b7b3a781b587b3a5b385a3b073b253a3b7b3a7a5b3a3b7
private theorem box19921_4_gram8_checked : box19921_4_gram8.checkToFrom row19921Orientation.signs (fun _ => false) box19921_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box19921_4_gram8_run (by decide +kernel)

private def box19921_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_4_gram7_right.bind (run row19921Orientation.signs 32 0x42a661a4217476a3b253a253725363b261b264712130321042a661a4217476a3b253a253725363b261b264712130321042a661a4217476a385a3b253a253725363b261b2647121303210a3b742a661a4217476a3b253a2537253a15363b261b2647121303210b3a8a3b742a661a42174a8b376a3b253a253725363b261b264712130321042a661a42174a5b376a3b253a2537253a15363b261b2647121303210b3a8a3b742a661a42174a8b3a5b376a3b253a2537253a15363b261b2647121303210b3a842a661a42174a8b376a3a25361b26471a3b742a6a17561a4a5b376a3b253a253a15363b264714231b3a8a3b761a4a8b3a5b376a3b253a15363b261b264b06180612086b9b3a8a8b7a3b781b543a5a17587b3a5b385a3b25360b263b8b3a8a8b787b3a5b3b083b253))).map Grid.toRows)
private def box19921_4_gram9_run0 : Option (Grid 12) := box19921_4_gram9_run0Rows.map Grid.ofRows
private theorem box19921_4_gram9_run0_eq : (box19921_4_gram7_right.bind (run row19921Orientation.signs 32 0x42a661a4217476a3b253a253725363b261b264712130321042a661a4217476a3b253a253725363b261b264712130321042a661a4217476a385a3b253a253725363b261b2647121303210a3b742a661a4217476a3b253a2537253a15363b261b2647121303210b3a8a3b742a661a42174a8b376a3b253a253725363b261b264712130321042a661a42174a5b376a3b253a2537253a15363b261b2647121303210b3a8a3b742a661a42174a8b3a5b376a3b253a2537253a15363b261b2647121303210b3a842a661a42174a8b376a3a25361b26471a3b742a6a17561a4a5b376a3b253a253a15363b264714231b3a8a3b761a4a8b3a5b376a3b253a15363b261b264b06180612086b9b3a8a8b7a3b781b543a5a17587b3a5b385a3b25360b263b8b3a8a8b787b3a5b3b083b253)) = box19921_4_gram9_run0 := by decide +kernel

private def box19921_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_4_gram9_run0.bind (run row19921Orientation.signs 32 0x42a661a4217476a3b253a253725363b261b264712130321042a661a4217476a3b253a253725363b261b264712130321042a661a4217476a385a3b253a253725363b261b2647121303210a3b742a661a4217476a3b253a2537253a15363b261b2647121303210b3a8a3b742a661a42174a8b376a3b253a253725363b261b264712130321042a661a42174a5b376a3b253a2537253a15363b261b2647121303210b3a8a3b742a661a42174a8b3a5b376a3b253a2537253a15363b261b2647121303210b3a842a661a42174a8b376a3a25361b26471a3b742a6a17561a4a5b376a3b253a253a15363b264714231))).map Grid.toRows)
private def box19921_4_gram9_run32 : Option (Grid 12) := box19921_4_gram9_run32Rows.map Grid.ofRows
private theorem box19921_4_gram9_run32_eq : (box19921_4_gram9_run0.bind (run row19921Orientation.signs 32 0x42a661a4217476a3b253a253725363b261b264712130321042a661a4217476a3b253a253725363b261b264712130321042a661a4217476a385a3b253a253725363b261b2647121303210a3b742a661a4217476a3b253a2537253a15363b261b2647121303210b3a8a3b742a661a42174a8b376a3b253a253725363b261b264712130321042a661a42174a5b376a3b253a2537253a15363b261b2647121303210b3a8a3b742a661a42174a8b3a5b376a3b253a2537253a15363b261b2647121303210b3a842a661a42174a8b376a3a25361b26471a3b742a6a17561a4a5b376a3b253a253a15363b264714231)) = box19921_4_gram9_run32 := by decide +kernel

private def box19921_4_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_4_gram9_run32.bind (run row19921Orientation.signs 32 0x42a661a4217476a3b253a253725363b261b264712130321042a661a4217476a3b253a253725363b261b264712130321042a661a4217476a385a3b253a253725363b261b2647121303210a3b742a661a4217476a3b253a2537253a15363b261b2647121303210b3a8a3b742a661a42174a8b376a3b253a253725363b261b264712130321042a661a42174a5b376a3b253a2537253a15363b261b2647121303210b3a8a3b742a661a42174a8b3))).map Grid.toRows)
private def box19921_4_gram9_run64 : Option (Grid 12) := box19921_4_gram9_run64Rows.map Grid.ofRows
private theorem box19921_4_gram9_run64_eq : (box19921_4_gram9_run32.bind (run row19921Orientation.signs 32 0x42a661a4217476a3b253a253725363b261b264712130321042a661a4217476a3b253a253725363b261b264712130321042a661a4217476a385a3b253a253725363b261b2647121303210a3b742a661a4217476a3b253a2537253a15363b261b2647121303210b3a8a3b742a661a42174a8b376a3b253a253725363b261b264712130321042a661a42174a5b376a3b253a2537253a15363b261b2647121303210b3a8a3b742a661a42174a8b3)) = box19921_4_gram9_run64 := by decide +kernel

private def box19921_4_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_4_gram9_run64.bind (run row19921Orientation.signs 32 0x42a661a4217476a3b253a253725363b261b264712130321042a661a4217476a3b253a253725363b261b264712130321042a661a4217476a385a3b253a253725363b261b2647121303210a3b742a661a4217476a3b253a2537253a15363b261b2647121303210b3a8a3b742a6))).map Grid.toRows)
private def box19921_4_gram9_run96 : Option (Grid 12) := box19921_4_gram9_run96Rows.map Grid.ofRows
private theorem box19921_4_gram9_run96_eq : (box19921_4_gram9_run64.bind (run row19921Orientation.signs 32 0x42a661a4217476a3b253a253725363b261b264712130321042a661a4217476a3b253a253725363b261b264712130321042a661a4217476a385a3b253a253725363b261b2647121303210a3b742a661a4217476a3b253a2537253a15363b261b2647121303210b3a8a3b742a6)) = box19921_4_gram9_run96 := by decide +kernel

private def box19921_4_gram9_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_4_gram9_run96.bind (run row19921Orientation.signs 22 0x42a661a4217476a3b253a253725363b261b264712130321042a661a4217476a3b253a253725363b261b26471))).map Grid.toRows)
private def box19921_4_gram9_run128 : Option (Grid 12) := box19921_4_gram9_run128Rows.map Grid.ofRows
private theorem box19921_4_gram9_run128_eq : (box19921_4_gram9_run96.bind (run row19921Orientation.signs 22 0x42a661a4217476a3b253a253725363b261b264712130321042a661a4217476a3b253a253725363b261b26471)) = box19921_4_gram9_run128 := by decide +kernel

private theorem box19921_4_gram9_run : box19921_4_gram7_right.bind (run row19921Orientation.signs 150 0x42a661a4217476a3b253a253725363b261b264712130321042a661a4217476a3b253a253725363b261b264712130321042a661a4217476a385a3b253a253725363b261b2647121303210a3b742a661a4217476a3b253a2537253a15363b261b2647121303210b3a8a3b742a661a42174a8b376a3b253a253725363b261b264712130321042a661a42174a5b376a3b253a2537253a15363b261b2647121303210b3a8a3b742a661a42174a8b3a5b376a3b253a2537253a15363b261b2647121303210b3a842a661a42174a8b376a3a25361b26471a3b742a6a17561a4a5b376a3b253a253a15363b264714231b3a8a3b761a4a8b3a5b376a3b253a15363b261b264b06180612086b9b3a8a8b7a3b781b543a5a17587b3a5b385a3b25360b263b8b3a8a8b787b3a5b3b083b253) = box19921_4_gram9_run128 :=
  run_from_eq row19921Orientation.signs 32 118 0x42a661a4217476a3b253a253725363b261b264712130321042a661a4217476a3b253a253725363b261b264712130321042a661a4217476a385a3b253a253725363b261b2647121303210a3b742a661a4217476a3b253a2537253a15363b261b2647121303210b3a8a3b742a661a42174a8b376a3b253a253725363b261b264712130321042a661a42174a5b376a3b253a2537253a15363b261b2647121303210b3a8a3b742a661a42174a8b3a5b376a3b253a2537253a15363b261b2647121303210b3a842a661a42174a8b376a3a25361b26471a3b742a6a17561a4a5b376a3b253a253a15363b264714231b3a8a3b761a4a8b3a5b376a3b253a15363b261b264b06180612086b9b3a8a8b7a3b781b543a5a17587b3a5b385a3b25360b263b8b3a8a8b787b3a5b3b083b253 box19921_4_gram9_run0_eq (run_from_eq row19921Orientation.signs 32 86 0x42a661a4217476a3b253a253725363b261b264712130321042a661a4217476a3b253a253725363b261b264712130321042a661a4217476a385a3b253a253725363b261b2647121303210a3b742a661a4217476a3b253a2537253a15363b261b2647121303210b3a8a3b742a661a42174a8b376a3b253a253725363b261b264712130321042a661a42174a5b376a3b253a2537253a15363b261b2647121303210b3a8a3b742a661a42174a8b3a5b376a3b253a2537253a15363b261b2647121303210b3a842a661a42174a8b376a3a25361b26471a3b742a6a17561a4a5b376a3b253a253a15363b264714231 box19921_4_gram9_run32_eq (run_from_eq row19921Orientation.signs 32 54 0x42a661a4217476a3b253a253725363b261b264712130321042a661a4217476a3b253a253725363b261b264712130321042a661a4217476a385a3b253a253725363b261b2647121303210a3b742a661a4217476a3b253a2537253a15363b261b2647121303210b3a8a3b742a661a42174a8b376a3b253a253725363b261b264712130321042a661a42174a5b376a3b253a2537253a15363b261b2647121303210b3a8a3b742a661a42174a8b3 box19921_4_gram9_run64_eq (run_from_eq row19921Orientation.signs 32 22 0x42a661a4217476a3b253a253725363b261b264712130321042a661a4217476a3b253a253725363b261b264712130321042a661a4217476a385a3b253a253725363b261b2647121303210a3b742a661a4217476a3b253a2537253a15363b261b2647121303210b3a8a3b742a6 box19921_4_gram9_run96_eq (box19921_4_gram9_run128_eq))))

private def box19921_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_4_gram9_run128 0 0 1 11 (135236266643701) false).map Grid.toRows)
private def box19921_4_gram9_left : Option (Grid 12) := box19921_4_gram9_leftRows.map Grid.ofRows
private theorem box19921_4_gram9_left_eq : splitChild? row19921Orientation.signs box19921_4_gram9_run128 0 0 1 11 (135236266643701) false = box19921_4_gram9_left := by decide +kernel

private def box19921_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_4_gram9_run128 0 0 1 11 (135236266643701) true).map Grid.toRows)
private def box19921_4_gram9_right : Option (Grid 12) := box19921_4_gram9_rightRows.map Grid.ofRows
private theorem box19921_4_gram9_right_eq : splitChild? row19921Orientation.signs box19921_4_gram9_run128 0 0 1 11 (135236266643701) true = box19921_4_gram9_right := by decide +kernel

private def box19921_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_4_gram9_left.bind (run row19921Orientation.signs 32 0x706276427042604274326471724142314031742143212130321074ba43ba42a661a42174a2536471b421b46072402130321070b842a6a1b5217461b260326471b451b051))).map Grid.toRows)
private def box19921_4_gram10_run0 : Option (Grid 12) := box19921_4_gram10_run0Rows.map Grid.ofRows
private theorem box19921_4_gram10_run0_eq : (box19921_4_gram9_left.bind (run row19921Orientation.signs 32 0x706276427042604274326471724142314031742143212130321074ba43ba42a661a42174a2536471b421b46072402130321070b842a6a1b5217461b260326471b451b051)) = box19921_4_gram10_run0 := by decide +kernel

private def box19921_4_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_4_gram10_run0.bind (run row19921Orientation.signs 2 0x70627642))).map Grid.toRows)
private def box19921_4_gram10_run32 : Option (Grid 12) := box19921_4_gram10_run32Rows.map Grid.ofRows
private theorem box19921_4_gram10_run32_eq : (box19921_4_gram10_run0.bind (run row19921Orientation.signs 2 0x70627642)) = box19921_4_gram10_run32 := by decide +kernel

private theorem box19921_4_gram10_run : box19921_4_gram9_left.bind (run row19921Orientation.signs 34 0x706276427042604274326471724142314031742143212130321074ba43ba42a661a42174a2536471b421b46072402130321070b842a6a1b5217461b260326471b451b051) = box19921_4_gram10_run32 :=
  run_from_eq row19921Orientation.signs 32 2 0x706276427042604274326471724142314031742143212130321074ba43ba42a661a42174a2536471b421b46072402130321070b842a6a1b5217461b260326471b451b051 box19921_4_gram10_run0_eq (box19921_4_gram10_run32_eq)

def box19921_4_gram10 : Tree 12 := .close 34 0x706276427042604274326471724142314031742143212130321074ba43ba42a661a42174a2536471b421b46072402130321070b842a6a1b5217461b260326471b451b051
private theorem box19921_4_gram10_checked : box19921_4_gram10.checkToFrom row19921Orientation.signs (fun _ => false) box19921_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box19921_4_gram10_run (by decide +kernel)

private def box19921_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_4_gram9_right.bind (run row19921Orientation.signs 30 0x76317621632172402130321021b642a661a4b253a253725361b27081647121303210a1b881b561a42174a1b376a3b253725363b261b2647121303210))).map Grid.toRows)
private def box19921_4_gram11_run0 : Option (Grid 12) := box19921_4_gram11_run0Rows.map Grid.ofRows
private theorem box19921_4_gram11_run0_eq : (box19921_4_gram9_right.bind (run row19921Orientation.signs 30 0x76317621632172402130321021b642a661a4b253a253725361b27081647121303210a1b881b561a42174a1b376a3b253725363b261b2647121303210)) = box19921_4_gram11_run0 := by decide +kernel

private theorem box19921_4_gram11_run : box19921_4_gram9_right.bind (run row19921Orientation.signs 30 0x76317621632172402130321021b642a661a4b253a253725361b27081647121303210a1b881b561a42174a1b376a3b253725363b261b2647121303210) = box19921_4_gram11_run0 :=
  box19921_4_gram11_run0_eq

def box19921_4_gram11 : Tree 12 := .close 30 0x76317621632172402130321021b642a661a4b253a253725361b27081647121303210a1b881b561a42174a1b376a3b253725363b261b2647121303210
private theorem box19921_4_gram11_checked : box19921_4_gram11.checkToFrom row19921Orientation.signs (fun _ => false) box19921_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box19921_4_gram11_run (by decide +kernel)

def box19921_4_gram9 : Tree 12 := .split 150 0x42a661a4217476a3b253a253725363b261b264712130321042a661a4217476a3b253a253725363b261b264712130321042a661a4217476a385a3b253a253725363b261b2647121303210a3b742a661a4217476a3b253a2537253a15363b261b2647121303210b3a8a3b742a661a42174a8b376a3b253a253725363b261b264712130321042a661a42174a5b376a3b253a2537253a15363b261b2647121303210b3a8a3b742a661a42174a8b3a5b376a3b253a2537253a15363b261b2647121303210b3a842a661a42174a8b376a3a25361b26471a3b742a6a17561a4a5b376a3b253a253a15363b264714231b3a8a3b761a4a8b3a5b376a3b253a15363b261b264b06180612086b9b3a8a8b7a3b781b543a5a17587b3a5b385a3b25360b263b8b3a8a8b787b3a5b3b083b253 1 11 (135236266643701) box19921_4_gram10 box19921_4_gram11
private theorem box19921_4_gram9_checked : box19921_4_gram9.checkToFrom row19921Orientation.signs (fun _ => false) box19921_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box19921_4_gram9_run box19921_4_gram9_left_eq box19921_4_gram9_right_eq box19921_4_gram10_checked box19921_4_gram11_checked

def box19921_4_gram7 : Tree 12 := .split 1 0xb051 3 11 (-80557046380886) box19921_4_gram8 box19921_4_gram9
private theorem box19921_4_gram7_checked : box19921_4_gram7.checkToFrom row19921Orientation.signs (fun _ => false) box19921_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box19921_4_gram7_run box19921_4_gram7_left_eq box19921_4_gram7_right_eq box19921_4_gram8_checked box19921_4_gram9_checked

private def box19921_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_4_gram6_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_4_gram12_run0 : Option (Grid 12) := box19921_4_gram12_run0Rows.map Grid.ofRows
private theorem box19921_4_gram12_run0_eq : (box19921_4_gram6_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_4_gram12_run0 := by decide +kernel

private theorem box19921_4_gram12_run : box19921_4_gram6_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_4_gram12_run0 :=
  box19921_4_gram12_run0_eq

def box19921_4_gram12 : Tree 12 := .close 1 0xb031
private theorem box19921_4_gram12_checked : box19921_4_gram12.checkToFrom row19921Orientation.signs (fun _ => false) box19921_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box19921_4_gram12_run (by decide +kernel)

def box19921_4_gram6 : Tree 12 := .split 13 0x7253321021532130321021536052213032102153502121303210 1 11 (158702531986860) box19921_4_gram7 box19921_4_gram12
private theorem box19921_4_gram6_checked : box19921_4_gram6.checkToFrom row19921Orientation.signs (fun _ => false) box19921_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box19921_4_gram6_run box19921_4_gram6_left_eq box19921_4_gram6_right_eq box19921_4_gram7_checked box19921_4_gram12_checked

def box19921_4_gram0 : Tree 12 := .split 36 0xb3a7215321303210a3b7b3a7215321303210a3b7b3a721303210a3b7b3a7723021303210a3b7b3a7b265215342517051502121303210b3a8a3b7b3a763a721535471325121303210 1 11 (111770001300543) box19921_4_gram1 box19921_4_gram6
private theorem box19921_4_gram0_checked : box19921_4_gram0.checkToFrom row19921Orientation.signs (fun _ => false) box19921_4_start = true :=
  Tree.checkToFrom_split_eq box19921_4_gram0_run box19921_4_gram0_left_eq box19921_4_gram0_right_eq box19921_4_gram1_checked box19921_4_gram6_checked

def box19921_4 : CoherenceTree 12 := .box box19921_4_gram0

theorem box19921_4_checked : box19921_4.withAngles row19921Pattern row19921Orientation.signs row19921Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19921Pattern) (s := row19921Orientation.signs) (cuts := row19921Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box19921_4_gram0)
    box19921_4_start_eq box19921_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
