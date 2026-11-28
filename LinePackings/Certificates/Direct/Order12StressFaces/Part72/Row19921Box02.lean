module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19921 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19921_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19921Pattern row19921Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box19921_2_start : Option (Grid 12) := box19921_2_startRows.map Grid.ofRows
private theorem box19921_2_start_eq : (some (angleStart row19921Pattern row19921Cuts (204526754952379, 204896190859312))) = box19921_2_start := by decide +kernel

private def box19921_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_2_start.bind (run row19921Orientation.signs 28 0xa5323210b3a7a2b3b25321533210a3b7b3a7723021303210a3b7b3a721537051502121303210a3b7b3a7b3a842b5b2652153547121303210))).map Grid.toRows)
private def box19921_2_gram0_run0 : Option (Grid 12) := box19921_2_gram0_run0Rows.map Grid.ofRows
private theorem box19921_2_gram0_run0_eq : (box19921_2_start.bind (run row19921Orientation.signs 28 0xa5323210b3a7a2b3b25321533210a3b7b3a7723021303210a3b7b3a721537051502121303210a3b7b3a7b3a842b5b2652153547121303210)) = box19921_2_gram0_run0 := by decide +kernel

private theorem box19921_2_gram0_run : box19921_2_start.bind (run row19921Orientation.signs 28 0xa5323210b3a7a2b3b25321533210a3b7b3a7723021303210a3b7b3a721537051502121303210a3b7b3a7b3a842b5b2652153547121303210) = box19921_2_gram0_run0 :=
  box19921_2_gram0_run0_eq

private def box19921_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_2_gram0_run0 0 0 1 11 (114885596428322) false).map Grid.toRows)
private def box19921_2_gram0_left : Option (Grid 12) := box19921_2_gram0_leftRows.map Grid.ofRows
private theorem box19921_2_gram0_left_eq : splitChild? row19921Orientation.signs box19921_2_gram0_run0 0 0 1 11 (114885596428322) false = box19921_2_gram0_left := by decide +kernel

private def box19921_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_2_gram0_run0 0 0 1 11 (114885596428322) true).map Grid.toRows)
private def box19921_2_gram0_right : Option (Grid 12) := box19921_2_gram0_rightRows.map Grid.ofRows
private theorem box19921_2_gram0_right_eq : splitChild? row19921Orientation.signs box19921_2_gram0_run0 0 0 1 11 (114885596428322) true = box19921_2_gram0_right := by decide +kernel

private def box19921_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_2_gram0_left.bind (run row19921Orientation.signs 10 0x32106052b132502121303210b073b2532153b451))).map Grid.toRows)
private def box19921_2_gram1_run0 : Option (Grid 12) := box19921_2_gram1_run0Rows.map Grid.ofRows
private theorem box19921_2_gram1_run0_eq : (box19921_2_gram0_left.bind (run row19921Orientation.signs 10 0x32106052b132502121303210b073b2532153b451)) = box19921_2_gram1_run0 := by decide +kernel

private theorem box19921_2_gram1_run : box19921_2_gram0_left.bind (run row19921Orientation.signs 10 0x32106052b132502121303210b073b2532153b451) = box19921_2_gram1_run0 :=
  box19921_2_gram1_run0_eq

private def box19921_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_2_gram1_run0 0 0 1 11 (69880667637611) false).map Grid.toRows)
private def box19921_2_gram1_left : Option (Grid 12) := box19921_2_gram1_leftRows.map Grid.ofRows
private theorem box19921_2_gram1_left_eq : splitChild? row19921Orientation.signs box19921_2_gram1_run0 0 0 1 11 (69880667637611) false = box19921_2_gram1_left := by decide +kernel

private def box19921_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_2_gram1_run0 0 0 1 11 (69880667637611) true).map Grid.toRows)
private def box19921_2_gram1_right : Option (Grid 12) := box19921_2_gram1_rightRows.map Grid.ofRows
private theorem box19921_2_gram1_right_eq : splitChild? row19921Orientation.signs box19921_2_gram1_run0 0 0 1 11 (69880667637611) true = box19921_2_gram1_right := by decide +kernel

private def box19921_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_2_gram1_left.bind (run row19921Orientation.signs 7 0x10b3b073b352b052b13232b1b231))).map Grid.toRows)
private def box19921_2_gram2_run0 : Option (Grid 12) := box19921_2_gram2_run0Rows.map Grid.ofRows
private theorem box19921_2_gram2_run0_eq : (box19921_2_gram1_left.bind (run row19921Orientation.signs 7 0x10b3b073b352b052b13232b1b231)) = box19921_2_gram2_run0 := by decide +kernel

private theorem box19921_2_gram2_run : box19921_2_gram1_left.bind (run row19921Orientation.signs 7 0x10b3b073b352b052b13232b1b231) = box19921_2_gram2_run0 :=
  box19921_2_gram2_run0_eq

def box19921_2_gram2 : Tree 12 := .close 7 0x10b3b073b352b052b13232b1b231
private theorem box19921_2_gram2_checked : box19921_2_gram2.checkToFrom row19921Orientation.signs (fun _ => false) box19921_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box19921_2_gram2_run (by decide +kernel)

private def box19921_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_2_gram1_right.bind (run row19921Orientation.signs 4 0x61a464b0a1b7b051))).map Grid.toRows)
private def box19921_2_gram3_run0 : Option (Grid 12) := box19921_2_gram3_run0Rows.map Grid.ofRows
private theorem box19921_2_gram3_run0_eq : (box19921_2_gram1_right.bind (run row19921Orientation.signs 4 0x61a464b0a1b7b051)) = box19921_2_gram3_run0 := by decide +kernel

private theorem box19921_2_gram3_run : box19921_2_gram1_right.bind (run row19921Orientation.signs 4 0x61a464b0a1b7b051) = box19921_2_gram3_run0 :=
  box19921_2_gram3_run0_eq

private def box19921_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_2_gram3_run0 0 0 3 11 (-78975307282941) false).map Grid.toRows)
private def box19921_2_gram3_left : Option (Grid 12) := box19921_2_gram3_leftRows.map Grid.ofRows
private theorem box19921_2_gram3_left_eq : splitChild? row19921Orientation.signs box19921_2_gram3_run0 0 0 3 11 (-78975307282941) false = box19921_2_gram3_left := by decide +kernel

private def box19921_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_2_gram3_run0 0 0 3 11 (-78975307282941) true).map Grid.toRows)
private def box19921_2_gram3_right : Option (Grid 12) := box19921_2_gram3_rightRows.map Grid.ofRows
private theorem box19921_2_gram3_right_eq : splitChild? row19921Orientation.signs box19921_2_gram3_run0 0 0 3 11 (-78975307282941) true = box19921_2_gram3_right := by decide +kernel

private def box19921_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_2_gram3_left.bind (run row19921Orientation.signs 32 0x743272414231432172402130321021b642a661a472b370b3b253a253725361b2423164b021303210a3b7b3a7a1b521b543a5a5b3b2536152a3b7b3a765b260b2a3b7b073b253))).map Grid.toRows)
private def box19921_2_gram4_run0 : Option (Grid 12) := box19921_2_gram4_run0Rows.map Grid.ofRows
private theorem box19921_2_gram4_run0_eq : (box19921_2_gram3_left.bind (run row19921Orientation.signs 32 0x743272414231432172402130321021b642a661a472b370b3b253a253725361b2423164b021303210a3b7b3a7a1b521b543a5a5b3b2536152a3b7b3a765b260b2a3b7b073b253)) = box19921_2_gram4_run0 := by decide +kernel

private def box19921_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_2_gram4_run0.bind (run row19921Orientation.signs 3 0x743272414231))).map Grid.toRows)
private def box19921_2_gram4_run32 : Option (Grid 12) := box19921_2_gram4_run32Rows.map Grid.ofRows
private theorem box19921_2_gram4_run32_eq : (box19921_2_gram4_run0.bind (run row19921Orientation.signs 3 0x743272414231)) = box19921_2_gram4_run32 := by decide +kernel

private theorem box19921_2_gram4_run : box19921_2_gram3_left.bind (run row19921Orientation.signs 35 0x743272414231432172402130321021b642a661a472b370b3b253a253725361b2423164b021303210a3b7b3a7a1b521b543a5a5b3b2536152a3b7b3a765b260b2a3b7b073b253) = box19921_2_gram4_run32 :=
  run_from_eq row19921Orientation.signs 32 3 0x743272414231432172402130321021b642a661a472b370b3b253a253725361b2423164b021303210a3b7b3a7a1b521b543a5a5b3b2536152a3b7b3a765b260b2a3b7b073b253 box19921_2_gram4_run0_eq (box19921_2_gram4_run32_eq)

def box19921_2_gram4 : Tree 12 := .close 35 0x743272414231432172402130321021b642a661a472b370b3b253a253725361b2423164b021303210a3b7b3a7a1b521b543a5a5b3b2536152a3b7b3a765b260b2a3b7b073b253
private theorem box19921_2_gram4_checked : box19921_2_gram4.checkToFrom row19921Orientation.signs (fun _ => false) box19921_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box19921_2_gram4_run (by decide +kernel)

private def box19921_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_2_gram3_right.bind (run row19921Orientation.signs 19 0xb16464b261b2b462b152615242b1b4a1b23164b02130321042a6a1b521b5a5b3a2b3b083b253))).map Grid.toRows)
private def box19921_2_gram5_run0 : Option (Grid 12) := box19921_2_gram5_run0Rows.map Grid.ofRows
private theorem box19921_2_gram5_run0_eq : (box19921_2_gram3_right.bind (run row19921Orientation.signs 19 0xb16464b261b2b462b152615242b1b4a1b23164b02130321042a6a1b521b5a5b3a2b3b083b253)) = box19921_2_gram5_run0 := by decide +kernel

private theorem box19921_2_gram5_run : box19921_2_gram3_right.bind (run row19921Orientation.signs 19 0xb16464b261b2b462b152615242b1b4a1b23164b02130321042a6a1b521b5a5b3a2b3b083b253) = box19921_2_gram5_run0 :=
  box19921_2_gram5_run0_eq

def box19921_2_gram5 : Tree 12 := .close 19 0xb16464b261b2b462b152615242b1b4a1b23164b02130321042a6a1b521b5a5b3a2b3b083b253
private theorem box19921_2_gram5_checked : box19921_2_gram5.checkToFrom row19921Orientation.signs (fun _ => false) box19921_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box19921_2_gram5_run (by decide +kernel)

def box19921_2_gram3 : Tree 12 := .split 4 0x61a464b0a1b7b051 3 11 (-78975307282941) box19921_2_gram4 box19921_2_gram5
private theorem box19921_2_gram3_checked : box19921_2_gram3.checkToFrom row19921Orientation.signs (fun _ => false) box19921_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box19921_2_gram3_run box19921_2_gram3_left_eq box19921_2_gram3_right_eq box19921_2_gram4_checked box19921_2_gram5_checked

def box19921_2_gram1 : Tree 12 := .split 10 0x32106052b132502121303210b073b2532153b451 1 11 (69880667637611) box19921_2_gram2 box19921_2_gram3
private theorem box19921_2_gram1_checked : box19921_2_gram1.checkToFrom row19921Orientation.signs (fun _ => false) box19921_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box19921_2_gram1_run box19921_2_gram1_left_eq box19921_2_gram1_right_eq box19921_2_gram2_checked box19921_2_gram3_checked

private def box19921_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_2_gram0_right.bind (run row19921Orientation.signs 6 0x725360525021321021532130))).map Grid.toRows)
private def box19921_2_gram6_run0 : Option (Grid 12) := box19921_2_gram6_run0Rows.map Grid.ofRows
private theorem box19921_2_gram6_run0_eq : (box19921_2_gram0_right.bind (run row19921Orientation.signs 6 0x725360525021321021532130)) = box19921_2_gram6_run0 := by decide +kernel

private theorem box19921_2_gram6_run : box19921_2_gram0_right.bind (run row19921Orientation.signs 6 0x725360525021321021532130) = box19921_2_gram6_run0 :=
  box19921_2_gram6_run0_eq

private def box19921_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_2_gram6_run0 0 0 1 11 (159890893643817) false).map Grid.toRows)
private def box19921_2_gram6_left : Option (Grid 12) := box19921_2_gram6_leftRows.map Grid.ofRows
private theorem box19921_2_gram6_left_eq : splitChild? row19921Orientation.signs box19921_2_gram6_run0 0 0 1 11 (159890893643817) false = box19921_2_gram6_left := by decide +kernel

private def box19921_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_2_gram6_run0 0 0 1 11 (159890893643817) true).map Grid.toRows)
private def box19921_2_gram6_right : Option (Grid 12) := box19921_2_gram6_rightRows.map Grid.ofRows
private theorem box19921_2_gram6_right_eq : splitChild? row19921Orientation.signs box19921_2_gram6_run0 0 0 1 11 (159890893643817) true = box19921_2_gram6_right := by decide +kernel

private def box19921_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_2_gram6_left.bind (run row19921Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19921_2_gram7_run0 : Option (Grid 12) := box19921_2_gram7_run0Rows.map Grid.ofRows
private theorem box19921_2_gram7_run0_eq : (box19921_2_gram6_left.bind (run row19921Orientation.signs 1 0xb051)) = box19921_2_gram7_run0 := by decide +kernel

private theorem box19921_2_gram7_run : box19921_2_gram6_left.bind (run row19921Orientation.signs 1 0xb051) = box19921_2_gram7_run0 :=
  box19921_2_gram7_run0_eq

private def box19921_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_2_gram7_run0 0 0 3 11 (-78975307282941) false).map Grid.toRows)
private def box19921_2_gram7_left : Option (Grid 12) := box19921_2_gram7_leftRows.map Grid.ofRows
private theorem box19921_2_gram7_left_eq : splitChild? row19921Orientation.signs box19921_2_gram7_run0 0 0 3 11 (-78975307282941) false = box19921_2_gram7_left := by decide +kernel

private def box19921_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_2_gram7_run0 0 0 3 11 (-78975307282941) true).map Grid.toRows)
private def box19921_2_gram7_right : Option (Grid 12) := box19921_2_gram7_rightRows.map Grid.ofRows
private theorem box19921_2_gram7_right_eq : splitChild? row19921Orientation.signs box19921_2_gram7_run0 0 0 3 11 (-78975307282941) true = box19921_2_gram7_right := by decide +kernel

private def box19921_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_2_gram7_left.bind (run row19921Orientation.signs 32 0x7542743254325341724132414231742143212130321042a643a52174a5b3a25364b0b4807240a3b7b3a742a6a5b372b370b3b0738073b253a25360b28471423164b0b480a3b7b3a743a587b3a5b3b073b2538471a3b7b3a781b585a3807360b2a3b787b3a5b3b073b253))).map Grid.toRows)
private def box19921_2_gram8_run0 : Option (Grid 12) := box19921_2_gram8_run0Rows.map Grid.ofRows
private theorem box19921_2_gram8_run0_eq : (box19921_2_gram7_left.bind (run row19921Orientation.signs 32 0x7542743254325341724132414231742143212130321042a643a52174a5b3a25364b0b4807240a3b7b3a742a6a5b372b370b3b0738073b253a25360b28471423164b0b480a3b7b3a743a587b3a5b3b073b2538471a3b7b3a781b585a3807360b2a3b787b3a5b3b073b253)) = box19921_2_gram8_run0 := by decide +kernel

private def box19921_2_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_2_gram8_run0.bind (run row19921Orientation.signs 21 0x7542743254325341724132414231742143212130321042a643a52174a5b3a25364b0b4807240a3b7b3a7))).map Grid.toRows)
private def box19921_2_gram8_run32 : Option (Grid 12) := box19921_2_gram8_run32Rows.map Grid.ofRows
private theorem box19921_2_gram8_run32_eq : (box19921_2_gram8_run0.bind (run row19921Orientation.signs 21 0x7542743254325341724132414231742143212130321042a643a52174a5b3a25364b0b4807240a3b7b3a7)) = box19921_2_gram8_run32 := by decide +kernel

private theorem box19921_2_gram8_run : box19921_2_gram7_left.bind (run row19921Orientation.signs 53 0x7542743254325341724132414231742143212130321042a643a52174a5b3a25364b0b4807240a3b7b3a742a6a5b372b370b3b0738073b253a25360b28471423164b0b480a3b7b3a743a587b3a5b3b073b2538471a3b7b3a781b585a3807360b2a3b787b3a5b3b073b253) = box19921_2_gram8_run32 :=
  run_from_eq row19921Orientation.signs 32 21 0x7542743254325341724132414231742143212130321042a643a52174a5b3a25364b0b4807240a3b7b3a742a6a5b372b370b3b0738073b253a25360b28471423164b0b480a3b7b3a743a587b3a5b3b073b2538471a3b7b3a781b585a3807360b2a3b787b3a5b3b073b253 box19921_2_gram8_run0_eq (box19921_2_gram8_run32_eq)

def box19921_2_gram8 : Tree 12 := .close 53 0x7542743254325341724132414231742143212130321042a643a52174a5b3a25364b0b4807240a3b7b3a742a6a5b372b370b3b0738073b253a25360b28471423164b0b480a3b7b3a743a587b3a5b3b073b2538471a3b7b3a781b585a3807360b2a3b787b3a5b3b073b253
private theorem box19921_2_gram8_checked : box19921_2_gram8.checkToFrom row19921Orientation.signs (fun _ => false) box19921_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box19921_2_gram8_run (by decide +kernel)

private def box19921_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_2_gram7_right.bind (run row19921Orientation.signs 32 0x42a6a29692b3a98393b2b9424231b4212130321021b692a642a6617476a3b253a25363b2b46264714231b4602130321042a643a561a42174a5b372b376a3b253a25364b06180612086b9a3b742a681b56475a17576a385a3a253a15365b263b260b2423163b8b3a8a8b7a3b743a587b3a5b3b083b253))).map Grid.toRows)
private def box19921_2_gram9_run0 : Option (Grid 12) := box19921_2_gram9_run0Rows.map Grid.ofRows
private theorem box19921_2_gram9_run0_eq : (box19921_2_gram7_right.bind (run row19921Orientation.signs 32 0x42a6a29692b3a98393b2b9424231b4212130321021b692a642a6617476a3b253a25363b2b46264714231b4602130321042a643a561a42174a5b372b376a3b253a25364b06180612086b9a3b742a681b56475a17576a385a3a253a15365b263b260b2423163b8b3a8a8b7a3b743a587b3a5b3b083b253)) = box19921_2_gram9_run0 := by decide +kernel

private def box19921_2_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_2_gram9_run0.bind (run row19921Orientation.signs 27 0x42a6a29692b3a98393b2b9424231b4212130321021b692a642a6617476a3b253a25363b2b46264714231b4602130321042a643a561a4))).map Grid.toRows)
private def box19921_2_gram9_run32 : Option (Grid 12) := box19921_2_gram9_run32Rows.map Grid.ofRows
private theorem box19921_2_gram9_run32_eq : (box19921_2_gram9_run0.bind (run row19921Orientation.signs 27 0x42a6a29692b3a98393b2b9424231b4212130321021b692a642a6617476a3b253a25363b2b46264714231b4602130321042a643a561a4)) = box19921_2_gram9_run32 := by decide +kernel

private theorem box19921_2_gram9_run : box19921_2_gram7_right.bind (run row19921Orientation.signs 59 0x42a6a29692b3a98393b2b9424231b4212130321021b692a642a6617476a3b253a25363b2b46264714231b4602130321042a643a561a42174a5b372b376a3b253a25364b06180612086b9a3b742a681b56475a17576a385a3a253a15365b263b260b2423163b8b3a8a8b7a3b743a587b3a5b3b083b253) = box19921_2_gram9_run32 :=
  run_from_eq row19921Orientation.signs 32 27 0x42a6a29692b3a98393b2b9424231b4212130321021b692a642a6617476a3b253a25363b2b46264714231b4602130321042a643a561a42174a5b372b376a3b253a25364b06180612086b9a3b742a681b56475a17576a385a3a253a15365b263b260b2423163b8b3a8a8b7a3b743a587b3a5b3b083b253 box19921_2_gram9_run0_eq (box19921_2_gram9_run32_eq)

def box19921_2_gram9 : Tree 12 := .close 59 0x42a6a29692b3a98393b2b9424231b4212130321021b692a642a6617476a3b253a25363b2b46264714231b4602130321042a643a561a42174a5b372b376a3b253a25364b06180612086b9a3b742a681b56475a17576a385a3a253a15365b263b260b2423163b8b3a8a8b7a3b743a587b3a5b3b083b253
private theorem box19921_2_gram9_checked : box19921_2_gram9.checkToFrom row19921Orientation.signs (fun _ => false) box19921_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box19921_2_gram9_run (by decide +kernel)

def box19921_2_gram7 : Tree 12 := .split 1 0xb051 3 11 (-78975307282941) box19921_2_gram8 box19921_2_gram9
private theorem box19921_2_gram7_checked : box19921_2_gram7.checkToFrom row19921Orientation.signs (fun _ => false) box19921_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box19921_2_gram7_run box19921_2_gram7_left_eq box19921_2_gram7_right_eq box19921_2_gram8_checked box19921_2_gram9_checked

private def box19921_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_2_gram6_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_2_gram10_run0 : Option (Grid 12) := box19921_2_gram10_run0Rows.map Grid.ofRows
private theorem box19921_2_gram10_run0_eq : (box19921_2_gram6_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_2_gram10_run0 := by decide +kernel

private theorem box19921_2_gram10_run : box19921_2_gram6_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_2_gram10_run0 :=
  box19921_2_gram10_run0_eq

def box19921_2_gram10 : Tree 12 := .close 1 0xb031
private theorem box19921_2_gram10_checked : box19921_2_gram10.checkToFrom row19921Orientation.signs (fun _ => false) box19921_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box19921_2_gram10_run (by decide +kernel)

def box19921_2_gram6 : Tree 12 := .split 6 0x725360525021321021532130 1 11 (159890893643817) box19921_2_gram7 box19921_2_gram10
private theorem box19921_2_gram6_checked : box19921_2_gram6.checkToFrom row19921Orientation.signs (fun _ => false) box19921_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box19921_2_gram6_run box19921_2_gram6_left_eq box19921_2_gram6_right_eq box19921_2_gram7_checked box19921_2_gram10_checked

def box19921_2_gram0 : Tree 12 := .split 28 0xa5323210b3a7a2b3b25321533210a3b7b3a7723021303210a3b7b3a721537051502121303210a3b7b3a7b3a842b5b2652153547121303210 1 11 (114885596428322) box19921_2_gram1 box19921_2_gram6
private theorem box19921_2_gram0_checked : box19921_2_gram0.checkToFrom row19921Orientation.signs (fun _ => false) box19921_2_start = true :=
  Tree.checkToFrom_split_eq box19921_2_gram0_run box19921_2_gram0_left_eq box19921_2_gram0_right_eq box19921_2_gram1_checked box19921_2_gram6_checked

def box19921_2 : CoherenceTree 12 := .box box19921_2_gram0

theorem box19921_2_checked : box19921_2.withAngles row19921Pattern row19921Orientation.signs row19921Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19921Pattern) (s := row19921Orientation.signs) (cuts := row19921Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box19921_2_gram0)
    box19921_2_start_eq box19921_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
