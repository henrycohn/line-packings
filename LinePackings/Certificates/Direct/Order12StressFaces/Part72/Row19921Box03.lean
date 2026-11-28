module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19921 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19921_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19921Pattern row19921Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box19921_3_start : Option (Grid 12) := box19921_3_startRows.map Grid.ofRows
private theorem box19921_3_start_eq : (some (angleStart row19921Pattern row19921Cuts (204896190859312, 205265626766245))) = box19921_3_start := by decide +kernel

private def box19921_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_3_start.bind (run row19921Orientation.signs 28 0x215321303210b3a7a3b7b3a72153723021303210a3b7b3a721537051502121303210a3b7b3a7b3a8a3b7b3a742b5b2652153547121303210))).map Grid.toRows)
private def box19921_3_gram0_run0 : Option (Grid 12) := box19921_3_gram0_run0Rows.map Grid.ofRows
private theorem box19921_3_gram0_run0_eq : (box19921_3_start.bind (run row19921Orientation.signs 28 0x215321303210b3a7a3b7b3a72153723021303210a3b7b3a721537051502121303210a3b7b3a7b3a8a3b7b3a742b5b2652153547121303210)) = box19921_3_gram0_run0 := by decide +kernel

private theorem box19921_3_gram0_run : box19921_3_start.bind (run row19921Orientation.signs 28 0x215321303210b3a7a3b7b3a72153723021303210a3b7b3a721537051502121303210a3b7b3a7b3a8a3b7b3a742b5b2652153547121303210) = box19921_3_gram0_run0 :=
  box19921_3_gram0_run0_eq

private def box19921_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_3_gram0_run0 0 0 1 11 (113265994061431) false).map Grid.toRows)
private def box19921_3_gram0_left : Option (Grid 12) := box19921_3_gram0_leftRows.map Grid.ofRows
private theorem box19921_3_gram0_left_eq : splitChild? row19921Orientation.signs box19921_3_gram0_run0 0 0 1 11 (113265994061431) false = box19921_3_gram0_left := by decide +kernel

private def box19921_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_3_gram0_run0 0 0 1 11 (113265994061431) true).map Grid.toRows)
private def box19921_3_gram0_right : Option (Grid 12) := box19921_3_gram0_rightRows.map Grid.ofRows
private theorem box19921_3_gram0_right_eq : splitChild? row19921Orientation.signs box19921_3_gram0_run0 0 0 1 11 (113265994061431) true = box19921_3_gram0_right := by decide +kernel

private def box19921_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_3_gram0_left.bind (run row19921Orientation.signs 20 0x6052a532502121303210215321303210a2b3b2532153213032102153213032102153b45121303210))).map Grid.toRows)
private def box19921_3_gram1_run0 : Option (Grid 12) := box19921_3_gram1_run0Rows.map Grid.ofRows
private theorem box19921_3_gram1_run0_eq : (box19921_3_gram0_left.bind (run row19921Orientation.signs 20 0x6052a532502121303210215321303210a2b3b2532153213032102153213032102153b45121303210)) = box19921_3_gram1_run0 := by decide +kernel

private theorem box19921_3_gram1_run : box19921_3_gram0_left.bind (run row19921Orientation.signs 20 0x6052a532502121303210215321303210a2b3b2532153213032102153213032102153b45121303210) = box19921_3_gram1_run0 :=
  box19921_3_gram1_run0_eq

private def box19921_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_3_gram1_run0 0 0 1 11 (67266597777411) false).map Grid.toRows)
private def box19921_3_gram1_left : Option (Grid 12) := box19921_3_gram1_leftRows.map Grid.ofRows
private theorem box19921_3_gram1_left_eq : splitChild? row19921Orientation.signs box19921_3_gram1_run0 0 0 1 11 (67266597777411) false = box19921_3_gram1_left := by decide +kernel

private def box19921_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_3_gram1_run0 0 0 1 11 (67266597777411) true).map Grid.toRows)
private def box19921_3_gram1_right : Option (Grid 12) := box19921_3_gram1_rightRows.map Grid.ofRows
private theorem box19921_3_gram1_right_eq : splitChild? row19921Orientation.signs box19921_3_gram1_run0 0 0 1 11 (67266597777411) true = box19921_3_gram1_right := by decide +kernel

private def box19921_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_3_gram1_left.bind (run row19921Orientation.signs 6 0x10b3b073b352b05232b1b231))).map Grid.toRows)
private def box19921_3_gram2_run0 : Option (Grid 12) := box19921_3_gram2_run0Rows.map Grid.ofRows
private theorem box19921_3_gram2_run0_eq : (box19921_3_gram1_left.bind (run row19921Orientation.signs 6 0x10b3b073b352b05232b1b231)) = box19921_3_gram2_run0 := by decide +kernel

private theorem box19921_3_gram2_run : box19921_3_gram1_left.bind (run row19921Orientation.signs 6 0x10b3b073b352b05232b1b231) = box19921_3_gram2_run0 :=
  box19921_3_gram2_run0_eq

def box19921_3_gram2 : Tree 12 := .close 6 0x10b3b073b352b05232b1b231
private theorem box19921_3_gram2_checked : box19921_3_gram2.checkToFrom row19921Orientation.signs (fun _ => false) box19921_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box19921_3_gram2_run (by decide +kernel)

private def box19921_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_3_gram1_right.bind (run row19921Orientation.signs 2 0xa1b7b051))).map Grid.toRows)
private def box19921_3_gram3_run0 : Option (Grid 12) := box19921_3_gram3_run0Rows.map Grid.ofRows
private theorem box19921_3_gram3_run0_eq : (box19921_3_gram1_right.bind (run row19921Orientation.signs 2 0xa1b7b051)) = box19921_3_gram3_run0 := by decide +kernel

private theorem box19921_3_gram3_run : box19921_3_gram1_right.bind (run row19921Orientation.signs 2 0xa1b7b051) = box19921_3_gram3_run0 :=
  box19921_3_gram3_run0_eq

private def box19921_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_3_gram3_run0 0 0 3 11 (-79765293690797) false).map Grid.toRows)
private def box19921_3_gram3_left : Option (Grid 12) := box19921_3_gram3_leftRows.map Grid.ofRows
private theorem box19921_3_gram3_left_eq : splitChild? row19921Orientation.signs box19921_3_gram3_run0 0 0 3 11 (-79765293690797) false = box19921_3_gram3_left := by decide +kernel

private def box19921_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_3_gram3_run0 0 0 3 11 (-79765293690797) true).map Grid.toRows)
private def box19921_3_gram3_right : Option (Grid 12) := box19921_3_gram3_rightRows.map Grid.ofRows
private theorem box19921_3_gram3_right_eq : splitChild? row19921Orientation.signs box19921_3_gram3_run0 0 0 3 11 (-79765293690797) true = box19921_3_gram3_right := by decide +kernel

private def box19921_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_3_gram3_left.bind (run row19921Orientation.signs 32 0x31baa1b7b3a7b1a771b6a1b561a4a5b3a1b371b376a363b261b2b16276b16371b261b62164b0213063203210a3b7b3a721b6a1b561a4a5b3b25361b260b276b164b021303210a3b7b3a7a1b521b5a5b3b073b2536152a3b7b3a761a465b264b0a3b7a1b5a5b3b073))).map Grid.toRows)
private def box19921_3_gram4_run0 : Option (Grid 12) := box19921_3_gram4_run0Rows.map Grid.ofRows
private theorem box19921_3_gram4_run0_eq : (box19921_3_gram3_left.bind (run row19921Orientation.signs 32 0x31baa1b7b3a7b1a771b6a1b561a4a5b3a1b371b376a363b261b2b16276b16371b261b62164b0213063203210a3b7b3a721b6a1b561a4a5b3b25361b260b276b164b021303210a3b7b3a7a1b521b5a5b3b073b2536152a3b7b3a761a465b264b0a3b7a1b5a5b3b073)) = box19921_3_gram4_run0 := by decide +kernel

private def box19921_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_3_gram4_run0.bind (run row19921Orientation.signs 20 0x31baa1b7b3a7b1a771b6a1b561a4a5b3a1b371b376a363b261b2b16276b16371b261b62164b02130))).map Grid.toRows)
private def box19921_3_gram4_run32 : Option (Grid 12) := box19921_3_gram4_run32Rows.map Grid.ofRows
private theorem box19921_3_gram4_run32_eq : (box19921_3_gram4_run0.bind (run row19921Orientation.signs 20 0x31baa1b7b3a7b1a771b6a1b561a4a5b3a1b371b376a363b261b2b16276b16371b261b62164b02130)) = box19921_3_gram4_run32 := by decide +kernel

private theorem box19921_3_gram4_run : box19921_3_gram3_left.bind (run row19921Orientation.signs 52 0x31baa1b7b3a7b1a771b6a1b561a4a5b3a1b371b376a363b261b2b16276b16371b261b62164b0213063203210a3b7b3a721b6a1b561a4a5b3b25361b260b276b164b021303210a3b7b3a7a1b521b5a5b3b073b2536152a3b7b3a761a465b264b0a3b7a1b5a5b3b073) = box19921_3_gram4_run32 :=
  run_from_eq row19921Orientation.signs 32 20 0x31baa1b7b3a7b1a771b6a1b561a4a5b3a1b371b376a363b261b2b16276b16371b261b62164b0213063203210a3b7b3a721b6a1b561a4a5b3b25361b260b276b164b021303210a3b7b3a7a1b521b5a5b3b073b2536152a3b7b3a761a465b264b0a3b7a1b5a5b3b073 box19921_3_gram4_run0_eq (box19921_3_gram4_run32_eq)

def box19921_3_gram4 : Tree 12 := .close 52 0x31baa1b7b3a7b1a771b6a1b561a4a5b3a1b371b376a363b261b2b16276b16371b261b62164b0213063203210a3b7b3a721b6a1b561a4a5b3b25361b260b276b164b021303210a3b7b3a7a1b521b5a5b3b073b2536152a3b7b3a761a465b264b0a3b7a1b5a5b3b073
private theorem box19921_3_gram4_checked : box19921_3_gram4.checkToFrom row19921Orientation.signs (fun _ => false) box19921_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box19921_3_gram4_run (by decide +kernel)

private def box19921_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_3_gram3_right.bind (run row19921Orientation.signs 6 0xb152b2312130321021b5b253))).map Grid.toRows)
private def box19921_3_gram5_run0 : Option (Grid 12) := box19921_3_gram5_run0Rows.map Grid.ofRows
private theorem box19921_3_gram5_run0_eq : (box19921_3_gram3_right.bind (run row19921Orientation.signs 6 0xb152b2312130321021b5b253)) = box19921_3_gram5_run0 := by decide +kernel

private theorem box19921_3_gram5_run : box19921_3_gram3_right.bind (run row19921Orientation.signs 6 0xb152b2312130321021b5b253) = box19921_3_gram5_run0 :=
  box19921_3_gram5_run0_eq

def box19921_3_gram5 : Tree 12 := .close 6 0xb152b2312130321021b5b253
private theorem box19921_3_gram5_checked : box19921_3_gram5.checkToFrom row19921Orientation.signs (fun _ => false) box19921_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box19921_3_gram5_run (by decide +kernel)

def box19921_3_gram3 : Tree 12 := .split 2 0xa1b7b051 3 11 (-79765293690797) box19921_3_gram4 box19921_3_gram5
private theorem box19921_3_gram3_checked : box19921_3_gram3.checkToFrom row19921Orientation.signs (fun _ => false) box19921_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box19921_3_gram3_run box19921_3_gram3_left_eq box19921_3_gram3_right_eq box19921_3_gram4_checked box19921_3_gram5_checked

def box19921_3_gram1 : Tree 12 := .split 20 0x6052a532502121303210215321303210a2b3b2532153213032102153213032102153b45121303210 1 11 (67266597777411) box19921_3_gram2 box19921_3_gram3
private theorem box19921_3_gram1_checked : box19921_3_gram1.checkToFrom row19921Orientation.signs (fun _ => false) box19921_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box19921_3_gram1_run box19921_3_gram1_left_eq box19921_3_gram1_right_eq box19921_3_gram2_checked box19921_3_gram3_checked

private def box19921_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_3_gram0_right.bind (run row19921Orientation.signs 7 0x2130321072536052502121303210))).map Grid.toRows)
private def box19921_3_gram6_run0 : Option (Grid 12) := box19921_3_gram6_run0Rows.map Grid.ofRows
private theorem box19921_3_gram6_run0_eq : (box19921_3_gram0_right.bind (run row19921Orientation.signs 7 0x2130321072536052502121303210)) = box19921_3_gram6_run0 := by decide +kernel

private theorem box19921_3_gram6_run : box19921_3_gram0_right.bind (run row19921Orientation.signs 7 0x2130321072536052502121303210) = box19921_3_gram6_run0 :=
  box19921_3_gram6_run0_eq

private def box19921_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_3_gram6_run0 0 0 1 11 (159265810413838) false).map Grid.toRows)
private def box19921_3_gram6_left : Option (Grid 12) := box19921_3_gram6_leftRows.map Grid.ofRows
private theorem box19921_3_gram6_left_eq : splitChild? row19921Orientation.signs box19921_3_gram6_run0 0 0 1 11 (159265810413838) false = box19921_3_gram6_left := by decide +kernel

private def box19921_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_3_gram6_run0 0 0 1 11 (159265810413838) true).map Grid.toRows)
private def box19921_3_gram6_right : Option (Grid 12) := box19921_3_gram6_rightRows.map Grid.ofRows
private theorem box19921_3_gram6_right_eq : splitChild? row19921Orientation.signs box19921_3_gram6_run0 0 0 1 11 (159265810413838) true = box19921_3_gram6_right := by decide +kernel

private def box19921_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_3_gram6_left.bind (run row19921Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19921_3_gram7_run0 : Option (Grid 12) := box19921_3_gram7_run0Rows.map Grid.ofRows
private theorem box19921_3_gram7_run0_eq : (box19921_3_gram6_left.bind (run row19921Orientation.signs 1 0xb051)) = box19921_3_gram7_run0 := by decide +kernel

private theorem box19921_3_gram7_run : box19921_3_gram6_left.bind (run row19921Orientation.signs 1 0xb051) = box19921_3_gram7_run0 :=
  box19921_3_gram7_run0_eq

private def box19921_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_3_gram7_run0 0 0 3 11 (-79765293690797) false).map Grid.toRows)
private def box19921_3_gram7_left : Option (Grid 12) := box19921_3_gram7_leftRows.map Grid.ofRows
private theorem box19921_3_gram7_left_eq : splitChild? row19921Orientation.signs box19921_3_gram7_run0 0 0 3 11 (-79765293690797) false = box19921_3_gram7_left := by decide +kernel

private def box19921_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_3_gram7_run0 0 0 3 11 (-79765293690797) true).map Grid.toRows)
private def box19921_3_gram7_right : Option (Grid 12) := box19921_3_gram7_rightRows.map Grid.ofRows
private theorem box19921_3_gram7_right_eq : splitChild? row19921Orientation.signs box19921_3_gram7_run0 0 0 3 11 (-79765293690797) true = box19921_3_gram7_right := by decide +kernel

private def box19921_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_3_gram7_left.bind (run row19921Orientation.signs 32 0xa263a25363b26372764272414231742172402130321042a643a5217472b3b253a25364b0b4807240b420a3b7b3a742a6a5b3b0738073a25360b28471423164b0b480a3b7b3a781b543a587b3a5b385a3b0738073b25360b28471a3b7b3a781b5a8b387b3a5b370b385a3b073b253a3b7b3a7a5b3a3b7))).map Grid.toRows)
private def box19921_3_gram8_run0 : Option (Grid 12) := box19921_3_gram8_run0Rows.map Grid.ofRows
private theorem box19921_3_gram8_run0_eq : (box19921_3_gram7_left.bind (run row19921Orientation.signs 32 0xa263a25363b26372764272414231742172402130321042a643a5217472b3b253a25364b0b4807240b420a3b7b3a742a6a5b3b0738073a25360b28471423164b0b480a3b7b3a781b543a587b3a5b385a3b0738073b25360b28471a3b7b3a781b5a8b387b3a5b370b385a3b073b253a3b7b3a7a5b3a3b7)) = box19921_3_gram8_run0 := by decide +kernel

private def box19921_3_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_3_gram8_run0.bind (run row19921Orientation.signs 27 0xa263a25363b26372764272414231742172402130321042a643a5217472b3b253a25364b0b4807240b420a3b7b3a742a6a5b3b0738073))).map Grid.toRows)
private def box19921_3_gram8_run32 : Option (Grid 12) := box19921_3_gram8_run32Rows.map Grid.ofRows
private theorem box19921_3_gram8_run32_eq : (box19921_3_gram8_run0.bind (run row19921Orientation.signs 27 0xa263a25363b26372764272414231742172402130321042a643a5217472b3b253a25364b0b4807240b420a3b7b3a742a6a5b3b0738073)) = box19921_3_gram8_run32 := by decide +kernel

private theorem box19921_3_gram8_run : box19921_3_gram7_left.bind (run row19921Orientation.signs 59 0xa263a25363b26372764272414231742172402130321042a643a5217472b3b253a25364b0b4807240b420a3b7b3a742a6a5b3b0738073a25360b28471423164b0b480a3b7b3a781b543a587b3a5b385a3b0738073b25360b28471a3b7b3a781b5a8b387b3a5b370b385a3b073b253a3b7b3a7a5b3a3b7) = box19921_3_gram8_run32 :=
  run_from_eq row19921Orientation.signs 32 27 0xa263a25363b26372764272414231742172402130321042a643a5217472b3b253a25364b0b4807240b420a3b7b3a742a6a5b3b0738073a25360b28471423164b0b480a3b7b3a781b543a587b3a5b385a3b0738073b25360b28471a3b7b3a781b5a8b387b3a5b370b385a3b073b253a3b7b3a7a5b3a3b7 box19921_3_gram8_run0_eq (box19921_3_gram8_run32_eq)

def box19921_3_gram8 : Tree 12 := .close 59 0xa263a25363b26372764272414231742172402130321042a643a5217472b3b253a25364b0b4807240b420a3b7b3a742a6a5b3b0738073a25360b28471423164b0b480a3b7b3a781b543a587b3a5b385a3b0738073b25360b28471a3b7b3a781b5a8b387b3a5b370b385a3b073b253a3b7b3a7a5b3a3b7
private theorem box19921_3_gram8_checked : box19921_3_gram8.checkToFrom row19921Orientation.signs (fun _ => false) box19921_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box19921_3_gram8_run (by decide +kernel)

private def box19921_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_3_gram7_right.bind (run row19921Orientation.signs 32 0x7642763274326471427172417421432172402130321042a66174217476a3a253725363b2714270426471423174212130321042a643a561a4217476a3b253a2537253a15363b261b2647121303210a3b742a6a17561a4217476a3b253a2537253a15363b261b26471423121303210b3a8a3b742a661a42174a8b3a5b376a3b253a253a15364714231b3a8a3b742a643a5a17561a4a8b3a5b376a3a253a15363b261b264b06120b3a8a8b7a3b760b263b8b3a8a175a8b387b3a5b3b083b253))).map Grid.toRows)
private def box19921_3_gram9_run0 : Option (Grid 12) := box19921_3_gram9_run0Rows.map Grid.ofRows
private theorem box19921_3_gram9_run0_eq : (box19921_3_gram7_right.bind (run row19921Orientation.signs 32 0x7642763274326471427172417421432172402130321042a66174217476a3a253725363b2714270426471423174212130321042a643a561a4217476a3b253a2537253a15363b261b2647121303210a3b742a6a17561a4217476a3b253a2537253a15363b261b26471423121303210b3a8a3b742a661a42174a8b3a5b376a3b253a253a15364714231b3a8a3b742a643a5a17561a4a8b3a5b376a3a253a15363b261b264b06120b3a8a8b7a3b760b263b8b3a8a175a8b387b3a5b3b083b253)) = box19921_3_gram9_run0 := by decide +kernel

private def box19921_3_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_3_gram9_run0.bind (run row19921Orientation.signs 32 0x7642763274326471427172417421432172402130321042a66174217476a3a253725363b2714270426471423174212130321042a643a561a4217476a3b253a2537253a15363b261b2647121303210a3b742a6a17561a4217476a3b253a2537253a15363b261b26471423121303210b3a8a3b742a661a42174a8b3a5b376a3))).map Grid.toRows)
private def box19921_3_gram9_run32 : Option (Grid 12) := box19921_3_gram9_run32Rows.map Grid.ofRows
private theorem box19921_3_gram9_run32_eq : (box19921_3_gram9_run0.bind (run row19921Orientation.signs 32 0x7642763274326471427172417421432172402130321042a66174217476a3a253725363b2714270426471423174212130321042a643a561a4217476a3b253a2537253a15363b261b2647121303210a3b742a6a17561a4217476a3b253a2537253a15363b261b26471423121303210b3a8a3b742a661a42174a8b3a5b376a3)) = box19921_3_gram9_run32 := by decide +kernel

private def box19921_3_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_3_gram9_run32.bind (run row19921Orientation.signs 31 0x7642763274326471427172417421432172402130321042a66174217476a3a253725363b2714270426471423174212130321042a643a561a4217476a3b253))).map Grid.toRows)
private def box19921_3_gram9_run64 : Option (Grid 12) := box19921_3_gram9_run64Rows.map Grid.ofRows
private theorem box19921_3_gram9_run64_eq : (box19921_3_gram9_run32.bind (run row19921Orientation.signs 31 0x7642763274326471427172417421432172402130321042a66174217476a3a253725363b2714270426471423174212130321042a643a561a4217476a3b253)) = box19921_3_gram9_run64 := by decide +kernel

private theorem box19921_3_gram9_run : box19921_3_gram7_right.bind (run row19921Orientation.signs 95 0x7642763274326471427172417421432172402130321042a66174217476a3a253725363b2714270426471423174212130321042a643a561a4217476a3b253a2537253a15363b261b2647121303210a3b742a6a17561a4217476a3b253a2537253a15363b261b26471423121303210b3a8a3b742a661a42174a8b3a5b376a3b253a253a15364714231b3a8a3b742a643a5a17561a4a8b3a5b376a3a253a15363b261b264b06120b3a8a8b7a3b760b263b8b3a8a175a8b387b3a5b3b083b253) = box19921_3_gram9_run64 :=
  run_from_eq row19921Orientation.signs 32 63 0x7642763274326471427172417421432172402130321042a66174217476a3a253725363b2714270426471423174212130321042a643a561a4217476a3b253a2537253a15363b261b2647121303210a3b742a6a17561a4217476a3b253a2537253a15363b261b26471423121303210b3a8a3b742a661a42174a8b3a5b376a3b253a253a15364714231b3a8a3b742a643a5a17561a4a8b3a5b376a3a253a15363b261b264b06120b3a8a8b7a3b760b263b8b3a8a175a8b387b3a5b3b083b253 box19921_3_gram9_run0_eq (run_from_eq row19921Orientation.signs 32 31 0x7642763274326471427172417421432172402130321042a66174217476a3a253725363b2714270426471423174212130321042a643a561a4217476a3b253a2537253a15363b261b2647121303210a3b742a6a17561a4217476a3b253a2537253a15363b261b26471423121303210b3a8a3b742a661a42174a8b3a5b376a3 box19921_3_gram9_run32_eq (box19921_3_gram9_run64_eq))

def box19921_3_gram9 : Tree 12 := .close 95 0x7642763274326471427172417421432172402130321042a66174217476a3a253725363b2714270426471423174212130321042a643a561a4217476a3b253a2537253a15363b261b2647121303210a3b742a6a17561a4217476a3b253a2537253a15363b261b26471423121303210b3a8a3b742a661a42174a8b3a5b376a3b253a253a15364714231b3a8a3b742a643a5a17561a4a8b3a5b376a3a253a15363b261b264b06120b3a8a8b7a3b760b263b8b3a8a175a8b387b3a5b3b083b253
private theorem box19921_3_gram9_checked : box19921_3_gram9.checkToFrom row19921Orientation.signs (fun _ => false) box19921_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box19921_3_gram9_run (by decide +kernel)

def box19921_3_gram7 : Tree 12 := .split 1 0xb051 3 11 (-79765293690797) box19921_3_gram8 box19921_3_gram9
private theorem box19921_3_gram7_checked : box19921_3_gram7.checkToFrom row19921Orientation.signs (fun _ => false) box19921_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box19921_3_gram7_run box19921_3_gram7_left_eq box19921_3_gram7_right_eq box19921_3_gram8_checked box19921_3_gram9_checked

private def box19921_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_3_gram6_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_3_gram10_run0 : Option (Grid 12) := box19921_3_gram10_run0Rows.map Grid.ofRows
private theorem box19921_3_gram10_run0_eq : (box19921_3_gram6_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_3_gram10_run0 := by decide +kernel

private theorem box19921_3_gram10_run : box19921_3_gram6_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_3_gram10_run0 :=
  box19921_3_gram10_run0_eq

def box19921_3_gram10 : Tree 12 := .close 1 0xb031
private theorem box19921_3_gram10_checked : box19921_3_gram10.checkToFrom row19921Orientation.signs (fun _ => false) box19921_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box19921_3_gram10_run (by decide +kernel)

def box19921_3_gram6 : Tree 12 := .split 7 0x2130321072536052502121303210 1 11 (159265810413838) box19921_3_gram7 box19921_3_gram10
private theorem box19921_3_gram6_checked : box19921_3_gram6.checkToFrom row19921Orientation.signs (fun _ => false) box19921_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box19921_3_gram6_run box19921_3_gram6_left_eq box19921_3_gram6_right_eq box19921_3_gram7_checked box19921_3_gram10_checked

def box19921_3_gram0 : Tree 12 := .split 28 0x215321303210b3a7a3b7b3a72153723021303210a3b7b3a721537051502121303210a3b7b3a7b3a8a3b7b3a742b5b2652153547121303210 1 11 (113265994061431) box19921_3_gram1 box19921_3_gram6
private theorem box19921_3_gram0_checked : box19921_3_gram0.checkToFrom row19921Orientation.signs (fun _ => false) box19921_3_start = true :=
  Tree.checkToFrom_split_eq box19921_3_gram0_run box19921_3_gram0_left_eq box19921_3_gram0_right_eq box19921_3_gram1_checked box19921_3_gram6_checked

def box19921_3 : CoherenceTree 12 := .box box19921_3_gram0

theorem box19921_3_checked : box19921_3.withAngles row19921Pattern row19921Orientation.signs row19921Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19921Pattern) (s := row19921Orientation.signs) (cuts := row19921Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box19921_3_gram0)
    box19921_3_start_eq box19921_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
