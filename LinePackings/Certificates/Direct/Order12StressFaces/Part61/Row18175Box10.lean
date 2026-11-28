module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18175 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18175_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18175Pattern row18175Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box18175_10_start : Option (Grid 12) := box18175_10_startRows.map Grid.ofRows
private theorem box18175_10_start_eq : (some (angleStart row18175Pattern row18175Cuts (207482242207841, 207851678114774))) = box18175_10_start := by decide +kernel

private def box18175_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_10_start.bind (run row18175Orientation.signs 11 0x215321303210213021533210215387b1804121303210))).map Grid.toRows)
private def box18175_10_gram0_run0 : Option (Grid 12) := box18175_10_gram0_run0Rows.map Grid.ofRows
private theorem box18175_10_gram0_run0_eq : (box18175_10_start.bind (run row18175Orientation.signs 11 0x215321303210213021533210215387b1804121303210)) = box18175_10_gram0_run0 := by decide +kernel

private theorem box18175_10_gram0_run : box18175_10_start.bind (run row18175Orientation.signs 11 0x215321303210213021533210215387b1804121303210) = box18175_10_gram0_run0 :=
  box18175_10_gram0_run0_eq

private def box18175_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_10_gram0_run0 0 0 1 10 (128934245755222) false).map Grid.toRows)
private def box18175_10_gram0_left : Option (Grid 12) := box18175_10_gram0_leftRows.map Grid.ofRows
private theorem box18175_10_gram0_left_eq : splitChild? row18175Orientation.signs box18175_10_gram0_run0 0 0 1 10 (128934245755222) false = box18175_10_gram0_left := by decide +kernel

private def box18175_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_10_gram0_run0 0 0 1 10 (128934245755222) true).map Grid.toRows)
private def box18175_10_gram0_right : Option (Grid 12) := box18175_10_gram0_rightRows.map Grid.ofRows
private theorem box18175_10_gram0_right_eq : splitChild? row18175Orientation.signs box18175_10_gram0_run0 0 0 1 10 (128934245755222) true = box18175_10_gram0_right := by decide +kernel

private def box18175_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_10_gram0_left.bind (run row18175Orientation.signs 32 0x52b3b2a3ba73b352ba32a231a32121303210a3b7b3a7a2b521a5b2a3ba73b352a132b2a1ba21a32121303210a3b7b3a7a2b5ba73b352a132b2a1ba21a32121303210a3b7b3a7b352a132b2a1ba21a32121303210a3b7b352a152b2a1ba212130321021a5a152b2a121303210))).map Grid.toRows)
private def box18175_10_gram1_run0 : Option (Grid 12) := box18175_10_gram1_run0Rows.map Grid.ofRows
private theorem box18175_10_gram1_run0_eq : (box18175_10_gram0_left.bind (run row18175Orientation.signs 32 0x52b3b2a3ba73b352ba32a231a32121303210a3b7b3a7a2b521a5b2a3ba73b352a132b2a1ba21a32121303210a3b7b3a7a2b5ba73b352a132b2a1ba21a32121303210a3b7b3a7b352a132b2a1ba21a32121303210a3b7b352a152b2a1ba212130321021a5a152b2a121303210)) = box18175_10_gram1_run0 := by decide +kernel

private def box18175_10_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_10_gram1_run0.bind (run row18175Orientation.signs 22 0x52b3b2a3ba73b352ba32a231a32121303210a3b7b3a7a2b521a5b2a3ba73b352a132b2a1ba21a32121303210))).map Grid.toRows)
private def box18175_10_gram1_run32 : Option (Grid 12) := box18175_10_gram1_run32Rows.map Grid.ofRows
private theorem box18175_10_gram1_run32_eq : (box18175_10_gram1_run0.bind (run row18175Orientation.signs 22 0x52b3b2a3ba73b352ba32a231a32121303210a3b7b3a7a2b521a5b2a3ba73b352a132b2a1ba21a32121303210)) = box18175_10_gram1_run32 := by decide +kernel

private theorem box18175_10_gram1_run : box18175_10_gram0_left.bind (run row18175Orientation.signs 54 0x52b3b2a3ba73b352ba32a231a32121303210a3b7b3a7a2b521a5b2a3ba73b352a132b2a1ba21a32121303210a3b7b3a7a2b5ba73b352a132b2a1ba21a32121303210a3b7b3a7b352a132b2a1ba21a32121303210a3b7b352a152b2a1ba212130321021a5a152b2a121303210) = box18175_10_gram1_run32 :=
  run_from_eq row18175Orientation.signs 32 22 0x52b3b2a3ba73b352ba32a231a32121303210a3b7b3a7a2b521a5b2a3ba73b352a132b2a1ba21a32121303210a3b7b3a7a2b5ba73b352a132b2a1ba21a32121303210a3b7b3a7b352a132b2a1ba21a32121303210a3b7b352a152b2a1ba212130321021a5a152b2a121303210 box18175_10_gram1_run0_eq (box18175_10_gram1_run32_eq)

def box18175_10_gram1 : Tree 12 := .close 54 0x52b3b2a3ba73b352ba32a231a32121303210a3b7b3a7a2b521a5b2a3ba73b352a132b2a1ba21a32121303210a3b7b3a7a2b5ba73b352a132b2a1ba21a32121303210a3b7b3a7b352a132b2a1ba21a32121303210a3b7b352a152b2a1ba212130321021a5a152b2a121303210
private theorem box18175_10_gram1_checked : box18175_10_gram1.checkToFrom row18175Orientation.signs (fun _ => false) box18175_10_gram0_left = true :=
  Tree.checkToFrom_close_eq box18175_10_gram1_run (by decide +kernel)

private def box18175_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_10_gram0_right.bind (run row18175Orientation.signs 11 0x2130321021535021213032102153ba71a34121303210))).map Grid.toRows)
private def box18175_10_gram2_run0 : Option (Grid 12) := box18175_10_gram2_run0Rows.map Grid.ofRows
private theorem box18175_10_gram2_run0_eq : (box18175_10_gram0_right.bind (run row18175Orientation.signs 11 0x2130321021535021213032102153ba71a34121303210)) = box18175_10_gram2_run0 := by decide +kernel

private theorem box18175_10_gram2_run : box18175_10_gram0_right.bind (run row18175Orientation.signs 11 0x2130321021535021213032102153ba71a34121303210) = box18175_10_gram2_run0 :=
  box18175_10_gram2_run0_eq

private def box18175_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_10_gram2_run0 0 0 3 10 (-69417087418459) false).map Grid.toRows)
private def box18175_10_gram2_left : Option (Grid 12) := box18175_10_gram2_leftRows.map Grid.ofRows
private theorem box18175_10_gram2_left_eq : splitChild? row18175Orientation.signs box18175_10_gram2_run0 0 0 3 10 (-69417087418459) false = box18175_10_gram2_left := by decide +kernel

private def box18175_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_10_gram2_run0 0 0 3 10 (-69417087418459) true).map Grid.toRows)
private def box18175_10_gram2_right : Option (Grid 12) := box18175_10_gram2_rightRows.map Grid.ofRows
private theorem box18175_10_gram2_right_eq : splitChild? row18175Orientation.signs box18175_10_gram2_run0 0 0 3 10 (-69417087418459) true = box18175_10_gram2_right := by decide +kernel

private def box18175_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_10_gram2_left.bind (run row18175Orientation.signs 16 0x72b172817230213032b5b1a5b2a372a3a34172a0b3a770a3a043a132a041a431))).map Grid.toRows)
private def box18175_10_gram3_run0 : Option (Grid 12) := box18175_10_gram3_run0Rows.map Grid.ofRows
private theorem box18175_10_gram3_run0_eq : (box18175_10_gram2_left.bind (run row18175Orientation.signs 16 0x72b172817230213032b5b1a5b2a372a3a34172a0b3a770a3a043a132a041a431)) = box18175_10_gram3_run0 := by decide +kernel

private theorem box18175_10_gram3_run : box18175_10_gram2_left.bind (run row18175Orientation.signs 16 0x72b172817230213032b5b1a5b2a372a3a34172a0b3a770a3a043a132a041a431) = box18175_10_gram3_run0 :=
  box18175_10_gram3_run0_eq

def box18175_10_gram3 : Tree 12 := .close 16 0x72b172817230213032b5b1a5b2a372a3a34172a0b3a770a3a043a132a041a431
private theorem box18175_10_gram3_checked : box18175_10_gram3.checkToFrom row18175Orientation.signs (fun _ => false) box18175_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box18175_10_gram3_run (by decide +kernel)

private theorem box18175_10_gram4_run : box18175_10_gram2_right.bind (run row18175Orientation.signs 0 0x0) = box18175_10_gram2_right :=
  run_from_zero row18175Orientation.signs 0 box18175_10_gram2_right

private def box18175_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_10_gram2_right 0 0 1 10 (168392961934998) false).map Grid.toRows)
private def box18175_10_gram4_left : Option (Grid 12) := box18175_10_gram4_leftRows.map Grid.ofRows
private theorem box18175_10_gram4_left_eq : splitChild? row18175Orientation.signs box18175_10_gram2_right 0 0 1 10 (168392961934998) false = box18175_10_gram4_left := by decide +kernel

private def box18175_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_10_gram2_right 0 0 1 10 (168392961934998) true).map Grid.toRows)
private def box18175_10_gram4_right : Option (Grid 12) := box18175_10_gram4_rightRows.map Grid.ofRows
private theorem box18175_10_gram4_right_eq : splitChild? row18175Orientation.signs box18175_10_gram2_right 0 0 1 10 (168392961934998) true = box18175_10_gram4_right := by decide +kernel

private def box18175_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_10_gram4_left.bind (run row18175Orientation.signs 2 0x87b1b1a5))).map Grid.toRows)
private def box18175_10_gram5_run0 : Option (Grid 12) := box18175_10_gram5_run0Rows.map Grid.ofRows
private theorem box18175_10_gram5_run0_eq : (box18175_10_gram4_left.bind (run row18175Orientation.signs 2 0x87b1b1a5)) = box18175_10_gram5_run0 := by decide +kernel

private theorem box18175_10_gram5_run : box18175_10_gram4_left.bind (run row18175Orientation.signs 2 0x87b1b1a5) = box18175_10_gram5_run0 :=
  box18175_10_gram5_run0_eq

private def box18175_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_10_gram5_run0 0 0 3 10 (-46911403141355) false).map Grid.toRows)
private def box18175_10_gram5_left : Option (Grid 12) := box18175_10_gram5_leftRows.map Grid.ofRows
private theorem box18175_10_gram5_left_eq : splitChild? row18175Orientation.signs box18175_10_gram5_run0 0 0 3 10 (-46911403141355) false = box18175_10_gram5_left := by decide +kernel

private def box18175_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_10_gram5_run0 0 0 3 10 (-46911403141355) true).map Grid.toRows)
private def box18175_10_gram5_right : Option (Grid 12) := box18175_10_gram5_rightRows.map Grid.ofRows
private theorem box18175_10_gram5_right_eq : splitChild? row18175Orientation.signs box18175_10_gram5_run0 0 0 3 10 (-46911403141355) true = box18175_10_gram5_right := by decide +kernel

private def box18175_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_10_gram5_left.bind (run row18175Orientation.signs 4 0x97a395a372a391a3))).map Grid.toRows)
private def box18175_10_gram6_run0 : Option (Grid 12) := box18175_10_gram6_run0Rows.map Grid.ofRows
private theorem box18175_10_gram6_run0_eq : (box18175_10_gram5_left.bind (run row18175Orientation.signs 4 0x97a395a372a391a3)) = box18175_10_gram6_run0 := by decide +kernel

private theorem box18175_10_gram6_run : box18175_10_gram5_left.bind (run row18175Orientation.signs 4 0x97a395a372a391a3) = box18175_10_gram6_run0 :=
  box18175_10_gram6_run0_eq

private def box18175_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_10_gram6_run0 0 0 1 10 (148663603845110) false).map Grid.toRows)
private def box18175_10_gram6_left : Option (Grid 12) := box18175_10_gram6_leftRows.map Grid.ofRows
private theorem box18175_10_gram6_left_eq : splitChild? row18175Orientation.signs box18175_10_gram6_run0 0 0 1 10 (148663603845110) false = box18175_10_gram6_left := by decide +kernel

private def box18175_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_10_gram6_run0 0 0 1 10 (148663603845110) true).map Grid.toRows)
private def box18175_10_gram6_right : Option (Grid 12) := box18175_10_gram6_rightRows.map Grid.ofRows
private theorem box18175_10_gram6_right_eq : splitChild? row18175Orientation.signs box18175_10_gram6_run0 0 0 1 10 (148663603845110) true = box18175_10_gram6_right := by decide +kernel

private def box18175_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_10_gram6_left.bind (run row18175Orientation.signs 32 0x928698b3b9a392a3b983ba73a273839298729862b35287b182b172b12130b2107210321083b7b3a79286b1a521a5b98498b3b9a392a370a3ba73986287b182b19871a051b431b031ba2150212130b410b310321083b7b3a79286a2b5b1a521a5b2a392a3ba73b052913287b182b1b031ba212130b3103210b3a79286a2b5b9a5b1a5b2a3ba73b352b05282b19871b031ba2121303210b3a7b1a5b2a3b073b35287b1b2a182a1ba2172a021303210a8b7b3a7b1a521a570a3a051ba21))).map Grid.toRows)
private def box18175_10_gram7_run0 : Option (Grid 12) := box18175_10_gram7_run0Rows.map Grid.ofRows
private theorem box18175_10_gram7_run0_eq : (box18175_10_gram6_left.bind (run row18175Orientation.signs 32 0x928698b3b9a392a3b983ba73a273839298729862b35287b182b172b12130b2107210321083b7b3a79286b1a521a5b98498b3b9a392a370a3ba73986287b182b19871a051b431b031ba2150212130b410b310321083b7b3a79286a2b5b1a521a5b2a392a3ba73b052913287b182b1b031ba212130b3103210b3a79286a2b5b9a5b1a5b2a3ba73b352b05282b19871b031ba2121303210b3a7b1a5b2a3b073b35287b1b2a182a1ba2172a021303210a8b7b3a7b1a521a570a3a051ba21)) = box18175_10_gram7_run0 := by decide +kernel

private def box18175_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_10_gram7_run0.bind (run row18175Orientation.signs 32 0x928698b3b9a392a3b983ba73a273839298729862b35287b182b172b12130b2107210321083b7b3a79286b1a521a5b98498b3b9a392a370a3ba73986287b182b19871a051b431b031ba2150212130b410b310321083b7b3a79286a2b5b1a521a5b2a392a3ba73b052913287b182b1b031ba212130b3103210b3a79286))).map Grid.toRows)
private def box18175_10_gram7_run32 : Option (Grid 12) := box18175_10_gram7_run32Rows.map Grid.ofRows
private theorem box18175_10_gram7_run32_eq : (box18175_10_gram7_run0.bind (run row18175Orientation.signs 32 0x928698b3b9a392a3b983ba73a273839298729862b35287b182b172b12130b2107210321083b7b3a79286b1a521a5b98498b3b9a392a370a3ba73986287b182b19871a051b431b031ba2150212130b410b310321083b7b3a79286a2b5b1a521a5b2a392a3ba73b052913287b182b1b031ba212130b3103210b3a79286)) = box18175_10_gram7_run32 := by decide +kernel

private def box18175_10_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_10_gram7_run32.bind (run row18175Orientation.signs 30 0x928698b3b9a392a3b983ba73a273839298729862b35287b182b172b12130b2107210321083b7b3a79286b1a521a5b98498b3b9a392a370a3ba739862))).map Grid.toRows)
private def box18175_10_gram7_run64 : Option (Grid 12) := box18175_10_gram7_run64Rows.map Grid.ofRows
private theorem box18175_10_gram7_run64_eq : (box18175_10_gram7_run32.bind (run row18175Orientation.signs 30 0x928698b3b9a392a3b983ba73a273839298729862b35287b182b172b12130b2107210321083b7b3a79286b1a521a5b98498b3b9a392a370a3ba739862)) = box18175_10_gram7_run64 := by decide +kernel

private theorem box18175_10_gram7_run : box18175_10_gram6_left.bind (run row18175Orientation.signs 94 0x928698b3b9a392a3b983ba73a273839298729862b35287b182b172b12130b2107210321083b7b3a79286b1a521a5b98498b3b9a392a370a3ba73986287b182b19871a051b431b031ba2150212130b410b310321083b7b3a79286a2b5b1a521a5b2a392a3ba73b052913287b182b1b031ba212130b3103210b3a79286a2b5b9a5b1a5b2a3ba73b352b05282b19871b031ba2121303210b3a7b1a5b2a3b073b35287b1b2a182a1ba2172a021303210a8b7b3a7b1a521a570a3a051ba21) = box18175_10_gram7_run64 :=
  run_from_eq row18175Orientation.signs 32 62 0x928698b3b9a392a3b983ba73a273839298729862b35287b182b172b12130b2107210321083b7b3a79286b1a521a5b98498b3b9a392a370a3ba73986287b182b19871a051b431b031ba2150212130b410b310321083b7b3a79286a2b5b1a521a5b2a392a3ba73b052913287b182b1b031ba212130b3103210b3a79286a2b5b9a5b1a5b2a3ba73b352b05282b19871b031ba2121303210b3a7b1a5b2a3b073b35287b1b2a182a1ba2172a021303210a8b7b3a7b1a521a570a3a051ba21 box18175_10_gram7_run0_eq (run_from_eq row18175Orientation.signs 32 30 0x928698b3b9a392a3b983ba73a273839298729862b35287b182b172b12130b2107210321083b7b3a79286b1a521a5b98498b3b9a392a370a3ba73986287b182b19871a051b431b031ba2150212130b410b310321083b7b3a79286a2b5b1a521a5b2a392a3ba73b052913287b182b1b031ba212130b3103210b3a79286 box18175_10_gram7_run32_eq (box18175_10_gram7_run64_eq))

def box18175_10_gram7 : Tree 12 := .close 94 0x928698b3b9a392a3b983ba73a273839298729862b35287b182b172b12130b2107210321083b7b3a79286b1a521a5b98498b3b9a392a370a3ba73986287b182b19871a051b431b031ba2150212130b410b310321083b7b3a79286a2b5b1a521a5b2a392a3ba73b052913287b182b1b031ba212130b3103210b3a79286a2b5b9a5b1a5b2a3ba73b352b05282b19871b031ba2121303210b3a7b1a5b2a3b073b35287b1b2a182a1ba2172a021303210a8b7b3a7b1a521a570a3a051ba21
private theorem box18175_10_gram7_checked : box18175_10_gram7.checkToFrom row18175Orientation.signs (fun _ => false) box18175_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box18175_10_gram7_run (by decide +kernel)

private def box18175_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_10_gram6_right.bind (run row18175Orientation.signs 32 0x918498728172986272b17281b271827121302187928672b5b2a392a372a3754387b175a19871827172a032a07430b3a7b1a574a391a371a370a3a04354a1a451a041a431))).map Grid.toRows)
private def box18175_10_gram8_run0 : Option (Grid 12) := box18175_10_gram8_run0Rows.map Grid.ofRows
private theorem box18175_10_gram8_run0_eq : (box18175_10_gram6_right.bind (run row18175Orientation.signs 32 0x918498728172986272b17281b271827121302187928672b5b2a392a372a3754387b175a19871827172a032a07430b3a7b1a574a391a371a370a3a04354a1a451a041a431)) = box18175_10_gram8_run0 := by decide +kernel

private def box18175_10_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_10_gram8_run0.bind (run row18175Orientation.signs 2 0x91849872))).map Grid.toRows)
private def box18175_10_gram8_run32 : Option (Grid 12) := box18175_10_gram8_run32Rows.map Grid.ofRows
private theorem box18175_10_gram8_run32_eq : (box18175_10_gram8_run0.bind (run row18175Orientation.signs 2 0x91849872)) = box18175_10_gram8_run32 := by decide +kernel

private theorem box18175_10_gram8_run : box18175_10_gram6_right.bind (run row18175Orientation.signs 34 0x918498728172986272b17281b271827121302187928672b5b2a392a372a3754387b175a19871827172a032a07430b3a7b1a574a391a371a370a3a04354a1a451a041a431) = box18175_10_gram8_run32 :=
  run_from_eq row18175Orientation.signs 32 2 0x918498728172986272b17281b271827121302187928672b5b2a392a372a3754387b175a19871827172a032a07430b3a7b1a574a391a371a370a3a04354a1a451a041a431 box18175_10_gram8_run0_eq (box18175_10_gram8_run32_eq)

def box18175_10_gram8 : Tree 12 := .close 34 0x918498728172986272b17281b271827121302187928672b5b2a392a372a3754387b175a19871827172a032a07430b3a7b1a574a391a371a370a3a04354a1a451a041a431
private theorem box18175_10_gram8_checked : box18175_10_gram8.checkToFrom row18175Orientation.signs (fun _ => false) box18175_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box18175_10_gram8_run (by decide +kernel)

def box18175_10_gram6 : Tree 12 := .split 4 0x97a395a372a391a3 1 10 (148663603845110) box18175_10_gram7 box18175_10_gram8
private theorem box18175_10_gram6_checked : box18175_10_gram6.checkToFrom row18175Orientation.signs (fun _ => false) box18175_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box18175_10_gram6_run box18175_10_gram6_left_eq box18175_10_gram6_right_eq box18175_10_gram7_checked box18175_10_gram8_checked

private def box18175_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_10_gram5_right.bind (run row18175Orientation.signs 12 0x92a6a69292a6a69292a6a69292a6a69292a692a372a3a253))).map Grid.toRows)
private def box18175_10_gram9_run0 : Option (Grid 12) := box18175_10_gram9_run0Rows.map Grid.ofRows
private theorem box18175_10_gram9_run0_eq : (box18175_10_gram5_right.bind (run row18175Orientation.signs 12 0x92a6a69292a6a69292a6a69292a6a69292a692a372a3a253)) = box18175_10_gram9_run0 := by decide +kernel

private theorem box18175_10_gram9_run : box18175_10_gram5_right.bind (run row18175Orientation.signs 12 0x92a6a69292a6a69292a6a69292a6a69292a692a372a3a253) = box18175_10_gram9_run0 :=
  box18175_10_gram9_run0_eq

private def box18175_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_10_gram9_run0 0 0 1 10 (148663603845110) false).map Grid.toRows)
private def box18175_10_gram9_left : Option (Grid 12) := box18175_10_gram9_leftRows.map Grid.ofRows
private theorem box18175_10_gram9_left_eq : splitChild? row18175Orientation.signs box18175_10_gram9_run0 0 0 1 10 (148663603845110) false = box18175_10_gram9_left := by decide +kernel

private def box18175_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_10_gram9_run0 0 0 1 10 (148663603845110) true).map Grid.toRows)
private def box18175_10_gram9_right : Option (Grid 12) := box18175_10_gram9_rightRows.map Grid.ofRows
private theorem box18175_10_gram9_right_eq : splitChild? row18175Orientation.signs box18175_10_gram9_run0 0 0 1 10 (148663603845110) true = box18175_10_gram9_right := by decide +kernel

private def box18175_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_10_gram9_left.bind (run row18175Orientation.signs 32 0x40212140213042103210429692a321a3a25342a0213042103210649892a621a3a253a69298628271a05150212130321021a592a372a3a25387b172b1b2a121303210b1a521a5a431ba21))).map Grid.toRows)
private def box18175_10_gram10_run0 : Option (Grid 12) := box18175_10_gram10_run0Rows.map Grid.ofRows
private theorem box18175_10_gram10_run0_eq : (box18175_10_gram9_left.bind (run row18175Orientation.signs 32 0x40212140213042103210429692a321a3a25342a0213042103210649892a621a3a253a69298628271a05150212130321021a592a372a3a25387b172b1b2a121303210b1a521a5a431ba21)) = box18175_10_gram10_run0 := by decide +kernel

private def box18175_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_10_gram10_run0.bind (run row18175Orientation.signs 5 0x40212140213042103210))).map Grid.toRows)
private def box18175_10_gram10_run32 : Option (Grid 12) := box18175_10_gram10_run32Rows.map Grid.ofRows
private theorem box18175_10_gram10_run32_eq : (box18175_10_gram10_run0.bind (run row18175Orientation.signs 5 0x40212140213042103210)) = box18175_10_gram10_run32 := by decide +kernel

private theorem box18175_10_gram10_run : box18175_10_gram9_left.bind (run row18175Orientation.signs 37 0x40212140213042103210429692a321a3a25342a0213042103210649892a621a3a253a69298628271a05150212130321021a592a372a3a25387b172b1b2a121303210b1a521a5a431ba21) = box18175_10_gram10_run32 :=
  run_from_eq row18175Orientation.signs 32 5 0x40212140213042103210429692a321a3a25342a0213042103210649892a621a3a253a69298628271a05150212130321021a592a372a3a25387b172b1b2a121303210b1a521a5a431ba21 box18175_10_gram10_run0_eq (box18175_10_gram10_run32_eq)

def box18175_10_gram10 : Tree 12 := .close 37 0x40212140213042103210429692a321a3a25342a0213042103210649892a621a3a253a69298628271a05150212130321021a592a372a3a25387b172b1b2a121303210b1a521a5a431ba21
private theorem box18175_10_gram10_checked : box18175_10_gram10.checkToFrom row18175Orientation.signs (fun _ => false) box18175_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box18175_10_gram10_run (by decide +kernel)

private def box18175_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_10_gram9_right.bind (run row18175Orientation.signs 32 0x214021303210429692a3a25321433240649842969862827142312130649892a692a372a3a2532153a6929862827132a092a692a372a3a69272b1b251a051502132a02130421092a372a3a25387b132a0b1a5ba71a051a041a431))).map Grid.toRows)
private def box18175_10_gram11_run0 : Option (Grid 12) := box18175_10_gram11_run0Rows.map Grid.ofRows
private theorem box18175_10_gram11_run0_eq : (box18175_10_gram9_right.bind (run row18175Orientation.signs 32 0x214021303210429692a3a25321433240649842969862827142312130649892a692a372a3a2532153a6929862827132a092a692a372a3a69272b1b251a051502132a02130421092a372a3a25387b132a0b1a5ba71a051a041a431)) = box18175_10_gram11_run0 := by decide +kernel

private def box18175_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_10_gram11_run0.bind (run row18175Orientation.signs 13 0x214021303210429692a3a2532143324064984296986282714231))).map Grid.toRows)
private def box18175_10_gram11_run32 : Option (Grid 12) := box18175_10_gram11_run32Rows.map Grid.ofRows
private theorem box18175_10_gram11_run32_eq : (box18175_10_gram11_run0.bind (run row18175Orientation.signs 13 0x214021303210429692a3a2532143324064984296986282714231)) = box18175_10_gram11_run32 := by decide +kernel

private theorem box18175_10_gram11_run : box18175_10_gram9_right.bind (run row18175Orientation.signs 45 0x214021303210429692a3a25321433240649842969862827142312130649892a692a372a3a2532153a6929862827132a092a692a372a3a69272b1b251a051502132a02130421092a372a3a25387b132a0b1a5ba71a051a041a431) = box18175_10_gram11_run32 :=
  run_from_eq row18175Orientation.signs 32 13 0x214021303210429692a3a25321433240649842969862827142312130649892a692a372a3a2532153a6929862827132a092a692a372a3a69272b1b251a051502132a02130421092a372a3a25387b132a0b1a5ba71a051a041a431 box18175_10_gram11_run0_eq (box18175_10_gram11_run32_eq)

def box18175_10_gram11 : Tree 12 := .close 45 0x214021303210429692a3a25321433240649842969862827142312130649892a692a372a3a2532153a6929862827132a092a692a372a3a69272b1b251a051502132a02130421092a372a3a25387b132a0b1a5ba71a051a041a431
private theorem box18175_10_gram11_checked : box18175_10_gram11.checkToFrom row18175Orientation.signs (fun _ => false) box18175_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box18175_10_gram11_run (by decide +kernel)

def box18175_10_gram9 : Tree 12 := .split 12 0x92a6a69292a6a69292a6a69292a6a69292a692a372a3a253 1 10 (148663603845110) box18175_10_gram10 box18175_10_gram11
private theorem box18175_10_gram9_checked : box18175_10_gram9.checkToFrom row18175Orientation.signs (fun _ => false) box18175_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box18175_10_gram9_run box18175_10_gram9_left_eq box18175_10_gram9_right_eq box18175_10_gram10_checked box18175_10_gram11_checked

def box18175_10_gram5 : Tree 12 := .split 2 0x87b1b1a5 3 10 (-46911403141355) box18175_10_gram6 box18175_10_gram9
private theorem box18175_10_gram5_checked : box18175_10_gram5.checkToFrom row18175Orientation.signs (fun _ => false) box18175_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box18175_10_gram5_run box18175_10_gram5_left_eq box18175_10_gram5_right_eq box18175_10_gram6_checked box18175_10_gram9_checked

private def box18175_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_10_gram4_right.bind (run row18175Orientation.signs 32 0x708480a287b1a8b082a07480a84087407430a8b78296b1a592a371a370a3a253a04380a2b05287b170a1a8718271b0718071a451a341a041a431803132a098407230a13021307210a8b7b1a590a4b2a372a371a370a3b073a2532153a04387b170a1ba718071a451a341a041a43132a0a130b3a7b3a5b1a571a390a370a3a04370a1ba71a451a351a051a041a431))).map Grid.toRows)
private def box18175_10_gram12_run0 : Option (Grid 12) := box18175_10_gram12_run0Rows.map Grid.ofRows
private theorem box18175_10_gram12_run0_eq : (box18175_10_gram4_right.bind (run row18175Orientation.signs 32 0x708480a287b1a8b082a07480a84087407430a8b78296b1a592a371a370a3a253a04380a2b05287b170a1a8718271b0718071a451a341a041a431803132a098407230a13021307210a8b7b1a590a4b2a372a371a370a3b073a2532153a04387b170a1ba718071a451a341a041a43132a0a130b3a7b3a5b1a571a390a370a3a04370a1ba71a451a351a051a041a431)) = box18175_10_gram12_run0 := by decide +kernel

private def box18175_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_10_gram12_run0.bind (run row18175Orientation.signs 32 0x708480a287b1a8b082a07480a84087407430a8b78296b1a592a371a370a3a253a04380a2b05287b170a1a8718271b0718071a451a341a041a431803132a098407230a13021307210a8b7b1a590a4))).map Grid.toRows)
private def box18175_10_gram12_run32 : Option (Grid 12) := box18175_10_gram12_run32Rows.map Grid.ofRows
private theorem box18175_10_gram12_run32_eq : (box18175_10_gram12_run0.bind (run row18175Orientation.signs 32 0x708480a287b1a8b082a07480a84087407430a8b78296b1a592a371a370a3a253a04380a2b05287b170a1a8718271b0718071a451a341a041a431803132a098407230a13021307210a8b7b1a590a4)) = box18175_10_gram12_run32 := by decide +kernel

private def box18175_10_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_10_gram12_run32.bind (run row18175Orientation.signs 7 0x708480a287b1a8b082a07480a840))).map Grid.toRows)
private def box18175_10_gram12_run64 : Option (Grid 12) := box18175_10_gram12_run64Rows.map Grid.ofRows
private theorem box18175_10_gram12_run64_eq : (box18175_10_gram12_run32.bind (run row18175Orientation.signs 7 0x708480a287b1a8b082a07480a840)) = box18175_10_gram12_run64 := by decide +kernel

private theorem box18175_10_gram12_run : box18175_10_gram4_right.bind (run row18175Orientation.signs 71 0x708480a287b1a8b082a07480a84087407430a8b78296b1a592a371a370a3a253a04380a2b05287b170a1a8718271b0718071a451a341a041a431803132a098407230a13021307210a8b7b1a590a4b2a372a371a370a3b073a2532153a04387b170a1ba718071a451a341a041a43132a0a130b3a7b3a5b1a571a390a370a3a04370a1ba71a451a351a051a041a431) = box18175_10_gram12_run64 :=
  run_from_eq row18175Orientation.signs 32 39 0x708480a287b1a8b082a07480a84087407430a8b78296b1a592a371a370a3a253a04380a2b05287b170a1a8718271b0718071a451a341a041a431803132a098407230a13021307210a8b7b1a590a4b2a372a371a370a3b073a2532153a04387b170a1ba718071a451a341a041a43132a0a130b3a7b3a5b1a571a390a370a3a04370a1ba71a451a351a051a041a431 box18175_10_gram12_run0_eq (run_from_eq row18175Orientation.signs 32 7 0x708480a287b1a8b082a07480a84087407430a8b78296b1a592a371a370a3a253a04380a2b05287b170a1a8718271b0718071a451a341a041a431803132a098407230a13021307210a8b7b1a590a4 box18175_10_gram12_run32_eq (box18175_10_gram12_run64_eq))

def box18175_10_gram12 : Tree 12 := .close 71 0x708480a287b1a8b082a07480a84087407430a8b78296b1a592a371a370a3a253a04380a2b05287b170a1a8718271b0718071a451a341a041a431803132a098407230a13021307210a8b7b1a590a4b2a372a371a370a3b073a2532153a04387b170a1ba718071a451a341a041a43132a0a130b3a7b3a5b1a571a390a370a3a04370a1ba71a451a351a051a041a431
private theorem box18175_10_gram12_checked : box18175_10_gram12.checkToFrom row18175Orientation.signs (fun _ => false) box18175_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box18175_10_gram12_run (by decide +kernel)

def box18175_10_gram4 : Tree 12 := .split 0 0x0 1 10 (168392961934998) box18175_10_gram5 box18175_10_gram12
private theorem box18175_10_gram4_checked : box18175_10_gram4.checkToFrom row18175Orientation.signs (fun _ => false) box18175_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box18175_10_gram4_run box18175_10_gram4_left_eq box18175_10_gram4_right_eq box18175_10_gram5_checked box18175_10_gram12_checked

def box18175_10_gram2 : Tree 12 := .split 11 0x2130321021535021213032102153ba71a34121303210 3 10 (-69417087418459) box18175_10_gram3 box18175_10_gram4
private theorem box18175_10_gram2_checked : box18175_10_gram2.checkToFrom row18175Orientation.signs (fun _ => false) box18175_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box18175_10_gram2_run box18175_10_gram2_left_eq box18175_10_gram2_right_eq box18175_10_gram3_checked box18175_10_gram4_checked

def box18175_10_gram0 : Tree 12 := .split 11 0x215321303210213021533210215387b1804121303210 1 10 (128934245755222) box18175_10_gram1 box18175_10_gram2
private theorem box18175_10_gram0_checked : box18175_10_gram0.checkToFrom row18175Orientation.signs (fun _ => false) box18175_10_start = true :=
  Tree.checkToFrom_split_eq box18175_10_gram0_run box18175_10_gram0_left_eq box18175_10_gram0_right_eq box18175_10_gram1_checked box18175_10_gram2_checked

def box18175_10 : CoherenceTree 12 := .box box18175_10_gram0

theorem box18175_10_checked : box18175_10.withAngles row18175Pattern row18175Orientation.signs row18175Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18175Pattern) (s := row18175Orientation.signs) (cuts := row18175Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box18175_10_gram0)
    box18175_10_start_eq box18175_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
