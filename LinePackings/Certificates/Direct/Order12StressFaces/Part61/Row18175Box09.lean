module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18175 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18175_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18175Pattern row18175Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box18175_9_start : Option (Grid 12) := box18175_9_startRows.map Grid.ofRows
private theorem box18175_9_start_eq : (some (angleStart row18175Pattern row18175Cuts (207112806300908, 207482242207841))) = box18175_9_start := by decide +kernel

private def box18175_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_9_start.bind (run row18175Orientation.signs 12 0x213032102153321042314230213032102153804121303210))).map Grid.toRows)
private def box18175_9_gram0_run0 : Option (Grid 12) := box18175_9_gram0_run0Rows.map Grid.ofRows
private theorem box18175_9_gram0_run0_eq : (box18175_9_start.bind (run row18175Orientation.signs 12 0x213032102153321042314230213032102153804121303210)) = box18175_9_gram0_run0 := by decide +kernel

private theorem box18175_9_gram0_run : box18175_9_start.bind (run row18175Orientation.signs 12 0x213032102153321042314230213032102153804121303210) = box18175_9_gram0_run0 :=
  box18175_9_gram0_run0_eq

private def box18175_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_9_gram0_run0 0 0 1 10 (128630659639435) false).map Grid.toRows)
private def box18175_9_gram0_left : Option (Grid 12) := box18175_9_gram0_leftRows.map Grid.ofRows
private theorem box18175_9_gram0_left_eq : splitChild? row18175Orientation.signs box18175_9_gram0_run0 0 0 1 10 (128630659639435) false = box18175_9_gram0_left := by decide +kernel

private def box18175_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_9_gram0_run0 0 0 1 10 (128630659639435) true).map Grid.toRows)
private def box18175_9_gram0_right : Option (Grid 12) := box18175_9_gram0_rightRows.map Grid.ofRows
private theorem box18175_9_gram0_right_eq : splitChild? row18175Orientation.signs box18175_9_gram0_run0 0 0 1 10 (128630659639435) true = box18175_9_gram0_right := by decide +kernel

private def box18175_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_9_gram0_left.bind (run row18175Orientation.signs 32 0xa152a23121303210a3b721a5ba73b352b2a1ba21a32121303210a3b7b3a7a2b5ba73b352a132b2a1ba21a32121303210a3b7b3a7b352a152b2a1ba21a3212130321021a5a152b2a121303210))).map Grid.toRows)
private def box18175_9_gram1_run0 : Option (Grid 12) := box18175_9_gram1_run0Rows.map Grid.ofRows
private theorem box18175_9_gram1_run0_eq : (box18175_9_gram0_left.bind (run row18175Orientation.signs 32 0xa152a23121303210a3b721a5ba73b352b2a1ba21a32121303210a3b7b3a7a2b5ba73b352a132b2a1ba21a32121303210a3b7b3a7b352a152b2a1ba21a3212130321021a5a152b2a121303210)) = box18175_9_gram1_run0 := by decide +kernel

private def box18175_9_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_9_gram1_run0.bind (run row18175Orientation.signs 6 0xa152a23121303210a3b721a5))).map Grid.toRows)
private def box18175_9_gram1_run32 : Option (Grid 12) := box18175_9_gram1_run32Rows.map Grid.ofRows
private theorem box18175_9_gram1_run32_eq : (box18175_9_gram1_run0.bind (run row18175Orientation.signs 6 0xa152a23121303210a3b721a5)) = box18175_9_gram1_run32 := by decide +kernel

private theorem box18175_9_gram1_run : box18175_9_gram0_left.bind (run row18175Orientation.signs 38 0xa152a23121303210a3b721a5ba73b352b2a1ba21a32121303210a3b7b3a7a2b5ba73b352a132b2a1ba21a32121303210a3b7b3a7b352a152b2a1ba21a3212130321021a5a152b2a121303210) = box18175_9_gram1_run32 :=
  run_from_eq row18175Orientation.signs 32 6 0xa152a23121303210a3b721a5ba73b352b2a1ba21a32121303210a3b7b3a7a2b5ba73b352a132b2a1ba21a32121303210a3b7b3a7b352a152b2a1ba21a3212130321021a5a152b2a121303210 box18175_9_gram1_run0_eq (box18175_9_gram1_run32_eq)

def box18175_9_gram1 : Tree 12 := .close 38 0xa152a23121303210a3b721a5ba73b352b2a1ba21a32121303210a3b7b3a7a2b5ba73b352a132b2a1ba21a32121303210a3b7b3a7b352a152b2a1ba21a3212130321021a5a152b2a121303210
private theorem box18175_9_gram1_checked : box18175_9_gram1.checkToFrom row18175Orientation.signs (fun _ => false) box18175_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box18175_9_gram1_run (by decide +kernel)

private def box18175_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_9_gram0_right.bind (run row18175Orientation.signs 17 0x5021213032102153213032102153213032102153213032102153ba71a34121303210))).map Grid.toRows)
private def box18175_9_gram2_run0 : Option (Grid 12) := box18175_9_gram2_run0Rows.map Grid.ofRows
private theorem box18175_9_gram2_run0_eq : (box18175_9_gram0_right.bind (run row18175Orientation.signs 17 0x5021213032102153213032102153213032102153213032102153ba71a34121303210)) = box18175_9_gram2_run0 := by decide +kernel

private theorem box18175_9_gram2_run : box18175_9_gram0_right.bind (run row18175Orientation.signs 17 0x5021213032102153213032102153213032102153213032102153ba71a34121303210) = box18175_9_gram2_run0 :=
  box18175_9_gram2_run0_eq

private def box18175_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_9_gram2_run0 0 0 3 10 (-69381218719817) false).map Grid.toRows)
private def box18175_9_gram2_left : Option (Grid 12) := box18175_9_gram2_leftRows.map Grid.ofRows
private theorem box18175_9_gram2_left_eq : splitChild? row18175Orientation.signs box18175_9_gram2_run0 0 0 3 10 (-69381218719817) false = box18175_9_gram2_left := by decide +kernel

private def box18175_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_9_gram2_run0 0 0 3 10 (-69381218719817) true).map Grid.toRows)
private def box18175_9_gram2_right : Option (Grid 12) := box18175_9_gram2_rightRows.map Grid.ofRows
private theorem box18175_9_gram2_right_eq : splitChild? row18175Orientation.signs box18175_9_gram2_run0 0 0 3 10 (-69381218719817) true = box18175_9_gram2_right := by decide +kernel

private def box18175_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_9_gram2_left.bind (run row18175Orientation.signs 15 0x72b172817230213032b5b2a387b172a0b3a7b1a570a3a043a132a041a431))).map Grid.toRows)
private def box18175_9_gram3_run0 : Option (Grid 12) := box18175_9_gram3_run0Rows.map Grid.ofRows
private theorem box18175_9_gram3_run0_eq : (box18175_9_gram2_left.bind (run row18175Orientation.signs 15 0x72b172817230213032b5b2a387b172a0b3a7b1a570a3a043a132a041a431)) = box18175_9_gram3_run0 := by decide +kernel

private theorem box18175_9_gram3_run : box18175_9_gram2_left.bind (run row18175Orientation.signs 15 0x72b172817230213032b5b2a387b172a0b3a7b1a570a3a043a132a041a431) = box18175_9_gram3_run0 :=
  box18175_9_gram3_run0_eq

def box18175_9_gram3 : Tree 12 := .close 15 0x72b172817230213032b5b2a387b172a0b3a7b1a570a3a043a132a041a431
private theorem box18175_9_gram3_checked : box18175_9_gram3.checkToFrom row18175Orientation.signs (fun _ => false) box18175_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box18175_9_gram3_run (by decide +kernel)

private def box18175_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_9_gram2_right.bind (run row18175Orientation.signs 1 0x92a6))).map Grid.toRows)
private def box18175_9_gram4_run0 : Option (Grid 12) := box18175_9_gram4_run0Rows.map Grid.ofRows
private theorem box18175_9_gram4_run0_eq : (box18175_9_gram2_right.bind (run row18175Orientation.signs 1 0x92a6)) = box18175_9_gram4_run0 := by decide +kernel

private theorem box18175_9_gram4_run : box18175_9_gram2_right.bind (run row18175Orientation.signs 1 0x92a6) = box18175_9_gram4_run0 :=
  box18175_9_gram4_run0_eq

private def box18175_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_9_gram4_run0 0 0 1 10 (168056450923638) false).map Grid.toRows)
private def box18175_9_gram4_left : Option (Grid 12) := box18175_9_gram4_leftRows.map Grid.ofRows
private theorem box18175_9_gram4_left_eq : splitChild? row18175Orientation.signs box18175_9_gram4_run0 0 0 1 10 (168056450923638) false = box18175_9_gram4_left := by decide +kernel

private def box18175_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_9_gram4_run0 0 0 1 10 (168056450923638) true).map Grid.toRows)
private def box18175_9_gram4_right : Option (Grid 12) := box18175_9_gram4_rightRows.map Grid.ofRows
private theorem box18175_9_gram4_right_eq : splitChild? row18175Orientation.signs box18175_9_gram4_run0 0 0 1 10 (168056450923638) true = box18175_9_gram4_right := by decide +kernel

private def box18175_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_9_gram4_left.bind (run row18175Orientation.signs 3 0x87b1b1a5a051))).map Grid.toRows)
private def box18175_9_gram5_run0 : Option (Grid 12) := box18175_9_gram5_run0Rows.map Grid.ofRows
private theorem box18175_9_gram5_run0_eq : (box18175_9_gram4_left.bind (run row18175Orientation.signs 3 0x87b1b1a5a051)) = box18175_9_gram5_run0 := by decide +kernel

private theorem box18175_9_gram5_run : box18175_9_gram4_left.bind (run row18175Orientation.signs 3 0x87b1b1a5a051) = box18175_9_gram5_run0 :=
  box18175_9_gram5_run0_eq

private def box18175_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_9_gram5_run0 0 0 3 10 (-46349312790866) false).map Grid.toRows)
private def box18175_9_gram5_left : Option (Grid 12) := box18175_9_gram5_leftRows.map Grid.ofRows
private theorem box18175_9_gram5_left_eq : splitChild? row18175Orientation.signs box18175_9_gram5_run0 0 0 3 10 (-46349312790866) false = box18175_9_gram5_left := by decide +kernel

private def box18175_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_9_gram5_run0 0 0 3 10 (-46349312790866) true).map Grid.toRows)
private def box18175_9_gram5_right : Option (Grid 12) := box18175_9_gram5_rightRows.map Grid.ofRows
private theorem box18175_9_gram5_right_eq : splitChild? row18175Orientation.signs box18175_9_gram5_run0 0 0 3 10 (-46349312790866) true = box18175_9_gram5_right := by decide +kernel

private def box18175_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_9_gram5_left.bind (run row18175Orientation.signs 2 0x97a391a3))).map Grid.toRows)
private def box18175_9_gram6_run0 : Option (Grid 12) := box18175_9_gram6_run0Rows.map Grid.ofRows
private theorem box18175_9_gram6_run0_eq : (box18175_9_gram5_left.bind (run row18175Orientation.signs 2 0x97a391a3)) = box18175_9_gram6_run0 := by decide +kernel

private theorem box18175_9_gram6_run : box18175_9_gram5_left.bind (run row18175Orientation.signs 2 0x97a391a3) = box18175_9_gram6_run0 :=
  box18175_9_gram6_run0_eq

private def box18175_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_9_gram6_run0 0 0 1 10 (148343555281536) false).map Grid.toRows)
private def box18175_9_gram6_left : Option (Grid 12) := box18175_9_gram6_leftRows.map Grid.ofRows
private theorem box18175_9_gram6_left_eq : splitChild? row18175Orientation.signs box18175_9_gram6_run0 0 0 1 10 (148343555281536) false = box18175_9_gram6_left := by decide +kernel

private def box18175_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_9_gram6_run0 0 0 1 10 (148343555281536) true).map Grid.toRows)
private def box18175_9_gram6_right : Option (Grid 12) := box18175_9_gram6_rightRows.map Grid.ofRows
private theorem box18175_9_gram6_right_eq : splitChild? row18175Orientation.signs box18175_9_gram6_run0 0 0 1 10 (148343555281536) true = box18175_9_gram6_right := by decide +kernel

private def box18175_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_9_gram6_left.bind (run row18175Orientation.signs 32 0xa831a8218321324021402130a8204210321042b821b88296a2b5b1a5839498b3b9a3b2a392a3ba7398628052a8b185b182b180b1a051b431b031ba212130b410b310321083b7b3a79286a2b5b1a5b2a392a3ba73b973a873b352b05287b182b182a19871b031ba212130321083b7b3a7b1a5b2a3ba73a873b352a8b187b1b2a1b041b431ba2121303210b3a7b1a521a5ba21))).map Grid.toRows)
private def box18175_9_gram7_run0 : Option (Grid 12) := box18175_9_gram7_run0Rows.map Grid.ofRows
private theorem box18175_9_gram7_run0_eq : (box18175_9_gram6_left.bind (run row18175Orientation.signs 32 0xa831a8218321324021402130a8204210321042b821b88296a2b5b1a5839498b3b9a3b2a392a3ba7398628052a8b185b182b180b1a051b431b031ba212130b410b310321083b7b3a79286a2b5b1a5b2a392a3ba73b973a873b352b05287b182b182a19871b031ba212130321083b7b3a7b1a5b2a3ba73a873b352a8b187b1b2a1b041b431ba2121303210b3a7b1a521a5ba21)) = box18175_9_gram7_run0 := by decide +kernel

private def box18175_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_9_gram7_run0.bind (run row18175Orientation.signs 32 0xa831a8218321324021402130a8204210321042b821b88296a2b5b1a5839498b3b9a3b2a392a3ba7398628052a8b185b182b180b1a051b431b031ba212130b410b310321083b7b3a79286a2b5b1a5b2a392a3))).map Grid.toRows)
private def box18175_9_gram7_run32 : Option (Grid 12) := box18175_9_gram7_run32Rows.map Grid.ofRows
private theorem box18175_9_gram7_run32_eq : (box18175_9_gram7_run0.bind (run row18175Orientation.signs 32 0xa831a8218321324021402130a8204210321042b821b88296a2b5b1a5839498b3b9a3b2a392a3ba7398628052a8b185b182b180b1a051b431b031ba212130b410b310321083b7b3a79286a2b5b1a5b2a392a3)) = box18175_9_gram7_run32 := by decide +kernel

private def box18175_9_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_9_gram7_run32.bind (run row18175Orientation.signs 9 0xa831a8218321324021402130a82042103210))).map Grid.toRows)
private def box18175_9_gram7_run64 : Option (Grid 12) := box18175_9_gram7_run64Rows.map Grid.ofRows
private theorem box18175_9_gram7_run64_eq : (box18175_9_gram7_run32.bind (run row18175Orientation.signs 9 0xa831a8218321324021402130a82042103210)) = box18175_9_gram7_run64 := by decide +kernel

private theorem box18175_9_gram7_run : box18175_9_gram6_left.bind (run row18175Orientation.signs 73 0xa831a8218321324021402130a8204210321042b821b88296a2b5b1a5839498b3b9a3b2a392a3ba7398628052a8b185b182b180b1a051b431b031ba212130b410b310321083b7b3a79286a2b5b1a5b2a392a3ba73b973a873b352b05287b182b182a19871b031ba212130321083b7b3a7b1a5b2a3ba73a873b352a8b187b1b2a1b041b431ba2121303210b3a7b1a521a5ba21) = box18175_9_gram7_run64 :=
  run_from_eq row18175Orientation.signs 32 41 0xa831a8218321324021402130a8204210321042b821b88296a2b5b1a5839498b3b9a3b2a392a3ba7398628052a8b185b182b180b1a051b431b031ba212130b410b310321083b7b3a79286a2b5b1a5b2a392a3ba73b973a873b352b05287b182b182a19871b031ba212130321083b7b3a7b1a5b2a3ba73a873b352a8b187b1b2a1b041b431ba2121303210b3a7b1a521a5ba21 box18175_9_gram7_run0_eq (run_from_eq row18175Orientation.signs 32 9 0xa831a8218321324021402130a8204210321042b821b88296a2b5b1a5839498b3b9a3b2a392a3ba7398628052a8b185b182b180b1a051b431b031ba212130b410b310321083b7b3a79286a2b5b1a5b2a392a3 box18175_9_gram7_run32_eq (box18175_9_gram7_run64_eq))

def box18175_9_gram7 : Tree 12 := .close 73 0xa831a8218321324021402130a8204210321042b821b88296a2b5b1a5839498b3b9a3b2a392a3ba7398628052a8b185b182b180b1a051b431b031ba212130b410b310321083b7b3a79286a2b5b1a5b2a392a3ba73b973a873b352b05287b182b182a19871b031ba212130321083b7b3a7b1a5b2a3ba73a873b352a8b187b1b2a1b041b431ba2121303210b3a7b1a521a5ba21
private theorem box18175_9_gram7_checked : box18175_9_gram7.checkToFrom row18175Orientation.signs (fun _ => false) box18175_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box18175_9_gram7_run (by decide +kernel)

private def box18175_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_9_gram6_right.bind (run row18175Orientation.signs 32 0x918498728172986272b17281b27182712130928672b592a372a3754387b175b182b198718271b23172a032a07430b3a7b1a574a391a371a370a354a1ba71a051a041a431))).map Grid.toRows)
private def box18175_9_gram8_run0 : Option (Grid 12) := box18175_9_gram8_run0Rows.map Grid.ofRows
private theorem box18175_9_gram8_run0_eq : (box18175_9_gram6_right.bind (run row18175Orientation.signs 32 0x918498728172986272b17281b27182712130928672b592a372a3754387b175b182b198718271b23172a032a07430b3a7b1a574a391a371a370a354a1ba71a051a041a431)) = box18175_9_gram8_run0 := by decide +kernel

private def box18175_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_9_gram8_run0.bind (run row18175Orientation.signs 2 0x91849872))).map Grid.toRows)
private def box18175_9_gram8_run32 : Option (Grid 12) := box18175_9_gram8_run32Rows.map Grid.ofRows
private theorem box18175_9_gram8_run32_eq : (box18175_9_gram8_run0.bind (run row18175Orientation.signs 2 0x91849872)) = box18175_9_gram8_run32 := by decide +kernel

private theorem box18175_9_gram8_run : box18175_9_gram6_right.bind (run row18175Orientation.signs 34 0x918498728172986272b17281b27182712130928672b592a372a3754387b175b182b198718271b23172a032a07430b3a7b1a574a391a371a370a354a1ba71a051a041a431) = box18175_9_gram8_run32 :=
  run_from_eq row18175Orientation.signs 32 2 0x918498728172986272b17281b27182712130928672b592a372a3754387b175b182b198718271b23172a032a07430b3a7b1a574a391a371a370a354a1ba71a051a041a431 box18175_9_gram8_run0_eq (box18175_9_gram8_run32_eq)

def box18175_9_gram8 : Tree 12 := .close 34 0x918498728172986272b17281b27182712130928672b592a372a3754387b175b182b198718271b23172a032a07430b3a7b1a574a391a371a370a354a1ba71a051a041a431
private theorem box18175_9_gram8_checked : box18175_9_gram8.checkToFrom row18175Orientation.signs (fun _ => false) box18175_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box18175_9_gram8_run (by decide +kernel)

def box18175_9_gram6 : Tree 12 := .split 2 0x97a391a3 1 10 (148343555281536) box18175_9_gram7 box18175_9_gram8
private theorem box18175_9_gram6_checked : box18175_9_gram6.checkToFrom row18175Orientation.signs (fun _ => false) box18175_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box18175_9_gram6_run box18175_9_gram6_left_eq box18175_9_gram6_right_eq box18175_9_gram7_checked box18175_9_gram8_checked

private def box18175_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_9_gram5_right.bind (run row18175Orientation.signs 8 0xa69292a665a2a692827192a372a3a253))).map Grid.toRows)
private def box18175_9_gram9_run0 : Option (Grid 12) := box18175_9_gram9_run0Rows.map Grid.ofRows
private theorem box18175_9_gram9_run0_eq : (box18175_9_gram5_right.bind (run row18175Orientation.signs 8 0xa69292a665a2a692827192a372a3a253)) = box18175_9_gram9_run0 := by decide +kernel

private theorem box18175_9_gram9_run : box18175_9_gram5_right.bind (run row18175Orientation.signs 8 0xa69292a665a2a692827192a372a3a253) = box18175_9_gram9_run0 :=
  box18175_9_gram9_run0_eq

private def box18175_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_9_gram9_run0 0 0 1 10 (148343555281536) false).map Grid.toRows)
private def box18175_9_gram9_left : Option (Grid 12) := box18175_9_gram9_leftRows.map Grid.ofRows
private theorem box18175_9_gram9_left_eq : splitChild? row18175Orientation.signs box18175_9_gram9_run0 0 0 1 10 (148343555281536) false = box18175_9_gram9_left := by decide +kernel

private def box18175_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_9_gram9_run0 0 0 1 10 (148343555281536) true).map Grid.toRows)
private def box18175_9_gram9_right : Option (Grid 12) := box18175_9_gram9_rightRows.map Grid.ofRows
private theorem box18175_9_gram9_right_eq : splitChild? row18175Orientation.signs box18175_9_gram9_run0 0 0 1 10 (148343555281536) true = box18175_9_gram9_right := by decide +kernel

private def box18175_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_9_gram9_left.bind (run row18175Orientation.signs 32 0xa073704274327281a0514231a3215021324021402130421032108296429692a372a321a370a3a25387b172b1b2a164a021303210b1a521a36052a432a0514231ba2150212130321021a574a3a031))).map Grid.toRows)
private def box18175_9_gram10_run0 : Option (Grid 12) := box18175_9_gram10_run0Rows.map Grid.ofRows
private theorem box18175_9_gram10_run0_eq : (box18175_9_gram9_left.bind (run row18175Orientation.signs 32 0xa073704274327281a0514231a3215021324021402130421032108296429692a372a321a370a3a25387b172b1b2a164a021303210b1a521a36052a432a0514231ba2150212130321021a574a3a031)) = box18175_9_gram10_run0 := by decide +kernel

private def box18175_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_9_gram10_run0.bind (run row18175Orientation.signs 7 0xa073704274327281a0514231a321))).map Grid.toRows)
private def box18175_9_gram10_run32 : Option (Grid 12) := box18175_9_gram10_run32Rows.map Grid.ofRows
private theorem box18175_9_gram10_run32_eq : (box18175_9_gram10_run0.bind (run row18175Orientation.signs 7 0xa073704274327281a0514231a321)) = box18175_9_gram10_run32 := by decide +kernel

private theorem box18175_9_gram10_run : box18175_9_gram9_left.bind (run row18175Orientation.signs 39 0xa073704274327281a0514231a3215021324021402130421032108296429692a372a321a370a3a25387b172b1b2a164a021303210b1a521a36052a432a0514231ba2150212130321021a574a3a031) = box18175_9_gram10_run32 :=
  run_from_eq row18175Orientation.signs 32 7 0xa073704274327281a0514231a3215021324021402130421032108296429692a372a321a370a3a25387b172b1b2a164a021303210b1a521a36052a432a0514231ba2150212130321021a574a3a031 box18175_9_gram10_run0_eq (box18175_9_gram10_run32_eq)

def box18175_9_gram10 : Tree 12 := .close 39 0xa073704274327281a0514231a3215021324021402130421032108296429692a372a321a370a3a25387b172b1b2a164a021303210b1a521a36052a432a0514231ba2150212130321021a574a3a031
private theorem box18175_9_gram10_checked : box18175_9_gram10.checkToFrom row18175Orientation.signs (fun _ => false) box18175_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box18175_9_gram10_run (by decide +kernel)

private def box18175_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_9_gram9_right.bind (run row18175Orientation.signs 32 0x4210429692a3a2532143324021306498429692a398628271423132a0649892a692a372a3a2532153a692986282b172b1b251a0515021213092a387b132a0b1a5ba71a051))).map Grid.toRows)
private def box18175_9_gram11_run0 : Option (Grid 12) := box18175_9_gram11_run0Rows.map Grid.ofRows
private theorem box18175_9_gram11_run0_eq : (box18175_9_gram9_right.bind (run row18175Orientation.signs 32 0x4210429692a3a2532143324021306498429692a398628271423132a0649892a692a372a3a2532153a692986282b172b1b251a0515021213092a387b132a0b1a5ba71a051)) = box18175_9_gram11_run0 := by decide +kernel

private def box18175_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_9_gram11_run0.bind (run row18175Orientation.signs 2 0x42104296))).map Grid.toRows)
private def box18175_9_gram11_run32 : Option (Grid 12) := box18175_9_gram11_run32Rows.map Grid.ofRows
private theorem box18175_9_gram11_run32_eq : (box18175_9_gram11_run0.bind (run row18175Orientation.signs 2 0x42104296)) = box18175_9_gram11_run32 := by decide +kernel

private theorem box18175_9_gram11_run : box18175_9_gram9_right.bind (run row18175Orientation.signs 34 0x4210429692a3a2532143324021306498429692a398628271423132a0649892a692a372a3a2532153a692986282b172b1b251a0515021213092a387b132a0b1a5ba71a051) = box18175_9_gram11_run32 :=
  run_from_eq row18175Orientation.signs 32 2 0x4210429692a3a2532143324021306498429692a398628271423132a0649892a692a372a3a2532153a692986282b172b1b251a0515021213092a387b132a0b1a5ba71a051 box18175_9_gram11_run0_eq (box18175_9_gram11_run32_eq)

def box18175_9_gram11 : Tree 12 := .close 34 0x4210429692a3a2532143324021306498429692a398628271423132a0649892a692a372a3a2532153a692986282b172b1b251a0515021213092a387b132a0b1a5ba71a051
private theorem box18175_9_gram11_checked : box18175_9_gram11.checkToFrom row18175Orientation.signs (fun _ => false) box18175_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box18175_9_gram11_run (by decide +kernel)

def box18175_9_gram9 : Tree 12 := .split 8 0xa69292a665a2a692827192a372a3a253 1 10 (148343555281536) box18175_9_gram10 box18175_9_gram11
private theorem box18175_9_gram9_checked : box18175_9_gram9.checkToFrom row18175Orientation.signs (fun _ => false) box18175_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box18175_9_gram9_run box18175_9_gram9_left_eq box18175_9_gram9_right_eq box18175_9_gram10_checked box18175_9_gram11_checked

def box18175_9_gram5 : Tree 12 := .split 3 0x87b1b1a5a051 3 10 (-46349312790866) box18175_9_gram6 box18175_9_gram9
private theorem box18175_9_gram5_checked : box18175_9_gram5.checkToFrom row18175Orientation.signs (fun _ => false) box18175_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box18175_9_gram5_run box18175_9_gram5_left_eq box18175_9_gram5_right_eq box18175_9_gram6_checked box18175_9_gram9_checked

private def box18175_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_9_gram4_right.bind (run row18175Orientation.signs 32 0x402121402130429692a3a253a34164a0324092a6429692a3a253a043a6926092a132a451a341a041a43164a042a03240213092a6429690a492a3a2532153a6926092a132a451a341a041a43164a03240a130213092a6429692a3a253a692609264a042a032a092a6a043a692609292a690a492a3a2532153a692a451a34132a0a13092a692a3a253a043a692a451a341a041a43132a0a13092a692a3a253a043a692a451a341a0419041a43132a0a13092a391a390a3a043a451a351a041a431))).map Grid.toRows)
private def box18175_9_gram12_run0 : Option (Grid 12) := box18175_9_gram12_run0Rows.map Grid.ofRows
private theorem box18175_9_gram12_run0_eq : (box18175_9_gram4_right.bind (run row18175Orientation.signs 32 0x402121402130429692a3a253a34164a0324092a6429692a3a253a043a6926092a132a451a341a041a43164a042a03240213092a6429690a492a3a2532153a6926092a132a451a341a041a43164a03240a130213092a6429692a3a253a692609264a042a032a092a6a043a692609292a690a492a3a2532153a692a451a34132a0a13092a692a3a253a043a692a451a341a041a43132a0a13092a692a3a253a043a692a451a341a0419041a43132a0a13092a391a390a3a043a451a351a041a431)) = box18175_9_gram12_run0 := by decide +kernel

private def box18175_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_9_gram12_run0.bind (run row18175Orientation.signs 32 0x402121402130429692a3a253a34164a0324092a6429692a3a253a043a6926092a132a451a341a041a43164a042a03240213092a6429690a492a3a2532153a6926092a132a451a341a041a43164a03240a130213092a6429692a3a253a692609264a042a032a092a6a043a692609292a690a492a3a2532153a692a451a34132a0))).map Grid.toRows)
private def box18175_9_gram12_run32 : Option (Grid 12) := box18175_9_gram12_run32Rows.map Grid.ofRows
private theorem box18175_9_gram12_run32_eq : (box18175_9_gram12_run0.bind (run row18175Orientation.signs 32 0x402121402130429692a3a253a34164a0324092a6429692a3a253a043a6926092a132a451a341a041a43164a042a03240213092a6429690a492a3a2532153a6926092a132a451a341a041a43164a03240a130213092a6429692a3a253a692609264a042a032a092a6a043a692609292a690a492a3a2532153a692a451a34132a0)) = box18175_9_gram12_run32 := by decide +kernel

private def box18175_9_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_9_gram12_run32.bind (run row18175Orientation.signs 32 0x402121402130429692a3a253a34164a0324092a6429692a3a253a043a6926092a132a451a341a041a43164a042a03240213092a6429690a492a3a2532153a692))).map Grid.toRows)
private def box18175_9_gram12_run64 : Option (Grid 12) := box18175_9_gram12_run64Rows.map Grid.ofRows
private theorem box18175_9_gram12_run64_eq : (box18175_9_gram12_run32.bind (run row18175Orientation.signs 32 0x402121402130429692a3a253a34164a0324092a6429692a3a253a043a6926092a132a451a341a041a43164a042a03240213092a6429690a492a3a2532153a692)) = box18175_9_gram12_run64 := by decide +kernel

private theorem box18175_9_gram12_run : box18175_9_gram4_right.bind (run row18175Orientation.signs 96 0x402121402130429692a3a253a34164a0324092a6429692a3a253a043a6926092a132a451a341a041a43164a042a03240213092a6429690a492a3a2532153a6926092a132a451a341a041a43164a03240a130213092a6429692a3a253a692609264a042a032a092a6a043a692609292a690a492a3a2532153a692a451a34132a0a13092a692a3a253a043a692a451a341a041a43132a0a13092a692a3a253a043a692a451a341a0419041a43132a0a13092a391a390a3a043a451a351a041a431) = box18175_9_gram12_run64 :=
  run_from_eq row18175Orientation.signs 32 64 0x402121402130429692a3a253a34164a0324092a6429692a3a253a043a6926092a132a451a341a041a43164a042a03240213092a6429690a492a3a2532153a6926092a132a451a341a041a43164a03240a130213092a6429692a3a253a692609264a042a032a092a6a043a692609292a690a492a3a2532153a692a451a34132a0a13092a692a3a253a043a692a451a341a041a43132a0a13092a692a3a253a043a692a451a341a0419041a43132a0a13092a391a390a3a043a451a351a041a431 box18175_9_gram12_run0_eq (run_from_eq row18175Orientation.signs 32 32 0x402121402130429692a3a253a34164a0324092a6429692a3a253a043a6926092a132a451a341a041a43164a042a03240213092a6429690a492a3a2532153a6926092a132a451a341a041a43164a03240a130213092a6429692a3a253a692609264a042a032a092a6a043a692609292a690a492a3a2532153a692a451a34132a0 box18175_9_gram12_run32_eq (box18175_9_gram12_run64_eq))

def box18175_9_gram12 : Tree 12 := .close 96 0x402121402130429692a3a253a34164a0324092a6429692a3a253a043a6926092a132a451a341a041a43164a042a03240213092a6429690a492a3a2532153a6926092a132a451a341a041a43164a03240a130213092a6429692a3a253a692609264a042a032a092a6a043a692609292a690a492a3a2532153a692a451a34132a0a13092a692a3a253a043a692a451a341a041a43132a0a13092a692a3a253a043a692a451a341a0419041a43132a0a13092a391a390a3a043a451a351a041a431
private theorem box18175_9_gram12_checked : box18175_9_gram12.checkToFrom row18175Orientation.signs (fun _ => false) box18175_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box18175_9_gram12_run (by decide +kernel)

def box18175_9_gram4 : Tree 12 := .split 1 0x92a6 1 10 (168056450923638) box18175_9_gram5 box18175_9_gram12
private theorem box18175_9_gram4_checked : box18175_9_gram4.checkToFrom row18175Orientation.signs (fun _ => false) box18175_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box18175_9_gram4_run box18175_9_gram4_left_eq box18175_9_gram4_right_eq box18175_9_gram5_checked box18175_9_gram12_checked

def box18175_9_gram2 : Tree 12 := .split 17 0x5021213032102153213032102153213032102153213032102153ba71a34121303210 3 10 (-69381218719817) box18175_9_gram3 box18175_9_gram4
private theorem box18175_9_gram2_checked : box18175_9_gram2.checkToFrom row18175Orientation.signs (fun _ => false) box18175_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box18175_9_gram2_run box18175_9_gram2_left_eq box18175_9_gram2_right_eq box18175_9_gram3_checked box18175_9_gram4_checked

def box18175_9_gram0 : Tree 12 := .split 12 0x213032102153321042314230213032102153804121303210 1 10 (128630659639435) box18175_9_gram1 box18175_9_gram2
private theorem box18175_9_gram0_checked : box18175_9_gram0.checkToFrom row18175Orientation.signs (fun _ => false) box18175_9_start = true :=
  Tree.checkToFrom_split_eq box18175_9_gram0_run box18175_9_gram0_left_eq box18175_9_gram0_right_eq box18175_9_gram1_checked box18175_9_gram2_checked

def box18175_9 : CoherenceTree 12 := .box box18175_9_gram0

theorem box18175_9_checked : box18175_9.withAngles row18175Pattern row18175Orientation.signs row18175Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18175Pattern) (s := row18175Orientation.signs) (cuts := row18175Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box18175_9_gram0)
    box18175_9_start_eq box18175_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
