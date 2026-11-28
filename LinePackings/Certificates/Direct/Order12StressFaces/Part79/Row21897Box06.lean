module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21897 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21897_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21897Pattern row21897Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box21897_6_start : Option (Grid 12) := box21897_6_startRows.map Grid.ofRows
private theorem box21897_6_start_eq : (some (angleStart row21897Pattern row21897Cuts (206004498580110, 206373934487043))) = box21897_6_start := by decide +kernel

private def box21897_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_6_start.bind (run row21897Orientation.signs 13 0x53717385537180515021213032107385a1b42153735121303210))).map Grid.toRows)
private def box21897_6_gram0_run0 : Option (Grid 12) := box21897_6_gram0_run0Rows.map Grid.ofRows
private theorem box21897_6_gram0_run0_eq : (box21897_6_start.bind (run row21897Orientation.signs 13 0x53717385537180515021213032107385a1b42153735121303210)) = box21897_6_gram0_run0 := by decide +kernel

private theorem box21897_6_gram0_run : box21897_6_start.bind (run row21897Orientation.signs 13 0x53717385537180515021213032107385a1b42153735121303210) = box21897_6_gram0_run0 :=
  box21897_6_gram0_run0_eq

private def box21897_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_6_gram0_run0 0 0 3 10 (-102456829715357) false).map Grid.toRows)
private def box21897_6_gram0_left : Option (Grid 12) := box21897_6_gram0_leftRows.map Grid.ofRows
private theorem box21897_6_gram0_left_eq : splitChild? row21897Orientation.signs box21897_6_gram0_run0 0 0 3 10 (-102456829715357) false = box21897_6_gram0_left := by decide +kernel

private def box21897_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_6_gram0_run0 0 0 3 10 (-102456829715357) true).map Grid.toRows)
private def box21897_6_gram0_right : Option (Grid 12) := box21897_6_gram0_rightRows.map Grid.ofRows
private theorem box21897_6_gram0_right_eq : splitChild? row21897Orientation.signs box21897_6_gram0_run0 0 0 3 10 (-102456829715357) true = box21897_6_gram0_right := by decide +kernel

private def box21897_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_6_gram0_left.bind (run row21897Orientation.signs 32 0x95baa9b521a561a4a132a032a9602130321095baa9b521a5a132a032a9602130321095baa9b521a5a132a032a9602130321095ba21a5a132a032a9602130321021a5a132a0322130321021a5a1322130321021a5a083a3527642a1322130321021a54253a1322130321021a5a1322130321073a854a32153a74343a2))).map Grid.toRows)
private def box21897_6_gram1_run0 : Option (Grid 12) := box21897_6_gram1_run0Rows.map Grid.ofRows
private theorem box21897_6_gram1_run0_eq : (box21897_6_gram0_left.bind (run row21897Orientation.signs 32 0x95baa9b521a561a4a132a032a9602130321095baa9b521a5a132a032a9602130321095baa9b521a5a132a032a9602130321095ba21a5a132a032a9602130321021a5a132a0322130321021a5a1322130321021a5a083a3527642a1322130321021a54253a1322130321021a5a1322130321073a854a32153a74343a2)) = box21897_6_gram1_run0 := by decide +kernel

private def box21897_6_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_6_gram1_run0.bind (run row21897Orientation.signs 30 0x95baa9b521a561a4a132a032a9602130321095baa9b521a5a132a032a9602130321095baa9b521a5a132a032a9602130321095ba21a5a132a032a960))).map Grid.toRows)
private def box21897_6_gram1_run32 : Option (Grid 12) := box21897_6_gram1_run32Rows.map Grid.ofRows
private theorem box21897_6_gram1_run32_eq : (box21897_6_gram1_run0.bind (run row21897Orientation.signs 30 0x95baa9b521a561a4a132a032a9602130321095baa9b521a5a132a032a9602130321095baa9b521a5a132a032a9602130321095ba21a5a132a032a960)) = box21897_6_gram1_run32 := by decide +kernel

private theorem box21897_6_gram1_run : box21897_6_gram0_left.bind (run row21897Orientation.signs 62 0x95baa9b521a561a4a132a032a9602130321095baa9b521a5a132a032a9602130321095baa9b521a5a132a032a9602130321095ba21a5a132a032a9602130321021a5a132a0322130321021a5a1322130321021a5a083a3527642a1322130321021a54253a1322130321021a5a1322130321073a854a32153a74343a2) = box21897_6_gram1_run32 :=
  run_from_eq row21897Orientation.signs 32 30 0x95baa9b521a561a4a132a032a9602130321095baa9b521a5a132a032a9602130321095baa9b521a5a132a032a9602130321095ba21a5a132a032a9602130321021a5a132a0322130321021a5a1322130321021a5a083a3527642a1322130321021a54253a1322130321021a5a1322130321073a854a32153a74343a2 box21897_6_gram1_run0_eq (box21897_6_gram1_run32_eq)

private def box21897_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_6_gram1_run32 0 0 1 10 (97865364692708) false).map Grid.toRows)
private def box21897_6_gram1_left : Option (Grid 12) := box21897_6_gram1_leftRows.map Grid.ofRows
private theorem box21897_6_gram1_left_eq : splitChild? row21897Orientation.signs box21897_6_gram1_run32 0 0 1 10 (97865364692708) false = box21897_6_gram1_left := by decide +kernel

private def box21897_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_6_gram1_run32 0 0 1 10 (97865364692708) true).map Grid.toRows)
private def box21897_6_gram1_right : Option (Grid 12) := box21897_6_gram1_rightRows.map Grid.ofRows
private theorem box21897_6_gram1_right_eq : splitChild? row21897Orientation.signs box21897_6_gram1_run32 0 0 1 10 (97865364692708) true = box21897_6_gram1_right := by decide +kernel

private def box21897_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_6_gram1_left.bind (run row21897Orientation.signs 8 0x63b9b6a563756574b352753254a1b2a1))).map Grid.toRows)
private def box21897_6_gram2_run0 : Option (Grid 12) := box21897_6_gram2_run0Rows.map Grid.ofRows
private theorem box21897_6_gram2_run0_eq : (box21897_6_gram1_left.bind (run row21897Orientation.signs 8 0x63b9b6a563756574b352753254a1b2a1)) = box21897_6_gram2_run0 := by decide +kernel

private theorem box21897_6_gram2_run : box21897_6_gram1_left.bind (run row21897Orientation.signs 8 0x63b9b6a563756574b352753254a1b2a1) = box21897_6_gram2_run0 :=
  box21897_6_gram2_run0_eq

def box21897_6_gram2 : Tree 12 := .close 8 0x63b9b6a563756574b352753254a1b2a1
private theorem box21897_6_gram2_checked : box21897_6_gram2.checkToFrom row21897Orientation.signs (fun _ => false) box21897_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box21897_6_gram2_run (by decide +kernel)

private def box21897_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_6_gram1_right.bind (run row21897Orientation.signs 32 0x63a9a9b5a674a783956376536372a732a3212130321095ba63b973a8a9b521a565a3956363a263727652b352a7327532a132b6a1b251a9602130321095ba73a8a9b5b1a561a521a565a3a083a2536372a732a132a051a321a96021303210))).map Grid.toRows)
private def box21897_6_gram3_run0 : Option (Grid 12) := box21897_6_gram3_run0Rows.map Grid.ofRows
private theorem box21897_6_gram3_run0_eq : (box21897_6_gram1_right.bind (run row21897Orientation.signs 32 0x63a9a9b5a674a783956376536372a732a3212130321095ba63b973a8a9b521a565a3956363a263727652b352a7327532a132b6a1b251a9602130321095ba73a8a9b5b1a561a521a565a3a083a2536372a732a132a051a321a96021303210)) = box21897_6_gram3_run0 := by decide +kernel

private def box21897_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_6_gram3_run0.bind (run row21897Orientation.signs 15 0x63a9a9b5a674a783956376536372a732a3212130321095ba63b973a8a9b5))).map Grid.toRows)
private def box21897_6_gram3_run32 : Option (Grid 12) := box21897_6_gram3_run32Rows.map Grid.ofRows
private theorem box21897_6_gram3_run32_eq : (box21897_6_gram3_run0.bind (run row21897Orientation.signs 15 0x63a9a9b5a674a783956376536372a732a3212130321095ba63b973a8a9b5)) = box21897_6_gram3_run32 := by decide +kernel

private theorem box21897_6_gram3_run : box21897_6_gram1_right.bind (run row21897Orientation.signs 47 0x63a9a9b5a674a783956376536372a732a3212130321095ba63b973a8a9b521a565a3956363a263727652b352a7327532a132b6a1b251a9602130321095ba73a8a9b5b1a561a521a565a3a083a2536372a732a132a051a321a96021303210) = box21897_6_gram3_run32 :=
  run_from_eq row21897Orientation.signs 32 15 0x63a9a9b5a674a783956376536372a732a3212130321095ba63b973a8a9b521a565a3956363a263727652b352a7327532a132b6a1b251a9602130321095ba73a8a9b5b1a561a521a565a3a083a2536372a732a132a051a321a96021303210 box21897_6_gram3_run0_eq (box21897_6_gram3_run32_eq)

def box21897_6_gram3 : Tree 12 := .close 47 0x63a9a9b5a674a783956376536372a732a3212130321095ba63b973a8a9b521a565a3956363a263727652b352a7327532a132b6a1b251a9602130321095ba73a8a9b5b1a561a521a565a3a083a2536372a732a132a051a321a96021303210
private theorem box21897_6_gram3_checked : box21897_6_gram3.checkToFrom row21897Orientation.signs (fun _ => false) box21897_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box21897_6_gram3_run (by decide +kernel)

def box21897_6_gram1 : Tree 12 := .split 62 0x95baa9b521a561a4a132a032a9602130321095baa9b521a5a132a032a9602130321095baa9b521a5a132a032a9602130321095ba21a5a132a032a9602130321021a5a132a0322130321021a5a1322130321021a5a083a3527642a1322130321021a54253a1322130321021a5a1322130321073a854a32153a74343a2 1 10 (97865364692708) box21897_6_gram2 box21897_6_gram3
private theorem box21897_6_gram1_checked : box21897_6_gram1.checkToFrom row21897Orientation.signs (fun _ => false) box21897_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box21897_6_gram1_run box21897_6_gram1_left_eq box21897_6_gram1_right_eq box21897_6_gram2_checked box21897_6_gram3_checked

private def box21897_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_6_gram0_right.bind (run row21897Orientation.signs 14 0x21303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box21897_6_gram4_run0 : Option (Grid 12) := box21897_6_gram4_run0Rows.map Grid.ofRows
private theorem box21897_6_gram4_run0_eq : (box21897_6_gram0_right.bind (run row21897Orientation.signs 14 0x21303210215321303210215321303210215321303210215321303210)) = box21897_6_gram4_run0 := by decide +kernel

private theorem box21897_6_gram4_run : box21897_6_gram0_right.bind (run row21897Orientation.signs 14 0x21303210215321303210215321303210215321303210215321303210) = box21897_6_gram4_run0 :=
  box21897_6_gram4_run0_eq

private def box21897_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_6_gram4_run0 0 0 1 10 (128094201590957) false).map Grid.toRows)
private def box21897_6_gram4_left : Option (Grid 12) := box21897_6_gram4_leftRows.map Grid.ofRows
private theorem box21897_6_gram4_left_eq : splitChild? row21897Orientation.signs box21897_6_gram4_run0 0 0 1 10 (128094201590957) false = box21897_6_gram4_left := by decide +kernel

private def box21897_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_6_gram4_run0 0 0 1 10 (128094201590957) true).map Grid.toRows)
private def box21897_6_gram4_right : Option (Grid 12) := box21897_6_gram4_rightRows.map Grid.ofRows
private theorem box21897_6_gram4_right_eq : splitChild? row21897Orientation.signs box21897_6_gram4_run0 0 0 1 10 (128094201590957) true = box21897_6_gram4_right := by decide +kernel

private def box21897_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_6_gram4_left.bind (run row21897Orientation.signs 32 0xa9b5a965a6746593a78395637362a7326532537195ba63b9a9b5b6a5a6747164956363727362b352a73276326532b2a1a321a960321095ba63b9a9b5b6a561a4a6747653b352a73275326532a132a9602130321095ba63b9a083b352b2a16541a321a021a960b64021303210a083b052a13240b154a1b2a1a321a021502121303210b1a5b052a132b2a150212130321061a521a561a4a751a051))).map Grid.toRows)
private def box21897_6_gram5_run0 : Option (Grid 12) := box21897_6_gram5_run0Rows.map Grid.ofRows
private theorem box21897_6_gram5_run0_eq : (box21897_6_gram4_left.bind (run row21897Orientation.signs 32 0xa9b5a965a6746593a78395637362a7326532537195ba63b9a9b5b6a5a6747164956363727362b352a73276326532b2a1a321a960321095ba63b9a9b5b6a561a4a6747653b352a73275326532a132a9602130321095ba63b9a083b352b2a16541a321a021a960b64021303210a083b052a13240b154a1b2a1a321a021502121303210b1a5b052a132b2a150212130321061a521a561a4a751a051)) = box21897_6_gram5_run0 := by decide +kernel

private def box21897_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_6_gram5_run0.bind (run row21897Orientation.signs 32 0xa9b5a965a6746593a78395637362a7326532537195ba63b9a9b5b6a5a6747164956363727362b352a73276326532b2a1a321a960321095ba63b9a9b5b6a561a4a6747653b352a73275326532a132a9602130321095ba63b9a083))).map Grid.toRows)
private def box21897_6_gram5_run32 : Option (Grid 12) := box21897_6_gram5_run32Rows.map Grid.ofRows
private theorem box21897_6_gram5_run32_eq : (box21897_6_gram5_run0.bind (run row21897Orientation.signs 32 0xa9b5a965a6746593a78395637362a7326532537195ba63b9a9b5b6a5a6747164956363727362b352a73276326532b2a1a321a960321095ba63b9a9b5b6a561a4a6747653b352a73275326532a132a9602130321095ba63b9a083)) = box21897_6_gram5_run32 := by decide +kernel

private def box21897_6_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_6_gram5_run32.bind (run row21897Orientation.signs 13 0xa9b5a965a6746593a78395637362a7326532537195ba63b9a9b5))).map Grid.toRows)
private def box21897_6_gram5_run64 : Option (Grid 12) := box21897_6_gram5_run64Rows.map Grid.ofRows
private theorem box21897_6_gram5_run64_eq : (box21897_6_gram5_run32.bind (run row21897Orientation.signs 13 0xa9b5a965a6746593a78395637362a7326532537195ba63b9a9b5)) = box21897_6_gram5_run64 := by decide +kernel

private theorem box21897_6_gram5_run : box21897_6_gram4_left.bind (run row21897Orientation.signs 77 0xa9b5a965a6746593a78395637362a7326532537195ba63b9a9b5b6a5a6747164956363727362b352a73276326532b2a1a321a960321095ba63b9a9b5b6a561a4a6747653b352a73275326532a132a9602130321095ba63b9a083b352b2a16541a321a021a960b64021303210a083b052a13240b154a1b2a1a321a021502121303210b1a5b052a132b2a150212130321061a521a561a4a751a051) = box21897_6_gram5_run64 :=
  run_from_eq row21897Orientation.signs 32 45 0xa9b5a965a6746593a78395637362a7326532537195ba63b9a9b5b6a5a6747164956363727362b352a73276326532b2a1a321a960321095ba63b9a9b5b6a561a4a6747653b352a73275326532a132a9602130321095ba63b9a083b352b2a16541a321a021a960b64021303210a083b052a13240b154a1b2a1a321a021502121303210b1a5b052a132b2a150212130321061a521a561a4a751a051 box21897_6_gram5_run0_eq (run_from_eq row21897Orientation.signs 32 13 0xa9b5a965a6746593a78395637362a7326532537195ba63b9a9b5b6a5a6747164956363727362b352a73276326532b2a1a321a960321095ba63b9a9b5b6a561a4a6747653b352a73275326532a132a9602130321095ba63b9a083 box21897_6_gram5_run32_eq (box21897_6_gram5_run64_eq))

def box21897_6_gram5 : Tree 12 := .close 77 0xa9b5a965a6746593a78395637362a7326532537195ba63b9a9b5b6a5a6747164956363727362b352a73276326532b2a1a321a960321095ba63b9a9b5b6a561a4a6747653b352a73275326532a132a9602130321095ba63b9a083b352b2a16541a321a021a960b64021303210a083b052a13240b154a1b2a1a321a021502121303210b1a5b052a132b2a150212130321061a521a561a4a751a051
private theorem box21897_6_gram5_checked : box21897_6_gram5.checkToFrom row21897Orientation.signs (fun _ => false) box21897_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box21897_6_gram5_run (by decide +kernel)

private def box21897_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_6_gram4_right.bind (run row21897Orientation.signs 1 0xa781))).map Grid.toRows)
private def box21897_6_gram6_run0 : Option (Grid 12) := box21897_6_gram6_run0Rows.map Grid.ofRows
private theorem box21897_6_gram6_run0_eq : (box21897_6_gram4_right.bind (run row21897Orientation.signs 1 0xa781)) = box21897_6_gram6_run0 := by decide +kernel

private theorem box21897_6_gram6_run : box21897_6_gram4_right.bind (run row21897Orientation.signs 1 0xa781) = box21897_6_gram6_run0 :=
  box21897_6_gram6_run0_eq

private def box21897_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_6_gram6_run0 0 0 3 10 (-61260468900668) false).map Grid.toRows)
private def box21897_6_gram6_left : Option (Grid 12) := box21897_6_gram6_leftRows.map Grid.ofRows
private theorem box21897_6_gram6_left_eq : splitChild? row21897Orientation.signs box21897_6_gram6_run0 0 0 3 10 (-61260468900668) false = box21897_6_gram6_left := by decide +kernel

private def box21897_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_6_gram6_run0 0 0 3 10 (-61260468900668) true).map Grid.toRows)
private def box21897_6_gram6_right : Option (Grid 12) := box21897_6_gram6_rightRows.map Grid.ofRows
private theorem box21897_6_gram6_right_eq : splitChild? row21897Orientation.signs box21897_6_gram6_run0 0 0 3 10 (-61260468900668) true = box21897_6_gram6_right := by decide +kernel

private theorem box21897_6_gram7_run : box21897_6_gram6_left.bind (run row21897Orientation.signs 0 0x0) = box21897_6_gram6_left :=
  run_from_zero row21897Orientation.signs 0 box21897_6_gram6_left

private def box21897_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_6_gram6_left 0 0 1 10 (155652120716178) false).map Grid.toRows)
private def box21897_6_gram7_left : Option (Grid 12) := box21897_6_gram7_leftRows.map Grid.ofRows
private theorem box21897_6_gram7_left_eq : splitChild? row21897Orientation.signs box21897_6_gram6_left 0 0 1 10 (155652120716178) false = box21897_6_gram7_left := by decide +kernel

private def box21897_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_6_gram6_left 0 0 1 10 (155652120716178) true).map Grid.toRows)
private def box21897_6_gram7_right : Option (Grid 12) := box21897_6_gram7_rightRows.map Grid.ofRows
private theorem box21897_6_gram7_right_eq : splitChild? row21897Orientation.signs box21897_6_gram6_left 0 0 1 10 (155652120716178) true = box21897_6_gram7_right := by decide +kernel

private def box21897_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_6_gram7_left.bind (run row21897Orientation.signs 32 0x10a4a063406363726072763270b1a3514351405153415431436063b9b3a570a46372b762b0527642a0b142a0b690b640b210b094b052b251a051946040515031b4a554b15371b751a751b1a571a454a143a1))).map Grid.toRows)
private def box21897_6_gram8_run0 : Option (Grid 12) := box21897_6_gram8_run0Rows.map Grid.ofRows
private theorem box21897_6_gram8_run0_eq : (box21897_6_gram7_left.bind (run row21897Orientation.signs 32 0x10a4a063406363726072763270b1a3514351405153415431436063b9b3a570a46372b762b0527642a0b142a0b690b640b210b094b052b251a051946040515031b4a554b15371b751a751b1a571a454a143a1)) = box21897_6_gram8_run0 := by decide +kernel

private def box21897_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_6_gram8_run0.bind (run row21897Orientation.signs 9 0x10a4a063406363726072763270b1a3514351))).map Grid.toRows)
private def box21897_6_gram8_run32 : Option (Grid 12) := box21897_6_gram8_run32Rows.map Grid.ofRows
private theorem box21897_6_gram8_run32_eq : (box21897_6_gram8_run0.bind (run row21897Orientation.signs 9 0x10a4a063406363726072763270b1a3514351)) = box21897_6_gram8_run32 := by decide +kernel

private theorem box21897_6_gram8_run : box21897_6_gram7_left.bind (run row21897Orientation.signs 41 0x10a4a063406363726072763270b1a3514351405153415431436063b9b3a570a46372b762b0527642a0b142a0b690b640b210b094b052b251a051946040515031b4a554b15371b751a751b1a571a454a143a1) = box21897_6_gram8_run32 :=
  run_from_eq row21897Orientation.signs 32 9 0x10a4a063406363726072763270b1a3514351405153415431436063b9b3a570a46372b762b0527642a0b142a0b690b640b210b094b052b251a051946040515031b4a554b15371b751a751b1a571a454a143a1 box21897_6_gram8_run0_eq (box21897_6_gram8_run32_eq)

def box21897_6_gram8 : Tree 12 := .close 41 0x10a4a063406363726072763270b1a3514351405153415431436063b9b3a570a46372b762b0527642a0b142a0b690b640b210b094b052b251a051946040515031b4a554b15371b751a751b1a571a454a143a1
private theorem box21897_6_gram8_checked : box21897_6_gram8.checkToFrom row21897Orientation.signs (fun _ => false) box21897_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box21897_6_gram8_run (by decide +kernel)

private def box21897_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_6_gram7_right.bind (run row21897Orientation.signs 1 0xa031))).map Grid.toRows)
private def box21897_6_gram9_run0 : Option (Grid 12) := box21897_6_gram9_run0Rows.map Grid.ofRows
private theorem box21897_6_gram9_run0_eq : (box21897_6_gram7_right.bind (run row21897Orientation.signs 1 0xa031)) = box21897_6_gram9_run0 := by decide +kernel

private theorem box21897_6_gram9_run : box21897_6_gram7_right.bind (run row21897Orientation.signs 1 0xa031) = box21897_6_gram9_run0 :=
  box21897_6_gram9_run0_eq

def box21897_6_gram9 : Tree 12 := .close 1 0xa031
private theorem box21897_6_gram9_checked : box21897_6_gram9.checkToFrom row21897Orientation.signs (fun _ => false) box21897_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box21897_6_gram9_run (by decide +kernel)

def box21897_6_gram7 : Tree 12 := .split 0 0x0 1 10 (155652120716178) box21897_6_gram8 box21897_6_gram9
private theorem box21897_6_gram7_checked : box21897_6_gram7.checkToFrom row21897Orientation.signs (fun _ => false) box21897_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box21897_6_gram7_run box21897_6_gram7_left_eq box21897_6_gram7_right_eq box21897_6_gram8_checked box21897_6_gram9_checked

private theorem box21897_6_gram10_run : box21897_6_gram6_right.bind (run row21897Orientation.signs 0 0x0) = box21897_6_gram6_right :=
  run_from_zero row21897Orientation.signs 0 box21897_6_gram6_right

private def box21897_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_6_gram6_right 0 0 1 10 (167234068039000) false).map Grid.toRows)
private def box21897_6_gram10_left : Option (Grid 12) := box21897_6_gram10_leftRows.map Grid.ofRows
private theorem box21897_6_gram10_left_eq : splitChild? row21897Orientation.signs box21897_6_gram6_right 0 0 1 10 (167234068039000) false = box21897_6_gram10_left := by decide +kernel

private def box21897_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_6_gram6_right 0 0 1 10 (167234068039000) true).map Grid.toRows)
private def box21897_6_gram10_right : Option (Grid 12) := box21897_6_gram10_rightRows.map Grid.ofRows
private theorem box21897_6_gram10_right_eq : splitChild? row21897Orientation.signs box21897_6_gram6_right 0 0 1 10 (167234068039000) true = box21897_6_gram10_right := by decide +kernel

private def box21897_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_6_gram10_left.bind (run row21897Orientation.signs 6 0xa3b9b3a5a3b9b3a5a960a051))).map Grid.toRows)
private def box21897_6_gram11_run0 : Option (Grid 12) := box21897_6_gram11_run0Rows.map Grid.ofRows
private theorem box21897_6_gram11_run0_eq : (box21897_6_gram10_left.bind (run row21897Orientation.signs 6 0xa3b9b3a5a3b9b3a5a960a051)) = box21897_6_gram11_run0 := by decide +kernel

private theorem box21897_6_gram11_run : box21897_6_gram10_left.bind (run row21897Orientation.signs 6 0xa3b9b3a5a3b9b3a5a960a051) = box21897_6_gram11_run0 :=
  box21897_6_gram11_run0_eq

def box21897_6_gram11 : Tree 12 := .close 6 0xa3b9b3a5a3b9b3a5a960a051
private theorem box21897_6_gram11_checked : box21897_6_gram11.checkToFrom row21897Orientation.signs (fun _ => false) box21897_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box21897_6_gram11_run (by decide +kernel)

private def box21897_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_6_gram10_right.bind (run row21897Orientation.signs 2 0xa960a051))).map Grid.toRows)
private def box21897_6_gram12_run0 : Option (Grid 12) := box21897_6_gram12_run0Rows.map Grid.ofRows
private theorem box21897_6_gram12_run0_eq : (box21897_6_gram10_right.bind (run row21897Orientation.signs 2 0xa960a051)) = box21897_6_gram12_run0 := by decide +kernel

private theorem box21897_6_gram12_run : box21897_6_gram10_right.bind (run row21897Orientation.signs 2 0xa960a051) = box21897_6_gram12_run0 :=
  box21897_6_gram12_run0_eq

private def box21897_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_6_gram12_run0 0 0 3 10 (-40014353781938) false).map Grid.toRows)
private def box21897_6_gram12_left : Option (Grid 12) := box21897_6_gram12_leftRows.map Grid.ofRows
private theorem box21897_6_gram12_left_eq : splitChild? row21897Orientation.signs box21897_6_gram12_run0 0 0 3 10 (-40014353781938) false = box21897_6_gram12_left := by decide +kernel

private def box21897_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_6_gram12_run0 0 0 3 10 (-40014353781938) true).map Grid.toRows)
private def box21897_6_gram12_right : Option (Grid 12) := box21897_6_gram12_rightRows.map Grid.ofRows
private theorem box21897_6_gram12_right_eq : splitChild? row21897Orientation.signs box21897_6_gram12_run0 0 0 3 10 (-40014353781938) true = box21897_6_gram12_right := by decide +kernel

private def box21897_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_6_gram12_left.bind (run row21897Orientation.signs 1 0xa031))).map Grid.toRows)
private def box21897_6_gram13_run0 : Option (Grid 12) := box21897_6_gram13_run0Rows.map Grid.ofRows
private theorem box21897_6_gram13_run0_eq : (box21897_6_gram12_left.bind (run row21897Orientation.signs 1 0xa031)) = box21897_6_gram13_run0 := by decide +kernel

private theorem box21897_6_gram13_run : box21897_6_gram12_left.bind (run row21897Orientation.signs 1 0xa031) = box21897_6_gram13_run0 :=
  box21897_6_gram13_run0_eq

def box21897_6_gram13 : Tree 12 := .close 1 0xa031
private theorem box21897_6_gram13_checked : box21897_6_gram13.checkToFrom row21897Orientation.signs (fun _ => false) box21897_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box21897_6_gram13_run (by decide +kernel)

private def box21897_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_6_gram12_right.bind (run row21897Orientation.signs 3 0xa031a3b9b3a5))).map Grid.toRows)
private def box21897_6_gram14_run0 : Option (Grid 12) := box21897_6_gram14_run0Rows.map Grid.ofRows
private theorem box21897_6_gram14_run0_eq : (box21897_6_gram12_right.bind (run row21897Orientation.signs 3 0xa031a3b9b3a5)) = box21897_6_gram14_run0 := by decide +kernel

private theorem box21897_6_gram14_run : box21897_6_gram12_right.bind (run row21897Orientation.signs 3 0xa031a3b9b3a5) = box21897_6_gram14_run0 :=
  box21897_6_gram14_run0_eq

def box21897_6_gram14 : Tree 12 := .close 3 0xa031a3b9b3a5
private theorem box21897_6_gram14_checked : box21897_6_gram14.checkToFrom row21897Orientation.signs (fun _ => false) box21897_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box21897_6_gram14_run (by decide +kernel)

def box21897_6_gram12 : Tree 12 := .split 2 0xa960a051 3 10 (-40014353781938) box21897_6_gram13 box21897_6_gram14
private theorem box21897_6_gram12_checked : box21897_6_gram12.checkToFrom row21897Orientation.signs (fun _ => false) box21897_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box21897_6_gram12_run box21897_6_gram12_left_eq box21897_6_gram12_right_eq box21897_6_gram13_checked box21897_6_gram14_checked

def box21897_6_gram10 : Tree 12 := .split 0 0x0 1 10 (167234068039000) box21897_6_gram11 box21897_6_gram12
private theorem box21897_6_gram10_checked : box21897_6_gram10.checkToFrom row21897Orientation.signs (fun _ => false) box21897_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box21897_6_gram10_run box21897_6_gram10_left_eq box21897_6_gram10_right_eq box21897_6_gram11_checked box21897_6_gram12_checked

def box21897_6_gram6 : Tree 12 := .split 1 0xa781 3 10 (-61260468900668) box21897_6_gram7 box21897_6_gram10
private theorem box21897_6_gram6_checked : box21897_6_gram6.checkToFrom row21897Orientation.signs (fun _ => false) box21897_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box21897_6_gram6_run box21897_6_gram6_left_eq box21897_6_gram6_right_eq box21897_6_gram7_checked box21897_6_gram10_checked

def box21897_6_gram4 : Tree 12 := .split 14 0x21303210215321303210215321303210215321303210215321303210 1 10 (128094201590957) box21897_6_gram5 box21897_6_gram6
private theorem box21897_6_gram4_checked : box21897_6_gram4.checkToFrom row21897Orientation.signs (fun _ => false) box21897_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box21897_6_gram4_run box21897_6_gram4_left_eq box21897_6_gram4_right_eq box21897_6_gram5_checked box21897_6_gram6_checked

def box21897_6_gram0 : Tree 12 := .split 13 0x53717385537180515021213032107385a1b42153735121303210 3 10 (-102456829715357) box21897_6_gram1 box21897_6_gram4
private theorem box21897_6_gram0_checked : box21897_6_gram0.checkToFrom row21897Orientation.signs (fun _ => false) box21897_6_start = true :=
  Tree.checkToFrom_split_eq box21897_6_gram0_run box21897_6_gram0_left_eq box21897_6_gram0_right_eq box21897_6_gram1_checked box21897_6_gram4_checked

def box21897_6 : CoherenceTree 12 := .box box21897_6_gram0

theorem box21897_6_checked : box21897_6.withAngles row21897Pattern row21897Orientation.signs row21897Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21897Pattern) (s := row21897Orientation.signs) (cuts := row21897Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box21897_6_gram0)
    box21897_6_start_eq box21897_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
