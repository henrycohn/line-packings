module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21897 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21897_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21897Pattern row21897Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box21897_8_start : Option (Grid 12) := box21897_8_startRows.map Grid.ofRows
private theorem box21897_8_start_eq : (some (angleStart row21897Pattern row21897Cuts (206743370393976, 207112806300908))) = box21897_8_start := by decide +kernel

private def box21897_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_8_start.bind (run row21897Orientation.signs 15 0x215353715031321073852153537173855021213032102153735121303210))).map Grid.toRows)
private def box21897_8_gram0_run0 : Option (Grid 12) := box21897_8_gram0_run0Rows.map Grid.ofRows
private theorem box21897_8_gram0_run0_eq : (box21897_8_start.bind (run row21897Orientation.signs 15 0x215353715031321073852153537173855021213032102153735121303210)) = box21897_8_gram0_run0 := by decide +kernel

private theorem box21897_8_gram0_run : box21897_8_start.bind (run row21897Orientation.signs 15 0x215353715031321073852153537173855021213032102153735121303210) = box21897_8_gram0_run0 :=
  box21897_8_gram0_run0_eq

private def box21897_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_8_gram0_run0 0 0 3 10 (-100201918765039) false).map Grid.toRows)
private def box21897_8_gram0_left : Option (Grid 12) := box21897_8_gram0_leftRows.map Grid.ofRows
private theorem box21897_8_gram0_left_eq : splitChild? row21897Orientation.signs box21897_8_gram0_run0 0 0 3 10 (-100201918765039) false = box21897_8_gram0_left := by decide +kernel

private def box21897_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_8_gram0_run0 0 0 3 10 (-100201918765039) true).map Grid.toRows)
private def box21897_8_gram0_right : Option (Grid 12) := box21897_8_gram0_rightRows.map Grid.ofRows
private theorem box21897_8_gram0_right_eq : splitChild? row21897Orientation.signs box21897_8_gram0_run0 0 0 3 10 (-100201918765039) true = box21897_8_gram0_right := by decide +kernel

private def box21897_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_8_gram0_left.bind (run row21897Orientation.signs 2 0xa1522130))).map Grid.toRows)
private def box21897_8_gram1_run0 : Option (Grid 12) := box21897_8_gram1_run0Rows.map Grid.ofRows
private theorem box21897_8_gram1_run0_eq : (box21897_8_gram0_left.bind (run row21897Orientation.signs 2 0xa1522130)) = box21897_8_gram1_run0 := by decide +kernel

private theorem box21897_8_gram1_run : box21897_8_gram0_left.bind (run row21897Orientation.signs 2 0xa1522130) = box21897_8_gram1_run0 :=
  box21897_8_gram1_run0_eq

private def box21897_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_8_gram1_run0 0 0 1 10 (99520207379072) false).map Grid.toRows)
private def box21897_8_gram1_left : Option (Grid 12) := box21897_8_gram1_leftRows.map Grid.ofRows
private theorem box21897_8_gram1_left_eq : splitChild? row21897Orientation.signs box21897_8_gram1_run0 0 0 1 10 (99520207379072) false = box21897_8_gram1_left := by decide +kernel

private def box21897_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_8_gram1_run0 0 0 1 10 (99520207379072) true).map Grid.toRows)
private def box21897_8_gram1_right : Option (Grid 12) := box21897_8_gram1_rightRows.map Grid.ofRows
private theorem box21897_8_gram1_right_eq : splitChild? row21897Orientation.signs box21897_8_gram1_run0 0 0 1 10 (99520207379072) true = box21897_8_gram1_right := by decide +kernel

private def box21897_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_8_gram1_left.bind (run row21897Orientation.signs 2 0x765454a1))).map Grid.toRows)
private def box21897_8_gram2_run0 : Option (Grid 12) := box21897_8_gram2_run0Rows.map Grid.ofRows
private theorem box21897_8_gram2_run0_eq : (box21897_8_gram1_left.bind (run row21897Orientation.signs 2 0x765454a1)) = box21897_8_gram2_run0 := by decide +kernel

private theorem box21897_8_gram2_run : box21897_8_gram1_left.bind (run row21897Orientation.signs 2 0x765454a1) = box21897_8_gram2_run0 :=
  box21897_8_gram2_run0_eq

def box21897_8_gram2 : Tree 12 := .close 2 0x765454a1
private theorem box21897_8_gram2_checked : box21897_8_gram2.checkToFrom row21897Orientation.signs (fun _ => false) box21897_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box21897_8_gram2_run (by decide +kernel)

private def box21897_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_8_gram1_right.bind (run row21897Orientation.signs 32 0x95ba73a8a9b5b1a521a565a3a2536372a732a132a051a321a9602130321095ba73a8a9b521a57653a253a732a132a051a3212130321095ba73a8a9b521a565a3a2536372a732a132a321a9602130321095ba73a8a9b521a57653a25363a2a732a132a051a3212130321095ba73a8a9b521a565a3a132a9602130321021a5a732a132a051a3212130321095ba73a821a5a132a9602130321021a5a732a132a051a3212130321021a5a1322130321021a5a13221303210))).map Grid.toRows)
private def box21897_8_gram3_run0 : Option (Grid 12) := box21897_8_gram3_run0Rows.map Grid.ofRows
private theorem box21897_8_gram3_run0_eq : (box21897_8_gram1_right.bind (run row21897Orientation.signs 32 0x95ba73a8a9b5b1a521a565a3a2536372a732a132a051a321a9602130321095ba73a8a9b521a57653a253a732a132a051a3212130321095ba73a8a9b521a565a3a2536372a732a132a321a9602130321095ba73a8a9b521a57653a25363a2a732a132a051a3212130321095ba73a8a9b521a565a3a132a9602130321021a5a732a132a051a3212130321095ba73a821a5a132a9602130321021a5a732a132a051a3212130321021a5a1322130321021a5a13221303210)) = box21897_8_gram3_run0 := by decide +kernel

private def box21897_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_8_gram3_run0.bind (run row21897Orientation.signs 32 0x95ba73a8a9b5b1a521a565a3a2536372a732a132a051a321a9602130321095ba73a8a9b521a57653a253a732a132a051a3212130321095ba73a8a9b521a565a3a2536372a732a132a321a9602130321095ba73a8a9b521a57653a25363a2a732a132a051a3212130321095ba73a8a9b521a565a3a132))).map Grid.toRows)
private def box21897_8_gram3_run32 : Option (Grid 12) := box21897_8_gram3_run32Rows.map Grid.ofRows
private theorem box21897_8_gram3_run32_eq : (box21897_8_gram3_run0.bind (run row21897Orientation.signs 32 0x95ba73a8a9b5b1a521a565a3a2536372a732a132a051a321a9602130321095ba73a8a9b521a57653a253a732a132a051a3212130321095ba73a8a9b521a565a3a2536372a732a132a321a9602130321095ba73a8a9b521a57653a25363a2a732a132a051a3212130321095ba73a8a9b521a565a3a132)) = box21897_8_gram3_run32 := by decide +kernel

private def box21897_8_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_8_gram3_run32.bind (run row21897Orientation.signs 27 0x95ba73a8a9b5b1a521a565a3a2536372a732a132a051a321a9602130321095ba73a8a9b521a57653a253a732a132a051a32121303210))).map Grid.toRows)
private def box21897_8_gram3_run64 : Option (Grid 12) := box21897_8_gram3_run64Rows.map Grid.ofRows
private theorem box21897_8_gram3_run64_eq : (box21897_8_gram3_run32.bind (run row21897Orientation.signs 27 0x95ba73a8a9b5b1a521a565a3a2536372a732a132a051a321a9602130321095ba73a8a9b521a57653a253a732a132a051a32121303210)) = box21897_8_gram3_run64 := by decide +kernel

private theorem box21897_8_gram3_run : box21897_8_gram1_right.bind (run row21897Orientation.signs 91 0x95ba73a8a9b5b1a521a565a3a2536372a732a132a051a321a9602130321095ba73a8a9b521a57653a253a732a132a051a3212130321095ba73a8a9b521a565a3a2536372a732a132a321a9602130321095ba73a8a9b521a57653a25363a2a732a132a051a3212130321095ba73a8a9b521a565a3a132a9602130321021a5a732a132a051a3212130321095ba73a821a5a132a9602130321021a5a732a132a051a3212130321021a5a1322130321021a5a13221303210) = box21897_8_gram3_run64 :=
  run_from_eq row21897Orientation.signs 32 59 0x95ba73a8a9b5b1a521a565a3a2536372a732a132a051a321a9602130321095ba73a8a9b521a57653a253a732a132a051a3212130321095ba73a8a9b521a565a3a2536372a732a132a321a9602130321095ba73a8a9b521a57653a25363a2a732a132a051a3212130321095ba73a8a9b521a565a3a132a9602130321021a5a732a132a051a3212130321095ba73a821a5a132a9602130321021a5a732a132a051a3212130321021a5a1322130321021a5a13221303210 box21897_8_gram3_run0_eq (run_from_eq row21897Orientation.signs 32 27 0x95ba73a8a9b5b1a521a565a3a2536372a732a132a051a321a9602130321095ba73a8a9b521a57653a253a732a132a051a3212130321095ba73a8a9b521a565a3a2536372a732a132a321a9602130321095ba73a8a9b521a57653a25363a2a732a132a051a3212130321095ba73a8a9b521a565a3a132 box21897_8_gram3_run32_eq (box21897_8_gram3_run64_eq))

private def box21897_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_8_gram3_run64 0 0 3 10 (-121434549242747) false).map Grid.toRows)
private def box21897_8_gram3_left : Option (Grid 12) := box21897_8_gram3_leftRows.map Grid.ofRows
private theorem box21897_8_gram3_left_eq : splitChild? row21897Orientation.signs box21897_8_gram3_run64 0 0 3 10 (-121434549242747) false = box21897_8_gram3_left := by decide +kernel

private def box21897_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_8_gram3_run64 0 0 3 10 (-121434549242747) true).map Grid.toRows)
private def box21897_8_gram3_right : Option (Grid 12) := box21897_8_gram3_rightRows.map Grid.ofRows
private theorem box21897_8_gram3_right_eq : splitChild? row21897Orientation.signs box21897_8_gram3_run64 0 0 3 10 (-121434549242747) true = box21897_8_gram3_right := by decide +kernel

private def box21897_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_8_gram3_left.bind (run row21897Orientation.signs 1 0xa031))).map Grid.toRows)
private def box21897_8_gram4_run0 : Option (Grid 12) := box21897_8_gram4_run0Rows.map Grid.ofRows
private theorem box21897_8_gram4_run0_eq : (box21897_8_gram3_left.bind (run row21897Orientation.signs 1 0xa031)) = box21897_8_gram4_run0 := by decide +kernel

private theorem box21897_8_gram4_run : box21897_8_gram3_left.bind (run row21897Orientation.signs 1 0xa031) = box21897_8_gram4_run0 :=
  box21897_8_gram4_run0_eq

def box21897_8_gram4 : Tree 12 := .close 1 0xa031
private theorem box21897_8_gram4_checked : box21897_8_gram4.checkToFrom row21897Orientation.signs (fun _ => false) box21897_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box21897_8_gram4_run (by decide +kernel)

private def box21897_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_8_gram3_right.bind (run row21897Orientation.signs 30 0xa396a9b5a674a783a96395636372a7327632321095ba63b973a8a9b5b6a521a5a67465a3a783765363a26372b352a7327532a132b251a96021303210))).map Grid.toRows)
private def box21897_8_gram5_run0 : Option (Grid 12) := box21897_8_gram5_run0Rows.map Grid.ofRows
private theorem box21897_8_gram5_run0_eq : (box21897_8_gram3_right.bind (run row21897Orientation.signs 30 0xa396a9b5a674a783a96395636372a7327632321095ba63b973a8a9b5b6a521a5a67465a3a783765363a26372b352a7327532a132b251a96021303210)) = box21897_8_gram5_run0 := by decide +kernel

private theorem box21897_8_gram5_run : box21897_8_gram3_right.bind (run row21897Orientation.signs 30 0xa396a9b5a674a783a96395636372a7327632321095ba63b973a8a9b5b6a521a5a67465a3a783765363a26372b352a7327532a132b251a96021303210) = box21897_8_gram5_run0 :=
  box21897_8_gram5_run0_eq

def box21897_8_gram5 : Tree 12 := .close 30 0xa396a9b5a674a783a96395636372a7327632321095ba63b973a8a9b5b6a521a5a67465a3a783765363a26372b352a7327532a132b251a96021303210
private theorem box21897_8_gram5_checked : box21897_8_gram5.checkToFrom row21897Orientation.signs (fun _ => false) box21897_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box21897_8_gram5_run (by decide +kernel)

def box21897_8_gram3 : Tree 12 := .split 91 0x95ba73a8a9b5b1a521a565a3a2536372a732a132a051a321a9602130321095ba73a8a9b521a57653a253a732a132a051a3212130321095ba73a8a9b521a565a3a2536372a732a132a321a9602130321095ba73a8a9b521a57653a25363a2a732a132a051a3212130321095ba73a8a9b521a565a3a132a9602130321021a5a732a132a051a3212130321095ba73a821a5a132a9602130321021a5a732a132a051a3212130321021a5a1322130321021a5a13221303210 3 10 (-121434549242747) box21897_8_gram4 box21897_8_gram5
private theorem box21897_8_gram3_checked : box21897_8_gram3.checkToFrom row21897Orientation.signs (fun _ => false) box21897_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box21897_8_gram3_run box21897_8_gram3_left_eq box21897_8_gram3_right_eq box21897_8_gram4_checked box21897_8_gram5_checked

def box21897_8_gram1 : Tree 12 := .split 2 0xa1522130 1 10 (99520207379072) box21897_8_gram2 box21897_8_gram3
private theorem box21897_8_gram1_checked : box21897_8_gram1.checkToFrom row21897Orientation.signs (fun _ => false) box21897_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box21897_8_gram1_run box21897_8_gram1_left_eq box21897_8_gram1_right_eq box21897_8_gram2_checked box21897_8_gram3_checked

private def box21897_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_8_gram0_right.bind (run row21897Orientation.signs 14 0x21303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box21897_8_gram6_run0 : Option (Grid 12) := box21897_8_gram6_run0Rows.map Grid.ofRows
private theorem box21897_8_gram6_run0_eq : (box21897_8_gram0_right.bind (run row21897Orientation.signs 14 0x21303210215321303210215321303210215321303210215321303210)) = box21897_8_gram6_run0 := by decide +kernel

private theorem box21897_8_gram6_run : box21897_8_gram0_right.bind (run row21897Orientation.signs 14 0x21303210215321303210215321303210215321303210215321303210) = box21897_8_gram6_run0 :=
  box21897_8_gram6_run0_eq

private def box21897_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_8_gram6_run0 0 0 1 10 (129366020148848) false).map Grid.toRows)
private def box21897_8_gram6_left : Option (Grid 12) := box21897_8_gram6_leftRows.map Grid.ofRows
private theorem box21897_8_gram6_left_eq : splitChild? row21897Orientation.signs box21897_8_gram6_run0 0 0 1 10 (129366020148848) false = box21897_8_gram6_left := by decide +kernel

private def box21897_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_8_gram6_run0 0 0 1 10 (129366020148848) true).map Grid.toRows)
private def box21897_8_gram6_right : Option (Grid 12) := box21897_8_gram6_rightRows.map Grid.ofRows
private theorem box21897_8_gram6_right_eq : splitChild? row21897Orientation.signs box21897_8_gram6_run0 0 0 1 10 (129366020148848) true = box21897_8_gram6_right := by decide +kernel

private def box21897_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_8_gram6_left.bind (run row21897Orientation.signs 32 0x95ba63b9a9b5a960b64095baa9b561a4a6746372b35276a1a960321095baa9b5b1a561a4a67476a1a9602130321095baa9b561a4a674b052a7327532a13276a1b2a1a051a321a02150212130321095ba61a4a96021303210a674a732a13276a1a0512130321061a4a021502121303210a732a132a051a32121303210a1322130321061a521a5a751))).map Grid.toRows)
private def box21897_8_gram7_run0 : Option (Grid 12) := box21897_8_gram7_run0Rows.map Grid.ofRows
private theorem box21897_8_gram7_run0_eq : (box21897_8_gram6_left.bind (run row21897Orientation.signs 32 0x95ba63b9a9b5a960b64095baa9b561a4a6746372b35276a1a960321095baa9b5b1a561a4a67476a1a9602130321095baa9b561a4a674b052a7327532a13276a1b2a1a051a321a02150212130321095ba61a4a96021303210a674a732a13276a1a0512130321061a4a021502121303210a732a132a051a32121303210a1322130321061a521a5a751)) = box21897_8_gram7_run0 := by decide +kernel

private def box21897_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_8_gram7_run0.bind (run row21897Orientation.signs 32 0x95ba63b9a9b5a960b64095baa9b561a4a6746372b35276a1a960321095baa9b5b1a561a4a67476a1a9602130321095baa9b561a4a674b052a7327532a13276a1b2a1a051a321a021))).map Grid.toRows)
private def box21897_8_gram7_run32 : Option (Grid 12) := box21897_8_gram7_run32Rows.map Grid.ofRows
private theorem box21897_8_gram7_run32_eq : (box21897_8_gram7_run0.bind (run row21897Orientation.signs 32 0x95ba63b9a9b5a960b64095baa9b561a4a6746372b35276a1a960321095baa9b5b1a561a4a67476a1a9602130321095baa9b561a4a674b052a7327532a13276a1b2a1a051a321a021)) = box21897_8_gram7_run32 := by decide +kernel

private def box21897_8_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_8_gram7_run32.bind (run row21897Orientation.signs 4 0x95ba63b9a9b5a960))).map Grid.toRows)
private def box21897_8_gram7_run64 : Option (Grid 12) := box21897_8_gram7_run64Rows.map Grid.ofRows
private theorem box21897_8_gram7_run64_eq : (box21897_8_gram7_run32.bind (run row21897Orientation.signs 4 0x95ba63b9a9b5a960)) = box21897_8_gram7_run64 := by decide +kernel

private theorem box21897_8_gram7_run : box21897_8_gram6_left.bind (run row21897Orientation.signs 68 0x95ba63b9a9b5a960b64095baa9b561a4a6746372b35276a1a960321095baa9b5b1a561a4a67476a1a9602130321095baa9b561a4a674b052a7327532a13276a1b2a1a051a321a02150212130321095ba61a4a96021303210a674a732a13276a1a0512130321061a4a021502121303210a732a132a051a32121303210a1322130321061a521a5a751) = box21897_8_gram7_run64 :=
  run_from_eq row21897Orientation.signs 32 36 0x95ba63b9a9b5a960b64095baa9b561a4a6746372b35276a1a960321095baa9b5b1a561a4a67476a1a9602130321095baa9b561a4a674b052a7327532a13276a1b2a1a051a321a02150212130321095ba61a4a96021303210a674a732a13276a1a0512130321061a4a021502121303210a732a132a051a32121303210a1322130321061a521a5a751 box21897_8_gram7_run0_eq (run_from_eq row21897Orientation.signs 32 4 0x95ba63b9a9b5a960b64095baa9b561a4a6746372b35276a1a960321095baa9b5b1a561a4a67476a1a9602130321095baa9b561a4a674b052a7327532a13276a1b2a1a051a321a021 box21897_8_gram7_run32_eq (box21897_8_gram7_run64_eq))

private def box21897_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_8_gram7_run64 0 0 1 10 (98546861766807) false).map Grid.toRows)
private def box21897_8_gram7_left : Option (Grid 12) := box21897_8_gram7_leftRows.map Grid.ofRows
private theorem box21897_8_gram7_left_eq : splitChild? row21897Orientation.signs box21897_8_gram7_run64 0 0 1 10 (98546861766807) false = box21897_8_gram7_left := by decide +kernel

private def box21897_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_8_gram7_run64 0 0 1 10 (98546861766807) true).map Grid.toRows)
private def box21897_8_gram7_right : Option (Grid 12) := box21897_8_gram7_rightRows.map Grid.ofRows
private theorem box21897_8_gram7_right_eq : splitChild? row21897Orientation.signs box21897_8_gram7_run64 0 0 1 10 (98546861766807) true = box21897_8_gram7_right := by decide +kernel

private def box21897_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_8_gram7_left.bind (run row21897Orientation.signs 2 0x765454a1))).map Grid.toRows)
private def box21897_8_gram8_run0 : Option (Grid 12) := box21897_8_gram8_run0Rows.map Grid.ofRows
private theorem box21897_8_gram8_run0_eq : (box21897_8_gram7_left.bind (run row21897Orientation.signs 2 0x765454a1)) = box21897_8_gram8_run0 := by decide +kernel

private theorem box21897_8_gram8_run : box21897_8_gram7_left.bind (run row21897Orientation.signs 2 0x765454a1) = box21897_8_gram8_run0 :=
  box21897_8_gram8_run0_eq

def box21897_8_gram8 : Tree 12 := .close 2 0x765454a1
private theorem box21897_8_gram8_checked : box21897_8_gram8.checkToFrom row21897Orientation.signs (fun _ => false) box21897_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box21897_8_gram8_run (by decide +kernel)

private def box21897_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_8_gram7_right.bind (run row21897Orientation.signs 32 0x63b9b6a9a9b5b6a5b375b765a674b6939563b762736276326532b7a15371b751a751a96095ba63b9b396a9b5a67471649563b35276326532b6a1b251b690a96095ba63b9a9b5b1a565a461a4a6747654b693b352b052a732b6a154a1b2a1a051a321))).map Grid.toRows)
private def box21897_8_gram9_run0 : Option (Grid 12) := box21897_8_gram9_run0Rows.map Grid.ofRows
private theorem box21897_8_gram9_run0_eq : (box21897_8_gram7_right.bind (run row21897Orientation.signs 32 0x63b9b6a9a9b5b6a5b375b765a674b6939563b762736276326532b7a15371b751a751a96095ba63b9b396a9b5a67471649563b35276326532b6a1b251b690a96095ba63b9a9b5b1a565a461a4a6747654b693b352b052a732b6a154a1b2a1a051a321)) = box21897_8_gram9_run0 := by decide +kernel

private def box21897_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_8_gram9_run0.bind (run row21897Orientation.signs 17 0x63b9b6a9a9b5b6a5b375b765a674b6939563b762736276326532b7a15371b751a751))).map Grid.toRows)
private def box21897_8_gram9_run32 : Option (Grid 12) := box21897_8_gram9_run32Rows.map Grid.ofRows
private theorem box21897_8_gram9_run32_eq : (box21897_8_gram9_run0.bind (run row21897Orientation.signs 17 0x63b9b6a9a9b5b6a5b375b765a674b6939563b762736276326532b7a15371b751a751)) = box21897_8_gram9_run32 := by decide +kernel

private theorem box21897_8_gram9_run : box21897_8_gram7_right.bind (run row21897Orientation.signs 49 0x63b9b6a9a9b5b6a5b375b765a674b6939563b762736276326532b7a15371b751a751a96095ba63b9b396a9b5a67471649563b35276326532b6a1b251b690a96095ba63b9a9b5b1a565a461a4a6747654b693b352b052a732b6a154a1b2a1a051a321) = box21897_8_gram9_run32 :=
  run_from_eq row21897Orientation.signs 32 17 0x63b9b6a9a9b5b6a5b375b765a674b6939563b762736276326532b7a15371b751a751a96095ba63b9b396a9b5a67471649563b35276326532b6a1b251b690a96095ba63b9a9b5b1a565a461a4a6747654b693b352b052a732b6a154a1b2a1a051a321 box21897_8_gram9_run0_eq (box21897_8_gram9_run32_eq)

def box21897_8_gram9 : Tree 12 := .close 49 0x63b9b6a9a9b5b6a5b375b765a674b6939563b762736276326532b7a15371b751a751a96095ba63b9b396a9b5a67471649563b35276326532b6a1b251b690a96095ba63b9a9b5b1a565a461a4a6747654b693b352b052a732b6a154a1b2a1a051a321
private theorem box21897_8_gram9_checked : box21897_8_gram9.checkToFrom row21897Orientation.signs (fun _ => false) box21897_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box21897_8_gram9_run (by decide +kernel)

def box21897_8_gram7 : Tree 12 := .split 68 0x95ba63b9a9b5a960b64095baa9b561a4a6746372b35276a1a960321095baa9b5b1a561a4a67476a1a9602130321095baa9b561a4a674b052a7327532a13276a1b2a1a051a321a02150212130321095ba61a4a96021303210a674a732a13276a1a0512130321061a4a021502121303210a732a132a051a32121303210a1322130321061a521a5a751 1 10 (98546861766807) box21897_8_gram8 box21897_8_gram9
private theorem box21897_8_gram7_checked : box21897_8_gram7.checkToFrom row21897Orientation.signs (fun _ => false) box21897_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box21897_8_gram7_run box21897_8_gram7_left_eq box21897_8_gram7_right_eq box21897_8_gram8_checked box21897_8_gram9_checked

private def box21897_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_8_gram6_right.bind (run row21897Orientation.signs 1 0xa781))).map Grid.toRows)
private def box21897_8_gram10_run0 : Option (Grid 12) := box21897_8_gram10_run0Rows.map Grid.ofRows
private theorem box21897_8_gram10_run0_eq : (box21897_8_gram6_right.bind (run row21897Orientation.signs 1 0xa781)) = box21897_8_gram10_run0 := by decide +kernel

private theorem box21897_8_gram10_run : box21897_8_gram6_right.bind (run row21897Orientation.signs 1 0xa781) = box21897_8_gram10_run0 :=
  box21897_8_gram10_run0_eq

private def box21897_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_8_gram10_run0 0 0 3 10 (-61216476581566) false).map Grid.toRows)
private def box21897_8_gram10_left : Option (Grid 12) := box21897_8_gram10_leftRows.map Grid.ofRows
private theorem box21897_8_gram10_left_eq : splitChild? row21897Orientation.signs box21897_8_gram10_run0 0 0 3 10 (-61216476581566) false = box21897_8_gram10_left := by decide +kernel

private def box21897_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_8_gram10_run0 0 0 3 10 (-61216476581566) true).map Grid.toRows)
private def box21897_8_gram10_right : Option (Grid 12) := box21897_8_gram10_rightRows.map Grid.ofRows
private theorem box21897_8_gram10_right_eq : splitChild? row21897Orientation.signs box21897_8_gram10_run0 0 0 3 10 (-61216476581566) true = box21897_8_gram10_right := by decide +kernel

private def box21897_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_8_gram10_left.bind (run row21897Orientation.signs 2 0x71a4a132))).map Grid.toRows)
private def box21897_8_gram11_run0 : Option (Grid 12) := box21897_8_gram11_run0Rows.map Grid.ofRows
private theorem box21897_8_gram11_run0_eq : (box21897_8_gram10_left.bind (run row21897Orientation.signs 2 0x71a4a132)) = box21897_8_gram11_run0 := by decide +kernel

private theorem box21897_8_gram11_run : box21897_8_gram10_left.bind (run row21897Orientation.signs 2 0x71a4a132) = box21897_8_gram11_run0 :=
  box21897_8_gram11_run0_eq

private def box21897_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_8_gram11_run0 0 0 1 10 (156315337407323) false).map Grid.toRows)
private def box21897_8_gram11_left : Option (Grid 12) := box21897_8_gram11_leftRows.map Grid.ofRows
private theorem box21897_8_gram11_left_eq : splitChild? row21897Orientation.signs box21897_8_gram11_run0 0 0 1 10 (156315337407323) false = box21897_8_gram11_left := by decide +kernel

private def box21897_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_8_gram11_run0 0 0 1 10 (156315337407323) true).map Grid.toRows)
private def box21897_8_gram11_right : Option (Grid 12) := box21897_8_gram11_rightRows.map Grid.ofRows
private theorem box21897_8_gram11_right_eq : splitChild? row21897Orientation.signs box21897_8_gram11_run0 0 0 1 10 (156315337407323) true = box21897_8_gram11_right := by decide +kernel

private def box21897_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_8_gram11_left.bind (run row21897Orientation.signs 32 0xb493b34194b0b4909460436063b9b396b096b4a5b3a5904360436072763240515341543194b0b69094604360b64063b9b3a570a4b094637260727642a0b17051405150319460b640b09453714351b0514051503142a09460b4a5738570a4b05254b15371a751b251a05140515031b1a5738571a4753254a143a15371))).map Grid.toRows)
private def box21897_8_gram12_run0 : Option (Grid 12) := box21897_8_gram12_run0Rows.map Grid.ofRows
private theorem box21897_8_gram12_run0_eq : (box21897_8_gram11_left.bind (run row21897Orientation.signs 32 0xb493b34194b0b4909460436063b9b396b096b4a5b3a5904360436072763240515341543194b0b69094604360b64063b9b3a570a4b094637260727642a0b17051405150319460b640b09453714351b0514051503142a09460b4a5738570a4b05254b15371a751b251a05140515031b1a5738571a4753254a143a15371)) = box21897_8_gram12_run0 := by decide +kernel

private def box21897_8_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_8_gram12_run0.bind (run row21897Orientation.signs 30 0xb493b34194b0b4909460436063b9b396b096b4a5b3a5904360436072763240515341543194b0b69094604360b64063b9b3a570a4b094637260727642))).map Grid.toRows)
private def box21897_8_gram12_run32 : Option (Grid 12) := box21897_8_gram12_run32Rows.map Grid.ofRows
private theorem box21897_8_gram12_run32_eq : (box21897_8_gram12_run0.bind (run row21897Orientation.signs 30 0xb493b34194b0b4909460436063b9b396b096b4a5b3a5904360436072763240515341543194b0b69094604360b64063b9b3a570a4b094637260727642)) = box21897_8_gram12_run32 := by decide +kernel

private theorem box21897_8_gram12_run : box21897_8_gram11_left.bind (run row21897Orientation.signs 62 0xb493b34194b0b4909460436063b9b396b096b4a5b3a5904360436072763240515341543194b0b69094604360b64063b9b3a570a4b094637260727642a0b17051405150319460b640b09453714351b0514051503142a09460b4a5738570a4b05254b15371a751b251a05140515031b1a5738571a4753254a143a15371) = box21897_8_gram12_run32 :=
  run_from_eq row21897Orientation.signs 32 30 0xb493b34194b0b4909460436063b9b396b096b4a5b3a5904360436072763240515341543194b0b69094604360b64063b9b3a570a4b094637260727642a0b17051405150319460b640b09453714351b0514051503142a09460b4a5738570a4b05254b15371a751b251a05140515031b1a5738571a4753254a143a15371 box21897_8_gram12_run0_eq (box21897_8_gram12_run32_eq)

def box21897_8_gram12 : Tree 12 := .close 62 0xb493b34194b0b4909460436063b9b396b096b4a5b3a5904360436072763240515341543194b0b69094604360b64063b9b3a570a4b094637260727642a0b17051405150319460b640b09453714351b0514051503142a09460b4a5738570a4b05254b15371a751b251a05140515031b1a5738571a4753254a143a15371
private theorem box21897_8_gram12_checked : box21897_8_gram12.checkToFrom row21897Orientation.signs (fun _ => false) box21897_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box21897_8_gram12_run (by decide +kernel)

private def box21897_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_8_gram11_right.bind (run row21897Orientation.signs 1 0xa031))).map Grid.toRows)
private def box21897_8_gram13_run0 : Option (Grid 12) := box21897_8_gram13_run0Rows.map Grid.ofRows
private theorem box21897_8_gram13_run0_eq : (box21897_8_gram11_right.bind (run row21897Orientation.signs 1 0xa031)) = box21897_8_gram13_run0 := by decide +kernel

private theorem box21897_8_gram13_run : box21897_8_gram11_right.bind (run row21897Orientation.signs 1 0xa031) = box21897_8_gram13_run0 :=
  box21897_8_gram13_run0_eq

def box21897_8_gram13 : Tree 12 := .close 1 0xa031
private theorem box21897_8_gram13_checked : box21897_8_gram13.checkToFrom row21897Orientation.signs (fun _ => false) box21897_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box21897_8_gram13_run (by decide +kernel)

def box21897_8_gram11 : Tree 12 := .split 2 0x71a4a132 1 10 (156315337407323) box21897_8_gram12 box21897_8_gram13
private theorem box21897_8_gram11_checked : box21897_8_gram11.checkToFrom row21897Orientation.signs (fun _ => false) box21897_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box21897_8_gram11_run box21897_8_gram11_left_eq box21897_8_gram11_right_eq box21897_8_gram12_checked box21897_8_gram13_checked

private def box21897_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_8_gram10_right.bind (run row21897Orientation.signs 2 0xb031b3a5))).map Grid.toRows)
private def box21897_8_gram14_run0 : Option (Grid 12) := box21897_8_gram14_run0Rows.map Grid.ofRows
private theorem box21897_8_gram14_run0_eq : (box21897_8_gram10_right.bind (run row21897Orientation.signs 2 0xb031b3a5)) = box21897_8_gram14_run0 := by decide +kernel

private theorem box21897_8_gram14_run : box21897_8_gram10_right.bind (run row21897Orientation.signs 2 0xb031b3a5) = box21897_8_gram14_run0 :=
  box21897_8_gram14_run0_eq

private def box21897_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_8_gram14_run0 0 0 1 10 (168239413224878) false).map Grid.toRows)
private def box21897_8_gram14_left : Option (Grid 12) := box21897_8_gram14_leftRows.map Grid.ofRows
private theorem box21897_8_gram14_left_eq : splitChild? row21897Orientation.signs box21897_8_gram14_run0 0 0 1 10 (168239413224878) false = box21897_8_gram14_left := by decide +kernel

private def box21897_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_8_gram14_run0 0 0 1 10 (168239413224878) true).map Grid.toRows)
private def box21897_8_gram14_right : Option (Grid 12) := box21897_8_gram14_rightRows.map Grid.ofRows
private theorem box21897_8_gram14_right_eq : splitChild? row21897Orientation.signs box21897_8_gram14_run0 0 0 1 10 (168239413224878) true = box21897_8_gram14_right := by decide +kernel

private def box21897_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_8_gram14_left.bind (run row21897Orientation.signs 32 0xa096a9b5a67495a390a3a963a063a95363726072a732a7517051503132a095baa3b963b9a9b5b3a571a470a4a674b6a395a3a063a25363726072a732753232a0a96095baa3b963b9b3a9b3a570a4a674a9b3a063637260725371a75170515031a960b640a3b963b9b3a9b3a5738571a470a4a674a9b3a06376536372b0527642a732753265325371a751b25142a0b6403210a3b963b9b3a9b3a5a9b365a32153b0515031b64021303210a3b9b3a9b3a5738571a4a9b32153b052a7325371b251b0514051503121303210a3b9b3a9b3a57385215354b15371a960b1a571a454a1a051))).map Grid.toRows)
private def box21897_8_gram15_run0 : Option (Grid 12) := box21897_8_gram15_run0Rows.map Grid.ofRows
private theorem box21897_8_gram15_run0_eq : (box21897_8_gram14_left.bind (run row21897Orientation.signs 32 0xa096a9b5a67495a390a3a963a063a95363726072a732a7517051503132a095baa3b963b9a9b5b3a571a470a4a674b6a395a3a063a25363726072a732753232a0a96095baa3b963b9b3a9b3a570a4a674a9b3a063637260725371a75170515031a960b640a3b963b9b3a9b3a5738571a470a4a674a9b3a06376536372b0527642a732753265325371a751b25142a0b6403210a3b963b9b3a9b3a5a9b365a32153b0515031b64021303210a3b9b3a9b3a5738571a4a9b32153b052a7325371b251b0514051503121303210a3b9b3a9b3a57385215354b15371a960b1a571a454a1a051)) = box21897_8_gram15_run0 := by decide +kernel

private def box21897_8_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_8_gram15_run0.bind (run row21897Orientation.signs 32 0xa096a9b5a67495a390a3a963a063a95363726072a732a7517051503132a095baa3b963b9a9b5b3a571a470a4a674b6a395a3a063a25363726072a732753232a0a96095baa3b963b9b3a9b3a570a4a674a9b3a063637260725371a75170515031a960b640a3b963b9b3a9b3a5738571a470a4a674a9b3a06376536372b0527642a732753265325371a751b25142a0b6403210a3b963b9b3a9b3a5a9b365a32153b051))).map Grid.toRows)
private def box21897_8_gram15_run32 : Option (Grid 12) := box21897_8_gram15_run32Rows.map Grid.ofRows
private theorem box21897_8_gram15_run32_eq : (box21897_8_gram15_run0.bind (run row21897Orientation.signs 32 0xa096a9b5a67495a390a3a963a063a95363726072a732a7517051503132a095baa3b963b9a9b5b3a571a470a4a674b6a395a3a063a25363726072a732753232a0a96095baa3b963b9b3a9b3a570a4a674a9b3a063637260725371a75170515031a960b640a3b963b9b3a9b3a5738571a470a4a674a9b3a06376536372b0527642a732753265325371a751b25142a0b6403210a3b963b9b3a9b3a5a9b365a32153b051)) = box21897_8_gram15_run32 := by decide +kernel

private def box21897_8_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_8_gram15_run32.bind (run row21897Orientation.signs 32 0xa096a9b5a67495a390a3a963a063a95363726072a732a7517051503132a095baa3b963b9a9b5b3a571a470a4a674b6a395a3a063a25363726072a732753232a0a96095baa3b963b9b3a9b3a570a4a674a9b3a063637260725371a75170515031a960))).map Grid.toRows)
private def box21897_8_gram15_run64 : Option (Grid 12) := box21897_8_gram15_run64Rows.map Grid.ofRows
private theorem box21897_8_gram15_run64_eq : (box21897_8_gram15_run32.bind (run row21897Orientation.signs 32 0xa096a9b5a67495a390a3a963a063a95363726072a732a7517051503132a095baa3b963b9a9b5b3a571a470a4a674b6a395a3a063a25363726072a732753232a0a96095baa3b963b9b3a9b3a570a4a674a9b3a063637260725371a75170515031a960)) = box21897_8_gram15_run64 := by decide +kernel

private def box21897_8_gram15_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_8_gram15_run64.bind (run row21897Orientation.signs 17 0xa096a9b5a67495a390a3a963a063a95363726072a732a7517051503132a095baa3b9))).map Grid.toRows)
private def box21897_8_gram15_run96 : Option (Grid 12) := box21897_8_gram15_run96Rows.map Grid.ofRows
private theorem box21897_8_gram15_run96_eq : (box21897_8_gram15_run64.bind (run row21897Orientation.signs 17 0xa096a9b5a67495a390a3a963a063a95363726072a732a7517051503132a095baa3b9)) = box21897_8_gram15_run96 := by decide +kernel

private theorem box21897_8_gram15_run : box21897_8_gram14_left.bind (run row21897Orientation.signs 113 0xa096a9b5a67495a390a3a963a063a95363726072a732a7517051503132a095baa3b963b9a9b5b3a571a470a4a674b6a395a3a063a25363726072a732753232a0a96095baa3b963b9b3a9b3a570a4a674a9b3a063637260725371a75170515031a960b640a3b963b9b3a9b3a5738571a470a4a674a9b3a06376536372b0527642a732753265325371a751b25142a0b6403210a3b963b9b3a9b3a5a9b365a32153b0515031b64021303210a3b9b3a9b3a5738571a4a9b32153b052a7325371b251b0514051503121303210a3b9b3a9b3a57385215354b15371a960b1a571a454a1a051) = box21897_8_gram15_run96 :=
  run_from_eq row21897Orientation.signs 32 81 0xa096a9b5a67495a390a3a963a063a95363726072a732a7517051503132a095baa3b963b9a9b5b3a571a470a4a674b6a395a3a063a25363726072a732753232a0a96095baa3b963b9b3a9b3a570a4a674a9b3a063637260725371a75170515031a960b640a3b963b9b3a9b3a5738571a470a4a674a9b3a06376536372b0527642a732753265325371a751b25142a0b6403210a3b963b9b3a9b3a5a9b365a32153b0515031b64021303210a3b9b3a9b3a5738571a4a9b32153b052a7325371b251b0514051503121303210a3b9b3a9b3a57385215354b15371a960b1a571a454a1a051 box21897_8_gram15_run0_eq (run_from_eq row21897Orientation.signs 32 49 0xa096a9b5a67495a390a3a963a063a95363726072a732a7517051503132a095baa3b963b9a9b5b3a571a470a4a674b6a395a3a063a25363726072a732753232a0a96095baa3b963b9b3a9b3a570a4a674a9b3a063637260725371a75170515031a960b640a3b963b9b3a9b3a5738571a470a4a674a9b3a06376536372b0527642a732753265325371a751b25142a0b6403210a3b963b9b3a9b3a5a9b365a32153b051 box21897_8_gram15_run32_eq (run_from_eq row21897Orientation.signs 32 17 0xa096a9b5a67495a390a3a963a063a95363726072a732a7517051503132a095baa3b963b9a9b5b3a571a470a4a674b6a395a3a063a25363726072a732753232a0a96095baa3b963b9b3a9b3a570a4a674a9b3a063637260725371a75170515031a960 box21897_8_gram15_run64_eq (box21897_8_gram15_run96_eq)))

def box21897_8_gram15 : Tree 12 := .close 113 0xa096a9b5a67495a390a3a963a063a95363726072a732a7517051503132a095baa3b963b9a9b5b3a571a470a4a674b6a395a3a063a25363726072a732753232a0a96095baa3b963b9b3a9b3a570a4a674a9b3a063637260725371a75170515031a960b640a3b963b9b3a9b3a5738571a470a4a674a9b3a06376536372b0527642a732753265325371a751b25142a0b6403210a3b963b9b3a9b3a5a9b365a32153b0515031b64021303210a3b9b3a9b3a5738571a4a9b32153b052a7325371b251b0514051503121303210a3b9b3a9b3a57385215354b15371a960b1a571a454a1a051
private theorem box21897_8_gram15_checked : box21897_8_gram15.checkToFrom row21897Orientation.signs (fun _ => false) box21897_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box21897_8_gram15_run (by decide +kernel)

private def box21897_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_8_gram14_right.bind (run row21897Orientation.signs 32 0x436063b9b6a5b3a565a3653240b153714361a3514351321063b9b096b6a5b3a5b1a5a1857365b065716465a3b693615321537532653254a15371a351503161302130321085ba63b9b3a5a185736571b4b67465a3215376326532b8a15371b0516531613085ba63b9b7a8b1a57385a18571b4b6746372b8a185bab7a8b3a581a376a2b8a1a781a351))).map Grid.toRows)
private def box21897_8_gram16_run0 : Option (Grid 12) := box21897_8_gram16_run0Rows.map Grid.ofRows
private theorem box21897_8_gram16_run0_eq : (box21897_8_gram14_right.bind (run row21897Orientation.signs 32 0x436063b9b6a5b3a565a3653240b153714361a3514351321063b9b096b6a5b3a5b1a5a1857365b065716465a3b693615321537532653254a15371a351503161302130321085ba63b9b3a5a185736571b4b67465a3215376326532b8a15371b0516531613085ba63b9b7a8b1a57385a18571b4b6746372b8a185bab7a8b3a581a376a2b8a1a781a351)) = box21897_8_gram16_run0 := by decide +kernel

private def box21897_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_8_gram16_run0.bind (run row21897Orientation.signs 32 0x436063b9b6a5b3a565a3653240b153714361a3514351321063b9b096b6a5b3a5b1a5a1857365b065716465a3b693615321537532653254a15371a351503161302130321085ba63b9))).map Grid.toRows)
private def box21897_8_gram16_run32 : Option (Grid 12) := box21897_8_gram16_run32Rows.map Grid.ofRows
private theorem box21897_8_gram16_run32_eq : (box21897_8_gram16_run0.bind (run row21897Orientation.signs 32 0x436063b9b6a5b3a565a3653240b153714361a3514351321063b9b096b6a5b3a5b1a5a1857365b065716465a3b693615321537532653254a15371a351503161302130321085ba63b9)) = box21897_8_gram16_run32 := by decide +kernel

private def box21897_8_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_8_gram16_run32.bind (run row21897Orientation.signs 4 0x436063b9b6a5b3a5))).map Grid.toRows)
private def box21897_8_gram16_run64 : Option (Grid 12) := box21897_8_gram16_run64Rows.map Grid.ofRows
private theorem box21897_8_gram16_run64_eq : (box21897_8_gram16_run32.bind (run row21897Orientation.signs 4 0x436063b9b6a5b3a5)) = box21897_8_gram16_run64 := by decide +kernel

private theorem box21897_8_gram16_run : box21897_8_gram14_right.bind (run row21897Orientation.signs 68 0x436063b9b6a5b3a565a3653240b153714361a3514351321063b9b096b6a5b3a5b1a5a1857365b065716465a3b693615321537532653254a15371a351503161302130321085ba63b9b3a5a185736571b4b67465a3215376326532b8a15371b0516531613085ba63b9b7a8b1a57385a18571b4b6746372b8a185bab7a8b3a581a376a2b8a1a781a351) = box21897_8_gram16_run64 :=
  run_from_eq row21897Orientation.signs 32 36 0x436063b9b6a5b3a565a3653240b153714361a3514351321063b9b096b6a5b3a5b1a5a1857365b065716465a3b693615321537532653254a15371a351503161302130321085ba63b9b3a5a185736571b4b67465a3215376326532b8a15371b0516531613085ba63b9b7a8b1a57385a18571b4b6746372b8a185bab7a8b3a581a376a2b8a1a781a351 box21897_8_gram16_run0_eq (run_from_eq row21897Orientation.signs 32 4 0x436063b9b6a5b3a565a3653240b153714361a3514351321063b9b096b6a5b3a5b1a5a1857365b065716465a3b693615321537532653254a15371a351503161302130321085ba63b9 box21897_8_gram16_run32_eq (box21897_8_gram16_run64_eq))

def box21897_8_gram16 : Tree 12 := .close 68 0x436063b9b6a5b3a565a3653240b153714361a3514351321063b9b096b6a5b3a5b1a5a1857365b065716465a3b693615321537532653254a15371a351503161302130321085ba63b9b3a5a185736571b4b67465a3215376326532b8a15371b0516531613085ba63b9b7a8b1a57385a18571b4b6746372b8a185bab7a8b3a581a376a2b8a1a781a351
private theorem box21897_8_gram16_checked : box21897_8_gram16.checkToFrom row21897Orientation.signs (fun _ => false) box21897_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box21897_8_gram16_run (by decide +kernel)

def box21897_8_gram14 : Tree 12 := .split 2 0xb031b3a5 1 10 (168239413224878) box21897_8_gram15 box21897_8_gram16
private theorem box21897_8_gram14_checked : box21897_8_gram14.checkToFrom row21897Orientation.signs (fun _ => false) box21897_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box21897_8_gram14_run box21897_8_gram14_left_eq box21897_8_gram14_right_eq box21897_8_gram15_checked box21897_8_gram16_checked

def box21897_8_gram10 : Tree 12 := .split 1 0xa781 3 10 (-61216476581566) box21897_8_gram11 box21897_8_gram14
private theorem box21897_8_gram10_checked : box21897_8_gram10.checkToFrom row21897Orientation.signs (fun _ => false) box21897_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box21897_8_gram10_run box21897_8_gram10_left_eq box21897_8_gram10_right_eq box21897_8_gram11_checked box21897_8_gram14_checked

def box21897_8_gram6 : Tree 12 := .split 14 0x21303210215321303210215321303210215321303210215321303210 1 10 (129366020148848) box21897_8_gram7 box21897_8_gram10
private theorem box21897_8_gram6_checked : box21897_8_gram6.checkToFrom row21897Orientation.signs (fun _ => false) box21897_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box21897_8_gram6_run box21897_8_gram6_left_eq box21897_8_gram6_right_eq box21897_8_gram7_checked box21897_8_gram10_checked

def box21897_8_gram0 : Tree 12 := .split 15 0x215353715031321073852153537173855021213032102153735121303210 3 10 (-100201918765039) box21897_8_gram1 box21897_8_gram6
private theorem box21897_8_gram0_checked : box21897_8_gram0.checkToFrom row21897Orientation.signs (fun _ => false) box21897_8_start = true :=
  Tree.checkToFrom_split_eq box21897_8_gram0_run box21897_8_gram0_left_eq box21897_8_gram0_right_eq box21897_8_gram1_checked box21897_8_gram6_checked

def box21897_8 : CoherenceTree 12 := .box box21897_8_gram0

theorem box21897_8_checked : box21897_8.withAngles row21897Pattern row21897Orientation.signs row21897Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21897Pattern) (s := row21897Orientation.signs) (cuts := row21897Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box21897_8_gram0)
    box21897_8_start_eq box21897_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
