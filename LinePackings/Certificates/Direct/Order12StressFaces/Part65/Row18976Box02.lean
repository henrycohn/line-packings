module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18976 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18976_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18976Pattern row18976Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box18976_2_start : Option (Grid 12) := box18976_2_startRows.map Grid.ofRows
private theorem box18976_2_start_eq : (some (angleStart row18976Pattern row18976Cuts (204526754952379, 204896190859312))) = box18976_2_start := by decide +kernel

private def box18976_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_2_start.bind (run row18976Orientation.signs 13 0x2130321021536152653221303210215321303210615321303210))).map Grid.toRows)
private def box18976_2_gram0_run0 : Option (Grid 12) := box18976_2_gram0_run0Rows.map Grid.ofRows
private theorem box18976_2_gram0_run0_eq : (box18976_2_start.bind (run row18976Orientation.signs 13 0x2130321021536152653221303210215321303210615321303210)) = box18976_2_gram0_run0 := by decide +kernel

private theorem box18976_2_gram0_run : box18976_2_start.bind (run row18976Orientation.signs 13 0x2130321021536152653221303210215321303210615321303210) = box18976_2_gram0_run0 :=
  box18976_2_gram0_run0_eq

private def box18976_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_2_gram0_run0 0 0 4 5 (112690954108126) false).map Grid.toRows)
private def box18976_2_gram0_left : Option (Grid 12) := box18976_2_gram0_leftRows.map Grid.ofRows
private theorem box18976_2_gram0_left_eq : splitChild? row18976Orientation.signs box18976_2_gram0_run0 0 0 4 5 (112690954108126) false = box18976_2_gram0_left := by decide +kernel

private def box18976_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_2_gram0_run0 0 0 4 5 (112690954108126) true).map Grid.toRows)
private def box18976_2_gram0_right : Option (Grid 12) := box18976_2_gram0_rightRows.map Grid.ofRows
private theorem box18976_2_gram0_right_eq : splitChild? row18976Orientation.signs box18976_2_gram0_run0 0 0 4 5 (112690954108126) true = box18976_2_gram0_right := by decide +kernel

private def box18976_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_2_gram0_left.bind (run row18976Orientation.signs 24 0x436564312130321061848163215365326132643121303210436561848163215361322130321064532153653221303210))).map Grid.toRows)
private def box18976_2_gram1_run0 : Option (Grid 12) := box18976_2_gram1_run0Rows.map Grid.ofRows
private theorem box18976_2_gram1_run0_eq : (box18976_2_gram0_left.bind (run row18976Orientation.signs 24 0x436564312130321061848163215365326132643121303210436561848163215361322130321064532153653221303210)) = box18976_2_gram1_run0 := by decide +kernel

private theorem box18976_2_gram1_run : box18976_2_gram0_left.bind (run row18976Orientation.signs 24 0x436564312130321061848163215365326132643121303210436561848163215361322130321064532153653221303210) = box18976_2_gram1_run0 :=
  box18976_2_gram1_run0_eq

private def box18976_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_2_gram1_run0 0 0 3 4 (152216227926510) false).map Grid.toRows)
private def box18976_2_gram1_left : Option (Grid 12) := box18976_2_gram1_leftRows.map Grid.ofRows
private theorem box18976_2_gram1_left_eq : splitChild? row18976Orientation.signs box18976_2_gram1_run0 0 0 3 4 (152216227926510) false = box18976_2_gram1_left := by decide +kernel

private def box18976_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_2_gram1_run0 0 0 3 4 (152216227926510) true).map Grid.toRows)
private def box18976_2_gram1_right : Option (Grid 12) := box18976_2_gram1_rightRows.map Grid.ofRows
private theorem box18976_2_gram1_right_eq : splitChild? row18976Orientation.signs box18976_2_gram1_run0 0 0 3 4 (152216227926510) true = box18976_2_gram1_right := by decide +kernel

private def box18976_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_2_gram1_left.bind (run row18976Orientation.signs 32 0x42314260213032104365608453646354546342632163654365326032534164314031213032104286436582656184635485635463645321538143653253415431))).map Grid.toRows)
private def box18976_2_gram2_run0 : Option (Grid 12) := box18976_2_gram2_run0Rows.map Grid.ofRows
private theorem box18976_2_gram2_run0_eq : (box18976_2_gram1_left.bind (run row18976Orientation.signs 32 0x42314260213032104365608453646354546342632163654365326032534164314031213032104286436582656184635485635463645321538143653253415431)) = box18976_2_gram2_run0 := by decide +kernel

private theorem box18976_2_gram2_run : box18976_2_gram1_left.bind (run row18976Orientation.signs 32 0x42314260213032104365608453646354546342632163654365326032534164314031213032104286436582656184635485635463645321538143653253415431) = box18976_2_gram2_run0 :=
  box18976_2_gram2_run0_eq

def box18976_2_gram2 : Tree 12 := .close 32 0x42314260213032104365608453646354546342632163654365326032534164314031213032104286436582656184635485635463645321538143653253415431
private theorem box18976_2_gram2_checked : box18976_2_gram2.checkToFrom row18976Orientation.signs (fun _ => false) box18976_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box18976_2_gram2_run (by decide +kernel)

private def box18976_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_2_gram1_right.bind (run row18976Orientation.signs 17 0x21602130321061848163216361326032603163212130321061842163643161848143))).map Grid.toRows)
private def box18976_2_gram3_run0 : Option (Grid 12) := box18976_2_gram3_run0Rows.map Grid.ofRows
private theorem box18976_2_gram3_run0_eq : (box18976_2_gram1_right.bind (run row18976Orientation.signs 17 0x21602130321061848163216361326032603163212130321061842163643161848143)) = box18976_2_gram3_run0 := by decide +kernel

private theorem box18976_2_gram3_run : box18976_2_gram1_right.bind (run row18976Orientation.signs 17 0x21602130321061848163216361326032603163212130321061842163643161848143) = box18976_2_gram3_run0 :=
  box18976_2_gram3_run0_eq

def box18976_2_gram3 : Tree 12 := .close 17 0x21602130321061848163216361326032603163212130321061842163643161848143
private theorem box18976_2_gram3_checked : box18976_2_gram3.checkToFrom row18976Orientation.signs (fun _ => false) box18976_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box18976_2_gram3_run (by decide +kernel)

def box18976_2_gram1 : Tree 12 := .split 24 0x436564312130321061848163215365326132643121303210436561848163215361322130321064532153653221303210 3 4 (152216227926510) box18976_2_gram2 box18976_2_gram3
private theorem box18976_2_gram1_checked : box18976_2_gram1.checkToFrom row18976Orientation.signs (fun _ => false) box18976_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box18976_2_gram1_run box18976_2_gram1_left_eq box18976_2_gram1_right_eq box18976_2_gram2_checked box18976_2_gram3_checked

private def box18976_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_2_gram0_right.bind (run row18976Orientation.signs 25 0xb052653221303210b25481632153b3526132603242b1502121303210b2544253215342312130321043852153213042103210))).map Grid.toRows)
private def box18976_2_gram4_run0 : Option (Grid 12) := box18976_2_gram4_run0Rows.map Grid.ofRows
private theorem box18976_2_gram4_run0_eq : (box18976_2_gram0_right.bind (run row18976Orientation.signs 25 0xb052653221303210b25481632153b3526132603242b1502121303210b2544253215342312130321043852153213042103210)) = box18976_2_gram4_run0 := by decide +kernel

private theorem box18976_2_gram4_run : box18976_2_gram0_right.bind (run row18976Orientation.signs 25 0xb052653221303210b25481632153b3526132603242b1502121303210b2544253215342312130321043852153213042103210) = box18976_2_gram4_run0 :=
  box18976_2_gram4_run0_eq

private def box18976_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_2_gram4_run0 0 0 3 4 (132399174142524) false).map Grid.toRows)
private def box18976_2_gram4_left : Option (Grid 12) := box18976_2_gram4_leftRows.map Grid.ofRows
private theorem box18976_2_gram4_left_eq : splitChild? row18976Orientation.signs box18976_2_gram4_run0 0 0 3 4 (132399174142524) false = box18976_2_gram4_left := by decide +kernel

private def box18976_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_2_gram4_run0 0 0 3 4 (132399174142524) true).map Grid.toRows)
private def box18976_2_gram4_right : Option (Grid 12) := box18976_2_gram4_rightRows.map Grid.ofRows
private theorem box18976_2_gram4_right_eq : splitChild? row18976Orientation.signs box18976_2_gram4_run0 0 0 3 4 (132399174142524) true = box18976_2_gram4_right := by decide +kernel

private def box18976_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_2_gram4_left.bind (run row18976Orientation.signs 3 0x8143b043b341))).map Grid.toRows)
private def box18976_2_gram5_run0 : Option (Grid 12) := box18976_2_gram5_run0Rows.map Grid.ofRows
private theorem box18976_2_gram5_run0_eq : (box18976_2_gram4_left.bind (run row18976Orientation.signs 3 0x8143b043b341)) = box18976_2_gram5_run0 := by decide +kernel

private theorem box18976_2_gram5_run : box18976_2_gram4_left.bind (run row18976Orientation.signs 3 0x8143b043b341) = box18976_2_gram5_run0 :=
  box18976_2_gram5_run0_eq

private def box18976_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_2_gram5_run0 0 0 4 5 (155481897129210) false).map Grid.toRows)
private def box18976_2_gram5_left : Option (Grid 12) := box18976_2_gram5_leftRows.map Grid.ofRows
private theorem box18976_2_gram5_left_eq : splitChild? row18976Orientation.signs box18976_2_gram5_run0 0 0 4 5 (155481897129210) false = box18976_2_gram5_left := by decide +kernel

private def box18976_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_2_gram5_run0 0 0 4 5 (155481897129210) true).map Grid.toRows)
private def box18976_2_gram5_right : Option (Grid 12) := box18976_2_gram5_rightRows.map Grid.ofRows
private theorem box18976_2_gram5_right_eq : splitChild? row18976Orientation.signs box18976_2_gram5_run0 0 0 4 5 (155481897129210) true = box18976_2_gram5_right := by decide +kernel

private def box18976_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_2_gram5_left.bind (run row18976Orientation.signs 32 0x64a9a632a43264803210a3b7608442632163b342603242b164514051ba215021b240213032106184426321636453a1526532613240515021213032102163618464534253))).map Grid.toRows)
private def box18976_2_gram6_run0 : Option (Grid 12) := box18976_2_gram6_run0Rows.map Grid.ofRows
private theorem box18976_2_gram6_run0_eq : (box18976_2_gram5_left.bind (run row18976Orientation.signs 32 0x64a9a632a43264803210a3b7608442632163b342603242b164514051ba215021b240213032106184426321636453a1526532613240515021213032102163618464534253)) = box18976_2_gram6_run0 := by decide +kernel

private def box18976_2_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_2_gram6_run0.bind (run row18976Orientation.signs 2 0x64a9a632))).map Grid.toRows)
private def box18976_2_gram6_run32 : Option (Grid 12) := box18976_2_gram6_run32Rows.map Grid.ofRows
private theorem box18976_2_gram6_run32_eq : (box18976_2_gram6_run0.bind (run row18976Orientation.signs 2 0x64a9a632)) = box18976_2_gram6_run32 := by decide +kernel

private theorem box18976_2_gram6_run : box18976_2_gram5_left.bind (run row18976Orientation.signs 34 0x64a9a632a43264803210a3b7608442632163b342603242b164514051ba215021b240213032106184426321636453a1526532613240515021213032102163618464534253) = box18976_2_gram6_run32 :=
  run_from_eq row18976Orientation.signs 32 2 0x64a9a632a43264803210a3b7608442632163b342603242b164514051ba215021b240213032106184426321636453a1526532613240515021213032102163618464534253 box18976_2_gram6_run0_eq (box18976_2_gram6_run32_eq)

def box18976_2_gram6 : Tree 12 := .close 34 0x64a9a632a43264803210a3b7608442632163b342603242b164514051ba215021b240213032106184426321636453a1526532613240515021213032102163618464534253
private theorem box18976_2_gram6_checked : box18976_2_gram6.checkToFrom row18976Orientation.signs (fun _ => false) box18976_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box18976_2_gram6_run (by decide +kernel)

private def box18976_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_2_gram5_right.bind (run row18976Orientation.signs 13 0x543232515341423143212130321042b5438521b4b25454834253))).map Grid.toRows)
private def box18976_2_gram7_run0 : Option (Grid 12) := box18976_2_gram7_run0Rows.map Grid.ofRows
private theorem box18976_2_gram7_run0_eq : (box18976_2_gram5_right.bind (run row18976Orientation.signs 13 0x543232515341423143212130321042b5438521b4b25454834253)) = box18976_2_gram7_run0 := by decide +kernel

private theorem box18976_2_gram7_run : box18976_2_gram5_right.bind (run row18976Orientation.signs 13 0x543232515341423143212130321042b5438521b4b25454834253) = box18976_2_gram7_run0 :=
  box18976_2_gram7_run0_eq

def box18976_2_gram7 : Tree 12 := .close 13 0x543232515341423143212130321042b5438521b4b25454834253
private theorem box18976_2_gram7_checked : box18976_2_gram7.checkToFrom row18976Orientation.signs (fun _ => false) box18976_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box18976_2_gram7_run (by decide +kernel)

def box18976_2_gram5 : Tree 12 := .split 3 0x8143b043b341 4 5 (155481897129210) box18976_2_gram6 box18976_2_gram7
private theorem box18976_2_gram5_checked : box18976_2_gram5.checkToFrom row18976Orientation.signs (fun _ => false) box18976_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box18976_2_gram5_run box18976_2_gram5_left_eq box18976_2_gram5_right_eq box18976_2_gram6_checked box18976_2_gram7_checked

private def box18976_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_2_gram4_right.bind (run row18976Orientation.signs 24 0x406260426032405142315031502164802130642043103210608442532153543240515341643161845432643142314031))).map Grid.toRows)
private def box18976_2_gram8_run0 : Option (Grid 12) := box18976_2_gram8_run0Rows.map Grid.ofRows
private theorem box18976_2_gram8_run0_eq : (box18976_2_gram4_right.bind (run row18976Orientation.signs 24 0x406260426032405142315031502164802130642043103210608442532153543240515341643161845432643142314031)) = box18976_2_gram8_run0 := by decide +kernel

private theorem box18976_2_gram8_run : box18976_2_gram4_right.bind (run row18976Orientation.signs 24 0x406260426032405142315031502164802130642043103210608442532153543240515341643161845432643142314031) = box18976_2_gram8_run0 :=
  box18976_2_gram8_run0_eq

def box18976_2_gram8 : Tree 12 := .close 24 0x406260426032405142315031502164802130642043103210608442532153543240515341643161845432643142314031
private theorem box18976_2_gram8_checked : box18976_2_gram8.checkToFrom row18976Orientation.signs (fun _ => false) box18976_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box18976_2_gram8_run (by decide +kernel)

def box18976_2_gram4 : Tree 12 := .split 25 0xb052653221303210b25481632153b3526132603242b1502121303210b2544253215342312130321043852153213042103210 3 4 (132399174142524) box18976_2_gram5 box18976_2_gram8
private theorem box18976_2_gram4_checked : box18976_2_gram4.checkToFrom row18976Orientation.signs (fun _ => false) box18976_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box18976_2_gram4_run box18976_2_gram4_left_eq box18976_2_gram4_right_eq box18976_2_gram5_checked box18976_2_gram8_checked

def box18976_2_gram0 : Tree 12 := .split 13 0x2130321021536152653221303210215321303210615321303210 4 5 (112690954108126) box18976_2_gram1 box18976_2_gram4
private theorem box18976_2_gram0_checked : box18976_2_gram0.checkToFrom row18976Orientation.signs (fun _ => false) box18976_2_start = true :=
  Tree.checkToFrom_split_eq box18976_2_gram0_run box18976_2_gram0_left_eq box18976_2_gram0_right_eq box18976_2_gram1_checked box18976_2_gram4_checked

def box18976_2 : CoherenceTree 12 := .box box18976_2_gram0

theorem box18976_2_checked : box18976_2.withAngles row18976Pattern row18976Orientation.signs row18976Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18976Pattern) (s := row18976Orientation.signs) (cuts := row18976Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box18976_2_gram0)
    box18976_2_start_eq box18976_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
