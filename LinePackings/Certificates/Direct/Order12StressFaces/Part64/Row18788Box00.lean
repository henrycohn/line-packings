module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18788 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18788_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18788Pattern row18788Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box18788_0_start : Option (Grid 12) := box18788_0_startRows.map Grid.ofRows
private theorem box18788_0_start_eq : (some (angleStart row18788Pattern row18788Cuts (203787883138514, 204157319045446))) = box18788_0_start := by decide +kernel

private def box18788_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_0_start.bind (run row18788Orientation.signs 16 0x2130321021533210215361526532213032102153213032106153215321303210))).map Grid.toRows)
private def box18788_0_gram0_run0 : Option (Grid 12) := box18788_0_gram0_run0Rows.map Grid.ofRows
private theorem box18788_0_gram0_run0_eq : (box18788_0_start.bind (run row18788Orientation.signs 16 0x2130321021533210215361526532213032102153213032106153215321303210)) = box18788_0_gram0_run0 := by decide +kernel

private theorem box18788_0_gram0_run : box18788_0_start.bind (run row18788Orientation.signs 16 0x2130321021533210215361526532213032102153213032106153215321303210) = box18788_0_gram0_run0 :=
  box18788_0_gram0_run0_eq

private def box18788_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_0_gram0_run0 0 0 4 5 (111320701832466) false).map Grid.toRows)
private def box18788_0_gram0_left : Option (Grid 12) := box18788_0_gram0_leftRows.map Grid.ofRows
private theorem box18788_0_gram0_left_eq : splitChild? row18788Orientation.signs box18788_0_gram0_run0 0 0 4 5 (111320701832466) false = box18788_0_gram0_left := by decide +kernel

private def box18788_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_0_gram0_run0 0 0 4 5 (111320701832466) true).map Grid.toRows)
private def box18788_0_gram0_right : Option (Grid 12) := box18788_0_gram0_rightRows.map Grid.ofRows
private theorem box18788_0_gram0_right_eq : splitChild? row18788Orientation.signs box18788_0_gram0_run0 0 0 4 5 (111320701832466) true = box18788_0_gram0_right := by decide +kernel

private def box18788_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_0_gram0_left.bind (run row18788Orientation.signs 32 0x214021303210428621634062604260326431423160316321824021303210428643656184816321636532613264314231824021303210428643658265618485638163216365326132643142312130321061848163216361326431213032104286618481632163613264312130321061848163215361326431213032106184816321536132643121303210436581946184915481636453215365326132435121303210))).map Grid.toRows)
private def box18788_0_gram1_run0 : Option (Grid 12) := box18788_0_gram1_run0Rows.map Grid.ofRows
private theorem box18788_0_gram1_run0_eq : (box18788_0_gram0_left.bind (run row18788Orientation.signs 32 0x214021303210428621634062604260326431423160316321824021303210428643656184816321636532613264314231824021303210428643658265618485638163216365326132643142312130321061848163216361326431213032104286618481632163613264312130321061848163215361326431213032106184816321536132643121303210436581946184915481636453215365326132435121303210)) = box18788_0_gram1_run0 := by decide +kernel

private def box18788_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_0_gram1_run0.bind (run row18788Orientation.signs 32 0x2140213032104286216340626042603264314231603163218240213032104286436561848163216365326132643142318240213032104286436582656184856381632163653261326431423121303210618481632163613264312130321042866184))).map Grid.toRows)
private def box18788_0_gram1_run32 : Option (Grid 12) := box18788_0_gram1_run32Rows.map Grid.ofRows
private theorem box18788_0_gram1_run32_eq : (box18788_0_gram1_run0.bind (run row18788Orientation.signs 32 0x2140213032104286216340626042603264314231603163218240213032104286436561848163216365326132643142318240213032104286436582656184856381632163653261326431423121303210618481632163613264312130321042866184)) = box18788_0_gram1_run32 := by decide +kernel

private def box18788_0_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_0_gram1_run32.bind (run row18788Orientation.signs 17 0x21402130321042862163406260426032643142316031632182402130321042864365))).map Grid.toRows)
private def box18788_0_gram1_run64 : Option (Grid 12) := box18788_0_gram1_run64Rows.map Grid.ofRows
private theorem box18788_0_gram1_run64_eq : (box18788_0_gram1_run32.bind (run row18788Orientation.signs 17 0x21402130321042862163406260426032643142316031632182402130321042864365)) = box18788_0_gram1_run64 := by decide +kernel

private theorem box18788_0_gram1_run : box18788_0_gram0_left.bind (run row18788Orientation.signs 81 0x214021303210428621634062604260326431423160316321824021303210428643656184816321636532613264314231824021303210428643658265618485638163216365326132643142312130321061848163216361326431213032104286618481632163613264312130321061848163215361326431213032106184816321536132643121303210436581946184915481636453215365326132435121303210) = box18788_0_gram1_run64 :=
  run_from_eq row18788Orientation.signs 32 49 0x214021303210428621634062604260326431423160316321824021303210428643656184816321636532613264314231824021303210428643658265618485638163216365326132643142312130321061848163216361326431213032104286618481632163613264312130321061848163215361326431213032106184816321536132643121303210436581946184915481636453215365326132435121303210 box18788_0_gram1_run0_eq (run_from_eq row18788Orientation.signs 32 17 0x2140213032104286216340626042603264314231603163218240213032104286436561848163216365326132643142318240213032104286436582656184856381632163653261326431423121303210618481632163613264312130321042866184 box18788_0_gram1_run32_eq (box18788_0_gram1_run64_eq))

def box18788_0_gram1 : Tree 12 := .close 81 0x214021303210428621634062604260326431423160316321824021303210428643656184816321636532613264314231824021303210428643658265618485638163216365326132643142312130321061848163216361326431213032104286618481632163613264312130321061848163215361326431213032106184816321536132643121303210436581946184915481636453215365326132435121303210
private theorem box18788_0_gram1_checked : box18788_0_gram1.checkToFrom row18788Orientation.signs (fun _ => false) box18788_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box18788_0_gram1_run (by decide +kernel)

private def box18788_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_0_gram0_right.bind (run row18788Orientation.signs 24 0xa25442a1a25442a1a25442a18265a2548163213032104253215365326132423150212130321043852153213042103210))).map Grid.toRows)
private def box18788_0_gram2_run0 : Option (Grid 12) := box18788_0_gram2_run0Rows.map Grid.ofRows
private theorem box18788_0_gram2_run0_eq : (box18788_0_gram0_right.bind (run row18788Orientation.signs 24 0xa25442a1a25442a1a25442a18265a2548163213032104253215365326132423150212130321043852153213042103210)) = box18788_0_gram2_run0 := by decide +kernel

private theorem box18788_0_gram2_run : box18788_0_gram0_right.bind (run row18788Orientation.signs 24 0xa25442a1a25442a1a25442a18265a2548163213032104253215365326132423150212130321043852153213042103210) = box18788_0_gram2_run0 :=
  box18788_0_gram2_run0_eq

private def box18788_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_0_gram2_run0 0 0 3 4 (129011136444165) false).map Grid.toRows)
private def box18788_0_gram2_left : Option (Grid 12) := box18788_0_gram2_leftRows.map Grid.ofRows
private theorem box18788_0_gram2_left_eq : splitChild? row18788Orientation.signs box18788_0_gram2_run0 0 0 3 4 (129011136444165) false = box18788_0_gram2_left := by decide +kernel

private def box18788_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_0_gram2_run0 0 0 3 4 (129011136444165) true).map Grid.toRows)
private def box18788_0_gram2_right : Option (Grid 12) := box18788_0_gram2_rightRows.map Grid.ofRows
private theorem box18788_0_gram2_right_eq : splitChild? row18788Orientation.signs box18788_0_gram2_run0 0 0 3 4 (129011136444165) true = box18788_0_gram2_right := by decide +kernel

private def box18788_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_0_gram2_left.bind (run row18788Orientation.signs 32 0x43212130321021a442634362a142643242a1a241632143212130321021a461844263a241432164802130321021a460844263643242a1a2412130321021a442636432603242a121303210428621636432428661848253643285416453425381434031))).map Grid.toRows)
private def box18788_0_gram3_run0 : Option (Grid 12) := box18788_0_gram3_run0Rows.map Grid.ofRows
private theorem box18788_0_gram3_run0_eq : (box18788_0_gram2_left.bind (run row18788Orientation.signs 32 0x43212130321021a442634362a142643242a1a241632143212130321021a461844263a241432164802130321021a460844263643242a1a2412130321021a442636432603242a121303210428621636432428661848253643285416453425381434031)) = box18788_0_gram3_run0 := by decide +kernel

private def box18788_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_0_gram3_run0.bind (run row18788Orientation.signs 17 0x43212130321021a442634362a142643242a1a241632143212130321021a461844263))).map Grid.toRows)
private def box18788_0_gram3_run32 : Option (Grid 12) := box18788_0_gram3_run32Rows.map Grid.ofRows
private theorem box18788_0_gram3_run32_eq : (box18788_0_gram3_run0.bind (run row18788Orientation.signs 17 0x43212130321021a442634362a142643242a1a241632143212130321021a461844263)) = box18788_0_gram3_run32 := by decide +kernel

private theorem box18788_0_gram3_run : box18788_0_gram2_left.bind (run row18788Orientation.signs 49 0x43212130321021a442634362a142643242a1a241632143212130321021a461844263a241432164802130321021a460844263643242a1a2412130321021a442636432603242a121303210428621636432428661848253643285416453425381434031) = box18788_0_gram3_run32 :=
  run_from_eq row18788Orientation.signs 32 17 0x43212130321021a442634362a142643242a1a241632143212130321021a461844263a241432164802130321021a460844263643242a1a2412130321021a442636432603242a121303210428621636432428661848253643285416453425381434031 box18788_0_gram3_run0_eq (box18788_0_gram3_run32_eq)

def box18788_0_gram3 : Tree 12 := .close 49 0x43212130321021a442634362a142643242a1a241632143212130321021a461844263a241432164802130321021a460844263643242a1a2412130321021a442636432603242a121303210428621636432428661848253643285416453425381434031
private theorem box18788_0_gram3_checked : box18788_0_gram3.checkToFrom row18788Orientation.signs (fun _ => false) box18788_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box18788_0_gram3_run (by decide +kernel)

private def box18788_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_0_gram2_right.bind (run row18788Orientation.signs 21 0x406260426032405142315031502121304310321060844253215354324051534164316184543264314231))).map Grid.toRows)
private def box18788_0_gram4_run0 : Option (Grid 12) := box18788_0_gram4_run0Rows.map Grid.ofRows
private theorem box18788_0_gram4_run0_eq : (box18788_0_gram2_right.bind (run row18788Orientation.signs 21 0x406260426032405142315031502121304310321060844253215354324051534164316184543264314231)) = box18788_0_gram4_run0 := by decide +kernel

private theorem box18788_0_gram4_run : box18788_0_gram2_right.bind (run row18788Orientation.signs 21 0x406260426032405142315031502121304310321060844253215354324051534164316184543264314231) = box18788_0_gram4_run0 :=
  box18788_0_gram4_run0_eq

def box18788_0_gram4 : Tree 12 := .close 21 0x406260426032405142315031502121304310321060844253215354324051534164316184543264314231
private theorem box18788_0_gram4_checked : box18788_0_gram4.checkToFrom row18788Orientation.signs (fun _ => false) box18788_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box18788_0_gram4_run (by decide +kernel)

def box18788_0_gram2 : Tree 12 := .split 24 0xa25442a1a25442a1a25442a18265a2548163213032104253215365326132423150212130321043852153213042103210 3 4 (129011136444165) box18788_0_gram3 box18788_0_gram4
private theorem box18788_0_gram2_checked : box18788_0_gram2.checkToFrom row18788Orientation.signs (fun _ => false) box18788_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box18788_0_gram2_run box18788_0_gram2_left_eq box18788_0_gram2_right_eq box18788_0_gram3_checked box18788_0_gram4_checked

def box18788_0_gram0 : Tree 12 := .split 16 0x2130321021533210215361526532213032102153213032106153215321303210 4 5 (111320701832466) box18788_0_gram1 box18788_0_gram2
private theorem box18788_0_gram0_checked : box18788_0_gram0.checkToFrom row18788Orientation.signs (fun _ => false) box18788_0_start = true :=
  Tree.checkToFrom_split_eq box18788_0_gram0_run box18788_0_gram0_left_eq box18788_0_gram0_right_eq box18788_0_gram1_checked box18788_0_gram2_checked

def box18788_0 : CoherenceTree 12 := .box box18788_0_gram0

theorem box18788_0_checked : box18788_0.withAngles row18788Pattern row18788Orientation.signs row18788Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18788Pattern) (s := row18788Orientation.signs) (cuts := row18788Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box18788_0_gram0)
    box18788_0_start_eq box18788_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
