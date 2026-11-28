module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18972Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18972Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18972 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18972_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18972Pattern row18972Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box18972_3_start : Option (Grid 12) := box18972_3_startRows.map Grid.ofRows
private theorem box18972_3_start_eq : (some (angleStart row18972Pattern row18972Cuts (207851678114774, 208221114021707))) = box18972_3_start := by decide +kernel

private def box18972_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_3_start.bind (run row18972Orientation.signs 15 0x4231213032102153435142512130321072a5956376532153547121303210))).map Grid.toRows)
private def box18972_3_gram0_run0 : Option (Grid 12) := box18972_3_gram0_run0Rows.map Grid.ofRows
private theorem box18972_3_gram0_run0_eq : (box18972_3_start.bind (run row18972Orientation.signs 15 0x4231213032102153435142512130321072a5956376532153547121303210)) = box18972_3_gram0_run0 := by decide +kernel

private theorem box18972_3_gram0_run : box18972_3_start.bind (run row18972Orientation.signs 15 0x4231213032102153435142512130321072a5956376532153547121303210) = box18972_3_gram0_run0 :=
  box18972_3_gram0_run0_eq

private def box18972_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_3_gram0_run0 0 0 1 10 (127431287490796) false).map Grid.toRows)
private def box18972_3_gram0_left : Option (Grid 12) := box18972_3_gram0_leftRows.map Grid.ofRows
private theorem box18972_3_gram0_left_eq : splitChild? row18972Orientation.signs box18972_3_gram0_run0 0 0 1 10 (127431287490796) false = box18972_3_gram0_left := by decide +kernel

private def box18972_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_3_gram0_run0 0 0 1 10 (127431287490796) true).map Grid.toRows)
private def box18972_3_gram0_right : Option (Grid 12) := box18972_3_gram0_rightRows.map Grid.ofRows
private theorem box18972_3_gram0_right_eq : splitChild? row18972Orientation.signs box18972_3_gram0_run0 0 0 1 10 (127431287490796) true = box18972_3_gram0_right := by decide +kernel

private def box18972_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_3_gram0_left.bind (run row18972Orientation.signs 32 0x42b1b2414231b4214296b2a592a3a263b243a37243724271b341724172402130321074a9429692a392637042a432a4b142714051a321432150212130321074a993a7a397429692a392637253a43254325341a32143212130321093a7a3974296b1a592a39263a3212130321093a7a397a152a4b142b1a3212130321093a7a397a3212130321093a7a397b1a56475a152a3212130321093a7a1526532a3212130321021a5a15221303210))).map Grid.toRows)
private def box18972_3_gram1_run0 : Option (Grid 12) := box18972_3_gram1_run0Rows.map Grid.ofRows
private theorem box18972_3_gram1_run0_eq : (box18972_3_gram0_left.bind (run row18972Orientation.signs 32 0x42b1b2414231b4214296b2a592a3a263b243a37243724271b341724172402130321074a9429692a392637042a432a4b142714051a321432150212130321074a993a7a397429692a392637253a43254325341a32143212130321093a7a3974296b1a592a39263a3212130321093a7a397a152a4b142b1a3212130321093a7a397a3212130321093a7a397b1a56475a152a3212130321093a7a1526532a3212130321021a5a15221303210)) = box18972_3_gram1_run0 := by decide +kernel

private def box18972_3_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_3_gram1_run0.bind (run row18972Orientation.signs 32 0x42b1b2414231b4214296b2a592a3a263b243a37243724271b341724172402130321074a9429692a392637042a432a4b142714051a321432150212130321074a993a7a397429692a392637253a43254325341a32143212130321093a7a3974296b1a592a39263a3212130))).map Grid.toRows)
private def box18972_3_gram1_run32 : Option (Grid 12) := box18972_3_gram1_run32Rows.map Grid.ofRows
private theorem box18972_3_gram1_run32_eq : (box18972_3_gram1_run0.bind (run row18972Orientation.signs 32 0x42b1b2414231b4214296b2a592a3a263b243a37243724271b341724172402130321074a9429692a392637042a432a4b142714051a321432150212130321074a993a7a397429692a392637253a43254325341a32143212130321093a7a3974296b1a592a39263a3212130)) = box18972_3_gram1_run32 := by decide +kernel

private def box18972_3_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_3_gram1_run32.bind (run row18972Orientation.signs 21 0x42b1b2414231b4214296b2a592a3a263b243a37243724271b341724172402130321074a9429692a39263))).map Grid.toRows)
private def box18972_3_gram1_run64 : Option (Grid 12) := box18972_3_gram1_run64Rows.map Grid.ofRows
private theorem box18972_3_gram1_run64_eq : (box18972_3_gram1_run32.bind (run row18972Orientation.signs 21 0x42b1b2414231b4214296b2a592a3a263b243a37243724271b341724172402130321074a9429692a39263)) = box18972_3_gram1_run64 := by decide +kernel

private theorem box18972_3_gram1_run : box18972_3_gram0_left.bind (run row18972Orientation.signs 85 0x42b1b2414231b4214296b2a592a3a263b243a37243724271b341724172402130321074a9429692a392637042a432a4b142714051a321432150212130321074a993a7a397429692a392637253a43254325341a32143212130321093a7a3974296b1a592a39263a3212130321093a7a397a152a4b142b1a3212130321093a7a397a3212130321093a7a397b1a56475a152a3212130321093a7a1526532a3212130321021a5a15221303210) = box18972_3_gram1_run64 :=
  run_from_eq row18972Orientation.signs 32 53 0x42b1b2414231b4214296b2a592a3a263b243a37243724271b341724172402130321074a9429692a392637042a432a4b142714051a321432150212130321074a993a7a397429692a392637253a43254325341a32143212130321093a7a3974296b1a592a39263a3212130321093a7a397a152a4b142b1a3212130321093a7a397a3212130321093a7a397b1a56475a152a3212130321093a7a1526532a3212130321021a5a15221303210 box18972_3_gram1_run0_eq (run_from_eq row18972Orientation.signs 32 21 0x42b1b2414231b4214296b2a592a3a263b243a37243724271b341724172402130321074a9429692a392637042a432a4b142714051a321432150212130321074a993a7a397429692a392637253a43254325341a32143212130321093a7a3974296b1a592a39263a3212130 box18972_3_gram1_run32_eq (box18972_3_gram1_run64_eq))

def box18972_3_gram1 : Tree 12 := .close 85 0x42b1b2414231b4214296b2a592a3a263b243a37243724271b341724172402130321074a9429692a392637042a432a4b142714051a321432150212130321074a993a7a397429692a392637253a43254325341a32143212130321093a7a3974296b1a592a39263a3212130321093a7a397a152a4b142b1a3212130321093a7a397a3212130321093a7a397b1a56475a152a3212130321093a7a1526532a3212130321021a5a15221303210
private theorem box18972_3_gram1_checked : box18972_3_gram1.checkToFrom row18972Orientation.signs (fun _ => false) box18972_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box18972_3_gram1_run (by decide +kernel)

private def box18972_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_3_gram0_right.bind (run row18972Orientation.signs 21 0x72536532213032106475215365322130321021532130321021532130321091b42153a471a35121303210))).map Grid.toRows)
private def box18972_3_gram2_run0 : Option (Grid 12) := box18972_3_gram2_run0Rows.map Grid.ofRows
private theorem box18972_3_gram2_run0_eq : (box18972_3_gram0_right.bind (run row18972Orientation.signs 21 0x72536532213032106475215365322130321021532130321021532130321091b42153a471a35121303210)) = box18972_3_gram2_run0 := by decide +kernel

private theorem box18972_3_gram2_run : box18972_3_gram0_right.bind (run row18972Orientation.signs 21 0x72536532213032106475215365322130321021532130321021532130321091b42153a471a35121303210) = box18972_3_gram2_run0 :=
  box18972_3_gram2_run0_eq

private def box18972_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_3_gram2_run0 0 0 3 10 (-73084766044596) false).map Grid.toRows)
private def box18972_3_gram2_left : Option (Grid 12) := box18972_3_gram2_leftRows.map Grid.ofRows
private theorem box18972_3_gram2_left_eq : splitChild? row18972Orientation.signs box18972_3_gram2_run0 0 0 3 10 (-73084766044596) false = box18972_3_gram2_left := by decide +kernel

private def box18972_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_3_gram2_run0 0 0 3 10 (-73084766044596) true).map Grid.toRows)
private def box18972_3_gram2_right : Option (Grid 12) := box18972_3_gram2_rightRows.map Grid.ofRows
private theorem box18972_3_gram2_right_eq : splitChild? row18972Orientation.signs box18972_3_gram2_run0 0 0 3 10 (-73084766044596) true = box18972_3_gram2_right := by decide +kernel

private def box18972_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_3_gram2_left.bind (run row18972Orientation.signs 18 0xa165619491a3a69365326471a361321093a7a39721a691b4619491a393a7b1a561a3a132))).map Grid.toRows)
private def box18972_3_gram3_run0 : Option (Grid 12) := box18972_3_gram3_run0Rows.map Grid.ofRows
private theorem box18972_3_gram3_run0_eq : (box18972_3_gram2_left.bind (run row18972Orientation.signs 18 0xa165619491a3a69365326471a361321093a7a39721a691b4619491a393a7b1a561a3a132)) = box18972_3_gram3_run0 := by decide +kernel

private theorem box18972_3_gram3_run : box18972_3_gram2_left.bind (run row18972Orientation.signs 18 0xa165619491a3a69365326471a361321093a7a39721a691b4619491a393a7b1a561a3a132) = box18972_3_gram3_run0 :=
  box18972_3_gram3_run0_eq

def box18972_3_gram3 : Tree 12 := .close 18 0xa165619491a3a69365326471a361321093a7a39721a691b4619491a393a7b1a561a3a132
private theorem box18972_3_gram3_checked : box18972_3_gram3.checkToFrom row18972Orientation.signs (fun _ => false) box18972_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box18972_3_gram3_run (by decide +kernel)

private def box18972_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_3_gram2_right.bind (run row18972Orientation.signs 13 0x4296647592a392637695937595a3937595a3937595a3427193a7))).map Grid.toRows)
private def box18972_3_gram4_run0 : Option (Grid 12) := box18972_3_gram4_run0Rows.map Grid.ofRows
private theorem box18972_3_gram4_run0_eq : (box18972_3_gram2_right.bind (run row18972Orientation.signs 13 0x4296647592a392637695937595a3937595a3937595a3427193a7)) = box18972_3_gram4_run0 := by decide +kernel

private theorem box18972_3_gram4_run : box18972_3_gram2_right.bind (run row18972Orientation.signs 13 0x4296647592a392637695937595a3937595a3937595a3427193a7) = box18972_3_gram4_run0 :=
  box18972_3_gram4_run0_eq

private def box18972_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_3_gram4_run0 0 0 1 10 (166020182076493) false).map Grid.toRows)
private def box18972_3_gram4_left : Option (Grid 12) := box18972_3_gram4_leftRows.map Grid.ofRows
private theorem box18972_3_gram4_left_eq : splitChild? row18972Orientation.signs box18972_3_gram4_run0 0 0 1 10 (166020182076493) false = box18972_3_gram4_left := by decide +kernel

private def box18972_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_3_gram4_run0 0 0 1 10 (166020182076493) true).map Grid.toRows)
private def box18972_3_gram4_right : Option (Grid 12) := box18972_3_gram4_rightRows.map Grid.ofRows
private theorem box18972_3_gram4_right_eq : splitChild? row18972Orientation.signs box18972_3_gram4_run0 0 0 1 10 (166020182076493) true = box18972_3_gram4_right := by decide +kernel

private def box18972_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_3_gram4_left.bind (run row18972Orientation.signs 2 0xa4b1b1a5))).map Grid.toRows)
private def box18972_3_gram5_run0 : Option (Grid 12) := box18972_3_gram5_run0Rows.map Grid.ofRows
private theorem box18972_3_gram5_run0_eq : (box18972_3_gram4_left.bind (run row18972Orientation.signs 2 0xa4b1b1a5)) = box18972_3_gram5_run0 := by decide +kernel

private theorem box18972_3_gram5_run : box18972_3_gram4_left.bind (run row18972Orientation.signs 2 0xa4b1b1a5) = box18972_3_gram5_run0 :=
  box18972_3_gram5_run0_eq

private def box18972_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_3_gram5_run0 0 0 3 10 (-49290368224847) false).map Grid.toRows)
private def box18972_3_gram5_left : Option (Grid 12) := box18972_3_gram5_leftRows.map Grid.ofRows
private theorem box18972_3_gram5_left_eq : splitChild? row18972Orientation.signs box18972_3_gram5_run0 0 0 3 10 (-49290368224847) false = box18972_3_gram5_left := by decide +kernel

private def box18972_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_3_gram5_run0 0 0 3 10 (-49290368224847) true).map Grid.toRows)
private def box18972_3_gram5_right : Option (Grid 12) := box18972_3_gram5_rightRows.map Grid.ofRows
private theorem box18972_3_gram5_right_eq : splitChild? row18972Orientation.signs box18972_3_gram5_run0 0 0 3 10 (-49290368224847) true = box18972_3_gram5_right := by decide +kernel

private def box18972_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_3_gram5_left.bind (run row18972Orientation.signs 14 0x43212130321032a64296217492a372a3a693926343a993a7429692a3))).map Grid.toRows)
private def box18972_3_gram6_run0 : Option (Grid 12) := box18972_3_gram6_run0Rows.map Grid.ofRows
private theorem box18972_3_gram6_run0_eq : (box18972_3_gram5_left.bind (run row18972Orientation.signs 14 0x43212130321032a64296217492a372a3a693926343a993a7429692a3)) = box18972_3_gram6_run0 := by decide +kernel

private theorem box18972_3_gram6_run : box18972_3_gram5_left.bind (run row18972Orientation.signs 14 0x43212130321032a64296217492a372a3a693926343a993a7429692a3) = box18972_3_gram6_run0 :=
  box18972_3_gram6_run0_eq

def box18972_3_gram6 : Tree 12 := .close 14 0x43212130321032a64296217492a372a3a693926343a993a7429692a3
private theorem box18972_3_gram6_checked : box18972_3_gram6.checkToFrom row18972Orientation.signs (fun _ => false) box18972_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box18972_3_gram6_run (by decide +kernel)

private def box18972_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_3_gram5_right.bind (run row18972Orientation.signs 13 0xb4212130321032a64296b2a5217492a372a3a263a25342b1b251))).map Grid.toRows)
private def box18972_3_gram7_run0 : Option (Grid 12) := box18972_3_gram7_run0Rows.map Grid.ofRows
private theorem box18972_3_gram7_run0_eq : (box18972_3_gram5_right.bind (run row18972Orientation.signs 13 0xb4212130321032a64296b2a5217492a372a3a263a25342b1b251)) = box18972_3_gram7_run0 := by decide +kernel

private theorem box18972_3_gram7_run : box18972_3_gram5_right.bind (run row18972Orientation.signs 13 0xb4212130321032a64296b2a5217492a372a3a263a25342b1b251) = box18972_3_gram7_run0 :=
  box18972_3_gram7_run0_eq

def box18972_3_gram7 : Tree 12 := .close 13 0xb4212130321032a64296b2a5217492a372a3a263a25342b1b251
private theorem box18972_3_gram7_checked : box18972_3_gram7.checkToFrom row18972Orientation.signs (fun _ => false) box18972_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box18972_3_gram7_run (by decide +kernel)

def box18972_3_gram5 : Tree 12 := .split 2 0xa4b1b1a5 3 10 (-49290368224847) box18972_3_gram6 box18972_3_gram7
private theorem box18972_3_gram5_checked : box18972_3_gram5.checkToFrom row18972Orientation.signs (fun _ => false) box18972_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box18972_3_gram5_run box18972_3_gram5_left_eq box18972_3_gram5_right_eq box18972_3_gram6_checked box18972_3_gram7_checked

private def box18972_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_3_gram4_right.bind (run row18972Orientation.signs 32 0xa1656194618465a3a183a8438143653243b1a45153415431a32143212130321043a991a732a6429691b5b3a5b1a56475217495a392a372a371a354a1a471a351))).map Grid.toRows)
private def box18972_3_gram8_run0 : Option (Grid 12) := box18972_3_gram8_run0Rows.map Grid.ofRows
private theorem box18972_3_gram8_run0_eq : (box18972_3_gram4_right.bind (run row18972Orientation.signs 32 0xa1656194618465a3a183a8438143653243b1a45153415431a32143212130321043a991a732a6429691b5b3a5b1a56475217495a392a372a371a354a1a471a351)) = box18972_3_gram8_run0 := by decide +kernel

private theorem box18972_3_gram8_run : box18972_3_gram4_right.bind (run row18972Orientation.signs 32 0xa1656194618465a3a183a8438143653243b1a45153415431a32143212130321043a991a732a6429691b5b3a5b1a56475217495a392a372a371a354a1a471a351) = box18972_3_gram8_run0 :=
  box18972_3_gram8_run0_eq

def box18972_3_gram8 : Tree 12 := .close 32 0xa1656194618465a3a183a8438143653243b1a45153415431a32143212130321043a991a732a6429691b5b3a5b1a56475217495a392a372a371a354a1a471a351
private theorem box18972_3_gram8_checked : box18972_3_gram8.checkToFrom row18972Orientation.signs (fun _ => false) box18972_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box18972_3_gram8_run (by decide +kernel)

def box18972_3_gram4 : Tree 12 := .split 13 0x4296647592a392637695937595a3937595a3937595a3427193a7 1 10 (166020182076493) box18972_3_gram5 box18972_3_gram8
private theorem box18972_3_gram4_checked : box18972_3_gram4.checkToFrom row18972Orientation.signs (fun _ => false) box18972_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box18972_3_gram4_run box18972_3_gram4_left_eq box18972_3_gram4_right_eq box18972_3_gram5_checked box18972_3_gram8_checked

def box18972_3_gram2 : Tree 12 := .split 21 0x72536532213032106475215365322130321021532130321021532130321091b42153a471a35121303210 3 10 (-73084766044596) box18972_3_gram3 box18972_3_gram4
private theorem box18972_3_gram2_checked : box18972_3_gram2.checkToFrom row18972Orientation.signs (fun _ => false) box18972_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box18972_3_gram2_run box18972_3_gram2_left_eq box18972_3_gram2_right_eq box18972_3_gram3_checked box18972_3_gram4_checked

def box18972_3_gram0 : Tree 12 := .split 15 0x4231213032102153435142512130321072a5956376532153547121303210 1 10 (127431287490796) box18972_3_gram1 box18972_3_gram2
private theorem box18972_3_gram0_checked : box18972_3_gram0.checkToFrom row18972Orientation.signs (fun _ => false) box18972_3_start = true :=
  Tree.checkToFrom_split_eq box18972_3_gram0_run box18972_3_gram0_left_eq box18972_3_gram0_right_eq box18972_3_gram1_checked box18972_3_gram2_checked

def box18972_3 : CoherenceTree 12 := .box box18972_3_gram0

theorem box18972_3_checked : box18972_3.withAngles row18972Pattern row18972Orientation.signs row18972Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18972Pattern) (s := row18972Orientation.signs) (cuts := row18972Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box18972_3_gram0)
    box18972_3_start_eq box18972_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
