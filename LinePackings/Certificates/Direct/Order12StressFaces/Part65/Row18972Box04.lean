module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18972Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18972Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18972 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18972_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18972Pattern row18972Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box18972_4_start : Option (Grid 12) := box18972_4_startRows.map Grid.ofRows
private theorem box18972_4_start_eq : (some (angleStart row18972Pattern row18972Cuts (208221114021707, 208590549928640))) = box18972_4_start := by decide +kernel

private def box18972_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_4_start.bind (run row18972Orientation.signs 18 0x215321303210215332102153425121303210a4b972a5a1759563215365a2547121303210))).map Grid.toRows)
private def box18972_4_gram0_run0 : Option (Grid 12) := box18972_4_gram0_run0Rows.map Grid.ofRows
private theorem box18972_4_gram0_run0_eq : (box18972_4_start.bind (run row18972Orientation.signs 18 0x215321303210215332102153425121303210a4b972a5a1759563215365a2547121303210)) = box18972_4_gram0_run0 := by decide +kernel

private theorem box18972_4_gram0_run : box18972_4_start.bind (run row18972Orientation.signs 18 0x215321303210215332102153425121303210a4b972a5a1759563215365a2547121303210) = box18972_4_gram0_run0 :=
  box18972_4_gram0_run0_eq

private def box18972_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_4_gram0_run0 0 0 1 10 (127084620516396) false).map Grid.toRows)
private def box18972_4_gram0_left : Option (Grid 12) := box18972_4_gram0_leftRows.map Grid.ofRows
private theorem box18972_4_gram0_left_eq : splitChild? row18972Orientation.signs box18972_4_gram0_run0 0 0 1 10 (127084620516396) false = box18972_4_gram0_left := by decide +kernel

private def box18972_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_4_gram0_run0 0 0 1 10 (127084620516396) true).map Grid.toRows)
private def box18972_4_gram0_right : Option (Grid 12) := box18972_4_gram0_rightRows.map Grid.ofRows
private theorem box18972_4_gram0_right_eq : splitChild? row18972Orientation.signs box18972_4_gram0_run0 0 0 1 10 (127084620516396) true = box18972_4_gram0_right := by decide +kernel

private def box18972_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_4_gram0_left.bind (run row18972Orientation.signs 29 0x93a7a39793a7a39742b1b2a1321093a7a397a3212130321093a7a397b1a5a15265322130321093a7a3974271a3212130321072532130321021a5))).map Grid.toRows)
private def box18972_4_gram1_run0 : Option (Grid 12) := box18972_4_gram1_run0Rows.map Grid.ofRows
private theorem box18972_4_gram1_run0_eq : (box18972_4_gram0_left.bind (run row18972Orientation.signs 29 0x93a7a39793a7a39742b1b2a1321093a7a397a3212130321093a7a397b1a5a15265322130321093a7a3974271a3212130321072532130321021a5)) = box18972_4_gram1_run0 := by decide +kernel

private theorem box18972_4_gram1_run : box18972_4_gram0_left.bind (run row18972Orientation.signs 29 0x93a7a39793a7a39742b1b2a1321093a7a397a3212130321093a7a397b1a5a15265322130321093a7a3974271a3212130321072532130321021a5) = box18972_4_gram1_run0 :=
  box18972_4_gram1_run0_eq

private def box18972_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_4_gram1_run0 0 0 3 10 (-85047436802599) false).map Grid.toRows)
private def box18972_4_gram1_left : Option (Grid 12) := box18972_4_gram1_leftRows.map Grid.ofRows
private theorem box18972_4_gram1_left_eq : splitChild? row18972Orientation.signs box18972_4_gram1_run0 0 0 3 10 (-85047436802599) false = box18972_4_gram1_left := by decide +kernel

private def box18972_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_4_gram1_run0 0 0 3 10 (-85047436802599) true).map Grid.toRows)
private def box18972_4_gram1_right : Option (Grid 12) := box18972_4_gram1_rightRows.map Grid.ofRows
private theorem box18972_4_gram1_right_eq : splitChild? row18972Orientation.signs box18972_4_gram1_run0 0 0 3 10 (-85047436802599) true = box18972_4_gram1_right := by decide +kernel

private def box18972_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_4_gram1_left.bind (run row18972Orientation.signs 10 0x42939263432143b993a74296647592a376939263))).map Grid.toRows)
private def box18972_4_gram2_run0 : Option (Grid 12) := box18972_4_gram2_run0Rows.map Grid.ofRows
private theorem box18972_4_gram2_run0_eq : (box18972_4_gram1_left.bind (run row18972Orientation.signs 10 0x42939263432143b993a74296647592a376939263)) = box18972_4_gram2_run0 := by decide +kernel

private theorem box18972_4_gram2_run : box18972_4_gram1_left.bind (run row18972Orientation.signs 10 0x42939263432143b993a74296647592a376939263) = box18972_4_gram2_run0 :=
  box18972_4_gram2_run0_eq

def box18972_4_gram2 : Tree 12 := .close 10 0x42939263432143b993a74296647592a376939263
private theorem box18972_4_gram2_checked : box18972_4_gram2.checkToFrom row18972Orientation.signs (fun _ => false) box18972_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box18972_4_gram2_run (by decide +kernel)

private def box18972_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_4_gram1_right.bind (run row18972Orientation.signs 12 0x42b1b241b4214296b2a5b1a5647592a37693a2639263a132))).map Grid.toRows)
private def box18972_4_gram3_run0 : Option (Grid 12) := box18972_4_gram3_run0Rows.map Grid.ofRows
private theorem box18972_4_gram3_run0_eq : (box18972_4_gram1_right.bind (run row18972Orientation.signs 12 0x42b1b241b4214296b2a5b1a5647592a37693a2639263a132)) = box18972_4_gram3_run0 := by decide +kernel

private theorem box18972_4_gram3_run : box18972_4_gram1_right.bind (run row18972Orientation.signs 12 0x42b1b241b4214296b2a5b1a5647592a37693a2639263a132) = box18972_4_gram3_run0 :=
  box18972_4_gram3_run0_eq

def box18972_4_gram3 : Tree 12 := .close 12 0x42b1b241b4214296b2a5b1a5647592a37693a2639263a132
private theorem box18972_4_gram3_checked : box18972_4_gram3.checkToFrom row18972Orientation.signs (fun _ => false) box18972_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box18972_4_gram3_run (by decide +kernel)

def box18972_4_gram1 : Tree 12 := .split 29 0x93a7a39793a7a39742b1b2a1321093a7a397a3212130321093a7a397b1a5a15265322130321093a7a3974271a3212130321072532130321021a5 3 10 (-85047436802599) box18972_4_gram2 box18972_4_gram3
private theorem box18972_4_gram1_checked : box18972_4_gram1.checkToFrom row18972Orientation.signs (fun _ => false) box18972_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box18972_4_gram1_run box18972_4_gram1_left_eq box18972_4_gram1_right_eq box18972_4_gram2_checked box18972_4_gram3_checked

private def box18972_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_4_gram0_right.bind (run row18972Orientation.signs 15 0x321091b4a051502121303210b1a52153615265326032a471a35121303210))).map Grid.toRows)
private def box18972_4_gram4_run0 : Option (Grid 12) := box18972_4_gram4_run0Rows.map Grid.ofRows
private theorem box18972_4_gram4_run0_eq : (box18972_4_gram0_right.bind (run row18972Orientation.signs 15 0x321091b4a051502121303210b1a52153615265326032a471a35121303210)) = box18972_4_gram4_run0 := by decide +kernel

private theorem box18972_4_gram4_run : box18972_4_gram0_right.bind (run row18972Orientation.signs 15 0x321091b4a051502121303210b1a52153615265326032a471a35121303210) = box18972_4_gram4_run0 :=
  box18972_4_gram4_run0_eq

private def box18972_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_4_gram4_run0 0 0 3 10 (-73738806552817) false).map Grid.toRows)
private def box18972_4_gram4_left : Option (Grid 12) := box18972_4_gram4_leftRows.map Grid.ofRows
private theorem box18972_4_gram4_left_eq : splitChild? row18972Orientation.signs box18972_4_gram4_run0 0 0 3 10 (-73738806552817) false = box18972_4_gram4_left := by decide +kernel

private def box18972_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_4_gram4_run0 0 0 3 10 (-73738806552817) true).map Grid.toRows)
private def box18972_4_gram4_right : Option (Grid 12) := box18972_4_gram4_rightRows.map Grid.ofRows
private theorem box18972_4_gram4_right_eq : splitChild? row18972Orientation.signs box18972_4_gram4_run0 0 0 3 10 (-73738806552817) true = box18972_4_gram4_right := by decide +kernel

private def box18972_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_4_gram4_left.bind (run row18972Orientation.signs 27 0x312021a6a165619491a3a693a293926365326471a361321093a7a39721a691b4619492a391a3769364a093a7b1a561a360a2a132a031))).map Grid.toRows)
private def box18972_4_gram5_run0 : Option (Grid 12) := box18972_4_gram5_run0Rows.map Grid.ofRows
private theorem box18972_4_gram5_run0_eq : (box18972_4_gram4_left.bind (run row18972Orientation.signs 27 0x312021a6a165619491a3a693a293926365326471a361321093a7a39721a691b4619492a391a3769364a093a7b1a561a360a2a132a031)) = box18972_4_gram5_run0 := by decide +kernel

private theorem box18972_4_gram5_run : box18972_4_gram4_left.bind (run row18972Orientation.signs 27 0x312021a6a165619491a3a693a293926365326471a361321093a7a39721a691b4619492a391a3769364a093a7b1a561a360a2a132a031) = box18972_4_gram5_run0 :=
  box18972_4_gram5_run0_eq

def box18972_4_gram5 : Tree 12 := .close 27 0x312021a6a165619491a3a693a293926365326471a361321093a7a39721a691b4619492a391a3769364a093a7b1a561a360a2a132a031
private theorem box18972_4_gram5_checked : box18972_4_gram5.checkToFrom row18972Orientation.signs (fun _ => false) box18972_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box18972_4_gram5_run (by decide +kernel)

private def box18972_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_4_gram4_right.bind (run row18972Orientation.signs 9 0x92636475937595a3937595a3769393a7b3a5))).map Grid.toRows)
private def box18972_4_gram6_run0 : Option (Grid 12) := box18972_4_gram6_run0Rows.map Grid.ofRows
private theorem box18972_4_gram6_run0_eq : (box18972_4_gram4_right.bind (run row18972Orientation.signs 9 0x92636475937595a3937595a3769393a7b3a5)) = box18972_4_gram6_run0 := by decide +kernel

private theorem box18972_4_gram6_run : box18972_4_gram4_right.bind (run row18972Orientation.signs 9 0x92636475937595a3937595a3769393a7b3a5) = box18972_4_gram6_run0 :=
  box18972_4_gram6_run0_eq

private def box18972_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_4_gram6_run0 0 0 1 10 (165382468668645) false).map Grid.toRows)
private def box18972_4_gram6_left : Option (Grid 12) := box18972_4_gram6_leftRows.map Grid.ofRows
private theorem box18972_4_gram6_left_eq : splitChild? row18972Orientation.signs box18972_4_gram6_run0 0 0 1 10 (165382468668645) false = box18972_4_gram6_left := by decide +kernel

private def box18972_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_4_gram6_run0 0 0 1 10 (165382468668645) true).map Grid.toRows)
private def box18972_4_gram6_right : Option (Grid 12) := box18972_4_gram6_rightRows.map Grid.ofRows
private theorem box18972_4_gram6_right_eq : splitChild? row18972Orientation.signs box18972_4_gram6_run0 0 0 1 10 (165382468668645) true = box18972_4_gram6_right := by decide +kernel

private def box18972_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_4_gram6_left.bind (run row18972Orientation.signs 5 0x6194a4b143b1b1a561a2))).map Grid.toRows)
private def box18972_4_gram7_run0 : Option (Grid 12) := box18972_4_gram7_run0Rows.map Grid.ofRows
private theorem box18972_4_gram7_run0_eq : (box18972_4_gram6_left.bind (run row18972Orientation.signs 5 0x6194a4b143b1b1a561a2)) = box18972_4_gram7_run0 := by decide +kernel

private theorem box18972_4_gram7_run : box18972_4_gram6_left.bind (run row18972Orientation.signs 5 0x6194a4b143b1b1a561a2) = box18972_4_gram7_run0 :=
  box18972_4_gram7_run0_eq

private def box18972_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_4_gram7_run0 0 0 3 10 (-50163484018638) false).map Grid.toRows)
private def box18972_4_gram7_left : Option (Grid 12) := box18972_4_gram7_leftRows.map Grid.ofRows
private theorem box18972_4_gram7_left_eq : splitChild? row18972Orientation.signs box18972_4_gram7_run0 0 0 3 10 (-50163484018638) false = box18972_4_gram7_left := by decide +kernel

private def box18972_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_4_gram7_run0 0 0 3 10 (-50163484018638) true).map Grid.toRows)
private def box18972_4_gram7_right : Option (Grid 12) := box18972_4_gram7_rightRows.map Grid.ofRows
private theorem box18972_4_gram7_right_eq : splitChild? row18972Orientation.signs box18972_4_gram7_run0 0 0 3 10 (-50163484018638) true = box18972_4_gram7_right := by decide +kernel

private def box18972_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_4_gram7_left.bind (run row18972Orientation.signs 17 0xb2414231b4212130321043a921b442b1b241a421429692a392636431423143a993a7))).map Grid.toRows)
private def box18972_4_gram8_run0 : Option (Grid 12) := box18972_4_gram8_run0Rows.map Grid.ofRows
private theorem box18972_4_gram8_run0_eq : (box18972_4_gram7_left.bind (run row18972Orientation.signs 17 0xb2414231b4212130321043a921b442b1b241a421429692a392636431423143a993a7)) = box18972_4_gram8_run0 := by decide +kernel

private theorem box18972_4_gram8_run : box18972_4_gram7_left.bind (run row18972Orientation.signs 17 0xb2414231b4212130321043a921b442b1b241a421429692a392636431423143a993a7) = box18972_4_gram8_run0 :=
  box18972_4_gram8_run0_eq

def box18972_4_gram8 : Tree 12 := .close 17 0xb2414231b4212130321043a921b442b1b241a421429692a392636431423143a993a7
private theorem box18972_4_gram8_checked : box18972_4_gram8.checkToFrom row18972Orientation.signs (fun _ => false) box18972_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box18972_4_gram8_run (by decide +kernel)

private def box18972_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_4_gram7_right.bind (run row18972Orientation.signs 25 0x608464a380a3a483a653a84360526532a43243b13251a051403143215021213043a932a64296b3a5647576a365a392a3a253))).map Grid.toRows)
private def box18972_4_gram9_run0 : Option (Grid 12) := box18972_4_gram9_run0Rows.map Grid.ofRows
private theorem box18972_4_gram9_run0_eq : (box18972_4_gram7_right.bind (run row18972Orientation.signs 25 0x608464a380a3a483a653a84360526532a43243b13251a051403143215021213043a932a64296b3a5647576a365a392a3a253)) = box18972_4_gram9_run0 := by decide +kernel

private theorem box18972_4_gram9_run : box18972_4_gram7_right.bind (run row18972Orientation.signs 25 0x608464a380a3a483a653a84360526532a43243b13251a051403143215021213043a932a64296b3a5647576a365a392a3a253) = box18972_4_gram9_run0 :=
  box18972_4_gram9_run0_eq

def box18972_4_gram9 : Tree 12 := .close 25 0x608464a380a3a483a653a84360526532a43243b13251a051403143215021213043a932a64296b3a5647576a365a392a3a253
private theorem box18972_4_gram9_checked : box18972_4_gram9.checkToFrom row18972Orientation.signs (fun _ => false) box18972_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box18972_4_gram9_run (by decide +kernel)

def box18972_4_gram7 : Tree 12 := .split 5 0x6194a4b143b1b1a561a2 3 10 (-50163484018638) box18972_4_gram8 box18972_4_gram9
private theorem box18972_4_gram7_checked : box18972_4_gram7.checkToFrom row18972Orientation.signs (fun _ => false) box18972_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box18972_4_gram7_run box18972_4_gram7_left_eq box18972_4_gram7_right_eq box18972_4_gram8_checked box18972_4_gram9_checked

private def box18972_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_4_gram6_right.bind (run row18972Orientation.signs 17 0x31606130631061a5a1656194608460a2a03164a091a791a561a571a3a351a051a031))).map Grid.toRows)
private def box18972_4_gram10_run0 : Option (Grid 12) := box18972_4_gram10_run0Rows.map Grid.ofRows
private theorem box18972_4_gram10_run0_eq : (box18972_4_gram6_right.bind (run row18972Orientation.signs 17 0x31606130631061a5a1656194608460a2a03164a091a791a561a571a3a351a051a031)) = box18972_4_gram10_run0 := by decide +kernel

private theorem box18972_4_gram10_run : box18972_4_gram6_right.bind (run row18972Orientation.signs 17 0x31606130631061a5a1656194608460a2a03164a091a791a561a571a3a351a051a031) = box18972_4_gram10_run0 :=
  box18972_4_gram10_run0_eq

def box18972_4_gram10 : Tree 12 := .close 17 0x31606130631061a5a1656194608460a2a03164a091a791a561a571a3a351a051a031
private theorem box18972_4_gram10_checked : box18972_4_gram10.checkToFrom row18972Orientation.signs (fun _ => false) box18972_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box18972_4_gram10_run (by decide +kernel)

def box18972_4_gram6 : Tree 12 := .split 9 0x92636475937595a3937595a3769393a7b3a5 1 10 (165382468668645) box18972_4_gram7 box18972_4_gram10
private theorem box18972_4_gram6_checked : box18972_4_gram6.checkToFrom row18972Orientation.signs (fun _ => false) box18972_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box18972_4_gram6_run box18972_4_gram6_left_eq box18972_4_gram6_right_eq box18972_4_gram7_checked box18972_4_gram10_checked

def box18972_4_gram4 : Tree 12 := .split 15 0x321091b4a051502121303210b1a52153615265326032a471a35121303210 3 10 (-73738806552817) box18972_4_gram5 box18972_4_gram6
private theorem box18972_4_gram4_checked : box18972_4_gram4.checkToFrom row18972Orientation.signs (fun _ => false) box18972_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box18972_4_gram4_run box18972_4_gram4_left_eq box18972_4_gram4_right_eq box18972_4_gram5_checked box18972_4_gram6_checked

def box18972_4_gram0 : Tree 12 := .split 18 0x215321303210215332102153425121303210a4b972a5a1759563215365a2547121303210 1 10 (127084620516396) box18972_4_gram1 box18972_4_gram4
private theorem box18972_4_gram0_checked : box18972_4_gram0.checkToFrom row18972Orientation.signs (fun _ => false) box18972_4_start = true :=
  Tree.checkToFrom_split_eq box18972_4_gram0_run box18972_4_gram0_left_eq box18972_4_gram0_right_eq box18972_4_gram1_checked box18972_4_gram4_checked

def box18972_4 : CoherenceTree 12 := .box box18972_4_gram0

theorem box18972_4_checked : box18972_4.withAngles row18972Pattern row18972Orientation.signs row18972Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18972Pattern) (s := row18972Orientation.signs) (cuts := row18972Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box18972_4_gram0)
    box18972_4_start_eq box18972_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
