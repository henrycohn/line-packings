module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9477Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9477Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9477 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9477_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9477Pattern row9477Cuts (205265626766245, 206743370393976)))).map Grid.toRows)
private def box9477_1_start : Option (Grid 12) := box9477_1_startRows.map Grid.ofRows
private theorem box9477_1_start_eq : (some (angleStart row9477Pattern row9477Cuts (205265626766245, 206743370393976))) = box9477_1_start := by decide +kernel

private theorem box9477_1_gram0_run : box9477_1_start.bind (run row9477Orientation.signs 0 0x0) = box9477_1_start :=
  run_from_zero row9477Orientation.signs 0 box9477_1_start

private def box9477_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_1_start 0 0 4 7 (-116672977082480) false).map Grid.toRows)
private def box9477_1_gram0_left : Option (Grid 12) := box9477_1_gram0_leftRows.map Grid.ofRows
private theorem box9477_1_gram0_left_eq : splitChild? row9477Orientation.signs box9477_1_start 0 0 4 7 (-116672977082480) false = box9477_1_gram0_left := by decide +kernel

private def box9477_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_1_start 0 0 4 7 (-116672977082480) true).map Grid.toRows)
private def box9477_1_gram0_right : Option (Grid 12) := box9477_1_gram0_rightRows.map Grid.ofRows
private theorem box9477_1_gram0_right_eq : splitChild? row9477Orientation.signs box9477_1_start 0 0 4 7 (-116672977082480) true = box9477_1_gram0_right := by decide +kernel

private def box9477_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_1_gram0_left.bind (run row9477Orientation.signs 12 0x403143803210824140314380214040314380b48743714031))).map Grid.toRows)
private def box9477_1_gram1_run0 : Option (Grid 12) := box9477_1_gram1_run0Rows.map Grid.ofRows
private theorem box9477_1_gram1_run0_eq : (box9477_1_gram0_left.bind (run row9477Orientation.signs 12 0x403143803210824140314380214040314380b48743714031)) = box9477_1_gram1_run0 := by decide +kernel

private theorem box9477_1_gram1_run : box9477_1_gram0_left.bind (run row9477Orientation.signs 12 0x403143803210824140314380214040314380b48743714031) = box9477_1_gram1_run0 :=
  box9477_1_gram1_run0_eq

private def box9477_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_1_gram1_run0 0 0 3 4 (86517420447814) false).map Grid.toRows)
private def box9477_1_gram1_left : Option (Grid 12) := box9477_1_gram1_leftRows.map Grid.ofRows
private theorem box9477_1_gram1_left_eq : splitChild? row9477Orientation.signs box9477_1_gram1_run0 0 0 3 4 (86517420447814) false = box9477_1_gram1_left := by decide +kernel

private def box9477_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_1_gram1_run0 0 0 3 4 (86517420447814) true).map Grid.toRows)
private def box9477_1_gram1_right : Option (Grid 12) := box9477_1_gram1_rightRows.map Grid.ofRows
private theorem box9477_1_gram1_right_eq : splitChild? row9477Orientation.signs box9477_1_gram1_run0 0 0 3 4 (86517420447814) true = box9477_1_gram1_right := by decide +kernel

private def box9477_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_1_gram1_left.bind (run row9477Orientation.signs 32 0x80baa0b8b084a0438043b062a0426032b261b480438021303210a4b8a2b882b621b686b4b184b084a0438043b0628642b432b13260322130321082ba21b6b184b43282402130321021b6b184b243a243b43282313240213021b6a384b1844083b2438143b4323240))).map Grid.toRows)
private def box9477_1_gram2_run0 : Option (Grid 12) := box9477_1_gram2_run0Rows.map Grid.ofRows
private theorem box9477_1_gram2_run0_eq : (box9477_1_gram1_left.bind (run row9477Orientation.signs 32 0x80baa0b8b084a0438043b062a0426032b261b480438021303210a4b8a2b882b621b686b4b184b084a0438043b0628642b432b13260322130321082ba21b6b184b43282402130321021b6b184b243a243b43282313240213021b6a384b1844083b2438143b4323240)) = box9477_1_gram2_run0 := by decide +kernel

private def box9477_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_1_gram2_run0.bind (run row9477Orientation.signs 20 0x80baa0b8b084a0438043b062a0426032b261b480438021303210a4b8a2b882b621b686b4b184b084))).map Grid.toRows)
private def box9477_1_gram2_run32 : Option (Grid 12) := box9477_1_gram2_run32Rows.map Grid.ofRows
private theorem box9477_1_gram2_run32_eq : (box9477_1_gram2_run0.bind (run row9477Orientation.signs 20 0x80baa0b8b084a0438043b062a0426032b261b480438021303210a4b8a2b882b621b686b4b184b084)) = box9477_1_gram2_run32 := by decide +kernel

private theorem box9477_1_gram2_run : box9477_1_gram1_left.bind (run row9477Orientation.signs 52 0x80baa0b8b084a0438043b062a0426032b261b480438021303210a4b8a2b882b621b686b4b184b084a0438043b0628642b432b13260322130321082ba21b6b184b43282402130321021b6b184b243a243b43282313240213021b6a384b1844083b2438143b4323240) = box9477_1_gram2_run32 :=
  run_from_eq row9477Orientation.signs 32 20 0x80baa0b8b084a0438043b062a0426032b261b480438021303210a4b8a2b882b621b686b4b184b084a0438043b0628642b432b13260322130321082ba21b6b184b43282402130321021b6b184b243a243b43282313240213021b6a384b1844083b2438143b4323240 box9477_1_gram2_run0_eq (box9477_1_gram2_run32_eq)

def box9477_1_gram2 : Tree 12 := .close 52 0x80baa0b8b084a0438043b062a0426032b261b480438021303210a4b8a2b882b621b686b4b184b084a0438043b0628642b432b13260322130321082ba21b6b184b43282402130321021b6b184b243a243b43282313240213021b6a384b1844083b2438143b4323240
private theorem box9477_1_gram2_checked : box9477_1_gram2.checkToFrom row9477Orientation.signs (fun _ => false) box9477_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box9477_1_gram2_run (by decide +kernel)

private def box9477_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_1_gram1_right.bind (run row9477Orientation.signs 7 0x432032b6b2436342324043104031))).map Grid.toRows)
private def box9477_1_gram3_run0 : Option (Grid 12) := box9477_1_gram3_run0Rows.map Grid.ofRows
private theorem box9477_1_gram3_run0_eq : (box9477_1_gram1_right.bind (run row9477Orientation.signs 7 0x432032b6b2436342324043104031)) = box9477_1_gram3_run0 := by decide +kernel

private theorem box9477_1_gram3_run : box9477_1_gram1_right.bind (run row9477Orientation.signs 7 0x432032b6b2436342324043104031) = box9477_1_gram3_run0 :=
  box9477_1_gram3_run0_eq

def box9477_1_gram3 : Tree 12 := .close 7 0x432032b6b2436342324043104031
private theorem box9477_1_gram3_checked : box9477_1_gram3.checkToFrom row9477Orientation.signs (fun _ => false) box9477_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box9477_1_gram3_run (by decide +kernel)

def box9477_1_gram1 : Tree 12 := .split 12 0x403143803210824140314380214040314380b48743714031 3 4 (86517420447814) box9477_1_gram2 box9477_1_gram3
private theorem box9477_1_gram1_checked : box9477_1_gram1.checkToFrom row9477Orientation.signs (fun _ => false) box9477_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box9477_1_gram1_run box9477_1_gram1_left_eq box9477_1_gram1_right_eq box9477_1_gram2_checked box9477_1_gram3_checked

private def box9477_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_1_gram0_right.bind (run row9477Orientation.signs 12 0x403143804310403143804310403143804031438072644031))).map Grid.toRows)
private def box9477_1_gram4_run0 : Option (Grid 12) := box9477_1_gram4_run0Rows.map Grid.ofRows
private theorem box9477_1_gram4_run0_eq : (box9477_1_gram0_right.bind (run row9477Orientation.signs 12 0x403143804310403143804310403143804031438072644031)) = box9477_1_gram4_run0 := by decide +kernel

private theorem box9477_1_gram4_run : box9477_1_gram0_right.bind (run row9477Orientation.signs 12 0x403143804310403143804310403143804031438072644031) = box9477_1_gram4_run0 :=
  box9477_1_gram4_run0_eq

private def box9477_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_1_gram4_run0 0 0 3 4 (101473933246842) false).map Grid.toRows)
private def box9477_1_gram4_left : Option (Grid 12) := box9477_1_gram4_leftRows.map Grid.ofRows
private theorem box9477_1_gram4_left_eq : splitChild? row9477Orientation.signs box9477_1_gram4_run0 0 0 3 4 (101473933246842) false = box9477_1_gram4_left := by decide +kernel

private def box9477_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_1_gram4_run0 0 0 3 4 (101473933246842) true).map Grid.toRows)
private def box9477_1_gram4_right : Option (Grid 12) := box9477_1_gram4_rightRows.map Grid.ofRows
private theorem box9477_1_gram4_right_eq : splitChild? row9477Orientation.signs box9477_1_gram4_run0 0 0 3 4 (101473933246842) true = box9477_1_gram4_right := by decide +kernel

private def box9477_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_1_gram4_left.bind (run row9477Orientation.signs 32 0x80baa0b8b084b062a0426032b2314031b4804380b13021303210a4b8a2b840b882b621b686b4b184b084a04363b2b0628642a342a042b1326032b261b480b13021303210a4b882b621b686b4b184b084b06286426032b4802130321021b6b184b084b243a2438143b172b062b43260324031438021303210729821b6b184b243b172a342b4322130321021b6b184b243b172b43282402130321021b6b184b172b43221303210729821b6403143808240b184b4328231403143803240213021b6b184b2438143b4324031438032408230b2434031438032403210403143802140))).map Grid.toRows)
private def box9477_1_gram5_run0 : Option (Grid 12) := box9477_1_gram5_run0Rows.map Grid.ofRows
private theorem box9477_1_gram5_run0_eq : (box9477_1_gram4_left.bind (run row9477Orientation.signs 32 0x80baa0b8b084b062a0426032b2314031b4804380b13021303210a4b8a2b840b882b621b686b4b184b084a04363b2b0628642a342a042b1326032b261b480b13021303210a4b882b621b686b4b184b084b06286426032b4802130321021b6b184b084b243a2438143b172b062b43260324031438021303210729821b6b184b243b172a342b4322130321021b6b184b243b172b43282402130321021b6b184b172b43221303210729821b6403143808240b184b4328231403143803240213021b6b184b2438143b4324031438032408230b2434031438032403210403143802140)) = box9477_1_gram5_run0 := by decide +kernel

private def box9477_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_1_gram5_run0.bind (run row9477Orientation.signs 32 0x80baa0b8b084b062a0426032b2314031b4804380b13021303210a4b8a2b840b882b621b686b4b184b084a04363b2b0628642a342a042b1326032b261b480b13021303210a4b882b621b686b4b184b084b06286426032b4802130321021b6b184b084b243a2438143b172b062b43260324031438021303210729821b6b184b243b172a342b4322130321021b6b184b243b172b43282402130321021b6b184b172))).map Grid.toRows)
private def box9477_1_gram5_run32 : Option (Grid 12) := box9477_1_gram5_run32Rows.map Grid.ofRows
private theorem box9477_1_gram5_run32_eq : (box9477_1_gram5_run0.bind (run row9477Orientation.signs 32 0x80baa0b8b084b062a0426032b2314031b4804380b13021303210a4b8a2b840b882b621b686b4b184b084a04363b2b0628642a342a042b1326032b261b480b13021303210a4b882b621b686b4b184b084b06286426032b4802130321021b6b184b084b243a2438143b172b062b43260324031438021303210729821b6b184b243b172a342b4322130321021b6b184b243b172b43282402130321021b6b184b172)) = box9477_1_gram5_run32 := by decide +kernel

private def box9477_1_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_1_gram5_run32.bind (run row9477Orientation.signs 32 0x80baa0b8b084b062a0426032b2314031b4804380b13021303210a4b8a2b840b882b621b686b4b184b084a04363b2b0628642a342a042b1326032b261b480b13021303210a4b882b621b686b4b184b084b06286426032b4802130321021b6b184))).map Grid.toRows)
private def box9477_1_gram5_run64 : Option (Grid 12) := box9477_1_gram5_run64Rows.map Grid.ofRows
private theorem box9477_1_gram5_run64_eq : (box9477_1_gram5_run32.bind (run row9477Orientation.signs 32 0x80baa0b8b084b062a0426032b2314031b4804380b13021303210a4b8a2b840b882b621b686b4b184b084a04363b2b0628642a342a042b1326032b261b480b13021303210a4b882b621b686b4b184b084b06286426032b4802130321021b6b184)) = box9477_1_gram5_run64 := by decide +kernel

private def box9477_1_gram5_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_1_gram5_run64.bind (run row9477Orientation.signs 16 0x80baa0b8b084b062a0426032b2314031b4804380b13021303210a4b8a2b840b8))).map Grid.toRows)
private def box9477_1_gram5_run96 : Option (Grid 12) := box9477_1_gram5_run96Rows.map Grid.ofRows
private theorem box9477_1_gram5_run96_eq : (box9477_1_gram5_run64.bind (run row9477Orientation.signs 16 0x80baa0b8b084b062a0426032b2314031b4804380b13021303210a4b8a2b840b8)) = box9477_1_gram5_run96 := by decide +kernel

private theorem box9477_1_gram5_run : box9477_1_gram4_left.bind (run row9477Orientation.signs 112 0x80baa0b8b084b062a0426032b2314031b4804380b13021303210a4b8a2b840b882b621b686b4b184b084a04363b2b0628642a342a042b1326032b261b480b13021303210a4b882b621b686b4b184b084b06286426032b4802130321021b6b184b084b243a2438143b172b062b43260324031438021303210729821b6b184b243b172a342b4322130321021b6b184b243b172b43282402130321021b6b184b172b43221303210729821b6403143808240b184b4328231403143803240213021b6b184b2438143b4324031438032408230b2434031438032403210403143802140) = box9477_1_gram5_run96 :=
  run_from_eq row9477Orientation.signs 32 80 0x80baa0b8b084b062a0426032b2314031b4804380b13021303210a4b8a2b840b882b621b686b4b184b084a04363b2b0628642a342a042b1326032b261b480b13021303210a4b882b621b686b4b184b084b06286426032b4802130321021b6b184b084b243a2438143b172b062b43260324031438021303210729821b6b184b243b172a342b4322130321021b6b184b243b172b43282402130321021b6b184b172b43221303210729821b6403143808240b184b4328231403143803240213021b6b184b2438143b4324031438032408230b2434031438032403210403143802140 box9477_1_gram5_run0_eq (run_from_eq row9477Orientation.signs 32 48 0x80baa0b8b084b062a0426032b2314031b4804380b13021303210a4b8a2b840b882b621b686b4b184b084a04363b2b0628642a342a042b1326032b261b480b13021303210a4b882b621b686b4b184b084b06286426032b4802130321021b6b184b084b243a2438143b172b062b43260324031438021303210729821b6b184b243b172a342b4322130321021b6b184b243b172b43282402130321021b6b184b172 box9477_1_gram5_run32_eq (run_from_eq row9477Orientation.signs 32 16 0x80baa0b8b084b062a0426032b2314031b4804380b13021303210a4b8a2b840b882b621b686b4b184b084a04363b2b0628642a342a042b1326032b261b480b13021303210a4b882b621b686b4b184b084b06286426032b4802130321021b6b184 box9477_1_gram5_run64_eq (box9477_1_gram5_run96_eq)))

def box9477_1_gram5 : Tree 12 := .close 112 0x80baa0b8b084b062a0426032b2314031b4804380b13021303210a4b8a2b840b882b621b686b4b184b084a04363b2b0628642a342a042b1326032b261b480b13021303210a4b882b621b686b4b184b084b06286426032b4802130321021b6b184b084b243a2438143b172b062b43260324031438021303210729821b6b184b243b172a342b4322130321021b6b184b243b172b43282402130321021b6b184b172b43221303210729821b6403143808240b184b4328231403143803240213021b6b184b2438143b4324031438032408230b2434031438032403210403143802140
private theorem box9477_1_gram5_checked : box9477_1_gram5.checkToFrom row9477Orientation.signs (fun _ => false) box9477_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box9477_1_gram5_run (by decide +kernel)

private def box9477_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_1_gram4_right.bind (run row9477Orientation.signs 1 0x3041))).map Grid.toRows)
private def box9477_1_gram6_run0 : Option (Grid 12) := box9477_1_gram6_run0Rows.map Grid.ofRows
private theorem box9477_1_gram6_run0_eq : (box9477_1_gram4_right.bind (run row9477Orientation.signs 1 0x3041)) = box9477_1_gram6_run0 := by decide +kernel

private theorem box9477_1_gram6_run : box9477_1_gram4_right.bind (run row9477Orientation.signs 1 0x3041) = box9477_1_gram6_run0 :=
  box9477_1_gram6_run0_eq

def box9477_1_gram6 : Tree 12 := .close 1 0x3041
private theorem box9477_1_gram6_checked : box9477_1_gram6.checkToFrom row9477Orientation.signs (fun _ => false) box9477_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box9477_1_gram6_run (by decide +kernel)

def box9477_1_gram4 : Tree 12 := .split 12 0x403143804310403143804310403143804031438072644031 3 4 (101473933246842) box9477_1_gram5 box9477_1_gram6
private theorem box9477_1_gram4_checked : box9477_1_gram4.checkToFrom row9477Orientation.signs (fun _ => false) box9477_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box9477_1_gram4_run box9477_1_gram4_left_eq box9477_1_gram4_right_eq box9477_1_gram5_checked box9477_1_gram6_checked

def box9477_1_gram0 : Tree 12 := .split 0 0x0 4 7 (-116672977082480) box9477_1_gram1 box9477_1_gram4
private theorem box9477_1_gram0_checked : box9477_1_gram0.checkToFrom row9477Orientation.signs (fun _ => false) box9477_1_start = true :=
  Tree.checkToFrom_split_eq box9477_1_gram0_run box9477_1_gram0_left_eq box9477_1_gram0_right_eq box9477_1_gram1_checked box9477_1_gram4_checked

def box9477_1 : CoherenceTree 12 := .box box9477_1_gram0

theorem box9477_1_checked : box9477_1.withAngles row9477Pattern row9477Orientation.signs row9477Cuts
    (fun _ _ => false) (205265626766245, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9477Pattern) (s := row9477Orientation.signs) (cuts := row9477Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206743370393976)) (t := box9477_1_gram0)
    box9477_1_start_eq box9477_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
