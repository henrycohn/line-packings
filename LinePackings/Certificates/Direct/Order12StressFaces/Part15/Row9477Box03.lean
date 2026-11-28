module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9477Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9477Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9477 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9477_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9477Pattern row9477Cuts (207482242207841, 208221114021707)))).map Grid.toRows)
private def box9477_3_start : Option (Grid 12) := box9477_3_startRows.map Grid.ofRows
private theorem box9477_3_start_eq : (some (angleStart row9477Pattern row9477Cuts (207482242207841, 208221114021707))) = box9477_3_start := by decide +kernel

private def box9477_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_3_start.bind (run row9477Orientation.signs 1 0x86a4))).map Grid.toRows)
private def box9477_3_gram0_run0 : Option (Grid 12) := box9477_3_gram0_run0Rows.map Grid.ofRows
private theorem box9477_3_gram0_run0_eq : (box9477_3_start.bind (run row9477Orientation.signs 1 0x86a4)) = box9477_3_gram0_run0 := by decide +kernel

private theorem box9477_3_gram0_run : box9477_3_start.bind (run row9477Orientation.signs 1 0x86a4) = box9477_3_gram0_run0 :=
  box9477_3_gram0_run0_eq

private def box9477_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_3_gram0_run0 0 0 4 7 (-125091446009657) false).map Grid.toRows)
private def box9477_3_gram0_left : Option (Grid 12) := box9477_3_gram0_leftRows.map Grid.ofRows
private theorem box9477_3_gram0_left_eq : splitChild? row9477Orientation.signs box9477_3_gram0_run0 0 0 4 7 (-125091446009657) false = box9477_3_gram0_left := by decide +kernel

private def box9477_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_3_gram0_run0 0 0 4 7 (-125091446009657) true).map Grid.toRows)
private def box9477_3_gram0_right : Option (Grid 12) := box9477_3_gram0_rightRows.map Grid.ofRows
private theorem box9477_3_gram0_right_eq : splitChild? row9477Orientation.signs box9477_3_gram0_run0 0 0 4 7 (-125091446009657) true = box9477_3_gram0_right := by decide +kernel

private def box9477_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_3_gram0_left.bind (run row9477Orientation.signs 20 0x86ba81744380a6b84031438040314380214086baa6b88241403143802140321086baa6b843714031))).map Grid.toRows)
private def box9477_3_gram1_run0 : Option (Grid 12) := box9477_3_gram1_run0Rows.map Grid.ofRows
private theorem box9477_3_gram1_run0_eq : (box9477_3_gram0_left.bind (run row9477Orientation.signs 20 0x86ba81744380a6b84031438040314380214086baa6b88241403143802140321086baa6b843714031)) = box9477_3_gram1_run0 := by decide +kernel

private theorem box9477_3_gram1_run : box9477_3_gram0_left.bind (run row9477Orientation.signs 20 0x86ba81744380a6b84031438040314380214086baa6b88241403143802140321086baa6b843714031) = box9477_3_gram1_run0 :=
  box9477_3_gram1_run0_eq

private def box9477_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_3_gram1_run0 0 0 3 4 (84895890975679) false).map Grid.toRows)
private def box9477_3_gram1_left : Option (Grid 12) := box9477_3_gram1_leftRows.map Grid.ofRows
private theorem box9477_3_gram1_left_eq : splitChild? row9477Orientation.signs box9477_3_gram1_run0 0 0 3 4 (84895890975679) false = box9477_3_gram1_left := by decide +kernel

private def box9477_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_3_gram1_run0 0 0 3 4 (84895890975679) true).map Grid.toRows)
private def box9477_3_gram1_right : Option (Grid 12) := box9477_3_gram1_rightRows.map Grid.ofRows
private theorem box9477_3_gram1_right_eq : splitChild? row9477Orientation.signs box9477_3_gram1_run0 0 0 3 4 (84895890975679) true = box9477_3_gram1_right := by decide +kernel

private def box9477_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_3_gram1_left.bind (run row9477Orientation.signs 29 0xa0b8b084a043b062a0426042428082baa2b882b66084b243a24380438642b43243808240324086baa6b882b6a0844083b2438043b43282313240))).map Grid.toRows)
private def box9477_3_gram2_run0 : Option (Grid 12) := box9477_3_gram2_run0Rows.map Grid.ofRows
private theorem box9477_3_gram2_run0_eq : (box9477_3_gram1_left.bind (run row9477Orientation.signs 29 0xa0b8b084a043b062a0426042428082baa2b882b66084b243a24380438642b43243808240324086baa6b882b6a0844083b2438043b43282313240)) = box9477_3_gram2_run0 := by decide +kernel

private theorem box9477_3_gram2_run : box9477_3_gram1_left.bind (run row9477Orientation.signs 29 0xa0b8b084a043b062a0426042428082baa2b882b66084b243a24380438642b43243808240324086baa6b882b6a0844083b2438043b43282313240) = box9477_3_gram2_run0 :=
  box9477_3_gram2_run0_eq

def box9477_3_gram2 : Tree 12 := .close 29 0xa0b8b084a043b062a0426042428082baa2b882b66084b243a24380438642b43243808240324086baa6b882b6a0844083b2438043b43282313240
private theorem box9477_3_gram2_checked : box9477_3_gram2.checkToFrom row9477Orientation.signs (fun _ => false) box9477_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box9477_3_gram2_run (by decide +kernel)

private def box9477_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_3_gram1_right.bind (run row9477Orientation.signs 1 0x7043))).map Grid.toRows)
private def box9477_3_gram3_run0 : Option (Grid 12) := box9477_3_gram3_run0Rows.map Grid.ofRows
private theorem box9477_3_gram3_run0_eq : (box9477_3_gram1_right.bind (run row9477Orientation.signs 1 0x7043)) = box9477_3_gram3_run0 := by decide +kernel

private theorem box9477_3_gram3_run : box9477_3_gram1_right.bind (run row9477Orientation.signs 1 0x7043) = box9477_3_gram3_run0 :=
  box9477_3_gram3_run0_eq

def box9477_3_gram3 : Tree 12 := .close 1 0x7043
private theorem box9477_3_gram3_checked : box9477_3_gram3.checkToFrom row9477Orientation.signs (fun _ => false) box9477_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box9477_3_gram3_run (by decide +kernel)

def box9477_3_gram1 : Tree 12 := .split 20 0x86ba81744380a6b84031438040314380214086baa6b88241403143802140321086baa6b843714031 3 4 (84895890975679) box9477_3_gram2 box9477_3_gram3
private theorem box9477_3_gram1_checked : box9477_3_gram1.checkToFrom row9477Orientation.signs (fun _ => false) box9477_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box9477_3_gram1_run box9477_3_gram1_left_eq box9477_3_gram1_right_eq box9477_3_gram2_checked box9477_3_gram3_checked

private def box9477_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_3_gram0_right.bind (run row9477Orientation.signs 13 0x86baa6b840314380431086baa6b8403143804310403143804031))).map Grid.toRows)
private def box9477_3_gram4_run0 : Option (Grid 12) := box9477_3_gram4_run0Rows.map Grid.ofRows
private theorem box9477_3_gram4_run0_eq : (box9477_3_gram0_right.bind (run row9477Orientation.signs 13 0x86baa6b840314380431086baa6b8403143804310403143804031)) = box9477_3_gram4_run0 := by decide +kernel

private theorem box9477_3_gram4_run : box9477_3_gram0_right.bind (run row9477Orientation.signs 13 0x86baa6b840314380431086baa6b8403143804310403143804031) = box9477_3_gram4_run0 :=
  box9477_3_gram4_run0_eq

private def box9477_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_3_gram4_run0 0 0 3 4 (99637562496262) false).map Grid.toRows)
private def box9477_3_gram4_left : Option (Grid 12) := box9477_3_gram4_leftRows.map Grid.ofRows
private theorem box9477_3_gram4_left_eq : splitChild? row9477Orientation.signs box9477_3_gram4_run0 0 0 3 4 (99637562496262) false = box9477_3_gram4_left := by decide +kernel

private def box9477_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_3_gram4_run0 0 0 3 4 (99637562496262) true).map Grid.toRows)
private def box9477_3_gram4_right : Option (Grid 12) := box9477_3_gram4_rightRows.map Grid.ofRows
private theorem box9477_3_gram4_right_eq : splitChild? row9477Orientation.signs box9477_3_gram4_run0 0 0 3 4 (99637562496262) true = box9477_3_gram4_right := by decide +kernel

private def box9477_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_3_gram4_left.bind (run row9477Orientation.signs 32 0x428042b840b882b642b686b4b284b06286426032b480321082b621b6b284b184b084b0628642b432b13260322130321086baa6b882b621b6b284b1848642b432b13282402130321086baa6b882b621b6b284b184b1728642b432726140312130321086baa6b8729882b621b6b284b1848642b432438082402130321021b6b184b243b4328231403143803240213086baa6b882b6b2438143b43240314380324086baa6b882414031438021403210))).map Grid.toRows)
private def box9477_3_gram5_run0 : Option (Grid 12) := box9477_3_gram5_run0Rows.map Grid.ofRows
private theorem box9477_3_gram5_run0_eq : (box9477_3_gram4_left.bind (run row9477Orientation.signs 32 0x428042b840b882b642b686b4b284b06286426032b480321082b621b6b284b184b084b0628642b432b13260322130321086baa6b882b621b6b284b1848642b432b13282402130321086baa6b882b621b6b284b184b1728642b432726140312130321086baa6b8729882b621b6b284b1848642b432438082402130321021b6b184b243b4328231403143803240213086baa6b882b6b2438143b43240314380324086baa6b882414031438021403210)) = box9477_3_gram5_run0 := by decide +kernel

private def box9477_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_3_gram5_run0.bind (run row9477Orientation.signs 32 0x428042b840b882b642b686b4b284b06286426032b480321082b621b6b284b184b084b0628642b432b13260322130321086baa6b882b621b6b284b1848642b432b13282402130321086baa6b882b621b6b284b184b1728642b432726140312130321086baa6b8729882b621b6b284))).map Grid.toRows)
private def box9477_3_gram5_run32 : Option (Grid 12) := box9477_3_gram5_run32Rows.map Grid.ofRows
private theorem box9477_3_gram5_run32_eq : (box9477_3_gram5_run0.bind (run row9477Orientation.signs 32 0x428042b840b882b642b686b4b284b06286426032b480321082b621b6b284b184b084b0628642b432b13260322130321086baa6b882b621b6b284b1848642b432b13282402130321086baa6b882b621b6b284b184b1728642b432726140312130321086baa6b8729882b621b6b284)) = box9477_3_gram5_run32 := by decide +kernel

private def box9477_3_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_3_gram5_run32.bind (run row9477Orientation.signs 23 0x428042b840b882b642b686b4b284b06286426032b480321082b621b6b284b184b084b0628642b432b13260322130))).map Grid.toRows)
private def box9477_3_gram5_run64 : Option (Grid 12) := box9477_3_gram5_run64Rows.map Grid.ofRows
private theorem box9477_3_gram5_run64_eq : (box9477_3_gram5_run32.bind (run row9477Orientation.signs 23 0x428042b840b882b642b686b4b284b06286426032b480321082b621b6b284b184b084b0628642b432b13260322130)) = box9477_3_gram5_run64 := by decide +kernel

private theorem box9477_3_gram5_run : box9477_3_gram4_left.bind (run row9477Orientation.signs 87 0x428042b840b882b642b686b4b284b06286426032b480321082b621b6b284b184b084b0628642b432b13260322130321086baa6b882b621b6b284b1848642b432b13282402130321086baa6b882b621b6b284b184b1728642b432726140312130321086baa6b8729882b621b6b284b1848642b432438082402130321021b6b184b243b4328231403143803240213086baa6b882b6b2438143b43240314380324086baa6b882414031438021403210) = box9477_3_gram5_run64 :=
  run_from_eq row9477Orientation.signs 32 55 0x428042b840b882b642b686b4b284b06286426032b480321082b621b6b284b184b084b0628642b432b13260322130321086baa6b882b621b6b284b1848642b432b13282402130321086baa6b882b621b6b284b184b1728642b432726140312130321086baa6b8729882b621b6b284b1848642b432438082402130321021b6b184b243b4328231403143803240213086baa6b882b6b2438143b43240314380324086baa6b882414031438021403210 box9477_3_gram5_run0_eq (run_from_eq row9477Orientation.signs 32 23 0x428042b840b882b642b686b4b284b06286426032b480321082b621b6b284b184b084b0628642b432b13260322130321086baa6b882b621b6b284b1848642b432b13282402130321086baa6b882b621b6b284b184b1728642b432726140312130321086baa6b8729882b621b6b284 box9477_3_gram5_run32_eq (box9477_3_gram5_run64_eq))

def box9477_3_gram5 : Tree 12 := .close 87 0x428042b840b882b642b686b4b284b06286426032b480321082b621b6b284b184b084b0628642b432b13260322130321086baa6b882b621b6b284b1848642b432b13282402130321086baa6b882b621b6b284b184b1728642b432726140312130321086baa6b8729882b621b6b284b1848642b432438082402130321021b6b184b243b4328231403143803240213086baa6b882b6b2438143b43240314380324086baa6b882414031438021403210
private theorem box9477_3_gram5_checked : box9477_3_gram5.checkToFrom row9477Orientation.signs (fun _ => false) box9477_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box9477_3_gram5_run (by decide +kernel)

private def box9477_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_3_gram4_right.bind (run row9477Orientation.signs 10 0x312032b6b24321436342b4323240431040313210))).map Grid.toRows)
private def box9477_3_gram6_run0 : Option (Grid 12) := box9477_3_gram6_run0Rows.map Grid.ofRows
private theorem box9477_3_gram6_run0_eq : (box9477_3_gram4_right.bind (run row9477Orientation.signs 10 0x312032b6b24321436342b4323240431040313210)) = box9477_3_gram6_run0 := by decide +kernel

private theorem box9477_3_gram6_run : box9477_3_gram4_right.bind (run row9477Orientation.signs 10 0x312032b6b24321436342b4323240431040313210) = box9477_3_gram6_run0 :=
  box9477_3_gram6_run0_eq

def box9477_3_gram6 : Tree 12 := .close 10 0x312032b6b24321436342b4323240431040313210
private theorem box9477_3_gram6_checked : box9477_3_gram6.checkToFrom row9477Orientation.signs (fun _ => false) box9477_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box9477_3_gram6_run (by decide +kernel)

def box9477_3_gram4 : Tree 12 := .split 13 0x86baa6b840314380431086baa6b8403143804310403143804031 3 4 (99637562496262) box9477_3_gram5 box9477_3_gram6
private theorem box9477_3_gram4_checked : box9477_3_gram4.checkToFrom row9477Orientation.signs (fun _ => false) box9477_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box9477_3_gram4_run box9477_3_gram4_left_eq box9477_3_gram4_right_eq box9477_3_gram5_checked box9477_3_gram6_checked

def box9477_3_gram0 : Tree 12 := .split 1 0x86a4 4 7 (-125091446009657) box9477_3_gram1 box9477_3_gram4
private theorem box9477_3_gram0_checked : box9477_3_gram0.checkToFrom row9477Orientation.signs (fun _ => false) box9477_3_start = true :=
  Tree.checkToFrom_split_eq box9477_3_gram0_run box9477_3_gram0_left_eq box9477_3_gram0_right_eq box9477_3_gram1_checked box9477_3_gram4_checked

def box9477_3 : CoherenceTree 12 := .box box9477_3_gram0

theorem box9477_3_checked : box9477_3.withAngles row9477Pattern row9477Orientation.signs row9477Cuts
    (fun _ _ => false) (207482242207841, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9477Pattern) (s := row9477Orientation.signs) (cuts := row9477Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 208221114021707)) (t := box9477_3_gram0)
    box9477_3_start_eq box9477_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
