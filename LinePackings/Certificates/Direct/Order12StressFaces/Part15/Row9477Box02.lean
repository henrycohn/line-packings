module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9477Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9477Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9477 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9477_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9477Pattern row9477Cuts (206743370393976, 207482242207841)))).map Grid.toRows)
private def box9477_2_start : Option (Grid 12) := box9477_2_startRows.map Grid.ofRows
private theorem box9477_2_start_eq : (some (angleStart row9477Pattern row9477Cuts (206743370393976, 207482242207841))) = box9477_2_start := by decide +kernel

private def box9477_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_2_start.bind (run row9477Orientation.signs 2 0x86a44021))).map Grid.toRows)
private def box9477_2_gram0_run0 : Option (Grid 12) := box9477_2_gram0_run0Rows.map Grid.ofRows
private theorem box9477_2_gram0_run0_eq : (box9477_2_start.bind (run row9477Orientation.signs 2 0x86a44021)) = box9477_2_gram0_run0 := by decide +kernel

private theorem box9477_2_gram0_run : box9477_2_start.bind (run row9477Orientation.signs 2 0x86a44021) = box9477_2_gram0_run0 :=
  box9477_2_gram0_run0_eq

private def box9477_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_2_gram0_run0 0 0 4 7 (-121939734352565) false).map Grid.toRows)
private def box9477_2_gram0_left : Option (Grid 12) := box9477_2_gram0_leftRows.map Grid.ofRows
private theorem box9477_2_gram0_left_eq : splitChild? row9477Orientation.signs box9477_2_gram0_run0 0 0 4 7 (-121939734352565) false = box9477_2_gram0_left := by decide +kernel

private def box9477_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_2_gram0_run0 0 0 4 7 (-121939734352565) true).map Grid.toRows)
private def box9477_2_gram0_right : Option (Grid 12) := box9477_2_gram0_rightRows.map Grid.ofRows
private theorem box9477_2_gram0_right_eq : splitChild? row9477Orientation.signs box9477_2_gram0_run0 0 0 4 7 (-121939734352565) true = box9477_2_gram0_right := by decide +kernel

private def box9477_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_2_gram0_left.bind (run row9477Orientation.signs 15 0x8241213086ba3240a6b84031438040314380321081744371403143802140))).map Grid.toRows)
private def box9477_2_gram1_run0 : Option (Grid 12) := box9477_2_gram1_run0Rows.map Grid.ofRows
private theorem box9477_2_gram1_run0_eq : (box9477_2_gram0_left.bind (run row9477Orientation.signs 15 0x8241213086ba3240a6b84031438040314380321081744371403143802140)) = box9477_2_gram1_run0 := by decide +kernel

private theorem box9477_2_gram1_run : box9477_2_gram0_left.bind (run row9477Orientation.signs 15 0x8241213086ba3240a6b84031438040314380321081744371403143802140) = box9477_2_gram1_run0 :=
  box9477_2_gram1_run0_eq

private def box9477_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_2_gram1_run0 0 0 3 4 (85977753350465) false).map Grid.toRows)
private def box9477_2_gram1_left : Option (Grid 12) := box9477_2_gram1_leftRows.map Grid.ofRows
private theorem box9477_2_gram1_left_eq : splitChild? row9477Orientation.signs box9477_2_gram1_run0 0 0 3 4 (85977753350465) false = box9477_2_gram1_left := by decide +kernel

private def box9477_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_2_gram1_run0 0 0 3 4 (85977753350465) true).map Grid.toRows)
private def box9477_2_gram1_right : Option (Grid 12) := box9477_2_gram1_rightRows.map Grid.ofRows
private theorem box9477_2_gram1_right_eq : splitChild? row9477Orientation.signs box9477_2_gram1_run0 0 0 3 4 (85977753350465) true = box9477_2_gram1_right := by decide +kernel

private def box9477_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_2_gram1_left.bind (run row9477Orientation.signs 32 0x10b3b183b362b06263426042b132438042802130321082baa2b882b621b6b1846084b243a2438642b4324031438082403240213086baa6b882b64083b2438143804382313240))).map Grid.toRows)
private def box9477_2_gram2_run0 : Option (Grid 12) := box9477_2_gram2_run0Rows.map Grid.ofRows
private theorem box9477_2_gram2_run0_eq : (box9477_2_gram1_left.bind (run row9477Orientation.signs 32 0x10b3b183b362b06263426042b132438042802130321082baa2b882b621b6b1846084b243a2438642b4324031438082403240213086baa6b882b64083b2438143804382313240)) = box9477_2_gram2_run0 := by decide +kernel

private def box9477_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_2_gram2_run0.bind (run row9477Orientation.signs 3 0x10b3b183b362))).map Grid.toRows)
private def box9477_2_gram2_run32 : Option (Grid 12) := box9477_2_gram2_run32Rows.map Grid.ofRows
private theorem box9477_2_gram2_run32_eq : (box9477_2_gram2_run0.bind (run row9477Orientation.signs 3 0x10b3b183b362)) = box9477_2_gram2_run32 := by decide +kernel

private theorem box9477_2_gram2_run : box9477_2_gram1_left.bind (run row9477Orientation.signs 35 0x10b3b183b362b06263426042b132438042802130321082baa2b882b621b6b1846084b243a2438642b4324031438082403240213086baa6b882b64083b2438143804382313240) = box9477_2_gram2_run32 :=
  run_from_eq row9477Orientation.signs 32 3 0x10b3b183b362b06263426042b132438042802130321082baa2b882b621b6b1846084b243a2438642b4324031438082403240213086baa6b882b64083b2438143804382313240 box9477_2_gram2_run0_eq (box9477_2_gram2_run32_eq)

def box9477_2_gram2 : Tree 12 := .close 35 0x10b3b183b362b06263426042b132438042802130321082baa2b882b621b6b1846084b243a2438642b4324031438082403240213086baa6b882b64083b2438143804382313240
private theorem box9477_2_gram2_checked : box9477_2_gram2.checkToFrom row9477Orientation.signs (fun _ => false) box9477_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box9477_2_gram2_run (by decide +kernel)

private def box9477_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_2_gram1_right.bind (run row9477Orientation.signs 1 0x7043))).map Grid.toRows)
private def box9477_2_gram3_run0 : Option (Grid 12) := box9477_2_gram3_run0Rows.map Grid.ofRows
private theorem box9477_2_gram3_run0_eq : (box9477_2_gram1_right.bind (run row9477Orientation.signs 1 0x7043)) = box9477_2_gram3_run0 := by decide +kernel

private theorem box9477_2_gram3_run : box9477_2_gram1_right.bind (run row9477Orientation.signs 1 0x7043) = box9477_2_gram3_run0 :=
  box9477_2_gram3_run0_eq

def box9477_2_gram3 : Tree 12 := .close 1 0x7043
private theorem box9477_2_gram3_checked : box9477_2_gram3.checkToFrom row9477Orientation.signs (fun _ => false) box9477_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box9477_2_gram3_run (by decide +kernel)

def box9477_2_gram1 : Tree 12 := .split 15 0x8241213086ba3240a6b84031438040314380321081744371403143802140 3 4 (85977753350465) box9477_2_gram2 box9477_2_gram3
private theorem box9477_2_gram1_checked : box9477_2_gram1.checkToFrom row9477Orientation.signs (fun _ => false) box9477_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box9477_2_gram1_run box9477_2_gram1_left_eq box9477_2_gram1_right_eq box9477_2_gram2_checked box9477_2_gram3_checked

private def box9477_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_2_gram0_right.bind (run row9477Orientation.signs 32 0x86baa6b8403143804310321086baa6b88241403143802140431086baa6b840314380431086baa6b840314380431086baa6b840314380431086baa6b840314380431086baa6b840314380431040314380))).map Grid.toRows)
private def box9477_2_gram4_run0 : Option (Grid 12) := box9477_2_gram4_run0Rows.map Grid.ofRows
private theorem box9477_2_gram4_run0_eq : (box9477_2_gram0_right.bind (run row9477Orientation.signs 32 0x86baa6b8403143804310321086baa6b88241403143802140431086baa6b840314380431086baa6b840314380431086baa6b840314380431086baa6b840314380431086baa6b840314380431040314380)) = box9477_2_gram4_run0 := by decide +kernel

private def box9477_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_2_gram4_run0.bind (run row9477Orientation.signs 8 0x86baa6b8403143804310321086baa6b8))).map Grid.toRows)
private def box9477_2_gram4_run32 : Option (Grid 12) := box9477_2_gram4_run32Rows.map Grid.ofRows
private theorem box9477_2_gram4_run32_eq : (box9477_2_gram4_run0.bind (run row9477Orientation.signs 8 0x86baa6b8403143804310321086baa6b8)) = box9477_2_gram4_run32 := by decide +kernel

private theorem box9477_2_gram4_run : box9477_2_gram0_right.bind (run row9477Orientation.signs 40 0x86baa6b8403143804310321086baa6b88241403143802140431086baa6b840314380431086baa6b840314380431086baa6b840314380431086baa6b840314380431086baa6b840314380431040314380) = box9477_2_gram4_run32 :=
  run_from_eq row9477Orientation.signs 32 8 0x86baa6b8403143804310321086baa6b88241403143802140431086baa6b840314380431086baa6b840314380431086baa6b840314380431086baa6b840314380431086baa6b840314380431040314380 box9477_2_gram4_run0_eq (box9477_2_gram4_run32_eq)

private def box9477_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_2_gram4_run32 0 0 3 4 (97671922651406) false).map Grid.toRows)
private def box9477_2_gram4_left : Option (Grid 12) := box9477_2_gram4_leftRows.map Grid.ofRows
private theorem box9477_2_gram4_left_eq : splitChild? row9477Orientation.signs box9477_2_gram4_run32 0 0 3 4 (97671922651406) false = box9477_2_gram4_left := by decide +kernel

private def box9477_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_2_gram4_run32 0 0 3 4 (97671922651406) true).map Grid.toRows)
private def box9477_2_gram4_right : Option (Grid 12) := box9477_2_gram4_rightRows.map Grid.ofRows
private theorem box9477_2_gram4_right_eq : splitChild? row9477Orientation.signs box9477_2_gram4_run32 0 0 3 4 (97671922651406) true = box9477_2_gram4_right := by decide +kernel

private def box9477_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_2_gram4_left.bind (run row9477Orientation.signs 32 0x80baa0b8b084a043b062a0428042a03260324031b48043803210a4b8a2b842b882b621b6b284b184b084b172b0628642a342b4326032b2314031438082402130321086baa6b8729882b621b6b184a24381438642b4324031438082402130321086baa6b882b621b6b184b2438143b4328231403143803240214086baa6b8b2438143403143803240))).map Grid.toRows)
private def box9477_2_gram5_run0 : Option (Grid 12) := box9477_2_gram5_run0Rows.map Grid.ofRows
private theorem box9477_2_gram5_run0_eq : (box9477_2_gram4_left.bind (run row9477Orientation.signs 32 0x80baa0b8b084a043b062a0428042a03260324031b48043803210a4b8a2b842b882b621b6b284b184b084b172b0628642a342b4326032b2314031438082402130321086baa6b8729882b621b6b184a24381438642b4324031438082402130321086baa6b882b621b6b184b2438143b4328231403143803240214086baa6b8b2438143403143803240)) = box9477_2_gram5_run0 := by decide +kernel

private def box9477_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_2_gram5_run0.bind (run row9477Orientation.signs 32 0x80baa0b8b084a043b062a0428042a03260324031b48043803210a4b8a2b842b882b621b6b284b184b084b172b0628642a342b4326032b2314031438082402130321086baa6b87298))).map Grid.toRows)
private def box9477_2_gram5_run32 : Option (Grid 12) := box9477_2_gram5_run32Rows.map Grid.ofRows
private theorem box9477_2_gram5_run32_eq : (box9477_2_gram5_run0.bind (run row9477Orientation.signs 32 0x80baa0b8b084a043b062a0428042a03260324031b48043803210a4b8a2b842b882b621b6b284b184b084b172b0628642a342b4326032b2314031438082402130321086baa6b87298)) = box9477_2_gram5_run32 := by decide +kernel

private def box9477_2_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_2_gram5_run32.bind (run row9477Orientation.signs 4 0x80baa0b8b084a043))).map Grid.toRows)
private def box9477_2_gram5_run64 : Option (Grid 12) := box9477_2_gram5_run64Rows.map Grid.ofRows
private theorem box9477_2_gram5_run64_eq : (box9477_2_gram5_run32.bind (run row9477Orientation.signs 4 0x80baa0b8b084a043)) = box9477_2_gram5_run64 := by decide +kernel

private theorem box9477_2_gram5_run : box9477_2_gram4_left.bind (run row9477Orientation.signs 68 0x80baa0b8b084a043b062a0428042a03260324031b48043803210a4b8a2b842b882b621b6b284b184b084b172b0628642a342b4326032b2314031438082402130321086baa6b8729882b621b6b184a24381438642b4324031438082402130321086baa6b882b621b6b184b2438143b4328231403143803240214086baa6b8b2438143403143803240) = box9477_2_gram5_run64 :=
  run_from_eq row9477Orientation.signs 32 36 0x80baa0b8b084a043b062a0428042a03260324031b48043803210a4b8a2b842b882b621b6b284b184b084b172b0628642a342b4326032b2314031438082402130321086baa6b8729882b621b6b184a24381438642b4324031438082402130321086baa6b882b621b6b184b2438143b4328231403143803240214086baa6b8b2438143403143803240 box9477_2_gram5_run0_eq (run_from_eq row9477Orientation.signs 32 4 0x80baa0b8b084a043b062a0428042a03260324031b48043803210a4b8a2b842b882b621b6b284b184b084b172b0628642a342b4326032b2314031438082402130321086baa6b87298 box9477_2_gram5_run32_eq (box9477_2_gram5_run64_eq))

def box9477_2_gram5 : Tree 12 := .close 68 0x80baa0b8b084a043b062a0428042a03260324031b48043803210a4b8a2b842b882b621b6b284b184b084b172b0628642a342b4326032b2314031438082402130321086baa6b8729882b621b6b184a24381438642b4324031438082402130321086baa6b882b621b6b184b2438143b4328231403143803240214086baa6b8b2438143403143803240
private theorem box9477_2_gram5_checked : box9477_2_gram5.checkToFrom row9477Orientation.signs (fun _ => false) box9477_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box9477_2_gram5_run (by decide +kernel)

private def box9477_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_2_gram4_right.bind (run row9477Orientation.signs 8 0x312032b6b24321436342324043104031))).map Grid.toRows)
private def box9477_2_gram6_run0 : Option (Grid 12) := box9477_2_gram6_run0Rows.map Grid.ofRows
private theorem box9477_2_gram6_run0_eq : (box9477_2_gram4_right.bind (run row9477Orientation.signs 8 0x312032b6b24321436342324043104031)) = box9477_2_gram6_run0 := by decide +kernel

private theorem box9477_2_gram6_run : box9477_2_gram4_right.bind (run row9477Orientation.signs 8 0x312032b6b24321436342324043104031) = box9477_2_gram6_run0 :=
  box9477_2_gram6_run0_eq

def box9477_2_gram6 : Tree 12 := .close 8 0x312032b6b24321436342324043104031
private theorem box9477_2_gram6_checked : box9477_2_gram6.checkToFrom row9477Orientation.signs (fun _ => false) box9477_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box9477_2_gram6_run (by decide +kernel)

def box9477_2_gram4 : Tree 12 := .split 40 0x86baa6b8403143804310321086baa6b88241403143802140431086baa6b840314380431086baa6b840314380431086baa6b840314380431086baa6b840314380431086baa6b840314380431040314380 3 4 (97671922651406) box9477_2_gram5 box9477_2_gram6
private theorem box9477_2_gram4_checked : box9477_2_gram4.checkToFrom row9477Orientation.signs (fun _ => false) box9477_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box9477_2_gram4_run box9477_2_gram4_left_eq box9477_2_gram4_right_eq box9477_2_gram5_checked box9477_2_gram6_checked

def box9477_2_gram0 : Tree 12 := .split 2 0x86a44021 4 7 (-121939734352565) box9477_2_gram1 box9477_2_gram4
private theorem box9477_2_gram0_checked : box9477_2_gram0.checkToFrom row9477Orientation.signs (fun _ => false) box9477_2_start = true :=
  Tree.checkToFrom_split_eq box9477_2_gram0_run box9477_2_gram0_left_eq box9477_2_gram0_right_eq box9477_2_gram1_checked box9477_2_gram4_checked

def box9477_2 : CoherenceTree 12 := .box box9477_2_gram0

theorem box9477_2_checked : box9477_2.withAngles row9477Pattern row9477Orientation.signs row9477Cuts
    (fun _ _ => false) (206743370393976, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9477Pattern) (s := row9477Orientation.signs) (cuts := row9477Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207482242207841)) (t := box9477_2_gram0)
    box9477_2_start_eq box9477_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
