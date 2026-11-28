module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9477Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9477Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9477 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9477_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9477Pattern row9477Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box9477_4_start : Option (Grid 12) := box9477_4_startRows.map Grid.ofRows
private theorem box9477_4_start_eq : (some (angleStart row9477Pattern row9477Cuts (208221114021707, 208590549928640))) = box9477_4_start := by decide +kernel

private def box9477_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_4_start.bind (run row9477Orientation.signs 31 0x86baa6b840314380431086baa6b840314380431086baa6b840314380431086baa6b840314380431086baa6b840314380431086baa6b886a4604240212140))).map Grid.toRows)
private def box9477_4_gram0_run0 : Option (Grid 12) := box9477_4_gram0_run0Rows.map Grid.ofRows
private theorem box9477_4_gram0_run0_eq : (box9477_4_start.bind (run row9477Orientation.signs 31 0x86baa6b840314380431086baa6b840314380431086baa6b840314380431086baa6b840314380431086baa6b840314380431086baa6b886a4604240212140)) = box9477_4_gram0_run0 := by decide +kernel

private theorem box9477_4_gram0_run : box9477_4_start.bind (run row9477Orientation.signs 31 0x86baa6b840314380431086baa6b840314380431086baa6b840314380431086baa6b840314380431086baa6b840314380431086baa6b886a4604240212140) = box9477_4_gram0_run0 :=
  box9477_4_gram0_run0_eq

private def box9477_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_4_gram0_run0 0 0 4 7 (-127661292445467) false).map Grid.toRows)
private def box9477_4_gram0_left : Option (Grid 12) := box9477_4_gram0_leftRows.map Grid.ofRows
private theorem box9477_4_gram0_left_eq : splitChild? row9477Orientation.signs box9477_4_gram0_run0 0 0 4 7 (-127661292445467) false = box9477_4_gram0_left := by decide +kernel

private def box9477_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_4_gram0_run0 0 0 4 7 (-127661292445467) true).map Grid.toRows)
private def box9477_4_gram0_right : Option (Grid 12) := box9477_4_gram0_rightRows.map Grid.ofRows
private theorem box9477_4_gram0_right_eq : splitChild? row9477Orientation.signs box9477_4_gram0_run0 0 0 4 7 (-127661292445467) true = box9477_4_gram0_right := by decide +kernel

private def box9477_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_4_gram0_left.bind (run row9477Orientation.signs 32 0x30baa3b8a0b8b084a0434382b362b062a342804260426032a0b1b231b03140316321b4804380b130213043103210a4b840b882b621b686b4b184b084a183b0628642a342b1326032b4802130321021b6b284b184b084b062b432b13260322130321082b621b6b284b184b1728642b43282402130321086baa6b8729882b621b6b284b184b1728642b4324031438082402130321086baa6b8729882b621b6b243b17272618231403143802130321086baa6b8729821b6b2438231403143803240214086baa6b821b6b184b243803140314380324086baa6b8b48781744371874182414031438043103210))).map Grid.toRows)
private def box9477_4_gram1_run0 : Option (Grid 12) := box9477_4_gram1_run0Rows.map Grid.ofRows
private theorem box9477_4_gram1_run0_eq : (box9477_4_gram0_left.bind (run row9477Orientation.signs 32 0x30baa3b8a0b8b084a0434382b362b062a342804260426032a0b1b231b03140316321b4804380b130213043103210a4b840b882b621b686b4b184b084a183b0628642a342b1326032b4802130321021b6b284b184b084b062b432b13260322130321082b621b6b284b184b1728642b43282402130321086baa6b8729882b621b6b284b184b1728642b4324031438082402130321086baa6b8729882b621b6b243b17272618231403143802130321086baa6b8729821b6b2438231403143803240214086baa6b821b6b184b243803140314380324086baa6b8b48781744371874182414031438043103210)) = box9477_4_gram1_run0 := by decide +kernel

private def box9477_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_4_gram1_run0.bind (run row9477Orientation.signs 32 0x30baa3b8a0b8b084a0434382b362b062a342804260426032a0b1b231b03140316321b4804380b130213043103210a4b840b882b621b686b4b184b084a183b0628642a342b1326032b4802130321021b6b284b184b084b062b432b13260322130321082b621b6b284b184b1728642b43282402130321086baa6b8729882b621b6b284b184b1728642b4324031438082402130321086baa6b8729882b621b6b243b1727261823140314380))).map Grid.toRows)
private def box9477_4_gram1_run32 : Option (Grid 12) := box9477_4_gram1_run32Rows.map Grid.ofRows
private theorem box9477_4_gram1_run32_eq : (box9477_4_gram1_run0.bind (run row9477Orientation.signs 32 0x30baa3b8a0b8b084a0434382b362b062a342804260426032a0b1b231b03140316321b4804380b130213043103210a4b840b882b621b686b4b184b084a183b0628642a342b1326032b4802130321021b6b284b184b084b062b432b13260322130321082b621b6b284b184b1728642b43282402130321086baa6b8729882b621b6b284b184b1728642b4324031438082402130321086baa6b8729882b621b6b243b1727261823140314380)) = box9477_4_gram1_run32 := by decide +kernel

private def box9477_4_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_4_gram1_run32.bind (run row9477Orientation.signs 32 0x30baa3b8a0b8b084a0434382b362b062a342804260426032a0b1b231b03140316321b4804380b130213043103210a4b840b882b621b686b4b184b084a183b0628642a342b1326032b4802130321021b6b284b184b084b062b432b13260322130321082b621b6b284b184))).map Grid.toRows)
private def box9477_4_gram1_run64 : Option (Grid 12) := box9477_4_gram1_run64Rows.map Grid.ofRows
private theorem box9477_4_gram1_run64_eq : (box9477_4_gram1_run32.bind (run row9477Orientation.signs 32 0x30baa3b8a0b8b084a0434382b362b062a342804260426032a0b1b231b03140316321b4804380b130213043103210a4b840b882b621b686b4b184b084a183b0628642a342b1326032b4802130321021b6b284b184b084b062b432b13260322130321082b621b6b284b184)) = box9477_4_gram1_run64 := by decide +kernel

private def box9477_4_gram1_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_4_gram1_run64.bind (run row9477Orientation.signs 21 0x30baa3b8a0b8b084a0434382b362b062a342804260426032a0b1b231b03140316321b4804380b1302130))).map Grid.toRows)
private def box9477_4_gram1_run96 : Option (Grid 12) := box9477_4_gram1_run96Rows.map Grid.ofRows
private theorem box9477_4_gram1_run96_eq : (box9477_4_gram1_run64.bind (run row9477Orientation.signs 21 0x30baa3b8a0b8b084a0434382b362b062a342804260426032a0b1b231b03140316321b4804380b1302130)) = box9477_4_gram1_run96 := by decide +kernel

private theorem box9477_4_gram1_run : box9477_4_gram0_left.bind (run row9477Orientation.signs 117 0x30baa3b8a0b8b084a0434382b362b062a342804260426032a0b1b231b03140316321b4804380b130213043103210a4b840b882b621b686b4b184b084a183b0628642a342b1326032b4802130321021b6b284b184b084b062b432b13260322130321082b621b6b284b184b1728642b43282402130321086baa6b8729882b621b6b284b184b1728642b4324031438082402130321086baa6b8729882b621b6b243b17272618231403143802130321086baa6b8729821b6b2438231403143803240214086baa6b821b6b184b243803140314380324086baa6b8b48781744371874182414031438043103210) = box9477_4_gram1_run96 :=
  run_from_eq row9477Orientation.signs 32 85 0x30baa3b8a0b8b084a0434382b362b062a342804260426032a0b1b231b03140316321b4804380b130213043103210a4b840b882b621b686b4b184b084a183b0628642a342b1326032b4802130321021b6b284b184b084b062b432b13260322130321082b621b6b284b184b1728642b43282402130321086baa6b8729882b621b6b284b184b1728642b4324031438082402130321086baa6b8729882b621b6b243b17272618231403143802130321086baa6b8729821b6b2438231403143803240214086baa6b821b6b184b243803140314380324086baa6b8b48781744371874182414031438043103210 box9477_4_gram1_run0_eq (run_from_eq row9477Orientation.signs 32 53 0x30baa3b8a0b8b084a0434382b362b062a342804260426032a0b1b231b03140316321b4804380b130213043103210a4b840b882b621b686b4b184b084a183b0628642a342b1326032b4802130321021b6b284b184b084b062b432b13260322130321082b621b6b284b184b1728642b43282402130321086baa6b8729882b621b6b284b184b1728642b4324031438082402130321086baa6b8729882b621b6b243b1727261823140314380 box9477_4_gram1_run32_eq (run_from_eq row9477Orientation.signs 32 21 0x30baa3b8a0b8b084a0434382b362b062a342804260426032a0b1b231b03140316321b4804380b130213043103210a4b840b882b621b686b4b184b084a183b0628642a342b1326032b4802130321021b6b284b184b084b062b432b13260322130321082b621b6b284b184 box9477_4_gram1_run64_eq (box9477_4_gram1_run96_eq)))

def box9477_4_gram1 : Tree 12 := .close 117 0x30baa3b8a0b8b084a0434382b362b062a342804260426032a0b1b231b03140316321b4804380b130213043103210a4b840b882b621b686b4b184b084a183b0628642a342b1326032b4802130321021b6b284b184b084b062b432b13260322130321082b621b6b284b184b1728642b43282402130321086baa6b8729882b621b6b284b184b1728642b4324031438082402130321086baa6b8729882b621b6b243b17272618231403143802130321086baa6b8729821b6b2438231403143803240214086baa6b821b6b184b243803140314380324086baa6b8b48781744371874182414031438043103210
private theorem box9477_4_gram1_checked : box9477_4_gram1.checkToFrom row9477Orientation.signs (fun _ => false) box9477_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box9477_4_gram1_run (by decide +kernel)

private def box9477_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_4_gram0_right.bind (run row9477Orientation.signs 2 0x32108241))).map Grid.toRows)
private def box9477_4_gram2_run0 : Option (Grid 12) := box9477_4_gram2_run0Rows.map Grid.ofRows
private theorem box9477_4_gram2_run0_eq : (box9477_4_gram0_right.bind (run row9477Orientation.signs 2 0x32108241)) = box9477_4_gram2_run0 := by decide +kernel

private theorem box9477_4_gram2_run : box9477_4_gram0_right.bind (run row9477Orientation.signs 2 0x32108241) = box9477_4_gram2_run0 :=
  box9477_4_gram2_run0_eq

private def box9477_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_4_gram2_run0 0 0 3 4 (98204835595850) false).map Grid.toRows)
private def box9477_4_gram2_left : Option (Grid 12) := box9477_4_gram2_leftRows.map Grid.ofRows
private theorem box9477_4_gram2_left_eq : splitChild? row9477Orientation.signs box9477_4_gram2_run0 0 0 3 4 (98204835595850) false = box9477_4_gram2_left := by decide +kernel

private def box9477_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_4_gram2_run0 0 0 3 4 (98204835595850) true).map Grid.toRows)
private def box9477_4_gram2_right : Option (Grid 12) := box9477_4_gram2_rightRows.map Grid.ofRows
private theorem box9477_4_gram2_right_eq : splitChild? row9477Orientation.signs box9477_4_gram2_run0 0 0 3 4 (98204835595850) true = box9477_4_gram2_right := by decide +kernel

private def box9477_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_4_gram2_left.bind (run row9477Orientation.signs 32 0x80baa0b8b084a043b062a04280426042a03260324031b4803210a4b8a2b842b882b621b64276b284b184b084a2437492b172b0628642a342b4327261438082402130321086baa6b8729882b621b6b284b18460848642b4324031438082403240213086baa6b882b6b243b4328231403143803240214081434031))).map Grid.toRows)
private def box9477_4_gram3_run0 : Option (Grid 12) := box9477_4_gram3_run0Rows.map Grid.ofRows
private theorem box9477_4_gram3_run0_eq : (box9477_4_gram2_left.bind (run row9477Orientation.signs 32 0x80baa0b8b084a043b062a04280426042a03260324031b4803210a4b8a2b842b882b621b64276b284b184b084a2437492b172b0628642a342b4327261438082402130321086baa6b8729882b621b6b284b18460848642b4324031438082403240213086baa6b882b6b243b4328231403143803240214081434031)) = box9477_4_gram3_run0 := by decide +kernel

private def box9477_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_4_gram3_run0.bind (run row9477Orientation.signs 29 0x80baa0b8b084a043b062a04280426042a03260324031b4803210a4b8a2b842b882b621b64276b284b184b084a2437492b172b0628642a342b432))).map Grid.toRows)
private def box9477_4_gram3_run32 : Option (Grid 12) := box9477_4_gram3_run32Rows.map Grid.ofRows
private theorem box9477_4_gram3_run32_eq : (box9477_4_gram3_run0.bind (run row9477Orientation.signs 29 0x80baa0b8b084a043b062a04280426042a03260324031b4803210a4b8a2b842b882b621b64276b284b184b084a2437492b172b0628642a342b432)) = box9477_4_gram3_run32 := by decide +kernel

private theorem box9477_4_gram3_run : box9477_4_gram2_left.bind (run row9477Orientation.signs 61 0x80baa0b8b084a043b062a04280426042a03260324031b4803210a4b8a2b842b882b621b64276b284b184b084a2437492b172b0628642a342b4327261438082402130321086baa6b8729882b621b6b284b18460848642b4324031438082403240213086baa6b882b6b243b4328231403143803240214081434031) = box9477_4_gram3_run32 :=
  run_from_eq row9477Orientation.signs 32 29 0x80baa0b8b084a043b062a04280426042a03260324031b4803210a4b8a2b842b882b621b64276b284b184b084a2437492b172b0628642a342b4327261438082402130321086baa6b8729882b621b6b284b18460848642b4324031438082403240213086baa6b882b6b243b4328231403143803240214081434031 box9477_4_gram3_run0_eq (box9477_4_gram3_run32_eq)

def box9477_4_gram3 : Tree 12 := .close 61 0x80baa0b8b084a043b062a04280426042a03260324031b4803210a4b8a2b842b882b621b64276b284b184b084a2437492b172b0628642a342b4327261438082402130321086baa6b8729882b621b6b284b18460848642b4324031438082403240213086baa6b882b6b243b4328231403143803240214081434031
private theorem box9477_4_gram3_checked : box9477_4_gram3.checkToFrom row9477Orientation.signs (fun _ => false) box9477_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box9477_4_gram3_run (by decide +kernel)

private def box9477_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_4_gram2_right.bind (run row9477Orientation.signs 8 0x312032b6b24321436342324043104031))).map Grid.toRows)
private def box9477_4_gram4_run0 : Option (Grid 12) := box9477_4_gram4_run0Rows.map Grid.ofRows
private theorem box9477_4_gram4_run0_eq : (box9477_4_gram2_right.bind (run row9477Orientation.signs 8 0x312032b6b24321436342324043104031)) = box9477_4_gram4_run0 := by decide +kernel

private theorem box9477_4_gram4_run : box9477_4_gram2_right.bind (run row9477Orientation.signs 8 0x312032b6b24321436342324043104031) = box9477_4_gram4_run0 :=
  box9477_4_gram4_run0_eq

def box9477_4_gram4 : Tree 12 := .close 8 0x312032b6b24321436342324043104031
private theorem box9477_4_gram4_checked : box9477_4_gram4.checkToFrom row9477Orientation.signs (fun _ => false) box9477_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box9477_4_gram4_run (by decide +kernel)

def box9477_4_gram2 : Tree 12 := .split 2 0x32108241 3 4 (98204835595850) box9477_4_gram3 box9477_4_gram4
private theorem box9477_4_gram2_checked : box9477_4_gram2.checkToFrom row9477Orientation.signs (fun _ => false) box9477_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box9477_4_gram2_run box9477_4_gram2_left_eq box9477_4_gram2_right_eq box9477_4_gram3_checked box9477_4_gram4_checked

def box9477_4_gram0 : Tree 12 := .split 31 0x86baa6b840314380431086baa6b840314380431086baa6b840314380431086baa6b840314380431086baa6b840314380431086baa6b886a4604240212140 4 7 (-127661292445467) box9477_4_gram1 box9477_4_gram2
private theorem box9477_4_gram0_checked : box9477_4_gram0.checkToFrom row9477Orientation.signs (fun _ => false) box9477_4_start = true :=
  Tree.checkToFrom_split_eq box9477_4_gram0_run box9477_4_gram0_left_eq box9477_4_gram0_right_eq box9477_4_gram1_checked box9477_4_gram2_checked

def box9477_4 : CoherenceTree 12 := .box box9477_4_gram0

theorem box9477_4_checked : box9477_4.withAngles row9477Pattern row9477Orientation.signs row9477Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9477Pattern) (s := row9477Orientation.signs) (cuts := row9477Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box9477_4_gram0)
    box9477_4_start_eq box9477_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
