module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9477Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9477Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9477 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9477_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9477Pattern row9477Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box9477_7_start : Option (Grid 12) := box9477_7_startRows.map Grid.ofRows
private theorem box9477_7_start_eq : (some (angleStart row9477Pattern row9477Cuts (209329421742506, 209698857649439))) = box9477_7_start := by decide +kernel

private def box9477_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_7_start.bind (run row9477Orientation.signs 11 0x403143104031438040314380431086a4604240212140))).map Grid.toRows)
private def box9477_7_gram0_run0 : Option (Grid 12) := box9477_7_gram0_run0Rows.map Grid.ofRows
private theorem box9477_7_gram0_run0_eq : (box9477_7_start.bind (run row9477Orientation.signs 11 0x403143104031438040314380431086a4604240212140)) = box9477_7_gram0_run0 := by decide +kernel

private theorem box9477_7_gram0_run : box9477_7_start.bind (run row9477Orientation.signs 11 0x403143104031438040314380431086a4604240212140) = box9477_7_gram0_run0 :=
  box9477_7_gram0_run0_eq

private def box9477_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_7_gram0_run0 0 0 4 7 (-131750805539989) false).map Grid.toRows)
private def box9477_7_gram0_left : Option (Grid 12) := box9477_7_gram0_leftRows.map Grid.ofRows
private theorem box9477_7_gram0_left_eq : splitChild? row9477Orientation.signs box9477_7_gram0_run0 0 0 4 7 (-131750805539989) false = box9477_7_gram0_left := by decide +kernel

private def box9477_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_7_gram0_run0 0 0 4 7 (-131750805539989) true).map Grid.toRows)
private def box9477_7_gram0_right : Option (Grid 12) := box9477_7_gram0_rightRows.map Grid.ofRows
private theorem box9477_7_gram0_right_eq : splitChild? row9477Orientation.signs box9477_7_gram0_run0 0 0 4 7 (-131750805539989) true = box9477_7_gram0_right := by decide +kernel

private def box9477_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_7_gram0_left.bind (run row9477Orientation.signs 32 0x86baa6b882b6b2846084864286baa6b882b6864240314380824086baa6b882b6864286baa6b882b6864286baa6b882b6864240314380824086baa6b882b686baa6b8864240314380824086baa6b8869782b6b284967486424031438082407430869782b696748674403143807430823140314380321021b6b1847083b243874180314031438032403210b4878174437182414031438021404310))).map Grid.toRows)
private def box9477_7_gram1_run0 : Option (Grid 12) := box9477_7_gram1_run0Rows.map Grid.ofRows
private theorem box9477_7_gram1_run0_eq : (box9477_7_gram0_left.bind (run row9477Orientation.signs 32 0x86baa6b882b6b2846084864286baa6b882b6864240314380824086baa6b882b6864286baa6b882b6864286baa6b882b6864240314380824086baa6b882b686baa6b8864240314380824086baa6b8869782b6b284967486424031438082407430869782b696748674403143807430823140314380321021b6b1847083b243874180314031438032403210b4878174437182414031438021404310)) = box9477_7_gram1_run0 := by decide +kernel

private def box9477_7_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_7_gram1_run0.bind (run row9477Orientation.signs 32 0x86baa6b882b6b2846084864286baa6b882b6864240314380824086baa6b882b6864286baa6b882b6864286baa6b882b6864240314380824086baa6b882b686baa6b8864240314380824086baa6b8869782b6b284967486424031))).map Grid.toRows)
private def box9477_7_gram1_run32 : Option (Grid 12) := box9477_7_gram1_run32Rows.map Grid.ofRows
private theorem box9477_7_gram1_run32_eq : (box9477_7_gram1_run0.bind (run row9477Orientation.signs 32 0x86baa6b882b6b2846084864286baa6b882b6864240314380824086baa6b882b6864286baa6b882b6864286baa6b882b6864240314380824086baa6b882b686baa6b8864240314380824086baa6b8869782b6b284967486424031)) = box9477_7_gram1_run32 := by decide +kernel

private def box9477_7_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_7_gram1_run32.bind (run row9477Orientation.signs 13 0x86baa6b882b6b2846084864286baa6b882b68642403143808240))).map Grid.toRows)
private def box9477_7_gram1_run64 : Option (Grid 12) := box9477_7_gram1_run64Rows.map Grid.ofRows
private theorem box9477_7_gram1_run64_eq : (box9477_7_gram1_run32.bind (run row9477Orientation.signs 13 0x86baa6b882b6b2846084864286baa6b882b68642403143808240)) = box9477_7_gram1_run64 := by decide +kernel

private theorem box9477_7_gram1_run : box9477_7_gram0_left.bind (run row9477Orientation.signs 77 0x86baa6b882b6b2846084864286baa6b882b6864240314380824086baa6b882b6864286baa6b882b6864286baa6b882b6864240314380824086baa6b882b686baa6b8864240314380824086baa6b8869782b6b284967486424031438082407430869782b696748674403143807430823140314380321021b6b1847083b243874180314031438032403210b4878174437182414031438021404310) = box9477_7_gram1_run64 :=
  run_from_eq row9477Orientation.signs 32 45 0x86baa6b882b6b2846084864286baa6b882b6864240314380824086baa6b882b6864286baa6b882b6864286baa6b882b6864240314380824086baa6b882b686baa6b8864240314380824086baa6b8869782b6b284967486424031438082407430869782b696748674403143807430823140314380321021b6b1847083b243874180314031438032403210b4878174437182414031438021404310 box9477_7_gram1_run0_eq (run_from_eq row9477Orientation.signs 32 13 0x86baa6b882b6b2846084864286baa6b882b6864240314380824086baa6b882b6864286baa6b882b6864286baa6b882b6864240314380824086baa6b882b686baa6b8864240314380824086baa6b8869782b6b284967486424031 box9477_7_gram1_run32_eq (box9477_7_gram1_run64_eq))

private def box9477_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_7_gram1_run64 0 0 3 4 (84782671122557) false).map Grid.toRows)
private def box9477_7_gram1_left : Option (Grid 12) := box9477_7_gram1_leftRows.map Grid.ofRows
private theorem box9477_7_gram1_left_eq : splitChild? row9477Orientation.signs box9477_7_gram1_run64 0 0 3 4 (84782671122557) false = box9477_7_gram1_left := by decide +kernel

private def box9477_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_7_gram1_run64 0 0 3 4 (84782671122557) true).map Grid.toRows)
private def box9477_7_gram1_right : Option (Grid 12) := box9477_7_gram1_rightRows.map Grid.ofRows
private theorem box9477_7_gram1_right_eq : splitChild? row9477Orientation.signs box9477_7_gram1_run64 0 0 3 4 (84782671122557) true = box9477_7_gram1_right := by decide +kernel

private def box9477_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_7_gram1_left.bind (run row9477Orientation.signs 22 0x10b3b183b362b062634260424380428082403240b13040b882b6b284b084608440838043b0628642b4323240))).map Grid.toRows)
private def box9477_7_gram2_run0 : Option (Grid 12) := box9477_7_gram2_run0Rows.map Grid.ofRows
private theorem box9477_7_gram2_run0_eq : (box9477_7_gram1_left.bind (run row9477Orientation.signs 22 0x10b3b183b362b062634260424380428082403240b13040b882b6b284b084608440838043b0628642b4323240)) = box9477_7_gram2_run0 := by decide +kernel

private theorem box9477_7_gram2_run : box9477_7_gram1_left.bind (run row9477Orientation.signs 22 0x10b3b183b362b062634260424380428082403240b13040b882b6b284b084608440838043b0628642b4323240) = box9477_7_gram2_run0 :=
  box9477_7_gram2_run0_eq

def box9477_7_gram2 : Tree 12 := .close 22 0x10b3b183b362b062634260424380428082403240b13040b882b6b284b084608440838043b0628642b4323240
private theorem box9477_7_gram2_checked : box9477_7_gram2.checkToFrom row9477Orientation.signs (fun _ => false) box9477_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box9477_7_gram2_run (by decide +kernel)

private def box9477_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_7_gram1_right.bind (run row9477Orientation.signs 1 0x7043))).map Grid.toRows)
private def box9477_7_gram3_run0 : Option (Grid 12) := box9477_7_gram3_run0Rows.map Grid.ofRows
private theorem box9477_7_gram3_run0_eq : (box9477_7_gram1_right.bind (run row9477Orientation.signs 1 0x7043)) = box9477_7_gram3_run0 := by decide +kernel

private theorem box9477_7_gram3_run : box9477_7_gram1_right.bind (run row9477Orientation.signs 1 0x7043) = box9477_7_gram3_run0 :=
  box9477_7_gram3_run0_eq

def box9477_7_gram3 : Tree 12 := .close 1 0x7043
private theorem box9477_7_gram3_checked : box9477_7_gram3.checkToFrom row9477Orientation.signs (fun _ => false) box9477_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box9477_7_gram3_run (by decide +kernel)

def box9477_7_gram1 : Tree 12 := .split 77 0x86baa6b882b6b2846084864286baa6b882b6864240314380824086baa6b882b6864286baa6b882b6864286baa6b882b6864240314380824086baa6b882b686baa6b8864240314380824086baa6b8869782b6b284967486424031438082407430869782b696748674403143807430823140314380321021b6b1847083b243874180314031438032403210b4878174437182414031438021404310 3 4 (84782671122557) box9477_7_gram2 box9477_7_gram3
private theorem box9477_7_gram1_checked : box9477_7_gram1.checkToFrom row9477Orientation.signs (fun _ => false) box9477_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box9477_7_gram1_run box9477_7_gram1_left_eq box9477_7_gram1_right_eq box9477_7_gram2_checked box9477_7_gram3_checked

private def box9477_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_7_gram0_right.bind (run row9477Orientation.signs 11 0x86baa6b8403143804310824140314380431086baa6b8))).map Grid.toRows)
private def box9477_7_gram4_run0 : Option (Grid 12) := box9477_7_gram4_run0Rows.map Grid.ofRows
private theorem box9477_7_gram4_run0_eq : (box9477_7_gram0_right.bind (run row9477Orientation.signs 11 0x86baa6b8403143804310824140314380431086baa6b8)) = box9477_7_gram4_run0 := by decide +kernel

private theorem box9477_7_gram4_run : box9477_7_gram0_right.bind (run row9477Orientation.signs 11 0x86baa6b8403143804310824140314380431086baa6b8) = box9477_7_gram4_run0 :=
  box9477_7_gram4_run0_eq

private def box9477_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_7_gram4_run0 0 0 3 4 (101006896866976) false).map Grid.toRows)
private def box9477_7_gram4_left : Option (Grid 12) := box9477_7_gram4_leftRows.map Grid.ofRows
private theorem box9477_7_gram4_left_eq : splitChild? row9477Orientation.signs box9477_7_gram4_run0 0 0 3 4 (101006896866976) false = box9477_7_gram4_left := by decide +kernel

private def box9477_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_7_gram4_run0 0 0 3 4 (101006896866976) true).map Grid.toRows)
private def box9477_7_gram4_right : Option (Grid 12) := box9477_7_gram4_rightRows.map Grid.ofRows
private theorem box9477_7_gram4_right_eq : splitChild? row9477Orientation.signs box9477_7_gram4_run0 0 0 3 4 (101006896866976) true = box9477_7_gram4_right := by decide +kernel

private def box9477_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_7_gram4_left.bind (run row9477Orientation.signs 32 0x428042b882b6427686428042824086baa6b842b8729882b6864286baa6b842b882b642768642824086baa6b8729882b642768642b43240314380824086baa6b8729882b64276864240314380824086baa6b8729882b64276b2848642b432403143808240324086baa6b8729882b6864240314380824086baa6b882b6b2438231403143803240214086baa6b88143403143803210))).map Grid.toRows)
private def box9477_7_gram5_run0 : Option (Grid 12) := box9477_7_gram5_run0Rows.map Grid.ofRows
private theorem box9477_7_gram5_run0_eq : (box9477_7_gram4_left.bind (run row9477Orientation.signs 32 0x428042b882b6427686428042824086baa6b842b8729882b6864286baa6b842b882b642768642824086baa6b8729882b642768642b43240314380824086baa6b8729882b64276864240314380824086baa6b8729882b64276b2848642b432403143808240324086baa6b8729882b6864240314380824086baa6b882b6b2438231403143803240214086baa6b88143403143803210)) = box9477_7_gram5_run0 := by decide +kernel

private def box9477_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_7_gram5_run0.bind (run row9477Orientation.signs 32 0x428042b882b6427686428042824086baa6b842b8729882b6864286baa6b842b882b642768642824086baa6b8729882b642768642b43240314380824086baa6b8729882b64276864240314380824086baa6b87298))).map Grid.toRows)
private def box9477_7_gram5_run32 : Option (Grid 12) := box9477_7_gram5_run32Rows.map Grid.ofRows
private theorem box9477_7_gram5_run32_eq : (box9477_7_gram5_run0.bind (run row9477Orientation.signs 32 0x428042b882b6427686428042824086baa6b842b8729882b6864286baa6b842b882b642768642824086baa6b8729882b642768642b43240314380824086baa6b8729882b64276864240314380824086baa6b87298)) = box9477_7_gram5_run32 := by decide +kernel

private def box9477_7_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_7_gram5_run32.bind (run row9477Orientation.signs 10 0x428042b882b6427686428042824086baa6b842b8))).map Grid.toRows)
private def box9477_7_gram5_run64 : Option (Grid 12) := box9477_7_gram5_run64Rows.map Grid.ofRows
private theorem box9477_7_gram5_run64_eq : (box9477_7_gram5_run32.bind (run row9477Orientation.signs 10 0x428042b882b6427686428042824086baa6b842b8)) = box9477_7_gram5_run64 := by decide +kernel

private theorem box9477_7_gram5_run : box9477_7_gram4_left.bind (run row9477Orientation.signs 74 0x428042b882b6427686428042824086baa6b842b8729882b6864286baa6b842b882b642768642824086baa6b8729882b642768642b43240314380824086baa6b8729882b64276864240314380824086baa6b8729882b64276b2848642b432403143808240324086baa6b8729882b6864240314380824086baa6b882b6b2438231403143803240214086baa6b88143403143803210) = box9477_7_gram5_run64 :=
  run_from_eq row9477Orientation.signs 32 42 0x428042b882b6427686428042824086baa6b842b8729882b6864286baa6b842b882b642768642824086baa6b8729882b642768642b43240314380824086baa6b8729882b64276864240314380824086baa6b8729882b64276b2848642b432403143808240324086baa6b8729882b6864240314380824086baa6b882b6b2438231403143803240214086baa6b88143403143803210 box9477_7_gram5_run0_eq (run_from_eq row9477Orientation.signs 32 10 0x428042b882b6427686428042824086baa6b842b8729882b6864286baa6b842b882b642768642824086baa6b8729882b642768642b43240314380824086baa6b8729882b64276864240314380824086baa6b87298 box9477_7_gram5_run32_eq (box9477_7_gram5_run64_eq))

def box9477_7_gram5 : Tree 12 := .close 74 0x428042b882b6427686428042824086baa6b842b8729882b6864286baa6b842b882b642768642824086baa6b8729882b642768642b43240314380824086baa6b8729882b64276864240314380824086baa6b8729882b64276b2848642b432403143808240324086baa6b8729882b6864240314380824086baa6b882b6b2438231403143803240214086baa6b88143403143803210
private theorem box9477_7_gram5_checked : box9477_7_gram5.checkToFrom row9477Orientation.signs (fun _ => false) box9477_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box9477_7_gram5_run (by decide +kernel)

private def box9477_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_7_gram4_right.bind (run row9477Orientation.signs 10 0x312032b6b2432143634232404310403143103210))).map Grid.toRows)
private def box9477_7_gram6_run0 : Option (Grid 12) := box9477_7_gram6_run0Rows.map Grid.ofRows
private theorem box9477_7_gram6_run0_eq : (box9477_7_gram4_right.bind (run row9477Orientation.signs 10 0x312032b6b2432143634232404310403143103210)) = box9477_7_gram6_run0 := by decide +kernel

private theorem box9477_7_gram6_run : box9477_7_gram4_right.bind (run row9477Orientation.signs 10 0x312032b6b2432143634232404310403143103210) = box9477_7_gram6_run0 :=
  box9477_7_gram6_run0_eq

def box9477_7_gram6 : Tree 12 := .close 10 0x312032b6b2432143634232404310403143103210
private theorem box9477_7_gram6_checked : box9477_7_gram6.checkToFrom row9477Orientation.signs (fun _ => false) box9477_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box9477_7_gram6_run (by decide +kernel)

def box9477_7_gram4 : Tree 12 := .split 11 0x86baa6b8403143804310824140314380431086baa6b8 3 4 (101006896866976) box9477_7_gram5 box9477_7_gram6
private theorem box9477_7_gram4_checked : box9477_7_gram4.checkToFrom row9477Orientation.signs (fun _ => false) box9477_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box9477_7_gram4_run box9477_7_gram4_left_eq box9477_7_gram4_right_eq box9477_7_gram5_checked box9477_7_gram6_checked

def box9477_7_gram0 : Tree 12 := .split 11 0x403143104031438040314380431086a4604240212140 4 7 (-131750805539989) box9477_7_gram1 box9477_7_gram4
private theorem box9477_7_gram0_checked : box9477_7_gram0.checkToFrom row9477Orientation.signs (fun _ => false) box9477_7_start = true :=
  Tree.checkToFrom_split_eq box9477_7_gram0_run box9477_7_gram0_left_eq box9477_7_gram0_right_eq box9477_7_gram1_checked box9477_7_gram4_checked

def box9477_7 : CoherenceTree 12 := .box box9477_7_gram0

theorem box9477_7_checked : box9477_7.withAngles row9477Pattern row9477Orientation.signs row9477Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9477Pattern) (s := row9477Orientation.signs) (cuts := row9477Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box9477_7_gram0)
    box9477_7_start_eq box9477_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
