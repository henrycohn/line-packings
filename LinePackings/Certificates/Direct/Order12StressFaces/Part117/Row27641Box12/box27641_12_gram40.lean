module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box12.Bounds

/-! # Gram checks for row 27641 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27641_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram8_right.bind (run row27641Orientation.signs 2 0x853196b1))).map Grid.toRows)
private def box27641_12_gram40_run0 : Option (Grid 12) := box27641_12_gram40_run0Rows.map Grid.ofRows
private theorem box27641_12_gram40_run0_eq : (box27641_12_gram8_right.bind (run row27641Orientation.signs 2 0x853196b1)) = box27641_12_gram40_run0 := by decide +kernel

private theorem box27641_12_gram40_run : box27641_12_gram8_right.bind (run row27641Orientation.signs 2 0x853196b1) = box27641_12_gram40_run0 :=
  box27641_12_gram40_run0_eq

private def box27641_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram40_run0 0 0 5 9 (-65679242456895) false).map Grid.toRows)
private def box27641_12_gram40_left : Option (Grid 12) := box27641_12_gram40_leftRows.map Grid.ofRows
private theorem box27641_12_gram40_left_eq : splitChild? row27641Orientation.signs box27641_12_gram40_run0 0 0 5 9 (-65679242456895) false = box27641_12_gram40_left := by decide +kernel

private def box27641_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram40_run0 0 0 5 9 (-65679242456895) true).map Grid.toRows)
private def box27641_12_gram40_right : Option (Grid 12) := box27641_12_gram40_rightRows.map Grid.ofRows
private theorem box27641_12_gram40_right_eq : splitChild? row27641Orientation.signs box27641_12_gram40_run0 0 0 5 9 (-65679242456895) true = box27641_12_gram40_right := by decide +kernel

private def box27641_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram40_left.bind (run row27641Orientation.signs 7 0x7398a89797a8a841a19581939153))).map Grid.toRows)
private def box27641_12_gram41_run0 : Option (Grid 12) := box27641_12_gram41_run0Rows.map Grid.ofRows
private theorem box27641_12_gram41_run0_eq : (box27641_12_gram40_left.bind (run row27641Orientation.signs 7 0x7398a89797a8a841a19581939153)) = box27641_12_gram41_run0 := by decide +kernel

private theorem box27641_12_gram41_run : box27641_12_gram40_left.bind (run row27641Orientation.signs 7 0x7398a89797a8a841a19581939153) = box27641_12_gram41_run0 :=
  box27641_12_gram41_run0_eq

private def box27641_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram41_run0 0 0 1 9 (152064029799448) false).map Grid.toRows)
private def box27641_12_gram41_left : Option (Grid 12) := box27641_12_gram41_leftRows.map Grid.ofRows
private theorem box27641_12_gram41_left_eq : splitChild? row27641Orientation.signs box27641_12_gram41_run0 0 0 1 9 (152064029799448) false = box27641_12_gram41_left := by decide +kernel

private def box27641_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram41_run0 0 0 1 9 (152064029799448) true).map Grid.toRows)
private def box27641_12_gram41_right : Option (Grid 12) := box27641_12_gram41_rightRows.map Grid.ofRows
private theorem box27641_12_gram41_right_eq : splitChild? row27641Orientation.signs box27641_12_gram41_run0 0 0 1 9 (152064029799448) true = box27641_12_gram41_right := by decide +kernel

private def box27641_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram41_left.bind (run row27641Orientation.signs 22 0x87a3a893a97373a8a3987398a897a9879783a841a34173a997a8a398a98784934381a841a341849381934391))).map Grid.toRows)
private def box27641_12_gram42_run0 : Option (Grid 12) := box27641_12_gram42_run0Rows.map Grid.ofRows
private theorem box27641_12_gram42_run0_eq : (box27641_12_gram41_left.bind (run row27641Orientation.signs 22 0x87a3a893a97373a8a3987398a897a9879783a841a34173a997a8a398a98784934381a841a341849381934391)) = box27641_12_gram42_run0 := by decide +kernel

private theorem box27641_12_gram42_run : box27641_12_gram41_left.bind (run row27641Orientation.signs 22 0x87a3a893a97373a8a3987398a897a9879783a841a34173a997a8a398a98784934381a841a341849381934391) = box27641_12_gram42_run0 :=
  box27641_12_gram42_run0_eq

def box27641_12_gram42 : Tree 12 := .close 22 0x87a3a893a97373a8a3987398a897a9879783a841a34173a997a8a398a98784934381a841a341849381934391
private theorem box27641_12_gram42_checked : box27641_12_gram42.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram41_left = true :=
  Tree.checkToFrom_close_eq box27641_12_gram42_run (by decide +kernel)

private def box27641_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram41_right.bind (run row27641Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27641_12_gram43_run0 : Option (Grid 12) := box27641_12_gram43_run0Rows.map Grid.ofRows
private theorem box27641_12_gram43_run0_eq : (box27641_12_gram41_right.bind (run row27641Orientation.signs 1 0x9051)) = box27641_12_gram43_run0 := by decide +kernel

private theorem box27641_12_gram43_run : box27641_12_gram41_right.bind (run row27641Orientation.signs 1 0x9051) = box27641_12_gram43_run0 :=
  box27641_12_gram43_run0_eq

def box27641_12_gram43 : Tree 12 := .close 1 0x9051
private theorem box27641_12_gram43_checked : box27641_12_gram43.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram41_right = true :=
  Tree.checkToFrom_close_eq box27641_12_gram43_run (by decide +kernel)

def box27641_12_gram41 : Tree 12 := .split 7 0x7398a89797a8a841a19581939153 1 9 (152064029799448) box27641_12_gram42 box27641_12_gram43
private theorem box27641_12_gram41_checked : box27641_12_gram41.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram40_left = true :=
  Tree.checkToFrom_split_eq box27641_12_gram41_run box27641_12_gram41_left_eq box27641_12_gram41_right_eq box27641_12_gram42_checked box27641_12_gram43_checked

private def box27641_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram40_right.bind (run row27641Orientation.signs 1 0xa195))).map Grid.toRows)
private def box27641_12_gram44_run0 : Option (Grid 12) := box27641_12_gram44_run0Rows.map Grid.ofRows
private theorem box27641_12_gram44_run0_eq : (box27641_12_gram40_right.bind (run row27641Orientation.signs 1 0xa195)) = box27641_12_gram44_run0 := by decide +kernel

private theorem box27641_12_gram44_run : box27641_12_gram40_right.bind (run row27641Orientation.signs 1 0xa195) = box27641_12_gram44_run0 :=
  box27641_12_gram44_run0_eq

private def box27641_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram44_run0 0 0 1 9 (166572556195155) false).map Grid.toRows)
private def box27641_12_gram44_left : Option (Grid 12) := box27641_12_gram44_leftRows.map Grid.ofRows
private theorem box27641_12_gram44_left_eq : splitChild? row27641Orientation.signs box27641_12_gram44_run0 0 0 1 9 (166572556195155) false = box27641_12_gram44_left := by decide +kernel

private def box27641_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram44_run0 0 0 1 9 (166572556195155) true).map Grid.toRows)
private def box27641_12_gram44_right : Option (Grid 12) := box27641_12_gram44_rightRows.map Grid.ofRows
private theorem box27641_12_gram44_right_eq : splitChild? row27641Orientation.signs box27641_12_gram44_run0 0 0 1 9 (166572556195155) true = box27641_12_gram44_right := by decide +kernel

private def box27641_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram44_left.bind (run row27641Orientation.signs 11 0x60212160609440314381a05161948193439150919031))).map Grid.toRows)
private def box27641_12_gram45_run0 : Option (Grid 12) := box27641_12_gram45_run0Rows.map Grid.ofRows
private theorem box27641_12_gram45_run0_eq : (box27641_12_gram44_left.bind (run row27641Orientation.signs 11 0x60212160609440314381a05161948193439150919031)) = box27641_12_gram45_run0 := by decide +kernel

private theorem box27641_12_gram45_run : box27641_12_gram44_left.bind (run row27641Orientation.signs 11 0x60212160609440314381a05161948193439150919031) = box27641_12_gram45_run0 :=
  box27641_12_gram45_run0_eq

private def box27641_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram45_run0 0 0 5 9 (-46133701970677) false).map Grid.toRows)
private def box27641_12_gram45_left : Option (Grid 12) := box27641_12_gram45_leftRows.map Grid.ofRows
private theorem box27641_12_gram45_left_eq : splitChild? row27641Orientation.signs box27641_12_gram45_run0 0 0 5 9 (-46133701970677) false = box27641_12_gram45_left := by decide +kernel

private def box27641_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram45_run0 0 0 5 9 (-46133701970677) true).map Grid.toRows)
private def box27641_12_gram45_right : Option (Grid 12) := box27641_12_gram45_rightRows.map Grid.ofRows
private theorem box27641_12_gram45_right_eq : splitChild? row27641Orientation.signs box27641_12_gram45_run0 0 0 5 9 (-46133701970677) true = box27641_12_gram45_right := by decide +kernel

private def box27641_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram45_left.bind (run row27641Orientation.signs 18 0x75987398a89797a8a89797a8a84160212160321086b9ba95b895b195a195859360212160))).map Grid.toRows)
private def box27641_12_gram46_run0 : Option (Grid 12) := box27641_12_gram46_run0Rows.map Grid.ofRows
private theorem box27641_12_gram46_run0_eq : (box27641_12_gram45_left.bind (run row27641Orientation.signs 18 0x75987398a89797a8a89797a8a84160212160321086b9ba95b895b195a195859360212160)) = box27641_12_gram46_run0 := by decide +kernel

private theorem box27641_12_gram46_run : box27641_12_gram45_left.bind (run row27641Orientation.signs 18 0x75987398a89797a8a89797a8a84160212160321086b9ba95b895b195a195859360212160) = box27641_12_gram46_run0 :=
  box27641_12_gram46_run0_eq

private def box27641_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram46_run0 0 0 1 9 (148018675882285) false).map Grid.toRows)
private def box27641_12_gram46_left : Option (Grid 12) := box27641_12_gram46_leftRows.map Grid.ofRows
private theorem box27641_12_gram46_left_eq : splitChild? row27641Orientation.signs box27641_12_gram46_run0 0 0 1 9 (148018675882285) false = box27641_12_gram46_left := by decide +kernel

private def box27641_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram46_run0 0 0 1 9 (148018675882285) true).map Grid.toRows)
private def box27641_12_gram46_right : Option (Grid 12) := box27641_12_gram46_rightRows.map Grid.ofRows
private theorem box27641_12_gram46_right_eq : splitChild? row27641Orientation.signs box27641_12_gram46_run0 0 0 1 9 (148018675882285) true = box27641_12_gram46_right := by decide +kernel

private def box27641_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram46_left.bind (run row27641Orientation.signs 32 0x71b6b175b7a375a37193ba73b753b7327632b26132617621632121806310321075a973a997a8739882a7a897a38771a57395a2b371936391b26182618641602121606120321071bab7a975a997a8a987609486918091a841a34180314031602121606120639460948493819343919031))).map Grid.toRows)
private def box27641_12_gram47_run0 : Option (Grid 12) := box27641_12_gram47_run0Rows.map Grid.ofRows
private theorem box27641_12_gram47_run0_eq : (box27641_12_gram46_left.bind (run row27641Orientation.signs 32 0x71b6b175b7a375a37193ba73b753b7327632b26132617621632121806310321075a973a997a8739882a7a897a38771a57395a2b371936391b26182618641602121606120321071bab7a975a997a8a987609486918091a841a34180314031602121606120639460948493819343919031)) = box27641_12_gram47_run0 := by decide +kernel

private def box27641_12_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram47_run0.bind (run row27641Orientation.signs 24 0x71b6b175b7a375a37193ba73b753b7327632b26132617621632121806310321075a973a997a8739882a7a897a38771a5))).map Grid.toRows)
private def box27641_12_gram47_run32 : Option (Grid 12) := box27641_12_gram47_run32Rows.map Grid.ofRows
private theorem box27641_12_gram47_run32_eq : (box27641_12_gram47_run0.bind (run row27641Orientation.signs 24 0x71b6b175b7a375a37193ba73b753b7327632b26132617621632121806310321075a973a997a8739882a7a897a38771a5)) = box27641_12_gram47_run32 := by decide +kernel

private theorem box27641_12_gram47_run : box27641_12_gram46_left.bind (run row27641Orientation.signs 56 0x71b6b175b7a375a37193ba73b753b7327632b26132617621632121806310321075a973a997a8739882a7a897a38771a57395a2b371936391b26182618641602121606120321071bab7a975a997a8a987609486918091a841a34180314031602121606120639460948493819343919031) = box27641_12_gram47_run32 :=
  run_from_eq row27641Orientation.signs 32 24 0x71b6b175b7a375a37193ba73b753b7327632b26132617621632121806310321075a973a997a8739882a7a897a38771a57395a2b371936391b26182618641602121606120321071bab7a975a997a8a987609486918091a841a34180314031602121606120639460948493819343919031 box27641_12_gram47_run0_eq (box27641_12_gram47_run32_eq)

def box27641_12_gram47 : Tree 12 := .close 56 0x71b6b175b7a375a37193ba73b753b7327632b26132617621632121806310321075a973a997a8739882a7a897a38771a57395a2b371936391b26182618641602121606120321071bab7a975a997a8a987609486918091a841a34180314031602121606120639460948493819343919031
private theorem box27641_12_gram47_checked : box27641_12_gram47.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram46_left = true :=
  Tree.checkToFrom_close_eq box27641_12_gram47_run (by decide +kernel)

private def box27641_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram46_right.bind (run row27641Orientation.signs 26 0x86212180612086b9b8a982a7a9876094a2b3b261a841a34180314031849021808230b195a19561948193804396b1b89143919031))).map Grid.toRows)
private def box27641_12_gram48_run0 : Option (Grid 12) := box27641_12_gram48_run0Rows.map Grid.ofRows
private theorem box27641_12_gram48_run0_eq : (box27641_12_gram46_right.bind (run row27641Orientation.signs 26 0x86212180612086b9b8a982a7a9876094a2b3b261a841a34180314031849021808230b195a19561948193804396b1b89143919031)) = box27641_12_gram48_run0 := by decide +kernel

private theorem box27641_12_gram48_run : box27641_12_gram46_right.bind (run row27641Orientation.signs 26 0x86212180612086b9b8a982a7a9876094a2b3b261a841a34180314031849021808230b195a19561948193804396b1b89143919031) = box27641_12_gram48_run0 :=
  box27641_12_gram48_run0_eq

def box27641_12_gram48 : Tree 12 := .close 26 0x86212180612086b9b8a982a7a9876094a2b3b261a841a34180314031849021808230b195a19561948193804396b1b89143919031
private theorem box27641_12_gram48_checked : box27641_12_gram48.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram46_right = true :=
  Tree.checkToFrom_close_eq box27641_12_gram48_run (by decide +kernel)

def box27641_12_gram46 : Tree 12 := .split 18 0x75987398a89797a8a89797a8a84160212160321086b9ba95b895b195a195859360212160 1 9 (148018675882285) box27641_12_gram47 box27641_12_gram48
private theorem box27641_12_gram46_checked : box27641_12_gram46.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram45_left = true :=
  Tree.checkToFrom_split_eq box27641_12_gram46_run box27641_12_gram46_left_eq box27641_12_gram46_right_eq box27641_12_gram47_checked box27641_12_gram48_checked

private def box27641_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram45_right.bind (run row27641Orientation.signs 15 0x719371a573957598739875a997a8a897321097a8a84186b9b895a1958593))).map Grid.toRows)
private def box27641_12_gram49_run0 : Option (Grid 12) := box27641_12_gram49_run0Rows.map Grid.ofRows
private theorem box27641_12_gram49_run0_eq : (box27641_12_gram45_right.bind (run row27641Orientation.signs 15 0x719371a573957598739875a997a8a897321097a8a84186b9b895a1958593)) = box27641_12_gram49_run0 := by decide +kernel

private theorem box27641_12_gram49_run : box27641_12_gram45_right.bind (run row27641Orientation.signs 15 0x719371a573957598739875a997a8a897321097a8a84186b9b895a1958593) = box27641_12_gram49_run0 :=
  box27641_12_gram49_run0_eq

private def box27641_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram49_run0 0 0 1 9 (148018675882285) false).map Grid.toRows)
private def box27641_12_gram49_left : Option (Grid 12) := box27641_12_gram49_leftRows.map Grid.ofRows
private theorem box27641_12_gram49_left_eq : splitChild? row27641Orientation.signs box27641_12_gram49_run0 0 0 1 9 (148018675882285) false = box27641_12_gram49_left := by decide +kernel

private def box27641_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram49_run0 0 0 1 9 (148018675882285) true).map Grid.toRows)
private def box27641_12_gram49_right : Option (Grid 12) := box27641_12_gram49_rightRows.map Grid.ofRows
private theorem box27641_12_gram49_right_eq : splitChild? row27641Orientation.signs box27641_12_gram49_run0 0 0 1 9 (148018675882285) true = box27641_12_gram49_right := by decide +kernel

private def box27641_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram49_left.bind (run row27641Orientation.signs 32 0x908797a5709575a37593706297817681a940612075a97398a387a08771a57395609471937062869180919781a841a341803140317621612075a975987398a0956094849381937193439197819031))).map Grid.toRows)
private def box27641_12_gram50_run0 : Option (Grid 12) := box27641_12_gram50_run0Rows.map Grid.ofRows
private theorem box27641_12_gram50_run0_eq : (box27641_12_gram49_left.bind (run row27641Orientation.signs 32 0x908797a5709575a37593706297817681a940612075a97398a387a08771a57395609471937062869180919781a841a341803140317621612075a975987398a0956094849381937193439197819031)) = box27641_12_gram50_run0 := by decide +kernel

private def box27641_12_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram50_run0.bind (run row27641Orientation.signs 7 0x908797a5709575a3759370629781))).map Grid.toRows)
private def box27641_12_gram50_run32 : Option (Grid 12) := box27641_12_gram50_run32Rows.map Grid.ofRows
private theorem box27641_12_gram50_run32_eq : (box27641_12_gram50_run0.bind (run row27641Orientation.signs 7 0x908797a5709575a3759370629781)) = box27641_12_gram50_run32 := by decide +kernel

private theorem box27641_12_gram50_run : box27641_12_gram49_left.bind (run row27641Orientation.signs 39 0x908797a5709575a37593706297817681a940612075a97398a387a08771a57395609471937062869180919781a841a341803140317621612075a975987398a0956094849381937193439197819031) = box27641_12_gram50_run32 :=
  run_from_eq row27641Orientation.signs 32 7 0x908797a5709575a37593706297817681a940612075a97398a387a08771a57395609471937062869180919781a841a341803140317621612075a975987398a0956094849381937193439197819031 box27641_12_gram50_run0_eq (box27641_12_gram50_run32_eq)

def box27641_12_gram50 : Tree 12 := .close 39 0x908797a5709575a37593706297817681a940612075a97398a387a08771a57395609471937062869180919781a841a341803140317621612075a975987398a0956094849381937193439197819031
private theorem box27641_12_gram50_checked : box27641_12_gram50.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram49_left = true :=
  Tree.checkToFrom_close_eq box27641_12_gram50_run (by decide +kernel)

private def box27641_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram49_right.bind (run row27641Orientation.signs 21 0x964196316321328021808230612063103210639460944081803160218490218082308193804343919031))).map Grid.toRows)
private def box27641_12_gram51_run0 : Option (Grid 12) := box27641_12_gram51_run0Rows.map Grid.ofRows
private theorem box27641_12_gram51_run0_eq : (box27641_12_gram49_right.bind (run row27641Orientation.signs 21 0x964196316321328021808230612063103210639460944081803160218490218082308193804343919031)) = box27641_12_gram51_run0 := by decide +kernel

private theorem box27641_12_gram51_run : box27641_12_gram49_right.bind (run row27641Orientation.signs 21 0x964196316321328021808230612063103210639460944081803160218490218082308193804343919031) = box27641_12_gram51_run0 :=
  box27641_12_gram51_run0_eq

def box27641_12_gram51 : Tree 12 := .close 21 0x964196316321328021808230612063103210639460944081803160218490218082308193804343919031
private theorem box27641_12_gram51_checked : box27641_12_gram51.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram49_right = true :=
  Tree.checkToFrom_close_eq box27641_12_gram51_run (by decide +kernel)

def box27641_12_gram49 : Tree 12 := .split 15 0x719371a573957598739875a997a8a897321097a8a84186b9b895a1958593 1 9 (148018675882285) box27641_12_gram50 box27641_12_gram51
private theorem box27641_12_gram49_checked : box27641_12_gram49.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram45_right = true :=
  Tree.checkToFrom_split_eq box27641_12_gram49_run box27641_12_gram49_left_eq box27641_12_gram49_right_eq box27641_12_gram50_checked box27641_12_gram51_checked

def box27641_12_gram45 : Tree 12 := .split 11 0x60212160609440314381a05161948193439150919031 5 9 (-46133701970677) box27641_12_gram46 box27641_12_gram49
private theorem box27641_12_gram45_checked : box27641_12_gram45.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram44_left = true :=
  Tree.checkToFrom_split_eq box27641_12_gram45_run box27641_12_gram45_left_eq box27641_12_gram45_right_eq box27641_12_gram46_checked box27641_12_gram49_checked

private def box27641_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram44_right.bind (run row27641Orientation.signs 24 0x321021b632b1b261218082306120b2103210b195609440819531b031803121605310b19560948193b091809150919531))).map Grid.toRows)
private def box27641_12_gram52_run0 : Option (Grid 12) := box27641_12_gram52_run0Rows.map Grid.ofRows
private theorem box27641_12_gram52_run0_eq : (box27641_12_gram44_right.bind (run row27641Orientation.signs 24 0x321021b632b1b261218082306120b2103210b195609440819531b031803121605310b19560948193b091809150919531)) = box27641_12_gram52_run0 := by decide +kernel

private theorem box27641_12_gram52_run : box27641_12_gram44_right.bind (run row27641Orientation.signs 24 0x321021b632b1b261218082306120b2103210b195609440819531b031803121605310b19560948193b091809150919531) = box27641_12_gram52_run0 :=
  box27641_12_gram52_run0_eq

def box27641_12_gram52 : Tree 12 := .close 24 0x321021b632b1b261218082306120b2103210b195609440819531b031803121605310b19560948193b091809150919531
private theorem box27641_12_gram52_checked : box27641_12_gram52.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram44_right = true :=
  Tree.checkToFrom_close_eq box27641_12_gram52_run (by decide +kernel)

def box27641_12_gram44 : Tree 12 := .split 1 0xa195 1 9 (166572556195155) box27641_12_gram45 box27641_12_gram52
private theorem box27641_12_gram44_checked : box27641_12_gram44.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram40_right = true :=
  Tree.checkToFrom_split_eq box27641_12_gram44_run box27641_12_gram44_left_eq box27641_12_gram44_right_eq box27641_12_gram45_checked box27641_12_gram52_checked

def box27641_12_gram40 : Tree 12 := .split 2 0x853196b1 5 9 (-65679242456895) box27641_12_gram41 box27641_12_gram44
theorem box27641_12_gram40_checked : box27641_12_gram40.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box27641_12_gram40_run box27641_12_gram40_left_eq box27641_12_gram40_right_eq box27641_12_gram41_checked box27641_12_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
