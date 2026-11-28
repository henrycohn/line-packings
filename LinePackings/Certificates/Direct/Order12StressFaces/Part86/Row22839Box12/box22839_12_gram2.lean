module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box12.Bounds

/-! # Gram checks for row 22839 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22839_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram1_left.bind (run row22839Orientation.signs 3 0xa287a7434351))).map Grid.toRows)
private def box22839_12_gram2_run0 : Option (Grid 12) := box22839_12_gram2_run0Rows.map Grid.ofRows
private theorem box22839_12_gram2_run0_eq : (box22839_12_gram1_left.bind (run row22839Orientation.signs 3 0xa287a7434351)) = box22839_12_gram2_run0 := by decide +kernel

private theorem box22839_12_gram2_run : box22839_12_gram1_left.bind (run row22839Orientation.signs 3 0xa287a7434351) = box22839_12_gram2_run0 :=
  box22839_12_gram2_run0_eq

private def box22839_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram2_run0 0 0 0 5 (174828699692597) false).map Grid.toRows)
private def box22839_12_gram2_left : Option (Grid 12) := box22839_12_gram2_leftRows.map Grid.ofRows
private theorem box22839_12_gram2_left_eq : splitChild? row22839Orientation.signs box22839_12_gram2_run0 0 0 0 5 (174828699692597) false = box22839_12_gram2_left := by decide +kernel

private def box22839_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram2_run0 0 0 0 5 (174828699692597) true).map Grid.toRows)
private def box22839_12_gram2_right : Option (Grid 12) := box22839_12_gram2_rightRows.map Grid.ofRows
private theorem box22839_12_gram2_right_eq : splitChild? row22839Orientation.signs box22839_12_gram2_run0 0 0 0 5 (174828699692597) true = box22839_12_gram2_right := by decide +kernel

private def box22839_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram2_left.bind (run row22839Orientation.signs 5 0x804384a7a74343515310))).map Grid.toRows)
private def box22839_12_gram3_run0 : Option (Grid 12) := box22839_12_gram3_run0Rows.map Grid.ofRows
private theorem box22839_12_gram3_run0_eq : (box22839_12_gram2_left.bind (run row22839Orientation.signs 5 0x804384a7a74343515310)) = box22839_12_gram3_run0 := by decide +kernel

private theorem box22839_12_gram3_run : box22839_12_gram2_left.bind (run row22839Orientation.signs 5 0x804384a7a74343515310) = box22839_12_gram3_run0 :=
  box22839_12_gram3_run0_eq

def box22839_12_gram3 : Tree 12 := .close 5 0x804384a7a74343515310
private theorem box22839_12_gram3_checked : box22839_12_gram3.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box22839_12_gram3_run (by decide +kernel)

private def box22839_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram2_right.bind (run row22839Orientation.signs 6 0x213032102153321021535310))).map Grid.toRows)
private def box22839_12_gram4_run0 : Option (Grid 12) := box22839_12_gram4_run0Rows.map Grid.ofRows
private theorem box22839_12_gram4_run0_eq : (box22839_12_gram2_right.bind (run row22839Orientation.signs 6 0x213032102153321021535310)) = box22839_12_gram4_run0 := by decide +kernel

private theorem box22839_12_gram4_run : box22839_12_gram2_right.bind (run row22839Orientation.signs 6 0x213032102153321021535310) = box22839_12_gram4_run0 :=
  box22839_12_gram4_run0_eq

private def box22839_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram4_run0 0 0 4 5 (51609362886396) false).map Grid.toRows)
private def box22839_12_gram4_left : Option (Grid 12) := box22839_12_gram4_leftRows.map Grid.ofRows
private theorem box22839_12_gram4_left_eq : splitChild? row22839Orientation.signs box22839_12_gram4_run0 0 0 4 5 (51609362886396) false = box22839_12_gram4_left := by decide +kernel

private def box22839_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram4_run0 0 0 4 5 (51609362886396) true).map Grid.toRows)
private def box22839_12_gram4_right : Option (Grid 12) := box22839_12_gram4_rightRows.map Grid.ofRows
private theorem box22839_12_gram4_right_eq : splitChild? row22839Orientation.signs box22839_12_gram4_run0 0 0 4 5 (51609362886396) true = box22839_12_gram4_right := by decide +kernel

private def box22839_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram4_left.bind (run row22839Orientation.signs 2 0xa7434351))).map Grid.toRows)
private def box22839_12_gram5_run0 : Option (Grid 12) := box22839_12_gram5_run0Rows.map Grid.ofRows
private theorem box22839_12_gram5_run0_eq : (box22839_12_gram4_left.bind (run row22839Orientation.signs 2 0xa7434351)) = box22839_12_gram5_run0 := by decide +kernel

private theorem box22839_12_gram5_run : box22839_12_gram4_left.bind (run row22839Orientation.signs 2 0xa7434351) = box22839_12_gram5_run0 :=
  box22839_12_gram5_run0_eq

def box22839_12_gram5 : Tree 12 := .close 2 0xa7434351
private theorem box22839_12_gram5_checked : box22839_12_gram5.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box22839_12_gram5_run (by decide +kernel)

private def box22839_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram4_right.bind (run row22839Orientation.signs 32 0x40316490a27343a2a34142314031a154a273425343a2a3414231a574a154a27343a27532a3414231a5747354a154a2737532a341a5747354a1547532a574735421303210))).map Grid.toRows)
private def box22839_12_gram6_run0 : Option (Grid 12) := box22839_12_gram6_run0Rows.map Grid.ofRows
private theorem box22839_12_gram6_run0_eq : (box22839_12_gram4_right.bind (run row22839Orientation.signs 32 0x40316490a27343a2a34142314031a154a273425343a2a3414231a574a154a27343a27532a3414231a5747354a154a2737532a341a5747354a1547532a574735421303210)) = box22839_12_gram6_run0 := by decide +kernel

private def box22839_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram6_run0.bind (run row22839Orientation.signs 2 0x40316490))).map Grid.toRows)
private def box22839_12_gram6_run32 : Option (Grid 12) := box22839_12_gram6_run32Rows.map Grid.ofRows
private theorem box22839_12_gram6_run32_eq : (box22839_12_gram6_run0.bind (run row22839Orientation.signs 2 0x40316490)) = box22839_12_gram6_run32 := by decide +kernel

private theorem box22839_12_gram6_run : box22839_12_gram4_right.bind (run row22839Orientation.signs 34 0x40316490a27343a2a34142314031a154a273425343a2a3414231a574a154a27343a27532a3414231a5747354a154a2737532a341a5747354a1547532a574735421303210) = box22839_12_gram6_run32 :=
  run_from_eq row22839Orientation.signs 32 2 0x40316490a27343a2a34142314031a154a273425343a2a3414231a574a154a27343a27532a3414231a5747354a154a2737532a341a5747354a1547532a574735421303210 box22839_12_gram6_run0_eq (box22839_12_gram6_run32_eq)

private def box22839_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram6_run32 0 0 0 5 (191709624810618) false).map Grid.toRows)
private def box22839_12_gram6_left : Option (Grid 12) := box22839_12_gram6_leftRows.map Grid.ofRows
private theorem box22839_12_gram6_left_eq : splitChild? row22839Orientation.signs box22839_12_gram6_run32 0 0 0 5 (191709624810618) false = box22839_12_gram6_left := by decide +kernel

private def box22839_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram6_run32 0 0 0 5 (191709624810618) true).map Grid.toRows)
private def box22839_12_gram6_right : Option (Grid 12) := box22839_12_gram6_rightRows.map Grid.ofRows
private theorem box22839_12_gram6_right_eq : splitChild? row22839Orientation.signs box22839_12_gram6_run32 0 0 0 5 (191709624810618) true = box22839_12_gram6_right := by decide +kernel

private def box22839_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram6_left.bind (run row22839Orientation.signs 32 0x64b5b475b465b7a4b75475326490b4606540321054bab4a5b795b465a57497547354b05495a3b06260527532a541a34140316490654021303210b9a6a6b5b4a54375b265a5747354b7a3a193a743914343a260527532735143514231425032502150954065405310))).map Grid.toRows)
private def box22839_12_gram7_run0 : Option (Grid 12) := box22839_12_gram7_run0Rows.map Grid.ofRows
private theorem box22839_12_gram7_run0_eq : (box22839_12_gram6_left.bind (run row22839Orientation.signs 32 0x64b5b475b465b7a4b75475326490b4606540321054bab4a5b795b465a57497547354b05495a3b06260527532a541a34140316490654021303210b9a6a6b5b4a54375b265a5747354b7a3a193a743914343a260527532735143514231425032502150954065405310)) = box22839_12_gram7_run0 := by decide +kernel

private def box22839_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram7_run0.bind (run row22839Orientation.signs 20 0x64b5b475b465b7a4b75475326490b4606540321054bab4a5b795b465a57497547354b05495a3b062))).map Grid.toRows)
private def box22839_12_gram7_run32 : Option (Grid 12) := box22839_12_gram7_run32Rows.map Grid.ofRows
private theorem box22839_12_gram7_run32_eq : (box22839_12_gram7_run0.bind (run row22839Orientation.signs 20 0x64b5b475b465b7a4b75475326490b4606540321054bab4a5b795b465a57497547354b05495a3b062)) = box22839_12_gram7_run32 := by decide +kernel

private theorem box22839_12_gram7_run : box22839_12_gram6_left.bind (run row22839Orientation.signs 52 0x64b5b475b465b7a4b75475326490b4606540321054bab4a5b795b465a57497547354b05495a3b06260527532a541a34140316490654021303210b9a6a6b5b4a54375b265a5747354b7a3a193a743914343a260527532735143514231425032502150954065405310) = box22839_12_gram7_run32 :=
  run_from_eq row22839Orientation.signs 32 20 0x64b5b475b465b7a4b75475326490b4606540321054bab4a5b795b465a57497547354b05495a3b06260527532a541a34140316490654021303210b9a6a6b5b4a54375b265a5747354b7a3a193a743914343a260527532735143514231425032502150954065405310 box22839_12_gram7_run0_eq (box22839_12_gram7_run32_eq)

def box22839_12_gram7 : Tree 12 := .close 52 0x64b5b475b465b7a4b75475326490b4606540321054bab4a5b795b465a57497547354b05495a3b06260527532a541a34140316490654021303210b9a6a6b5b4a54375b265a5747354b7a3a193a743914343a260527532735143514231425032502150954065405310
private theorem box22839_12_gram7_checked : box22839_12_gram7.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box22839_12_gram7_run (by decide +kernel)

private def box22839_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram6_right.bind (run row22839Orientation.signs 32 0x54baa574b46054bab054b460b054b4a5a574b06260527532a5414031649065403210b2657354a1932153914343a26052753242314031a27343a2423165403210215321505310))).map Grid.toRows)
private def box22839_12_gram8_run0 : Option (Grid 12) := box22839_12_gram8_run0Rows.map Grid.ofRows
private theorem box22839_12_gram8_run0_eq : (box22839_12_gram6_right.bind (run row22839Orientation.signs 32 0x54baa574b46054bab054b460b054b4a5a574b06260527532a5414031649065403210b2657354a1932153914343a26052753242314031a27343a2423165403210215321505310)) = box22839_12_gram8_run0 := by decide +kernel

private def box22839_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram8_run0.bind (run row22839Orientation.signs 3 0x54baa574b460))).map Grid.toRows)
private def box22839_12_gram8_run32 : Option (Grid 12) := box22839_12_gram8_run32Rows.map Grid.ofRows
private theorem box22839_12_gram8_run32_eq : (box22839_12_gram8_run0.bind (run row22839Orientation.signs 3 0x54baa574b460)) = box22839_12_gram8_run32 := by decide +kernel

private theorem box22839_12_gram8_run : box22839_12_gram6_right.bind (run row22839Orientation.signs 35 0x54baa574b46054bab054b460b054b4a5a574b06260527532a5414031649065403210b2657354a1932153914343a26052753242314031a27343a2423165403210215321505310) = box22839_12_gram8_run32 :=
  run_from_eq row22839Orientation.signs 32 3 0x54baa574b46054bab054b460b054b4a5a574b06260527532a5414031649065403210b2657354a1932153914343a26052753242314031a27343a2423165403210215321505310 box22839_12_gram8_run0_eq (box22839_12_gram8_run32_eq)

def box22839_12_gram8 : Tree 12 := .close 35 0x54baa574b46054bab054b460b054b4a5a574b06260527532a5414031649065403210b2657354a1932153914343a26052753242314031a27343a2423165403210215321505310
private theorem box22839_12_gram8_checked : box22839_12_gram8.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box22839_12_gram8_run (by decide +kernel)

def box22839_12_gram6 : Tree 12 := .split 34 0x40316490a27343a2a34142314031a154a273425343a2a3414231a574a154a27343a27532a3414231a5747354a154a2737532a341a5747354a1547532a574735421303210 0 5 (191709624810618) box22839_12_gram7 box22839_12_gram8
private theorem box22839_12_gram6_checked : box22839_12_gram6.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box22839_12_gram6_run box22839_12_gram6_left_eq box22839_12_gram6_right_eq box22839_12_gram7_checked box22839_12_gram8_checked

def box22839_12_gram4 : Tree 12 := .split 6 0x213032102153321021535310 4 5 (51609362886396) box22839_12_gram5 box22839_12_gram6
private theorem box22839_12_gram4_checked : box22839_12_gram4.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box22839_12_gram4_run box22839_12_gram4_left_eq box22839_12_gram4_right_eq box22839_12_gram5_checked box22839_12_gram6_checked

def box22839_12_gram2 : Tree 12 := .split 3 0xa287a7434351 0 5 (174828699692597) box22839_12_gram3 box22839_12_gram4
theorem box22839_12_gram2_checked : box22839_12_gram2.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box22839_12_gram2_run box22839_12_gram2_left_eq box22839_12_gram2_right_eq box22839_12_gram3_checked box22839_12_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
