module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box13.Bounds

/-! # Gram checks for row 12184 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12184_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram0_left.bind (run row12184Orientation.signs 1 0xb052))).map Grid.toRows)
private def box12184_13_gram1_run0 : Option (Grid 12) := box12184_13_gram1_run0Rows.map Grid.ofRows
private theorem box12184_13_gram1_run0_eq : (box12184_13_gram0_left.bind (run row12184Orientation.signs 1 0xb052)) = box12184_13_gram1_run0 := by decide +kernel

private theorem box12184_13_gram1_run : box12184_13_gram0_left.bind (run row12184Orientation.signs 1 0xb052) = box12184_13_gram1_run0 :=
  box12184_13_gram1_run0_eq

private def box12184_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram1_run0 0 0 0 7 (120321873988820) false).map Grid.toRows)
private def box12184_13_gram1_left : Option (Grid 12) := box12184_13_gram1_leftRows.map Grid.ofRows
private theorem box12184_13_gram1_left_eq : splitChild? row12184Orientation.signs box12184_13_gram1_run0 0 0 0 7 (120321873988820) false = box12184_13_gram1_left := by decide +kernel

private def box12184_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram1_run0 0 0 0 7 (120321873988820) true).map Grid.toRows)
private def box12184_13_gram1_right : Option (Grid 12) := box12184_13_gram1_rightRows.map Grid.ofRows
private theorem box12184_13_gram1_right_eq : splitChild? row12184Orientation.signs box12184_13_gram1_run0 0 0 0 7 (120321873988820) true = box12184_13_gram1_right := by decide +kernel

private theorem box12184_13_gram2_run : box12184_13_gram1_left.bind (run row12184Orientation.signs 0 0x0) = box12184_13_gram1_left :=
  run_from_zero row12184Orientation.signs 0 box12184_13_gram1_left

private def box12184_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram1_left 0 0 0 5 (73001715535639) false).map Grid.toRows)
private def box12184_13_gram2_left : Option (Grid 12) := box12184_13_gram2_leftRows.map Grid.ofRows
private theorem box12184_13_gram2_left_eq : splitChild? row12184Orientation.signs box12184_13_gram1_left 0 0 0 5 (73001715535639) false = box12184_13_gram2_left := by decide +kernel

private def box12184_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram1_left 0 0 0 5 (73001715535639) true).map Grid.toRows)
private def box12184_13_gram2_right : Option (Grid 12) := box12184_13_gram2_rightRows.map Grid.ofRows
private theorem box12184_13_gram2_right_eq : splitChild? row12184Orientation.signs box12184_13_gram1_left 0 0 0 5 (73001715535639) true = box12184_13_gram2_right := by decide +kernel

private def box12184_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram2_left.bind (run row12184Orientation.signs 4 0x87b587a585708750))).map Grid.toRows)
private def box12184_13_gram3_run0 : Option (Grid 12) := box12184_13_gram3_run0Rows.map Grid.ofRows
private theorem box12184_13_gram3_run0_eq : (box12184_13_gram2_left.bind (run row12184Orientation.signs 4 0x87b587a585708750)) = box12184_13_gram3_run0 := by decide +kernel

private theorem box12184_13_gram3_run : box12184_13_gram2_left.bind (run row12184Orientation.signs 4 0x87b587a585708750) = box12184_13_gram3_run0 :=
  box12184_13_gram3_run0_eq

def box12184_13_gram3 : Tree 12 := .close 4 0x87b587a585708750
private theorem box12184_13_gram3_checked : box12184_13_gram3.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box12184_13_gram3_run (by decide +kernel)

private theorem box12184_13_gram4_run : box12184_13_gram2_right.bind (run row12184Orientation.signs 0 0x0) = box12184_13_gram2_right :=
  run_from_zero row12184Orientation.signs 0 box12184_13_gram2_right

private def box12184_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram2_right 0 0 0 7 (76002818065444) false).map Grid.toRows)
private def box12184_13_gram4_left : Option (Grid 12) := box12184_13_gram4_leftRows.map Grid.ofRows
private theorem box12184_13_gram4_left_eq : splitChild? row12184Orientation.signs box12184_13_gram2_right 0 0 0 7 (76002818065444) false = box12184_13_gram4_left := by decide +kernel

private def box12184_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram2_right 0 0 0 7 (76002818065444) true).map Grid.toRows)
private def box12184_13_gram4_right : Option (Grid 12) := box12184_13_gram4_rightRows.map Grid.ofRows
private theorem box12184_13_gram4_right_eq : splitChild? row12184Orientation.signs box12184_13_gram2_right 0 0 0 7 (76002818065444) true = box12184_13_gram4_right := by decide +kernel

private def box12184_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram4_left.bind (run row12184Orientation.signs 4 0x87b587a585708730))).map Grid.toRows)
private def box12184_13_gram5_run0 : Option (Grid 12) := box12184_13_gram5_run0Rows.map Grid.ofRows
private theorem box12184_13_gram5_run0_eq : (box12184_13_gram4_left.bind (run row12184Orientation.signs 4 0x87b587a585708730)) = box12184_13_gram5_run0 := by decide +kernel

private theorem box12184_13_gram5_run : box12184_13_gram4_left.bind (run row12184Orientation.signs 4 0x87b587a585708730) = box12184_13_gram5_run0 :=
  box12184_13_gram5_run0_eq

def box12184_13_gram5 : Tree 12 := .close 4 0x87b587a585708730
private theorem box12184_13_gram5_checked : box12184_13_gram5.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box12184_13_gram5_run (by decide +kernel)

private def box12184_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram4_right.bind (run row12184Orientation.signs 8 0x80b7b075507370535320321021708730))).map Grid.toRows)
private def box12184_13_gram6_run0 : Option (Grid 12) := box12184_13_gram6_run0Rows.map Grid.ofRows
private theorem box12184_13_gram6_run0_eq : (box12184_13_gram4_right.bind (run row12184Orientation.signs 8 0x80b7b075507370535320321021708730)) = box12184_13_gram6_run0 := by decide +kernel

private theorem box12184_13_gram6_run : box12184_13_gram4_right.bind (run row12184Orientation.signs 8 0x80b7b075507370535320321021708730) = box12184_13_gram6_run0 :=
  box12184_13_gram6_run0_eq

def box12184_13_gram6 : Tree 12 := .close 8 0x80b7b075507370535320321021708730
private theorem box12184_13_gram6_checked : box12184_13_gram6.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box12184_13_gram6_run (by decide +kernel)

def box12184_13_gram4 : Tree 12 := .split 0 0x0 0 7 (76002818065444) box12184_13_gram5 box12184_13_gram6
private theorem box12184_13_gram4_checked : box12184_13_gram4.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box12184_13_gram4_run box12184_13_gram4_left_eq box12184_13_gram4_right_eq box12184_13_gram5_checked box12184_13_gram6_checked

def box12184_13_gram2 : Tree 12 := .split 0 0x0 0 5 (73001715535639) box12184_13_gram3 box12184_13_gram4
private theorem box12184_13_gram2_checked : box12184_13_gram2.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box12184_13_gram2_run box12184_13_gram2_left_eq box12184_13_gram2_right_eq box12184_13_gram3_checked box12184_13_gram4_checked

private theorem box12184_13_gram7_run : box12184_13_gram1_right.bind (run row12184Orientation.signs 0 0x0) = box12184_13_gram1_right :=
  run_from_zero row12184Orientation.signs 0 box12184_13_gram1_right

private def box12184_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram1_right 0 0 0 5 (73001715535639) false).map Grid.toRows)
private def box12184_13_gram7_left : Option (Grid 12) := box12184_13_gram7_leftRows.map Grid.ofRows
private theorem box12184_13_gram7_left_eq : splitChild? row12184Orientation.signs box12184_13_gram1_right 0 0 0 5 (73001715535639) false = box12184_13_gram7_left := by decide +kernel

private def box12184_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram1_right 0 0 0 5 (73001715535639) true).map Grid.toRows)
private def box12184_13_gram7_right : Option (Grid 12) := box12184_13_gram7_rightRows.map Grid.ofRows
private theorem box12184_13_gram7_right_eq : splitChild? row12184Orientation.signs box12184_13_gram1_right 0 0 0 5 (73001715535639) true = box12184_13_gram7_right := by decide +kernel

private def box12184_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram7_left.bind (run row12184Orientation.signs 3 0x307570535320))).map Grid.toRows)
private def box12184_13_gram8_run0 : Option (Grid 12) := box12184_13_gram8_run0Rows.map Grid.ofRows
private theorem box12184_13_gram8_run0_eq : (box12184_13_gram7_left.bind (run row12184Orientation.signs 3 0x307570535320)) = box12184_13_gram8_run0 := by decide +kernel

private theorem box12184_13_gram8_run : box12184_13_gram7_left.bind (run row12184Orientation.signs 3 0x307570535320) = box12184_13_gram8_run0 :=
  box12184_13_gram8_run0_eq

def box12184_13_gram8 : Tree 12 := .close 3 0x307570535320
private theorem box12184_13_gram8_checked : box12184_13_gram8.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box12184_13_gram8_run (by decide +kernel)

private def box12184_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram7_right.bind (run row12184Orientation.signs 1 0xa052))).map Grid.toRows)
private def box12184_13_gram9_run0 : Option (Grid 12) := box12184_13_gram9_run0Rows.map Grid.ofRows
private theorem box12184_13_gram9_run0_eq : (box12184_13_gram7_right.bind (run row12184Orientation.signs 1 0xa052)) = box12184_13_gram9_run0 := by decide +kernel

private theorem box12184_13_gram9_run : box12184_13_gram7_right.bind (run row12184Orientation.signs 1 0xa052) = box12184_13_gram9_run0 :=
  box12184_13_gram9_run0_eq

private def box12184_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram9_run0 0 0 0 7 (164640929912196) false).map Grid.toRows)
private def box12184_13_gram9_left : Option (Grid 12) := box12184_13_gram9_leftRows.map Grid.ofRows
private theorem box12184_13_gram9_left_eq : splitChild? row12184Orientation.signs box12184_13_gram9_run0 0 0 0 7 (164640929912196) false = box12184_13_gram9_left := by decide +kernel

private def box12184_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram9_run0 0 0 0 7 (164640929912196) true).map Grid.toRows)
private def box12184_13_gram9_right : Option (Grid 12) := box12184_13_gram9_rightRows.map Grid.ofRows
private theorem box12184_13_gram9_right_eq : splitChild? row12184Orientation.signs box12184_13_gram9_run0 0 0 0 7 (164640929912196) true = box12184_13_gram9_right := by decide +kernel

private def box12184_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram9_left.bind (run row12184Orientation.signs 12 0x537050737053532032102170725050737053532032102170))).map Grid.toRows)
private def box12184_13_gram10_run0 : Option (Grid 12) := box12184_13_gram10_run0Rows.map Grid.ofRows
private theorem box12184_13_gram10_run0_eq : (box12184_13_gram9_left.bind (run row12184Orientation.signs 12 0x537050737053532032102170725050737053532032102170)) = box12184_13_gram10_run0 := by decide +kernel

private theorem box12184_13_gram10_run : box12184_13_gram9_left.bind (run row12184Orientation.signs 12 0x537050737053532032102170725050737053532032102170) = box12184_13_gram10_run0 :=
  box12184_13_gram10_run0_eq

def box12184_13_gram10 : Tree 12 := .close 12 0x537050737053532032102170725050737053532032102170
private theorem box12184_13_gram10_checked : box12184_13_gram10.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box12184_13_gram10_run (by decide +kernel)

private theorem box12184_13_gram11_run : box12184_13_gram9_right.bind (run row12184Orientation.signs 0 0x0) = box12184_13_gram9_right :=
  run_from_zero row12184Orientation.signs 0 box12184_13_gram9_right

private def box12184_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram9_right 0 0 0 5 (95661427252294) false).map Grid.toRows)
private def box12184_13_gram11_left : Option (Grid 12) := box12184_13_gram11_leftRows.map Grid.ofRows
private theorem box12184_13_gram11_left_eq : splitChild? row12184Orientation.signs box12184_13_gram9_right 0 0 0 5 (95661427252294) false = box12184_13_gram11_left := by decide +kernel

private def box12184_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram9_right 0 0 0 5 (95661427252294) true).map Grid.toRows)
private def box12184_13_gram11_right : Option (Grid 12) := box12184_13_gram11_rightRows.map Grid.ofRows
private theorem box12184_13_gram11_right_eq : splitChild? row12184Orientation.signs box12184_13_gram9_right 0 0 0 5 (95661427252294) true = box12184_13_gram11_right := by decide +kernel

private def box12184_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram11_left.bind (run row12184Orientation.signs 10 0x70535370531051a0a0537053531051a0a0755120))).map Grid.toRows)
private def box12184_13_gram12_run0 : Option (Grid 12) := box12184_13_gram12_run0Rows.map Grid.ofRows
private theorem box12184_13_gram12_run0_eq : (box12184_13_gram11_left.bind (run row12184Orientation.signs 10 0x70535370531051a0a0537053531051a0a0755120)) = box12184_13_gram12_run0 := by decide +kernel

private theorem box12184_13_gram12_run : box12184_13_gram11_left.bind (run row12184Orientation.signs 10 0x70535370531051a0a0537053531051a0a0755120) = box12184_13_gram12_run0 :=
  box12184_13_gram12_run0_eq

def box12184_13_gram12 : Tree 12 := .close 10 0x70535370531051a0a0537053531051a0a0755120
private theorem box12184_13_gram12_checked : box12184_13_gram12.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box12184_13_gram12_run (by decide +kernel)

private def box12184_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram11_right.bind (run row12184Orientation.signs 5 0x531051a0a130a075a052))).map Grid.toRows)
private def box12184_13_gram13_run0 : Option (Grid 12) := box12184_13_gram13_run0Rows.map Grid.ofRows
private theorem box12184_13_gram13_run0_eq : (box12184_13_gram11_right.bind (run row12184Orientation.signs 5 0x531051a0a130a075a052)) = box12184_13_gram13_run0 := by decide +kernel

private theorem box12184_13_gram13_run : box12184_13_gram11_right.bind (run row12184Orientation.signs 5 0x531051a0a130a075a052) = box12184_13_gram13_run0 :=
  box12184_13_gram13_run0_eq

private def box12184_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram13_run0 0 0 0 7 (186800457873884) false).map Grid.toRows)
private def box12184_13_gram13_left : Option (Grid 12) := box12184_13_gram13_leftRows.map Grid.ofRows
private theorem box12184_13_gram13_left_eq : splitChild? row12184Orientation.signs box12184_13_gram13_run0 0 0 0 7 (186800457873884) false = box12184_13_gram13_left := by decide +kernel

private def box12184_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram13_run0 0 0 0 7 (186800457873884) true).map Grid.toRows)
private def box12184_13_gram13_right : Option (Grid 12) := box12184_13_gram13_rightRows.map Grid.ofRows
private theorem box12184_13_gram13_right_eq : splitChild? row12184Orientation.signs box12184_13_gram13_run0 0 0 0 7 (186800457873884) true = box12184_13_gram13_right := by decide +kernel

private def box12184_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram13_left.bind (run row12184Orientation.signs 2 0x70535370))).map Grid.toRows)
private def box12184_13_gram14_run0 : Option (Grid 12) := box12184_13_gram14_run0Rows.map Grid.ofRows
private theorem box12184_13_gram14_run0_eq : (box12184_13_gram13_left.bind (run row12184Orientation.signs 2 0x70535370)) = box12184_13_gram14_run0 := by decide +kernel

private theorem box12184_13_gram14_run : box12184_13_gram13_left.bind (run row12184Orientation.signs 2 0x70535370) = box12184_13_gram14_run0 :=
  box12184_13_gram14_run0_eq

def box12184_13_gram14 : Tree 12 := .close 2 0x70535370
private theorem box12184_13_gram14_checked : box12184_13_gram14.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box12184_13_gram14_run (by decide +kernel)

private def box12184_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram13_right.bind (run row12184Orientation.signs 32 0x84a0849090b6b98686b5b075607585a380a3a05360539062653260324051a8b054a0513053205120321086b992b8a3b7b6a7b98686b5b0a5a675b3756375a07585a382a380a3b073a0735073a05370536532405121505130213053205120321086b9a3b7b6a7a675b37563755073a653a253653263702150513021305320321053b7b3a563756053653263703250215051302130532060753270517072507230))).map Grid.toRows)
private def box12184_13_gram15_run0 : Option (Grid 12) := box12184_13_gram15_run0Rows.map Grid.ofRows
private theorem box12184_13_gram15_run0_eq : (box12184_13_gram13_right.bind (run row12184Orientation.signs 32 0x84a0849090b6b98686b5b075607585a380a3a05360539062653260324051a8b054a0513053205120321086b992b8a3b7b6a7b98686b5b0a5a675b3756375a07585a382a380a3b073a0735073a05370536532405121505130213053205120321086b9a3b7b6a7a675b37563755073a653a253653263702150513021305320321053b7b3a563756053653263703250215051302130532060753270517072507230)) = box12184_13_gram15_run0 := by decide +kernel

private def box12184_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram15_run0.bind (run row12184Orientation.signs 32 0x84a0849090b6b98686b5b075607585a380a3a05360539062653260324051a8b054a0513053205120321086b992b8a3b7b6a7b98686b5b0a5a675b3756375a07585a382a380a3b073a0735073a053705365324051215051302130532051203210))).map Grid.toRows)
private def box12184_13_gram15_run32 : Option (Grid 12) := box12184_13_gram15_run32Rows.map Grid.ofRows
private theorem box12184_13_gram15_run32_eq : (box12184_13_gram15_run0.bind (run row12184Orientation.signs 32 0x84a0849090b6b98686b5b075607585a380a3a05360539062653260324051a8b054a0513053205120321086b992b8a3b7b6a7b98686b5b0a5a675b3756375a07585a382a380a3b073a0735073a053705365324051215051302130532051203210)) = box12184_13_gram15_run32 := by decide +kernel

private def box12184_13_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram15_run32.bind (run row12184Orientation.signs 16 0x84a0849090b6b98686b5b075607585a380a3a05360539062653260324051a8b0))).map Grid.toRows)
private def box12184_13_gram15_run64 : Option (Grid 12) := box12184_13_gram15_run64Rows.map Grid.ofRows
private theorem box12184_13_gram15_run64_eq : (box12184_13_gram15_run32.bind (run row12184Orientation.signs 16 0x84a0849090b6b98686b5b075607585a380a3a05360539062653260324051a8b0)) = box12184_13_gram15_run64 := by decide +kernel

private theorem box12184_13_gram15_run : box12184_13_gram13_right.bind (run row12184Orientation.signs 80 0x84a0849090b6b98686b5b075607585a380a3a05360539062653260324051a8b054a0513053205120321086b992b8a3b7b6a7b98686b5b0a5a675b3756375a07585a382a380a3b073a0735073a05370536532405121505130213053205120321086b9a3b7b6a7a675b37563755073a653a253653263702150513021305320321053b7b3a563756053653263703250215051302130532060753270517072507230) = box12184_13_gram15_run64 :=
  run_from_eq row12184Orientation.signs 32 48 0x84a0849090b6b98686b5b075607585a380a3a05360539062653260324051a8b054a0513053205120321086b992b8a3b7b6a7b98686b5b0a5a675b3756375a07585a382a380a3b073a0735073a05370536532405121505130213053205120321086b9a3b7b6a7a675b37563755073a653a253653263702150513021305320321053b7b3a563756053653263703250215051302130532060753270517072507230 box12184_13_gram15_run0_eq (run_from_eq row12184Orientation.signs 32 16 0x84a0849090b6b98686b5b075607585a380a3a05360539062653260324051a8b054a0513053205120321086b992b8a3b7b6a7b98686b5b0a5a675b3756375a07585a382a380a3b073a0735073a053705365324051215051302130532051203210 box12184_13_gram15_run32_eq (box12184_13_gram15_run64_eq))

def box12184_13_gram15 : Tree 12 := .close 80 0x84a0849090b6b98686b5b075607585a380a3a05360539062653260324051a8b054a0513053205120321086b992b8a3b7b6a7b98686b5b0a5a675b3756375a07585a382a380a3b073a0735073a05370536532405121505130213053205120321086b9a3b7b6a7a675b37563755073a653a253653263702150513021305320321053b7b3a563756053653263703250215051302130532060753270517072507230
private theorem box12184_13_gram15_checked : box12184_13_gram15.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box12184_13_gram15_run (by decide +kernel)

def box12184_13_gram13 : Tree 12 := .split 5 0x531051a0a130a075a052 0 7 (186800457873884) box12184_13_gram14 box12184_13_gram15
private theorem box12184_13_gram13_checked : box12184_13_gram13.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box12184_13_gram13_run box12184_13_gram13_left_eq box12184_13_gram13_right_eq box12184_13_gram14_checked box12184_13_gram15_checked

def box12184_13_gram11 : Tree 12 := .split 0 0x0 0 5 (95661427252294) box12184_13_gram12 box12184_13_gram13
private theorem box12184_13_gram11_checked : box12184_13_gram11.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box12184_13_gram11_run box12184_13_gram11_left_eq box12184_13_gram11_right_eq box12184_13_gram12_checked box12184_13_gram13_checked

def box12184_13_gram9 : Tree 12 := .split 1 0xa052 0 7 (164640929912196) box12184_13_gram10 box12184_13_gram11
private theorem box12184_13_gram9_checked : box12184_13_gram9.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box12184_13_gram9_run box12184_13_gram9_left_eq box12184_13_gram9_right_eq box12184_13_gram10_checked box12184_13_gram11_checked

def box12184_13_gram7 : Tree 12 := .split 0 0x0 0 5 (73001715535639) box12184_13_gram8 box12184_13_gram9
private theorem box12184_13_gram7_checked : box12184_13_gram7.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box12184_13_gram7_run box12184_13_gram7_left_eq box12184_13_gram7_right_eq box12184_13_gram8_checked box12184_13_gram9_checked

def box12184_13_gram1 : Tree 12 := .split 1 0xb052 0 7 (120321873988820) box12184_13_gram2 box12184_13_gram7
theorem box12184_13_gram1_checked : box12184_13_gram1.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box12184_13_gram1_run box12184_13_gram1_left_eq box12184_13_gram1_right_eq box12184_13_gram2_checked box12184_13_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
