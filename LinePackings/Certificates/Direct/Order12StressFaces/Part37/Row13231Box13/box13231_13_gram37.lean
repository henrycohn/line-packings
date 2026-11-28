module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box13.Bounds

/-! # Gram checks for row 13231 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13231_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram23_right.bind (run row13231Orientation.signs 4 0xa5b7a3b4ba747543))).map Grid.toRows)
private def box13231_13_gram37_run0 : Option (Grid 12) := box13231_13_gram37_run0Rows.map Grid.ofRows
private theorem box13231_13_gram37_run0_eq : (box13231_13_gram23_right.bind (run row13231Orientation.signs 4 0xa5b7a3b4ba747543)) = box13231_13_gram37_run0 := by decide +kernel

private theorem box13231_13_gram37_run : box13231_13_gram23_right.bind (run row13231Orientation.signs 4 0xa5b7a3b4ba747543) = box13231_13_gram37_run0 :=
  box13231_13_gram37_run0_eq

private def box13231_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram37_run0 0 0 3 4 (49213705954008) false).map Grid.toRows)
private def box13231_13_gram37_left : Option (Grid 12) := box13231_13_gram37_leftRows.map Grid.ofRows
private theorem box13231_13_gram37_left_eq : splitChild? row13231Orientation.signs box13231_13_gram37_run0 0 0 3 4 (49213705954008) false = box13231_13_gram37_left := by decide +kernel

private def box13231_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram37_run0 0 0 3 4 (49213705954008) true).map Grid.toRows)
private def box13231_13_gram37_right : Option (Grid 12) := box13231_13_gram37_rightRows.map Grid.ofRows
private theorem box13231_13_gram37_right_eq : splitChild? row13231Orientation.signs box13231_13_gram37_run0 0 0 3 4 (49213705954008) true = box13231_13_gram37_right := by decide +kernel

private def box13231_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram37_left.bind (run row13231Orientation.signs 22 0x512050434071a9b7b9437043b1a79374705454b3754350439041b3a793845384a374a35454b3847384534031))).map Grid.toRows)
private def box13231_13_gram38_run0 : Option (Grid 12) := box13231_13_gram38_run0Rows.map Grid.ofRows
private theorem box13231_13_gram38_run0_eq : (box13231_13_gram37_left.bind (run row13231Orientation.signs 22 0x512050434071a9b7b9437043b1a79374705454b3754350439041b3a793845384a374a35454b3847384534031)) = box13231_13_gram38_run0 := by decide +kernel

private theorem box13231_13_gram38_run : box13231_13_gram37_left.bind (run row13231Orientation.signs 22 0x512050434071a9b7b9437043b1a79374705454b3754350439041b3a793845384a374a35454b3847384534031) = box13231_13_gram38_run0 :=
  box13231_13_gram38_run0_eq

private def box13231_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram38_run0 0 0 4 7 (-82395063492341) false).map Grid.toRows)
private def box13231_13_gram38_left : Option (Grid 12) := box13231_13_gram38_leftRows.map Grid.ofRows
private theorem box13231_13_gram38_left_eq : splitChild? row13231Orientation.signs box13231_13_gram38_run0 0 0 4 7 (-82395063492341) false = box13231_13_gram38_left := by decide +kernel

private def box13231_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram38_run0 0 0 4 7 (-82395063492341) true).map Grid.toRows)
private def box13231_13_gram38_right : Option (Grid 12) := box13231_13_gram38_rightRows.map Grid.ofRows
private theorem box13231_13_gram38_right_eq : splitChild? row13231Orientation.signs box13231_13_gram38_run0 0 0 4 7 (-82395063492341) true = box13231_13_gram38_right := by decide +kernel

private def box13231_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram38_left.bind (run row13231Orientation.signs 11 0x538454b38453538454b3b3a7b9a4ba74a974a3745174))).map Grid.toRows)
private def box13231_13_gram39_run0 : Option (Grid 12) := box13231_13_gram39_run0Rows.map Grid.ofRows
private theorem box13231_13_gram39_run0_eq : (box13231_13_gram38_left.bind (run row13231Orientation.signs 11 0x538454b38453538454b3b3a7b9a4ba74a974a3745174)) = box13231_13_gram39_run0 := by decide +kernel

private theorem box13231_13_gram39_run : box13231_13_gram38_left.bind (run row13231Orientation.signs 11 0x538454b38453538454b3b3a7b9a4ba74a974a3745174) = box13231_13_gram39_run0 :=
  box13231_13_gram39_run0_eq

private def box13231_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram39_run0 0 0 3 4 (38447999028168) false).map Grid.toRows)
private def box13231_13_gram39_left : Option (Grid 12) := box13231_13_gram39_leftRows.map Grid.ofRows
private theorem box13231_13_gram39_left_eq : splitChild? row13231Orientation.signs box13231_13_gram39_run0 0 0 3 4 (38447999028168) false = box13231_13_gram39_left := by decide +kernel

private def box13231_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram39_run0 0 0 3 4 (38447999028168) true).map Grid.toRows)
private def box13231_13_gram39_right : Option (Grid 12) := box13231_13_gram39_rightRows.map Grid.ofRows
private theorem box13231_13_gram39_right_eq : splitChild? row13231Orientation.signs box13231_13_gram39_run0 0 0 3 4 (38447999028168) true = box13231_13_gram39_right := by decide +kernel

private def box13231_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram39_left.bind (run row13231Orientation.signs 32 0x907660749043605276a165a140716170619493849184a15454b351838453605276a160b961a8a5b7b6a476a465a4619453849084a574a15454b371835183a8738453b94375439143814370435043407164a8a5b7b3a793845384a37454b38473845375437143b043904370434031))).map Grid.toRows)
private def box13231_13_gram40_run0 : Option (Grid 12) := box13231_13_gram40_run0Rows.map Grid.ofRows
private theorem box13231_13_gram40_run0_eq : (box13231_13_gram39_left.bind (run row13231Orientation.signs 32 0x907660749043605276a165a140716170619493849184a15454b351838453605276a160b961a8a5b7b6a476a465a4619453849084a574a15454b371835183a8738453b94375439143814370435043407164a8a5b7b3a793845384a37454b38473845375437143b043904370434031)) = box13231_13_gram40_run0 := by decide +kernel

private def box13231_13_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram40_run0.bind (run row13231Orientation.signs 23 0x907660749043605276a165a140716170619493849184a15454b351838453605276a160b961a8a5b7b6a476a465a4))).map Grid.toRows)
private def box13231_13_gram40_run32 : Option (Grid 12) := box13231_13_gram40_run32Rows.map Grid.ofRows
private theorem box13231_13_gram40_run32_eq : (box13231_13_gram40_run0.bind (run row13231Orientation.signs 23 0x907660749043605276a165a140716170619493849184a15454b351838453605276a160b961a8a5b7b6a476a465a4)) = box13231_13_gram40_run32 := by decide +kernel

private theorem box13231_13_gram40_run : box13231_13_gram39_left.bind (run row13231Orientation.signs 55 0x907660749043605276a165a140716170619493849184a15454b351838453605276a160b961a8a5b7b6a476a465a4619453849084a574a15454b371835183a8738453b94375439143814370435043407164a8a5b7b3a793845384a37454b38473845375437143b043904370434031) = box13231_13_gram40_run32 :=
  run_from_eq row13231Orientation.signs 32 23 0x907660749043605276a165a140716170619493849184a15454b351838453605276a160b961a8a5b7b6a476a465a4619453849084a574a15454b371835183a8738453b94375439143814370435043407164a8a5b7b3a793845384a37454b38473845375437143b043904370434031 box13231_13_gram40_run0_eq (box13231_13_gram40_run32_eq)

def box13231_13_gram40 : Tree 12 := .close 55 0x907660749043605276a165a140716170619493849184a15454b351838453605276a160b961a8a5b7b6a476a465a4619453849084a574a15454b371835183a8738453b94375439143814370435043407164a8a5b7b3a793845384a37454b38473845375437143b043904370434031
private theorem box13231_13_gram40_checked : box13231_13_gram40.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram39_left = true :=
  Tree.checkToFrom_close_eq box13231_13_gram40_run (by decide +kernel)

private def box13231_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram39_right.bind (run row13231Orientation.signs 32 0xa29692a442939243a2514250215032405198a5b792a642a6a29654b3954375439143814351435043a251425192b0b250215064a8a5b7a1b4938453849084b17454b384737543b14371435143b043904380435043b0414031))).map Grid.toRows)
private def box13231_13_gram41_run0 : Option (Grid 12) := box13231_13_gram41_run0Rows.map Grid.ofRows
private theorem box13231_13_gram41_run0_eq : (box13231_13_gram39_right.bind (run row13231Orientation.signs 32 0xa29692a442939243a2514250215032405198a5b792a642a6a29654b3954375439143814351435043a251425192b0b250215064a8a5b7a1b4938453849084b17454b384737543b14371435143b043904380435043b0414031)) = box13231_13_gram41_run0 := by decide +kernel

private def box13231_13_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram41_run0.bind (run row13231Orientation.signs 12 0xa29692a442939243a2514250215032405198a5b792a642a6))).map Grid.toRows)
private def box13231_13_gram41_run32 : Option (Grid 12) := box13231_13_gram41_run32Rows.map Grid.ofRows
private theorem box13231_13_gram41_run32_eq : (box13231_13_gram41_run0.bind (run row13231Orientation.signs 12 0xa29692a442939243a2514250215032405198a5b792a642a6)) = box13231_13_gram41_run32 := by decide +kernel

private theorem box13231_13_gram41_run : box13231_13_gram39_right.bind (run row13231Orientation.signs 44 0xa29692a442939243a2514250215032405198a5b792a642a6a29654b3954375439143814351435043a251425192b0b250215064a8a5b7a1b4938453849084b17454b384737543b14371435143b043904380435043b0414031) = box13231_13_gram41_run32 :=
  run_from_eq row13231Orientation.signs 32 12 0xa29692a442939243a2514250215032405198a5b792a642a6a29654b3954375439143814351435043a251425192b0b250215064a8a5b7a1b4938453849084b17454b384737543b14371435143b043904380435043b0414031 box13231_13_gram41_run0_eq (box13231_13_gram41_run32_eq)

def box13231_13_gram41 : Tree 12 := .close 44 0xa29692a442939243a2514250215032405198a5b792a642a6a29654b3954375439143814351435043a251425192b0b250215064a8a5b7a1b4938453849084b17454b384737543b14371435143b043904380435043b0414031
private theorem box13231_13_gram41_checked : box13231_13_gram41.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram39_right = true :=
  Tree.checkToFrom_close_eq box13231_13_gram41_run (by decide +kernel)

def box13231_13_gram39 : Tree 12 := .split 11 0x538454b38453538454b3b3a7b9a4ba74a974a3745174 3 4 (38447999028168) box13231_13_gram40 box13231_13_gram41
private theorem box13231_13_gram39_checked : box13231_13_gram39.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram38_left = true :=
  Tree.checkToFrom_split_eq box13231_13_gram39_run box13231_13_gram39_left_eq box13231_13_gram39_right_eq box13231_13_gram40_checked box13231_13_gram41_checked

private def box13231_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram38_right.bind (run row13231Orientation.signs 26 0x4250a5b742512150504340715384a974a07454b371835183845375438143a9b7b3a75384ba74a374537451745483847370434071))).map Grid.toRows)
private def box13231_13_gram42_run0 : Option (Grid 12) := box13231_13_gram42_run0Rows.map Grid.ofRows
private theorem box13231_13_gram42_run0_eq : (box13231_13_gram38_right.bind (run row13231Orientation.signs 26 0x4250a5b742512150504340715384a974a07454b371835183845375438143a9b7b3a75384ba74a374537451745483847370434071)) = box13231_13_gram42_run0 := by decide +kernel

private theorem box13231_13_gram42_run : box13231_13_gram38_right.bind (run row13231Orientation.signs 26 0x4250a5b742512150504340715384a974a07454b371835183845375438143a9b7b3a75384ba74a374537451745483847370434071) = box13231_13_gram42_run0 :=
  box13231_13_gram42_run0_eq

private def box13231_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram42_run0 0 0 3 4 (38447999028168) false).map Grid.toRows)
private def box13231_13_gram42_left : Option (Grid 12) := box13231_13_gram42_leftRows.map Grid.ofRows
private theorem box13231_13_gram42_left_eq : splitChild? row13231Orientation.signs box13231_13_gram42_run0 0 0 3 4 (38447999028168) false = box13231_13_gram42_left := by decide +kernel

private def box13231_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram42_run0 0 0 3 4 (38447999028168) true).map Grid.toRows)
private def box13231_13_gram42_right : Option (Grid 12) := box13231_13_gram42_rightRows.map Grid.ofRows
private theorem box13231_13_gram42_right_eq : splitChild? row13231Orientation.signs box13231_13_gram42_run0 0 0 3 4 (38447999028168) true = box13231_13_gram42_right := by decide +kernel

private def box13231_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram42_left.bind (run row13231Orientation.signs 3 0x538453748473))).map Grid.toRows)
private def box13231_13_gram43_run0 : Option (Grid 12) := box13231_13_gram43_run0Rows.map Grid.ofRows
private theorem box13231_13_gram43_run0_eq : (box13231_13_gram42_left.bind (run row13231Orientation.signs 3 0x538453748473)) = box13231_13_gram43_run0 := by decide +kernel

private theorem box13231_13_gram43_run : box13231_13_gram42_left.bind (run row13231Orientation.signs 3 0x538453748473) = box13231_13_gram43_run0 :=
  box13231_13_gram43_run0_eq

def box13231_13_gram43 : Tree 12 := .close 3 0x538453748473
private theorem box13231_13_gram43_checked : box13231_13_gram43.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box13231_13_gram43_run (by decide +kernel)

private def box13231_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram42_right.bind (run row13231Orientation.signs 28 0x504350a2a052a25121505198a5b7a2969285a1b495a45384b17491745174a0748254a0545483718384738453754391438143704350434031))).map Grid.toRows)
private def box13231_13_gram44_run0 : Option (Grid 12) := box13231_13_gram44_run0Rows.map Grid.ofRows
private theorem box13231_13_gram44_run0_eq : (box13231_13_gram42_right.bind (run row13231Orientation.signs 28 0x504350a2a052a25121505198a5b7a2969285a1b495a45384b17491745174a0748254a0545483718384738453754391438143704350434031)) = box13231_13_gram44_run0 := by decide +kernel

private theorem box13231_13_gram44_run : box13231_13_gram42_right.bind (run row13231Orientation.signs 28 0x504350a2a052a25121505198a5b7a2969285a1b495a45384b17491745174a0748254a0545483718384738453754391438143704350434031) = box13231_13_gram44_run0 :=
  box13231_13_gram44_run0_eq

def box13231_13_gram44 : Tree 12 := .close 28 0x504350a2a052a25121505198a5b7a2969285a1b495a45384b17491745174a0748254a0545483718384738453754391438143704350434031
private theorem box13231_13_gram44_checked : box13231_13_gram44.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram42_right = true :=
  Tree.checkToFrom_close_eq box13231_13_gram44_run (by decide +kernel)

def box13231_13_gram42 : Tree 12 := .split 26 0x4250a5b742512150504340715384a974a07454b371835183845375438143a9b7b3a75384ba74a374537451745483847370434071 3 4 (38447999028168) box13231_13_gram43 box13231_13_gram44
private theorem box13231_13_gram42_checked : box13231_13_gram42.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram38_right = true :=
  Tree.checkToFrom_split_eq box13231_13_gram42_run box13231_13_gram42_left_eq box13231_13_gram42_right_eq box13231_13_gram43_checked box13231_13_gram44_checked

def box13231_13_gram38 : Tree 12 := .split 22 0x512050434071a9b7b9437043b1a79374705454b3754350439041b3a793845384a374a35454b3847384534031 4 7 (-82395063492341) box13231_13_gram39 box13231_13_gram42
private theorem box13231_13_gram38_checked : box13231_13_gram38.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram37_left = true :=
  Tree.checkToFrom_split_eq box13231_13_gram38_run box13231_13_gram38_left_eq box13231_13_gram38_right_eq box13231_13_gram39_checked box13231_13_gram42_checked

private def box13231_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram37_right.bind (run row13231Orientation.signs 7 0x5140b1a7b0545043a04190414031))).map Grid.toRows)
private def box13231_13_gram45_run0 : Option (Grid 12) := box13231_13_gram45_run0Rows.map Grid.ofRows
private theorem box13231_13_gram45_run0_eq : (box13231_13_gram37_right.bind (run row13231Orientation.signs 7 0x5140b1a7b0545043a04190414031)) = box13231_13_gram45_run0 := by decide +kernel

private theorem box13231_13_gram45_run : box13231_13_gram37_right.bind (run row13231Orientation.signs 7 0x5140b1a7b0545043a04190414031) = box13231_13_gram45_run0 :=
  box13231_13_gram45_run0_eq

private def box13231_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram45_run0 0 0 4 7 (-82395063492341) false).map Grid.toRows)
private def box13231_13_gram45_left : Option (Grid 12) := box13231_13_gram45_leftRows.map Grid.ofRows
private theorem box13231_13_gram45_left_eq : splitChild? row13231Orientation.signs box13231_13_gram45_run0 0 0 4 7 (-82395063492341) false = box13231_13_gram45_left := by decide +kernel

private def box13231_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram45_run0 0 0 4 7 (-82395063492341) true).map Grid.toRows)
private def box13231_13_gram45_right : Option (Grid 12) := box13231_13_gram45_rightRows.map Grid.ofRows
private theorem box13231_13_gram45_right_eq : splitChild? row13231Orientation.signs box13231_13_gram45_run0 0 0 4 7 (-82395063492341) true = box13231_13_gram45_right := by decide +kernel

private def box13231_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram45_left.bind (run row13231Orientation.signs 8 0xb9a4a97454b3a9b7b3a7ba74a3748473))).map Grid.toRows)
private def box13231_13_gram46_run0 : Option (Grid 12) := box13231_13_gram46_run0Rows.map Grid.ofRows
private theorem box13231_13_gram46_run0_eq : (box13231_13_gram45_left.bind (run row13231Orientation.signs 8 0xb9a4a97454b3a9b7b3a7ba74a3748473)) = box13231_13_gram46_run0 := by decide +kernel

private theorem box13231_13_gram46_run : box13231_13_gram45_left.bind (run row13231Orientation.signs 8 0xb9a4a97454b3a9b7b3a7ba74a3748473) = box13231_13_gram46_run0 :=
  box13231_13_gram46_run0_eq

private def box13231_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram46_run0 0 0 3 4 (59979412879848) false).map Grid.toRows)
private def box13231_13_gram46_left : Option (Grid 12) := box13231_13_gram46_leftRows.map Grid.ofRows
private theorem box13231_13_gram46_left_eq : splitChild? row13231Orientation.signs box13231_13_gram46_run0 0 0 3 4 (59979412879848) false = box13231_13_gram46_left := by decide +kernel

private def box13231_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram46_run0 0 0 3 4 (59979412879848) true).map Grid.toRows)
private def box13231_13_gram46_right : Option (Grid 12) := box13231_13_gram46_rightRows.map Grid.ofRows
private theorem box13231_13_gram46_right_eq : splitChild? row13231Orientation.signs box13231_13_gram46_run0 0 0 3 4 (59979412879848) true = box13231_13_gram46_right := by decide +kernel

private def box13231_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram46_left.bind (run row13231Orientation.signs 32 0x312032b992a621a5a285b2535143a52182a032a051a8a5b7a296a8737543804392b08170b2502150a1b4938453849084a374b174b074a074907454b3847371435143b04390438043704350434031))).map Grid.toRows)
private def box13231_13_gram47_run0 : Option (Grid 12) := box13231_13_gram47_run0Rows.map Grid.ofRows
private theorem box13231_13_gram47_run0_eq : (box13231_13_gram46_left.bind (run row13231Orientation.signs 32 0x312032b992a621a5a285b2535143a52182a032a051a8a5b7a296a8737543804392b08170b2502150a1b4938453849084a374b174b074a074907454b3847371435143b04390438043704350434031)) = box13231_13_gram47_run0 := by decide +kernel

private def box13231_13_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram47_run0.bind (run row13231Orientation.signs 7 0x312032b992a621a5a285b2535143))).map Grid.toRows)
private def box13231_13_gram47_run32 : Option (Grid 12) := box13231_13_gram47_run32Rows.map Grid.ofRows
private theorem box13231_13_gram47_run32_eq : (box13231_13_gram47_run0.bind (run row13231Orientation.signs 7 0x312032b992a621a5a285b2535143)) = box13231_13_gram47_run32 := by decide +kernel

private theorem box13231_13_gram47_run : box13231_13_gram46_left.bind (run row13231Orientation.signs 39 0x312032b992a621a5a285b2535143a52182a032a051a8a5b7a296a8737543804392b08170b2502150a1b4938453849084a374b174b074a074907454b3847371435143b04390438043704350434031) = box13231_13_gram47_run32 :=
  run_from_eq row13231Orientation.signs 32 7 0x312032b992a621a5a285b2535143a52182a032a051a8a5b7a296a8737543804392b08170b2502150a1b4938453849084a374b174b074a074907454b3847371435143b04390438043704350434031 box13231_13_gram47_run0_eq (box13231_13_gram47_run32_eq)

def box13231_13_gram47 : Tree 12 := .close 39 0x312032b992a621a5a285b2535143a52182a032a051a8a5b7a296a8737543804392b08170b2502150a1b4938453849084a374b174b074a074907454b3847371435143b04390438043704350434031
private theorem box13231_13_gram47_checked : box13231_13_gram47.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram46_left = true :=
  Tree.checkToFrom_close_eq box13231_13_gram47_run (by decide +kernel)

private def box13231_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram46_right.bind (run row13231Orientation.signs 31 0x32ba32b992a6a296a28592b3b253a53282a032a0a5b7a296a8737543804392b0b250a0b4a58493849084a374b074a07490748473b0438043704350434031))).map Grid.toRows)
private def box13231_13_gram48_run0 : Option (Grid 12) := box13231_13_gram48_run0Rows.map Grid.ofRows
private theorem box13231_13_gram48_run0_eq : (box13231_13_gram46_right.bind (run row13231Orientation.signs 31 0x32ba32b992a6a296a28592b3b253a53282a032a0a5b7a296a8737543804392b0b250a0b4a58493849084a374b074a07490748473b0438043704350434031)) = box13231_13_gram48_run0 := by decide +kernel

private theorem box13231_13_gram48_run : box13231_13_gram46_right.bind (run row13231Orientation.signs 31 0x32ba32b992a6a296a28592b3b253a53282a032a0a5b7a296a8737543804392b0b250a0b4a58493849084a374b074a07490748473b0438043704350434031) = box13231_13_gram48_run0 :=
  box13231_13_gram48_run0_eq

def box13231_13_gram48 : Tree 12 := .close 31 0x32ba32b992a6a296a28592b3b253a53282a032a0a5b7a296a8737543804392b0b250a0b4a58493849084a374b074a07490748473b0438043704350434031
private theorem box13231_13_gram48_checked : box13231_13_gram48.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram46_right = true :=
  Tree.checkToFrom_close_eq box13231_13_gram48_run (by decide +kernel)

def box13231_13_gram46 : Tree 12 := .split 8 0xb9a4a97454b3a9b7b3a7ba74a3748473 3 4 (59979412879848) box13231_13_gram47 box13231_13_gram48
private theorem box13231_13_gram46_checked : box13231_13_gram46.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram45_left = true :=
  Tree.checkToFrom_split_eq box13231_13_gram46_run box13231_13_gram46_left_eq box13231_13_gram46_right_eq box13231_13_gram47_checked box13231_13_gram48_checked

private def box13231_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram45_right.bind (run row13231Orientation.signs 13 0xa5b7754392a6b9a4b6a4a97454b364a8a9b7b3a7ba74a3748473))).map Grid.toRows)
private def box13231_13_gram49_run0 : Option (Grid 12) := box13231_13_gram49_run0Rows.map Grid.ofRows
private theorem box13231_13_gram49_run0_eq : (box13231_13_gram45_right.bind (run row13231Orientation.signs 13 0xa5b7754392a6b9a4b6a4a97454b364a8a9b7b3a7ba74a3748473)) = box13231_13_gram49_run0 := by decide +kernel

private theorem box13231_13_gram49_run : box13231_13_gram45_right.bind (run row13231Orientation.signs 13 0xa5b7754392a6b9a4b6a4a97454b364a8a9b7b3a7ba74a3748473) = box13231_13_gram49_run0 :=
  box13231_13_gram49_run0_eq

private def box13231_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram49_run0 0 0 3 4 (59979412879848) false).map Grid.toRows)
private def box13231_13_gram49_left : Option (Grid 12) := box13231_13_gram49_leftRows.map Grid.ofRows
private theorem box13231_13_gram49_left_eq : splitChild? row13231Orientation.signs box13231_13_gram49_run0 0 0 3 4 (59979412879848) false = box13231_13_gram49_left := by decide +kernel

private def box13231_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram49_run0 0 0 3 4 (59979412879848) true).map Grid.toRows)
private def box13231_13_gram49_right : Option (Grid 12) := box13231_13_gram49_rightRows.map Grid.ofRows
private theorem box13231_13_gram49_right_eq : splitChild? row13231Orientation.signs box13231_13_gram49_run0 0 0 3 4 (59979412879848) true = box13231_13_gram49_right := by decide +kernel

private def box13231_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram49_left.bind (run row13231Orientation.signs 32 0x809480439062605265a1a52192b084906170b250215060b961a961a85198a5b790a6a296a1b4b6a476a461946094b1749174718395437543914381435143b0439043804350439052605292b0b25060b964a8b3a795a4a58493845384a374b074a074907454b38473b0439043704350434031))).map Grid.toRows)
private def box13231_13_gram50_run0 : Option (Grid 12) := box13231_13_gram50_run0Rows.map Grid.ofRows
private theorem box13231_13_gram50_run0_eq : (box13231_13_gram49_left.bind (run row13231Orientation.signs 32 0x809480439062605265a1a52192b084906170b250215060b961a961a85198a5b790a6a296a1b4b6a476a461946094b1749174718395437543914381435143b0439043804350439052605292b0b25060b964a8b3a795a4a58493845384a374b074a074907454b38473b0439043704350434031)) = box13231_13_gram50_run0 := by decide +kernel

private def box13231_13_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram50_run0.bind (run row13231Orientation.signs 25 0x809480439062605265a1a52192b084906170b250215060b961a961a85198a5b790a6a296a1b4b6a476a461946094b1749174))).map Grid.toRows)
private def box13231_13_gram50_run32 : Option (Grid 12) := box13231_13_gram50_run32Rows.map Grid.ofRows
private theorem box13231_13_gram50_run32_eq : (box13231_13_gram50_run0.bind (run row13231Orientation.signs 25 0x809480439062605265a1a52192b084906170b250215060b961a961a85198a5b790a6a296a1b4b6a476a461946094b1749174)) = box13231_13_gram50_run32 := by decide +kernel

private theorem box13231_13_gram50_run : box13231_13_gram49_left.bind (run row13231Orientation.signs 57 0x809480439062605265a1a52192b084906170b250215060b961a961a85198a5b790a6a296a1b4b6a476a461946094b1749174718395437543914381435143b0439043804350439052605292b0b25060b964a8b3a795a4a58493845384a374b074a074907454b38473b0439043704350434031) = box13231_13_gram50_run32 :=
  run_from_eq row13231Orientation.signs 32 25 0x809480439062605265a1a52192b084906170b250215060b961a961a85198a5b790a6a296a1b4b6a476a461946094b1749174718395437543914381435143b0439043804350439052605292b0b25060b964a8b3a795a4a58493845384a374b074a074907454b38473b0439043704350434031 box13231_13_gram50_run0_eq (box13231_13_gram50_run32_eq)

def box13231_13_gram50 : Tree 12 := .close 57 0x809480439062605265a1a52192b084906170b250215060b961a961a85198a5b790a6a296a1b4b6a476a461946094b1749174718395437543914381435143b0439043804350439052605292b0b25060b964a8b3a795a4a58493845384a374b074a074907454b38473b0439043704350434031
private theorem box13231_13_gram50_checked : box13231_13_gram50.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram49_left = true :=
  Tree.checkToFrom_close_eq box13231_13_gram50_run (by decide +kernel)

private def box13231_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram49_right.bind (run row13231Orientation.signs 32 0x92a6a285a97492b3b25382a032a09780a5b790a6a296a0b4a873754390438043605292b0b25060b9b3a7a584938453849084a374b074a074907454b38473b04390438043704350434031))).map Grid.toRows)
private def box13231_13_gram51_run0 : Option (Grid 12) := box13231_13_gram51_run0Rows.map Grid.ofRows
private theorem box13231_13_gram51_run0_eq : (box13231_13_gram49_right.bind (run row13231Orientation.signs 32 0x92a6a285a97492b3b25382a032a09780a5b790a6a296a0b4a873754390438043605292b0b25060b9b3a7a584938453849084a374b074a074907454b38473b04390438043704350434031)) = box13231_13_gram51_run0 := by decide +kernel

private def box13231_13_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram51_run0.bind (run row13231Orientation.signs 5 0x92a6a285a97492b3b253))).map Grid.toRows)
private def box13231_13_gram51_run32 : Option (Grid 12) := box13231_13_gram51_run32Rows.map Grid.ofRows
private theorem box13231_13_gram51_run32_eq : (box13231_13_gram51_run0.bind (run row13231Orientation.signs 5 0x92a6a285a97492b3b253)) = box13231_13_gram51_run32 := by decide +kernel

private theorem box13231_13_gram51_run : box13231_13_gram49_right.bind (run row13231Orientation.signs 37 0x92a6a285a97492b3b25382a032a09780a5b790a6a296a0b4a873754390438043605292b0b25060b9b3a7a584938453849084a374b074a074907454b38473b04390438043704350434031) = box13231_13_gram51_run32 :=
  run_from_eq row13231Orientation.signs 32 5 0x92a6a285a97492b3b25382a032a09780a5b790a6a296a0b4a873754390438043605292b0b25060b9b3a7a584938453849084a374b074a074907454b38473b04390438043704350434031 box13231_13_gram51_run0_eq (box13231_13_gram51_run32_eq)

def box13231_13_gram51 : Tree 12 := .close 37 0x92a6a285a97492b3b25382a032a09780a5b790a6a296a0b4a873754390438043605292b0b25060b9b3a7a584938453849084a374b074a074907454b38473b04390438043704350434031
private theorem box13231_13_gram51_checked : box13231_13_gram51.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram49_right = true :=
  Tree.checkToFrom_close_eq box13231_13_gram51_run (by decide +kernel)

def box13231_13_gram49 : Tree 12 := .split 13 0xa5b7754392a6b9a4b6a4a97454b364a8a9b7b3a7ba74a3748473 3 4 (59979412879848) box13231_13_gram50 box13231_13_gram51
private theorem box13231_13_gram49_checked : box13231_13_gram49.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram45_right = true :=
  Tree.checkToFrom_split_eq box13231_13_gram49_run box13231_13_gram49_left_eq box13231_13_gram49_right_eq box13231_13_gram50_checked box13231_13_gram51_checked

def box13231_13_gram45 : Tree 12 := .split 7 0x5140b1a7b0545043a04190414031 4 7 (-82395063492341) box13231_13_gram46 box13231_13_gram49
private theorem box13231_13_gram45_checked : box13231_13_gram45.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram37_right = true :=
  Tree.checkToFrom_split_eq box13231_13_gram45_run box13231_13_gram45_left_eq box13231_13_gram45_right_eq box13231_13_gram46_checked box13231_13_gram49_checked

def box13231_13_gram37 : Tree 12 := .split 4 0xa5b7a3b4ba747543 3 4 (49213705954008) box13231_13_gram38 box13231_13_gram45
theorem box13231_13_gram37_checked : box13231_13_gram37.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram23_right = true :=
  Tree.checkToFrom_split_eq box13231_13_gram37_run box13231_13_gram37_left_eq box13231_13_gram37_right_eq box13231_13_gram38_checked box13231_13_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
