module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27775Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27775Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27775 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27775_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27775Pattern row27775Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box27775_9_start : Option (Grid 12) := box27775_9_startRows.map Grid.ofRows
private theorem box27775_9_start_eq : (some (angleStart row27775Pattern row27775Cuts (208590549928640, 208959985835573))) = box27775_9_start := by decide +kernel

private def box27775_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_9_start.bind (run row27775Orientation.signs 3 0x659343818741))).map Grid.toRows)
private def box27775_9_gram0_run0 : Option (Grid 12) := box27775_9_gram0_run0Rows.map Grid.ofRows
private theorem box27775_9_gram0_run0_eq : (box27775_9_start.bind (run row27775Orientation.signs 3 0x659343818741)) = box27775_9_gram0_run0 := by decide +kernel

private theorem box27775_9_gram0_run : box27775_9_start.bind (run row27775Orientation.signs 3 0x659343818741) = box27775_9_gram0_run0 :=
  box27775_9_gram0_run0_eq

private def box27775_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_9_gram0_run0 0 0 3 4 (132560542895746) false).map Grid.toRows)
private def box27775_9_gram0_left : Option (Grid 12) := box27775_9_gram0_leftRows.map Grid.ofRows
private theorem box27775_9_gram0_left_eq : splitChild? row27775Orientation.signs box27775_9_gram0_run0 0 0 3 4 (132560542895746) false = box27775_9_gram0_left := by decide +kernel

private def box27775_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_9_gram0_run0 0 0 3 4 (132560542895746) true).map Grid.toRows)
private def box27775_9_gram0_right : Option (Grid 12) := box27775_9_gram0_rightRows.map Grid.ofRows
private theorem box27775_9_gram0_right_eq : splitChild? row27775Orientation.signs box27775_9_gram0_run0 0 0 3 4 (132560542895746) true = box27775_9_gram0_right := by decide +kernel

private theorem box27775_9_gram1_run : box27775_9_gram0_left.bind (run row27775Orientation.signs 0 0x0) = box27775_9_gram0_left :=
  run_from_zero row27775Orientation.signs 0 box27775_9_gram0_left

private def box27775_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_9_gram0_left 0 0 3 4 (94360821425833) false).map Grid.toRows)
private def box27775_9_gram1_left : Option (Grid 12) := box27775_9_gram1_leftRows.map Grid.ofRows
private theorem box27775_9_gram1_left_eq : splitChild? row27775Orientation.signs box27775_9_gram0_left 0 0 3 4 (94360821425833) false = box27775_9_gram1_left := by decide +kernel

private def box27775_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_9_gram0_left 0 0 3 4 (94360821425833) true).map Grid.toRows)
private def box27775_9_gram1_right : Option (Grid 12) := box27775_9_gram1_rightRows.map Grid.ofRows
private theorem box27775_9_gram1_right_eq : splitChild? row27775Orientation.signs box27775_9_gram0_left 0 0 3 4 (94360821425833) true = box27775_9_gram1_right := by decide +kernel

private def box27775_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_9_gram1_left.bind (run row27775Orientation.signs 32 0x4096645360727681869061306120609886a5a695708465b3607287a176a14081a6718541534184906180864076206120a6956094b3847184708465b364b38193b4539143904380436072706287a176a1438161b5a69561946094b384b1847184708465b364b3b45387a18490b38471848193b45391439043804387a153418490a6b8ba85b3844381408185418490819386439143904380434031))).map Grid.toRows)
private def box27775_9_gram2_run0 : Option (Grid 12) := box27775_9_gram2_run0Rows.map Grid.ofRows
private theorem box27775_9_gram2_run0_eq : (box27775_9_gram1_left.bind (run row27775Orientation.signs 32 0x4096645360727681869061306120609886a5a695708465b3607287a176a14081a6718541534184906180864076206120a6956094b3847184708465b364b38193b4539143904380436072706287a176a1438161b5a69561946094b384b1847184708465b364b3b45387a18490b38471848193b45391439043804387a153418490a6b8ba85b3844381408185418490819386439143904380434031)) = box27775_9_gram2_run0 := by decide +kernel

private def box27775_9_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_9_gram2_run0.bind (run row27775Orientation.signs 32 0x4096645360727681869061306120609886a5a695708465b3607287a176a14081a6718541534184906180864076206120a6956094b3847184708465b364b38193b4539143904380436072706287a176a1438161b5a69561946094))).map Grid.toRows)
private def box27775_9_gram2_run32 : Option (Grid 12) := box27775_9_gram2_run32Rows.map Grid.ofRows
private theorem box27775_9_gram2_run32_eq : (box27775_9_gram2_run0.bind (run row27775Orientation.signs 32 0x4096645360727681869061306120609886a5a695708465b3607287a176a14081a6718541534184906180864076206120a6956094b3847184708465b364b38193b4539143904380436072706287a176a1438161b5a69561946094)) = box27775_9_gram2_run32 := by decide +kernel

private def box27775_9_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_9_gram2_run32.bind (run row27775Orientation.signs 13 0x4096645360727681869061306120609886a5a695708465b36072))).map Grid.toRows)
private def box27775_9_gram2_run64 : Option (Grid 12) := box27775_9_gram2_run64Rows.map Grid.ofRows
private theorem box27775_9_gram2_run64_eq : (box27775_9_gram2_run32.bind (run row27775Orientation.signs 13 0x4096645360727681869061306120609886a5a695708465b36072)) = box27775_9_gram2_run64 := by decide +kernel

private theorem box27775_9_gram2_run : box27775_9_gram1_left.bind (run row27775Orientation.signs 77 0x4096645360727681869061306120609886a5a695708465b3607287a176a14081a6718541534184906180864076206120a6956094b3847184708465b364b38193b4539143904380436072706287a176a1438161b5a69561946094b384b1847184708465b364b3b45387a18490b38471848193b45391439043804387a153418490a6b8ba85b3844381408185418490819386439143904380434031) = box27775_9_gram2_run64 :=
  run_from_eq row27775Orientation.signs 32 45 0x4096645360727681869061306120609886a5a695708465b3607287a176a14081a6718541534184906180864076206120a6956094b3847184708465b364b38193b4539143904380436072706287a176a1438161b5a69561946094b384b1847184708465b364b3b45387a18490b38471848193b45391439043804387a153418490a6b8ba85b3844381408185418490819386439143904380434031 box27775_9_gram2_run0_eq (run_from_eq row27775Orientation.signs 32 13 0x4096645360727681869061306120609886a5a695708465b3607287a176a14081a6718541534184906180864076206120a6956094b3847184708465b364b38193b4539143904380436072706287a176a1438161b5a69561946094 box27775_9_gram2_run32_eq (box27775_9_gram2_run64_eq))

def box27775_9_gram2 : Tree 12 := .close 77 0x4096645360727681869061306120609886a5a695708465b3607287a176a14081a6718541534184906180864076206120a6956094b3847184708465b364b38193b4539143904380436072706287a176a1438161b5a69561946094b384b1847184708465b364b3b45387a18490b38471848193b45391439043804387a153418490a6b8ba85b3844381408185418490819386439143904380434031
private theorem box27775_9_gram2_checked : box27775_9_gram2.checkToFrom row27775Orientation.signs (fun _ => false) box27775_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box27775_9_gram2_run (by decide +kernel)

private def box27775_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_9_gram1_right.bind (run row27775Orientation.signs 7 0x87a1a6b88695ba8565b385935341))).map Grid.toRows)
private def box27775_9_gram3_run0 : Option (Grid 12) := box27775_9_gram3_run0Rows.map Grid.ofRows
private theorem box27775_9_gram3_run0_eq : (box27775_9_gram1_right.bind (run row27775Orientation.signs 7 0x87a1a6b88695ba8565b385935341)) = box27775_9_gram3_run0 := by decide +kernel

private theorem box27775_9_gram3_run : box27775_9_gram1_right.bind (run row27775Orientation.signs 7 0x87a1a6b88695ba8565b385935341) = box27775_9_gram3_run0 :=
  box27775_9_gram3_run0_eq

private def box27775_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_9_gram3_run0 0 0 3 4 (113460682160789) false).map Grid.toRows)
private def box27775_9_gram3_left : Option (Grid 12) := box27775_9_gram3_leftRows.map Grid.ofRows
private theorem box27775_9_gram3_left_eq : splitChild? row27775Orientation.signs box27775_9_gram3_run0 0 0 3 4 (113460682160789) false = box27775_9_gram3_left := by decide +kernel

private def box27775_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_9_gram3_run0 0 0 3 4 (113460682160789) true).map Grid.toRows)
private def box27775_9_gram3_right : Option (Grid 12) := box27775_9_gram3_rightRows.map Grid.ofRows
private theorem box27775_9_gram3_right_eq : splitChild? row27775Orientation.signs box27775_9_gram3_run0 0 0 3 4 (113460682160789) true = box27775_9_gram3_right := by decide +kernel

private def box27775_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_9_gram3_left.bind (run row27775Orientation.signs 23 0x706276a1a69561947184708465b364b387a1a6b8ba85b3847184859384938193b453605391438043504353414031))).map Grid.toRows)
private def box27775_9_gram4_run0 : Option (Grid 12) := box27775_9_gram4_run0Rows.map Grid.ofRows
private theorem box27775_9_gram4_run0_eq : (box27775_9_gram3_left.bind (run row27775Orientation.signs 23 0x706276a1a69561947184708465b364b387a1a6b8ba85b3847184859384938193b453605391438043504353414031)) = box27775_9_gram4_run0 := by decide +kernel

private theorem box27775_9_gram4_run : box27775_9_gram3_left.bind (run row27775Orientation.signs 23 0x706276a1a69561947184708465b364b387a1a6b8ba85b3847184859384938193b453605391438043504353414031) = box27775_9_gram4_run0 :=
  box27775_9_gram4_run0_eq

def box27775_9_gram4 : Tree 12 := .close 23 0x706276a1a69561947184708465b364b387a1a6b8ba85b3847184859384938193b453605391438043504353414031
private theorem box27775_9_gram4_checked : box27775_9_gram4.checkToFrom row27775Orientation.signs (fun _ => false) box27775_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box27775_9_gram4_run (by decide +kernel)

private def box27775_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_9_gram3_right.bind (run row27775Orientation.signs 18 0x80748043706287a176a1a6956194718465b3849381936453605395439143504353414031))).map Grid.toRows)
private def box27775_9_gram5_run0 : Option (Grid 12) := box27775_9_gram5_run0Rows.map Grid.ofRows
private theorem box27775_9_gram5_run0_eq : (box27775_9_gram3_right.bind (run row27775Orientation.signs 18 0x80748043706287a176a1a6956194718465b3849381936453605395439143504353414031)) = box27775_9_gram5_run0 := by decide +kernel

private theorem box27775_9_gram5_run : box27775_9_gram3_right.bind (run row27775Orientation.signs 18 0x80748043706287a176a1a6956194718465b3849381936453605395439143504353414031) = box27775_9_gram5_run0 :=
  box27775_9_gram5_run0_eq

def box27775_9_gram5 : Tree 12 := .close 18 0x80748043706287a176a1a6956194718465b3849381936453605395439143504353414031
private theorem box27775_9_gram5_checked : box27775_9_gram5.checkToFrom row27775Orientation.signs (fun _ => false) box27775_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box27775_9_gram5_run (by decide +kernel)

def box27775_9_gram3 : Tree 12 := .split 7 0x87a1a6b88695ba8565b385935341 3 4 (113460682160789) box27775_9_gram4 box27775_9_gram5
private theorem box27775_9_gram3_checked : box27775_9_gram3.checkToFrom row27775Orientation.signs (fun _ => false) box27775_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box27775_9_gram3_run box27775_9_gram3_left_eq box27775_9_gram3_right_eq box27775_9_gram4_checked box27775_9_gram5_checked

def box27775_9_gram1 : Tree 12 := .split 0 0x0 3 4 (94360821425833) box27775_9_gram2 box27775_9_gram3
private theorem box27775_9_gram1_checked : box27775_9_gram1.checkToFrom row27775Orientation.signs (fun _ => false) box27775_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27775_9_gram1_run box27775_9_gram1_left_eq box27775_9_gram1_right_eq box27775_9_gram2_checked box27775_9_gram3_checked

private theorem box27775_9_gram6_run : box27775_9_gram0_right.bind (run row27775Orientation.signs 0 0x0) = box27775_9_gram0_right :=
  run_from_zero row27775Orientation.signs 0 box27775_9_gram0_right

private def box27775_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_9_gram0_right 0 0 3 4 (170760264365659) false).map Grid.toRows)
private def box27775_9_gram6_left : Option (Grid 12) := box27775_9_gram6_leftRows.map Grid.ofRows
private theorem box27775_9_gram6_left_eq : splitChild? row27775Orientation.signs box27775_9_gram0_right 0 0 3 4 (170760264365659) false = box27775_9_gram6_left := by decide +kernel

private def box27775_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_9_gram0_right 0 0 3 4 (170760264365659) true).map Grid.toRows)
private def box27775_9_gram6_right : Option (Grid 12) := box27775_9_gram6_rightRows.map Grid.ofRows
private theorem box27775_9_gram6_right_eq : splitChild? row27775Orientation.signs box27775_9_gram0_right 0 0 3 4 (170760264365659) true = box27775_9_gram6_right := by decide +kernel

private def box27775_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_9_gram6_left.bind (run row27775Orientation.signs 4 0x65b3504353414031))).map Grid.toRows)
private def box27775_9_gram7_run0 : Option (Grid 12) := box27775_9_gram7_run0Rows.map Grid.ofRows
private theorem box27775_9_gram7_run0_eq : (box27775_9_gram6_left.bind (run row27775Orientation.signs 4 0x65b3504353414031)) = box27775_9_gram7_run0 := by decide +kernel

private theorem box27775_9_gram7_run : box27775_9_gram6_left.bind (run row27775Orientation.signs 4 0x65b3504353414031) = box27775_9_gram7_run0 :=
  box27775_9_gram7_run0_eq

private def box27775_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_9_gram7_run0 0 0 3 4 (151660403630702) false).map Grid.toRows)
private def box27775_9_gram7_left : Option (Grid 12) := box27775_9_gram7_leftRows.map Grid.ofRows
private theorem box27775_9_gram7_left_eq : splitChild? row27775Orientation.signs box27775_9_gram7_run0 0 0 3 4 (151660403630702) false = box27775_9_gram7_left := by decide +kernel

private def box27775_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_9_gram7_run0 0 0 3 4 (151660403630702) true).map Grid.toRows)
private def box27775_9_gram7_right : Option (Grid 12) := box27775_9_gram7_rightRows.map Grid.ofRows
private theorem box27775_9_gram7_right_eq : splitChild? row27775Orientation.signs box27775_9_gram7_run0 0 0 3 4 (151660403630702) true = box27775_9_gram7_right := by decide +kernel

private def box27775_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_9_gram7_left.bind (run row27775Orientation.signs 24 0x80748043706287a176a1a6b8a69586956195ba85619465b3859384938193645361536053954391435043534150414031))).map Grid.toRows)
private def box27775_9_gram8_run0 : Option (Grid 12) := box27775_9_gram8_run0Rows.map Grid.ofRows
private theorem box27775_9_gram8_run0_eq : (box27775_9_gram7_left.bind (run row27775Orientation.signs 24 0x80748043706287a176a1a6b8a69586956195ba85619465b3859384938193645361536053954391435043534150414031)) = box27775_9_gram8_run0 := by decide +kernel

private theorem box27775_9_gram8_run : box27775_9_gram7_left.bind (run row27775Orientation.signs 24 0x80748043706287a176a1a6b8a69586956195ba85619465b3859384938193645361536053954391435043534150414031) = box27775_9_gram8_run0 :=
  box27775_9_gram8_run0_eq

def box27775_9_gram8 : Tree 12 := .close 24 0x80748043706287a176a1a6b8a69586956195ba85619465b3859384938193645361536053954391435043534150414031
private theorem box27775_9_gram8_checked : box27775_9_gram8.checkToFrom row27775Orientation.signs (fun _ => false) box27775_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box27775_9_gram8_run (by decide +kernel)

private def box27775_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_9_gram7_right.bind (run row27775Orientation.signs 28 0x8074705480939053706287a176a19540a6b8a69586956195ba85619475848593849381936453915361539053605395439143534150414031))).map Grid.toRows)
private def box27775_9_gram9_run0 : Option (Grid 12) := box27775_9_gram9_run0Rows.map Grid.ofRows
private theorem box27775_9_gram9_run0_eq : (box27775_9_gram7_right.bind (run row27775Orientation.signs 28 0x8074705480939053706287a176a19540a6b8a69586956195ba85619475848593849381936453915361539053605395439143534150414031)) = box27775_9_gram9_run0 := by decide +kernel

private theorem box27775_9_gram9_run : box27775_9_gram7_right.bind (run row27775Orientation.signs 28 0x8074705480939053706287a176a19540a6b8a69586956195ba85619475848593849381936453915361539053605395439143534150414031) = box27775_9_gram9_run0 :=
  box27775_9_gram9_run0_eq

def box27775_9_gram9 : Tree 12 := .close 28 0x8074705480939053706287a176a19540a6b8a69586956195ba85619475848593849381936453915361539053605395439143534150414031
private theorem box27775_9_gram9_checked : box27775_9_gram9.checkToFrom row27775Orientation.signs (fun _ => false) box27775_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box27775_9_gram9_run (by decide +kernel)

def box27775_9_gram7 : Tree 12 := .split 4 0x65b3504353414031 3 4 (151660403630702) box27775_9_gram8 box27775_9_gram9
private theorem box27775_9_gram7_checked : box27775_9_gram7.checkToFrom row27775Orientation.signs (fun _ => false) box27775_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box27775_9_gram7_run box27775_9_gram7_left_eq box27775_9_gram7_right_eq box27775_9_gram8_checked box27775_9_gram9_checked

private def box27775_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_9_gram6_right.bind (run row27775Orientation.signs 32 0xb076b7a576a5a6956095ba7565b3b7637563b05360727062a6716590735076206395609576b365b36072706276a1a67176207320b398b7a5a695639561956095705465b37563b95361536072706276a1b9507620b398a695639561956095705465b37563b9536153b0536053b95076207320b3986395a1956095ba857094705465b38593b9539153b053b95061509540a6b8b39897a586956395ba8575848593b953b0539053b9509540b0848093b063b05390536053503165b3849391435043734153414031))).map Grid.toRows)
private def box27775_9_gram10_run0 : Option (Grid 12) := box27775_9_gram10_run0Rows.map Grid.ofRows
private theorem box27775_9_gram10_run0_eq : (box27775_9_gram6_right.bind (run row27775Orientation.signs 32 0xb076b7a576a5a6956095ba7565b3b7637563b05360727062a6716590735076206395609576b365b36072706276a1a67176207320b398b7a5a695639561956095705465b37563b95361536072706276a1b9507620b398a695639561956095705465b37563b9536153b0536053b95076207320b3986395a1956095ba857094705465b38593b9539153b053b95061509540a6b8b39897a586956395ba8575848593b953b0539053b9509540b0848093b063b05390536053503165b3849391435043734153414031)) = box27775_9_gram10_run0 := by decide +kernel

private def box27775_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_9_gram10_run0.bind (run row27775Orientation.signs 32 0xb076b7a576a5a6956095ba7565b3b7637563b05360727062a6716590735076206395609576b365b36072706276a1a67176207320b398b7a5a695639561956095705465b37563b95361536072706276a1b9507620b398a695639561956095705465b37563b9536153b0536053b95076207320b3986395a1956095ba857094705465b38593b953))).map Grid.toRows)
private def box27775_9_gram10_run32 : Option (Grid 12) := box27775_9_gram10_run32Rows.map Grid.ofRows
private theorem box27775_9_gram10_run32_eq : (box27775_9_gram10_run0.bind (run row27775Orientation.signs 32 0xb076b7a576a5a6956095ba7565b3b7637563b05360727062a6716590735076206395609576b365b36072706276a1a67176207320b398b7a5a695639561956095705465b37563b95361536072706276a1b9507620b398a695639561956095705465b37563b9536153b0536053b95076207320b3986395a1956095ba857094705465b38593b953)) = box27775_9_gram10_run32 := by decide +kernel

private def box27775_9_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_9_gram10_run32.bind (run row27775Orientation.signs 32 0xb076b7a576a5a6956095ba7565b3b7637563b05360727062a6716590735076206395609576b365b36072706276a1a67176207320b398b7a5a695639561956095705465b37563))).map Grid.toRows)
private def box27775_9_gram10_run64 : Option (Grid 12) := box27775_9_gram10_run64Rows.map Grid.ofRows
private theorem box27775_9_gram10_run64_eq : (box27775_9_gram10_run32.bind (run row27775Orientation.signs 32 0xb076b7a576a5a6956095ba7565b3b7637563b05360727062a6716590735076206395609576b365b36072706276a1a67176207320b398b7a5a695639561956095705465b37563)) = box27775_9_gram10_run64 := by decide +kernel

private def box27775_9_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_9_gram10_run64.bind (run row27775Orientation.signs 3 0xb076b7a576a5))).map Grid.toRows)
private def box27775_9_gram10_run96 : Option (Grid 12) := box27775_9_gram10_run96Rows.map Grid.ofRows
private theorem box27775_9_gram10_run96_eq : (box27775_9_gram10_run64.bind (run row27775Orientation.signs 3 0xb076b7a576a5)) = box27775_9_gram10_run96 := by decide +kernel

private theorem box27775_9_gram10_run : box27775_9_gram6_right.bind (run row27775Orientation.signs 99 0xb076b7a576a5a6956095ba7565b3b7637563b05360727062a6716590735076206395609576b365b36072706276a1a67176207320b398b7a5a695639561956095705465b37563b95361536072706276a1b9507620b398a695639561956095705465b37563b9536153b0536053b95076207320b3986395a1956095ba857094705465b38593b9539153b053b95061509540a6b8b39897a586956395ba8575848593b953b0539053b9509540b0848093b063b05390536053503165b3849391435043734153414031) = box27775_9_gram10_run96 :=
  run_from_eq row27775Orientation.signs 32 67 0xb076b7a576a5a6956095ba7565b3b7637563b05360727062a6716590735076206395609576b365b36072706276a1a67176207320b398b7a5a695639561956095705465b37563b95361536072706276a1b9507620b398a695639561956095705465b37563b9536153b0536053b95076207320b3986395a1956095ba857094705465b38593b9539153b053b95061509540a6b8b39897a586956395ba8575848593b953b0539053b9509540b0848093b063b05390536053503165b3849391435043734153414031 box27775_9_gram10_run0_eq (run_from_eq row27775Orientation.signs 32 35 0xb076b7a576a5a6956095ba7565b3b7637563b05360727062a6716590735076206395609576b365b36072706276a1a67176207320b398b7a5a695639561956095705465b37563b95361536072706276a1b9507620b398a695639561956095705465b37563b9536153b0536053b95076207320b3986395a1956095ba857094705465b38593b953 box27775_9_gram10_run32_eq (run_from_eq row27775Orientation.signs 32 3 0xb076b7a576a5a6956095ba7565b3b7637563b05360727062a6716590735076206395609576b365b36072706276a1a67176207320b398b7a5a695639561956095705465b37563 box27775_9_gram10_run64_eq (box27775_9_gram10_run96_eq)))

def box27775_9_gram10 : Tree 12 := .close 99 0xb076b7a576a5a6956095ba7565b3b7637563b05360727062a6716590735076206395609576b365b36072706276a1a67176207320b398b7a5a695639561956095705465b37563b95361536072706276a1b9507620b398a695639561956095705465b37563b9536153b0536053b95076207320b3986395a1956095ba857094705465b38593b9539153b053b95061509540a6b8b39897a586956395ba8575848593b953b0539053b9509540b0848093b063b05390536053503165b3849391435043734153414031
private theorem box27775_9_gram10_checked : box27775_9_gram10.checkToFrom row27775Orientation.signs (fun _ => false) box27775_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box27775_9_gram10_run (by decide +kernel)

def box27775_9_gram6 : Tree 12 := .split 0 0x0 3 4 (170760264365659) box27775_9_gram7 box27775_9_gram10
private theorem box27775_9_gram6_checked : box27775_9_gram6.checkToFrom row27775Orientation.signs (fun _ => false) box27775_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27775_9_gram6_run box27775_9_gram6_left_eq box27775_9_gram6_right_eq box27775_9_gram7_checked box27775_9_gram10_checked

def box27775_9_gram0 : Tree 12 := .split 3 0x659343818741 3 4 (132560542895746) box27775_9_gram1 box27775_9_gram6
private theorem box27775_9_gram0_checked : box27775_9_gram0.checkToFrom row27775Orientation.signs (fun _ => false) box27775_9_start = true :=
  Tree.checkToFrom_split_eq box27775_9_gram0_run box27775_9_gram0_left_eq box27775_9_gram0_right_eq box27775_9_gram1_checked box27775_9_gram6_checked

def box27775_9 : CoherenceTree 12 := .box box27775_9_gram0

theorem box27775_9_checked : box27775_9.withAngles row27775Pattern row27775Orientation.signs row27775Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27775Pattern) (s := row27775Orientation.signs) (cuts := row27775Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27775_9_gram0)
    box27775_9_start_eq box27775_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
