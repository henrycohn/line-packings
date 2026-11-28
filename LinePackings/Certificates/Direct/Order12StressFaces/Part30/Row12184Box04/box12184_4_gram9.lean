module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box04.Bounds

/-! # Gram checks for row 12184 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12184_4_gram9_run : box12184_4_gram8_left.bind (run row12184Orientation.signs 0 0x0) = box12184_4_gram8_left :=
  run_from_zero row12184Orientation.signs 0 box12184_4_gram8_left

private def box12184_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram8_left 0 0 0 5 (158702531986860) false).map Grid.toRows)
private def box12184_4_gram9_left : Option (Grid 12) := box12184_4_gram9_leftRows.map Grid.ofRows
private theorem box12184_4_gram9_left_eq : splitChild? row12184Orientation.signs box12184_4_gram8_left 0 0 0 5 (158702531986860) false = box12184_4_gram9_left := by decide +kernel

private def box12184_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram8_left 0 0 0 5 (158702531986860) true).map Grid.toRows)
private def box12184_4_gram9_right : Option (Grid 12) := box12184_4_gram9_rightRows.map Grid.ofRows
private theorem box12184_4_gram9_right_eq : splitChild? row12184Orientation.signs box12184_4_gram8_left 0 0 0 5 (158702531986860) true = box12184_4_gram9_right := by decide +kernel

private theorem box12184_4_gram10_run : box12184_4_gram9_left.bind (run row12184Orientation.signs 0 0x0) = box12184_4_gram9_left :=
  run_from_zero row12184Orientation.signs 0 box12184_4_gram9_left

private def box12184_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram9_left 0 0 0 7 (68282247473649) false).map Grid.toRows)
private def box12184_4_gram10_left : Option (Grid 12) := box12184_4_gram10_leftRows.map Grid.ofRows
private theorem box12184_4_gram10_left_eq : splitChild? row12184Orientation.signs box12184_4_gram9_left 0 0 0 7 (68282247473649) false = box12184_4_gram10_left := by decide +kernel

private def box12184_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram9_left 0 0 0 7 (68282247473649) true).map Grid.toRows)
private def box12184_4_gram10_right : Option (Grid 12) := box12184_4_gram10_rightRows.map Grid.ofRows
private theorem box12184_4_gram10_right_eq : splitChild? row12184Orientation.signs box12184_4_gram9_left 0 0 0 7 (68282247473649) true = box12184_4_gram10_right := by decide +kernel

private def box12184_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram10_left.bind (run row12184Orientation.signs 4 0x87b587a585708730))).map Grid.toRows)
private def box12184_4_gram11_run0 : Option (Grid 12) := box12184_4_gram11_run0Rows.map Grid.ofRows
private theorem box12184_4_gram11_run0_eq : (box12184_4_gram10_left.bind (run row12184Orientation.signs 4 0x87b587a585708730)) = box12184_4_gram11_run0 := by decide +kernel

private theorem box12184_4_gram11_run : box12184_4_gram10_left.bind (run row12184Orientation.signs 4 0x87b587a585708730) = box12184_4_gram11_run0 :=
  box12184_4_gram11_run0_eq

def box12184_4_gram11 : Tree 12 := .close 4 0x87b587a585708730
private theorem box12184_4_gram11_checked : box12184_4_gram11.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box12184_4_gram11_run (by decide +kernel)

private def box12184_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram10_right.bind (run row12184Orientation.signs 10 0x5120217072303210217072303210217072507130))).map Grid.toRows)
private def box12184_4_gram12_run0 : Option (Grid 12) := box12184_4_gram12_run0Rows.map Grid.ofRows
private theorem box12184_4_gram12_run0_eq : (box12184_4_gram10_right.bind (run row12184Orientation.signs 10 0x5120217072303210217072303210217072507130)) = box12184_4_gram12_run0 := by decide +kernel

private theorem box12184_4_gram12_run : box12184_4_gram10_right.bind (run row12184Orientation.signs 10 0x5120217072303210217072303210217072507130) = box12184_4_gram12_run0 :=
  box12184_4_gram12_run0_eq

private def box12184_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram12_run0 0 0 0 5 (135236266643701) false).map Grid.toRows)
private def box12184_4_gram12_left : Option (Grid 12) := box12184_4_gram12_leftRows.map Grid.ofRows
private theorem box12184_4_gram12_left_eq : splitChild? row12184Orientation.signs box12184_4_gram12_run0 0 0 0 5 (135236266643701) false = box12184_4_gram12_left := by decide +kernel

private def box12184_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram12_run0 0 0 0 5 (135236266643701) true).map Grid.toRows)
private def box12184_4_gram12_right : Option (Grid 12) := box12184_4_gram12_rightRows.map Grid.ofRows
private theorem box12184_4_gram12_right_eq : splitChild? row12184Orientation.signs box12184_4_gram12_run0 0 0 0 5 (135236266643701) true = box12184_4_gram12_right := by decide +kernel

private def box12184_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram12_left.bind (run row12184Orientation.signs 7 0x5231537032705170725032505310))).map Grid.toRows)
private def box12184_4_gram13_run0 : Option (Grid 12) := box12184_4_gram13_run0Rows.map Grid.ofRows
private theorem box12184_4_gram13_run0_eq : (box12184_4_gram12_left.bind (run row12184Orientation.signs 7 0x5231537032705170725032505310)) = box12184_4_gram13_run0 := by decide +kernel

private theorem box12184_4_gram13_run : box12184_4_gram12_left.bind (run row12184Orientation.signs 7 0x5231537032705170725032505310) = box12184_4_gram13_run0 :=
  box12184_4_gram13_run0_eq

def box12184_4_gram13 : Tree 12 := .close 7 0x5231537032705170725032505310
private theorem box12184_4_gram13_checked : box12184_4_gram13.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box12184_4_gram13_run (by decide +kernel)

private def box12184_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram12_right.bind (run row12184Orientation.signs 8 0x20535032325121505130531051705120))).map Grid.toRows)
private def box12184_4_gram14_run0 : Option (Grid 12) := box12184_4_gram14_run0Rows.map Grid.ofRows
private theorem box12184_4_gram14_run0_eq : (box12184_4_gram12_right.bind (run row12184Orientation.signs 8 0x20535032325121505130531051705120)) = box12184_4_gram14_run0 := by decide +kernel

private theorem box12184_4_gram14_run : box12184_4_gram12_right.bind (run row12184Orientation.signs 8 0x20535032325121505130531051705120) = box12184_4_gram14_run0 :=
  box12184_4_gram14_run0_eq

def box12184_4_gram14 : Tree 12 := .close 8 0x20535032325121505130531051705120
private theorem box12184_4_gram14_checked : box12184_4_gram14.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box12184_4_gram14_run (by decide +kernel)

def box12184_4_gram12 : Tree 12 := .split 10 0x5120217072303210217072303210217072507130 0 5 (135236266643701) box12184_4_gram13 box12184_4_gram14
private theorem box12184_4_gram12_checked : box12184_4_gram12.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram10_right = true :=
  Tree.checkToFrom_split_eq box12184_4_gram12_run box12184_4_gram12_left_eq box12184_4_gram12_right_eq box12184_4_gram13_checked box12184_4_gram14_checked

def box12184_4_gram10 : Tree 12 := .split 0 0x0 0 7 (68282247473649) box12184_4_gram11 box12184_4_gram12
private theorem box12184_4_gram10_checked : box12184_4_gram10.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box12184_4_gram10_run box12184_4_gram10_left_eq box12184_4_gram10_right_eq box12184_4_gram11_checked box12184_4_gram12_checked

private def box12184_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram9_right.bind (run row12184Orientation.signs 3 0xa05260525120))).map Grid.toRows)
private def box12184_4_gram15_run0 : Option (Grid 12) := box12184_4_gram15_run0Rows.map Grid.ofRows
private theorem box12184_4_gram15_run0_eq : (box12184_4_gram9_right.bind (run row12184Orientation.signs 3 0xa05260525120)) = box12184_4_gram15_run0 := by decide +kernel

private theorem box12184_4_gram15_run : box12184_4_gram9_right.bind (run row12184Orientation.signs 3 0xa05260525120) = box12184_4_gram15_run0 :=
  box12184_4_gram15_run0_eq

private def box12184_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram15_run0 0 0 0 7 (68282247473649) false).map Grid.toRows)
private def box12184_4_gram15_left : Option (Grid 12) := box12184_4_gram15_leftRows.map Grid.ofRows
private theorem box12184_4_gram15_left_eq : splitChild? row12184Orientation.signs box12184_4_gram15_run0 0 0 0 7 (68282247473649) false = box12184_4_gram15_left := by decide +kernel

private def box12184_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram15_run0 0 0 0 7 (68282247473649) true).map Grid.toRows)
private def box12184_4_gram15_right : Option (Grid 12) := box12184_4_gram15_rightRows.map Grid.ofRows
private theorem box12184_4_gram15_right_eq : splitChild? row12184Orientation.signs box12184_4_gram15_run0 0 0 0 7 (68282247473649) true = box12184_4_gram15_right := by decide +kernel

private def box12184_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram15_left.bind (run row12184Orientation.signs 15 0x71505120508787b57085807570838753532085b785a78570327072508730))).map Grid.toRows)
private def box12184_4_gram16_run0 : Option (Grid 12) := box12184_4_gram16_run0Rows.map Grid.ofRows
private theorem box12184_4_gram16_run0_eq : (box12184_4_gram15_left.bind (run row12184Orientation.signs 15 0x71505120508787b57085807570838753532085b785a78570327072508730)) = box12184_4_gram16_run0 := by decide +kernel

private theorem box12184_4_gram16_run : box12184_4_gram15_left.bind (run row12184Orientation.signs 15 0x71505120508787b57085807570838753532085b785a78570327072508730) = box12184_4_gram16_run0 :=
  box12184_4_gram16_run0_eq

def box12184_4_gram16 : Tree 12 := .close 15 0x71505120508787b57085807570838753532085b785a78570327072508730
private theorem box12184_4_gram16_checked : box12184_4_gram16.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram15_left = true :=
  Tree.checkToFrom_close_eq box12184_4_gram16_run (by decide +kernel)

private def box12184_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram15_right.bind (run row12184Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12184_4_gram17_run0 : Option (Grid 12) := box12184_4_gram17_run0Rows.map Grid.ofRows
private theorem box12184_4_gram17_run0_eq : (box12184_4_gram15_right.bind (run row12184Orientation.signs 1 0x4031)) = box12184_4_gram17_run0 := by decide +kernel

private theorem box12184_4_gram17_run : box12184_4_gram15_right.bind (run row12184Orientation.signs 1 0x4031) = box12184_4_gram17_run0 :=
  box12184_4_gram17_run0_eq

private def box12184_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram17_run0 0 0 0 5 (182168797330018) false).map Grid.toRows)
private def box12184_4_gram17_left : Option (Grid 12) := box12184_4_gram17_leftRows.map Grid.ofRows
private theorem box12184_4_gram17_left_eq : splitChild? row12184Orientation.signs box12184_4_gram17_run0 0 0 0 5 (182168797330018) false = box12184_4_gram17_left := by decide +kernel

private def box12184_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram17_run0 0 0 0 5 (182168797330018) true).map Grid.toRows)
private def box12184_4_gram17_right : Option (Grid 12) := box12184_4_gram17_rightRows.map Grid.ofRows
private theorem box12184_4_gram17_right_eq : splitChild? row12184Orientation.signs box12184_4_gram17_run0 0 0 0 5 (182168797330018) true = box12184_4_gram17_right := by decide +kernel

private def box12184_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram17_left.bind (run row12184Orientation.signs 32 0x217661b461a4b183a1837251a6b064b0713021303210a8b7a3b7a675b375b075a0757083b073607272513251403187b05370517021707250873072308130713061204310321053b7b38740b6b075708381738073403187b064b02170431040b6b07564b0b0a5b075a075))).map Grid.toRows)
private def box12184_4_gram18_run0 : Option (Grid 12) := box12184_4_gram18_run0Rows.map Grid.ofRows
private theorem box12184_4_gram18_run0_eq : (box12184_4_gram17_left.bind (run row12184Orientation.signs 32 0x217661b461a4b183a1837251a6b064b0713021303210a8b7a3b7a675b375b075a0757083b073607272513251403187b05370517021707250873072308130713061204310321053b7b38740b6b075708381738073403187b064b02170431040b6b07564b0b0a5b075a075)) = box12184_4_gram18_run0 := by decide +kernel

private def box12184_4_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram18_run0.bind (run row12184Orientation.signs 21 0x217661b461a4b183a1837251a6b064b0713021303210a8b7a3b7a675b375b075a0757083b07360727251))).map Grid.toRows)
private def box12184_4_gram18_run32 : Option (Grid 12) := box12184_4_gram18_run32Rows.map Grid.ofRows
private theorem box12184_4_gram18_run32_eq : (box12184_4_gram18_run0.bind (run row12184Orientation.signs 21 0x217661b461a4b183a1837251a6b064b0713021303210a8b7a3b7a675b375b075a0757083b07360727251)) = box12184_4_gram18_run32 := by decide +kernel

private theorem box12184_4_gram18_run : box12184_4_gram17_left.bind (run row12184Orientation.signs 53 0x217661b461a4b183a1837251a6b064b0713021303210a8b7a3b7a675b375b075a0757083b073607272513251403187b05370517021707250873072308130713061204310321053b7b38740b6b075708381738073403187b064b02170431040b6b07564b0b0a5b075a075) = box12184_4_gram18_run32 :=
  run_from_eq row12184Orientation.signs 32 21 0x217661b461a4b183a1837251a6b064b0713021303210a8b7a3b7a675b375b075a0757083b073607272513251403187b05370517021707250873072308130713061204310321053b7b38740b6b075708381738073403187b064b02170431040b6b07564b0b0a5b075a075 box12184_4_gram18_run0_eq (box12184_4_gram18_run32_eq)

def box12184_4_gram18 : Tree 12 := .close 53 0x217661b461a4b183a1837251a6b064b0713021303210a8b7a3b7a675b375b075a0757083b073607272513251403187b05370517021707250873072308130713061204310321053b7b38740b6b075708381738073403187b064b02170431040b6b07564b0b0a5b075a075
private theorem box12184_4_gram18_checked : box12184_4_gram18.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box12184_4_gram18_run (by decide +kernel)

private def box12184_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram17_right.bind (run row12184Orientation.signs 6 0x217072303210217072505120))).map Grid.toRows)
private def box12184_4_gram19_run0 : Option (Grid 12) := box12184_4_gram19_run0Rows.map Grid.ofRows
private theorem box12184_4_gram19_run0_eq : (box12184_4_gram17_right.bind (run row12184Orientation.signs 6 0x217072303210217072505120)) = box12184_4_gram19_run0 := by decide +kernel

private theorem box12184_4_gram19_run : box12184_4_gram17_right.bind (run row12184Orientation.signs 6 0x217072303210217072505120) = box12184_4_gram19_run0 :=
  box12184_4_gram19_run0_eq

private def box12184_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram19_run0 0 0 0 7 (91174383340237) false).map Grid.toRows)
private def box12184_4_gram19_left : Option (Grid 12) := box12184_4_gram19_leftRows.map Grid.ofRows
private theorem box12184_4_gram19_left_eq : splitChild? row12184Orientation.signs box12184_4_gram19_run0 0 0 0 7 (91174383340237) false = box12184_4_gram19_left := by decide +kernel

private def box12184_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram19_run0 0 0 0 7 (91174383340237) true).map Grid.toRows)
private def box12184_4_gram19_right : Option (Grid 12) := box12184_4_gram19_rightRows.map Grid.ofRows
private theorem box12184_4_gram19_right_eq : splitChild? row12184Orientation.signs box12184_4_gram19_run0 0 0 0 7 (91174383340237) true = box12184_4_gram19_right := by decide +kernel

private def box12184_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram19_left.bind (run row12184Orientation.signs 32 0x3210217661b461a464536372653254a1a6715321432142b0637032706170217072305320712043104210321040b6b1a5b0a5a675b275b175a175b075a0756072a0526571a2717251425161705170217072507230713061203210))).map Grid.toRows)
private def box12184_4_gram20_run0 : Option (Grid 12) := box12184_4_gram20_run0Rows.map Grid.ofRows
private theorem box12184_4_gram20_run0_eq : (box12184_4_gram19_left.bind (run row12184Orientation.signs 32 0x3210217661b461a464536372653254a1a6715321432142b0637032706170217072305320712043104210321040b6b1a5b0a5a675b275b175a175b075a0756072a0526571a2717251425161705170217072507230713061203210)) = box12184_4_gram20_run0 := by decide +kernel

private def box12184_4_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram20_run0.bind (run row12184Orientation.signs 13 0x3210217661b461a464536372653254a1a6715321432142b06370))).map Grid.toRows)
private def box12184_4_gram20_run32 : Option (Grid 12) := box12184_4_gram20_run32Rows.map Grid.ofRows
private theorem box12184_4_gram20_run32_eq : (box12184_4_gram20_run0.bind (run row12184Orientation.signs 13 0x3210217661b461a464536372653254a1a6715321432142b06370)) = box12184_4_gram20_run32 := by decide +kernel

private theorem box12184_4_gram20_run : box12184_4_gram19_left.bind (run row12184Orientation.signs 45 0x3210217661b461a464536372653254a1a6715321432142b0637032706170217072305320712043104210321040b6b1a5b0a5a675b275b175a175b075a0756072a0526571a2717251425161705170217072507230713061203210) = box12184_4_gram20_run32 :=
  run_from_eq row12184Orientation.signs 32 13 0x3210217661b461a464536372653254a1a6715321432142b0637032706170217072305320712043104210321040b6b1a5b0a5a675b275b175a175b075a0756072a0526571a2717251425161705170217072507230713061203210 box12184_4_gram20_run0_eq (box12184_4_gram20_run32_eq)

def box12184_4_gram20 : Tree 12 := .close 45 0x3210217661b461a464536372653254a1a6715321432142b0637032706170217072305320712043104210321040b6b1a5b0a5a675b275b175a175b075a0756072a0526571a2717251425161705170217072507230713061203210
private theorem box12184_4_gram20_checked : box12184_4_gram20.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box12184_4_gram20_run (by decide +kernel)

private def box12184_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram19_right.bind (run row12184Orientation.signs 32 0x50626571607161b461a4a67164b0a1b7a675b1838173653240b187b063706170b375b07560526532b3a5b0a5b175a075a052637053703270612053103210b1a5a275a1757251517021707130))).map Grid.toRows)
private def box12184_4_gram21_run0 : Option (Grid 12) := box12184_4_gram21_run0Rows.map Grid.ofRows
private theorem box12184_4_gram21_run0_eq : (box12184_4_gram19_right.bind (run row12184Orientation.signs 32 0x50626571607161b461a4a67164b0a1b7a675b1838173653240b187b063706170b375b07560526532b3a5b0a5b175a075a052637053703270612053103210b1a5a275a1757251517021707130)) = box12184_4_gram21_run0 := by decide +kernel

private def box12184_4_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram21_run0.bind (run row12184Orientation.signs 6 0x50626571607161b461a4a671))).map Grid.toRows)
private def box12184_4_gram21_run32 : Option (Grid 12) := box12184_4_gram21_run32Rows.map Grid.ofRows
private theorem box12184_4_gram21_run32_eq : (box12184_4_gram21_run0.bind (run row12184Orientation.signs 6 0x50626571607161b461a4a671)) = box12184_4_gram21_run32 := by decide +kernel

private theorem box12184_4_gram21_run : box12184_4_gram19_right.bind (run row12184Orientation.signs 38 0x50626571607161b461a4a67164b0a1b7a675b1838173653240b187b063706170b375b07560526532b3a5b0a5b175a075a052637053703270612053103210b1a5a275a1757251517021707130) = box12184_4_gram21_run32 :=
  run_from_eq row12184Orientation.signs 32 6 0x50626571607161b461a4a67164b0a1b7a675b1838173653240b187b063706170b375b07560526532b3a5b0a5b175a075a052637053703270612053103210b1a5a275a1757251517021707130 box12184_4_gram21_run0_eq (box12184_4_gram21_run32_eq)

def box12184_4_gram21 : Tree 12 := .close 38 0x50626571607161b461a4a67164b0a1b7a675b1838173653240b187b063706170b375b07560526532b3a5b0a5b175a075a052637053703270612053103210b1a5a275a1757251517021707130
private theorem box12184_4_gram21_checked : box12184_4_gram21.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box12184_4_gram21_run (by decide +kernel)

def box12184_4_gram19 : Tree 12 := .split 6 0x217072303210217072505120 0 7 (91174383340237) box12184_4_gram20 box12184_4_gram21
private theorem box12184_4_gram19_checked : box12184_4_gram19.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram17_right = true :=
  Tree.checkToFrom_split_eq box12184_4_gram19_run box12184_4_gram19_left_eq box12184_4_gram19_right_eq box12184_4_gram20_checked box12184_4_gram21_checked

def box12184_4_gram17 : Tree 12 := .split 1 0x4031 0 5 (182168797330018) box12184_4_gram18 box12184_4_gram19
private theorem box12184_4_gram17_checked : box12184_4_gram17.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram15_right = true :=
  Tree.checkToFrom_split_eq box12184_4_gram17_run box12184_4_gram17_left_eq box12184_4_gram17_right_eq box12184_4_gram18_checked box12184_4_gram19_checked

def box12184_4_gram15 : Tree 12 := .split 3 0xa05260525120 0 7 (68282247473649) box12184_4_gram16 box12184_4_gram17
private theorem box12184_4_gram15_checked : box12184_4_gram15.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box12184_4_gram15_run box12184_4_gram15_left_eq box12184_4_gram15_right_eq box12184_4_gram16_checked box12184_4_gram17_checked

def box12184_4_gram9 : Tree 12 := .split 0 0x0 0 5 (158702531986860) box12184_4_gram10 box12184_4_gram15
theorem box12184_4_gram9_checked : box12184_4_gram9.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box12184_4_gram9_run box12184_4_gram9_left_eq box12184_4_gram9_right_eq box12184_4_gram10_checked box12184_4_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
