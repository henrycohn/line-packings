module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box13.Bounds

/-! # Gram checks for row 27773 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram2_left.bind (run row27773Orientation.signs 24 0x9053637276329540a287a495b26490536372635282314231403173214350325082714351532150213250215095405210))).map Grid.toRows)
private def box27773_13_gram3_run0 : Option (Grid 12) := box27773_13_gram3_run0Rows.map Grid.ofRows
private theorem box27773_13_gram3_run0_eq : (box27773_13_gram2_left.bind (run row27773Orientation.signs 24 0x9053637276329540a287a495b26490536372635282314231403173214350325082714351532150213250215095405210)) = box27773_13_gram3_run0 := by decide +kernel

private theorem box27773_13_gram3_run : box27773_13_gram2_left.bind (run row27773Orientation.signs 24 0x9053637276329540a287a495b26490536372635282314231403173214350325082714351532150213250215095405210) = box27773_13_gram3_run0 :=
  box27773_13_gram3_run0_eq

private def box27773_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram3_run0 0 0 0 5 (57604694962538) false).map Grid.toRows)
private def box27773_13_gram3_left : Option (Grid 12) := box27773_13_gram3_leftRows.map Grid.ofRows
private theorem box27773_13_gram3_left_eq : splitChild? row27773Orientation.signs box27773_13_gram3_run0 0 0 0 5 (57604694962538) false = box27773_13_gram3_left := by decide +kernel

private def box27773_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram3_run0 0 0 0 5 (57604694962538) true).map Grid.toRows)
private def box27773_13_gram3_right : Option (Grid 12) := box27773_13_gram3_rightRows.map Grid.ofRows
private theorem box27773_13_gram3_right_eq : splitChild? row27773Orientation.signs box27773_13_gram3_run0 0 0 0 5 (57604694962538) true = box27773_13_gram3_right := by decide +kernel

private def box27773_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram3_left.bind (run row27773Orientation.signs 27 0xb096b0a5b065b593a0839653905360536372b3627652a3526352605275328032a2818271a25182317321532150213250215095405210))).map Grid.toRows)
private def box27773_13_gram4_run0 : Option (Grid 12) := box27773_13_gram4_run0Rows.map Grid.ofRows
private theorem box27773_13_gram4_run0_eq : (box27773_13_gram3_left.bind (run row27773Orientation.signs 27 0xb096b0a5b065b593a0839653905360536372b3627652a3526352605275328032a2818271a25182317321532150213250215095405210)) = box27773_13_gram4_run0 := by decide +kernel

private theorem box27773_13_gram4_run : box27773_13_gram3_left.bind (run row27773Orientation.signs 27 0xb096b0a5b065b593a0839653905360536372b3627652a3526352605275328032a2818271a25182317321532150213250215095405210) = box27773_13_gram4_run0 :=
  box27773_13_gram4_run0_eq

def box27773_13_gram4 : Tree 12 := .close 27 0xb096b0a5b065b593a0839653905360536372b3627652a3526352605275328032a2818271a25182317321532150213250215095405210
private theorem box27773_13_gram4_checked : box27773_13_gram4.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box27773_13_gram4_run (by decide +kernel)

private def box27773_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram3_right.bind (run row27773Orientation.signs 32 0xa271b49095409053b0626072b0527632a781735471547054b593b362753243509540b495b2647354b59390536372b36263526052753240514231435032509540))).map Grid.toRows)
private def box27773_13_gram5_run0 : Option (Grid 12) := box27773_13_gram5_run0Rows.map Grid.ofRows
private theorem box27773_13_gram5_run0_eq : (box27773_13_gram3_right.bind (run row27773Orientation.signs 32 0xa271b49095409053b0626072b0527632a781735471547054b593b362753243509540b495b2647354b59390536372b36263526052753240514231435032509540)) = box27773_13_gram5_run0 := by decide +kernel

private theorem box27773_13_gram5_run : box27773_13_gram3_right.bind (run row27773Orientation.signs 32 0xa271b49095409053b0626072b0527632a781735471547054b593b362753243509540b495b2647354b59390536372b36263526052753240514231435032509540) = box27773_13_gram5_run0 :=
  box27773_13_gram5_run0_eq

private def box27773_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram5_run0 0 0 1 2 (76650097671463) false).map Grid.toRows)
private def box27773_13_gram5_left : Option (Grid 12) := box27773_13_gram5_leftRows.map Grid.ofRows
private theorem box27773_13_gram5_left_eq : splitChild? row27773Orientation.signs box27773_13_gram5_run0 0 0 1 2 (76650097671463) false = box27773_13_gram5_left := by decide +kernel

private def box27773_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram5_run0 0 0 1 2 (76650097671463) true).map Grid.toRows)
private def box27773_13_gram5_right : Option (Grid 12) := box27773_13_gram5_rightRows.map Grid.ofRows
private theorem box27773_13_gram5_right_eq : splitChild? row27773Orientation.signs box27773_13_gram5_run0 0 0 1 2 (76650097671463) true = box27773_13_gram5_right := by decide +kernel

private def box27773_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram5_left.bind (run row27773Orientation.signs 32 0x40b6b0a5a065b593a08364726072a352a2818271425153215021b490325021509540b365a265a165b06471547054b593a673905364726072b362a352635261526052753261328032a27142514051a32153217021502121505210))).map Grid.toRows)
private def box27773_13_gram6_run0 : Option (Grid 12) := box27773_13_gram6_run0Rows.map Grid.ofRows
private theorem box27773_13_gram6_run0_eq : (box27773_13_gram5_left.bind (run row27773Orientation.signs 32 0x40b6b0a5a065b593a08364726072a352a2818271425153215021b490325021509540b365a265a165b06471547054b593a673905364726072b362a352635261526052753261328032a27142514051a32153217021502121505210)) = box27773_13_gram6_run0 := by decide +kernel

private def box27773_13_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram6_run0.bind (run row27773Orientation.signs 13 0x40b6b0a5a065b593a08364726072a352a2818271425153215021))).map Grid.toRows)
private def box27773_13_gram6_run32 : Option (Grid 12) := box27773_13_gram6_run32Rows.map Grid.ofRows
private theorem box27773_13_gram6_run32_eq : (box27773_13_gram6_run0.bind (run row27773Orientation.signs 13 0x40b6b0a5a065b593a08364726072a352a2818271425153215021)) = box27773_13_gram6_run32 := by decide +kernel

private theorem box27773_13_gram6_run : box27773_13_gram5_left.bind (run row27773Orientation.signs 45 0x40b6b0a5a065b593a08364726072a352a2818271425153215021b490325021509540b365a265a165b06471547054b593a673905364726072b362a352635261526052753261328032a27142514051a32153217021502121505210) = box27773_13_gram6_run32 :=
  run_from_eq row27773Orientation.signs 32 13 0x40b6b0a5a065b593a08364726072a352a2818271425153215021b490325021509540b365a265a165b06471547054b593a673905364726072b362a352635261526052753261328032a27142514051a32153217021502121505210 box27773_13_gram6_run0_eq (box27773_13_gram6_run32_eq)

def box27773_13_gram6 : Tree 12 := .close 45 0x40b6b0a5a065b593a08364726072a352a2818271425153215021b490325021509540b365a265a165b06471547054b593a673905364726072b362a352635261526052753261328032a27142514051a32153217021502121505210
private theorem box27773_13_gram6_checked : box27773_13_gram6.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box27773_13_gram6_run (by decide +kernel)

private def box27773_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram5_right.bind (run row27773Orientation.signs 32 0xb0a5a09598a3b593a083b362a3526352b052a9b0a950a940a2b652b6b276b2a5b764b064b593a083a352b052b490a640a2b652b6b376b276b2a5b764b064b593a083b362a352b7a1b490a2b6b764b064b052b490a640b2a5b064b593b193a083b362a352b052b490a450a2b6b2a5b064b593a083b362a352b052b4909130a2b6b2a5b593b362b062b052a2b6b2a5a065b5939053b362a2b6b2a5b593a2b6b2a5b365b593a671a2719540a2b6b365b59390536072a781a6719540b36571547054b593915390536152763275328132613280328271823173215321))).map Grid.toRows)
private def box27773_13_gram7_run0 : Option (Grid 12) := box27773_13_gram7_run0Rows.map Grid.ofRows
private theorem box27773_13_gram7_run0_eq : (box27773_13_gram5_right.bind (run row27773Orientation.signs 32 0xb0a5a09598a3b593a083b362a3526352b052a9b0a950a940a2b652b6b276b2a5b764b064b593a083a352b052b490a640a2b652b6b376b276b2a5b764b064b593a083b362a352b7a1b490a2b6b764b064b052b490a640b2a5b064b593b193a083b362a352b052b490a450a2b6b2a5b064b593a083b362a352b052b4909130a2b6b2a5b593b362b062b052a2b6b2a5a065b5939053b362a2b6b2a5b593a2b6b2a5b365b593a671a2719540a2b6b365b59390536072a781a6719540b36571547054b593915390536152763275328132613280328271823173215321)) = box27773_13_gram7_run0 := by decide +kernel

private def box27773_13_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram7_run0.bind (run row27773Orientation.signs 32 0xb0a5a09598a3b593a083b362a3526352b052a9b0a950a940a2b652b6b276b2a5b764b064b593a083a352b052b490a640a2b652b6b376b276b2a5b764b064b593a083b362a352b7a1b490a2b6b764b064b052b490a640b2a5b064b593b193a083b362a352b052b490a450a2b6b2a5b064b593a083b362a352b052b4909130a2b6b2a5b593b362b062b052a2b6b2a5a065b5939053b362a2b6b2a5))).map Grid.toRows)
private def box27773_13_gram7_run32 : Option (Grid 12) := box27773_13_gram7_run32Rows.map Grid.ofRows
private theorem box27773_13_gram7_run32_eq : (box27773_13_gram7_run0.bind (run row27773Orientation.signs 32 0xb0a5a09598a3b593a083b362a3526352b052a9b0a950a940a2b652b6b276b2a5b764b064b593a083a352b052b490a640a2b652b6b376b276b2a5b764b064b593a083b362a352b7a1b490a2b6b764b064b052b490a640b2a5b064b593b193a083b362a352b052b490a450a2b6b2a5b064b593a083b362a352b052b4909130a2b6b2a5b593b362b062b052a2b6b2a5a065b5939053b362a2b6b2a5)) = box27773_13_gram7_run32 := by decide +kernel

private def box27773_13_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram7_run32.bind (run row27773Orientation.signs 32 0xb0a5a09598a3b593a083b362a3526352b052a9b0a950a940a2b652b6b276b2a5b764b064b593a083a352b052b490a640a2b652b6b376b276b2a5b764b064b593a083b362a352b7a1b490a2b6b764b064b052b490a640b2a5b064))).map Grid.toRows)
private def box27773_13_gram7_run64 : Option (Grid 12) := box27773_13_gram7_run64Rows.map Grid.ofRows
private theorem box27773_13_gram7_run64_eq : (box27773_13_gram7_run32.bind (run row27773Orientation.signs 32 0xb0a5a09598a3b593a083b362a3526352b052a9b0a950a940a2b652b6b276b2a5b764b064b593a083a352b052b490a640a2b652b6b376b276b2a5b764b064b593a083b362a352b7a1b490a2b6b764b064b052b490a640b2a5b064)) = box27773_13_gram7_run64 := by decide +kernel

private def box27773_13_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram7_run64.bind (run row27773Orientation.signs 13 0xb0a5a09598a3b593a083b362a3526352b052a9b0a950a940a2b6))).map Grid.toRows)
private def box27773_13_gram7_run96 : Option (Grid 12) := box27773_13_gram7_run96Rows.map Grid.ofRows
private theorem box27773_13_gram7_run96_eq : (box27773_13_gram7_run64.bind (run row27773Orientation.signs 13 0xb0a5a09598a3b593a083b362a3526352b052a9b0a950a940a2b6)) = box27773_13_gram7_run96 := by decide +kernel

private theorem box27773_13_gram7_run : box27773_13_gram5_right.bind (run row27773Orientation.signs 109 0xb0a5a09598a3b593a083b362a3526352b052a9b0a950a940a2b652b6b276b2a5b764b064b593a083a352b052b490a640a2b652b6b376b276b2a5b764b064b593a083b362a352b7a1b490a2b6b764b064b052b490a640b2a5b064b593b193a083b362a352b052b490a450a2b6b2a5b064b593a083b362a352b052b4909130a2b6b2a5b593b362b062b052a2b6b2a5a065b5939053b362a2b6b2a5b593a2b6b2a5b365b593a671a2719540a2b6b365b59390536072a781a6719540b36571547054b593915390536152763275328132613280328271823173215321) = box27773_13_gram7_run96 :=
  run_from_eq row27773Orientation.signs 32 77 0xb0a5a09598a3b593a083b362a3526352b052a9b0a950a940a2b652b6b276b2a5b764b064b593a083a352b052b490a640a2b652b6b376b276b2a5b764b064b593a083b362a352b7a1b490a2b6b764b064b052b490a640b2a5b064b593b193a083b362a352b052b490a450a2b6b2a5b064b593a083b362a352b052b4909130a2b6b2a5b593b362b062b052a2b6b2a5a065b5939053b362a2b6b2a5b593a2b6b2a5b365b593a671a2719540a2b6b365b59390536072a781a6719540b36571547054b593915390536152763275328132613280328271823173215321 box27773_13_gram7_run0_eq (run_from_eq row27773Orientation.signs 32 45 0xb0a5a09598a3b593a083b362a3526352b052a9b0a950a940a2b652b6b276b2a5b764b064b593a083a352b052b490a640a2b652b6b376b276b2a5b764b064b593a083b362a352b7a1b490a2b6b764b064b052b490a640b2a5b064b593b193a083b362a352b052b490a450a2b6b2a5b064b593a083b362a352b052b4909130a2b6b2a5b593b362b062b052a2b6b2a5a065b5939053b362a2b6b2a5 box27773_13_gram7_run32_eq (run_from_eq row27773Orientation.signs 32 13 0xb0a5a09598a3b593a083b362a3526352b052a9b0a950a940a2b652b6b276b2a5b764b064b593a083a352b052b490a640a2b652b6b376b276b2a5b764b064b593a083b362a352b7a1b490a2b6b764b064b052b490a640b2a5b064 box27773_13_gram7_run64_eq (box27773_13_gram7_run96_eq)))

private def box27773_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram7_run96 0 0 0 5 (66803756513991) false).map Grid.toRows)
private def box27773_13_gram7_left : Option (Grid 12) := box27773_13_gram7_leftRows.map Grid.ofRows
private theorem box27773_13_gram7_left_eq : splitChild? row27773Orientation.signs box27773_13_gram7_run96 0 0 0 5 (66803756513991) false = box27773_13_gram7_left := by decide +kernel

private def box27773_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram7_run96 0 0 0 5 (66803756513991) true).map Grid.toRows)
private def box27773_13_gram7_right : Option (Grid 12) := box27773_13_gram7_rightRows.map Grid.ofRows
private theorem box27773_13_gram7_right_eq : splitChild? row27773Orientation.signs box27773_13_gram7_run96 0 0 0 5 (66803756513991) true = box27773_13_gram7_right := by decide +kernel

private def box27773_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram7_left.bind (run row27773Orientation.signs 13 0xb0a4b064a08360536372a3524051a4b0b490a450a25032505210))).map Grid.toRows)
private def box27773_13_gram8_run0 : Option (Grid 12) := box27773_13_gram8_run0Rows.map Grid.ofRows
private theorem box27773_13_gram8_run0_eq : (box27773_13_gram7_left.bind (run row27773Orientation.signs 13 0xb0a4b064a08360536372a3524051a4b0b490a450a25032505210)) = box27773_13_gram8_run0 := by decide +kernel

private theorem box27773_13_gram8_run : box27773_13_gram7_left.bind (run row27773Orientation.signs 13 0xb0a4b064a08360536372a3524051a4b0b490a450a25032505210) = box27773_13_gram8_run0 :=
  box27773_13_gram8_run0_eq

def box27773_13_gram8 : Tree 12 := .close 13 0xb0a4b064a08360536372a3524051a4b0b490a450a25032505210
private theorem box27773_13_gram8_checked : box27773_13_gram8.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box27773_13_gram8_run (by decide +kernel)

private def box27773_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram7_right.bind (run row27773Orientation.signs 8 0x98a5985398a1a9b0a950954085305310))).map Grid.toRows)
private def box27773_13_gram9_run0 : Option (Grid 12) := box27773_13_gram9_run0Rows.map Grid.ofRows
private theorem box27773_13_gram9_run0_eq : (box27773_13_gram7_right.bind (run row27773Orientation.signs 8 0x98a5985398a1a9b0a950954085305310)) = box27773_13_gram9_run0 := by decide +kernel

private theorem box27773_13_gram9_run : box27773_13_gram7_right.bind (run row27773Orientation.signs 8 0x98a5985398a1a9b0a950954085305310) = box27773_13_gram9_run0 :=
  box27773_13_gram9_run0_eq

def box27773_13_gram9 : Tree 12 := .close 8 0x98a5985398a1a9b0a950954085305310
private theorem box27773_13_gram9_checked : box27773_13_gram9.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box27773_13_gram9_run (by decide +kernel)

def box27773_13_gram7 : Tree 12 := .split 109 0xb0a5a09598a3b593a083b362a3526352b052a9b0a950a940a2b652b6b276b2a5b764b064b593a083a352b052b490a640a2b652b6b376b276b2a5b764b064b593a083b362a352b7a1b490a2b6b764b064b052b490a640b2a5b064b593b193a083b362a352b052b490a450a2b6b2a5b064b593a083b362a352b052b4909130a2b6b2a5b593b362b062b052a2b6b2a5a065b5939053b362a2b6b2a5b593a2b6b2a5b365b593a671a2719540a2b6b365b59390536072a781a6719540b36571547054b593915390536152763275328132613280328271823173215321 0 5 (66803756513991) box27773_13_gram8 box27773_13_gram9
private theorem box27773_13_gram7_checked : box27773_13_gram7.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box27773_13_gram7_run box27773_13_gram7_left_eq box27773_13_gram7_right_eq box27773_13_gram8_checked box27773_13_gram9_checked

def box27773_13_gram5 : Tree 12 := .split 32 0xa271b49095409053b0626072b0527632a781735471547054b593b362753243509540b495b2647354b59390536372b36263526052753240514231435032509540 1 2 (76650097671463) box27773_13_gram6 box27773_13_gram7
private theorem box27773_13_gram5_checked : box27773_13_gram5.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box27773_13_gram5_run box27773_13_gram5_left_eq box27773_13_gram5_right_eq box27773_13_gram6_checked box27773_13_gram7_checked

def box27773_13_gram3 : Tree 12 := .split 24 0x9053637276329540a287a495b26490536372635282314231403173214350325082714351532150213250215095405210 0 5 (57604694962538) box27773_13_gram4 box27773_13_gram5
theorem box27773_13_gram3_checked : box27773_13_gram3.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box27773_13_gram3_run box27773_13_gram3_left_eq box27773_13_gram3_right_eq box27773_13_gram4_checked box27773_13_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
