module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box04.Bounds

/-! # Gram checks for row 22007 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22007_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram4_left.bind (run row22007Orientation.signs 11 0x50212153532143213210215365435432325153214321))).map Grid.toRows)
private def box22007_4_gram5_run0 : Option (Grid 12) := box22007_4_gram5_run0Rows.map Grid.ofRows
private theorem box22007_4_gram5_run0_eq : (box22007_4_gram4_left.bind (run row22007Orientation.signs 11 0x50212153532143213210215365435432325153214321)) = box22007_4_gram5_run0 := by decide +kernel

private theorem box22007_4_gram5_run : box22007_4_gram4_left.bind (run row22007Orientation.signs 11 0x50212153532143213210215365435432325153214321) = box22007_4_gram5_run0 :=
  box22007_4_gram5_run0_eq

private def box22007_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_4_gram5_run0 0 0 0 7 (178834193599698) false).map Grid.toRows)
private def box22007_4_gram5_left : Option (Grid 12) := box22007_4_gram5_leftRows.map Grid.ofRows
private theorem box22007_4_gram5_left_eq : splitChild? row22007Orientation.signs box22007_4_gram5_run0 0 0 0 7 (178834193599698) false = box22007_4_gram5_left := by decide +kernel

private def box22007_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_4_gram5_run0 0 0 0 7 (178834193599698) true).map Grid.toRows)
private def box22007_4_gram5_right : Option (Grid 12) := box22007_4_gram5_rightRows.map Grid.ofRows
private theorem box22007_4_gram5_right_eq : splitChild? row22007Orientation.signs box22007_4_gram5_run0 0 0 0 7 (178834193599698) true = box22007_4_gram5_right := by decide +kernel

private def box22007_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram5_left.bind (run row22007Orientation.signs 32 0x4276904340519460746090435432405194604276904354324051946074604276904354324051946074604276904354324051946074604276904354324051946074604276543240517460427654324051746042769043543240515421946074604276904340519460746065206072))).map Grid.toRows)
private def box22007_4_gram6_run0 : Option (Grid 12) := box22007_4_gram6_run0Rows.map Grid.ofRows
private theorem box22007_4_gram6_run0_eq : (box22007_4_gram5_left.bind (run row22007Orientation.signs 32 0x4276904340519460746090435432405194604276904354324051946074604276904354324051946074604276904354324051946074604276904354324051946074604276543240517460427654324051746042769043543240515421946074604276904340519460746065206072)) = box22007_4_gram6_run0 := by decide +kernel

private def box22007_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram6_run0.bind (run row22007Orientation.signs 23 0x42769043405194607460904354324051946042769043543240519460746042769043543240519460746042769043))).map Grid.toRows)
private def box22007_4_gram6_run32 : Option (Grid 12) := box22007_4_gram6_run32Rows.map Grid.ofRows
private theorem box22007_4_gram6_run32_eq : (box22007_4_gram6_run0.bind (run row22007Orientation.signs 23 0x42769043405194607460904354324051946042769043543240519460746042769043543240519460746042769043)) = box22007_4_gram6_run32 := by decide +kernel

private theorem box22007_4_gram6_run : box22007_4_gram5_left.bind (run row22007Orientation.signs 55 0x4276904340519460746090435432405194604276904354324051946074604276904354324051946074604276904354324051946074604276904354324051946074604276543240517460427654324051746042769043543240515421946074604276904340519460746065206072) = box22007_4_gram6_run32 :=
  run_from_eq row22007Orientation.signs 32 23 0x4276904340519460746090435432405194604276904354324051946074604276904354324051946074604276904354324051946074604276904354324051946074604276543240517460427654324051746042769043543240515421946074604276904340519460746065206072 box22007_4_gram6_run0_eq (box22007_4_gram6_run32_eq)

private def box22007_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_4_gram6_run32 0 0 1 2 (64098581704189) false).map Grid.toRows)
private def box22007_4_gram6_left : Option (Grid 12) := box22007_4_gram6_leftRows.map Grid.ofRows
private theorem box22007_4_gram6_left_eq : splitChild? row22007Orientation.signs box22007_4_gram6_run32 0 0 1 2 (64098581704189) false = box22007_4_gram6_left := by decide +kernel

private def box22007_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_4_gram6_run32 0 0 1 2 (64098581704189) true).map Grid.toRows)
private def box22007_4_gram6_right : Option (Grid 12) := box22007_4_gram6_rightRows.map Grid.ofRows
private theorem box22007_4_gram6_right_eq : splitChild? row22007Orientation.signs box22007_4_gram6_run32 0 0 1 2 (64098581704189) true = box22007_4_gram6_right := by decide +kernel

private def box22007_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram6_left.bind (run row22007Orientation.signs 32 0xa9b0a940a086b0958675b065a684a083865380539543654390436342853275328432b0328032827140515421732153214321502195609460426021306520632071203210b695a354215395439043657275325432435132514051543154217321532143215021956094607120))).map Grid.toRows)
private def box22007_4_gram7_run0 : Option (Grid 12) := box22007_4_gram7_run0Rows.map Grid.ofRows
private theorem box22007_4_gram7_run0_eq : (box22007_4_gram6_left.bind (run row22007Orientation.signs 32 0xa9b0a940a086b0958675b065a684a083865380539543654390436342853275328432b0328032827140515421732153214321502195609460426021306520632071203210b695a354215395439043657275325432435132514051543154217321532143215021956094607120)) = box22007_4_gram7_run0 := by decide +kernel

private def box22007_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram7_run0.bind (run row22007Orientation.signs 22 0xa9b0a940a086b0958675b065a684a083865380539543654390436342853275328432b0328032827140515421))).map Grid.toRows)
private def box22007_4_gram7_run32 : Option (Grid 12) := box22007_4_gram7_run32Rows.map Grid.ofRows
private theorem box22007_4_gram7_run32_eq : (box22007_4_gram7_run0.bind (run row22007Orientation.signs 22 0xa9b0a940a086b0958675b065a684a083865380539543654390436342853275328432b0328032827140515421)) = box22007_4_gram7_run32 := by decide +kernel

private theorem box22007_4_gram7_run : box22007_4_gram6_left.bind (run row22007Orientation.signs 54 0xa9b0a940a086b0958675b065a684a083865380539543654390436342853275328432b0328032827140515421732153214321502195609460426021306520632071203210b695a354215395439043657275325432435132514051543154217321532143215021956094607120) = box22007_4_gram7_run32 :=
  run_from_eq row22007Orientation.signs 32 22 0xa9b0a940a086b0958675b065a684a083865380539543654390436342853275328432b0328032827140515421732153214321502195609460426021306520632071203210b695a354215395439043657275325432435132514051543154217321532143215021956094607120 box22007_4_gram7_run0_eq (box22007_4_gram7_run32_eq)

def box22007_4_gram7 : Tree 12 := .close 54 0xa9b0a940a086b0958675b065a684a083865380539543654390436342853275328432b0328032827140515421732153214321502195609460426021306520632071203210b695a354215395439043657275325432435132514051543154217321532143215021956094607120
private theorem box22007_4_gram7_checked : box22007_4_gram7.checkToFrom row22007Orientation.signs (fun _ => false) box22007_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box22007_4_gram7_run (by decide +kernel)

private def box22007_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram6_right.bind (run row22007Orientation.signs 6 0x867282715321502171203210))).map Grid.toRows)
private def box22007_4_gram8_run0 : Option (Grid 12) := box22007_4_gram8_run0Rows.map Grid.ofRows
private theorem box22007_4_gram8_run0_eq : (box22007_4_gram6_right.bind (run row22007Orientation.signs 6 0x867282715321502171203210)) = box22007_4_gram8_run0 := by decide +kernel

private theorem box22007_4_gram8_run : box22007_4_gram6_right.bind (run row22007Orientation.signs 6 0x867282715321502171203210) = box22007_4_gram8_run0 :=
  box22007_4_gram8_run0_eq

private def box22007_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_4_gram8_run0 0 0 0 7 (165433759062958) false).map Grid.toRows)
private def box22007_4_gram8_left : Option (Grid 12) := box22007_4_gram8_leftRows.map Grid.ofRows
private theorem box22007_4_gram8_left_eq : splitChild? row22007Orientation.signs box22007_4_gram8_run0 0 0 0 7 (165433759062958) false = box22007_4_gram8_left := by decide +kernel

private def box22007_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_4_gram8_run0 0 0 0 7 (165433759062958) true).map Grid.toRows)
private def box22007_4_gram8_right : Option (Grid 12) := box22007_4_gram8_rightRows.map Grid.ofRows
private theorem box22007_4_gram8_right_eq : splitChild? row22007Orientation.signs box22007_4_gram8_run0 0 0 0 7 (165433759062958) true = box22007_4_gram8_right := by decide +kernel

private def box22007_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram8_left.bind (run row22007Orientation.signs 32 0xa5b9a586853286718271954165419560a940a6406540914061405410a086a674a7647164904361724062a042405154214321946074604260a28740768675a76471649043617260728532753280328271405154217321432174607120))).map Grid.toRows)
private def box22007_4_gram9_run0 : Option (Grid 12) := box22007_4_gram9_run0Rows.map Grid.ofRows
private theorem box22007_4_gram9_run0_eq : (box22007_4_gram8_left.bind (run row22007Orientation.signs 32 0xa5b9a586853286718271954165419560a940a6406540914061405410a086a674a7647164904361724062a042405154214321946074604260a28740768675a76471649043617260728532753280328271405154217321432174607120)) = box22007_4_gram9_run0 := by decide +kernel

private def box22007_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram9_run0.bind (run row22007Orientation.signs 14 0xa5b9a586853286718271954165419560a940a6406540914061405410))).map Grid.toRows)
private def box22007_4_gram9_run32 : Option (Grid 12) := box22007_4_gram9_run32Rows.map Grid.ofRows
private theorem box22007_4_gram9_run32_eq : (box22007_4_gram9_run0.bind (run row22007Orientation.signs 14 0xa5b9a586853286718271954165419560a940a6406540914061405410)) = box22007_4_gram9_run32 := by decide +kernel

private theorem box22007_4_gram9_run : box22007_4_gram8_left.bind (run row22007Orientation.signs 46 0xa5b9a586853286718271954165419560a940a6406540914061405410a086a674a7647164904361724062a042405154214321946074604260a28740768675a76471649043617260728532753280328271405154217321432174607120) = box22007_4_gram9_run32 :=
  run_from_eq row22007Orientation.signs 32 14 0xa5b9a586853286718271954165419560a940a6406540914061405410a086a674a7647164904361724062a042405154214321946074604260a28740768675a76471649043617260728532753280328271405154217321432174607120 box22007_4_gram9_run0_eq (box22007_4_gram9_run32_eq)

def box22007_4_gram9 : Tree 12 := .close 46 0xa5b9a586853286718271954165419560a940a6406540914061405410a086a674a7647164904361724062a042405154214321946074604260a28740768675a76471649043617260728532753280328271405154217321432174607120
private theorem box22007_4_gram9_checked : box22007_4_gram9.checkToFrom row22007Orientation.signs (fun _ => false) box22007_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box22007_4_gram9_run (by decide +kernel)

private def box22007_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram8_right.bind (run row22007Orientation.signs 32 0x84bab8658532843286718271b690b490b0657164b6959560951091439043432194604276904340515421432194607460427690434051946074609043b05254324051542143214276b265746065206120617260725432405154214321))).map Grid.toRows)
private def box22007_4_gram10_run0 : Option (Grid 12) := box22007_4_gram10_run0Rows.map Grid.ofRows
private theorem box22007_4_gram10_run0_eq : (box22007_4_gram8_right.bind (run row22007Orientation.signs 32 0x84bab8658532843286718271b690b490b0657164b6959560951091439043432194604276904340515421432194607460427690434051946074609043b05254324051542143214276b265746065206120617260725432405154214321)) = box22007_4_gram10_run0 := by decide +kernel

private def box22007_4_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram10_run0.bind (run row22007Orientation.signs 14 0x84bab8658532843286718271b690b490b0657164b695956095109143))).map Grid.toRows)
private def box22007_4_gram10_run32 : Option (Grid 12) := box22007_4_gram10_run32Rows.map Grid.ofRows
private theorem box22007_4_gram10_run32_eq : (box22007_4_gram10_run0.bind (run row22007Orientation.signs 14 0x84bab8658532843286718271b690b490b0657164b695956095109143)) = box22007_4_gram10_run32 := by decide +kernel

private theorem box22007_4_gram10_run : box22007_4_gram8_right.bind (run row22007Orientation.signs 46 0x84bab8658532843286718271b690b490b0657164b6959560951091439043432194604276904340515421432194607460427690434051946074609043b05254324051542143214276b265746065206120617260725432405154214321) = box22007_4_gram10_run32 :=
  run_from_eq row22007Orientation.signs 32 14 0x84bab8658532843286718271b690b490b0657164b6959560951091439043432194604276904340515421432194607460427690434051946074609043b05254324051542143214276b265746065206120617260725432405154214321 box22007_4_gram10_run0_eq (box22007_4_gram10_run32_eq)

def box22007_4_gram10 : Tree 12 := .close 46 0x84bab8658532843286718271b690b490b0657164b6959560951091439043432194604276904340515421432194607460427690434051946074609043b05254324051542143214276b265746065206120617260725432405154214321
private theorem box22007_4_gram10_checked : box22007_4_gram10.checkToFrom row22007Orientation.signs (fun _ => false) box22007_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box22007_4_gram10_run (by decide +kernel)

def box22007_4_gram8 : Tree 12 := .split 6 0x867282715321502171203210 0 7 (165433759062958) box22007_4_gram9 box22007_4_gram10
private theorem box22007_4_gram8_checked : box22007_4_gram8.checkToFrom row22007Orientation.signs (fun _ => false) box22007_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box22007_4_gram8_run box22007_4_gram8_left_eq box22007_4_gram8_right_eq box22007_4_gram9_checked box22007_4_gram10_checked

def box22007_4_gram6 : Tree 12 := .split 55 0x4276904340519460746090435432405194604276904354324051946074604276904354324051946074604276904354324051946074604276904354324051946074604276543240517460427654324051746042769043543240515421946074604276904340519460746065206072 1 2 (64098581704189) box22007_4_gram7 box22007_4_gram8
private theorem box22007_4_gram6_checked : box22007_4_gram6.checkToFrom row22007Orientation.signs (fun _ => false) box22007_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box22007_4_gram6_run box22007_4_gram6_left_eq box22007_4_gram6_right_eq box22007_4_gram7_checked box22007_4_gram8_checked

private def box22007_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram5_right.bind (run row22007Orientation.signs 3 0x867282717120))).map Grid.toRows)
private def box22007_4_gram11_run0 : Option (Grid 12) := box22007_4_gram11_run0Rows.map Grid.ofRows
private theorem box22007_4_gram11_run0_eq : (box22007_4_gram5_right.bind (run row22007Orientation.signs 3 0x867282717120)) = box22007_4_gram11_run0 := by decide +kernel

private theorem box22007_4_gram11_run : box22007_4_gram5_right.bind (run row22007Orientation.signs 3 0x867282717120) = box22007_4_gram11_run0 :=
  box22007_4_gram11_run0_eq

private def box22007_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_4_gram11_run0 0 0 1 2 (64098581704189) false).map Grid.toRows)
private def box22007_4_gram11_left : Option (Grid 12) := box22007_4_gram11_leftRows.map Grid.ofRows
private theorem box22007_4_gram11_left_eq : splitChild? row22007Orientation.signs box22007_4_gram11_run0 0 0 1 2 (64098581704189) false = box22007_4_gram11_left := by decide +kernel

private def box22007_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_4_gram11_run0 0 0 1 2 (64098581704189) true).map Grid.toRows)
private def box22007_4_gram11_right : Option (Grid 12) := box22007_4_gram11_rightRows.map Grid.ofRows
private theorem box22007_4_gram11_right_eq : splitChild? row22007Orientation.signs box22007_4_gram11_run0 0 0 1 2 (64098581704189) true = box22007_4_gram11_right := by decide +kernel

private def box22007_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram11_left.bind (run row22007Orientation.signs 32 0xa253a243a3828271425154a8a586a2b5b265a684a584a284a2836572853275328432813282715421732153214321213071203210a5868675a6842153657271528532753284328132827132517321532143217120))).map Grid.toRows)
private def box22007_4_gram12_run0 : Option (Grid 12) := box22007_4_gram12_run0Rows.map Grid.ofRows
private theorem box22007_4_gram12_run0_eq : (box22007_4_gram11_left.bind (run row22007Orientation.signs 32 0xa253a243a3828271425154a8a586a2b5b265a684a584a284a2836572853275328432813282715421732153214321213071203210a5868675a6842153657271528532753284328132827132517321532143217120)) = box22007_4_gram12_run0 := by decide +kernel

private def box22007_4_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram12_run0.bind (run row22007Orientation.signs 10 0xa253a243a3828271425154a8a586a2b5b265a684))).map Grid.toRows)
private def box22007_4_gram12_run32 : Option (Grid 12) := box22007_4_gram12_run32Rows.map Grid.ofRows
private theorem box22007_4_gram12_run32_eq : (box22007_4_gram12_run0.bind (run row22007Orientation.signs 10 0xa253a243a3828271425154a8a586a2b5b265a684)) = box22007_4_gram12_run32 := by decide +kernel

private theorem box22007_4_gram12_run : box22007_4_gram11_left.bind (run row22007Orientation.signs 42 0xa253a243a3828271425154a8a586a2b5b265a684a584a284a2836572853275328432813282715421732153214321213071203210a5868675a6842153657271528532753284328132827132517321532143217120) = box22007_4_gram12_run32 :=
  run_from_eq row22007Orientation.signs 32 10 0xa253a243a3828271425154a8a586a2b5b265a684a584a284a2836572853275328432813282715421732153214321213071203210a5868675a6842153657271528532753284328132827132517321532143217120 box22007_4_gram12_run0_eq (box22007_4_gram12_run32_eq)

def box22007_4_gram12 : Tree 12 := .close 42 0xa253a243a3828271425154a8a586a2b5b265a684a584a284a2836572853275328432813282715421732153214321213071203210a5868675a6842153657271528532753284328132827132517321532143217120
private theorem box22007_4_gram12_checked : box22007_4_gram12.checkToFrom row22007Orientation.signs (fun _ => false) box22007_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box22007_4_gram12_run (by decide +kernel)

private def box22007_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram11_right.bind (run row22007Orientation.signs 3 0x532150213210))).map Grid.toRows)
private def box22007_4_gram13_run0 : Option (Grid 12) := box22007_4_gram13_run0Rows.map Grid.ofRows
private theorem box22007_4_gram13_run0_eq : (box22007_4_gram11_right.bind (run row22007Orientation.signs 3 0x532150213210)) = box22007_4_gram13_run0 := by decide +kernel

private theorem box22007_4_gram13_run : box22007_4_gram11_right.bind (run row22007Orientation.signs 3 0x532150213210) = box22007_4_gram13_run0 :=
  box22007_4_gram13_run0_eq

private def box22007_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_4_gram13_run0 0 0 0 7 (192234628136437) false).map Grid.toRows)
private def box22007_4_gram13_left : Option (Grid 12) := box22007_4_gram13_leftRows.map Grid.ofRows
private theorem box22007_4_gram13_left_eq : splitChild? row22007Orientation.signs box22007_4_gram13_run0 0 0 0 7 (192234628136437) false = box22007_4_gram13_left := by decide +kernel

private def box22007_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_4_gram13_run0 0 0 0 7 (192234628136437) true).map Grid.toRows)
private def box22007_4_gram13_right : Option (Grid 12) := box22007_4_gram13_rightRows.map Grid.ofRows
private theorem box22007_4_gram13_right_eq : splitChild? row22007Orientation.signs box22007_4_gram13_run0 0 0 0 7 (192234628136437) true = box22007_4_gram13_right := by decide +kernel

private def box22007_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram13_left.bind (run row22007Orientation.signs 32 0xa684904384328132827140515421432194604276904381328271405154214321946074604276904381328271405154214321946074604276904381328671827140515421746042764051542174606520617260727120))).map Grid.toRows)
private def box22007_4_gram14_run0 : Option (Grid 12) := box22007_4_gram14_run0Rows.map Grid.ofRows
private theorem box22007_4_gram14_run0_eq : (box22007_4_gram13_left.bind (run row22007Orientation.signs 32 0xa684904384328132827140515421432194604276904381328271405154214321946074604276904381328271405154214321946074604276904381328671827140515421746042764051542174606520617260727120)) = box22007_4_gram14_run0 := by decide +kernel

private def box22007_4_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram14_run0.bind (run row22007Orientation.signs 11 0xa6849043843281328271405154214321946042769043))).map Grid.toRows)
private def box22007_4_gram14_run32 : Option (Grid 12) := box22007_4_gram14_run32Rows.map Grid.ofRows
private theorem box22007_4_gram14_run32_eq : (box22007_4_gram14_run0.bind (run row22007Orientation.signs 11 0xa6849043843281328271405154214321946042769043)) = box22007_4_gram14_run32 := by decide +kernel

private theorem box22007_4_gram14_run : box22007_4_gram13_left.bind (run row22007Orientation.signs 43 0xa684904384328132827140515421432194604276904381328271405154214321946074604276904381328271405154214321946074604276904381328671827140515421746042764051542174606520617260727120) = box22007_4_gram14_run32 :=
  run_from_eq row22007Orientation.signs 32 11 0xa684904384328132827140515421432194604276904381328271405154214321946074604276904381328271405154214321946074604276904381328671827140515421746042764051542174606520617260727120 box22007_4_gram14_run0_eq (box22007_4_gram14_run32_eq)

private def box22007_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_4_gram14_run32 0 0 1 2 (71882127439006) false).map Grid.toRows)
private def box22007_4_gram14_left : Option (Grid 12) := box22007_4_gram14_leftRows.map Grid.ofRows
private theorem box22007_4_gram14_left_eq : splitChild? row22007Orientation.signs box22007_4_gram14_run32 0 0 1 2 (71882127439006) false = box22007_4_gram14_left := by decide +kernel

private def box22007_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_4_gram14_run32 0 0 1 2 (71882127439006) true).map Grid.toRows)
private def box22007_4_gram14_right : Option (Grid 12) := box22007_4_gram14_rightRows.map Grid.ofRows
private theorem box22007_4_gram14_right_eq : splitChild? row22007Orientation.signs box22007_4_gram14_run32 0 0 1 2 (71882127439006) true = box22007_4_gram14_right := by decide +kernel

private def box22007_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram14_left.bind (run row22007Orientation.signs 32 0xa950a94095baa5b9a0b9a586a086a9b5b065a06590438671802195609460a940a6406520a586a086b6958675a684a0649543904361728532753284328132803286718271405165415421732153214321502195609460712061203210))).map Grid.toRows)
private def box22007_4_gram15_run0 : Option (Grid 12) := box22007_4_gram15_run0Rows.map Grid.ofRows
private theorem box22007_4_gram15_run0_eq : (box22007_4_gram14_left.bind (run row22007Orientation.signs 32 0xa950a94095baa5b9a0b9a586a086a9b5b065a06590438671802195609460a940a6406520a586a086b6958675a684a0649543904361728532753284328132803286718271405165415421732153214321502195609460712061203210)) = box22007_4_gram15_run0 := by decide +kernel

private def box22007_4_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram15_run0.bind (run row22007Orientation.signs 14 0xa950a94095baa5b9a0b9a586a086a9b5b065a0659043867180219560))).map Grid.toRows)
private def box22007_4_gram15_run32 : Option (Grid 12) := box22007_4_gram15_run32Rows.map Grid.ofRows
private theorem box22007_4_gram15_run32_eq : (box22007_4_gram15_run0.bind (run row22007Orientation.signs 14 0xa950a94095baa5b9a0b9a586a086a9b5b065a0659043867180219560)) = box22007_4_gram15_run32 := by decide +kernel

private theorem box22007_4_gram15_run : box22007_4_gram14_left.bind (run row22007Orientation.signs 46 0xa950a94095baa5b9a0b9a586a086a9b5b065a06590438671802195609460a940a6406520a586a086b6958675a684a0649543904361728532753284328132803286718271405165415421732153214321502195609460712061203210) = box22007_4_gram15_run32 :=
  run_from_eq row22007Orientation.signs 32 14 0xa950a94095baa5b9a0b9a586a086a9b5b065a06590438671802195609460a940a6406520a586a086b6958675a684a0649543904361728532753284328132803286718271405165415421732153214321502195609460712061203210 box22007_4_gram15_run0_eq (box22007_4_gram15_run32_eq)

def box22007_4_gram15 : Tree 12 := .close 46 0xa950a94095baa5b9a0b9a586a086a9b5b065a06590438671802195609460a940a6406520a586a086b6958675a684a0649543904361728532753284328132803286718271405165415421732153214321502195609460712061203210
private theorem box22007_4_gram15_checked : box22007_4_gram15.checkToFrom row22007Orientation.signs (fun _ => false) box22007_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box22007_4_gram15_run (by decide +kernel)

private def box22007_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram14_right.bind (run row22007Orientation.signs 31 0xa5b9a586a9b58532867182719560a940a6406520a586a086a684a06490436172853284328132803286718271405154215321432150219460712061203210))).map Grid.toRows)
private def box22007_4_gram16_run0 : Option (Grid 12) := box22007_4_gram16_run0Rows.map Grid.ofRows
private theorem box22007_4_gram16_run0_eq : (box22007_4_gram14_right.bind (run row22007Orientation.signs 31 0xa5b9a586a9b58532867182719560a940a6406520a586a086a684a06490436172853284328132803286718271405154215321432150219460712061203210)) = box22007_4_gram16_run0 := by decide +kernel

private theorem box22007_4_gram16_run : box22007_4_gram14_right.bind (run row22007Orientation.signs 31 0xa5b9a586a9b58532867182719560a940a6406520a586a086a684a06490436172853284328132803286718271405154215321432150219460712061203210) = box22007_4_gram16_run0 :=
  box22007_4_gram16_run0_eq

def box22007_4_gram16 : Tree 12 := .close 31 0xa5b9a586a9b58532867182719560a940a6406520a586a086a684a06490436172853284328132803286718271405154215321432150219460712061203210
private theorem box22007_4_gram16_checked : box22007_4_gram16.checkToFrom row22007Orientation.signs (fun _ => false) box22007_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box22007_4_gram16_run (by decide +kernel)

def box22007_4_gram14 : Tree 12 := .split 43 0xa684904384328132827140515421432194604276904381328271405154214321946074604276904381328271405154214321946074604276904381328671827140515421746042764051542174606520617260727120 1 2 (71882127439006) box22007_4_gram15 box22007_4_gram16
private theorem box22007_4_gram14_checked : box22007_4_gram14.checkToFrom row22007Orientation.signs (fun _ => false) box22007_4_gram13_left = true :=
  Tree.checkToFrom_split_eq box22007_4_gram14_run box22007_4_gram14_left_eq box22007_4_gram14_right_eq box22007_4_gram15_checked box22007_4_gram16_checked

private def box22007_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram13_right.bind (run row22007Orientation.signs 32 0xa2b5b265b690b065a2839043a342b6909460a586b065a684a283904385328432827143219460427686759043853281328271946074608132827140514321547681328271746065206072753281328271745173217120))).map Grid.toRows)
private def box22007_4_gram17_run0 : Option (Grid 12) := box22007_4_gram17_run0Rows.map Grid.ofRows
private theorem box22007_4_gram17_run0_eq : (box22007_4_gram13_right.bind (run row22007Orientation.signs 32 0xa2b5b265b690b065a2839043a342b6909460a586b065a684a283904385328432827143219460427686759043853281328271946074608132827140514321547681328271746065206072753281328271745173217120)) = box22007_4_gram17_run0 := by decide +kernel

private def box22007_4_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram17_run0.bind (run row22007Orientation.signs 11 0xa2b5b265b690b065a2839043a342b6909460a586b065))).map Grid.toRows)
private def box22007_4_gram17_run32 : Option (Grid 12) := box22007_4_gram17_run32Rows.map Grid.ofRows
private theorem box22007_4_gram17_run32_eq : (box22007_4_gram17_run0.bind (run row22007Orientation.signs 11 0xa2b5b265b690b065a2839043a342b6909460a586b065)) = box22007_4_gram17_run32 := by decide +kernel

private theorem box22007_4_gram17_run : box22007_4_gram13_right.bind (run row22007Orientation.signs 43 0xa2b5b265b690b065a2839043a342b6909460a586b065a684a283904385328432827143219460427686759043853281328271946074608132827140514321547681328271746065206072753281328271745173217120) = box22007_4_gram17_run32 :=
  run_from_eq row22007Orientation.signs 32 11 0xa2b5b265b690b065a2839043a342b6909460a586b065a684a283904385328432827143219460427686759043853281328271946074608132827140514321547681328271746065206072753281328271745173217120 box22007_4_gram17_run0_eq (box22007_4_gram17_run32_eq)

private def box22007_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_4_gram17_run32 0 0 1 2 (71882127439006) false).map Grid.toRows)
private def box22007_4_gram17_left : Option (Grid 12) := box22007_4_gram17_leftRows.map Grid.ofRows
private theorem box22007_4_gram17_left_eq : splitChild? row22007Orientation.signs box22007_4_gram17_run32 0 0 1 2 (71882127439006) false = box22007_4_gram17_left := by decide +kernel

private def box22007_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_4_gram17_run32 0 0 1 2 (71882127439006) true).map Grid.toRows)
private def box22007_4_gram17_right : Option (Grid 12) := box22007_4_gram17_rightRows.map Grid.ofRows
private theorem box22007_4_gram17_right_eq : splitChild? row22007Orientation.signs box22007_4_gram17_run32 0 0 1 2 (71882127439006) true = box22007_4_gram17_right := by decide +kernel

private def box22007_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram17_left.bind (run row22007Orientation.signs 18 0xa253a243a382a342827143214276a253a243a38281328271745154215321432171203210))).map Grid.toRows)
private def box22007_4_gram18_run0 : Option (Grid 12) := box22007_4_gram18_run0Rows.map Grid.ofRows
private theorem box22007_4_gram18_run0_eq : (box22007_4_gram17_left.bind (run row22007Orientation.signs 18 0xa253a243a382a342827143214276a253a243a38281328271745154215321432171203210)) = box22007_4_gram18_run0 := by decide +kernel

private theorem box22007_4_gram18_run : box22007_4_gram17_left.bind (run row22007Orientation.signs 18 0xa253a243a382a342827143214276a253a243a38281328271745154215321432171203210) = box22007_4_gram18_run0 :=
  box22007_4_gram18_run0_eq

def box22007_4_gram18 : Tree 12 := .close 18 0xa253a243a382a342827143214276a253a243a38281328271745154215321432171203210
private theorem box22007_4_gram18_checked : box22007_4_gram18.checkToFrom row22007Orientation.signs (fun _ => false) box22007_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box22007_4_gram18_run (by decide +kernel)

private def box22007_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram17_right.bind (run row22007Orientation.signs 19 0x824384a282a442a3a253a3828271a284a253a243a382a3428432813282715321432171203210))).map Grid.toRows)
private def box22007_4_gram19_run0 : Option (Grid 12) := box22007_4_gram19_run0Rows.map Grid.ofRows
private theorem box22007_4_gram19_run0_eq : (box22007_4_gram17_right.bind (run row22007Orientation.signs 19 0x824384a282a442a3a253a3828271a284a253a243a382a3428432813282715321432171203210)) = box22007_4_gram19_run0 := by decide +kernel

private theorem box22007_4_gram19_run : box22007_4_gram17_right.bind (run row22007Orientation.signs 19 0x824384a282a442a3a253a3828271a284a253a243a382a3428432813282715321432171203210) = box22007_4_gram19_run0 :=
  box22007_4_gram19_run0_eq

def box22007_4_gram19 : Tree 12 := .close 19 0x824384a282a442a3a253a3828271a284a253a243a382a3428432813282715321432171203210
private theorem box22007_4_gram19_checked : box22007_4_gram19.checkToFrom row22007Orientation.signs (fun _ => false) box22007_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box22007_4_gram19_run (by decide +kernel)

def box22007_4_gram17 : Tree 12 := .split 43 0xa2b5b265b690b065a2839043a342b6909460a586b065a684a283904385328432827143219460427686759043853281328271946074608132827140514321547681328271746065206072753281328271745173217120 1 2 (71882127439006) box22007_4_gram18 box22007_4_gram19
private theorem box22007_4_gram17_checked : box22007_4_gram17.checkToFrom row22007Orientation.signs (fun _ => false) box22007_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box22007_4_gram17_run box22007_4_gram17_left_eq box22007_4_gram17_right_eq box22007_4_gram18_checked box22007_4_gram19_checked

def box22007_4_gram13 : Tree 12 := .split 3 0x532150213210 0 7 (192234628136437) box22007_4_gram14 box22007_4_gram17
private theorem box22007_4_gram13_checked : box22007_4_gram13.checkToFrom row22007Orientation.signs (fun _ => false) box22007_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box22007_4_gram13_run box22007_4_gram13_left_eq box22007_4_gram13_right_eq box22007_4_gram14_checked box22007_4_gram17_checked

def box22007_4_gram11 : Tree 12 := .split 3 0x867282717120 1 2 (64098581704189) box22007_4_gram12 box22007_4_gram13
private theorem box22007_4_gram11_checked : box22007_4_gram11.checkToFrom row22007Orientation.signs (fun _ => false) box22007_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box22007_4_gram11_run box22007_4_gram11_left_eq box22007_4_gram11_right_eq box22007_4_gram12_checked box22007_4_gram13_checked

def box22007_4_gram5 : Tree 12 := .split 11 0x50212153532143213210215365435432325153214321 0 7 (178834193599698) box22007_4_gram6 box22007_4_gram11
theorem box22007_4_gram5_checked : box22007_4_gram5.checkToFrom row22007Orientation.signs (fun _ => false) box22007_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box22007_4_gram5_run box22007_4_gram5_left_eq box22007_4_gram5_right_eq box22007_4_gram6_checked box22007_4_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
