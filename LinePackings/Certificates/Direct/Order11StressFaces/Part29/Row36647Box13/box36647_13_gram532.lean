module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

/-! # Gram checks for row 36647 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_13_gram532_run : box36647_13_gram504_right.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram504_right :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram504_right

private def box36647_13_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram504_right 0 0 5 6 (125969007956762) false).map Grid.toRows)
private def box36647_13_gram532_left : Option (Grid 11) := box36647_13_gram532_leftRows.map Grid.ofRows
private theorem box36647_13_gram532_left_eq : splitChild? row36647Orientation.signs box36647_13_gram504_right 0 0 5 6 (125969007956762) false = box36647_13_gram532_left := by decide +kernel

private def box36647_13_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram504_right 0 0 5 6 (125969007956762) true).map Grid.toRows)
private def box36647_13_gram532_right : Option (Grid 11) := box36647_13_gram532_rightRows.map Grid.ofRows
private theorem box36647_13_gram532_right_eq : splitChild? row36647Orientation.signs box36647_13_gram504_right 0 0 5 6 (125969007956762) true = box36647_13_gram532_right := by decide +kernel

private def box36647_13_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram532_left.bind (run row36647Orientation.signs 4 0x42a69276a2659564))).map Grid.toRows)
private def box36647_13_gram533_run0 : Option (Grid 11) := box36647_13_gram533_run0Rows.map Grid.ofRows
private theorem box36647_13_gram533_run0_eq : (box36647_13_gram532_left.bind (run row36647Orientation.signs 4 0x42a69276a2659564)) = box36647_13_gram533_run0 := by decide +kernel

private theorem box36647_13_gram533_run : box36647_13_gram532_left.bind (run row36647Orientation.signs 4 0x42a69276a2659564) = box36647_13_gram533_run0 :=
  box36647_13_gram533_run0_eq

private def box36647_13_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram533_run0 0 0 4 5 (88835589508000) false).map Grid.toRows)
private def box36647_13_gram533_left : Option (Grid 11) := box36647_13_gram533_leftRows.map Grid.ofRows
private theorem box36647_13_gram533_left_eq : splitChild? row36647Orientation.signs box36647_13_gram533_run0 0 0 4 5 (88835589508000) false = box36647_13_gram533_left := by decide +kernel

private def box36647_13_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram533_run0 0 0 4 5 (88835589508000) true).map Grid.toRows)
private def box36647_13_gram533_right : Option (Grid 11) := box36647_13_gram533_rightRows.map Grid.ofRows
private theorem box36647_13_gram533_right_eq : splitChild? row36647Orientation.signs box36647_13_gram533_run0 0 0 4 5 (88835589508000) true = box36647_13_gram533_right := by decide +kernel

private def box36647_13_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram533_left.bind (run row36647Orientation.signs 8 0x6542425142a621a6a46561949154a452425121a64265619495649154))).map Grid.toRows)
private def box36647_13_gram534_run0 : Option (Grid 11) := box36647_13_gram534_run0Rows.map Grid.ofRows
private theorem box36647_13_gram534_run0_eq : (box36647_13_gram533_left.bind (run row36647Orientation.signs 8 0x6542425142a621a6a46561949154a452425121a64265619495649154)) = box36647_13_gram534_run0 := by decide +kernel

private def box36647_13_gram534_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram534_run0.bind (run row36647Orientation.signs 6 0x6542425142a621a6a4656194))).map Grid.toRows)
private def box36647_13_gram534_run8 : Option (Grid 11) := box36647_13_gram534_run8Rows.map Grid.ofRows
private theorem box36647_13_gram534_run8_eq : (box36647_13_gram534_run0.bind (run row36647Orientation.signs 6 0x6542425142a621a6a4656194)) = box36647_13_gram534_run8 := by decide +kernel

private theorem box36647_13_gram534_run : box36647_13_gram533_left.bind (run row36647Orientation.signs 14 0x6542425142a621a6a46561949154a452425121a64265619495649154) = box36647_13_gram534_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x6542425142a621a6a46561949154a452425121a64265619495649154 box36647_13_gram534_run0_eq (box36647_13_gram534_run8_eq)

def box36647_13_gram534 : Tree 11 := .close 14 0x6542425142a621a6a46561949154a452425121a64265619495649154
private theorem box36647_13_gram534_checked : box36647_13_gram534.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram533_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram534_run (by decide +kernel)

private def box36647_13_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram533_right.bind (run row36647Orientation.signs 8 0x51646154645261526542429692a42154a462a45242a6a465a492a96142512154615292a1425121a9a961615221a66194a9649154a4659564))).map Grid.toRows)
private def box36647_13_gram535_run0 : Option (Grid 11) := box36647_13_gram535_run0Rows.map Grid.ofRows
private theorem box36647_13_gram535_run0_eq : (box36647_13_gram533_right.bind (run row36647Orientation.signs 8 0x51646154645261526542429692a42154a462a45242a6a465a492a96142512154615292a1425121a9a961615221a66194a9649154a4659564)) = box36647_13_gram535_run0 := by decide +kernel

private def box36647_13_gram535_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram535_run0.bind (run row36647Orientation.signs 8 0x51646154645261526542429692a42154a462a45242a6a465a492a96142512154615292a1425121a9))).map Grid.toRows)
private def box36647_13_gram535_run8 : Option (Grid 11) := box36647_13_gram535_run8Rows.map Grid.ofRows
private theorem box36647_13_gram535_run8_eq : (box36647_13_gram535_run0.bind (run row36647Orientation.signs 8 0x51646154645261526542429692a42154a462a45242a6a465a492a96142512154615292a1425121a9)) = box36647_13_gram535_run8 := by decide +kernel

private def box36647_13_gram535_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram535_run8.bind (run row36647Orientation.signs 8 0x51646154645261526542429692a42154a462a45242a6a465))).map Grid.toRows)
private def box36647_13_gram535_run16 : Option (Grid 11) := box36647_13_gram535_run16Rows.map Grid.ofRows
private theorem box36647_13_gram535_run16_eq : (box36647_13_gram535_run8.bind (run row36647Orientation.signs 8 0x51646154645261526542429692a42154a462a45242a6a465)) = box36647_13_gram535_run16 := by decide +kernel

private def box36647_13_gram535_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram535_run16.bind (run row36647Orientation.signs 4 0x5164615464526152))).map Grid.toRows)
private def box36647_13_gram535_run24 : Option (Grid 11) := box36647_13_gram535_run24Rows.map Grid.ofRows
private theorem box36647_13_gram535_run24_eq : (box36647_13_gram535_run16.bind (run row36647Orientation.signs 4 0x5164615464526152)) = box36647_13_gram535_run24 := by decide +kernel

private theorem box36647_13_gram535_run : box36647_13_gram533_right.bind (run row36647Orientation.signs 28 0x51646154645261526542429692a42154a462a45242a6a465a492a96142512154615292a1425121a9a961615221a66194a9649154a4659564) = box36647_13_gram535_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x51646154645261526542429692a42154a462a45242a6a465a492a96142512154615292a1425121a9a961615221a66194a9649154a4659564 box36647_13_gram535_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x51646154645261526542429692a42154a462a45242a6a465a492a96142512154615292a1425121a9 box36647_13_gram535_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x51646154645261526542429692a42154a462a45242a6a465 box36647_13_gram535_run16_eq (box36647_13_gram535_run24_eq)))

def box36647_13_gram535 : Tree 11 := .close 28 0x51646154645261526542429692a42154a462a45242a6a465a492a96142512154615292a1425121a9a961615221a66194a9649154a4659564
private theorem box36647_13_gram535_checked : box36647_13_gram535.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram533_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram535_run (by decide +kernel)

def box36647_13_gram533 : Tree 11 := .split 4 0x42a69276a2659564 4 5 (88835589508000) box36647_13_gram534 box36647_13_gram535
private theorem box36647_13_gram533_checked : box36647_13_gram533.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram532_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram533_run box36647_13_gram533_left_eq box36647_13_gram533_right_eq box36647_13_gram534_checked box36647_13_gram535_checked

private def box36647_13_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram532_right.bind (run row36647Orientation.signs 5 0x6152927621a5a2659564))).map Grid.toRows)
private def box36647_13_gram536_run0 : Option (Grid 11) := box36647_13_gram536_run0Rows.map Grid.ofRows
private theorem box36647_13_gram536_run0_eq : (box36647_13_gram532_right.bind (run row36647Orientation.signs 5 0x6152927621a5a2659564)) = box36647_13_gram536_run0 := by decide +kernel

private theorem box36647_13_gram536_run : box36647_13_gram532_right.bind (run row36647Orientation.signs 5 0x6152927621a5a2659564) = box36647_13_gram536_run0 :=
  box36647_13_gram536_run0_eq

private def box36647_13_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram536_run0 0 0 4 5 (88835589508000) false).map Grid.toRows)
private def box36647_13_gram536_left : Option (Grid 11) := box36647_13_gram536_leftRows.map Grid.ofRows
private theorem box36647_13_gram536_left_eq : splitChild? row36647Orientation.signs box36647_13_gram536_run0 0 0 4 5 (88835589508000) false = box36647_13_gram536_left := by decide +kernel

private def box36647_13_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram536_run0 0 0 4 5 (88835589508000) true).map Grid.toRows)
private def box36647_13_gram536_right : Option (Grid 11) := box36647_13_gram536_rightRows.map Grid.ofRows
private theorem box36647_13_gram536_right_eq : splitChild? row36647Orientation.signs box36647_13_gram536_run0 0 0 4 5 (88835589508000) true = box36647_13_gram536_right := by decide +kernel

private def box36647_13_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram536_left.bind (run row36647Orientation.signs 8 0x96429264645292a1a96142969154615292a1a9619561915421549561429691549562615292a1a96161949154215461529542425121a9429692a1a9616194a9649154a4659564))).map Grid.toRows)
private def box36647_13_gram537_run0 : Option (Grid 11) := box36647_13_gram537_run0Rows.map Grid.ofRows
private theorem box36647_13_gram537_run0_eq : (box36647_13_gram536_left.bind (run row36647Orientation.signs 8 0x96429264645292a1a96142969154615292a1a9619561915421549561429691549562615292a1a96161949154215461529542425121a9429692a1a9616194a9649154a4659564)) = box36647_13_gram537_run0 := by decide +kernel

private def box36647_13_gram537_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram537_run0.bind (run row36647Orientation.signs 8 0x96429264645292a1a96142969154615292a1a9619561915421549561429691549562615292a1a96161949154215461529542425121a9))).map Grid.toRows)
private def box36647_13_gram537_run8 : Option (Grid 11) := box36647_13_gram537_run8Rows.map Grid.ofRows
private theorem box36647_13_gram537_run8_eq : (box36647_13_gram537_run0.bind (run row36647Orientation.signs 8 0x96429264645292a1a96142969154615292a1a9619561915421549561429691549562615292a1a96161949154215461529542425121a9)) = box36647_13_gram537_run8 := by decide +kernel

private def box36647_13_gram537_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram537_run8.bind (run row36647Orientation.signs 8 0x96429264645292a1a96142969154615292a1a9619561915421549561429691549562615292a1))).map Grid.toRows)
private def box36647_13_gram537_run16 : Option (Grid 11) := box36647_13_gram537_run16Rows.map Grid.ofRows
private theorem box36647_13_gram537_run16_eq : (box36647_13_gram537_run8.bind (run row36647Orientation.signs 8 0x96429264645292a1a96142969154615292a1a9619561915421549561429691549562615292a1)) = box36647_13_gram537_run16 := by decide +kernel

private def box36647_13_gram537_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram537_run16.bind (run row36647Orientation.signs 8 0x96429264645292a1a96142969154615292a1a9619561))).map Grid.toRows)
private def box36647_13_gram537_run24 : Option (Grid 11) := box36647_13_gram537_run24Rows.map Grid.ofRows
private theorem box36647_13_gram537_run24_eq : (box36647_13_gram537_run16.bind (run row36647Orientation.signs 8 0x96429264645292a1a96142969154615292a1a9619561)) = box36647_13_gram537_run24 := by decide +kernel

private def box36647_13_gram537_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram537_run24.bind (run row36647Orientation.signs 3 0x964292646452))).map Grid.toRows)
private def box36647_13_gram537_run32 : Option (Grid 11) := box36647_13_gram537_run32Rows.map Grid.ofRows
private theorem box36647_13_gram537_run32_eq : (box36647_13_gram537_run24.bind (run row36647Orientation.signs 3 0x964292646452)) = box36647_13_gram537_run32 := by decide +kernel

private theorem box36647_13_gram537_run : box36647_13_gram536_left.bind (run row36647Orientation.signs 35 0x96429264645292a1a96142969154615292a1a9619561915421549561429691549562615292a1a96161949154215461529542425121a9429692a1a9616194a9649154a4659564) = box36647_13_gram537_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x96429264645292a1a96142969154615292a1a9619561915421549561429691549562615292a1a96161949154215461529542425121a9429692a1a9616194a9649154a4659564 box36647_13_gram537_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x96429264645292a1a96142969154615292a1a9619561915421549561429691549562615292a1a96161949154215461529542425121a9 box36647_13_gram537_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x96429264645292a1a96142969154615292a1a9619561915421549561429691549562615292a1 box36647_13_gram537_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x96429264645292a1a96142969154615292a1a9619561 box36647_13_gram537_run24_eq (box36647_13_gram537_run32_eq))))

def box36647_13_gram537 : Tree 11 := .close 35 0x96429264645292a1a96142969154615292a1a9619561915421549561429691549562615292a1a96161949154215461529542425121a9429692a1a9616194a9649154a4659564
private theorem box36647_13_gram537_checked : box36647_13_gram537.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram536_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram537_run (by decide +kernel)

private def box36647_13_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram536_right.bind (run row36647Orientation.signs 8 0x5142425154214296927676949264215474514296716592a4a492a452615242514296215492a1a961425121a9429661949154615292a121a9a96495649154a451))).map Grid.toRows)
private def box36647_13_gram538_run0 : Option (Grid 11) := box36647_13_gram538_run0Rows.map Grid.ofRows
private theorem box36647_13_gram538_run0_eq : (box36647_13_gram536_right.bind (run row36647Orientation.signs 8 0x5142425154214296927676949264215474514296716592a4a492a452615242514296215492a1a961425121a9429661949154615292a121a9a96495649154a451)) = box36647_13_gram538_run0 := by decide +kernel

private def box36647_13_gram538_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram538_run0.bind (run row36647Orientation.signs 8 0x5142425154214296927676949264215474514296716592a4a492a452615242514296215492a1a961425121a942966194))).map Grid.toRows)
private def box36647_13_gram538_run8 : Option (Grid 11) := box36647_13_gram538_run8Rows.map Grid.ofRows
private theorem box36647_13_gram538_run8_eq : (box36647_13_gram538_run0.bind (run row36647Orientation.signs 8 0x5142425154214296927676949264215474514296716592a4a492a452615242514296215492a1a961425121a942966194)) = box36647_13_gram538_run8 := by decide +kernel

private def box36647_13_gram538_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram538_run8.bind (run row36647Orientation.signs 8 0x5142425154214296927676949264215474514296716592a4a492a45261524251))).map Grid.toRows)
private def box36647_13_gram538_run16 : Option (Grid 11) := box36647_13_gram538_run16Rows.map Grid.ofRows
private theorem box36647_13_gram538_run16_eq : (box36647_13_gram538_run8.bind (run row36647Orientation.signs 8 0x5142425154214296927676949264215474514296716592a4a492a45261524251)) = box36647_13_gram538_run16 := by decide +kernel

private def box36647_13_gram538_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram538_run16.bind (run row36647Orientation.signs 8 0x51424251542142969276769492642154))).map Grid.toRows)
private def box36647_13_gram538_run24 : Option (Grid 11) := box36647_13_gram538_run24Rows.map Grid.ofRows
private theorem box36647_13_gram538_run24_eq : (box36647_13_gram538_run16.bind (run row36647Orientation.signs 8 0x51424251542142969276769492642154)) = box36647_13_gram538_run24 := by decide +kernel

private theorem box36647_13_gram538_run : box36647_13_gram536_right.bind (run row36647Orientation.signs 32 0x5142425154214296927676949264215474514296716592a4a492a452615242514296215492a1a961425121a9429661949154615292a121a9a96495649154a451) = box36647_13_gram538_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x5142425154214296927676949264215474514296716592a4a492a452615242514296215492a1a961425121a9429661949154615292a121a9a96495649154a451 box36647_13_gram538_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x5142425154214296927676949264215474514296716592a4a492a452615242514296215492a1a961425121a942966194 box36647_13_gram538_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x5142425154214296927676949264215474514296716592a4a492a45261524251 box36647_13_gram538_run16_eq (box36647_13_gram538_run24_eq)))

def box36647_13_gram538 : Tree 11 := .close 32 0x5142425154214296927676949264215474514296716592a4a492a452615242514296215492a1a961425121a9429661949154615292a121a9a96495649154a451
private theorem box36647_13_gram538_checked : box36647_13_gram538.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram536_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram538_run (by decide +kernel)

def box36647_13_gram536 : Tree 11 := .split 5 0x6152927621a5a2659564 4 5 (88835589508000) box36647_13_gram537 box36647_13_gram538
private theorem box36647_13_gram536_checked : box36647_13_gram536.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram532_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram536_run box36647_13_gram536_left_eq box36647_13_gram536_right_eq box36647_13_gram537_checked box36647_13_gram538_checked

def box36647_13_gram532 : Tree 11 := .split 0 0x0 5 6 (125969007956762) box36647_13_gram533 box36647_13_gram536
theorem box36647_13_gram532_checked : box36647_13_gram532.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram504_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram532_run box36647_13_gram532_left_eq box36647_13_gram532_right_eq box36647_13_gram533_checked box36647_13_gram536_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
