module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

/-! # Gram checks for row 36647 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_5_gram254_run : box36647_5_gram232_right.bind (run row36647Orientation.signs 0 0x0) = box36647_5_gram232_right :=
  run_from_zero row36647Orientation.signs 0 box36647_5_gram232_right

private def box36647_5_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram232_right 0 0 4 6 (-171261116067001) false).map Grid.toRows)
private def box36647_5_gram254_left : Option (Grid 11) := box36647_5_gram254_leftRows.map Grid.ofRows
private theorem box36647_5_gram254_left_eq : splitChild? row36647Orientation.signs box36647_5_gram232_right 0 0 4 6 (-171261116067001) false = box36647_5_gram254_left := by decide +kernel

private def box36647_5_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram232_right 0 0 4 6 (-171261116067001) true).map Grid.toRows)
private def box36647_5_gram254_right : Option (Grid 11) := box36647_5_gram254_rightRows.map Grid.ofRows
private theorem box36647_5_gram254_right_eq : splitChild? row36647Orientation.signs box36647_5_gram232_right 0 0 4 6 (-171261116067001) true = box36647_5_gram254_right := by decide +kernel

private def box36647_5_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram254_left.bind (run row36647Orientation.signs 3 0x9864a4968694))).map Grid.toRows)
private def box36647_5_gram255_run0 : Option (Grid 11) := box36647_5_gram255_run0Rows.map Grid.ofRows
private theorem box36647_5_gram255_run0_eq : (box36647_5_gram254_left.bind (run row36647Orientation.signs 3 0x9864a4968694)) = box36647_5_gram255_run0 := by decide +kernel

private theorem box36647_5_gram255_run : box36647_5_gram254_left.bind (run row36647Orientation.signs 3 0x9864a4968694) = box36647_5_gram255_run0 :=
  box36647_5_gram255_run0_eq

private def box36647_5_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram255_run0 0 0 5 6 (120189499548353) false).map Grid.toRows)
private def box36647_5_gram255_left : Option (Grid 11) := box36647_5_gram255_leftRows.map Grid.ofRows
private theorem box36647_5_gram255_left_eq : splitChild? row36647Orientation.signs box36647_5_gram255_run0 0 0 5 6 (120189499548353) false = box36647_5_gram255_left := by decide +kernel

private def box36647_5_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram255_run0 0 0 5 6 (120189499548353) true).map Grid.toRows)
private def box36647_5_gram255_right : Option (Grid 11) := box36647_5_gram255_rightRows.map Grid.ofRows
private theorem box36647_5_gram255_right_eq : splitChild? row36647Orientation.signs box36647_5_gram255_run0 0 0 5 6 (120189499548353) true = box36647_5_gram255_right := by decide +kernel

private def box36647_5_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram255_left.bind (run row36647Orientation.signs 2 0x42a6a265))).map Grid.toRows)
private def box36647_5_gram256_run0 : Option (Grid 11) := box36647_5_gram256_run0Rows.map Grid.ofRows
private theorem box36647_5_gram256_run0_eq : (box36647_5_gram255_left.bind (run row36647Orientation.signs 2 0x42a6a265)) = box36647_5_gram256_run0 := by decide +kernel

private theorem box36647_5_gram256_run : box36647_5_gram255_left.bind (run row36647Orientation.signs 2 0x42a6a265) = box36647_5_gram256_run0 :=
  box36647_5_gram256_run0_eq

private def box36647_5_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram256_run0 0 0 4 5 (81885787159368) false).map Grid.toRows)
private def box36647_5_gram256_left : Option (Grid 11) := box36647_5_gram256_leftRows.map Grid.ofRows
private theorem box36647_5_gram256_left_eq : splitChild? row36647Orientation.signs box36647_5_gram256_run0 0 0 4 5 (81885787159368) false = box36647_5_gram256_left := by decide +kernel

private def box36647_5_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram256_run0 0 0 4 5 (81885787159368) true).map Grid.toRows)
private def box36647_5_gram256_right : Option (Grid 11) := box36647_5_gram256_rightRows.map Grid.ofRows
private theorem box36647_5_gram256_right_eq : splitChild? row36647Orientation.signs box36647_5_gram256_run0 0 0 4 5 (81885787159368) true = box36647_5_gram256_right := by decide +kernel

private def box36647_5_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram256_left.bind (run row36647Orientation.signs 8 0x615242512154425121a6619491549564))).map Grid.toRows)
private def box36647_5_gram257_run0 : Option (Grid 11) := box36647_5_gram257_run0Rows.map Grid.ofRows
private theorem box36647_5_gram257_run0_eq : (box36647_5_gram256_left.bind (run row36647Orientation.signs 8 0x615242512154425121a6619491549564)) = box36647_5_gram257_run0 := by decide +kernel

private theorem box36647_5_gram257_run : box36647_5_gram256_left.bind (run row36647Orientation.signs 8 0x615242512154425121a6619491549564) = box36647_5_gram257_run0 :=
  box36647_5_gram257_run0_eq

private def box36647_5_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram257_run0 0 0 4 6 (-184029020196663) false).map Grid.toRows)
private def box36647_5_gram257_left : Option (Grid 11) := box36647_5_gram257_leftRows.map Grid.ofRows
private theorem box36647_5_gram257_left_eq : splitChild? row36647Orientation.signs box36647_5_gram257_run0 0 0 4 6 (-184029020196663) false = box36647_5_gram257_left := by decide +kernel

private def box36647_5_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram257_run0 0 0 4 6 (-184029020196663) true).map Grid.toRows)
private def box36647_5_gram257_right : Option (Grid 11) := box36647_5_gram257_rightRows.map Grid.ofRows
private theorem box36647_5_gram257_right_eq : splitChild? row36647Orientation.signs box36647_5_gram257_run0 0 0 4 6 (-184029020196663) true = box36647_5_gram257_right := by decide +kernel

private def box36647_5_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram257_left.bind (run row36647Orientation.signs 8 0x3210a961405150213120a165825461542154a0525042502142a6a465619498649154a49686949564))).map Grid.toRows)
private def box36647_5_gram258_run0 : Option (Grid 11) := box36647_5_gram258_run0Rows.map Grid.ofRows
private theorem box36647_5_gram258_run0_eq : (box36647_5_gram257_left.bind (run row36647Orientation.signs 8 0x3210a961405150213120a165825461542154a0525042502142a6a465619498649154a49686949564)) = box36647_5_gram258_run0 := by decide +kernel

private def box36647_5_gram258_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram258_run0.bind (run row36647Orientation.signs 8 0x3210a961405150213120a165825461542154a05250425021))).map Grid.toRows)
private def box36647_5_gram258_run8 : Option (Grid 11) := box36647_5_gram258_run8Rows.map Grid.ofRows
private theorem box36647_5_gram258_run8_eq : (box36647_5_gram258_run0.bind (run row36647Orientation.signs 8 0x3210a961405150213120a165825461542154a05250425021)) = box36647_5_gram258_run8 := by decide +kernel

private def box36647_5_gram258_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram258_run8.bind (run row36647Orientation.signs 4 0x3210a96140515021))).map Grid.toRows)
private def box36647_5_gram258_run16 : Option (Grid 11) := box36647_5_gram258_run16Rows.map Grid.ofRows
private theorem box36647_5_gram258_run16_eq : (box36647_5_gram258_run8.bind (run row36647Orientation.signs 4 0x3210a96140515021)) = box36647_5_gram258_run16 := by decide +kernel

private theorem box36647_5_gram258_run : box36647_5_gram257_left.bind (run row36647Orientation.signs 20 0x3210a961405150213120a165825461542154a0525042502142a6a465619498649154a49686949564) = box36647_5_gram258_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x3210a961405150213120a165825461542154a0525042502142a6a465619498649154a49686949564 box36647_5_gram258_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x3210a961405150213120a165825461542154a05250425021 box36647_5_gram258_run8_eq (box36647_5_gram258_run16_eq))

private def box36647_5_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram258_run16 0 0 5 6 (107421595418691) false).map Grid.toRows)
private def box36647_5_gram258_left : Option (Grid 11) := box36647_5_gram258_leftRows.map Grid.ofRows
private theorem box36647_5_gram258_left_eq : splitChild? row36647Orientation.signs box36647_5_gram258_run16 0 0 5 6 (107421595418691) false = box36647_5_gram258_left := by decide +kernel

private def box36647_5_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram258_run16 0 0 5 6 (107421595418691) true).map Grid.toRows)
private def box36647_5_gram258_right : Option (Grid 11) := box36647_5_gram258_rightRows.map Grid.ofRows
private theorem box36647_5_gram258_right_eq : splitChild? row36647Orientation.signs box36647_5_gram258_run16 0 0 5 6 (107421595418691) true = box36647_5_gram258_right := by decide +kernel

private def box36647_5_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram258_left.bind (run row36647Orientation.signs 8 0x742040a842a672a5a7957495a765a465806586a495647083a462a4526452605287426542a79176914081a9615461a06176518041a021502181a985a682a642a621a674957195a465a265a165956461546152))).map Grid.toRows)
private def box36647_5_gram259_run0 : Option (Grid 11) := box36647_5_gram259_run0Rows.map Grid.ofRows
private theorem box36647_5_gram259_run0_eq : (box36647_5_gram258_left.bind (run row36647Orientation.signs 8 0x742040a842a672a5a7957495a765a465806586a495647083a462a4526452605287426542a79176914081a9615461a06176518041a021502181a985a682a642a621a674957195a465a265a165956461546152)) = box36647_5_gram259_run0 := by decide +kernel

private def box36647_5_gram259_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram259_run0.bind (run row36647Orientation.signs 8 0x742040a842a672a5a7957495a765a465806586a495647083a462a4526452605287426542a79176914081a9615461a06176518041a021502181a985a682a642a621a6))).map Grid.toRows)
private def box36647_5_gram259_run8 : Option (Grid 11) := box36647_5_gram259_run8Rows.map Grid.ofRows
private theorem box36647_5_gram259_run8_eq : (box36647_5_gram259_run0.bind (run row36647Orientation.signs 8 0x742040a842a672a5a7957495a765a465806586a495647083a462a4526452605287426542a79176914081a9615461a06176518041a021502181a985a682a642a621a6)) = box36647_5_gram259_run8 := by decide +kernel

private def box36647_5_gram259_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram259_run8.bind (run row36647Orientation.signs 8 0x742040a842a672a5a7957495a765a465806586a495647083a462a4526452605287426542a79176914081a9615461a0617651))).map Grid.toRows)
private def box36647_5_gram259_run16 : Option (Grid 11) := box36647_5_gram259_run16Rows.map Grid.ofRows
private theorem box36647_5_gram259_run16_eq : (box36647_5_gram259_run8.bind (run row36647Orientation.signs 8 0x742040a842a672a5a7957495a765a465806586a495647083a462a4526452605287426542a79176914081a9615461a0617651)) = box36647_5_gram259_run16 := by decide +kernel

private def box36647_5_gram259_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram259_run16.bind (run row36647Orientation.signs 8 0x742040a842a672a5a7957495a765a465806586a495647083a462a452645260528742))).map Grid.toRows)
private def box36647_5_gram259_run24 : Option (Grid 11) := box36647_5_gram259_run24Rows.map Grid.ofRows
private theorem box36647_5_gram259_run24_eq : (box36647_5_gram259_run16.bind (run row36647Orientation.signs 8 0x742040a842a672a5a7957495a765a465806586a495647083a462a452645260528742)) = box36647_5_gram259_run24 := by decide +kernel

private def box36647_5_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram259_run24.bind (run row36647Orientation.signs 8 0x742040a842a672a5a7957495a765a4658065))).map Grid.toRows)
private def box36647_5_gram259_run32 : Option (Grid 11) := box36647_5_gram259_run32Rows.map Grid.ofRows
private theorem box36647_5_gram259_run32_eq : (box36647_5_gram259_run24.bind (run row36647Orientation.signs 8 0x742040a842a672a5a7957495a765a4658065)) = box36647_5_gram259_run32 := by decide +kernel

private def box36647_5_gram259_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram259_run32.bind (run row36647Orientation.signs 1 0x7420))).map Grid.toRows)
private def box36647_5_gram259_run40 : Option (Grid 11) := box36647_5_gram259_run40Rows.map Grid.ofRows
private theorem box36647_5_gram259_run40_eq : (box36647_5_gram259_run32.bind (run row36647Orientation.signs 1 0x7420)) = box36647_5_gram259_run40 := by decide +kernel

private theorem box36647_5_gram259_run : box36647_5_gram258_left.bind (run row36647Orientation.signs 41 0x742040a842a672a5a7957495a765a465806586a495647083a462a4526452605287426542a79176914081a9615461a06176518041a021502181a985a682a642a621a674957195a465a265a165956461546152) = box36647_5_gram259_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x742040a842a672a5a7957495a765a465806586a495647083a462a4526452605287426542a79176914081a9615461a06176518041a021502181a985a682a642a621a674957195a465a265a165956461546152 box36647_5_gram259_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x742040a842a672a5a7957495a765a465806586a495647083a462a4526452605287426542a79176914081a9615461a06176518041a021502181a985a682a642a621a6 box36647_5_gram259_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x742040a842a672a5a7957495a765a465806586a495647083a462a4526452605287426542a79176914081a9615461a0617651 box36647_5_gram259_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x742040a842a672a5a7957495a765a465806586a495647083a462a452645260528742 box36647_5_gram259_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x742040a842a672a5a7957495a765a4658065 box36647_5_gram259_run32_eq (box36647_5_gram259_run40_eq)))))

def box36647_5_gram259 : Tree 11 := .close 41 0x742040a842a672a5a7957495a765a465806586a495647083a462a4526452605287426542a79176914081a9615461a06176518041a021502181a985a682a642a621a674957195a465a265a165956461546152
private theorem box36647_5_gram259_checked : box36647_5_gram259.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram258_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram259_run (by decide +kernel)

private def box36647_5_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram258_right.bind (run row36647Orientation.signs 8 0xa120a083a3428041321081a943a83184a392a45293a192a1a961a02181a942a69276a465a265a165216591546154615295617651))).map Grid.toRows)
private def box36647_5_gram260_run0 : Option (Grid 11) := box36647_5_gram260_run0Rows.map Grid.ofRows
private theorem box36647_5_gram260_run0_eq : (box36647_5_gram258_right.bind (run row36647Orientation.signs 8 0xa120a083a3428041321081a943a83184a392a45293a192a1a961a02181a942a69276a465a265a165216591546154615295617651)) = box36647_5_gram260_run0 := by decide +kernel

private def box36647_5_gram260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram260_run0.bind (run row36647Orientation.signs 8 0xa120a083a3428041321081a943a83184a392a45293a192a1a961a02181a942a69276a465))).map Grid.toRows)
private def box36647_5_gram260_run8 : Option (Grid 11) := box36647_5_gram260_run8Rows.map Grid.ofRows
private theorem box36647_5_gram260_run8_eq : (box36647_5_gram260_run0.bind (run row36647Orientation.signs 8 0xa120a083a3428041321081a943a83184a392a45293a192a1a961a02181a942a69276a465)) = box36647_5_gram260_run8 := by decide +kernel

private def box36647_5_gram260_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram260_run8.bind (run row36647Orientation.signs 8 0xa120a083a3428041321081a943a83184a392a452))).map Grid.toRows)
private def box36647_5_gram260_run16 : Option (Grid 11) := box36647_5_gram260_run16Rows.map Grid.ofRows
private theorem box36647_5_gram260_run16_eq : (box36647_5_gram260_run8.bind (run row36647Orientation.signs 8 0xa120a083a3428041321081a943a83184a392a452)) = box36647_5_gram260_run16 := by decide +kernel

private def box36647_5_gram260_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram260_run16.bind (run row36647Orientation.signs 2 0xa120a083))).map Grid.toRows)
private def box36647_5_gram260_run24 : Option (Grid 11) := box36647_5_gram260_run24Rows.map Grid.ofRows
private theorem box36647_5_gram260_run24_eq : (box36647_5_gram260_run16.bind (run row36647Orientation.signs 2 0xa120a083)) = box36647_5_gram260_run24 := by decide +kernel

private theorem box36647_5_gram260_run : box36647_5_gram258_right.bind (run row36647Orientation.signs 26 0xa120a083a3428041321081a943a83184a392a45293a192a1a961a02181a942a69276a465a265a165216591546154615295617651) = box36647_5_gram260_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0xa120a083a3428041321081a943a83184a392a45293a192a1a961a02181a942a69276a465a265a165216591546154615295617651 box36647_5_gram260_run0_eq (run_from_eq row36647Orientation.signs 8 10 0xa120a083a3428041321081a943a83184a392a45293a192a1a961a02181a942a69276a465 box36647_5_gram260_run8_eq (run_from_eq row36647Orientation.signs 8 2 0xa120a083a3428041321081a943a83184a392a452 box36647_5_gram260_run16_eq (box36647_5_gram260_run24_eq)))

def box36647_5_gram260 : Tree 11 := .close 26 0xa120a083a3428041321081a943a83184a392a45293a192a1a961a02181a942a69276a465a265a165216591546154615295617651
private theorem box36647_5_gram260_checked : box36647_5_gram260.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram258_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram260_run (by decide +kernel)

def box36647_5_gram258 : Tree 11 := .split 20 0x3210a961405150213120a165825461542154a0525042502142a6a465619498649154a49686949564 5 6 (107421595418691) box36647_5_gram259 box36647_5_gram260
private theorem box36647_5_gram258_checked : box36647_5_gram258.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram257_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram258_run box36647_5_gram258_left_eq box36647_5_gram258_right_eq box36647_5_gram259_checked box36647_5_gram260_checked

private def box36647_5_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram257_right.bind (run row36647Orientation.signs 3 0x654242a6a465))).map Grid.toRows)
private def box36647_5_gram261_run0 : Option (Grid 11) := box36647_5_gram261_run0Rows.map Grid.ofRows
private theorem box36647_5_gram261_run0_eq : (box36647_5_gram257_right.bind (run row36647Orientation.signs 3 0x654242a6a465)) = box36647_5_gram261_run0 := by decide +kernel

private theorem box36647_5_gram261_run : box36647_5_gram257_right.bind (run row36647Orientation.signs 3 0x654242a6a465) = box36647_5_gram261_run0 :=
  box36647_5_gram261_run0_eq

def box36647_5_gram261 : Tree 11 := .close 3 0x654242a6a465
private theorem box36647_5_gram261_checked : box36647_5_gram261.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram257_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram261_run (by decide +kernel)

def box36647_5_gram257 : Tree 11 := .split 8 0x615242512154425121a6619491549564 4 6 (-184029020196663) box36647_5_gram258 box36647_5_gram261
private theorem box36647_5_gram257_checked : box36647_5_gram257.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram256_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram257_run box36647_5_gram257_left_eq box36647_5_gram257_right_eq box36647_5_gram258_checked box36647_5_gram261_checked

private def box36647_5_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram256_right.bind (run row36647Orientation.signs 3 0x9154a4659564))).map Grid.toRows)
private def box36647_5_gram262_run0 : Option (Grid 11) := box36647_5_gram262_run0Rows.map Grid.ofRows
private theorem box36647_5_gram262_run0_eq : (box36647_5_gram256_right.bind (run row36647Orientation.signs 3 0x9154a4659564)) = box36647_5_gram262_run0 := by decide +kernel

private theorem box36647_5_gram262_run : box36647_5_gram256_right.bind (run row36647Orientation.signs 3 0x9154a4659564) = box36647_5_gram262_run0 :=
  box36647_5_gram262_run0_eq

private def box36647_5_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram262_run0 0 0 4 6 (-184029020196663) false).map Grid.toRows)
private def box36647_5_gram262_left : Option (Grid 11) := box36647_5_gram262_leftRows.map Grid.ofRows
private theorem box36647_5_gram262_left_eq : splitChild? row36647Orientation.signs box36647_5_gram262_run0 0 0 4 6 (-184029020196663) false = box36647_5_gram262_left := by decide +kernel

private def box36647_5_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram262_run0 0 0 4 6 (-184029020196663) true).map Grid.toRows)
private def box36647_5_gram262_right : Option (Grid 11) := box36647_5_gram262_rightRows.map Grid.ofRows
private theorem box36647_5_gram262_right_eq : splitChild? row36647Orientation.signs box36647_5_gram262_run0 0 0 4 6 (-184029020196663) true = box36647_5_gram262_right := by decide +kernel

private def box36647_5_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram262_left.bind (run row36647Orientation.signs 8 0x86a5618485423120321082a686a5854281a982a6429686a5854292a1a961312082a686a5618482542154615285424251854181a921a9a96498649154715482a642a6a4969276869495647654))).map Grid.toRows)
private def box36647_5_gram263_run0 : Option (Grid 11) := box36647_5_gram263_run0Rows.map Grid.ofRows
private theorem box36647_5_gram263_run0_eq : (box36647_5_gram262_left.bind (run row36647Orientation.signs 8 0x86a5618485423120321082a686a5854281a982a6429686a5854292a1a961312082a686a5618482542154615285424251854181a921a9a96498649154715482a642a6a4969276869495647654)) = box36647_5_gram263_run0 := by decide +kernel

private def box36647_5_gram263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram263_run0.bind (run row36647Orientation.signs 8 0x86a5618485423120321082a686a5854281a982a6429686a5854292a1a961312082a686a5618482542154615285424251854181a921a9a96498649154))).map Grid.toRows)
private def box36647_5_gram263_run8 : Option (Grid 11) := box36647_5_gram263_run8Rows.map Grid.ofRows
private theorem box36647_5_gram263_run8_eq : (box36647_5_gram263_run0.bind (run row36647Orientation.signs 8 0x86a5618485423120321082a686a5854281a982a6429686a5854292a1a961312082a686a5618482542154615285424251854181a921a9a96498649154)) = box36647_5_gram263_run8 := by decide +kernel

private def box36647_5_gram263_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram263_run8.bind (run row36647Orientation.signs 8 0x86a5618485423120321082a686a5854281a982a6429686a5854292a1a961312082a686a56184825421546152))).map Grid.toRows)
private def box36647_5_gram263_run16 : Option (Grid 11) := box36647_5_gram263_run16Rows.map Grid.ofRows
private theorem box36647_5_gram263_run16_eq : (box36647_5_gram263_run8.bind (run row36647Orientation.signs 8 0x86a5618485423120321082a686a5854281a982a6429686a5854292a1a961312082a686a56184825421546152)) = box36647_5_gram263_run16 := by decide +kernel

private def box36647_5_gram263_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram263_run16.bind (run row36647Orientation.signs 8 0x86a5618485423120321082a686a5854281a982a6429686a5854292a1))).map Grid.toRows)
private def box36647_5_gram263_run24 : Option (Grid 11) := box36647_5_gram263_run24Rows.map Grid.ofRows
private theorem box36647_5_gram263_run24_eq : (box36647_5_gram263_run16.bind (run row36647Orientation.signs 8 0x86a5618485423120321082a686a5854281a982a6429686a5854292a1)) = box36647_5_gram263_run24 := by decide +kernel

private def box36647_5_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram263_run24.bind (run row36647Orientation.signs 6 0x86a5618485423120321082a6))).map Grid.toRows)
private def box36647_5_gram263_run32 : Option (Grid 11) := box36647_5_gram263_run32Rows.map Grid.ofRows
private theorem box36647_5_gram263_run32_eq : (box36647_5_gram263_run24.bind (run row36647Orientation.signs 6 0x86a5618485423120321082a6)) = box36647_5_gram263_run32 := by decide +kernel

private theorem box36647_5_gram263_run : box36647_5_gram262_left.bind (run row36647Orientation.signs 38 0x86a5618485423120321082a686a5854281a982a6429686a5854292a1a961312082a686a5618482542154615285424251854181a921a9a96498649154715482a642a6a4969276869495647654) = box36647_5_gram263_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x86a5618485423120321082a686a5854281a982a6429686a5854292a1a961312082a686a5618482542154615285424251854181a921a9a96498649154715482a642a6a4969276869495647654 box36647_5_gram263_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x86a5618485423120321082a686a5854281a982a6429686a5854292a1a961312082a686a5618482542154615285424251854181a921a9a96498649154 box36647_5_gram263_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x86a5618485423120321082a686a5854281a982a6429686a5854292a1a961312082a686a56184825421546152 box36647_5_gram263_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x86a5618485423120321082a686a5854281a982a6429686a5854292a1 box36647_5_gram263_run24_eq (box36647_5_gram263_run32_eq))))

private def box36647_5_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram263_run32 0 0 5 6 (107421595418691) false).map Grid.toRows)
private def box36647_5_gram263_left : Option (Grid 11) := box36647_5_gram263_leftRows.map Grid.ofRows
private theorem box36647_5_gram263_left_eq : splitChild? row36647Orientation.signs box36647_5_gram263_run32 0 0 5 6 (107421595418691) false = box36647_5_gram263_left := by decide +kernel

private def box36647_5_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram263_run32 0 0 5 6 (107421595418691) true).map Grid.toRows)
private def box36647_5_gram263_right : Option (Grid 11) := box36647_5_gram263_rightRows.map Grid.ofRows
private theorem box36647_5_gram263_right_eq : splitChild? row36647Orientation.signs box36647_5_gram263_run32 0 0 5 6 (107421595418691) true = box36647_5_gram263_right := by decide +kernel

private def box36647_5_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram263_left.bind (run row36647Orientation.signs 8 0x321032973197927672a5a7657165915493a1a7917691a9617195a265a165956491649154615495626152))).map Grid.toRows)
private def box36647_5_gram264_run0 : Option (Grid 11) := box36647_5_gram264_run0Rows.map Grid.ofRows
private theorem box36647_5_gram264_run0_eq : (box36647_5_gram263_left.bind (run row36647Orientation.signs 8 0x321032973197927672a5a7657165915493a1a7917691a9617195a265a165956491649154615495626152)) = box36647_5_gram264_run0 := by decide +kernel

private def box36647_5_gram264_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram264_run0.bind (run row36647Orientation.signs 8 0x321032973197927672a5a7657165915493a1a7917691a9617195))).map Grid.toRows)
private def box36647_5_gram264_run8 : Option (Grid 11) := box36647_5_gram264_run8Rows.map Grid.ofRows
private theorem box36647_5_gram264_run8_eq : (box36647_5_gram264_run0.bind (run row36647Orientation.signs 8 0x321032973197927672a5a7657165915493a1a7917691a9617195)) = box36647_5_gram264_run8 := by decide +kernel

private def box36647_5_gram264_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram264_run8.bind (run row36647Orientation.signs 5 0x321032973197927672a5))).map Grid.toRows)
private def box36647_5_gram264_run16 : Option (Grid 11) := box36647_5_gram264_run16Rows.map Grid.ofRows
private theorem box36647_5_gram264_run16_eq : (box36647_5_gram264_run8.bind (run row36647Orientation.signs 5 0x321032973197927672a5)) = box36647_5_gram264_run16 := by decide +kernel

private theorem box36647_5_gram264_run : box36647_5_gram263_left.bind (run row36647Orientation.signs 21 0x321032973197927672a5a7657165915493a1a7917691a9617195a265a165956491649154615495626152) = box36647_5_gram264_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x321032973197927672a5a7657165915493a1a7917691a9617195a265a165956491649154615495626152 box36647_5_gram264_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x321032973197927672a5a7657165915493a1a7917691a9617195 box36647_5_gram264_run8_eq (box36647_5_gram264_run16_eq))

def box36647_5_gram264 : Tree 11 := .close 21 0x321032973197927672a5a7657165915493a1a7917691a9617195a265a165956491649154615495626152
private theorem box36647_5_gram264_checked : box36647_5_gram264.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram263_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram264_run (by decide +kernel)

private def box36647_5_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram263_right.bind (run row36647Orientation.signs 8 0x927676a572a5a785a76576949264749274828732321085a9429672a5749531849864a79243729562874292a1a791a961745181a982a64296927686a5a265a16571656184986491648654765491546152954292a1a961956131203210))).map Grid.toRows)
private def box36647_5_gram265_run0 : Option (Grid 11) := box36647_5_gram265_run0Rows.map Grid.ofRows
private theorem box36647_5_gram265_run0_eq : (box36647_5_gram263_right.bind (run row36647Orientation.signs 8 0x927676a572a5a785a76576949264749274828732321085a9429672a5749531849864a79243729562874292a1a791a961745181a982a64296927686a5a265a16571656184986491648654765491546152954292a1a961956131203210)) = box36647_5_gram265_run0 := by decide +kernel

private def box36647_5_gram265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram265_run0.bind (run row36647Orientation.signs 8 0x927676a572a5a785a76576949264749274828732321085a9429672a5749531849864a79243729562874292a1a791a961745181a982a64296927686a5a265a165716561849864916486547654))).map Grid.toRows)
private def box36647_5_gram265_run8 : Option (Grid 11) := box36647_5_gram265_run8Rows.map Grid.ofRows
private theorem box36647_5_gram265_run8_eq : (box36647_5_gram265_run0.bind (run row36647Orientation.signs 8 0x927676a572a5a785a76576949264749274828732321085a9429672a5749531849864a79243729562874292a1a791a961745181a982a64296927686a5a265a165716561849864916486547654)) = box36647_5_gram265_run8 := by decide +kernel

private def box36647_5_gram265_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram265_run8.bind (run row36647Orientation.signs 8 0x927676a572a5a785a76576949264749274828732321085a9429672a5749531849864a79243729562874292a1a791a961745181a982a64296927686a5))).map Grid.toRows)
private def box36647_5_gram265_run16 : Option (Grid 11) := box36647_5_gram265_run16Rows.map Grid.ofRows
private theorem box36647_5_gram265_run16_eq : (box36647_5_gram265_run8.bind (run row36647Orientation.signs 8 0x927676a572a5a785a76576949264749274828732321085a9429672a5749531849864a79243729562874292a1a791a961745181a982a64296927686a5)) = box36647_5_gram265_run16 := by decide +kernel

private def box36647_5_gram265_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram265_run16.bind (run row36647Orientation.signs 8 0x927676a572a5a785a76576949264749274828732321085a9429672a5749531849864a79243729562874292a1))).map Grid.toRows)
private def box36647_5_gram265_run24 : Option (Grid 11) := box36647_5_gram265_run24Rows.map Grid.ofRows
private theorem box36647_5_gram265_run24_eq : (box36647_5_gram265_run16.bind (run row36647Orientation.signs 8 0x927676a572a5a785a76576949264749274828732321085a9429672a5749531849864a79243729562874292a1)) = box36647_5_gram265_run24 := by decide +kernel

private def box36647_5_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram265_run24.bind (run row36647Orientation.signs 8 0x927676a572a5a785a76576949264749274828732321085a9429672a5))).map Grid.toRows)
private def box36647_5_gram265_run32 : Option (Grid 11) := box36647_5_gram265_run32Rows.map Grid.ofRows
private theorem box36647_5_gram265_run32_eq : (box36647_5_gram265_run24.bind (run row36647Orientation.signs 8 0x927676a572a5a785a76576949264749274828732321085a9429672a5)) = box36647_5_gram265_run32 := by decide +kernel

private def box36647_5_gram265_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram265_run32.bind (run row36647Orientation.signs 6 0x927676a572a5a785a7657694))).map Grid.toRows)
private def box36647_5_gram265_run40 : Option (Grid 11) := box36647_5_gram265_run40Rows.map Grid.ofRows
private theorem box36647_5_gram265_run40_eq : (box36647_5_gram265_run32.bind (run row36647Orientation.signs 6 0x927676a572a5a785a7657694)) = box36647_5_gram265_run40 := by decide +kernel

private theorem box36647_5_gram265_run : box36647_5_gram263_right.bind (run row36647Orientation.signs 46 0x927676a572a5a785a76576949264749274828732321085a9429672a5749531849864a79243729562874292a1a791a961745181a982a64296927686a5a265a16571656184986491648654765491546152954292a1a961956131203210) = box36647_5_gram265_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x927676a572a5a785a76576949264749274828732321085a9429672a5749531849864a79243729562874292a1a791a961745181a982a64296927686a5a265a16571656184986491648654765491546152954292a1a961956131203210 box36647_5_gram265_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x927676a572a5a785a76576949264749274828732321085a9429672a5749531849864a79243729562874292a1a791a961745181a982a64296927686a5a265a165716561849864916486547654 box36647_5_gram265_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x927676a572a5a785a76576949264749274828732321085a9429672a5749531849864a79243729562874292a1a791a961745181a982a64296927686a5 box36647_5_gram265_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x927676a572a5a785a76576949264749274828732321085a9429672a5749531849864a79243729562874292a1 box36647_5_gram265_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x927676a572a5a785a76576949264749274828732321085a9429672a5 box36647_5_gram265_run32_eq (box36647_5_gram265_run40_eq)))))

def box36647_5_gram265 : Tree 11 := .close 46 0x927676a572a5a785a76576949264749274828732321085a9429672a5749531849864a79243729562874292a1a791a961745181a982a64296927686a5a265a16571656184986491648654765491546152954292a1a961956131203210
private theorem box36647_5_gram265_checked : box36647_5_gram265.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram263_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram265_run (by decide +kernel)

def box36647_5_gram263 : Tree 11 := .split 38 0x86a5618485423120321082a686a5854281a982a6429686a5854292a1a961312082a686a5618482542154615285424251854181a921a9a96498649154715482a642a6a4969276869495647654 5 6 (107421595418691) box36647_5_gram264 box36647_5_gram265
private theorem box36647_5_gram263_checked : box36647_5_gram263.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram262_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram263_run box36647_5_gram263_left_eq box36647_5_gram263_right_eq box36647_5_gram264_checked box36647_5_gram265_checked

private def box36647_5_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram262_right.bind (run row36647Orientation.signs 8 0x516461546152654242512154425121a942a6a465a964))).map Grid.toRows)
private def box36647_5_gram266_run0 : Option (Grid 11) := box36647_5_gram266_run0Rows.map Grid.ofRows
private theorem box36647_5_gram266_run0_eq : (box36647_5_gram262_right.bind (run row36647Orientation.signs 8 0x516461546152654242512154425121a942a6a465a964)) = box36647_5_gram266_run0 := by decide +kernel

private def box36647_5_gram266_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram266_run0.bind (run row36647Orientation.signs 3 0x516461546152))).map Grid.toRows)
private def box36647_5_gram266_run8 : Option (Grid 11) := box36647_5_gram266_run8Rows.map Grid.ofRows
private theorem box36647_5_gram266_run8_eq : (box36647_5_gram266_run0.bind (run row36647Orientation.signs 3 0x516461546152)) = box36647_5_gram266_run8 := by decide +kernel

private theorem box36647_5_gram266_run : box36647_5_gram262_right.bind (run row36647Orientation.signs 11 0x516461546152654242512154425121a942a6a465a964) = box36647_5_gram266_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x516461546152654242512154425121a942a6a465a964 box36647_5_gram266_run0_eq (box36647_5_gram266_run8_eq)

def box36647_5_gram266 : Tree 11 := .close 11 0x516461546152654242512154425121a942a6a465a964
private theorem box36647_5_gram266_checked : box36647_5_gram266.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram262_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram266_run (by decide +kernel)

def box36647_5_gram262 : Tree 11 := .split 3 0x9154a4659564 4 6 (-184029020196663) box36647_5_gram263 box36647_5_gram266
private theorem box36647_5_gram262_checked : box36647_5_gram262.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram256_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram262_run box36647_5_gram262_left_eq box36647_5_gram262_right_eq box36647_5_gram263_checked box36647_5_gram266_checked

def box36647_5_gram256 : Tree 11 := .split 2 0x42a6a265 4 5 (81885787159368) box36647_5_gram257 box36647_5_gram262
private theorem box36647_5_gram256_checked : box36647_5_gram256.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram255_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram256_run box36647_5_gram256_left_eq box36647_5_gram256_right_eq box36647_5_gram257_checked box36647_5_gram262_checked

private def box36647_5_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram255_right.bind (run row36647Orientation.signs 8 0x81a921a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a14251a964a45221a9429692a14251a9649154927621a5a26595647652))).map Grid.toRows)
private def box36647_5_gram267_run0 : Option (Grid 11) := box36647_5_gram267_run0Rows.map Grid.ofRows
private theorem box36647_5_gram267_run0_eq : (box36647_5_gram255_right.bind (run row36647Orientation.signs 8 0x81a921a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a14251a964a45221a9429692a14251a9649154927621a5a26595647652)) = box36647_5_gram267_run0 := by decide +kernel

private def box36647_5_gram267_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram267_run0.bind (run row36647Orientation.signs 8 0x81a921a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a14251a964a45221a9429692a1))).map Grid.toRows)
private def box36647_5_gram267_run8 : Option (Grid 11) := box36647_5_gram267_run8Rows.map Grid.ofRows
private theorem box36647_5_gram267_run8_eq : (box36647_5_gram267_run0.bind (run row36647Orientation.signs 8 0x81a921a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a14251a964a45221a9429692a1)) = box36647_5_gram267_run8 := by decide +kernel

private def box36647_5_gram267_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram267_run8.bind (run row36647Orientation.signs 8 0x81a921a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964))).map Grid.toRows)
private def box36647_5_gram267_run16 : Option (Grid 11) := box36647_5_gram267_run16Rows.map Grid.ofRows
private theorem box36647_5_gram267_run16_eq : (box36647_5_gram267_run8.bind (run row36647Orientation.signs 8 0x81a921a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964)) = box36647_5_gram267_run16 := by decide +kernel

private def box36647_5_gram267_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram267_run16.bind (run row36647Orientation.signs 8 0x81a921a94296a964a45292a1425121a94296a964a45292a1425121a9))).map Grid.toRows)
private def box36647_5_gram267_run24 : Option (Grid 11) := box36647_5_gram267_run24Rows.map Grid.ofRows
private theorem box36647_5_gram267_run24_eq : (box36647_5_gram267_run16.bind (run row36647Orientation.signs 8 0x81a921a94296a964a45292a1425121a94296a964a45292a1425121a9)) = box36647_5_gram267_run24 := by decide +kernel

private def box36647_5_gram267_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram267_run24.bind (run row36647Orientation.signs 6 0x81a921a94296a964a45292a1))).map Grid.toRows)
private def box36647_5_gram267_run32 : Option (Grid 11) := box36647_5_gram267_run32Rows.map Grid.ofRows
private theorem box36647_5_gram267_run32_eq : (box36647_5_gram267_run24.bind (run row36647Orientation.signs 6 0x81a921a94296a964a45292a1)) = box36647_5_gram267_run32 := by decide +kernel

private theorem box36647_5_gram267_run : box36647_5_gram255_right.bind (run row36647Orientation.signs 38 0x81a921a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a14251a964a45221a9429692a14251a9649154927621a5a26595647652) = box36647_5_gram267_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x81a921a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a14251a964a45221a9429692a14251a9649154927621a5a26595647652 box36647_5_gram267_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x81a921a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a14251a964a45221a9429692a1 box36647_5_gram267_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x81a921a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964 box36647_5_gram267_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x81a921a94296a964a45292a1425121a94296a964a45292a1425121a9 box36647_5_gram267_run24_eq (box36647_5_gram267_run32_eq))))

private def box36647_5_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram267_run32 0 0 4 5 (81885787159368) false).map Grid.toRows)
private def box36647_5_gram267_left : Option (Grid 11) := box36647_5_gram267_leftRows.map Grid.ofRows
private theorem box36647_5_gram267_left_eq : splitChild? row36647Orientation.signs box36647_5_gram267_run32 0 0 4 5 (81885787159368) false = box36647_5_gram267_left := by decide +kernel

private def box36647_5_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram267_run32 0 0 4 5 (81885787159368) true).map Grid.toRows)
private def box36647_5_gram267_right : Option (Grid 11) := box36647_5_gram267_rightRows.map Grid.ofRows
private theorem box36647_5_gram267_right_eq : splitChild? row36647Orientation.signs box36647_5_gram267_run32 0 0 4 5 (81885787159368) true = box36647_5_gram267_right := by decide +kernel

private def box36647_5_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram267_left.bind (run row36647Orientation.signs 8 0x2175725471547243749274824382873292a18230321082a9749532a431849854915481548054a4924382a4529542804150213120321085a982a943a8429692769854815421547692a492a3929562954293a192a1a96140513120321085a942969276985491549562615292a1a9613120321085a982549154215476929562615298429542504292a1a9614051854150213120321082a981a982a642968254915421549562615292a1a9614296915421549562615292a1a961425131204296619491542154615292a1425121a9a96495649154a452))).map Grid.toRows)
private def box36647_5_gram268_run0 : Option (Grid 11) := box36647_5_gram268_run0Rows.map Grid.ofRows
private theorem box36647_5_gram268_run0_eq : (box36647_5_gram267_left.bind (run row36647Orientation.signs 8 0x2175725471547243749274824382873292a18230321082a9749532a431849854915481548054a4924382a4529542804150213120321085a982a943a8429692769854815421547692a492a3929562954293a192a1a96140513120321085a942969276985491549562615292a1a9613120321085a982549154215476929562615298429542504292a1a9614051854150213120321082a981a982a642968254915421549562615292a1a9614296915421549562615292a1a961425131204296619491542154615292a1425121a9a96495649154a452)) = box36647_5_gram268_run0 := by decide +kernel

private def box36647_5_gram268_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram268_run0.bind (run row36647Orientation.signs 8 0x2175725471547243749274824382873292a18230321082a9749532a431849854915481548054a4924382a4529542804150213120321085a982a943a8429692769854815421547692a492a3929562954293a192a1a96140513120321085a942969276985491549562615292a1a9613120321085a982549154215476929562615298429542504292a1a9614051854150213120321082a981a982a642968254915421549562615292a1a9614296915421549562615292a1a961425131204296619491542154))).map Grid.toRows)
private def box36647_5_gram268_run8 : Option (Grid 11) := box36647_5_gram268_run8Rows.map Grid.ofRows
private theorem box36647_5_gram268_run8_eq : (box36647_5_gram268_run0.bind (run row36647Orientation.signs 8 0x2175725471547243749274824382873292a18230321082a9749532a431849854915481548054a4924382a4529542804150213120321085a982a943a8429692769854815421547692a492a3929562954293a192a1a96140513120321085a942969276985491549562615292a1a9613120321085a982549154215476929562615298429542504292a1a9614051854150213120321082a981a982a642968254915421549562615292a1a9614296915421549562615292a1a961425131204296619491542154)) = box36647_5_gram268_run8 := by decide +kernel

private def box36647_5_gram268_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram268_run8.bind (run row36647Orientation.signs 8 0x2175725471547243749274824382873292a18230321082a9749532a431849854915481548054a4924382a4529542804150213120321085a982a943a8429692769854815421547692a492a3929562954293a192a1a96140513120321085a942969276985491549562615292a1a9613120321085a982549154215476929562615298429542504292a1a9614051854150213120321082a981a982a642968254915421549562615292a1a96142969154215495626152))).map Grid.toRows)
private def box36647_5_gram268_run16 : Option (Grid 11) := box36647_5_gram268_run16Rows.map Grid.ofRows
private theorem box36647_5_gram268_run16_eq : (box36647_5_gram268_run8.bind (run row36647Orientation.signs 8 0x2175725471547243749274824382873292a18230321082a9749532a431849854915481548054a4924382a4529542804150213120321085a982a943a8429692769854815421547692a492a3929562954293a192a1a96140513120321085a942969276985491549562615292a1a9613120321085a982549154215476929562615298429542504292a1a9614051854150213120321082a981a982a642968254915421549562615292a1a96142969154215495626152)) = box36647_5_gram268_run16 := by decide +kernel

private def box36647_5_gram268_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram268_run16.bind (run row36647Orientation.signs 8 0x2175725471547243749274824382873292a18230321082a9749532a431849854915481548054a4924382a4529542804150213120321085a982a943a8429692769854815421547692a492a3929562954293a192a1a96140513120321085a942969276985491549562615292a1a9613120321085a982549154215476929562615298429542504292a1a9614051854150213120321082a981a982a642968254915421549562))).map Grid.toRows)
private def box36647_5_gram268_run24 : Option (Grid 11) := box36647_5_gram268_run24Rows.map Grid.ofRows
private theorem box36647_5_gram268_run24_eq : (box36647_5_gram268_run16.bind (run row36647Orientation.signs 8 0x2175725471547243749274824382873292a18230321082a9749532a431849854915481548054a4924382a4529542804150213120321085a982a943a8429692769854815421547692a492a3929562954293a192a1a96140513120321085a942969276985491549562615292a1a9613120321085a982549154215476929562615298429542504292a1a9614051854150213120321082a981a982a642968254915421549562)) = box36647_5_gram268_run24 := by decide +kernel

private def box36647_5_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram268_run24.bind (run row36647Orientation.signs 8 0x2175725471547243749274824382873292a18230321082a9749532a431849854915481548054a4924382a4529542804150213120321085a982a943a8429692769854815421547692a492a3929562954293a192a1a96140513120321085a942969276985491549562615292a1a9613120321085a982549154215476929562615298429542504292a1a96140518541502131203210))).map Grid.toRows)
private def box36647_5_gram268_run32 : Option (Grid 11) := box36647_5_gram268_run32Rows.map Grid.ofRows
private theorem box36647_5_gram268_run32_eq : (box36647_5_gram268_run24.bind (run row36647Orientation.signs 8 0x2175725471547243749274824382873292a18230321082a9749532a431849854915481548054a4924382a4529542804150213120321085a982a943a8429692769854815421547692a492a3929562954293a192a1a96140513120321085a942969276985491549562615292a1a9613120321085a982549154215476929562615298429542504292a1a96140518541502131203210)) = box36647_5_gram268_run32 := by decide +kernel

private def box36647_5_gram268_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram268_run32.bind (run row36647Orientation.signs 8 0x2175725471547243749274824382873292a18230321082a9749532a431849854915481548054a4924382a4529542804150213120321085a982a943a8429692769854815421547692a492a3929562954293a192a1a96140513120321085a942969276985491549562615292a1a9613120321085a982549154215476929562615298429542))).map Grid.toRows)
private def box36647_5_gram268_run40 : Option (Grid 11) := box36647_5_gram268_run40Rows.map Grid.ofRows
private theorem box36647_5_gram268_run40_eq : (box36647_5_gram268_run32.bind (run row36647Orientation.signs 8 0x2175725471547243749274824382873292a18230321082a9749532a431849854915481548054a4924382a4529542804150213120321085a982a943a8429692769854815421547692a492a3929562954293a192a1a96140513120321085a942969276985491549562615292a1a9613120321085a982549154215476929562615298429542)) = box36647_5_gram268_run40 := by decide +kernel

private def box36647_5_gram268_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram268_run40.bind (run row36647Orientation.signs 8 0x2175725471547243749274824382873292a18230321082a9749532a431849854915481548054a4924382a4529542804150213120321085a982a943a8429692769854815421547692a492a3929562954293a192a1a96140513120321085a942969276985491549562615292a1a9613120321085a9))).map Grid.toRows)
private def box36647_5_gram268_run48 : Option (Grid 11) := box36647_5_gram268_run48Rows.map Grid.ofRows
private theorem box36647_5_gram268_run48_eq : (box36647_5_gram268_run40.bind (run row36647Orientation.signs 8 0x2175725471547243749274824382873292a18230321082a9749532a431849854915481548054a4924382a4529542804150213120321085a982a943a8429692769854815421547692a492a3929562954293a192a1a96140513120321085a942969276985491549562615292a1a9613120321085a9)) = box36647_5_gram268_run48 := by decide +kernel

private def box36647_5_gram268_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram268_run48.bind (run row36647Orientation.signs 8 0x2175725471547243749274824382873292a18230321082a9749532a431849854915481548054a4924382a4529542804150213120321085a982a943a8429692769854815421547692a492a3929562954293a192a1a96140513120321085a9429692769854))).map Grid.toRows)
private def box36647_5_gram268_run56 : Option (Grid 11) := box36647_5_gram268_run56Rows.map Grid.ofRows
private theorem box36647_5_gram268_run56_eq : (box36647_5_gram268_run48.bind (run row36647Orientation.signs 8 0x2175725471547243749274824382873292a18230321082a9749532a431849854915481548054a4924382a4529542804150213120321085a982a943a8429692769854815421547692a492a3929562954293a192a1a96140513120321085a9429692769854)) = box36647_5_gram268_run56 := by decide +kernel

private def box36647_5_gram268_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram268_run56.bind (run row36647Orientation.signs 8 0x2175725471547243749274824382873292a18230321082a9749532a431849854915481548054a4924382a4529542804150213120321085a982a943a8429692769854815421547692a492a3929562954293a192a1))).map Grid.toRows)
private def box36647_5_gram268_run64 : Option (Grid 11) := box36647_5_gram268_run64Rows.map Grid.ofRows
private theorem box36647_5_gram268_run64_eq : (box36647_5_gram268_run56.bind (run row36647Orientation.signs 8 0x2175725471547243749274824382873292a18230321082a9749532a431849854915481548054a4924382a4529542804150213120321085a982a943a8429692769854815421547692a492a3929562954293a192a1)) = box36647_5_gram268_run64 := by decide +kernel

private def box36647_5_gram268_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram268_run64.bind (run row36647Orientation.signs 8 0x2175725471547243749274824382873292a18230321082a9749532a431849854915481548054a4924382a4529542804150213120321085a982a943a84296927698548154))).map Grid.toRows)
private def box36647_5_gram268_run72 : Option (Grid 11) := box36647_5_gram268_run72Rows.map Grid.ofRows
private theorem box36647_5_gram268_run72_eq : (box36647_5_gram268_run64.bind (run row36647Orientation.signs 8 0x2175725471547243749274824382873292a18230321082a9749532a431849854915481548054a4924382a4529542804150213120321085a982a943a84296927698548154)) = box36647_5_gram268_run72 := by decide +kernel

private def box36647_5_gram268_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram268_run72.bind (run row36647Orientation.signs 8 0x2175725471547243749274824382873292a18230321082a9749532a431849854915481548054a4924382a4529542804150213120))).map Grid.toRows)
private def box36647_5_gram268_run80 : Option (Grid 11) := box36647_5_gram268_run80Rows.map Grid.ofRows
private theorem box36647_5_gram268_run80_eq : (box36647_5_gram268_run72.bind (run row36647Orientation.signs 8 0x2175725471547243749274824382873292a18230321082a9749532a431849854915481548054a4924382a4529542804150213120)) = box36647_5_gram268_run80 := by decide +kernel

private def box36647_5_gram268_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram268_run80.bind (run row36647Orientation.signs 8 0x2175725471547243749274824382873292a18230321082a9749532a43184985491548154))).map Grid.toRows)
private def box36647_5_gram268_run88 : Option (Grid 11) := box36647_5_gram268_run88Rows.map Grid.ofRows
private theorem box36647_5_gram268_run88_eq : (box36647_5_gram268_run80.bind (run row36647Orientation.signs 8 0x2175725471547243749274824382873292a18230321082a9749532a43184985491548154)) = box36647_5_gram268_run88 := by decide +kernel

private def box36647_5_gram268_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram268_run88.bind (run row36647Orientation.signs 8 0x2175725471547243749274824382873292a18230))).map Grid.toRows)
private def box36647_5_gram268_run96 : Option (Grid 11) := box36647_5_gram268_run96Rows.map Grid.ofRows
private theorem box36647_5_gram268_run96_eq : (box36647_5_gram268_run88.bind (run row36647Orientation.signs 8 0x2175725471547243749274824382873292a18230)) = box36647_5_gram268_run96 := by decide +kernel

private def box36647_5_gram268_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram268_run96.bind (run row36647Orientation.signs 2 0x21757254))).map Grid.toRows)
private def box36647_5_gram268_run104 : Option (Grid 11) := box36647_5_gram268_run104Rows.map Grid.ofRows
private theorem box36647_5_gram268_run104_eq : (box36647_5_gram268_run96.bind (run row36647Orientation.signs 2 0x21757254)) = box36647_5_gram268_run104 := by decide +kernel

private theorem box36647_5_gram268_run : box36647_5_gram267_left.bind (run row36647Orientation.signs 106 0x2175725471547243749274824382873292a18230321082a9749532a431849854915481548054a4924382a4529542804150213120321085a982a943a8429692769854815421547692a492a3929562954293a192a1a96140513120321085a942969276985491549562615292a1a9613120321085a982549154215476929562615298429542504292a1a9614051854150213120321082a981a982a642968254915421549562615292a1a9614296915421549562615292a1a961425131204296619491542154615292a1425121a9a96495649154a452) = box36647_5_gram268_run104 :=
  run_from_eq row36647Orientation.signs 8 98 0x2175725471547243749274824382873292a18230321082a9749532a431849854915481548054a4924382a4529542804150213120321085a982a943a8429692769854815421547692a492a3929562954293a192a1a96140513120321085a942969276985491549562615292a1a9613120321085a982549154215476929562615298429542504292a1a9614051854150213120321082a981a982a642968254915421549562615292a1a9614296915421549562615292a1a961425131204296619491542154615292a1425121a9a96495649154a452 box36647_5_gram268_run0_eq (run_from_eq row36647Orientation.signs 8 90 0x2175725471547243749274824382873292a18230321082a9749532a431849854915481548054a4924382a4529542804150213120321085a982a943a8429692769854815421547692a492a3929562954293a192a1a96140513120321085a942969276985491549562615292a1a9613120321085a982549154215476929562615298429542504292a1a9614051854150213120321082a981a982a642968254915421549562615292a1a9614296915421549562615292a1a961425131204296619491542154 box36647_5_gram268_run8_eq (run_from_eq row36647Orientation.signs 8 82 0x2175725471547243749274824382873292a18230321082a9749532a431849854915481548054a4924382a4529542804150213120321085a982a943a8429692769854815421547692a492a3929562954293a192a1a96140513120321085a942969276985491549562615292a1a9613120321085a982549154215476929562615298429542504292a1a9614051854150213120321082a981a982a642968254915421549562615292a1a96142969154215495626152 box36647_5_gram268_run16_eq (run_from_eq row36647Orientation.signs 8 74 0x2175725471547243749274824382873292a18230321082a9749532a431849854915481548054a4924382a4529542804150213120321085a982a943a8429692769854815421547692a492a3929562954293a192a1a96140513120321085a942969276985491549562615292a1a9613120321085a982549154215476929562615298429542504292a1a9614051854150213120321082a981a982a642968254915421549562 box36647_5_gram268_run24_eq (run_from_eq row36647Orientation.signs 8 66 0x2175725471547243749274824382873292a18230321082a9749532a431849854915481548054a4924382a4529542804150213120321085a982a943a8429692769854815421547692a492a3929562954293a192a1a96140513120321085a942969276985491549562615292a1a9613120321085a982549154215476929562615298429542504292a1a96140518541502131203210 box36647_5_gram268_run32_eq (run_from_eq row36647Orientation.signs 8 58 0x2175725471547243749274824382873292a18230321082a9749532a431849854915481548054a4924382a4529542804150213120321085a982a943a8429692769854815421547692a492a3929562954293a192a1a96140513120321085a942969276985491549562615292a1a9613120321085a982549154215476929562615298429542 box36647_5_gram268_run40_eq (run_from_eq row36647Orientation.signs 8 50 0x2175725471547243749274824382873292a18230321082a9749532a431849854915481548054a4924382a4529542804150213120321085a982a943a8429692769854815421547692a492a3929562954293a192a1a96140513120321085a942969276985491549562615292a1a9613120321085a9 box36647_5_gram268_run48_eq (run_from_eq row36647Orientation.signs 8 42 0x2175725471547243749274824382873292a18230321082a9749532a431849854915481548054a4924382a4529542804150213120321085a982a943a8429692769854815421547692a492a3929562954293a192a1a96140513120321085a9429692769854 box36647_5_gram268_run56_eq (run_from_eq row36647Orientation.signs 8 34 0x2175725471547243749274824382873292a18230321082a9749532a431849854915481548054a4924382a4529542804150213120321085a982a943a8429692769854815421547692a492a3929562954293a192a1 box36647_5_gram268_run64_eq (run_from_eq row36647Orientation.signs 8 26 0x2175725471547243749274824382873292a18230321082a9749532a431849854915481548054a4924382a4529542804150213120321085a982a943a84296927698548154 box36647_5_gram268_run72_eq (run_from_eq row36647Orientation.signs 8 18 0x2175725471547243749274824382873292a18230321082a9749532a431849854915481548054a4924382a4529542804150213120 box36647_5_gram268_run80_eq (run_from_eq row36647Orientation.signs 8 10 0x2175725471547243749274824382873292a18230321082a9749532a43184985491548154 box36647_5_gram268_run88_eq (run_from_eq row36647Orientation.signs 8 2 0x2175725471547243749274824382873292a18230 box36647_5_gram268_run96_eq (box36647_5_gram268_run104_eq)))))))))))))

def box36647_5_gram268 : Tree 11 := .close 106 0x2175725471547243749274824382873292a18230321082a9749532a431849854915481548054a4924382a4529542804150213120321085a982a943a8429692769854815421547692a492a3929562954293a192a1a96140513120321085a942969276985491549562615292a1a9613120321085a982549154215476929562615298429542504292a1a9614051854150213120321082a981a982a642968254915421549562615292a1a9614296915421549562615292a1a961425131204296619491542154615292a1425121a9a96495649154a452
private theorem box36647_5_gram268_checked : box36647_5_gram268.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram267_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram268_run (by decide +kernel)

private def box36647_5_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram267_right.bind (run row36647Orientation.signs 8 0x76313120321063a8317686a5719532a46384618491542154a492438263729562a45261529542a34292a186917691a9613120321085a982a943a84296927686a57195716561849154815421547692a492a3929562a452615298429542854293a192a1a9613120321082a64296927686a561848654825491542154769295626152854292a1a9618541312082a981a982a6429692a4618498648654915421549562a4526152a94292a1a9614251854181a921a9429692a46184a9649864956486549154a45261524251))).map Grid.toRows)
private def box36647_5_gram269_run0 : Option (Grid 11) := box36647_5_gram269_run0Rows.map Grid.ofRows
private theorem box36647_5_gram269_run0_eq : (box36647_5_gram267_right.bind (run row36647Orientation.signs 8 0x76313120321063a8317686a5719532a46384618491542154a492438263729562a45261529542a34292a186917691a9613120321085a982a943a84296927686a57195716561849154815421547692a492a3929562a452615298429542854293a192a1a9613120321082a64296927686a561848654825491542154769295626152854292a1a9618541312082a981a982a6429692a4618498648654915421549562a4526152a94292a1a9614251854181a921a9429692a46184a9649864956486549154a45261524251)) = box36647_5_gram269_run0 := by decide +kernel

private def box36647_5_gram269_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram269_run0.bind (run row36647Orientation.signs 8 0x76313120321063a8317686a5719532a46384618491542154a492438263729562a45261529542a34292a186917691a9613120321085a982a943a84296927686a57195716561849154815421547692a492a3929562a452615298429542854293a192a1a9613120321082a64296927686a561848654825491542154769295626152854292a1a9618541312082a981a982a6429692a4618498648654915421549562a4526152a94292a1a9614251854181a921a9429692a46184))).map Grid.toRows)
private def box36647_5_gram269_run8 : Option (Grid 11) := box36647_5_gram269_run8Rows.map Grid.ofRows
private theorem box36647_5_gram269_run8_eq : (box36647_5_gram269_run0.bind (run row36647Orientation.signs 8 0x76313120321063a8317686a5719532a46384618491542154a492438263729562a45261529542a34292a186917691a9613120321085a982a943a84296927686a57195716561849154815421547692a492a3929562a452615298429542854293a192a1a9613120321082a64296927686a561848654825491542154769295626152854292a1a9618541312082a981a982a6429692a4618498648654915421549562a4526152a94292a1a9614251854181a921a9429692a46184)) = box36647_5_gram269_run8 := by decide +kernel

private def box36647_5_gram269_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram269_run8.bind (run row36647Orientation.signs 8 0x76313120321063a8317686a5719532a46384618491542154a492438263729562a45261529542a34292a186917691a9613120321085a982a943a84296927686a57195716561849154815421547692a492a3929562a452615298429542854293a192a1a9613120321082a64296927686a561848654825491542154769295626152854292a1a9618541312082a981a982a6429692a4618498648654915421549562a4526152a94292a1))).map Grid.toRows)
private def box36647_5_gram269_run16 : Option (Grid 11) := box36647_5_gram269_run16Rows.map Grid.ofRows
private theorem box36647_5_gram269_run16_eq : (box36647_5_gram269_run8.bind (run row36647Orientation.signs 8 0x76313120321063a8317686a5719532a46384618491542154a492438263729562a45261529542a34292a186917691a9613120321085a982a943a84296927686a57195716561849154815421547692a492a3929562a452615298429542854293a192a1a9613120321082a64296927686a561848654825491542154769295626152854292a1a9618541312082a981a982a6429692a4618498648654915421549562a4526152a94292a1)) = box36647_5_gram269_run16 := by decide +kernel

private def box36647_5_gram269_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram269_run16.bind (run row36647Orientation.signs 8 0x76313120321063a8317686a5719532a46384618491542154a492438263729562a45261529542a34292a186917691a9613120321085a982a943a84296927686a57195716561849154815421547692a492a3929562a452615298429542854293a192a1a9613120321082a64296927686a561848654825491542154769295626152854292a1a9618541312082a981a982a6429692a461849864))).map Grid.toRows)
private def box36647_5_gram269_run24 : Option (Grid 11) := box36647_5_gram269_run24Rows.map Grid.ofRows
private theorem box36647_5_gram269_run24_eq : (box36647_5_gram269_run16.bind (run row36647Orientation.signs 8 0x76313120321063a8317686a5719532a46384618491542154a492438263729562a45261529542a34292a186917691a9613120321085a982a943a84296927686a57195716561849154815421547692a492a3929562a452615298429542854293a192a1a9613120321082a64296927686a561848654825491542154769295626152854292a1a9618541312082a981a982a6429692a461849864)) = box36647_5_gram269_run24 := by decide +kernel

private def box36647_5_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram269_run24.bind (run row36647Orientation.signs 8 0x76313120321063a8317686a5719532a46384618491542154a492438263729562a45261529542a34292a186917691a9613120321085a982a943a84296927686a57195716561849154815421547692a492a3929562a452615298429542854293a192a1a9613120321082a64296927686a561848654825491542154769295626152854292a1a9618541))).map Grid.toRows)
private def box36647_5_gram269_run32 : Option (Grid 11) := box36647_5_gram269_run32Rows.map Grid.ofRows
private theorem box36647_5_gram269_run32_eq : (box36647_5_gram269_run24.bind (run row36647Orientation.signs 8 0x76313120321063a8317686a5719532a46384618491542154a492438263729562a45261529542a34292a186917691a9613120321085a982a943a84296927686a57195716561849154815421547692a492a3929562a452615298429542854293a192a1a9613120321082a64296927686a561848654825491542154769295626152854292a1a9618541)) = box36647_5_gram269_run32 := by decide +kernel

private def box36647_5_gram269_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram269_run32.bind (run row36647Orientation.signs 8 0x76313120321063a8317686a5719532a46384618491542154a492438263729562a45261529542a34292a186917691a9613120321085a982a943a84296927686a57195716561849154815421547692a492a3929562a452615298429542854293a192a1a9613120321082a64296927686a56184865482549154))).map Grid.toRows)
private def box36647_5_gram269_run40 : Option (Grid 11) := box36647_5_gram269_run40Rows.map Grid.ofRows
private theorem box36647_5_gram269_run40_eq : (box36647_5_gram269_run32.bind (run row36647Orientation.signs 8 0x76313120321063a8317686a5719532a46384618491542154a492438263729562a45261529542a34292a186917691a9613120321085a982a943a84296927686a57195716561849154815421547692a492a3929562a452615298429542854293a192a1a9613120321082a64296927686a56184865482549154)) = box36647_5_gram269_run40 := by decide +kernel

private def box36647_5_gram269_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram269_run40.bind (run row36647Orientation.signs 8 0x76313120321063a8317686a5719532a46384618491542154a492438263729562a45261529542a34292a186917691a9613120321085a982a943a84296927686a57195716561849154815421547692a492a3929562a452615298429542854293a192a1a96131203210))).map Grid.toRows)
private def box36647_5_gram269_run48 : Option (Grid 11) := box36647_5_gram269_run48Rows.map Grid.ofRows
private theorem box36647_5_gram269_run48_eq : (box36647_5_gram269_run40.bind (run row36647Orientation.signs 8 0x76313120321063a8317686a5719532a46384618491542154a492438263729562a45261529542a34292a186917691a9613120321085a982a943a84296927686a57195716561849154815421547692a492a3929562a452615298429542854293a192a1a96131203210)) = box36647_5_gram269_run48 := by decide +kernel

private def box36647_5_gram269_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram269_run48.bind (run row36647Orientation.signs 8 0x76313120321063a8317686a5719532a46384618491542154a492438263729562a45261529542a34292a186917691a9613120321085a982a943a84296927686a57195716561849154815421547692a492a3929562a4526152))).map Grid.toRows)
private def box36647_5_gram269_run56 : Option (Grid 11) := box36647_5_gram269_run56Rows.map Grid.ofRows
private theorem box36647_5_gram269_run56_eq : (box36647_5_gram269_run48.bind (run row36647Orientation.signs 8 0x76313120321063a8317686a5719532a46384618491542154a492438263729562a45261529542a34292a186917691a9613120321085a982a943a84296927686a57195716561849154815421547692a492a3929562a4526152)) = box36647_5_gram269_run56 := by decide +kernel

private def box36647_5_gram269_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram269_run56.bind (run row36647Orientation.signs 8 0x76313120321063a8317686a5719532a46384618491542154a492438263729562a45261529542a34292a186917691a9613120321085a982a943a84296927686a57195716561849154))).map Grid.toRows)
private def box36647_5_gram269_run64 : Option (Grid 11) := box36647_5_gram269_run64Rows.map Grid.ofRows
private theorem box36647_5_gram269_run64_eq : (box36647_5_gram269_run56.bind (run row36647Orientation.signs 8 0x76313120321063a8317686a5719532a46384618491542154a492438263729562a45261529542a34292a186917691a9613120321085a982a943a84296927686a57195716561849154)) = box36647_5_gram269_run64 := by decide +kernel

private def box36647_5_gram269_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram269_run64.bind (run row36647Orientation.signs 8 0x76313120321063a8317686a5719532a46384618491542154a492438263729562a45261529542a34292a186917691a9613120321085a982a9))).map Grid.toRows)
private def box36647_5_gram269_run72 : Option (Grid 11) := box36647_5_gram269_run72Rows.map Grid.ofRows
private theorem box36647_5_gram269_run72_eq : (box36647_5_gram269_run64.bind (run row36647Orientation.signs 8 0x76313120321063a8317686a5719532a46384618491542154a492438263729562a45261529542a34292a186917691a9613120321085a982a9)) = box36647_5_gram269_run72 := by decide +kernel

private def box36647_5_gram269_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram269_run72.bind (run row36647Orientation.signs 8 0x76313120321063a8317686a5719532a46384618491542154a492438263729562a45261529542a342))).map Grid.toRows)
private def box36647_5_gram269_run80 : Option (Grid 11) := box36647_5_gram269_run80Rows.map Grid.ofRows
private theorem box36647_5_gram269_run80_eq : (box36647_5_gram269_run72.bind (run row36647Orientation.signs 8 0x76313120321063a8317686a5719532a46384618491542154a492438263729562a45261529542a342)) = box36647_5_gram269_run80 := by decide +kernel

private def box36647_5_gram269_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram269_run80.bind (run row36647Orientation.signs 8 0x76313120321063a8317686a5719532a46384618491542154))).map Grid.toRows)
private def box36647_5_gram269_run88 : Option (Grid 11) := box36647_5_gram269_run88Rows.map Grid.ofRows
private theorem box36647_5_gram269_run88_eq : (box36647_5_gram269_run80.bind (run row36647Orientation.signs 8 0x76313120321063a8317686a5719532a46384618491542154)) = box36647_5_gram269_run88 := by decide +kernel

private def box36647_5_gram269_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram269_run88.bind (run row36647Orientation.signs 4 0x76313120321063a8))).map Grid.toRows)
private def box36647_5_gram269_run96 : Option (Grid 11) := box36647_5_gram269_run96Rows.map Grid.ofRows
private theorem box36647_5_gram269_run96_eq : (box36647_5_gram269_run88.bind (run row36647Orientation.signs 4 0x76313120321063a8)) = box36647_5_gram269_run96 := by decide +kernel

private theorem box36647_5_gram269_run : box36647_5_gram267_right.bind (run row36647Orientation.signs 100 0x76313120321063a8317686a5719532a46384618491542154a492438263729562a45261529542a34292a186917691a9613120321085a982a943a84296927686a57195716561849154815421547692a492a3929562a452615298429542854293a192a1a9613120321082a64296927686a561848654825491542154769295626152854292a1a9618541312082a981a982a6429692a4618498648654915421549562a4526152a94292a1a9614251854181a921a9429692a46184a9649864956486549154a45261524251) = box36647_5_gram269_run96 :=
  run_from_eq row36647Orientation.signs 8 92 0x76313120321063a8317686a5719532a46384618491542154a492438263729562a45261529542a34292a186917691a9613120321085a982a943a84296927686a57195716561849154815421547692a492a3929562a452615298429542854293a192a1a9613120321082a64296927686a561848654825491542154769295626152854292a1a9618541312082a981a982a6429692a4618498648654915421549562a4526152a94292a1a9614251854181a921a9429692a46184a9649864956486549154a45261524251 box36647_5_gram269_run0_eq (run_from_eq row36647Orientation.signs 8 84 0x76313120321063a8317686a5719532a46384618491542154a492438263729562a45261529542a34292a186917691a9613120321085a982a943a84296927686a57195716561849154815421547692a492a3929562a452615298429542854293a192a1a9613120321082a64296927686a561848654825491542154769295626152854292a1a9618541312082a981a982a6429692a4618498648654915421549562a4526152a94292a1a9614251854181a921a9429692a46184 box36647_5_gram269_run8_eq (run_from_eq row36647Orientation.signs 8 76 0x76313120321063a8317686a5719532a46384618491542154a492438263729562a45261529542a34292a186917691a9613120321085a982a943a84296927686a57195716561849154815421547692a492a3929562a452615298429542854293a192a1a9613120321082a64296927686a561848654825491542154769295626152854292a1a9618541312082a981a982a6429692a4618498648654915421549562a4526152a94292a1 box36647_5_gram269_run16_eq (run_from_eq row36647Orientation.signs 8 68 0x76313120321063a8317686a5719532a46384618491542154a492438263729562a45261529542a34292a186917691a9613120321085a982a943a84296927686a57195716561849154815421547692a492a3929562a452615298429542854293a192a1a9613120321082a64296927686a561848654825491542154769295626152854292a1a9618541312082a981a982a6429692a461849864 box36647_5_gram269_run24_eq (run_from_eq row36647Orientation.signs 8 60 0x76313120321063a8317686a5719532a46384618491542154a492438263729562a45261529542a34292a186917691a9613120321085a982a943a84296927686a57195716561849154815421547692a492a3929562a452615298429542854293a192a1a9613120321082a64296927686a561848654825491542154769295626152854292a1a9618541 box36647_5_gram269_run32_eq (run_from_eq row36647Orientation.signs 8 52 0x76313120321063a8317686a5719532a46384618491542154a492438263729562a45261529542a34292a186917691a9613120321085a982a943a84296927686a57195716561849154815421547692a492a3929562a452615298429542854293a192a1a9613120321082a64296927686a56184865482549154 box36647_5_gram269_run40_eq (run_from_eq row36647Orientation.signs 8 44 0x76313120321063a8317686a5719532a46384618491542154a492438263729562a45261529542a34292a186917691a9613120321085a982a943a84296927686a57195716561849154815421547692a492a3929562a452615298429542854293a192a1a96131203210 box36647_5_gram269_run48_eq (run_from_eq row36647Orientation.signs 8 36 0x76313120321063a8317686a5719532a46384618491542154a492438263729562a45261529542a34292a186917691a9613120321085a982a943a84296927686a57195716561849154815421547692a492a3929562a4526152 box36647_5_gram269_run56_eq (run_from_eq row36647Orientation.signs 8 28 0x76313120321063a8317686a5719532a46384618491542154a492438263729562a45261529542a34292a186917691a9613120321085a982a943a84296927686a57195716561849154 box36647_5_gram269_run64_eq (run_from_eq row36647Orientation.signs 8 20 0x76313120321063a8317686a5719532a46384618491542154a492438263729562a45261529542a34292a186917691a9613120321085a982a9 box36647_5_gram269_run72_eq (run_from_eq row36647Orientation.signs 8 12 0x76313120321063a8317686a5719532a46384618491542154a492438263729562a45261529542a342 box36647_5_gram269_run80_eq (run_from_eq row36647Orientation.signs 8 4 0x76313120321063a8317686a5719532a46384618491542154 box36647_5_gram269_run88_eq (box36647_5_gram269_run96_eq))))))))))))

def box36647_5_gram269 : Tree 11 := .close 100 0x76313120321063a8317686a5719532a46384618491542154a492438263729562a45261529542a34292a186917691a9613120321085a982a943a84296927686a57195716561849154815421547692a492a3929562a452615298429542854293a192a1a9613120321082a64296927686a561848654825491542154769295626152854292a1a9618541312082a981a982a6429692a4618498648654915421549562a4526152a94292a1a9614251854181a921a9429692a46184a9649864956486549154a45261524251
private theorem box36647_5_gram269_checked : box36647_5_gram269.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram267_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram269_run (by decide +kernel)

def box36647_5_gram267 : Tree 11 := .split 38 0x81a921a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a14251a964a45221a9429692a14251a9649154927621a5a26595647652 4 5 (81885787159368) box36647_5_gram268 box36647_5_gram269
private theorem box36647_5_gram267_checked : box36647_5_gram267.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram255_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram267_run box36647_5_gram267_left_eq box36647_5_gram267_right_eq box36647_5_gram268_checked box36647_5_gram269_checked

def box36647_5_gram255 : Tree 11 := .split 3 0x9864a4968694 5 6 (120189499548353) box36647_5_gram256 box36647_5_gram267
private theorem box36647_5_gram255_checked : box36647_5_gram255.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram254_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram255_run box36647_5_gram255_left_eq box36647_5_gram255_right_eq box36647_5_gram256_checked box36647_5_gram267_checked

private theorem box36647_5_gram270_run : box36647_5_gram254_right.bind (run row36647Orientation.signs 0 0x0) = box36647_5_gram254_right :=
  run_from_zero row36647Orientation.signs 0 box36647_5_gram254_right

private def box36647_5_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram254_right 0 0 5 6 (120189499548353) false).map Grid.toRows)
private def box36647_5_gram270_left : Option (Grid 11) := box36647_5_gram270_leftRows.map Grid.ofRows
private theorem box36647_5_gram270_left_eq : splitChild? row36647Orientation.signs box36647_5_gram254_right 0 0 5 6 (120189499548353) false = box36647_5_gram270_left := by decide +kernel

private def box36647_5_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram254_right 0 0 5 6 (120189499548353) true).map Grid.toRows)
private def box36647_5_gram270_right : Option (Grid 11) := box36647_5_gram270_rightRows.map Grid.ofRows
private theorem box36647_5_gram270_right_eq : splitChild? row36647Orientation.signs box36647_5_gram254_right 0 0 5 6 (120189499548353) true = box36647_5_gram270_right := by decide +kernel

private def box36647_5_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram270_left.bind (run row36647Orientation.signs 8 0x6542425121a6426561949154615242a6a2659564))).map Grid.toRows)
private def box36647_5_gram271_run0 : Option (Grid 11) := box36647_5_gram271_run0Rows.map Grid.ofRows
private theorem box36647_5_gram271_run0_eq : (box36647_5_gram270_left.bind (run row36647Orientation.signs 8 0x6542425121a6426561949154615242a6a2659564)) = box36647_5_gram271_run0 := by decide +kernel

private def box36647_5_gram271_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram271_run0.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_5_gram271_run8 : Option (Grid 11) := box36647_5_gram271_run8Rows.map Grid.ofRows
private theorem box36647_5_gram271_run8_eq : (box36647_5_gram271_run0.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_5_gram271_run8 := by decide +kernel

private theorem box36647_5_gram271_run : box36647_5_gram270_left.bind (run row36647Orientation.signs 10 0x6542425121a6426561949154615242a6a2659564) = box36647_5_gram271_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x6542425121a6426561949154615242a6a2659564 box36647_5_gram271_run0_eq (box36647_5_gram271_run8_eq)

def box36647_5_gram271 : Tree 11 := .close 10 0x6542425121a6426561949154615242a6a2659564
private theorem box36647_5_gram271_checked : box36647_5_gram271.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram270_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram271_run (by decide +kernel)

private def box36647_5_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram270_right.bind (run row36647Orientation.signs 8 0x429692a1a964a452429692a1a964a452429692a1a9649154a4526152425142a6927621a5a26595647652))).map Grid.toRows)
private def box36647_5_gram272_run0 : Option (Grid 11) := box36647_5_gram272_run0Rows.map Grid.ofRows
private theorem box36647_5_gram272_run0_eq : (box36647_5_gram270_right.bind (run row36647Orientation.signs 8 0x429692a1a964a452429692a1a964a452429692a1a9649154a4526152425142a6927621a5a26595647652)) = box36647_5_gram272_run0 := by decide +kernel

private def box36647_5_gram272_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram272_run0.bind (run row36647Orientation.signs 8 0x429692a1a964a452429692a1a964a452429692a1a9649154a452))).map Grid.toRows)
private def box36647_5_gram272_run8 : Option (Grid 11) := box36647_5_gram272_run8Rows.map Grid.ofRows
private theorem box36647_5_gram272_run8_eq : (box36647_5_gram272_run0.bind (run row36647Orientation.signs 8 0x429692a1a964a452429692a1a964a452429692a1a9649154a452)) = box36647_5_gram272_run8 := by decide +kernel

private def box36647_5_gram272_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram272_run8.bind (run row36647Orientation.signs 5 0x429692a1a964a4524296))).map Grid.toRows)
private def box36647_5_gram272_run16 : Option (Grid 11) := box36647_5_gram272_run16Rows.map Grid.ofRows
private theorem box36647_5_gram272_run16_eq : (box36647_5_gram272_run8.bind (run row36647Orientation.signs 5 0x429692a1a964a4524296)) = box36647_5_gram272_run16 := by decide +kernel

private theorem box36647_5_gram272_run : box36647_5_gram270_right.bind (run row36647Orientation.signs 21 0x429692a1a964a452429692a1a964a452429692a1a9649154a4526152425142a6927621a5a26595647652) = box36647_5_gram272_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x429692a1a964a452429692a1a964a452429692a1a9649154a4526152425142a6927621a5a26595647652 box36647_5_gram272_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x429692a1a964a452429692a1a964a452429692a1a9649154a452 box36647_5_gram272_run8_eq (box36647_5_gram272_run16_eq))

private def box36647_5_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram272_run16 0 0 4 5 (81885787159368) false).map Grid.toRows)
private def box36647_5_gram272_left : Option (Grid 11) := box36647_5_gram272_leftRows.map Grid.ofRows
private theorem box36647_5_gram272_left_eq : splitChild? row36647Orientation.signs box36647_5_gram272_run16 0 0 4 5 (81885787159368) false = box36647_5_gram272_left := by decide +kernel

private def box36647_5_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram272_run16 0 0 4 5 (81885787159368) true).map Grid.toRows)
private def box36647_5_gram272_right : Option (Grid 11) := box36647_5_gram272_rightRows.map Grid.ofRows
private theorem box36647_5_gram272_right_eq : splitChild? row36647Orientation.signs box36647_5_gram272_run16 0 0 4 5 (81885787159368) true = box36647_5_gram272_right := by decide +kernel

private def box36647_5_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram272_left.bind (run row36647Orientation.signs 8 0x526464526542425121a9429692a1a96161949154))).map Grid.toRows)
private def box36647_5_gram273_run0 : Option (Grid 11) := box36647_5_gram273_run0Rows.map Grid.ofRows
private theorem box36647_5_gram273_run0_eq : (box36647_5_gram272_left.bind (run row36647Orientation.signs 8 0x526464526542425121a9429692a1a96161949154)) = box36647_5_gram273_run0 := by decide +kernel

private def box36647_5_gram273_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram273_run0.bind (run row36647Orientation.signs 2 0x52646452))).map Grid.toRows)
private def box36647_5_gram273_run8 : Option (Grid 11) := box36647_5_gram273_run8Rows.map Grid.ofRows
private theorem box36647_5_gram273_run8_eq : (box36647_5_gram273_run0.bind (run row36647Orientation.signs 2 0x52646452)) = box36647_5_gram273_run8 := by decide +kernel

private theorem box36647_5_gram273_run : box36647_5_gram272_left.bind (run row36647Orientation.signs 10 0x526464526542425121a9429692a1a96161949154) = box36647_5_gram273_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x526464526542425121a9429692a1a96161949154 box36647_5_gram273_run0_eq (box36647_5_gram273_run8_eq)

def box36647_5_gram273 : Tree 11 := .close 10 0x526464526542425121a9429692a1a96161949154
private theorem box36647_5_gram273_checked : box36647_5_gram273.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram272_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram273_run (by decide +kernel)

private def box36647_5_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram272_right.bind (run row36647Orientation.signs 8 0x5264645265424251429692a42154a462a452a961425121a96194a9649154a4524251))).map Grid.toRows)
private def box36647_5_gram274_run0 : Option (Grid 11) := box36647_5_gram274_run0Rows.map Grid.ofRows
private theorem box36647_5_gram274_run0_eq : (box36647_5_gram272_right.bind (run row36647Orientation.signs 8 0x5264645265424251429692a42154a462a452a961425121a96194a9649154a4524251)) = box36647_5_gram274_run0 := by decide +kernel

private def box36647_5_gram274_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram274_run0.bind (run row36647Orientation.signs 8 0x5264645265424251429692a42154a462a452))).map Grid.toRows)
private def box36647_5_gram274_run8 : Option (Grid 11) := box36647_5_gram274_run8Rows.map Grid.ofRows
private theorem box36647_5_gram274_run8_eq : (box36647_5_gram274_run0.bind (run row36647Orientation.signs 8 0x5264645265424251429692a42154a462a452)) = box36647_5_gram274_run8 := by decide +kernel

private def box36647_5_gram274_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram274_run8.bind (run row36647Orientation.signs 1 0x5264))).map Grid.toRows)
private def box36647_5_gram274_run16 : Option (Grid 11) := box36647_5_gram274_run16Rows.map Grid.ofRows
private theorem box36647_5_gram274_run16_eq : (box36647_5_gram274_run8.bind (run row36647Orientation.signs 1 0x5264)) = box36647_5_gram274_run16 := by decide +kernel

private theorem box36647_5_gram274_run : box36647_5_gram272_right.bind (run row36647Orientation.signs 17 0x5264645265424251429692a42154a462a452a961425121a96194a9649154a4524251) = box36647_5_gram274_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x5264645265424251429692a42154a462a452a961425121a96194a9649154a4524251 box36647_5_gram274_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x5264645265424251429692a42154a462a452 box36647_5_gram274_run8_eq (box36647_5_gram274_run16_eq))

def box36647_5_gram274 : Tree 11 := .close 17 0x5264645265424251429692a42154a462a452a961425121a96194a9649154a4524251
private theorem box36647_5_gram274_checked : box36647_5_gram274.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram272_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram274_run (by decide +kernel)

def box36647_5_gram272 : Tree 11 := .split 21 0x429692a1a964a452429692a1a964a452429692a1a9649154a4526152425142a6927621a5a26595647652 4 5 (81885787159368) box36647_5_gram273 box36647_5_gram274
private theorem box36647_5_gram272_checked : box36647_5_gram272.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram270_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram272_run box36647_5_gram272_left_eq box36647_5_gram272_right_eq box36647_5_gram273_checked box36647_5_gram274_checked

def box36647_5_gram270 : Tree 11 := .split 0 0x0 5 6 (120189499548353) box36647_5_gram271 box36647_5_gram272
private theorem box36647_5_gram270_checked : box36647_5_gram270.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram254_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram270_run box36647_5_gram270_left_eq box36647_5_gram270_right_eq box36647_5_gram271_checked box36647_5_gram272_checked

def box36647_5_gram254 : Tree 11 := .split 0 0x0 4 6 (-171261116067001) box36647_5_gram255 box36647_5_gram270
theorem box36647_5_gram254_checked : box36647_5_gram254.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram232_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram254_run box36647_5_gram254_left_eq box36647_5_gram254_right_eq box36647_5_gram255_checked box36647_5_gram270_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
