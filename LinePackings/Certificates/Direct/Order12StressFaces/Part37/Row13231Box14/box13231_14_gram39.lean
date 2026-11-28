module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box14.Bounds

/-! # Gram checks for row 13231 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13231_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram23_right.bind (run row13231Orientation.signs 3 0xa5b7ba747543))).map Grid.toRows)
private def box13231_14_gram39_run0 : Option (Grid 12) := box13231_14_gram39_run0Rows.map Grid.ofRows
private theorem box13231_14_gram39_run0_eq : (box13231_14_gram23_right.bind (run row13231Orientation.signs 3 0xa5b7ba747543)) = box13231_14_gram39_run0 := by decide +kernel

private theorem box13231_14_gram39_run : box13231_14_gram23_right.bind (run row13231Orientation.signs 3 0xa5b7ba747543) = box13231_14_gram39_run0 :=
  box13231_14_gram39_run0_eq

private def box13231_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram39_run0 0 0 3 4 (50056480677171) false).map Grid.toRows)
private def box13231_14_gram39_left : Option (Grid 12) := box13231_14_gram39_leftRows.map Grid.ofRows
private theorem box13231_14_gram39_left_eq : splitChild? row13231Orientation.signs box13231_14_gram39_run0 0 0 3 4 (50056480677171) false = box13231_14_gram39_left := by decide +kernel

private def box13231_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram39_run0 0 0 3 4 (50056480677171) true).map Grid.toRows)
private def box13231_14_gram39_right : Option (Grid 12) := box13231_14_gram39_rightRows.map Grid.ofRows
private theorem box13231_14_gram39_right_eq : splitChild? row13231Orientation.signs box13231_14_gram39_run0 0 0 3 4 (50056480677171) true = box13231_14_gram39_right := by decide +kernel

private def box13231_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram39_left.bind (run row13231Orientation.signs 18 0x512050435384705454b37183a073845375438143b3a7a374a35454b38473504390414031))).map Grid.toRows)
private def box13231_14_gram40_run0 : Option (Grid 12) := box13231_14_gram40_run0Rows.map Grid.ofRows
private theorem box13231_14_gram40_run0_eq : (box13231_14_gram39_left.bind (run row13231Orientation.signs 18 0x512050435384705454b37183a073845375438143b3a7a374a35454b38473504390414031)) = box13231_14_gram40_run0 := by decide +kernel

private theorem box13231_14_gram40_run : box13231_14_gram39_left.bind (run row13231Orientation.signs 18 0x512050435384705454b37183a073845375438143b3a7a374a35454b38473504390414031) = box13231_14_gram40_run0 :=
  box13231_14_gram40_run0_eq

private def box13231_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram40_run0 0 0 4 7 (-82548382691981) false).map Grid.toRows)
private def box13231_14_gram40_left : Option (Grid 12) := box13231_14_gram40_leftRows.map Grid.ofRows
private theorem box13231_14_gram40_left_eq : splitChild? row13231Orientation.signs box13231_14_gram40_run0 0 0 4 7 (-82548382691981) false = box13231_14_gram40_left := by decide +kernel

private def box13231_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram40_run0 0 0 4 7 (-82548382691981) true).map Grid.toRows)
private def box13231_14_gram40_right : Option (Grid 12) := box13231_14_gram40_rightRows.map Grid.ofRows
private theorem box13231_14_gram40_right_eq : splitChild? row13231Orientation.signs box13231_14_gram40_run0 0 0 4 7 (-82548382691981) true = box13231_14_gram40_right := by decide +kernel

private def box13231_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram40_left.bind (run row13231Orientation.signs 15 0x53848453b9a45384a974b174517454b3a9b7b3a7b1a7ba74b974a3747543))).map Grid.toRows)
private def box13231_14_gram41_run0 : Option (Grid 12) := box13231_14_gram41_run0Rows.map Grid.ofRows
private theorem box13231_14_gram41_run0_eq : (box13231_14_gram40_left.bind (run row13231Orientation.signs 15 0x53848453b9a45384a974b174517454b3a9b7b3a7b1a7ba74b974a3747543)) = box13231_14_gram41_run0 := by decide +kernel

private theorem box13231_14_gram41_run : box13231_14_gram40_left.bind (run row13231Orientation.signs 15 0x53848453b9a45384a974b174517454b3a9b7b3a7b1a7ba74b974a3747543) = box13231_14_gram41_run0 :=
  box13231_14_gram41_run0_eq

private def box13231_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram41_run0 0 0 3 4 (39417421467940) false).map Grid.toRows)
private def box13231_14_gram41_left : Option (Grid 12) := box13231_14_gram41_leftRows.map Grid.ofRows
private theorem box13231_14_gram41_left_eq : splitChild? row13231Orientation.signs box13231_14_gram41_run0 0 0 3 4 (39417421467940) false = box13231_14_gram41_left := by decide +kernel

private def box13231_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram41_run0 0 0 3 4 (39417421467940) true).map Grid.toRows)
private def box13231_14_gram41_right : Option (Grid 12) := box13231_14_gram41_rightRows.map Grid.ofRows
private theorem box13231_14_gram41_right_eq : splitChild? row13231Orientation.signs box13231_14_gram41_run0 0 0 3 4 (39417421467940) true = box13231_14_gram41_right := by decide +kernel

private def box13231_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram41_left.bind (run row13231Orientation.signs 32 0x9320321032b992a690a6b254605265a19271a071a251725161702170425060b9a15454b35183904370435043605276a1407172514251215061a8a5b7b0a7b6a476a465a4619493845384918454b371835183a8738453b943754391438143504372a1a071407164a8a5b7b3a7a1b4a58493845384a37454b3847384537543b143714370434031))).map Grid.toRows)
private def box13231_14_gram42_run0 : Option (Grid 12) := box13231_14_gram42_run0Rows.map Grid.ofRows
private theorem box13231_14_gram42_run0_eq : (box13231_14_gram41_left.bind (run row13231Orientation.signs 32 0x9320321032b992a690a6b254605265a19271a071a251725161702170425060b9a15454b35183904370435043605276a1407172514251215061a8a5b7b0a7b6a476a465a4619493845384918454b371835183a8738453b943754391438143504372a1a071407164a8a5b7b3a7a1b4a58493845384a37454b3847384537543b143714370434031)) = box13231_14_gram42_run0 := by decide +kernel

private def box13231_14_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram42_run0.bind (run row13231Orientation.signs 32 0x9320321032b992a690a6b254605265a19271a071a251725161702170425060b9a15454b35183904370435043605276a1407172514251215061a8a5b7b0a7b6a476a465a46194))).map Grid.toRows)
private def box13231_14_gram42_run32 : Option (Grid 12) := box13231_14_gram42_run32Rows.map Grid.ofRows
private theorem box13231_14_gram42_run32_eq : (box13231_14_gram42_run0.bind (run row13231Orientation.signs 32 0x9320321032b992a690a6b254605265a19271a071a251725161702170425060b9a15454b35183904370435043605276a1407172514251215061a8a5b7b0a7b6a476a465a46194)) = box13231_14_gram42_run32 := by decide +kernel

private def box13231_14_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram42_run32.bind (run row13231Orientation.signs 3 0x9320321032b9))).map Grid.toRows)
private def box13231_14_gram42_run64 : Option (Grid 12) := box13231_14_gram42_run64Rows.map Grid.ofRows
private theorem box13231_14_gram42_run64_eq : (box13231_14_gram42_run32.bind (run row13231Orientation.signs 3 0x9320321032b9)) = box13231_14_gram42_run64 := by decide +kernel

private theorem box13231_14_gram42_run : box13231_14_gram41_left.bind (run row13231Orientation.signs 67 0x9320321032b992a690a6b254605265a19271a071a251725161702170425060b9a15454b35183904370435043605276a1407172514251215061a8a5b7b0a7b6a476a465a4619493845384918454b371835183a8738453b943754391438143504372a1a071407164a8a5b7b3a7a1b4a58493845384a37454b3847384537543b143714370434031) = box13231_14_gram42_run64 :=
  run_from_eq row13231Orientation.signs 32 35 0x9320321032b992a690a6b254605265a19271a071a251725161702170425060b9a15454b35183904370435043605276a1407172514251215061a8a5b7b0a7b6a476a465a4619493845384918454b371835183a8738453b943754391438143504372a1a071407164a8a5b7b3a7a1b4a58493845384a37454b3847384537543b143714370434031 box13231_14_gram42_run0_eq (run_from_eq row13231Orientation.signs 32 3 0x9320321032b992a690a6b254605265a19271a071a251725161702170425060b9a15454b35183904370435043605276a1407172514251215061a8a5b7b0a7b6a476a465a46194 box13231_14_gram42_run32_eq (box13231_14_gram42_run64_eq))

def box13231_14_gram42 : Tree 12 := .close 67 0x9320321032b992a690a6b254605265a19271a071a251725161702170425060b9a15454b35183904370435043605276a1407172514251215061a8a5b7b0a7b6a476a465a4619493845384918454b371835183a8738453b943754391438143504372a1a071407164a8a5b7b3a7a1b4a58493845384a37454b3847384537543b143714370434031
private theorem box13231_14_gram42_checked : box13231_14_gram42.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram41_left = true :=
  Tree.checkToFrom_close_eq box13231_14_gram42_run (by decide +kernel)

private def box13231_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram41_right.bind (run row13231Orientation.signs 32 0x5432324032b9429792a642a6a296728592a4825454b3754372a1a251b250425021505198a5b742a6a296a1b45384725454b3718395437543b143914381435143b043504392b042b0b250b3a7938453849084a374b074907454b38473b0439043804370435043b0414031))).map Grid.toRows)
private def box13231_14_gram43_run0 : Option (Grid 12) := box13231_14_gram43_run0Rows.map Grid.ofRows
private theorem box13231_14_gram43_run0_eq : (box13231_14_gram41_right.bind (run row13231Orientation.signs 32 0x5432324032b9429792a642a6a296728592a4825454b3754372a1a251b250425021505198a5b742a6a296a1b45384725454b3718395437543b143914381435143b043504392b042b0b250b3a7938453849084a374b074907454b38473b0439043804370435043b0414031)) = box13231_14_gram43_run0 := by decide +kernel

private def box13231_14_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram43_run0.bind (run row13231Orientation.signs 21 0x5432324032b9429792a642a6a296728592a4825454b3754372a1a251b250425021505198a5b742a6a296))).map Grid.toRows)
private def box13231_14_gram43_run32 : Option (Grid 12) := box13231_14_gram43_run32Rows.map Grid.ofRows
private theorem box13231_14_gram43_run32_eq : (box13231_14_gram43_run0.bind (run row13231Orientation.signs 21 0x5432324032b9429792a642a6a296728592a4825454b3754372a1a251b250425021505198a5b742a6a296)) = box13231_14_gram43_run32 := by decide +kernel

private theorem box13231_14_gram43_run : box13231_14_gram41_right.bind (run row13231Orientation.signs 53 0x5432324032b9429792a642a6a296728592a4825454b3754372a1a251b250425021505198a5b742a6a296a1b45384725454b3718395437543b143914381435143b043504392b042b0b250b3a7938453849084a374b074907454b38473b0439043804370435043b0414031) = box13231_14_gram43_run32 :=
  run_from_eq row13231Orientation.signs 32 21 0x5432324032b9429792a642a6a296728592a4825454b3754372a1a251b250425021505198a5b742a6a296a1b45384725454b3718395437543b143914381435143b043504392b042b0b250b3a7938453849084a374b074907454b38473b0439043804370435043b0414031 box13231_14_gram43_run0_eq (box13231_14_gram43_run32_eq)

def box13231_14_gram43 : Tree 12 := .close 53 0x5432324032b9429792a642a6a296728592a4825454b3754372a1a251b250425021505198a5b742a6a296a1b45384725454b3718395437543b143914381435143b043504392b042b0b250b3a7938453849084a374b074907454b38473b0439043804370435043b0414031
private theorem box13231_14_gram43_checked : box13231_14_gram43.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram41_right = true :=
  Tree.checkToFrom_close_eq box13231_14_gram43_run (by decide +kernel)

def box13231_14_gram41 : Tree 12 := .split 15 0x53848453b9a45384a974b174517454b3a9b7b3a7b1a7ba74b974a3747543 3 4 (39417421467940) box13231_14_gram42 box13231_14_gram43
private theorem box13231_14_gram41_checked : box13231_14_gram41.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram40_left = true :=
  Tree.checkToFrom_split_eq box13231_14_gram41_run box13231_14_gram41_left_eq box13231_14_gram41_right_eq box13231_14_gram42_checked box13231_14_gram43_checked

private def box13231_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram40_right.bind (run row13231Orientation.signs 14 0x4251215092a6a9745483518381435043a9b75384ba74517454838473))).map Grid.toRows)
private def box13231_14_gram44_run0 : Option (Grid 12) := box13231_14_gram44_run0Rows.map Grid.ofRows
private theorem box13231_14_gram44_run0_eq : (box13231_14_gram40_right.bind (run row13231Orientation.signs 14 0x4251215092a6a9745483518381435043a9b75384ba74517454838473)) = box13231_14_gram44_run0 := by decide +kernel

private theorem box13231_14_gram44_run : box13231_14_gram40_right.bind (run row13231Orientation.signs 14 0x4251215092a6a9745483518381435043a9b75384ba74517454838473) = box13231_14_gram44_run0 :=
  box13231_14_gram44_run0_eq

private def box13231_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram44_run0 0 0 3 4 (39417421467940) false).map Grid.toRows)
private def box13231_14_gram44_left : Option (Grid 12) := box13231_14_gram44_leftRows.map Grid.ofRows
private theorem box13231_14_gram44_left_eq : splitChild? row13231Orientation.signs box13231_14_gram44_run0 0 0 3 4 (39417421467940) false = box13231_14_gram44_left := by decide +kernel

private def box13231_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram44_run0 0 0 3 4 (39417421467940) true).map Grid.toRows)
private def box13231_14_gram44_right : Option (Grid 12) := box13231_14_gram44_rightRows.map Grid.ofRows
private theorem box13231_14_gram44_right_eq : splitChild? row13231Orientation.signs box13231_14_gram44_run0 0 0 3 4 (39417421467940) true = box13231_14_gram44_right := by decide +kernel

private def box13231_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram44_left.bind (run row13231Orientation.signs 3 0x538453748473))).map Grid.toRows)
private def box13231_14_gram45_run0 : Option (Grid 12) := box13231_14_gram45_run0Rows.map Grid.ofRows
private theorem box13231_14_gram45_run0_eq : (box13231_14_gram44_left.bind (run row13231Orientation.signs 3 0x538453748473)) = box13231_14_gram45_run0 := by decide +kernel

private theorem box13231_14_gram45_run : box13231_14_gram44_left.bind (run row13231Orientation.signs 3 0x538453748473) = box13231_14_gram45_run0 :=
  box13231_14_gram45_run0_eq

def box13231_14_gram45 : Tree 12 := .close 3 0x538453748473
private theorem box13231_14_gram45_checked : box13231_14_gram45.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram44_left = true :=
  Tree.checkToFrom_close_eq box13231_14_gram45_run (by decide +kernel)

private def box13231_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram44_right.bind (run row13231Orientation.signs 15 0xa296a2859285825495434250a5b7a5849384548384738453754350434031))).map Grid.toRows)
private def box13231_14_gram46_run0 : Option (Grid 12) := box13231_14_gram46_run0Rows.map Grid.ofRows
private theorem box13231_14_gram46_run0_eq : (box13231_14_gram44_right.bind (run row13231Orientation.signs 15 0xa296a2859285825495434250a5b7a5849384548384738453754350434031)) = box13231_14_gram46_run0 := by decide +kernel

private theorem box13231_14_gram46_run : box13231_14_gram44_right.bind (run row13231Orientation.signs 15 0xa296a2859285825495434250a5b7a5849384548384738453754350434031) = box13231_14_gram46_run0 :=
  box13231_14_gram46_run0_eq

def box13231_14_gram46 : Tree 12 := .close 15 0xa296a2859285825495434250a5b7a5849384548384738453754350434031
private theorem box13231_14_gram46_checked : box13231_14_gram46.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram44_right = true :=
  Tree.checkToFrom_close_eq box13231_14_gram46_run (by decide +kernel)

def box13231_14_gram44 : Tree 12 := .split 14 0x4251215092a6a9745483518381435043a9b75384ba74517454838473 3 4 (39417421467940) box13231_14_gram45 box13231_14_gram46
private theorem box13231_14_gram44_checked : box13231_14_gram44.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram40_right = true :=
  Tree.checkToFrom_split_eq box13231_14_gram44_run box13231_14_gram44_left_eq box13231_14_gram44_right_eq box13231_14_gram45_checked box13231_14_gram46_checked

def box13231_14_gram40 : Tree 12 := .split 18 0x512050435384705454b37183a073845375438143b3a7a374a35454b38473504390414031 4 7 (-82548382691981) box13231_14_gram41 box13231_14_gram44
private theorem box13231_14_gram40_checked : box13231_14_gram40.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram39_left = true :=
  Tree.checkToFrom_split_eq box13231_14_gram40_run box13231_14_gram40_left_eq box13231_14_gram40_right_eq box13231_14_gram41_checked box13231_14_gram44_checked

private def box13231_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram39_right.bind (run row13231Orientation.signs 7 0xb1a7a3b4b05454b3a04190414031))).map Grid.toRows)
private def box13231_14_gram47_run0 : Option (Grid 12) := box13231_14_gram47_run0Rows.map Grid.ofRows
private theorem box13231_14_gram47_run0_eq : (box13231_14_gram39_right.bind (run row13231Orientation.signs 7 0xb1a7a3b4b05454b3a04190414031)) = box13231_14_gram47_run0 := by decide +kernel

private theorem box13231_14_gram47_run : box13231_14_gram39_right.bind (run row13231Orientation.signs 7 0xb1a7a3b4b05454b3a04190414031) = box13231_14_gram47_run0 :=
  box13231_14_gram47_run0_eq

private def box13231_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram47_run0 0 0 4 7 (-82548382691981) false).map Grid.toRows)
private def box13231_14_gram47_left : Option (Grid 12) := box13231_14_gram47_leftRows.map Grid.ofRows
private theorem box13231_14_gram47_left_eq : splitChild? row13231Orientation.signs box13231_14_gram47_run0 0 0 4 7 (-82548382691981) false = box13231_14_gram47_left := by decide +kernel

private def box13231_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram47_run0 0 0 4 7 (-82548382691981) true).map Grid.toRows)
private def box13231_14_gram47_right : Option (Grid 12) := box13231_14_gram47_rightRows.map Grid.ofRows
private theorem box13231_14_gram47_right_eq : splitChild? row13231Orientation.signs box13231_14_gram47_run0 0 0 4 7 (-82548382691981) true = box13231_14_gram47_right := by decide +kernel

private def box13231_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram47_left.bind (run row13231Orientation.signs 9 0xb9a4a97454b3a9b7b3a7ba74b974a3748473))).map Grid.toRows)
private def box13231_14_gram48_run0 : Option (Grid 12) := box13231_14_gram48_run0Rows.map Grid.ofRows
private theorem box13231_14_gram48_run0_eq : (box13231_14_gram47_left.bind (run row13231Orientation.signs 9 0xb9a4a97454b3a9b7b3a7ba74b974a3748473)) = box13231_14_gram48_run0 := by decide +kernel

private theorem box13231_14_gram48_run : box13231_14_gram47_left.bind (run row13231Orientation.signs 9 0xb9a4a97454b3a9b7b3a7ba74b974a3748473) = box13231_14_gram48_run0 :=
  box13231_14_gram48_run0_eq

private def box13231_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram48_run0 0 0 3 4 (60695539886401) false).map Grid.toRows)
private def box13231_14_gram48_left : Option (Grid 12) := box13231_14_gram48_leftRows.map Grid.ofRows
private theorem box13231_14_gram48_left_eq : splitChild? row13231Orientation.signs box13231_14_gram48_run0 0 0 3 4 (60695539886401) false = box13231_14_gram48_left := by decide +kernel

private def box13231_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram48_run0 0 0 3 4 (60695539886401) true).map Grid.toRows)
private def box13231_14_gram48_right : Option (Grid 12) := box13231_14_gram48_rightRows.map Grid.ofRows
private theorem box13231_14_gram48_right_eq : splitChild? row13231Orientation.signs box13231_14_gram48_run0 0 0 3 4 (60695539886401) true = box13231_14_gram48_right := by decide +kernel

private def box13231_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram48_left.bind (run row13231Orientation.signs 32 0x21baa2b7b2a7a29672b521a592b3b2a3b25351a272a1a5212150324092a642a6a296a28592b3b253514382a072a032a0425051a85198a5b7a296a87395437543814380435043a07192b042b0b250b3a7a1b4a584938453849084a374b174b074a074907454b384737143b04390438043704350434031))).map Grid.toRows)
private def box13231_14_gram49_run0 : Option (Grid 12) := box13231_14_gram49_run0Rows.map Grid.ofRows
private theorem box13231_14_gram49_run0_eq : (box13231_14_gram48_left.bind (run row13231Orientation.signs 32 0x21baa2b7b2a7a29672b521a592b3b2a3b25351a272a1a5212150324092a642a6a296a28592b3b253514382a072a032a0425051a85198a5b7a296a87395437543814380435043a07192b042b0b250b3a7a1b4a584938453849084a374b174b074a074907454b384737143b04390438043704350434031)) = box13231_14_gram49_run0 := by decide +kernel

private def box13231_14_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram49_run0.bind (run row13231Orientation.signs 27 0x21baa2b7b2a7a29672b521a592b3b2a3b25351a272a1a5212150324092a642a6a296a28592b3b253514382a072a032a0425051a85198))).map Grid.toRows)
private def box13231_14_gram49_run32 : Option (Grid 12) := box13231_14_gram49_run32Rows.map Grid.ofRows
private theorem box13231_14_gram49_run32_eq : (box13231_14_gram49_run0.bind (run row13231Orientation.signs 27 0x21baa2b7b2a7a29672b521a592b3b2a3b25351a272a1a5212150324092a642a6a296a28592b3b253514382a072a032a0425051a85198)) = box13231_14_gram49_run32 := by decide +kernel

private theorem box13231_14_gram49_run : box13231_14_gram48_left.bind (run row13231Orientation.signs 59 0x21baa2b7b2a7a29672b521a592b3b2a3b25351a272a1a5212150324092a642a6a296a28592b3b253514382a072a032a0425051a85198a5b7a296a87395437543814380435043a07192b042b0b250b3a7a1b4a584938453849084a374b174b074a074907454b384737143b04390438043704350434031) = box13231_14_gram49_run32 :=
  run_from_eq row13231Orientation.signs 32 27 0x21baa2b7b2a7a29672b521a592b3b2a3b25351a272a1a5212150324092a642a6a296a28592b3b253514382a072a032a0425051a85198a5b7a296a87395437543814380435043a07192b042b0b250b3a7a1b4a584938453849084a374b174b074a074907454b384737143b04390438043704350434031 box13231_14_gram49_run0_eq (box13231_14_gram49_run32_eq)

def box13231_14_gram49 : Tree 12 := .close 59 0x21baa2b7b2a7a29672b521a592b3b2a3b25351a272a1a5212150324092a642a6a296a28592b3b253514382a072a032a0425051a85198a5b7a296a87395437543814380435043a07192b042b0b250b3a7a1b4a584938453849084a374b174b074a074907454b384737143b04390438043704350434031
private theorem box13231_14_gram49_checked : box13231_14_gram49.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram48_left = true :=
  Tree.checkToFrom_close_eq box13231_14_gram49_run (by decide +kernel)

private def box13231_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram48_right.bind (run row13231Orientation.signs 32 0x92a692a4a2b342b3b2a3b25353a2a352a5323240a5b742a6a29692b3b253754332a04250a29692b042b0b250b3a7a0b493849084a374b074a07490748473b0438043704350434031))).map Grid.toRows)
private def box13231_14_gram50_run0 : Option (Grid 12) := box13231_14_gram50_run0Rows.map Grid.ofRows
private theorem box13231_14_gram50_run0_eq : (box13231_14_gram48_right.bind (run row13231Orientation.signs 32 0x92a692a4a2b342b3b2a3b25353a2a352a5323240a5b742a6a29692b3b253754332a04250a29692b042b0b250b3a7a0b493849084a374b074a07490748473b0438043704350434031)) = box13231_14_gram50_run0 := by decide +kernel

private def box13231_14_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram50_run0.bind (run row13231Orientation.signs 4 0x92a692a4a2b342b3))).map Grid.toRows)
private def box13231_14_gram50_run32 : Option (Grid 12) := box13231_14_gram50_run32Rows.map Grid.ofRows
private theorem box13231_14_gram50_run32_eq : (box13231_14_gram50_run0.bind (run row13231Orientation.signs 4 0x92a692a4a2b342b3)) = box13231_14_gram50_run32 := by decide +kernel

private theorem box13231_14_gram50_run : box13231_14_gram48_right.bind (run row13231Orientation.signs 36 0x92a692a4a2b342b3b2a3b25353a2a352a5323240a5b742a6a29692b3b253754332a04250a29692b042b0b250b3a7a0b493849084a374b074a07490748473b0438043704350434031) = box13231_14_gram50_run32 :=
  run_from_eq row13231Orientation.signs 32 4 0x92a692a4a2b342b3b2a3b25353a2a352a5323240a5b742a6a29692b3b253754332a04250a29692b042b0b250b3a7a0b493849084a374b074a07490748473b0438043704350434031 box13231_14_gram50_run0_eq (box13231_14_gram50_run32_eq)

def box13231_14_gram50 : Tree 12 := .close 36 0x92a692a4a2b342b3b2a3b25353a2a352a5323240a5b742a6a29692b3b253754332a04250a29692b042b0b250b3a7a0b493849084a374b074a07490748473b0438043704350434031
private theorem box13231_14_gram50_checked : box13231_14_gram50.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram48_right = true :=
  Tree.checkToFrom_close_eq box13231_14_gram50_run (by decide +kernel)

def box13231_14_gram48 : Tree 12 := .split 9 0xb9a4a97454b3a9b7b3a7ba74b974a3748473 3 4 (60695539886401) box13231_14_gram49 box13231_14_gram50
private theorem box13231_14_gram48_checked : box13231_14_gram48.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram47_left = true :=
  Tree.checkToFrom_split_eq box13231_14_gram48_run box13231_14_gram48_left_eq box13231_14_gram48_right_eq box13231_14_gram49_checked box13231_14_gram50_checked

private def box13231_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram47_right.bind (run row13231Orientation.signs 8 0x92a6b9a4a97454b3a9b7b3a7ba74a374))).map Grid.toRows)
private def box13231_14_gram51_run0 : Option (Grid 12) := box13231_14_gram51_run0Rows.map Grid.ofRows
private theorem box13231_14_gram51_run0_eq : (box13231_14_gram47_right.bind (run row13231Orientation.signs 8 0x92a6b9a4a97454b3a9b7b3a7ba74a374)) = box13231_14_gram51_run0 := by decide +kernel

private theorem box13231_14_gram51_run : box13231_14_gram47_right.bind (run row13231Orientation.signs 8 0x92a6b9a4a97454b3a9b7b3a7ba74a374) = box13231_14_gram51_run0 :=
  box13231_14_gram51_run0_eq

private def box13231_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram51_run0 0 0 3 4 (60695539886401) false).map Grid.toRows)
private def box13231_14_gram51_left : Option (Grid 12) := box13231_14_gram51_leftRows.map Grid.ofRows
private theorem box13231_14_gram51_left_eq : splitChild? row13231Orientation.signs box13231_14_gram51_run0 0 0 3 4 (60695539886401) false = box13231_14_gram51_left := by decide +kernel

private def box13231_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram51_run0 0 0 3 4 (60695539886401) true).map Grid.toRows)
private def box13231_14_gram51_right : Option (Grid 12) := box13231_14_gram51_rightRows.map Grid.ofRows
private theorem box13231_14_gram51_right_eq : splitChild? row13231Orientation.signs box13231_14_gram51_run0 0 0 3 4 (60695539886401) true = box13231_14_gram51_right := by decide +kernel

private def box13231_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram51_left.bind (run row13231Orientation.signs 32 0x429792a642a6a285728592a4825472a04250a5b742a6a29654b3a8737543504392b042b0b250b3a75384a374b074a074907454b38473b0439043704350434031))).map Grid.toRows)
private def box13231_14_gram52_run0 : Option (Grid 12) := box13231_14_gram52_run0Rows.map Grid.ofRows
private theorem box13231_14_gram52_run0_eq : (box13231_14_gram51_left.bind (run row13231Orientation.signs 32 0x429792a642a6a285728592a4825472a04250a5b742a6a29654b3a8737543504392b042b0b250b3a75384a374b074a074907454b38473b0439043704350434031)) = box13231_14_gram52_run0 := by decide +kernel

private theorem box13231_14_gram52_run : box13231_14_gram51_left.bind (run row13231Orientation.signs 32 0x429792a642a6a285728592a4825472a04250a5b742a6a29654b3a8737543504392b042b0b250b3a75384a374b074a074907454b38473b0439043704350434031) = box13231_14_gram52_run0 :=
  box13231_14_gram52_run0_eq

def box13231_14_gram52 : Tree 12 := .close 32 0x429792a642a6a285728592a4825472a04250a5b742a6a29654b3a8737543504392b042b0b250b3a75384a374b074a074907454b38473b0439043704350434031
private theorem box13231_14_gram52_checked : box13231_14_gram52.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram51_left = true :=
  Tree.checkToFrom_close_eq box13231_14_gram52_run (by decide +kernel)

private def box13231_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram51_right.bind (run row13231Orientation.signs 31 0x32ba32b992a6a296a28592b3b25382a032a0a296a873804392b0b250a5b7b3a790a6a0b4a584758493845384a374b074a07490748473b043704350434031))).map Grid.toRows)
private def box13231_14_gram53_run0 : Option (Grid 12) := box13231_14_gram53_run0Rows.map Grid.ofRows
private theorem box13231_14_gram53_run0_eq : (box13231_14_gram51_right.bind (run row13231Orientation.signs 31 0x32ba32b992a6a296a28592b3b25382a032a0a296a873804392b0b250a5b7b3a790a6a0b4a584758493845384a374b074a07490748473b043704350434031)) = box13231_14_gram53_run0 := by decide +kernel

private theorem box13231_14_gram53_run : box13231_14_gram51_right.bind (run row13231Orientation.signs 31 0x32ba32b992a6a296a28592b3b25382a032a0a296a873804392b0b250a5b7b3a790a6a0b4a584758493845384a374b074a07490748473b043704350434031) = box13231_14_gram53_run0 :=
  box13231_14_gram53_run0_eq

def box13231_14_gram53 : Tree 12 := .close 31 0x32ba32b992a6a296a28592b3b25382a032a0a296a873804392b0b250a5b7b3a790a6a0b4a584758493845384a374b074a07490748473b043704350434031
private theorem box13231_14_gram53_checked : box13231_14_gram53.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram51_right = true :=
  Tree.checkToFrom_close_eq box13231_14_gram53_run (by decide +kernel)

def box13231_14_gram51 : Tree 12 := .split 8 0x92a6b9a4a97454b3a9b7b3a7ba74a374 3 4 (60695539886401) box13231_14_gram52 box13231_14_gram53
private theorem box13231_14_gram51_checked : box13231_14_gram51.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram47_right = true :=
  Tree.checkToFrom_split_eq box13231_14_gram51_run box13231_14_gram51_left_eq box13231_14_gram51_right_eq box13231_14_gram52_checked box13231_14_gram53_checked

def box13231_14_gram47 : Tree 12 := .split 7 0xb1a7a3b4b05454b3a04190414031 4 7 (-82548382691981) box13231_14_gram48 box13231_14_gram51
private theorem box13231_14_gram47_checked : box13231_14_gram47.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram39_right = true :=
  Tree.checkToFrom_split_eq box13231_14_gram47_run box13231_14_gram47_left_eq box13231_14_gram47_right_eq box13231_14_gram48_checked box13231_14_gram51_checked

def box13231_14_gram39 : Tree 12 := .split 3 0xa5b7ba747543 3 4 (50056480677171) box13231_14_gram40 box13231_14_gram47
theorem box13231_14_gram39_checked : box13231_14_gram39.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram23_right = true :=
  Tree.checkToFrom_split_eq box13231_14_gram39_run box13231_14_gram39_left_eq box13231_14_gram39_right_eq box13231_14_gram40_checked box13231_14_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
