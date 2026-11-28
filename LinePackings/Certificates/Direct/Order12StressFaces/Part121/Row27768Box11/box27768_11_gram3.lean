module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box11.Bounds

/-! # Gram checks for row 27768 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27768_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram2_left.bind (run row27768Orientation.signs 26 0x7320b264705490537532423140317521435032502150954073207054905375324031735143517521532150214350325021505210))).map Grid.toRows)
private def box27768_11_gram3_run0 : Option (Grid 12) := box27768_11_gram3_run0Rows.map Grid.ofRows
private theorem box27768_11_gram3_run0_eq : (box27768_11_gram2_left.bind (run row27768Orientation.signs 26 0x7320b264705490537532423140317521435032502150954073207054905375324031735143517521532150214350325021505210)) = box27768_11_gram3_run0 := by decide +kernel

private theorem box27768_11_gram3_run : box27768_11_gram2_left.bind (run row27768Orientation.signs 26 0x7320b264705490537532423140317521435032502150954073207054905375324031735143517521532150214350325021505210) = box27768_11_gram3_run0 :=
  box27768_11_gram3_run0_eq

private def box27768_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram3_run0 0 0 0 5 (55517220467029) false).map Grid.toRows)
private def box27768_11_gram3_left : Option (Grid 12) := box27768_11_gram3_leftRows.map Grid.ofRows
private theorem box27768_11_gram3_left_eq : splitChild? row27768Orientation.signs box27768_11_gram3_run0 0 0 0 5 (55517220467029) false = box27768_11_gram3_left := by decide +kernel

private def box27768_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram3_run0 0 0 0 5 (55517220467029) true).map Grid.toRows)
private def box27768_11_gram3_right : Option (Grid 12) := box27768_11_gram3_rightRows.map Grid.ofRows
private theorem box27768_11_gram3_right_eq : splitChild? row27768Orientation.signs box27768_11_gram3_run0 0 0 0 5 (55517220467029) true = box27768_11_gram3_right := by decide +kernel

private def box27768_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram3_left.bind (run row27768Orientation.signs 32 0x863286b982b998b6b29698a586a582a5a6548593a9839653925364726372a9527652a4526452a35263527342a932983282a1a2714351a25142518231532192503250215095405210))).map Grid.toRows)
private def box27768_11_gram4_run0 : Option (Grid 12) := box27768_11_gram4_run0Rows.map Grid.ofRows
private theorem box27768_11_gram4_run0_eq : (box27768_11_gram3_left.bind (run row27768Orientation.signs 32 0x863286b982b998b6b29698a586a582a5a6548593a9839653925364726372a9527652a4526452a35263527342a932983282a1a2714351a25142518231532192503250215095405210)) = box27768_11_gram4_run0 := by decide +kernel

private def box27768_11_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram4_run0.bind (run row27768Orientation.signs 4 0x863286b982b998b6))).map Grid.toRows)
private def box27768_11_gram4_run32 : Option (Grid 12) := box27768_11_gram4_run32Rows.map Grid.ofRows
private theorem box27768_11_gram4_run32_eq : (box27768_11_gram4_run0.bind (run row27768Orientation.signs 4 0x863286b982b998b6)) = box27768_11_gram4_run32 := by decide +kernel

private theorem box27768_11_gram4_run : box27768_11_gram3_left.bind (run row27768Orientation.signs 36 0x863286b982b998b6b29698a586a582a5a6548593a9839653925364726372a9527652a4526452a35263527342a932983282a1a2714351a25142518231532192503250215095405210) = box27768_11_gram4_run32 :=
  run_from_eq row27768Orientation.signs 32 4 0x863286b982b998b6b29698a586a582a5a6548593a9839653925364726372a9527652a4526452a35263527342a932983282a1a2714351a25142518231532192503250215095405210 box27768_11_gram4_run0_eq (box27768_11_gram4_run32_eq)

def box27768_11_gram4 : Tree 12 := .close 36 0x863286b982b998b6b29698a586a582a5a6548593a9839653925364726372a9527652a4526452a35263527342a932983282a1a2714351a25142518231532192503250215095405210
private theorem box27768_11_gram4_checked : box27768_11_gram4.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box27768_11_gram4_run (by decide +kernel)

private def box27768_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram3_right.bind (run row27768Orientation.signs 27 0x71548273a9539253753287a1732191509540b26471549053b49263726352605275324051423173215321435092504250325021509540))).map Grid.toRows)
private def box27768_11_gram5_run0 : Option (Grid 12) := box27768_11_gram5_run0Rows.map Grid.ofRows
private theorem box27768_11_gram5_run0_eq : (box27768_11_gram3_right.bind (run row27768Orientation.signs 27 0x71548273a9539253753287a1732191509540b26471549053b49263726352605275324051423173215321435092504250325021509540)) = box27768_11_gram5_run0 := by decide +kernel

private theorem box27768_11_gram5_run : box27768_11_gram3_right.bind (run row27768Orientation.signs 27 0x71548273a9539253753287a1732191509540b26471549053b49263726352605275324051423173215321435092504250325021509540) = box27768_11_gram5_run0 :=
  box27768_11_gram5_run0_eq

private def box27768_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram5_run0 0 0 1 2 (74653528701925) false).map Grid.toRows)
private def box27768_11_gram5_left : Option (Grid 12) := box27768_11_gram5_leftRows.map Grid.ofRows
private theorem box27768_11_gram5_left_eq : splitChild? row27768Orientation.signs box27768_11_gram5_run0 0 0 1 2 (74653528701925) false = box27768_11_gram5_left := by decide +kernel

private def box27768_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram5_run0 0 0 1 2 (74653528701925) true).map Grid.toRows)
private def box27768_11_gram5_right : Option (Grid 12) := box27768_11_gram5_rightRows.map Grid.ofRows
private theorem box27768_11_gram5_right_eq : splitChild? row27768Orientation.signs box27768_11_gram5_run0 0 0 1 2 (74653528701925) true = box27768_11_gram5_right := by decide +kernel

private def box27768_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram5_left.bind (run row27768Orientation.signs 22 0xa19898b698a585938193a9838673965391536372a952a3526352a15298327632a2718271a321732153215210))).map Grid.toRows)
private def box27768_11_gram6_run0 : Option (Grid 12) := box27768_11_gram6_run0Rows.map Grid.ofRows
private theorem box27768_11_gram6_run0_eq : (box27768_11_gram5_left.bind (run row27768Orientation.signs 22 0xa19898b698a585938193a9838673965391536372a952a3526352a15298327632a2718271a321732153215210)) = box27768_11_gram6_run0 := by decide +kernel

private theorem box27768_11_gram6_run : box27768_11_gram5_left.bind (run row27768Orientation.signs 22 0xa19898b698a585938193a9838673965391536372a952a3526352a15298327632a2718271a321732153215210) = box27768_11_gram6_run0 :=
  box27768_11_gram6_run0_eq

def box27768_11_gram6 : Tree 12 := .close 22 0xa19898b698a585938193a9838673965391536372a952a3526352a15298327632a2718271a321732153215210
private theorem box27768_11_gram6_checked : box27768_11_gram6.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box27768_11_gram6_run (by decide +kernel)

private def box27768_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram5_right.bind (run row27768Orientation.signs 32 0x738686b4b49084b6b084b064b490b084b083b362b06284328032b49082b682a5b285b59385938093b083867390536372b362b06298327632803287a1a2717321954082b982a571549253905363726072983276327532a2718271732171547054859384938193809398327532435173215321))).map Grid.toRows)
private def box27768_11_gram7_run0 : Option (Grid 12) := box27768_11_gram7_run0Rows.map Grid.ofRows
private theorem box27768_11_gram7_run0_eq : (box27768_11_gram5_right.bind (run row27768Orientation.signs 32 0x738686b4b49084b6b084b064b490b084b083b362b06284328032b49082b682a5b285b59385938093b083867390536372b362b06298327632803287a1a2717321954082b982a571549253905363726072983276327532a2718271732171547054859384938193809398327532435173215321)) = box27768_11_gram7_run0 := by decide +kernel

private def box27768_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram7_run0.bind (run row27768Orientation.signs 25 0x738686b4b49084b6b084b064b490b084b083b362b06284328032b49082b682a5b285b59385938093b083867390536372b362))).map Grid.toRows)
private def box27768_11_gram7_run32 : Option (Grid 12) := box27768_11_gram7_run32Rows.map Grid.ofRows
private theorem box27768_11_gram7_run32_eq : (box27768_11_gram7_run0.bind (run row27768Orientation.signs 25 0x738686b4b49084b6b084b064b490b084b083b362b06284328032b49082b682a5b285b59385938093b083867390536372b362)) = box27768_11_gram7_run32 := by decide +kernel

private theorem box27768_11_gram7_run : box27768_11_gram5_right.bind (run row27768Orientation.signs 57 0x738686b4b49084b6b084b064b490b084b083b362b06284328032b49082b682a5b285b59385938093b083867390536372b362b06298327632803287a1a2717321954082b982a571549253905363726072983276327532a2718271732171547054859384938193809398327532435173215321) = box27768_11_gram7_run32 :=
  run_from_eq row27768Orientation.signs 32 25 0x738686b4b49084b6b084b064b490b084b083b362b06284328032b49082b682a5b285b59385938093b083867390536372b362b06298327632803287a1a2717321954082b982a571549253905363726072983276327532a2718271732171547054859384938193809398327532435173215321 box27768_11_gram7_run0_eq (box27768_11_gram7_run32_eq)

def box27768_11_gram7 : Tree 12 := .close 57 0x738686b4b49084b6b084b064b490b084b083b362b06284328032b49082b682a5b285b59385938093b083867390536372b362b06298327632803287a1a2717321954082b982a571549253905363726072983276327532a2718271732171547054859384938193809398327532435173215321
private theorem box27768_11_gram7_checked : box27768_11_gram7.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box27768_11_gram7_run (by decide +kernel)

def box27768_11_gram5 : Tree 12 := .split 27 0x71548273a9539253753287a1732191509540b26471549053b49263726352605275324051423173215321435092504250325021509540 1 2 (74653528701925) box27768_11_gram6 box27768_11_gram7
private theorem box27768_11_gram5_checked : box27768_11_gram5.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box27768_11_gram5_run box27768_11_gram5_left_eq box27768_11_gram5_right_eq box27768_11_gram6_checked box27768_11_gram7_checked

def box27768_11_gram3 : Tree 12 := .split 26 0x7320b264705490537532423140317521435032502150954073207054905375324031735143517521532150214350325021505210 0 5 (55517220467029) box27768_11_gram4 box27768_11_gram5
theorem box27768_11_gram3_checked : box27768_11_gram3.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box27768_11_gram3_run box27768_11_gram3_left_eq box27768_11_gram3_right_eq box27768_11_gram4_checked box27768_11_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
