module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box03.Bounds

/-! # Gram checks for row 30654 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30654_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram1_left.bind (run row30654Orientation.signs 3 0x63b863a88165))).map Grid.toRows)
private def box30654_3_gram2_run0 : Option (Grid 12) := box30654_3_gram2_run0Rows.map Grid.ofRows
private theorem box30654_3_gram2_run0_eq : (box30654_3_gram1_left.bind (run row30654Orientation.signs 3 0x63b863a88165)) = box30654_3_gram2_run0 := by decide +kernel

private theorem box30654_3_gram2_run : box30654_3_gram1_left.bind (run row30654Orientation.signs 3 0x63b863a88165) = box30654_3_gram2_run0 :=
  box30654_3_gram2_run0_eq

private def box30654_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram2_run0 0 0 6 7 (63937605559042) false).map Grid.toRows)
private def box30654_3_gram2_left : Option (Grid 12) := box30654_3_gram2_leftRows.map Grid.ofRows
private theorem box30654_3_gram2_left_eq : splitChild? row30654Orientation.signs box30654_3_gram2_run0 0 0 6 7 (63937605559042) false = box30654_3_gram2_left := by decide +kernel

private def box30654_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram2_run0 0 0 6 7 (63937605559042) true).map Grid.toRows)
private def box30654_3_gram2_right : Option (Grid 12) := box30654_3_gram2_rightRows.map Grid.ofRows
private theorem box30654_3_gram2_right_eq : splitChild? row30654Orientation.signs box30654_3_gram2_run0 0 0 6 7 (63937605559042) true = box30654_3_gram2_right := by decide +kernel

private def box30654_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram2_left.bind (run row30654Orientation.signs 32 0x40324051504143a0324042304320437650b3a043b0727062a04260427032405142b764a7a2b632b654a6a5867386b4764376b27686b3a5b350b3a083b56376b2b062803263b853b863a853a8a58686b3a5b3b863b56360727032a4b9b3a963b853b863a853a864a7a3b673b632b6a5867386ba76b276827686b3a5b3b86376b2b3a963a8ba76b27686b3b56376b2b3a963a8ba76b27686b376b2b462b3a963a864a7a3b6ba76b27686b376b2b3a963a8a3b6ba76b27686b376b2b3a963a886a7a3b6ba76b276a38476b2ba728476b2766472))).map Grid.toRows)
private def box30654_3_gram3_run0 : Option (Grid 12) := box30654_3_gram3_run0Rows.map Grid.ofRows
private theorem box30654_3_gram3_run0_eq : (box30654_3_gram2_left.bind (run row30654Orientation.signs 32 0x40324051504143a0324042304320437650b3a043b0727062a04260427032405142b764a7a2b632b654a6a5867386b4764376b27686b3a5b350b3a083b56376b2b062803263b853b863a853a8a58686b3a5b3b863b56360727032a4b9b3a963b853b863a853a864a7a3b673b632b6a5867386ba76b276827686b3a5b3b86376b2b3a963a8ba76b27686b3b56376b2b3a963a8ba76b27686b376b2b462b3a963a864a7a3b6ba76b27686b376b2b3a963a8a3b6ba76b27686b376b2b3a963a886a7a3b6ba76b276a38476b2ba728476b2766472)) = box30654_3_gram3_run0 := by decide +kernel

private def box30654_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram3_run0.bind (run row30654Orientation.signs 32 0x40324051504143a0324042304320437650b3a043b0727062a04260427032405142b764a7a2b632b654a6a5867386b4764376b27686b3a5b350b3a083b56376b2b062803263b853b863a853a8a58686b3a5b3b863b56360727032a4b9b3a963b853b863a853a864a7a3b673b632b6a5867386ba76b276827686b3a5b3b86376b2b3a963a8ba76b27686b3b56376b2b3a963a8))).map Grid.toRows)
private def box30654_3_gram3_run32 : Option (Grid 12) := box30654_3_gram3_run32Rows.map Grid.ofRows
private theorem box30654_3_gram3_run32_eq : (box30654_3_gram3_run0.bind (run row30654Orientation.signs 32 0x40324051504143a0324042304320437650b3a043b0727062a04260427032405142b764a7a2b632b654a6a5867386b4764376b27686b3a5b350b3a083b56376b2b062803263b853b863a853a8a58686b3a5b3b863b56360727032a4b9b3a963b853b863a853a864a7a3b673b632b6a5867386ba76b276827686b3a5b3b86376b2b3a963a8ba76b27686b3b56376b2b3a963a8)) = box30654_3_gram3_run32 := by decide +kernel

private def box30654_3_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram3_run32.bind (run row30654Orientation.signs 32 0x40324051504143a0324042304320437650b3a043b0727062a04260427032405142b764a7a2b632b654a6a5867386b4764376b27686b3a5b350b3a083b56376b2b062803263b853b863a853a8a58686b3a5b3))).map Grid.toRows)
private def box30654_3_gram3_run64 : Option (Grid 12) := box30654_3_gram3_run64Rows.map Grid.ofRows
private theorem box30654_3_gram3_run64_eq : (box30654_3_gram3_run32.bind (run row30654Orientation.signs 32 0x40324051504143a0324042304320437650b3a043b0727062a04260427032405142b764a7a2b632b654a6a5867386b4764376b27686b3a5b350b3a083b56376b2b062803263b853b863a853a8a58686b3a5b3)) = box30654_3_gram3_run64 := by decide +kernel

private def box30654_3_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram3_run64.bind (run row30654Orientation.signs 9 0x40324051504143a0324042304320437650b3))).map Grid.toRows)
private def box30654_3_gram3_run96 : Option (Grid 12) := box30654_3_gram3_run96Rows.map Grid.ofRows
private theorem box30654_3_gram3_run96_eq : (box30654_3_gram3_run64.bind (run row30654Orientation.signs 9 0x40324051504143a0324042304320437650b3)) = box30654_3_gram3_run96 := by decide +kernel

private theorem box30654_3_gram3_run : box30654_3_gram2_left.bind (run row30654Orientation.signs 105 0x40324051504143a0324042304320437650b3a043b0727062a04260427032405142b764a7a2b632b654a6a5867386b4764376b27686b3a5b350b3a083b56376b2b062803263b853b863a853a8a58686b3a5b3b863b56360727032a4b9b3a963b853b863a853a864a7a3b673b632b6a5867386ba76b276827686b3a5b3b86376b2b3a963a8ba76b27686b3b56376b2b3a963a8ba76b27686b376b2b462b3a963a864a7a3b6ba76b27686b376b2b3a963a8a3b6ba76b27686b376b2b3a963a886a7a3b6ba76b276a38476b2ba728476b2766472) = box30654_3_gram3_run96 :=
  run_from_eq row30654Orientation.signs 32 73 0x40324051504143a0324042304320437650b3a043b0727062a04260427032405142b764a7a2b632b654a6a5867386b4764376b27686b3a5b350b3a083b56376b2b062803263b853b863a853a8a58686b3a5b3b863b56360727032a4b9b3a963b853b863a853a864a7a3b673b632b6a5867386ba76b276827686b3a5b3b86376b2b3a963a8ba76b27686b3b56376b2b3a963a8ba76b27686b376b2b462b3a963a864a7a3b6ba76b27686b376b2b3a963a8a3b6ba76b27686b376b2b3a963a886a7a3b6ba76b276a38476b2ba728476b2766472 box30654_3_gram3_run0_eq (run_from_eq row30654Orientation.signs 32 41 0x40324051504143a0324042304320437650b3a043b0727062a04260427032405142b764a7a2b632b654a6a5867386b4764376b27686b3a5b350b3a083b56376b2b062803263b853b863a853a8a58686b3a5b3b863b56360727032a4b9b3a963b853b863a853a864a7a3b673b632b6a5867386ba76b276827686b3a5b3b86376b2b3a963a8ba76b27686b3b56376b2b3a963a8 box30654_3_gram3_run32_eq (run_from_eq row30654Orientation.signs 32 9 0x40324051504143a0324042304320437650b3a043b0727062a04260427032405142b764a7a2b632b654a6a5867386b4764376b27686b3a5b350b3a083b56376b2b062803263b853b863a853a8a58686b3a5b3 box30654_3_gram3_run64_eq (box30654_3_gram3_run96_eq)))

def box30654_3_gram3 : Tree 12 := .close 105 0x40324051504143a0324042304320437650b3a043b0727062a04260427032405142b764a7a2b632b654a6a5867386b4764376b27686b3a5b350b3a083b56376b2b062803263b853b863a853a8a58686b3a5b3b863b56360727032a4b9b3a963b853b863a853a864a7a3b673b632b6a5867386ba76b276827686b3a5b3b86376b2b3a963a8ba76b27686b3b56376b2b3a963a8ba76b27686b376b2b462b3a963a864a7a3b6ba76b27686b376b2b3a963a8a3b6ba76b27686b376b2b3a963a886a7a3b6ba76b276a38476b2ba728476b2766472
private theorem box30654_3_gram3_checked : box30654_3_gram3.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box30654_3_gram3_run (by decide +kernel)

private def box30654_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram2_right.bind (run row30654Orientation.signs 7 0xa384847664b7b46286a764a7b276))).map Grid.toRows)
private def box30654_3_gram4_run0 : Option (Grid 12) := box30654_3_gram4_run0Rows.map Grid.ofRows
private theorem box30654_3_gram4_run0_eq : (box30654_3_gram2_right.bind (run row30654Orientation.signs 7 0xa384847664b7b46286a764a7b276)) = box30654_3_gram4_run0 := by decide +kernel

private theorem box30654_3_gram4_run : box30654_3_gram2_right.bind (run row30654Orientation.signs 7 0xa384847664b7b46286a764a7b276) = box30654_3_gram4_run0 :=
  box30654_3_gram4_run0_eq

private def box30654_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram4_run0 0 0 6 8 (-152563145425375) false).map Grid.toRows)
private def box30654_3_gram4_left : Option (Grid 12) := box30654_3_gram4_leftRows.map Grid.ofRows
private theorem box30654_3_gram4_left_eq : splitChild? row30654Orientation.signs box30654_3_gram4_run0 0 0 6 8 (-152563145425375) false = box30654_3_gram4_left := by decide +kernel

private def box30654_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram4_run0 0 0 6 8 (-152563145425375) true).map Grid.toRows)
private def box30654_3_gram4_right : Option (Grid 12) := box30654_3_gram4_rightRows.map Grid.ofRows
private theorem box30654_3_gram4_right_eq : splitChild? row30654Orientation.signs box30654_3_gram4_run0 0 0 6 8 (-152563145425375) true = box30654_3_gram4_right := by decide +kernel

private def box30654_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram4_left.bind (run row30654Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30654_3_gram5_run0 : Option (Grid 12) := box30654_3_gram5_run0Rows.map Grid.ofRows
private theorem box30654_3_gram5_run0_eq : (box30654_3_gram4_left.bind (run row30654Orientation.signs 1 0x8076)) = box30654_3_gram5_run0 := by decide +kernel

private theorem box30654_3_gram5_run : box30654_3_gram4_left.bind (run row30654Orientation.signs 1 0x8076) = box30654_3_gram5_run0 :=
  box30654_3_gram5_run0_eq

def box30654_3_gram5 : Tree 12 := .close 1 0x8076
private theorem box30654_3_gram5_checked : box30654_3_gram5.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box30654_3_gram5_run (by decide +kernel)

private def box30654_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram4_right.bind (run row30654Orientation.signs 19 0x437653a864b7a3b6b463ba53a3b6437663b853b87386b863b563ba5363a8a3b6ba5363a8a586))).map Grid.toRows)
private def box30654_3_gram6_run0 : Option (Grid 12) := box30654_3_gram6_run0Rows.map Grid.ofRows
private theorem box30654_3_gram6_run0_eq : (box30654_3_gram4_right.bind (run row30654Orientation.signs 19 0x437653a864b7a3b6b463ba53a3b6437663b853b87386b863b563ba5363a8a3b6ba5363a8a586)) = box30654_3_gram6_run0 := by decide +kernel

private theorem box30654_3_gram6_run : box30654_3_gram4_right.bind (run row30654Orientation.signs 19 0x437653a864b7a3b6b463ba53a3b6437663b853b87386b863b563ba5363a8a3b6ba5363a8a586) = box30654_3_gram6_run0 :=
  box30654_3_gram6_run0_eq

private def box30654_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram6_run0 0 0 6 7 (87492275760242) false).map Grid.toRows)
private def box30654_3_gram6_left : Option (Grid 12) := box30654_3_gram6_leftRows.map Grid.ofRows
private theorem box30654_3_gram6_left_eq : splitChild? row30654Orientation.signs box30654_3_gram6_run0 0 0 6 7 (87492275760242) false = box30654_3_gram6_left := by decide +kernel

private def box30654_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram6_run0 0 0 6 7 (87492275760242) true).map Grid.toRows)
private def box30654_3_gram6_right : Option (Grid 12) := box30654_3_gram6_rightRows.map Grid.ofRows
private theorem box30654_3_gram6_right_eq : splitChild? row30654Orientation.signs box30654_3_gram6_run0 0 0 6 7 (87492275760242) true = box30654_3_gram6_right := by decide +kernel

private def box30654_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram6_left.bind (run row30654Orientation.signs 2 0x96b8b276))).map Grid.toRows)
private def box30654_3_gram7_run0 : Option (Grid 12) := box30654_3_gram7_run0Rows.map Grid.ofRows
private theorem box30654_3_gram7_run0_eq : (box30654_3_gram6_left.bind (run row30654Orientation.signs 2 0x96b8b276)) = box30654_3_gram7_run0 := by decide +kernel

private theorem box30654_3_gram7_run : box30654_3_gram6_left.bind (run row30654Orientation.signs 2 0x96b8b276) = box30654_3_gram7_run0 :=
  box30654_3_gram7_run0_eq

private def box30654_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram7_run0 0 0 6 8 (-131805045693410) false).map Grid.toRows)
private def box30654_3_gram7_left : Option (Grid 12) := box30654_3_gram7_leftRows.map Grid.ofRows
private theorem box30654_3_gram7_left_eq : splitChild? row30654Orientation.signs box30654_3_gram7_run0 0 0 6 8 (-131805045693410) false = box30654_3_gram7_left := by decide +kernel

private def box30654_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram7_run0 0 0 6 8 (-131805045693410) true).map Grid.toRows)
private def box30654_3_gram7_right : Option (Grid 12) := box30654_3_gram7_rightRows.map Grid.ofRows
private theorem box30654_3_gram7_right_eq : splitChild? row30654Orientation.signs box30654_3_gram7_run0 0 0 6 8 (-131805045693410) true = box30654_3_gram7_right := by decide +kernel

private def box30654_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram7_left.bind (run row30654Orientation.signs 19 0xba95ba8595b395a3ba63b563a563ba5363b853b895a863a853a8a3b698a6ba86a586b386b863))).map Grid.toRows)
private def box30654_3_gram8_run0 : Option (Grid 12) := box30654_3_gram8_run0Rows.map Grid.ofRows
private theorem box30654_3_gram8_run0_eq : (box30654_3_gram7_left.bind (run row30654Orientation.signs 19 0xba95ba8595b395a3ba63b563a563ba5363b853b895a863a853a8a3b698a6ba86a586b386b863)) = box30654_3_gram8_run0 := by decide +kernel

private theorem box30654_3_gram8_run : box30654_3_gram7_left.bind (run row30654Orientation.signs 19 0xba95ba8595b395a3ba63b563a563ba5363b853b895a863a853a8a3b698a6ba86a586b386b863) = box30654_3_gram8_run0 :=
  box30654_3_gram8_run0_eq

def box30654_3_gram8 : Tree 12 := .close 19 0xba95ba8595b395a3ba63b563a563ba5363b853b895a863a853a8a3b698a6ba86a586b386b863
private theorem box30654_3_gram8_checked : box30654_3_gram8.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box30654_3_gram8_run (by decide +kernel)

private def box30654_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram7_right.bind (run row30654Orientation.signs 32 0x9182914281428421213084b992b632b698a681b531b5b194b8639863b395917571547563b46354b9b3a996b895b863b853b896a897b673b698a6b5a695a6b395ba85b8639863b563b463ba53b3a996b863b853b896a8a3b698a6b5a695a64376b395ba85986396b863b896a898a6b5a695a6b8639863ba5396b896a8a3b698a6b5a69863b3a996b853b896a864b7b8639863b463ba5363a853a898a675a6ba86a586a386738684768276))).map Grid.toRows)
private def box30654_3_gram9_run0 : Option (Grid 12) := box30654_3_gram9_run0Rows.map Grid.ofRows
private theorem box30654_3_gram9_run0_eq : (box30654_3_gram7_right.bind (run row30654Orientation.signs 32 0x9182914281428421213084b992b632b698a681b531b5b194b8639863b395917571547563b46354b9b3a996b895b863b853b896a897b673b698a6b5a695a6b395ba85b8639863b563b463ba53b3a996b863b853b896a8a3b698a6b5a695a64376b395ba85986396b863b896a898a6b5a695a6b8639863ba5396b896a8a3b698a6b5a69863b3a996b853b896a864b7b8639863b463ba5363a853a898a675a6ba86a586a386738684768276)) = box30654_3_gram9_run0 := by decide +kernel

private def box30654_3_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram9_run0.bind (run row30654Orientation.signs 32 0x9182914281428421213084b992b632b698a681b531b5b194b8639863b395917571547563b46354b9b3a996b895b863b853b896a897b673b698a6b5a695a6b395ba85b8639863b563b463ba53b3a996b863b853b896a8a3b698a6b5a695a64376b395ba85986396b863b8))).map Grid.toRows)
private def box30654_3_gram9_run32 : Option (Grid 12) := box30654_3_gram9_run32Rows.map Grid.ofRows
private theorem box30654_3_gram9_run32_eq : (box30654_3_gram9_run0.bind (run row30654Orientation.signs 32 0x9182914281428421213084b992b632b698a681b531b5b194b8639863b395917571547563b46354b9b3a996b895b863b853b896a897b673b698a6b5a695a6b395ba85b8639863b563b463ba53b3a996b863b853b896a8a3b698a6b5a695a64376b395ba85986396b863b8)) = box30654_3_gram9_run32 := by decide +kernel

private def box30654_3_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram9_run32.bind (run row30654Orientation.signs 21 0x9182914281428421213084b992b632b698a681b531b5b194b8639863b395917571547563b46354b9b3a9))).map Grid.toRows)
private def box30654_3_gram9_run64 : Option (Grid 12) := box30654_3_gram9_run64Rows.map Grid.ofRows
private theorem box30654_3_gram9_run64_eq : (box30654_3_gram9_run32.bind (run row30654Orientation.signs 21 0x9182914281428421213084b992b632b698a681b531b5b194b8639863b395917571547563b46354b9b3a9)) = box30654_3_gram9_run64 := by decide +kernel

private theorem box30654_3_gram9_run : box30654_3_gram7_right.bind (run row30654Orientation.signs 85 0x9182914281428421213084b992b632b698a681b531b5b194b8639863b395917571547563b46354b9b3a996b895b863b853b896a897b673b698a6b5a695a6b395ba85b8639863b563b463ba53b3a996b863b853b896a8a3b698a6b5a695a64376b395ba85986396b863b896a898a6b5a695a6b8639863ba5396b896a8a3b698a6b5a69863b3a996b853b896a864b7b8639863b463ba5363a853a898a675a6ba86a586a386738684768276) = box30654_3_gram9_run64 :=
  run_from_eq row30654Orientation.signs 32 53 0x9182914281428421213084b992b632b698a681b531b5b194b8639863b395917571547563b46354b9b3a996b895b863b853b896a897b673b698a6b5a695a6b395ba85b8639863b563b463ba53b3a996b863b853b896a8a3b698a6b5a695a64376b395ba85986396b863b896a898a6b5a695a6b8639863ba5396b896a8a3b698a6b5a69863b3a996b853b896a864b7b8639863b463ba5363a853a898a675a6ba86a586a386738684768276 box30654_3_gram9_run0_eq (run_from_eq row30654Orientation.signs 32 21 0x9182914281428421213084b992b632b698a681b531b5b194b8639863b395917571547563b46354b9b3a996b895b863b853b896a897b673b698a6b5a695a6b395ba85b8639863b563b463ba53b3a996b863b853b896a8a3b698a6b5a695a64376b395ba85986396b863b8 box30654_3_gram9_run32_eq (box30654_3_gram9_run64_eq))

def box30654_3_gram9 : Tree 12 := .close 85 0x9182914281428421213084b992b632b698a681b531b5b194b8639863b395917571547563b46354b9b3a996b895b863b853b896a897b673b698a6b5a695a6b395ba85b8639863b563b463ba53b3a996b863b853b896a8a3b698a6b5a695a64376b395ba85986396b863b896a898a6b5a695a6b8639863ba5396b896a8a3b698a6b5a69863b3a996b853b896a864b7b8639863b463ba5363a853a898a675a6ba86a586a386738684768276
private theorem box30654_3_gram9_checked : box30654_3_gram9.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box30654_3_gram9_run (by decide +kernel)

def box30654_3_gram7 : Tree 12 := .split 2 0x96b8b276 6 8 (-131805045693410) box30654_3_gram8 box30654_3_gram9
private theorem box30654_3_gram7_checked : box30654_3_gram7.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box30654_3_gram7_run box30654_3_gram7_left_eq box30654_3_gram7_right_eq box30654_3_gram8_checked box30654_3_gram9_checked

private def box30654_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram6_right.bind (run row30654Orientation.signs 32 0xa0424051504150b3a093904340a2b082b0628073a043604370624051a3647364a093546390436043405143878476b5635463a4b964b742b743878476b462b3a964b764a7a2b67386ba76b2768276b463))).map Grid.toRows)
private def box30654_3_gram10_run0 : Option (Grid 12) := box30654_3_gram10_run0Rows.map Grid.ofRows
private theorem box30654_3_gram10_run0_eq : (box30654_3_gram6_right.bind (run row30654Orientation.signs 32 0xa0424051504150b3a093904340a2b082b0628073a043604370624051a3647364a093546390436043405143878476b5635463a4b964b742b743878476b462b3a964b764a7a2b67386ba76b2768276b463)) = box30654_3_gram10_run0 := by decide +kernel

private def box30654_3_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram10_run0.bind (run row30654Orientation.signs 8 0xa0424051504150b3a093904340a2b082))).map Grid.toRows)
private def box30654_3_gram10_run32 : Option (Grid 12) := box30654_3_gram10_run32Rows.map Grid.ofRows
private theorem box30654_3_gram10_run32_eq : (box30654_3_gram10_run0.bind (run row30654Orientation.signs 8 0xa0424051504150b3a093904340a2b082)) = box30654_3_gram10_run32 := by decide +kernel

private theorem box30654_3_gram10_run : box30654_3_gram6_right.bind (run row30654Orientation.signs 40 0xa0424051504150b3a093904340a2b082b0628073a043604370624051a3647364a093546390436043405143878476b5635463a4b964b742b743878476b462b3a964b764a7a2b67386ba76b2768276b463) = box30654_3_gram10_run32 :=
  run_from_eq row30654Orientation.signs 32 8 0xa0424051504150b3a093904340a2b082b0628073a043604370624051a3647364a093546390436043405143878476b5635463a4b964b742b743878476b462b3a964b764a7a2b67386ba76b2768276b463 box30654_3_gram10_run0_eq (box30654_3_gram10_run32_eq)

def box30654_3_gram10 : Tree 12 := .close 40 0xa0424051504150b3a093904340a2b082b0628073a043604370624051a3647364a093546390436043405143878476b5635463a4b964b742b743878476b462b3a964b764a7a2b67386ba76b2768276b463
private theorem box30654_3_gram10_checked : box30654_3_gram10.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box30654_3_gram10_run (by decide +kernel)

def box30654_3_gram6 : Tree 12 := .split 19 0x437653a864b7a3b6b463ba53a3b6437663b853b87386b863b563ba5363a8a3b6ba5363a8a586 6 7 (87492275760242) box30654_3_gram7 box30654_3_gram10
private theorem box30654_3_gram6_checked : box30654_3_gram6.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box30654_3_gram6_run box30654_3_gram6_left_eq box30654_3_gram6_right_eq box30654_3_gram7_checked box30654_3_gram10_checked

def box30654_3_gram4 : Tree 12 := .split 7 0xa384847664b7b46286a764a7b276 6 8 (-152563145425375) box30654_3_gram5 box30654_3_gram6
private theorem box30654_3_gram4_checked : box30654_3_gram4.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box30654_3_gram4_run box30654_3_gram4_left_eq box30654_3_gram4_right_eq box30654_3_gram5_checked box30654_3_gram6_checked

def box30654_3_gram2 : Tree 12 := .split 3 0x63b863a88165 6 7 (63937605559042) box30654_3_gram3 box30654_3_gram4
theorem box30654_3_gram2_checked : box30654_3_gram2.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box30654_3_gram2_run box30654_3_gram2_left_eq box30654_3_gram2_right_eq box30654_3_gram3_checked box30654_3_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
