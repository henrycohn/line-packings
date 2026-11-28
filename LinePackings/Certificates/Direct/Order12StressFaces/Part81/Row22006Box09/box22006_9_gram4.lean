module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box09.Bounds

/-! # Gram checks for row 22006 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22006_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram0_right.bind (run row22006Orientation.signs 19 0x321082532153502121303210215321303210215321303210215321303210a8b7215321303210))).map Grid.toRows)
private def box22006_9_gram4_run0 : Option (Grid 12) := box22006_9_gram4_run0Rows.map Grid.ofRows
private theorem box22006_9_gram4_run0_eq : (box22006_9_gram0_right.bind (run row22006Orientation.signs 19 0x321082532153502121303210215321303210215321303210215321303210a8b7215321303210)) = box22006_9_gram4_run0 := by decide +kernel

private theorem box22006_9_gram4_run : box22006_9_gram0_right.bind (run row22006Orientation.signs 19 0x321082532153502121303210215321303210215321303210215321303210a8b7215321303210) = box22006_9_gram4_run0 :=
  box22006_9_gram4_run0_eq

private def box22006_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_9_gram4_run0 0 0 6 11 (97617380831736) false).map Grid.toRows)
private def box22006_9_gram4_left : Option (Grid 12) := box22006_9_gram4_leftRows.map Grid.ofRows
private theorem box22006_9_gram4_left_eq : splitChild? row22006Orientation.signs box22006_9_gram4_run0 0 0 6 11 (97617380831736) false = box22006_9_gram4_left := by decide +kernel

private def box22006_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_9_gram4_run0 0 0 6 11 (97617380831736) true).map Grid.toRows)
private def box22006_9_gram4_right : Option (Grid 12) := box22006_9_gram4_rightRows.map Grid.ofRows
private theorem box22006_9_gram4_right_eq : splitChild? row22006Orientation.signs box22006_9_gram4_run0 0 0 6 11 (97617380831736) true = box22006_9_gram4_right := by decide +kernel

private theorem box22006_9_gram5_run : box22006_9_gram4_left.bind (run row22006Orientation.signs 0 0x0) = box22006_9_gram4_left :=
  run_from_zero row22006Orientation.signs 0 box22006_9_gram4_left

private def box22006_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_9_gram4_left 0 0 7 11 (-70761308236843) false).map Grid.toRows)
private def box22006_9_gram5_left : Option (Grid 12) := box22006_9_gram5_leftRows.map Grid.ofRows
private theorem box22006_9_gram5_left_eq : splitChild? row22006Orientation.signs box22006_9_gram4_left 0 0 7 11 (-70761308236843) false = box22006_9_gram5_left := by decide +kernel

private def box22006_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_9_gram4_left 0 0 7 11 (-70761308236843) true).map Grid.toRows)
private def box22006_9_gram5_right : Option (Grid 12) := box22006_9_gram5_rightRows.map Grid.ofRows
private theorem box22006_9_gram5_right_eq : splitChild? row22006Orientation.signs box22006_9_gram4_left 0 0 7 11 (-70761308236843) true = box22006_9_gram5_right := by decide +kernel

private theorem box22006_9_gram6_run : box22006_9_gram5_left.bind (run row22006Orientation.signs 0 0x0) = box22006_9_gram5_left :=
  run_from_zero row22006Orientation.signs 0 box22006_9_gram5_left

private def box22006_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_9_gram5_left 0 0 6 11 (61556675618417) false).map Grid.toRows)
private def box22006_9_gram6_left : Option (Grid 12) := box22006_9_gram6_leftRows.map Grid.ofRows
private theorem box22006_9_gram6_left_eq : splitChild? row22006Orientation.signs box22006_9_gram5_left 0 0 6 11 (61556675618417) false = box22006_9_gram6_left := by decide +kernel

private def box22006_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_9_gram5_left 0 0 6 11 (61556675618417) true).map Grid.toRows)
private def box22006_9_gram6_right : Option (Grid 12) := box22006_9_gram6_rightRows.map Grid.ofRows
private theorem box22006_9_gram6_right_eq : splitChild? row22006Orientation.signs box22006_9_gram5_left 0 0 6 11 (61556675618417) true = box22006_9_gram6_right := by decide +kernel

private def box22006_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram6_left.bind (run row22006Orientation.signs 1 0xb096))).map Grid.toRows)
private def box22006_9_gram7_run0 : Option (Grid 12) := box22006_9_gram7_run0Rows.map Grid.ofRows
private theorem box22006_9_gram7_run0_eq : (box22006_9_gram6_left.bind (run row22006Orientation.signs 1 0xb096)) = box22006_9_gram7_run0 := by decide +kernel

private theorem box22006_9_gram7_run : box22006_9_gram6_left.bind (run row22006Orientation.signs 1 0xb096) = box22006_9_gram7_run0 :=
  box22006_9_gram7_run0_eq

private def box22006_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_9_gram7_run0 0 0 7 11 (-93393977152715) false).map Grid.toRows)
private def box22006_9_gram7_left : Option (Grid 12) := box22006_9_gram7_leftRows.map Grid.ofRows
private theorem box22006_9_gram7_left_eq : splitChild? row22006Orientation.signs box22006_9_gram7_run0 0 0 7 11 (-93393977152715) false = box22006_9_gram7_left := by decide +kernel

private def box22006_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_9_gram7_run0 0 0 7 11 (-93393977152715) true).map Grid.toRows)
private def box22006_9_gram7_right : Option (Grid 12) := box22006_9_gram7_rightRows.map Grid.ofRows
private theorem box22006_9_gram7_right_eq : splitChild? row22006Orientation.signs box22006_9_gram7_run0 0 0 7 11 (-93393977152715) true = box22006_9_gram7_right := by decide +kernel

private def box22006_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram7_left.bind (run row22006Orientation.signs 9 0x74bab460b086b083b38773b8a8b786b7b397))).map Grid.toRows)
private def box22006_9_gram8_run0 : Option (Grid 12) := box22006_9_gram8_run0Rows.map Grid.ofRows
private theorem box22006_9_gram8_run0_eq : (box22006_9_gram7_left.bind (run row22006Orientation.signs 9 0x74bab460b086b083b38773b8a8b786b7b397)) = box22006_9_gram8_run0 := by decide +kernel

private theorem box22006_9_gram8_run : box22006_9_gram7_left.bind (run row22006Orientation.signs 9 0x74bab460b086b083b38773b8a8b786b7b397) = box22006_9_gram8_run0 :=
  box22006_9_gram8_run0_eq

private def box22006_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_9_gram8_run0 0 0 6 11 (43526323011757) false).map Grid.toRows)
private def box22006_9_gram8_left : Option (Grid 12) := box22006_9_gram8_leftRows.map Grid.ofRows
private theorem box22006_9_gram8_left_eq : splitChild? row22006Orientation.signs box22006_9_gram8_run0 0 0 6 11 (43526323011757) false = box22006_9_gram8_left := by decide +kernel

private def box22006_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_9_gram8_run0 0 0 6 11 (43526323011757) true).map Grid.toRows)
private def box22006_9_gram8_right : Option (Grid 12) := box22006_9_gram8_rightRows.map Grid.ofRows
private theorem box22006_9_gram8_right_eq : splitChild? row22006Orientation.signs box22006_9_gram8_run0 0 0 6 11 (43526323011757) true = box22006_9_gram8_right := by decide +kernel

private def box22006_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram8_left.bind (run row22006Orientation.signs 21 0x824182402130321084a721b6b196b18642766184846084ba74ba86b7b4a784b674b680b6b096b276b460))).map Grid.toRows)
private def box22006_9_gram9_run0 : Option (Grid 12) := box22006_9_gram9_run0Rows.map Grid.ofRows
private theorem box22006_9_gram9_run0_eq : (box22006_9_gram8_left.bind (run row22006Orientation.signs 21 0x824182402130321084a721b6b196b18642766184846084ba74ba86b7b4a784b674b680b6b096b276b460)) = box22006_9_gram9_run0 := by decide +kernel

private theorem box22006_9_gram9_run : box22006_9_gram8_left.bind (run row22006Orientation.signs 21 0x824182402130321084a721b6b196b18642766184846084ba74ba86b7b4a784b674b680b6b096b276b460) = box22006_9_gram9_run0 :=
  box22006_9_gram9_run0_eq

def box22006_9_gram9 : Tree 12 := .close 21 0x824182402130321084a721b6b196b18642766184846084ba74ba86b7b4a784b674b680b6b096b276b460
private theorem box22006_9_gram9_checked : box22006_9_gram9.checkToFrom row22006Orientation.signs (fun _ => false) box22006_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box22006_9_gram9_run (by decide +kernel)

private def box22006_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram8_right.bind (run row22006Orientation.signs 32 0x824184212130321084a774b682b6218642766184b4608460824074ba86a784a774b6b08642768064b460846074baa6b774b682b6b0868064b460a6b886b784a784b674b6b086b276))).map Grid.toRows)
private def box22006_9_gram10_run0 : Option (Grid 12) := box22006_9_gram10_run0Rows.map Grid.ofRows
private theorem box22006_9_gram10_run0_eq : (box22006_9_gram8_right.bind (run row22006Orientation.signs 32 0x824184212130321084a774b682b6218642766184b4608460824074ba86a784a774b6b08642768064b460846074baa6b774b682b6b0868064b460a6b886b784a784b674b6b086b276)) = box22006_9_gram10_run0 := by decide +kernel

private def box22006_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram10_run0.bind (run row22006Orientation.signs 4 0x8241842121303210))).map Grid.toRows)
private def box22006_9_gram10_run32 : Option (Grid 12) := box22006_9_gram10_run32Rows.map Grid.ofRows
private theorem box22006_9_gram10_run32_eq : (box22006_9_gram10_run0.bind (run row22006Orientation.signs 4 0x8241842121303210)) = box22006_9_gram10_run32 := by decide +kernel

private theorem box22006_9_gram10_run : box22006_9_gram8_right.bind (run row22006Orientation.signs 36 0x824184212130321084a774b682b6218642766184b4608460824074ba86a784a774b6b08642768064b460846074baa6b774b682b6b0868064b460a6b886b784a784b674b6b086b276) = box22006_9_gram10_run32 :=
  run_from_eq row22006Orientation.signs 32 4 0x824184212130321084a774b682b6218642766184b4608460824074ba86a784a774b6b08642768064b460846074baa6b774b682b6b0868064b460a6b886b784a784b674b6b086b276 box22006_9_gram10_run0_eq (box22006_9_gram10_run32_eq)

def box22006_9_gram10 : Tree 12 := .close 36 0x824184212130321084a774b682b6218642766184b4608460824074ba86a784a774b6b08642768064b460846074baa6b774b682b6b0868064b460a6b886b784a784b674b6b086b276
private theorem box22006_9_gram10_checked : box22006_9_gram10.checkToFrom row22006Orientation.signs (fun _ => false) box22006_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box22006_9_gram10_run (by decide +kernel)

def box22006_9_gram8 : Tree 12 := .split 9 0x74bab460b086b083b38773b8a8b786b7b397 6 11 (43526323011757) box22006_9_gram9 box22006_9_gram10
private theorem box22006_9_gram8_checked : box22006_9_gram8.checkToFrom row22006Orientation.signs (fun _ => false) box22006_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box22006_9_gram8_run box22006_9_gram8_left_eq box22006_9_gram8_right_eq box22006_9_gram9_checked box22006_9_gram10_checked

private def box22006_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram7_right.bind (run row22006Orientation.signs 5 0xb086b062a6b8a8b7b276))).map Grid.toRows)
private def box22006_9_gram11_run0 : Option (Grid 12) := box22006_9_gram11_run0Rows.map Grid.ofRows
private theorem box22006_9_gram11_run0_eq : (box22006_9_gram7_right.bind (run row22006Orientation.signs 5 0xb086b062a6b8a8b7b276)) = box22006_9_gram11_run0 := by decide +kernel

private theorem box22006_9_gram11_run : box22006_9_gram7_right.bind (run row22006Orientation.signs 5 0xb086b062a6b8a8b7b276) = box22006_9_gram11_run0 :=
  box22006_9_gram11_run0_eq

private def box22006_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_9_gram11_run0 0 0 6 11 (43526323011757) false).map Grid.toRows)
private def box22006_9_gram11_left : Option (Grid 12) := box22006_9_gram11_leftRows.map Grid.ofRows
private theorem box22006_9_gram11_left_eq : splitChild? row22006Orientation.signs box22006_9_gram11_run0 0 0 6 11 (43526323011757) false = box22006_9_gram11_left := by decide +kernel

private def box22006_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_9_gram11_run0 0 0 6 11 (43526323011757) true).map Grid.toRows)
private def box22006_9_gram11_right : Option (Grid 12) := box22006_9_gram11_rightRows.map Grid.ofRows
private theorem box22006_9_gram11_right_eq : splitChild? row22006Orientation.signs box22006_9_gram11_run0 0 0 6 11 (43526323011757) true = box22006_9_gram11_right := by decide +kernel

private def box22006_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram11_left.bind (run row22006Orientation.signs 32 0x8432824143212130321084bab4a7427621848460742084ba74bab4a784a782b6427660727042b460742074ba86a74276b062b460742074baa6b770b6b096b086b276b460))).map Grid.toRows)
private def box22006_9_gram12_run0 : Option (Grid 12) := box22006_9_gram12_run0Rows.map Grid.ofRows
private theorem box22006_9_gram12_run0_eq : (box22006_9_gram11_left.bind (run row22006Orientation.signs 32 0x8432824143212130321084bab4a7427621848460742084ba74bab4a784a782b6427660727042b460742074ba86a74276b062b460742074baa6b770b6b096b086b276b460)) = box22006_9_gram12_run0 := by decide +kernel

private def box22006_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram12_run0.bind (run row22006Orientation.signs 2 0x84328241))).map Grid.toRows)
private def box22006_9_gram12_run32 : Option (Grid 12) := box22006_9_gram12_run32Rows.map Grid.ofRows
private theorem box22006_9_gram12_run32_eq : (box22006_9_gram12_run0.bind (run row22006Orientation.signs 2 0x84328241)) = box22006_9_gram12_run32 := by decide +kernel

private theorem box22006_9_gram12_run : box22006_9_gram11_left.bind (run row22006Orientation.signs 34 0x8432824143212130321084bab4a7427621848460742084ba74bab4a784a782b6427660727042b460742074ba86a74276b062b460742074baa6b770b6b096b086b276b460) = box22006_9_gram12_run32 :=
  run_from_eq row22006Orientation.signs 32 2 0x8432824143212130321084bab4a7427621848460742084ba74bab4a784a782b6427660727042b460742074ba86a74276b062b460742074baa6b770b6b096b086b276b460 box22006_9_gram12_run0_eq (box22006_9_gram12_run32_eq)

def box22006_9_gram12 : Tree 12 := .close 34 0x8432824143212130321084bab4a7427621848460742084ba74bab4a784a782b6427660727042b460742074ba86a74276b062b460742074baa6b770b6b096b086b276b460
private theorem box22006_9_gram12_checked : box22006_9_gram12.checkToFrom row22006Orientation.signs (fun _ => false) box22006_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box22006_9_gram12_run (by decide +kernel)

private def box22006_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram11_right.bind (run row22006Orientation.signs 13 0x4276742074bab46070b6b08680b6b08686a7b06565b2a6b7b276))).map Grid.toRows)
private def box22006_9_gram13_run0 : Option (Grid 12) := box22006_9_gram13_run0Rows.map Grid.ofRows
private theorem box22006_9_gram13_run0_eq : (box22006_9_gram11_right.bind (run row22006Orientation.signs 13 0x4276742074bab46070b6b08680b6b08686a7b06565b2a6b7b276)) = box22006_9_gram13_run0 := by decide +kernel

private theorem box22006_9_gram13_run : box22006_9_gram11_right.bind (run row22006Orientation.signs 13 0x4276742074bab46070b6b08680b6b08686a7b06565b2a6b7b276) = box22006_9_gram13_run0 :=
  box22006_9_gram13_run0_eq

private def box22006_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_9_gram13_run0 0 0 7 11 (-82077642694779) false).map Grid.toRows)
private def box22006_9_gram13_left : Option (Grid 12) := box22006_9_gram13_leftRows.map Grid.ofRows
private theorem box22006_9_gram13_left_eq : splitChild? row22006Orientation.signs box22006_9_gram13_run0 0 0 7 11 (-82077642694779) false = box22006_9_gram13_left := by decide +kernel

private def box22006_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_9_gram13_run0 0 0 7 11 (-82077642694779) true).map Grid.toRows)
private def box22006_9_gram13_right : Option (Grid 12) := box22006_9_gram13_rightRows.map Grid.ofRows
private theorem box22006_9_gram13_right_eq : splitChild? row22006Orientation.signs box22006_9_gram13_run0 0 0 7 11 (-82077642694779) true = box22006_9_gram13_right := by decide +kernel

private def box22006_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram13_left.bind (run row22006Orientation.signs 32 0xa842843282618241842143212130321084a77486218682764276618484a26182842121307420321086a72186a2764276618484a2846074baa8b7a6b786b782b784a774b6))).map Grid.toRows)
private def box22006_9_gram14_run0 : Option (Grid 12) := box22006_9_gram14_run0Rows.map Grid.ofRows
private theorem box22006_9_gram14_run0_eq : (box22006_9_gram13_left.bind (run row22006Orientation.signs 32 0xa842843282618241842143212130321084a77486218682764276618484a26182842121307420321086a72186a2764276618484a2846074baa8b7a6b786b782b784a774b6)) = box22006_9_gram14_run0 := by decide +kernel

private def box22006_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram14_run0.bind (run row22006Orientation.signs 2 0xa8428432))).map Grid.toRows)
private def box22006_9_gram14_run32 : Option (Grid 12) := box22006_9_gram14_run32Rows.map Grid.ofRows
private theorem box22006_9_gram14_run32_eq : (box22006_9_gram14_run0.bind (run row22006Orientation.signs 2 0xa8428432)) = box22006_9_gram14_run32 := by decide +kernel

private theorem box22006_9_gram14_run : box22006_9_gram13_left.bind (run row22006Orientation.signs 34 0xa842843282618241842143212130321084a77486218682764276618484a26182842121307420321086a72186a2764276618484a2846074baa8b7a6b786b782b784a774b6) = box22006_9_gram14_run32 :=
  run_from_eq row22006Orientation.signs 32 2 0xa842843282618241842143212130321084a77486218682764276618484a26182842121307420321086a72186a2764276618484a2846074baa8b7a6b786b782b784a774b6 box22006_9_gram14_run0_eq (box22006_9_gram14_run32_eq)

def box22006_9_gram14 : Tree 12 := .close 34 0xa842843282618241842143212130321084a77486218682764276618484a26182842121307420321086a72186a2764276618484a2846074baa8b7a6b786b782b784a774b6
private theorem box22006_9_gram14_checked : box22006_9_gram14.checkToFrom row22006Orientation.signs (fun _ => false) box22006_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box22006_9_gram14_run (by decide +kernel)

private def box22006_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram13_right.bind (run row22006Orientation.signs 32 0xa083a04343a2a382a342a042804282414231403184214321213032102186a086427661a4806484a243a260a2a382a18221307420321086a774a62186a27642766184a06484a2a0628460742084baa3b8a8b7a6b786b782b7a097b27642767420))).map Grid.toRows)
private def box22006_9_gram15_run0 : Option (Grid 12) := box22006_9_gram15_run0Rows.map Grid.ofRows
private theorem box22006_9_gram15_run0_eq : (box22006_9_gram13_right.bind (run row22006Orientation.signs 32 0xa083a04343a2a382a342a042804282414231403184214321213032102186a086427661a4806484a243a260a2a382a18221307420321086a774a62186a27642766184a06484a2a0628460742084baa3b8a8b7a6b786b782b7a097b27642767420)) = box22006_9_gram15_run0 := by decide +kernel

private def box22006_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram15_run0.bind (run row22006Orientation.signs 16 0xa083a04343a2a382a342a042804282414231403184214321213032102186a086))).map Grid.toRows)
private def box22006_9_gram15_run32 : Option (Grid 12) := box22006_9_gram15_run32Rows.map Grid.ofRows
private theorem box22006_9_gram15_run32_eq : (box22006_9_gram15_run0.bind (run row22006Orientation.signs 16 0xa083a04343a2a382a342a042804282414231403184214321213032102186a086)) = box22006_9_gram15_run32 := by decide +kernel

private theorem box22006_9_gram15_run : box22006_9_gram13_right.bind (run row22006Orientation.signs 48 0xa083a04343a2a382a342a042804282414231403184214321213032102186a086427661a4806484a243a260a2a382a18221307420321086a774a62186a27642766184a06484a2a0628460742084baa3b8a8b7a6b786b782b7a097b27642767420) = box22006_9_gram15_run32 :=
  run_from_eq row22006Orientation.signs 32 16 0xa083a04343a2a382a342a042804282414231403184214321213032102186a086427661a4806484a243a260a2a382a18221307420321086a774a62186a27642766184a06484a2a0628460742084baa3b8a8b7a6b786b782b7a097b27642767420 box22006_9_gram15_run0_eq (box22006_9_gram15_run32_eq)

def box22006_9_gram15 : Tree 12 := .close 48 0xa083a04343a2a382a342a042804282414231403184214321213032102186a086427661a4806484a243a260a2a382a18221307420321086a774a62186a27642766184a06484a2a0628460742084baa3b8a8b7a6b786b782b7a097b27642767420
private theorem box22006_9_gram15_checked : box22006_9_gram15.checkToFrom row22006Orientation.signs (fun _ => false) box22006_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box22006_9_gram15_run (by decide +kernel)

def box22006_9_gram13 : Tree 12 := .split 13 0x4276742074bab46070b6b08680b6b08686a7b06565b2a6b7b276 7 11 (-82077642694779) box22006_9_gram14 box22006_9_gram15
private theorem box22006_9_gram13_checked : box22006_9_gram13.checkToFrom row22006Orientation.signs (fun _ => false) box22006_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box22006_9_gram13_run box22006_9_gram13_left_eq box22006_9_gram13_right_eq box22006_9_gram14_checked box22006_9_gram15_checked

def box22006_9_gram11 : Tree 12 := .split 5 0xb086b062a6b8a8b7b276 6 11 (43526323011757) box22006_9_gram12 box22006_9_gram13
private theorem box22006_9_gram11_checked : box22006_9_gram11.checkToFrom row22006Orientation.signs (fun _ => false) box22006_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box22006_9_gram11_run box22006_9_gram11_left_eq box22006_9_gram11_right_eq box22006_9_gram12_checked box22006_9_gram13_checked

def box22006_9_gram7 : Tree 12 := .split 1 0xb096 7 11 (-93393977152715) box22006_9_gram8 box22006_9_gram11
private theorem box22006_9_gram7_checked : box22006_9_gram7.checkToFrom row22006Orientation.signs (fun _ => false) box22006_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box22006_9_gram7_run box22006_9_gram7_left_eq box22006_9_gram7_right_eq box22006_9_gram8_checked box22006_9_gram11_checked

private def box22006_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram6_right.bind (run row22006Orientation.signs 1 0x84b6))).map Grid.toRows)
private def box22006_9_gram16_run0 : Option (Grid 12) := box22006_9_gram16_run0Rows.map Grid.ofRows
private theorem box22006_9_gram16_run0_eq : (box22006_9_gram6_right.bind (run row22006Orientation.signs 1 0x84b6)) = box22006_9_gram16_run0 := by decide +kernel

private theorem box22006_9_gram16_run : box22006_9_gram6_right.bind (run row22006Orientation.signs 1 0x84b6) = box22006_9_gram16_run0 :=
  box22006_9_gram16_run0_eq

private def box22006_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_9_gram16_run0 0 0 7 11 (-93393977152715) false).map Grid.toRows)
private def box22006_9_gram16_left : Option (Grid 12) := box22006_9_gram16_leftRows.map Grid.ofRows
private theorem box22006_9_gram16_left_eq : splitChild? row22006Orientation.signs box22006_9_gram16_run0 0 0 7 11 (-93393977152715) false = box22006_9_gram16_left := by decide +kernel

private def box22006_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_9_gram16_run0 0 0 7 11 (-93393977152715) true).map Grid.toRows)
private def box22006_9_gram16_right : Option (Grid 12) := box22006_9_gram16_rightRows.map Grid.ofRows
private theorem box22006_9_gram16_right_eq : splitChild? row22006Orientation.signs box22006_9_gram16_run0 0 0 7 11 (-93393977152715) true = box22006_9_gram16_right := by decide +kernel

private def box22006_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram16_left.bind (run row22006Orientation.signs 10 0x61848460b083806484a7637273b8a8b7b39774b6))).map Grid.toRows)
private def box22006_9_gram17_run0 : Option (Grid 12) := box22006_9_gram17_run0Rows.map Grid.ofRows
private theorem box22006_9_gram17_run0_eq : (box22006_9_gram16_left.bind (run row22006Orientation.signs 10 0x61848460b083806484a7637273b8a8b7b39774b6)) = box22006_9_gram17_run0 := by decide +kernel

private theorem box22006_9_gram17_run : box22006_9_gram16_left.bind (run row22006Orientation.signs 10 0x61848460b083806484a7637273b8a8b7b39774b6) = box22006_9_gram17_run0 :=
  box22006_9_gram17_run0_eq

private def box22006_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_9_gram17_run0 0 0 6 11 (79587028225076) false).map Grid.toRows)
private def box22006_9_gram17_left : Option (Grid 12) := box22006_9_gram17_leftRows.map Grid.ofRows
private theorem box22006_9_gram17_left_eq : splitChild? row22006Orientation.signs box22006_9_gram17_run0 0 0 6 11 (79587028225076) false = box22006_9_gram17_left := by decide +kernel

private def box22006_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_9_gram17_run0 0 0 6 11 (79587028225076) true).map Grid.toRows)
private def box22006_9_gram17_right : Option (Grid 12) := box22006_9_gram17_rightRows.map Grid.ofRows
private theorem box22006_9_gram17_right_eq : splitChild? row22006Orientation.signs box22006_9_gram17_run0 0 0 6 11 (79587028225076) true = box22006_9_gram17_right := by decide +kernel

private def box22006_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram17_left.bind (run row22006Orientation.signs 5 0x429684a774b692b6b276))).map Grid.toRows)
private def box22006_9_gram18_run0 : Option (Grid 12) := box22006_9_gram18_run0Rows.map Grid.ofRows
private theorem box22006_9_gram18_run0_eq : (box22006_9_gram17_left.bind (run row22006Orientation.signs 5 0x429684a774b692b6b276)) = box22006_9_gram18_run0 := by decide +kernel

private theorem box22006_9_gram18_run : box22006_9_gram17_left.bind (run row22006Orientation.signs 5 0x429684a774b692b6b276) = box22006_9_gram18_run0 :=
  box22006_9_gram18_run0_eq

private def box22006_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_9_gram18_run0 0 0 7 11 (-104710311610651) false).map Grid.toRows)
private def box22006_9_gram18_left : Option (Grid 12) := box22006_9_gram18_leftRows.map Grid.ofRows
private theorem box22006_9_gram18_left_eq : splitChild? row22006Orientation.signs box22006_9_gram18_run0 0 0 7 11 (-104710311610651) false = box22006_9_gram18_left := by decide +kernel

private def box22006_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_9_gram18_run0 0 0 7 11 (-104710311610651) true).map Grid.toRows)
private def box22006_9_gram18_right : Option (Grid 12) := box22006_9_gram18_rightRows.map Grid.ofRows
private theorem box22006_9_gram18_right_eq : splitChild? row22006Orientation.signs box22006_9_gram18_run0 0 0 7 11 (-104710311610651) true = box22006_9_gram18_right := by decide +kernel

private def box22006_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram18_left.bind (run row22006Orientation.signs 22 0x81528142428182414231842182402130321084a7427682a421a4806443a2a13274baa3b8a8b7b397b38774b6))).map Grid.toRows)
private def box22006_9_gram19_run0 : Option (Grid 12) := box22006_9_gram19_run0Rows.map Grid.ofRows
private theorem box22006_9_gram19_run0_eq : (box22006_9_gram18_left.bind (run row22006Orientation.signs 22 0x81528142428182414231842182402130321084a7427682a421a4806443a2a13274baa3b8a8b7b397b38774b6)) = box22006_9_gram19_run0 := by decide +kernel

private theorem box22006_9_gram19_run : box22006_9_gram18_left.bind (run row22006Orientation.signs 22 0x81528142428182414231842182402130321084a7427682a421a4806443a2a13274baa3b8a8b7b397b38774b6) = box22006_9_gram19_run0 :=
  box22006_9_gram19_run0_eq

def box22006_9_gram19 : Tree 12 := .close 22 0x81528142428182414231842182402130321084a7427682a421a4806443a2a13274baa3b8a8b7b397b38774b6
private theorem box22006_9_gram19_checked : box22006_9_gram19.checkToFrom row22006Orientation.signs (fun _ => false) box22006_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box22006_9_gram19_run (by decide +kernel)

private def box22006_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram18_right.bind (run row22006Orientation.signs 32 0x74b994b874b8b4a784a774624231842182402130321084ba74bab4a774b674a6429621a443a24231b460946021303210a6b7a29782b6b096a18621a461848064908343a2b042a1328460a6b8a3b8a9b7a8b798b7a6b786b798a7b4a7b397a39797b692b6b276))).map Grid.toRows)
private def box22006_9_gram20_run0 : Option (Grid 12) := box22006_9_gram20_run0Rows.map Grid.ofRows
private theorem box22006_9_gram20_run0_eq : (box22006_9_gram18_right.bind (run row22006Orientation.signs 32 0x74b994b874b8b4a784a774624231842182402130321084ba74bab4a774b674a6429621a443a24231b460946021303210a6b7a29782b6b096a18621a461848064908343a2b042a1328460a6b8a3b8a9b7a8b798b7a6b786b798a7b4a7b397a39797b692b6b276)) = box22006_9_gram20_run0 := by decide +kernel

private def box22006_9_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram20_run0.bind (run row22006Orientation.signs 19 0x74b994b874b8b4a784a774624231842182402130321084ba74bab4a774b674a6429621a443a2))).map Grid.toRows)
private def box22006_9_gram20_run32 : Option (Grid 12) := box22006_9_gram20_run32Rows.map Grid.ofRows
private theorem box22006_9_gram20_run32_eq : (box22006_9_gram20_run0.bind (run row22006Orientation.signs 19 0x74b994b874b8b4a784a774624231842182402130321084ba74bab4a774b674a6429621a443a2)) = box22006_9_gram20_run32 := by decide +kernel

private theorem box22006_9_gram20_run : box22006_9_gram18_right.bind (run row22006Orientation.signs 51 0x74b994b874b8b4a784a774624231842182402130321084ba74bab4a774b674a6429621a443a24231b460946021303210a6b7a29782b6b096a18621a461848064908343a2b042a1328460a6b8a3b8a9b7a8b798b7a6b786b798a7b4a7b397a39797b692b6b276) = box22006_9_gram20_run32 :=
  run_from_eq row22006Orientation.signs 32 19 0x74b994b874b8b4a784a774624231842182402130321084ba74bab4a774b674a6429621a443a24231b460946021303210a6b7a29782b6b096a18621a461848064908343a2b042a1328460a6b8a3b8a9b7a8b798b7a6b786b798a7b4a7b397a39797b692b6b276 box22006_9_gram20_run0_eq (box22006_9_gram20_run32_eq)

def box22006_9_gram20 : Tree 12 := .close 51 0x74b994b874b8b4a784a774624231842182402130321084ba74bab4a774b674a6429621a443a24231b460946021303210a6b7a29782b6b096a18621a461848064908343a2b042a1328460a6b8a3b8a9b7a8b798b7a6b786b798a7b4a7b397a39797b692b6b276
private theorem box22006_9_gram20_checked : box22006_9_gram20.checkToFrom row22006Orientation.signs (fun _ => false) box22006_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box22006_9_gram20_run (by decide +kernel)

def box22006_9_gram18 : Tree 12 := .split 5 0x429684a774b692b6b276 7 11 (-104710311610651) box22006_9_gram19 box22006_9_gram20
private theorem box22006_9_gram18_checked : box22006_9_gram18.checkToFrom row22006Orientation.signs (fun _ => false) box22006_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box22006_9_gram18_run box22006_9_gram18_left_eq box22006_9_gram18_right_eq box22006_9_gram19_checked box22006_9_gram20_checked

private def box22006_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram17_right.bind (run row22006Orientation.signs 17 0x60b560b2b0625062b042653265816031b240613063b965b7b4a774b6b096b386b276))).map Grid.toRows)
private def box22006_9_gram21_run0 : Option (Grid 12) := box22006_9_gram21_run0Rows.map Grid.ofRows
private theorem box22006_9_gram21_run0_eq : (box22006_9_gram17_right.bind (run row22006Orientation.signs 17 0x60b560b2b0625062b042653265816031b240613063b965b7b4a774b6b096b386b276)) = box22006_9_gram21_run0 := by decide +kernel

private theorem box22006_9_gram21_run : box22006_9_gram17_right.bind (run row22006Orientation.signs 17 0x60b560b2b0625062b042653265816031b240613063b965b7b4a774b6b096b386b276) = box22006_9_gram21_run0 :=
  box22006_9_gram21_run0_eq

def box22006_9_gram21 : Tree 12 := .close 17 0x60b560b2b0625062b042653265816031b240613063b965b7b4a774b6b096b386b276
private theorem box22006_9_gram21_checked : box22006_9_gram21.checkToFrom row22006Orientation.signs (fun _ => false) box22006_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box22006_9_gram21_run (by decide +kernel)

def box22006_9_gram17 : Tree 12 := .split 10 0x61848460b083806484a7637273b8a8b7b39774b6 6 11 (79587028225076) box22006_9_gram18 box22006_9_gram21
private theorem box22006_9_gram17_checked : box22006_9_gram17.checkToFrom row22006Orientation.signs (fun _ => false) box22006_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box22006_9_gram17_run box22006_9_gram17_left_eq box22006_9_gram17_right_eq box22006_9_gram18_checked box22006_9_gram21_checked

private def box22006_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram16_right.bind (run row22006Orientation.signs 1 0xa8b7))).map Grid.toRows)
private def box22006_9_gram22_run0 : Option (Grid 12) := box22006_9_gram22_run0Rows.map Grid.ofRows
private theorem box22006_9_gram22_run0_eq : (box22006_9_gram16_right.bind (run row22006Orientation.signs 1 0xa8b7)) = box22006_9_gram22_run0 := by decide +kernel

private theorem box22006_9_gram22_run : box22006_9_gram16_right.bind (run row22006Orientation.signs 1 0xa8b7) = box22006_9_gram22_run0 :=
  box22006_9_gram22_run0_eq

private def box22006_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_9_gram22_run0 0 0 6 11 (79587028225076) false).map Grid.toRows)
private def box22006_9_gram22_left : Option (Grid 12) := box22006_9_gram22_leftRows.map Grid.ofRows
private theorem box22006_9_gram22_left_eq : splitChild? row22006Orientation.signs box22006_9_gram22_run0 0 0 6 11 (79587028225076) false = box22006_9_gram22_left := by decide +kernel

private def box22006_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_9_gram22_run0 0 0 6 11 (79587028225076) true).map Grid.toRows)
private def box22006_9_gram22_right : Option (Grid 12) := box22006_9_gram22_rightRows.map Grid.ofRows
private theorem box22006_9_gram22_right_eq : splitChild? row22006Orientation.signs box22006_9_gram22_run0 0 0 6 11 (79587028225076) true = box22006_9_gram22_right := by decide +kernel

private def box22006_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram22_left.bind (run row22006Orientation.signs 6 0x7064a6b886b798a784a774b6))).map Grid.toRows)
private def box22006_9_gram23_run0 : Option (Grid 12) := box22006_9_gram23_run0Rows.map Grid.ofRows
private theorem box22006_9_gram23_run0_eq : (box22006_9_gram22_left.bind (run row22006Orientation.signs 6 0x7064a6b886b798a784a774b6)) = box22006_9_gram23_run0 := by decide +kernel

private theorem box22006_9_gram23_run : box22006_9_gram22_left.bind (run row22006Orientation.signs 6 0x7064a6b886b798a784a774b6) = box22006_9_gram23_run0 :=
  box22006_9_gram23_run0_eq

private def box22006_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_9_gram23_run0 0 0 7 11 (-82077642694779) false).map Grid.toRows)
private def box22006_9_gram23_left : Option (Grid 12) := box22006_9_gram23_leftRows.map Grid.ofRows
private theorem box22006_9_gram23_left_eq : splitChild? row22006Orientation.signs box22006_9_gram23_run0 0 0 7 11 (-82077642694779) false = box22006_9_gram23_left := by decide +kernel

private def box22006_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_9_gram23_run0 0 0 7 11 (-82077642694779) true).map Grid.toRows)
private def box22006_9_gram23_right : Option (Grid 12) := box22006_9_gram23_rightRows.map Grid.ofRows
private theorem box22006_9_gram23_right_eq : splitChild? row22006Orientation.signs box22006_9_gram23_run0 0 0 7 11 (-82077642694779) true = box22006_9_gram23_right := by decide +kernel

private def box22006_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram23_left.bind (run row22006Orientation.signs 32 0xa983a342423143212130321021a443a2a19021303210a186427621a46184a3b886a784a7b39774a6a186a2766184a06484a2846073b8a8b798b7a6b786b782b7b397a09797b674b6b276))).map Grid.toRows)
private def box22006_9_gram24_run0 : Option (Grid 12) := box22006_9_gram24_run0Rows.map Grid.ofRows
private theorem box22006_9_gram24_run0_eq : (box22006_9_gram23_left.bind (run row22006Orientation.signs 32 0xa983a342423143212130321021a443a2a19021303210a186427621a46184a3b886a784a7b39774a6a186a2766184a06484a2846073b8a8b798b7a6b786b782b7b397a09797b674b6b276)) = box22006_9_gram24_run0 := by decide +kernel

private def box22006_9_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram24_run0.bind (run row22006Orientation.signs 5 0xa983a342423143212130))).map Grid.toRows)
private def box22006_9_gram24_run32 : Option (Grid 12) := box22006_9_gram24_run32Rows.map Grid.ofRows
private theorem box22006_9_gram24_run32_eq : (box22006_9_gram24_run0.bind (run row22006Orientation.signs 5 0xa983a342423143212130)) = box22006_9_gram24_run32 := by decide +kernel

private theorem box22006_9_gram24_run : box22006_9_gram23_left.bind (run row22006Orientation.signs 37 0xa983a342423143212130321021a443a2a19021303210a186427621a46184a3b886a784a7b39774a6a186a2766184a06484a2846073b8a8b798b7a6b786b782b7b397a09797b674b6b276) = box22006_9_gram24_run32 :=
  run_from_eq row22006Orientation.signs 32 5 0xa983a342423143212130321021a443a2a19021303210a186427621a46184a3b886a784a7b39774a6a186a2766184a06484a2846073b8a8b798b7a6b786b782b7b397a09797b674b6b276 box22006_9_gram24_run0_eq (box22006_9_gram24_run32_eq)

def box22006_9_gram24 : Tree 12 := .close 37 0xa983a342423143212130321021a443a2a19021303210a186427621a46184a3b886a784a7b39774a6a186a2766184a06484a2846073b8a8b798b7a6b786b782b7b397a09797b674b6b276
private theorem box22006_9_gram24_checked : box22006_9_gram24.checkToFrom row22006Orientation.signs (fun _ => false) box22006_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box22006_9_gram24_run (by decide +kernel)

private def box22006_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram23_right.bind (run row22006Orientation.signs 32 0xa382a34282a182414231432121303210a1872186618484a243a2a382a14282718421a32121307120321071bab186a18621864276b17571a4618484a26182a142842121307120321074b6b186a186218642766184a16461828421b4602130321074b6b0962186618484a26072b46084602130321070a9b0962186a086427661848064908384a286a7a09770b674a6b096a276a0648064908384a2b052a9b7a8b798b7a6b782b7a09797b6b276))).map Grid.toRows)
private def box22006_9_gram25_run0 : Option (Grid 12) := box22006_9_gram25_run0Rows.map Grid.ofRows
private theorem box22006_9_gram25_run0_eq : (box22006_9_gram23_right.bind (run row22006Orientation.signs 32 0xa382a34282a182414231432121303210a1872186618484a243a2a382a14282718421a32121307120321071bab186a18621864276b17571a4618484a26182a142842121307120321074b6b186a186218642766184a16461828421b4602130321074b6b0962186618484a26072b46084602130321070a9b0962186a086427661848064908384a286a7a09770b674a6b096a276a0648064908384a2b052a9b7a8b798b7a6b782b7a09797b6b276)) = box22006_9_gram25_run0 := by decide +kernel

private def box22006_9_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram25_run0.bind (run row22006Orientation.signs 32 0xa382a34282a182414231432121303210a1872186618484a243a2a382a14282718421a32121307120321071bab186a18621864276b17571a4618484a26182a142842121307120321074b6b186a186218642766184a16461828421b4602130321074b6b0962186618484a26072))).map Grid.toRows)
private def box22006_9_gram25_run32 : Option (Grid 12) := box22006_9_gram25_run32Rows.map Grid.ofRows
private theorem box22006_9_gram25_run32_eq : (box22006_9_gram25_run0.bind (run row22006Orientation.signs 32 0xa382a34282a182414231432121303210a1872186618484a243a2a382a14282718421a32121307120321071bab186a18621864276b17571a4618484a26182a142842121307120321074b6b186a186218642766184a16461828421b4602130321074b6b0962186618484a26072)) = box22006_9_gram25_run32 := by decide +kernel

private def box22006_9_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram25_run32.bind (run row22006Orientation.signs 22 0xa382a34282a182414231432121303210a1872186618484a243a2a382a14282718421a32121307120321071ba))).map Grid.toRows)
private def box22006_9_gram25_run64 : Option (Grid 12) := box22006_9_gram25_run64Rows.map Grid.ofRows
private theorem box22006_9_gram25_run64_eq : (box22006_9_gram25_run32.bind (run row22006Orientation.signs 22 0xa382a34282a182414231432121303210a1872186618484a243a2a382a14282718421a32121307120321071ba)) = box22006_9_gram25_run64 := by decide +kernel

private theorem box22006_9_gram25_run : box22006_9_gram23_right.bind (run row22006Orientation.signs 86 0xa382a34282a182414231432121303210a1872186618484a243a2a382a14282718421a32121307120321071bab186a18621864276b17571a4618484a26182a142842121307120321074b6b186a186218642766184a16461828421b4602130321074b6b0962186618484a26072b46084602130321070a9b0962186a086427661848064908384a286a7a09770b674a6b096a276a0648064908384a2b052a9b7a8b798b7a6b782b7a09797b6b276) = box22006_9_gram25_run64 :=
  run_from_eq row22006Orientation.signs 32 54 0xa382a34282a182414231432121303210a1872186618484a243a2a382a14282718421a32121307120321071bab186a18621864276b17571a4618484a26182a142842121307120321074b6b186a186218642766184a16461828421b4602130321074b6b0962186618484a26072b46084602130321070a9b0962186a086427661848064908384a286a7a09770b674a6b096a276a0648064908384a2b052a9b7a8b798b7a6b782b7a09797b6b276 box22006_9_gram25_run0_eq (run_from_eq row22006Orientation.signs 32 22 0xa382a34282a182414231432121303210a1872186618484a243a2a382a14282718421a32121307120321071bab186a18621864276b17571a4618484a26182a142842121307120321074b6b186a186218642766184a16461828421b4602130321074b6b0962186618484a26072 box22006_9_gram25_run32_eq (box22006_9_gram25_run64_eq))

def box22006_9_gram25 : Tree 12 := .close 86 0xa382a34282a182414231432121303210a1872186618484a243a2a382a14282718421a32121307120321071bab186a18621864276b17571a4618484a26182a142842121307120321074b6b186a186218642766184a16461828421b4602130321074b6b0962186618484a26072b46084602130321070a9b0962186a086427661848064908384a286a7a09770b674a6b096a276a0648064908384a2b052a9b7a8b798b7a6b782b7a09797b6b276
private theorem box22006_9_gram25_checked : box22006_9_gram25.checkToFrom row22006Orientation.signs (fun _ => false) box22006_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box22006_9_gram25_run (by decide +kernel)

def box22006_9_gram23 : Tree 12 := .split 6 0x7064a6b886b798a784a774b6 7 11 (-82077642694779) box22006_9_gram24 box22006_9_gram25
private theorem box22006_9_gram23_checked : box22006_9_gram23.checkToFrom row22006Orientation.signs (fun _ => false) box22006_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box22006_9_gram23_run box22006_9_gram23_left_eq box22006_9_gram23_right_eq box22006_9_gram24_checked box22006_9_gram25_checked

private def box22006_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram22_right.bind (run row22006Orientation.signs 8 0x80647064b052846098a784a774b6b276))).map Grid.toRows)
private def box22006_9_gram26_run0 : Option (Grid 12) := box22006_9_gram26_run0Rows.map Grid.ofRows
private theorem box22006_9_gram26_run0_eq : (box22006_9_gram22_right.bind (run row22006Orientation.signs 8 0x80647064b052846098a784a774b6b276)) = box22006_9_gram26_run0 := by decide +kernel

private theorem box22006_9_gram26_run : box22006_9_gram22_right.bind (run row22006Orientation.signs 8 0x80647064b052846098a784a774b6b276) = box22006_9_gram26_run0 :=
  box22006_9_gram26_run0_eq

private def box22006_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_9_gram26_run0 0 0 7 11 (-82077642694779) false).map Grid.toRows)
private def box22006_9_gram26_left : Option (Grid 12) := box22006_9_gram26_leftRows.map Grid.ofRows
private theorem box22006_9_gram26_left_eq : splitChild? row22006Orientation.signs box22006_9_gram26_run0 0 0 7 11 (-82077642694779) false = box22006_9_gram26_left := by decide +kernel

private def box22006_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_9_gram26_run0 0 0 7 11 (-82077642694779) true).map Grid.toRows)
private def box22006_9_gram26_right : Option (Grid 12) := box22006_9_gram26_rightRows.map Grid.ofRows
private theorem box22006_9_gram26_right_eq : splitChild? row22006Orientation.signs box22006_9_gram26_run0 0 0 7 11 (-82077642694779) true = box22006_9_gram26_right := by decide +kernel

private def box22006_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram26_left.bind (run row22006Orientation.signs 32 0xa9429432432142b09460924021303210b4a7a29774b643964296b096427621a460b294a243a2b042b4609460b24092402130321074ba60b9a3b8b4a7a29774b64296b096a18621a4618490838042b46094608460924063b984a7b397a29782a64296b096a1866184908394a2b052a642b042a9b7a8b798b7a6b786b7b4a784a797b674b692b6b276))).map Grid.toRows)
private def box22006_9_gram27_run0 : Option (Grid 12) := box22006_9_gram27_run0Rows.map Grid.ofRows
private theorem box22006_9_gram27_run0_eq : (box22006_9_gram26_left.bind (run row22006Orientation.signs 32 0xa9429432432142b09460924021303210b4a7a29774b643964296b096427621a460b294a243a2b042b4609460b24092402130321074ba60b9a3b8b4a7a29774b64296b096a18621a4618490838042b46094608460924063b984a7b397a29782a64296b096a1866184908394a2b052a642b042a9b7a8b798b7a6b786b7b4a784a797b674b692b6b276)) = box22006_9_gram27_run0 := by decide +kernel

private def box22006_9_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram27_run0.bind (run row22006Orientation.signs 32 0xa9429432432142b09460924021303210b4a7a29774b643964296b096427621a460b294a243a2b042b4609460b24092402130321074ba60b9a3b8b4a7a29774b64296b096a18621a4))).map Grid.toRows)
private def box22006_9_gram27_run32 : Option (Grid 12) := box22006_9_gram27_run32Rows.map Grid.ofRows
private theorem box22006_9_gram27_run32_eq : (box22006_9_gram27_run0.bind (run row22006Orientation.signs 32 0xa9429432432142b09460924021303210b4a7a29774b643964296b096427621a460b294a243a2b042b4609460b24092402130321074ba60b9a3b8b4a7a29774b64296b096a18621a4)) = box22006_9_gram27_run32 := by decide +kernel

private def box22006_9_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram27_run32.bind (run row22006Orientation.signs 4 0xa9429432432142b0))).map Grid.toRows)
private def box22006_9_gram27_run64 : Option (Grid 12) := box22006_9_gram27_run64Rows.map Grid.ofRows
private theorem box22006_9_gram27_run64_eq : (box22006_9_gram27_run32.bind (run row22006Orientation.signs 4 0xa9429432432142b0)) = box22006_9_gram27_run64 := by decide +kernel

private theorem box22006_9_gram27_run : box22006_9_gram26_left.bind (run row22006Orientation.signs 68 0xa9429432432142b09460924021303210b4a7a29774b643964296b096427621a460b294a243a2b042b4609460b24092402130321074ba60b9a3b8b4a7a29774b64296b096a18621a4618490838042b46094608460924063b984a7b397a29782a64296b096a1866184908394a2b052a642b042a9b7a8b798b7a6b786b7b4a784a797b674b692b6b276) = box22006_9_gram27_run64 :=
  run_from_eq row22006Orientation.signs 32 36 0xa9429432432142b09460924021303210b4a7a29774b643964296b096427621a460b294a243a2b042b4609460b24092402130321074ba60b9a3b8b4a7a29774b64296b096a18621a4618490838042b46094608460924063b984a7b397a29782a64296b096a1866184908394a2b052a642b042a9b7a8b798b7a6b786b7b4a784a797b674b692b6b276 box22006_9_gram27_run0_eq (run_from_eq row22006Orientation.signs 32 4 0xa9429432432142b09460924021303210b4a7a29774b643964296b096427621a460b294a243a2b042b4609460b24092402130321074ba60b9a3b8b4a7a29774b64296b096a18621a4 box22006_9_gram27_run32_eq (box22006_9_gram27_run64_eq))

def box22006_9_gram27 : Tree 12 := .close 68 0xa9429432432142b09460924021303210b4a7a29774b643964296b096427621a460b294a243a2b042b4609460b24092402130321074ba60b9a3b8b4a7a29774b64296b096a18621a4618490838042b46094608460924063b984a7b397a29782a64296b096a1866184908394a2b052a642b042a9b7a8b798b7a6b786b7b4a784a797b674b692b6b276
private theorem box22006_9_gram27_checked : box22006_9_gram27.checkToFrom row22006Orientation.signs (fun _ => false) box22006_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box22006_9_gram27_run (by decide +kernel)

private def box22006_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram26_right.bind (run row22006Orientation.signs 32 0xa043a392a342a0424031432121303210427621a4a16443a22130321074baa3b8b386a186427621a4618484a263a261828421b4602130b310321074baa3b882b7b296b386a186427621a4618484a2b05292a0b460b31074bab2964296a186a0864276618484a2b052a04292a0b4609460846074ba82b7b2964296b0969083a04292a0b460946082a680a64296b096a086a2769083a0429460a0b9a6b7a297b096a06480649083b052a6b8a9b7a8b798b7a6b786b7a09797b692b6b276))).map Grid.toRows)
private def box22006_9_gram28_run0 : Option (Grid 12) := box22006_9_gram28_run0Rows.map Grid.ofRows
private theorem box22006_9_gram28_run0_eq : (box22006_9_gram26_right.bind (run row22006Orientation.signs 32 0xa043a392a342a0424031432121303210427621a4a16443a22130321074baa3b8b386a186427621a4618484a263a261828421b4602130b310321074baa3b882b7b296b386a186427621a4618484a2b05292a0b460b31074bab2964296a186a0864276618484a2b052a04292a0b4609460846074ba82b7b2964296b0969083a04292a0b460946082a680a64296b096a086a2769083a0429460a0b9a6b7a297b096a06480649083b052a6b8a9b7a8b798b7a6b786b7a09797b692b6b276)) = box22006_9_gram28_run0 := by decide +kernel

private def box22006_9_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram28_run0.bind (run row22006Orientation.signs 32 0xa043a392a342a0424031432121303210427621a4a16443a22130321074baa3b8b386a186427621a4618484a263a261828421b4602130b310321074baa3b882b7b296b386a186427621a4618484a2b05292a0b460b31074bab2964296a186a0864276618484a2b052a04292a0b4609460846074ba82b7b2964296b096))).map Grid.toRows)
private def box22006_9_gram28_run32 : Option (Grid 12) := box22006_9_gram28_run32Rows.map Grid.ofRows
private theorem box22006_9_gram28_run32_eq : (box22006_9_gram28_run0.bind (run row22006Orientation.signs 32 0xa043a392a342a0424031432121303210427621a4a16443a22130321074baa3b8b386a186427621a4618484a263a261828421b4602130b310321074baa3b882b7b296b386a186427621a4618484a2b05292a0b460b31074bab2964296a186a0864276618484a2b052a04292a0b4609460846074ba82b7b2964296b096)) = box22006_9_gram28_run32 := by decide +kernel

private def box22006_9_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram28_run32.bind (run row22006Orientation.signs 30 0xa043a392a342a0424031432121303210427621a4a16443a22130321074baa3b8b386a186427621a4618484a263a261828421b4602130b310321074ba))).map Grid.toRows)
private def box22006_9_gram28_run64 : Option (Grid 12) := box22006_9_gram28_run64Rows.map Grid.ofRows
private theorem box22006_9_gram28_run64_eq : (box22006_9_gram28_run32.bind (run row22006Orientation.signs 30 0xa043a392a342a0424031432121303210427621a4a16443a22130321074baa3b8b386a186427621a4618484a263a261828421b4602130b310321074ba)) = box22006_9_gram28_run64 := by decide +kernel

private theorem box22006_9_gram28_run : box22006_9_gram26_right.bind (run row22006Orientation.signs 94 0xa043a392a342a0424031432121303210427621a4a16443a22130321074baa3b8b386a186427621a4618484a263a261828421b4602130b310321074baa3b882b7b296b386a186427621a4618484a2b05292a0b460b31074bab2964296a186a0864276618484a2b052a04292a0b4609460846074ba82b7b2964296b0969083a04292a0b460946082a680a64296b096a086a2769083a0429460a0b9a6b7a297b096a06480649083b052a6b8a9b7a8b798b7a6b786b7a09797b692b6b276) = box22006_9_gram28_run64 :=
  run_from_eq row22006Orientation.signs 32 62 0xa043a392a342a0424031432121303210427621a4a16443a22130321074baa3b8b386a186427621a4618484a263a261828421b4602130b310321074baa3b882b7b296b386a186427621a4618484a2b05292a0b460b31074bab2964296a186a0864276618484a2b052a04292a0b4609460846074ba82b7b2964296b0969083a04292a0b460946082a680a64296b096a086a2769083a0429460a0b9a6b7a297b096a06480649083b052a6b8a9b7a8b798b7a6b786b7a09797b692b6b276 box22006_9_gram28_run0_eq (run_from_eq row22006Orientation.signs 32 30 0xa043a392a342a0424031432121303210427621a4a16443a22130321074baa3b8b386a186427621a4618484a263a261828421b4602130b310321074baa3b882b7b296b386a186427621a4618484a2b05292a0b460b31074bab2964296a186a0864276618484a2b052a04292a0b4609460846074ba82b7b2964296b096 box22006_9_gram28_run32_eq (box22006_9_gram28_run64_eq))

def box22006_9_gram28 : Tree 12 := .close 94 0xa043a392a342a0424031432121303210427621a4a16443a22130321074baa3b8b386a186427621a4618484a263a261828421b4602130b310321074baa3b882b7b296b386a186427621a4618484a2b05292a0b460b31074bab2964296a186a0864276618484a2b052a04292a0b4609460846074ba82b7b2964296b0969083a04292a0b460946082a680a64296b096a086a2769083a0429460a0b9a6b7a297b096a06480649083b052a6b8a9b7a8b798b7a6b786b7a09797b692b6b276
private theorem box22006_9_gram28_checked : box22006_9_gram28.checkToFrom row22006Orientation.signs (fun _ => false) box22006_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box22006_9_gram28_run (by decide +kernel)

def box22006_9_gram26 : Tree 12 := .split 8 0x80647064b052846098a784a774b6b276 7 11 (-82077642694779) box22006_9_gram27 box22006_9_gram28
private theorem box22006_9_gram26_checked : box22006_9_gram26.checkToFrom row22006Orientation.signs (fun _ => false) box22006_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box22006_9_gram26_run box22006_9_gram26_left_eq box22006_9_gram26_right_eq box22006_9_gram27_checked box22006_9_gram28_checked

def box22006_9_gram22 : Tree 12 := .split 1 0xa8b7 6 11 (79587028225076) box22006_9_gram23 box22006_9_gram26
private theorem box22006_9_gram22_checked : box22006_9_gram22.checkToFrom row22006Orientation.signs (fun _ => false) box22006_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box22006_9_gram22_run box22006_9_gram22_left_eq box22006_9_gram22_right_eq box22006_9_gram23_checked box22006_9_gram26_checked

def box22006_9_gram16 : Tree 12 := .split 1 0x84b6 7 11 (-93393977152715) box22006_9_gram17 box22006_9_gram22
private theorem box22006_9_gram16_checked : box22006_9_gram16.checkToFrom row22006Orientation.signs (fun _ => false) box22006_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box22006_9_gram16_run box22006_9_gram16_left_eq box22006_9_gram16_right_eq box22006_9_gram17_checked box22006_9_gram22_checked

def box22006_9_gram6 : Tree 12 := .split 0 0x0 6 11 (61556675618417) box22006_9_gram7 box22006_9_gram16
private theorem box22006_9_gram6_checked : box22006_9_gram6.checkToFrom row22006Orientation.signs (fun _ => false) box22006_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box22006_9_gram6_run box22006_9_gram6_left_eq box22006_9_gram6_right_eq box22006_9_gram7_checked box22006_9_gram16_checked

private def box22006_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram5_right.bind (run row22006Orientation.signs 7 0xa8b7b7a8a8b7b7a8a8b7b7a8a8b7))).map Grid.toRows)
private def box22006_9_gram29_run0 : Option (Grid 12) := box22006_9_gram29_run0Rows.map Grid.ofRows
private theorem box22006_9_gram29_run0_eq : (box22006_9_gram5_right.bind (run row22006Orientation.signs 7 0xa8b7b7a8a8b7b7a8a8b7b7a8a8b7)) = box22006_9_gram29_run0 := by decide +kernel

private theorem box22006_9_gram29_run : box22006_9_gram5_right.bind (run row22006Orientation.signs 7 0xa8b7b7a8a8b7b7a8a8b7b7a8a8b7) = box22006_9_gram29_run0 :=
  box22006_9_gram29_run0_eq

def box22006_9_gram29 : Tree 12 := .close 7 0xa8b7b7a8a8b7b7a8a8b7b7a8a8b7
private theorem box22006_9_gram29_checked : box22006_9_gram29.checkToFrom row22006Orientation.signs (fun _ => false) box22006_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box22006_9_gram29_run (by decide +kernel)

def box22006_9_gram5 : Tree 12 := .split 0 0x0 7 11 (-70761308236843) box22006_9_gram6 box22006_9_gram29
private theorem box22006_9_gram5_checked : box22006_9_gram5.checkToFrom row22006Orientation.signs (fun _ => false) box22006_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box22006_9_gram5_run box22006_9_gram5_left_eq box22006_9_gram5_right_eq box22006_9_gram6_checked box22006_9_gram29_checked

private def box22006_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram4_right.bind (run row22006Orientation.signs 4 0x6532658163b9b386))).map Grid.toRows)
private def box22006_9_gram30_run0 : Option (Grid 12) := box22006_9_gram30_run0Rows.map Grid.ofRows
private theorem box22006_9_gram30_run0_eq : (box22006_9_gram4_right.bind (run row22006Orientation.signs 4 0x6532658163b9b386)) = box22006_9_gram30_run0 := by decide +kernel

private theorem box22006_9_gram30_run : box22006_9_gram4_right.bind (run row22006Orientation.signs 4 0x6532658163b9b386) = box22006_9_gram30_run0 :=
  box22006_9_gram30_run0_eq

private def box22006_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_9_gram30_run0 0 0 7 11 (-70761308236843) false).map Grid.toRows)
private def box22006_9_gram30_left : Option (Grid 12) := box22006_9_gram30_leftRows.map Grid.ofRows
private theorem box22006_9_gram30_left_eq : splitChild? row22006Orientation.signs box22006_9_gram30_run0 0 0 7 11 (-70761308236843) false = box22006_9_gram30_left := by decide +kernel

private def box22006_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_9_gram30_run0 0 0 7 11 (-70761308236843) true).map Grid.toRows)
private def box22006_9_gram30_right : Option (Grid 12) := box22006_9_gram30_rightRows.map Grid.ofRows
private theorem box22006_9_gram30_right_eq : splitChild? row22006Orientation.signs box22006_9_gram30_run0 0 0 7 11 (-70761308236843) true = box22006_9_gram30_right := by decide +kernel

private def box22006_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram30_left.bind (run row22006Orientation.signs 10 0x3160613063b9b3866184635265b784a784b674b6))).map Grid.toRows)
private def box22006_9_gram31_run0 : Option (Grid 12) := box22006_9_gram31_run0Rows.map Grid.ofRows
private theorem box22006_9_gram31_run0_eq : (box22006_9_gram30_left.bind (run row22006Orientation.signs 10 0x3160613063b9b3866184635265b784a784b674b6)) = box22006_9_gram31_run0 := by decide +kernel

private theorem box22006_9_gram31_run : box22006_9_gram30_left.bind (run row22006Orientation.signs 10 0x3160613063b9b3866184635265b784a784b674b6) = box22006_9_gram31_run0 :=
  box22006_9_gram31_run0_eq

def box22006_9_gram31 : Tree 12 := .close 10 0x3160613063b9b3866184635265b784a784b674b6
private theorem box22006_9_gram31_checked : box22006_9_gram31.checkToFrom row22006Orientation.signs (fun _ => false) box22006_9_gram30_left = true :=
  Tree.checkToFrom_close_eq box22006_9_gram31_run (by decide +kernel)

private def box22006_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_gram30_right.bind (run row22006Orientation.signs 26 0xa876867586a363a27562a362a632653263b9a3b8a8b7a6b785b765b7b396b386b67563a27562a3b8b7a8a8b7a6b765b7b7a8a8b7))).map Grid.toRows)
private def box22006_9_gram32_run0 : Option (Grid 12) := box22006_9_gram32_run0Rows.map Grid.ofRows
private theorem box22006_9_gram32_run0_eq : (box22006_9_gram30_right.bind (run row22006Orientation.signs 26 0xa876867586a363a27562a362a632653263b9a3b8a8b7a6b785b765b7b396b386b67563a27562a3b8b7a8a8b7a6b765b7b7a8a8b7)) = box22006_9_gram32_run0 := by decide +kernel

private theorem box22006_9_gram32_run : box22006_9_gram30_right.bind (run row22006Orientation.signs 26 0xa876867586a363a27562a362a632653263b9a3b8a8b7a6b785b765b7b396b386b67563a27562a3b8b7a8a8b7a6b765b7b7a8a8b7) = box22006_9_gram32_run0 :=
  box22006_9_gram32_run0_eq

def box22006_9_gram32 : Tree 12 := .close 26 0xa876867586a363a27562a362a632653263b9a3b8a8b7a6b785b765b7b396b386b67563a27562a3b8b7a8a8b7a6b765b7b7a8a8b7
private theorem box22006_9_gram32_checked : box22006_9_gram32.checkToFrom row22006Orientation.signs (fun _ => false) box22006_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box22006_9_gram32_run (by decide +kernel)

def box22006_9_gram30 : Tree 12 := .split 4 0x6532658163b9b386 7 11 (-70761308236843) box22006_9_gram31 box22006_9_gram32
private theorem box22006_9_gram30_checked : box22006_9_gram30.checkToFrom row22006Orientation.signs (fun _ => false) box22006_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box22006_9_gram30_run box22006_9_gram30_left_eq box22006_9_gram30_right_eq box22006_9_gram31_checked box22006_9_gram32_checked

def box22006_9_gram4 : Tree 12 := .split 19 0x321082532153502121303210215321303210215321303210215321303210a8b7215321303210 6 11 (97617380831736) box22006_9_gram5 box22006_9_gram30
theorem box22006_9_gram4_checked : box22006_9_gram4.checkToFrom row22006Orientation.signs (fun _ => false) box22006_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box22006_9_gram4_run box22006_9_gram4_left_eq box22006_9_gram4_right_eq box22006_9_gram5_checked box22006_9_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
