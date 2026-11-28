module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box10.Bounds

/-! # Gram checks for row 22006 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22006_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram0_right.bind (run row22006Orientation.signs 14 0x32108253215321303210215321303210215321303210a8b721533210))).map Grid.toRows)
private def box22006_10_gram2_run0 : Option (Grid 12) := box22006_10_gram2_run0Rows.map Grid.ofRows
private theorem box22006_10_gram2_run0_eq : (box22006_10_gram0_right.bind (run row22006Orientation.signs 14 0x32108253215321303210215321303210215321303210a8b721533210)) = box22006_10_gram2_run0 := by decide +kernel

private theorem box22006_10_gram2_run : box22006_10_gram0_right.bind (run row22006Orientation.signs 14 0x32108253215321303210215321303210215321303210a8b721533210) = box22006_10_gram2_run0 :=
  box22006_10_gram2_run0_eq

private def box22006_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_10_gram2_run0 0 0 6 11 (97053141706336) false).map Grid.toRows)
private def box22006_10_gram2_left : Option (Grid 12) := box22006_10_gram2_leftRows.map Grid.ofRows
private theorem box22006_10_gram2_left_eq : splitChild? row22006Orientation.signs box22006_10_gram2_run0 0 0 6 11 (97053141706336) false = box22006_10_gram2_left := by decide +kernel

private def box22006_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_10_gram2_run0 0 0 6 11 (97053141706336) true).map Grid.toRows)
private def box22006_10_gram2_right : Option (Grid 12) := box22006_10_gram2_rightRows.map Grid.ofRows
private theorem box22006_10_gram2_right_eq : splitChild? row22006Orientation.signs box22006_10_gram2_run0 0 0 6 11 (97053141706336) true = box22006_10_gram2_right := by decide +kernel

private theorem box22006_10_gram3_run : box22006_10_gram2_left.bind (run row22006Orientation.signs 0 0x0) = box22006_10_gram2_left :=
  run_from_zero row22006Orientation.signs 0 box22006_10_gram2_left

private def box22006_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_10_gram2_left 0 0 7 11 (-71108139688007) false).map Grid.toRows)
private def box22006_10_gram3_left : Option (Grid 12) := box22006_10_gram3_leftRows.map Grid.ofRows
private theorem box22006_10_gram3_left_eq : splitChild? row22006Orientation.signs box22006_10_gram2_left 0 0 7 11 (-71108139688007) false = box22006_10_gram3_left := by decide +kernel

private def box22006_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_10_gram2_left 0 0 7 11 (-71108139688007) true).map Grid.toRows)
private def box22006_10_gram3_right : Option (Grid 12) := box22006_10_gram3_rightRows.map Grid.ofRows
private theorem box22006_10_gram3_right_eq : splitChild? row22006Orientation.signs box22006_10_gram2_left 0 0 7 11 (-71108139688007) true = box22006_10_gram3_right := by decide +kernel

private theorem box22006_10_gram4_run : box22006_10_gram3_left.bind (run row22006Orientation.signs 0 0x0) = box22006_10_gram3_left :=
  run_from_zero row22006Orientation.signs 0 box22006_10_gram3_left

private def box22006_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_10_gram3_left 0 0 6 11 (61820651595397) false).map Grid.toRows)
private def box22006_10_gram4_left : Option (Grid 12) := box22006_10_gram4_leftRows.map Grid.ofRows
private theorem box22006_10_gram4_left_eq : splitChild? row22006Orientation.signs box22006_10_gram3_left 0 0 6 11 (61820651595397) false = box22006_10_gram4_left := by decide +kernel

private def box22006_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_10_gram3_left 0 0 6 11 (61820651595397) true).map Grid.toRows)
private def box22006_10_gram4_right : Option (Grid 12) := box22006_10_gram4_rightRows.map Grid.ofRows
private theorem box22006_10_gram4_right_eq : splitChild? row22006Orientation.signs box22006_10_gram3_left 0 0 6 11 (61820651595397) true = box22006_10_gram4_right := by decide +kernel

private def box22006_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram4_left.bind (run row22006Orientation.signs 3 0x84a774b6b096))).map Grid.toRows)
private def box22006_10_gram5_run0 : Option (Grid 12) := box22006_10_gram5_run0Rows.map Grid.ofRows
private theorem box22006_10_gram5_run0_eq : (box22006_10_gram4_left.bind (run row22006Orientation.signs 3 0x84a774b6b096)) = box22006_10_gram5_run0 := by decide +kernel

private theorem box22006_10_gram5_run : box22006_10_gram4_left.bind (run row22006Orientation.signs 3 0x84a774b6b096) = box22006_10_gram5_run0 :=
  box22006_10_gram5_run0_eq

private def box22006_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_10_gram5_run0 0 0 7 11 (-93368128789781) false).map Grid.toRows)
private def box22006_10_gram5_left : Option (Grid 12) := box22006_10_gram5_leftRows.map Grid.ofRows
private theorem box22006_10_gram5_left_eq : splitChild? row22006Orientation.signs box22006_10_gram5_run0 0 0 7 11 (-93368128789781) false = box22006_10_gram5_left := by decide +kernel

private def box22006_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_10_gram5_run0 0 0 7 11 (-93368128789781) true).map Grid.toRows)
private def box22006_10_gram5_right : Option (Grid 12) := box22006_10_gram5_rightRows.map Grid.ofRows
private theorem box22006_10_gram5_right_eq : splitChild? row22006Orientation.signs box22006_10_gram5_run0 0 0 7 11 (-93368128789781) true = box22006_10_gram5_right := by decide +kernel

private def box22006_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram5_left.bind (run row22006Orientation.signs 7 0xb086b083b38773b8a8b786b7b397))).map Grid.toRows)
private def box22006_10_gram6_run0 : Option (Grid 12) := box22006_10_gram6_run0Rows.map Grid.ofRows
private theorem box22006_10_gram6_run0_eq : (box22006_10_gram5_left.bind (run row22006Orientation.signs 7 0xb086b083b38773b8a8b786b7b397)) = box22006_10_gram6_run0 := by decide +kernel

private theorem box22006_10_gram6_run : box22006_10_gram5_left.bind (run row22006Orientation.signs 7 0xb086b083b38773b8a8b786b7b397) = box22006_10_gram6_run0 :=
  box22006_10_gram6_run0_eq

private def box22006_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_10_gram6_run0 0 0 6 11 (44204406539927) false).map Grid.toRows)
private def box22006_10_gram6_left : Option (Grid 12) := box22006_10_gram6_leftRows.map Grid.ofRows
private theorem box22006_10_gram6_left_eq : splitChild? row22006Orientation.signs box22006_10_gram6_run0 0 0 6 11 (44204406539927) false = box22006_10_gram6_left := by decide +kernel

private def box22006_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_10_gram6_run0 0 0 6 11 (44204406539927) true).map Grid.toRows)
private def box22006_10_gram6_right : Option (Grid 12) := box22006_10_gram6_rightRows.map Grid.ofRows
private theorem box22006_10_gram6_right_eq : splitChild? row22006Orientation.signs box22006_10_gram6_run0 0 0 6 11 (44204406539927) true = box22006_10_gram6_right := by decide +kernel

private def box22006_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram6_left.bind (run row22006Orientation.signs 28 0x3041403143212130321021b6b196b18642766184437240728460742074ba84a784b674b64276b46074ba86b774b670b6b096b086b276b460))).map Grid.toRows)
private def box22006_10_gram7_run0 : Option (Grid 12) := box22006_10_gram7_run0Rows.map Grid.ofRows
private theorem box22006_10_gram7_run0_eq : (box22006_10_gram6_left.bind (run row22006Orientation.signs 28 0x3041403143212130321021b6b196b18642766184437240728460742074ba84a784b674b64276b46074ba86b774b670b6b096b086b276b460)) = box22006_10_gram7_run0 := by decide +kernel

private theorem box22006_10_gram7_run : box22006_10_gram6_left.bind (run row22006Orientation.signs 28 0x3041403143212130321021b6b196b18642766184437240728460742074ba84a784b674b64276b46074ba86b774b670b6b096b086b276b460) = box22006_10_gram7_run0 :=
  box22006_10_gram7_run0_eq

def box22006_10_gram7 : Tree 12 := .close 28 0x3041403143212130321021b6b196b18642766184437240728460742074ba84a784b674b64276b46074ba86b774b670b6b096b086b276b460
private theorem box22006_10_gram7_checked : box22006_10_gram7.checkToFrom row22006Orientation.signs (fun _ => false) box22006_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box22006_10_gram7_run (by decide +kernel)

private def box22006_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram6_right.bind (run row22006Orientation.signs 32 0xb8628241842182402130321084a774b6218642766184b4608240213074ba84a774b68064b042b460b4a784a782b6b08642768064846074ba86a784a784b674b6b460a6b7b086a6b886b7b276))).map Grid.toRows)
private def box22006_10_gram8_run0 : Option (Grid 12) := box22006_10_gram8_run0Rows.map Grid.ofRows
private theorem box22006_10_gram8_run0_eq : (box22006_10_gram6_right.bind (run row22006Orientation.signs 32 0xb8628241842182402130321084a774b6218642766184b4608240213074ba84a774b68064b042b460b4a784a782b6b08642768064846074ba86a784a784b674b6b460a6b7b086a6b886b7b276)) = box22006_10_gram8_run0 := by decide +kernel

private def box22006_10_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram8_run0.bind (run row22006Orientation.signs 6 0xb86282418421824021303210))).map Grid.toRows)
private def box22006_10_gram8_run32 : Option (Grid 12) := box22006_10_gram8_run32Rows.map Grid.ofRows
private theorem box22006_10_gram8_run32_eq : (box22006_10_gram8_run0.bind (run row22006Orientation.signs 6 0xb86282418421824021303210)) = box22006_10_gram8_run32 := by decide +kernel

private theorem box22006_10_gram8_run : box22006_10_gram6_right.bind (run row22006Orientation.signs 38 0xb8628241842182402130321084a774b6218642766184b4608240213074ba84a774b68064b042b460b4a784a782b6b08642768064846074ba86a784a784b674b6b460a6b7b086a6b886b7b276) = box22006_10_gram8_run32 :=
  run_from_eq row22006Orientation.signs 32 6 0xb8628241842182402130321084a774b6218642766184b4608240213074ba84a774b68064b042b460b4a784a782b6b08642768064846074ba86a784a784b674b6b460a6b7b086a6b886b7b276 box22006_10_gram8_run0_eq (box22006_10_gram8_run32_eq)

def box22006_10_gram8 : Tree 12 := .close 38 0xb8628241842182402130321084a774b6218642766184b4608240213074ba84a774b68064b042b460b4a784a782b6b08642768064846074ba86a784a784b674b6b460a6b7b086a6b886b7b276
private theorem box22006_10_gram8_checked : box22006_10_gram8.checkToFrom row22006Orientation.signs (fun _ => false) box22006_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box22006_10_gram8_run (by decide +kernel)

def box22006_10_gram6 : Tree 12 := .split 7 0xb086b083b38773b8a8b786b7b397 6 11 (44204406539927) box22006_10_gram7 box22006_10_gram8
private theorem box22006_10_gram6_checked : box22006_10_gram6.checkToFrom row22006Orientation.signs (fun _ => false) box22006_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box22006_10_gram6_run box22006_10_gram6_left_eq box22006_10_gram6_right_eq box22006_10_gram7_checked box22006_10_gram8_checked

private def box22006_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram5_right.bind (run row22006Orientation.signs 4 0xb062a6b8a8b7b276))).map Grid.toRows)
private def box22006_10_gram9_run0 : Option (Grid 12) := box22006_10_gram9_run0Rows.map Grid.ofRows
private theorem box22006_10_gram9_run0_eq : (box22006_10_gram5_right.bind (run row22006Orientation.signs 4 0xb062a6b8a8b7b276)) = box22006_10_gram9_run0 := by decide +kernel

private theorem box22006_10_gram9_run : box22006_10_gram5_right.bind (run row22006Orientation.signs 4 0xb062a6b8a8b7b276) = box22006_10_gram9_run0 :=
  box22006_10_gram9_run0_eq

private def box22006_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_10_gram9_run0 0 0 6 11 (44204406539927) false).map Grid.toRows)
private def box22006_10_gram9_left : Option (Grid 12) := box22006_10_gram9_leftRows.map Grid.ofRows
private theorem box22006_10_gram9_left_eq : splitChild? row22006Orientation.signs box22006_10_gram9_run0 0 0 6 11 (44204406539927) false = box22006_10_gram9_left := by decide +kernel

private def box22006_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_10_gram9_run0 0 0 6 11 (44204406539927) true).map Grid.toRows)
private def box22006_10_gram9_right : Option (Grid 12) := box22006_10_gram9_rightRows.map Grid.ofRows
private theorem box22006_10_gram9_right_eq : splitChild? row22006Orientation.signs box22006_10_gram9_run0 0 0 6 11 (44204406539927) true = box22006_10_gram9_right := by decide +kernel

private def box22006_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram9_left.bind (run row22006Orientation.signs 32 0x804384a243a2a382a8428241842143212130321084bab4a780b6b0964276218460727042842121307420321084ba74bab4a742762184b4608460742084bab086b476427660727042742074ba84a782b680b64276b46074ba86a7b062b4607420a6b770b6b096b086b276))).map Grid.toRows)
private def box22006_10_gram10_run0 : Option (Grid 12) := box22006_10_gram10_run0Rows.map Grid.ofRows
private theorem box22006_10_gram10_run0_eq : (box22006_10_gram9_left.bind (run row22006Orientation.signs 32 0x804384a243a2a382a8428241842143212130321084bab4a780b6b0964276218460727042842121307420321084ba74bab4a742762184b4608460742084bab086b476427660727042742074ba84a782b680b64276b46074ba86a7b062b4607420a6b770b6b096b086b276)) = box22006_10_gram10_run0 := by decide +kernel

private def box22006_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram10_run0.bind (run row22006Orientation.signs 21 0x804384a243a2a382a8428241842143212130321084bab4a780b6b0964276218460727042842121307420))).map Grid.toRows)
private def box22006_10_gram10_run32 : Option (Grid 12) := box22006_10_gram10_run32Rows.map Grid.ofRows
private theorem box22006_10_gram10_run32_eq : (box22006_10_gram10_run0.bind (run row22006Orientation.signs 21 0x804384a243a2a382a8428241842143212130321084bab4a780b6b0964276218460727042842121307420)) = box22006_10_gram10_run32 := by decide +kernel

private theorem box22006_10_gram10_run : box22006_10_gram9_left.bind (run row22006Orientation.signs 53 0x804384a243a2a382a8428241842143212130321084bab4a780b6b0964276218460727042842121307420321084ba74bab4a742762184b4608460742084bab086b476427660727042742074ba84a782b680b64276b46074ba86a7b062b4607420a6b770b6b096b086b276) = box22006_10_gram10_run32 :=
  run_from_eq row22006Orientation.signs 32 21 0x804384a243a2a382a8428241842143212130321084bab4a780b6b0964276218460727042842121307420321084ba74bab4a742762184b4608460742084bab086b476427660727042742074ba84a782b680b64276b46074ba86a7b062b4607420a6b770b6b096b086b276 box22006_10_gram10_run0_eq (box22006_10_gram10_run32_eq)

def box22006_10_gram10 : Tree 12 := .close 53 0x804384a243a2a382a8428241842143212130321084bab4a780b6b0964276218460727042842121307420321084ba74bab4a742762184b4608460742084bab086b476427660727042742074ba84a782b680b64276b46074ba86a7b062b4607420a6b770b6b096b086b276
private theorem box22006_10_gram10_checked : box22006_10_gram10.checkToFrom row22006Orientation.signs (fun _ => false) box22006_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box22006_10_gram10_run (by decide +kernel)

private def box22006_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram9_right.bind (run row22006Orientation.signs 7 0xb460b08686a7a6b7a09784b670b6))).map Grid.toRows)
private def box22006_10_gram11_run0 : Option (Grid 12) := box22006_10_gram11_run0Rows.map Grid.ofRows
private theorem box22006_10_gram11_run0_eq : (box22006_10_gram9_right.bind (run row22006Orientation.signs 7 0xb460b08686a7a6b7a09784b670b6)) = box22006_10_gram11_run0 := by decide +kernel

private theorem box22006_10_gram11_run : box22006_10_gram9_right.bind (run row22006Orientation.signs 7 0xb460b08686a7a6b7a09784b670b6) = box22006_10_gram11_run0 :=
  box22006_10_gram11_run0_eq

private def box22006_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_10_gram11_run0 0 0 7 11 (-82238134238894) false).map Grid.toRows)
private def box22006_10_gram11_left : Option (Grid 12) := box22006_10_gram11_leftRows.map Grid.ofRows
private theorem box22006_10_gram11_left_eq : splitChild? row22006Orientation.signs box22006_10_gram11_run0 0 0 7 11 (-82238134238894) false = box22006_10_gram11_left := by decide +kernel

private def box22006_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_10_gram11_run0 0 0 7 11 (-82238134238894) true).map Grid.toRows)
private def box22006_10_gram11_right : Option (Grid 12) := box22006_10_gram11_rightRows.map Grid.ofRows
private theorem box22006_10_gram11_right_eq : splitChild? row22006Orientation.signs box22006_10_gram11_run0 0 0 7 11 (-82238134238894) true = box22006_10_gram11_right := by decide +kernel

private def box22006_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram11_left.bind (run row22006Orientation.signs 32 0xa14343a2a382a342a1428271432121307120321071ba70a9b18621864276b17571a4618484a2a1428421a19021307120321074b682b6b186a1862186827642766184908384a2b4602130321086a774a62186b086a2764276b0656184a064806465b284a2846074baa8b798b7a6b786b782b798a797b674b6b276))).map Grid.toRows)
private def box22006_10_gram12_run0 : Option (Grid 12) := box22006_10_gram12_run0Rows.map Grid.ofRows
private theorem box22006_10_gram12_run0_eq : (box22006_10_gram11_left.bind (run row22006Orientation.signs 32 0xa14343a2a382a342a1428271432121307120321071ba70a9b18621864276b17571a4618484a2a1428421a19021307120321074b682b6b186a1862186827642766184908384a2b4602130321086a774a62186b086a2764276b0656184a064806465b284a2846074baa8b798b7a6b786b782b798a797b674b6b276)) = box22006_10_gram12_run0 := by decide +kernel

private def box22006_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram12_run0.bind (run row22006Orientation.signs 29 0xa14343a2a382a342a1428271432121307120321071ba70a9b18621864276b17571a4618484a2a1428421a19021307120321074b682b6b186a186))).map Grid.toRows)
private def box22006_10_gram12_run32 : Option (Grid 12) := box22006_10_gram12_run32Rows.map Grid.ofRows
private theorem box22006_10_gram12_run32_eq : (box22006_10_gram12_run0.bind (run row22006Orientation.signs 29 0xa14343a2a382a342a1428271432121307120321071ba70a9b18621864276b17571a4618484a2a1428421a19021307120321074b682b6b186a186)) = box22006_10_gram12_run32 := by decide +kernel

private theorem box22006_10_gram12_run : box22006_10_gram11_left.bind (run row22006Orientation.signs 61 0xa14343a2a382a342a1428271432121307120321071ba70a9b18621864276b17571a4618484a2a1428421a19021307120321074b682b6b186a1862186827642766184908384a2b4602130321086a774a62186b086a2764276b0656184a064806465b284a2846074baa8b798b7a6b786b782b798a797b674b6b276) = box22006_10_gram12_run32 :=
  run_from_eq row22006Orientation.signs 32 29 0xa14343a2a382a342a1428271432121307120321071ba70a9b18621864276b17571a4618484a2a1428421a19021307120321074b682b6b186a1862186827642766184908384a2b4602130321086a774a62186b086a2764276b0656184a064806465b284a2846074baa8b798b7a6b786b782b798a797b674b6b276 box22006_10_gram12_run0_eq (box22006_10_gram12_run32_eq)

def box22006_10_gram12 : Tree 12 := .close 61 0xa14343a2a382a342a1428271432121307120321071ba70a9b18621864276b17571a4618484a2a1428421a19021307120321074b682b6b186a1862186827642766184908384a2b4602130321086a774a62186b086a2764276b0656184a064806465b284a2846074baa8b798b7a6b786b782b798a797b674b6b276
private theorem box22006_10_gram12_checked : box22006_10_gram12.checkToFrom row22006Orientation.signs (fun _ => false) box22006_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box22006_10_gram12_run (by decide +kernel)

private def box22006_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram11_right.bind (run row22006Orientation.signs 32 0xa283a382a3428241423184214321213032102186427661a484a243a2a13221307420321082b621864276618484a2a3822130321086a774a62186a276618484a284607420a3b8a8b7a6b786b782b770b6b276))).map Grid.toRows)
private def box22006_10_gram13_run0 : Option (Grid 12) := box22006_10_gram13_run0Rows.map Grid.ofRows
private theorem box22006_10_gram13_run0_eq : (box22006_10_gram11_right.bind (run row22006Orientation.signs 32 0xa283a382a3428241423184214321213032102186427661a484a243a2a13221307420321082b621864276618484a2a3822130321086a774a62186a276618484a284607420a3b8a8b7a6b786b782b770b6b276)) = box22006_10_gram13_run0 := by decide +kernel

private def box22006_10_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram13_run0.bind (run row22006Orientation.signs 9 0xa283a382a342824142318421432121303210))).map Grid.toRows)
private def box22006_10_gram13_run32 : Option (Grid 12) := box22006_10_gram13_run32Rows.map Grid.ofRows
private theorem box22006_10_gram13_run32_eq : (box22006_10_gram13_run0.bind (run row22006Orientation.signs 9 0xa283a382a342824142318421432121303210)) = box22006_10_gram13_run32 := by decide +kernel

private theorem box22006_10_gram13_run : box22006_10_gram11_right.bind (run row22006Orientation.signs 41 0xa283a382a3428241423184214321213032102186427661a484a243a2a13221307420321082b621864276618484a2a3822130321086a774a62186a276618484a284607420a3b8a8b7a6b786b782b770b6b276) = box22006_10_gram13_run32 :=
  run_from_eq row22006Orientation.signs 32 9 0xa283a382a3428241423184214321213032102186427661a484a243a2a13221307420321082b621864276618484a2a3822130321086a774a62186a276618484a284607420a3b8a8b7a6b786b782b770b6b276 box22006_10_gram13_run0_eq (box22006_10_gram13_run32_eq)

def box22006_10_gram13 : Tree 12 := .close 41 0xa283a382a3428241423184214321213032102186427661a484a243a2a13221307420321082b621864276618484a2a3822130321086a774a62186a276618484a284607420a3b8a8b7a6b786b782b770b6b276
private theorem box22006_10_gram13_checked : box22006_10_gram13.checkToFrom row22006Orientation.signs (fun _ => false) box22006_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box22006_10_gram13_run (by decide +kernel)

def box22006_10_gram11 : Tree 12 := .split 7 0xb460b08686a7a6b7a09784b670b6 7 11 (-82238134238894) box22006_10_gram12 box22006_10_gram13
private theorem box22006_10_gram11_checked : box22006_10_gram11.checkToFrom row22006Orientation.signs (fun _ => false) box22006_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box22006_10_gram11_run box22006_10_gram11_left_eq box22006_10_gram11_right_eq box22006_10_gram12_checked box22006_10_gram13_checked

def box22006_10_gram9 : Tree 12 := .split 4 0xb062a6b8a8b7b276 6 11 (44204406539927) box22006_10_gram10 box22006_10_gram11
private theorem box22006_10_gram9_checked : box22006_10_gram9.checkToFrom row22006Orientation.signs (fun _ => false) box22006_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box22006_10_gram9_run box22006_10_gram9_left_eq box22006_10_gram9_right_eq box22006_10_gram10_checked box22006_10_gram11_checked

def box22006_10_gram5 : Tree 12 := .split 3 0x84a774b6b096 7 11 (-93368128789781) box22006_10_gram6 box22006_10_gram9
private theorem box22006_10_gram5_checked : box22006_10_gram5.checkToFrom row22006Orientation.signs (fun _ => false) box22006_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box22006_10_gram5_run box22006_10_gram5_left_eq box22006_10_gram5_right_eq box22006_10_gram6_checked box22006_10_gram9_checked

private def box22006_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram4_right.bind (run row22006Orientation.signs 3 0x706484b674b6))).map Grid.toRows)
private def box22006_10_gram14_run0 : Option (Grid 12) := box22006_10_gram14_run0Rows.map Grid.ofRows
private theorem box22006_10_gram14_run0_eq : (box22006_10_gram4_right.bind (run row22006Orientation.signs 3 0x706484b674b6)) = box22006_10_gram14_run0 := by decide +kernel

private theorem box22006_10_gram14_run : box22006_10_gram4_right.bind (run row22006Orientation.signs 3 0x706484b674b6) = box22006_10_gram14_run0 :=
  box22006_10_gram14_run0_eq

private def box22006_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_10_gram14_run0 0 0 7 11 (-93368128789781) false).map Grid.toRows)
private def box22006_10_gram14_left : Option (Grid 12) := box22006_10_gram14_leftRows.map Grid.ofRows
private theorem box22006_10_gram14_left_eq : splitChild? row22006Orientation.signs box22006_10_gram14_run0 0 0 7 11 (-93368128789781) false = box22006_10_gram14_left := by decide +kernel

private def box22006_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_10_gram14_run0 0 0 7 11 (-93368128789781) true).map Grid.toRows)
private def box22006_10_gram14_right : Option (Grid 12) := box22006_10_gram14_rightRows.map Grid.ofRows
private theorem box22006_10_gram14_right_eq : splitChild? row22006Orientation.signs box22006_10_gram14_run0 0 0 7 11 (-93368128789781) true = box22006_10_gram14_right := by decide +kernel

private def box22006_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram14_left.bind (run row22006Orientation.signs 16 0x618484608064b08384a7b3876372b04263b973b8a8b7b4a7b397b09774b6b276))).map Grid.toRows)
private def box22006_10_gram15_run0 : Option (Grid 12) := box22006_10_gram15_run0Rows.map Grid.ofRows
private theorem box22006_10_gram15_run0_eq : (box22006_10_gram14_left.bind (run row22006Orientation.signs 16 0x618484608064b08384a7b3876372b04263b973b8a8b7b4a7b397b09774b6b276)) = box22006_10_gram15_run0 := by decide +kernel

private theorem box22006_10_gram15_run : box22006_10_gram14_left.bind (run row22006Orientation.signs 16 0x618484608064b08384a7b3876372b04263b973b8a8b7b4a7b397b09774b6b276) = box22006_10_gram15_run0 :=
  box22006_10_gram15_run0_eq

private def box22006_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_10_gram15_run0 0 0 6 11 (79436896650866) false).map Grid.toRows)
private def box22006_10_gram15_left : Option (Grid 12) := box22006_10_gram15_leftRows.map Grid.ofRows
private theorem box22006_10_gram15_left_eq : splitChild? row22006Orientation.signs box22006_10_gram15_run0 0 0 6 11 (79436896650866) false = box22006_10_gram15_left := by decide +kernel

private def box22006_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_10_gram15_run0 0 0 6 11 (79436896650866) true).map Grid.toRows)
private def box22006_10_gram15_right : Option (Grid 12) := box22006_10_gram15_rightRows.map Grid.ofRows
private theorem box22006_10_gram15_right_eq : splitChild? row22006Orientation.signs box22006_10_gram15_run0 0 0 6 11 (79436896650866) true = box22006_10_gram15_right := by decide +kernel

private theorem box22006_10_gram16_run : box22006_10_gram15_left.bind (run row22006Orientation.signs 0 0x0) = box22006_10_gram15_left :=
  run_from_zero row22006Orientation.signs 0 box22006_10_gram15_left

private def box22006_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_10_gram15_left 0 0 7 11 (-104498123340668) false).map Grid.toRows)
private def box22006_10_gram16_left : Option (Grid 12) := box22006_10_gram16_leftRows.map Grid.ofRows
private theorem box22006_10_gram16_left_eq : splitChild? row22006Orientation.signs box22006_10_gram15_left 0 0 7 11 (-104498123340668) false = box22006_10_gram16_left := by decide +kernel

private def box22006_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_10_gram15_left 0 0 7 11 (-104498123340668) true).map Grid.toRows)
private def box22006_10_gram16_right : Option (Grid 12) := box22006_10_gram16_rightRows.map Grid.ofRows
private theorem box22006_10_gram16_right_eq : splitChild? row22006Orientation.signs box22006_10_gram15_left 0 0 7 11 (-104498123340668) true = box22006_10_gram16_right := by decide +kernel

private def box22006_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram16_left.bind (run row22006Orientation.signs 32 0x4321213043103210408621a4806484a260524231502182402130321084a7a186427682a421a46184806484a243a2a132846074baa3b8a8b7a6b786b765b7b397b38774b6))).map Grid.toRows)
private def box22006_10_gram17_run0 : Option (Grid 12) := box22006_10_gram17_run0Rows.map Grid.ofRows
private theorem box22006_10_gram17_run0_eq : (box22006_10_gram16_left.bind (run row22006Orientation.signs 32 0x4321213043103210408621a4806484a260524231502182402130321084a7a186427682a421a46184806484a243a2a132846074baa3b8a8b7a6b786b765b7b397b38774b6)) = box22006_10_gram17_run0 := by decide +kernel

private def box22006_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram17_run0.bind (run row22006Orientation.signs 2 0x43212130))).map Grid.toRows)
private def box22006_10_gram17_run32 : Option (Grid 12) := box22006_10_gram17_run32Rows.map Grid.ofRows
private theorem box22006_10_gram17_run32_eq : (box22006_10_gram17_run0.bind (run row22006Orientation.signs 2 0x43212130)) = box22006_10_gram17_run32 := by decide +kernel

private theorem box22006_10_gram17_run : box22006_10_gram16_left.bind (run row22006Orientation.signs 34 0x4321213043103210408621a4806484a260524231502182402130321084a7a186427682a421a46184806484a243a2a132846074baa3b8a8b7a6b786b765b7b397b38774b6) = box22006_10_gram17_run32 :=
  run_from_eq row22006Orientation.signs 32 2 0x4321213043103210408621a4806484a260524231502182402130321084a7a186427682a421a46184806484a243a2a132846074baa3b8a8b7a6b786b765b7b397b38774b6 box22006_10_gram17_run0_eq (box22006_10_gram17_run32_eq)

def box22006_10_gram17 : Tree 12 := .close 34 0x4321213043103210408621a4806484a260524231502182402130321084a7a186427682a421a46184806484a243a2a132846074baa3b8a8b7a6b786b765b7b397b38774b6
private theorem box22006_10_gram17_checked : box22006_10_gram17.checkToFrom row22006Orientation.signs (fun _ => false) box22006_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box22006_10_gram17_run (by decide +kernel)

private def box22006_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram16_right.bind (run row22006Orientation.signs 32 0x432121303210427621a443a274624231a1902130321074baa186a27621a4618443a2a042b460a6b784a7a297b096a1866184a0649083b042a6b8a3b8a9b7a8b798b7a6b786b798a7b397a397a09797b692b6b276))).map Grid.toRows)
private def box22006_10_gram18_run0 : Option (Grid 12) := box22006_10_gram18_run0Rows.map Grid.ofRows
private theorem box22006_10_gram18_run0_eq : (box22006_10_gram16_right.bind (run row22006Orientation.signs 32 0x432121303210427621a443a274624231a1902130321074baa186a27621a4618443a2a042b460a6b784a7a297b096a1866184a0649083b042a6b8a3b8a9b7a8b798b7a6b786b798a7b397a397a09797b692b6b276)) = box22006_10_gram18_run0 := by decide +kernel

private def box22006_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram18_run0.bind (run row22006Orientation.signs 10 0x432121303210427621a443a274624231a1902130))).map Grid.toRows)
private def box22006_10_gram18_run32 : Option (Grid 12) := box22006_10_gram18_run32Rows.map Grid.ofRows
private theorem box22006_10_gram18_run32_eq : (box22006_10_gram18_run0.bind (run row22006Orientation.signs 10 0x432121303210427621a443a274624231a1902130)) = box22006_10_gram18_run32 := by decide +kernel

private theorem box22006_10_gram18_run : box22006_10_gram16_right.bind (run row22006Orientation.signs 42 0x432121303210427621a443a274624231a1902130321074baa186a27621a4618443a2a042b460a6b784a7a297b096a1866184a0649083b042a6b8a3b8a9b7a8b798b7a6b786b798a7b397a397a09797b692b6b276) = box22006_10_gram18_run32 :=
  run_from_eq row22006Orientation.signs 32 10 0x432121303210427621a443a274624231a1902130321074baa186a27621a4618443a2a042b460a6b784a7a297b096a1866184a0649083b042a6b8a3b8a9b7a8b798b7a6b786b798a7b397a397a09797b692b6b276 box22006_10_gram18_run0_eq (box22006_10_gram18_run32_eq)

def box22006_10_gram18 : Tree 12 := .close 42 0x432121303210427621a443a274624231a1902130321074baa186a27621a4618443a2a042b460a6b784a7a297b096a1866184a0649083b042a6b8a3b8a9b7a8b798b7a6b786b798a7b397a397a09797b692b6b276
private theorem box22006_10_gram18_checked : box22006_10_gram18.checkToFrom row22006Orientation.signs (fun _ => false) box22006_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box22006_10_gram18_run (by decide +kernel)

def box22006_10_gram16 : Tree 12 := .split 0 0x0 7 11 (-104498123340668) box22006_10_gram17 box22006_10_gram18
private theorem box22006_10_gram16_checked : box22006_10_gram16.checkToFrom row22006Orientation.signs (fun _ => false) box22006_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box22006_10_gram16_run box22006_10_gram16_left_eq box22006_10_gram16_right_eq box22006_10_gram17_checked box22006_10_gram18_checked

private def box22006_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram15_right.bind (run row22006Orientation.signs 20 0x312032b6b396b38621a4a164a1636352b240613063b9a3b8a6b765b7b4a774b6b396b096b386b276))).map Grid.toRows)
private def box22006_10_gram19_run0 : Option (Grid 12) := box22006_10_gram19_run0Rows.map Grid.ofRows
private theorem box22006_10_gram19_run0_eq : (box22006_10_gram15_right.bind (run row22006Orientation.signs 20 0x312032b6b396b38621a4a164a1636352b240613063b9a3b8a6b765b7b4a774b6b396b096b386b276)) = box22006_10_gram19_run0 := by decide +kernel

private theorem box22006_10_gram19_run : box22006_10_gram15_right.bind (run row22006Orientation.signs 20 0x312032b6b396b38621a4a164a1636352b240613063b9a3b8a6b765b7b4a774b6b396b096b386b276) = box22006_10_gram19_run0 :=
  box22006_10_gram19_run0_eq

def box22006_10_gram19 : Tree 12 := .close 20 0x312032b6b396b38621a4a164a1636352b240613063b9a3b8a6b765b7b4a774b6b396b096b386b276
private theorem box22006_10_gram19_checked : box22006_10_gram19.checkToFrom row22006Orientation.signs (fun _ => false) box22006_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box22006_10_gram19_run (by decide +kernel)

def box22006_10_gram15 : Tree 12 := .split 16 0x618484608064b08384a7b3876372b04263b973b8a8b7b4a7b397b09774b6b276 6 11 (79436896650866) box22006_10_gram16 box22006_10_gram19
private theorem box22006_10_gram15_checked : box22006_10_gram15.checkToFrom row22006Orientation.signs (fun _ => false) box22006_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box22006_10_gram15_run box22006_10_gram15_left_eq box22006_10_gram15_right_eq box22006_10_gram16_checked box22006_10_gram19_checked

private def box22006_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram14_right.bind (run row22006Orientation.signs 1 0xa8b7))).map Grid.toRows)
private def box22006_10_gram20_run0 : Option (Grid 12) := box22006_10_gram20_run0Rows.map Grid.ofRows
private theorem box22006_10_gram20_run0_eq : (box22006_10_gram14_right.bind (run row22006Orientation.signs 1 0xa8b7)) = box22006_10_gram20_run0 := by decide +kernel

private theorem box22006_10_gram20_run : box22006_10_gram14_right.bind (run row22006Orientation.signs 1 0xa8b7) = box22006_10_gram20_run0 :=
  box22006_10_gram20_run0_eq

private def box22006_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_10_gram20_run0 0 0 6 11 (79436896650866) false).map Grid.toRows)
private def box22006_10_gram20_left : Option (Grid 12) := box22006_10_gram20_leftRows.map Grid.ofRows
private theorem box22006_10_gram20_left_eq : splitChild? row22006Orientation.signs box22006_10_gram20_run0 0 0 6 11 (79436896650866) false = box22006_10_gram20_left := by decide +kernel

private def box22006_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_10_gram20_run0 0 0 6 11 (79436896650866) true).map Grid.toRows)
private def box22006_10_gram20_right : Option (Grid 12) := box22006_10_gram20_rightRows.map Grid.ofRows
private theorem box22006_10_gram20_right_eq : splitChild? row22006Orientation.signs box22006_10_gram20_run0 0 0 6 11 (79436896650866) true = box22006_10_gram20_right := by decide +kernel

private def box22006_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram20_left.bind (run row22006Orientation.signs 4 0xa6b886b798a784a7))).map Grid.toRows)
private def box22006_10_gram21_run0 : Option (Grid 12) := box22006_10_gram21_run0Rows.map Grid.ofRows
private theorem box22006_10_gram21_run0_eq : (box22006_10_gram20_left.bind (run row22006Orientation.signs 4 0xa6b886b798a784a7)) = box22006_10_gram21_run0 := by decide +kernel

private theorem box22006_10_gram21_run : box22006_10_gram20_left.bind (run row22006Orientation.signs 4 0xa6b886b798a784a7) = box22006_10_gram21_run0 :=
  box22006_10_gram21_run0_eq

private def box22006_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_10_gram21_run0 0 0 7 11 (-82238134238894) false).map Grid.toRows)
private def box22006_10_gram21_left : Option (Grid 12) := box22006_10_gram21_leftRows.map Grid.ofRows
private theorem box22006_10_gram21_left_eq : splitChild? row22006Orientation.signs box22006_10_gram21_run0 0 0 7 11 (-82238134238894) false = box22006_10_gram21_left := by decide +kernel

private def box22006_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_10_gram21_run0 0 0 7 11 (-82238134238894) true).map Grid.toRows)
private def box22006_10_gram21_right : Option (Grid 12) := box22006_10_gram21_rightRows.map Grid.ofRows
private theorem box22006_10_gram21_right_eq : splitChild? row22006Orientation.signs box22006_10_gram21_run0 0 0 7 11 (-82238134238894) true = box22006_10_gram21_right := by decide +kernel

private def box22006_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram21_left.bind (run row22006Orientation.signs 32 0xa083a342a04280424231403143212130321084a7a086427621a4825343a27462a042423121303210a18661a421a443a221303210a18661a421a482b6a18642766184a1908460a3b886a784a7b39774a6a276a06473b8a8b7a6b7b397a09797b674b6b276))).map Grid.toRows)
private def box22006_10_gram22_run0 : Option (Grid 12) := box22006_10_gram22_run0Rows.map Grid.ofRows
private theorem box22006_10_gram22_run0_eq : (box22006_10_gram21_left.bind (run row22006Orientation.signs 32 0xa083a342a04280424231403143212130321084a7a086427621a4825343a27462a042423121303210a18661a421a443a221303210a18661a421a482b6a18642766184a1908460a3b886a784a7b39774a6a276a06473b8a8b7a6b7b397a09797b674b6b276)) = box22006_10_gram22_run0 := by decide +kernel

private def box22006_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram22_run0.bind (run row22006Orientation.signs 18 0xa083a342a04280424231403143212130321084a7a086427621a4825343a27462a0424231))).map Grid.toRows)
private def box22006_10_gram22_run32 : Option (Grid 12) := box22006_10_gram22_run32Rows.map Grid.ofRows
private theorem box22006_10_gram22_run32_eq : (box22006_10_gram22_run0.bind (run row22006Orientation.signs 18 0xa083a342a04280424231403143212130321084a7a086427621a4825343a27462a0424231)) = box22006_10_gram22_run32 := by decide +kernel

private theorem box22006_10_gram22_run : box22006_10_gram21_left.bind (run row22006Orientation.signs 50 0xa083a342a04280424231403143212130321084a7a086427621a4825343a27462a042423121303210a18661a421a443a221303210a18661a421a482b6a18642766184a1908460a3b886a784a7b39774a6a276a06473b8a8b7a6b7b397a09797b674b6b276) = box22006_10_gram22_run32 :=
  run_from_eq row22006Orientation.signs 32 18 0xa083a342a04280424231403143212130321084a7a086427621a4825343a27462a042423121303210a18661a421a443a221303210a18661a421a482b6a18642766184a1908460a3b886a784a7b39774a6a276a06473b8a8b7a6b7b397a09797b674b6b276 box22006_10_gram22_run0_eq (box22006_10_gram22_run32_eq)

def box22006_10_gram22 : Tree 12 := .close 50 0xa083a342a04280424231403143212130321084a7a086427621a4825343a27462a042423121303210a18661a421a443a221303210a18661a421a482b6a18642766184a1908460a3b886a784a7b39774a6a276a06473b8a8b7a6b7b397a09797b674b6b276
private theorem box22006_10_gram22_checked : box22006_10_gram22.checkToFrom row22006Orientation.signs (fun _ => false) box22006_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box22006_10_gram22_run (by decide +kernel)

private def box22006_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram21_right.bind (run row22006Orientation.signs 23 0x213032102186618484a2427674b6b4608460b096908386a774a6a276806484a2b052a8b798b7a6b782b797b6b276))).map Grid.toRows)
private def box22006_10_gram23_run0 : Option (Grid 12) := box22006_10_gram23_run0Rows.map Grid.ofRows
private theorem box22006_10_gram23_run0_eq : (box22006_10_gram21_right.bind (run row22006Orientation.signs 23 0x213032102186618484a2427674b6b4608460b096908386a774a6a276806484a2b052a8b798b7a6b782b797b6b276)) = box22006_10_gram23_run0 := by decide +kernel

private theorem box22006_10_gram23_run : box22006_10_gram21_right.bind (run row22006Orientation.signs 23 0x213032102186618484a2427674b6b4608460b096908386a774a6a276806484a2b052a8b798b7a6b782b797b6b276) = box22006_10_gram23_run0 :=
  box22006_10_gram23_run0_eq

private def box22006_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_10_gram23_run0 0 0 6 11 (70628774123131) false).map Grid.toRows)
private def box22006_10_gram23_left : Option (Grid 12) := box22006_10_gram23_leftRows.map Grid.ofRows
private theorem box22006_10_gram23_left_eq : splitChild? row22006Orientation.signs box22006_10_gram23_run0 0 0 6 11 (70628774123131) false = box22006_10_gram23_left := by decide +kernel

private def box22006_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_10_gram23_run0 0 0 6 11 (70628774123131) true).map Grid.toRows)
private def box22006_10_gram23_right : Option (Grid 12) := box22006_10_gram23_rightRows.map Grid.ofRows
private theorem box22006_10_gram23_right_eq : splitChild? row22006Orientation.signs box22006_10_gram23_run0 0 0 6 11 (70628774123131) true = box22006_10_gram23_right := by decide +kernel

private def box22006_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram23_left.bind (run row22006Orientation.signs 19 0xa382a34282414321213032102186a2764276618484a274baa6b774b682b6b276b46021303210))).map Grid.toRows)
private def box22006_10_gram24_run0 : Option (Grid 12) := box22006_10_gram24_run0Rows.map Grid.ofRows
private theorem box22006_10_gram24_run0_eq : (box22006_10_gram23_left.bind (run row22006Orientation.signs 19 0xa382a34282414321213032102186a2764276618484a274baa6b774b682b6b276b46021303210)) = box22006_10_gram24_run0 := by decide +kernel

private theorem box22006_10_gram24_run : box22006_10_gram23_left.bind (run row22006Orientation.signs 19 0xa382a34282414321213032102186a2764276618484a274baa6b774b682b6b276b46021303210) = box22006_10_gram24_run0 :=
  box22006_10_gram24_run0_eq

def box22006_10_gram24 : Tree 12 := .close 19 0xa382a34282414321213032102186a2764276618484a274baa6b774b682b6b276b46021303210
private theorem box22006_10_gram24_checked : box22006_10_gram24.checkToFrom row22006Orientation.signs (fun _ => false) box22006_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box22006_10_gram24_run (by decide +kernel)

private def box22006_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram23_right.bind (run row22006Orientation.signs 32 0x824384a243a2a38282414231842143212130321084a774b682b674a62186a2764276618484a243a28421b460a3b8b398a6b786b782b798b674b682b6b096b386b276b460213063103210))).map Grid.toRows)
private def box22006_10_gram25_run0 : Option (Grid 12) := box22006_10_gram25_run0Rows.map Grid.ofRows
private theorem box22006_10_gram25_run0_eq : (box22006_10_gram23_right.bind (run row22006Orientation.signs 32 0x824384a243a2a38282414231842143212130321084a774b682b674a62186a2764276618484a243a28421b460a3b8b398a6b786b782b798b674b682b6b096b386b276b460213063103210)) = box22006_10_gram25_run0 := by decide +kernel

private def box22006_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram25_run0.bind (run row22006Orientation.signs 5 0x824384a243a2a3828241))).map Grid.toRows)
private def box22006_10_gram25_run32 : Option (Grid 12) := box22006_10_gram25_run32Rows.map Grid.ofRows
private theorem box22006_10_gram25_run32_eq : (box22006_10_gram25_run0.bind (run row22006Orientation.signs 5 0x824384a243a2a3828241)) = box22006_10_gram25_run32 := by decide +kernel

private theorem box22006_10_gram25_run : box22006_10_gram23_right.bind (run row22006Orientation.signs 37 0x824384a243a2a38282414231842143212130321084a774b682b674a62186a2764276618484a243a28421b460a3b8b398a6b786b782b798b674b682b6b096b386b276b460213063103210) = box22006_10_gram25_run32 :=
  run_from_eq row22006Orientation.signs 32 5 0x824384a243a2a38282414231842143212130321084a774b682b674a62186a2764276618484a243a28421b460a3b8b398a6b786b782b798b674b682b6b096b386b276b460213063103210 box22006_10_gram25_run0_eq (box22006_10_gram25_run32_eq)

def box22006_10_gram25 : Tree 12 := .close 37 0x824384a243a2a38282414231842143212130321084a774b682b674a62186a2764276618484a243a28421b460a3b8b398a6b786b782b798b674b682b6b096b386b276b460213063103210
private theorem box22006_10_gram25_checked : box22006_10_gram25.checkToFrom row22006Orientation.signs (fun _ => false) box22006_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box22006_10_gram25_run (by decide +kernel)

def box22006_10_gram23 : Tree 12 := .split 23 0x213032102186618484a2427674b6b4608460b096908386a774a6a276806484a2b052a8b798b7a6b782b797b6b276 6 11 (70628774123131) box22006_10_gram24 box22006_10_gram25
private theorem box22006_10_gram23_checked : box22006_10_gram23.checkToFrom row22006Orientation.signs (fun _ => false) box22006_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box22006_10_gram23_run box22006_10_gram23_left_eq box22006_10_gram23_right_eq box22006_10_gram24_checked box22006_10_gram25_checked

def box22006_10_gram21 : Tree 12 := .split 4 0xa6b886b798a784a7 7 11 (-82238134238894) box22006_10_gram22 box22006_10_gram23
private theorem box22006_10_gram21_checked : box22006_10_gram21.checkToFrom row22006Orientation.signs (fun _ => false) box22006_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box22006_10_gram21_run box22006_10_gram21_left_eq box22006_10_gram21_right_eq box22006_10_gram22_checked box22006_10_gram23_checked

private def box22006_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram20_right.bind (run row22006Orientation.signs 3 0x706498a774b6))).map Grid.toRows)
private def box22006_10_gram26_run0 : Option (Grid 12) := box22006_10_gram26_run0Rows.map Grid.ofRows
private theorem box22006_10_gram26_run0_eq : (box22006_10_gram20_right.bind (run row22006Orientation.signs 3 0x706498a774b6)) = box22006_10_gram26_run0 := by decide +kernel

private theorem box22006_10_gram26_run : box22006_10_gram20_right.bind (run row22006Orientation.signs 3 0x706498a774b6) = box22006_10_gram26_run0 :=
  box22006_10_gram26_run0_eq

private def box22006_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_10_gram26_run0 0 0 7 11 (-82238134238894) false).map Grid.toRows)
private def box22006_10_gram26_left : Option (Grid 12) := box22006_10_gram26_leftRows.map Grid.ofRows
private theorem box22006_10_gram26_left_eq : splitChild? row22006Orientation.signs box22006_10_gram26_run0 0 0 7 11 (-82238134238894) false = box22006_10_gram26_left := by decide +kernel

private def box22006_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_10_gram26_run0 0 0 7 11 (-82238134238894) true).map Grid.toRows)
private def box22006_10_gram26_right : Option (Grid 12) := box22006_10_gram26_rightRows.map Grid.ofRows
private theorem box22006_10_gram26_right_eq : splitChild? row22006Orientation.signs box22006_10_gram26_run0 0 0 7 11 (-82238134238894) true = box22006_10_gram26_right := by decide +kernel

private def box22006_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram26_left.bind (run row22006Orientation.signs 32 0x31606130631063b9b386618460b263a28460a640b2403210a3b8b4a784a7b096427621a460b2a092b2402130b31074bab4a7a297a09774b6b042b46092404296b096a186a08661848064b083908394a2a642b042a04280429460846084a7b397a29782a6b052a9b7a8b798b7a6b786b7b4a797b674b692b6b276))).map Grid.toRows)
private def box22006_10_gram27_run0 : Option (Grid 12) := box22006_10_gram27_run0Rows.map Grid.ofRows
private theorem box22006_10_gram27_run0_eq : (box22006_10_gram26_left.bind (run row22006Orientation.signs 32 0x31606130631063b9b386618460b263a28460a640b2403210a3b8b4a784a7b096427621a460b2a092b2402130b31074bab4a7a297a09774b6b042b46092404296b096a186a08661848064b083908394a2a642b042a04280429460846084a7b397a29782a6b052a9b7a8b798b7a6b786b7b4a797b674b692b6b276)) = box22006_10_gram27_run0 := by decide +kernel

private def box22006_10_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram27_run0.bind (run row22006Orientation.signs 29 0x31606130631063b9b386618460b263a28460a640b2403210a3b8b4a784a7b096427621a460b2a092b2402130b31074bab4a7a297a09774b6b042))).map Grid.toRows)
private def box22006_10_gram27_run32 : Option (Grid 12) := box22006_10_gram27_run32Rows.map Grid.ofRows
private theorem box22006_10_gram27_run32_eq : (box22006_10_gram27_run0.bind (run row22006Orientation.signs 29 0x31606130631063b9b386618460b263a28460a640b2403210a3b8b4a784a7b096427621a460b2a092b2402130b31074bab4a7a297a09774b6b042)) = box22006_10_gram27_run32 := by decide +kernel

private theorem box22006_10_gram27_run : box22006_10_gram26_left.bind (run row22006Orientation.signs 61 0x31606130631063b9b386618460b263a28460a640b2403210a3b8b4a784a7b096427621a460b2a092b2402130b31074bab4a7a297a09774b6b042b46092404296b096a186a08661848064b083908394a2a642b042a04280429460846084a7b397a29782a6b052a9b7a8b798b7a6b786b7b4a797b674b692b6b276) = box22006_10_gram27_run32 :=
  run_from_eq row22006Orientation.signs 32 29 0x31606130631063b9b386618460b263a28460a640b2403210a3b8b4a784a7b096427621a460b2a092b2402130b31074bab4a7a297a09774b6b042b46092404296b096a186a08661848064b083908394a2a642b042a04280429460846084a7b397a29782a6b052a9b7a8b798b7a6b786b7b4a797b674b692b6b276 box22006_10_gram27_run0_eq (box22006_10_gram27_run32_eq)

def box22006_10_gram27 : Tree 12 := .close 61 0x31606130631063b9b386618460b263a28460a640b2403210a3b8b4a784a7b096427621a460b2a092b2402130b31074bab4a7a297a09774b6b042b46092404296b096a186a08661848064b083908394a2a642b042a04280429460846084a7b397a29782a6b052a9b7a8b798b7a6b786b7b4a797b674b692b6b276
private theorem box22006_10_gram27_checked : box22006_10_gram27.checkToFrom row22006Orientation.signs (fun _ => false) box22006_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box22006_10_gram27_run (by decide +kernel)

private def box22006_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram26_right.bind (run row22006Orientation.signs 24 0x9083946080a6b096a0869083a04280a6a276a042a6b7a297a064b052a6b8a9b7a8b798b7a6b786b7a09797b692b6b276))).map Grid.toRows)
private def box22006_10_gram28_run0 : Option (Grid 12) := box22006_10_gram28_run0Rows.map Grid.ofRows
private theorem box22006_10_gram28_run0_eq : (box22006_10_gram26_right.bind (run row22006Orientation.signs 24 0x9083946080a6b096a0869083a04280a6a276a042a6b7a297a064b052a6b8a9b7a8b798b7a6b786b7a09797b692b6b276)) = box22006_10_gram28_run0 := by decide +kernel

private theorem box22006_10_gram28_run : box22006_10_gram26_right.bind (run row22006Orientation.signs 24 0x9083946080a6b096a0869083a04280a6a276a042a6b7a297a064b052a6b8a9b7a8b798b7a6b786b7a09797b692b6b276) = box22006_10_gram28_run0 :=
  box22006_10_gram28_run0_eq

private def box22006_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_10_gram28_run0 0 0 6 11 (88245019178601) false).map Grid.toRows)
private def box22006_10_gram28_left : Option (Grid 12) := box22006_10_gram28_leftRows.map Grid.ofRows
private theorem box22006_10_gram28_left_eq : splitChild? row22006Orientation.signs box22006_10_gram28_run0 0 0 6 11 (88245019178601) false = box22006_10_gram28_left := by decide +kernel

private def box22006_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_10_gram28_run0 0 0 6 11 (88245019178601) true).map Grid.toRows)
private def box22006_10_gram28_right : Option (Grid 12) := box22006_10_gram28_rightRows.map Grid.ofRows
private theorem box22006_10_gram28_right_eq : splitChild? row22006Orientation.signs box22006_10_gram28_run0 0 0 6 11 (88245019178601) true = box22006_10_gram28_right := by decide +kernel

private def box22006_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram28_left.bind (run row22006Orientation.signs 23 0xa940942042964276a064908394a290a260a240a2a092907292a074ba70a9a9b7a6b7a29798b697b692b6b276b460))).map Grid.toRows)
private def box22006_10_gram29_run0 : Option (Grid 12) := box22006_10_gram29_run0Rows.map Grid.ofRows
private theorem box22006_10_gram29_run0_eq : (box22006_10_gram28_left.bind (run row22006Orientation.signs 23 0xa940942042964276a064908394a290a260a240a2a092907292a074ba70a9a9b7a6b7a29798b697b692b6b276b460)) = box22006_10_gram29_run0 := by decide +kernel

private theorem box22006_10_gram29_run : box22006_10_gram28_left.bind (run row22006Orientation.signs 23 0xa940942042964276a064908394a290a260a240a2a092907292a074ba70a9a9b7a6b7a29798b697b692b6b276b460) = box22006_10_gram29_run0 :=
  box22006_10_gram29_run0_eq

def box22006_10_gram29 : Tree 12 := .close 23 0xa940942042964276a064908394a290a260a240a2a092907292a074ba70a9a9b7a6b7a29798b697b692b6b276b460
private theorem box22006_10_gram29_checked : box22006_10_gram29.checkToFrom row22006Orientation.signs (fun _ => false) box22006_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box22006_10_gram29_run (by decide +kernel)

private def box22006_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram28_right.bind (run row22006Orientation.signs 9 0xa920a9b7a297a09797b692b670b6b096b276))).map Grid.toRows)
private def box22006_10_gram30_run0 : Option (Grid 12) := box22006_10_gram30_run0Rows.map Grid.ofRows
private theorem box22006_10_gram30_run0_eq : (box22006_10_gram28_right.bind (run row22006Orientation.signs 9 0xa920a9b7a297a09797b692b670b6b096b276)) = box22006_10_gram30_run0 := by decide +kernel

private theorem box22006_10_gram30_run : box22006_10_gram28_right.bind (run row22006Orientation.signs 9 0xa920a9b7a297a09797b692b670b6b096b276) = box22006_10_gram30_run0 :=
  box22006_10_gram30_run0_eq

def box22006_10_gram30 : Tree 12 := .close 9 0xa920a9b7a297a09797b692b670b6b096b276
private theorem box22006_10_gram30_checked : box22006_10_gram30.checkToFrom row22006Orientation.signs (fun _ => false) box22006_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box22006_10_gram30_run (by decide +kernel)

def box22006_10_gram28 : Tree 12 := .split 24 0x9083946080a6b096a0869083a04280a6a276a042a6b7a297a064b052a6b8a9b7a8b798b7a6b786b7a09797b692b6b276 6 11 (88245019178601) box22006_10_gram29 box22006_10_gram30
private theorem box22006_10_gram28_checked : box22006_10_gram28.checkToFrom row22006Orientation.signs (fun _ => false) box22006_10_gram26_right = true :=
  Tree.checkToFrom_split_eq box22006_10_gram28_run box22006_10_gram28_left_eq box22006_10_gram28_right_eq box22006_10_gram29_checked box22006_10_gram30_checked

def box22006_10_gram26 : Tree 12 := .split 3 0x706498a774b6 7 11 (-82238134238894) box22006_10_gram27 box22006_10_gram28
private theorem box22006_10_gram26_checked : box22006_10_gram26.checkToFrom row22006Orientation.signs (fun _ => false) box22006_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box22006_10_gram26_run box22006_10_gram26_left_eq box22006_10_gram26_right_eq box22006_10_gram27_checked box22006_10_gram28_checked

def box22006_10_gram20 : Tree 12 := .split 1 0xa8b7 6 11 (79436896650866) box22006_10_gram21 box22006_10_gram26
private theorem box22006_10_gram20_checked : box22006_10_gram20.checkToFrom row22006Orientation.signs (fun _ => false) box22006_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box22006_10_gram20_run box22006_10_gram20_left_eq box22006_10_gram20_right_eq box22006_10_gram21_checked box22006_10_gram26_checked

def box22006_10_gram14 : Tree 12 := .split 3 0x706484b674b6 7 11 (-93368128789781) box22006_10_gram15 box22006_10_gram20
private theorem box22006_10_gram14_checked : box22006_10_gram14.checkToFrom row22006Orientation.signs (fun _ => false) box22006_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box22006_10_gram14_run box22006_10_gram14_left_eq box22006_10_gram14_right_eq box22006_10_gram15_checked box22006_10_gram20_checked

def box22006_10_gram4 : Tree 12 := .split 0 0x0 6 11 (61820651595397) box22006_10_gram5 box22006_10_gram14
private theorem box22006_10_gram4_checked : box22006_10_gram4.checkToFrom row22006Orientation.signs (fun _ => false) box22006_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box22006_10_gram4_run box22006_10_gram4_left_eq box22006_10_gram4_right_eq box22006_10_gram5_checked box22006_10_gram14_checked

private def box22006_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram3_right.bind (run row22006Orientation.signs 5 0x87baa7b8a8b7b7a8a8b7))).map Grid.toRows)
private def box22006_10_gram31_run0 : Option (Grid 12) := box22006_10_gram31_run0Rows.map Grid.ofRows
private theorem box22006_10_gram31_run0_eq : (box22006_10_gram3_right.bind (run row22006Orientation.signs 5 0x87baa7b8a8b7b7a8a8b7)) = box22006_10_gram31_run0 := by decide +kernel

private theorem box22006_10_gram31_run : box22006_10_gram3_right.bind (run row22006Orientation.signs 5 0x87baa7b8a8b7b7a8a8b7) = box22006_10_gram31_run0 :=
  box22006_10_gram31_run0_eq

def box22006_10_gram31 : Tree 12 := .close 5 0x87baa7b8a8b7b7a8a8b7
private theorem box22006_10_gram31_checked : box22006_10_gram31.checkToFrom row22006Orientation.signs (fun _ => false) box22006_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box22006_10_gram31_run (by decide +kernel)

def box22006_10_gram3 : Tree 12 := .split 0 0x0 7 11 (-71108139688007) box22006_10_gram4 box22006_10_gram31
private theorem box22006_10_gram3_checked : box22006_10_gram3.checkToFrom row22006Orientation.signs (fun _ => false) box22006_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box22006_10_gram3_run box22006_10_gram3_left_eq box22006_10_gram3_right_eq box22006_10_gram4_checked box22006_10_gram31_checked

private def box22006_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram2_right.bind (run row22006Orientation.signs 3 0x653263b9b386))).map Grid.toRows)
private def box22006_10_gram32_run0 : Option (Grid 12) := box22006_10_gram32_run0Rows.map Grid.ofRows
private theorem box22006_10_gram32_run0_eq : (box22006_10_gram2_right.bind (run row22006Orientation.signs 3 0x653263b9b386)) = box22006_10_gram32_run0 := by decide +kernel

private theorem box22006_10_gram32_run : box22006_10_gram2_right.bind (run row22006Orientation.signs 3 0x653263b9b386) = box22006_10_gram32_run0 :=
  box22006_10_gram32_run0_eq

private def box22006_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_10_gram32_run0 0 0 7 11 (-71108139688007) false).map Grid.toRows)
private def box22006_10_gram32_left : Option (Grid 12) := box22006_10_gram32_leftRows.map Grid.ofRows
private theorem box22006_10_gram32_left_eq : splitChild? row22006Orientation.signs box22006_10_gram32_run0 0 0 7 11 (-71108139688007) false = box22006_10_gram32_left := by decide +kernel

private def box22006_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_10_gram32_run0 0 0 7 11 (-71108139688007) true).map Grid.toRows)
private def box22006_10_gram32_right : Option (Grid 12) := box22006_10_gram32_rightRows.map Grid.ofRows
private theorem box22006_10_gram32_right_eq : splitChild? row22006Orientation.signs box22006_10_gram32_run0 0 0 7 11 (-71108139688007) true = box22006_10_gram32_right := by decide +kernel

private def box22006_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram32_left.bind (run row22006Orientation.signs 15 0xa3424361613063b9a3b8b396b3864276b6756184635265b784a784b674b6))).map Grid.toRows)
private def box22006_10_gram33_run0 : Option (Grid 12) := box22006_10_gram33_run0Rows.map Grid.ofRows
private theorem box22006_10_gram33_run0_eq : (box22006_10_gram32_left.bind (run row22006Orientation.signs 15 0xa3424361613063b9a3b8b396b3864276b6756184635265b784a784b674b6)) = box22006_10_gram33_run0 := by decide +kernel

private theorem box22006_10_gram33_run : box22006_10_gram32_left.bind (run row22006Orientation.signs 15 0xa3424361613063b9a3b8b396b3864276b6756184635265b784a784b674b6) = box22006_10_gram33_run0 :=
  box22006_10_gram33_run0_eq

def box22006_10_gram33 : Tree 12 := .close 15 0xa3424361613063b9a3b8b396b3864276b6756184635265b784a784b674b6
private theorem box22006_10_gram33_checked : box22006_10_gram33.checkToFrom row22006Orientation.signs (fun _ => false) box22006_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box22006_10_gram33_run (by decide +kernel)

private def box22006_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_10_gram32_right.bind (run row22006Orientation.signs 5 0x87baa7b8a8b7b7a8a8b7))).map Grid.toRows)
private def box22006_10_gram34_run0 : Option (Grid 12) := box22006_10_gram34_run0Rows.map Grid.ofRows
private theorem box22006_10_gram34_run0_eq : (box22006_10_gram32_right.bind (run row22006Orientation.signs 5 0x87baa7b8a8b7b7a8a8b7)) = box22006_10_gram34_run0 := by decide +kernel

private theorem box22006_10_gram34_run : box22006_10_gram32_right.bind (run row22006Orientation.signs 5 0x87baa7b8a8b7b7a8a8b7) = box22006_10_gram34_run0 :=
  box22006_10_gram34_run0_eq

def box22006_10_gram34 : Tree 12 := .close 5 0x87baa7b8a8b7b7a8a8b7
private theorem box22006_10_gram34_checked : box22006_10_gram34.checkToFrom row22006Orientation.signs (fun _ => false) box22006_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box22006_10_gram34_run (by decide +kernel)

def box22006_10_gram32 : Tree 12 := .split 3 0x653263b9b386 7 11 (-71108139688007) box22006_10_gram33 box22006_10_gram34
private theorem box22006_10_gram32_checked : box22006_10_gram32.checkToFrom row22006Orientation.signs (fun _ => false) box22006_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box22006_10_gram32_run box22006_10_gram32_left_eq box22006_10_gram32_right_eq box22006_10_gram33_checked box22006_10_gram34_checked

def box22006_10_gram2 : Tree 12 := .split 14 0x32108253215321303210215321303210215321303210a8b721533210 6 11 (97053141706336) box22006_10_gram3 box22006_10_gram32
theorem box22006_10_gram2_checked : box22006_10_gram2.checkToFrom row22006Orientation.signs (fun _ => false) box22006_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box22006_10_gram2_run box22006_10_gram2_left_eq box22006_10_gram2_right_eq box22006_10_gram3_checked box22006_10_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
