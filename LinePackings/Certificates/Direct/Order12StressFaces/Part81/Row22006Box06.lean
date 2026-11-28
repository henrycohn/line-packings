module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22006 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22006_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22006Pattern row22006Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box22006_6_start : Option (Grid 12) := box22006_6_startRows.map Grid.ofRows
private theorem box22006_6_start_eq : (some (angleStart row22006Pattern row22006Cuts (206743370393976, 207112806300908))) = box22006_6_start := by decide +kernel

private def box22006_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_6_start.bind (run row22006Orientation.signs 26 0x706421532130742032107064742070642153805150212130321021303210a3977385b285618570942153a042b681749094603210))).map Grid.toRows)
private def box22006_6_gram0_run0 : Option (Grid 12) := box22006_6_gram0_run0Rows.map Grid.ofRows
private theorem box22006_6_gram0_run0_eq : (box22006_6_start.bind (run row22006Orientation.signs 26 0x706421532130742032107064742070642153805150212130321021303210a3977385b285618570942153a042b681749094603210)) = box22006_6_gram0_run0 := by decide +kernel

private theorem box22006_6_gram0_run : box22006_6_start.bind (run row22006Orientation.signs 26 0x706421532130742032107064742070642153805150212130321021303210a3977385b285618570942153a042b681749094603210) = box22006_6_gram0_run0 :=
  box22006_6_gram0_run0_eq

private def box22006_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_6_gram0_run0 0 0 7 11 (-114671920349500) false).map Grid.toRows)
private def box22006_6_gram0_left : Option (Grid 12) := box22006_6_gram0_leftRows.map Grid.ofRows
private theorem box22006_6_gram0_left_eq : splitChild? row22006Orientation.signs box22006_6_gram0_run0 0 0 7 11 (-114671920349500) false = box22006_6_gram0_left := by decide +kernel

private def box22006_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_6_gram0_run0 0 0 7 11 (-114671920349500) true).map Grid.toRows)
private def box22006_6_gram0_right : Option (Grid 12) := box22006_6_gram0_rightRows.map Grid.ofRows
private theorem box22006_6_gram0_right_eq : splitChild? row22006Orientation.signs box22006_6_gram0_run0 0 0 7 11 (-114671920349500) true = box22006_6_gram0_right := by decide +kernel

private def box22006_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_6_gram0_left.bind (run row22006Orientation.signs 32 0x432121304310321042762173406274604276719443a26072a342704274bab490946074206072b04270423210b4a7427674204276b275917571947064b08380736072b76275329460213074203210a397b3874276b275917571947064718321536072b7627532703221307420321073b84276b2759175706421536072b76275327132703221307420321073b8a387a875b27570642153b7627532703221307420321074ba73b895b7b397b27570642153213074203210))).map Grid.toRows)
private def box22006_6_gram1_run0 : Option (Grid 12) := box22006_6_gram1_run0Rows.map Grid.ofRows
private theorem box22006_6_gram1_run0_eq : (box22006_6_gram0_left.bind (run row22006Orientation.signs 32 0x432121304310321042762173406274604276719443a26072a342704274bab490946074206072b04270423210b4a7427674204276b275917571947064b08380736072b76275329460213074203210a397b3874276b275917571947064718321536072b7627532703221307420321073b84276b2759175706421536072b76275327132703221307420321073b8a387a875b27570642153b7627532703221307420321074ba73b895b7b397b27570642153213074203210)) = box22006_6_gram1_run0 := by decide +kernel

private def box22006_6_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_6_gram1_run0.bind (run row22006Orientation.signs 32 0x432121304310321042762173406274604276719443a26072a342704274bab490946074206072b04270423210b4a7427674204276b275917571947064b08380736072b76275329460213074203210a397b3874276b275917571947064718321536072b7627532703221307420321073b84276b2759175))).map Grid.toRows)
private def box22006_6_gram1_run32 : Option (Grid 12) := box22006_6_gram1_run32Rows.map Grid.ofRows
private theorem box22006_6_gram1_run32_eq : (box22006_6_gram1_run0.bind (run row22006Orientation.signs 32 0x432121304310321042762173406274604276719443a26072a342704274bab490946074206072b04270423210b4a7427674204276b275917571947064b08380736072b76275329460213074203210a397b3874276b275917571947064718321536072b7627532703221307420321073b84276b2759175)) = box22006_6_gram1_run32 := by decide +kernel

private def box22006_6_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_6_gram1_run32.bind (run row22006Orientation.signs 27 0x432121304310321042762173406274604276719443a26072a342704274bab490946074206072b04270423210b4a7427674204276b275))).map Grid.toRows)
private def box22006_6_gram1_run64 : Option (Grid 12) := box22006_6_gram1_run64Rows.map Grid.ofRows
private theorem box22006_6_gram1_run64_eq : (box22006_6_gram1_run32.bind (run row22006Orientation.signs 27 0x432121304310321042762173406274604276719443a26072a342704274bab490946074206072b04270423210b4a7427674204276b275)) = box22006_6_gram1_run64 := by decide +kernel

private theorem box22006_6_gram1_run : box22006_6_gram0_left.bind (run row22006Orientation.signs 91 0x432121304310321042762173406274604276719443a26072a342704274bab490946074206072b04270423210b4a7427674204276b275917571947064b08380736072b76275329460213074203210a397b3874276b275917571947064718321536072b7627532703221307420321073b84276b2759175706421536072b76275327132703221307420321073b8a387a875b27570642153b7627532703221307420321074ba73b895b7b397b27570642153213074203210) = box22006_6_gram1_run64 :=
  run_from_eq row22006Orientation.signs 32 59 0x432121304310321042762173406274604276719443a26072a342704274bab490946074206072b04270423210b4a7427674204276b275917571947064b08380736072b76275329460213074203210a397b3874276b275917571947064718321536072b7627532703221307420321073b84276b2759175706421536072b76275327132703221307420321073b8a387a875b27570642153b7627532703221307420321074ba73b895b7b397b27570642153213074203210 box22006_6_gram1_run0_eq (run_from_eq row22006Orientation.signs 32 27 0x432121304310321042762173406274604276719443a26072a342704274bab490946074206072b04270423210b4a7427674204276b275917571947064b08380736072b76275329460213074203210a397b3874276b275917571947064718321536072b7627532703221307420321073b84276b2759175 box22006_6_gram1_run32_eq (box22006_6_gram1_run64_eq))

def box22006_6_gram1 : Tree 12 := .close 91 0x432121304310321042762173406274604276719443a26072a342704274bab490946074206072b04270423210b4a7427674204276b275917571947064b08380736072b76275329460213074203210a397b3874276b275917571947064718321536072b7627532703221307420321073b84276b2759175706421536072b76275327132703221307420321073b8a387a875b27570642153b7627532703221307420321074ba73b895b7b397b27570642153213074203210
private theorem box22006_6_gram1_checked : box22006_6_gram1.checkToFrom row22006Orientation.signs (fun _ => false) box22006_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box22006_6_gram1_run (by decide +kernel)

private def box22006_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_6_gram0_right.bind (run row22006Orientation.signs 27 0x637250212130321070642153213074203210215321303210215321303210706482532153213074203210a8b770642153213074203210))).map Grid.toRows)
private def box22006_6_gram2_run0 : Option (Grid 12) := box22006_6_gram2_run0Rows.map Grid.ofRows
private theorem box22006_6_gram2_run0_eq : (box22006_6_gram0_right.bind (run row22006Orientation.signs 27 0x637250212130321070642153213074203210215321303210215321303210706482532153213074203210a8b770642153213074203210)) = box22006_6_gram2_run0 := by decide +kernel

private theorem box22006_6_gram2_run : box22006_6_gram0_right.bind (run row22006Orientation.signs 27 0x637250212130321070642153213074203210215321303210215321303210706482532153213074203210a8b770642153213074203210) = box22006_6_gram2_run0 :=
  box22006_6_gram2_run0_eq

private def box22006_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_6_gram2_run0 0 0 6 11 (99116330914925) false).map Grid.toRows)
private def box22006_6_gram2_left : Option (Grid 12) := box22006_6_gram2_leftRows.map Grid.ofRows
private theorem box22006_6_gram2_left_eq : splitChild? row22006Orientation.signs box22006_6_gram2_run0 0 0 6 11 (99116330914925) false = box22006_6_gram2_left := by decide +kernel

private def box22006_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_6_gram2_run0 0 0 6 11 (99116330914925) true).map Grid.toRows)
private def box22006_6_gram2_right : Option (Grid 12) := box22006_6_gram2_rightRows.map Grid.ofRows
private theorem box22006_6_gram2_right_eq : splitChild? row22006Orientation.signs box22006_6_gram2_run0 0 0 6 11 (99116330914925) true = box22006_6_gram2_right := by decide +kernel

private theorem box22006_6_gram3_run : box22006_6_gram2_left.bind (run row22006Orientation.signs 0 0x0) = box22006_6_gram2_left :=
  run_from_zero row22006Orientation.signs 0 box22006_6_gram2_left

private def box22006_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_6_gram2_left 0 0 7 11 (-68451477373796) false).map Grid.toRows)
private def box22006_6_gram3_left : Option (Grid 12) := box22006_6_gram3_leftRows.map Grid.ofRows
private theorem box22006_6_gram3_left_eq : splitChild? row22006Orientation.signs box22006_6_gram2_left 0 0 7 11 (-68451477373796) false = box22006_6_gram3_left := by decide +kernel

private def box22006_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_6_gram2_left 0 0 7 11 (-68451477373796) true).map Grid.toRows)
private def box22006_6_gram3_right : Option (Grid 12) := box22006_6_gram3_rightRows.map Grid.ofRows
private theorem box22006_6_gram3_right_eq : splitChild? row22006Orientation.signs box22006_6_gram2_left 0 0 7 11 (-68451477373796) true = box22006_6_gram3_right := by decide +kernel

private theorem box22006_6_gram4_run : box22006_6_gram3_left.bind (run row22006Orientation.signs 0 0x0) = box22006_6_gram3_left :=
  run_from_zero row22006Orientation.signs 0 box22006_6_gram3_left

private def box22006_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_6_gram3_left 0 0 6 11 (60673682656508) false).map Grid.toRows)
private def box22006_6_gram4_left : Option (Grid 12) := box22006_6_gram4_leftRows.map Grid.ofRows
private theorem box22006_6_gram4_left_eq : splitChild? row22006Orientation.signs box22006_6_gram3_left 0 0 6 11 (60673682656508) false = box22006_6_gram4_left := by decide +kernel

private def box22006_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_6_gram3_left 0 0 6 11 (60673682656508) true).map Grid.toRows)
private def box22006_6_gram4_right : Option (Grid 12) := box22006_6_gram4_rightRows.map Grid.ofRows
private theorem box22006_6_gram4_right_eq : splitChild? row22006Orientation.signs box22006_6_gram3_left 0 0 6 11 (60673682656508) true = box22006_6_gram4_right := by decide +kernel

private def box22006_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_6_gram4_left.bind (run row22006Orientation.signs 1 0xb096))).map Grid.toRows)
private def box22006_6_gram5_run0 : Option (Grid 12) := box22006_6_gram5_run0Rows.map Grid.ofRows
private theorem box22006_6_gram5_run0_eq : (box22006_6_gram4_left.bind (run row22006Orientation.signs 1 0xb096)) = box22006_6_gram5_run0 := by decide +kernel

private theorem box22006_6_gram5_run : box22006_6_gram4_left.bind (run row22006Orientation.signs 1 0xb096) = box22006_6_gram5_run0 :=
  box22006_6_gram5_run0_eq

private def box22006_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_6_gram5_run0 0 0 7 11 (-91561698861648) false).map Grid.toRows)
private def box22006_6_gram5_left : Option (Grid 12) := box22006_6_gram5_leftRows.map Grid.ofRows
private theorem box22006_6_gram5_left_eq : splitChild? row22006Orientation.signs box22006_6_gram5_run0 0 0 7 11 (-91561698861648) false = box22006_6_gram5_left := by decide +kernel

private def box22006_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_6_gram5_run0 0 0 7 11 (-91561698861648) true).map Grid.toRows)
private def box22006_6_gram5_right : Option (Grid 12) := box22006_6_gram5_rightRows.map Grid.ofRows
private theorem box22006_6_gram5_right_eq : splitChild? row22006Orientation.signs box22006_6_gram5_run0 0 0 7 11 (-91561698861648) true = box22006_6_gram5_right := by decide +kernel

private def box22006_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_6_gram5_left.bind (run row22006Orientation.signs 21 0x842121508240842084a78042504254818241742084a7427674ba84b6b460b086b083b38773b8a8b7b397))).map Grid.toRows)
private def box22006_6_gram6_run0 : Option (Grid 12) := box22006_6_gram6_run0Rows.map Grid.ofRows
private theorem box22006_6_gram6_run0_eq : (box22006_6_gram5_left.bind (run row22006Orientation.signs 21 0x842121508240842084a78042504254818241742084a7427674ba84b6b460b086b083b38773b8a8b7b397)) = box22006_6_gram6_run0 := by decide +kernel

private theorem box22006_6_gram6_run : box22006_6_gram5_left.bind (run row22006Orientation.signs 21 0x842121508240842084a78042504254818241742084a7427674ba84b6b460b086b083b38773b8a8b7b397) = box22006_6_gram6_run0 :=
  box22006_6_gram6_run0_eq

def box22006_6_gram6 : Tree 12 := .close 21 0x842121508240842084a78042504254818241742084a7427674ba84b6b460b086b083b38773b8a8b7b397
private theorem box22006_6_gram6_checked : box22006_6_gram6.checkToFrom row22006Orientation.signs (fun _ => false) box22006_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box22006_6_gram6_run (by decide +kernel)

private def box22006_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_6_gram5_right.bind (run row22006Orientation.signs 32 0xa842843242818241432182402130321084bab4a74276218480648421b4608460742084a7b086427674204276706474ba86a7b4607420a6b770b6b086b052a6b8a8b782b7b276))).map Grid.toRows)
private def box22006_6_gram7_run0 : Option (Grid 12) := box22006_6_gram7_run0Rows.map Grid.ofRows
private theorem box22006_6_gram7_run0_eq : (box22006_6_gram5_right.bind (run row22006Orientation.signs 32 0xa842843242818241432182402130321084bab4a74276218480648421b4608460742084a7b086427674204276706474ba86a7b4607420a6b770b6b086b052a6b8a8b782b7b276)) = box22006_6_gram7_run0 := by decide +kernel

private def box22006_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_6_gram7_run0.bind (run row22006Orientation.signs 3 0xa84284324281))).map Grid.toRows)
private def box22006_6_gram7_run32 : Option (Grid 12) := box22006_6_gram7_run32Rows.map Grid.ofRows
private theorem box22006_6_gram7_run32_eq : (box22006_6_gram7_run0.bind (run row22006Orientation.signs 3 0xa84284324281)) = box22006_6_gram7_run32 := by decide +kernel

private theorem box22006_6_gram7_run : box22006_6_gram5_right.bind (run row22006Orientation.signs 35 0xa842843242818241432182402130321084bab4a74276218480648421b4608460742084a7b086427674204276706474ba86a7b4607420a6b770b6b086b052a6b8a8b782b7b276) = box22006_6_gram7_run32 :=
  run_from_eq row22006Orientation.signs 32 3 0xa842843242818241432182402130321084bab4a74276218480648421b4608460742084a7b086427674204276706474ba86a7b4607420a6b770b6b086b052a6b8a8b782b7b276 box22006_6_gram7_run0_eq (box22006_6_gram7_run32_eq)

def box22006_6_gram7 : Tree 12 := .close 35 0xa842843242818241432182402130321084bab4a74276218480648421b4608460742084a7b086427674204276706474ba86a7b4607420a6b770b6b086b052a6b8a8b782b7b276
private theorem box22006_6_gram7_checked : box22006_6_gram7.checkToFrom row22006Orientation.signs (fun _ => false) box22006_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box22006_6_gram7_run (by decide +kernel)

def box22006_6_gram5 : Tree 12 := .split 1 0xb096 7 11 (-91561698861648) box22006_6_gram6 box22006_6_gram7
private theorem box22006_6_gram5_checked : box22006_6_gram5.checkToFrom row22006Orientation.signs (fun _ => false) box22006_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box22006_6_gram5_run box22006_6_gram5_left_eq box22006_6_gram5_right_eq box22006_6_gram6_checked box22006_6_gram7_checked

private def box22006_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_6_gram4_right.bind (run row22006Orientation.signs 1 0x84b6))).map Grid.toRows)
private def box22006_6_gram8_run0 : Option (Grid 12) := box22006_6_gram8_run0Rows.map Grid.ofRows
private theorem box22006_6_gram8_run0_eq : (box22006_6_gram4_right.bind (run row22006Orientation.signs 1 0x84b6)) = box22006_6_gram8_run0 := by decide +kernel

private theorem box22006_6_gram8_run : box22006_6_gram4_right.bind (run row22006Orientation.signs 1 0x84b6) = box22006_6_gram8_run0 :=
  box22006_6_gram8_run0_eq

private def box22006_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_6_gram8_run0 0 0 7 11 (-91561698861648) false).map Grid.toRows)
private def box22006_6_gram8_left : Option (Grid 12) := box22006_6_gram8_leftRows.map Grid.ofRows
private theorem box22006_6_gram8_left_eq : splitChild? row22006Orientation.signs box22006_6_gram8_run0 0 0 7 11 (-91561698861648) false = box22006_6_gram8_left := by decide +kernel

private def box22006_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_6_gram8_run0 0 0 7 11 (-91561698861648) true).map Grid.toRows)
private def box22006_6_gram8_right : Option (Grid 12) := box22006_6_gram8_rightRows.map Grid.ofRows
private theorem box22006_6_gram8_right_eq : splitChild? row22006Orientation.signs box22006_6_gram8_run0 0 0 7 11 (-91561698861648) true = box22006_6_gram8_right := by decide +kernel

private def box22006_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_6_gram8_left.bind (run row22006Orientation.signs 20 0x61848064b083b04284a7b097b39661858064706484a2637273b8a8b765b7b4a784a7b39774b6b276))).map Grid.toRows)
private def box22006_6_gram9_run0 : Option (Grid 12) := box22006_6_gram9_run0Rows.map Grid.ofRows
private theorem box22006_6_gram9_run0_eq : (box22006_6_gram8_left.bind (run row22006Orientation.signs 20 0x61848064b083b04284a7b097b39661858064706484a2637273b8a8b765b7b4a784a7b39774b6b276)) = box22006_6_gram9_run0 := by decide +kernel

private theorem box22006_6_gram9_run : box22006_6_gram8_left.bind (run row22006Orientation.signs 20 0x61848064b083b04284a7b097b39661858064706484a2637273b8a8b765b7b4a784a7b39774b6b276) = box22006_6_gram9_run0 :=
  box22006_6_gram9_run0_eq

private def box22006_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_6_gram9_run0 0 0 6 11 (79895006785716) false).map Grid.toRows)
private def box22006_6_gram9_left : Option (Grid 12) := box22006_6_gram9_leftRows.map Grid.ofRows
private theorem box22006_6_gram9_left_eq : splitChild? row22006Orientation.signs box22006_6_gram9_run0 0 0 6 11 (79895006785716) false = box22006_6_gram9_left := by decide +kernel

private def box22006_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_6_gram9_run0 0 0 6 11 (79895006785716) true).map Grid.toRows)
private def box22006_6_gram9_right : Option (Grid 12) := box22006_6_gram9_rightRows.map Grid.ofRows
private theorem box22006_6_gram9_right_eq : splitChild? row22006Orientation.signs box22006_6_gram9_run0 0 0 6 11 (79895006785716) true = box22006_6_gram9_right := by decide +kernel

private def box22006_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_6_gram9_left.bind (run row22006Orientation.signs 24 0x43214310321043b884a7b396b38621864086b47642768240631084ba74bab4a774b661848064b460846086b7b096b086))).map Grid.toRows)
private def box22006_6_gram10_run0 : Option (Grid 12) := box22006_6_gram10_run0Rows.map Grid.ofRows
private theorem box22006_6_gram10_run0_eq : (box22006_6_gram9_left.bind (run row22006Orientation.signs 24 0x43214310321043b884a7b396b38621864086b47642768240631084ba74bab4a774b661848064b460846086b7b096b086)) = box22006_6_gram10_run0 := by decide +kernel

private theorem box22006_6_gram10_run : box22006_6_gram9_left.bind (run row22006Orientation.signs 24 0x43214310321043b884a7b396b38621864086b47642768240631084ba74bab4a774b661848064b460846086b7b096b086) = box22006_6_gram10_run0 :=
  box22006_6_gram10_run0_eq

def box22006_6_gram10 : Tree 12 := .close 24 0x43214310321043b884a7b396b38621864086b47642768240631084ba74bab4a774b661848064b460846086b7b096b086
private theorem box22006_6_gram10_checked : box22006_6_gram10.checkToFrom row22006Orientation.signs (fun _ => false) box22006_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box22006_6_gram10_run (by decide +kernel)

private def box22006_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_6_gram9_right.bind (run row22006Orientation.signs 9 0xb0626031b240613063b9b096b486b386b276))).map Grid.toRows)
private def box22006_6_gram11_run0 : Option (Grid 12) := box22006_6_gram11_run0Rows.map Grid.ofRows
private theorem box22006_6_gram11_run0_eq : (box22006_6_gram9_right.bind (run row22006Orientation.signs 9 0xb0626031b240613063b9b096b486b386b276)) = box22006_6_gram11_run0 := by decide +kernel

private theorem box22006_6_gram11_run : box22006_6_gram9_right.bind (run row22006Orientation.signs 9 0xb0626031b240613063b9b096b486b386b276) = box22006_6_gram11_run0 :=
  box22006_6_gram11_run0_eq

def box22006_6_gram11 : Tree 12 := .close 9 0xb0626031b240613063b9b096b486b386b276
private theorem box22006_6_gram11_checked : box22006_6_gram11.checkToFrom row22006Orientation.signs (fun _ => false) box22006_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box22006_6_gram11_run (by decide +kernel)

def box22006_6_gram9 : Tree 12 := .split 20 0x61848064b083b04284a7b097b39661858064706484a2637273b8a8b765b7b4a784a7b39774b6b276 6 11 (79895006785716) box22006_6_gram10 box22006_6_gram11
private theorem box22006_6_gram9_checked : box22006_6_gram9.checkToFrom row22006Orientation.signs (fun _ => false) box22006_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box22006_6_gram9_run box22006_6_gram9_left_eq box22006_6_gram9_right_eq box22006_6_gram10_checked box22006_6_gram11_checked

private def box22006_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_6_gram8_right.bind (run row22006Orientation.signs 1 0xa8b7))).map Grid.toRows)
private def box22006_6_gram12_run0 : Option (Grid 12) := box22006_6_gram12_run0Rows.map Grid.ofRows
private theorem box22006_6_gram12_run0_eq : (box22006_6_gram8_right.bind (run row22006Orientation.signs 1 0xa8b7)) = box22006_6_gram12_run0 := by decide +kernel

private theorem box22006_6_gram12_run : box22006_6_gram8_right.bind (run row22006Orientation.signs 1 0xa8b7) = box22006_6_gram12_run0 :=
  box22006_6_gram12_run0_eq

private def box22006_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_6_gram12_run0 0 0 6 11 (79895006785716) false).map Grid.toRows)
private def box22006_6_gram12_left : Option (Grid 12) := box22006_6_gram12_leftRows.map Grid.ofRows
private theorem box22006_6_gram12_left_eq : splitChild? row22006Orientation.signs box22006_6_gram12_run0 0 0 6 11 (79895006785716) false = box22006_6_gram12_left := by decide +kernel

private def box22006_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_6_gram12_run0 0 0 6 11 (79895006785716) true).map Grid.toRows)
private def box22006_6_gram12_right : Option (Grid 12) := box22006_6_gram12_rightRows.map Grid.ofRows
private theorem box22006_6_gram12_right_eq : splitChild? row22006Orientation.signs box22006_6_gram12_run0 0 0 6 11 (79895006785716) true = box22006_6_gram12_right := by decide +kernel

private def box22006_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_6_gram12_left.bind (run row22006Orientation.signs 32 0xa842843282414231842143212130321084a74276218443a28421824021307420321084ba74baa3b8b4a7b396b38642762184b4608240213074206310321063b984a7b096b38642766184218490837420631084a798b6427661848064846084ba74ba70a986a7b4a774b6a064b460a6b7a097b096b052a6b886b782b798a797b6b276))).map Grid.toRows)
private def box22006_6_gram13_run0 : Option (Grid 12) := box22006_6_gram13_run0Rows.map Grid.ofRows
private theorem box22006_6_gram13_run0_eq : (box22006_6_gram12_left.bind (run row22006Orientation.signs 32 0xa842843282414231842143212130321084a74276218443a28421824021307420321084ba74baa3b8b4a7b396b38642762184b4608240213074206310321063b984a7b096b38642766184218490837420631084a798b6427661848064846084ba74ba70a986a7b4a774b6a064b460a6b7a097b096b052a6b886b782b798a797b6b276)) = box22006_6_gram13_run0 := by decide +kernel

private def box22006_6_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_6_gram13_run0.bind (run row22006Orientation.signs 32 0xa842843282414231842143212130321084a74276218443a28421824021307420321084ba74baa3b8b4a7b396b38642762184b4608240213074206310321063b984a7))).map Grid.toRows)
private def box22006_6_gram13_run32 : Option (Grid 12) := box22006_6_gram13_run32Rows.map Grid.ofRows
private theorem box22006_6_gram13_run32_eq : (box22006_6_gram13_run0.bind (run row22006Orientation.signs 32 0xa842843282414231842143212130321084a74276218443a28421824021307420321084ba74baa3b8b4a7b396b38642762184b4608240213074206310321063b984a7)) = box22006_6_gram13_run32 := by decide +kernel

private def box22006_6_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_6_gram13_run32.bind (run row22006Orientation.signs 1 0xa842))).map Grid.toRows)
private def box22006_6_gram13_run64 : Option (Grid 12) := box22006_6_gram13_run64Rows.map Grid.ofRows
private theorem box22006_6_gram13_run64_eq : (box22006_6_gram13_run32.bind (run row22006Orientation.signs 1 0xa842)) = box22006_6_gram13_run64 := by decide +kernel

private theorem box22006_6_gram13_run : box22006_6_gram12_left.bind (run row22006Orientation.signs 65 0xa842843282414231842143212130321084a74276218443a28421824021307420321084ba74baa3b8b4a7b396b38642762184b4608240213074206310321063b984a7b096b38642766184218490837420631084a798b6427661848064846084ba74ba70a986a7b4a774b6a064b460a6b7a097b096b052a6b886b782b798a797b6b276) = box22006_6_gram13_run64 :=
  run_from_eq row22006Orientation.signs 32 33 0xa842843282414231842143212130321084a74276218443a28421824021307420321084ba74baa3b8b4a7b396b38642762184b4608240213074206310321063b984a7b096b38642766184218490837420631084a798b6427661848064846084ba74ba70a986a7b4a774b6a064b460a6b7a097b096b052a6b886b782b798a797b6b276 box22006_6_gram13_run0_eq (run_from_eq row22006Orientation.signs 32 1 0xa842843282414231842143212130321084a74276218443a28421824021307420321084ba74baa3b8b4a7b396b38642762184b4608240213074206310321063b984a7 box22006_6_gram13_run32_eq (box22006_6_gram13_run64_eq))

def box22006_6_gram13 : Tree 12 := .close 65 0xa842843282414231842143212130321084a74276218443a28421824021307420321084ba74baa3b8b4a7b396b38642762184b4608240213074206310321063b984a7b096b38642766184218490837420631084a798b6427661848064846084ba74ba70a986a7b4a774b6a064b460a6b7a097b096b052a6b886b782b798a797b6b276
private theorem box22006_6_gram13_checked : box22006_6_gram13.checkToFrom row22006Orientation.signs (fun _ => false) box22006_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box22006_6_gram13_run (by decide +kernel)

private def box22006_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_6_gram12_right.bind (run row22006Orientation.signs 13 0xb496806494a2924084a7429694a286b798a7b09774b692b6b276))).map Grid.toRows)
private def box22006_6_gram14_run0 : Option (Grid 12) := box22006_6_gram14_run0Rows.map Grid.ofRows
private theorem box22006_6_gram14_run0_eq : (box22006_6_gram12_right.bind (run row22006Orientation.signs 13 0xb496806494a2924084a7429694a286b798a7b09774b692b6b276)) = box22006_6_gram14_run0 := by decide +kernel

private theorem box22006_6_gram14_run : box22006_6_gram12_right.bind (run row22006Orientation.signs 13 0xb496806494a2924084a7429694a286b798a7b09774b692b6b276) = box22006_6_gram14_run0 :=
  box22006_6_gram14_run0_eq

private def box22006_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_6_gram14_run0 0 0 7 11 (-80006588117722) false).map Grid.toRows)
private def box22006_6_gram14_left : Option (Grid 12) := box22006_6_gram14_leftRows.map Grid.ofRows
private theorem box22006_6_gram14_left_eq : splitChild? row22006Orientation.signs box22006_6_gram14_run0 0 0 7 11 (-80006588117722) false = box22006_6_gram14_left := by decide +kernel

private def box22006_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_6_gram14_run0 0 0 7 11 (-80006588117722) true).map Grid.toRows)
private def box22006_6_gram14_right : Option (Grid 12) := box22006_6_gram14_rightRows.map Grid.ofRows
private theorem box22006_6_gram14_right_eq : splitChild? row22006Orientation.signs box22006_6_gram14_run0 0 0 7 11 (-80006588117722) true = box22006_6_gram14_right := by decide +kernel

private def box22006_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_6_gram14_left.bind (run row22006Orientation.signs 17 0x709290727062924060b970b6b096908394a2b052b04298b7b4a797b674b692b6b276))).map Grid.toRows)
private def box22006_6_gram15_run0 : Option (Grid 12) := box22006_6_gram15_run0Rows.map Grid.ofRows
private theorem box22006_6_gram15_run0_eq : (box22006_6_gram14_left.bind (run row22006Orientation.signs 17 0x709290727062924060b970b6b096908394a2b052b04298b7b4a797b674b692b6b276)) = box22006_6_gram15_run0 := by decide +kernel

private theorem box22006_6_gram15_run : box22006_6_gram14_left.bind (run row22006Orientation.signs 17 0x709290727062924060b970b6b096908394a2b052b04298b7b4a797b674b692b6b276) = box22006_6_gram15_run0 :=
  box22006_6_gram15_run0_eq

def box22006_6_gram15 : Tree 12 := .close 17 0x709290727062924060b970b6b096908394a2b052b04298b7b4a797b674b692b6b276
private theorem box22006_6_gram15_checked : box22006_6_gram15.checkToFrom row22006Orientation.signs (fun _ => false) box22006_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box22006_6_gram15_run (by decide +kernel)

private def box22006_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_6_gram14_right.bind (run row22006Orientation.signs 32 0x31606130631063b9b386618463a260727042321084ba74baa3b8b4a774b6b38621a47064b460b096a1866184908384a2b0528460a6b8b398a8b798b7a6b786b782b797b6b276))).map Grid.toRows)
private def box22006_6_gram16_run0 : Option (Grid 12) := box22006_6_gram16_run0Rows.map Grid.ofRows
private theorem box22006_6_gram16_run0_eq : (box22006_6_gram14_right.bind (run row22006Orientation.signs 32 0x31606130631063b9b386618463a260727042321084ba74baa3b8b4a774b6b38621a47064b460b096a1866184908384a2b0528460a6b8b398a8b798b7a6b786b782b797b6b276)) = box22006_6_gram16_run0 := by decide +kernel

private def box22006_6_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_6_gram16_run0.bind (run row22006Orientation.signs 3 0x316061306310))).map Grid.toRows)
private def box22006_6_gram16_run32 : Option (Grid 12) := box22006_6_gram16_run32Rows.map Grid.ofRows
private theorem box22006_6_gram16_run32_eq : (box22006_6_gram16_run0.bind (run row22006Orientation.signs 3 0x316061306310)) = box22006_6_gram16_run32 := by decide +kernel

private theorem box22006_6_gram16_run : box22006_6_gram14_right.bind (run row22006Orientation.signs 35 0x31606130631063b9b386618463a260727042321084ba74baa3b8b4a774b6b38621a47064b460b096a1866184908384a2b0528460a6b8b398a8b798b7a6b786b782b797b6b276) = box22006_6_gram16_run32 :=
  run_from_eq row22006Orientation.signs 32 3 0x31606130631063b9b386618463a260727042321084ba74baa3b8b4a774b6b38621a47064b460b096a1866184908384a2b0528460a6b8b398a8b798b7a6b786b782b797b6b276 box22006_6_gram16_run0_eq (box22006_6_gram16_run32_eq)

def box22006_6_gram16 : Tree 12 := .close 35 0x31606130631063b9b386618463a260727042321084ba74baa3b8b4a774b6b38621a47064b460b096a1866184908384a2b0528460a6b8b398a8b798b7a6b786b782b797b6b276
private theorem box22006_6_gram16_checked : box22006_6_gram16.checkToFrom row22006Orientation.signs (fun _ => false) box22006_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box22006_6_gram16_run (by decide +kernel)

def box22006_6_gram14 : Tree 12 := .split 13 0xb496806494a2924084a7429694a286b798a7b09774b692b6b276 7 11 (-80006588117722) box22006_6_gram15 box22006_6_gram16
private theorem box22006_6_gram14_checked : box22006_6_gram14.checkToFrom row22006Orientation.signs (fun _ => false) box22006_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box22006_6_gram14_run box22006_6_gram14_left_eq box22006_6_gram14_right_eq box22006_6_gram15_checked box22006_6_gram16_checked

def box22006_6_gram12 : Tree 12 := .split 1 0xa8b7 6 11 (79895006785716) box22006_6_gram13 box22006_6_gram14
private theorem box22006_6_gram12_checked : box22006_6_gram12.checkToFrom row22006Orientation.signs (fun _ => false) box22006_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box22006_6_gram12_run box22006_6_gram12_left_eq box22006_6_gram12_right_eq box22006_6_gram13_checked box22006_6_gram14_checked

def box22006_6_gram8 : Tree 12 := .split 1 0x84b6 7 11 (-91561698861648) box22006_6_gram9 box22006_6_gram12
private theorem box22006_6_gram8_checked : box22006_6_gram8.checkToFrom row22006Orientation.signs (fun _ => false) box22006_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box22006_6_gram8_run box22006_6_gram8_left_eq box22006_6_gram8_right_eq box22006_6_gram9_checked box22006_6_gram12_checked

def box22006_6_gram4 : Tree 12 := .split 0 0x0 6 11 (60673682656508) box22006_6_gram5 box22006_6_gram8
private theorem box22006_6_gram4_checked : box22006_6_gram4.checkToFrom row22006Orientation.signs (fun _ => false) box22006_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box22006_6_gram4_run box22006_6_gram4_left_eq box22006_6_gram4_right_eq box22006_6_gram5_checked box22006_6_gram8_checked

private def box22006_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_6_gram3_right.bind (run row22006Orientation.signs 18 0xb7a8a8b785b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b798a7b7a8a8b7))).map Grid.toRows)
private def box22006_6_gram17_run0 : Option (Grid 12) := box22006_6_gram17_run0Rows.map Grid.ofRows
private theorem box22006_6_gram17_run0_eq : (box22006_6_gram3_right.bind (run row22006Orientation.signs 18 0xb7a8a8b785b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b798a7b7a8a8b7)) = box22006_6_gram17_run0 := by decide +kernel

private theorem box22006_6_gram17_run : box22006_6_gram3_right.bind (run row22006Orientation.signs 18 0xb7a8a8b785b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b798a7b7a8a8b7) = box22006_6_gram17_run0 :=
  box22006_6_gram17_run0_eq

private def box22006_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_6_gram17_run0 0 0 6 11 (60673682656508) false).map Grid.toRows)
private def box22006_6_gram17_left : Option (Grid 12) := box22006_6_gram17_leftRows.map Grid.ofRows
private theorem box22006_6_gram17_left_eq : splitChild? row22006Orientation.signs box22006_6_gram17_run0 0 0 6 11 (60673682656508) false = box22006_6_gram17_left := by decide +kernel

private def box22006_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_6_gram17_run0 0 0 6 11 (60673682656508) true).map Grid.toRows)
private def box22006_6_gram17_right : Option (Grid 12) := box22006_6_gram17_rightRows.map Grid.ofRows
private theorem box22006_6_gram17_right_eq : splitChild? row22006Orientation.signs box22006_6_gram17_run0 0 0 6 11 (60673682656508) true = box22006_6_gram17_right := by decide +kernel

private def box22006_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_6_gram17_left.bind (run row22006Orientation.signs 16 0x826182412130321086a72186618484a2846084baa6b8a8b7a6b786b782b7b276))).map Grid.toRows)
private def box22006_6_gram18_run0 : Option (Grid 12) := box22006_6_gram18_run0Rows.map Grid.ofRows
private theorem box22006_6_gram18_run0_eq : (box22006_6_gram17_left.bind (run row22006Orientation.signs 16 0x826182412130321086a72186618484a2846084baa6b8a8b7a6b786b782b7b276)) = box22006_6_gram18_run0 := by decide +kernel

private theorem box22006_6_gram18_run : box22006_6_gram17_left.bind (run row22006Orientation.signs 16 0x826182412130321086a72186618484a2846084baa6b8a8b7a6b786b782b7b276) = box22006_6_gram18_run0 :=
  box22006_6_gram18_run0_eq

def box22006_6_gram18 : Tree 12 := .close 16 0x826182412130321086a72186618484a2846084baa6b8a8b7a6b786b782b7b276
private theorem box22006_6_gram18_checked : box22006_6_gram18.checkToFrom row22006Orientation.signs (fun _ => false) box22006_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box22006_6_gram18_run (by decide +kernel)

private def box22006_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_6_gram17_right.bind (run row22006Orientation.signs 32 0x862182402130321081baa1b8b1a861a884a781a6a1864276b17571a461a421a461a27462a142a132423121307120321074a9a9b7a6b786a774a6a27621a4a16443a24231946021303210a3b8b7a8b398a8b798b7a6b7a1862186b3756184908384a243a2618280518460a6b8a3b873b8b7a8b398a8b798b7a6b786b785b782b797b6b2767385b37584a2))).map Grid.toRows)
private def box22006_6_gram19_run0 : Option (Grid 12) := box22006_6_gram19_run0Rows.map Grid.ofRows
private theorem box22006_6_gram19_run0_eq : (box22006_6_gram17_right.bind (run row22006Orientation.signs 32 0x862182402130321081baa1b8b1a861a884a781a6a1864276b17571a461a421a461a27462a142a132423121307120321074a9a9b7a6b786a774a6a27621a4a16443a24231946021303210a3b8b7a8b398a8b798b7a6b7a1862186b3756184908384a243a2618280518460a6b8a3b873b8b7a8b398a8b798b7a6b786b785b782b797b6b2767385b37584a2)) = box22006_6_gram19_run0 := by decide +kernel

private def box22006_6_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_6_gram19_run0.bind (run row22006Orientation.signs 32 0x862182402130321081baa1b8b1a861a884a781a6a1864276b17571a461a421a461a27462a142a132423121307120321074a9a9b7a6b786a774a6a27621a4a16443a24231946021303210))).map Grid.toRows)
private def box22006_6_gram19_run32 : Option (Grid 12) := box22006_6_gram19_run32Rows.map Grid.ofRows
private theorem box22006_6_gram19_run32_eq : (box22006_6_gram19_run0.bind (run row22006Orientation.signs 32 0x862182402130321081baa1b8b1a861a884a781a6a1864276b17571a461a421a461a27462a142a132423121307120321074a9a9b7a6b786a774a6a27621a4a16443a24231946021303210)) = box22006_6_gram19_run32 := by decide +kernel

private def box22006_6_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_6_gram19_run32.bind (run row22006Orientation.signs 5 0x862182402130321081ba))).map Grid.toRows)
private def box22006_6_gram19_run64 : Option (Grid 12) := box22006_6_gram19_run64Rows.map Grid.ofRows
private theorem box22006_6_gram19_run64_eq : (box22006_6_gram19_run32.bind (run row22006Orientation.signs 5 0x862182402130321081ba)) = box22006_6_gram19_run64 := by decide +kernel

private theorem box22006_6_gram19_run : box22006_6_gram17_right.bind (run row22006Orientation.signs 69 0x862182402130321081baa1b8b1a861a884a781a6a1864276b17571a461a421a461a27462a142a132423121307120321074a9a9b7a6b786a774a6a27621a4a16443a24231946021303210a3b8b7a8b398a8b798b7a6b7a1862186b3756184908384a243a2618280518460a6b8a3b873b8b7a8b398a8b798b7a6b786b785b782b797b6b2767385b37584a2) = box22006_6_gram19_run64 :=
  run_from_eq row22006Orientation.signs 32 37 0x862182402130321081baa1b8b1a861a884a781a6a1864276b17571a461a421a461a27462a142a132423121307120321074a9a9b7a6b786a774a6a27621a4a16443a24231946021303210a3b8b7a8b398a8b798b7a6b7a1862186b3756184908384a243a2618280518460a6b8a3b873b8b7a8b398a8b798b7a6b786b785b782b797b6b2767385b37584a2 box22006_6_gram19_run0_eq (run_from_eq row22006Orientation.signs 32 5 0x862182402130321081baa1b8b1a861a884a781a6a1864276b17571a461a421a461a27462a142a132423121307120321074a9a9b7a6b786a774a6a27621a4a16443a24231946021303210 box22006_6_gram19_run32_eq (box22006_6_gram19_run64_eq))

def box22006_6_gram19 : Tree 12 := .close 69 0x862182402130321081baa1b8b1a861a884a781a6a1864276b17571a461a421a461a27462a142a132423121307120321074a9a9b7a6b786a774a6a27621a4a16443a24231946021303210a3b8b7a8b398a8b798b7a6b7a1862186b3756184908384a243a2618280518460a6b8a3b873b8b7a8b398a8b798b7a6b786b785b782b797b6b2767385b37584a2
private theorem box22006_6_gram19_checked : box22006_6_gram19.checkToFrom row22006Orientation.signs (fun _ => false) box22006_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box22006_6_gram19_run (by decide +kernel)

def box22006_6_gram17 : Tree 12 := .split 18 0xb7a8a8b785b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b798a7b7a8a8b7 6 11 (60673682656508) box22006_6_gram18 box22006_6_gram19
private theorem box22006_6_gram17_checked : box22006_6_gram17.checkToFrom row22006Orientation.signs (fun _ => false) box22006_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box22006_6_gram17_run box22006_6_gram17_left_eq box22006_6_gram17_right_eq box22006_6_gram18_checked box22006_6_gram19_checked

def box22006_6_gram3 : Tree 12 := .split 0 0x0 7 11 (-68451477373796) box22006_6_gram4 box22006_6_gram17
private theorem box22006_6_gram3_checked : box22006_6_gram3.checkToFrom row22006Orientation.signs (fun _ => false) box22006_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box22006_6_gram3_run box22006_6_gram3_left_eq box22006_6_gram3_right_eq box22006_6_gram4_checked box22006_6_gram17_checked

private def box22006_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_6_gram2_right.bind (run row22006Orientation.signs 32 0x604343a2a382403132a0a860a3604360a6408240631084ba63b9a3b8a087a8b6b486b38661848064806343a27062a342a042a6328461436160314031b6906340b31084bab0a9a3b8a8b6b486618443a2a632a9b0b4a0b6906130b31063b9b0a9a3b884a7b386a042846063407420b310b096a0647064b052a05140317420b296706492a343a2a342a142a632a532a13243217420a8b7a3874396b7657365a1647064a342a6326532658143616130742063b9a6b8a3b884b6b38670647420))).map Grid.toRows)
private def box22006_6_gram20_run0 : Option (Grid 12) := box22006_6_gram20_run0Rows.map Grid.ofRows
private theorem box22006_6_gram20_run0_eq : (box22006_6_gram2_right.bind (run row22006Orientation.signs 32 0x604343a2a382403132a0a860a3604360a6408240631084ba63b9a3b8a087a8b6b486b38661848064806343a27062a342a042a6328461436160314031b6906340b31084bab0a9a3b8a8b6b486618443a2a632a9b0b4a0b6906130b31063b9b0a9a3b884a7b386a042846063407420b310b096a0647064b052a05140317420b296706492a343a2a342a142a632a532a13243217420a8b7a3874396b7657365a1647064a342a6326532658143616130742063b9a6b8a3b884b6b38670647420)) = box22006_6_gram20_run0 := by decide +kernel

private def box22006_6_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_6_gram20_run0.bind (run row22006Orientation.signs 32 0x604343a2a382403132a0a860a3604360a6408240631084ba63b9a3b8a087a8b6b486b38661848064806343a27062a342a042a6328461436160314031b6906340b31084bab0a9a3b8a8b6b486618443a2a632a9b0b4a0b6906130b31063b9b0a9a3b884a7b386a042846063407420b310b096a0647064b052a05140317420))).map Grid.toRows)
private def box22006_6_gram20_run32 : Option (Grid 12) := box22006_6_gram20_run32Rows.map Grid.ofRows
private theorem box22006_6_gram20_run32_eq : (box22006_6_gram20_run0.bind (run row22006Orientation.signs 32 0x604343a2a382403132a0a860a3604360a6408240631084ba63b9a3b8a087a8b6b486b38661848064806343a27062a342a042a6328461436160314031b6906340b31084bab0a9a3b8a8b6b486618443a2a632a9b0b4a0b6906130b31063b9b0a9a3b884a7b386a042846063407420b310b096a0647064b052a05140317420)) = box22006_6_gram20_run32 := by decide +kernel

private def box22006_6_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_6_gram20_run32.bind (run row22006Orientation.signs 31 0x604343a2a382403132a0a860a3604360a6408240631084ba63b9a3b8a087a8b6b486b38661848064806343a27062a342a042a6328461436160314031b690))).map Grid.toRows)
private def box22006_6_gram20_run64 : Option (Grid 12) := box22006_6_gram20_run64Rows.map Grid.ofRows
private theorem box22006_6_gram20_run64_eq : (box22006_6_gram20_run32.bind (run row22006Orientation.signs 31 0x604343a2a382403132a0a860a3604360a6408240631084ba63b9a3b8a087a8b6b486b38661848064806343a27062a342a042a6328461436160314031b690)) = box22006_6_gram20_run64 := by decide +kernel

private theorem box22006_6_gram20_run : box22006_6_gram2_right.bind (run row22006Orientation.signs 95 0x604343a2a382403132a0a860a3604360a6408240631084ba63b9a3b8a087a8b6b486b38661848064806343a27062a342a042a6328461436160314031b6906340b31084bab0a9a3b8a8b6b486618443a2a632a9b0b4a0b6906130b31063b9b0a9a3b884a7b386a042846063407420b310b096a0647064b052a05140317420b296706492a343a2a342a142a632a532a13243217420a8b7a3874396b7657365a1647064a342a6326532658143616130742063b9a6b8a3b884b6b38670647420) = box22006_6_gram20_run64 :=
  run_from_eq row22006Orientation.signs 32 63 0x604343a2a382403132a0a860a3604360a6408240631084ba63b9a3b8a087a8b6b486b38661848064806343a27062a342a042a6328461436160314031b6906340b31084bab0a9a3b8a8b6b486618443a2a632a9b0b4a0b6906130b31063b9b0a9a3b884a7b386a042846063407420b310b096a0647064b052a05140317420b296706492a343a2a342a142a632a532a13243217420a8b7a3874396b7657365a1647064a342a6326532658143616130742063b9a6b8a3b884b6b38670647420 box22006_6_gram20_run0_eq (run_from_eq row22006Orientation.signs 32 31 0x604343a2a382403132a0a860a3604360a6408240631084ba63b9a3b8a087a8b6b486b38661848064806343a27062a342a042a6328461436160314031b6906340b31084bab0a9a3b8a8b6b486618443a2a632a9b0b4a0b6906130b31063b9b0a9a3b884a7b386a042846063407420b310b096a0647064b052a05140317420 box22006_6_gram20_run32_eq (box22006_6_gram20_run64_eq))

def box22006_6_gram20 : Tree 12 := .close 95 0x604343a2a382403132a0a860a3604360a6408240631084ba63b9a3b8a087a8b6b486b38661848064806343a27062a342a042a6328461436160314031b6906340b31084bab0a9a3b8a8b6b486618443a2a632a9b0b4a0b6906130b31063b9b0a9a3b884a7b386a042846063407420b310b096a0647064b052a05140317420b296706492a343a2a342a142a632a532a13243217420a8b7a3874396b7657365a1647064a342a6326532658143616130742063b9a6b8a3b884b6b38670647420
private theorem box22006_6_gram20_checked : box22006_6_gram20.checkToFrom row22006Orientation.signs (fun _ => false) box22006_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box22006_6_gram20_run (by decide +kernel)

def box22006_6_gram2 : Tree 12 := .split 27 0x637250212130321070642153213074203210215321303210215321303210706482532153213074203210a8b770642153213074203210 6 11 (99116330914925) box22006_6_gram3 box22006_6_gram20
private theorem box22006_6_gram2_checked : box22006_6_gram2.checkToFrom row22006Orientation.signs (fun _ => false) box22006_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box22006_6_gram2_run box22006_6_gram2_left_eq box22006_6_gram2_right_eq box22006_6_gram3_checked box22006_6_gram20_checked

def box22006_6_gram0 : Tree 12 := .split 26 0x706421532130742032107064742070642153805150212130321021303210a3977385b285618570942153a042b681749094603210 7 11 (-114671920349500) box22006_6_gram1 box22006_6_gram2
private theorem box22006_6_gram0_checked : box22006_6_gram0.checkToFrom row22006Orientation.signs (fun _ => false) box22006_6_start = true :=
  Tree.checkToFrom_split_eq box22006_6_gram0_run box22006_6_gram0_left_eq box22006_6_gram0_right_eq box22006_6_gram1_checked box22006_6_gram2_checked

def box22006_6 : CoherenceTree 12 := .box box22006_6_gram0

theorem box22006_6_checked : box22006_6.withAngles row22006Pattern row22006Orientation.signs row22006Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22006Pattern) (s := row22006Orientation.signs) (cuts := row22006Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box22006_6_gram0)
    box22006_6_start_eq box22006_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
