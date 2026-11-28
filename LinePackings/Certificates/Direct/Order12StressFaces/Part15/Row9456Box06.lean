module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9456 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9456_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9456Pattern row9456Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box9456_6_start : Option (Grid 12) := box9456_6_startRows.map Grid.ofRows
private theorem box9456_6_start_eq : (some (angleStart row9456Pattern row9456Cuts (206373934487043, 206743370393976))) = box9456_6_start := by decide +kernel

private def box9456_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_6_start.bind (run row9456Orientation.signs 5 0x32109674908390422140))).map Grid.toRows)
private def box9456_6_gram0_run0 : Option (Grid 12) := box9456_6_gram0_run0Rows.map Grid.ofRows
private theorem box9456_6_gram0_run0_eq : (box9456_6_start.bind (run row9456Orientation.signs 5 0x32109674908390422140)) = box9456_6_gram0_run0 := by decide +kernel

private theorem box9456_6_gram0_run : box9456_6_start.bind (run row9456Orientation.signs 5 0x32109674908390422140) = box9456_6_gram0_run0 :=
  box9456_6_gram0_run0_eq

private def box9456_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_6_gram0_run0 0 0 5 6 (113102444200987) false).map Grid.toRows)
private def box9456_6_gram0_left : Option (Grid 12) := box9456_6_gram0_leftRows.map Grid.ofRows
private theorem box9456_6_gram0_left_eq : splitChild? row9456Orientation.signs box9456_6_gram0_run0 0 0 5 6 (113102444200987) false = box9456_6_gram0_left := by decide +kernel

private def box9456_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_6_gram0_run0 0 0 5 6 (113102444200987) true).map Grid.toRows)
private def box9456_6_gram0_right : Option (Grid 12) := box9456_6_gram0_rightRows.map Grid.ofRows
private theorem box9456_6_gram0_right_eq : splitChild? row9456Orientation.signs box9456_6_gram0_run0 0 0 5 6 (113102444200987) true = box9456_6_gram0_right := by decide +kernel

private def box9456_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_6_gram0_left.bind (run row9456Orientation.signs 28 0x3240431040314380431040314380431076b94031438043104031438043104031438043104031438043104031438043104031438040314380))).map Grid.toRows)
private def box9456_6_gram1_run0 : Option (Grid 12) := box9456_6_gram1_run0Rows.map Grid.ofRows
private theorem box9456_6_gram1_run0_eq : (box9456_6_gram0_left.bind (run row9456Orientation.signs 28 0x3240431040314380431040314380431076b94031438043104031438043104031438043104031438043104031438043104031438040314380)) = box9456_6_gram1_run0 := by decide +kernel

private theorem box9456_6_gram1_run : box9456_6_gram0_left.bind (run row9456Orientation.signs 28 0x3240431040314380431040314380431076b94031438043104031438043104031438043104031438043104031438043104031438040314380) = box9456_6_gram1_run0 :=
  box9456_6_gram1_run0_eq

private def box9456_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_6_gram1_run0 0 0 6 9 (-113538007822838) false).map Grid.toRows)
private def box9456_6_gram1_left : Option (Grid 12) := box9456_6_gram1_leftRows.map Grid.ofRows
private theorem box9456_6_gram1_left_eq : splitChild? row9456Orientation.signs box9456_6_gram1_run0 0 0 6 9 (-113538007822838) false = box9456_6_gram1_left := by decide +kernel

private def box9456_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_6_gram1_run0 0 0 6 9 (-113538007822838) true).map Grid.toRows)
private def box9456_6_gram1_right : Option (Grid 12) := box9456_6_gram1_rightRows.map Grid.ofRows
private theorem box9456_6_gram1_right_eq : splitChild? row9456Orientation.signs box9456_6_gram1_run0 0 0 6 9 (-113538007822838) true = box9456_6_gram1_right := by decide +kernel

private def box9456_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_6_gram1_left.bind (run row9456Orientation.signs 5 0x97b676b996b776b996b7))).map Grid.toRows)
private def box9456_6_gram2_run0 : Option (Grid 12) := box9456_6_gram2_run0Rows.map Grid.ofRows
private theorem box9456_6_gram2_run0_eq : (box9456_6_gram1_left.bind (run row9456Orientation.signs 5 0x97b676b996b776b996b7)) = box9456_6_gram2_run0 := by decide +kernel

private theorem box9456_6_gram2_run : box9456_6_gram1_left.bind (run row9456Orientation.signs 5 0x97b676b996b776b996b7) = box9456_6_gram2_run0 :=
  box9456_6_gram2_run0_eq

def box9456_6_gram2 : Tree 12 := .close 5 0x97b676b996b776b996b7
private theorem box9456_6_gram2_checked : box9456_6_gram2.checkToFrom row9456Orientation.signs (fun _ => false) box9456_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box9456_6_gram2_run (by decide +kernel)

private def box9456_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_6_gram1_right.bind (run row9456Orientation.signs 11 0x879393878764879376b974b96084b496869481432130))).map Grid.toRows)
private def box9456_6_gram3_run0 : Option (Grid 12) := box9456_6_gram3_run0Rows.map Grid.ofRows
private theorem box9456_6_gram3_run0_eq : (box9456_6_gram1_right.bind (run row9456Orientation.signs 11 0x879393878764879376b974b96084b496869481432130)) = box9456_6_gram3_run0 := by decide +kernel

private theorem box9456_6_gram3_run : box9456_6_gram1_right.bind (run row9456Orientation.signs 11 0x879393878764879376b974b96084b496869481432130) = box9456_6_gram3_run0 :=
  box9456_6_gram3_run0_eq

private def box9456_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_6_gram3_run0 0 0 5 6 (67124522836883) false).map Grid.toRows)
private def box9456_6_gram3_left : Option (Grid 12) := box9456_6_gram3_leftRows.map Grid.ofRows
private theorem box9456_6_gram3_left_eq : splitChild? row9456Orientation.signs box9456_6_gram3_run0 0 0 5 6 (67124522836883) false = box9456_6_gram3_left := by decide +kernel

private def box9456_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_6_gram3_run0 0 0 5 6 (67124522836883) true).map Grid.toRows)
private def box9456_6_gram3_right : Option (Grid 12) := box9456_6_gram3_rightRows.map Grid.ofRows
private theorem box9456_6_gram3_right_eq : splitChild? row9456Orientation.signs box9456_6_gram3_run0 0 0 5 6 (67124522836883) true = box9456_6_gram3_right := by decide +kernel

private def box9456_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_6_gram3_left.bind (run row9456Orientation.signs 15 0x4280824042b682a686a4a480a465b26565a2a062a26565a254b6b2a5a265))).map Grid.toRows)
private def box9456_6_gram4_run0 : Option (Grid 12) := box9456_6_gram4_run0Rows.map Grid.ofRows
private theorem box9456_6_gram4_run0_eq : (box9456_6_gram3_left.bind (run row9456Orientation.signs 15 0x4280824042b682a686a4a480a465b26565a2a062a26565a254b6b2a5a265)) = box9456_6_gram4_run0 := by decide +kernel

private theorem box9456_6_gram4_run : box9456_6_gram3_left.bind (run row9456Orientation.signs 15 0x4280824042b682a686a4a480a465b26565a2a062a26565a254b6b2a5a265) = box9456_6_gram4_run0 :=
  box9456_6_gram4_run0_eq

def box9456_6_gram4 : Tree 12 := .close 15 0x4280824042b682a686a4a480a465b26565a2a062a26565a254b6b2a5a265
private theorem box9456_6_gram4_checked : box9456_6_gram4.checkToFrom row9456Orientation.signs (fun _ => false) box9456_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box9456_6_gram4_run (by decide +kernel)

private def box9456_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_6_gram3_right.bind (run row9456Orientation.signs 2 0x85a6a265))).map Grid.toRows)
private def box9456_6_gram5_run0 : Option (Grid 12) := box9456_6_gram5_run0Rows.map Grid.ofRows
private theorem box9456_6_gram5_run0_eq : (box9456_6_gram3_right.bind (run row9456Orientation.signs 2 0x85a6a265)) = box9456_6_gram5_run0 := by decide +kernel

private theorem box9456_6_gram5_run : box9456_6_gram3_right.bind (run row9456Orientation.signs 2 0x85a6a265) = box9456_6_gram5_run0 :=
  box9456_6_gram5_run0_eq

private def box9456_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_6_gram5_run0 0 0 6 9 (-82283084241189) false).map Grid.toRows)
private def box9456_6_gram5_left : Option (Grid 12) := box9456_6_gram5_leftRows.map Grid.ofRows
private theorem box9456_6_gram5_left_eq : splitChild? row9456Orientation.signs box9456_6_gram5_run0 0 0 6 9 (-82283084241189) false = box9456_6_gram5_left := by decide +kernel

private def box9456_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_6_gram5_run0 0 0 6 9 (-82283084241189) true).map Grid.toRows)
private def box9456_6_gram5_right : Option (Grid 12) := box9456_6_gram5_rightRows.map Grid.ofRows
private theorem box9456_6_gram5_right_eq : splitChild? row9456Orientation.signs box9456_6_gram5_run0 0 0 6 9 (-82283084241189) true = box9456_6_gram5_right := by decide +kernel

private def box9456_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_6_gram5_left.bind (run row9456Orientation.signs 32 0x3120329893b7b39782a6b396937692852184637486738143438282312130321085ba63b943b9639893b7b897b397938782a62184879398738673824121306320321063b9b39863b7b897b397938782a6817621846084b86487648793987386718241938782a681768764867176b974b9b4969265))).map Grid.toRows)
private def box9456_6_gram6_run0 : Option (Grid 12) := box9456_6_gram6_run0Rows.map Grid.ofRows
private theorem box9456_6_gram6_run0_eq : (box9456_6_gram5_left.bind (run row9456Orientation.signs 32 0x3120329893b7b39782a6b396937692852184637486738143438282312130321085ba63b943b9639893b7b897b397938782a62184879398738673824121306320321063b9b39863b7b897b397938782a6817621846084b86487648793987386718241938782a681768764867176b974b9b4969265)) = box9456_6_gram6_run0 := by decide +kernel

private def box9456_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_6_gram6_run0.bind (run row9456Orientation.signs 26 0x3120329893b7b39782a6b396937692852184637486738143438282312130321085ba63b943b9639893b7b897b397938782a62184))).map Grid.toRows)
private def box9456_6_gram6_run32 : Option (Grid 12) := box9456_6_gram6_run32Rows.map Grid.ofRows
private theorem box9456_6_gram6_run32_eq : (box9456_6_gram6_run0.bind (run row9456Orientation.signs 26 0x3120329893b7b39782a6b396937692852184637486738143438282312130321085ba63b943b9639893b7b897b397938782a62184)) = box9456_6_gram6_run32 := by decide +kernel

private theorem box9456_6_gram6_run : box9456_6_gram5_left.bind (run row9456Orientation.signs 58 0x3120329893b7b39782a6b396937692852184637486738143438282312130321085ba63b943b9639893b7b897b397938782a62184879398738673824121306320321063b9b39863b7b897b397938782a6817621846084b86487648793987386718241938782a681768764867176b974b9b4969265) = box9456_6_gram6_run32 :=
  run_from_eq row9456Orientation.signs 32 26 0x3120329893b7b39782a6b396937692852184637486738143438282312130321085ba63b943b9639893b7b897b397938782a62184879398738673824121306320321063b9b39863b7b897b397938782a6817621846084b86487648793987386718241938782a681768764867176b974b9b4969265 box9456_6_gram6_run0_eq (box9456_6_gram6_run32_eq)

def box9456_6_gram6 : Tree 12 := .close 58 0x3120329893b7b39782a6b396937692852184637486738143438282312130321085ba63b943b9639893b7b897b397938782a62184879398738673824121306320321063b9b39863b7b897b397938782a6817621846084b86487648793987386718241938782a681768764867176b974b9b4969265
private theorem box9456_6_gram6_checked : box9456_6_gram6.checkToFrom row9456Orientation.signs (fun _ => false) box9456_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box9456_6_gram6_run (by decide +kernel)

private def box9456_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_6_gram5_right.bind (run row9456Orientation.signs 32 0x80424021428082402130321042b682a6b276b285869421847283987372638042823121306320321085ba76b981962184608496749174b8648764824174b982a6b496819691768694769463949164))).map Grid.toRows)
private def box9456_6_gram7_run0 : Option (Grid 12) := box9456_6_gram7_run0Rows.map Grid.ofRows
private theorem box9456_6_gram7_run0_eq : (box9456_6_gram5_right.bind (run row9456Orientation.signs 32 0x80424021428082402130321042b682a6b276b285869421847283987372638042823121306320321085ba76b981962184608496749174b8648764824174b982a6b496819691768694769463949164)) = box9456_6_gram7_run0 := by decide +kernel

private def box9456_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_6_gram7_run0.bind (run row9456Orientation.signs 7 0x80424021428082402130321042b6))).map Grid.toRows)
private def box9456_6_gram7_run32 : Option (Grid 12) := box9456_6_gram7_run32Rows.map Grid.ofRows
private theorem box9456_6_gram7_run32_eq : (box9456_6_gram7_run0.bind (run row9456Orientation.signs 7 0x80424021428082402130321042b6)) = box9456_6_gram7_run32 := by decide +kernel

private theorem box9456_6_gram7_run : box9456_6_gram5_right.bind (run row9456Orientation.signs 39 0x80424021428082402130321042b682a6b276b285869421847283987372638042823121306320321085ba76b981962184608496749174b8648764824174b982a6b496819691768694769463949164) = box9456_6_gram7_run32 :=
  run_from_eq row9456Orientation.signs 32 7 0x80424021428082402130321042b682a6b276b285869421847283987372638042823121306320321085ba76b981962184608496749174b8648764824174b982a6b496819691768694769463949164 box9456_6_gram7_run0_eq (box9456_6_gram7_run32_eq)

def box9456_6_gram7 : Tree 12 := .close 39 0x80424021428082402130321042b682a6b276b285869421847283987372638042823121306320321085ba76b981962184608496749174b8648764824174b982a6b496819691768694769463949164
private theorem box9456_6_gram7_checked : box9456_6_gram7.checkToFrom row9456Orientation.signs (fun _ => false) box9456_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box9456_6_gram7_run (by decide +kernel)

def box9456_6_gram5 : Tree 12 := .split 2 0x85a6a265 6 9 (-82283084241189) box9456_6_gram6 box9456_6_gram7
private theorem box9456_6_gram5_checked : box9456_6_gram5.checkToFrom row9456Orientation.signs (fun _ => false) box9456_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box9456_6_gram5_run box9456_6_gram5_left_eq box9456_6_gram5_right_eq box9456_6_gram6_checked box9456_6_gram7_checked

def box9456_6_gram3 : Tree 12 := .split 11 0x879393878764879376b974b96084b496869481432130 5 6 (67124522836883) box9456_6_gram4 box9456_6_gram5
private theorem box9456_6_gram3_checked : box9456_6_gram3.checkToFrom row9456Orientation.signs (fun _ => false) box9456_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box9456_6_gram3_run box9456_6_gram3_left_eq box9456_6_gram3_right_eq box9456_6_gram4_checked box9456_6_gram5_checked

def box9456_6_gram1 : Tree 12 := .split 28 0x3240431040314380431040314380431076b94031438043104031438043104031438043104031438043104031438043104031438040314380 6 9 (-113538007822838) box9456_6_gram2 box9456_6_gram3
private theorem box9456_6_gram1_checked : box9456_6_gram1.checkToFrom row9456Orientation.signs (fun _ => false) box9456_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box9456_6_gram1_run box9456_6_gram1_left_eq box9456_6_gram1_right_eq box9456_6_gram2_checked box9456_6_gram3_checked

private def box9456_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_6_gram0_right.bind (run row9456Orientation.signs 26 0x403143804310b094403143804310403143804310403143804310403143804310403143804310403143804310b465546240314380))).map Grid.toRows)
private def box9456_6_gram8_run0 : Option (Grid 12) := box9456_6_gram8_run0Rows.map Grid.ofRows
private theorem box9456_6_gram8_run0_eq : (box9456_6_gram0_right.bind (run row9456Orientation.signs 26 0x403143804310b094403143804310403143804310403143804310403143804310403143804310403143804310b465546240314380)) = box9456_6_gram8_run0 := by decide +kernel

private theorem box9456_6_gram8_run : box9456_6_gram0_right.bind (run row9456Orientation.signs 26 0x403143804310b094403143804310403143804310403143804310403143804310403143804310403143804310b465546240314380) = box9456_6_gram8_run0 :=
  box9456_6_gram8_run0_eq

private def box9456_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_6_gram8_run0 0 0 6 9 (-106001405498028) false).map Grid.toRows)
private def box9456_6_gram8_left : Option (Grid 12) := box9456_6_gram8_leftRows.map Grid.ofRows
private theorem box9456_6_gram8_left_eq : splitChild? row9456Orientation.signs box9456_6_gram8_run0 0 0 6 9 (-106001405498028) false = box9456_6_gram8_left := by decide +kernel

private def box9456_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_6_gram8_run0 0 0 6 9 (-106001405498028) true).map Grid.toRows)
private def box9456_6_gram8_right : Option (Grid 12) := box9456_6_gram8_rightRows.map Grid.ofRows
private theorem box9456_6_gram8_right_eq : splitChild? row9456Orientation.signs box9456_6_gram8_run0 0 0 6 9 (-106001405498028) true = box9456_6_gram8_right := by decide +kernel

private def box9456_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_6_gram8_left.bind (run row9456Orientation.signs 1 0x9065))).map Grid.toRows)
private def box9456_6_gram9_run0 : Option (Grid 12) := box9456_6_gram9_run0Rows.map Grid.ofRows
private theorem box9456_6_gram9_run0_eq : (box9456_6_gram8_left.bind (run row9456Orientation.signs 1 0x9065)) = box9456_6_gram9_run0 := by decide +kernel

private theorem box9456_6_gram9_run : box9456_6_gram8_left.bind (run row9456Orientation.signs 1 0x9065) = box9456_6_gram9_run0 :=
  box9456_6_gram9_run0_eq

def box9456_6_gram9 : Tree 12 := .close 1 0x9065
private theorem box9456_6_gram9_checked : box9456_6_gram9.checkToFrom row9456Orientation.signs (fun _ => false) box9456_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box9456_6_gram9_run (by decide +kernel)

private def box9456_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_6_gram8_right.bind (run row9456Orientation.signs 32 0x50645062548085ba60988096908550626052504286905480b85085ba60989085b8648654605250425480b85085ba5062b85085bab897659787648793506276b975986597938785a660849674b8648764904176b974b9b49686949164))).map Grid.toRows)
private def box9456_6_gram10_run0 : Option (Grid 12) := box9456_6_gram10_run0Rows.map Grid.ofRows
private theorem box9456_6_gram10_run0_eq : (box9456_6_gram8_right.bind (run row9456Orientation.signs 32 0x50645062548085ba60988096908550626052504286905480b85085ba60989085b8648654605250425480b85085ba5062b85085bab897659787648793506276b975986597938785a660849674b8648764904176b974b9b49686949164)) = box9456_6_gram10_run0 := by decide +kernel

private def box9456_6_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_6_gram10_run0.bind (run row9456Orientation.signs 14 0x50645062548085ba60988096908550626052504286905480b85085ba))).map Grid.toRows)
private def box9456_6_gram10_run32 : Option (Grid 12) := box9456_6_gram10_run32Rows.map Grid.ofRows
private theorem box9456_6_gram10_run32_eq : (box9456_6_gram10_run0.bind (run row9456Orientation.signs 14 0x50645062548085ba60988096908550626052504286905480b85085ba)) = box9456_6_gram10_run32 := by decide +kernel

private theorem box9456_6_gram10_run : box9456_6_gram8_right.bind (run row9456Orientation.signs 46 0x50645062548085ba60988096908550626052504286905480b85085ba60989085b8648654605250425480b85085ba5062b85085bab897659787648793506276b975986597938785a660849674b8648764904176b974b9b49686949164) = box9456_6_gram10_run32 :=
  run_from_eq row9456Orientation.signs 32 14 0x50645062548085ba60988096908550626052504286905480b85085ba60989085b8648654605250425480b85085ba5062b85085bab897659787648793506276b975986597938785a660849674b8648764904176b974b9b49686949164 box9456_6_gram10_run0_eq (box9456_6_gram10_run32_eq)

def box9456_6_gram10 : Tree 12 := .close 46 0x50645062548085ba60988096908550626052504286905480b85085ba60989085b8648654605250425480b85085ba5062b85085bab897659787648793506276b975986597938785a660849674b8648764904176b974b9b49686949164
private theorem box9456_6_gram10_checked : box9456_6_gram10.checkToFrom row9456Orientation.signs (fun _ => false) box9456_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box9456_6_gram10_run (by decide +kernel)

def box9456_6_gram8 : Tree 12 := .split 26 0x403143804310b094403143804310403143804310403143804310403143804310403143804310403143804310b465546240314380 6 9 (-106001405498028) box9456_6_gram9 box9456_6_gram10
private theorem box9456_6_gram8_checked : box9456_6_gram8.checkToFrom row9456Orientation.signs (fun _ => false) box9456_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box9456_6_gram8_run box9456_6_gram8_left_eq box9456_6_gram8_right_eq box9456_6_gram9_checked box9456_6_gram10_checked

def box9456_6_gram0 : Tree 12 := .split 5 0x32109674908390422140 5 6 (113102444200987) box9456_6_gram1 box9456_6_gram8
private theorem box9456_6_gram0_checked : box9456_6_gram0.checkToFrom row9456Orientation.signs (fun _ => false) box9456_6_start = true :=
  Tree.checkToFrom_split_eq box9456_6_gram0_run box9456_6_gram0_left_eq box9456_6_gram0_right_eq box9456_6_gram1_checked box9456_6_gram8_checked

def box9456_6 : CoherenceTree 12 := .box box9456_6_gram0

theorem box9456_6_checked : box9456_6.withAngles row9456Pattern row9456Orientation.signs row9456Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9456Pattern) (s := row9456Orientation.signs) (cuts := row9456Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box9456_6_gram0)
    box9456_6_start_eq box9456_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
