module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9456 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9456_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9456Pattern row9456Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box9456_7_start : Option (Grid 12) := box9456_7_startRows.map Grid.ofRows
private theorem box9456_7_start_eq : (some (angleStart row9456Pattern row9456Cuts (206743370393976, 207112806300908))) = box9456_7_start := by decide +kernel

private def box9456_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_7_start.bind (run row9456Orientation.signs 7 0x3210214040217294967490839042))).map Grid.toRows)
private def box9456_7_gram0_run0 : Option (Grid 12) := box9456_7_gram0_run0Rows.map Grid.ofRows
private theorem box9456_7_gram0_run0_eq : (box9456_7_start.bind (run row9456Orientation.signs 7 0x3210214040217294967490839042)) = box9456_7_gram0_run0 := by decide +kernel

private theorem box9456_7_gram0_run : box9456_7_start.bind (run row9456Orientation.signs 7 0x3210214040217294967490839042) = box9456_7_gram0_run0 :=
  box9456_7_gram0_run0_eq

private def box9456_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_7_gram0_run0 0 0 5 6 (113004581177883) false).map Grid.toRows)
private def box9456_7_gram0_left : Option (Grid 12) := box9456_7_gram0_leftRows.map Grid.ofRows
private theorem box9456_7_gram0_left_eq : splitChild? row9456Orientation.signs box9456_7_gram0_run0 0 0 5 6 (113004581177883) false = box9456_7_gram0_left := by decide +kernel

private def box9456_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_7_gram0_run0 0 0 5 6 (113004581177883) true).map Grid.toRows)
private def box9456_7_gram0_right : Option (Grid 12) := box9456_7_gram0_rightRows.map Grid.ofRows
private theorem box9456_7_gram0_right_eq : splitChild? row9456Orientation.signs box9456_7_gram0_run0 0 0 5 6 (113004581177883) true = box9456_7_gram0_right := by decide +kernel

private def box9456_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_7_gram0_left.bind (run row9456Orientation.signs 32 0x76b94031431040314380431040314380431040314380431040314380431040314380431040314380431040314380403143804310403143804310403143804310403143804310))).map Grid.toRows)
private def box9456_7_gram1_run0 : Option (Grid 12) := box9456_7_gram1_run0Rows.map Grid.ofRows
private theorem box9456_7_gram1_run0_eq : (box9456_7_gram0_left.bind (run row9456Orientation.signs 32 0x76b94031431040314380431040314380431040314380431040314380431040314380431040314380431040314380403143804310403143804310403143804310403143804310)) = box9456_7_gram1_run0 := by decide +kernel

private def box9456_7_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_7_gram1_run0.bind (run row9456Orientation.signs 3 0x76b940314310))).map Grid.toRows)
private def box9456_7_gram1_run32 : Option (Grid 12) := box9456_7_gram1_run32Rows.map Grid.ofRows
private theorem box9456_7_gram1_run32_eq : (box9456_7_gram1_run0.bind (run row9456Orientation.signs 3 0x76b940314310)) = box9456_7_gram1_run32 := by decide +kernel

private theorem box9456_7_gram1_run : box9456_7_gram0_left.bind (run row9456Orientation.signs 35 0x76b94031431040314380431040314380431040314380431040314380431040314380431040314380431040314380403143804310403143804310403143804310403143804310) = box9456_7_gram1_run32 :=
  run_from_eq row9456Orientation.signs 32 3 0x76b94031431040314380431040314380431040314380431040314380431040314380431040314380431040314380403143804310403143804310403143804310403143804310 box9456_7_gram1_run0_eq (box9456_7_gram1_run32_eq)

private def box9456_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_7_gram1_run32 0 0 6 9 (-114499497533975) false).map Grid.toRows)
private def box9456_7_gram1_left : Option (Grid 12) := box9456_7_gram1_leftRows.map Grid.ofRows
private theorem box9456_7_gram1_left_eq : splitChild? row9456Orientation.signs box9456_7_gram1_run32 0 0 6 9 (-114499497533975) false = box9456_7_gram1_left := by decide +kernel

private def box9456_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_7_gram1_run32 0 0 6 9 (-114499497533975) true).map Grid.toRows)
private def box9456_7_gram1_right : Option (Grid 12) := box9456_7_gram1_rightRows.map Grid.ofRows
private theorem box9456_7_gram1_right_eq : splitChild? row9456Orientation.signs box9456_7_gram1_run32 0 0 6 9 (-114499497533975) true = box9456_7_gram1_right := by decide +kernel

private def box9456_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_7_gram1_left.bind (run row9456Orientation.signs 5 0x97b676b996b776b996b7))).map Grid.toRows)
private def box9456_7_gram2_run0 : Option (Grid 12) := box9456_7_gram2_run0Rows.map Grid.ofRows
private theorem box9456_7_gram2_run0_eq : (box9456_7_gram1_left.bind (run row9456Orientation.signs 5 0x97b676b996b776b996b7)) = box9456_7_gram2_run0 := by decide +kernel

private theorem box9456_7_gram2_run : box9456_7_gram1_left.bind (run row9456Orientation.signs 5 0x97b676b996b776b996b7) = box9456_7_gram2_run0 :=
  box9456_7_gram2_run0_eq

def box9456_7_gram2 : Tree 12 := .close 5 0x97b676b996b776b996b7
private theorem box9456_7_gram2_checked : box9456_7_gram2.checkToFrom row9456Orientation.signs (fun _ => false) box9456_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box9456_7_gram2_run (by decide +kernel)

private def box9456_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_7_gram1_right.bind (run row9456Orientation.signs 16 0x8793938787648793213076b9967481433240431074b9b4968694403143804310))).map Grid.toRows)
private def box9456_7_gram3_run0 : Option (Grid 12) := box9456_7_gram3_run0Rows.map Grid.ofRows
private theorem box9456_7_gram3_run0_eq : (box9456_7_gram1_right.bind (run row9456Orientation.signs 16 0x8793938787648793213076b9967481433240431074b9b4968694403143804310)) = box9456_7_gram3_run0 := by decide +kernel

private theorem box9456_7_gram3_run : box9456_7_gram1_right.bind (run row9456Orientation.signs 16 0x8793938787648793213076b9967481433240431074b9b4968694403143804310) = box9456_7_gram3_run0 :=
  box9456_7_gram3_run0_eq

private def box9456_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_7_gram3_run0 0 0 5 6 (67617807787987) false).map Grid.toRows)
private def box9456_7_gram3_left : Option (Grid 12) := box9456_7_gram3_leftRows.map Grid.ofRows
private theorem box9456_7_gram3_left_eq : splitChild? row9456Orientation.signs box9456_7_gram3_run0 0 0 5 6 (67617807787987) false = box9456_7_gram3_left := by decide +kernel

private def box9456_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_7_gram3_run0 0 0 5 6 (67617807787987) true).map Grid.toRows)
private def box9456_7_gram3_right : Option (Grid 12) := box9456_7_gram3_rightRows.map Grid.ofRows
private theorem box9456_7_gram3_right_eq : splitChild? row9456Orientation.signs box9456_7_gram3_run0 0 0 5 6 (67617807787987) true = box9456_7_gram3_right := by decide +kernel

private def box9456_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_7_gram3_left.bind (run row9456Orientation.signs 6 0xa652a26565a2a26565a2a265))).map Grid.toRows)
private def box9456_7_gram4_run0 : Option (Grid 12) := box9456_7_gram4_run0Rows.map Grid.ofRows
private theorem box9456_7_gram4_run0_eq : (box9456_7_gram3_left.bind (run row9456Orientation.signs 6 0xa652a26565a2a26565a2a265)) = box9456_7_gram4_run0 := by decide +kernel

private theorem box9456_7_gram4_run : box9456_7_gram3_left.bind (run row9456Orientation.signs 6 0xa652a26565a2a26565a2a265) = box9456_7_gram4_run0 :=
  box9456_7_gram4_run0_eq

def box9456_7_gram4 : Tree 12 := .close 6 0xa652a26565a2a26565a2a265
private theorem box9456_7_gram4_checked : box9456_7_gram4.checkToFrom row9456Orientation.signs (fun _ => false) box9456_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box9456_7_gram4_run (by decide +kernel)

private def box9456_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_7_gram3_right.bind (run row9456Orientation.signs 1 0xa265))).map Grid.toRows)
private def box9456_7_gram5_run0 : Option (Grid 12) := box9456_7_gram5_run0Rows.map Grid.ofRows
private theorem box9456_7_gram5_run0_eq : (box9456_7_gram3_right.bind (run row9456Orientation.signs 1 0xa265)) = box9456_7_gram5_run0 := by decide +kernel

private theorem box9456_7_gram5_run : box9456_7_gram3_right.bind (run row9456Orientation.signs 1 0xa265) = box9456_7_gram5_run0 :=
  box9456_7_gram5_run0_eq

private def box9456_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_7_gram5_run0 0 0 6 9 (-83204732289418) false).map Grid.toRows)
private def box9456_7_gram5_left : Option (Grid 12) := box9456_7_gram5_leftRows.map Grid.ofRows
private theorem box9456_7_gram5_left_eq : splitChild? row9456Orientation.signs box9456_7_gram5_run0 0 0 6 9 (-83204732289418) false = box9456_7_gram5_left := by decide +kernel

private def box9456_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_7_gram5_run0 0 0 6 9 (-83204732289418) true).map Grid.toRows)
private def box9456_7_gram5_right : Option (Grid 12) := box9456_7_gram5_rightRows.map Grid.ofRows
private theorem box9456_7_gram5_right_eq : splitChild? row9456Orientation.signs box9456_7_gram5_run0 0 0 6 9 (-83204732289418) true = box9456_7_gram5_right := by decide +kernel

private def box9456_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_7_gram5_left.bind (run row9456Orientation.signs 32 0x40828042823140312130321043b993b7b39782a6218486738143438282312130321063b9b398639893b7b39782a6218486908290b398938782a6817692a5879398736032a98063b9b897b3979387a9859085b864876487939873a0625062603286718241632085ba63b963b7b897b39793876084b86487648793987386719041938785a6917681768764867176b974b9b496))).map Grid.toRows)
private def box9456_7_gram6_run0 : Option (Grid 12) := box9456_7_gram6_run0Rows.map Grid.ofRows
private theorem box9456_7_gram6_run0_eq : (box9456_7_gram5_left.bind (run row9456Orientation.signs 32 0x40828042823140312130321043b993b7b39782a6218486738143438282312130321063b9b398639893b7b39782a6218486908290b398938782a6817692a5879398736032a98063b9b897b3979387a9859085b864876487939873a0625062603286718241632085ba63b963b7b897b39793876084b86487648793987386719041938785a6917681768764867176b974b9b496)) = box9456_7_gram6_run0 := by decide +kernel

private def box9456_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_7_gram6_run0.bind (run row9456Orientation.signs 32 0x40828042823140312130321043b993b7b39782a6218486738143438282312130321063b9b398639893b7b39782a6218486908290b398938782a6817692a5879398736032a98063b9b897b3979387a9859085))).map Grid.toRows)
private def box9456_7_gram6_run32 : Option (Grid 12) := box9456_7_gram6_run32Rows.map Grid.ofRows
private theorem box9456_7_gram6_run32_eq : (box9456_7_gram6_run0.bind (run row9456Orientation.signs 32 0x40828042823140312130321043b993b7b39782a6218486738143438282312130321063b9b398639893b7b39782a6218486908290b398938782a6817692a5879398736032a98063b9b897b3979387a9859085)) = box9456_7_gram6_run32 := by decide +kernel

private def box9456_7_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_7_gram6_run32.bind (run row9456Orientation.signs 9 0x40828042823140312130321043b993b7b397))).map Grid.toRows)
private def box9456_7_gram6_run64 : Option (Grid 12) := box9456_7_gram6_run64Rows.map Grid.ofRows
private theorem box9456_7_gram6_run64_eq : (box9456_7_gram6_run32.bind (run row9456Orientation.signs 9 0x40828042823140312130321043b993b7b397)) = box9456_7_gram6_run64 := by decide +kernel

private theorem box9456_7_gram6_run : box9456_7_gram5_left.bind (run row9456Orientation.signs 73 0x40828042823140312130321043b993b7b39782a6218486738143438282312130321063b9b398639893b7b39782a6218486908290b398938782a6817692a5879398736032a98063b9b897b3979387a9859085b864876487939873a0625062603286718241632085ba63b963b7b897b39793876084b86487648793987386719041938785a6917681768764867176b974b9b496) = box9456_7_gram6_run64 :=
  run_from_eq row9456Orientation.signs 32 41 0x40828042823140312130321043b993b7b39782a6218486738143438282312130321063b9b398639893b7b39782a6218486908290b398938782a6817692a5879398736032a98063b9b897b3979387a9859085b864876487939873a0625062603286718241632085ba63b963b7b897b39793876084b86487648793987386719041938785a6917681768764867176b974b9b496 box9456_7_gram6_run0_eq (run_from_eq row9456Orientation.signs 32 9 0x40828042823140312130321043b993b7b39782a6218486738143438282312130321063b9b398639893b7b39782a6218486908290b398938782a6817692a5879398736032a98063b9b897b3979387a9859085 box9456_7_gram6_run32_eq (box9456_7_gram6_run64_eq))

def box9456_7_gram6 : Tree 12 := .close 73 0x40828042823140312130321043b993b7b39782a6218486738143438282312130321063b9b398639893b7b39782a6218486908290b398938782a6817692a5879398736032a98063b9b897b3979387a9859085b864876487939873a0625062603286718241632085ba63b963b7b897b39793876084b86487648793987386719041938785a6917681768764867176b974b9b496
private theorem box9456_7_gram6_checked : box9456_7_gram6.checkToFrom row9456Orientation.signs (fun _ => false) box9456_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box9456_7_gram6_run (by decide +kernel)

private def box9456_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_7_gram5_right.bind (run row9456Orientation.signs 32 0x908590749064704343824082506280427032726172418231403143212130321085ba74b96098b89782a6b4968196908586942184967491746174b864879371839873506282312130321085ba74b99387b49681962184608496749174b86487648241904174b982a6b49681969176869476949164))).map Grid.toRows)
private def box9456_7_gram7_run0 : Option (Grid 12) := box9456_7_gram7_run0Rows.map Grid.ofRows
private theorem box9456_7_gram7_run0_eq : (box9456_7_gram5_right.bind (run row9456Orientation.signs 32 0x908590749064704343824082506280427032726172418231403143212130321085ba74b96098b89782a6b4968196908586942184967491746174b864879371839873506282312130321085ba74b99387b49681962184608496749174b86487648241904174b982a6b49681969176869476949164)) = box9456_7_gram7_run0 := by decide +kernel

private def box9456_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_7_gram7_run0.bind (run row9456Orientation.signs 26 0x908590749064704343824082506280427032726172418231403143212130321085ba74b96098b89782a6b4968196908586942184))).map Grid.toRows)
private def box9456_7_gram7_run32 : Option (Grid 12) := box9456_7_gram7_run32Rows.map Grid.ofRows
private theorem box9456_7_gram7_run32_eq : (box9456_7_gram7_run0.bind (run row9456Orientation.signs 26 0x908590749064704343824082506280427032726172418231403143212130321085ba74b96098b89782a6b4968196908586942184)) = box9456_7_gram7_run32 := by decide +kernel

private theorem box9456_7_gram7_run : box9456_7_gram5_right.bind (run row9456Orientation.signs 58 0x908590749064704343824082506280427032726172418231403143212130321085ba74b96098b89782a6b4968196908586942184967491746174b864879371839873506282312130321085ba74b99387b49681962184608496749174b86487648241904174b982a6b49681969176869476949164) = box9456_7_gram7_run32 :=
  run_from_eq row9456Orientation.signs 32 26 0x908590749064704343824082506280427032726172418231403143212130321085ba74b96098b89782a6b4968196908586942184967491746174b864879371839873506282312130321085ba74b99387b49681962184608496749174b86487648241904174b982a6b49681969176869476949164 box9456_7_gram7_run0_eq (box9456_7_gram7_run32_eq)

def box9456_7_gram7 : Tree 12 := .close 58 0x908590749064704343824082506280427032726172418231403143212130321085ba74b96098b89782a6b4968196908586942184967491746174b864879371839873506282312130321085ba74b99387b49681962184608496749174b86487648241904174b982a6b49681969176869476949164
private theorem box9456_7_gram7_checked : box9456_7_gram7.checkToFrom row9456Orientation.signs (fun _ => false) box9456_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box9456_7_gram7_run (by decide +kernel)

def box9456_7_gram5 : Tree 12 := .split 1 0xa265 6 9 (-83204732289418) box9456_7_gram6 box9456_7_gram7
private theorem box9456_7_gram5_checked : box9456_7_gram5.checkToFrom row9456Orientation.signs (fun _ => false) box9456_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box9456_7_gram5_run box9456_7_gram5_left_eq box9456_7_gram5_right_eq box9456_7_gram6_checked box9456_7_gram7_checked

def box9456_7_gram3 : Tree 12 := .split 16 0x8793938787648793213076b9967481433240431074b9b4968694403143804310 5 6 (67617807787987) box9456_7_gram4 box9456_7_gram5
private theorem box9456_7_gram3_checked : box9456_7_gram3.checkToFrom row9456Orientation.signs (fun _ => false) box9456_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box9456_7_gram3_run box9456_7_gram3_left_eq box9456_7_gram3_right_eq box9456_7_gram4_checked box9456_7_gram5_checked

def box9456_7_gram1 : Tree 12 := .split 35 0x76b94031431040314380431040314380431040314380431040314380431040314380431040314380431040314380403143804310403143804310403143804310403143804310 6 9 (-114499497533975) box9456_7_gram2 box9456_7_gram3
private theorem box9456_7_gram1_checked : box9456_7_gram1.checkToFrom row9456Orientation.signs (fun _ => false) box9456_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box9456_7_gram1_run box9456_7_gram1_left_eq box9456_7_gram1_right_eq box9456_7_gram2_checked box9456_7_gram3_checked

private def box9456_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_7_gram0_right.bind (run row9456Orientation.signs 25 0x40314310403143804310403143804310403143804310403143804310403143804310403143804310b4655462403143804310))).map Grid.toRows)
private def box9456_7_gram8_run0 : Option (Grid 12) := box9456_7_gram8_run0Rows.map Grid.ofRows
private theorem box9456_7_gram8_run0_eq : (box9456_7_gram0_right.bind (run row9456Orientation.signs 25 0x40314310403143804310403143804310403143804310403143804310403143804310403143804310b4655462403143804310)) = box9456_7_gram8_run0 := by decide +kernel

private theorem box9456_7_gram8_run : box9456_7_gram0_right.bind (run row9456Orientation.signs 25 0x40314310403143804310403143804310403143804310403143804310403143804310403143804310b4655462403143804310) = box9456_7_gram8_run0 :=
  box9456_7_gram8_run0_eq

private def box9456_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_7_gram8_run0 0 0 6 9 (-106387568804572) false).map Grid.toRows)
private def box9456_7_gram8_left : Option (Grid 12) := box9456_7_gram8_leftRows.map Grid.ofRows
private theorem box9456_7_gram8_left_eq : splitChild? row9456Orientation.signs box9456_7_gram8_run0 0 0 6 9 (-106387568804572) false = box9456_7_gram8_left := by decide +kernel

private def box9456_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_7_gram8_run0 0 0 6 9 (-106387568804572) true).map Grid.toRows)
private def box9456_7_gram8_right : Option (Grid 12) := box9456_7_gram8_rightRows.map Grid.ofRows
private theorem box9456_7_gram8_right_eq : splitChild? row9456Orientation.signs box9456_7_gram8_run0 0 0 6 9 (-106387568804572) true = box9456_7_gram8_right := by decide +kernel

private def box9456_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_7_gram8_left.bind (run row9456Orientation.signs 1 0x9065))).map Grid.toRows)
private def box9456_7_gram9_run0 : Option (Grid 12) := box9456_7_gram9_run0Rows.map Grid.ofRows
private theorem box9456_7_gram9_run0_eq : (box9456_7_gram8_left.bind (run row9456Orientation.signs 1 0x9065)) = box9456_7_gram9_run0 := by decide +kernel

private theorem box9456_7_gram9_run : box9456_7_gram8_left.bind (run row9456Orientation.signs 1 0x9065) = box9456_7_gram9_run0 :=
  box9456_7_gram9_run0_eq

def box9456_7_gram9 : Tree 12 := .close 1 0x9065
private theorem box9456_7_gram9_checked : box9456_7_gram9.checkToFrom row9456Orientation.signs (fun _ => false) box9456_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box9456_7_gram9_run (by decide +kernel)

private def box9456_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_7_gram8_right.bind (run row9456Orientation.signs 32 0x516265415480215021305120321085ba809690859674b8645164506260525042403154804380b85021502130321085ba74b9609880969085b465b864516450626052504286905480b850215085ba60989085b86451648654605250425480b85085ba50425480b85085bab8645062b85085bab897659787935062213075986597938785a6b496608496746574b8648764879390413240431076b974b97598b4968694b0949164403143804310))).map Grid.toRows)
private def box9456_7_gram10_run0 : Option (Grid 12) := box9456_7_gram10_run0Rows.map Grid.ofRows
private theorem box9456_7_gram10_run0_eq : (box9456_7_gram8_right.bind (run row9456Orientation.signs 32 0x516265415480215021305120321085ba809690859674b8645164506260525042403154804380b85021502130321085ba74b9609880969085b465b864516450626052504286905480b850215085ba60989085b86451648654605250425480b85085ba50425480b85085bab8645062b85085bab897659787935062213075986597938785a6b496608496746574b8648764879390413240431076b974b97598b4968694b0949164403143804310)) = box9456_7_gram10_run0 := by decide +kernel

private def box9456_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_7_gram10_run0.bind (run row9456Orientation.signs 32 0x516265415480215021305120321085ba809690859674b8645164506260525042403154804380b85021502130321085ba74b9609880969085b465b864516450626052504286905480b850215085ba60989085b86451648654605250425480b85085ba50425480b85085bab864))).map Grid.toRows)
private def box9456_7_gram10_run32 : Option (Grid 12) := box9456_7_gram10_run32Rows.map Grid.ofRows
private theorem box9456_7_gram10_run32_eq : (box9456_7_gram10_run0.bind (run row9456Orientation.signs 32 0x516265415480215021305120321085ba809690859674b8645164506260525042403154804380b85021502130321085ba74b9609880969085b465b864516450626052504286905480b850215085ba60989085b86451648654605250425480b85085ba50425480b85085bab864)) = box9456_7_gram10_run32 := by decide +kernel

private def box9456_7_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_7_gram10_run32.bind (run row9456Orientation.signs 22 0x516265415480215021305120321085ba809690859674b8645164506260525042403154804380b85021502130))).map Grid.toRows)
private def box9456_7_gram10_run64 : Option (Grid 12) := box9456_7_gram10_run64Rows.map Grid.ofRows
private theorem box9456_7_gram10_run64_eq : (box9456_7_gram10_run32.bind (run row9456Orientation.signs 22 0x516265415480215021305120321085ba809690859674b8645164506260525042403154804380b85021502130)) = box9456_7_gram10_run64 := by decide +kernel

private theorem box9456_7_gram10_run : box9456_7_gram8_right.bind (run row9456Orientation.signs 86 0x516265415480215021305120321085ba809690859674b8645164506260525042403154804380b85021502130321085ba74b9609880969085b465b864516450626052504286905480b850215085ba60989085b86451648654605250425480b85085ba50425480b85085bab8645062b85085bab897659787935062213075986597938785a6b496608496746574b8648764879390413240431076b974b97598b4968694b0949164403143804310) = box9456_7_gram10_run64 :=
  run_from_eq row9456Orientation.signs 32 54 0x516265415480215021305120321085ba809690859674b8645164506260525042403154804380b85021502130321085ba74b9609880969085b465b864516450626052504286905480b850215085ba60989085b86451648654605250425480b85085ba50425480b85085bab8645062b85085bab897659787935062213075986597938785a6b496608496746574b8648764879390413240431076b974b97598b4968694b0949164403143804310 box9456_7_gram10_run0_eq (run_from_eq row9456Orientation.signs 32 22 0x516265415480215021305120321085ba809690859674b8645164506260525042403154804380b85021502130321085ba74b9609880969085b465b864516450626052504286905480b850215085ba60989085b86451648654605250425480b85085ba50425480b85085bab864 box9456_7_gram10_run32_eq (box9456_7_gram10_run64_eq))

def box9456_7_gram10 : Tree 12 := .close 86 0x516265415480215021305120321085ba809690859674b8645164506260525042403154804380b85021502130321085ba74b9609880969085b465b864516450626052504286905480b850215085ba60989085b86451648654605250425480b85085ba50425480b85085bab8645062b85085bab897659787935062213075986597938785a6b496608496746574b8648764879390413240431076b974b97598b4968694b0949164403143804310
private theorem box9456_7_gram10_checked : box9456_7_gram10.checkToFrom row9456Orientation.signs (fun _ => false) box9456_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box9456_7_gram10_run (by decide +kernel)

def box9456_7_gram8 : Tree 12 := .split 25 0x40314310403143804310403143804310403143804310403143804310403143804310403143804310b4655462403143804310 6 9 (-106387568804572) box9456_7_gram9 box9456_7_gram10
private theorem box9456_7_gram8_checked : box9456_7_gram8.checkToFrom row9456Orientation.signs (fun _ => false) box9456_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box9456_7_gram8_run box9456_7_gram8_left_eq box9456_7_gram8_right_eq box9456_7_gram9_checked box9456_7_gram10_checked

def box9456_7_gram0 : Tree 12 := .split 7 0x3210214040217294967490839042 5 6 (113004581177883) box9456_7_gram1 box9456_7_gram8
private theorem box9456_7_gram0_checked : box9456_7_gram0.checkToFrom row9456Orientation.signs (fun _ => false) box9456_7_start = true :=
  Tree.checkToFrom_split_eq box9456_7_gram0_run box9456_7_gram0_left_eq box9456_7_gram0_right_eq box9456_7_gram1_checked box9456_7_gram8_checked

def box9456_7 : CoherenceTree 12 := .box box9456_7_gram0

theorem box9456_7_checked : box9456_7.withAngles row9456Pattern row9456Orientation.signs row9456Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9456Pattern) (s := row9456Orientation.signs) (cuts := row9456Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box9456_7_gram0)
    box9456_7_start_eq box9456_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
