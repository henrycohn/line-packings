module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13302Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13302Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13302 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13302_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13302Pattern row13302Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box13302_7_start : Option (Grid 12) := box13302_7_startRows.map Grid.ofRows
private theorem box13302_7_start_eq : (some (angleStart row13302Pattern row13302Cuts (206373934487043, 206743370393976))) = box13302_7_start := by decide +kernel

private def box13302_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_7_start.bind (run row13302Orientation.signs 14 0x605232105062605221303210506260522130321084a9428561a45062))).map Grid.toRows)
private def box13302_7_gram0_run0 : Option (Grid 12) := box13302_7_gram0_run0Rows.map Grid.ofRows
private theorem box13302_7_gram0_run0_eq : (box13302_7_start.bind (run row13302Orientation.signs 14 0x605232105062605221303210506260522130321084a9428561a45062)) = box13302_7_gram0_run0 := by decide +kernel

private theorem box13302_7_gram0_run : box13302_7_start.bind (run row13302Orientation.signs 14 0x605232105062605221303210506260522130321084a9428561a45062) = box13302_7_gram0_run0 :=
  box13302_7_gram0_run0_eq

private def box13302_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_7_gram0_run0 0 0 3 10 (-113944985933378) false).map Grid.toRows)
private def box13302_7_gram0_left : Option (Grid 12) := box13302_7_gram0_leftRows.map Grid.ofRows
private theorem box13302_7_gram0_left_eq : splitChild? row13302Orientation.signs box13302_7_gram0_run0 0 0 3 10 (-113944985933378) false = box13302_7_gram0_left := by decide +kernel

private def box13302_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_7_gram0_run0 0 0 3 10 (-113944985933378) true).map Grid.toRows)
private def box13302_7_gram0_right : Option (Grid 12) := box13302_7_gram0_rightRows.map Grid.ofRows
private theorem box13302_7_gram0_right_eq : splitChild? row13302Orientation.signs box13302_7_gram0_run0 0 0 3 10 (-113944985933378) true = box13302_7_gram0_right := by decide +kernel

private def box13302_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_7_gram0_left.bind (run row13302Orientation.signs 18 0x60845062403143a56084a543403184a943a5a8b3a543b3a743a5a39484a3ba43a54343a1))).map Grid.toRows)
private def box13302_7_gram1_run0 : Option (Grid 12) := box13302_7_gram1_run0Rows.map Grid.ofRows
private theorem box13302_7_gram1_run0_eq : (box13302_7_gram0_left.bind (run row13302Orientation.signs 18 0x60845062403143a56084a543403184a943a5a8b3a543b3a743a5a39484a3ba43a54343a1)) = box13302_7_gram1_run0 := by decide +kernel

private theorem box13302_7_gram1_run : box13302_7_gram0_left.bind (run row13302Orientation.signs 18 0x60845062403143a56084a543403184a943a5a8b3a543b3a743a5a39484a3ba43a54343a1) = box13302_7_gram1_run0 :=
  box13302_7_gram1_run0_eq

private def box13302_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_7_gram1_run0 0 0 3 4 (64221144620836) false).map Grid.toRows)
private def box13302_7_gram1_left : Option (Grid 12) := box13302_7_gram1_leftRows.map Grid.ofRows
private theorem box13302_7_gram1_left_eq : splitChild? row13302Orientation.signs box13302_7_gram1_run0 0 0 3 4 (64221144620836) false = box13302_7_gram1_left := by decide +kernel

private def box13302_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_7_gram1_run0 0 0 3 4 (64221144620836) true).map Grid.toRows)
private def box13302_7_gram1_right : Option (Grid 12) := box13302_7_gram1_rightRows.map Grid.ofRows
private theorem box13302_7_gram1_right_eq : splitChild? row13302Orientation.signs box13302_7_gram1_run0 0 0 3 4 (64221144620836) true = box13302_7_gram1_right := by decide +kernel

private def box13302_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_7_gram1_left.bind (run row13302Orientation.signs 9 0x6430604360526380864063a4506260524031))).map Grid.toRows)
private def box13302_7_gram2_run0 : Option (Grid 12) := box13302_7_gram2_run0Rows.map Grid.ofRows
private theorem box13302_7_gram2_run0_eq : (box13302_7_gram1_left.bind (run row13302Orientation.signs 9 0x6430604360526380864063a4506260524031)) = box13302_7_gram2_run0 := by decide +kernel

private theorem box13302_7_gram2_run : box13302_7_gram1_left.bind (run row13302Orientation.signs 9 0x6430604360526380864063a4506260524031) = box13302_7_gram2_run0 :=
  box13302_7_gram2_run0_eq

def box13302_7_gram2 : Tree 12 := .close 9 0x6430604360526380864063a4506260524031
private theorem box13302_7_gram2_checked : box13302_7_gram2.checkToFrom row13302Orientation.signs (fun _ => false) box13302_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box13302_7_gram2_run (by decide +kernel)

private def box13302_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_7_gram1_right.bind (run row13302Orientation.signs 6 0x408686a4a894608484a34031))).map Grid.toRows)
private def box13302_7_gram3_run0 : Option (Grid 12) := box13302_7_gram3_run0Rows.map Grid.ofRows
private theorem box13302_7_gram3_run0_eq : (box13302_7_gram1_right.bind (run row13302Orientation.signs 6 0x408686a4a894608484a34031)) = box13302_7_gram3_run0 := by decide +kernel

private theorem box13302_7_gram3_run : box13302_7_gram1_right.bind (run row13302Orientation.signs 6 0x408686a4a894608484a34031) = box13302_7_gram3_run0 :=
  box13302_7_gram3_run0_eq

def box13302_7_gram3 : Tree 12 := .close 6 0x408686a4a894608484a34031
private theorem box13302_7_gram3_checked : box13302_7_gram3.checkToFrom row13302Orientation.signs (fun _ => false) box13302_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box13302_7_gram3_run (by decide +kernel)

def box13302_7_gram1 : Tree 12 := .split 18 0x60845062403143a56084a543403184a943a5a8b3a543b3a743a5a39484a3ba43a54343a1 3 4 (64221144620836) box13302_7_gram2 box13302_7_gram3
private theorem box13302_7_gram1_checked : box13302_7_gram1.checkToFrom row13302Orientation.signs (fun _ => false) box13302_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box13302_7_gram1_run box13302_7_gram1_left_eq box13302_7_gram1_right_eq box13302_7_gram2_checked box13302_7_gram3_checked

private theorem box13302_7_gram4_run : box13302_7_gram0_right.bind (run row13302Orientation.signs 0 0x0) = box13302_7_gram0_right :=
  run_from_zero row13302Orientation.signs 0 box13302_7_gram0_right

private def box13302_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_7_gram0_right 0 0 3 4 (105967486754700) false).map Grid.toRows)
private def box13302_7_gram4_left : Option (Grid 12) := box13302_7_gram4_leftRows.map Grid.ofRows
private theorem box13302_7_gram4_left_eq : splitChild? row13302Orientation.signs box13302_7_gram0_right 0 0 3 4 (105967486754700) false = box13302_7_gram4_left := by decide +kernel

private def box13302_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_7_gram0_right 0 0 3 4 (105967486754700) true).map Grid.toRows)
private def box13302_7_gram4_right : Option (Grid 12) := box13302_7_gram4_rightRows.map Grid.ofRows
private theorem box13302_7_gram4_right_eq : splitChild? row13302Orientation.signs box13302_7_gram0_right 0 0 3 4 (105967486754700) true = box13302_7_gram4_right := by decide +kernel

private theorem box13302_7_gram5_run : box13302_7_gram4_left.bind (run row13302Orientation.signs 0 0x0) = box13302_7_gram4_left :=
  run_from_zero row13302Orientation.signs 0 box13302_7_gram4_left

private def box13302_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_7_gram4_left 0 0 3 10 (-67545793703079) false).map Grid.toRows)
private def box13302_7_gram5_left : Option (Grid 12) := box13302_7_gram5_leftRows.map Grid.ofRows
private theorem box13302_7_gram5_left_eq : splitChild? row13302Orientation.signs box13302_7_gram4_left 0 0 3 10 (-67545793703079) false = box13302_7_gram5_left := by decide +kernel

private def box13302_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_7_gram4_left 0 0 3 10 (-67545793703079) true).map Grid.toRows)
private def box13302_7_gram5_right : Option (Grid 12) := box13302_7_gram5_rightRows.map Grid.ofRows
private theorem box13302_7_gram5_right_eq : splitChild? row13302Orientation.signs box13302_7_gram4_left 0 0 3 10 (-67545793703079) true = box13302_7_gram5_right := by decide +kernel

private def box13302_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_7_gram5_left.bind (run row13302Orientation.signs 3 0x84a9a083a831))).map Grid.toRows)
private def box13302_7_gram6_run0 : Option (Grid 12) := box13302_7_gram6_run0Rows.map Grid.ofRows
private theorem box13302_7_gram6_run0_eq : (box13302_7_gram5_left.bind (run row13302Orientation.signs 3 0x84a9a083a831)) = box13302_7_gram6_run0 := by decide +kernel

private theorem box13302_7_gram6_run : box13302_7_gram5_left.bind (run row13302Orientation.signs 3 0x84a9a083a831) = box13302_7_gram6_run0 :=
  box13302_7_gram6_run0_eq

private def box13302_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_7_gram6_run0 0 0 3 4 (63557044113740) false).map Grid.toRows)
private def box13302_7_gram6_left : Option (Grid 12) := box13302_7_gram6_leftRows.map Grid.ofRows
private theorem box13302_7_gram6_left_eq : splitChild? row13302Orientation.signs box13302_7_gram6_run0 0 0 3 4 (63557044113740) false = box13302_7_gram6_left := by decide +kernel

private def box13302_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_7_gram6_run0 0 0 3 4 (63557044113740) true).map Grid.toRows)
private def box13302_7_gram6_right : Option (Grid 12) := box13302_7_gram6_rightRows.map Grid.ofRows
private theorem box13302_7_gram6_right_eq : splitChild? row13302Orientation.signs box13302_7_gram6_run0 0 0 3 4 (63557044113740) true = box13302_7_gram6_right := by decide +kernel

private def box13302_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_7_gram6_left.bind (run row13302Orientation.signs 4 0x864063a4a5434031))).map Grid.toRows)
private def box13302_7_gram7_run0 : Option (Grid 12) := box13302_7_gram7_run0Rows.map Grid.ofRows
private theorem box13302_7_gram7_run0_eq : (box13302_7_gram6_left.bind (run row13302Orientation.signs 4 0x864063a4a5434031)) = box13302_7_gram7_run0 := by decide +kernel

private theorem box13302_7_gram7_run : box13302_7_gram6_left.bind (run row13302Orientation.signs 4 0x864063a4a5434031) = box13302_7_gram7_run0 :=
  box13302_7_gram7_run0_eq

private def box13302_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_7_gram7_run0 0 0 3 10 (-90745389818229) false).map Grid.toRows)
private def box13302_7_gram7_left : Option (Grid 12) := box13302_7_gram7_leftRows.map Grid.ofRows
private theorem box13302_7_gram7_left_eq : splitChild? row13302Orientation.signs box13302_7_gram7_run0 0 0 3 10 (-90745389818229) false = box13302_7_gram7_left := by decide +kernel

private def box13302_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_7_gram7_run0 0 0 3 10 (-90745389818229) true).map Grid.toRows)
private def box13302_7_gram7_right : Option (Grid 12) := box13302_7_gram7_rightRows.map Grid.ofRows
private theorem box13302_7_gram7_right_eq : splitChild? row13302Orientation.signs box13302_7_gram7_run0 0 0 3 10 (-90745389818229) true = box13302_7_gram7_right := by decide +kernel

private def box13302_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_7_gram7_left.bind (run row13302Orientation.signs 12 0x10636052634061306043506263a060a3a031638063a4a083))).map Grid.toRows)
private def box13302_7_gram8_run0 : Option (Grid 12) := box13302_7_gram8_run0Rows.map Grid.ofRows
private theorem box13302_7_gram8_run0_eq : (box13302_7_gram7_left.bind (run row13302Orientation.signs 12 0x10636052634061306043506263a060a3a031638063a4a083)) = box13302_7_gram8_run0 := by decide +kernel

private theorem box13302_7_gram8_run : box13302_7_gram7_left.bind (run row13302Orientation.signs 12 0x10636052634061306043506263a060a3a031638063a4a083) = box13302_7_gram8_run0 :=
  box13302_7_gram8_run0_eq

def box13302_7_gram8 : Tree 12 := .close 12 0x10636052634061306043506263a060a3a031638063a4a083
private theorem box13302_7_gram8_checked : box13302_7_gram8.checkToFrom row13302Orientation.signs (fun _ => false) box13302_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box13302_7_gram8_run (by decide +kernel)

private def box13302_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_7_gram7_right.bind (run row13302Orientation.signs 16 0x605260316130631060855062605263406130862050a66043605263a050a6a031))).map Grid.toRows)
private def box13302_7_gram9_run0 : Option (Grid 12) := box13302_7_gram9_run0Rows.map Grid.ofRows
private theorem box13302_7_gram9_run0_eq : (box13302_7_gram7_right.bind (run row13302Orientation.signs 16 0x605260316130631060855062605263406130862050a66043605263a050a6a031)) = box13302_7_gram9_run0 := by decide +kernel

private theorem box13302_7_gram9_run : box13302_7_gram7_right.bind (run row13302Orientation.signs 16 0x605260316130631060855062605263406130862050a66043605263a050a6a031) = box13302_7_gram9_run0 :=
  box13302_7_gram9_run0_eq

def box13302_7_gram9 : Tree 12 := .close 16 0x605260316130631060855062605263406130862050a66043605263a050a6a031
private theorem box13302_7_gram9_checked : box13302_7_gram9.checkToFrom row13302Orientation.signs (fun _ => false) box13302_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box13302_7_gram9_run (by decide +kernel)

def box13302_7_gram7 : Tree 12 := .split 4 0x864063a4a5434031 3 10 (-90745389818229) box13302_7_gram8 box13302_7_gram9
private theorem box13302_7_gram7_checked : box13302_7_gram7.checkToFrom row13302Orientation.signs (fun _ => false) box13302_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box13302_7_gram7_run box13302_7_gram7_left_eq box13302_7_gram7_right_eq box13302_7_gram8_checked box13302_7_gram9_checked

private def box13302_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_7_gram6_right.bind (run row13302Orientation.signs 9 0x83628640634032408420421063a460844031))).map Grid.toRows)
private def box13302_7_gram10_run0 : Option (Grid 12) := box13302_7_gram10_run0Rows.map Grid.ofRows
private theorem box13302_7_gram10_run0_eq : (box13302_7_gram6_right.bind (run row13302Orientation.signs 9 0x83628640634032408420421063a460844031)) = box13302_7_gram10_run0 := by decide +kernel

private theorem box13302_7_gram10_run : box13302_7_gram6_right.bind (run row13302Orientation.signs 9 0x83628640634032408420421063a460844031) = box13302_7_gram10_run0 :=
  box13302_7_gram10_run0_eq

def box13302_7_gram10 : Tree 12 := .close 9 0x83628640634032408420421063a460844031
private theorem box13302_7_gram10_checked : box13302_7_gram10.checkToFrom row13302Orientation.signs (fun _ => false) box13302_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box13302_7_gram10_run (by decide +kernel)

def box13302_7_gram6 : Tree 12 := .split 3 0x84a9a083a831 3 4 (63557044113740) box13302_7_gram7 box13302_7_gram10
private theorem box13302_7_gram6_checked : box13302_7_gram6.checkToFrom row13302Orientation.signs (fun _ => false) box13302_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box13302_7_gram6_run box13302_7_gram6_left_eq box13302_7_gram6_right_eq box13302_7_gram7_checked box13302_7_gram10_checked

private theorem box13302_7_gram11_run : box13302_7_gram5_right.bind (run row13302Orientation.signs 0 0x0) = box13302_7_gram5_right :=
  run_from_zero row13302Orientation.signs 0 box13302_7_gram5_right

private def box13302_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_7_gram5_right 0 0 3 4 (63557044113740) false).map Grid.toRows)
private def box13302_7_gram11_left : Option (Grid 12) := box13302_7_gram11_leftRows.map Grid.ofRows
private theorem box13302_7_gram11_left_eq : splitChild? row13302Orientation.signs box13302_7_gram5_right 0 0 3 4 (63557044113740) false = box13302_7_gram11_left := by decide +kernel

private def box13302_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_7_gram5_right 0 0 3 4 (63557044113740) true).map Grid.toRows)
private def box13302_7_gram11_right : Option (Grid 12) := box13302_7_gram11_rightRows.map Grid.ofRows
private theorem box13302_7_gram11_right_eq : splitChild? row13302Orientation.signs box13302_7_gram5_right 0 0 3 4 (63557044113740) true = box13302_7_gram11_right := by decide +kernel

private def box13302_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_7_gram11_left.bind (run row13302Orientation.signs 3 0x8143a0414031))).map Grid.toRows)
private def box13302_7_gram12_run0 : Option (Grid 12) := box13302_7_gram12_run0Rows.map Grid.ofRows
private theorem box13302_7_gram12_run0_eq : (box13302_7_gram11_left.bind (run row13302Orientation.signs 3 0x8143a0414031)) = box13302_7_gram12_run0 := by decide +kernel

private theorem box13302_7_gram12_run : box13302_7_gram11_left.bind (run row13302Orientation.signs 3 0x8143a0414031) = box13302_7_gram12_run0 :=
  box13302_7_gram12_run0_eq

private def box13302_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_7_gram12_run0 0 0 3 10 (-44346197587930) false).map Grid.toRows)
private def box13302_7_gram12_left : Option (Grid 12) := box13302_7_gram12_leftRows.map Grid.ofRows
private theorem box13302_7_gram12_left_eq : splitChild? row13302Orientation.signs box13302_7_gram12_run0 0 0 3 10 (-44346197587930) false = box13302_7_gram12_left := by decide +kernel

private def box13302_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_7_gram12_run0 0 0 3 10 (-44346197587930) true).map Grid.toRows)
private def box13302_7_gram12_right : Option (Grid 12) := box13302_7_gram12_rightRows.map Grid.ofRows
private theorem box13302_7_gram12_right_eq : splitChild? row13302Orientation.signs box13302_7_gram12_run0 0 0 3 10 (-44346197587930) true = box13302_7_gram12_right := by decide +kernel

private def box13302_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_7_gram12_left.bind (run row13302Orientation.signs 29 0x612021a66085a265a562506260522130862061203210608521a35062605232a0864050a6a2656043a562605263a0a23050a6a03163a4a083a543))).map Grid.toRows)
private def box13302_7_gram13_run0 : Option (Grid 12) := box13302_7_gram13_run0Rows.map Grid.ofRows
private theorem box13302_7_gram13_run0_eq : (box13302_7_gram12_left.bind (run row13302Orientation.signs 29 0x612021a66085a265a562506260522130862061203210608521a35062605232a0864050a6a2656043a562605263a0a23050a6a03163a4a083a543)) = box13302_7_gram13_run0 := by decide +kernel

private theorem box13302_7_gram13_run : box13302_7_gram12_left.bind (run row13302Orientation.signs 29 0x612021a66085a265a562506260522130862061203210608521a35062605232a0864050a6a2656043a562605263a0a23050a6a03163a4a083a543) = box13302_7_gram13_run0 :=
  box13302_7_gram13_run0_eq

def box13302_7_gram13 : Tree 12 := .close 29 0x612021a66085a265a562506260522130862061203210608521a35062605232a0864050a6a2656043a562605263a0a23050a6a03163a4a083a543
private theorem box13302_7_gram13_checked : box13302_7_gram13.checkToFrom row13302Orientation.signs (fun _ => false) box13302_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box13302_7_gram13_run (by decide +kernel)

private def box13302_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_7_gram12_right.bind (run row13302Orientation.signs 14 0x9183813232a121308120321021a332a0a265a562a23093a4a043a031))).map Grid.toRows)
private def box13302_7_gram14_run0 : Option (Grid 12) := box13302_7_gram14_run0Rows.map Grid.ofRows
private theorem box13302_7_gram14_run0_eq : (box13302_7_gram12_right.bind (run row13302Orientation.signs 14 0x9183813232a121308120321021a332a0a265a562a23093a4a043a031)) = box13302_7_gram14_run0 := by decide +kernel

private theorem box13302_7_gram14_run : box13302_7_gram12_right.bind (run row13302Orientation.signs 14 0x9183813232a121308120321021a332a0a265a562a23093a4a043a031) = box13302_7_gram14_run0 :=
  box13302_7_gram14_run0_eq

def box13302_7_gram14 : Tree 12 := .close 14 0x9183813232a121308120321021a332a0a265a562a23093a4a043a031
private theorem box13302_7_gram14_checked : box13302_7_gram14.checkToFrom row13302Orientation.signs (fun _ => false) box13302_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box13302_7_gram14_run (by decide +kernel)

def box13302_7_gram12 : Tree 12 := .split 3 0x8143a0414031 3 10 (-44346197587930) box13302_7_gram13 box13302_7_gram14
private theorem box13302_7_gram12_checked : box13302_7_gram12.checkToFrom row13302Orientation.signs (fun _ => false) box13302_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box13302_7_gram12_run box13302_7_gram12_left_eq box13302_7_gram12_right_eq box13302_7_gram13_checked box13302_7_gram14_checked

private def box13302_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_7_gram11_right.bind (run row13302Orientation.signs 11 0x324142802130842084a94285a8943240842042104031))).map Grid.toRows)
private def box13302_7_gram15_run0 : Option (Grid 12) := box13302_7_gram15_run0Rows.map Grid.ofRows
private theorem box13302_7_gram15_run0_eq : (box13302_7_gram11_right.bind (run row13302Orientation.signs 11 0x324142802130842084a94285a8943240842042104031)) = box13302_7_gram15_run0 := by decide +kernel

private theorem box13302_7_gram15_run : box13302_7_gram11_right.bind (run row13302Orientation.signs 11 0x324142802130842084a94285a8943240842042104031) = box13302_7_gram15_run0 :=
  box13302_7_gram15_run0_eq

def box13302_7_gram15 : Tree 12 := .close 11 0x324142802130842084a94285a8943240842042104031
private theorem box13302_7_gram15_checked : box13302_7_gram15.checkToFrom row13302Orientation.signs (fun _ => false) box13302_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box13302_7_gram15_run (by decide +kernel)

def box13302_7_gram11 : Tree 12 := .split 0 0x0 3 4 (63557044113740) box13302_7_gram12 box13302_7_gram15
private theorem box13302_7_gram11_checked : box13302_7_gram11.checkToFrom row13302Orientation.signs (fun _ => false) box13302_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box13302_7_gram11_run box13302_7_gram11_left_eq box13302_7_gram11_right_eq box13302_7_gram12_checked box13302_7_gram15_checked

def box13302_7_gram5 : Tree 12 := .split 0 0x0 3 10 (-67545793703079) box13302_7_gram6 box13302_7_gram11
private theorem box13302_7_gram5_checked : box13302_7_gram5.checkToFrom row13302Orientation.signs (fun _ => false) box13302_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box13302_7_gram5_run box13302_7_gram5_left_eq box13302_7_gram5_right_eq box13302_7_gram6_checked box13302_7_gram11_checked

private def box13302_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_7_gram4_right.bind (run row13302Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13302_7_gram16_run0 : Option (Grid 12) := box13302_7_gram16_run0Rows.map Grid.ofRows
private theorem box13302_7_gram16_run0_eq : (box13302_7_gram4_right.bind (run row13302Orientation.signs 1 0x3041)) = box13302_7_gram16_run0 := by decide +kernel

private theorem box13302_7_gram16_run : box13302_7_gram4_right.bind (run row13302Orientation.signs 1 0x3041) = box13302_7_gram16_run0 :=
  box13302_7_gram16_run0_eq

def box13302_7_gram16 : Tree 12 := .close 1 0x3041
private theorem box13302_7_gram16_checked : box13302_7_gram16.checkToFrom row13302Orientation.signs (fun _ => false) box13302_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box13302_7_gram16_run (by decide +kernel)

def box13302_7_gram4 : Tree 12 := .split 0 0x0 3 4 (105967486754700) box13302_7_gram5 box13302_7_gram16
private theorem box13302_7_gram4_checked : box13302_7_gram4.checkToFrom row13302Orientation.signs (fun _ => false) box13302_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box13302_7_gram4_run box13302_7_gram4_left_eq box13302_7_gram4_right_eq box13302_7_gram5_checked box13302_7_gram16_checked

def box13302_7_gram0 : Tree 12 := .split 14 0x605232105062605221303210506260522130321084a9428561a45062 3 10 (-113944985933378) box13302_7_gram1 box13302_7_gram4
private theorem box13302_7_gram0_checked : box13302_7_gram0.checkToFrom row13302Orientation.signs (fun _ => false) box13302_7_start = true :=
  Tree.checkToFrom_split_eq box13302_7_gram0_run box13302_7_gram0_left_eq box13302_7_gram0_right_eq box13302_7_gram1_checked box13302_7_gram4_checked

def box13302_7 : CoherenceTree 12 := .box box13302_7_gram0

theorem box13302_7_checked : box13302_7.withAngles row13302Pattern row13302Orientation.signs row13302Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13302Pattern) (s := row13302Orientation.signs) (cuts := row13302Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box13302_7_gram0)
    box13302_7_start_eq box13302_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
