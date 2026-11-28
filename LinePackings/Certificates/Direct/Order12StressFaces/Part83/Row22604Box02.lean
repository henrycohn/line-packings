module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22604 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22604_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22604Pattern row22604Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box22604_2_start : Option (Grid 12) := box22604_2_startRows.map Grid.ofRows
private theorem box22604_2_start_eq : (some (angleStart row22604Pattern row22604Cuts (204526754952379, 204896190859312))) = box22604_2_start := by decide +kernel

private def box22604_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_2_start.bind (run row22604Orientation.signs 13 0x2153a052502121303210a496b175715421537351853164903280))).map Grid.toRows)
private def box22604_2_gram0_run0 : Option (Grid 12) := box22604_2_gram0_run0Rows.map Grid.ofRows
private theorem box22604_2_gram0_run0_eq : (box22604_2_start.bind (run row22604Orientation.signs 13 0x2153a052502121303210a496b175715421537351853164903280)) = box22604_2_gram0_run0 := by decide +kernel

private theorem box22604_2_gram0_run : box22604_2_start.bind (run row22604Orientation.signs 13 0x2153a052502121303210a496b175715421537351853164903280) = box22604_2_gram0_run0 :=
  box22604_2_gram0_run0_eq

private def box22604_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_2_gram0_run0 0 0 2 3 (40185868707838) false).map Grid.toRows)
private def box22604_2_gram0_left : Option (Grid 12) := box22604_2_gram0_leftRows.map Grid.ofRows
private theorem box22604_2_gram0_left_eq : splitChild? row22604Orientation.signs box22604_2_gram0_run0 0 0 2 3 (40185868707838) false = box22604_2_gram0_left := by decide +kernel

private def box22604_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_2_gram0_run0 0 0 2 3 (40185868707838) true).map Grid.toRows)
private def box22604_2_gram0_right : Option (Grid 12) := box22604_2_gram0_rightRows.map Grid.ofRows
private theorem box22604_2_gram0_right_eq : splitChild? row22604Orientation.signs box22604_2_gram0_run0 0 0 2 3 (40185868707838) true = box22604_2_gram0_right := by decide +kernel

private theorem box22604_2_gram1_run : box22604_2_gram0_left.bind (run row22604Orientation.signs 0 0x0) = box22604_2_gram0_left :=
  run_from_zero row22604Orientation.signs 0 box22604_2_gram0_left

private def box22604_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_2_gram0_left 0 0 0 9 (39774711549893) false).map Grid.toRows)
private def box22604_2_gram1_left : Option (Grid 12) := box22604_2_gram1_leftRows.map Grid.ofRows
private theorem box22604_2_gram1_left_eq : splitChild? row22604Orientation.signs box22604_2_gram0_left 0 0 0 9 (39774711549893) false = box22604_2_gram1_left := by decide +kernel

private def box22604_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_2_gram0_left 0 0 0 9 (39774711549893) true).map Grid.toRows)
private def box22604_2_gram1_right : Option (Grid 12) := box22604_2_gram1_rightRows.map Grid.ofRows
private theorem box22604_2_gram1_right_eq : splitChild? row22604Orientation.signs box22604_2_gram0_left 0 0 0 9 (39774711549893) true = box22604_2_gram1_right := by decide +kernel

private def box22604_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_2_gram1_left.bind (run row22604Orientation.signs 6 0x654054714260849661746490))).map Grid.toRows)
private def box22604_2_gram2_run0 : Option (Grid 12) := box22604_2_gram2_run0Rows.map Grid.ofRows
private theorem box22604_2_gram2_run0_eq : (box22604_2_gram1_left.bind (run row22604Orientation.signs 6 0x654054714260849661746490)) = box22604_2_gram2_run0 := by decide +kernel

private theorem box22604_2_gram2_run : box22604_2_gram1_left.bind (run row22604Orientation.signs 6 0x654054714260849661746490) = box22604_2_gram2_run0 :=
  box22604_2_gram2_run0_eq

private def box22604_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_2_gram2_run0 0 0 2 3 (27969699315862) false).map Grid.toRows)
private def box22604_2_gram2_left : Option (Grid 12) := box22604_2_gram2_leftRows.map Grid.ofRows
private theorem box22604_2_gram2_left_eq : splitChild? row22604Orientation.signs box22604_2_gram2_run0 0 0 2 3 (27969699315862) false = box22604_2_gram2_left := by decide +kernel

private def box22604_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_2_gram2_run0 0 0 2 3 (27969699315862) true).map Grid.toRows)
private def box22604_2_gram2_right : Option (Grid 12) := box22604_2_gram2_rightRows.map Grid.ofRows
private theorem box22604_2_gram2_right_eq : splitChild? row22604Orientation.signs box22604_2_gram2_run0 0 0 2 3 (27969699315862) true = box22604_2_gram2_right := by decide +kernel

private def box22604_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_2_gram2_left.bind (run row22604Orientation.signs 11 0x91606540b28761528721502143962153635280322130))).map Grid.toRows)
private def box22604_2_gram3_run0 : Option (Grid 12) := box22604_2_gram3_run0Rows.map Grid.ofRows
private theorem box22604_2_gram3_run0_eq : (box22604_2_gram2_left.bind (run row22604Orientation.signs 11 0x91606540b28761528721502143962153635280322130)) = box22604_2_gram3_run0 := by decide +kernel

private theorem box22604_2_gram3_run : box22604_2_gram2_left.bind (run row22604Orientation.signs 11 0x91606540b28761528721502143962153635280322130) = box22604_2_gram3_run0 :=
  box22604_2_gram3_run0_eq

private def box22604_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_2_gram3_run0 0 0 0 9 (27764120736889) false).map Grid.toRows)
private def box22604_2_gram3_left : Option (Grid 12) := box22604_2_gram3_leftRows.map Grid.ofRows
private theorem box22604_2_gram3_left_eq : splitChild? row22604Orientation.signs box22604_2_gram3_run0 0 0 0 9 (27764120736889) false = box22604_2_gram3_left := by decide +kernel

private def box22604_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_2_gram3_run0 0 0 0 9 (27764120736889) true).map Grid.toRows)
private def box22604_2_gram3_right : Option (Grid 12) := box22604_2_gram3_rightRows.map Grid.ofRows
private theorem box22604_2_gram3_right_eq : splitChild? row22604Orientation.signs box22604_2_gram3_run0 0 0 0 9 (27764120736889) true = box22604_2_gram3_right := by decide +kernel

private def box22604_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_2_gram3_left.bind (run row22604Orientation.signs 32 0x85a6a895986085baa8b99586b9a5b983b573b382b53285327532803265717321983085a6829680969586736471649283b2736582b38276428532753280324231732164904390426098307320951085a6a8968296809673647164706492839863956243627642406142316490639043906190983092309130))).map Grid.toRows)
private def box22604_2_gram4_run0 : Option (Grid 12) := box22604_2_gram4_run0Rows.map Grid.ofRows
private theorem box22604_2_gram4_run0_eq : (box22604_2_gram3_left.bind (run row22604Orientation.signs 32 0x85a6a895986085baa8b99586b9a5b983b573b382b53285327532803265717321983085a6829680969586736471649283b2736582b38276428532753280324231732164904390426098307320951085a6a8968296809673647164706492839863956243627642406142316490639043906190983092309130)) = box22604_2_gram4_run0 := by decide +kernel

private def box22604_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_2_gram4_run0.bind (run row22604Orientation.signs 28 0x85a6a895986085baa8b99586b9a5b983b573b382b53285327532803265717321983085a6829680969586736471649283b2736582b3827642))).map Grid.toRows)
private def box22604_2_gram4_run32 : Option (Grid 12) := box22604_2_gram4_run32Rows.map Grid.ofRows
private theorem box22604_2_gram4_run32_eq : (box22604_2_gram4_run0.bind (run row22604Orientation.signs 28 0x85a6a895986085baa8b99586b9a5b983b573b382b53285327532803265717321983085a6829680969586736471649283b2736582b3827642)) = box22604_2_gram4_run32 := by decide +kernel

private theorem box22604_2_gram4_run : box22604_2_gram3_left.bind (run row22604Orientation.signs 60 0x85a6a895986085baa8b99586b9a5b983b573b382b53285327532803265717321983085a6829680969586736471649283b2736582b38276428532753280324231732164904390426098307320951085a6a8968296809673647164706492839863956243627642406142316490639043906190983092309130) = box22604_2_gram4_run32 :=
  run_from_eq row22604Orientation.signs 32 28 0x85a6a895986085baa8b99586b9a5b983b573b382b53285327532803265717321983085a6829680969586736471649283b2736582b38276428532753280324231732164904390426098307320951085a6a8968296809673647164706492839863956243627642406142316490639043906190983092309130 box22604_2_gram4_run0_eq (box22604_2_gram4_run32_eq)

def box22604_2_gram4 : Tree 12 := .close 60 0x85a6a895986085baa8b99586b9a5b983b573b382b53285327532803265717321983085a6829680969586736471649283b2736582b38276428532753280324231732164904390426098307320951085a6a8968296809673647164706492839863956243627642406142316490639043906190983092309130
private theorem box22604_2_gram4_checked : box22604_2_gram4.checkToFrom row22604Orientation.signs (fun _ => false) box22604_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box22604_2_gram4_run (by decide +kernel)

private def box22604_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_2_gram3_right.bind (run row22604Orientation.signs 32 0xb28771949764876197414031872164904390719497649741403164904390719497648132974140316490439071949741403173947194976461939562439164906390439092309130))).map Grid.toRows)
private def box22604_2_gram5_run0 : Option (Grid 12) := box22604_2_gram5_run0Rows.map Grid.ofRows
private theorem box22604_2_gram5_run0_eq : (box22604_2_gram3_right.bind (run row22604Orientation.signs 32 0xb28771949764876197414031872164904390719497649741403164904390719497648132974140316490439071949741403173947194976461939562439164906390439092309130)) = box22604_2_gram5_run0 := by decide +kernel

private def box22604_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_2_gram5_run0.bind (run row22604Orientation.signs 4 0xb287719497648761))).map Grid.toRows)
private def box22604_2_gram5_run32 : Option (Grid 12) := box22604_2_gram5_run32Rows.map Grid.ofRows
private theorem box22604_2_gram5_run32_eq : (box22604_2_gram5_run0.bind (run row22604Orientation.signs 4 0xb287719497648761)) = box22604_2_gram5_run32 := by decide +kernel

private theorem box22604_2_gram5_run : box22604_2_gram3_right.bind (run row22604Orientation.signs 36 0xb28771949764876197414031872164904390719497649741403164904390719497648132974140316490439071949741403173947194976461939562439164906390439092309130) = box22604_2_gram5_run32 :=
  run_from_eq row22604Orientation.signs 32 4 0xb28771949764876197414031872164904390719497649741403164904390719497648132974140316490439071949741403173947194976461939562439164906390439092309130 box22604_2_gram5_run0_eq (box22604_2_gram5_run32_eq)

private def box22604_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_2_gram5_run32 0 0 2 3 (21861614619874) false).map Grid.toRows)
private def box22604_2_gram5_left : Option (Grid 12) := box22604_2_gram5_leftRows.map Grid.ofRows
private theorem box22604_2_gram5_left_eq : splitChild? row22604Orientation.signs box22604_2_gram5_run32 0 0 2 3 (21861614619874) false = box22604_2_gram5_left := by decide +kernel

private def box22604_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_2_gram5_run32 0 0 2 3 (21861614619874) true).map Grid.toRows)
private def box22604_2_gram5_right : Option (Grid 12) := box22604_2_gram5_rightRows.map Grid.ofRows
private theorem box22604_2_gram5_right_eq : splitChild? row22604Orientation.signs box22604_2_gram5_run32 0 0 2 3 (21861614619874) true = box22604_2_gram5_right := by decide +kernel

private def box22604_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_2_gram5_left.bind (run row22604Orientation.signs 32 0x83528532825185bab5a9b974a8649764b983b573b382b532b432846197415341a490649043904260a095b273b382423140317321439095409830719497646193b2739863b3829562635275328432813280325471974192314031732150216490439092302130))).map Grid.toRows)
private def box22604_2_gram6_run0 : Option (Grid 12) := box22604_2_gram6_run0Rows.map Grid.ofRows
private theorem box22604_2_gram6_run0_eq : (box22604_2_gram5_left.bind (run row22604Orientation.signs 32 0x83528532825185bab5a9b974a8649764b983b573b382b532b432846197415341a490649043904260a095b273b382423140317321439095409830719497646193b2739863b3829562635275328432813280325471974192314031732150216490439092302130)) = box22604_2_gram6_run0 := by decide +kernel

private def box22604_2_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_2_gram6_run0.bind (run row22604Orientation.signs 19 0x83528532825185bab5a9b974a8649764b983b573b382b532b432846197415341a49064904390))).map Grid.toRows)
private def box22604_2_gram6_run32 : Option (Grid 12) := box22604_2_gram6_run32Rows.map Grid.ofRows
private theorem box22604_2_gram6_run32_eq : (box22604_2_gram6_run0.bind (run row22604Orientation.signs 19 0x83528532825185bab5a9b974a8649764b983b573b382b532b432846197415341a49064904390)) = box22604_2_gram6_run32 := by decide +kernel

private theorem box22604_2_gram6_run : box22604_2_gram5_left.bind (run row22604Orientation.signs 51 0x83528532825185bab5a9b974a8649764b983b573b382b532b432846197415341a490649043904260a095b273b382423140317321439095409830719497646193b2739863b3829562635275328432813280325471974192314031732150216490439092302130) = box22604_2_gram6_run32 :=
  run_from_eq row22604Orientation.signs 32 19 0x83528532825185bab5a9b974a8649764b983b573b382b532b432846197415341a490649043904260a095b273b382423140317321439095409830719497646193b2739863b3829562635275328432813280325471974192314031732150216490439092302130 box22604_2_gram6_run0_eq (box22604_2_gram6_run32_eq)

def box22604_2_gram6 : Tree 12 := .close 51 0x83528532825185bab5a9b974a8649764b983b573b382b532b432846197415341a490649043904260a095b273b382423140317321439095409830719497646193b2739863b3829562635275328432813280325471974192314031732150216490439092302130
private theorem box22604_2_gram6_checked : box22604_2_gram6.checkToFrom row22604Orientation.signs (fun _ => false) box22604_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box22604_2_gram6_run (by decide +kernel)

private def box22604_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_2_gram5_right.bind (run row22604Orientation.signs 11 0x75baa795b5739753b382753282619531732153212130))).map Grid.toRows)
private def box22604_2_gram7_run0 : Option (Grid 12) := box22604_2_gram7_run0Rows.map Grid.ofRows
private theorem box22604_2_gram7_run0_eq : (box22604_2_gram5_right.bind (run row22604Orientation.signs 11 0x75baa795b5739753b382753282619531732153212130)) = box22604_2_gram7_run0 := by decide +kernel

private theorem box22604_2_gram7_run : box22604_2_gram5_right.bind (run row22604Orientation.signs 11 0x75baa795b5739753b382753282619531732153212130) = box22604_2_gram7_run0 :=
  box22604_2_gram7_run0_eq

def box22604_2_gram7 : Tree 12 := .close 11 0x75baa795b5739753b382753282619531732153212130
private theorem box22604_2_gram7_checked : box22604_2_gram7.checkToFrom row22604Orientation.signs (fun _ => false) box22604_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box22604_2_gram7_run (by decide +kernel)

def box22604_2_gram5 : Tree 12 := .split 36 0xb28771949764876197414031872164904390719497649741403164904390719497648132974140316490439071949741403173947194976461939562439164906390439092309130 2 3 (21861614619874) box22604_2_gram6 box22604_2_gram7
private theorem box22604_2_gram5_checked : box22604_2_gram5.checkToFrom row22604Orientation.signs (fun _ => false) box22604_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box22604_2_gram5_run box22604_2_gram5_left_eq box22604_2_gram5_right_eq box22604_2_gram6_checked box22604_2_gram7_checked

def box22604_2_gram3 : Tree 12 := .split 11 0x91606540b28761528721502143962153635280322130 0 9 (27764120736889) box22604_2_gram4 box22604_2_gram5
private theorem box22604_2_gram3_checked : box22604_2_gram3.checkToFrom row22604Orientation.signs (fun _ => false) box22604_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box22604_2_gram3_run box22604_2_gram3_left_eq box22604_2_gram3_right_eq box22604_2_gram4_checked box22604_2_gram5_checked

private def box22604_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_2_gram2_right.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_2_gram8_run0 : Option (Grid 12) := box22604_2_gram8_run0Rows.map Grid.ofRows
private theorem box22604_2_gram8_run0_eq : (box22604_2_gram2_right.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_2_gram8_run0 := by decide +kernel

private theorem box22604_2_gram8_run : box22604_2_gram2_right.bind (run row22604Orientation.signs 2 0x50212130) = box22604_2_gram8_run0 :=
  box22604_2_gram8_run0_eq

def box22604_2_gram8 : Tree 12 := .close 2 0x50212130
private theorem box22604_2_gram8_checked : box22604_2_gram8.checkToFrom row22604Orientation.signs (fun _ => false) box22604_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box22604_2_gram8_run (by decide +kernel)

def box22604_2_gram2 : Tree 12 := .split 6 0x654054714260849661746490 2 3 (27969699315862) box22604_2_gram3 box22604_2_gram8
private theorem box22604_2_gram2_checked : box22604_2_gram2.checkToFrom row22604Orientation.signs (fun _ => false) box22604_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box22604_2_gram2_run box22604_2_gram2_left_eq box22604_2_gram2_right_eq box22604_2_gram3_checked box22604_2_gram8_checked

private def box22604_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_2_gram1_right.bind (run row22604Orientation.signs 3 0x439191309140))).map Grid.toRows)
private def box22604_2_gram9_run0 : Option (Grid 12) := box22604_2_gram9_run0Rows.map Grid.ofRows
private theorem box22604_2_gram9_run0_eq : (box22604_2_gram1_right.bind (run row22604Orientation.signs 3 0x439191309140)) = box22604_2_gram9_run0 := by decide +kernel

private theorem box22604_2_gram9_run : box22604_2_gram1_right.bind (run row22604Orientation.signs 3 0x439191309140) = box22604_2_gram9_run0 :=
  box22604_2_gram9_run0_eq

private def box22604_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_2_gram9_run0 0 0 2 3 (27969699315862) false).map Grid.toRows)
private def box22604_2_gram9_left : Option (Grid 12) := box22604_2_gram9_leftRows.map Grid.ofRows
private theorem box22604_2_gram9_left_eq : splitChild? row22604Orientation.signs box22604_2_gram9_run0 0 0 2 3 (27969699315862) false = box22604_2_gram9_left := by decide +kernel

private def box22604_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_2_gram9_run0 0 0 2 3 (27969699315862) true).map Grid.toRows)
private def box22604_2_gram9_right : Option (Grid 12) := box22604_2_gram9_rightRows.map Grid.ofRows
private theorem box22604_2_gram9_right_eq : splitChild? row22604Orientation.signs box22604_2_gram9_run0 0 0 2 3 (27969699315862) true = box22604_2_gram9_right := by decide +kernel

private def box22604_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_2_gram9_left.bind (run row22604Orientation.signs 5 0x63526540547150212130))).map Grid.toRows)
private def box22604_2_gram10_run0 : Option (Grid 12) := box22604_2_gram10_run0Rows.map Grid.ofRows
private theorem box22604_2_gram10_run0_eq : (box22604_2_gram9_left.bind (run row22604Orientation.signs 5 0x63526540547150212130)) = box22604_2_gram10_run0 := by decide +kernel

private theorem box22604_2_gram10_run : box22604_2_gram9_left.bind (run row22604Orientation.signs 5 0x63526540547150212130) = box22604_2_gram10_run0 :=
  box22604_2_gram10_run0_eq

private def box22604_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_2_gram10_run0 0 0 0 9 (51785302362896) false).map Grid.toRows)
private def box22604_2_gram10_left : Option (Grid 12) := box22604_2_gram10_leftRows.map Grid.ofRows
private theorem box22604_2_gram10_left_eq : splitChild? row22604Orientation.signs box22604_2_gram10_run0 0 0 0 9 (51785302362896) false = box22604_2_gram10_left := by decide +kernel

private def box22604_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_2_gram10_run0 0 0 0 9 (51785302362896) true).map Grid.toRows)
private def box22604_2_gram10_right : Option (Grid 12) := box22604_2_gram10_rightRows.map Grid.ofRows
private theorem box22604_2_gram10_right_eq : splitChild? row22604Orientation.signs box22604_2_gram10_run0 0 0 0 9 (51785302362896) true = box22604_2_gram10_right := by decide +kernel

private def box22604_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_2_gram10_left.bind (run row22604Orientation.signs 32 0xb28771942153b3829741954173415341403187214390b287719421538132547197415341403187214390719461749764215381325471974153414031649043907194976461932153534140316490639043909130))).map Grid.toRows)
private def box22604_2_gram11_run0 : Option (Grid 12) := box22604_2_gram11_run0Rows.map Grid.ofRows
private theorem box22604_2_gram11_run0_eq : (box22604_2_gram10_left.bind (run row22604Orientation.signs 32 0xb28771942153b3829741954173415341403187214390b287719421538132547197415341403187214390719461749764215381325471974153414031649043907194976461932153534140316490639043909130)) = box22604_2_gram11_run0 := by decide +kernel

private def box22604_2_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_2_gram11_run0.bind (run row22604Orientation.signs 10 0xb28771942153b382974195417341534140318721))).map Grid.toRows)
private def box22604_2_gram11_run32 : Option (Grid 12) := box22604_2_gram11_run32Rows.map Grid.ofRows
private theorem box22604_2_gram11_run32_eq : (box22604_2_gram11_run0.bind (run row22604Orientation.signs 10 0xb28771942153b382974195417341534140318721)) = box22604_2_gram11_run32 := by decide +kernel

private theorem box22604_2_gram11_run : box22604_2_gram10_left.bind (run row22604Orientation.signs 42 0xb28771942153b3829741954173415341403187214390b287719421538132547197415341403187214390719461749764215381325471974153414031649043907194976461932153534140316490639043909130) = box22604_2_gram11_run32 :=
  run_from_eq row22604Orientation.signs 32 10 0xb28771942153b3829741954173415341403187214390b287719421538132547197415341403187214390719461749764215381325471974153414031649043907194976461932153534140316490639043909130 box22604_2_gram11_run0_eq (box22604_2_gram11_run32_eq)

private def box22604_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_2_gram11_run32 0 0 2 3 (21861614619874) false).map Grid.toRows)
private def box22604_2_gram11_left : Option (Grid 12) := box22604_2_gram11_leftRows.map Grid.ofRows
private theorem box22604_2_gram11_left_eq : splitChild? row22604Orientation.signs box22604_2_gram11_run32 0 0 2 3 (21861614619874) false = box22604_2_gram11_left := by decide +kernel

private def box22604_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_2_gram11_run32 0 0 2 3 (21861614619874) true).map Grid.toRows)
private def box22604_2_gram11_right : Option (Grid 12) := box22604_2_gram11_rightRows.map Grid.ofRows
private theorem box22604_2_gram11_right_eq : splitChild? row22604Orientation.signs box22604_2_gram11_run32 0 0 2 3 (21861614619874) true = box22604_2_gram11_right := by decide +kernel

private def box22604_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_2_gram11_left.bind (run row22604Orientation.signs 32 0x85bab5a9a8b6b974b983b683b573b453b382738287b1b271b375b175b5a9b974b532b432b132b983b3829830b2879863635287328532753281328032954173415431423187217321439095402130))).map Grid.toRows)
private def box22604_2_gram12_run0 : Option (Grid 12) := box22604_2_gram12_run0Rows.map Grid.ofRows
private theorem box22604_2_gram12_run0_eq : (box22604_2_gram11_left.bind (run row22604Orientation.signs 32 0x85bab5a9a8b6b974b983b683b573b453b382738287b1b271b375b175b5a9b974b532b432b132b983b3829830b2879863635287328532753281328032954173415431423187217321439095402130)) = box22604_2_gram12_run0 := by decide +kernel

private def box22604_2_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_2_gram12_run0.bind (run row22604Orientation.signs 7 0x85bab5a9a8b6b974b983b683b573))).map Grid.toRows)
private def box22604_2_gram12_run32 : Option (Grid 12) := box22604_2_gram12_run32Rows.map Grid.ofRows
private theorem box22604_2_gram12_run32_eq : (box22604_2_gram12_run0.bind (run row22604Orientation.signs 7 0x85bab5a9a8b6b974b983b683b573)) = box22604_2_gram12_run32 := by decide +kernel

private theorem box22604_2_gram12_run : box22604_2_gram11_left.bind (run row22604Orientation.signs 39 0x85bab5a9a8b6b974b983b683b573b453b382738287b1b271b375b175b5a9b974b532b432b132b983b3829830b2879863635287328532753281328032954173415431423187217321439095402130) = box22604_2_gram12_run32 :=
  run_from_eq row22604Orientation.signs 32 7 0x85bab5a9a8b6b974b983b683b573b453b382738287b1b271b375b175b5a9b974b532b432b132b983b3829830b2879863635287328532753281328032954173415431423187217321439095402130 box22604_2_gram12_run0_eq (box22604_2_gram12_run32_eq)

def box22604_2_gram12 : Tree 12 := .close 39 0x85bab5a9a8b6b974b983b683b573b453b382738287b1b271b375b175b5a9b974b532b432b132b983b3829830b2879863635287328532753281328032954173415431423187217321439095402130
private theorem box22604_2_gram12_checked : box22604_2_gram12.checkToFrom row22604Orientation.signs (fun _ => false) box22604_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box22604_2_gram12_run (by decide +kernel)

private def box22604_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_2_gram11_right.bind (run row22604Orientation.signs 32 0x98539531532198a0a890a980986085bab5a9a098a876a795a095b974b983b57398632153b38263529832b5327532b432803282619741953192314231872176216521732153215021439065402130))).map Grid.toRows)
private def box22604_2_gram13_run0 : Option (Grid 12) := box22604_2_gram13_run0Rows.map Grid.ofRows
private theorem box22604_2_gram13_run0_eq : (box22604_2_gram11_right.bind (run row22604Orientation.signs 32 0x98539531532198a0a890a980986085bab5a9a098a876a795a095b974b983b57398632153b38263529832b5327532b432803282619741953192314231872176216521732153215021439065402130)) = box22604_2_gram13_run0 := by decide +kernel

private def box22604_2_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_2_gram13_run0.bind (run row22604Orientation.signs 7 0x98539531532198a0a890a9809860))).map Grid.toRows)
private def box22604_2_gram13_run32 : Option (Grid 12) := box22604_2_gram13_run32Rows.map Grid.ofRows
private theorem box22604_2_gram13_run32_eq : (box22604_2_gram13_run0.bind (run row22604Orientation.signs 7 0x98539531532198a0a890a9809860)) = box22604_2_gram13_run32 := by decide +kernel

private theorem box22604_2_gram13_run : box22604_2_gram11_right.bind (run row22604Orientation.signs 39 0x98539531532198a0a890a980986085bab5a9a098a876a795a095b974b983b57398632153b38263529832b5327532b432803282619741953192314231872176216521732153215021439065402130) = box22604_2_gram13_run32 :=
  run_from_eq row22604Orientation.signs 32 7 0x98539531532198a0a890a980986085bab5a9a098a876a795a095b974b983b57398632153b38263529832b5327532b432803282619741953192314231872176216521732153215021439065402130 box22604_2_gram13_run0_eq (box22604_2_gram13_run32_eq)

def box22604_2_gram13 : Tree 12 := .close 39 0x98539531532198a0a890a980986085bab5a9a098a876a795a095b974b983b57398632153b38263529832b5327532b432803282619741953192314231872176216521732153215021439065402130
private theorem box22604_2_gram13_checked : box22604_2_gram13.checkToFrom row22604Orientation.signs (fun _ => false) box22604_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box22604_2_gram13_run (by decide +kernel)

def box22604_2_gram11 : Tree 12 := .split 42 0xb28771942153b3829741954173415341403187214390b287719421538132547197415341403187214390719461749764215381325471974153414031649043907194976461932153534140316490639043909130 2 3 (21861614619874) box22604_2_gram12 box22604_2_gram13
private theorem box22604_2_gram11_checked : box22604_2_gram11.checkToFrom row22604Orientation.signs (fun _ => false) box22604_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box22604_2_gram11_run box22604_2_gram11_left_eq box22604_2_gram11_right_eq box22604_2_gram12_checked box22604_2_gram13_checked

private def box22604_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_2_gram10_right.bind (run row22604Orientation.signs 32 0xb2877395719497534253b382873243519741954153415431403187214390b2877395719497532153873254714351974195415341543140318721439073957194975354714351974195415341543140314390739571949753215354714351974195415341543140314390739571949753547143519741954153415431403143907395403143907194986397535471435197419541534154314031439073957194547143519741954195314031439071945471435197417194976473415341543140316490639043909130))).map Grid.toRows)
private def box22604_2_gram14_run0 : Option (Grid 12) := box22604_2_gram14_run0Rows.map Grid.ofRows
private theorem box22604_2_gram14_run0_eq : (box22604_2_gram10_right.bind (run row22604Orientation.signs 32 0xb2877395719497534253b382873243519741954153415431403187214390b2877395719497532153873254714351974195415341543140318721439073957194975354714351974195415341543140314390739571949753215354714351974195415341543140314390739571949753547143519741954153415431403143907395403143907194986397535471435197419541534154314031439073957194547143519741954195314031439071945471435197417194976473415341543140316490639043909130)) = box22604_2_gram14_run0 := by decide +kernel

private def box22604_2_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_2_gram14_run0.bind (run row22604Orientation.signs 32 0xb2877395719497534253b382873243519741954153415431403187214390b28773957194975321538732547143519741954153415431403187214390739571949753547143519741954153415431403143907395719497532153547143519741954153415431403143907395719497535471435197419541534154314031439073954031439071949863))).map Grid.toRows)
private def box22604_2_gram14_run32 : Option (Grid 12) := box22604_2_gram14_run32Rows.map Grid.ofRows
private theorem box22604_2_gram14_run32_eq : (box22604_2_gram14_run0.bind (run row22604Orientation.signs 32 0xb2877395719497534253b382873243519741954153415431403187214390b28773957194975321538732547143519741954153415431403187214390739571949753547143519741954153415431403143907395719497532153547143519741954153415431403143907395719497535471435197419541534154314031439073954031439071949863)) = box22604_2_gram14_run32 := by decide +kernel

private def box22604_2_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_2_gram14_run32.bind (run row22604Orientation.signs 32 0xb2877395719497534253b382873243519741954153415431403187214390b287739571949753215387325471435197419541534154314031872143907395719497535471435197419541))).map Grid.toRows)
private def box22604_2_gram14_run64 : Option (Grid 12) := box22604_2_gram14_run64Rows.map Grid.ofRows
private theorem box22604_2_gram14_run64_eq : (box22604_2_gram14_run32.bind (run row22604Orientation.signs 32 0xb2877395719497534253b382873243519741954153415431403187214390b287739571949753215387325471435197419541534154314031872143907395719497535471435197419541)) = box22604_2_gram14_run64 := by decide +kernel

private def box22604_2_gram14_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_2_gram14_run64.bind (run row22604Orientation.signs 5 0xb2877395719497534253))).map Grid.toRows)
private def box22604_2_gram14_run96 : Option (Grid 12) := box22604_2_gram14_run96Rows.map Grid.ofRows
private theorem box22604_2_gram14_run96_eq : (box22604_2_gram14_run64.bind (run row22604Orientation.signs 5 0xb2877395719497534253)) = box22604_2_gram14_run96 := by decide +kernel

private theorem box22604_2_gram14_run : box22604_2_gram10_right.bind (run row22604Orientation.signs 101 0xb2877395719497534253b382873243519741954153415431403187214390b2877395719497532153873254714351974195415341543140318721439073957194975354714351974195415341543140314390739571949753215354714351974195415341543140314390739571949753547143519741954153415431403143907395403143907194986397535471435197419541534154314031439073957194547143519741954195314031439071945471435197417194976473415341543140316490639043909130) = box22604_2_gram14_run96 :=
  run_from_eq row22604Orientation.signs 32 69 0xb2877395719497534253b382873243519741954153415431403187214390b2877395719497532153873254714351974195415341543140318721439073957194975354714351974195415341543140314390739571949753215354714351974195415341543140314390739571949753547143519741954153415431403143907395403143907194986397535471435197419541534154314031439073957194547143519741954195314031439071945471435197417194976473415341543140316490639043909130 box22604_2_gram14_run0_eq (run_from_eq row22604Orientation.signs 32 37 0xb2877395719497534253b382873243519741954153415431403187214390b28773957194975321538732547143519741954153415431403187214390739571949753547143519741954153415431403143907395719497532153547143519741954153415431403143907395719497535471435197419541534154314031439073954031439071949863 box22604_2_gram14_run32_eq (run_from_eq row22604Orientation.signs 32 5 0xb2877395719497534253b382873243519741954153415431403187214390b287739571949753215387325471435197419541534154314031872143907395719497535471435197419541 box22604_2_gram14_run64_eq (box22604_2_gram14_run96_eq)))

private def box22604_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_2_gram14_run96 0 0 2 3 (21861614619874) false).map Grid.toRows)
private def box22604_2_gram14_left : Option (Grid 12) := box22604_2_gram14_leftRows.map Grid.ofRows
private theorem box22604_2_gram14_left_eq : splitChild? row22604Orientation.signs box22604_2_gram14_run96 0 0 2 3 (21861614619874) false = box22604_2_gram14_left := by decide +kernel

private def box22604_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_2_gram14_run96 0 0 2 3 (21861614619874) true).map Grid.toRows)
private def box22604_2_gram14_right : Option (Grid 12) := box22604_2_gram14_rightRows.map Grid.ofRows
private theorem box22604_2_gram14_right_eq : splitChild? row22604Orientation.signs box22604_2_gram14_run96 0 0 2 3 (21861614619874) true = box22604_2_gram14_right := by decide +kernel

private def box22604_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_2_gram14_left.bind (run row22604Orientation.signs 32 0xa397a986a386a7b597b573b598a5a895a795a395b385b573b9539853b382a352b3427532b43297419541734153415431439085bab5a9a896a2967194b974b983b27397534253b382a36263529832b53285327532b432547197419541534154319231423140317321439092302130))).map Grid.toRows)
private def box22604_2_gram15_run0 : Option (Grid 12) := box22604_2_gram15_run0Rows.map Grid.ofRows
private theorem box22604_2_gram15_run0_eq : (box22604_2_gram14_left.bind (run row22604Orientation.signs 32 0xa397a986a386a7b597b573b598a5a895a795a395b385b573b9539853b382a352b3427532b43297419541734153415431439085bab5a9a896a2967194b974b983b27397534253b382a36263529832b53285327532b432547197419541534154319231423140317321439092302130)) = box22604_2_gram15_run0 := by decide +kernel

private def box22604_2_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_2_gram15_run0.bind (run row22604Orientation.signs 23 0xa397a986a386a7b597b573b598a5a895a795a395b385b573b9539853b382a352b3427532b4329741954173415341))).map Grid.toRows)
private def box22604_2_gram15_run32 : Option (Grid 12) := box22604_2_gram15_run32Rows.map Grid.ofRows
private theorem box22604_2_gram15_run32_eq : (box22604_2_gram15_run0.bind (run row22604Orientation.signs 23 0xa397a986a386a7b597b573b598a5a895a795a395b385b573b9539853b382a352b3427532b4329741954173415341)) = box22604_2_gram15_run32 := by decide +kernel

private theorem box22604_2_gram15_run : box22604_2_gram14_left.bind (run row22604Orientation.signs 55 0xa397a986a386a7b597b573b598a5a895a795a395b385b573b9539853b382a352b3427532b43297419541734153415431439085bab5a9a896a2967194b974b983b27397534253b382a36263529832b53285327532b432547197419541534154319231423140317321439092302130) = box22604_2_gram15_run32 :=
  run_from_eq row22604Orientation.signs 32 23 0xa397a986a386a7b597b573b598a5a895a795a395b385b573b9539853b382a352b3427532b43297419541734153415431439085bab5a9a896a2967194b974b983b27397534253b382a36263529832b53285327532b432547197419541534154319231423140317321439092302130 box22604_2_gram15_run0_eq (box22604_2_gram15_run32_eq)

def box22604_2_gram15 : Tree 12 := .close 55 0xa397a986a386a7b597b573b598a5a895a795a395b385b573b9539853b382a352b3427532b43297419541734153415431439085bab5a9a896a2967194b974b983b27397534253b382a36263529832b53285327532b432547197419541534154319231423140317321439092302130
private theorem box22604_2_gram15_checked : box22604_2_gram15.checkToFrom row22604Orientation.signs (fun _ => false) box22604_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box22604_2_gram15_run (by decide +kernel)

private def box22604_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_2_gram14_right.bind (run row22604Orientation.signs 32 0xb753b382b3527532b27173215321b120b5a9b0a98296a0957194b974b983b273986397532153b382b18263529832b5327532b432b1328132b0329531923173215321502165402130))).map Grid.toRows)
private def box22604_2_gram16_run0 : Option (Grid 12) := box22604_2_gram16_run0Rows.map Grid.ofRows
private theorem box22604_2_gram16_run0_eq : (box22604_2_gram14_right.bind (run row22604Orientation.signs 32 0xb753b382b3527532b27173215321b120b5a9b0a98296a0957194b974b983b273986397532153b382b18263529832b5327532b432b1328132b0329531923173215321502165402130)) = box22604_2_gram16_run0 := by decide +kernel

private def box22604_2_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_2_gram16_run0.bind (run row22604Orientation.signs 4 0xb753b382b3527532))).map Grid.toRows)
private def box22604_2_gram16_run32 : Option (Grid 12) := box22604_2_gram16_run32Rows.map Grid.ofRows
private theorem box22604_2_gram16_run32_eq : (box22604_2_gram16_run0.bind (run row22604Orientation.signs 4 0xb753b382b3527532)) = box22604_2_gram16_run32 := by decide +kernel

private theorem box22604_2_gram16_run : box22604_2_gram14_right.bind (run row22604Orientation.signs 36 0xb753b382b3527532b27173215321b120b5a9b0a98296a0957194b974b983b273986397532153b382b18263529832b5327532b432b1328132b0329531923173215321502165402130) = box22604_2_gram16_run32 :=
  run_from_eq row22604Orientation.signs 32 4 0xb753b382b3527532b27173215321b120b5a9b0a98296a0957194b974b983b273986397532153b382b18263529832b5327532b432b1328132b0329531923173215321502165402130 box22604_2_gram16_run0_eq (box22604_2_gram16_run32_eq)

def box22604_2_gram16 : Tree 12 := .close 36 0xb753b382b3527532b27173215321b120b5a9b0a98296a0957194b974b983b273986397532153b382b18263529832b5327532b432b1328132b0329531923173215321502165402130
private theorem box22604_2_gram16_checked : box22604_2_gram16.checkToFrom row22604Orientation.signs (fun _ => false) box22604_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box22604_2_gram16_run (by decide +kernel)

def box22604_2_gram14 : Tree 12 := .split 101 0xb2877395719497534253b382873243519741954153415431403187214390b2877395719497532153873254714351974195415341543140318721439073957194975354714351974195415341543140314390739571949753215354714351974195415341543140314390739571949753547143519741954153415431403143907395403143907194986397535471435197419541534154314031439073957194547143519741954195314031439071945471435197417194976473415341543140316490639043909130 2 3 (21861614619874) box22604_2_gram15 box22604_2_gram16
private theorem box22604_2_gram14_checked : box22604_2_gram14.checkToFrom row22604Orientation.signs (fun _ => false) box22604_2_gram10_right = true :=
  Tree.checkToFrom_split_eq box22604_2_gram14_run box22604_2_gram14_left_eq box22604_2_gram14_right_eq box22604_2_gram15_checked box22604_2_gram16_checked

def box22604_2_gram10 : Tree 12 := .split 5 0x63526540547150212130 0 9 (51785302362896) box22604_2_gram11 box22604_2_gram14
private theorem box22604_2_gram10_checked : box22604_2_gram10.checkToFrom row22604Orientation.signs (fun _ => false) box22604_2_gram9_left = true :=
  Tree.checkToFrom_split_eq box22604_2_gram10_run box22604_2_gram10_left_eq box22604_2_gram10_right_eq box22604_2_gram11_checked box22604_2_gram14_checked

private def box22604_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_2_gram9_right.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_2_gram17_run0 : Option (Grid 12) := box22604_2_gram17_run0Rows.map Grid.ofRows
private theorem box22604_2_gram17_run0_eq : (box22604_2_gram9_right.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_2_gram17_run0 := by decide +kernel

private theorem box22604_2_gram17_run : box22604_2_gram9_right.bind (run row22604Orientation.signs 2 0x50212130) = box22604_2_gram17_run0 :=
  box22604_2_gram17_run0_eq

def box22604_2_gram17 : Tree 12 := .close 2 0x50212130
private theorem box22604_2_gram17_checked : box22604_2_gram17.checkToFrom row22604Orientation.signs (fun _ => false) box22604_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box22604_2_gram17_run (by decide +kernel)

def box22604_2_gram9 : Tree 12 := .split 3 0x439191309140 2 3 (27969699315862) box22604_2_gram10 box22604_2_gram17
private theorem box22604_2_gram9_checked : box22604_2_gram9.checkToFrom row22604Orientation.signs (fun _ => false) box22604_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box22604_2_gram9_run box22604_2_gram9_left_eq box22604_2_gram9_right_eq box22604_2_gram10_checked box22604_2_gram17_checked

def box22604_2_gram1 : Tree 12 := .split 0 0x0 0 9 (39774711549893) box22604_2_gram2 box22604_2_gram9
private theorem box22604_2_gram1_checked : box22604_2_gram1.checkToFrom row22604Orientation.signs (fun _ => false) box22604_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box22604_2_gram1_run box22604_2_gram1_left_eq box22604_2_gram1_right_eq box22604_2_gram2_checked box22604_2_gram9_checked

private def box22604_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_2_gram0_right.bind (run row22604Orientation.signs 1 0x3120))).map Grid.toRows)
private def box22604_2_gram18_run0 : Option (Grid 12) := box22604_2_gram18_run0Rows.map Grid.ofRows
private theorem box22604_2_gram18_run0_eq : (box22604_2_gram0_right.bind (run row22604Orientation.signs 1 0x3120)) = box22604_2_gram18_run0 := by decide +kernel

private theorem box22604_2_gram18_run : box22604_2_gram0_right.bind (run row22604Orientation.signs 1 0x3120) = box22604_2_gram18_run0 :=
  box22604_2_gram18_run0_eq

def box22604_2_gram18 : Tree 12 := .close 1 0x3120
private theorem box22604_2_gram18_checked : box22604_2_gram18.checkToFrom row22604Orientation.signs (fun _ => false) box22604_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box22604_2_gram18_run (by decide +kernel)

def box22604_2_gram0 : Tree 12 := .split 13 0x2153a052502121303210a496b175715421537351853164903280 2 3 (40185868707838) box22604_2_gram1 box22604_2_gram18
private theorem box22604_2_gram0_checked : box22604_2_gram0.checkToFrom row22604Orientation.signs (fun _ => false) box22604_2_start = true :=
  Tree.checkToFrom_split_eq box22604_2_gram0_run box22604_2_gram0_left_eq box22604_2_gram0_right_eq box22604_2_gram1_checked box22604_2_gram18_checked

def box22604_2 : CoherenceTree 12 := .box box22604_2_gram0

theorem box22604_2_checked : box22604_2.withAngles row22604Pattern row22604Orientation.signs row22604Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22604Pattern) (s := row22604Orientation.signs) (cuts := row22604Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box22604_2_gram0)
    box22604_2_start_eq box22604_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
