module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17606 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17606_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17606Pattern row17606Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box17606_5_start : Option (Grid 12) := box17606_5_startRows.map Grid.ofRows
private theorem box17606_5_start_eq : (some (angleStart row17606Pattern row17606Cuts (205635062673177, 206004498580110))) = box17606_5_start := by decide +kernel

private theorem box17606_5_gram0_run : box17606_5_start.bind (run row17606Orientation.signs 0 0x0) = box17606_5_start :=
  run_from_zero row17606Orientation.signs 0 box17606_5_start

private def box17606_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_5_start 0 0 0 5 (114756288986714) false).map Grid.toRows)
private def box17606_5_gram0_left : Option (Grid 12) := box17606_5_gram0_leftRows.map Grid.ofRows
private theorem box17606_5_gram0_left_eq : splitChild? row17606Orientation.signs box17606_5_start 0 0 0 5 (114756288986714) false = box17606_5_gram0_left := by decide +kernel

private def box17606_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_5_start 0 0 0 5 (114756288986714) true).map Grid.toRows)
private def box17606_5_gram0_right : Option (Grid 12) := box17606_5_gram0_rightRows.map Grid.ofRows
private theorem box17606_5_gram0_right_eq : splitChild? row17606Orientation.signs box17606_5_start 0 0 0 5 (114756288986714) true = box17606_5_gram0_right := by decide +kernel

private theorem box17606_5_gram1_run : box17606_5_gram0_left.bind (run row17606Orientation.signs 0 0x0) = box17606_5_gram0_left :=
  run_from_zero row17606Orientation.signs 0 box17606_5_gram0_left

private def box17606_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_5_gram0_left 0 0 1 5 (114756288986714) false).map Grid.toRows)
private def box17606_5_gram1_left : Option (Grid 12) := box17606_5_gram1_leftRows.map Grid.ofRows
private theorem box17606_5_gram1_left_eq : splitChild? row17606Orientation.signs box17606_5_gram0_left 0 0 1 5 (114756288986714) false = box17606_5_gram1_left := by decide +kernel

private def box17606_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_5_gram0_left 0 0 1 5 (114756288986714) true).map Grid.toRows)
private def box17606_5_gram1_right : Option (Grid 12) := box17606_5_gram1_rightRows.map Grid.ofRows
private theorem box17606_5_gram1_right_eq : splitChild? row17606Orientation.signs box17606_5_gram0_left 0 0 1 5 (114756288986714) true = box17606_5_gram1_right := by decide +kernel

private theorem box17606_5_gram2_run : box17606_5_gram1_left.bind (run row17606Orientation.signs 0 0x0) = box17606_5_gram1_left :=
  run_from_zero row17606Orientation.signs 0 box17606_5_gram1_left

private def box17606_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_5_gram1_left 0 0 0 5 (69132184190016) false).map Grid.toRows)
private def box17606_5_gram2_left : Option (Grid 12) := box17606_5_gram2_leftRows.map Grid.ofRows
private theorem box17606_5_gram2_left_eq : splitChild? row17606Orientation.signs box17606_5_gram1_left 0 0 0 5 (69132184190016) false = box17606_5_gram2_left := by decide +kernel

private def box17606_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_5_gram1_left 0 0 0 5 (69132184190016) true).map Grid.toRows)
private def box17606_5_gram2_right : Option (Grid 12) := box17606_5_gram2_rightRows.map Grid.ofRows
private theorem box17606_5_gram2_right_eq : splitChild? row17606Orientation.signs box17606_5_gram1_left 0 0 0 5 (69132184190016) true = box17606_5_gram2_right := by decide +kernel

private def box17606_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_5_gram2_left.bind (run row17606Orientation.signs 7 0x509797a570527590975097a59560))).map Grid.toRows)
private def box17606_5_gram3_run0 : Option (Grid 12) := box17606_5_gram3_run0Rows.map Grid.ofRows
private theorem box17606_5_gram3_run0_eq : (box17606_5_gram2_left.bind (run row17606Orientation.signs 7 0x509797a570527590975097a59560)) = box17606_5_gram3_run0 := by decide +kernel

private theorem box17606_5_gram3_run : box17606_5_gram2_left.bind (run row17606Orientation.signs 7 0x509797a570527590975097a59560) = box17606_5_gram3_run0 :=
  box17606_5_gram3_run0_eq

def box17606_5_gram3 : Tree 12 := .close 7 0x509797a570527590975097a59560
private theorem box17606_5_gram3_checked : box17606_5_gram3.checkToFrom row17606Orientation.signs (fun _ => false) box17606_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box17606_5_gram3_run (by decide +kernel)

private def box17606_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_5_gram2_right.bind (run row17606Orientation.signs 20 0x71b57195b781715071307320509797a57095519375909750915097a5539095609562926060525310))).map Grid.toRows)
private def box17606_5_gram4_run0 : Option (Grid 12) := box17606_5_gram4_run0Rows.map Grid.ofRows
private theorem box17606_5_gram4_run0_eq : (box17606_5_gram2_right.bind (run row17606Orientation.signs 20 0x71b57195b781715071307320509797a57095519375909750915097a5539095609562926060525310)) = box17606_5_gram4_run0 := by decide +kernel

private theorem box17606_5_gram4_run : box17606_5_gram2_right.bind (run row17606Orientation.signs 20 0x71b57195b781715071307320509797a57095519375909750915097a5539095609562926060525310) = box17606_5_gram4_run0 :=
  box17606_5_gram4_run0_eq

def box17606_5_gram4 : Tree 12 := .close 20 0x71b57195b781715071307320509797a57095519375909750915097a5539095609562926060525310
private theorem box17606_5_gram4_checked : box17606_5_gram4.checkToFrom row17606Orientation.signs (fun _ => false) box17606_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box17606_5_gram4_run (by decide +kernel)

def box17606_5_gram2 : Tree 12 := .split 0 0x0 0 5 (69132184190016) box17606_5_gram3 box17606_5_gram4
private theorem box17606_5_gram2_checked : box17606_5_gram2.checkToFrom row17606Orientation.signs (fun _ => false) box17606_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box17606_5_gram2_run box17606_5_gram2_left_eq box17606_5_gram2_right_eq box17606_5_gram3_checked box17606_5_gram4_checked

private def box17606_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_5_gram1_right.bind (run row17606Orientation.signs 32 0xb054b08380b14051b32150212150213032105021215021305120321050212150213051203210b054b083803282b14051b3215021215021303210b154502121502130512032105021213051203210213032102150))).map Grid.toRows)
private def box17606_5_gram5_run0 : Option (Grid 12) := box17606_5_gram5_run0Rows.map Grid.ofRows
private theorem box17606_5_gram5_run0_eq : (box17606_5_gram1_right.bind (run row17606Orientation.signs 32 0xb054b08380b14051b32150212150213032105021215021305120321050212150213051203210b054b083803282b14051b3215021215021303210b154502121502130512032105021213051203210213032102150)) = box17606_5_gram5_run0 := by decide +kernel

private def box17606_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_5_gram5_run0.bind (run row17606Orientation.signs 10 0xb054b08380b14051b32150212150213032105021))).map Grid.toRows)
private def box17606_5_gram5_run32 : Option (Grid 12) := box17606_5_gram5_run32Rows.map Grid.ofRows
private theorem box17606_5_gram5_run32_eq : (box17606_5_gram5_run0.bind (run row17606Orientation.signs 10 0xb054b08380b14051b32150212150213032105021)) = box17606_5_gram5_run32 := by decide +kernel

private theorem box17606_5_gram5_run : box17606_5_gram1_right.bind (run row17606Orientation.signs 42 0xb054b08380b14051b32150212150213032105021215021305120321050212150213051203210b054b083803282b14051b3215021215021303210b154502121502130512032105021213051203210213032102150) = box17606_5_gram5_run32 :=
  run_from_eq row17606Orientation.signs 32 10 0xb054b08380b14051b32150212150213032105021215021305120321050212150213051203210b054b083803282b14051b3215021215021303210b154502121502130512032105021213051203210213032102150 box17606_5_gram5_run0_eq (box17606_5_gram5_run32_eq)

private def box17606_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_5_gram5_run32 0 0 0 5 (77608625969480) false).map Grid.toRows)
private def box17606_5_gram5_left : Option (Grid 12) := box17606_5_gram5_leftRows.map Grid.ofRows
private theorem box17606_5_gram5_left_eq : splitChild? row17606Orientation.signs box17606_5_gram5_run32 0 0 0 5 (77608625969480) false = box17606_5_gram5_left := by decide +kernel

private def box17606_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_5_gram5_run32 0 0 0 5 (77608625969480) true).map Grid.toRows)
private def box17606_5_gram5_right : Option (Grid 12) := box17606_5_gram5_rightRows.map Grid.ofRows
private theorem box17606_5_gram5_right_eq : splitChild? row17606Orientation.signs box17606_5_gram5_run32 0 0 0 5 (77608625969480) true = box17606_5_gram5_right := by decide +kernel

private def box17606_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_5_gram5_left.bind (run row17606Orientation.signs 3 0xb541b1505120))).map Grid.toRows)
private def box17606_5_gram6_run0 : Option (Grid 12) := box17606_5_gram6_run0Rows.map Grid.ofRows
private theorem box17606_5_gram6_run0_eq : (box17606_5_gram5_left.bind (run row17606Orientation.signs 3 0xb541b1505120)) = box17606_5_gram6_run0 := by decide +kernel

private theorem box17606_5_gram6_run : box17606_5_gram5_left.bind (run row17606Orientation.signs 3 0xb541b1505120) = box17606_5_gram6_run0 :=
  box17606_5_gram6_run0_eq

def box17606_5_gram6 : Tree 12 := .close 3 0xb541b1505120
private theorem box17606_5_gram6_checked : box17606_5_gram6.checkToFrom row17606Orientation.signs (fun _ => false) box17606_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box17606_5_gram6_run (by decide +kernel)

private def box17606_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_5_gram5_right.bind (run row17606Orientation.signs 32 0x98b5b954985385b1b98185909460915053205120321094b5b154b9839853853282b180b1b32195602130532051203210b154b054b08360524051b32121502130512053103210))).map Grid.toRows)
private def box17606_5_gram7_run0 : Option (Grid 12) := box17606_5_gram7_run0Rows.map Grid.ofRows
private theorem box17606_5_gram7_run0_eq : (box17606_5_gram5_right.bind (run row17606Orientation.signs 32 0x98b5b954985385b1b98185909460915053205120321094b5b154b9839853853282b180b1b32195602130532051203210b154b054b08360524051b32121502130512053103210)) = box17606_5_gram7_run0 := by decide +kernel

private def box17606_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_5_gram7_run0.bind (run row17606Orientation.signs 3 0x98b5b9549853))).map Grid.toRows)
private def box17606_5_gram7_run32 : Option (Grid 12) := box17606_5_gram7_run32Rows.map Grid.ofRows
private theorem box17606_5_gram7_run32_eq : (box17606_5_gram7_run0.bind (run row17606Orientation.signs 3 0x98b5b9549853)) = box17606_5_gram7_run32 := by decide +kernel

private theorem box17606_5_gram7_run : box17606_5_gram5_right.bind (run row17606Orientation.signs 35 0x98b5b954985385b1b98185909460915053205120321094b5b154b9839853853282b180b1b32195602130532051203210b154b054b08360524051b32121502130512053103210) = box17606_5_gram7_run32 :=
  run_from_eq row17606Orientation.signs 32 3 0x98b5b954985385b1b98185909460915053205120321094b5b154b9839853853282b180b1b32195602130532051203210b154b054b08360524051b32121502130512053103210 box17606_5_gram7_run0_eq (box17606_5_gram7_run32_eq)

def box17606_5_gram7 : Tree 12 := .close 35 0x98b5b954985385b1b98185909460915053205120321094b5b154b9839853853282b180b1b32195602130532051203210b154b054b08360524051b32121502130512053103210
private theorem box17606_5_gram7_checked : box17606_5_gram7.checkToFrom row17606Orientation.signs (fun _ => false) box17606_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box17606_5_gram7_run (by decide +kernel)

def box17606_5_gram5 : Tree 12 := .split 42 0xb054b08380b14051b32150212150213032105021215021305120321050212150213051203210b054b083803282b14051b3215021215021303210b154502121502130512032105021213051203210213032102150 0 5 (77608625969480) box17606_5_gram6 box17606_5_gram7
private theorem box17606_5_gram5_checked : box17606_5_gram5.checkToFrom row17606Orientation.signs (fun _ => false) box17606_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box17606_5_gram5_run box17606_5_gram5_left_eq box17606_5_gram5_right_eq box17606_5_gram6_checked box17606_5_gram7_checked

def box17606_5_gram1 : Tree 12 := .split 0 0x0 1 5 (114756288986714) box17606_5_gram2 box17606_5_gram5
private theorem box17606_5_gram1_checked : box17606_5_gram1.checkToFrom row17606Orientation.signs (fun _ => false) box17606_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box17606_5_gram1_run box17606_5_gram1_left_eq box17606_5_gram1_right_eq box17606_5_gram2_checked box17606_5_gram5_checked

private theorem box17606_5_gram8_run : box17606_5_gram0_right.bind (run row17606Orientation.signs 0 0x0) = box17606_5_gram0_right :=
  run_from_zero row17606Orientation.signs 0 box17606_5_gram0_right

private def box17606_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_5_gram0_right 0 0 1 5 (114756288986714) false).map Grid.toRows)
private def box17606_5_gram8_left : Option (Grid 12) := box17606_5_gram8_leftRows.map Grid.ofRows
private theorem box17606_5_gram8_left_eq : splitChild? row17606Orientation.signs box17606_5_gram0_right 0 0 1 5 (114756288986714) false = box17606_5_gram8_left := by decide +kernel

private def box17606_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_5_gram0_right 0 0 1 5 (114756288986714) true).map Grid.toRows)
private def box17606_5_gram8_right : Option (Grid 12) := box17606_5_gram8_rightRows.map Grid.ofRows
private theorem box17606_5_gram8_right_eq : splitChild? row17606Orientation.signs box17606_5_gram0_right 0 0 1 5 (114756288986714) true = box17606_5_gram8_right := by decide +kernel

private def box17606_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_5_gram8_left.bind (run row17606Orientation.signs 6 0x504140314310403143104051))).map Grid.toRows)
private def box17606_5_gram9_run0 : Option (Grid 12) := box17606_5_gram9_run0Rows.map Grid.ofRows
private theorem box17606_5_gram9_run0_eq : (box17606_5_gram8_left.bind (run row17606Orientation.signs 6 0x504140314310403143104051)) = box17606_5_gram9_run0 := by decide +kernel

private theorem box17606_5_gram9_run : box17606_5_gram8_left.bind (run row17606Orientation.signs 6 0x504140314310403143104051) = box17606_5_gram9_run0 :=
  box17606_5_gram9_run0_eq

private def box17606_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_5_gram9_run0 0 0 1 5 (69132184190016) false).map Grid.toRows)
private def box17606_5_gram9_left : Option (Grid 12) := box17606_5_gram9_leftRows.map Grid.ofRows
private theorem box17606_5_gram9_left_eq : splitChild? row17606Orientation.signs box17606_5_gram9_run0 0 0 1 5 (69132184190016) false = box17606_5_gram9_left := by decide +kernel

private def box17606_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_5_gram9_run0 0 0 1 5 (69132184190016) true).map Grid.toRows)
private def box17606_5_gram9_right : Option (Grid 12) := box17606_5_gram9_rightRows.map Grid.ofRows
private theorem box17606_5_gram9_right_eq : splitChild? row17606Orientation.signs box17606_5_gram9_run0 0 0 1 5 (69132184190016) true = box17606_5_gram9_right := by decide +kernel

private def box17606_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_5_gram9_left.bind (run row17606Orientation.signs 7 0x9460645094304310605240515041))).map Grid.toRows)
private def box17606_5_gram10_run0 : Option (Grid 12) := box17606_5_gram10_run0Rows.map Grid.ofRows
private theorem box17606_5_gram10_run0_eq : (box17606_5_gram9_left.bind (run row17606Orientation.signs 7 0x9460645094304310605240515041)) = box17606_5_gram10_run0 := by decide +kernel

private theorem box17606_5_gram10_run : box17606_5_gram9_left.bind (run row17606Orientation.signs 7 0x9460645094304310605240515041) = box17606_5_gram10_run0 :=
  box17606_5_gram10_run0_eq

def box17606_5_gram10 : Tree 12 := .close 7 0x9460645094304310605240515041
private theorem box17606_5_gram10_checked : box17606_5_gram10.checkToFrom row17606Orientation.signs (fun _ => false) box17606_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box17606_5_gram10_run (by decide +kernel)

private def box17606_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_5_gram9_right.bind (run row17606Orientation.signs 31 0xa562a652a581a690a28781a5a875605285b182b1a581a851a04150414031431081a5a185a87585b14031852121504310b15482b140515041403121504310))).map Grid.toRows)
private def box17606_5_gram11_run0 : Option (Grid 12) := box17606_5_gram11_run0Rows.map Grid.ofRows
private theorem box17606_5_gram11_run0_eq : (box17606_5_gram9_right.bind (run row17606Orientation.signs 31 0xa562a652a581a690a28781a5a875605285b182b1a581a851a04150414031431081a5a185a87585b14031852121504310b15482b140515041403121504310)) = box17606_5_gram11_run0 := by decide +kernel

private theorem box17606_5_gram11_run : box17606_5_gram9_right.bind (run row17606Orientation.signs 31 0xa562a652a581a690a28781a5a875605285b182b1a581a851a04150414031431081a5a185a87585b14031852121504310b15482b140515041403121504310) = box17606_5_gram11_run0 :=
  box17606_5_gram11_run0_eq

def box17606_5_gram11 : Tree 12 := .close 31 0xa562a652a581a690a28781a5a875605285b182b1a581a851a04150414031431081a5a185a87585b14031852121504310b15482b140515041403121504310
private theorem box17606_5_gram11_checked : box17606_5_gram11.checkToFrom row17606Orientation.signs (fun _ => false) box17606_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box17606_5_gram11_run (by decide +kernel)

def box17606_5_gram9 : Tree 12 := .split 6 0x504140314310403143104051 1 5 (69132184190016) box17606_5_gram10 box17606_5_gram11
private theorem box17606_5_gram9_checked : box17606_5_gram9.checkToFrom row17606Orientation.signs (fun _ => false) box17606_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box17606_5_gram9_run box17606_5_gram9_left_eq box17606_5_gram9_right_eq box17606_5_gram10_checked box17606_5_gram11_checked

private theorem box17606_5_gram12_run : box17606_5_gram8_right.bind (run row17606Orientation.signs 0 0x0) = box17606_5_gram8_right :=
  run_from_zero row17606Orientation.signs 0 box17606_5_gram8_right

private def box17606_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_5_gram8_right 0 0 0 5 (160380393783412) false).map Grid.toRows)
private def box17606_5_gram12_left : Option (Grid 12) := box17606_5_gram12_leftRows.map Grid.ofRows
private theorem box17606_5_gram12_left_eq : splitChild? row17606Orientation.signs box17606_5_gram8_right 0 0 0 5 (160380393783412) false = box17606_5_gram12_left := by decide +kernel

private def box17606_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_5_gram8_right 0 0 0 5 (160380393783412) true).map Grid.toRows)
private def box17606_5_gram12_right : Option (Grid 12) := box17606_5_gram12_rightRows.map Grid.ofRows
private theorem box17606_5_gram12_right_eq : splitChild? row17606Orientation.signs box17606_5_gram8_right 0 0 0 5 (160380393783412) true = box17606_5_gram12_right := by decide +kernel

private def box17606_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_5_gram12_left.bind (run row17606Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17606_5_gram13_run0 : Option (Grid 12) := box17606_5_gram13_run0Rows.map Grid.ofRows
private theorem box17606_5_gram13_run0_eq : (box17606_5_gram12_left.bind (run row17606Orientation.signs 1 0x6052)) = box17606_5_gram13_run0 := by decide +kernel

private theorem box17606_5_gram13_run : box17606_5_gram12_left.bind (run row17606Orientation.signs 1 0x6052) = box17606_5_gram13_run0 :=
  box17606_5_gram13_run0_eq

private def box17606_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_5_gram13_run0 0 0 1 5 (160380393783412) false).map Grid.toRows)
private def box17606_5_gram13_left : Option (Grid 12) := box17606_5_gram13_leftRows.map Grid.ofRows
private theorem box17606_5_gram13_left_eq : splitChild? row17606Orientation.signs box17606_5_gram13_run0 0 0 1 5 (160380393783412) false = box17606_5_gram13_left := by decide +kernel

private def box17606_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_5_gram13_run0 0 0 1 5 (160380393783412) true).map Grid.toRows)
private def box17606_5_gram13_right : Option (Grid 12) := box17606_5_gram13_rightRows.map Grid.ofRows
private theorem box17606_5_gram13_right_eq : splitChild? row17606Orientation.signs box17606_5_gram13_run0 0 0 1 5 (160380393783412) true = box17606_5_gram13_right := by decide +kernel

private def box17606_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_5_gram13_left.bind (run row17606Orientation.signs 6 0x95a482b19460b15440512150))).map Grid.toRows)
private def box17606_5_gram14_run0 : Option (Grid 12) := box17606_5_gram14_run0Rows.map Grid.ofRows
private theorem box17606_5_gram14_run0_eq : (box17606_5_gram13_left.bind (run row17606Orientation.signs 6 0x95a482b19460b15440512150)) = box17606_5_gram14_run0 := by decide +kernel

private theorem box17606_5_gram14_run : box17606_5_gram13_left.bind (run row17606Orientation.signs 6 0x95a482b19460b15440512150) = box17606_5_gram14_run0 :=
  box17606_5_gram14_run0_eq

private def box17606_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_5_gram14_run0 0 0 0 5 (137568341385063) false).map Grid.toRows)
private def box17606_5_gram14_left : Option (Grid 12) := box17606_5_gram14_leftRows.map Grid.ofRows
private theorem box17606_5_gram14_left_eq : splitChild? row17606Orientation.signs box17606_5_gram14_run0 0 0 0 5 (137568341385063) false = box17606_5_gram14_left := by decide +kernel

private def box17606_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_5_gram14_run0 0 0 0 5 (137568341385063) true).map Grid.toRows)
private def box17606_5_gram14_right : Option (Grid 12) := box17606_5_gram14_rightRows.map Grid.ofRows
private theorem box17606_5_gram14_right_eq : splitChild? row17606Orientation.signs box17606_5_gram14_run0 0 0 0 5 (137568341385063) true = box17606_5_gram14_right := by decide +kernel

private def box17606_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_5_gram14_left.bind (run row17606Orientation.signs 24 0x328773a5a395a54382b15321432195604250213053203210328773a5a395829598538572605282b14051956021505310))).map Grid.toRows)
private def box17606_5_gram15_run0 : Option (Grid 12) := box17606_5_gram15_run0Rows.map Grid.ofRows
private theorem box17606_5_gram15_run0_eq : (box17606_5_gram14_left.bind (run row17606Orientation.signs 24 0x328773a5a395a54382b15321432195604250213053203210328773a5a395829598538572605282b14051956021505310)) = box17606_5_gram15_run0 := by decide +kernel

private theorem box17606_5_gram15_run : box17606_5_gram14_left.bind (run row17606Orientation.signs 24 0x328773a5a395a54382b15321432195604250213053203210328773a5a395829598538572605282b14051956021505310) = box17606_5_gram15_run0 :=
  box17606_5_gram15_run0_eq

def box17606_5_gram15 : Tree 12 := .close 24 0x328773a5a395a54382b15321432195604250213053203210328773a5a395829598538572605282b14051956021505310
private theorem box17606_5_gram15_checked : box17606_5_gram15.checkToFrom row17606Orientation.signs (fun _ => false) box17606_5_gram14_left = true :=
  Tree.checkToFrom_close_eq box17606_5_gram15_run (by decide +kernel)

private def box17606_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_5_gram14_right.bind (run row17606Orientation.signs 16 0xa052a287a895a0959853a05395609562a04192606052405285b1852121505310))).map Grid.toRows)
private def box17606_5_gram16_run0 : Option (Grid 12) := box17606_5_gram16_run0Rows.map Grid.ofRows
private theorem box17606_5_gram16_run0_eq : (box17606_5_gram14_right.bind (run row17606Orientation.signs 16 0xa052a287a895a0959853a05395609562a04192606052405285b1852121505310)) = box17606_5_gram16_run0 := by decide +kernel

private theorem box17606_5_gram16_run : box17606_5_gram14_right.bind (run row17606Orientation.signs 16 0xa052a287a895a0959853a05395609562a04192606052405285b1852121505310) = box17606_5_gram16_run0 :=
  box17606_5_gram16_run0_eq

def box17606_5_gram16 : Tree 12 := .close 16 0xa052a287a895a0959853a05395609562a04192606052405285b1852121505310
private theorem box17606_5_gram16_checked : box17606_5_gram16.checkToFrom row17606Orientation.signs (fun _ => false) box17606_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box17606_5_gram16_run (by decide +kernel)

def box17606_5_gram14 : Tree 12 := .split 6 0x95a482b19460b15440512150 0 5 (137568341385063) box17606_5_gram15 box17606_5_gram16
private theorem box17606_5_gram14_checked : box17606_5_gram14.checkToFrom row17606Orientation.signs (fun _ => false) box17606_5_gram13_left = true :=
  Tree.checkToFrom_split_eq box17606_5_gram14_run box17606_5_gram14_left_eq box17606_5_gram14_right_eq box17606_5_gram15_checked box17606_5_gram16_checked

private def box17606_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_5_gram13_right.bind (run row17606Orientation.signs 32 0x73b8b795b3424321b96021b4b354b983b08342538072b642b342b042432121303210539621b4b3544253b94263429231432121303210539621b4425391436342432121303210709521544253432121305320321097a592652154425382b14321956021303210215442539543432194604250213043103210b1542154b054405121505310))).map Grid.toRows)
private def box17606_5_gram17_run0 : Option (Grid 12) := box17606_5_gram17_run0Rows.map Grid.ofRows
private theorem box17606_5_gram17_run0_eq : (box17606_5_gram13_right.bind (run row17606Orientation.signs 32 0x73b8b795b3424321b96021b4b354b983b08342538072b642b342b042432121303210539621b4b3544253b94263429231432121303210539621b4425391436342432121303210709521544253432121305320321097a592652154425382b14321956021303210215442539543432194604250213043103210b1542154b054405121505310)) = box17606_5_gram17_run0 := by decide +kernel

private def box17606_5_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_5_gram17_run0.bind (run row17606Orientation.signs 32 0x73b8b795b3424321b96021b4b354b983b08342538072b642b342b042432121303210539621b4b3544253b94263429231432121303210539621b442539143634243212130))).map Grid.toRows)
private def box17606_5_gram17_run32 : Option (Grid 12) := box17606_5_gram17_run32Rows.map Grid.ofRows
private theorem box17606_5_gram17_run32_eq : (box17606_5_gram17_run0.bind (run row17606Orientation.signs 32 0x73b8b795b3424321b96021b4b354b983b08342538072b642b342b042432121303210539621b4b3544253b94263429231432121303210539621b442539143634243212130)) = box17606_5_gram17_run32 := by decide +kernel

private def box17606_5_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_5_gram17_run32.bind (run row17606Orientation.signs 2 0x73b8b795))).map Grid.toRows)
private def box17606_5_gram17_run64 : Option (Grid 12) := box17606_5_gram17_run64Rows.map Grid.ofRows
private theorem box17606_5_gram17_run64_eq : (box17606_5_gram17_run32.bind (run row17606Orientation.signs 2 0x73b8b795)) = box17606_5_gram17_run64 := by decide +kernel

private theorem box17606_5_gram17_run : box17606_5_gram13_right.bind (run row17606Orientation.signs 66 0x73b8b795b3424321b96021b4b354b983b08342538072b642b342b042432121303210539621b4b3544253b94263429231432121303210539621b4425391436342432121303210709521544253432121305320321097a592652154425382b14321956021303210215442539543432194604250213043103210b1542154b054405121505310) = box17606_5_gram17_run64 :=
  run_from_eq row17606Orientation.signs 32 34 0x73b8b795b3424321b96021b4b354b983b08342538072b642b342b042432121303210539621b4b3544253b94263429231432121303210539621b4425391436342432121303210709521544253432121305320321097a592652154425382b14321956021303210215442539543432194604250213043103210b1542154b054405121505310 box17606_5_gram17_run0_eq (run_from_eq row17606Orientation.signs 32 2 0x73b8b795b3424321b96021b4b354b983b08342538072b642b342b042432121303210539621b4b3544253b94263429231432121303210539621b442539143634243212130 box17606_5_gram17_run32_eq (box17606_5_gram17_run64_eq))

private def box17606_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_5_gram17_run64 0 0 0 5 (137568341385063) false).map Grid.toRows)
private def box17606_5_gram17_left : Option (Grid 12) := box17606_5_gram17_leftRows.map Grid.ofRows
private theorem box17606_5_gram17_left_eq : splitChild? row17606Orientation.signs box17606_5_gram17_run64 0 0 0 5 (137568341385063) false = box17606_5_gram17_left := by decide +kernel

private def box17606_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_5_gram17_run64 0 0 0 5 (137568341385063) true).map Grid.toRows)
private def box17606_5_gram17_right : Option (Grid 12) := box17606_5_gram17_rightRows.map Grid.ofRows
private theorem box17606_5_gram17_right_eq : splitChild? row17606Orientation.signs box17606_5_gram17_run64 0 0 0 5 (137568341385063) true = box17606_5_gram17_right := by decide +kernel

private def box17606_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_5_gram17_left.bind (run row17606Orientation.signs 12 0x3210328773a5a395753282b1956021502130532053103210))).map Grid.toRows)
private def box17606_5_gram18_run0 : Option (Grid 12) := box17606_5_gram18_run0Rows.map Grid.ofRows
private theorem box17606_5_gram18_run0_eq : (box17606_5_gram17_left.bind (run row17606Orientation.signs 12 0x3210328773a5a395753282b1956021502130532053103210)) = box17606_5_gram18_run0 := by decide +kernel

private theorem box17606_5_gram18_run : box17606_5_gram17_left.bind (run row17606Orientation.signs 12 0x3210328773a5a395753282b1956021502130532053103210) = box17606_5_gram18_run0 :=
  box17606_5_gram18_run0_eq

def box17606_5_gram18 : Tree 12 := .close 12 0x3210328773a5a395753282b1956021502130532053103210
private theorem box17606_5_gram18_checked : box17606_5_gram18.checkToFrom row17606Orientation.signs (fun _ => false) box17606_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box17606_5_gram18_run (by decide +kernel)

private def box17606_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_5_gram17_right.bind (run row17606Orientation.signs 16 0x3120328773a5a395753282b1956073b85396b795905260526342753253103210))).map Grid.toRows)
private def box17606_5_gram19_run0 : Option (Grid 12) := box17606_5_gram19_run0Rows.map Grid.ofRows
private theorem box17606_5_gram19_run0_eq : (box17606_5_gram17_right.bind (run row17606Orientation.signs 16 0x3120328773a5a395753282b1956073b85396b795905260526342753253103210)) = box17606_5_gram19_run0 := by decide +kernel

private theorem box17606_5_gram19_run : box17606_5_gram17_right.bind (run row17606Orientation.signs 16 0x3120328773a5a395753282b1956073b85396b795905260526342753253103210) = box17606_5_gram19_run0 :=
  box17606_5_gram19_run0_eq

def box17606_5_gram19 : Tree 12 := .close 16 0x3120328773a5a395753282b1956073b85396b795905260526342753253103210
private theorem box17606_5_gram19_checked : box17606_5_gram19.checkToFrom row17606Orientation.signs (fun _ => false) box17606_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box17606_5_gram19_run (by decide +kernel)

def box17606_5_gram17 : Tree 12 := .split 66 0x73b8b795b3424321b96021b4b354b983b08342538072b642b342b042432121303210539621b4b3544253b94263429231432121303210539621b4425391436342432121303210709521544253432121305320321097a592652154425382b14321956021303210215442539543432194604250213043103210b1542154b054405121505310 0 5 (137568341385063) box17606_5_gram18 box17606_5_gram19
private theorem box17606_5_gram17_checked : box17606_5_gram17.checkToFrom row17606Orientation.signs (fun _ => false) box17606_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box17606_5_gram17_run box17606_5_gram17_left_eq box17606_5_gram17_right_eq box17606_5_gram18_checked box17606_5_gram19_checked

def box17606_5_gram13 : Tree 12 := .split 1 0x6052 1 5 (160380393783412) box17606_5_gram14 box17606_5_gram17
private theorem box17606_5_gram13_checked : box17606_5_gram13.checkToFrom row17606Orientation.signs (fun _ => false) box17606_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box17606_5_gram13_run box17606_5_gram13_left_eq box17606_5_gram13_right_eq box17606_5_gram14_checked box17606_5_gram17_checked

private def box17606_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_5_gram12_right.bind (run row17606Orientation.signs 19 0x4031425032404310405240314310403142504310405240314250431040314310321060524052))).map Grid.toRows)
private def box17606_5_gram20_run0 : Option (Grid 12) := box17606_5_gram20_run0Rows.map Grid.ofRows
private theorem box17606_5_gram20_run0_eq : (box17606_5_gram12_right.bind (run row17606Orientation.signs 19 0x4031425032404310405240314310403142504310405240314250431040314310321060524052)) = box17606_5_gram20_run0 := by decide +kernel

private theorem box17606_5_gram20_run : box17606_5_gram12_right.bind (run row17606Orientation.signs 19 0x4031425032404310405240314310403142504310405240314250431040314310321060524052) = box17606_5_gram20_run0 :=
  box17606_5_gram20_run0_eq

private def box17606_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_5_gram20_run0 0 0 1 5 (160380393783412) false).map Grid.toRows)
private def box17606_5_gram20_left : Option (Grid 12) := box17606_5_gram20_leftRows.map Grid.ofRows
private theorem box17606_5_gram20_left_eq : splitChild? row17606Orientation.signs box17606_5_gram20_run0 0 0 1 5 (160380393783412) false = box17606_5_gram20_left := by decide +kernel

private def box17606_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_5_gram20_run0 0 0 1 5 (160380393783412) true).map Grid.toRows)
private def box17606_5_gram20_right : Option (Grid 12) := box17606_5_gram20_rightRows.map Grid.ofRows
private theorem box17606_5_gram20_right_eq : splitChild? row17606Orientation.signs box17606_5_gram20_run0 0 0 1 5 (160380393783412) true = box17606_5_gram20_right := by decide +kernel

private def box17606_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_5_gram20_left.bind (run row17606Orientation.signs 27 0x425340524031324043104253405285b140313240431042534052853282b1403132404310b15442534052425140312150324053104310))).map Grid.toRows)
private def box17606_5_gram21_run0 : Option (Grid 12) := box17606_5_gram21_run0Rows.map Grid.ofRows
private theorem box17606_5_gram21_run0_eq : (box17606_5_gram20_left.bind (run row17606Orientation.signs 27 0x425340524031324043104253405285b140313240431042534052853282b1403132404310b15442534052425140312150324053104310)) = box17606_5_gram21_run0 := by decide +kernel

private theorem box17606_5_gram21_run : box17606_5_gram20_left.bind (run row17606Orientation.signs 27 0x425340524031324043104253405285b140313240431042534052853282b1403132404310b15442534052425140312150324053104310) = box17606_5_gram21_run0 :=
  box17606_5_gram21_run0_eq

private def box17606_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_5_gram21_run0 0 0 0 5 (183192446181761) false).map Grid.toRows)
private def box17606_5_gram21_left : Option (Grid 12) := box17606_5_gram21_leftRows.map Grid.ofRows
private theorem box17606_5_gram21_left_eq : splitChild? row17606Orientation.signs box17606_5_gram21_run0 0 0 0 5 (183192446181761) false = box17606_5_gram21_left := by decide +kernel

private def box17606_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_5_gram21_run0 0 0 0 5 (183192446181761) true).map Grid.toRows)
private def box17606_5_gram21_right : Option (Grid 12) := box17606_5_gram21_rightRows.map Grid.ofRows
private theorem box17606_5_gram21_right_eq : splitChild? row17606Orientation.signs box17606_5_gram21_run0 0 0 0 5 (183192446181761) true = box17606_5_gram21_right := by decide +kernel

private def box17606_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_5_gram21_left.bind (run row17606Orientation.signs 32 0x403143214021324043a921b882a7a385a87594a342a3a853a543a243a342753240314321946042603240a28773a5a895a39573859853825342534052753240314321956032407385425395436052405282b14031432194604250215032405310))).map Grid.toRows)
private def box17606_5_gram22_run0 : Option (Grid 12) := box17606_5_gram22_run0Rows.map Grid.ofRows
private theorem box17606_5_gram22_run0_eq : (box17606_5_gram21_left.bind (run row17606Orientation.signs 32 0x403143214021324043a921b882a7a385a87594a342a3a853a543a243a342753240314321946042603240a28773a5a895a39573859853825342534052753240314321956032407385425395436052405282b14031432194604250215032405310)) = box17606_5_gram22_run0 := by decide +kernel

private def box17606_5_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_5_gram22_run0.bind (run row17606Orientation.signs 16 0x403143214021324043a921b882a7a385a87594a342a3a853a543a243a3427532))).map Grid.toRows)
private def box17606_5_gram22_run32 : Option (Grid 12) := box17606_5_gram22_run32Rows.map Grid.ofRows
private theorem box17606_5_gram22_run32_eq : (box17606_5_gram22_run0.bind (run row17606Orientation.signs 16 0x403143214021324043a921b882a7a385a87594a342a3a853a543a243a3427532)) = box17606_5_gram22_run32 := by decide +kernel

private theorem box17606_5_gram22_run : box17606_5_gram21_left.bind (run row17606Orientation.signs 48 0x403143214021324043a921b882a7a385a87594a342a3a853a543a243a342753240314321946042603240a28773a5a895a39573859853825342534052753240314321956032407385425395436052405282b14031432194604250215032405310) = box17606_5_gram22_run32 :=
  run_from_eq row17606Orientation.signs 32 16 0x403143214021324043a921b882a7a385a87594a342a3a853a543a243a342753240314321946042603240a28773a5a895a39573859853825342534052753240314321956032407385425395436052405282b14031432194604250215032405310 box17606_5_gram22_run0_eq (box17606_5_gram22_run32_eq)

def box17606_5_gram22 : Tree 12 := .close 48 0x403143214021324043a921b882a7a385a87594a342a3a853a543a243a342753240314321946042603240a28773a5a895a39573859853825342534052753240314321956032407385425395436052405282b14031432194604250215032405310
private theorem box17606_5_gram22_checked : box17606_5_gram22.checkToFrom row17606Orientation.signs (fun _ => false) box17606_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box17606_5_gram22_run (by decide +kernel)

private def box17606_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_5_gram21_right.bind (run row17606Orientation.signs 32 0x9043946240629241904191b021b0b9609460426043109265b0549453954390434062b942b642b04260424031432121b09460426032406420b0544062605242505310))).map Grid.toRows)
private def box17606_5_gram23_run0 : Option (Grid 12) := box17606_5_gram23_run0Rows.map Grid.ofRows
private theorem box17606_5_gram23_run0_eq : (box17606_5_gram21_right.bind (run row17606Orientation.signs 32 0x9043946240629241904191b021b0b9609460426043109265b0549453954390434062b942b642b04260424031432121b09460426032406420b0544062605242505310)) = box17606_5_gram23_run0 := by decide +kernel

private def box17606_5_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_5_gram23_run0.bind (run row17606Orientation.signs 1 0x9043))).map Grid.toRows)
private def box17606_5_gram23_run32 : Option (Grid 12) := box17606_5_gram23_run32Rows.map Grid.ofRows
private theorem box17606_5_gram23_run32_eq : (box17606_5_gram23_run0.bind (run row17606Orientation.signs 1 0x9043)) = box17606_5_gram23_run32 := by decide +kernel

private theorem box17606_5_gram23_run : box17606_5_gram21_right.bind (run row17606Orientation.signs 33 0x9043946240629241904191b021b0b9609460426043109265b0549453954390434062b942b642b04260424031432121b09460426032406420b0544062605242505310) = box17606_5_gram23_run32 :=
  run_from_eq row17606Orientation.signs 32 1 0x9043946240629241904191b021b0b9609460426043109265b0549453954390434062b942b642b04260424031432121b09460426032406420b0544062605242505310 box17606_5_gram23_run0_eq (box17606_5_gram23_run32_eq)

def box17606_5_gram23 : Tree 12 := .close 33 0x9043946240629241904191b021b0b9609460426043109265b0549453954390434062b942b642b04260424031432121b09460426032406420b0544062605242505310
private theorem box17606_5_gram23_checked : box17606_5_gram23.checkToFrom row17606Orientation.signs (fun _ => false) box17606_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box17606_5_gram23_run (by decide +kernel)

def box17606_5_gram21 : Tree 12 := .split 27 0x425340524031324043104253405285b140313240431042534052853282b1403132404310b15442534052425140312150324053104310 0 5 (183192446181761) box17606_5_gram22 box17606_5_gram23
private theorem box17606_5_gram21_checked : box17606_5_gram21.checkToFrom row17606Orientation.signs (fun _ => false) box17606_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box17606_5_gram21_run box17606_5_gram21_left_eq box17606_5_gram21_right_eq box17606_5_gram22_checked box17606_5_gram23_checked

private def box17606_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_5_gram20_right.bind (run row17606Orientation.signs 32 0x431043a9a3757532403143219460321043a95396a3857385a87585b4634260427532846186909460213053103210539684b5738585b421b49853425395625062406261526342614260427532803286b182b1403184214321924021303210539684b57385926585b421b48693945382534253956240626152b64286426342753282b14031842143219240213053103210539684b57385926585b421b494538253425395625062406263426142604282b19231403184214321213053103210539684b5926585b421b48253425391437382956250626342604282b19231403184214321946021303210539684b5926585b421b482534253914395624062634282b19231403184214321946021303210539684b5926521b4825342539143956240626342853282b1923140314321213032105396926521b44253954391436342432194602130321053b821544253b32143212130612032105396b1542154425363403240213053104310))).map Grid.toRows)
private def box17606_5_gram24_run0 : Option (Grid 12) := box17606_5_gram24_run0Rows.map Grid.ofRows
private theorem box17606_5_gram24_run0_eq : (box17606_5_gram20_right.bind (run row17606Orientation.signs 32 0x431043a9a3757532403143219460321043a95396a3857385a87585b4634260427532846186909460213053103210539684b5738585b421b49853425395625062406261526342614260427532803286b182b1403184214321924021303210539684b57385926585b421b48693945382534253956240626152b64286426342753282b14031842143219240213053103210539684b57385926585b421b494538253425395625062406263426142604282b19231403184214321213053103210539684b5926585b421b48253425391437382956250626342604282b19231403184214321946021303210539684b5926585b421b482534253914395624062634282b19231403184214321946021303210539684b5926521b4825342539143956240626342853282b1923140314321213032105396926521b44253954391436342432194602130321053b821544253b32143212130612032105396b1542154425363403240213053104310)) = box17606_5_gram24_run0 := by decide +kernel

private def box17606_5_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_5_gram24_run0.bind (run row17606Orientation.signs 32 0x431043a9a3757532403143219460321043a95396a3857385a87585b4634260427532846186909460213053103210539684b5738585b421b49853425395625062406261526342614260427532803286b182b1403184214321924021303210539684b57385926585b421b48693945382534253956240626152b64286426342753282b14031842143219240213053103210539684b57385926585b421b494538253425395625062406263426142604282b19231403184214321213053103210539684b5926585b421b48253425391437382956250626342604282b19231403184214321946021303210539684b5926585b421b482534253914395624062634282b19231403184214321946021303210539684b5926521b4825342539143956240626342853282b19231))).map Grid.toRows)
private def box17606_5_gram24_run32 : Option (Grid 12) := box17606_5_gram24_run32Rows.map Grid.ofRows
private theorem box17606_5_gram24_run32_eq : (box17606_5_gram24_run0.bind (run row17606Orientation.signs 32 0x431043a9a3757532403143219460321043a95396a3857385a87585b4634260427532846186909460213053103210539684b5738585b421b49853425395625062406261526342614260427532803286b182b1403184214321924021303210539684b57385926585b421b48693945382534253956240626152b64286426342753282b14031842143219240213053103210539684b57385926585b421b494538253425395625062406263426142604282b19231403184214321213053103210539684b5926585b421b48253425391437382956250626342604282b19231403184214321946021303210539684b5926585b421b482534253914395624062634282b19231403184214321946021303210539684b5926521b4825342539143956240626342853282b19231)) = box17606_5_gram24_run32 := by decide +kernel

private def box17606_5_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_5_gram24_run32.bind (run row17606Orientation.signs 32 0x431043a9a3757532403143219460321043a95396a3857385a87585b4634260427532846186909460213053103210539684b5738585b421b49853425395625062406261526342614260427532803286b182b1403184214321924021303210539684b57385926585b421b48693945382534253956240626152b64286426342753282b14031842143219240213053103210539684b57385926585b421b494538253425395625062406263426142604282b19231403184214321213053103210539684b5926585b421b48253425391437382956250626342604282b19231403184214321946021303210))).map Grid.toRows)
private def box17606_5_gram24_run64 : Option (Grid 12) := box17606_5_gram24_run64Rows.map Grid.ofRows
private theorem box17606_5_gram24_run64_eq : (box17606_5_gram24_run32.bind (run row17606Orientation.signs 32 0x431043a9a3757532403143219460321043a95396a3857385a87585b4634260427532846186909460213053103210539684b5738585b421b49853425395625062406261526342614260427532803286b182b1403184214321924021303210539684b57385926585b421b48693945382534253956240626152b64286426342753282b14031842143219240213053103210539684b57385926585b421b494538253425395625062406263426142604282b19231403184214321213053103210539684b5926585b421b48253425391437382956250626342604282b19231403184214321946021303210)) = box17606_5_gram24_run64 := by decide +kernel

private def box17606_5_gram24_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_5_gram24_run64.bind (run row17606Orientation.signs 32 0x431043a9a3757532403143219460321043a95396a3857385a87585b4634260427532846186909460213053103210539684b5738585b421b49853425395625062406261526342614260427532803286b182b1403184214321924021303210539684b57385926585b421b48693945382534253956240626152b64286426342753282b14031842143219240213053103210539684b57385926585b421b4945382534253956250624062))).map Grid.toRows)
private def box17606_5_gram24_run96 : Option (Grid 12) := box17606_5_gram24_run96Rows.map Grid.ofRows
private theorem box17606_5_gram24_run96_eq : (box17606_5_gram24_run64.bind (run row17606Orientation.signs 32 0x431043a9a3757532403143219460321043a95396a3857385a87585b4634260427532846186909460213053103210539684b5738585b421b49853425395625062406261526342614260427532803286b182b1403184214321924021303210539684b57385926585b421b48693945382534253956240626152b64286426342753282b14031842143219240213053103210539684b57385926585b421b4945382534253956250624062)) = box17606_5_gram24_run96 := by decide +kernel

private def box17606_5_gram24_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_5_gram24_run96.bind (run row17606Orientation.signs 32 0x431043a9a3757532403143219460321043a95396a3857385a87585b4634260427532846186909460213053103210539684b5738585b421b49853425395625062406261526342614260427532803286b182b1403184214321924021303210539684b57385926585b4))).map Grid.toRows)
private def box17606_5_gram24_run128 : Option (Grid 12) := box17606_5_gram24_run128Rows.map Grid.ofRows
private theorem box17606_5_gram24_run128_eq : (box17606_5_gram24_run96.bind (run row17606Orientation.signs 32 0x431043a9a3757532403143219460321043a95396a3857385a87585b4634260427532846186909460213053103210539684b5738585b421b49853425395625062406261526342614260427532803286b182b1403184214321924021303210539684b57385926585b4)) = box17606_5_gram24_run128 := by decide +kernel

private def box17606_5_gram24_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_5_gram24_run128.bind (run row17606Orientation.signs 20 0x431043a9a3757532403143219460321043a95396a3857385a87585b4634260427532846186909460))).map Grid.toRows)
private def box17606_5_gram24_run160 : Option (Grid 12) := box17606_5_gram24_run160Rows.map Grid.ofRows
private theorem box17606_5_gram24_run160_eq : (box17606_5_gram24_run128.bind (run row17606Orientation.signs 20 0x431043a9a3757532403143219460321043a95396a3857385a87585b4634260427532846186909460)) = box17606_5_gram24_run160 := by decide +kernel

private theorem box17606_5_gram24_run : box17606_5_gram20_right.bind (run row17606Orientation.signs 180 0x431043a9a3757532403143219460321043a95396a3857385a87585b4634260427532846186909460213053103210539684b5738585b421b49853425395625062406261526342614260427532803286b182b1403184214321924021303210539684b57385926585b421b48693945382534253956240626152b64286426342753282b14031842143219240213053103210539684b57385926585b421b494538253425395625062406263426142604282b19231403184214321213053103210539684b5926585b421b48253425391437382956250626342604282b19231403184214321946021303210539684b5926585b421b482534253914395624062634282b19231403184214321946021303210539684b5926521b4825342539143956240626342853282b1923140314321213032105396926521b44253954391436342432194602130321053b821544253b32143212130612032105396b1542154425363403240213053104310) = box17606_5_gram24_run160 :=
  run_from_eq row17606Orientation.signs 32 148 0x431043a9a3757532403143219460321043a95396a3857385a87585b4634260427532846186909460213053103210539684b5738585b421b49853425395625062406261526342614260427532803286b182b1403184214321924021303210539684b57385926585b421b48693945382534253956240626152b64286426342753282b14031842143219240213053103210539684b57385926585b421b494538253425395625062406263426142604282b19231403184214321213053103210539684b5926585b421b48253425391437382956250626342604282b19231403184214321946021303210539684b5926585b421b482534253914395624062634282b19231403184214321946021303210539684b5926521b4825342539143956240626342853282b1923140314321213032105396926521b44253954391436342432194602130321053b821544253b32143212130612032105396b1542154425363403240213053104310 box17606_5_gram24_run0_eq (run_from_eq row17606Orientation.signs 32 116 0x431043a9a3757532403143219460321043a95396a3857385a87585b4634260427532846186909460213053103210539684b5738585b421b49853425395625062406261526342614260427532803286b182b1403184214321924021303210539684b57385926585b421b48693945382534253956240626152b64286426342753282b14031842143219240213053103210539684b57385926585b421b494538253425395625062406263426142604282b19231403184214321213053103210539684b5926585b421b48253425391437382956250626342604282b19231403184214321946021303210539684b5926585b421b482534253914395624062634282b19231403184214321946021303210539684b5926521b4825342539143956240626342853282b19231 box17606_5_gram24_run32_eq (run_from_eq row17606Orientation.signs 32 84 0x431043a9a3757532403143219460321043a95396a3857385a87585b4634260427532846186909460213053103210539684b5738585b421b49853425395625062406261526342614260427532803286b182b1403184214321924021303210539684b57385926585b421b48693945382534253956240626152b64286426342753282b14031842143219240213053103210539684b57385926585b421b494538253425395625062406263426142604282b19231403184214321213053103210539684b5926585b421b48253425391437382956250626342604282b19231403184214321946021303210 box17606_5_gram24_run64_eq (run_from_eq row17606Orientation.signs 32 52 0x431043a9a3757532403143219460321043a95396a3857385a87585b4634260427532846186909460213053103210539684b5738585b421b49853425395625062406261526342614260427532803286b182b1403184214321924021303210539684b57385926585b421b48693945382534253956240626152b64286426342753282b14031842143219240213053103210539684b57385926585b421b4945382534253956250624062 box17606_5_gram24_run96_eq (run_from_eq row17606Orientation.signs 32 20 0x431043a9a3757532403143219460321043a95396a3857385a87585b4634260427532846186909460213053103210539684b5738585b421b49853425395625062406261526342614260427532803286b182b1403184214321924021303210539684b57385926585b4 box17606_5_gram24_run128_eq (box17606_5_gram24_run160_eq)))))

def box17606_5_gram24 : Tree 12 := .close 180 0x431043a9a3757532403143219460321043a95396a3857385a87585b4634260427532846186909460213053103210539684b5738585b421b49853425395625062406261526342614260427532803286b182b1403184214321924021303210539684b57385926585b421b48693945382534253956240626152b64286426342753282b14031842143219240213053103210539684b57385926585b421b494538253425395625062406263426142604282b19231403184214321213053103210539684b5926585b421b48253425391437382956250626342604282b19231403184214321946021303210539684b5926585b421b482534253914395624062634282b19231403184214321946021303210539684b5926521b4825342539143956240626342853282b1923140314321213032105396926521b44253954391436342432194602130321053b821544253b32143212130612032105396b1542154425363403240213053104310
private theorem box17606_5_gram24_checked : box17606_5_gram24.checkToFrom row17606Orientation.signs (fun _ => false) box17606_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box17606_5_gram24_run (by decide +kernel)

def box17606_5_gram20 : Tree 12 := .split 19 0x4031425032404310405240314310403142504310405240314250431040314310321060524052 1 5 (160380393783412) box17606_5_gram21 box17606_5_gram24
private theorem box17606_5_gram20_checked : box17606_5_gram20.checkToFrom row17606Orientation.signs (fun _ => false) box17606_5_gram12_right = true :=
  Tree.checkToFrom_split_eq box17606_5_gram20_run box17606_5_gram20_left_eq box17606_5_gram20_right_eq box17606_5_gram21_checked box17606_5_gram24_checked

def box17606_5_gram12 : Tree 12 := .split 0 0x0 0 5 (160380393783412) box17606_5_gram13 box17606_5_gram20
private theorem box17606_5_gram12_checked : box17606_5_gram12.checkToFrom row17606Orientation.signs (fun _ => false) box17606_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box17606_5_gram12_run box17606_5_gram12_left_eq box17606_5_gram12_right_eq box17606_5_gram13_checked box17606_5_gram20_checked

def box17606_5_gram8 : Tree 12 := .split 0 0x0 1 5 (114756288986714) box17606_5_gram9 box17606_5_gram12
private theorem box17606_5_gram8_checked : box17606_5_gram8.checkToFrom row17606Orientation.signs (fun _ => false) box17606_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box17606_5_gram8_run box17606_5_gram8_left_eq box17606_5_gram8_right_eq box17606_5_gram9_checked box17606_5_gram12_checked

def box17606_5_gram0 : Tree 12 := .split 0 0x0 0 5 (114756288986714) box17606_5_gram1 box17606_5_gram8
private theorem box17606_5_gram0_checked : box17606_5_gram0.checkToFrom row17606Orientation.signs (fun _ => false) box17606_5_start = true :=
  Tree.checkToFrom_split_eq box17606_5_gram0_run box17606_5_gram0_left_eq box17606_5_gram0_right_eq box17606_5_gram1_checked box17606_5_gram8_checked

def box17606_5 : CoherenceTree 12 := .box box17606_5_gram0

theorem box17606_5_checked : box17606_5.withAngles row17606Pattern row17606Orientation.signs row17606Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17606Pattern) (s := row17606Orientation.signs) (cuts := row17606Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box17606_5_gram0)
    box17606_5_start_eq box17606_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
