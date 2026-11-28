module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box15.Bounds

/-! # Gram checks for row 17606 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17606_15_gram1_run : box17606_15_gram0_left.bind (run row17606Orientation.signs 0 0x0) = box17606_15_gram0_left :=
  run_from_zero row17606Orientation.signs 0 box17606_15_gram0_left

private def box17606_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram0_left 0 0 1 5 (121726370613165) false).map Grid.toRows)
private def box17606_15_gram1_left : Option (Grid 12) := box17606_15_gram1_leftRows.map Grid.ofRows
private theorem box17606_15_gram1_left_eq : splitChild? row17606Orientation.signs box17606_15_gram0_left 0 0 1 5 (121726370613165) false = box17606_15_gram1_left := by decide +kernel

private def box17606_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram0_left 0 0 1 5 (121726370613165) true).map Grid.toRows)
private def box17606_15_gram1_right : Option (Grid 12) := box17606_15_gram1_rightRows.map Grid.ofRows
private theorem box17606_15_gram1_right_eq : splitChild? row17606Orientation.signs box17606_15_gram0_left 0 0 1 5 (121726370613165) true = box17606_15_gram1_right := by decide +kernel

private theorem box17606_15_gram2_run : box17606_15_gram1_left.bind (run row17606Orientation.signs 0 0x0) = box17606_15_gram1_left :=
  run_from_zero row17606Orientation.signs 0 box17606_15_gram1_left

private def box17606_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram1_left 0 0 0 5 (77740127095028) false).map Grid.toRows)
private def box17606_15_gram2_left : Option (Grid 12) := box17606_15_gram2_leftRows.map Grid.ofRows
private theorem box17606_15_gram2_left_eq : splitChild? row17606Orientation.signs box17606_15_gram1_left 0 0 0 5 (77740127095028) false = box17606_15_gram2_left := by decide +kernel

private def box17606_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram1_left 0 0 0 5 (77740127095028) true).map Grid.toRows)
private def box17606_15_gram2_right : Option (Grid 12) := box17606_15_gram2_rightRows.map Grid.ofRows
private theorem box17606_15_gram2_right_eq : splitChild? row17606Orientation.signs box17606_15_gram1_left 0 0 0 5 (77740127095028) true = box17606_15_gram2_right := by decide +kernel

private def box17606_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram2_left.bind (run row17606Orientation.signs 10 0x7120512021303210213032102130321070522150))).map Grid.toRows)
private def box17606_15_gram3_run0 : Option (Grid 12) := box17606_15_gram3_run0Rows.map Grid.ofRows
private theorem box17606_15_gram3_run0_eq : (box17606_15_gram2_left.bind (run row17606Orientation.signs 10 0x7120512021303210213032102130321070522150)) = box17606_15_gram3_run0 := by decide +kernel

private theorem box17606_15_gram3_run : box17606_15_gram2_left.bind (run row17606Orientation.signs 10 0x7120512021303210213032102130321070522150) = box17606_15_gram3_run0 :=
  box17606_15_gram3_run0_eq

private def box17606_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram3_run0 0 0 1 5 (71604732893207) false).map Grid.toRows)
private def box17606_15_gram3_left : Option (Grid 12) := box17606_15_gram3_leftRows.map Grid.ofRows
private theorem box17606_15_gram3_left_eq : splitChild? row17606Orientation.signs box17606_15_gram3_run0 0 0 1 5 (71604732893207) false = box17606_15_gram3_left := by decide +kernel

private def box17606_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram3_run0 0 0 1 5 (71604732893207) true).map Grid.toRows)
private def box17606_15_gram3_right : Option (Grid 12) := box17606_15_gram3_rightRows.map Grid.ofRows
private theorem box17606_15_gram3_right_eq : splitChild? row17606Orientation.signs box17606_15_gram3_run0 0 0 1 5 (71604732893207) true = box17606_15_gram3_right := by decide +kernel

private def box17606_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram3_left.bind (run row17606Orientation.signs 18 0x985195605098819580959185908585939853956095a0a051a041a15485b1857171505310))).map Grid.toRows)
private def box17606_15_gram4_run0 : Option (Grid 12) := box17606_15_gram4_run0Rows.map Grid.ofRows
private theorem box17606_15_gram4_run0_eq : (box17606_15_gram3_left.bind (run row17606Orientation.signs 18 0x985195605098819580959185908585939853956095a0a051a041a15485b1857171505310)) = box17606_15_gram4_run0 := by decide +kernel

private theorem box17606_15_gram4_run : box17606_15_gram3_left.bind (run row17606Orientation.signs 18 0x985195605098819580959185908585939853956095a0a051a041a15485b1857171505310) = box17606_15_gram4_run0 :=
  box17606_15_gram4_run0_eq

def box17606_15_gram4 : Tree 12 := .close 18 0x985195605098819580959185908585939853956095a0a051a041a15485b1857171505310
private theorem box17606_15_gram4_checked : box17606_15_gram4.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box17606_15_gram4_run (by decide +kernel)

private def box17606_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram3_right.bind (run row17606Orientation.signs 32 0x906595839853605253215021956021509540213053205120321040b5b0836052803285b140318521b32143215021946021303210b154425382b14251405121505310))).map Grid.toRows)
private def box17606_15_gram5_run0 : Option (Grid 12) := box17606_15_gram5_run0Rows.map Grid.ofRows
private theorem box17606_15_gram5_run0_eq : (box17606_15_gram3_right.bind (run row17606Orientation.signs 32 0x906595839853605253215021956021509540213053205120321040b5b0836052803285b140318521b32143215021946021303210b154425382b14251405121505310)) = box17606_15_gram5_run0 := by decide +kernel

private def box17606_15_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram5_run0.bind (run row17606Orientation.signs 1 0x9065))).map Grid.toRows)
private def box17606_15_gram5_run32 : Option (Grid 12) := box17606_15_gram5_run32Rows.map Grid.ofRows
private theorem box17606_15_gram5_run32_eq : (box17606_15_gram5_run0.bind (run row17606Orientation.signs 1 0x9065)) = box17606_15_gram5_run32 := by decide +kernel

private theorem box17606_15_gram5_run : box17606_15_gram3_right.bind (run row17606Orientation.signs 33 0x906595839853605253215021956021509540213053205120321040b5b0836052803285b140318521b32143215021946021303210b154425382b14251405121505310) = box17606_15_gram5_run32 :=
  run_from_eq row17606Orientation.signs 32 1 0x906595839853605253215021956021509540213053205120321040b5b0836052803285b140318521b32143215021946021303210b154425382b14251405121505310 box17606_15_gram5_run0_eq (box17606_15_gram5_run32_eq)

def box17606_15_gram5 : Tree 12 := .close 33 0x906595839853605253215021956021509540213053205120321040b5b0836052803285b140318521b32143215021946021303210b154425382b14251405121505310
private theorem box17606_15_gram5_checked : box17606_15_gram5.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram3_right = true :=
  Tree.checkToFrom_close_eq box17606_15_gram5_run (by decide +kernel)

def box17606_15_gram3 : Tree 12 := .split 10 0x7120512021303210213032102130321070522150 1 5 (71604732893207) box17606_15_gram4 box17606_15_gram5
private theorem box17606_15_gram3_checked : box17606_15_gram3.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box17606_15_gram3_run box17606_15_gram3_left_eq box17606_15_gram3_right_eq box17606_15_gram4_checked box17606_15_gram5_checked

private def box17606_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram2_right.bind (run row17606Orientation.signs 2 0x40316052))).map Grid.toRows)
private def box17606_15_gram6_run0 : Option (Grid 12) := box17606_15_gram6_run0Rows.map Grid.ofRows
private theorem box17606_15_gram6_run0_eq : (box17606_15_gram2_right.bind (run row17606Orientation.signs 2 0x40316052)) = box17606_15_gram6_run0 := by decide +kernel

private theorem box17606_15_gram6_run : box17606_15_gram2_right.bind (run row17606Orientation.signs 2 0x40316052) = box17606_15_gram6_run0 :=
  box17606_15_gram6_run0_eq

private def box17606_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram6_run0 0 0 1 5 (77740127095028) false).map Grid.toRows)
private def box17606_15_gram6_left : Option (Grid 12) := box17606_15_gram6_leftRows.map Grid.ofRows
private theorem box17606_15_gram6_left_eq : splitChild? row17606Orientation.signs box17606_15_gram6_run0 0 0 1 5 (77740127095028) false = box17606_15_gram6_left := by decide +kernel

private def box17606_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram6_run0 0 0 1 5 (77740127095028) true).map Grid.toRows)
private def box17606_15_gram6_right : Option (Grid 12) := box17606_15_gram6_rightRows.map Grid.ofRows
private theorem box17606_15_gram6_right_eq : splitChild? row17606Orientation.signs box17606_15_gram6_run0 0 0 1 5 (77740127095028) true = box17606_15_gram6_right := by decide +kernel

private def box17606_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram6_left.bind (run row17606Orientation.signs 27 0x953153909560915051409043605290514051534150414031956094606450915051404310605250414031954043104031946043104051))).map Grid.toRows)
private def box17606_15_gram7_run0 : Option (Grid 12) := box17606_15_gram7_run0Rows.map Grid.ofRows
private theorem box17606_15_gram7_run0_eq : (box17606_15_gram6_left.bind (run row17606Orientation.signs 27 0x953153909560915051409043605290514051534150414031956094606450915051404310605250414031954043104031946043104051)) = box17606_15_gram7_run0 := by decide +kernel

private theorem box17606_15_gram7_run : box17606_15_gram6_left.bind (run row17606Orientation.signs 27 0x953153909560915051409043605290514051534150414031956094606450915051404310605250414031954043104031946043104051) = box17606_15_gram7_run0 :=
  box17606_15_gram7_run0_eq

def box17606_15_gram7 : Tree 12 := .close 27 0x953153909560915051409043605290514051534150414031956094606450915051404310605250414031954043104031946043104051
private theorem box17606_15_gram7_checked : box17606_15_gram7.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box17606_15_gram7_run (by decide +kernel)

private def box17606_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram6_right.bind (run row17606Orientation.signs 3 0x82b1b1542150))).map Grid.toRows)
private def box17606_15_gram8_run0 : Option (Grid 12) := box17606_15_gram8_run0Rows.map Grid.ofRows
private theorem box17606_15_gram8_run0_eq : (box17606_15_gram6_right.bind (run row17606Orientation.signs 3 0x82b1b1542150)) = box17606_15_gram8_run0 := by decide +kernel

private theorem box17606_15_gram8_run : box17606_15_gram6_right.bind (run row17606Orientation.signs 3 0x82b1b1542150) = box17606_15_gram8_run0 :=
  box17606_15_gram8_run0_eq

private def box17606_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram8_run0 0 0 0 5 (99733248854096) false).map Grid.toRows)
private def box17606_15_gram8_left : Option (Grid 12) := box17606_15_gram8_leftRows.map Grid.ofRows
private theorem box17606_15_gram8_left_eq : splitChild? row17606Orientation.signs box17606_15_gram8_run0 0 0 0 5 (99733248854096) false = box17606_15_gram8_left := by decide +kernel

private def box17606_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram8_run0 0 0 0 5 (99733248854096) true).map Grid.toRows)
private def box17606_15_gram8_right : Option (Grid 12) := box17606_15_gram8_rightRows.map Grid.ofRows
private theorem box17606_15_gram8_right_eq : splitChild? row17606Orientation.signs box17606_15_gram8_run0 0 0 0 5 (99733248854096) true = box17606_15_gram8_right := by decide +kernel

private def box17606_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram8_left.bind (run row17606Orientation.signs 10 0x9850985385b18521956021303210605221505310))).map Grid.toRows)
private def box17606_15_gram9_run0 : Option (Grid 12) := box17606_15_gram9_run0Rows.map Grid.ofRows
private theorem box17606_15_gram9_run0_eq : (box17606_15_gram8_left.bind (run row17606Orientation.signs 10 0x9850985385b18521956021303210605221505310)) = box17606_15_gram9_run0 := by decide +kernel

private theorem box17606_15_gram9_run : box17606_15_gram8_left.bind (run row17606Orientation.signs 10 0x9850985385b18521956021303210605221505310) = box17606_15_gram9_run0 :=
  box17606_15_gram9_run0_eq

def box17606_15_gram9 : Tree 12 := .close 10 0x9850985385b18521956021303210605221505310
private theorem box17606_15_gram9_checked : box17606_15_gram9.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box17606_15_gram9_run (by decide +kernel)

private def box17606_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram8_right.bind (run row17606Orientation.signs 13 0x90659581819591859853956095629260605285b1852121505310))).map Grid.toRows)
private def box17606_15_gram10_run0 : Option (Grid 12) := box17606_15_gram10_run0Rows.map Grid.ofRows
private theorem box17606_15_gram10_run0_eq : (box17606_15_gram8_right.bind (run row17606Orientation.signs 13 0x90659581819591859853956095629260605285b1852121505310)) = box17606_15_gram10_run0 := by decide +kernel

private theorem box17606_15_gram10_run : box17606_15_gram8_right.bind (run row17606Orientation.signs 13 0x90659581819591859853956095629260605285b1852121505310) = box17606_15_gram10_run0 :=
  box17606_15_gram10_run0_eq

def box17606_15_gram10 : Tree 12 := .close 13 0x90659581819591859853956095629260605285b1852121505310
private theorem box17606_15_gram10_checked : box17606_15_gram10.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box17606_15_gram10_run (by decide +kernel)

def box17606_15_gram8 : Tree 12 := .split 3 0x82b1b1542150 0 5 (99733248854096) box17606_15_gram9 box17606_15_gram10
private theorem box17606_15_gram8_checked : box17606_15_gram8.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box17606_15_gram8_run box17606_15_gram8_left_eq box17606_15_gram8_right_eq box17606_15_gram9_checked box17606_15_gram10_checked

def box17606_15_gram6 : Tree 12 := .split 2 0x40316052 1 5 (77740127095028) box17606_15_gram7 box17606_15_gram8
private theorem box17606_15_gram6_checked : box17606_15_gram6.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box17606_15_gram6_run box17606_15_gram6_left_eq box17606_15_gram6_right_eq box17606_15_gram7_checked box17606_15_gram8_checked

def box17606_15_gram2 : Tree 12 := .split 0 0x0 0 5 (77740127095028) box17606_15_gram3 box17606_15_gram6
private theorem box17606_15_gram2_checked : box17606_15_gram2.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box17606_15_gram2_run box17606_15_gram2_left_eq box17606_15_gram2_right_eq box17606_15_gram3_checked box17606_15_gram6_checked

private def box17606_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram1_right.bind (run row17606Orientation.signs 14 0xb154215021305120321082b150212130512032102130321021502130))).map Grid.toRows)
private def box17606_15_gram11_run0 : Option (Grid 12) := box17606_15_gram11_run0Rows.map Grid.ofRows
private theorem box17606_15_gram11_run0_eq : (box17606_15_gram1_right.bind (run row17606Orientation.signs 14 0xb154215021305120321082b150212130512032102130321021502130)) = box17606_15_gram11_run0 := by decide +kernel

private theorem box17606_15_gram11_run : box17606_15_gram1_right.bind (run row17606Orientation.signs 14 0xb154215021305120321082b150212130512032102130321021502130) = box17606_15_gram11_run0 :=
  box17606_15_gram11_run0_eq

private def box17606_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram11_run0 0 0 0 5 (85906406436289) false).map Grid.toRows)
private def box17606_15_gram11_left : Option (Grid 12) := box17606_15_gram11_leftRows.map Grid.ofRows
private theorem box17606_15_gram11_left_eq : splitChild? row17606Orientation.signs box17606_15_gram11_run0 0 0 0 5 (85906406436289) false = box17606_15_gram11_left := by decide +kernel

private def box17606_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram11_run0 0 0 0 5 (85906406436289) true).map Grid.toRows)
private def box17606_15_gram11_right : Option (Grid 12) := box17606_15_gram11_rightRows.map Grid.ofRows
private theorem box17606_15_gram11_right_eq : splitChild? row17606Orientation.signs box17606_15_gram11_run0 0 0 0 5 (85906406436289) true = box17606_15_gram11_right := by decide +kernel

private def box17606_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram11_left.bind (run row17606Orientation.signs 14 0xb054b083b342b2514251805140518521b32150212150213051203210))).map Grid.toRows)
private def box17606_15_gram12_run0 : Option (Grid 12) := box17606_15_gram12_run0Rows.map Grid.ofRows
private theorem box17606_15_gram12_run0_eq : (box17606_15_gram11_left.bind (run row17606Orientation.signs 14 0xb054b083b342b2514251805140518521b32150212150213051203210)) = box17606_15_gram12_run0 := by decide +kernel

private theorem box17606_15_gram12_run : box17606_15_gram11_left.bind (run row17606Orientation.signs 14 0xb054b083b342b2514251805140518521b32150212150213051203210) = box17606_15_gram12_run0 :=
  box17606_15_gram12_run0_eq

def box17606_15_gram12 : Tree 12 := .close 14 0xb054b083b342b2514251805140518521b32150212150213051203210
private theorem box17606_15_gram12_checked : box17606_15_gram12.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box17606_15_gram12_run (by decide +kernel)

private def box17606_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram11_right.bind (run row17606Orientation.signs 15 0x82b153205120b15495609540213051203210946021303210605240512150))).map Grid.toRows)
private def box17606_15_gram13_run0 : Option (Grid 12) := box17606_15_gram13_run0Rows.map Grid.ofRows
private theorem box17606_15_gram13_run0_eq : (box17606_15_gram11_right.bind (run row17606Orientation.signs 15 0x82b153205120b15495609540213051203210946021303210605240512150)) = box17606_15_gram13_run0 := by decide +kernel

private theorem box17606_15_gram13_run : box17606_15_gram11_right.bind (run row17606Orientation.signs 15 0x82b153205120b15495609540213051203210946021303210605240512150) = box17606_15_gram13_run0 :=
  box17606_15_gram13_run0_eq

private def box17606_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram13_run0 0 0 1 5 (144835990181986) false).map Grid.toRows)
private def box17606_15_gram13_left : Option (Grid 12) := box17606_15_gram13_leftRows.map Grid.ofRows
private theorem box17606_15_gram13_left_eq : splitChild? row17606Orientation.signs box17606_15_gram13_run0 0 0 1 5 (144835990181986) false = box17606_15_gram13_left := by decide +kernel

private def box17606_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram13_run0 0 0 1 5 (144835990181986) true).map Grid.toRows)
private def box17606_15_gram13_right : Option (Grid 12) := box17606_15_gram13_rightRows.map Grid.ofRows
private theorem box17606_15_gram13_right_eq : splitChild? row17606Orientation.signs box17606_15_gram13_run0 0 0 1 5 (144835990181986) true = box17606_15_gram13_right := by decide +kernel

private def box17606_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram13_left.bind (run row17606Orientation.signs 10 0x854184b585b18590b1548093985385b185215310))).map Grid.toRows)
private def box17606_15_gram14_run0 : Option (Grid 12) := box17606_15_gram14_run0Rows.map Grid.ofRows
private theorem box17606_15_gram14_run0_eq : (box17606_15_gram13_left.bind (run row17606Orientation.signs 10 0x854184b585b18590b1548093985385b185215310)) = box17606_15_gram14_run0 := by decide +kernel

private theorem box17606_15_gram14_run : box17606_15_gram13_left.bind (run row17606Orientation.signs 10 0x854184b585b18590b1548093985385b185215310) = box17606_15_gram14_run0 :=
  box17606_15_gram14_run0_eq

def box17606_15_gram14 : Tree 12 := .close 10 0x854184b585b18590b1548093985385b185215310
private theorem box17606_15_gram14_checked : box17606_15_gram14.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box17606_15_gram14_run (by decide +kernel)

private def box17606_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram13_right.bind (run row17606Orientation.signs 15 0x8154842084b585b185908095b154985385b1425140518231852121505310))).map Grid.toRows)
private def box17606_15_gram15_run0 : Option (Grid 12) := box17606_15_gram15_run0Rows.map Grid.ofRows
private theorem box17606_15_gram15_run0_eq : (box17606_15_gram13_right.bind (run row17606Orientation.signs 15 0x8154842084b585b185908095b154985385b1425140518231852121505310)) = box17606_15_gram15_run0 := by decide +kernel

private theorem box17606_15_gram15_run : box17606_15_gram13_right.bind (run row17606Orientation.signs 15 0x8154842084b585b185908095b154985385b1425140518231852121505310) = box17606_15_gram15_run0 :=
  box17606_15_gram15_run0_eq

def box17606_15_gram15 : Tree 12 := .close 15 0x8154842084b585b185908095b154985385b1425140518231852121505310
private theorem box17606_15_gram15_checked : box17606_15_gram15.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box17606_15_gram15_run (by decide +kernel)

def box17606_15_gram13 : Tree 12 := .split 15 0x82b153205120b15495609540213051203210946021303210605240512150 1 5 (144835990181986) box17606_15_gram14 box17606_15_gram15
private theorem box17606_15_gram13_checked : box17606_15_gram13.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box17606_15_gram13_run box17606_15_gram13_left_eq box17606_15_gram13_right_eq box17606_15_gram14_checked box17606_15_gram15_checked

def box17606_15_gram11 : Tree 12 := .split 14 0xb154215021305120321082b150212130512032102130321021502130 0 5 (85906406436289) box17606_15_gram12 box17606_15_gram13
private theorem box17606_15_gram11_checked : box17606_15_gram11.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box17606_15_gram11_run box17606_15_gram11_left_eq box17606_15_gram11_right_eq box17606_15_gram12_checked box17606_15_gram13_checked

def box17606_15_gram1 : Tree 12 := .split 0 0x0 1 5 (121726370613165) box17606_15_gram2 box17606_15_gram11
theorem box17606_15_gram1_checked : box17606_15_gram1.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box17606_15_gram1_run box17606_15_gram1_left_eq box17606_15_gram1_right_eq box17606_15_gram2_checked box17606_15_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
