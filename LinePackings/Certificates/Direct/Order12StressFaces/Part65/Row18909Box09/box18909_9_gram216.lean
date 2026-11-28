module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.Bounds

/-! # Gram checks for row 18909 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_9_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram215_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
private def box18909_9_gram216_run0 : Option (Grid 12) := box18909_9_gram216_run0Rows.map Grid.ofRows
private theorem box18909_9_gram216_run0_eq : (box18909_9_gram215_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_9_gram216_run0 := by decide +kernel

private theorem box18909_9_gram216_run : box18909_9_gram215_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_9_gram216_run0 :=
  box18909_9_gram216_run0_eq

private def box18909_9_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram216_run0 0 0 5 9 (96981885010838) false).map Grid.toRows)
private def box18909_9_gram216_left : Option (Grid 12) := box18909_9_gram216_leftRows.map Grid.ofRows
private theorem box18909_9_gram216_left_eq : splitChild? row18909Orientation.signs box18909_9_gram216_run0 0 0 5 9 (96981885010838) false = box18909_9_gram216_left := by decide +kernel

private def box18909_9_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram216_run0 0 0 5 9 (96981885010838) true).map Grid.toRows)
private def box18909_9_gram216_right : Option (Grid 12) := box18909_9_gram216_rightRows.map Grid.ofRows
private theorem box18909_9_gram216_right_eq : splitChild? row18909Orientation.signs box18909_9_gram216_run0 0 0 5 9 (96981885010838) true = box18909_9_gram216_right := by decide +kernel

private theorem box18909_9_gram217_run : box18909_9_gram216_left.bind (run row18909Orientation.signs 0 0x0) = box18909_9_gram216_left :=
  run_from_zero row18909Orientation.signs 0 box18909_9_gram216_left

private def box18909_9_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram216_left 0 0 1 9 (110478267625075) false).map Grid.toRows)
private def box18909_9_gram217_left : Option (Grid 12) := box18909_9_gram217_leftRows.map Grid.ofRows
private theorem box18909_9_gram217_left_eq : splitChild? row18909Orientation.signs box18909_9_gram216_left 0 0 1 9 (110478267625075) false = box18909_9_gram217_left := by decide +kernel

private def box18909_9_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram216_left 0 0 1 9 (110478267625075) true).map Grid.toRows)
private def box18909_9_gram217_right : Option (Grid 12) := box18909_9_gram217_rightRows.map Grid.ofRows
private theorem box18909_9_gram217_right_eq : splitChild? row18909Orientation.signs box18909_9_gram216_left 0 0 1 9 (110478267625075) true = box18909_9_gram217_right := by decide +kernel

private def box18909_9_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram217_left.bind (run row18909Orientation.signs 18 0x605250316390213021536052935143519051534154315021321061942153549153914391))).map Grid.toRows)
private def box18909_9_gram218_run0 : Option (Grid 12) := box18909_9_gram218_run0Rows.map Grid.ofRows
private theorem box18909_9_gram218_run0_eq : (box18909_9_gram217_left.bind (run row18909Orientation.signs 18 0x605250316390213021536052935143519051534154315021321061942153549153914391)) = box18909_9_gram218_run0 := by decide +kernel

private theorem box18909_9_gram218_run : box18909_9_gram217_left.bind (run row18909Orientation.signs 18 0x605250316390213021536052935143519051534154315021321061942153549153914391) = box18909_9_gram218_run0 :=
  box18909_9_gram218_run0_eq

private def box18909_9_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram218_run0 0 0 3 9 (-91898577920095) false).map Grid.toRows)
private def box18909_9_gram218_left : Option (Grid 12) := box18909_9_gram218_leftRows.map Grid.ofRows
private theorem box18909_9_gram218_left_eq : splitChild? row18909Orientation.signs box18909_9_gram218_run0 0 0 3 9 (-91898577920095) false = box18909_9_gram218_left := by decide +kernel

private def box18909_9_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram218_run0 0 0 3 9 (-91898577920095) true).map Grid.toRows)
private def box18909_9_gram218_right : Option (Grid 12) := box18909_9_gram218_rightRows.map Grid.ofRows
private theorem box18909_9_gram218_right_eq : splitChild? row18909Orientation.signs box18909_9_gram218_run0 0 0 3 9 (-91898577920095) true = box18909_9_gram218_right := by decide +kernel

private def box18909_9_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram218_left.bind (run row18909Orientation.signs 14 0x50425031403142966453925342536532639153914391935195313210))).map Grid.toRows)
private def box18909_9_gram219_run0 : Option (Grid 12) := box18909_9_gram219_run0Rows.map Grid.ofRows
private theorem box18909_9_gram219_run0_eq : (box18909_9_gram218_left.bind (run row18909Orientation.signs 14 0x50425031403142966453925342536532639153914391935195313210)) = box18909_9_gram219_run0 := by decide +kernel

private theorem box18909_9_gram219_run : box18909_9_gram218_left.bind (run row18909Orientation.signs 14 0x50425031403142966453925342536532639153914391935195313210) = box18909_9_gram219_run0 :=
  box18909_9_gram219_run0_eq

def box18909_9_gram219 : Tree 12 := .close 14 0x50425031403142966453925342536532639153914391935195313210
private theorem box18909_9_gram219_checked : box18909_9_gram219.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram218_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram219_run (by decide +kernel)

private def box18909_9_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram218_right.bind (run row18909Orientation.signs 18 0x653265916321321021966395619561946453925361526532639161946453653265936390))).map Grid.toRows)
private def box18909_9_gram220_run0 : Option (Grid 12) := box18909_9_gram220_run0Rows.map Grid.ofRows
private theorem box18909_9_gram220_run0_eq : (box18909_9_gram218_right.bind (run row18909Orientation.signs 18 0x653265916321321021966395619561946453925361526532639161946453653265936390)) = box18909_9_gram220_run0 := by decide +kernel

private theorem box18909_9_gram220_run : box18909_9_gram218_right.bind (run row18909Orientation.signs 18 0x653265916321321021966395619561946453925361526532639161946453653265936390) = box18909_9_gram220_run0 :=
  box18909_9_gram220_run0_eq

def box18909_9_gram220 : Tree 12 := .close 18 0x653265916321321021966395619561946453925361526532639161946453653265936390
private theorem box18909_9_gram220_checked : box18909_9_gram220.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram218_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram220_run (by decide +kernel)

def box18909_9_gram218 : Tree 12 := .split 18 0x605250316390213021536052935143519051534154315021321061942153549153914391 3 9 (-91898577920095) box18909_9_gram219 box18909_9_gram220
private theorem box18909_9_gram218_checked : box18909_9_gram218.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram217_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram218_run box18909_9_gram218_left_eq box18909_9_gram218_right_eq box18909_9_gram219_checked box18909_9_gram220_checked

private def box18909_9_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram217_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_9_gram221_run0 : Option (Grid 12) := box18909_9_gram221_run0Rows.map Grid.ofRows
private theorem box18909_9_gram221_run0_eq : (box18909_9_gram217_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_9_gram221_run0 := by decide +kernel

private theorem box18909_9_gram221_run : box18909_9_gram217_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_9_gram221_run0 :=
  box18909_9_gram221_run0_eq

def box18909_9_gram221 : Tree 12 := .close 1 0x9531
private theorem box18909_9_gram221_checked : box18909_9_gram221.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram217_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram221_run (by decide +kernel)

def box18909_9_gram217 : Tree 12 := .split 0 0x0 1 9 (110478267625075) box18909_9_gram218 box18909_9_gram221
private theorem box18909_9_gram217_checked : box18909_9_gram217.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram216_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram217_run box18909_9_gram217_left_eq box18909_9_gram217_right_eq box18909_9_gram218_checked box18909_9_gram221_checked

private theorem box18909_9_gram222_run : box18909_9_gram216_right.bind (run row18909Orientation.signs 0 0x0) = box18909_9_gram216_right :=
  run_from_zero row18909Orientation.signs 0 box18909_9_gram216_right

private def box18909_9_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram216_right 0 0 1 9 (111150878002374) false).map Grid.toRows)
private def box18909_9_gram222_left : Option (Grid 12) := box18909_9_gram222_leftRows.map Grid.ofRows
private theorem box18909_9_gram222_left_eq : splitChild? row18909Orientation.signs box18909_9_gram216_right 0 0 1 9 (111150878002374) false = box18909_9_gram222_left := by decide +kernel

private def box18909_9_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram216_right 0 0 1 9 (111150878002374) true).map Grid.toRows)
private def box18909_9_gram222_right : Option (Grid 12) := box18909_9_gram222_rightRows.map Grid.ofRows
private theorem box18909_9_gram222_right_eq : splitChild? row18909Orientation.signs box18909_9_gram216_right 0 0 1 9 (111150878002374) true = box18909_9_gram222_right := by decide +kernel

private def box18909_9_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram222_left.bind (run row18909Orientation.signs 5 0x75416594549143919051))).map Grid.toRows)
private def box18909_9_gram223_run0 : Option (Grid 12) := box18909_9_gram223_run0Rows.map Grid.ofRows
private theorem box18909_9_gram223_run0_eq : (box18909_9_gram222_left.bind (run row18909Orientation.signs 5 0x75416594549143919051)) = box18909_9_gram223_run0 := by decide +kernel

private theorem box18909_9_gram223_run : box18909_9_gram222_left.bind (run row18909Orientation.signs 5 0x75416594549143919051) = box18909_9_gram223_run0 :=
  box18909_9_gram223_run0_eq

private def box18909_9_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram223_run0 0 0 3 9 (-92379220116637) false).map Grid.toRows)
private def box18909_9_gram223_left : Option (Grid 12) := box18909_9_gram223_leftRows.map Grid.ofRows
private theorem box18909_9_gram223_left_eq : splitChild? row18909Orientation.signs box18909_9_gram223_run0 0 0 3 9 (-92379220116637) false = box18909_9_gram223_left := by decide +kernel

private def box18909_9_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram223_run0 0 0 3 9 (-92379220116637) true).map Grid.toRows)
private def box18909_9_gram223_right : Option (Grid 12) := box18909_9_gram223_rightRows.map Grid.ofRows
private theorem box18909_9_gram223_right_eq : splitChild? row18909Orientation.signs box18909_9_gram223_run0 0 0 3 9 (-92379220116637) true = box18909_9_gram223_right := by decide +kernel

private def box18909_9_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram223_left.bind (run row18909Orientation.signs 29 0x6532321061946453215361526532639121303210619464532153653263903210605250312130321063952153534154317230a397709343919031))).map Grid.toRows)
private def box18909_9_gram224_run0 : Option (Grid 12) := box18909_9_gram224_run0Rows.map Grid.ofRows
private theorem box18909_9_gram224_run0_eq : (box18909_9_gram223_left.bind (run row18909Orientation.signs 29 0x6532321061946453215361526532639121303210619464532153653263903210605250312130321063952153534154317230a397709343919031)) = box18909_9_gram224_run0 := by decide +kernel

private theorem box18909_9_gram224_run : box18909_9_gram223_left.bind (run row18909Orientation.signs 29 0x6532321061946453215361526532639121303210619464532153653263903210605250312130321063952153534154317230a397709343919031) = box18909_9_gram224_run0 :=
  box18909_9_gram224_run0_eq

private def box18909_9_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram224_run0 0 0 5 9 (113945084254009) false).map Grid.toRows)
private def box18909_9_gram224_left : Option (Grid 12) := box18909_9_gram224_leftRows.map Grid.ofRows
private theorem box18909_9_gram224_left_eq : splitChild? row18909Orientation.signs box18909_9_gram224_run0 0 0 5 9 (113945084254009) false = box18909_9_gram224_left := by decide +kernel

private def box18909_9_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram224_run0 0 0 5 9 (113945084254009) true).map Grid.toRows)
private def box18909_9_gram224_right : Option (Grid 12) := box18909_9_gram224_rightRows.map Grid.ofRows
private theorem box18909_9_gram224_right_eq : splitChild? row18909Orientation.signs box18909_9_gram224_run0 0 0 5 9 (113945084254009) true = box18909_9_gram224_right := by decide +kernel

private def box18909_9_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram224_left.bind (run row18909Orientation.signs 31 0x6052659160516195619450626532645160515031639032106194645321536152605265326391435160515341503163906194609354916391539164519051))).map Grid.toRows)
private def box18909_9_gram225_run0 : Option (Grid 12) := box18909_9_gram225_run0Rows.map Grid.ofRows
private theorem box18909_9_gram225_run0_eq : (box18909_9_gram224_left.bind (run row18909Orientation.signs 31 0x6052659160516195619450626532645160515031639032106194645321536152605265326391435160515341503163906194609354916391539164519051)) = box18909_9_gram225_run0 := by decide +kernel

private theorem box18909_9_gram225_run : box18909_9_gram224_left.bind (run row18909Orientation.signs 31 0x6052659160516195619450626532645160515031639032106194645321536152605265326391435160515341503163906194609354916391539164519051) = box18909_9_gram225_run0 :=
  box18909_9_gram225_run0_eq

def box18909_9_gram225 : Tree 12 := .close 31 0x6052659160516195619450626532645160515031639032106194645321536152605265326391435160515341503163906194609354916391539164519051
private theorem box18909_9_gram225_checked : box18909_9_gram225.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram224_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram225_run (by decide +kernel)

private def box18909_9_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram224_right.bind (run row18909Orientation.signs 32 0x6530651063106194506261526052653263916051503163906470213032105397749561947693759370936453215361526052653275a170a17691639190516051a0315031639032105397a1956194a9532153a352a052605275a1a271645160515031539772a5a195a9757293925375a1a251a195a9757593))).map Grid.toRows)
private def box18909_9_gram226_run0 : Option (Grid 12) := box18909_9_gram226_run0Rows.map Grid.ofRows
private theorem box18909_9_gram226_run0_eq : (box18909_9_gram224_right.bind (run row18909Orientation.signs 32 0x6530651063106194506261526052653263916051503163906470213032105397749561947693759370936453215361526052653275a170a17691639190516051a0315031639032105397a1956194a9532153a352a052605275a1a271645160515031539772a5a195a9757293925375a1a251a195a9757593)) = box18909_9_gram226_run0 := by decide +kernel

private def box18909_9_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram226_run0.bind (run row18909Orientation.signs 28 0x6530651063106194506261526052653263916051503163906470213032105397749561947693759370936453215361526052653275a170a1))).map Grid.toRows)
private def box18909_9_gram226_run32 : Option (Grid 12) := box18909_9_gram226_run32Rows.map Grid.ofRows
private theorem box18909_9_gram226_run32_eq : (box18909_9_gram226_run0.bind (run row18909Orientation.signs 28 0x6530651063106194506261526052653263916051503163906470213032105397749561947693759370936453215361526052653275a170a1)) = box18909_9_gram226_run32 := by decide +kernel

private theorem box18909_9_gram226_run : box18909_9_gram224_right.bind (run row18909Orientation.signs 60 0x6530651063106194506261526052653263916051503163906470213032105397749561947693759370936453215361526052653275a170a17691639190516051a0315031639032105397a1956194a9532153a352a052605275a1a271645160515031539772a5a195a9757293925375a1a251a195a9757593) = box18909_9_gram226_run32 :=
  run_from_eq row18909Orientation.signs 32 28 0x6530651063106194506261526052653263916051503163906470213032105397749561947693759370936453215361526052653275a170a17691639190516051a0315031639032105397a1956194a9532153a352a052605275a1a271645160515031539772a5a195a9757293925375a1a251a195a9757593 box18909_9_gram226_run0_eq (box18909_9_gram226_run32_eq)

def box18909_9_gram226 : Tree 12 := .close 60 0x6530651063106194506261526052653263916051503163906470213032105397749561947693759370936453215361526052653275a170a17691639190516051a0315031639032105397a1956194a9532153a352a052605275a1a271645160515031539772a5a195a9757293925375a1a251a195a9757593
private theorem box18909_9_gram226_checked : box18909_9_gram226.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram224_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram226_run (by decide +kernel)

def box18909_9_gram224 : Tree 12 := .split 29 0x6532321061946453215361526532639121303210619464532153653263903210605250312130321063952153534154317230a397709343919031 5 9 (113945084254009) box18909_9_gram225 box18909_9_gram226
private theorem box18909_9_gram224_checked : box18909_9_gram224.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram223_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram224_run box18909_9_gram224_left_eq box18909_9_gram224_right_eq box18909_9_gram225_checked box18909_9_gram226_checked

private def box18909_9_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram223_right.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_9_gram227_run0 : Option (Grid 12) := box18909_9_gram227_run0Rows.map Grid.ofRows
private theorem box18909_9_gram227_run0_eq : (box18909_9_gram223_right.bind (run row18909Orientation.signs 1 0x9031)) = box18909_9_gram227_run0 := by decide +kernel

private theorem box18909_9_gram227_run : box18909_9_gram223_right.bind (run row18909Orientation.signs 1 0x9031) = box18909_9_gram227_run0 :=
  box18909_9_gram227_run0_eq

private def box18909_9_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram227_run0 0 0 5 9 (113945084254009) false).map Grid.toRows)
private def box18909_9_gram227_left : Option (Grid 12) := box18909_9_gram227_leftRows.map Grid.ofRows
private theorem box18909_9_gram227_left_eq : splitChild? row18909Orientation.signs box18909_9_gram227_run0 0 0 5 9 (113945084254009) false = box18909_9_gram227_left := by decide +kernel

private def box18909_9_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram227_run0 0 0 5 9 (113945084254009) true).map Grid.toRows)
private def box18909_9_gram227_right : Option (Grid 12) := box18909_9_gram227_rightRows.map Grid.ofRows
private theorem box18909_9_gram227_right_eq : splitChild? row18909Orientation.signs box18909_9_gram227_run0 0 0 5 9 (113945084254009) true = box18909_9_gram227_right := by decide +kernel

private def box18909_9_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram227_left.bind (run row18909Orientation.signs 29 0x60525021619464532153653263916390213032106194645321536052653263915021213032106194645321536532435153416390639554919051))).map Grid.toRows)
private def box18909_9_gram228_run0 : Option (Grid 12) := box18909_9_gram228_run0Rows.map Grid.ofRows
private theorem box18909_9_gram228_run0_eq : (box18909_9_gram227_left.bind (run row18909Orientation.signs 29 0x60525021619464532153653263916390213032106194645321536052653263915021213032106194645321536532435153416390639554919051)) = box18909_9_gram228_run0 := by decide +kernel

private theorem box18909_9_gram228_run : box18909_9_gram227_left.bind (run row18909Orientation.signs 29 0x60525021619464532153653263916390213032106194645321536052653263915021213032106194645321536532435153416390639554919051) = box18909_9_gram228_run0 :=
  box18909_9_gram228_run0_eq

private def box18909_9_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram228_run0 0 0 1 9 (97293721387601) false).map Grid.toRows)
private def box18909_9_gram228_left : Option (Grid 12) := box18909_9_gram228_leftRows.map Grid.ofRows
private theorem box18909_9_gram228_left_eq : splitChild? row18909Orientation.signs box18909_9_gram228_run0 0 0 1 9 (97293721387601) false = box18909_9_gram228_left := by decide +kernel

private def box18909_9_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram228_run0 0 0 1 9 (97293721387601) true).map Grid.toRows)
private def box18909_9_gram228_right : Option (Grid 12) := box18909_9_gram228_rightRows.map Grid.ofRows
private theorem box18909_9_gram228_right_eq : splitChild? row18909Orientation.signs box18909_9_gram228_run0 0 0 1 9 (97293721387601) true = box18909_9_gram228_right := by decide +kernel

private def box18909_9_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram228_left.bind (run row18909Orientation.signs 24 0x605265916031632150212130321021966395619561949253653263916451639061946453615265325491639143919051))).map Grid.toRows)
private def box18909_9_gram229_run0 : Option (Grid 12) := box18909_9_gram229_run0Rows.map Grid.ofRows
private theorem box18909_9_gram229_run0_eq : (box18909_9_gram228_left.bind (run row18909Orientation.signs 24 0x605265916031632150212130321021966395619561949253653263916451639061946453615265325491639143919051)) = box18909_9_gram229_run0 := by decide +kernel

private theorem box18909_9_gram229_run : box18909_9_gram228_left.bind (run row18909Orientation.signs 24 0x605265916031632150212130321021966395619561949253653263916451639061946453615265325491639143919051) = box18909_9_gram229_run0 :=
  box18909_9_gram229_run0_eq

def box18909_9_gram229 : Tree 12 := .close 24 0x605265916031632150212130321021966395619561949253653263916451639061946453615265325491639143919051
private theorem box18909_9_gram229_checked : box18909_9_gram229.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram228_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram229_run (by decide +kernel)

private def box18909_9_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram228_right.bind (run row18909Orientation.signs 32 0x6093906390535362506260525042653265916391605153415031403163903210429661946093645392534253215361526532549163915391439190519031639021303210))).map Grid.toRows)
private def box18909_9_gram230_run0 : Option (Grid 12) := box18909_9_gram230_run0Rows.map Grid.ofRows
private theorem box18909_9_gram230_run0_eq : (box18909_9_gram228_right.bind (run row18909Orientation.signs 32 0x6093906390535362506260525042653265916391605153415031403163903210429661946093645392534253215361526532549163915391439190519031639021303210)) = box18909_9_gram230_run0 := by decide +kernel

private def box18909_9_gram230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram230_run0.bind (run row18909Orientation.signs 2 0x60939063))).map Grid.toRows)
private def box18909_9_gram230_run32 : Option (Grid 12) := box18909_9_gram230_run32Rows.map Grid.ofRows
private theorem box18909_9_gram230_run32_eq : (box18909_9_gram230_run0.bind (run row18909Orientation.signs 2 0x60939063)) = box18909_9_gram230_run32 := by decide +kernel

private theorem box18909_9_gram230_run : box18909_9_gram228_right.bind (run row18909Orientation.signs 34 0x6093906390535362506260525042653265916391605153415031403163903210429661946093645392534253215361526532549163915391439190519031639021303210) = box18909_9_gram230_run32 :=
  run_from_eq row18909Orientation.signs 32 2 0x6093906390535362506260525042653265916391605153415031403163903210429661946093645392534253215361526532549163915391439190519031639021303210 box18909_9_gram230_run0_eq (box18909_9_gram230_run32_eq)

def box18909_9_gram230 : Tree 12 := .close 34 0x6093906390535362506260525042653265916391605153415031403163903210429661946093645392534253215361526532549163915391439190519031639021303210
private theorem box18909_9_gram230_checked : box18909_9_gram230.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram228_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram230_run (by decide +kernel)

def box18909_9_gram228 : Tree 12 := .split 29 0x60525021619464532153653263916390213032106194645321536052653263915021213032106194645321536532435153416390639554919051 1 9 (97293721387601) box18909_9_gram229 box18909_9_gram230
private theorem box18909_9_gram228_checked : box18909_9_gram228.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram227_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram228_run box18909_9_gram228_left_eq box18909_9_gram228_right_eq box18909_9_gram229_checked box18909_9_gram230_checked

private def box18909_9_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram227_right.bind (run row18909Orientation.signs 13 0xa195a97575a1a195a975653275a16390a0976395a19575937093))).map Grid.toRows)
private def box18909_9_gram231_run0 : Option (Grid 12) := box18909_9_gram231_run0Rows.map Grid.ofRows
private theorem box18909_9_gram231_run0_eq : (box18909_9_gram227_right.bind (run row18909Orientation.signs 13 0xa195a97575a1a195a975653275a16390a0976395a19575937093)) = box18909_9_gram231_run0 := by decide +kernel

private theorem box18909_9_gram231_run : box18909_9_gram227_right.bind (run row18909Orientation.signs 13 0xa195a97575a1a195a975653275a16390a0976395a19575937093) = box18909_9_gram231_run0 :=
  box18909_9_gram231_run0_eq

private def box18909_9_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram231_run0 0 0 1 9 (97293721387601) false).map Grid.toRows)
private def box18909_9_gram231_left : Option (Grid 12) := box18909_9_gram231_leftRows.map Grid.ofRows
private theorem box18909_9_gram231_left_eq : splitChild? row18909Orientation.signs box18909_9_gram231_run0 0 0 1 9 (97293721387601) false = box18909_9_gram231_left := by decide +kernel

private def box18909_9_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram231_run0 0 0 1 9 (97293721387601) true).map Grid.toRows)
private def box18909_9_gram231_right : Option (Grid 12) := box18909_9_gram231_rightRows.map Grid.ofRows
private theorem box18909_9_gram231_right_eq : splitChild? row18909Orientation.signs box18909_9_gram231_run0 0 0 1 9 (97293721387601) true = box18909_9_gram231_right := by decide +kernel

private def box18909_9_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram231_left.bind (run row18909Orientation.signs 32 0xa051a031a397a195916250626152653260a1a971a9619261a051a031a621639021306120a2103210a397219692a5a1956194506261526052653260a1a691a9719261a9516451a0315031639021303210a3975397a195619421536152a0526052653275a164a160a1a691a4916391a971a951a251a031503121303210a3975397a19561946453925321536152a052653275a1a971a951a451a25153416390a195719354914391a97190519031))).map Grid.toRows)
private def box18909_9_gram232_run0 : Option (Grid 12) := box18909_9_gram232_run0Rows.map Grid.ofRows
private theorem box18909_9_gram232_run0_eq : (box18909_9_gram231_left.bind (run row18909Orientation.signs 32 0xa051a031a397a195916250626152653260a1a971a9619261a051a031a621639021306120a2103210a397219692a5a1956194506261526052653260a1a691a9719261a9516451a0315031639021303210a3975397a195619421536152a0526052653275a164a160a1a691a4916391a971a951a251a031503121303210a3975397a19561946453925321536152a052653275a1a971a951a451a25153416390a195719354914391a97190519031)) = box18909_9_gram232_run0 := by decide +kernel

private def box18909_9_gram232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram232_run0.bind (run row18909Orientation.signs 32 0xa051a031a397a195916250626152653260a1a971a9619261a051a031a621639021306120a2103210a397219692a5a1956194506261526052653260a1a691a9719261a9516451a0315031639021303210a3975397a195619421536152a0526052653275a164a160a1a691a491))).map Grid.toRows)
private def box18909_9_gram232_run32 : Option (Grid 12) := box18909_9_gram232_run32Rows.map Grid.ofRows
private theorem box18909_9_gram232_run32_eq : (box18909_9_gram232_run0.bind (run row18909Orientation.signs 32 0xa051a031a397a195916250626152653260a1a971a9619261a051a031a621639021306120a2103210a397219692a5a1956194506261526052653260a1a691a9719261a9516451a0315031639021303210a3975397a195619421536152a0526052653275a164a160a1a691a491)) = box18909_9_gram232_run32 := by decide +kernel

private def box18909_9_gram232_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram232_run32.bind (run row18909Orientation.signs 22 0xa051a031a397a195916250626152653260a1a971a9619261a051a031a621639021306120a2103210a3972196))).map Grid.toRows)
private def box18909_9_gram232_run64 : Option (Grid 12) := box18909_9_gram232_run64Rows.map Grid.ofRows
private theorem box18909_9_gram232_run64_eq : (box18909_9_gram232_run32.bind (run row18909Orientation.signs 22 0xa051a031a397a195916250626152653260a1a971a9619261a051a031a621639021306120a2103210a3972196)) = box18909_9_gram232_run64 := by decide +kernel

private theorem box18909_9_gram232_run : box18909_9_gram231_left.bind (run row18909Orientation.signs 86 0xa051a031a397a195916250626152653260a1a971a9619261a051a031a621639021306120a2103210a397219692a5a1956194506261526052653260a1a691a9719261a9516451a0315031639021303210a3975397a195619421536152a0526052653275a164a160a1a691a4916391a971a951a251a031503121303210a3975397a19561946453925321536152a052653275a1a971a951a451a25153416390a195719354914391a97190519031) = box18909_9_gram232_run64 :=
  run_from_eq row18909Orientation.signs 32 54 0xa051a031a397a195916250626152653260a1a971a9619261a051a031a621639021306120a2103210a397219692a5a1956194506261526052653260a1a691a9719261a9516451a0315031639021303210a3975397a195619421536152a0526052653275a164a160a1a691a4916391a971a951a251a031503121303210a3975397a19561946453925321536152a052653275a1a971a951a451a25153416390a195719354914391a97190519031 box18909_9_gram232_run0_eq (run_from_eq row18909Orientation.signs 32 22 0xa051a031a397a195916250626152653260a1a971a9619261a051a031a621639021306120a2103210a397219692a5a1956194506261526052653260a1a691a9719261a9516451a0315031639021303210a3975397a195619421536152a0526052653275a164a160a1a691a491 box18909_9_gram232_run32_eq (box18909_9_gram232_run64_eq))

def box18909_9_gram232 : Tree 12 := .close 86 0xa051a031a397a195916250626152653260a1a971a9619261a051a031a621639021306120a2103210a397219692a5a1956194506261526052653260a1a691a9719261a9516451a0315031639021303210a3975397a195619421536152a0526052653275a164a160a1a691a4916391a971a951a251a031503121303210a3975397a19561946453925321536152a052653275a1a971a951a451a25153416390a195719354914391a97190519031
private theorem box18909_9_gram232_checked : box18909_9_gram232.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram231_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram232_run (by decide +kernel)

private def box18909_9_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram231_right.bind (run row18909Orientation.signs 30 0x605265916051506261526532639160516390619460526451605150313210619464532153615265326391534163906194645354915391439190519031))).map Grid.toRows)
private def box18909_9_gram233_run0 : Option (Grid 12) := box18909_9_gram233_run0Rows.map Grid.ofRows
private theorem box18909_9_gram233_run0_eq : (box18909_9_gram231_right.bind (run row18909Orientation.signs 30 0x605265916051506261526532639160516390619460526451605150313210619464532153615265326391534163906194645354915391439190519031)) = box18909_9_gram233_run0 := by decide +kernel

private theorem box18909_9_gram233_run : box18909_9_gram231_right.bind (run row18909Orientation.signs 30 0x605265916051506261526532639160516390619460526451605150313210619464532153615265326391534163906194645354915391439190519031) = box18909_9_gram233_run0 :=
  box18909_9_gram233_run0_eq

def box18909_9_gram233 : Tree 12 := .close 30 0x605265916051506261526532639160516390619460526451605150313210619464532153615265326391534163906194645354915391439190519031
private theorem box18909_9_gram233_checked : box18909_9_gram233.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram231_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram233_run (by decide +kernel)

def box18909_9_gram231 : Tree 12 := .split 13 0xa195a97575a1a195a975653275a16390a0976395a19575937093 1 9 (97293721387601) box18909_9_gram232 box18909_9_gram233
private theorem box18909_9_gram231_checked : box18909_9_gram231.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram227_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram231_run box18909_9_gram231_left_eq box18909_9_gram231_right_eq box18909_9_gram232_checked box18909_9_gram233_checked

def box18909_9_gram227 : Tree 12 := .split 1 0x9031 5 9 (113945084254009) box18909_9_gram228 box18909_9_gram231
private theorem box18909_9_gram227_checked : box18909_9_gram227.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram223_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram227_run box18909_9_gram227_left_eq box18909_9_gram227_right_eq box18909_9_gram228_checked box18909_9_gram231_checked

def box18909_9_gram223 : Tree 12 := .split 5 0x75416594549143919051 3 9 (-92379220116637) box18909_9_gram224 box18909_9_gram227
private theorem box18909_9_gram223_checked : box18909_9_gram223.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram222_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram223_run box18909_9_gram223_left_eq box18909_9_gram223_right_eq box18909_9_gram224_checked box18909_9_gram227_checked

private def box18909_9_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram222_right.bind (run row18909Orientation.signs 32 0x653065106310619460949174645350626152605265326391903150314031619460946453653274915491539143919351435190515341903140316390639591746052749154914391935143519051534190315031719491746593749154915391439193519531))).map Grid.toRows)
private def box18909_9_gram234_run0 : Option (Grid 12) := box18909_9_gram234_run0Rows.map Grid.ofRows
private theorem box18909_9_gram234_run0_eq : (box18909_9_gram222_right.bind (run row18909Orientation.signs 32 0x653065106310619460949174645350626152605265326391903150314031619460946453653274915491539143919351435190515341903140316390639591746052749154914391935143519051534190315031719491746593749154915391439193519531)) = box18909_9_gram234_run0 := by decide +kernel

private def box18909_9_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram234_run0.bind (run row18909Orientation.signs 19 0x6530651063106194609491746453506261526052653263919031503140316194609464536532))).map Grid.toRows)
private def box18909_9_gram234_run32 : Option (Grid 12) := box18909_9_gram234_run32Rows.map Grid.ofRows
private theorem box18909_9_gram234_run32_eq : (box18909_9_gram234_run0.bind (run row18909Orientation.signs 19 0x6530651063106194609491746453506261526052653263919031503140316194609464536532)) = box18909_9_gram234_run32 := by decide +kernel

private theorem box18909_9_gram234_run : box18909_9_gram222_right.bind (run row18909Orientation.signs 51 0x653065106310619460949174645350626152605265326391903150314031619460946453653274915491539143919351435190515341903140316390639591746052749154914391935143519051534190315031719491746593749154915391439193519531) = box18909_9_gram234_run32 :=
  run_from_eq row18909Orientation.signs 32 19 0x653065106310619460949174645350626152605265326391903150314031619460946453653274915491539143919351435190515341903140316390639591746052749154914391935143519051534190315031719491746593749154915391439193519531 box18909_9_gram234_run0_eq (box18909_9_gram234_run32_eq)

def box18909_9_gram234 : Tree 12 := .close 51 0x653065106310619460949174645350626152605265326391903150314031619460946453653274915491539143919351435190515341903140316390639591746052749154914391935143519051534190315031719491746593749154915391439193519531
private theorem box18909_9_gram234_checked : box18909_9_gram234.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram222_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram234_run (by decide +kernel)

def box18909_9_gram222 : Tree 12 := .split 0 0x0 1 9 (111150878002374) box18909_9_gram223 box18909_9_gram234
private theorem box18909_9_gram222_checked : box18909_9_gram222.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram216_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram222_run box18909_9_gram222_left_eq box18909_9_gram222_right_eq box18909_9_gram223_checked box18909_9_gram234_checked

def box18909_9_gram216 : Tree 12 := .split 1 0x6397 5 9 (96981885010838) box18909_9_gram217 box18909_9_gram222
theorem box18909_9_gram216_checked : box18909_9_gram216.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram215_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram216_run box18909_9_gram216_left_eq box18909_9_gram216_right_eq box18909_9_gram217_checked box18909_9_gram222_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
