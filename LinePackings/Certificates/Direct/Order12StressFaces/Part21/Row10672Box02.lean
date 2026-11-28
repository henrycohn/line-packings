module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10672Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10672Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10672 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10672_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10672Pattern row10672Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box10672_2_start : Option (Grid 12) := box10672_2_startRows.map Grid.ofRows
private theorem box10672_2_start_eq : (some (angleStart row10672Pattern row10672Cuts (204526754952379, 204896190859312))) = box10672_2_start := by decide +kernel

private def box10672_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_2_start.bind (run row10672Orientation.signs 10 0x4031213043103210403121303210908343912130))).map Grid.toRows)
private def box10672_2_gram0_run0 : Option (Grid 12) := box10672_2_gram0_run0Rows.map Grid.ofRows
private theorem box10672_2_gram0_run0_eq : (box10672_2_start.bind (run row10672Orientation.signs 10 0x4031213043103210403121303210908343912130)) = box10672_2_gram0_run0 := by decide +kernel

private theorem box10672_2_gram0_run : box10672_2_start.bind (run row10672Orientation.signs 10 0x4031213043103210403121303210908343912130) = box10672_2_gram0_run0 :=
  box10672_2_gram0_run0_eq

private def box10672_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_2_gram0_run0 0 0 1 10 (112690954108126) false).map Grid.toRows)
private def box10672_2_gram0_left : Option (Grid 12) := box10672_2_gram0_leftRows.map Grid.ofRows
private theorem box10672_2_gram0_left_eq : splitChild? row10672Orientation.signs box10672_2_gram0_run0 0 0 1 10 (112690954108126) false = box10672_2_gram0_left := by decide +kernel

private def box10672_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_2_gram0_run0 0 0 1 10 (112690954108126) true).map Grid.toRows)
private def box10672_2_gram0_right : Option (Grid 12) := box10672_2_gram0_rightRows.map Grid.ofRows
private theorem box10672_2_gram0_right_eq : splitChild? row10672Orientation.signs box10672_2_gram0_run0 0 0 1 10 (112690954108126) true = box10672_2_gram0_right := by decide +kernel

private def box10672_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_2_gram0_left.bind (run row10672Orientation.signs 12 0x8143a791a971a04140314310403143104031431040314310))).map Grid.toRows)
private def box10672_2_gram1_run0 : Option (Grid 12) := box10672_2_gram1_run0Rows.map Grid.ofRows
private theorem box10672_2_gram1_run0_eq : (box10672_2_gram0_left.bind (run row10672Orientation.signs 12 0x8143a791a971a04140314310403143104031431040314310)) = box10672_2_gram1_run0 := by decide +kernel

private theorem box10672_2_gram1_run : box10672_2_gram0_left.bind (run row10672Orientation.signs 12 0x8143a791a971a04140314310403143104031431040314310) = box10672_2_gram1_run0 :=
  box10672_2_gram1_run0_eq

private def box10672_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_2_gram1_run0 0 0 1 8 (148356577894842) false).map Grid.toRows)
private def box10672_2_gram1_left : Option (Grid 12) := box10672_2_gram1_leftRows.map Grid.ofRows
private theorem box10672_2_gram1_left_eq : splitChild? row10672Orientation.signs box10672_2_gram1_run0 0 0 1 8 (148356577894842) false = box10672_2_gram1_left := by decide +kernel

private def box10672_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_2_gram1_run0 0 0 1 8 (148356577894842) true).map Grid.toRows)
private def box10672_2_gram1_right : Option (Grid 12) := box10672_2_gram1_rightRows.map Grid.ofRows
private theorem box10672_2_gram1_right_eq : splitChild? row10672Orientation.signs box10672_2_gram1_run0 0 0 1 8 (148356577894842) true = box10672_2_gram1_right := by decide +kernel

private def box10672_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_2_gram1_left.bind (run row10672Orientation.signs 12 0x8094906292a1a97180414031a1849184814360a24381a081))).map Grid.toRows)
private def box10672_2_gram2_run0 : Option (Grid 12) := box10672_2_gram2_run0Rows.map Grid.ofRows
private theorem box10672_2_gram2_run0_eq : (box10672_2_gram1_left.bind (run row10672Orientation.signs 12 0x8094906292a1a97180414031a1849184814360a24381a081)) = box10672_2_gram2_run0 := by decide +kernel

private theorem box10672_2_gram2_run : box10672_2_gram1_left.bind (run row10672Orientation.signs 12 0x8094906292a1a97180414031a1849184814360a24381a081) = box10672_2_gram2_run0 :=
  box10672_2_gram2_run0_eq

def box10672_2_gram2 : Tree 12 := .close 12 0x8094906292a1a97180414031a1849184814360a24381a081
private theorem box10672_2_gram2_checked : box10672_2_gram2.checkToFrom row10672Orientation.signs (fun _ => false) box10672_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box10672_2_gram2_run (by decide +kernel)

private def box10672_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_2_gram1_right.bind (run row10672Orientation.signs 2 0x71939184))).map Grid.toRows)
private def box10672_2_gram3_run0 : Option (Grid 12) := box10672_2_gram3_run0Rows.map Grid.ofRows
private theorem box10672_2_gram3_run0_eq : (box10672_2_gram1_right.bind (run row10672Orientation.signs 2 0x71939184)) = box10672_2_gram3_run0 := by decide +kernel

private theorem box10672_2_gram3_run : box10672_2_gram1_right.bind (run row10672Orientation.signs 2 0x71939184) = box10672_2_gram3_run0 :=
  box10672_2_gram3_run0_eq

private def box10672_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_2_gram3_run0 0 0 1 10 (66588335732533) false).map Grid.toRows)
private def box10672_2_gram3_left : Option (Grid 12) := box10672_2_gram3_leftRows.map Grid.ofRows
private theorem box10672_2_gram3_left_eq : splitChild? row10672Orientation.signs box10672_2_gram3_run0 0 0 1 10 (66588335732533) false = box10672_2_gram3_left := by decide +kernel

private def box10672_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_2_gram3_run0 0 0 1 10 (66588335732533) true).map Grid.toRows)
private def box10672_2_gram3_right : Option (Grid 12) := box10672_2_gram3_rightRows.map Grid.ofRows
private theorem box10672_2_gram3_right_eq : splitChild? row10672Orientation.signs box10672_2_gram3_run0 0 0 1 10 (66588335732533) true = box10672_2_gram3_right := by decide +kernel

private def box10672_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_2_gram3_left.bind (run row10672Orientation.signs 16 0x3291327172612130321061a7217661a464a964a86197719397a172a1a791a971))).map Grid.toRows)
private def box10672_2_gram4_run0 : Option (Grid 12) := box10672_2_gram4_run0Rows.map Grid.ofRows
private theorem box10672_2_gram4_run0_eq : (box10672_2_gram3_left.bind (run row10672Orientation.signs 16 0x3291327172612130321061a7217661a464a964a86197719397a172a1a791a971)) = box10672_2_gram4_run0 := by decide +kernel

private theorem box10672_2_gram4_run : box10672_2_gram3_left.bind (run row10672Orientation.signs 16 0x3291327172612130321061a7217661a464a964a86197719397a172a1a791a971) = box10672_2_gram4_run0 :=
  box10672_2_gram4_run0_eq

def box10672_2_gram4 : Tree 12 := .close 16 0x3291327172612130321061a7217661a464a964a86197719397a172a1a791a971
private theorem box10672_2_gram4_checked : box10672_2_gram4.checkToFrom row10672Orientation.signs (fun _ => false) box10672_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box10672_2_gram4_run (by decide +kernel)

private def box10672_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_2_gram3_right.bind (run row10672Orientation.signs 4 0xa971a791a971a041))).map Grid.toRows)
private def box10672_2_gram5_run0 : Option (Grid 12) := box10672_2_gram5_run0Rows.map Grid.ofRows
private theorem box10672_2_gram5_run0_eq : (box10672_2_gram3_right.bind (run row10672Orientation.signs 4 0xa971a791a971a041)) = box10672_2_gram5_run0 := by decide +kernel

private theorem box10672_2_gram5_run : box10672_2_gram3_right.bind (run row10672Orientation.signs 4 0xa971a791a971a041) = box10672_2_gram5_run0 :=
  box10672_2_gram5_run0_eq

private def box10672_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_2_gram5_run0 0 0 1 8 (176626384377077) false).map Grid.toRows)
private def box10672_2_gram5_left : Option (Grid 12) := box10672_2_gram5_leftRows.map Grid.ofRows
private theorem box10672_2_gram5_left_eq : splitChild? row10672Orientation.signs box10672_2_gram5_run0 0 0 1 8 (176626384377077) false = box10672_2_gram5_left := by decide +kernel

private def box10672_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_2_gram5_run0 0 0 1 8 (176626384377077) true).map Grid.toRows)
private def box10672_2_gram5_right : Option (Grid 12) := box10672_2_gram5_rightRows.map Grid.ofRows
private theorem box10672_2_gram5_right_eq : splitChild? row10672Orientation.signs box10672_2_gram5_run0 0 0 1 8 (176626384377077) true = box10672_2_gram5_right := by decide +kernel

private def box10672_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_2_gram5_left.bind (run row10672Orientation.signs 30 0x906292319031213060a8a89486949384a97132a043106497749371937491a391a971a3414031431093847193748387914391403191844381a0818031))).map Grid.toRows)
private def box10672_2_gram6_run0 : Option (Grid 12) := box10672_2_gram6_run0Rows.map Grid.ofRows
private theorem box10672_2_gram6_run0_eq : (box10672_2_gram5_left.bind (run row10672Orientation.signs 30 0x906292319031213060a8a89486949384a97132a043106497749371937491a391a971a3414031431093847193748387914391403191844381a0818031)) = box10672_2_gram6_run0 := by decide +kernel

private theorem box10672_2_gram6_run : box10672_2_gram5_left.bind (run row10672Orientation.signs 30 0x906292319031213060a8a89486949384a97132a043106497749371937491a391a971a3414031431093847193748387914391403191844381a0818031) = box10672_2_gram6_run0 :=
  box10672_2_gram6_run0_eq

def box10672_2_gram6 : Tree 12 := .close 30 0x906292319031213060a8a89486949384a97132a043106497749371937491a391a971a3414031431093847193748387914391403191844381a0818031
private theorem box10672_2_gram6_checked : box10672_2_gram6.checkToFrom row10672Orientation.signs (fun _ => false) box10672_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box10672_2_gram6_run (by decide +kernel)

private def box10672_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_2_gram5_right.bind (run row10672Orientation.signs 21 0x9271726172312130321071a961a921a991a7619797a6a296a194719397a192a1a791a971a941a1949184))).map Grid.toRows)
private def box10672_2_gram7_run0 : Option (Grid 12) := box10672_2_gram7_run0Rows.map Grid.ofRows
private theorem box10672_2_gram7_run0_eq : (box10672_2_gram5_right.bind (run row10672Orientation.signs 21 0x9271726172312130321071a961a921a991a7619797a6a296a194719397a192a1a791a971a941a1949184)) = box10672_2_gram7_run0 := by decide +kernel

private theorem box10672_2_gram7_run : box10672_2_gram5_right.bind (run row10672Orientation.signs 21 0x9271726172312130321071a961a921a991a7619797a6a296a194719397a192a1a791a971a941a1949184) = box10672_2_gram7_run0 :=
  box10672_2_gram7_run0_eq

def box10672_2_gram7 : Tree 12 := .close 21 0x9271726172312130321071a961a921a991a7619797a6a296a194719397a192a1a791a971a941a1949184
private theorem box10672_2_gram7_checked : box10672_2_gram7.checkToFrom row10672Orientation.signs (fun _ => false) box10672_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box10672_2_gram7_run (by decide +kernel)

def box10672_2_gram5 : Tree 12 := .split 4 0xa971a791a971a041 1 8 (176626384377077) box10672_2_gram6 box10672_2_gram7
private theorem box10672_2_gram5_checked : box10672_2_gram5.checkToFrom row10672Orientation.signs (fun _ => false) box10672_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box10672_2_gram5_run box10672_2_gram5_left_eq box10672_2_gram5_right_eq box10672_2_gram6_checked box10672_2_gram7_checked

def box10672_2_gram3 : Tree 12 := .split 2 0x71939184 1 10 (66588335732533) box10672_2_gram4 box10672_2_gram5
private theorem box10672_2_gram3_checked : box10672_2_gram3.checkToFrom row10672Orientation.signs (fun _ => false) box10672_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box10672_2_gram3_run box10672_2_gram3_left_eq box10672_2_gram3_right_eq box10672_2_gram4_checked box10672_2_gram5_checked

def box10672_2_gram1 : Tree 12 := .split 12 0x8143a791a971a04140314310403143104031431040314310 1 8 (148356577894842) box10672_2_gram2 box10672_2_gram3
private theorem box10672_2_gram1_checked : box10672_2_gram1.checkToFrom row10672Orientation.signs (fun _ => false) box10672_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box10672_2_gram1_run box10672_2_gram1_left_eq box10672_2_gram1_right_eq box10672_2_gram2_checked box10672_2_gram3_checked

private def box10672_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_2_gram0_right.bind (run row10672Orientation.signs 6 0x431081434031431040314310))).map Grid.toRows)
private def box10672_2_gram8_run0 : Option (Grid 12) := box10672_2_gram8_run0Rows.map Grid.ofRows
private theorem box10672_2_gram8_run0_eq : (box10672_2_gram0_right.bind (run row10672Orientation.signs 6 0x431081434031431040314310)) = box10672_2_gram8_run0 := by decide +kernel

private theorem box10672_2_gram8_run : box10672_2_gram0_right.bind (run row10672Orientation.signs 6 0x431081434031431040314310) = box10672_2_gram8_run0 :=
  box10672_2_gram8_run0_eq

private def box10672_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_2_gram8_run0 0 0 1 8 (148356577894842) false).map Grid.toRows)
private def box10672_2_gram8_left : Option (Grid 12) := box10672_2_gram8_leftRows.map Grid.ofRows
private theorem box10672_2_gram8_left_eq : splitChild? row10672Orientation.signs box10672_2_gram8_run0 0 0 1 8 (148356577894842) false = box10672_2_gram8_left := by decide +kernel

private def box10672_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_2_gram8_run0 0 0 1 8 (148356577894842) true).map Grid.toRows)
private def box10672_2_gram8_right : Option (Grid 12) := box10672_2_gram8_rightRows.map Grid.ofRows
private theorem box10672_2_gram8_right_eq : splitChild? row10672Orientation.signs box10672_2_gram8_run0 0 0 1 8 (148356577894842) true = box10672_2_gram8_right := by decide +kernel

private def box10672_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_2_gram8_left.bind (run row10672Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10672_2_gram9_run0 : Option (Grid 12) := box10672_2_gram9_run0Rows.map Grid.ofRows
private theorem box10672_2_gram9_run0_eq : (box10672_2_gram8_left.bind (run row10672Orientation.signs 5 0x30414380804140314381)) = box10672_2_gram9_run0 := by decide +kernel

private theorem box10672_2_gram9_run : box10672_2_gram8_left.bind (run row10672Orientation.signs 5 0x30414380804140314381) = box10672_2_gram9_run0 :=
  box10672_2_gram9_run0_eq

def box10672_2_gram9 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10672_2_gram9_checked : box10672_2_gram9.checkToFrom row10672Orientation.signs (fun _ => false) box10672_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box10672_2_gram9_run (by decide +kernel)

private def box10672_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_2_gram8_right.bind (run row10672Orientation.signs 2 0x71939184))).map Grid.toRows)
private def box10672_2_gram10_run0 : Option (Grid 12) := box10672_2_gram10_run0Rows.map Grid.ofRows
private theorem box10672_2_gram10_run0_eq : (box10672_2_gram8_right.bind (run row10672Orientation.signs 2 0x71939184)) = box10672_2_gram10_run0 := by decide +kernel

private theorem box10672_2_gram10_run : box10672_2_gram8_right.bind (run row10672Orientation.signs 2 0x71939184) = box10672_2_gram10_run0 :=
  box10672_2_gram10_run0_eq

private def box10672_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_2_gram10_run0 0 0 1 10 (158793572483719) false).map Grid.toRows)
private def box10672_2_gram10_left : Option (Grid 12) := box10672_2_gram10_leftRows.map Grid.ofRows
private theorem box10672_2_gram10_left_eq : splitChild? row10672Orientation.signs box10672_2_gram10_run0 0 0 1 10 (158793572483719) false = box10672_2_gram10_left := by decide +kernel

private def box10672_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_2_gram10_run0 0 0 1 10 (158793572483719) true).map Grid.toRows)
private def box10672_2_gram10_right : Option (Grid 12) := box10672_2_gram10_rightRows.map Grid.ofRows
private theorem box10672_2_gram10_right_eq : splitChild? row10672Orientation.signs box10672_2_gram10_run0 0 0 1 10 (158793572483719) true = box10672_2_gram10_right := by decide +kernel

private theorem box10672_2_gram11_run : box10672_2_gram10_left.bind (run row10672Orientation.signs 0 0x0) = box10672_2_gram10_left :=
  run_from_zero row10672Orientation.signs 0 box10672_2_gram10_left

private def box10672_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_2_gram10_left 0 0 1 8 (176626384377077) false).map Grid.toRows)
private def box10672_2_gram11_left : Option (Grid 12) := box10672_2_gram11_leftRows.map Grid.ofRows
private theorem box10672_2_gram11_left_eq : splitChild? row10672Orientation.signs box10672_2_gram10_left 0 0 1 8 (176626384377077) false = box10672_2_gram11_left := by decide +kernel

private def box10672_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_2_gram10_left 0 0 1 8 (176626384377077) true).map Grid.toRows)
private def box10672_2_gram11_right : Option (Grid 12) := box10672_2_gram11_rightRows.map Grid.ofRows
private theorem box10672_2_gram11_right_eq : splitChild? row10672Orientation.signs box10672_2_gram10_left 0 0 1 8 (176626384377077) true = box10672_2_gram11_right := by decide +kernel

private def box10672_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_2_gram11_left.bind (run row10672Orientation.signs 27 0x31203276217661a463949384719364a27291927142a02140431061a8429664a29271403142a043104391a081a0414031918443818031))).map Grid.toRows)
private def box10672_2_gram12_run0 : Option (Grid 12) := box10672_2_gram12_run0Rows.map Grid.ofRows
private theorem box10672_2_gram12_run0_eq : (box10672_2_gram11_left.bind (run row10672Orientation.signs 27 0x31203276217661a463949384719364a27291927142a02140431061a8429664a29271403142a043104391a081a0414031918443818031)) = box10672_2_gram12_run0 := by decide +kernel

private theorem box10672_2_gram12_run : box10672_2_gram11_left.bind (run row10672Orientation.signs 27 0x31203276217661a463949384719364a27291927142a02140431061a8429664a29271403142a043104391a081a0414031918443818031) = box10672_2_gram12_run0 :=
  box10672_2_gram12_run0_eq

def box10672_2_gram12 : Tree 12 := .close 27 0x31203276217661a463949384719364a27291927142a02140431061a8429664a29271403142a043104391a081a0414031918443818031
private theorem box10672_2_gram12_checked : box10672_2_gram12.checkToFrom row10672Orientation.signs (fun _ => false) box10672_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box10672_2_gram12_run (by decide +kernel)

private def box10672_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_2_gram11_right.bind (run row10672Orientation.signs 3 0x7193a7919184))).map Grid.toRows)
private def box10672_2_gram13_run0 : Option (Grid 12) := box10672_2_gram13_run0Rows.map Grid.ofRows
private theorem box10672_2_gram13_run0_eq : (box10672_2_gram11_right.bind (run row10672Orientation.signs 3 0x7193a7919184)) = box10672_2_gram13_run0 := by decide +kernel

private theorem box10672_2_gram13_run : box10672_2_gram11_right.bind (run row10672Orientation.signs 3 0x7193a7919184) = box10672_2_gram13_run0 :=
  box10672_2_gram13_run0_eq

private def box10672_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_2_gram13_run0 0 0 1 10 (135742263295922) false).map Grid.toRows)
private def box10672_2_gram13_left : Option (Grid 12) := box10672_2_gram13_leftRows.map Grid.ofRows
private theorem box10672_2_gram13_left_eq : splitChild? row10672Orientation.signs box10672_2_gram13_run0 0 0 1 10 (135742263295922) false = box10672_2_gram13_left := by decide +kernel

private def box10672_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_2_gram13_run0 0 0 1 10 (135742263295922) true).map Grid.toRows)
private def box10672_2_gram13_right : Option (Grid 12) := box10672_2_gram13_rightRows.map Grid.ofRows
private theorem box10672_2_gram13_right_eq : splitChild? row10672Orientation.signs box10672_2_gram13_run0 0 0 1 10 (135742263295922) true = box10672_2_gram13_right := by decide +kernel

private def box10672_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_2_gram13_left.bind (run row10672Orientation.signs 6 0xa197a194719397a1a971a941))).map Grid.toRows)
private def box10672_2_gram14_run0 : Option (Grid 12) := box10672_2_gram14_run0Rows.map Grid.ofRows
private theorem box10672_2_gram14_run0_eq : (box10672_2_gram13_left.bind (run row10672Orientation.signs 6 0xa197a194719397a1a971a941)) = box10672_2_gram14_run0 := by decide +kernel

private theorem box10672_2_gram14_run : box10672_2_gram13_left.bind (run row10672Orientation.signs 6 0xa197a194719397a1a971a941) = box10672_2_gram14_run0 :=
  box10672_2_gram14_run0_eq

def box10672_2_gram14 : Tree 12 := .close 6 0xa197a194719397a1a971a941
private theorem box10672_2_gram14_checked : box10672_2_gram14.checkToFrom row10672Orientation.signs (fun _ => false) box10672_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box10672_2_gram14_run (by decide +kernel)

private def box10672_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_2_gram13_right.bind (run row10672Orientation.signs 8 0x321032a921a9a397a391a941a981a841))).map Grid.toRows)
private def box10672_2_gram15_run0 : Option (Grid 12) := box10672_2_gram15_run0Rows.map Grid.ofRows
private theorem box10672_2_gram15_run0_eq : (box10672_2_gram13_right.bind (run row10672Orientation.signs 8 0x321032a921a9a397a391a941a981a841)) = box10672_2_gram15_run0 := by decide +kernel

private theorem box10672_2_gram15_run : box10672_2_gram13_right.bind (run row10672Orientation.signs 8 0x321032a921a9a397a391a941a981a841) = box10672_2_gram15_run0 :=
  box10672_2_gram15_run0_eq

def box10672_2_gram15 : Tree 12 := .close 8 0x321032a921a9a397a391a941a981a841
private theorem box10672_2_gram15_checked : box10672_2_gram15.checkToFrom row10672Orientation.signs (fun _ => false) box10672_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box10672_2_gram15_run (by decide +kernel)

def box10672_2_gram13 : Tree 12 := .split 3 0x7193a7919184 1 10 (135742263295922) box10672_2_gram14 box10672_2_gram15
private theorem box10672_2_gram13_checked : box10672_2_gram13.checkToFrom row10672Orientation.signs (fun _ => false) box10672_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box10672_2_gram13_run box10672_2_gram13_left_eq box10672_2_gram13_right_eq box10672_2_gram14_checked box10672_2_gram15_checked

def box10672_2_gram11 : Tree 12 := .split 0 0x0 1 8 (176626384377077) box10672_2_gram12 box10672_2_gram13
private theorem box10672_2_gram11_checked : box10672_2_gram11.checkToFrom row10672Orientation.signs (fun _ => false) box10672_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box10672_2_gram11_run box10672_2_gram11_left_eq box10672_2_gram11_right_eq box10672_2_gram12_checked box10672_2_gram13_checked

private def box10672_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_2_gram10_right.bind (run row10672Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box10672_2_gram16_run0 : Option (Grid 12) := box10672_2_gram16_run0Rows.map Grid.ofRows
private theorem box10672_2_gram16_run0_eq : (box10672_2_gram10_right.bind (run row10672Orientation.signs 2 0x51a4a041)) = box10672_2_gram16_run0 := by decide +kernel

private theorem box10672_2_gram16_run : box10672_2_gram10_right.bind (run row10672Orientation.signs 2 0x51a4a041) = box10672_2_gram16_run0 :=
  box10672_2_gram16_run0_eq

private def box10672_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_2_gram16_run0 0 0 1 8 (176626384377077) false).map Grid.toRows)
private def box10672_2_gram16_left : Option (Grid 12) := box10672_2_gram16_leftRows.map Grid.ofRows
private theorem box10672_2_gram16_left_eq : splitChild? row10672Orientation.signs box10672_2_gram16_run0 0 0 1 8 (176626384377077) false = box10672_2_gram16_left := by decide +kernel

private def box10672_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_2_gram16_run0 0 0 1 8 (176626384377077) true).map Grid.toRows)
private def box10672_2_gram16_right : Option (Grid 12) := box10672_2_gram16_rightRows.map Grid.ofRows
private theorem box10672_2_gram16_right_eq : splitChild? row10672Orientation.signs box10672_2_gram16_run0 0 0 1 8 (176626384377077) true = box10672_2_gram16_right := by decide +kernel

private def box10672_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_2_gram16_left.bind (run row10672Orientation.signs 15 0x312032a921a9938492a3a943a391a3414310938440314391a98191844381))).map Grid.toRows)
private def box10672_2_gram17_run0 : Option (Grid 12) := box10672_2_gram17_run0Rows.map Grid.ofRows
private theorem box10672_2_gram17_run0_eq : (box10672_2_gram16_left.bind (run row10672Orientation.signs 15 0x312032a921a9938492a3a943a391a3414310938440314391a98191844381)) = box10672_2_gram17_run0 := by decide +kernel

private theorem box10672_2_gram17_run : box10672_2_gram16_left.bind (run row10672Orientation.signs 15 0x312032a921a9938492a3a943a391a3414310938440314391a98191844381) = box10672_2_gram17_run0 :=
  box10672_2_gram17_run0_eq

def box10672_2_gram17 : Tree 12 := .close 15 0x312032a921a9938492a3a943a391a3414310938440314391a98191844381
private theorem box10672_2_gram17_checked : box10672_2_gram17.checkToFrom row10672Orientation.signs (fun _ => false) box10672_2_gram16_left = true :=
  Tree.checkToFrom_close_eq box10672_2_gram17_run (by decide +kernel)

private def box10672_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_2_gram16_right.bind (run row10672Orientation.signs 29 0xa941a931a394a194a932923121303210219792717251213032102197759192717251a34121a051a471937591a3914391a54151989184a9814381))).map Grid.toRows)
private def box10672_2_gram18_run0 : Option (Grid 12) := box10672_2_gram18_run0Rows.map Grid.ofRows
private theorem box10672_2_gram18_run0_eq : (box10672_2_gram16_right.bind (run row10672Orientation.signs 29 0xa941a931a394a194a932923121303210219792717251213032102197759192717251a34121a051a471937591a3914391a54151989184a9814381)) = box10672_2_gram18_run0 := by decide +kernel

private theorem box10672_2_gram18_run : box10672_2_gram16_right.bind (run row10672Orientation.signs 29 0xa941a931a394a194a932923121303210219792717251213032102197759192717251a34121a051a471937591a3914391a54151989184a9814381) = box10672_2_gram18_run0 :=
  box10672_2_gram18_run0_eq

def box10672_2_gram18 : Tree 12 := .close 29 0xa941a931a394a194a932923121303210219792717251213032102197759192717251a34121a051a471937591a3914391a54151989184a9814381
private theorem box10672_2_gram18_checked : box10672_2_gram18.checkToFrom row10672Orientation.signs (fun _ => false) box10672_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box10672_2_gram18_run (by decide +kernel)

def box10672_2_gram16 : Tree 12 := .split 2 0x51a4a041 1 8 (176626384377077) box10672_2_gram17 box10672_2_gram18
private theorem box10672_2_gram16_checked : box10672_2_gram16.checkToFrom row10672Orientation.signs (fun _ => false) box10672_2_gram10_right = true :=
  Tree.checkToFrom_split_eq box10672_2_gram16_run box10672_2_gram16_left_eq box10672_2_gram16_right_eq box10672_2_gram17_checked box10672_2_gram18_checked

def box10672_2_gram10 : Tree 12 := .split 2 0x71939184 1 10 (158793572483719) box10672_2_gram11 box10672_2_gram16
private theorem box10672_2_gram10_checked : box10672_2_gram10.checkToFrom row10672Orientation.signs (fun _ => false) box10672_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box10672_2_gram10_run box10672_2_gram10_left_eq box10672_2_gram10_right_eq box10672_2_gram11_checked box10672_2_gram16_checked

def box10672_2_gram8 : Tree 12 := .split 6 0x431081434031431040314310 1 8 (148356577894842) box10672_2_gram9 box10672_2_gram10
private theorem box10672_2_gram8_checked : box10672_2_gram8.checkToFrom row10672Orientation.signs (fun _ => false) box10672_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box10672_2_gram8_run box10672_2_gram8_left_eq box10672_2_gram8_right_eq box10672_2_gram9_checked box10672_2_gram10_checked

def box10672_2_gram0 : Tree 12 := .split 10 0x4031213043103210403121303210908343912130 1 10 (112690954108126) box10672_2_gram1 box10672_2_gram8
private theorem box10672_2_gram0_checked : box10672_2_gram0.checkToFrom row10672Orientation.signs (fun _ => false) box10672_2_start = true :=
  Tree.checkToFrom_split_eq box10672_2_gram0_run box10672_2_gram0_left_eq box10672_2_gram0_right_eq box10672_2_gram1_checked box10672_2_gram8_checked

def box10672_2 : CoherenceTree 12 := .box box10672_2_gram0

theorem box10672_2_checked : box10672_2.withAngles row10672Pattern row10672Orientation.signs row10672Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10672Pattern) (s := row10672Orientation.signs) (cuts := row10672Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box10672_2_gram0)
    box10672_2_start_eq box10672_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
