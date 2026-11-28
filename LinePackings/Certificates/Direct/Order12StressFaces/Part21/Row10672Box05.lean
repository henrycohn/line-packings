module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10672Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10672Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10672 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10672_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10672Pattern row10672Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box10672_5_start : Option (Grid 12) := box10672_5_startRows.map Grid.ofRows
private theorem box10672_5_start_eq : (some (angleStart row10672Pattern row10672Cuts (205635062673177, 206004498580110))) = box10672_5_start := by decide +kernel

private def box10672_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_5_start.bind (run row10672Orientation.signs 8 0x21303210439190414031213042103210))).map Grid.toRows)
private def box10672_5_gram0_run0 : Option (Grid 12) := box10672_5_gram0_run0Rows.map Grid.ofRows
private theorem box10672_5_gram0_run0_eq : (box10672_5_start.bind (run row10672Orientation.signs 8 0x21303210439190414031213042103210)) = box10672_5_gram0_run0 := by decide +kernel

private theorem box10672_5_gram0_run : box10672_5_start.bind (run row10672Orientation.signs 8 0x21303210439190414031213042103210) = box10672_5_gram0_run0 :=
  box10672_5_gram0_run0_eq

private def box10672_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_5_gram0_run0 0 0 1 10 (114756288986714) false).map Grid.toRows)
private def box10672_5_gram0_left : Option (Grid 12) := box10672_5_gram0_leftRows.map Grid.ofRows
private theorem box10672_5_gram0_left_eq : splitChild? row10672Orientation.signs box10672_5_gram0_run0 0 0 1 10 (114756288986714) false = box10672_5_gram0_left := by decide +kernel

private def box10672_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_5_gram0_run0 0 0 1 10 (114756288986714) true).map Grid.toRows)
private def box10672_5_gram0_right : Option (Grid 12) := box10672_5_gram0_rightRows.map Grid.ofRows
private theorem box10672_5_gram0_right_eq : splitChild? row10672Orientation.signs box10672_5_gram0_run0 0 0 1 10 (114756288986714) true = box10672_5_gram0_right := by decide +kernel

private def box10672_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_5_gram0_left.bind (run row10672Orientation.signs 10 0x814343104031431064a886944031431064a84031))).map Grid.toRows)
private def box10672_5_gram1_run0 : Option (Grid 12) := box10672_5_gram1_run0Rows.map Grid.ofRows
private theorem box10672_5_gram1_run0_eq : (box10672_5_gram0_left.bind (run row10672Orientation.signs 10 0x814343104031431064a886944031431064a84031)) = box10672_5_gram1_run0 := by decide +kernel

private theorem box10672_5_gram1_run : box10672_5_gram0_left.bind (run row10672Orientation.signs 10 0x814343104031431064a886944031431064a84031) = box10672_5_gram1_run0 :=
  box10672_5_gram1_run0_eq

private def box10672_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_5_gram1_run0 0 0 1 8 (149741392734026) false).map Grid.toRows)
private def box10672_5_gram1_left : Option (Grid 12) := box10672_5_gram1_leftRows.map Grid.ofRows
private theorem box10672_5_gram1_left_eq : splitChild? row10672Orientation.signs box10672_5_gram1_run0 0 0 1 8 (149741392734026) false = box10672_5_gram1_left := by decide +kernel

private def box10672_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_5_gram1_run0 0 0 1 8 (149741392734026) true).map Grid.toRows)
private def box10672_5_gram1_right : Option (Grid 12) := box10672_5_gram1_rightRows.map Grid.ofRows
private theorem box10672_5_gram1_right_eq : splitChild? row10672Orientation.signs box10672_5_gram1_run0 0 0 1 8 (149741392734026) true = box10672_5_gram1_right := by decide +kernel

private def box10672_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_5_gram1_left.bind (run row10672Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10672_5_gram2_run0 : Option (Grid 12) := box10672_5_gram2_run0Rows.map Grid.ofRows
private theorem box10672_5_gram2_run0_eq : (box10672_5_gram1_left.bind (run row10672Orientation.signs 5 0x30414380804140314381)) = box10672_5_gram2_run0 := by decide +kernel

private theorem box10672_5_gram2_run : box10672_5_gram1_left.bind (run row10672Orientation.signs 5 0x30414380804140314381) = box10672_5_gram2_run0 :=
  box10672_5_gram2_run0_eq

def box10672_5_gram2 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10672_5_gram2_checked : box10672_5_gram2.checkToFrom row10672Orientation.signs (fun _ => false) box10672_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box10672_5_gram2_run (by decide +kernel)

private def box10672_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_5_gram1_right.bind (run row10672Orientation.signs 4 0x7193a79161979184))).map Grid.toRows)
private def box10672_5_gram3_run0 : Option (Grid 12) := box10672_5_gram3_run0Rows.map Grid.ofRows
private theorem box10672_5_gram3_run0_eq : (box10672_5_gram1_right.bind (run row10672Orientation.signs 4 0x7193a79161979184)) = box10672_5_gram3_run0 := by decide +kernel

private theorem box10672_5_gram3_run : box10672_5_gram1_right.bind (run row10672Orientation.signs 4 0x7193a79161979184) = box10672_5_gram3_run0 :=
  box10672_5_gram3_run0_eq

private def box10672_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_5_gram3_run0 0 0 1 10 (69132184190016) false).map Grid.toRows)
private def box10672_5_gram3_left : Option (Grid 12) := box10672_5_gram3_leftRows.map Grid.ofRows
private theorem box10672_5_gram3_left_eq : splitChild? row10672Orientation.signs box10672_5_gram3_run0 0 0 1 10 (69132184190016) false = box10672_5_gram3_left := by decide +kernel

private def box10672_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_5_gram3_run0 0 0 1 10 (69132184190016) true).map Grid.toRows)
private def box10672_5_gram3_right : Option (Grid 12) := box10672_5_gram3_rightRows.map Grid.ofRows
private theorem box10672_5_gram3_right_eq : splitChild? row10672Orientation.signs box10672_5_gram3_run0 0 0 1 10 (69132184190016) true = box10672_5_gram3_right := by decide +kernel

private def box10672_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_5_gram3_left.bind (run row10672Orientation.signs 10 0xa271723121303210217672a161a961a464a9a971))).map Grid.toRows)
private def box10672_5_gram4_run0 : Option (Grid 12) := box10672_5_gram4_run0Rows.map Grid.ofRows
private theorem box10672_5_gram4_run0_eq : (box10672_5_gram3_left.bind (run row10672Orientation.signs 10 0xa271723121303210217672a161a961a464a9a971)) = box10672_5_gram4_run0 := by decide +kernel

private theorem box10672_5_gram4_run : box10672_5_gram3_left.bind (run row10672Orientation.signs 10 0xa271723121303210217672a161a961a464a9a971) = box10672_5_gram4_run0 :=
  box10672_5_gram4_run0_eq

def box10672_5_gram4 : Tree 12 := .close 10 0xa271723121303210217672a161a961a464a9a971
private theorem box10672_5_gram4_checked : box10672_5_gram4.checkToFrom row10672Orientation.signs (fun _ => false) box10672_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box10672_5_gram4_run (by decide +kernel)

private def box10672_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_5_gram3_right.bind (run row10672Orientation.signs 4 0x61a4a791a971a041))).map Grid.toRows)
private def box10672_5_gram5_run0 : Option (Grid 12) := box10672_5_gram5_run0Rows.map Grid.ofRows
private theorem box10672_5_gram5_run0_eq : (box10672_5_gram3_right.bind (run row10672Orientation.signs 4 0x61a4a791a971a041)) = box10672_5_gram5_run0 := by decide +kernel

private theorem box10672_5_gram5_run : box10672_5_gram3_right.bind (run row10672Orientation.signs 4 0x61a4a791a971a041) = box10672_5_gram5_run0 :=
  box10672_5_gram5_run0_eq

private def box10672_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_5_gram5_run0 0 0 1 8 (177872945657068) false).map Grid.toRows)
private def box10672_5_gram5_left : Option (Grid 12) := box10672_5_gram5_leftRows.map Grid.ofRows
private theorem box10672_5_gram5_left_eq : splitChild? row10672Orientation.signs box10672_5_gram5_run0 0 0 1 8 (177872945657068) false = box10672_5_gram5_left := by decide +kernel

private def box10672_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_5_gram5_run0 0 0 1 8 (177872945657068) true).map Grid.toRows)
private def box10672_5_gram5_right : Option (Grid 12) := box10672_5_gram5_rightRows.map Grid.ofRows
private theorem box10672_5_gram5_right_eq : splitChild? row10672Orientation.signs box10672_5_gram5_run0 0 0 1 8 (177872945657068) true = box10672_5_gram5_right := by decide +kernel

private def box10672_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_5_gram5_left.bind (run row10672Orientation.signs 29 0x90629231903132a060a886949384a391a971649774937193749143109384a3414031431071937483a79187914391a971403191844381a0818031))).map Grid.toRows)
private def box10672_5_gram6_run0 : Option (Grid 12) := box10672_5_gram6_run0Rows.map Grid.ofRows
private theorem box10672_5_gram6_run0_eq : (box10672_5_gram5_left.bind (run row10672Orientation.signs 29 0x90629231903132a060a886949384a391a971649774937193749143109384a3414031431071937483a79187914391a971403191844381a0818031)) = box10672_5_gram6_run0 := by decide +kernel

private theorem box10672_5_gram6_run : box10672_5_gram5_left.bind (run row10672Orientation.signs 29 0x90629231903132a060a886949384a391a971649774937193749143109384a3414031431071937483a79187914391a971403191844381a0818031) = box10672_5_gram6_run0 :=
  box10672_5_gram6_run0_eq

def box10672_5_gram6 : Tree 12 := .close 29 0x90629231903132a060a886949384a391a971649774937193749143109384a3414031431071937483a79187914391a971403191844381a0818031
private theorem box10672_5_gram6_checked : box10672_5_gram6.checkToFrom row10672Orientation.signs (fun _ => false) box10672_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box10672_5_gram6_run (by decide +kernel)

private def box10672_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_5_gram5_right.bind (run row10672Orientation.signs 28 0x90626032637192312130321021a961a76197a296a1947193a791a97192312130321061a921a997a6a296719392a1a791a971a94190319184))).map Grid.toRows)
private def box10672_5_gram7_run0 : Option (Grid 12) := box10672_5_gram7_run0Rows.map Grid.ofRows
private theorem box10672_5_gram7_run0_eq : (box10672_5_gram5_right.bind (run row10672Orientation.signs 28 0x90626032637192312130321021a961a76197a296a1947193a791a97192312130321061a921a997a6a296719392a1a791a971a94190319184)) = box10672_5_gram7_run0 := by decide +kernel

private theorem box10672_5_gram7_run : box10672_5_gram5_right.bind (run row10672Orientation.signs 28 0x90626032637192312130321021a961a76197a296a1947193a791a97192312130321061a921a997a6a296719392a1a791a971a94190319184) = box10672_5_gram7_run0 :=
  box10672_5_gram7_run0_eq

def box10672_5_gram7 : Tree 12 := .close 28 0x90626032637192312130321021a961a76197a296a1947193a791a97192312130321061a921a997a6a296719392a1a791a971a94190319184
private theorem box10672_5_gram7_checked : box10672_5_gram7.checkToFrom row10672Orientation.signs (fun _ => false) box10672_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box10672_5_gram7_run (by decide +kernel)

def box10672_5_gram5 : Tree 12 := .split 4 0x61a4a791a971a041 1 8 (177872945657068) box10672_5_gram6 box10672_5_gram7
private theorem box10672_5_gram5_checked : box10672_5_gram5.checkToFrom row10672Orientation.signs (fun _ => false) box10672_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box10672_5_gram5_run box10672_5_gram5_left_eq box10672_5_gram5_right_eq box10672_5_gram6_checked box10672_5_gram7_checked

def box10672_5_gram3 : Tree 12 := .split 4 0x7193a79161979184 1 10 (69132184190016) box10672_5_gram4 box10672_5_gram5
private theorem box10672_5_gram3_checked : box10672_5_gram3.checkToFrom row10672Orientation.signs (fun _ => false) box10672_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box10672_5_gram3_run box10672_5_gram3_left_eq box10672_5_gram3_right_eq box10672_5_gram4_checked box10672_5_gram5_checked

def box10672_5_gram1 : Tree 12 := .split 10 0x814343104031431064a886944031431064a84031 1 8 (149741392734026) box10672_5_gram2 box10672_5_gram3
private theorem box10672_5_gram1_checked : box10672_5_gram1.checkToFrom row10672Orientation.signs (fun _ => false) box10672_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box10672_5_gram1_run box10672_5_gram1_left_eq box10672_5_gram1_right_eq box10672_5_gram2_checked box10672_5_gram3_checked

private def box10672_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_5_gram0_right.bind (run row10672Orientation.signs 7 0x8143431040314310403143104031))).map Grid.toRows)
private def box10672_5_gram8_run0 : Option (Grid 12) := box10672_5_gram8_run0Rows.map Grid.ofRows
private theorem box10672_5_gram8_run0_eq : (box10672_5_gram0_right.bind (run row10672Orientation.signs 7 0x8143431040314310403143104031)) = box10672_5_gram8_run0 := by decide +kernel

private theorem box10672_5_gram8_run : box10672_5_gram0_right.bind (run row10672Orientation.signs 7 0x8143431040314310403143104031) = box10672_5_gram8_run0 :=
  box10672_5_gram8_run0_eq

private def box10672_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_5_gram8_run0 0 0 1 8 (149741392734026) false).map Grid.toRows)
private def box10672_5_gram8_left : Option (Grid 12) := box10672_5_gram8_leftRows.map Grid.ofRows
private theorem box10672_5_gram8_left_eq : splitChild? row10672Orientation.signs box10672_5_gram8_run0 0 0 1 8 (149741392734026) false = box10672_5_gram8_left := by decide +kernel

private def box10672_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_5_gram8_run0 0 0 1 8 (149741392734026) true).map Grid.toRows)
private def box10672_5_gram8_right : Option (Grid 12) := box10672_5_gram8_rightRows.map Grid.ofRows
private theorem box10672_5_gram8_right_eq : splitChild? row10672Orientation.signs box10672_5_gram8_run0 0 0 1 8 (149741392734026) true = box10672_5_gram8_right := by decide +kernel

private def box10672_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_5_gram8_left.bind (run row10672Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10672_5_gram9_run0 : Option (Grid 12) := box10672_5_gram9_run0Rows.map Grid.ofRows
private theorem box10672_5_gram9_run0_eq : (box10672_5_gram8_left.bind (run row10672Orientation.signs 5 0x30414380804140314381)) = box10672_5_gram9_run0 := by decide +kernel

private theorem box10672_5_gram9_run : box10672_5_gram8_left.bind (run row10672Orientation.signs 5 0x30414380804140314381) = box10672_5_gram9_run0 :=
  box10672_5_gram9_run0_eq

def box10672_5_gram9 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10672_5_gram9_checked : box10672_5_gram9.checkToFrom row10672Orientation.signs (fun _ => false) box10672_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box10672_5_gram9_run (by decide +kernel)

private def box10672_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_5_gram8_right.bind (run row10672Orientation.signs 3 0x403143919184))).map Grid.toRows)
private def box10672_5_gram10_run0 : Option (Grid 12) := box10672_5_gram10_run0Rows.map Grid.ofRows
private theorem box10672_5_gram10_run0_eq : (box10672_5_gram8_right.bind (run row10672Orientation.signs 3 0x403143919184)) = box10672_5_gram10_run0 := by decide +kernel

private theorem box10672_5_gram10_run : box10672_5_gram8_right.bind (run row10672Orientation.signs 3 0x403143919184) = box10672_5_gram10_run0 :=
  box10672_5_gram10_run0_eq

private def box10672_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_5_gram10_run0 0 0 1 10 (160380393783412) false).map Grid.toRows)
private def box10672_5_gram10_left : Option (Grid 12) := box10672_5_gram10_leftRows.map Grid.ofRows
private theorem box10672_5_gram10_left_eq : splitChild? row10672Orientation.signs box10672_5_gram10_run0 0 0 1 10 (160380393783412) false = box10672_5_gram10_left := by decide +kernel

private def box10672_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_5_gram10_run0 0 0 1 10 (160380393783412) true).map Grid.toRows)
private def box10672_5_gram10_right : Option (Grid 12) := box10672_5_gram10_rightRows.map Grid.ofRows
private theorem box10672_5_gram10_right_eq : splitChild? row10672Orientation.signs box10672_5_gram10_run0 0 0 1 10 (160380393783412) true = box10672_5_gram10_right := by decide +kernel

private def box10672_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_5_gram10_left.bind (run row10672Orientation.signs 5 0x43104031431040314310))).map Grid.toRows)
private def box10672_5_gram11_run0 : Option (Grid 12) := box10672_5_gram11_run0Rows.map Grid.ofRows
private theorem box10672_5_gram11_run0_eq : (box10672_5_gram10_left.bind (run row10672Orientation.signs 5 0x43104031431040314310)) = box10672_5_gram11_run0 := by decide +kernel

private theorem box10672_5_gram11_run : box10672_5_gram10_left.bind (run row10672Orientation.signs 5 0x43104031431040314310) = box10672_5_gram11_run0 :=
  box10672_5_gram11_run0_eq

private def box10672_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_5_gram11_run0 0 0 1 8 (177872945657068) false).map Grid.toRows)
private def box10672_5_gram11_left : Option (Grid 12) := box10672_5_gram11_leftRows.map Grid.ofRows
private theorem box10672_5_gram11_left_eq : splitChild? row10672Orientation.signs box10672_5_gram11_run0 0 0 1 8 (177872945657068) false = box10672_5_gram11_left := by decide +kernel

private def box10672_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_5_gram11_run0 0 0 1 8 (177872945657068) true).map Grid.toRows)
private def box10672_5_gram11_right : Option (Grid 12) := box10672_5_gram11_rightRows.map Grid.ofRows
private theorem box10672_5_gram11_right_eq : splitChild? row10672Orientation.signs box10672_5_gram11_run0 0 0 1 8 (177872945657068) true = box10672_5_gram11_right := by decide +kernel

private def box10672_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_5_gram11_left.bind (run row10672Orientation.signs 32 0x607363926092906232919231324021404310321060a84296217661a4869493847193709364a272919231403142a02140431061a8429693849084719364a29271403142a04310938471934391a081a0414031918443818031))).map Grid.toRows)
private def box10672_5_gram12_run0 : Option (Grid 12) := box10672_5_gram12_run0Rows.map Grid.ofRows
private theorem box10672_5_gram12_run0_eq : (box10672_5_gram11_left.bind (run row10672Orientation.signs 32 0x607363926092906232919231324021404310321060a84296217661a4869493847193709364a272919231403142a02140431061a8429693849084719364a29271403142a04310938471934391a081a0414031918443818031)) = box10672_5_gram12_run0 := by decide +kernel

private def box10672_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_5_gram12_run0.bind (run row10672Orientation.signs 12 0x607363926092906232919231324021404310321060a84296))).map Grid.toRows)
private def box10672_5_gram12_run32 : Option (Grid 12) := box10672_5_gram12_run32Rows.map Grid.ofRows
private theorem box10672_5_gram12_run32_eq : (box10672_5_gram12_run0.bind (run row10672Orientation.signs 12 0x607363926092906232919231324021404310321060a84296)) = box10672_5_gram12_run32 := by decide +kernel

private theorem box10672_5_gram12_run : box10672_5_gram11_left.bind (run row10672Orientation.signs 44 0x607363926092906232919231324021404310321060a84296217661a4869493847193709364a272919231403142a02140431061a8429693849084719364a29271403142a04310938471934391a081a0414031918443818031) = box10672_5_gram12_run32 :=
  run_from_eq row10672Orientation.signs 32 12 0x607363926092906232919231324021404310321060a84296217661a4869493847193709364a272919231403142a02140431061a8429693849084719364a29271403142a04310938471934391a081a0414031918443818031 box10672_5_gram12_run0_eq (box10672_5_gram12_run32_eq)

def box10672_5_gram12 : Tree 12 := .close 44 0x607363926092906232919231324021404310321060a84296217661a4869493847193709364a272919231403142a02140431061a8429693849084719364a29271403142a04310938471934391a081a0414031918443818031
private theorem box10672_5_gram12_checked : box10672_5_gram12.checkToFrom row10672Orientation.signs (fun _ => false) box10672_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box10672_5_gram12_run (by decide +kernel)

private def box10672_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_5_gram11_right.bind (run row10672Orientation.signs 1 0x9184))).map Grid.toRows)
private def box10672_5_gram13_run0 : Option (Grid 12) := box10672_5_gram13_run0Rows.map Grid.ofRows
private theorem box10672_5_gram13_run0_eq : (box10672_5_gram11_right.bind (run row10672Orientation.signs 1 0x9184)) = box10672_5_gram13_run0 := by decide +kernel

private theorem box10672_5_gram13_run : box10672_5_gram11_right.bind (run row10672Orientation.signs 1 0x9184) = box10672_5_gram13_run0 :=
  box10672_5_gram13_run0_eq

private def box10672_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_5_gram13_run0 0 0 1 10 (137568341385063) false).map Grid.toRows)
private def box10672_5_gram13_left : Option (Grid 12) := box10672_5_gram13_leftRows.map Grid.ofRows
private theorem box10672_5_gram13_left_eq : splitChild? row10672Orientation.signs box10672_5_gram13_run0 0 0 1 10 (137568341385063) false = box10672_5_gram13_left := by decide +kernel

private def box10672_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_5_gram13_run0 0 0 1 10 (137568341385063) true).map Grid.toRows)
private def box10672_5_gram13_right : Option (Grid 12) := box10672_5_gram13_rightRows.map Grid.ofRows
private theorem box10672_5_gram13_right_eq : splitChild? row10672Orientation.signs box10672_5_gram13_run0 0 0 1 10 (137568341385063) true = box10672_5_gram13_right := by decide +kernel

private def box10672_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_5_gram13_left.bind (run row10672Orientation.signs 6 0x312032a921a992a1a391a941))).map Grid.toRows)
private def box10672_5_gram14_run0 : Option (Grid 12) := box10672_5_gram14_run0Rows.map Grid.ofRows
private theorem box10672_5_gram14_run0_eq : (box10672_5_gram13_left.bind (run row10672Orientation.signs 6 0x312032a921a992a1a391a941)) = box10672_5_gram14_run0 := by decide +kernel

private theorem box10672_5_gram14_run : box10672_5_gram13_left.bind (run row10672Orientation.signs 6 0x312032a921a992a1a391a941) = box10672_5_gram14_run0 :=
  box10672_5_gram14_run0_eq

def box10672_5_gram14 : Tree 12 := .close 6 0x312032a921a992a1a391a941
private theorem box10672_5_gram14_checked : box10672_5_gram14.checkToFrom row10672Orientation.signs (fun _ => false) box10672_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box10672_5_gram14_run (by decide +kernel)

private def box10672_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_5_gram13_right.bind (run row10672Orientation.signs 7 0x312032a921a9a391a941a984a841))).map Grid.toRows)
private def box10672_5_gram15_run0 : Option (Grid 12) := box10672_5_gram15_run0Rows.map Grid.ofRows
private theorem box10672_5_gram15_run0_eq : (box10672_5_gram13_right.bind (run row10672Orientation.signs 7 0x312032a921a9a391a941a984a841)) = box10672_5_gram15_run0 := by decide +kernel

private theorem box10672_5_gram15_run : box10672_5_gram13_right.bind (run row10672Orientation.signs 7 0x312032a921a9a391a941a984a841) = box10672_5_gram15_run0 :=
  box10672_5_gram15_run0_eq

def box10672_5_gram15 : Tree 12 := .close 7 0x312032a921a9a391a941a984a841
private theorem box10672_5_gram15_checked : box10672_5_gram15.checkToFrom row10672Orientation.signs (fun _ => false) box10672_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box10672_5_gram15_run (by decide +kernel)

def box10672_5_gram13 : Tree 12 := .split 1 0x9184 1 10 (137568341385063) box10672_5_gram14 box10672_5_gram15
private theorem box10672_5_gram13_checked : box10672_5_gram13.checkToFrom row10672Orientation.signs (fun _ => false) box10672_5_gram11_right = true :=
  Tree.checkToFrom_split_eq box10672_5_gram13_run box10672_5_gram13_left_eq box10672_5_gram13_right_eq box10672_5_gram14_checked box10672_5_gram15_checked

def box10672_5_gram11 : Tree 12 := .split 5 0x43104031431040314310 1 8 (177872945657068) box10672_5_gram12 box10672_5_gram13
private theorem box10672_5_gram11_checked : box10672_5_gram11.checkToFrom row10672Orientation.signs (fun _ => false) box10672_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box10672_5_gram11_run box10672_5_gram11_left_eq box10672_5_gram11_right_eq box10672_5_gram12_checked box10672_5_gram13_checked

private theorem box10672_5_gram16_run : box10672_5_gram10_right.bind (run row10672Orientation.signs 0 0x0) = box10672_5_gram10_right :=
  run_from_zero row10672Orientation.signs 0 box10672_5_gram10_right

private def box10672_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_5_gram10_right 0 0 1 8 (177872945657068) false).map Grid.toRows)
private def box10672_5_gram16_left : Option (Grid 12) := box10672_5_gram16_leftRows.map Grid.ofRows
private theorem box10672_5_gram16_left_eq : splitChild? row10672Orientation.signs box10672_5_gram10_right 0 0 1 8 (177872945657068) false = box10672_5_gram16_left := by decide +kernel

private def box10672_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_5_gram10_right 0 0 1 8 (177872945657068) true).map Grid.toRows)
private def box10672_5_gram16_right : Option (Grid 12) := box10672_5_gram16_rightRows.map Grid.ofRows
private theorem box10672_5_gram16_right_eq : splitChild? row10672Orientation.signs box10672_5_gram10_right 0 0 1 8 (177872945657068) true = box10672_5_gram16_right := by decide +kernel

private def box10672_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_5_gram16_left.bind (run row10672Orientation.signs 16 0xa921213032a9938492a3a943a391a3414310403143104391a981403191844381))).map Grid.toRows)
private def box10672_5_gram17_run0 : Option (Grid 12) := box10672_5_gram17_run0Rows.map Grid.ofRows
private theorem box10672_5_gram17_run0_eq : (box10672_5_gram16_left.bind (run row10672Orientation.signs 16 0xa921213032a9938492a3a943a391a3414310403143104391a981403191844381)) = box10672_5_gram17_run0 := by decide +kernel

private theorem box10672_5_gram17_run : box10672_5_gram16_left.bind (run row10672Orientation.signs 16 0xa921213032a9938492a3a943a391a3414310403143104391a981403191844381) = box10672_5_gram17_run0 :=
  box10672_5_gram17_run0_eq

def box10672_5_gram17 : Tree 12 := .close 16 0xa921213032a9938492a3a943a391a3414310403143104391a981403191844381
private theorem box10672_5_gram17_checked : box10672_5_gram17.checkToFrom row10672Orientation.signs (fun _ => false) box10672_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box10672_5_gram17_run (by decide +kernel)

private def box10672_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_5_gram16_right.bind (run row10672Orientation.signs 7 0x51a4439190315198918443818031))).map Grid.toRows)
private def box10672_5_gram18_run0 : Option (Grid 12) := box10672_5_gram18_run0Rows.map Grid.ofRows
private theorem box10672_5_gram18_run0_eq : (box10672_5_gram16_right.bind (run row10672Orientation.signs 7 0x51a4439190315198918443818031)) = box10672_5_gram18_run0 := by decide +kernel

private theorem box10672_5_gram18_run : box10672_5_gram16_right.bind (run row10672Orientation.signs 7 0x51a4439190315198918443818031) = box10672_5_gram18_run0 :=
  box10672_5_gram18_run0_eq

private def box10672_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_5_gram18_run0 0 0 1 10 (183192446181761) false).map Grid.toRows)
private def box10672_5_gram18_left : Option (Grid 12) := box10672_5_gram18_leftRows.map Grid.ofRows
private theorem box10672_5_gram18_left_eq : splitChild? row10672Orientation.signs box10672_5_gram18_run0 0 0 1 10 (183192446181761) false = box10672_5_gram18_left := by decide +kernel

private def box10672_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_5_gram18_run0 0 0 1 10 (183192446181761) true).map Grid.toRows)
private def box10672_5_gram18_right : Option (Grid 12) := box10672_5_gram18_rightRows.map Grid.ofRows
private theorem box10672_5_gram18_right_eq : splitChild? row10672Orientation.signs box10672_5_gram18_run0 0 0 1 10 (183192446181761) true = box10672_5_gram18_right := by decide +kernel

private def box10672_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_5_gram18_left.bind (run row10672Orientation.signs 7 0x321032a921a992a3a391a941a981))).map Grid.toRows)
private def box10672_5_gram19_run0 : Option (Grid 12) := box10672_5_gram19_run0Rows.map Grid.ofRows
private theorem box10672_5_gram19_run0_eq : (box10672_5_gram18_left.bind (run row10672Orientation.signs 7 0x321032a921a992a3a391a941a981)) = box10672_5_gram19_run0 := by decide +kernel

private theorem box10672_5_gram19_run : box10672_5_gram18_left.bind (run row10672Orientation.signs 7 0x321032a921a992a3a391a941a981) = box10672_5_gram19_run0 :=
  box10672_5_gram19_run0_eq

def box10672_5_gram19 : Tree 12 := .close 7 0x321032a921a992a3a391a941a981
private theorem box10672_5_gram19_checked : box10672_5_gram19.checkToFrom row10672Orientation.signs (fun _ => false) box10672_5_gram18_left = true :=
  Tree.checkToFrom_close_eq box10672_5_gram19_run (by decide +kernel)

private def box10672_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_5_gram18_right.bind (run row10672Orientation.signs 15 0x925195219580213032a951a492a3a94350a2a391a981a541a341a0413210))).map Grid.toRows)
private def box10672_5_gram20_run0 : Option (Grid 12) := box10672_5_gram20_run0Rows.map Grid.ofRows
private theorem box10672_5_gram20_run0_eq : (box10672_5_gram18_right.bind (run row10672Orientation.signs 15 0x925195219580213032a951a492a3a94350a2a391a981a541a341a0413210)) = box10672_5_gram20_run0 := by decide +kernel

private theorem box10672_5_gram20_run : box10672_5_gram18_right.bind (run row10672Orientation.signs 15 0x925195219580213032a951a492a3a94350a2a391a981a541a341a0413210) = box10672_5_gram20_run0 :=
  box10672_5_gram20_run0_eq

def box10672_5_gram20 : Tree 12 := .close 15 0x925195219580213032a951a492a3a94350a2a391a981a541a341a0413210
private theorem box10672_5_gram20_checked : box10672_5_gram20.checkToFrom row10672Orientation.signs (fun _ => false) box10672_5_gram18_right = true :=
  Tree.checkToFrom_close_eq box10672_5_gram20_run (by decide +kernel)

def box10672_5_gram18 : Tree 12 := .split 7 0x51a4439190315198918443818031 1 10 (183192446181761) box10672_5_gram19 box10672_5_gram20
private theorem box10672_5_gram18_checked : box10672_5_gram18.checkToFrom row10672Orientation.signs (fun _ => false) box10672_5_gram16_right = true :=
  Tree.checkToFrom_split_eq box10672_5_gram18_run box10672_5_gram18_left_eq box10672_5_gram18_right_eq box10672_5_gram19_checked box10672_5_gram20_checked

def box10672_5_gram16 : Tree 12 := .split 0 0x0 1 8 (177872945657068) box10672_5_gram17 box10672_5_gram18
private theorem box10672_5_gram16_checked : box10672_5_gram16.checkToFrom row10672Orientation.signs (fun _ => false) box10672_5_gram10_right = true :=
  Tree.checkToFrom_split_eq box10672_5_gram16_run box10672_5_gram16_left_eq box10672_5_gram16_right_eq box10672_5_gram17_checked box10672_5_gram18_checked

def box10672_5_gram10 : Tree 12 := .split 3 0x403143919184 1 10 (160380393783412) box10672_5_gram11 box10672_5_gram16
private theorem box10672_5_gram10_checked : box10672_5_gram10.checkToFrom row10672Orientation.signs (fun _ => false) box10672_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box10672_5_gram10_run box10672_5_gram10_left_eq box10672_5_gram10_right_eq box10672_5_gram11_checked box10672_5_gram16_checked

def box10672_5_gram8 : Tree 12 := .split 7 0x8143431040314310403143104031 1 8 (149741392734026) box10672_5_gram9 box10672_5_gram10
private theorem box10672_5_gram8_checked : box10672_5_gram8.checkToFrom row10672Orientation.signs (fun _ => false) box10672_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box10672_5_gram8_run box10672_5_gram8_left_eq box10672_5_gram8_right_eq box10672_5_gram9_checked box10672_5_gram10_checked

def box10672_5_gram0 : Tree 12 := .split 8 0x21303210439190414031213042103210 1 10 (114756288986714) box10672_5_gram1 box10672_5_gram8
private theorem box10672_5_gram0_checked : box10672_5_gram0.checkToFrom row10672Orientation.signs (fun _ => false) box10672_5_start = true :=
  Tree.checkToFrom_split_eq box10672_5_gram0_run box10672_5_gram0_left_eq box10672_5_gram0_right_eq box10672_5_gram1_checked box10672_5_gram8_checked

def box10672_5 : CoherenceTree 12 := .box box10672_5_gram0

theorem box10672_5_checked : box10672_5.withAngles row10672Pattern row10672Orientation.signs row10672Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10672Pattern) (s := row10672Orientation.signs) (cuts := row10672Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box10672_5_gram0)
    box10672_5_start_eq box10672_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
