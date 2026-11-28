module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box09.Bounds

/-! # Gram checks for row 29713 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29713_9_gram1_run : box29713_9_gram0_left.bind (run row29713Orientation.signs 0 0x0) = box29713_9_gram0_left :=
  run_from_zero row29713Orientation.signs 0 box29713_9_gram0_left

private def box29713_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_9_gram0_left 0 0 5 10 (-98184762146165) false).map Grid.toRows)
private def box29713_9_gram1_left : Option (Grid 12) := box29713_9_gram1_leftRows.map Grid.ofRows
private theorem box29713_9_gram1_left_eq : splitChild? row29713Orientation.signs box29713_9_gram0_left 0 0 5 10 (-98184762146165) false = box29713_9_gram1_left := by decide +kernel

private def box29713_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_9_gram0_left 0 0 5 10 (-98184762146165) true).map Grid.toRows)
private def box29713_9_gram1_right : Option (Grid 12) := box29713_9_gram1_rightRows.map Grid.ofRows
private theorem box29713_9_gram1_right_eq : splitChild? row29713Orientation.signs box29713_9_gram0_left 0 0 5 10 (-98184762146165) true = box29713_9_gram1_right := by decide +kernel

private def box29713_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram1_left.bind (run row29713Orientation.signs 3 0x50a752a6a275))).map Grid.toRows)
private def box29713_9_gram2_run0 : Option (Grid 12) := box29713_9_gram2_run0Rows.map Grid.ofRows
private theorem box29713_9_gram2_run0_eq : (box29713_9_gram1_left.bind (run row29713Orientation.signs 3 0x50a752a6a275)) = box29713_9_gram2_run0 := by decide +kernel

private theorem box29713_9_gram2_run : box29713_9_gram1_left.bind (run row29713Orientation.signs 3 0x50a752a6a275) = box29713_9_gram2_run0 :=
  box29713_9_gram2_run0_eq

private def box29713_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_9_gram2_run0 0 0 1 10 (71560407857695) false).map Grid.toRows)
private def box29713_9_gram2_left : Option (Grid 12) := box29713_9_gram2_leftRows.map Grid.ofRows
private theorem box29713_9_gram2_left_eq : splitChild? row29713Orientation.signs box29713_9_gram2_run0 0 0 1 10 (71560407857695) false = box29713_9_gram2_left := by decide +kernel

private def box29713_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_9_gram2_run0 0 0 1 10 (71560407857695) true).map Grid.toRows)
private def box29713_9_gram2_right : Option (Grid 12) := box29713_9_gram2_rightRows.map Grid.ofRows
private theorem box29713_9_gram2_right_eq : splitChild? row29713Orientation.signs box29713_9_gram2_run0 0 0 1 10 (71560407857695) true = box29713_9_gram2_right := by decide +kernel

private def box29713_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram2_left.bind (run row29713Orientation.signs 32 0x105353828352859183919581534150413290923095ba50bab0a985a681a4859494a183a143a1b0a140a1a891a451a541a931a031903195ba91a3a193a9b190a1a541a931))).map Grid.toRows)
private def box29713_9_gram3_run0 : Option (Grid 12) := box29713_9_gram3_run0Rows.map Grid.ofRows
private theorem box29713_9_gram3_run0_eq : (box29713_9_gram2_left.bind (run row29713Orientation.signs 32 0x105353828352859183919581534150413290923095ba50bab0a985a681a4859494a183a143a1b0a140a1a891a451a541a931a031903195ba91a3a193a9b190a1a541a931)) = box29713_9_gram3_run0 := by decide +kernel

private def box29713_9_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram3_run0.bind (run row29713Orientation.signs 2 0x10535382))).map Grid.toRows)
private def box29713_9_gram3_run32 : Option (Grid 12) := box29713_9_gram3_run32Rows.map Grid.ofRows
private theorem box29713_9_gram3_run32_eq : (box29713_9_gram3_run0.bind (run row29713Orientation.signs 2 0x10535382)) = box29713_9_gram3_run32 := by decide +kernel

private theorem box29713_9_gram3_run : box29713_9_gram2_left.bind (run row29713Orientation.signs 34 0x105353828352859183919581534150413290923095ba50bab0a985a681a4859494a183a143a1b0a140a1a891a451a541a931a031903195ba91a3a193a9b190a1a541a931) = box29713_9_gram3_run32 :=
  run_from_eq row29713Orientation.signs 32 2 0x105353828352859183919581534150413290923095ba50bab0a985a681a4859494a183a143a1b0a140a1a891a451a541a931a031903195ba91a3a193a9b190a1a541a931 box29713_9_gram3_run0_eq (box29713_9_gram3_run32_eq)

def box29713_9_gram3 : Tree 12 := .close 34 0x105353828352859183919581534150413290923095ba50bab0a985a681a4859494a183a143a1b0a140a1a891a451a541a931a031903195ba91a3a193a9b190a1a541a931
private theorem box29713_9_gram3_checked : box29713_9_gram3.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box29713_9_gram3_run (by decide +kernel)

private def box29713_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram2_right.bind (run row29713Orientation.signs 2 0xb6a5a541))).map Grid.toRows)
private def box29713_9_gram4_run0 : Option (Grid 12) := box29713_9_gram4_run0Rows.map Grid.ofRows
private theorem box29713_9_gram4_run0_eq : (box29713_9_gram2_right.bind (run row29713Orientation.signs 2 0xb6a5a541)) = box29713_9_gram4_run0 := by decide +kernel

private theorem box29713_9_gram4_run : box29713_9_gram2_right.bind (run row29713Orientation.signs 2 0xb6a5a541) = box29713_9_gram4_run0 :=
  box29713_9_gram4_run0_eq

private def box29713_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_9_gram4_run0 0 0 1 10 (93553163810495) false).map Grid.toRows)
private def box29713_9_gram4_left : Option (Grid 12) := box29713_9_gram4_leftRows.map Grid.ofRows
private theorem box29713_9_gram4_left_eq : splitChild? row29713Orientation.signs box29713_9_gram4_run0 0 0 1 10 (93553163810495) false = box29713_9_gram4_left := by decide +kernel

private def box29713_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_9_gram4_run0 0 0 1 10 (93553163810495) true).map Grid.toRows)
private def box29713_9_gram4_right : Option (Grid 12) := box29713_9_gram4_rightRows.map Grid.ofRows
private theorem box29713_9_gram4_right_eq : splitChild? row29713Orientation.signs box29713_9_gram4_run0 0 0 1 10 (93553163810495) true = box29713_9_gram4_right := by decide +kernel

private def box29713_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram4_left.bind (run row29713Orientation.signs 32 0x63baa874708280a140a1a470b38680a48594a874708294a180a140a1a47080a4a874708280a140a1a470839680a4a874708287b140a171a0a4707082948680a4a874b0a180a140a1a47096ba95bab3a9b075a874a8b187b140a19681b8615041a93171a0a47096bab6a561a5836491a3a9b140a1a451a541a931a031))).map Grid.toRows)
private def box29713_9_gram5_run0 : Option (Grid 12) := box29713_9_gram5_run0Rows.map Grid.ofRows
private theorem box29713_9_gram5_run0_eq : (box29713_9_gram4_left.bind (run row29713Orientation.signs 32 0x63baa874708280a140a1a470b38680a48594a874708294a180a140a1a47080a4a874708280a140a1a470839680a4a874708287b140a171a0a4707082948680a4a874b0a180a140a1a47096ba95bab3a9b075a874a8b187b140a19681b8615041a93171a0a47096bab6a561a5836491a3a9b140a1a451a541a931a031)) = box29713_9_gram5_run0 := by decide +kernel

private def box29713_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram5_run0.bind (run row29713Orientation.signs 30 0x63baa874708280a140a1a470b38680a48594a874708294a180a140a1a47080a4a874708280a140a1a470839680a4a874708287b140a171a0a4707082))).map Grid.toRows)
private def box29713_9_gram5_run32 : Option (Grid 12) := box29713_9_gram5_run32Rows.map Grid.ofRows
private theorem box29713_9_gram5_run32_eq : (box29713_9_gram5_run0.bind (run row29713Orientation.signs 30 0x63baa874708280a140a1a470b38680a48594a874708294a180a140a1a47080a4a874708280a140a1a470839680a4a874708287b140a171a0a4707082)) = box29713_9_gram5_run32 := by decide +kernel

private theorem box29713_9_gram5_run : box29713_9_gram4_left.bind (run row29713Orientation.signs 62 0x63baa874708280a140a1a470b38680a48594a874708294a180a140a1a47080a4a874708280a140a1a470839680a4a874708287b140a171a0a4707082948680a4a874b0a180a140a1a47096ba95bab3a9b075a874a8b187b140a19681b8615041a93171a0a47096bab6a561a5836491a3a9b140a1a451a541a931a031) = box29713_9_gram5_run32 :=
  run_from_eq row29713Orientation.signs 32 30 0x63baa874708280a140a1a470b38680a48594a874708294a180a140a1a47080a4a874708280a140a1a470839680a4a874708287b140a171a0a4707082948680a4a874b0a180a140a1a47096ba95bab3a9b075a874a8b187b140a19681b8615041a93171a0a47096bab6a561a5836491a3a9b140a1a451a541a931a031 box29713_9_gram5_run0_eq (box29713_9_gram5_run32_eq)

private def box29713_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_9_gram5_run32 0 0 5 10 (-114051574423764) false).map Grid.toRows)
private def box29713_9_gram5_left : Option (Grid 12) := box29713_9_gram5_leftRows.map Grid.ofRows
private theorem box29713_9_gram5_left_eq : splitChild? row29713Orientation.signs box29713_9_gram5_run32 0 0 5 10 (-114051574423764) false = box29713_9_gram5_left := by decide +kernel

private def box29713_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_9_gram5_run32 0 0 5 10 (-114051574423764) true).map Grid.toRows)
private def box29713_9_gram5_right : Option (Grid 12) := box29713_9_gram5_rightRows.map Grid.ofRows
private theorem box29713_9_gram5_right_eq : splitChild? row29713Orientation.signs box29713_9_gram5_run32 0 0 5 10 (-114051574423764) true = box29713_9_gram5_right := by decide +kernel

private def box29713_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram5_left.bind (run row29713Orientation.signs 8 0x854181b685a6b186b6a561a581a4a451))).map Grid.toRows)
private def box29713_9_gram6_run0 : Option (Grid 12) := box29713_9_gram6_run0Rows.map Grid.ofRows
private theorem box29713_9_gram6_run0_eq : (box29713_9_gram5_left.bind (run row29713Orientation.signs 8 0x854181b685a6b186b6a561a581a4a451)) = box29713_9_gram6_run0 := by decide +kernel

private theorem box29713_9_gram6_run : box29713_9_gram5_left.bind (run row29713Orientation.signs 8 0x854181b685a6b186b6a561a581a4a451) = box29713_9_gram6_run0 :=
  box29713_9_gram6_run0_eq

def box29713_9_gram6 : Tree 12 := .close 8 0x854181b685a6b186b6a561a581a4a451
private theorem box29713_9_gram6_checked : box29713_9_gram6.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box29713_9_gram6_run (by decide +kernel)

private def box29713_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram5_right.bind (run row29713Orientation.signs 32 0x819696b581548563854343a195415341a47095ba63ba839643969486b386a9b596b564b5b365708294a143a180a140a19681b8619541b4a0a47095ba63ba61b8b8a683969486b38664b5b6a5b4a5b3a561a5a874708294a180a140a1b4a0a470))).map Grid.toRows)
private def box29713_9_gram7_run0 : Option (Grid 12) := box29713_9_gram7_run0Rows.map Grid.ofRows
private theorem box29713_9_gram7_run0_eq : (box29713_9_gram5_right.bind (run row29713Orientation.signs 32 0x819696b581548563854343a195415341a47095ba63ba839643969486b386a9b596b564b5b365708294a143a180a140a19681b8619541b4a0a47095ba63ba61b8b8a683969486b38664b5b6a5b4a5b3a561a5a874708294a180a140a1b4a0a470)) = box29713_9_gram7_run0 := by decide +kernel

private def box29713_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram7_run0.bind (run row29713Orientation.signs 16 0x819696b581548563854343a195415341a47095ba63ba839643969486b386a9b5))).map Grid.toRows)
private def box29713_9_gram7_run32 : Option (Grid 12) := box29713_9_gram7_run32Rows.map Grid.ofRows
private theorem box29713_9_gram7_run32_eq : (box29713_9_gram7_run0.bind (run row29713Orientation.signs 16 0x819696b581548563854343a195415341a47095ba63ba839643969486b386a9b5)) = box29713_9_gram7_run32 := by decide +kernel

private theorem box29713_9_gram7_run : box29713_9_gram5_right.bind (run row29713Orientation.signs 48 0x819696b581548563854343a195415341a47095ba63ba839643969486b386a9b596b564b5b365708294a143a180a140a19681b8619541b4a0a47095ba63ba61b8b8a683969486b38664b5b6a5b4a5b3a561a5a874708294a180a140a1b4a0a470) = box29713_9_gram7_run32 :=
  run_from_eq row29713Orientation.signs 32 16 0x819696b581548563854343a195415341a47095ba63ba839643969486b386a9b596b564b5b365708294a143a180a140a19681b8619541b4a0a47095ba63ba61b8b8a683969486b38664b5b6a5b4a5b3a561a5a874708294a180a140a1b4a0a470 box29713_9_gram7_run0_eq (box29713_9_gram7_run32_eq)

def box29713_9_gram7 : Tree 12 := .close 48 0x819696b581548563854343a195415341a47095ba63ba839643969486b386a9b596b564b5b365708294a143a180a140a19681b8619541b4a0a47095ba63ba61b8b8a683969486b38664b5b6a5b4a5b3a561a5a874708294a180a140a1b4a0a470
private theorem box29713_9_gram7_checked : box29713_9_gram7.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box29713_9_gram7_run (by decide +kernel)

def box29713_9_gram5 : Tree 12 := .split 62 0x63baa874708280a140a1a470b38680a48594a874708294a180a140a1a47080a4a874708280a140a1a470839680a4a874708287b140a171a0a4707082948680a4a874b0a180a140a1a47096ba95bab3a9b075a874a8b187b140a19681b8615041a93171a0a47096bab6a561a5836491a3a9b140a1a451a541a931a031 5 10 (-114051574423764) box29713_9_gram6 box29713_9_gram7
private theorem box29713_9_gram5_checked : box29713_9_gram5.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box29713_9_gram5_run box29713_9_gram5_left_eq box29713_9_gram5_right_eq box29713_9_gram6_checked box29713_9_gram7_checked

private def box29713_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram4_right.bind (run row29713Orientation.signs 20 0x70647682876287b186b1b891b68176a071a060ba61b8b186b6a561a5b0a5b065b0a150a1a541a031))).map Grid.toRows)
private def box29713_9_gram8_run0 : Option (Grid 12) := box29713_9_gram8_run0Rows.map Grid.ofRows
private theorem box29713_9_gram8_run0_eq : (box29713_9_gram4_right.bind (run row29713Orientation.signs 20 0x70647682876287b186b1b891b68176a071a060ba61b8b186b6a561a5b0a5b065b0a150a1a541a031)) = box29713_9_gram8_run0 := by decide +kernel

private theorem box29713_9_gram8_run : box29713_9_gram4_right.bind (run row29713Orientation.signs 20 0x70647682876287b186b1b891b68176a071a060ba61b8b186b6a561a5b0a5b065b0a150a1a541a031) = box29713_9_gram8_run0 :=
  box29713_9_gram8_run0_eq

def box29713_9_gram8 : Tree 12 := .close 20 0x70647682876287b186b1b891b68176a071a060ba61b8b186b6a561a5b0a5b065b0a150a1a541a031
private theorem box29713_9_gram8_checked : box29713_9_gram8.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box29713_9_gram8_run (by decide +kernel)

def box29713_9_gram4 : Tree 12 := .split 2 0xb6a5a541 1 10 (93553163810495) box29713_9_gram5 box29713_9_gram8
private theorem box29713_9_gram4_checked : box29713_9_gram4.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box29713_9_gram4_run box29713_9_gram4_left_eq box29713_9_gram4_right_eq box29713_9_gram5_checked box29713_9_gram8_checked

def box29713_9_gram2 : Tree 12 := .split 3 0x50a752a6a275 1 10 (71560407857695) box29713_9_gram3 box29713_9_gram4
private theorem box29713_9_gram2_checked : box29713_9_gram2.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box29713_9_gram2_run box29713_9_gram2_left_eq box29713_9_gram2_right_eq box29713_9_gram3_checked box29713_9_gram4_checked

private theorem box29713_9_gram9_run : box29713_9_gram1_right.bind (run row29713Orientation.signs 0 0x0) = box29713_9_gram1_right :=
  run_from_zero row29713Orientation.signs 0 box29713_9_gram1_right

private def box29713_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_9_gram1_right 0 0 1 10 (71560407857695) false).map Grid.toRows)
private def box29713_9_gram9_left : Option (Grid 12) := box29713_9_gram9_leftRows.map Grid.ofRows
private theorem box29713_9_gram9_left_eq : splitChild? row29713Orientation.signs box29713_9_gram1_right 0 0 1 10 (71560407857695) false = box29713_9_gram9_left := by decide +kernel

private def box29713_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_9_gram1_right 0 0 1 10 (71560407857695) true).map Grid.toRows)
private def box29713_9_gram9_right : Option (Grid 12) := box29713_9_gram9_rightRows.map Grid.ofRows
private theorem box29713_9_gram9_right_eq : splitChild? row29713Orientation.signs box29713_9_gram1_right 0 0 1 10 (71560407857695) true = box29713_9_gram9_right := by decide +kernel

private def box29713_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram9_left.bind (run row29713Orientation.signs 19 0x40a7a093708287a180a140a1a891a451a931a031903171a0a47091a3a193a093a9b190a1a931))).map Grid.toRows)
private def box29713_9_gram10_run0 : Option (Grid 12) := box29713_9_gram10_run0Rows.map Grid.ofRows
private theorem box29713_9_gram10_run0_eq : (box29713_9_gram9_left.bind (run row29713Orientation.signs 19 0x40a7a093708287a180a140a1a891a451a931a031903171a0a47091a3a193a093a9b190a1a931)) = box29713_9_gram10_run0 := by decide +kernel

private theorem box29713_9_gram10_run : box29713_9_gram9_left.bind (run row29713Orientation.signs 19 0x40a7a093708287a180a140a1a891a451a931a031903171a0a47091a3a193a093a9b190a1a931) = box29713_9_gram10_run0 :=
  box29713_9_gram10_run0_eq

def box29713_9_gram10 : Tree 12 := .close 19 0x40a7a093708287a180a140a1a891a451a931a031903171a0a47091a3a193a093a9b190a1a931
private theorem box29713_9_gram10_checked : box29713_9_gram10.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box29713_9_gram10_run (by decide +kernel)

private theorem box29713_9_gram11_run : box29713_9_gram9_right.bind (run row29713Orientation.signs 0 0x0) = box29713_9_gram9_right :=
  run_from_zero row29713Orientation.signs 0 box29713_9_gram9_right

private def box29713_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_9_gram9_right 0 0 5 10 (-60751084504040) false).map Grid.toRows)
private def box29713_9_gram11_left : Option (Grid 12) := box29713_9_gram11_leftRows.map Grid.ofRows
private theorem box29713_9_gram11_left_eq : splitChild? row29713Orientation.signs box29713_9_gram9_right 0 0 5 10 (-60751084504040) false = box29713_9_gram11_left := by decide +kernel

private def box29713_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_9_gram9_right 0 0 5 10 (-60751084504040) true).map Grid.toRows)
private def box29713_9_gram11_right : Option (Grid 12) := box29713_9_gram11_rightRows.map Grid.ofRows
private theorem box29713_9_gram11_right_eq : splitChild? row29713Orientation.signs box29713_9_gram9_right 0 0 5 10 (-60751084504040) true = box29713_9_gram11_right := by decide +kernel

private theorem box29713_9_gram12_run : box29713_9_gram11_left.bind (run row29713Orientation.signs 0 0x0) = box29713_9_gram11_left :=
  run_from_zero row29713Orientation.signs 0 box29713_9_gram11_left

private def box29713_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_9_gram11_left 0 0 1 10 (93553163810495) false).map Grid.toRows)
private def box29713_9_gram12_left : Option (Grid 12) := box29713_9_gram12_leftRows.map Grid.ofRows
private theorem box29713_9_gram12_left_eq : splitChild? row29713Orientation.signs box29713_9_gram11_left 0 0 1 10 (93553163810495) false = box29713_9_gram12_left := by decide +kernel

private def box29713_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_9_gram11_left 0 0 1 10 (93553163810495) true).map Grid.toRows)
private def box29713_9_gram12_right : Option (Grid 12) := box29713_9_gram12_rightRows.map Grid.ofRows
private theorem box29713_9_gram12_right_eq : splitChild? row29713Orientation.signs box29713_9_gram11_left 0 0 1 10 (93553163810495) true = box29713_9_gram12_right := by decide +kernel

private def box29713_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram12_left.bind (run row29713Orientation.signs 32 0x85a6b165a87481547082a8b140a1b891a541a47085a661a5b16585a480a4a87481547082a8b140a1b891a541a470b8a685a6b6a561a585a481a480a4a8747082a8b140a1b891a541a470b16580a47082a8b1b891b1a561a581a480a4a874a8b140a1b891a541a47061a8b8a6b6a5b1a581a48594a8747082a8b194a180a140a1b891a541a47095bab8a6948664b5b4a5b1a581a4a8747082a9b1a8b180a140a1b8919681a541a931b4a0a47096bab6a5b1a561a581a480a4a87491a37082a9b1a8b180a140a1b891a541a470b1a580a4a874708287a180a140a1a541a47080a4a8747082b0a180a140a1a470b075a874a8b187b150a140a1504171a0a47040a1a451a931a031))).map Grid.toRows)
private def box29713_9_gram13_run0 : Option (Grid 12) := box29713_9_gram13_run0Rows.map Grid.ofRows
private theorem box29713_9_gram13_run0_eq : (box29713_9_gram12_left.bind (run row29713Orientation.signs 32 0x85a6b165a87481547082a8b140a1b891a541a47085a661a5b16585a480a4a87481547082a8b140a1b891a541a470b8a685a6b6a561a585a481a480a4a8747082a8b140a1b891a541a470b16580a47082a8b1b891b1a561a581a480a4a874a8b140a1b891a541a47061a8b8a6b6a5b1a581a48594a8747082a8b194a180a140a1b891a541a47095bab8a6948664b5b4a5b1a581a4a8747082a9b1a8b180a140a1b8919681a541a931b4a0a47096bab6a5b1a561a581a480a4a87491a37082a9b1a8b180a140a1b891a541a470b1a580a4a874708287a180a140a1a541a47080a4a8747082b0a180a140a1a470b075a874a8b187b150a140a1504171a0a47040a1a451a931a031)) = box29713_9_gram13_run0 := by decide +kernel

private def box29713_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram13_run0.bind (run row29713Orientation.signs 32 0x85a6b165a87481547082a8b140a1b891a541a47085a661a5b16585a480a4a87481547082a8b140a1b891a541a470b8a685a6b6a561a585a481a480a4a8747082a8b140a1b891a541a470b16580a47082a8b1b891b1a561a581a480a4a874a8b140a1b891a541a47061a8b8a6b6a5b1a581a48594a8747082a8b194a180a140a1b891a541a47095bab8a6948664b5b4a5b1a581a4a8747082a9b1a8b180a140a1b8919681a541a931b4a0a47096bab6a5b1a561a581a480a4a87491a37082a9b1a8b180a140a1))).map Grid.toRows)
private def box29713_9_gram13_run32 : Option (Grid 12) := box29713_9_gram13_run32Rows.map Grid.ofRows
private theorem box29713_9_gram13_run32_eq : (box29713_9_gram13_run0.bind (run row29713Orientation.signs 32 0x85a6b165a87481547082a8b140a1b891a541a47085a661a5b16585a480a4a87481547082a8b140a1b891a541a470b8a685a6b6a561a585a481a480a4a8747082a8b140a1b891a541a470b16580a47082a8b1b891b1a561a581a480a4a874a8b140a1b891a541a47061a8b8a6b6a5b1a581a48594a8747082a8b194a180a140a1b891a541a47095bab8a6948664b5b4a5b1a581a4a8747082a9b1a8b180a140a1b8919681a541a931b4a0a47096bab6a5b1a561a581a480a4a87491a37082a9b1a8b180a140a1)) = box29713_9_gram13_run32 := by decide +kernel

private def box29713_9_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram13_run32.bind (run row29713Orientation.signs 32 0x85a6b165a87481547082a8b140a1b891a541a47085a661a5b16585a480a4a87481547082a8b140a1b891a541a470b8a685a6b6a561a585a481a480a4a8747082a8b140a1b891a541a470b16580a47082a8b1b891b1a561a581a480a4a874a8b140a1b891a541a47061a8b8a6b6a5b1a581a48594a8747082a8b194a180a140a1b891a541a470))).map Grid.toRows)
private def box29713_9_gram13_run64 : Option (Grid 12) := box29713_9_gram13_run64Rows.map Grid.ofRows
private theorem box29713_9_gram13_run64_eq : (box29713_9_gram13_run32.bind (run row29713Orientation.signs 32 0x85a6b165a87481547082a8b140a1b891a541a47085a661a5b16585a480a4a87481547082a8b140a1b891a541a470b8a685a6b6a561a585a481a480a4a8747082a8b140a1b891a541a470b16580a47082a8b1b891b1a561a581a480a4a874a8b140a1b891a541a47061a8b8a6b6a5b1a581a48594a8747082a8b194a180a140a1b891a541a470)) = box29713_9_gram13_run64 := by decide +kernel

private def box29713_9_gram13_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram13_run64.bind (run row29713Orientation.signs 32 0x85a6b165a87481547082a8b140a1b891a541a47085a661a5b16585a480a4a87481547082a8b140a1b891a541a470b8a685a6b6a561a585a481a480a4a8747082a8b140a1b891))).map Grid.toRows)
private def box29713_9_gram13_run96 : Option (Grid 12) := box29713_9_gram13_run96Rows.map Grid.ofRows
private theorem box29713_9_gram13_run96_eq : (box29713_9_gram13_run64.bind (run row29713Orientation.signs 32 0x85a6b165a87481547082a8b140a1b891a541a47085a661a5b16585a480a4a87481547082a8b140a1b891a541a470b8a685a6b6a561a585a481a480a4a8747082a8b140a1b891)) = box29713_9_gram13_run96 := by decide +kernel

private def box29713_9_gram13_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram13_run96.bind (run row29713Orientation.signs 3 0x85a6b165a874))).map Grid.toRows)
private def box29713_9_gram13_run128 : Option (Grid 12) := box29713_9_gram13_run128Rows.map Grid.ofRows
private theorem box29713_9_gram13_run128_eq : (box29713_9_gram13_run96.bind (run row29713Orientation.signs 3 0x85a6b165a874)) = box29713_9_gram13_run128 := by decide +kernel

private theorem box29713_9_gram13_run : box29713_9_gram12_left.bind (run row29713Orientation.signs 131 0x85a6b165a87481547082a8b140a1b891a541a47085a661a5b16585a480a4a87481547082a8b140a1b891a541a470b8a685a6b6a561a585a481a480a4a8747082a8b140a1b891a541a470b16580a47082a8b1b891b1a561a581a480a4a874a8b140a1b891a541a47061a8b8a6b6a5b1a581a48594a8747082a8b194a180a140a1b891a541a47095bab8a6948664b5b4a5b1a581a4a8747082a9b1a8b180a140a1b8919681a541a931b4a0a47096bab6a5b1a561a581a480a4a87491a37082a9b1a8b180a140a1b891a541a470b1a580a4a874708287a180a140a1a541a47080a4a8747082b0a180a140a1a470b075a874a8b187b150a140a1504171a0a47040a1a451a931a031) = box29713_9_gram13_run128 :=
  run_from_eq row29713Orientation.signs 32 99 0x85a6b165a87481547082a8b140a1b891a541a47085a661a5b16585a480a4a87481547082a8b140a1b891a541a470b8a685a6b6a561a585a481a480a4a8747082a8b140a1b891a541a470b16580a47082a8b1b891b1a561a581a480a4a874a8b140a1b891a541a47061a8b8a6b6a5b1a581a48594a8747082a8b194a180a140a1b891a541a47095bab8a6948664b5b4a5b1a581a4a8747082a9b1a8b180a140a1b8919681a541a931b4a0a47096bab6a5b1a561a581a480a4a87491a37082a9b1a8b180a140a1b891a541a470b1a580a4a874708287a180a140a1a541a47080a4a8747082b0a180a140a1a470b075a874a8b187b150a140a1504171a0a47040a1a451a931a031 box29713_9_gram13_run0_eq (run_from_eq row29713Orientation.signs 32 67 0x85a6b165a87481547082a8b140a1b891a541a47085a661a5b16585a480a4a87481547082a8b140a1b891a541a470b8a685a6b6a561a585a481a480a4a8747082a8b140a1b891a541a470b16580a47082a8b1b891b1a561a581a480a4a874a8b140a1b891a541a47061a8b8a6b6a5b1a581a48594a8747082a8b194a180a140a1b891a541a47095bab8a6948664b5b4a5b1a581a4a8747082a9b1a8b180a140a1b8919681a541a931b4a0a47096bab6a5b1a561a581a480a4a87491a37082a9b1a8b180a140a1 box29713_9_gram13_run32_eq (run_from_eq row29713Orientation.signs 32 35 0x85a6b165a87481547082a8b140a1b891a541a47085a661a5b16585a480a4a87481547082a8b140a1b891a541a470b8a685a6b6a561a585a481a480a4a8747082a8b140a1b891a541a470b16580a47082a8b1b891b1a561a581a480a4a874a8b140a1b891a541a47061a8b8a6b6a5b1a581a48594a8747082a8b194a180a140a1b891a541a470 box29713_9_gram13_run64_eq (run_from_eq row29713Orientation.signs 32 3 0x85a6b165a87481547082a8b140a1b891a541a47085a661a5b16585a480a4a87481547082a8b140a1b891a541a470b8a685a6b6a561a585a481a480a4a8747082a8b140a1b891 box29713_9_gram13_run96_eq (box29713_9_gram13_run128_eq))))

private def box29713_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_9_gram13_run128 0 0 1 10 (82556785834095) false).map Grid.toRows)
private def box29713_9_gram13_left : Option (Grid 12) := box29713_9_gram13_leftRows.map Grid.ofRows
private theorem box29713_9_gram13_left_eq : splitChild? row29713Orientation.signs box29713_9_gram13_run128 0 0 1 10 (82556785834095) false = box29713_9_gram13_left := by decide +kernel

private def box29713_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_9_gram13_run128 0 0 1 10 (82556785834095) true).map Grid.toRows)
private def box29713_9_gram13_right : Option (Grid 12) := box29713_9_gram13_rightRows.map Grid.ofRows
private theorem box29713_9_gram13_right_eq : splitChild? row29713Orientation.signs box29713_9_gram13_run128 0 0 1 10 (82556785834095) true = box29713_9_gram13_right := by decide +kernel

private def box29713_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram13_left.bind (run row29713Orientation.signs 12 0xb8a686b5b8a5b6a585a4a874a8b1b8a1b891a451a541a470))).map Grid.toRows)
private def box29713_9_gram14_run0 : Option (Grid 12) := box29713_9_gram14_run0Rows.map Grid.ofRows
private theorem box29713_9_gram14_run0_eq : (box29713_9_gram13_left.bind (run row29713Orientation.signs 12 0xb8a686b5b8a5b6a585a4a874a8b1b8a1b891a451a541a470)) = box29713_9_gram14_run0 := by decide +kernel

private theorem box29713_9_gram14_run : box29713_9_gram13_left.bind (run row29713Orientation.signs 12 0xb8a686b5b8a5b6a585a4a874a8b1b8a1b891a451a541a470) = box29713_9_gram14_run0 :=
  box29713_9_gram14_run0_eq

def box29713_9_gram14 : Tree 12 := .close 12 0xb8a686b5b8a5b6a585a4a874a8b1b8a1b891a451a541a470
private theorem box29713_9_gram14_checked : box29713_9_gram14.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box29713_9_gram14_run (by decide +kernel)

private def box29713_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram13_right.bind (run row29713Orientation.signs 15 0x1063608286b180a1b89160bab6a5b1a561a581a4a874b0a1a451a541a031))).map Grid.toRows)
private def box29713_9_gram15_run0 : Option (Grid 12) := box29713_9_gram15_run0Rows.map Grid.ofRows
private theorem box29713_9_gram15_run0_eq : (box29713_9_gram13_right.bind (run row29713Orientation.signs 15 0x1063608286b180a1b89160bab6a5b1a561a581a4a874b0a1a451a541a031)) = box29713_9_gram15_run0 := by decide +kernel

private theorem box29713_9_gram15_run : box29713_9_gram13_right.bind (run row29713Orientation.signs 15 0x1063608286b180a1b89160bab6a5b1a561a581a4a874b0a1a451a541a031) = box29713_9_gram15_run0 :=
  box29713_9_gram15_run0_eq

def box29713_9_gram15 : Tree 12 := .close 15 0x1063608286b180a1b89160bab6a5b1a561a581a4a874b0a1a451a541a031
private theorem box29713_9_gram15_checked : box29713_9_gram15.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box29713_9_gram15_run (by decide +kernel)

def box29713_9_gram13 : Tree 12 := .split 131 0x85a6b165a87481547082a8b140a1b891a541a47085a661a5b16585a480a4a87481547082a8b140a1b891a541a470b8a685a6b6a561a585a481a480a4a8747082a8b140a1b891a541a470b16580a47082a8b1b891b1a561a581a480a4a874a8b140a1b891a541a47061a8b8a6b6a5b1a581a48594a8747082a8b194a180a140a1b891a541a47095bab8a6948664b5b4a5b1a581a4a8747082a9b1a8b180a140a1b8919681a541a931b4a0a47096bab6a5b1a561a581a480a4a87491a37082a9b1a8b180a140a1b891a541a470b1a580a4a874708287a180a140a1a541a47080a4a8747082b0a180a140a1a470b075a874a8b187b150a140a1504171a0a47040a1a451a931a031 1 10 (82556785834095) box29713_9_gram14 box29713_9_gram15
private theorem box29713_9_gram13_checked : box29713_9_gram13.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box29713_9_gram13_run box29713_9_gram13_left_eq box29713_9_gram13_right_eq box29713_9_gram14_checked box29713_9_gram15_checked

private def box29713_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram12_right.bind (run row29713Orientation.signs 6 0x5041a470b0a140a1a931a031))).map Grid.toRows)
private def box29713_9_gram16_run0 : Option (Grid 12) := box29713_9_gram16_run0Rows.map Grid.ofRows
private theorem box29713_9_gram16_run0_eq : (box29713_9_gram12_right.bind (run row29713Orientation.signs 6 0x5041a470b0a140a1a931a031)) = box29713_9_gram16_run0 := by decide +kernel

private theorem box29713_9_gram16_run : box29713_9_gram12_right.bind (run row29713Orientation.signs 6 0x5041a470b0a140a1a931a031) = box29713_9_gram16_run0 :=
  box29713_9_gram16_run0_eq

private def box29713_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_9_gram16_run0 0 0 5 10 (-79467923325103) false).map Grid.toRows)
private def box29713_9_gram16_left : Option (Grid 12) := box29713_9_gram16_leftRows.map Grid.ofRows
private theorem box29713_9_gram16_left_eq : splitChild? row29713Orientation.signs box29713_9_gram16_run0 0 0 5 10 (-79467923325103) false = box29713_9_gram16_left := by decide +kernel

private def box29713_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_9_gram16_run0 0 0 5 10 (-79467923325103) true).map Grid.toRows)
private def box29713_9_gram16_right : Option (Grid 12) := box29713_9_gram16_rightRows.map Grid.ofRows
private theorem box29713_9_gram16_right_eq : splitChild? row29713Orientation.signs box29713_9_gram16_run0 0 0 5 10 (-79467923325103) true = box29713_9_gram16_right := by decide +kernel

private def box29713_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram16_left.bind (run row29713Orientation.signs 8 0xb36596b19681b86196bab6a5b4a561a5))).map Grid.toRows)
private def box29713_9_gram17_run0 : Option (Grid 12) := box29713_9_gram17_run0Rows.map Grid.ofRows
private theorem box29713_9_gram17_run0_eq : (box29713_9_gram16_left.bind (run row29713Orientation.signs 8 0xb36596b19681b86196bab6a5b4a561a5)) = box29713_9_gram17_run0 := by decide +kernel

private theorem box29713_9_gram17_run : box29713_9_gram16_left.bind (run row29713Orientation.signs 8 0xb36596b19681b86196bab6a5b4a561a5) = box29713_9_gram17_run0 :=
  box29713_9_gram17_run0_eq

private def box29713_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_9_gram17_run0 0 0 1 10 (104549541786895) false).map Grid.toRows)
private def box29713_9_gram17_left : Option (Grid 12) := box29713_9_gram17_leftRows.map Grid.ofRows
private theorem box29713_9_gram17_left_eq : splitChild? row29713Orientation.signs box29713_9_gram17_run0 0 0 1 10 (104549541786895) false = box29713_9_gram17_left := by decide +kernel

private def box29713_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_9_gram17_run0 0 0 1 10 (104549541786895) true).map Grid.toRows)
private def box29713_9_gram17_right : Option (Grid 12) := box29713_9_gram17_rightRows.map Grid.ofRows
private theorem box29713_9_gram17_right_eq : splitChild? row29713Orientation.signs box29713_9_gram17_run0 0 0 1 10 (104549541786895) true = box29713_9_gram17_right := by decide +kernel

private def box29713_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram17_left.bind (run row29713Orientation.signs 32 0x8062604280a186b564b5b485a86442838543b891b4a03280a47060ba83b94298b8a685a6a8b586b5b0a5b18580a48174a864836494638543504370828672a8b187a143a180a1b8919681926171a0a47096ba83b961a821a7b8a685a664b576a58174a86483647082a8b187b143a180a1b891a981b8617541b7a0b4a071a0a470a27064b5b0a58174a86450437062a8b187b143a1b891b861b7a0b4a071a0a47064b585b461a4817460438672706287b143a1b891b7a0b4a071a0a47064b576a58174708287b180a1b891b7a076a0b4a060bab0a580a4a8748174609387b1b0a190a1504171a0a47063bab0a3a9b1a8b1b3a150a140a1a931a031))).map Grid.toRows)
private def box29713_9_gram18_run0 : Option (Grid 12) := box29713_9_gram18_run0Rows.map Grid.ofRows
private theorem box29713_9_gram18_run0_eq : (box29713_9_gram17_left.bind (run row29713Orientation.signs 32 0x8062604280a186b564b5b485a86442838543b891b4a03280a47060ba83b94298b8a685a6a8b586b5b0a5b18580a48174a864836494638543504370828672a8b187a143a180a1b8919681926171a0a47096ba83b961a821a7b8a685a664b576a58174a86483647082a8b187b143a180a1b891a981b8617541b7a0b4a071a0a470a27064b5b0a58174a86450437062a8b187b143a1b891b861b7a0b4a071a0a47064b585b461a4817460438672706287b143a1b891b7a0b4a071a0a47064b576a58174708287b180a1b891b7a076a0b4a060bab0a580a4a8748174609387b1b0a190a1504171a0a47063bab0a3a9b1a8b1b3a150a140a1a931a031)) = box29713_9_gram18_run0 := by decide +kernel

private def box29713_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram18_run0.bind (run row29713Orientation.signs 32 0x8062604280a186b564b5b485a86442838543b891b4a03280a47060ba83b94298b8a685a6a8b586b5b0a5b18580a48174a864836494638543504370828672a8b187a143a180a1b8919681926171a0a47096ba83b961a821a7b8a685a664b576a58174a86483647082a8b187b143a180a1b891a981b8617541b7a0b4a071a0a470a27064b5b0a58174a86450437062a8b187b143a1b891b861b7a0b4a071a0a47064b585b461a4817460438672706287b143a1b891b7a0b4a071a0))).map Grid.toRows)
private def box29713_9_gram18_run32 : Option (Grid 12) := box29713_9_gram18_run32Rows.map Grid.ofRows
private theorem box29713_9_gram18_run32_eq : (box29713_9_gram18_run0.bind (run row29713Orientation.signs 32 0x8062604280a186b564b5b485a86442838543b891b4a03280a47060ba83b94298b8a685a6a8b586b5b0a5b18580a48174a864836494638543504370828672a8b187a143a180a1b8919681926171a0a47096ba83b961a821a7b8a685a664b576a58174a86483647082a8b187b143a180a1b891a981b8617541b7a0b4a071a0a470a27064b5b0a58174a86450437062a8b187b143a1b891b861b7a0b4a071a0a47064b585b461a4817460438672706287b143a1b891b7a0b4a071a0)) = box29713_9_gram18_run32 := by decide +kernel

private def box29713_9_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram18_run32.bind (run row29713Orientation.signs 32 0x8062604280a186b564b5b485a86442838543b891b4a03280a47060ba83b94298b8a685a6a8b586b5b0a5b18580a48174a864836494638543504370828672a8b187a143a180a1b8919681926171a0a47096ba83b961a821a7b8a685a664b576a58174a86483647082a8b187b143a180a1b891a981b8617541b7a0))).map Grid.toRows)
private def box29713_9_gram18_run64 : Option (Grid 12) := box29713_9_gram18_run64Rows.map Grid.ofRows
private theorem box29713_9_gram18_run64_eq : (box29713_9_gram18_run32.bind (run row29713Orientation.signs 32 0x8062604280a186b564b5b485a86442838543b891b4a03280a47060ba83b94298b8a685a6a8b586b5b0a5b18580a48174a864836494638543504370828672a8b187a143a180a1b8919681926171a0a47096ba83b961a821a7b8a685a664b576a58174a86483647082a8b187b143a180a1b891a981b8617541b7a0)) = box29713_9_gram18_run64 := by decide +kernel

private def box29713_9_gram18_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram18_run64.bind (run row29713Orientation.signs 29 0x8062604280a186b564b5b485a86442838543b891b4a03280a47060ba83b94298b8a685a6a8b586b5b0a5b18580a48174a8648364946385435043))).map Grid.toRows)
private def box29713_9_gram18_run96 : Option (Grid 12) := box29713_9_gram18_run96Rows.map Grid.ofRows
private theorem box29713_9_gram18_run96_eq : (box29713_9_gram18_run64.bind (run row29713Orientation.signs 29 0x8062604280a186b564b5b485a86442838543b891b4a03280a47060ba83b94298b8a685a6a8b586b5b0a5b18580a48174a8648364946385435043)) = box29713_9_gram18_run96 := by decide +kernel

private theorem box29713_9_gram18_run : box29713_9_gram17_left.bind (run row29713Orientation.signs 125 0x8062604280a186b564b5b485a86442838543b891b4a03280a47060ba83b94298b8a685a6a8b586b5b0a5b18580a48174a864836494638543504370828672a8b187a143a180a1b8919681926171a0a47096ba83b961a821a7b8a685a664b576a58174a86483647082a8b187b143a180a1b891a981b8617541b7a0b4a071a0a470a27064b5b0a58174a86450437062a8b187b143a1b891b861b7a0b4a071a0a47064b585b461a4817460438672706287b143a1b891b7a0b4a071a0a47064b576a58174708287b180a1b891b7a076a0b4a060bab0a580a4a8748174609387b1b0a190a1504171a0a47063bab0a3a9b1a8b1b3a150a140a1a931a031) = box29713_9_gram18_run96 :=
  run_from_eq row29713Orientation.signs 32 93 0x8062604280a186b564b5b485a86442838543b891b4a03280a47060ba83b94298b8a685a6a8b586b5b0a5b18580a48174a864836494638543504370828672a8b187a143a180a1b8919681926171a0a47096ba83b961a821a7b8a685a664b576a58174a86483647082a8b187b143a180a1b891a981b8617541b7a0b4a071a0a470a27064b5b0a58174a86450437062a8b187b143a1b891b861b7a0b4a071a0a47064b585b461a4817460438672706287b143a1b891b7a0b4a071a0a47064b576a58174708287b180a1b891b7a076a0b4a060bab0a580a4a8748174609387b1b0a190a1504171a0a47063bab0a3a9b1a8b1b3a150a140a1a931a031 box29713_9_gram18_run0_eq (run_from_eq row29713Orientation.signs 32 61 0x8062604280a186b564b5b485a86442838543b891b4a03280a47060ba83b94298b8a685a6a8b586b5b0a5b18580a48174a864836494638543504370828672a8b187a143a180a1b8919681926171a0a47096ba83b961a821a7b8a685a664b576a58174a86483647082a8b187b143a180a1b891a981b8617541b7a0b4a071a0a470a27064b5b0a58174a86450437062a8b187b143a1b891b861b7a0b4a071a0a47064b585b461a4817460438672706287b143a1b891b7a0b4a071a0 box29713_9_gram18_run32_eq (run_from_eq row29713Orientation.signs 32 29 0x8062604280a186b564b5b485a86442838543b891b4a03280a47060ba83b94298b8a685a6a8b586b5b0a5b18580a48174a864836494638543504370828672a8b187a143a180a1b8919681926171a0a47096ba83b961a821a7b8a685a664b576a58174a86483647082a8b187b143a180a1b891a981b8617541b7a0 box29713_9_gram18_run64_eq (box29713_9_gram18_run96_eq)))

def box29713_9_gram18 : Tree 12 := .close 125 0x8062604280a186b564b5b485a86442838543b891b4a03280a47060ba83b94298b8a685a6a8b586b5b0a5b18580a48174a864836494638543504370828672a8b187a143a180a1b8919681926171a0a47096ba83b961a821a7b8a685a664b576a58174a86483647082a8b187b143a180a1b891a981b8617541b7a0b4a071a0a470a27064b5b0a58174a86450437062a8b187b143a1b891b861b7a0b4a071a0a47064b585b461a4817460438672706287b143a1b891b7a0b4a071a0a47064b576a58174708287b180a1b891b7a076a0b4a060bab0a580a4a8748174609387b1b0a190a1504171a0a47063bab0a3a9b1a8b1b3a150a140a1a931a031
private theorem box29713_9_gram18_checked : box29713_9_gram18.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box29713_9_gram18_run (by decide +kernel)

private def box29713_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram17_right.bind (run row29713Orientation.signs 32 0x83b961b885a6b3a58174a86486b187a1b3a1b891b861a83171a0a47061b88396b3868174a8648364706296b186b187a1b8919681b861a83161b8839664b58174a864604387a143a1b8919681a831b4a071a0a470839664b58174706287a19681a83183968174a8648364604387b143a1b8919681b861b4a071a0a47064b5a87481747062b4a071a0a47060438672706264b576a587b176a0b4a060bab0a5b0a1b891b0658174604364b587b196b1b461504171a061a543a150a140a1a451a031))).map Grid.toRows)
private def box29713_9_gram19_run0 : Option (Grid 12) := box29713_9_gram19_run0Rows.map Grid.ofRows
private theorem box29713_9_gram19_run0_eq : (box29713_9_gram17_right.bind (run row29713Orientation.signs 32 0x83b961b885a6b3a58174a86486b187a1b3a1b891b861a83171a0a47061b88396b3868174a8648364706296b186b187a1b8919681b861a83161b8839664b58174a864604387a143a1b8919681a831b4a071a0a470839664b58174706287a19681a83183968174a8648364604387b143a1b8919681b861b4a071a0a47064b5a87481747062b4a071a0a47060438672706264b576a587b176a0b4a060bab0a5b0a1b891b0658174604364b587b196b1b461504171a061a543a150a140a1a451a031)) = box29713_9_gram19_run0 := by decide +kernel

private def box29713_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram19_run0.bind (run row29713Orientation.signs 32 0x83b961b885a6b3a58174a86486b187a1b3a1b891b861a83171a0a47061b88396b3868174a8648364706296b186b187a1b8919681b861a83161b8839664b58174a864604387a143a1b8919681a831b4a071a0a470839664b58174706287a19681a83183968174a8648364604387b143a1b8919681b861b4a071a0a47064b5a874))).map Grid.toRows)
private def box29713_9_gram19_run32 : Option (Grid 12) := box29713_9_gram19_run32Rows.map Grid.ofRows
private theorem box29713_9_gram19_run32_eq : (box29713_9_gram19_run0.bind (run row29713Orientation.signs 32 0x83b961b885a6b3a58174a86486b187a1b3a1b891b861a83171a0a47061b88396b3868174a8648364706296b186b187a1b8919681b861a83161b8839664b58174a864604387a143a1b8919681a831b4a071a0a470839664b58174706287a19681a83183968174a8648364604387b143a1b8919681b861b4a071a0a47064b5a874)) = box29713_9_gram19_run32 := by decide +kernel

private def box29713_9_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram19_run32.bind (run row29713Orientation.signs 32 0x83b961b885a6b3a58174a86486b187a1b3a1b891b861a83171a0a47061b88396b3868174a8648364706296b186b187a1b8919681b861a83161b8839664b58174))).map Grid.toRows)
private def box29713_9_gram19_run64 : Option (Grid 12) := box29713_9_gram19_run64Rows.map Grid.ofRows
private theorem box29713_9_gram19_run64_eq : (box29713_9_gram19_run32.bind (run row29713Orientation.signs 32 0x83b961b885a6b3a58174a86486b187a1b3a1b891b861a83171a0a47061b88396b3868174a8648364706296b186b187a1b8919681b861a83161b8839664b58174)) = box29713_9_gram19_run64 := by decide +kernel

private theorem box29713_9_gram19_run : box29713_9_gram17_right.bind (run row29713Orientation.signs 96 0x83b961b885a6b3a58174a86486b187a1b3a1b891b861a83171a0a47061b88396b3868174a8648364706296b186b187a1b8919681b861a83161b8839664b58174a864604387a143a1b8919681a831b4a071a0a470839664b58174706287a19681a83183968174a8648364604387b143a1b8919681b861b4a071a0a47064b5a87481747062b4a071a0a47060438672706264b576a587b176a0b4a060bab0a5b0a1b891b0658174604364b587b196b1b461504171a061a543a150a140a1a451a031) = box29713_9_gram19_run64 :=
  run_from_eq row29713Orientation.signs 32 64 0x83b961b885a6b3a58174a86486b187a1b3a1b891b861a83171a0a47061b88396b3868174a8648364706296b186b187a1b8919681b861a83161b8839664b58174a864604387a143a1b8919681a831b4a071a0a470839664b58174706287a19681a83183968174a8648364604387b143a1b8919681b861b4a071a0a47064b5a87481747062b4a071a0a47060438672706264b576a587b176a0b4a060bab0a5b0a1b891b0658174604364b587b196b1b461504171a061a543a150a140a1a451a031 box29713_9_gram19_run0_eq (run_from_eq row29713Orientation.signs 32 32 0x83b961b885a6b3a58174a86486b187a1b3a1b891b861a83171a0a47061b88396b3868174a8648364706296b186b187a1b8919681b861a83161b8839664b58174a864604387a143a1b8919681a831b4a071a0a470839664b58174706287a19681a83183968174a8648364604387b143a1b8919681b861b4a071a0a47064b5a874 box29713_9_gram19_run32_eq (box29713_9_gram19_run64_eq))

private def box29713_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_9_gram19_run64 0 0 5 10 (-88826342735634) false).map Grid.toRows)
private def box29713_9_gram19_left : Option (Grid 12) := box29713_9_gram19_leftRows.map Grid.ofRows
private theorem box29713_9_gram19_left_eq : splitChild? row29713Orientation.signs box29713_9_gram19_run64 0 0 5 10 (-88826342735634) false = box29713_9_gram19_left := by decide +kernel

private def box29713_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_9_gram19_run64 0 0 5 10 (-88826342735634) true).map Grid.toRows)
private def box29713_9_gram19_right : Option (Grid 12) := box29713_9_gram19_rightRows.map Grid.ofRows
private theorem box29713_9_gram19_right_eq : splitChild? row29713Orientation.signs box29713_9_gram19_run64 0 0 5 10 (-88826342735634) true = box29713_9_gram19_right := by decide +kernel

private def box29713_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram19_left.bind (run row29713Orientation.signs 3 0xb186b6a561a5))).map Grid.toRows)
private def box29713_9_gram20_run0 : Option (Grid 12) := box29713_9_gram20_run0Rows.map Grid.ofRows
private theorem box29713_9_gram20_run0_eq : (box29713_9_gram19_left.bind (run row29713Orientation.signs 3 0xb186b6a561a5)) = box29713_9_gram20_run0 := by decide +kernel

private theorem box29713_9_gram20_run : box29713_9_gram19_left.bind (run row29713Orientation.signs 3 0xb186b6a561a5) = box29713_9_gram20_run0 :=
  box29713_9_gram20_run0_eq

def box29713_9_gram20 : Tree 12 := .close 3 0xb186b6a561a5
private theorem box29713_9_gram20_checked : box29713_9_gram20.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box29713_9_gram20_run (by decide +kernel)

private def box29713_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram19_right.bind (run row29713Orientation.signs 19 0x61b991b861b8b8a6b18686b5b6a561a5a8658174854396b187a143a1b891b6819681b861a831))).map Grid.toRows)
private def box29713_9_gram21_run0 : Option (Grid 12) := box29713_9_gram21_run0Rows.map Grid.ofRows
private theorem box29713_9_gram21_run0_eq : (box29713_9_gram19_right.bind (run row29713Orientation.signs 19 0x61b991b861b8b8a6b18686b5b6a561a5a8658174854396b187a143a1b891b6819681b861a831)) = box29713_9_gram21_run0 := by decide +kernel

private theorem box29713_9_gram21_run : box29713_9_gram19_right.bind (run row29713Orientation.signs 19 0x61b991b861b8b8a6b18686b5b6a561a5a8658174854396b187a143a1b891b6819681b861a831) = box29713_9_gram21_run0 :=
  box29713_9_gram21_run0_eq

def box29713_9_gram21 : Tree 12 := .close 19 0x61b991b861b8b8a6b18686b5b6a561a5a8658174854396b187a143a1b891b6819681b861a831
private theorem box29713_9_gram21_checked : box29713_9_gram21.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box29713_9_gram21_run (by decide +kernel)

def box29713_9_gram19 : Tree 12 := .split 96 0x83b961b885a6b3a58174a86486b187a1b3a1b891b861a83171a0a47061b88396b3868174a8648364706296b186b187a1b8919681b861a83161b8839664b58174a864604387a143a1b8919681a831b4a071a0a470839664b58174706287a19681a83183968174a8648364604387b143a1b8919681b861b4a071a0a47064b5a87481747062b4a071a0a47060438672706264b576a587b176a0b4a060bab0a5b0a1b891b0658174604364b587b196b1b461504171a061a543a150a140a1a451a031 5 10 (-88826342735634) box29713_9_gram20 box29713_9_gram21
private theorem box29713_9_gram19_checked : box29713_9_gram19.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box29713_9_gram19_run box29713_9_gram19_left_eq box29713_9_gram19_right_eq box29713_9_gram20_checked box29713_9_gram21_checked

def box29713_9_gram17 : Tree 12 := .split 8 0xb36596b19681b86196bab6a5b4a561a5 1 10 (104549541786895) box29713_9_gram18 box29713_9_gram19
private theorem box29713_9_gram17_checked : box29713_9_gram17.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box29713_9_gram17_run box29713_9_gram17_left_eq box29713_9_gram17_right_eq box29713_9_gram18_checked box29713_9_gram19_checked

private def box29713_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram16_right.bind (run row29713Orientation.signs 16 0x856364b5b4a5b365b4a0a47076b5b6a576a5b0a5b075504343a150a140a1a451))).map Grid.toRows)
private def box29713_9_gram22_run0 : Option (Grid 12) := box29713_9_gram22_run0Rows.map Grid.ofRows
private theorem box29713_9_gram22_run0_eq : (box29713_9_gram16_right.bind (run row29713Orientation.signs 16 0x856364b5b4a5b365b4a0a47076b5b6a576a5b0a5b075504343a150a140a1a451)) = box29713_9_gram22_run0 := by decide +kernel

private theorem box29713_9_gram22_run : box29713_9_gram16_right.bind (run row29713Orientation.signs 16 0x856364b5b4a5b365b4a0a47076b5b6a576a5b0a5b075504343a150a140a1a451) = box29713_9_gram22_run0 :=
  box29713_9_gram22_run0_eq

private def box29713_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_9_gram22_run0 0 0 1 10 (104549541786895) false).map Grid.toRows)
private def box29713_9_gram22_left : Option (Grid 12) := box29713_9_gram22_leftRows.map Grid.ofRows
private theorem box29713_9_gram22_left_eq : splitChild? row29713Orientation.signs box29713_9_gram22_run0 0 0 1 10 (104549541786895) false = box29713_9_gram22_left := by decide +kernel

private def box29713_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_9_gram22_run0 0 0 1 10 (104549541786895) true).map Grid.toRows)
private def box29713_9_gram22_right : Option (Grid 12) := box29713_9_gram22_rightRows.map Grid.ofRows
private theorem box29713_9_gram22_right_eq : splitChild? row29713Orientation.signs box29713_9_gram22_run0 0 0 1 10 (104549541786895) true = box29713_9_gram22_right := by decide +kernel

private def box29713_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram22_left.bind (run row29713Orientation.signs 10 0x706260ba76a570a460a4b0a140a1a451a541a031))).map Grid.toRows)
private def box29713_9_gram23_run0 : Option (Grid 12) := box29713_9_gram23_run0Rows.map Grid.ofRows
private theorem box29713_9_gram23_run0_eq : (box29713_9_gram22_left.bind (run row29713Orientation.signs 10 0x706260ba76a570a460a4b0a140a1a451a541a031)) = box29713_9_gram23_run0 := by decide +kernel

private theorem box29713_9_gram23_run : box29713_9_gram22_left.bind (run row29713Orientation.signs 10 0x706260ba76a570a460a4b0a140a1a451a541a031) = box29713_9_gram23_run0 :=
  box29713_9_gram23_run0_eq

def box29713_9_gram23 : Tree 12 := .close 10 0x706260ba76a570a460a4b0a140a1a451a541a031
private theorem box29713_9_gram23_checked : box29713_9_gram23.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box29713_9_gram23_run (by decide +kernel)

private def box29713_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram22_right.bind (run row29713Orientation.signs 32 0x86546483856386438543867283a153a143a1a541a47083b9b8a664b5b6a576a5b4a5b3a5a8748174a85387538543706273a153a143a1a541754176a0b4a071a0a47063ba60ba83b9b8a6b3a5b0a571a4a874a864504387b1b3a153a143a1b0a140a1a451a03171a0))).map Grid.toRows)
private def box29713_9_gram24_run0 : Option (Grid 12) := box29713_9_gram24_run0Rows.map Grid.ofRows
private theorem box29713_9_gram24_run0_eq : (box29713_9_gram22_right.bind (run row29713Orientation.signs 32 0x86546483856386438543867283a153a143a1a541a47083b9b8a664b5b6a576a5b4a5b3a5a8748174a85387538543706273a153a143a1a541754176a0b4a071a0a47063ba60ba83b9b8a6b3a5b0a571a4a874a864504387b1b3a153a143a1b0a140a1a451a03171a0)) = box29713_9_gram24_run0 := by decide +kernel

private def box29713_9_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram24_run0.bind (run row29713Orientation.signs 20 0x86546483856386438543867283a153a143a1a541a47083b9b8a664b5b6a576a5b4a5b3a5a8748174))).map Grid.toRows)
private def box29713_9_gram24_run32 : Option (Grid 12) := box29713_9_gram24_run32Rows.map Grid.ofRows
private theorem box29713_9_gram24_run32_eq : (box29713_9_gram24_run0.bind (run row29713Orientation.signs 20 0x86546483856386438543867283a153a143a1a541a47083b9b8a664b5b6a576a5b4a5b3a5a8748174)) = box29713_9_gram24_run32 := by decide +kernel

private theorem box29713_9_gram24_run : box29713_9_gram22_right.bind (run row29713Orientation.signs 52 0x86546483856386438543867283a153a143a1a541a47083b9b8a664b5b6a576a5b4a5b3a5a8748174a85387538543706273a153a143a1a541754176a0b4a071a0a47063ba60ba83b9b8a6b3a5b0a571a4a874a864504387b1b3a153a143a1b0a140a1a451a03171a0) = box29713_9_gram24_run32 :=
  run_from_eq row29713Orientation.signs 32 20 0x86546483856386438543867283a153a143a1a541a47083b9b8a664b5b6a576a5b4a5b3a5a8748174a85387538543706273a153a143a1a541754176a0b4a071a0a47063ba60ba83b9b8a6b3a5b0a571a4a874a864504387b1b3a153a143a1b0a140a1a451a03171a0 box29713_9_gram24_run0_eq (box29713_9_gram24_run32_eq)

def box29713_9_gram24 : Tree 12 := .close 52 0x86546483856386438543867283a153a143a1a541a47083b9b8a664b5b6a576a5b4a5b3a5a8748174a85387538543706273a153a143a1a541754176a0b4a071a0a47063ba60ba83b9b8a6b3a5b0a571a4a874a864504387b1b3a153a143a1b0a140a1a451a03171a0
private theorem box29713_9_gram24_checked : box29713_9_gram24.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box29713_9_gram24_run (by decide +kernel)

def box29713_9_gram22 : Tree 12 := .split 16 0x856364b5b4a5b365b4a0a47076b5b6a576a5b0a5b075504343a150a140a1a451 1 10 (104549541786895) box29713_9_gram23 box29713_9_gram24
private theorem box29713_9_gram22_checked : box29713_9_gram22.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box29713_9_gram22_run box29713_9_gram22_left_eq box29713_9_gram22_right_eq box29713_9_gram23_checked box29713_9_gram24_checked

def box29713_9_gram16 : Tree 12 := .split 6 0x5041a470b0a140a1a931a031 5 10 (-79467923325103) box29713_9_gram17 box29713_9_gram22
private theorem box29713_9_gram16_checked : box29713_9_gram16.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box29713_9_gram16_run box29713_9_gram16_left_eq box29713_9_gram16_right_eq box29713_9_gram17_checked box29713_9_gram22_checked

def box29713_9_gram12 : Tree 12 := .split 0 0x0 1 10 (93553163810495) box29713_9_gram13 box29713_9_gram16
private theorem box29713_9_gram12_checked : box29713_9_gram12.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box29713_9_gram12_run box29713_9_gram12_left_eq box29713_9_gram12_right_eq box29713_9_gram13_checked box29713_9_gram16_checked

private def box29713_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram11_right.bind (run row29713Orientation.signs 1 0xb6a5))).map Grid.toRows)
private def box29713_9_gram25_run0 : Option (Grid 12) := box29713_9_gram25_run0Rows.map Grid.ofRows
private theorem box29713_9_gram25_run0_eq : (box29713_9_gram11_right.bind (run row29713Orientation.signs 1 0xb6a5)) = box29713_9_gram25_run0 := by decide +kernel

private theorem box29713_9_gram25_run : box29713_9_gram11_right.bind (run row29713Orientation.signs 1 0xb6a5) = box29713_9_gram25_run0 :=
  box29713_9_gram25_run0_eq

def box29713_9_gram25 : Tree 12 := .close 1 0xb6a5
private theorem box29713_9_gram25_checked : box29713_9_gram25.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box29713_9_gram25_run (by decide +kernel)

def box29713_9_gram11 : Tree 12 := .split 0 0x0 5 10 (-60751084504040) box29713_9_gram12 box29713_9_gram25
private theorem box29713_9_gram11_checked : box29713_9_gram11.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box29713_9_gram11_run box29713_9_gram11_left_eq box29713_9_gram11_right_eq box29713_9_gram12_checked box29713_9_gram25_checked

def box29713_9_gram9 : Tree 12 := .split 0 0x0 1 10 (71560407857695) box29713_9_gram10 box29713_9_gram11
private theorem box29713_9_gram9_checked : box29713_9_gram9.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box29713_9_gram9_run box29713_9_gram9_left_eq box29713_9_gram9_right_eq box29713_9_gram10_checked box29713_9_gram11_checked

def box29713_9_gram1 : Tree 12 := .split 0 0x0 5 10 (-98184762146165) box29713_9_gram2 box29713_9_gram9
theorem box29713_9_gram1_checked : box29713_9_gram1.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box29713_9_gram1_run box29713_9_gram1_left_eq box29713_9_gram1_right_eq box29713_9_gram2_checked box29713_9_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
