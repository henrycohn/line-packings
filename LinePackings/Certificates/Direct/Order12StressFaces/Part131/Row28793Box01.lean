module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28793Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28793Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28793 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28793_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28793Pattern row28793Cuts (205265626766245, 206743370393976)))).map Grid.toRows)
private def box28793_1_start : Option (Grid 12) := box28793_1_startRows.map Grid.ofRows
private theorem box28793_1_start_eq : (some (angleStart row28793Pattern row28793Cuts (205265626766245, 206743370393976))) = box28793_1_start := by decide +kernel

private def box28793_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28793_1_start.bind (run row28793Orientation.signs 26 0x328154717540213052103210b19550733281547121303210328121909740976475a3a07350916381928198612160764071407130))).map Grid.toRows)
private def box28793_1_gram0_run0 : Option (Grid 12) := box28793_1_gram0_run0Rows.map Grid.ofRows
private theorem box28793_1_gram0_run0_eq : (box28793_1_start.bind (run row28793Orientation.signs 26 0x328154717540213052103210b19550733281547121303210328121909740976475a3a07350916381928198612160764071407130)) = box28793_1_gram0_run0 := by decide +kernel

private theorem box28793_1_gram0_run : box28793_1_start.bind (run row28793Orientation.signs 26 0x328154717540213052103210b19550733281547121303210328121909740976475a3a07350916381928198612160764071407130) = box28793_1_gram0_run0 :=
  box28793_1_gram0_run0_eq

private def box28793_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28793Orientation.signs box28793_1_gram0_run0 0 0 6 10 (-50880761478700) false).map Grid.toRows)
private def box28793_1_gram0_left : Option (Grid 12) := box28793_1_gram0_leftRows.map Grid.ofRows
private theorem box28793_1_gram0_left_eq : splitChild? row28793Orientation.signs box28793_1_gram0_run0 0 0 6 10 (-50880761478700) false = box28793_1_gram0_left := by decide +kernel

private def box28793_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28793Orientation.signs box28793_1_gram0_run0 0 0 6 10 (-50880761478700) true).map Grid.toRows)
private def box28793_1_gram0_right : Option (Grid 12) := box28793_1_gram0_rightRows.map Grid.ofRows
private theorem box28793_1_gram0_right_eq : splitChild? row28793Orientation.signs box28793_1_gram0_run0 0 0 6 10 (-50880761478700) true = box28793_1_gram0_right := by decide +kernel

private def box28793_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28793_1_gram0_left.bind (run row28793Orientation.signs 18 0x926121303210328121303210328121303210328121303210328121303210328121303210))).map Grid.toRows)
private def box28793_1_gram1_run0 : Option (Grid 12) := box28793_1_gram1_run0Rows.map Grid.ofRows
private theorem box28793_1_gram1_run0_eq : (box28793_1_gram0_left.bind (run row28793Orientation.signs 18 0x926121303210328121303210328121303210328121303210328121303210328121303210)) = box28793_1_gram1_run0 := by decide +kernel

private theorem box28793_1_gram1_run : box28793_1_gram0_left.bind (run row28793Orientation.signs 18 0x926121303210328121303210328121303210328121303210328121303210328121303210) = box28793_1_gram1_run0 :=
  box28793_1_gram1_run0_eq

private def box28793_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28793Orientation.signs box28793_1_gram1_run0 0 0 2 5 (38213649251965) false).map Grid.toRows)
private def box28793_1_gram1_left : Option (Grid 12) := box28793_1_gram1_leftRows.map Grid.ofRows
private theorem box28793_1_gram1_left_eq : splitChild? row28793Orientation.signs box28793_1_gram1_run0 0 0 2 5 (38213649251965) false = box28793_1_gram1_left := by decide +kernel

private def box28793_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28793Orientation.signs box28793_1_gram1_run0 0 0 2 5 (38213649251965) true).map Grid.toRows)
private def box28793_1_gram1_right : Option (Grid 12) := box28793_1_gram1_rightRows.map Grid.ofRows
private theorem box28793_1_gram1_right_eq : splitChild? row28793Orientation.signs box28793_1_gram1_run0 0 0 2 5 (38213649251965) true = box28793_1_gram1_right := by decide +kernel

private def box28793_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28793_1_gram1_left.bind (run row28793Orientation.signs 32 0xb07575a370b2b0915091b751b05195b0b790b190754054105310b097b7a5b195ba859543b762b691b091b051504154707540541085b9b19595737592509154719751754095b25021))).map Grid.toRows)
private def box28793_1_gram2_run0 : Option (Grid 12) := box28793_1_gram2_run0Rows.map Grid.ofRows
private theorem box28793_1_gram2_run0_eq : (box28793_1_gram1_left.bind (run row28793Orientation.signs 32 0xb07575a370b2b0915091b751b05195b0b790b190754054105310b097b7a5b195ba859543b762b691b091b051504154707540541085b9b19595737592509154719751754095b25021)) = box28793_1_gram2_run0 := by decide +kernel

private def box28793_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28793_1_gram2_run0.bind (run row28793Orientation.signs 4 0xb07575a370b2b091))).map Grid.toRows)
private def box28793_1_gram2_run32 : Option (Grid 12) := box28793_1_gram2_run32Rows.map Grid.ofRows
private theorem box28793_1_gram2_run32_eq : (box28793_1_gram2_run0.bind (run row28793Orientation.signs 4 0xb07575a370b2b091)) = box28793_1_gram2_run32 := by decide +kernel

private theorem box28793_1_gram2_run : box28793_1_gram1_left.bind (run row28793Orientation.signs 36 0xb07575a370b2b0915091b751b05195b0b790b190754054105310b097b7a5b195ba859543b762b691b091b051504154707540541085b9b19595737592509154719751754095b25021) = box28793_1_gram2_run32 :=
  run_from_eq row28793Orientation.signs 32 4 0xb07575a370b2b0915091b751b05195b0b790b190754054105310b097b7a5b195ba859543b762b691b091b051504154707540541085b9b19595737592509154719751754095b25021 box28793_1_gram2_run0_eq (box28793_1_gram2_run32_eq)

def box28793_1_gram2 : Tree 12 := .close 36 0xb07575a370b2b0915091b751b05195b0b790b190754054105310b097b7a5b195ba859543b762b691b091b051504154707540541085b9b19595737592509154719751754095b25021
private theorem box28793_1_gram2_checked : box28793_1_gram2.checkToFrom row28793Orientation.signs (fun _ => false) box28793_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box28793_1_gram2_run (by decide +kernel)

private def box28793_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28793_1_gram1_right.bind (run row28793Orientation.signs 7 0xb392b3829261b2512130321021b5))).map Grid.toRows)
private def box28793_1_gram3_run0 : Option (Grid 12) := box28793_1_gram3_run0Rows.map Grid.ofRows
private theorem box28793_1_gram3_run0_eq : (box28793_1_gram1_right.bind (run row28793Orientation.signs 7 0xb392b3829261b2512130321021b5)) = box28793_1_gram3_run0 := by decide +kernel

private theorem box28793_1_gram3_run : box28793_1_gram1_right.bind (run row28793Orientation.signs 7 0xb392b3829261b2512130321021b5) = box28793_1_gram3_run0 :=
  box28793_1_gram3_run0_eq

def box28793_1_gram3 : Tree 12 := .close 7 0xb392b3829261b2512130321021b5
private theorem box28793_1_gram3_checked : box28793_1_gram3.checkToFrom row28793Orientation.signs (fun _ => false) box28793_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box28793_1_gram3_run (by decide +kernel)

def box28793_1_gram1 : Tree 12 := .split 18 0x926121303210328121303210328121303210328121303210328121303210328121303210 2 5 (38213649251965) box28793_1_gram2 box28793_1_gram3
private theorem box28793_1_gram1_checked : box28793_1_gram1.checkToFrom row28793Orientation.signs (fun _ => false) box28793_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box28793_1_gram1_run box28793_1_gram1_left_eq box28793_1_gram1_right_eq box28793_1_gram2_checked box28793_1_gram3_checked

private def box28793_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28793_1_gram0_right.bind (run row28793Orientation.signs 18 0x9261213032103281213032103281213032103281213032102130a986a486328121303210))).map Grid.toRows)
private def box28793_1_gram4_run0 : Option (Grid 12) := box28793_1_gram4_run0Rows.map Grid.ofRows
private theorem box28793_1_gram4_run0_eq : (box28793_1_gram0_right.bind (run row28793Orientation.signs 18 0x9261213032103281213032103281213032103281213032102130a986a486328121303210)) = box28793_1_gram4_run0 := by decide +kernel

private theorem box28793_1_gram4_run : box28793_1_gram0_right.bind (run row28793Orientation.signs 18 0x9261213032103281213032103281213032103281213032102130a986a486328121303210) = box28793_1_gram4_run0 :=
  box28793_1_gram4_run0_eq

private def box28793_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28793Orientation.signs box28793_1_gram4_run0 0 0 2 5 (38213649251965) false).map Grid.toRows)
private def box28793_1_gram4_left : Option (Grid 12) := box28793_1_gram4_leftRows.map Grid.ofRows
private theorem box28793_1_gram4_left_eq : splitChild? row28793Orientation.signs box28793_1_gram4_run0 0 0 2 5 (38213649251965) false = box28793_1_gram4_left := by decide +kernel

private def box28793_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28793Orientation.signs box28793_1_gram4_run0 0 0 2 5 (38213649251965) true).map Grid.toRows)
private def box28793_1_gram4_right : Option (Grid 12) := box28793_1_gram4_rightRows.map Grid.ofRows
private theorem box28793_1_gram4_right_eq : splitChild? row28793Orientation.signs box28793_1_gram4_run0 0 0 2 5 (38213649251965) true = box28793_1_gram4_right := by decide +kernel

private def box28793_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28793_1_gram4_left.bind (run row28793Orientation.signs 32 0xa06550a4a0746074765465a3a493a653765370b260926591b09150919261b751b051a05195b021b0b790b190a970a47075405410531063a9b097a196a9b5a6b5b7a5b195ba856574a0549543b762b691b091b051504154707540541085b9b1959573507376536591509154719751754095b25021))).map Grid.toRows)
private def box28793_1_gram5_run0 : Option (Grid 12) := box28793_1_gram5_run0Rows.map Grid.ofRows
private theorem box28793_1_gram5_run0_eq : (box28793_1_gram4_left.bind (run row28793Orientation.signs 32 0xa06550a4a0746074765465a3a493a653765370b260926591b09150919261b751b051a05195b021b0b790b190a970a47075405410531063a9b097a196a9b5a6b5b7a5b195ba856574a0549543b762b691b091b051504154707540541085b9b1959573507376536591509154719751754095b25021)) = box28793_1_gram5_run0 := by decide +kernel

private def box28793_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28793_1_gram5_run0.bind (run row28793Orientation.signs 26 0xa06550a4a0746074765465a3a493a653765370b260926591b09150919261b751b051a05195b021b0b790b190a970a47075405410))).map Grid.toRows)
private def box28793_1_gram5_run32 : Option (Grid 12) := box28793_1_gram5_run32Rows.map Grid.ofRows
private theorem box28793_1_gram5_run32_eq : (box28793_1_gram5_run0.bind (run row28793Orientation.signs 26 0xa06550a4a0746074765465a3a493a653765370b260926591b09150919261b751b051a05195b021b0b790b190a970a47075405410)) = box28793_1_gram5_run32 := by decide +kernel

private theorem box28793_1_gram5_run : box28793_1_gram4_left.bind (run row28793Orientation.signs 58 0xa06550a4a0746074765465a3a493a653765370b260926591b09150919261b751b051a05195b021b0b790b190a970a47075405410531063a9b097a196a9b5a6b5b7a5b195ba856574a0549543b762b691b091b051504154707540541085b9b1959573507376536591509154719751754095b25021) = box28793_1_gram5_run32 :=
  run_from_eq row28793Orientation.signs 32 26 0xa06550a4a0746074765465a3a493a653765370b260926591b09150919261b751b051a05195b021b0b790b190a970a47075405410531063a9b097a196a9b5a6b5b7a5b195ba856574a0549543b762b691b091b051504154707540541085b9b1959573507376536591509154719751754095b25021 box28793_1_gram5_run0_eq (box28793_1_gram5_run32_eq)

def box28793_1_gram5 : Tree 12 := .close 58 0xa06550a4a0746074765465a3a493a653765370b260926591b09150919261b751b051a05195b021b0b790b190a970a47075405410531063a9b097a196a9b5a6b5b7a5b195ba856574a0549543b762b691b091b051504154707540541085b9b1959573507376536591509154719751754095b25021
private theorem box28793_1_gram5_checked : box28793_1_gram5.checkToFrom row28793Orientation.signs (fun _ => false) box28793_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box28793_1_gram5_run (by decide +kernel)

private def box28793_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28793_1_gram4_right.bind (run row28793Orientation.signs 7 0xb392b3829261b2512130321021b5))).map Grid.toRows)
private def box28793_1_gram6_run0 : Option (Grid 12) := box28793_1_gram6_run0Rows.map Grid.ofRows
private theorem box28793_1_gram6_run0_eq : (box28793_1_gram4_right.bind (run row28793Orientation.signs 7 0xb392b3829261b2512130321021b5)) = box28793_1_gram6_run0 := by decide +kernel

private theorem box28793_1_gram6_run : box28793_1_gram4_right.bind (run row28793Orientation.signs 7 0xb392b3829261b2512130321021b5) = box28793_1_gram6_run0 :=
  box28793_1_gram6_run0_eq

def box28793_1_gram6 : Tree 12 := .close 7 0xb392b3829261b2512130321021b5
private theorem box28793_1_gram6_checked : box28793_1_gram6.checkToFrom row28793Orientation.signs (fun _ => false) box28793_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box28793_1_gram6_run (by decide +kernel)

def box28793_1_gram4 : Tree 12 := .split 18 0x9261213032103281213032103281213032103281213032102130a986a486328121303210 2 5 (38213649251965) box28793_1_gram5 box28793_1_gram6
private theorem box28793_1_gram4_checked : box28793_1_gram4.checkToFrom row28793Orientation.signs (fun _ => false) box28793_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box28793_1_gram4_run box28793_1_gram4_left_eq box28793_1_gram4_right_eq box28793_1_gram5_checked box28793_1_gram6_checked

def box28793_1_gram0 : Tree 12 := .split 26 0x328154717540213052103210b19550733281547121303210328121909740976475a3a07350916381928198612160764071407130 6 10 (-50880761478700) box28793_1_gram1 box28793_1_gram4
private theorem box28793_1_gram0_checked : box28793_1_gram0.checkToFrom row28793Orientation.signs (fun _ => false) box28793_1_start = true :=
  Tree.checkToFrom_split_eq box28793_1_gram0_run box28793_1_gram0_left_eq box28793_1_gram0_right_eq box28793_1_gram1_checked box28793_1_gram4_checked

def box28793_1 : CoherenceTree 12 := .box box28793_1_gram0

theorem box28793_1_checked : box28793_1.withAngles row28793Pattern row28793Orientation.signs row28793Cuts
    (fun _ _ => false) (205265626766245, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28793Pattern) (s := row28793Orientation.signs) (cuts := row28793Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206743370393976)) (t := box28793_1_gram0)
    box28793_1_start_eq box28793_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
