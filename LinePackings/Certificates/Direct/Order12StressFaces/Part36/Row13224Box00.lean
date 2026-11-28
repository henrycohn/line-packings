module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13224Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13224Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13224 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13224_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13224Pattern row13224Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box13224_0_start : Option (Grid 12) := box13224_0_startRows.map Grid.ofRows
private theorem box13224_0_start_eq : (some (angleStart row13224Pattern row13224Cuts (203787883138514, 205265626766245))) = box13224_0_start := by decide +kernel

private def box13224_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_0_start.bind (run row13224Orientation.signs 21 0x84a99375a894a864537184a95197a894a86484a951b7b3759175a864403175b984a943a661a4a86464a3))).map Grid.toRows)
private def box13224_0_gram0_run0 : Option (Grid 12) := box13224_0_gram0_run0Rows.map Grid.ofRows
private theorem box13224_0_gram0_run0_eq : (box13224_0_start.bind (run row13224Orientation.signs 21 0x84a99375a894a864537184a95197a894a86484a951b7b3759175a864403175b984a943a661a4a86464a3)) = box13224_0_gram0_run0 := by decide +kernel

private theorem box13224_0_gram0_run : box13224_0_start.bind (run row13224Orientation.signs 21 0x84a99375a894a864537184a95197a894a86484a951b7b3759175a864403175b984a943a661a4a86464a3) = box13224_0_gram0_run0 :=
  box13224_0_gram0_run0_eq

private def box13224_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_0_gram0_run0 0 0 3 9 (124715337373936) false).map Grid.toRows)
private def box13224_0_gram0_left : Option (Grid 12) := box13224_0_gram0_leftRows.map Grid.ofRows
private theorem box13224_0_gram0_left_eq : splitChild? row13224Orientation.signs box13224_0_gram0_run0 0 0 3 9 (124715337373936) false = box13224_0_gram0_left := by decide +kernel

private def box13224_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_0_gram0_run0 0 0 3 9 (124715337373936) true).map Grid.toRows)
private def box13224_0_gram0_right : Option (Grid 12) := box13224_0_gram0_rightRows.map Grid.ofRows
private theorem box13224_0_gram0_right_eq : splitChild? row13224Orientation.signs box13224_0_gram0_run0 0 0 3 9 (124715337373936) true = box13224_0_gram0_right := by decide +kernel

private def box13224_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_0_gram0_left.bind (run row13224Orientation.signs 30 0x7651652050b96098b097b09570959075517396435062439165719031613093b75397b39591756084517376a1613084a95398a8946084a86460323260))).map Grid.toRows)
private def box13224_0_gram1_run0 : Option (Grid 12) := box13224_0_gram1_run0Rows.map Grid.ofRows
private theorem box13224_0_gram1_run0_eq : (box13224_0_gram0_left.bind (run row13224Orientation.signs 30 0x7651652050b96098b097b09570959075517396435062439165719031613093b75397b39591756084517376a1613084a95398a8946084a86460323260)) = box13224_0_gram1_run0 := by decide +kernel

private theorem box13224_0_gram1_run : box13224_0_gram0_left.bind (run row13224Orientation.signs 30 0x7651652050b96098b097b09570959075517396435062439165719031613093b75397b39591756084517376a1613084a95398a8946084a86460323260) = box13224_0_gram1_run0 :=
  box13224_0_gram1_run0_eq

def box13224_0_gram1 : Tree 12 := .close 30 0x7651652050b96098b097b09570959075517396435062439165719031613093b75397b39591756084517376a1613084a95398a8946084a86460323260
private theorem box13224_0_gram1_checked : box13224_0_gram1.checkToFrom row13224Orientation.signs (fun _ => false) box13224_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box13224_0_gram1_run (by decide +kernel)

private def box13224_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_0_gram0_right.bind (run row13224Orientation.signs 10 0x84a9a8946084a8646032326084a9a894a86496a3))).map Grid.toRows)
private def box13224_0_gram2_run0 : Option (Grid 12) := box13224_0_gram2_run0Rows.map Grid.ofRows
private theorem box13224_0_gram2_run0_eq : (box13224_0_gram0_right.bind (run row13224Orientation.signs 10 0x84a9a8946084a8646032326084a9a894a86496a3)) = box13224_0_gram2_run0 := by decide +kernel

private theorem box13224_0_gram2_run : box13224_0_gram0_right.bind (run row13224Orientation.signs 10 0x84a9a8946084a8646032326084a9a894a86496a3) = box13224_0_gram2_run0 :=
  box13224_0_gram2_run0_eq

private def box13224_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_0_gram2_run0 0 0 3 4 (77233604002074) false).map Grid.toRows)
private def box13224_0_gram2_left : Option (Grid 12) := box13224_0_gram2_leftRows.map Grid.ofRows
private theorem box13224_0_gram2_left_eq : splitChild? row13224Orientation.signs box13224_0_gram2_run0 0 0 3 4 (77233604002074) false = box13224_0_gram2_left := by decide +kernel

private def box13224_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_0_gram2_run0 0 0 3 4 (77233604002074) true).map Grid.toRows)
private def box13224_0_gram2_right : Option (Grid 12) := box13224_0_gram2_rightRows.map Grid.ofRows
private theorem box13224_0_gram2_right_eq : splitChild? row13224Orientation.signs box13224_0_gram2_run0 0 0 3 4 (77233604002074) true = box13224_0_gram2_right := by decide +kernel

private def box13224_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_0_gram2_left.bind (run row13224Orientation.signs 32 0x6321213061203210217672636043603276a14061725172302130612051203210709560434061215021306120321050622150213065975062603276a196713260613065979043604376a1904140316130))).map Grid.toRows)
private def box13224_0_gram3_run0 : Option (Grid 12) := box13224_0_gram3_run0Rows.map Grid.ofRows
private theorem box13224_0_gram3_run0_eq : (box13224_0_gram2_left.bind (run row13224Orientation.signs 32 0x6321213061203210217672636043603276a14061725172302130612051203210709560434061215021306120321050622150213065975062603276a196713260613065979043604376a1904140316130)) = box13224_0_gram3_run0 := by decide +kernel

private def box13224_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_0_gram3_run0.bind (run row13224Orientation.signs 8 0x63212130612032102176726360436032))).map Grid.toRows)
private def box13224_0_gram3_run32 : Option (Grid 12) := box13224_0_gram3_run32Rows.map Grid.ofRows
private theorem box13224_0_gram3_run32_eq : (box13224_0_gram3_run0.bind (run row13224Orientation.signs 8 0x63212130612032102176726360436032)) = box13224_0_gram3_run32 := by decide +kernel

private theorem box13224_0_gram3_run : box13224_0_gram2_left.bind (run row13224Orientation.signs 40 0x6321213061203210217672636043603276a14061725172302130612051203210709560434061215021306120321050622150213065975062603276a196713260613065979043604376a1904140316130) = box13224_0_gram3_run32 :=
  run_from_eq row13224Orientation.signs 32 8 0x6321213061203210217672636043603276a14061725172302130612051203210709560434061215021306120321050622150213065975062603276a196713260613065979043604376a1904140316130 box13224_0_gram3_run0_eq (box13224_0_gram3_run32_eq)

def box13224_0_gram3 : Tree 12 := .close 40 0x6321213061203210217672636043603276a14061725172302130612051203210709560434061215021306120321050622150213065975062603276a196713260613065979043604376a1904140316130
private theorem box13224_0_gram3_checked : box13224_0_gram3.checkToFrom row13224Orientation.signs (fun _ => false) box13224_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box13224_0_gram3_run (by decide +kernel)

private def box13224_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_0_gram2_right.bind (run row13224Orientation.signs 30 0x5021518021602150813061305120806464a361436043506260324031326063402130431084a96597a8946084a864806464a3814376a1403132606130))).map Grid.toRows)
private def box13224_0_gram4_run0 : Option (Grid 12) := box13224_0_gram4_run0Rows.map Grid.ofRows
private theorem box13224_0_gram4_run0_eq : (box13224_0_gram2_right.bind (run row13224Orientation.signs 30 0x5021518021602150813061305120806464a361436043506260324031326063402130431084a96597a8946084a864806464a3814376a1403132606130)) = box13224_0_gram4_run0 := by decide +kernel

private theorem box13224_0_gram4_run : box13224_0_gram2_right.bind (run row13224Orientation.signs 30 0x5021518021602150813061305120806464a361436043506260324031326063402130431084a96597a8946084a864806464a3814376a1403132606130) = box13224_0_gram4_run0 :=
  box13224_0_gram4_run0_eq

def box13224_0_gram4 : Tree 12 := .close 30 0x5021518021602150813061305120806464a361436043506260324031326063402130431084a96597a8946084a864806464a3814376a1403132606130
private theorem box13224_0_gram4_checked : box13224_0_gram4.checkToFrom row13224Orientation.signs (fun _ => false) box13224_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box13224_0_gram4_run (by decide +kernel)

def box13224_0_gram2 : Tree 12 := .split 10 0x84a9a8946084a8646032326084a9a894a86496a3 3 4 (77233604002074) box13224_0_gram3 box13224_0_gram4
private theorem box13224_0_gram2_checked : box13224_0_gram2.checkToFrom row13224Orientation.signs (fun _ => false) box13224_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box13224_0_gram2_run box13224_0_gram2_left_eq box13224_0_gram2_right_eq box13224_0_gram3_checked box13224_0_gram4_checked

def box13224_0_gram0 : Tree 12 := .split 21 0x84a99375a894a864537184a95197a894a86484a951b7b3759175a864403175b984a943a661a4a86464a3 3 9 (124715337373936) box13224_0_gram1 box13224_0_gram2
private theorem box13224_0_gram0_checked : box13224_0_gram0.checkToFrom row13224Orientation.signs (fun _ => false) box13224_0_start = true :=
  Tree.checkToFrom_split_eq box13224_0_gram0_run box13224_0_gram0_left_eq box13224_0_gram0_right_eq box13224_0_gram1_checked box13224_0_gram2_checked

def box13224_0 : CoherenceTree 12 := .box box13224_0_gram0

theorem box13224_0_checked : box13224_0.withAngles row13224Pattern row13224Orientation.signs row13224Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13224Pattern) (s := row13224Orientation.signs) (cuts := row13224Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box13224_0_gram0)
    box13224_0_start_eq box13224_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
