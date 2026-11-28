module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13224Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13224Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13224 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13224_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13224Pattern row13224Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box13224_5_start : Option (Grid 12) := box13224_5_startRows.map Grid.ofRows
private theorem box13224_5_start_eq : (some (angleStart row13224Pattern row13224Cuts (207112806300908, 207482242207841))) = box13224_5_start := by decide +kernel

private def box13224_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_5_start.bind (run row13224Orientation.signs 31 0x84a9a894a86484a9a8946084a86484a9a894a864537184a95197a894a86484a951b79175a894a8645173a06360327631403175b984a943a661a4a86464a3))).map Grid.toRows)
private def box13224_5_gram0_run0 : Option (Grid 12) := box13224_5_gram0_run0Rows.map Grid.ofRows
private theorem box13224_5_gram0_run0_eq : (box13224_5_start.bind (run row13224Orientation.signs 31 0x84a9a894a86484a9a8946084a86484a9a894a864537184a95197a894a86484a951b79175a894a8645173a06360327631403175b984a943a661a4a86464a3)) = box13224_5_gram0_run0 := by decide +kernel

private theorem box13224_5_gram0_run : box13224_5_start.bind (run row13224Orientation.signs 31 0x84a9a894a86484a9a8946084a86484a9a894a864537184a95197a894a86484a951b79175a894a8645173a06360327631403175b984a943a661a4a86464a3) = box13224_5_gram0_run0 :=
  box13224_5_gram0_run0_eq

private def box13224_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_5_gram0_run0 0 0 3 9 (117528569079968) false).map Grid.toRows)
private def box13224_5_gram0_left : Option (Grid 12) := box13224_5_gram0_leftRows.map Grid.ofRows
private theorem box13224_5_gram0_left_eq : splitChild? row13224Orientation.signs box13224_5_gram0_run0 0 0 3 9 (117528569079968) false = box13224_5_gram0_left := by decide +kernel

private def box13224_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_5_gram0_run0 0 0 3 9 (117528569079968) true).map Grid.toRows)
private def box13224_5_gram0_right : Option (Grid 12) := box13224_5_gram0_rightRows.map Grid.ofRows
private theorem box13224_5_gram0_right_eq : splitChild? row13224Orientation.signs box13224_5_gram0_run0 0 0 3 9 (117528569079968) true = box13224_5_gram0_right := by decide +kernel

private def box13224_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_5_gram0_left.bind (run row13224Orientation.signs 32 0x30b7b3a7b097b395b09570959075a394ba43b0439043506265a1a5715371a5614361406190316031639893b75397a586b395a19451736152603265715371213093b75397b3759175517376a132606130539896a46084964360323260))).map Grid.toRows)
private def box13224_5_gram1_run0 : Option (Grid 12) := box13224_5_gram1_run0Rows.map Grid.ofRows
private theorem box13224_5_gram1_run0_eq : (box13224_5_gram0_left.bind (run row13224Orientation.signs 32 0x30b7b3a7b097b395b09570959075a394ba43b0439043506265a1a5715371a5614361406190316031639893b75397a586b395a19451736152603265715371213093b75397b3759175517376a132606130539896a46084964360323260)) = box13224_5_gram1_run0 := by decide +kernel

private def box13224_5_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_5_gram1_run0.bind (run row13224Orientation.signs 14 0x30b7b3a7b097b395b09570959075a394ba43b0439043506265a1a571))).map Grid.toRows)
private def box13224_5_gram1_run32 : Option (Grid 12) := box13224_5_gram1_run32Rows.map Grid.ofRows
private theorem box13224_5_gram1_run32_eq : (box13224_5_gram1_run0.bind (run row13224Orientation.signs 14 0x30b7b3a7b097b395b09570959075a394ba43b0439043506265a1a571)) = box13224_5_gram1_run32 := by decide +kernel

private theorem box13224_5_gram1_run : box13224_5_gram0_left.bind (run row13224Orientation.signs 46 0x30b7b3a7b097b395b09570959075a394ba43b0439043506265a1a5715371a5614361406190316031639893b75397a586b395a19451736152603265715371213093b75397b3759175517376a132606130539896a46084964360323260) = box13224_5_gram1_run32 :=
  run_from_eq row13224Orientation.signs 32 14 0x30b7b3a7b097b395b09570959075a394ba43b0439043506265a1a5715371a5614361406190316031639893b75397a586b395a19451736152603265715371213093b75397b3759175517376a132606130539896a46084964360323260 box13224_5_gram1_run0_eq (box13224_5_gram1_run32_eq)

def box13224_5_gram1 : Tree 12 := .close 46 0x30b7b3a7b097b395b09570959075a394ba43b0439043506265a1a5715371a5614361406190316031639893b75397a586b395a19451736152603265715371213093b75397b3759175517376a132606130539896a46084964360323260
private theorem box13224_5_gram1_checked : box13224_5_gram1.checkToFrom row13224Orientation.signs (fun _ => false) box13224_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box13224_5_gram1_run (by decide +kernel)

private def box13224_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_5_gram0_right.bind (run row13224Orientation.signs 2 0x60323260))).map Grid.toRows)
private def box13224_5_gram2_run0 : Option (Grid 12) := box13224_5_gram2_run0Rows.map Grid.ofRows
private theorem box13224_5_gram2_run0_eq : (box13224_5_gram0_right.bind (run row13224Orientation.signs 2 0x60323260)) = box13224_5_gram2_run0 := by decide +kernel

private theorem box13224_5_gram2_run : box13224_5_gram0_right.bind (run row13224Orientation.signs 2 0x60323260) = box13224_5_gram2_run0 :=
  box13224_5_gram2_run0_eq

private def box13224_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_5_gram2_run0 0 0 3 9 (162505405643904) false).map Grid.toRows)
private def box13224_5_gram2_left : Option (Grid 12) := box13224_5_gram2_leftRows.map Grid.ofRows
private theorem box13224_5_gram2_left_eq : splitChild? row13224Orientation.signs box13224_5_gram2_run0 0 0 3 9 (162505405643904) false = box13224_5_gram2_left := by decide +kernel

private def box13224_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_5_gram2_run0 0 0 3 9 (162505405643904) true).map Grid.toRows)
private def box13224_5_gram2_right : Option (Grid 12) := box13224_5_gram2_rightRows.map Grid.ofRows
private theorem box13224_5_gram2_right_eq : splitChild? row13224Orientation.signs box13224_5_gram2_run0 0 0 3 9 (162505405643904) true = box13224_5_gram2_right := by decide +kernel

private def box13224_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_5_gram2_left.bind (run row13224Orientation.signs 7 0x6130632060316130639896a49643))).map Grid.toRows)
private def box13224_5_gram3_run0 : Option (Grid 12) := box13224_5_gram3_run0Rows.map Grid.ofRows
private theorem box13224_5_gram3_run0_eq : (box13224_5_gram2_left.bind (run row13224Orientation.signs 7 0x6130632060316130639896a49643)) = box13224_5_gram3_run0 := by decide +kernel

private theorem box13224_5_gram3_run : box13224_5_gram2_left.bind (run row13224Orientation.signs 7 0x6130632060316130639896a49643) = box13224_5_gram3_run0 :=
  box13224_5_gram3_run0_eq

def box13224_5_gram3 : Tree 12 := .close 7 0x6130632060316130639896a49643
private theorem box13224_5_gram3_checked : box13224_5_gram3.checkToFrom row13224Orientation.signs (fun _ => false) box13224_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box13224_5_gram3_run (by decide +kernel)

private def box13224_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_5_gram2_right.bind (run row13224Orientation.signs 25 0x84a94398a8946084a86484a9a894a864406184a9a8946084a86464a361a3a031403184a94398a397a894a194a86496a39173))).map Grid.toRows)
private def box13224_5_gram4_run0 : Option (Grid 12) := box13224_5_gram4_run0Rows.map Grid.ofRows
private theorem box13224_5_gram4_run0_eq : (box13224_5_gram2_right.bind (run row13224Orientation.signs 25 0x84a94398a8946084a86484a9a894a864406184a9a8946084a86464a361a3a031403184a94398a397a894a194a86496a39173)) = box13224_5_gram4_run0 := by decide +kernel

private theorem box13224_5_gram4_run : box13224_5_gram2_right.bind (run row13224Orientation.signs 25 0x84a94398a8946084a86484a9a894a864406184a9a8946084a86464a361a3a031403184a94398a397a894a194a86496a39173) = box13224_5_gram4_run0 :=
  box13224_5_gram4_run0_eq

private def box13224_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_5_gram4_run0 0 0 3 4 (70625152495751) false).map Grid.toRows)
private def box13224_5_gram4_left : Option (Grid 12) := box13224_5_gram4_leftRows.map Grid.ofRows
private theorem box13224_5_gram4_left_eq : splitChild? row13224Orientation.signs box13224_5_gram4_run0 0 0 3 4 (70625152495751) false = box13224_5_gram4_left := by decide +kernel

private def box13224_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_5_gram4_run0 0 0 3 4 (70625152495751) true).map Grid.toRows)
private def box13224_5_gram4_right : Option (Grid 12) := box13224_5_gram4_rightRows.map Grid.ofRows
private theorem box13224_5_gram4_right_eq : splitChild? row13224Orientation.signs box13224_5_gram4_run0 0 0 3 4 (70625152495751) true = box13224_5_gram4_right := by decide +kernel

private def box13224_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_5_gram4_left.bind (run row13224Orientation.signs 21 0x216021306120321021a6a2636043603240313260a230613021304398a394638460848043603240313260))).map Grid.toRows)
private def box13224_5_gram5_run0 : Option (Grid 12) := box13224_5_gram5_run0Rows.map Grid.ofRows
private theorem box13224_5_gram5_run0_eq : (box13224_5_gram4_left.bind (run row13224Orientation.signs 21 0x216021306120321021a6a2636043603240313260a230613021304398a394638460848043603240313260)) = box13224_5_gram5_run0 := by decide +kernel

private theorem box13224_5_gram5_run : box13224_5_gram4_left.bind (run row13224Orientation.signs 21 0x216021306120321021a6a2636043603240313260a230613021304398a394638460848043603240313260) = box13224_5_gram5_run0 :=
  box13224_5_gram5_run0_eq

def box13224_5_gram5 : Tree 12 := .close 21 0x216021306120321021a6a2636043603240313260a230613021304398a394638460848043603240313260
private theorem box13224_5_gram5_checked : box13224_5_gram5.checkToFrom row13224Orientation.signs (fun _ => false) box13224_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box13224_5_gram5_run (by decide +kernel)

private def box13224_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_5_gram4_right.bind (run row13224Orientation.signs 11 0x64306320639896a46084806464a38043603240313260))).map Grid.toRows)
private def box13224_5_gram6_run0 : Option (Grid 12) := box13224_5_gram6_run0Rows.map Grid.ofRows
private theorem box13224_5_gram6_run0_eq : (box13224_5_gram4_right.bind (run row13224Orientation.signs 11 0x64306320639896a46084806464a38043603240313260)) = box13224_5_gram6_run0 := by decide +kernel

private theorem box13224_5_gram6_run : box13224_5_gram4_right.bind (run row13224Orientation.signs 11 0x64306320639896a46084806464a38043603240313260) = box13224_5_gram6_run0 :=
  box13224_5_gram6_run0_eq

def box13224_5_gram6 : Tree 12 := .close 11 0x64306320639896a46084806464a38043603240313260
private theorem box13224_5_gram6_checked : box13224_5_gram6.checkToFrom row13224Orientation.signs (fun _ => false) box13224_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box13224_5_gram6_run (by decide +kernel)

def box13224_5_gram4 : Tree 12 := .split 25 0x84a94398a8946084a86484a9a894a864406184a9a8946084a86464a361a3a031403184a94398a397a894a194a86496a39173 3 4 (70625152495751) box13224_5_gram5 box13224_5_gram6
private theorem box13224_5_gram4_checked : box13224_5_gram4.checkToFrom row13224Orientation.signs (fun _ => false) box13224_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box13224_5_gram4_run box13224_5_gram4_left_eq box13224_5_gram4_right_eq box13224_5_gram5_checked box13224_5_gram6_checked

def box13224_5_gram2 : Tree 12 := .split 2 0x60323260 3 9 (162505405643904) box13224_5_gram3 box13224_5_gram4
private theorem box13224_5_gram2_checked : box13224_5_gram2.checkToFrom row13224Orientation.signs (fun _ => false) box13224_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box13224_5_gram2_run box13224_5_gram2_left_eq box13224_5_gram2_right_eq box13224_5_gram3_checked box13224_5_gram4_checked

def box13224_5_gram0 : Tree 12 := .split 31 0x84a9a894a86484a9a8946084a86484a9a894a864537184a95197a894a86484a951b79175a894a8645173a06360327631403175b984a943a661a4a86464a3 3 9 (117528569079968) box13224_5_gram1 box13224_5_gram2
private theorem box13224_5_gram0_checked : box13224_5_gram0.checkToFrom row13224Orientation.signs (fun _ => false) box13224_5_start = true :=
  Tree.checkToFrom_split_eq box13224_5_gram0_run box13224_5_gram0_left_eq box13224_5_gram0_right_eq box13224_5_gram1_checked box13224_5_gram2_checked

def box13224_5 : CoherenceTree 12 := .box box13224_5_gram0

theorem box13224_5_checked : box13224_5.withAngles row13224Pattern row13224Orientation.signs row13224Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13224Pattern) (s := row13224Orientation.signs) (cuts := row13224Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box13224_5_gram0)
    box13224_5_start_eq box13224_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
