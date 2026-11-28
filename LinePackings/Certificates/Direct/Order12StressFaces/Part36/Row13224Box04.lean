module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13224Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13224Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13224 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13224_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13224Pattern row13224Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box13224_4_start : Option (Grid 12) := box13224_4_startRows.map Grid.ofRows
private theorem box13224_4_start_eq : (some (angleStart row13224Pattern row13224Cuts (206743370393976, 207112806300908))) = box13224_4_start := by decide +kernel

private def box13224_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_4_start.bind (run row13224Orientation.signs 20 0x84a9a894a864537184a95197a8946084a86484a951b7a8645173403175b984a943a661a4a86464a3))).map Grid.toRows)
private def box13224_4_gram0_run0 : Option (Grid 12) := box13224_4_gram0_run0Rows.map Grid.ofRows
private theorem box13224_4_gram0_run0_eq : (box13224_4_start.bind (run row13224Orientation.signs 20 0x84a9a894a864537184a95197a8946084a86484a951b7a8645173403175b984a943a661a4a86464a3)) = box13224_4_gram0_run0 := by decide +kernel

private theorem box13224_4_gram0_run : box13224_4_start.bind (run row13224Orientation.signs 20 0x84a9a894a864537184a95197a8946084a86484a951b7a8645173403175b984a943a661a4a86464a3) = box13224_4_gram0_run0 :=
  box13224_4_gram0_run0_eq

private def box13224_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_4_gram0_run0 0 0 3 9 (116833522949415) false).map Grid.toRows)
private def box13224_4_gram0_left : Option (Grid 12) := box13224_4_gram0_leftRows.map Grid.ofRows
private theorem box13224_4_gram0_left_eq : splitChild? row13224Orientation.signs box13224_4_gram0_run0 0 0 3 9 (116833522949415) false = box13224_4_gram0_left := by decide +kernel

private def box13224_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_4_gram0_run0 0 0 3 9 (116833522949415) true).map Grid.toRows)
private def box13224_4_gram0_right : Option (Grid 12) := box13224_4_gram0_rightRows.map Grid.ofRows
private theorem box13224_4_gram0_right_eq : splitChild? row13224Orientation.signs box13224_4_gram0_run0 0 0 3 9 (116833522949415) true = box13224_4_gram0_right := by decide +kernel

private def box13224_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_4_gram0_left.bind (run row13224Orientation.signs 32 0xa571a56161507130652050b96098b097b09570959075a19451735062603265719031603132606130639893b75397a586b395b375917560845173603276a13260613084a9539896a4a8946084a864964360323260))).map Grid.toRows)
private def box13224_4_gram1_run0 : Option (Grid 12) := box13224_4_gram1_run0Rows.map Grid.ofRows
private theorem box13224_4_gram1_run0_eq : (box13224_4_gram0_left.bind (run row13224Orientation.signs 32 0xa571a56161507130652050b96098b097b09570959075a19451735062603265719031603132606130639893b75397a586b395b375917560845173603276a13260613084a9539896a4a8946084a864964360323260)) = box13224_4_gram1_run0 := by decide +kernel

private def box13224_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_4_gram1_run0.bind (run row13224Orientation.signs 10 0xa571a56161507130652050b96098b097b0957095))).map Grid.toRows)
private def box13224_4_gram1_run32 : Option (Grid 12) := box13224_4_gram1_run32Rows.map Grid.ofRows
private theorem box13224_4_gram1_run32_eq : (box13224_4_gram1_run0.bind (run row13224Orientation.signs 10 0xa571a56161507130652050b96098b097b0957095)) = box13224_4_gram1_run32 := by decide +kernel

private theorem box13224_4_gram1_run : box13224_4_gram0_left.bind (run row13224Orientation.signs 42 0xa571a56161507130652050b96098b097b09570959075a19451735062603265719031603132606130639893b75397a586b395b375917560845173603276a13260613084a9539896a4a8946084a864964360323260) = box13224_4_gram1_run32 :=
  run_from_eq row13224Orientation.signs 32 10 0xa571a56161507130652050b96098b097b09570959075a19451735062603265719031603132606130639893b75397a586b395b375917560845173603276a13260613084a9539896a4a8946084a864964360323260 box13224_4_gram1_run0_eq (box13224_4_gram1_run32_eq)

def box13224_4_gram1 : Tree 12 := .close 42 0xa571a56161507130652050b96098b097b09570959075a19451735062603265719031603132606130639893b75397a586b395b375917560845173603276a13260613084a9539896a4a8946084a864964360323260
private theorem box13224_4_gram1_checked : box13224_4_gram1.checkToFrom row13224Orientation.signs (fun _ => false) box13224_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box13224_4_gram1_run (by decide +kernel)

private def box13224_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_4_gram0_right.bind (run row13224Orientation.signs 25 0x84a96597a894608476a1613084a996a8a8946084a86484a9a894a8646032326084a9a8946084a8646032326084a9a8946084))).map Grid.toRows)
private def box13224_4_gram2_run0 : Option (Grid 12) := box13224_4_gram2_run0Rows.map Grid.ofRows
private theorem box13224_4_gram2_run0_eq : (box13224_4_gram0_right.bind (run row13224Orientation.signs 25 0x84a96597a894608476a1613084a996a8a8946084a86484a9a894a8646032326084a9a8946084a8646032326084a9a8946084)) = box13224_4_gram2_run0 := by decide +kernel

private theorem box13224_4_gram2_run : box13224_4_gram0_right.bind (run row13224Orientation.signs 25 0x84a96597a894608476a1613084a996a8a8946084a86484a9a894a8646032326084a9a8946084a8646032326084a9a8946084) = box13224_4_gram2_run0 :=
  box13224_4_gram2_run0_eq

private def box13224_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_4_gram2_run0 0 0 3 4 (68952396905973) false).map Grid.toRows)
private def box13224_4_gram2_left : Option (Grid 12) := box13224_4_gram2_leftRows.map Grid.ofRows
private theorem box13224_4_gram2_left_eq : splitChild? row13224Orientation.signs box13224_4_gram2_run0 0 0 3 4 (68952396905973) false = box13224_4_gram2_left := by decide +kernel

private def box13224_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_4_gram2_run0 0 0 3 4 (68952396905973) true).map Grid.toRows)
private def box13224_4_gram2_right : Option (Grid 12) := box13224_4_gram2_rightRows.map Grid.ofRows
private theorem box13224_4_gram2_right_eq : splitChild? row13224Orientation.signs box13224_4_gram2_run0 0 0 3 4 (68952396905973) true = box13224_4_gram2_right := by decide +kernel

private def box13224_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_4_gram2_left.bind (run row13224Orientation.signs 32 0x60212160215021303210217672635062603276a16031326072306130213065976043603276a1706140619641603132606130709563849143904360435062406190414031))).map Grid.toRows)
private def box13224_4_gram3_run0 : Option (Grid 12) := box13224_4_gram3_run0Rows.map Grid.ofRows
private theorem box13224_4_gram3_run0_eq : (box13224_4_gram2_left.bind (run row13224Orientation.signs 32 0x60212160215021303210217672635062603276a16031326072306130213065976043603276a1706140619641603132606130709563849143904360435062406190414031)) = box13224_4_gram3_run0 := by decide +kernel

private def box13224_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_4_gram3_run0.bind (run row13224Orientation.signs 2 0x60212160))).map Grid.toRows)
private def box13224_4_gram3_run32 : Option (Grid 12) := box13224_4_gram3_run32Rows.map Grid.ofRows
private theorem box13224_4_gram3_run32_eq : (box13224_4_gram3_run0.bind (run row13224Orientation.signs 2 0x60212160)) = box13224_4_gram3_run32 := by decide +kernel

private theorem box13224_4_gram3_run : box13224_4_gram2_left.bind (run row13224Orientation.signs 34 0x60212160215021303210217672635062603276a16031326072306130213065976043603276a1706140619641603132606130709563849143904360435062406190414031) = box13224_4_gram3_run32 :=
  run_from_eq row13224Orientation.signs 32 2 0x60212160215021303210217672635062603276a16031326072306130213065976043603276a1706140619641603132606130709563849143904360435062406190414031 box13224_4_gram3_run0_eq (box13224_4_gram3_run32_eq)

def box13224_4_gram3 : Tree 12 := .close 34 0x60212160215021303210217672635062603276a16031326072306130213065976043603276a1706140619641603132606130709563849143904360435062406190414031
private theorem box13224_4_gram3_checked : box13224_4_gram3.checkToFrom row13224Orientation.signs (fun _ => false) box13224_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box13224_4_gram3_run (by decide +kernel)

private def box13224_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_4_gram2_right.bind (run row13224Orientation.signs 10 0x643143606340613063206084806464a380434031))).map Grid.toRows)
private def box13224_4_gram4_run0 : Option (Grid 12) := box13224_4_gram4_run0Rows.map Grid.ofRows
private theorem box13224_4_gram4_run0_eq : (box13224_4_gram2_right.bind (run row13224Orientation.signs 10 0x643143606340613063206084806464a380434031)) = box13224_4_gram4_run0 := by decide +kernel

private theorem box13224_4_gram4_run : box13224_4_gram2_right.bind (run row13224Orientation.signs 10 0x643143606340613063206084806464a380434031) = box13224_4_gram4_run0 :=
  box13224_4_gram4_run0_eq

def box13224_4_gram4 : Tree 12 := .close 10 0x643143606340613063206084806464a380434031
private theorem box13224_4_gram4_checked : box13224_4_gram4.checkToFrom row13224Orientation.signs (fun _ => false) box13224_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box13224_4_gram4_run (by decide +kernel)

def box13224_4_gram2 : Tree 12 := .split 25 0x84a96597a894608476a1613084a996a8a8946084a86484a9a894a8646032326084a9a8946084a8646032326084a9a8946084 3 4 (68952396905973) box13224_4_gram3 box13224_4_gram4
private theorem box13224_4_gram2_checked : box13224_4_gram2.checkToFrom row13224Orientation.signs (fun _ => false) box13224_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box13224_4_gram2_run box13224_4_gram2_left_eq box13224_4_gram2_right_eq box13224_4_gram3_checked box13224_4_gram4_checked

def box13224_4_gram0 : Tree 12 := .split 20 0x84a9a894a864537184a95197a8946084a86484a951b7a8645173403175b984a943a661a4a86464a3 3 9 (116833522949415) box13224_4_gram1 box13224_4_gram2
private theorem box13224_4_gram0_checked : box13224_4_gram0.checkToFrom row13224Orientation.signs (fun _ => false) box13224_4_start = true :=
  Tree.checkToFrom_split_eq box13224_4_gram0_run box13224_4_gram0_left_eq box13224_4_gram0_right_eq box13224_4_gram1_checked box13224_4_gram2_checked

def box13224_4 : CoherenceTree 12 := .box box13224_4_gram0

theorem box13224_4_checked : box13224_4.withAngles row13224Pattern row13224Orientation.signs row13224Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13224Pattern) (s := row13224Orientation.signs) (cuts := row13224Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box13224_4_gram0)
    box13224_4_start_eq box13224_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
