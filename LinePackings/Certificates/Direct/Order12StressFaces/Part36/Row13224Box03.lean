module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13224Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13224Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13224 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13224_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13224Pattern row13224Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box13224_3_start : Option (Grid 12) := box13224_3_startRows.map Grid.ofRows
private theorem box13224_3_start_eq : (some (angleStart row13224Pattern row13224Cuts (206373934487043, 206743370393976))) = box13224_3_start := by decide +kernel

private def box13224_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_3_start.bind (run row13224Orientation.signs 17 0x537184a95197a894a86484a951b7a894a8645173403175b984a943a661a4a86464a3))).map Grid.toRows)
private def box13224_3_gram0_run0 : Option (Grid 12) := box13224_3_gram0_run0Rows.map Grid.ofRows
private theorem box13224_3_gram0_run0_eq : (box13224_3_start.bind (run row13224Orientation.signs 17 0x537184a95197a894a86484a951b7a894a8645173403175b984a943a661a4a86464a3)) = box13224_3_gram0_run0 := by decide +kernel

private theorem box13224_3_gram0_run : box13224_3_start.bind (run row13224Orientation.signs 17 0x537184a95197a894a86484a951b7a894a8645173403175b984a943a661a4a86464a3) = box13224_3_gram0_run0 :=
  box13224_3_gram0_run0_eq

private def box13224_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_3_gram0_run0 0 0 3 9 (116139792878994) false).map Grid.toRows)
private def box13224_3_gram0_left : Option (Grid 12) := box13224_3_gram0_leftRows.map Grid.ofRows
private theorem box13224_3_gram0_left_eq : splitChild? row13224Orientation.signs box13224_3_gram0_run0 0 0 3 9 (116139792878994) false = box13224_3_gram0_left := by decide +kernel

private def box13224_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_3_gram0_run0 0 0 3 9 (116139792878994) true).map Grid.toRows)
private def box13224_3_gram0_right : Option (Grid 12) := box13224_3_gram0_rightRows.map Grid.ofRows
private theorem box13224_3_gram0_right_eq : splitChild? row13224Orientation.signs box13224_3_gram0_run0 0 0 3 9 (116139792878994) true = box13224_3_gram0_right := by decide +kernel

private def box13224_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_3_gram0_left.bind (run row13224Orientation.signs 32 0x43a9a3b793b743b7b3a7b397b395a394ba435371746143616130639893b75397b395b37560845173603276a13260613084a9539896a4a8946084964360323260))).map Grid.toRows)
private def box13224_3_gram1_run0 : Option (Grid 12) := box13224_3_gram1_run0Rows.map Grid.ofRows
private theorem box13224_3_gram1_run0_eq : (box13224_3_gram0_left.bind (run row13224Orientation.signs 32 0x43a9a3b793b743b7b3a7b397b395a394ba435371746143616130639893b75397b395b37560845173603276a13260613084a9539896a4a8946084964360323260)) = box13224_3_gram1_run0 := by decide +kernel

private theorem box13224_3_gram1_run : box13224_3_gram0_left.bind (run row13224Orientation.signs 32 0x43a9a3b793b743b7b3a7b397b395a394ba435371746143616130639893b75397b395b37560845173603276a13260613084a9539896a4a8946084964360323260) = box13224_3_gram1_run0 :=
  box13224_3_gram1_run0_eq

def box13224_3_gram1 : Tree 12 := .close 32 0x43a9a3b793b743b7b3a7b397b395a394ba435371746143616130639893b75397b395b37560845173603276a13260613084a9539896a4a8946084964360323260
private theorem box13224_3_gram1_checked : box13224_3_gram1.checkToFrom row13224Orientation.signs (fun _ => false) box13224_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box13224_3_gram1_run (by decide +kernel)

private def box13224_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_3_gram0_right.bind (run row13224Orientation.signs 18 0x84a996a8a89484a9a8946084a8646032326084a9a8946084a86484a9a894a86460323260))).map Grid.toRows)
private def box13224_3_gram2_run0 : Option (Grid 12) := box13224_3_gram2_run0Rows.map Grid.ofRows
private theorem box13224_3_gram2_run0_eq : (box13224_3_gram0_right.bind (run row13224Orientation.signs 18 0x84a996a8a89484a9a8946084a8646032326084a9a8946084a86484a9a894a86460323260)) = box13224_3_gram2_run0 := by decide +kernel

private theorem box13224_3_gram2_run : box13224_3_gram0_right.bind (run row13224Orientation.signs 18 0x84a996a8a89484a9a8946084a8646032326084a9a8946084a86484a9a894a86460323260) = box13224_3_gram2_run0 :=
  box13224_3_gram2_run0_eq

private def box13224_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_3_gram2_run0 0 0 3 4 (69613797840712) false).map Grid.toRows)
private def box13224_3_gram2_left : Option (Grid 12) := box13224_3_gram2_leftRows.map Grid.ofRows
private theorem box13224_3_gram2_left_eq : splitChild? row13224Orientation.signs box13224_3_gram2_run0 0 0 3 4 (69613797840712) false = box13224_3_gram2_left := by decide +kernel

private def box13224_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_3_gram2_run0 0 0 3 4 (69613797840712) true).map Grid.toRows)
private def box13224_3_gram2_right : Option (Grid 12) := box13224_3_gram2_rightRows.map Grid.ofRows
private theorem box13224_3_gram2_right_eq : splitChild? row13224Orientation.signs box13224_3_gram2_run0 0 0 3 4 (69613797840712) true = box13224_3_gram2_right := by decide +kernel

private def box13224_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_3_gram2_left.bind (run row13224Orientation.signs 32 0x215021303210217672635162506276a172516031326021507230613021305120659770955062603276a19641904160313260613021306597638491439043604376a1406140316130))).map Grid.toRows)
private def box13224_3_gram3_run0 : Option (Grid 12) := box13224_3_gram3_run0Rows.map Grid.ofRows
private theorem box13224_3_gram3_run0_eq : (box13224_3_gram2_left.bind (run row13224Orientation.signs 32 0x215021303210217672635162506276a172516031326021507230613021305120659770955062603276a19641904160313260613021306597638491439043604376a1406140316130)) = box13224_3_gram3_run0 := by decide +kernel

private def box13224_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_3_gram3_run0.bind (run row13224Orientation.signs 4 0x2150213032102176))).map Grid.toRows)
private def box13224_3_gram3_run32 : Option (Grid 12) := box13224_3_gram3_run32Rows.map Grid.ofRows
private theorem box13224_3_gram3_run32_eq : (box13224_3_gram3_run0.bind (run row13224Orientation.signs 4 0x2150213032102176)) = box13224_3_gram3_run32 := by decide +kernel

private theorem box13224_3_gram3_run : box13224_3_gram2_left.bind (run row13224Orientation.signs 36 0x215021303210217672635162506276a172516031326021507230613021305120659770955062603276a19641904160313260613021306597638491439043604376a1406140316130) = box13224_3_gram3_run32 :=
  run_from_eq row13224Orientation.signs 32 4 0x215021303210217672635162506276a172516031326021507230613021305120659770955062603276a19641904160313260613021306597638491439043604376a1406140316130 box13224_3_gram3_run0_eq (box13224_3_gram3_run32_eq)

def box13224_3_gram3 : Tree 12 := .close 36 0x215021303210217672635162506276a172516031326021507230613021305120659770955062603276a19641904160313260613021306597638491439043604376a1406140316130
private theorem box13224_3_gram3_checked : box13224_3_gram3.checkToFrom row13224Orientation.signs (fun _ => false) box13224_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box13224_3_gram3_run (by decide +kernel)

private def box13224_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_3_gram2_right.bind (run row13224Orientation.signs 7 0x6431436061306320608464a34031))).map Grid.toRows)
private def box13224_3_gram4_run0 : Option (Grid 12) := box13224_3_gram4_run0Rows.map Grid.ofRows
private theorem box13224_3_gram4_run0_eq : (box13224_3_gram2_right.bind (run row13224Orientation.signs 7 0x6431436061306320608464a34031)) = box13224_3_gram4_run0 := by decide +kernel

private theorem box13224_3_gram4_run : box13224_3_gram2_right.bind (run row13224Orientation.signs 7 0x6431436061306320608464a34031) = box13224_3_gram4_run0 :=
  box13224_3_gram4_run0_eq

def box13224_3_gram4 : Tree 12 := .close 7 0x6431436061306320608464a34031
private theorem box13224_3_gram4_checked : box13224_3_gram4.checkToFrom row13224Orientation.signs (fun _ => false) box13224_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box13224_3_gram4_run (by decide +kernel)

def box13224_3_gram2 : Tree 12 := .split 18 0x84a996a8a89484a9a8946084a8646032326084a9a8946084a86484a9a894a86460323260 3 4 (69613797840712) box13224_3_gram3 box13224_3_gram4
private theorem box13224_3_gram2_checked : box13224_3_gram2.checkToFrom row13224Orientation.signs (fun _ => false) box13224_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box13224_3_gram2_run box13224_3_gram2_left_eq box13224_3_gram2_right_eq box13224_3_gram3_checked box13224_3_gram4_checked

def box13224_3_gram0 : Tree 12 := .split 17 0x537184a95197a894a86484a951b7a894a8645173403175b984a943a661a4a86464a3 3 9 (116139792878994) box13224_3_gram1 box13224_3_gram2
private theorem box13224_3_gram0_checked : box13224_3_gram0.checkToFrom row13224Orientation.signs (fun _ => false) box13224_3_start = true :=
  Tree.checkToFrom_split_eq box13224_3_gram0_run box13224_3_gram0_left_eq box13224_3_gram0_right_eq box13224_3_gram1_checked box13224_3_gram2_checked

def box13224_3 : CoherenceTree 12 := .box box13224_3_gram0

theorem box13224_3_checked : box13224_3.withAngles row13224Pattern row13224Orientation.signs row13224Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13224Pattern) (s := row13224Orientation.signs) (cuts := row13224Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box13224_3_gram0)
    box13224_3_start_eq box13224_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
