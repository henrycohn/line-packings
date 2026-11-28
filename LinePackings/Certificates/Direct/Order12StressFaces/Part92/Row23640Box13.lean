module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23640Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23640Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23640 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23640_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23640Pattern row23640Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box23640_13_start : Option (Grid 12) := box23640_13_startRows.map Grid.ofRows
private theorem box23640_13_start_eq : (some (angleStart row23640Pattern row23640Cuts (209329421742506, 209698857649439))) = box23640_13_start := by decide +kernel

private def box23640_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23640_13_start.bind (run row23640Orientation.signs 32 0x94a7975363527532321097a4946021306420321094a797a440612130321094a79753615275325021946021602130321021659183985343b26152604285715371735185312160213064203210))).map Grid.toRows)
private def box23640_13_gram0_run0 : Option (Grid 12) := box23640_13_gram0_run0Rows.map Grid.ofRows
private theorem box23640_13_gram0_run0_eq : (box23640_13_start.bind (run row23640Orientation.signs 32 0x94a7975363527532321097a4946021306420321094a797a440612130321094a79753615275325021946021602130321021659183985343b26152604285715371735185312160213064203210)) = box23640_13_gram0_run0 := by decide +kernel

private def box23640_13_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23640_13_gram0_run0.bind (run row23640Orientation.signs 6 0x94a7975363527532321097a4))).map Grid.toRows)
private def box23640_13_gram0_run32 : Option (Grid 12) := box23640_13_gram0_run32Rows.map Grid.ofRows
private theorem box23640_13_gram0_run32_eq : (box23640_13_gram0_run0.bind (run row23640Orientation.signs 6 0x94a7975363527532321097a4)) = box23640_13_gram0_run32 := by decide +kernel

private theorem box23640_13_gram0_run : box23640_13_start.bind (run row23640Orientation.signs 38 0x94a7975363527532321097a4946021306420321094a797a440612130321094a79753615275325021946021602130321021659183985343b26152604285715371735185312160213064203210) = box23640_13_gram0_run32 :=
  run_from_eq row23640Orientation.signs 32 6 0x94a7975363527532321097a4946021306420321094a797a440612130321094a79753615275325021946021602130321021659183985343b26152604285715371735185312160213064203210 box23640_13_gram0_run0_eq (box23640_13_gram0_run32_eq)

private def box23640_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23640Orientation.signs box23640_13_gram0_run32 0 0 3 4 (97095906555953) false).map Grid.toRows)
private def box23640_13_gram0_left : Option (Grid 12) := box23640_13_gram0_leftRows.map Grid.ofRows
private theorem box23640_13_gram0_left_eq : splitChild? row23640Orientation.signs box23640_13_gram0_run32 0 0 3 4 (97095906555953) false = box23640_13_gram0_left := by decide +kernel

private def box23640_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23640Orientation.signs box23640_13_gram0_run32 0 0 3 4 (97095906555953) true).map Grid.toRows)
private def box23640_13_gram0_right : Option (Grid 12) := box23640_13_gram0_rightRows.map Grid.ofRows
private theorem box23640_13_gram0_right_eq : splitChild? row23640Orientation.signs box23640_13_gram0_run32 0 0 3 4 (97095906555953) true = box23640_13_gram0_right := by decide +kernel

private def box23640_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23640_13_gram0_left.bind (run row23640Orientation.signs 19 0x94a797a494a797a494a797a494a797a494a797a494a797a49460642094a797a4405154325431))).map Grid.toRows)
private def box23640_13_gram1_run0 : Option (Grid 12) := box23640_13_gram1_run0Rows.map Grid.ofRows
private theorem box23640_13_gram1_run0_eq : (box23640_13_gram0_left.bind (run row23640Orientation.signs 19 0x94a797a494a797a494a797a494a797a494a797a494a797a49460642094a797a4405154325431)) = box23640_13_gram1_run0 := by decide +kernel

private theorem box23640_13_gram1_run : box23640_13_gram0_left.bind (run row23640Orientation.signs 19 0x94a797a494a797a494a797a494a797a494a797a494a797a49460642094a797a4405154325431) = box23640_13_gram1_run0 :=
  box23640_13_gram1_run0_eq

private def box23640_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23640Orientation.signs box23640_13_gram1_run0 0 0 3 4 (65424895066422) false).map Grid.toRows)
private def box23640_13_gram1_left : Option (Grid 12) := box23640_13_gram1_leftRows.map Grid.ofRows
private theorem box23640_13_gram1_left_eq : splitChild? row23640Orientation.signs box23640_13_gram1_run0 0 0 3 4 (65424895066422) false = box23640_13_gram1_left := by decide +kernel

private def box23640_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23640Orientation.signs box23640_13_gram1_run0 0 0 3 4 (65424895066422) true).map Grid.toRows)
private def box23640_13_gram1_right : Option (Grid 12) := box23640_13_gram1_rightRows.map Grid.ofRows
private theorem box23640_13_gram1_right_eq : splitChild? row23640Orientation.signs box23640_13_gram1_run0 0 0 3 4 (65424895066422) true = box23640_13_gram1_right := by decide +kernel

private def box23640_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23640_13_gram1_left.bind (run row23640Orientation.signs 32 0x9076709597a470949753904350624062604276906490946094a7957697a470947643904360426490946094a797a4904340519460642094a797a490436042543240519460642094a797a442539043543240515431))).map Grid.toRows)
private def box23640_13_gram2_run0 : Option (Grid 12) := box23640_13_gram2_run0Rows.map Grid.ofRows
private theorem box23640_13_gram2_run0_eq : (box23640_13_gram1_left.bind (run row23640Orientation.signs 32 0x9076709597a470949753904350624062604276906490946094a7957697a470947643904360426490946094a797a4904340519460642094a797a490436042543240519460642094a797a442539043543240515431)) = box23640_13_gram2_run0 := by decide +kernel

private def box23640_13_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23640_13_gram2_run0.bind (run row23640Orientation.signs 10 0x9076709597a47094975390435062406260427690))).map Grid.toRows)
private def box23640_13_gram2_run32 : Option (Grid 12) := box23640_13_gram2_run32Rows.map Grid.ofRows
private theorem box23640_13_gram2_run32_eq : (box23640_13_gram2_run0.bind (run row23640Orientation.signs 10 0x9076709597a47094975390435062406260427690)) = box23640_13_gram2_run32 := by decide +kernel

private theorem box23640_13_gram2_run : box23640_13_gram1_left.bind (run row23640Orientation.signs 42 0x9076709597a470949753904350624062604276906490946094a7957697a470947643904360426490946094a797a4904340519460642094a797a490436042543240519460642094a797a442539043543240515431) = box23640_13_gram2_run32 :=
  run_from_eq row23640Orientation.signs 32 10 0x9076709597a470949753904350624062604276906490946094a7957697a470947643904360426490946094a797a4904340519460642094a797a490436042543240519460642094a797a442539043543240515431 box23640_13_gram2_run0_eq (box23640_13_gram2_run32_eq)

def box23640_13_gram2 : Tree 12 := .close 42 0x9076709597a470949753904350624062604276906490946094a7957697a470947643904360426490946094a797a4904340519460642094a797a490436042543240519460642094a797a442539043543240515431
private theorem box23640_13_gram2_checked : box23640_13_gram2.checkToFrom row23640Orientation.signs (fun _ => false) box23640_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box23640_13_gram2_run (by decide +kernel)

private def box23640_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23640_13_gram1_right.bind (run row23640Orientation.signs 19 0x53745493537194a79576739597a476436352649094603240642094a797a49453904354324031))).map Grid.toRows)
private def box23640_13_gram3_run0 : Option (Grid 12) := box23640_13_gram3_run0Rows.map Grid.ofRows
private theorem box23640_13_gram3_run0_eq : (box23640_13_gram1_right.bind (run row23640Orientation.signs 19 0x53745493537194a79576739597a476436352649094603240642094a797a49453904354324031)) = box23640_13_gram3_run0 := by decide +kernel

private theorem box23640_13_gram3_run : box23640_13_gram1_right.bind (run row23640Orientation.signs 19 0x53745493537194a79576739597a476436352649094603240642094a797a49453904354324031) = box23640_13_gram3_run0 :=
  box23640_13_gram3_run0_eq

def box23640_13_gram3 : Tree 12 := .close 19 0x53745493537194a79576739597a476436352649094603240642094a797a49453904354324031
private theorem box23640_13_gram3_checked : box23640_13_gram3.checkToFrom row23640Orientation.signs (fun _ => false) box23640_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box23640_13_gram3_run (by decide +kernel)

def box23640_13_gram1 : Tree 12 := .split 19 0x94a797a494a797a494a797a494a797a494a797a494a797a49460642094a797a4405154325431 3 4 (65424895066422) box23640_13_gram2 box23640_13_gram3
private theorem box23640_13_gram1_checked : box23640_13_gram1.checkToFrom row23640Orientation.signs (fun _ => false) box23640_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box23640_13_gram1_run box23640_13_gram1_left_eq box23640_13_gram1_right_eq box23640_13_gram2_checked box23640_13_gram3_checked

private def box23640_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23640_13_gram0_right.bind (run row23640Orientation.signs 19 0x53979576739597a4736464739753945376437532543194a7437697a473646473547376439431))).map Grid.toRows)
private def box23640_13_gram4_run0 : Option (Grid 12) := box23640_13_gram4_run0Rows.map Grid.ofRows
private theorem box23640_13_gram4_run0_eq : (box23640_13_gram0_right.bind (run row23640Orientation.signs 19 0x53979576739597a4736464739753945376437532543194a7437697a473646473547376439431)) = box23640_13_gram4_run0 := by decide +kernel

private theorem box23640_13_gram4_run : box23640_13_gram0_right.bind (run row23640Orientation.signs 19 0x53979576739597a4736464739753945376437532543194a7437697a473646473547376439431) = box23640_13_gram4_run0 :=
  box23640_13_gram4_run0_eq

def box23640_13_gram4 : Tree 12 := .close 19 0x53979576739597a4736464739753945376437532543194a7437697a473646473547376439431
private theorem box23640_13_gram4_checked : box23640_13_gram4.checkToFrom row23640Orientation.signs (fun _ => false) box23640_13_gram0_right = true :=
  Tree.checkToFrom_close_eq box23640_13_gram4_run (by decide +kernel)

def box23640_13_gram0 : Tree 12 := .split 38 0x94a7975363527532321097a4946021306420321094a797a440612130321094a79753615275325021946021602130321021659183985343b26152604285715371735185312160213064203210 3 4 (97095906555953) box23640_13_gram1 box23640_13_gram4
private theorem box23640_13_gram0_checked : box23640_13_gram0.checkToFrom row23640Orientation.signs (fun _ => false) box23640_13_start = true :=
  Tree.checkToFrom_split_eq box23640_13_gram0_run box23640_13_gram0_left_eq box23640_13_gram0_right_eq box23640_13_gram1_checked box23640_13_gram4_checked

def box23640_13 : CoherenceTree 12 := .box box23640_13_gram0

theorem box23640_13_checked : box23640_13.withAngles row23640Pattern row23640Orientation.signs row23640Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23640Pattern) (s := row23640Orientation.signs) (cuts := row23640Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box23640_13_gram0)
    box23640_13_start_eq box23640_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
