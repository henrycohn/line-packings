module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30204 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30204_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30204Pattern row30204Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box30204_2_start : Option (Grid 12) := box30204_2_startRows.map Grid.ofRows
private theorem box30204_2_start_eq : (some (angleStart row30204Pattern row30204Cuts (204896190859312, 205265626766245))) = box30204_2_start := by decide +kernel

private def box30204_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_2_start.bind (run row30204Orientation.signs 10 0x21baa164618481b99864439798a682a642a66194))).map Grid.toRows)
private def box30204_2_gram0_run0 : Option (Grid 12) := box30204_2_gram0_run0Rows.map Grid.ofRows
private theorem box30204_2_gram0_run0_eq : (box30204_2_start.bind (run row30204Orientation.signs 10 0x21baa164618481b99864439798a682a642a66194)) = box30204_2_gram0_run0 := by decide +kernel

private theorem box30204_2_gram0_run : box30204_2_start.bind (run row30204Orientation.signs 10 0x21baa164618481b99864439798a682a642a66194) = box30204_2_gram0_run0 :=
  box30204_2_gram0_run0_eq

private def box30204_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_2_gram0_run0 0 0 3 4 (81840281067037) false).map Grid.toRows)
private def box30204_2_gram0_left : Option (Grid 12) := box30204_2_gram0_leftRows.map Grid.ofRows
private theorem box30204_2_gram0_left_eq : splitChild? row30204Orientation.signs box30204_2_gram0_run0 0 0 3 4 (81840281067037) false = box30204_2_gram0_left := by decide +kernel

private def box30204_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_2_gram0_run0 0 0 3 4 (81840281067037) true).map Grid.toRows)
private def box30204_2_gram0_right : Option (Grid 12) := box30204_2_gram0_rightRows.map Grid.ofRows
private theorem box30204_2_gram0_right_eq : splitChild? row30204Orientation.signs box30204_2_gram0_run0 0 0 3 4 (81840281067037) true = box30204_2_gram0_right := by decide +kernel

private def box30204_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_2_gram0_left.bind (run row30204Orientation.signs 4 0x312032a7a364a394))).map Grid.toRows)
private def box30204_2_gram1_run0 : Option (Grid 12) := box30204_2_gram1_run0Rows.map Grid.ofRows
private theorem box30204_2_gram1_run0_eq : (box30204_2_gram0_left.bind (run row30204Orientation.signs 4 0x312032a7a364a394)) = box30204_2_gram1_run0 := by decide +kernel

private theorem box30204_2_gram1_run : box30204_2_gram0_left.bind (run row30204Orientation.signs 4 0x312032a7a364a394) = box30204_2_gram1_run0 :=
  box30204_2_gram1_run0_eq

private def box30204_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_2_gram1_run0 0 0 3 4 (49334273111839) false).map Grid.toRows)
private def box30204_2_gram1_left : Option (Grid 12) := box30204_2_gram1_leftRows.map Grid.ofRows
private theorem box30204_2_gram1_left_eq : splitChild? row30204Orientation.signs box30204_2_gram1_run0 0 0 3 4 (49334273111839) false = box30204_2_gram1_left := by decide +kernel

private def box30204_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_2_gram1_run0 0 0 3 4 (49334273111839) true).map Grid.toRows)
private def box30204_2_gram1_right : Option (Grid 12) := box30204_2_gram1_rightRows.map Grid.ofRows
private theorem box30204_2_gram1_right_eq : splitChild? row30204Orientation.signs box30204_2_gram1_run0 0 0 3 4 (49334273111839) true = box30204_2_gram1_right := by decide +kernel

private def box30204_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_2_gram1_left.bind (run row30204Orientation.signs 24 0x30626042603232414231403121304320312032a7a264326442632163614340314230312021ba32a7a364a16461434031))).map Grid.toRows)
private def box30204_2_gram2_run0 : Option (Grid 12) := box30204_2_gram2_run0Rows.map Grid.ofRows
private theorem box30204_2_gram2_run0_eq : (box30204_2_gram1_left.bind (run row30204Orientation.signs 24 0x30626042603232414231403121304320312032a7a264326442632163614340314230312021ba32a7a364a16461434031)) = box30204_2_gram2_run0 := by decide +kernel

private theorem box30204_2_gram2_run : box30204_2_gram1_left.bind (run row30204Orientation.signs 24 0x30626042603232414231403121304320312032a7a264326442632163614340314230312021ba32a7a364a16461434031) = box30204_2_gram2_run0 :=
  box30204_2_gram2_run0_eq

def box30204_2_gram2 : Tree 12 := .close 24 0x30626042603232414231403121304320312032a7a264326442632163614340314230312021ba32a7a364a16461434031
private theorem box30204_2_gram2_checked : box30204_2_gram2.checkToFrom row30204Orientation.signs (fun _ => false) box30204_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box30204_2_gram2_run (by decide +kernel)

private def box30204_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_2_gram1_right.bind (run row30204Orientation.signs 32 0x91b8b175918481647193b78387a231623142b3918261326142318230613021303120321082ba21ba81b9b2a8a184918461843184a16481648230613081b99184618431848143804360724072312081b9219774a6918476a376937193426381434230312081b932a793a6a89491849864a36486438143))).map Grid.toRows)
private def box30204_2_gram3_run0 : Option (Grid 12) := box30204_2_gram3_run0Rows.map Grid.ofRows
private theorem box30204_2_gram3_run0_eq : (box30204_2_gram1_right.bind (run row30204Orientation.signs 32 0x91b8b175918481647193b78387a231623142b3918261326142318230613021303120321082ba21ba81b9b2a8a184918461843184a16481648230613081b99184618431848143804360724072312081b9219774a6918476a376937193426381434230312081b932a793a6a89491849864a36486438143)) = box30204_2_gram3_run0 := by decide +kernel

private def box30204_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_2_gram3_run0.bind (run row30204Orientation.signs 27 0x91b8b175918481647193b78387a231623142b3918261326142318230613021303120321082ba21ba81b9b2a8a184918461843184a164))).map Grid.toRows)
private def box30204_2_gram3_run32 : Option (Grid 12) := box30204_2_gram3_run32Rows.map Grid.ofRows
private theorem box30204_2_gram3_run32_eq : (box30204_2_gram3_run0.bind (run row30204Orientation.signs 27 0x91b8b175918481647193b78387a231623142b3918261326142318230613021303120321082ba21ba81b9b2a8a184918461843184a164)) = box30204_2_gram3_run32 := by decide +kernel

private theorem box30204_2_gram3_run : box30204_2_gram1_right.bind (run row30204Orientation.signs 59 0x91b8b175918481647193b78387a231623142b3918261326142318230613021303120321082ba21ba81b9b2a8a184918461843184a16481648230613081b99184618431848143804360724072312081b9219774a6918476a376937193426381434230312081b932a793a6a89491849864a36486438143) = box30204_2_gram3_run32 :=
  run_from_eq row30204Orientation.signs 32 27 0x91b8b175918481647193b78387a231623142b3918261326142318230613021303120321082ba21ba81b9b2a8a184918461843184a16481648230613081b99184618431848143804360724072312081b9219774a6918476a376937193426381434230312081b932a793a6a89491849864a36486438143 box30204_2_gram3_run0_eq (box30204_2_gram3_run32_eq)

def box30204_2_gram3 : Tree 12 := .close 59 0x91b8b175918481647193b78387a231623142b3918261326142318230613021303120321082ba21ba81b9b2a8a184918461843184a16481648230613081b99184618431848143804360724072312081b9219774a6918476a376937193426381434230312081b932a793a6a89491849864a36486438143
private theorem box30204_2_gram3_checked : box30204_2_gram3.checkToFrom row30204Orientation.signs (fun _ => false) box30204_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box30204_2_gram3_run (by decide +kernel)

def box30204_2_gram1 : Tree 12 := .split 4 0x312032a7a364a394 3 4 (49334273111839) box30204_2_gram2 box30204_2_gram3
private theorem box30204_2_gram1_checked : box30204_2_gram1.checkToFrom row30204Orientation.signs (fun _ => false) box30204_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box30204_2_gram1_run box30204_2_gram1_left_eq box30204_2_gram1_right_eq box30204_2_gram2_checked box30204_2_gram3_checked

private def box30204_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_2_gram0_right.bind (run row30204Orientation.signs 31 0x8241823142318230213031204210321082ba81b92196918461843184816492316130312081b9219791848164719361526032213031203210318432646543))).map Grid.toRows)
private def box30204_2_gram4_run0 : Option (Grid 12) := box30204_2_gram4_run0Rows.map Grid.ofRows
private theorem box30204_2_gram4_run0_eq : (box30204_2_gram0_right.bind (run row30204Orientation.signs 31 0x8241823142318230213031204210321082ba81b92196918461843184816492316130312081b9219791848164719361526032213031203210318432646543)) = box30204_2_gram4_run0 := by decide +kernel

private theorem box30204_2_gram4_run : box30204_2_gram0_right.bind (run row30204Orientation.signs 31 0x8241823142318230213031204210321082ba81b92196918461843184816492316130312081b9219791848164719361526032213031203210318432646543) = box30204_2_gram4_run0 :=
  box30204_2_gram4_run0_eq

def box30204_2_gram4 : Tree 12 := .close 31 0x8241823142318230213031204210321082ba81b92196918461843184816492316130312081b9219791848164719361526032213031203210318432646543
private theorem box30204_2_gram4_checked : box30204_2_gram4.checkToFrom row30204Orientation.signs (fun _ => false) box30204_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box30204_2_gram4_run (by decide +kernel)

def box30204_2_gram0 : Tree 12 := .split 10 0x21baa164618481b99864439798a682a642a66194 3 4 (81840281067037) box30204_2_gram1 box30204_2_gram4
private theorem box30204_2_gram0_checked : box30204_2_gram0.checkToFrom row30204Orientation.signs (fun _ => false) box30204_2_start = true :=
  Tree.checkToFrom_split_eq box30204_2_gram0_run box30204_2_gram0_left_eq box30204_2_gram0_right_eq box30204_2_gram1_checked box30204_2_gram4_checked

def box30204_2 : CoherenceTree 12 := .box box30204_2_gram0

theorem box30204_2_checked : box30204_2.withAngles row30204Pattern row30204Orientation.signs row30204Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30204Pattern) (s := row30204Orientation.signs) (cuts := row30204Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box30204_2_gram0)
    box30204_2_start_eq box30204_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
