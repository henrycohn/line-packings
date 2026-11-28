module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30331Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30331Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30331 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30331_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30331Pattern row30331Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box30331_3_start : Option (Grid 12) := box30331_3_startRows.map Grid.ofRows
private theorem box30331_3_start_eq : (some (angleStart row30331Pattern row30331Cuts (206743370393976, 207112806300908))) = box30331_3_start := by decide +kernel

private def box30331_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_3_start.bind (run row30331Orientation.signs 19 0x327070329041327064a8a894918464a9329792a6a9b481b481b9a9b854984397a1b474938753))).map Grid.toRows)
private def box30331_3_gram0_run0 : Option (Grid 12) := box30331_3_gram0_run0Rows.map Grid.ofRows
private theorem box30331_3_gram0_run0_eq : (box30331_3_start.bind (run row30331Orientation.signs 19 0x327070329041327064a8a894918464a9329792a6a9b481b481b9a9b854984397a1b474938753)) = box30331_3_gram0_run0 := by decide +kernel

private theorem box30331_3_gram0_run : box30331_3_start.bind (run row30331Orientation.signs 19 0x327070329041327064a8a894918464a9329792a6a9b481b481b9a9b854984397a1b474938753) = box30331_3_gram0_run0 :=
  box30331_3_gram0_run0_eq

private def box30331_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_3_gram0_run0 0 0 4 7 (-81252656317785) false).map Grid.toRows)
private def box30331_3_gram0_left : Option (Grid 12) := box30331_3_gram0_leftRows.map Grid.ofRows
private theorem box30331_3_gram0_left_eq : splitChild? row30331Orientation.signs box30331_3_gram0_run0 0 0 4 7 (-81252656317785) false = box30331_3_gram0_left := by decide +kernel

private def box30331_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_3_gram0_run0 0 0 4 7 (-81252656317785) true).map Grid.toRows)
private def box30331_3_gram0_right : Option (Grid 12) := box30331_3_gram0_rightRows.map Grid.ofRows
private theorem box30331_3_gram0_right_eq : splitChild? row30331Orientation.signs box30331_3_gram0_run0 0 0 4 7 (-81252656317785) true = box30331_3_gram0_right := by decide +kernel

private def box30331_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_3_gram0_left.bind (run row30331Orientation.signs 5 0x42a6a27676a887b476a4))).map Grid.toRows)
private def box30331_3_gram1_run0 : Option (Grid 12) := box30331_3_gram1_run0Rows.map Grid.ofRows
private theorem box30331_3_gram1_run0_eq : (box30331_3_gram0_left.bind (run row30331Orientation.signs 5 0x42a6a27676a887b476a4)) = box30331_3_gram1_run0 := by decide +kernel

private theorem box30331_3_gram1_run : box30331_3_gram0_left.bind (run row30331Orientation.signs 5 0x42a6a27676a887b476a4) = box30331_3_gram1_run0 :=
  box30331_3_gram1_run0_eq

private def box30331_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_3_gram1_run0 0 0 4 7 (-110763467277631) false).map Grid.toRows)
private def box30331_3_gram1_left : Option (Grid 12) := box30331_3_gram1_leftRows.map Grid.ofRows
private theorem box30331_3_gram1_left_eq : splitChild? row30331Orientation.signs box30331_3_gram1_run0 0 0 4 7 (-110763467277631) false = box30331_3_gram1_left := by decide +kernel

private def box30331_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_3_gram1_run0 0 0 4 7 (-110763467277631) true).map Grid.toRows)
private def box30331_3_gram1_right : Option (Grid 12) := box30331_3_gram1_rightRows.map Grid.ofRows
private theorem box30331_3_gram1_right_eq : splitChild? row30331Orientation.signs box30331_3_gram1_run0 0 0 4 7 (-110763467277631) true = box30331_3_gram1_right := by decide +kernel

private def box30331_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_3_gram1_left.bind (run row30331Orientation.signs 32 0x20a6a296a096a0b490b49084b054b08340535062605240b1a0515431923180314031312065a885b732972197a58760879276b17587b4749371937093b083708350835473875397439043804393b843b876a853b787b471b4b374))).map Grid.toRows)
private def box30331_3_gram2_run0 : Option (Grid 12) := box30331_3_gram2_run0Rows.map Grid.ofRows
private theorem box30331_3_gram2_run0_eq : (box30331_3_gram1_left.bind (run row30331Orientation.signs 32 0x20a6a296a096a0b490b49084b054b08340535062605240b1a0515431923180314031312065a885b732972197a58760879276b17587b4749371937093b083708350835473875397439043804393b843b876a853b787b471b4b374)) = box30331_3_gram2_run0 := by decide +kernel

private def box30331_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_3_gram2_run0.bind (run row30331Orientation.signs 13 0x20a6a296a096a0b490b49084b054b08340535062605240b1a051))).map Grid.toRows)
private def box30331_3_gram2_run32 : Option (Grid 12) := box30331_3_gram2_run32Rows.map Grid.ofRows
private theorem box30331_3_gram2_run32_eq : (box30331_3_gram2_run0.bind (run row30331Orientation.signs 13 0x20a6a296a096a0b490b49084b054b08340535062605240b1a051)) = box30331_3_gram2_run32 := by decide +kernel

private theorem box30331_3_gram2_run : box30331_3_gram1_left.bind (run row30331Orientation.signs 45 0x20a6a296a096a0b490b49084b054b08340535062605240b1a0515431923180314031312065a885b732972197a58760879276b17587b4749371937093b083708350835473875397439043804393b843b876a853b787b471b4b374) = box30331_3_gram2_run32 :=
  run_from_eq row30331Orientation.signs 32 13 0x20a6a296a096a0b490b49084b054b08340535062605240b1a0515431923180314031312065a885b732972197a58760879276b17587b4749371937093b083708350835473875397439043804393b843b876a853b787b471b4b374 box30331_3_gram2_run0_eq (box30331_3_gram2_run32_eq)

def box30331_3_gram2 : Tree 12 := .close 45 0x20a6a296a096a0b490b49084b054b08340535062605240b1a0515431923180314031312065a885b732972197a58760879276b17587b4749371937093b083708350835473875397439043804393b843b876a853b787b471b4b374
private theorem box30331_3_gram2_checked : box30331_3_gram2.checkToFrom row30331Orientation.signs (fun _ => false) box30331_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box30331_3_gram2_run (by decide +kernel)

private def box30331_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_3_gram1_right.bind (run row30331Orientation.signs 27 0x31b4b374b15443515431312032973197219771b471547193924342515431312043b854b732972197b38792a6a9b497b487b471a4ba74))).map Grid.toRows)
private def box30331_3_gram3_run0 : Option (Grid 12) := box30331_3_gram3_run0Rows.map Grid.ofRows
private theorem box30331_3_gram3_run0_eq : (box30331_3_gram1_right.bind (run row30331Orientation.signs 27 0x31b4b374b15443515431312032973197219771b471547193924342515431312043b854b732972197b38792a6a9b497b487b471a4ba74)) = box30331_3_gram3_run0 := by decide +kernel

private theorem box30331_3_gram3_run : box30331_3_gram1_right.bind (run row30331Orientation.signs 27 0x31b4b374b15443515431312032973197219771b471547193924342515431312043b854b732972197b38792a6a9b497b487b471a4ba74) = box30331_3_gram3_run0 :=
  box30331_3_gram3_run0_eq

def box30331_3_gram3 : Tree 12 := .close 27 0x31b4b374b15443515431312032973197219771b471547193924342515431312043b854b732972197b38792a6a9b497b487b471a4ba74
private theorem box30331_3_gram3_checked : box30331_3_gram3.checkToFrom row30331Orientation.signs (fun _ => false) box30331_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box30331_3_gram3_run (by decide +kernel)

def box30331_3_gram1 : Tree 12 := .split 5 0x42a6a27676a887b476a4 4 7 (-110763467277631) box30331_3_gram2 box30331_3_gram3
private theorem box30331_3_gram1_checked : box30331_3_gram1.checkToFrom row30331Orientation.signs (fun _ => false) box30331_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box30331_3_gram1_run box30331_3_gram1_left_eq box30331_3_gram1_right_eq box30331_3_gram2_checked box30331_3_gram3_checked

private def box30331_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_3_gram0_right.bind (run row30331Orientation.signs 32 0x547374a243514251534154312130312043b853b732972197a29631b492a4b37471547193b39142515431312093b843b853b732972197a29631b4b37492747193b3914251312043b842973297219742967193b3919271312054b7219771a4))).map Grid.toRows)
private def box30331_3_gram4_run0 : Option (Grid 12) := box30331_3_gram4_run0Rows.map Grid.ofRows
private theorem box30331_3_gram4_run0_eq : (box30331_3_gram0_right.bind (run row30331Orientation.signs 32 0x547374a243514251534154312130312043b853b732972197a29631b492a4b37471547193b39142515431312093b843b853b732972197a29631b4b37492747193b3914251312043b842973297219742967193b3919271312054b7219771a4)) = box30331_3_gram4_run0 := by decide +kernel

private def box30331_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_3_gram4_run0.bind (run row30331Orientation.signs 15 0x547374a243514251534154312130312043b853b732972197a29631b492a4))).map Grid.toRows)
private def box30331_3_gram4_run32 : Option (Grid 12) := box30331_3_gram4_run32Rows.map Grid.ofRows
private theorem box30331_3_gram4_run32_eq : (box30331_3_gram4_run0.bind (run row30331Orientation.signs 15 0x547374a243514251534154312130312043b853b732972197a29631b492a4)) = box30331_3_gram4_run32 := by decide +kernel

private theorem box30331_3_gram4_run : box30331_3_gram0_right.bind (run row30331Orientation.signs 47 0x547374a243514251534154312130312043b853b732972197a29631b492a4b37471547193b39142515431312093b843b853b732972197a29631b4b37492747193b3914251312043b842973297219742967193b3919271312054b7219771a4) = box30331_3_gram4_run32 :=
  run_from_eq row30331Orientation.signs 32 15 0x547374a243514251534154312130312043b853b732972197a29631b492a4b37471547193b39142515431312093b843b853b732972197a29631b4b37492747193b3914251312043b842973297219742967193b3919271312054b7219771a4 box30331_3_gram4_run0_eq (box30331_3_gram4_run32_eq)

def box30331_3_gram4 : Tree 12 := .close 47 0x547374a243514251534154312130312043b853b732972197a29631b492a4b37471547193b39142515431312093b843b853b732972197a29631b4b37492747193b3914251312043b842973297219742967193b3919271312054b7219771a4
private theorem box30331_3_gram4_checked : box30331_3_gram4.checkToFrom row30331Orientation.signs (fun _ => false) box30331_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box30331_3_gram4_run (by decide +kernel)

def box30331_3_gram0 : Tree 12 := .split 19 0x327070329041327064a8a894918464a9329792a6a9b481b481b9a9b854984397a1b474938753 4 7 (-81252656317785) box30331_3_gram1 box30331_3_gram4
private theorem box30331_3_gram0_checked : box30331_3_gram0.checkToFrom row30331Orientation.signs (fun _ => false) box30331_3_start = true :=
  Tree.checkToFrom_split_eq box30331_3_gram0_run box30331_3_gram0_left_eq box30331_3_gram0_right_eq box30331_3_gram1_checked box30331_3_gram4_checked

def box30331_3 : CoherenceTree 12 := .box box30331_3_gram0

theorem box30331_3_checked : box30331_3.withAngles row30331Pattern row30331Orientation.signs row30331Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30331Pattern) (s := row30331Orientation.signs) (cuts := row30331Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box30331_3_gram0)
    box30331_3_start_eq box30331_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
