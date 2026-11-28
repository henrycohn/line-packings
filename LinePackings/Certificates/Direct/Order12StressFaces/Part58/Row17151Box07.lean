module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17151Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17151Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17151 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17151_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17151Pattern row17151Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box17151_7_start : Option (Grid 12) := box17151_7_startRows.map Grid.ofRows
private theorem box17151_7_start_eq : (some (angleStart row17151Pattern row17151Cuts (207482242207841, 207851678114774))) = box17151_7_start := by decide +kernel

private def box17151_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_7_start.bind (run row17151Orientation.signs 22 0x321074a6428676a49254928384b243b240212140321074a6428684b28462764282b6b286428684b240219460))).map Grid.toRows)
private def box17151_7_gram0_run0 : Option (Grid 12) := box17151_7_gram0_run0Rows.map Grid.ofRows
private theorem box17151_7_gram0_run0_eq : (box17151_7_start.bind (run row17151Orientation.signs 22 0x321074a6428676a49254928384b243b240212140321074a6428684b28462764282b6b286428684b240219460)) = box17151_7_gram0_run0 := by decide +kernel

private theorem box17151_7_gram0_run : box17151_7_start.bind (run row17151Orientation.signs 22 0x321074a6428676a49254928384b243b240212140321074a6428684b28462764282b6b286428684b240219460) = box17151_7_gram0_run0 :=
  box17151_7_gram0_run0_eq

private def box17151_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_7_gram0_run0 0 0 2 9 (-117958996939686) false).map Grid.toRows)
private def box17151_7_gram0_left : Option (Grid 12) := box17151_7_gram0_leftRows.map Grid.ofRows
private theorem box17151_7_gram0_left_eq : splitChild? row17151Orientation.signs box17151_7_gram0_run0 0 0 2 9 (-117958996939686) false = box17151_7_gram0_left := by decide +kernel

private def box17151_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_7_gram0_run0 0 0 2 9 (-117958996939686) true).map Grid.toRows)
private def box17151_7_gram0_right : Option (Grid 12) := box17151_7_gram0_rightRows.map Grid.ofRows
private theorem box17151_7_gram0_right_eq : splitChild? row17151Orientation.signs box17151_7_gram0_run0 0 0 2 9 (-117958996939686) true = box17151_7_gram0_right := by decide +kernel

private def box17151_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_7_gram0_left.bind (run row17151Orientation.signs 32 0xa87474834382846273428241a821842121304310321074a940a6428632842184a06481939453918284329281403191a021404310a09740a6a09481937092403191a094604310a097a0949182a072407274a93298a29794b692837092b9823290))).map Grid.toRows)
private def box17151_7_gram1_run0 : Option (Grid 12) := box17151_7_gram1_run0Rows.map Grid.ofRows
private theorem box17151_7_gram1_run0_eq : (box17151_7_gram0_left.bind (run row17151Orientation.signs 32 0xa87474834382846273428241a821842121304310321074a940a6428632842184a06481939453918284329281403191a021404310a09740a6a09481937092403191a094604310a097a0949182a072407274a93298a29794b692837092b9823290)) = box17151_7_gram1_run0 := by decide +kernel

private def box17151_7_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_7_gram1_run0.bind (run row17151Orientation.signs 16 0xa87474834382846273428241a821842121304310321074a940a6428632842184))).map Grid.toRows)
private def box17151_7_gram1_run32 : Option (Grid 12) := box17151_7_gram1_run32Rows.map Grid.ofRows
private theorem box17151_7_gram1_run32_eq : (box17151_7_gram1_run0.bind (run row17151Orientation.signs 16 0xa87474834382846273428241a821842121304310321074a940a6428632842184)) = box17151_7_gram1_run32 := by decide +kernel

private theorem box17151_7_gram1_run : box17151_7_gram0_left.bind (run row17151Orientation.signs 48 0xa87474834382846273428241a821842121304310321074a940a6428632842184a06481939453918284329281403191a021404310a09740a6a09481937092403191a094604310a097a0949182a072407274a93298a29794b692837092b9823290) = box17151_7_gram1_run32 :=
  run_from_eq row17151Orientation.signs 32 16 0xa87474834382846273428241a821842121304310321074a940a6428632842184a06481939453918284329281403191a021404310a09740a6a09481937092403191a094604310a097a0949182a072407274a93298a29794b692837092b9823290 box17151_7_gram1_run0_eq (box17151_7_gram1_run32_eq)

def box17151_7_gram1 : Tree 12 := .close 48 0xa87474834382846273428241a821842121304310321074a940a6428632842184a06481939453918284329281403191a021404310a09740a6a09481937092403191a094604310a097a0949182a072407274a93298a29794b692837092b9823290
private theorem box17151_7_gram1_checked : box17151_7_gram1.checkToFrom row17151Orientation.signs (fun _ => false) box17151_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box17151_7_gram1_run (by decide +kernel)

private def box17151_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_7_gram0_right.bind (run row17151Orientation.signs 7 0xa26474a9a2949462925494629452))).map Grid.toRows)
private def box17151_7_gram2_run0 : Option (Grid 12) := box17151_7_gram2_run0Rows.map Grid.ofRows
private theorem box17151_7_gram2_run0_eq : (box17151_7_gram0_right.bind (run row17151Orientation.signs 7 0xa26474a9a2949462925494629452)) = box17151_7_gram2_run0 := by decide +kernel

private theorem box17151_7_gram2_run : box17151_7_gram0_right.bind (run row17151Orientation.signs 7 0xa26474a9a2949462925494629452) = box17151_7_gram2_run0 :=
  box17151_7_gram2_run0_eq

private def box17151_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_7_gram2_run0 0 0 2 3 (84589873053803) false).map Grid.toRows)
private def box17151_7_gram2_left : Option (Grid 12) := box17151_7_gram2_leftRows.map Grid.ofRows
private theorem box17151_7_gram2_left_eq : splitChild? row17151Orientation.signs box17151_7_gram2_run0 0 0 2 3 (84589873053803) false = box17151_7_gram2_left := by decide +kernel

private def box17151_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_7_gram2_run0 0 0 2 3 (84589873053803) true).map Grid.toRows)
private def box17151_7_gram2_right : Option (Grid 12) := box17151_7_gram2_rightRows.map Grid.ofRows
private theorem box17151_7_gram2_right_eq : splitChild? row17151Orientation.signs box17151_7_gram2_run0 0 0 2 3 (84589873053803) true = box17151_7_gram2_right := by decide +kernel

private def box17151_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_7_gram2_left.bind (run row17151Orientation.signs 9 0x304140a6a094a0727032a041403143827342))).map Grid.toRows)
private def box17151_7_gram3_run0 : Option (Grid 12) := box17151_7_gram3_run0Rows.map Grid.ofRows
private theorem box17151_7_gram3_run0_eq : (box17151_7_gram2_left.bind (run row17151Orientation.signs 9 0x304140a6a094a0727032a041403143827342)) = box17151_7_gram3_run0 := by decide +kernel

private theorem box17151_7_gram3_run : box17151_7_gram2_left.bind (run row17151Orientation.signs 9 0x304140a6a094a0727032a041403143827342) = box17151_7_gram3_run0 :=
  box17151_7_gram3_run0_eq

def box17151_7_gram3 : Tree 12 := .close 9 0x304140a6a094a0727032a041403143827342
private theorem box17151_7_gram3_checked : box17151_7_gram3.checkToFrom row17151Orientation.signs (fun _ => false) box17151_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box17151_7_gram3_run (by decide +kernel)

private def box17151_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_7_gram2_right.bind (run row17151Orientation.signs 12 0x428774a64286768482648462864276424281824184212130))).map Grid.toRows)
private def box17151_7_gram4_run0 : Option (Grid 12) := box17151_7_gram4_run0Rows.map Grid.ofRows
private theorem box17151_7_gram4_run0_eq : (box17151_7_gram2_right.bind (run row17151Orientation.signs 12 0x428774a64286768482648462864276424281824184212130)) = box17151_7_gram4_run0 := by decide +kernel

private theorem box17151_7_gram4_run : box17151_7_gram2_right.bind (run row17151Orientation.signs 12 0x428774a64286768482648462864276424281824184212130) = box17151_7_gram4_run0 :=
  box17151_7_gram4_run0_eq

def box17151_7_gram4 : Tree 12 := .close 12 0x428774a64286768482648462864276424281824184212130
private theorem box17151_7_gram4_checked : box17151_7_gram4.checkToFrom row17151Orientation.signs (fun _ => false) box17151_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box17151_7_gram4_run (by decide +kernel)

def box17151_7_gram2 : Tree 12 := .split 7 0xa26474a9a2949462925494629452 2 3 (84589873053803) box17151_7_gram3 box17151_7_gram4
private theorem box17151_7_gram2_checked : box17151_7_gram2.checkToFrom row17151Orientation.signs (fun _ => false) box17151_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box17151_7_gram2_run box17151_7_gram2_left_eq box17151_7_gram2_right_eq box17151_7_gram3_checked box17151_7_gram4_checked

def box17151_7_gram0 : Tree 12 := .split 22 0x321074a6428676a49254928384b243b240212140321074a6428684b28462764282b6b286428684b240219460 2 9 (-117958996939686) box17151_7_gram1 box17151_7_gram2
private theorem box17151_7_gram0_checked : box17151_7_gram0.checkToFrom row17151Orientation.signs (fun _ => false) box17151_7_start = true :=
  Tree.checkToFrom_split_eq box17151_7_gram0_run box17151_7_gram0_left_eq box17151_7_gram0_right_eq box17151_7_gram1_checked box17151_7_gram2_checked

def box17151_7 : CoherenceTree 12 := .box box17151_7_gram0

theorem box17151_7_checked : box17151_7.withAngles row17151Pattern row17151Orientation.signs row17151Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17151Pattern) (s := row17151Orientation.signs) (cuts := row17151Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box17151_7_gram0)
    box17151_7_start_eq box17151_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
