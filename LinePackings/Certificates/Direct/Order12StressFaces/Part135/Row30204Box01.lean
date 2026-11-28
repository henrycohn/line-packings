module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30204 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30204_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30204Pattern row30204Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box30204_1_start : Option (Grid 12) := box30204_1_startRows.map Grid.ofRows
private theorem box30204_1_start_eq : (some (angleStart row30204Pattern row30204Cuts (204526754952379, 204896190859312))) = box30204_1_start := by decide +kernel

private def box30204_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_1_start.bind (run row30204Orientation.signs 29 0x81b9918481b99184618481b9918481b9918481b9918481b9918481b9918481b9918481b9918481b9918481b9a8949864439798a682a642a66194))).map Grid.toRows)
private def box30204_1_gram0_run0 : Option (Grid 12) := box30204_1_gram0_run0Rows.map Grid.ofRows
private theorem box30204_1_gram0_run0_eq : (box30204_1_start.bind (run row30204Orientation.signs 29 0x81b9918481b99184618481b9918481b9918481b9918481b9918481b9918481b9918481b9918481b9918481b9a8949864439798a682a642a66194)) = box30204_1_gram0_run0 := by decide +kernel

private theorem box30204_1_gram0_run : box30204_1_start.bind (run row30204Orientation.signs 29 0x81b9918481b99184618481b9918481b9918481b9918481b9918481b9918481b9918481b9918481b9918481b9a8949864439798a682a642a66194) = box30204_1_gram0_run0 :=
  box30204_1_gram0_run0_eq

private def box30204_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_1_gram0_run0 0 0 3 4 (81949969975120) false).map Grid.toRows)
private def box30204_1_gram0_left : Option (Grid 12) := box30204_1_gram0_leftRows.map Grid.ofRows
private theorem box30204_1_gram0_left_eq : splitChild? row30204Orientation.signs box30204_1_gram0_run0 0 0 3 4 (81949969975120) false = box30204_1_gram0_left := by decide +kernel

private def box30204_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_1_gram0_run0 0 0 3 4 (81949969975120) true).map Grid.toRows)
private def box30204_1_gram0_right : Option (Grid 12) := box30204_1_gram0_rightRows.map Grid.ofRows
private theorem box30204_1_gram0_right_eq : splitChild? row30204Orientation.signs box30204_1_gram0_run0 0 0 3 4 (81949969975120) true = box30204_1_gram0_right := by decide +kernel

private def box30204_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_1_gram0_left.bind (run row30204Orientation.signs 32 0x81b9b0a832a7b1759184618481647193b7832163406387a2b0a2a072a0b160b1b691b391b031823061203120321082ba81b9a3b8b0a832a7a19691846184a1648164b0832163a063b39160818031603161303120321081b9a3b89184618481642163b3916130312081b991846184816421636130312081b991846184816421636130312021ba81b991846184a16481b99184618481b9918481646130312021baa164618481b932a793a69184a36481b9a3949184))).map Grid.toRows)
private def box30204_1_gram1_run0 : Option (Grid 12) := box30204_1_gram1_run0Rows.map Grid.ofRows
private theorem box30204_1_gram1_run0_eq : (box30204_1_gram0_left.bind (run row30204Orientation.signs 32 0x81b9b0a832a7b1759184618481647193b7832163406387a2b0a2a072a0b160b1b691b391b031823061203120321082ba81b9a3b8b0a832a7a19691846184a1648164b0832163a063b39160818031603161303120321081b9a3b89184618481642163b3916130312081b991846184816421636130312081b991846184816421636130312021ba81b991846184a16481b99184618481b9918481646130312021baa164618481b932a793a69184a36481b9a3949184)) = box30204_1_gram1_run0 := by decide +kernel

private def box30204_1_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_1_gram1_run0.bind (run row30204Orientation.signs 32 0x81b9b0a832a7b1759184618481647193b7832163406387a2b0a2a072a0b160b1b691b391b031823061203120321082ba81b9a3b8b0a832a7a19691846184a1648164b0832163a063b39160818031603161303120321081b9a3b89184618481642163b3916130312081b991846184816421636130))).map Grid.toRows)
private def box30204_1_gram1_run32 : Option (Grid 12) := box30204_1_gram1_run32Rows.map Grid.ofRows
private theorem box30204_1_gram1_run32_eq : (box30204_1_gram1_run0.bind (run row30204Orientation.signs 32 0x81b9b0a832a7b1759184618481647193b7832163406387a2b0a2a072a0b160b1b691b391b031823061203120321082ba81b9a3b8b0a832a7a19691846184a1648164b0832163a063b39160818031603161303120321081b9a3b89184618481642163b3916130312081b991846184816421636130)) = box30204_1_gram1_run32 := by decide +kernel

private def box30204_1_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_1_gram1_run32.bind (run row30204Orientation.signs 26 0x81b9b0a832a7b1759184618481647193b7832163406387a2b0a2a072a0b160b1b691b391b031823061203120321082ba81b9a3b8))).map Grid.toRows)
private def box30204_1_gram1_run64 : Option (Grid 12) := box30204_1_gram1_run64Rows.map Grid.ofRows
private theorem box30204_1_gram1_run64_eq : (box30204_1_gram1_run32.bind (run row30204Orientation.signs 26 0x81b9b0a832a7b1759184618481647193b7832163406387a2b0a2a072a0b160b1b691b391b031823061203120321082ba81b9a3b8)) = box30204_1_gram1_run64 := by decide +kernel

private theorem box30204_1_gram1_run : box30204_1_gram0_left.bind (run row30204Orientation.signs 90 0x81b9b0a832a7b1759184618481647193b7832163406387a2b0a2a072a0b160b1b691b391b031823061203120321082ba81b9a3b8b0a832a7a19691846184a1648164b0832163a063b39160818031603161303120321081b9a3b89184618481642163b3916130312081b991846184816421636130312081b991846184816421636130312021ba81b991846184a16481b99184618481b9918481646130312021baa164618481b932a793a69184a36481b9a3949184) = box30204_1_gram1_run64 :=
  run_from_eq row30204Orientation.signs 32 58 0x81b9b0a832a7b1759184618481647193b7832163406387a2b0a2a072a0b160b1b691b391b031823061203120321082ba81b9a3b8b0a832a7a19691846184a1648164b0832163a063b39160818031603161303120321081b9a3b89184618481642163b3916130312081b991846184816421636130312081b991846184816421636130312021ba81b991846184a16481b99184618481b9918481646130312021baa164618481b932a793a69184a36481b9a3949184 box30204_1_gram1_run0_eq (run_from_eq row30204Orientation.signs 32 26 0x81b9b0a832a7b1759184618481647193b7832163406387a2b0a2a072a0b160b1b691b391b031823061203120321082ba81b9a3b8b0a832a7a19691846184a1648164b0832163a063b39160818031603161303120321081b9a3b89184618481642163b3916130312081b991846184816421636130 box30204_1_gram1_run32_eq (box30204_1_gram1_run64_eq))

private def box30204_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_1_gram1_run64 0 0 3 4 (47008340152634) false).map Grid.toRows)
private def box30204_1_gram1_left : Option (Grid 12) := box30204_1_gram1_leftRows.map Grid.ofRows
private theorem box30204_1_gram1_left_eq : splitChild? row30204Orientation.signs box30204_1_gram1_run64 0 0 3 4 (47008340152634) false = box30204_1_gram1_left := by decide +kernel

private def box30204_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_1_gram1_run64 0 0 3 4 (47008340152634) true).map Grid.toRows)
private def box30204_1_gram1_right : Option (Grid 12) := box30204_1_gram1_rightRows.map Grid.ofRows
private theorem box30204_1_gram1_right_eq : splitChild? row30204Orientation.signs box30204_1_gram1_run64 0 0 3 4 (47008340152634) true = box30204_1_gram1_right := by decide +kernel

private def box30204_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_1_gram1_left.bind (run row30204Orientation.signs 14 0x632032a7a296a3649264426360b1b691923142316120312042103210))).map Grid.toRows)
private def box30204_1_gram2_run0 : Option (Grid 12) := box30204_1_gram2_run0Rows.map Grid.ofRows
private theorem box30204_1_gram2_run0_eq : (box30204_1_gram1_left.bind (run row30204Orientation.signs 14 0x632032a7a296a3649264426360b1b691923142316120312042103210)) = box30204_1_gram2_run0 := by decide +kernel

private theorem box30204_1_gram2_run : box30204_1_gram1_left.bind (run row30204Orientation.signs 14 0x632032a7a296a3649264426360b1b691923142316120312042103210) = box30204_1_gram2_run0 :=
  box30204_1_gram2_run0_eq

def box30204_1_gram2 : Tree 12 := .close 14 0x632032a7a296a3649264426360b1b691923142316120312042103210
private theorem box30204_1_gram2_checked : box30204_1_gram2.checkToFrom row30204Orientation.signs (fun _ => false) box30204_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box30204_1_gram2_run (by decide +kernel)

private def box30204_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_1_gram1_right.bind (run row30204Orientation.signs 1 0x3184))).map Grid.toRows)
private def box30204_1_gram3_run0 : Option (Grid 12) := box30204_1_gram3_run0Rows.map Grid.ofRows
private theorem box30204_1_gram3_run0_eq : (box30204_1_gram1_right.bind (run row30204Orientation.signs 1 0x3184)) = box30204_1_gram3_run0 := by decide +kernel

private theorem box30204_1_gram3_run : box30204_1_gram1_right.bind (run row30204Orientation.signs 1 0x3184) = box30204_1_gram3_run0 :=
  box30204_1_gram3_run0_eq

def box30204_1_gram3 : Tree 12 := .close 1 0x3184
private theorem box30204_1_gram3_checked : box30204_1_gram3.checkToFrom row30204Orientation.signs (fun _ => false) box30204_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box30204_1_gram3_run (by decide +kernel)

def box30204_1_gram1 : Tree 12 := .split 90 0x81b9b0a832a7b1759184618481647193b7832163406387a2b0a2a072a0b160b1b691b391b031823061203120321082ba81b9a3b8b0a832a7a19691846184a1648164b0832163a063b39160818031603161303120321081b9a3b89184618481642163b3916130312081b991846184816421636130312081b991846184816421636130312021ba81b991846184a16481b99184618481b9918481646130312021baa164618481b932a793a69184a36481b9a3949184 3 4 (47008340152634) box30204_1_gram2 box30204_1_gram3
private theorem box30204_1_gram1_checked : box30204_1_gram1.checkToFrom row30204Orientation.signs (fun _ => false) box30204_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box30204_1_gram1_run box30204_1_gram1_left_eq box30204_1_gram1_right_eq box30204_1_gram2_checked box30204_1_gram3_checked

private def box30204_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_1_gram0_right.bind (run row30204Orientation.signs 9 0x4321423021303120321021ba31843264a164))).map Grid.toRows)
private def box30204_1_gram4_run0 : Option (Grid 12) := box30204_1_gram4_run0Rows.map Grid.ofRows
private theorem box30204_1_gram4_run0_eq : (box30204_1_gram0_right.bind (run row30204Orientation.signs 9 0x4321423021303120321021ba31843264a164)) = box30204_1_gram4_run0 := by decide +kernel

private theorem box30204_1_gram4_run : box30204_1_gram0_right.bind (run row30204Orientation.signs 9 0x4321423021303120321021ba31843264a164) = box30204_1_gram4_run0 :=
  box30204_1_gram4_run0_eq

def box30204_1_gram4 : Tree 12 := .close 9 0x4321423021303120321021ba31843264a164
private theorem box30204_1_gram4_checked : box30204_1_gram4.checkToFrom row30204Orientation.signs (fun _ => false) box30204_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box30204_1_gram4_run (by decide +kernel)

def box30204_1_gram0 : Tree 12 := .split 29 0x81b9918481b99184618481b9918481b9918481b9918481b9918481b9918481b9918481b9918481b9918481b9a8949864439798a682a642a66194 3 4 (81949969975120) box30204_1_gram1 box30204_1_gram4
private theorem box30204_1_gram0_checked : box30204_1_gram0.checkToFrom row30204Orientation.signs (fun _ => false) box30204_1_start = true :=
  Tree.checkToFrom_split_eq box30204_1_gram0_run box30204_1_gram0_left_eq box30204_1_gram0_right_eq box30204_1_gram1_checked box30204_1_gram4_checked

def box30204_1 : CoherenceTree 12 := .box box30204_1_gram0

theorem box30204_1_checked : box30204_1.withAngles row30204Pattern row30204Orientation.signs row30204Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30204Pattern) (s := row30204Orientation.signs) (cuts := row30204Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box30204_1_gram0)
    box30204_1_start_eq box30204_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
