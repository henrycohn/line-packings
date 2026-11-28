module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box07.Bounds

/-! # Gram checks for row 5620 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram2_right.bind (run row5620Orientation.signs 8 0x923132109184816298328291984193212130321081949184816298329132932121303210819491848293816298329321213032968293))).map Grid.toRows)
private def box5620_7_gram54_run0 : Option (Grid 12) := box5620_7_gram54_run0Rows.map Grid.ofRows
private theorem box5620_7_gram54_run0_eq : (box5620_7_gram2_right.bind (run row5620Orientation.signs 8 0x923132109184816298328291984193212130321081949184816298329132932121303210819491848293816298329321213032968293)) = box5620_7_gram54_run0 := by decide +kernel

private def box5620_7_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram54_run0.bind (run row5620Orientation.signs 8 0x9231321091848162983282919841932121303210819491848162983291329321213032108194))).map Grid.toRows)
private def box5620_7_gram54_run8 : Option (Grid 12) := box5620_7_gram54_run8Rows.map Grid.ofRows
private theorem box5620_7_gram54_run8_eq : (box5620_7_gram54_run0.bind (run row5620Orientation.signs 8 0x9231321091848162983282919841932121303210819491848162983291329321213032108194)) = box5620_7_gram54_run8 := by decide +kernel

private def box5620_7_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram54_run8.bind (run row5620Orientation.signs 8 0x92313210918481629832829198419321213032108194))).map Grid.toRows)
private def box5620_7_gram54_run16 : Option (Grid 12) := box5620_7_gram54_run16Rows.map Grid.ofRows
private theorem box5620_7_gram54_run16_eq : (box5620_7_gram54_run8.bind (run row5620Orientation.signs 8 0x92313210918481629832829198419321213032108194)) = box5620_7_gram54_run16 := by decide +kernel

private def box5620_7_gram54_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram54_run16.bind (run row5620Orientation.signs 3 0x923132109184))).map Grid.toRows)
private def box5620_7_gram54_run24 : Option (Grid 12) := box5620_7_gram54_run24Rows.map Grid.ofRows
private theorem box5620_7_gram54_run24_eq : (box5620_7_gram54_run16.bind (run row5620Orientation.signs 3 0x923132109184)) = box5620_7_gram54_run24 := by decide +kernel

private theorem box5620_7_gram54_run : box5620_7_gram2_right.bind (run row5620Orientation.signs 27 0x923132109184816298328291984193212130321081949184816298329132932121303210819491848293816298329321213032968293) = box5620_7_gram54_run24 :=
  run_from_eq row5620Orientation.signs 8 19 0x923132109184816298328291984193212130321081949184816298329132932121303210819491848293816298329321213032968293 box5620_7_gram54_run0_eq (run_from_eq row5620Orientation.signs 8 11 0x9231321091848162983282919841932121303210819491848162983291329321213032108194 box5620_7_gram54_run8_eq (run_from_eq row5620Orientation.signs 8 3 0x92313210918481629832829198419321213032108194 box5620_7_gram54_run16_eq (box5620_7_gram54_run24_eq)))

def box5620_7_gram54 : Tree 12 := .close 27 0x923132109184816298328291984193212130321081949184816298329132932121303210819491848293816298329321213032968293
theorem box5620_7_gram54_checked : box5620_7_gram54.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box5620_7_gram54_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
