module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box08.Bounds

/-! # Gram checks for row 5620 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_8_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram61_right.bind (run row5620Orientation.signs 8 0x9231321091848162983282919841932121303210329692868194918481629832913282919841932121303210819491848162983291329321213032108194918482938162983291329321213032968293))).map Grid.toRows)
private def box5620_8_gram93_run0 : Option (Grid 12) := box5620_8_gram93_run0Rows.map Grid.ofRows
private theorem box5620_8_gram93_run0_eq : (box5620_8_gram61_right.bind (run row5620Orientation.signs 8 0x9231321091848162983282919841932121303210329692868194918481629832913282919841932121303210819491848162983291329321213032108194918482938162983291329321213032968293)) = box5620_8_gram93_run0 := by decide +kernel

private def box5620_8_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram93_run0.bind (run row5620Orientation.signs 8 0x92313210918481629832829198419321213032103296928681949184816298329132829198419321213032108194918481629832913293212130321081949184))).map Grid.toRows)
private def box5620_8_gram93_run8 : Option (Grid 12) := box5620_8_gram93_run8Rows.map Grid.ofRows
private theorem box5620_8_gram93_run8_eq : (box5620_8_gram93_run0.bind (run row5620Orientation.signs 8 0x92313210918481629832829198419321213032103296928681949184816298329132829198419321213032108194918481629832913293212130321081949184)) = box5620_8_gram93_run8 := by decide +kernel

private def box5620_8_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram93_run8.bind (run row5620Orientation.signs 8 0x923132109184816298328291984193212130321032969286819491848162983291328291984193212130321081949184))).map Grid.toRows)
private def box5620_8_gram93_run16 : Option (Grid 12) := box5620_8_gram93_run16Rows.map Grid.ofRows
private theorem box5620_8_gram93_run16_eq : (box5620_8_gram93_run8.bind (run row5620Orientation.signs 8 0x923132109184816298328291984193212130321032969286819491848162983291328291984193212130321081949184)) = box5620_8_gram93_run16 := by decide +kernel

private def box5620_8_gram93_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram93_run16.bind (run row5620Orientation.signs 8 0x9231321091848162983282919841932121303210329692868194918481629832))).map Grid.toRows)
private def box5620_8_gram93_run24 : Option (Grid 12) := box5620_8_gram93_run24Rows.map Grid.ofRows
private theorem box5620_8_gram93_run24_eq : (box5620_8_gram93_run16.bind (run row5620Orientation.signs 8 0x9231321091848162983282919841932121303210329692868194918481629832)) = box5620_8_gram93_run24 := by decide +kernel

private def box5620_8_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram93_run24.bind (run row5620Orientation.signs 8 0x92313210918481629832829198419321))).map Grid.toRows)
private def box5620_8_gram93_run32 : Option (Grid 12) := box5620_8_gram93_run32Rows.map Grid.ofRows
private theorem box5620_8_gram93_run32_eq : (box5620_8_gram93_run24.bind (run row5620Orientation.signs 8 0x92313210918481629832829198419321)) = box5620_8_gram93_run32 := by decide +kernel

private theorem box5620_8_gram93_run : box5620_8_gram61_right.bind (run row5620Orientation.signs 40 0x9231321091848162983282919841932121303210329692868194918481629832913282919841932121303210819491848162983291329321213032108194918482938162983291329321213032968293) = box5620_8_gram93_run32 :=
  run_from_eq row5620Orientation.signs 8 32 0x9231321091848162983282919841932121303210329692868194918481629832913282919841932121303210819491848162983291329321213032108194918482938162983291329321213032968293 box5620_8_gram93_run0_eq (run_from_eq row5620Orientation.signs 8 24 0x92313210918481629832829198419321213032103296928681949184816298329132829198419321213032108194918481629832913293212130321081949184 box5620_8_gram93_run8_eq (run_from_eq row5620Orientation.signs 8 16 0x923132109184816298328291984193212130321032969286819491848162983291328291984193212130321081949184 box5620_8_gram93_run16_eq (run_from_eq row5620Orientation.signs 8 8 0x9231321091848162983282919841932121303210329692868194918481629832 box5620_8_gram93_run24_eq (box5620_8_gram93_run32_eq))))

def box5620_8_gram93 : Tree 12 := .close 40 0x9231321091848162983282919841932121303210329692868194918481629832913282919841932121303210819491848162983291329321213032108194918482938162983291329321213032968293
theorem box5620_8_gram93_checked : box5620_8_gram93.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram61_right = true :=
  Tree.checkToFrom_close_eq box5620_8_gram93_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
