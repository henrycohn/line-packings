module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box06.Bounds

/-! # Gram checks for row 5620 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram2_right.bind (run row5620Orientation.signs 8 0x21868194983291328291329198419231932121303210819491848162983291329321213032108194918482938162983291329321213032968293))).map Grid.toRows)
private def box5620_6_gram48_run0 : Option (Grid 12) := box5620_6_gram48_run0Rows.map Grid.ofRows
private theorem box5620_6_gram48_run0_eq : (box5620_6_gram2_right.bind (run row5620Orientation.signs 8 0x21868194983291328291329198419231932121303210819491848162983291329321213032108194918482938162983291329321213032968293)) = box5620_6_gram48_run0 := by decide +kernel

private def box5620_6_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram48_run0.bind (run row5620Orientation.signs 8 0x218681949832913282913291984192319321213032108194918481629832913293212130321081949184))).map Grid.toRows)
private def box5620_6_gram48_run8 : Option (Grid 12) := box5620_6_gram48_run8Rows.map Grid.ofRows
private theorem box5620_6_gram48_run8_eq : (box5620_6_gram48_run0.bind (run row5620Orientation.signs 8 0x218681949832913282913291984192319321213032108194918481629832913293212130321081949184)) = box5620_6_gram48_run8 := by decide +kernel

private def box5620_6_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram48_run8.bind (run row5620Orientation.signs 8 0x2186819498329132829132919841923193212130321081949184))).map Grid.toRows)
private def box5620_6_gram48_run16 : Option (Grid 12) := box5620_6_gram48_run16Rows.map Grid.ofRows
private theorem box5620_6_gram48_run16_eq : (box5620_6_gram48_run8.bind (run row5620Orientation.signs 8 0x2186819498329132829132919841923193212130321081949184)) = box5620_6_gram48_run16 := by decide +kernel

private def box5620_6_gram48_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram48_run16.bind (run row5620Orientation.signs 5 0x21868194983291328291))).map Grid.toRows)
private def box5620_6_gram48_run24 : Option (Grid 12) := box5620_6_gram48_run24Rows.map Grid.ofRows
private theorem box5620_6_gram48_run24_eq : (box5620_6_gram48_run16.bind (run row5620Orientation.signs 5 0x21868194983291328291)) = box5620_6_gram48_run24 := by decide +kernel

private theorem box5620_6_gram48_run : box5620_6_gram2_right.bind (run row5620Orientation.signs 29 0x21868194983291328291329198419231932121303210819491848162983291329321213032108194918482938162983291329321213032968293) = box5620_6_gram48_run24 :=
  run_from_eq row5620Orientation.signs 8 21 0x21868194983291328291329198419231932121303210819491848162983291329321213032108194918482938162983291329321213032968293 box5620_6_gram48_run0_eq (run_from_eq row5620Orientation.signs 8 13 0x218681949832913282913291984192319321213032108194918481629832913293212130321081949184 box5620_6_gram48_run8_eq (run_from_eq row5620Orientation.signs 8 5 0x2186819498329132829132919841923193212130321081949184 box5620_6_gram48_run16_eq (box5620_6_gram48_run24_eq)))

def box5620_6_gram48 : Tree 12 := .close 29 0x21868194983291328291329198419231932121303210819491848162983291329321213032108194918482938162983291329321213032968293
theorem box5620_6_gram48_checked : box5620_6_gram48.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box5620_6_gram48_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
