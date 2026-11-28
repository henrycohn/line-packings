module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part05.Row6007Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part05.Row6007Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 6007 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box6007_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row6007Pattern row6007Cuts (208959985835573, 209698857649439)))).map Grid.toRows)
private def box6007_12_start : Option (Grid 12) := box6007_12_startRows.map Grid.ofRows
private theorem box6007_12_start_eq : (some (angleStart row6007Pattern row6007Cuts (208959985835573, 209698857649439))) = box6007_12_start := by decide +kernel

private def box6007_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_12_start.bind (run row6007Orientation.signs 8 0x53a7a3874387a087a28675b493a4a694a184a843874360328291326140312130321064a893a86498a38798a432612130a843984381437143326121303210a387438793a4837480747483a843874332618031403121303210a3874387a384a84387434371326121303210))).map Grid.toRows)
private def box6007_12_gram0_run0 : Option (Grid 12) := box6007_12_gram0_run0Rows.map Grid.ofRows
private theorem box6007_12_gram0_run0_eq : (box6007_12_start.bind (run row6007Orientation.signs 8 0x53a7a3874387a087a28675b493a4a694a184a843874360328291326140312130321064a893a86498a38798a432612130a843984381437143326121303210a387438793a4837480747483a843874332618031403121303210a3874387a384a84387434371326121303210)) = box6007_12_gram0_run0 := by decide +kernel

private def box6007_12_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_12_gram0_run0.bind (run row6007Orientation.signs 8 0x53a7a3874387a087a28675b493a4a694a184a843874360328291326140312130321064a893a86498a38798a432612130a843984381437143326121303210a387438793a4837480747483a843874332618031403121303210a387))).map Grid.toRows)
private def box6007_12_gram0_run8 : Option (Grid 12) := box6007_12_gram0_run8Rows.map Grid.ofRows
private theorem box6007_12_gram0_run8_eq : (box6007_12_gram0_run0.bind (run row6007Orientation.signs 8 0x53a7a3874387a087a28675b493a4a694a184a843874360328291326140312130321064a893a86498a38798a432612130a843984381437143326121303210a387438793a4837480747483a843874332618031403121303210a387)) = box6007_12_gram0_run8 := by decide +kernel

private def box6007_12_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_12_gram0_run8.bind (run row6007Orientation.signs 8 0x53a7a3874387a087a28675b493a4a694a184a843874360328291326140312130321064a893a86498a38798a432612130a843984381437143326121303210a387438793a4837480747483))).map Grid.toRows)
private def box6007_12_gram0_run16 : Option (Grid 12) := box6007_12_gram0_run16Rows.map Grid.ofRows
private theorem box6007_12_gram0_run16_eq : (box6007_12_gram0_run8.bind (run row6007Orientation.signs 8 0x53a7a3874387a087a28675b493a4a694a184a843874360328291326140312130321064a893a86498a38798a432612130a843984381437143326121303210a387438793a4837480747483)) = box6007_12_gram0_run16 := by decide +kernel

private def box6007_12_gram0_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_12_gram0_run16.bind (run row6007Orientation.signs 8 0x53a7a3874387a087a28675b493a4a694a184a843874360328291326140312130321064a893a86498a38798a432612130a8439843814371433261))).map Grid.toRows)
private def box6007_12_gram0_run24 : Option (Grid 12) := box6007_12_gram0_run24Rows.map Grid.ofRows
private theorem box6007_12_gram0_run24_eq : (box6007_12_gram0_run16.bind (run row6007Orientation.signs 8 0x53a7a3874387a087a28675b493a4a694a184a843874360328291326140312130321064a893a86498a38798a432612130a8439843814371433261)) = box6007_12_gram0_run24 := by decide +kernel

private def box6007_12_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_12_gram0_run24.bind (run row6007Orientation.signs 8 0x53a7a3874387a087a28675b493a4a694a184a843874360328291326140312130321064a893a86498a387))).map Grid.toRows)
private def box6007_12_gram0_run32 : Option (Grid 12) := box6007_12_gram0_run32Rows.map Grid.ofRows
private theorem box6007_12_gram0_run32_eq : (box6007_12_gram0_run24.bind (run row6007Orientation.signs 8 0x53a7a3874387a087a28675b493a4a694a184a843874360328291326140312130321064a893a86498a387)) = box6007_12_gram0_run32 := by decide +kernel

private def box6007_12_gram0_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_12_gram0_run32.bind (run row6007Orientation.signs 8 0x53a7a3874387a087a28675b493a4a694a184a843874360328291))).map Grid.toRows)
private def box6007_12_gram0_run40 : Option (Grid 12) := box6007_12_gram0_run40Rows.map Grid.ofRows
private theorem box6007_12_gram0_run40_eq : (box6007_12_gram0_run32.bind (run row6007Orientation.signs 8 0x53a7a3874387a087a28675b493a4a694a184a843874360328291)) = box6007_12_gram0_run40 := by decide +kernel

private def box6007_12_gram0_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_12_gram0_run40.bind (run row6007Orientation.signs 5 0x53a7a3874387a087a286))).map Grid.toRows)
private def box6007_12_gram0_run48 : Option (Grid 12) := box6007_12_gram0_run48Rows.map Grid.ofRows
private theorem box6007_12_gram0_run48_eq : (box6007_12_gram0_run40.bind (run row6007Orientation.signs 5 0x53a7a3874387a087a286)) = box6007_12_gram0_run48 := by decide +kernel

private theorem box6007_12_gram0_run : box6007_12_start.bind (run row6007Orientation.signs 53 0x53a7a3874387a087a28675b493a4a694a184a843874360328291326140312130321064a893a86498a38798a432612130a843984381437143326121303210a387438793a4837480747483a843874332618031403121303210a3874387a384a84387434371326121303210) = box6007_12_gram0_run48 :=
  run_from_eq row6007Orientation.signs 8 45 0x53a7a3874387a087a28675b493a4a694a184a843874360328291326140312130321064a893a86498a38798a432612130a843984381437143326121303210a387438793a4837480747483a843874332618031403121303210a3874387a384a84387434371326121303210 box6007_12_gram0_run0_eq (run_from_eq row6007Orientation.signs 8 37 0x53a7a3874387a087a28675b493a4a694a184a843874360328291326140312130321064a893a86498a38798a432612130a843984381437143326121303210a387438793a4837480747483a843874332618031403121303210a387 box6007_12_gram0_run8_eq (run_from_eq row6007Orientation.signs 8 29 0x53a7a3874387a087a28675b493a4a694a184a843874360328291326140312130321064a893a86498a38798a432612130a843984381437143326121303210a387438793a4837480747483 box6007_12_gram0_run16_eq (run_from_eq row6007Orientation.signs 8 21 0x53a7a3874387a087a28675b493a4a694a184a843874360328291326140312130321064a893a86498a38798a432612130a8439843814371433261 box6007_12_gram0_run24_eq (run_from_eq row6007Orientation.signs 8 13 0x53a7a3874387a087a28675b493a4a694a184a843874360328291326140312130321064a893a86498a387 box6007_12_gram0_run32_eq (run_from_eq row6007Orientation.signs 8 5 0x53a7a3874387a087a28675b493a4a694a184a843874360328291 box6007_12_gram0_run40_eq (box6007_12_gram0_run48_eq))))))

private def box6007_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6007Orientation.signs box6007_12_gram0_run48 0 0 1 5 (69804274142337) false).map Grid.toRows)
private def box6007_12_gram0_left : Option (Grid 12) := box6007_12_gram0_leftRows.map Grid.ofRows
private theorem box6007_12_gram0_left_eq : splitChild? row6007Orientation.signs box6007_12_gram0_run48 0 0 1 5 (69804274142337) false = box6007_12_gram0_left := by decide +kernel

private def box6007_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6007Orientation.signs box6007_12_gram0_run48 0 0 1 5 (69804274142337) true).map Grid.toRows)
private def box6007_12_gram0_right : Option (Grid 12) := box6007_12_gram0_rightRows.map Grid.ofRows
private theorem box6007_12_gram0_right_eq : splitChild? row6007Orientation.signs box6007_12_gram0_run48 0 0 1 5 (69804274142337) true = box6007_12_gram0_right := by decide +kernel

private def box6007_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_12_gram0_left.bind (run row6007Orientation.signs 8 0x40535043509290525341503153a75187905454a37583548371638543519250928571534150412130321076a891a490a4a15451a3a06390635192326121303210))).map Grid.toRows)
private def box6007_12_gram1_run0 : Option (Grid 12) := box6007_12_gram1_run0Rows.map Grid.ofRows
private theorem box6007_12_gram1_run0_eq : (box6007_12_gram0_left.bind (run row6007Orientation.signs 8 0x40535043509290525341503153a75187905454a37583548371638543519250928571534150412130321076a891a490a4a15451a3a06390635192326121303210)) = box6007_12_gram1_run0 := by decide +kernel

private def box6007_12_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_12_gram1_run0.bind (run row6007Orientation.signs 8 0x40535043509290525341503153a75187905454a37583548371638543519250928571534150412130321076a891a490a4))).map Grid.toRows)
private def box6007_12_gram1_run8 : Option (Grid 12) := box6007_12_gram1_run8Rows.map Grid.ofRows
private theorem box6007_12_gram1_run8_eq : (box6007_12_gram1_run0.bind (run row6007Orientation.signs 8 0x40535043509290525341503153a75187905454a37583548371638543519250928571534150412130321076a891a490a4)) = box6007_12_gram1_run8 := by decide +kernel

private def box6007_12_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_12_gram1_run8.bind (run row6007Orientation.signs 8 0x40535043509290525341503153a75187905454a3758354837163854351925092))).map Grid.toRows)
private def box6007_12_gram1_run16 : Option (Grid 12) := box6007_12_gram1_run16Rows.map Grid.ofRows
private theorem box6007_12_gram1_run16_eq : (box6007_12_gram1_run8.bind (run row6007Orientation.signs 8 0x40535043509290525341503153a75187905454a3758354837163854351925092)) = box6007_12_gram1_run16 := by decide +kernel

private def box6007_12_gram1_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_12_gram1_run16.bind (run row6007Orientation.signs 8 0x40535043509290525341503153a75187))).map Grid.toRows)
private def box6007_12_gram1_run24 : Option (Grid 12) := box6007_12_gram1_run24Rows.map Grid.ofRows
private theorem box6007_12_gram1_run24_eq : (box6007_12_gram1_run16.bind (run row6007Orientation.signs 8 0x40535043509290525341503153a75187)) = box6007_12_gram1_run24 := by decide +kernel

private theorem box6007_12_gram1_run : box6007_12_gram0_left.bind (run row6007Orientation.signs 32 0x40535043509290525341503153a75187905454a37583548371638543519250928571534150412130321076a891a490a4a15451a3a06390635192326121303210) = box6007_12_gram1_run24 :=
  run_from_eq row6007Orientation.signs 8 24 0x40535043509290525341503153a75187905454a37583548371638543519250928571534150412130321076a891a490a4a15451a3a06390635192326121303210 box6007_12_gram1_run0_eq (run_from_eq row6007Orientation.signs 8 16 0x40535043509290525341503153a75187905454a37583548371638543519250928571534150412130321076a891a490a4 box6007_12_gram1_run8_eq (run_from_eq row6007Orientation.signs 8 8 0x40535043509290525341503153a75187905454a3758354837163854351925092 box6007_12_gram1_run16_eq (box6007_12_gram1_run24_eq)))

def box6007_12_gram1 : Tree 12 := .close 32 0x40535043509290525341503153a75187905454a37583548371638543519250928571534150412130321076a891a490a4a15451a3a06390635192326121303210
private theorem box6007_12_gram1_checked : box6007_12_gram1.checkToFrom row6007Orientation.signs (fun _ => false) box6007_12_gram0_left = true :=
  Tree.checkToFrom_close_eq box6007_12_gram1_run (by decide +kernel)

private def box6007_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_12_gram0_right.bind (run row6007Orientation.signs 5 0x21a5a163519221303210))).map Grid.toRows)
private def box6007_12_gram2_run0 : Option (Grid 12) := box6007_12_gram2_run0Rows.map Grid.ofRows
private theorem box6007_12_gram2_run0_eq : (box6007_12_gram0_right.bind (run row6007Orientation.signs 5 0x21a5a163519221303210)) = box6007_12_gram2_run0 := by decide +kernel

private theorem box6007_12_gram2_run : box6007_12_gram0_right.bind (run row6007Orientation.signs 5 0x21a5a163519221303210) = box6007_12_gram2_run0 :=
  box6007_12_gram2_run0_eq

def box6007_12_gram2 : Tree 12 := .close 5 0x21a5a163519221303210
private theorem box6007_12_gram2_checked : box6007_12_gram2.checkToFrom row6007Orientation.signs (fun _ => false) box6007_12_gram0_right = true :=
  Tree.checkToFrom_close_eq box6007_12_gram2_run (by decide +kernel)

def box6007_12_gram0 : Tree 12 := .split 53 0x53a7a3874387a087a28675b493a4a694a184a843874360328291326140312130321064a893a86498a38798a432612130a843984381437143326121303210a387438793a4837480747483a843874332618031403121303210a3874387a384a84387434371326121303210 1 5 (69804274142337) box6007_12_gram1 box6007_12_gram2
private theorem box6007_12_gram0_checked : box6007_12_gram0.checkToFrom row6007Orientation.signs (fun _ => false) box6007_12_start = true :=
  Tree.checkToFrom_split_eq box6007_12_gram0_run box6007_12_gram0_left_eq box6007_12_gram0_right_eq box6007_12_gram1_checked box6007_12_gram2_checked

def box6007_12 : CoherenceTree 12 := .box box6007_12_gram0

theorem box6007_12_checked : box6007_12.withAngles row6007Pattern row6007Orientation.signs row6007Cuts
    (fun _ _ => false) (208959985835573, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row6007Pattern) (s := row6007Orientation.signs) (cuts := row6007Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209698857649439)) (t := box6007_12_gram0)
    box6007_12_start_eq box6007_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
