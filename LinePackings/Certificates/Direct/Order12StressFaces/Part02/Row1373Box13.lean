module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row1373Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row1373Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 1373 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box1373_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row1373Pattern row1373Cuts (208959985835573, 209698857649439)))).map Grid.toRows)
private def box1373_13_start : Option (Grid 12) := box1373_13_startRows.map Grid.ofRows
private theorem box1373_13_start_eq : (some (angleStart row1373Pattern row1373Cuts (208959985835573, 209698857649439))) = box1373_13_start := by decide +kernel

private def box1373_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_13_start.bind (run row1373Orientation.signs 8 0xa6516120a18461436043a18260424081425164a854a842a861a821a8a498a5865486a286a865a26582656084814380436481438140818431803140316430613064a996a865a8a49896a586a582a5a1856185a865a19491843184a4939143814380436582a372438140818431403131804270))).map Grid.toRows)
private def box1373_13_gram0_run0 : Option (Grid 12) := box1373_13_gram0_run0Rows.map Grid.ofRows
private theorem box1373_13_gram0_run0_eq : (box1373_13_start.bind (run row1373Orientation.signs 8 0xa6516120a18461436043a18260424081425164a854a842a861a821a8a498a5865486a286a865a26582656084814380436481438140818431803140316430613064a996a865a8a49896a586a582a5a1856185a865a19491843184a4939143814380436582a372438140818431403131804270)) = box1373_13_gram0_run0 := by decide +kernel

private def box1373_13_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_13_gram0_run0.bind (run row1373Orientation.signs 8 0xa6516120a18461436043a18260424081425164a854a842a861a821a8a498a5865486a286a865a26582656084814380436481438140818431803140316430613064a996a865a8a49896a586a582a5a1856185a865a19491843184a493914381438043))).map Grid.toRows)
private def box1373_13_gram0_run8 : Option (Grid 12) := box1373_13_gram0_run8Rows.map Grid.ofRows
private theorem box1373_13_gram0_run8_eq : (box1373_13_gram0_run0.bind (run row1373Orientation.signs 8 0xa6516120a18461436043a18260424081425164a854a842a861a821a8a498a5865486a286a865a26582656084814380436481438140818431803140316430613064a996a865a8a49896a586a582a5a1856185a865a19491843184a493914381438043)) = box1373_13_gram0_run8 := by decide +kernel

private def box1373_13_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_13_gram0_run8.bind (run row1373Orientation.signs 8 0xa6516120a18461436043a18260424081425164a854a842a861a821a8a498a5865486a286a865a26582656084814380436481438140818431803140316430613064a996a865a8a49896a586a582a5a1856185))).map Grid.toRows)
private def box1373_13_gram0_run16 : Option (Grid 12) := box1373_13_gram0_run16Rows.map Grid.ofRows
private theorem box1373_13_gram0_run16_eq : (box1373_13_gram0_run8.bind (run row1373Orientation.signs 8 0xa6516120a18461436043a18260424081425164a854a842a861a821a8a498a5865486a286a865a26582656084814380436481438140818431803140316430613064a996a865a8a49896a586a582a5a1856185)) = box1373_13_gram0_run16 := by decide +kernel

private def box1373_13_gram0_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_13_gram0_run16.bind (run row1373Orientation.signs 8 0xa6516120a18461436043a18260424081425164a854a842a861a821a8a498a5865486a286a865a26582656084814380436481438140818431803140316430613064a9))).map Grid.toRows)
private def box1373_13_gram0_run24 : Option (Grid 12) := box1373_13_gram0_run24Rows.map Grid.ofRows
private theorem box1373_13_gram0_run24_eq : (box1373_13_gram0_run16.bind (run row1373Orientation.signs 8 0xa6516120a18461436043a18260424081425164a854a842a861a821a8a498a5865486a286a865a26582656084814380436481438140818431803140316430613064a9)) = box1373_13_gram0_run24 := by decide +kernel

private def box1373_13_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_13_gram0_run24.bind (run row1373Orientation.signs 8 0xa6516120a18461436043a18260424081425164a854a842a861a821a8a498a5865486a286a865a26582656084814380436481))).map Grid.toRows)
private def box1373_13_gram0_run32 : Option (Grid 12) := box1373_13_gram0_run32Rows.map Grid.ofRows
private theorem box1373_13_gram0_run32_eq : (box1373_13_gram0_run24.bind (run row1373Orientation.signs 8 0xa6516120a18461436043a18260424081425164a854a842a861a821a8a498a5865486a286a865a26582656084814380436481)) = box1373_13_gram0_run32 := by decide +kernel

private def box1373_13_gram0_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_13_gram0_run32.bind (run row1373Orientation.signs 8 0xa6516120a18461436043a18260424081425164a854a842a861a821a8a498a5865486))).map Grid.toRows)
private def box1373_13_gram0_run40 : Option (Grid 12) := box1373_13_gram0_run40Rows.map Grid.ofRows
private theorem box1373_13_gram0_run40_eq : (box1373_13_gram0_run32.bind (run row1373Orientation.signs 8 0xa6516120a18461436043a18260424081425164a854a842a861a821a8a498a5865486)) = box1373_13_gram0_run40 := by decide +kernel

private def box1373_13_gram0_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_13_gram0_run40.bind (run row1373Orientation.signs 8 0xa6516120a18461436043a182604240814251))).map Grid.toRows)
private def box1373_13_gram0_run48 : Option (Grid 12) := box1373_13_gram0_run48Rows.map Grid.ofRows
private theorem box1373_13_gram0_run48_eq : (box1373_13_gram0_run40.bind (run row1373Orientation.signs 8 0xa6516120a18461436043a182604240814251)) = box1373_13_gram0_run48 := by decide +kernel

private def box1373_13_gram0_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_13_gram0_run48.bind (run row1373Orientation.signs 1 0xa651))).map Grid.toRows)
private def box1373_13_gram0_run56 : Option (Grid 12) := box1373_13_gram0_run56Rows.map Grid.ofRows
private theorem box1373_13_gram0_run56_eq : (box1373_13_gram0_run48.bind (run row1373Orientation.signs 1 0xa651)) = box1373_13_gram0_run56 := by decide +kernel

private theorem box1373_13_gram0_run : box1373_13_start.bind (run row1373Orientation.signs 57 0xa6516120a18461436043a18260424081425164a854a842a861a821a8a498a5865486a286a865a26582656084814380436481438140818431803140316430613064a996a865a8a49896a586a582a5a1856185a865a19491843184a4939143814380436582a372438140818431403131804270) = box1373_13_gram0_run56 :=
  run_from_eq row1373Orientation.signs 8 49 0xa6516120a18461436043a18260424081425164a854a842a861a821a8a498a5865486a286a865a26582656084814380436481438140818431803140316430613064a996a865a8a49896a586a582a5a1856185a865a19491843184a4939143814380436582a372438140818431403131804270 box1373_13_gram0_run0_eq (run_from_eq row1373Orientation.signs 8 41 0xa6516120a18461436043a18260424081425164a854a842a861a821a8a498a5865486a286a865a26582656084814380436481438140818431803140316430613064a996a865a8a49896a586a582a5a1856185a865a19491843184a493914381438043 box1373_13_gram0_run8_eq (run_from_eq row1373Orientation.signs 8 33 0xa6516120a18461436043a18260424081425164a854a842a861a821a8a498a5865486a286a865a26582656084814380436481438140818431803140316430613064a996a865a8a49896a586a582a5a1856185 box1373_13_gram0_run16_eq (run_from_eq row1373Orientation.signs 8 25 0xa6516120a18461436043a18260424081425164a854a842a861a821a8a498a5865486a286a865a26582656084814380436481438140818431803140316430613064a9 box1373_13_gram0_run24_eq (run_from_eq row1373Orientation.signs 8 17 0xa6516120a18461436043a18260424081425164a854a842a861a821a8a498a5865486a286a865a26582656084814380436481 box1373_13_gram0_run32_eq (run_from_eq row1373Orientation.signs 8 9 0xa6516120a18461436043a18260424081425164a854a842a861a821a8a498a5865486 box1373_13_gram0_run40_eq (run_from_eq row1373Orientation.signs 8 1 0xa6516120a18461436043a182604240814251 box1373_13_gram0_run48_eq (box1373_13_gram0_run56_eq)))))))

def box1373_13_gram0 : Tree 12 := .close 57 0xa6516120a18461436043a18260424081425164a854a842a861a821a8a498a5865486a286a865a26582656084814380436481438140818431803140316430613064a996a865a8a49896a586a582a5a1856185a865a19491843184a4939143814380436582a372438140818431403131804270
private theorem box1373_13_gram0_checked : box1373_13_gram0.checkToFrom row1373Orientation.signs (fun _ => false) box1373_13_start = true :=
  Tree.checkToFrom_close_eq box1373_13_gram0_run (by decide +kernel)

def box1373_13 : CoherenceTree 12 := .box box1373_13_gram0

theorem box1373_13_checked : box1373_13.withAngles row1373Pattern row1373Orientation.signs row1373Cuts
    (fun _ _ => false) (208959985835573, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row1373Pattern) (s := row1373Orientation.signs) (cuts := row1373Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209698857649439)) (t := box1373_13_gram0)
    box1373_13_start_eq box1373_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
