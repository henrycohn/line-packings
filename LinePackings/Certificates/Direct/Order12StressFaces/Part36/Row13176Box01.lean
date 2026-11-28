module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13176 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13176_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13176Pattern row13176Cuts (204526754952379, 205265626766245)))).map Grid.toRows)
private def box13176_1_start : Option (Grid 12) := box13176_1_startRows.map Grid.ofRows
private theorem box13176_1_start_eq : (some (angleStart row13176Pattern row13176Cuts (204526754952379, 205265626766245))) = box13176_1_start := by decide +kernel

private def box13176_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_1_start.bind (run row13176Orientation.signs 32 0x80a6a08660a2a862a062a251213060b832a6a27682a58265a374b074a372a251403165b8a0b8b0864375a1b465a4b1745174213051ba86b964b963b943b993b853b854b754a7b1a7a8b5b08563723270))).map Grid.toRows)
private def box13176_1_gram0_run0 : Option (Grid 12) := box13176_1_gram0_run0Rows.map Grid.ofRows
private theorem box13176_1_gram0_run0_eq : (box13176_1_start.bind (run row13176Orientation.signs 32 0x80a6a08660a2a862a062a251213060b832a6a27682a58265a374b074a372a251403165b8a0b8b0864375a1b465a4b1745174213051ba86b964b963b943b993b853b854b754a7b1a7a8b5b08563723270)) = box13176_1_gram0_run0 := by decide +kernel

private def box13176_1_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_1_gram0_run0.bind (run row13176Orientation.signs 8 0x80a6a08660a2a862a062a251213060b8))).map Grid.toRows)
private def box13176_1_gram0_run32 : Option (Grid 12) := box13176_1_gram0_run32Rows.map Grid.ofRows
private theorem box13176_1_gram0_run32_eq : (box13176_1_gram0_run0.bind (run row13176Orientation.signs 8 0x80a6a08660a2a862a062a251213060b8)) = box13176_1_gram0_run32 := by decide +kernel

private theorem box13176_1_gram0_run : box13176_1_start.bind (run row13176Orientation.signs 40 0x80a6a08660a2a862a062a251213060b832a6a27682a58265a374b074a372a251403165b8a0b8b0864375a1b465a4b1745174213051ba86b964b963b943b993b853b854b754a7b1a7a8b5b08563723270) = box13176_1_gram0_run32 :=
  run_from_eq row13176Orientation.signs 32 8 0x80a6a08660a2a862a062a251213060b832a6a27682a58265a374b074a372a251403165b8a0b8b0864375a1b465a4b1745174213051ba86b964b963b943b993b853b854b754a7b1a7a8b5b08563723270 box13176_1_gram0_run0_eq (box13176_1_gram0_run32_eq)

def box13176_1_gram0 : Tree 12 := .close 40 0x80a6a08660a2a862a062a251213060b832a6a27682a58265a374b074a372a251403165b8a0b8b0864375a1b465a4b1745174213051ba86b964b963b943b993b853b854b754a7b1a7a8b5b08563723270
private theorem box13176_1_gram0_checked : box13176_1_gram0.checkToFrom row13176Orientation.signs (fun _ => false) box13176_1_start = true :=
  Tree.checkToFrom_close_eq box13176_1_gram0_run (by decide +kernel)

def box13176_1 : CoherenceTree 12 := .box box13176_1_gram0

theorem box13176_1_checked : box13176_1.withAngles row13176Pattern row13176Orientation.signs row13176Cuts
    (fun _ _ => false) (204526754952379, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13176Pattern) (s := row13176Orientation.signs) (cuts := row13176Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 205265626766245)) (t := box13176_1_gram0)
    box13176_1_start_eq box13176_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
