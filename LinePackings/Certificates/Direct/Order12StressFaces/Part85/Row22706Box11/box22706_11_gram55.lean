module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box11.Bounds

/-! # Gram checks for row 22706 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22706_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram54_left.bind (run row22706Orientation.signs 24 0xb2a6a7959753a2537532a6403210a3956490a9409540213032106052a3517351a051805140518531a321215065405310))).map Grid.toRows)
private def box22706_11_gram55_run0 : Option (Grid 12) := box22706_11_gram55_run0Rows.map Grid.ofRows
private theorem box22706_11_gram55_run0_eq : (box22706_11_gram54_left.bind (run row22706Orientation.signs 24 0xb2a6a7959753a2537532a6403210a3956490a9409540213032106052a3517351a051805140518531a321215065405310)) = box22706_11_gram55_run0 := by decide +kernel

private theorem box22706_11_gram55_run : box22706_11_gram54_left.bind (run row22706Orientation.signs 24 0xb2a6a7959753a2537532a6403210a3956490a9409540213032106052a3517351a051805140518531a321215065405310) = box22706_11_gram55_run0 :=
  box22706_11_gram55_run0_eq

private def box22706_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram55_run0 0 0 4 5 (125784238625188) false).map Grid.toRows)
private def box22706_11_gram55_left : Option (Grid 12) := box22706_11_gram55_leftRows.map Grid.ofRows
private theorem box22706_11_gram55_left_eq : splitChild? row22706Orientation.signs box22706_11_gram55_run0 0 0 4 5 (125784238625188) false = box22706_11_gram55_left := by decide +kernel

private def box22706_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram55_run0 0 0 4 5 (125784238625188) true).map Grid.toRows)
private def box22706_11_gram55_right : Option (Grid 12) := box22706_11_gram55_rightRows.map Grid.ofRows
private theorem box22706_11_gram55_right_eq : splitChild? row22706Orientation.signs box22706_11_gram55_run0 0 0 4 5 (125784238625188) true = box22706_11_gram55_right := by decide +kernel

private def box22706_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram55_left.bind (run row22706Orientation.signs 32 0x706276b1b78161b0b130b1a561b460b4b5a4b1a470a4b064b08364b0b4a06490b460b540b340b13060b4b064b083b1a264b0b4a0b460b340b064b083b4a0b340b064b083b3a2b4a0b2a6b0a661a5b054b083b3a2b4a0a640b2a6b4a5b583b083a253b3a28571a351a051a341a64071a4a754a154a05443514051))).map Grid.toRows)
private def box22706_11_gram56_run0 : Option (Grid 12) := box22706_11_gram56_run0Rows.map Grid.ofRows
private theorem box22706_11_gram56_run0_eq : (box22706_11_gram55_left.bind (run row22706Orientation.signs 32 0x706276b1b78161b0b130b1a561b460b4b5a4b1a470a4b064b08364b0b4a06490b460b540b340b13060b4b064b083b1a264b0b4a0b460b340b064b083b4a0b340b064b083b3a2b4a0b2a6b0a661a5b054b083b3a2b4a0a640b2a6b4a5b583b083a253b3a28571a351a051a341a64071a4a754a154a05443514051)) = box22706_11_gram56_run0 := by decide +kernel

private def box22706_11_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram56_run0.bind (run row22706Orientation.signs 29 0x706276b1b78161b0b130b1a561b460b4b5a4b1a470a4b064b08364b0b4a06490b460b540b340b13060b4b064b083b1a264b0b4a0b460b340b064))).map Grid.toRows)
private def box22706_11_gram56_run32 : Option (Grid 12) := box22706_11_gram56_run32Rows.map Grid.ofRows
private theorem box22706_11_gram56_run32_eq : (box22706_11_gram56_run0.bind (run row22706Orientation.signs 29 0x706276b1b78161b0b130b1a561b460b4b5a4b1a470a4b064b08364b0b4a06490b460b540b340b13060b4b064b083b1a264b0b4a0b460b340b064)) = box22706_11_gram56_run32 := by decide +kernel

private theorem box22706_11_gram56_run : box22706_11_gram55_left.bind (run row22706Orientation.signs 61 0x706276b1b78161b0b130b1a561b460b4b5a4b1a470a4b064b08364b0b4a06490b460b540b340b13060b4b064b083b1a264b0b4a0b460b340b064b083b4a0b340b064b083b3a2b4a0b2a6b0a661a5b054b083b3a2b4a0a640b2a6b4a5b583b083a253b3a28571a351a051a341a64071a4a754a154a05443514051) = box22706_11_gram56_run32 :=
  run_from_eq row22706Orientation.signs 32 29 0x706276b1b78161b0b130b1a561b460b4b5a4b1a470a4b064b08364b0b4a06490b460b540b340b13060b4b064b083b1a264b0b4a0b460b340b064b083b4a0b340b064b083b3a2b4a0b2a6b0a661a5b054b083b3a2b4a0a640b2a6b4a5b583b083a253b3a28571a351a051a341a64071a4a754a154a05443514051 box22706_11_gram56_run0_eq (box22706_11_gram56_run32_eq)

def box22706_11_gram56 : Tree 12 := .close 61 0x706276b1b78161b0b130b1a561b460b4b5a4b1a470a4b064b08364b0b4a06490b460b540b340b13060b4b064b083b1a264b0b4a0b460b340b064b083b4a0b340b064b083b3a2b4a0b2a6b0a661a5b054b083b3a2b4a0a640b2a6b4a5b583b083a253b3a28571a351a051a341a64071a4a754a154a05443514051
private theorem box22706_11_gram56_checked : box22706_11_gram56.checkToFrom row22706Orientation.signs (fun _ => false) box22706_11_gram55_left = true :=
  Tree.checkToFrom_close_eq box22706_11_gram56_run (by decide +kernel)

private def box22706_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram55_right.bind (run row22706Orientation.signs 32 0x7062704276b1b78161b042606150b130652060b4b1a470a4b064b08364b0b4a06490b460b340a0b661a560b4b064b083b4a0b340b064b083b3a2b4a0b264b064b083a253b3a2b4a0a640b2a6b4a5a395b583b083a2538053b3a28571a351a0514250a6409540a39571a4a754a154a0544253435140519540))).map Grid.toRows)
private def box22706_11_gram57_run0 : Option (Grid 12) := box22706_11_gram57_run0Rows.map Grid.ofRows
private theorem box22706_11_gram57_run0_eq : (box22706_11_gram55_right.bind (run row22706Orientation.signs 32 0x7062704276b1b78161b042606150b130652060b4b1a470a4b064b08364b0b4a06490b460b340a0b661a560b4b064b083b4a0b340b064b083b3a2b4a0b264b064b083a253b3a2b4a0a640b2a6b4a5a395b583b083a2538053b3a28571a351a0514250a6409540a39571a4a754a154a0544253435140519540)) = box22706_11_gram57_run0 := by decide +kernel

private def box22706_11_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram57_run0.bind (run row22706Orientation.signs 28 0x7062704276b1b78161b042606150b130652060b4b1a470a4b064b08364b0b4a06490b460b340a0b661a560b4b064b083b4a0b340b064b083))).map Grid.toRows)
private def box22706_11_gram57_run32 : Option (Grid 12) := box22706_11_gram57_run32Rows.map Grid.ofRows
private theorem box22706_11_gram57_run32_eq : (box22706_11_gram57_run0.bind (run row22706Orientation.signs 28 0x7062704276b1b78161b042606150b130652060b4b1a470a4b064b08364b0b4a06490b460b340a0b661a560b4b064b083b4a0b340b064b083)) = box22706_11_gram57_run32 := by decide +kernel

private theorem box22706_11_gram57_run : box22706_11_gram55_right.bind (run row22706Orientation.signs 60 0x7062704276b1b78161b042606150b130652060b4b1a470a4b064b08364b0b4a06490b460b340a0b661a560b4b064b083b4a0b340b064b083b3a2b4a0b264b064b083a253b3a2b4a0a640b2a6b4a5a395b583b083a2538053b3a28571a351a0514250a6409540a39571a4a754a154a0544253435140519540) = box22706_11_gram57_run32 :=
  run_from_eq row22706Orientation.signs 32 28 0x7062704276b1b78161b042606150b130652060b4b1a470a4b064b08364b0b4a06490b460b340a0b661a560b4b064b083b4a0b340b064b083b3a2b4a0b264b064b083a253b3a2b4a0a640b2a6b4a5a395b583b083a2538053b3a28571a351a0514250a6409540a39571a4a754a154a0544253435140519540 box22706_11_gram57_run0_eq (box22706_11_gram57_run32_eq)

def box22706_11_gram57 : Tree 12 := .close 60 0x7062704276b1b78161b042606150b130652060b4b1a470a4b064b08364b0b4a06490b460b340a0b661a560b4b064b083b4a0b340b064b083b3a2b4a0b264b064b083a253b3a2b4a0a640b2a6b4a5a395b583b083a2538053b3a28571a351a0514250a6409540a39571a4a754a154a0544253435140519540
private theorem box22706_11_gram57_checked : box22706_11_gram57.checkToFrom row22706Orientation.signs (fun _ => false) box22706_11_gram55_right = true :=
  Tree.checkToFrom_close_eq box22706_11_gram57_run (by decide +kernel)

def box22706_11_gram55 : Tree 12 := .split 24 0xb2a6a7959753a2537532a6403210a3956490a9409540213032106052a3517351a051805140518531a321215065405310 4 5 (125784238625188) box22706_11_gram56 box22706_11_gram57
theorem box22706_11_gram55_checked : box22706_11_gram55.checkToFrom row22706Orientation.signs (fun _ => false) box22706_11_gram54_left = true :=
  Tree.checkToFrom_split_eq box22706_11_gram55_run box22706_11_gram55_left_eq box22706_11_gram55_right_eq box22706_11_gram56_checked box22706_11_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
