module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box08.Bounds

/-! # Gram checks for row 23068 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_8_gram40_right.bind (run row23068Orientation.signs 28 0xb185914085b1b781406161b061b565b27132b051b18571858753b25385b1b381b18585b14381b251213081b5b185215385b1ba8171203210))).map Grid.toRows)
private def box23068_8_gram56_run0 : Option (Grid 12) := box23068_8_gram56_run0Rows.map Grid.ofRows
private theorem box23068_8_gram56_run0_eq : (box23068_8_gram40_right.bind (run row23068Orientation.signs 28 0xb185914085b1b781406161b061b565b27132b051b18571858753b25385b1b381b18585b14381b251213081b5b185215385b1ba8171203210)) = box23068_8_gram56_run0 := by decide +kernel

private theorem box23068_8_gram56_run : box23068_8_gram40_right.bind (run row23068Orientation.signs 28 0xb185914085b1b781406161b061b565b27132b051b18571858753b25385b1b381b18585b14381b251213081b5b185215385b1ba8171203210) = box23068_8_gram56_run0 :=
  box23068_8_gram56_run0_eq

private def box23068_8_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_8_gram56_run0 0 0 0 5 (185612444268444) false).map Grid.toRows)
private def box23068_8_gram56_left : Option (Grid 12) := box23068_8_gram56_leftRows.map Grid.ofRows
private theorem box23068_8_gram56_left_eq : splitChild? row23068Orientation.signs box23068_8_gram56_run0 0 0 0 5 (185612444268444) false = box23068_8_gram56_left := by decide +kernel

private def box23068_8_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_8_gram56_run0 0 0 0 5 (185612444268444) true).map Grid.toRows)
private def box23068_8_gram56_right : Option (Grid 12) := box23068_8_gram56_rightRows.map Grid.ofRows
private theorem box23068_8_gram56_right_eq : splitChild? row23068Orientation.signs box23068_8_gram56_run0 0 0 0 5 (185612444268444) true = box23068_8_gram56_right := by decide +kernel

private def box23068_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_8_gram56_left.bind (run row23068Orientation.signs 3 0xb18585315310))).map Grid.toRows)
private def box23068_8_gram57_run0 : Option (Grid 12) := box23068_8_gram57_run0Rows.map Grid.ofRows
private theorem box23068_8_gram57_run0_eq : (box23068_8_gram56_left.bind (run row23068Orientation.signs 3 0xb18585315310)) = box23068_8_gram57_run0 := by decide +kernel

private theorem box23068_8_gram57_run : box23068_8_gram56_left.bind (run row23068Orientation.signs 3 0xb18585315310) = box23068_8_gram57_run0 :=
  box23068_8_gram57_run0_eq

def box23068_8_gram57 : Tree 12 := .close 3 0xb18585315310
private theorem box23068_8_gram57_checked : box23068_8_gram57.checkToFrom row23068Orientation.signs (fun _ => false) box23068_8_gram56_left = true :=
  Tree.checkToFrom_close_eq box23068_8_gram57_run (by decide +kernel)

private def box23068_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_8_gram56_right.bind (run row23068Orientation.signs 8 0xa18440614351916061b554b1b4606510))).map Grid.toRows)
private def box23068_8_gram58_run0 : Option (Grid 12) := box23068_8_gram58_run0Rows.map Grid.ofRows
private theorem box23068_8_gram58_run0_eq : (box23068_8_gram56_right.bind (run row23068Orientation.signs 8 0xa18440614351916061b554b1b4606510)) = box23068_8_gram58_run0 := by decide +kernel

private theorem box23068_8_gram58_run : box23068_8_gram56_right.bind (run row23068Orientation.signs 8 0xa18440614351916061b554b1b4606510) = box23068_8_gram58_run0 :=
  box23068_8_gram58_run0_eq

private def box23068_8_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_8_gram58_run0 0 0 0 5 (196362625284676) false).map Grid.toRows)
private def box23068_8_gram58_left : Option (Grid 12) := box23068_8_gram58_leftRows.map Grid.ofRows
private theorem box23068_8_gram58_left_eq : splitChild? row23068Orientation.signs box23068_8_gram58_run0 0 0 0 5 (196362625284676) false = box23068_8_gram58_left := by decide +kernel

private def box23068_8_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_8_gram58_run0 0 0 0 5 (196362625284676) true).map Grid.toRows)
private def box23068_8_gram58_right : Option (Grid 12) := box23068_8_gram58_rightRows.map Grid.ofRows
private theorem box23068_8_gram58_right_eq : splitChild? row23068Orientation.signs box23068_8_gram58_run0 0 0 0 5 (196362625284676) true = box23068_8_gram58_right := by decide +kernel

private def box23068_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_8_gram58_left.bind (run row23068Orientation.signs 3 0x81b585315310))).map Grid.toRows)
private def box23068_8_gram59_run0 : Option (Grid 12) := box23068_8_gram59_run0Rows.map Grid.ofRows
private theorem box23068_8_gram59_run0_eq : (box23068_8_gram58_left.bind (run row23068Orientation.signs 3 0x81b585315310)) = box23068_8_gram59_run0 := by decide +kernel

private theorem box23068_8_gram59_run : box23068_8_gram58_left.bind (run row23068Orientation.signs 3 0x81b585315310) = box23068_8_gram59_run0 :=
  box23068_8_gram59_run0_eq

def box23068_8_gram59 : Tree 12 := .close 3 0x81b585315310
private theorem box23068_8_gram59_checked : box23068_8_gram59.checkToFrom row23068Orientation.signs (fun _ => false) box23068_8_gram58_left = true :=
  Tree.checkToFrom_close_eq box23068_8_gram59_run (by decide +kernel)

private def box23068_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_8_gram58_right.bind (run row23068Orientation.signs 32 0x71a8a174875374537532543271324371732143213210429771942153713274b1b75192b03210b7a871948753215375327132743191b0b960b460321071947453b253215375327132b261b351b051325021505310))).map Grid.toRows)
private def box23068_8_gram60_run0 : Option (Grid 12) := box23068_8_gram60_run0Rows.map Grid.ofRows
private theorem box23068_8_gram60_run0_eq : (box23068_8_gram58_right.bind (run row23068Orientation.signs 32 0x71a8a174875374537532543271324371732143213210429771942153713274b1b75192b03210b7a871948753215375327132743191b0b960b460321071947453b253215375327132b261b351b051325021505310)) = box23068_8_gram60_run0 := by decide +kernel

private def box23068_8_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_8_gram60_run0.bind (run row23068Orientation.signs 10 0x71a8a17487537453753254327132437173214321))).map Grid.toRows)
private def box23068_8_gram60_run32 : Option (Grid 12) := box23068_8_gram60_run32Rows.map Grid.ofRows
private theorem box23068_8_gram60_run32_eq : (box23068_8_gram60_run0.bind (run row23068Orientation.signs 10 0x71a8a17487537453753254327132437173214321)) = box23068_8_gram60_run32 := by decide +kernel

private theorem box23068_8_gram60_run : box23068_8_gram58_right.bind (run row23068Orientation.signs 42 0x71a8a174875374537532543271324371732143213210429771942153713274b1b75192b03210b7a871948753215375327132743191b0b960b460321071947453b253215375327132b261b351b051325021505310) = box23068_8_gram60_run32 :=
  run_from_eq row23068Orientation.signs 32 10 0x71a8a174875374537532543271324371732143213210429771942153713274b1b75192b03210b7a871948753215375327132743191b0b960b460321071947453b253215375327132b261b351b051325021505310 box23068_8_gram60_run0_eq (box23068_8_gram60_run32_eq)

def box23068_8_gram60 : Tree 12 := .close 42 0x71a8a174875374537532543271324371732143213210429771942153713274b1b75192b03210b7a871948753215375327132743191b0b960b460321071947453b253215375327132b261b351b051325021505310
private theorem box23068_8_gram60_checked : box23068_8_gram60.checkToFrom row23068Orientation.signs (fun _ => false) box23068_8_gram58_right = true :=
  Tree.checkToFrom_close_eq box23068_8_gram60_run (by decide +kernel)

def box23068_8_gram58 : Tree 12 := .split 8 0xa18440614351916061b554b1b4606510 0 5 (196362625284676) box23068_8_gram59 box23068_8_gram60
private theorem box23068_8_gram58_checked : box23068_8_gram58.checkToFrom row23068Orientation.signs (fun _ => false) box23068_8_gram56_right = true :=
  Tree.checkToFrom_split_eq box23068_8_gram58_run box23068_8_gram58_left_eq box23068_8_gram58_right_eq box23068_8_gram59_checked box23068_8_gram60_checked

def box23068_8_gram56 : Tree 12 := .split 28 0xb185914085b1b781406161b061b565b27132b051b18571858753b25385b1b381b18585b14381b251213081b5b185215385b1ba8171203210 0 5 (185612444268444) box23068_8_gram57 box23068_8_gram58
theorem box23068_8_gram56_checked : box23068_8_gram56.checkToFrom row23068Orientation.signs (fun _ => false) box23068_8_gram40_right = true :=
  Tree.checkToFrom_split_eq box23068_8_gram56_run box23068_8_gram56_left_eq box23068_8_gram56_right_eq box23068_8_gram57_checked box23068_8_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
