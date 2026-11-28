module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box13.Bounds

/-! # Gram checks for row 30502 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30502_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram57_left.bind (run row30502Orientation.signs 32 0x92b6b682b082b9329832b05182b0b680b280b160b320b2958093b9829052b932b051b680b160b32092b6b082b932b051b680b320b1208093b051b160b1209086b6858093b082b051b0869086b165809385609086b685809385609086b06580939086b685809385609086809390868093b9822160908685939253905260525320))).map Grid.toRows)
private def box30502_13_gram58_run0 : Option (Grid 12) := box30502_13_gram58_run0Rows.map Grid.ofRows
private theorem box30502_13_gram58_run0_eq : (box30502_13_gram57_left.bind (run row30502Orientation.signs 32 0x92b6b682b082b9329832b05182b0b680b280b160b320b2958093b9829052b932b051b680b160b32092b6b082b932b051b680b320b1208093b051b160b1209086b6858093b082b051b0869086b165809385609086b685809385609086b06580939086b685809385609086809390868093b9822160908685939253905260525320)) = box30502_13_gram58_run0 := by decide +kernel

private def box30502_13_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram58_run0.bind (run row30502Orientation.signs 32 0x92b6b682b082b9329832b05182b0b680b280b160b320b2958093b9829052b932b051b680b160b32092b6b082b932b051b680b320b1208093b051b160b1209086))).map Grid.toRows)
private def box30502_13_gram58_run32 : Option (Grid 12) := box30502_13_gram58_run32Rows.map Grid.ofRows
private theorem box30502_13_gram58_run32_eq : (box30502_13_gram58_run0.bind (run row30502Orientation.signs 32 0x92b6b682b082b9329832b05182b0b680b280b160b320b2958093b9829052b932b051b680b160b32092b6b082b932b051b680b320b1208093b051b160b1209086)) = box30502_13_gram58_run32 := by decide +kernel

private theorem box30502_13_gram58_run : box30502_13_gram57_left.bind (run row30502Orientation.signs 64 0x92b6b682b082b9329832b05182b0b680b280b160b320b2958093b9829052b932b051b680b160b32092b6b082b932b051b680b320b1208093b051b160b1209086b6858093b082b051b0869086b165809385609086b685809385609086b06580939086b685809385609086809390868093b9822160908685939253905260525320) = box30502_13_gram58_run32 :=
  run_from_eq row30502Orientation.signs 32 32 0x92b6b682b082b9329832b05182b0b680b280b160b320b2958093b9829052b932b051b680b160b32092b6b082b932b051b680b320b1208093b051b160b1209086b6858093b082b051b0869086b165809385609086b685809385609086b06580939086b685809385609086809390868093b9822160908685939253905260525320 box30502_13_gram58_run0_eq (box30502_13_gram58_run32_eq)

private def box30502_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram58_run32 0 0 2 3 (133558323073189) false).map Grid.toRows)
private def box30502_13_gram58_left : Option (Grid 12) := box30502_13_gram58_leftRows.map Grid.ofRows
private theorem box30502_13_gram58_left_eq : splitChild? row30502Orientation.signs box30502_13_gram58_run32 0 0 2 3 (133558323073189) false = box30502_13_gram58_left := by decide +kernel

private def box30502_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram58_run32 0 0 2 3 (133558323073189) true).map Grid.toRows)
private def box30502_13_gram58_right : Option (Grid 12) := box30502_13_gram58_rightRows.map Grid.ofRows
private theorem box30502_13_gram58_right_eq : splitChild? row30502Orientation.signs box30502_13_gram58_run32 0 0 2 3 (133558323073189) true = box30502_13_gram58_right := by decide +kernel

private def box30502_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram58_left.bind (run row30502Orientation.signs 32 0x90737092974191307120312074ba21b691b5908390b280b2b4927192b982b682b082b9329832b061423182b0b680b280618021809230b720b32031204297958691b581b5b29580939083975398b290b280b25392b982b082b9327032b05182b08560b160b3205320))).map Grid.toRows)
private def box30502_13_gram59_run0 : Option (Grid 12) := box30502_13_gram59_run0Rows.map Grid.ofRows
private theorem box30502_13_gram59_run0_eq : (box30502_13_gram58_left.bind (run row30502Orientation.signs 32 0x90737092974191307120312074ba21b691b5908390b280b2b4927192b982b682b082b9329832b061423182b0b680b280618021809230b720b32031204297958691b581b5b29580939083975398b290b280b25392b982b082b9327032b05182b08560b160b3205320)) = box30502_13_gram59_run0 := by decide +kernel

private def box30502_13_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram59_run0.bind (run row30502Orientation.signs 20 0x90737092974191307120312074ba21b691b5908390b280b2b4927192b982b682b082b9329832b061))).map Grid.toRows)
private def box30502_13_gram59_run32 : Option (Grid 12) := box30502_13_gram59_run32Rows.map Grid.ofRows
private theorem box30502_13_gram59_run32_eq : (box30502_13_gram59_run0.bind (run row30502Orientation.signs 20 0x90737092974191307120312074ba21b691b5908390b280b2b4927192b982b682b082b9329832b061)) = box30502_13_gram59_run32 := by decide +kernel

private theorem box30502_13_gram59_run : box30502_13_gram58_left.bind (run row30502Orientation.signs 52 0x90737092974191307120312074ba21b691b5908390b280b2b4927192b982b682b082b9329832b061423182b0b680b280618021809230b720b32031204297958691b581b5b29580939083975398b290b280b25392b982b082b9327032b05182b08560b160b3205320) = box30502_13_gram59_run32 :=
  run_from_eq row30502Orientation.signs 32 20 0x90737092974191307120312074ba21b691b5908390b280b2b4927192b982b682b082b9329832b061423182b0b680b280618021809230b720b32031204297958691b581b5b29580939083975398b290b280b25392b982b082b9327032b05182b08560b160b3205320 box30502_13_gram59_run0_eq (box30502_13_gram59_run32_eq)

def box30502_13_gram59 : Tree 12 := .close 52 0x90737092974191307120312074ba21b691b5908390b280b2b4927192b982b682b082b9329832b061423182b0b680b280618021809230b720b32031204297958691b581b5b29580939083975398b290b280b25392b982b082b9327032b05182b08560b160b3205320
private theorem box30502_13_gram59_checked : box30502_13_gram59.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram58_left = true :=
  Tree.checkToFrom_close_eq box30502_13_gram59_run (by decide +kernel)

private def box30502_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram58_right.bind (run row30502Orientation.signs 3 0xb982b932b320))).map Grid.toRows)
private def box30502_13_gram60_run0 : Option (Grid 12) := box30502_13_gram60_run0Rows.map Grid.ofRows
private theorem box30502_13_gram60_run0_eq : (box30502_13_gram58_right.bind (run row30502Orientation.signs 3 0xb982b932b320)) = box30502_13_gram60_run0 := by decide +kernel

private theorem box30502_13_gram60_run : box30502_13_gram58_right.bind (run row30502Orientation.signs 3 0xb982b932b320) = box30502_13_gram60_run0 :=
  box30502_13_gram60_run0_eq

def box30502_13_gram60 : Tree 12 := .close 3 0xb982b932b320
private theorem box30502_13_gram60_checked : box30502_13_gram60.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram58_right = true :=
  Tree.checkToFrom_close_eq box30502_13_gram60_run (by decide +kernel)

def box30502_13_gram58 : Tree 12 := .split 64 0x92b6b682b082b9329832b05182b0b680b280b160b320b2958093b9829052b932b051b680b160b32092b6b082b932b051b680b320b1208093b051b160b1209086b6858093b082b051b0869086b165809385609086b685809385609086b06580939086b685809385609086809390868093b9822160908685939253905260525320 2 3 (133558323073189) box30502_13_gram59 box30502_13_gram60
theorem box30502_13_gram58_checked : box30502_13_gram58.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram57_left = true :=
  Tree.checkToFrom_split_eq box30502_13_gram58_run box30502_13_gram58_left_eq box30502_13_gram58_right_eq box30502_13_gram59_checked box30502_13_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
