module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.Bounds

/-! # Gram checks for row 36653 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_9_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram142_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_9_gram143_run0 : Option (Grid 11) := box36653_9_gram143_run0Rows.map Grid.ofRows
private theorem box36653_9_gram143_run0_eq : (box36653_9_gram142_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_9_gram143_run0 := by decide +kernel

private theorem box36653_9_gram143_run : box36653_9_gram142_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_9_gram143_run0 :=
  box36653_9_gram143_run0_eq

private def box36653_9_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram143_run0 0 0 0 8 (47626367285479) false).map Grid.toRows)
private def box36653_9_gram143_left : Option (Grid 11) := box36653_9_gram143_leftRows.map Grid.ofRows
private theorem box36653_9_gram143_left_eq : splitChild? row36653Orientation.signs box36653_9_gram143_run0 0 0 0 8 (47626367285479) false = box36653_9_gram143_left := by decide +kernel

private def box36653_9_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram143_run0 0 0 0 8 (47626367285479) true).map Grid.toRows)
private def box36653_9_gram143_right : Option (Grid 11) := box36653_9_gram143_rightRows.map Grid.ofRows
private theorem box36653_9_gram143_right_eq : splitChild? row36653Orientation.signs box36653_9_gram143_run0 0 0 0 8 (47626367285479) true = box36653_9_gram143_right := by decide +kernel

private def box36653_9_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram143_left.bind (run row36653Orientation.signs 3 0x5310a0833180))).map Grid.toRows)
private def box36653_9_gram144_run0 : Option (Grid 11) := box36653_9_gram144_run0Rows.map Grid.ofRows
private theorem box36653_9_gram144_run0_eq : (box36653_9_gram143_left.bind (run row36653Orientation.signs 3 0x5310a0833180)) = box36653_9_gram144_run0 := by decide +kernel

private theorem box36653_9_gram144_run : box36653_9_gram143_left.bind (run row36653Orientation.signs 3 0x5310a0833180) = box36653_9_gram144_run0 :=
  box36653_9_gram144_run0_eq

private def box36653_9_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram144_run0 0 0 5 8 (-148219712155364) false).map Grid.toRows)
private def box36653_9_gram144_left : Option (Grid 11) := box36653_9_gram144_leftRows.map Grid.ofRows
private theorem box36653_9_gram144_left_eq : splitChild? row36653Orientation.signs box36653_9_gram144_run0 0 0 5 8 (-148219712155364) false = box36653_9_gram144_left := by decide +kernel

private def box36653_9_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram144_run0 0 0 5 8 (-148219712155364) true).map Grid.toRows)
private def box36653_9_gram144_right : Option (Grid 11) := box36653_9_gram144_rightRows.map Grid.ofRows
private theorem box36653_9_gram144_right_eq : splitChild? row36653Orientation.signs box36653_9_gram144_run0 0 0 5 8 (-148219712155364) true = box36653_9_gram144_right := by decide +kernel

private def box36653_9_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram144_left.bind (run row36653Orientation.signs 8 0x53a842864086a36064a8a680a052a685a2856052821065a881a5))).map Grid.toRows)
private def box36653_9_gram145_run0 : Option (Grid 11) := box36653_9_gram145_run0Rows.map Grid.ofRows
private theorem box36653_9_gram145_run0_eq : (box36653_9_gram144_left.bind (run row36653Orientation.signs 8 0x53a842864086a36064a8a680a052a685a2856052821065a881a5)) = box36653_9_gram145_run0 := by decide +kernel

private def box36653_9_gram145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram145_run0.bind (run row36653Orientation.signs 5 0x53a842864086a36064a8))).map Grid.toRows)
private def box36653_9_gram145_run8 : Option (Grid 11) := box36653_9_gram145_run8Rows.map Grid.ofRows
private theorem box36653_9_gram145_run8_eq : (box36653_9_gram145_run0.bind (run row36653Orientation.signs 5 0x53a842864086a36064a8)) = box36653_9_gram145_run8 := by decide +kernel

private theorem box36653_9_gram145_run : box36653_9_gram144_left.bind (run row36653Orientation.signs 13 0x53a842864086a36064a8a680a052a685a2856052821065a881a5) = box36653_9_gram145_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x53a842864086a36064a8a680a052a685a2856052821065a881a5 box36653_9_gram145_run0_eq (box36653_9_gram145_run8_eq)

private def box36653_9_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram145_run8 0 0 0 5 (123071375937892) false).map Grid.toRows)
private def box36653_9_gram145_left : Option (Grid 11) := box36653_9_gram145_leftRows.map Grid.ofRows
private theorem box36653_9_gram145_left_eq : splitChild? row36653Orientation.signs box36653_9_gram145_run8 0 0 0 5 (123071375937892) false = box36653_9_gram145_left := by decide +kernel

private def box36653_9_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram145_run8 0 0 0 5 (123071375937892) true).map Grid.toRows)
private def box36653_9_gram145_right : Option (Grid 11) := box36653_9_gram145_rightRows.map Grid.ofRows
private theorem box36653_9_gram145_right_eq : splitChild? row36653Orientation.signs box36653_9_gram145_run8 0 0 0 5 (123071375937892) true = box36653_9_gram145_right := by decide +kernel

private def box36653_9_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram145_left.bind (run row36653Orientation.signs 8 0x60a5a0636532a6803210a054a052536021505410))).map Grid.toRows)
private def box36653_9_gram146_run0 : Option (Grid 11) := box36653_9_gram146_run0Rows.map Grid.ofRows
private theorem box36653_9_gram146_run0_eq : (box36653_9_gram145_left.bind (run row36653Orientation.signs 8 0x60a5a0636532a6803210a054a052536021505410)) = box36653_9_gram146_run0 := by decide +kernel

private def box36653_9_gram146_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram146_run0.bind (run row36653Orientation.signs 2 0x60a5a063))).map Grid.toRows)
private def box36653_9_gram146_run8 : Option (Grid 11) := box36653_9_gram146_run8Rows.map Grid.ofRows
private theorem box36653_9_gram146_run8_eq : (box36653_9_gram146_run0.bind (run row36653Orientation.signs 2 0x60a5a063)) = box36653_9_gram146_run8 := by decide +kernel

private theorem box36653_9_gram146_run : box36653_9_gram145_left.bind (run row36653Orientation.signs 10 0x60a5a0636532a6803210a054a052536021505410) = box36653_9_gram146_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x60a5a0636532a6803210a054a052536021505410 box36653_9_gram146_run0_eq (box36653_9_gram146_run8_eq)

def box36653_9_gram146 : Tree 11 := .close 10 0x60a5a0636532a6803210a054a052536021505410
private theorem box36653_9_gram146_checked : box36653_9_gram146.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram145_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram146_run (by decide +kernel)

private def box36653_9_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram145_right.bind (run row36653Orientation.signs 8 0xa054a06354625062605265a064a0a680a4506520541042104286408680a560a4a054a06364a260524251405121505410))).map Grid.toRows)
private def box36653_9_gram147_run0 : Option (Grid 11) := box36653_9_gram147_run0Rows.map Grid.ofRows
private theorem box36653_9_gram147_run0_eq : (box36653_9_gram145_right.bind (run row36653Orientation.signs 8 0xa054a06354625062605265a064a0a680a4506520541042104286408680a560a4a054a06364a260524251405121505410)) = box36653_9_gram147_run0 := by decide +kernel

private def box36653_9_gram147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram147_run0.bind (run row36653Orientation.signs 8 0xa054a06354625062605265a064a0a680a4506520541042104286408680a560a4))).map Grid.toRows)
private def box36653_9_gram147_run8 : Option (Grid 11) := box36653_9_gram147_run8Rows.map Grid.ofRows
private theorem box36653_9_gram147_run8_eq : (box36653_9_gram147_run0.bind (run row36653Orientation.signs 8 0xa054a06354625062605265a064a0a680a4506520541042104286408680a560a4)) = box36653_9_gram147_run8 := by decide +kernel

private def box36653_9_gram147_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram147_run8.bind (run row36653Orientation.signs 8 0xa054a06354625062605265a064a0a680))).map Grid.toRows)
private def box36653_9_gram147_run16 : Option (Grid 11) := box36653_9_gram147_run16Rows.map Grid.ofRows
private theorem box36653_9_gram147_run16_eq : (box36653_9_gram147_run8.bind (run row36653Orientation.signs 8 0xa054a06354625062605265a064a0a680)) = box36653_9_gram147_run16 := by decide +kernel

private theorem box36653_9_gram147_run : box36653_9_gram145_right.bind (run row36653Orientation.signs 24 0xa054a06354625062605265a064a0a680a4506520541042104286408680a560a4a054a06364a260524251405121505410) = box36653_9_gram147_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0xa054a06354625062605265a064a0a680a4506520541042104286408680a560a4a054a06364a260524251405121505410 box36653_9_gram147_run0_eq (run_from_eq row36653Orientation.signs 8 8 0xa054a06354625062605265a064a0a680a4506520541042104286408680a560a4 box36653_9_gram147_run8_eq (box36653_9_gram147_run16_eq))

def box36653_9_gram147 : Tree 11 := .close 24 0xa054a06354625062605265a064a0a680a4506520541042104286408680a560a4a054a06364a260524251405121505410
private theorem box36653_9_gram147_checked : box36653_9_gram147.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram145_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram147_run (by decide +kernel)

def box36653_9_gram145 : Tree 11 := .split 13 0x53a842864086a36064a8a680a052a685a2856052821065a881a5 0 5 (123071375937892) box36653_9_gram146 box36653_9_gram147
private theorem box36653_9_gram145_checked : box36653_9_gram145.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram144_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram145_run box36653_9_gram145_left_eq box36653_9_gram145_right_eq box36653_9_gram146_checked box36653_9_gram147_checked

private def box36653_9_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram144_right.bind (run row36653Orientation.signs 1 0xa285))).map Grid.toRows)
private def box36653_9_gram148_run0 : Option (Grid 11) := box36653_9_gram148_run0Rows.map Grid.ofRows
private theorem box36653_9_gram148_run0_eq : (box36653_9_gram144_right.bind (run row36653Orientation.signs 1 0xa285)) = box36653_9_gram148_run0 := by decide +kernel

private theorem box36653_9_gram148_run : box36653_9_gram144_right.bind (run row36653Orientation.signs 1 0xa285) = box36653_9_gram148_run0 :=
  box36653_9_gram148_run0_eq

private def box36653_9_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram148_run0 0 0 0 5 (123071375937892) false).map Grid.toRows)
private def box36653_9_gram148_left : Option (Grid 11) := box36653_9_gram148_leftRows.map Grid.ofRows
private theorem box36653_9_gram148_left_eq : splitChild? row36653Orientation.signs box36653_9_gram148_run0 0 0 0 5 (123071375937892) false = box36653_9_gram148_left := by decide +kernel

private def box36653_9_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram148_run0 0 0 0 5 (123071375937892) true).map Grid.toRows)
private def box36653_9_gram148_right : Option (Grid 11) := box36653_9_gram148_rightRows.map Grid.ofRows
private theorem box36653_9_gram148_right_eq : splitChild? row36653Orientation.signs box36653_9_gram148_run0 0 0 0 5 (123071375937892) true = box36653_9_gram148_right := by decide +kernel

private def box36653_9_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram148_left.bind (run row36653Orientation.signs 8 0x5310312082103210a052318081502150))).map Grid.toRows)
private def box36653_9_gram149_run0 : Option (Grid 11) := box36653_9_gram149_run0Rows.map Grid.ofRows
private theorem box36653_9_gram149_run0_eq : (box36653_9_gram148_left.bind (run row36653Orientation.signs 8 0x5310312082103210a052318081502150)) = box36653_9_gram149_run0 := by decide +kernel

private theorem box36653_9_gram149_run : box36653_9_gram148_left.bind (run row36653Orientation.signs 8 0x5310312082103210a052318081502150) = box36653_9_gram149_run0 :=
  box36653_9_gram149_run0_eq

private def box36653_9_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram149_run0 0 0 5 8 (-123071375937893) false).map Grid.toRows)
private def box36653_9_gram149_left : Option (Grid 11) := box36653_9_gram149_leftRows.map Grid.ofRows
private theorem box36653_9_gram149_left_eq : splitChild? row36653Orientation.signs box36653_9_gram149_run0 0 0 5 8 (-123071375937893) false = box36653_9_gram149_left := by decide +kernel

private def box36653_9_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram149_run0 0 0 5 8 (-123071375937893) true).map Grid.toRows)
private def box36653_9_gram149_right : Option (Grid 11) := box36653_9_gram149_rightRows.map Grid.ofRows
private theorem box36653_9_gram149_right_eq : splitChild? row36653Orientation.signs box36653_9_gram149_run0 0 0 5 8 (-123071375937893) true = box36653_9_gram149_right := by decide +kernel

private def box36653_9_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram149_left.bind (run row36653Orientation.signs 8 0x20655063605353606350653053a8a36560526532a68065a853a8a386a685a08565828250))).map Grid.toRows)
private def box36653_9_gram150_run0 : Option (Grid 11) := box36653_9_gram150_run0Rows.map Grid.ofRows
private theorem box36653_9_gram150_run0_eq : (box36653_9_gram149_left.bind (run row36653Orientation.signs 8 0x20655063605353606350653053a8a36560526532a68065a853a8a386a685a08565828250)) = box36653_9_gram150_run0 := by decide +kernel

private def box36653_9_gram150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram150_run0.bind (run row36653Orientation.signs 8 0x20655063605353606350653053a8a36560526532))).map Grid.toRows)
private def box36653_9_gram150_run8 : Option (Grid 11) := box36653_9_gram150_run8Rows.map Grid.ofRows
private theorem box36653_9_gram150_run8_eq : (box36653_9_gram150_run0.bind (run row36653Orientation.signs 8 0x20655063605353606350653053a8a36560526532)) = box36653_9_gram150_run8 := by decide +kernel

private def box36653_9_gram150_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram150_run8.bind (run row36653Orientation.signs 2 0x20655063))).map Grid.toRows)
private def box36653_9_gram150_run16 : Option (Grid 11) := box36653_9_gram150_run16Rows.map Grid.ofRows
private theorem box36653_9_gram150_run16_eq : (box36653_9_gram150_run8.bind (run row36653Orientation.signs 2 0x20655063)) = box36653_9_gram150_run16 := by decide +kernel

private theorem box36653_9_gram150_run : box36653_9_gram149_left.bind (run row36653Orientation.signs 18 0x20655063605353606350653053a8a36560526532a68065a853a8a386a685a08565828250) = box36653_9_gram150_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x20655063605353606350653053a8a36560526532a68065a853a8a386a685a08565828250 box36653_9_gram150_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x20655063605353606350653053a8a36560526532 box36653_9_gram150_run8_eq (box36653_9_gram150_run16_eq))

def box36653_9_gram150 : Tree 11 := .close 18 0x20655063605353606350653053a8a36560526532a68065a853a8a386a685a08565828250
private theorem box36653_9_gram150_checked : box36653_9_gram150.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram149_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram150_run (by decide +kernel)

private def box36653_9_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram149_right.bind (run row36653Orientation.signs 8 0x5041542121304210321054a642864086a685316561a4805360536532603264a14031325031506120531053a8a685a365a1653165618460536532a1806120321064a853a8a386a685a08560856582318082508150))).map Grid.toRows)
private def box36653_9_gram151_run0 : Option (Grid 11) := box36653_9_gram151_run0Rows.map Grid.ofRows
private theorem box36653_9_gram151_run0_eq : (box36653_9_gram149_right.bind (run row36653Orientation.signs 8 0x5041542121304210321054a642864086a685316561a4805360536532603264a14031325031506120531053a8a685a365a1653165618460536532a1806120321064a853a8a386a685a08560856582318082508150)) = box36653_9_gram151_run0 := by decide +kernel

private def box36653_9_gram151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram151_run0.bind (run row36653Orientation.signs 8 0x5041542121304210321054a642864086a685316561a4805360536532603264a14031325031506120531053a8a685a365a1653165618460536532a1806120321064a853a8))).map Grid.toRows)
private def box36653_9_gram151_run8 : Option (Grid 11) := box36653_9_gram151_run8Rows.map Grid.ofRows
private theorem box36653_9_gram151_run8_eq : (box36653_9_gram151_run0.bind (run row36653Orientation.signs 8 0x5041542121304210321054a642864086a685316561a4805360536532603264a14031325031506120531053a8a685a365a1653165618460536532a1806120321064a853a8)) = box36653_9_gram151_run8 := by decide +kernel

private def box36653_9_gram151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram151_run8.bind (run row36653Orientation.signs 8 0x5041542121304210321054a642864086a685316561a4805360536532603264a14031325031506120531053a8a685a365a1653165))).map Grid.toRows)
private def box36653_9_gram151_run16 : Option (Grid 11) := box36653_9_gram151_run16Rows.map Grid.ofRows
private theorem box36653_9_gram151_run16_eq : (box36653_9_gram151_run8.bind (run row36653Orientation.signs 8 0x5041542121304210321054a642864086a685316561a4805360536532603264a14031325031506120531053a8a685a365a1653165)) = box36653_9_gram151_run16 := by decide +kernel

private def box36653_9_gram151_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram151_run16.bind (run row36653Orientation.signs 8 0x5041542121304210321054a642864086a685316561a4805360536532603264a140313250))).map Grid.toRows)
private def box36653_9_gram151_run24 : Option (Grid 11) := box36653_9_gram151_run24Rows.map Grid.ofRows
private theorem box36653_9_gram151_run24_eq : (box36653_9_gram151_run16.bind (run row36653Orientation.signs 8 0x5041542121304210321054a642864086a685316561a4805360536532603264a140313250)) = box36653_9_gram151_run24 := by decide +kernel

private def box36653_9_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram151_run24.bind (run row36653Orientation.signs 8 0x5041542121304210321054a642864086a6853165))).map Grid.toRows)
private def box36653_9_gram151_run32 : Option (Grid 11) := box36653_9_gram151_run32Rows.map Grid.ofRows
private theorem box36653_9_gram151_run32_eq : (box36653_9_gram151_run24.bind (run row36653Orientation.signs 8 0x5041542121304210321054a642864086a6853165)) = box36653_9_gram151_run32 := by decide +kernel

private def box36653_9_gram151_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram151_run32.bind (run row36653Orientation.signs 2 0x50415421))).map Grid.toRows)
private def box36653_9_gram151_run40 : Option (Grid 11) := box36653_9_gram151_run40Rows.map Grid.ofRows
private theorem box36653_9_gram151_run40_eq : (box36653_9_gram151_run32.bind (run row36653Orientation.signs 2 0x50415421)) = box36653_9_gram151_run40 := by decide +kernel

private theorem box36653_9_gram151_run : box36653_9_gram149_right.bind (run row36653Orientation.signs 42 0x5041542121304210321054a642864086a685316561a4805360536532603264a14031325031506120531053a8a685a365a1653165618460536532a1806120321064a853a8a386a685a08560856582318082508150) = box36653_9_gram151_run40 :=
  run_from_eq row36653Orientation.signs 8 34 0x5041542121304210321054a642864086a685316561a4805360536532603264a14031325031506120531053a8a685a365a1653165618460536532a1806120321064a853a8a386a685a08560856582318082508150 box36653_9_gram151_run0_eq (run_from_eq row36653Orientation.signs 8 26 0x5041542121304210321054a642864086a685316561a4805360536532603264a14031325031506120531053a8a685a365a1653165618460536532a1806120321064a853a8 box36653_9_gram151_run8_eq (run_from_eq row36653Orientation.signs 8 18 0x5041542121304210321054a642864086a685316561a4805360536532603264a14031325031506120531053a8a685a365a1653165 box36653_9_gram151_run16_eq (run_from_eq row36653Orientation.signs 8 10 0x5041542121304210321054a642864086a685316561a4805360536532603264a140313250 box36653_9_gram151_run24_eq (run_from_eq row36653Orientation.signs 8 2 0x5041542121304210321054a642864086a6853165 box36653_9_gram151_run32_eq (box36653_9_gram151_run40_eq)))))

def box36653_9_gram151 : Tree 11 := .close 42 0x5041542121304210321054a642864086a685316561a4805360536532603264a14031325031506120531053a8a685a365a1653165618460536532a1806120321064a853a8a386a685a08560856582318082508150
private theorem box36653_9_gram151_checked : box36653_9_gram151.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram149_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram151_run (by decide +kernel)

def box36653_9_gram149 : Tree 11 := .split 8 0x5310312082103210a052318081502150 5 8 (-123071375937893) box36653_9_gram150 box36653_9_gram151
private theorem box36653_9_gram149_checked : box36653_9_gram149.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram148_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram149_run box36653_9_gram149_left_eq box36653_9_gram149_right_eq box36653_9_gram150_checked box36653_9_gram151_checked

private def box36653_9_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram148_right.bind (run row36653Orientation.signs 6 0x531082104051318081502150))).map Grid.toRows)
private def box36653_9_gram152_run0 : Option (Grid 11) := box36653_9_gram152_run0Rows.map Grid.ofRows
private theorem box36653_9_gram152_run0_eq : (box36653_9_gram148_right.bind (run row36653Orientation.signs 6 0x531082104051318081502150)) = box36653_9_gram152_run0 := by decide +kernel

private theorem box36653_9_gram152_run : box36653_9_gram148_right.bind (run row36653Orientation.signs 6 0x531082104051318081502150) = box36653_9_gram152_run0 :=
  box36653_9_gram152_run0_eq

private def box36653_9_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram152_run0 0 0 5 8 (-123071375937893) false).map Grid.toRows)
private def box36653_9_gram152_left : Option (Grid 11) := box36653_9_gram152_leftRows.map Grid.ofRows
private theorem box36653_9_gram152_left_eq : splitChild? row36653Orientation.signs box36653_9_gram152_run0 0 0 5 8 (-123071375937893) false = box36653_9_gram152_left := by decide +kernel

private def box36653_9_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram152_run0 0 0 5 8 (-123071375937893) true).map Grid.toRows)
private def box36653_9_gram152_right : Option (Grid 11) := box36653_9_gram152_rightRows.map Grid.ofRows
private theorem box36653_9_gram152_right_eq : splitChild? row36653Orientation.signs box36653_9_gram152_run0 0 0 5 8 (-123071375937893) true = box36653_9_gram152_right := by decide +kernel

private def box36653_9_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram152_left.bind (run row36653Orientation.signs 8 0x5430541053a850a840a843a6408680a5a06560a4a06364a0a6806580a360a685a0856085a365a065a052605265a853a8a386a68565828250))).map Grid.toRows)
private def box36653_9_gram153_run0 : Option (Grid 11) := box36653_9_gram153_run0Rows.map Grid.ofRows
private theorem box36653_9_gram153_run0_eq : (box36653_9_gram152_left.bind (run row36653Orientation.signs 8 0x5430541053a850a840a843a6408680a5a06560a4a06364a0a6806580a360a685a0856085a365a065a052605265a853a8a386a68565828250)) = box36653_9_gram153_run0 := by decide +kernel

private def box36653_9_gram153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram153_run0.bind (run row36653Orientation.signs 8 0x5430541053a850a840a843a6408680a5a06560a4a06364a0a6806580a360a685a0856085a365a065))).map Grid.toRows)
private def box36653_9_gram153_run8 : Option (Grid 11) := box36653_9_gram153_run8Rows.map Grid.ofRows
private theorem box36653_9_gram153_run8_eq : (box36653_9_gram153_run0.bind (run row36653Orientation.signs 8 0x5430541053a850a840a843a6408680a5a06560a4a06364a0a6806580a360a685a0856085a365a065)) = box36653_9_gram153_run8 := by decide +kernel

private def box36653_9_gram153_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram153_run8.bind (run row36653Orientation.signs 8 0x5430541053a850a840a843a6408680a5a06560a4a06364a0))).map Grid.toRows)
private def box36653_9_gram153_run16 : Option (Grid 11) := box36653_9_gram153_run16Rows.map Grid.ofRows
private theorem box36653_9_gram153_run16_eq : (box36653_9_gram153_run8.bind (run row36653Orientation.signs 8 0x5430541053a850a840a843a6408680a5a06560a4a06364a0)) = box36653_9_gram153_run16 := by decide +kernel

private def box36653_9_gram153_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram153_run16.bind (run row36653Orientation.signs 4 0x5430541053a850a8))).map Grid.toRows)
private def box36653_9_gram153_run24 : Option (Grid 11) := box36653_9_gram153_run24Rows.map Grid.ofRows
private theorem box36653_9_gram153_run24_eq : (box36653_9_gram153_run16.bind (run row36653Orientation.signs 4 0x5430541053a850a8)) = box36653_9_gram153_run24 := by decide +kernel

private theorem box36653_9_gram153_run : box36653_9_gram152_left.bind (run row36653Orientation.signs 28 0x5430541053a850a840a843a6408680a5a06560a4a06364a0a6806580a360a685a0856085a365a065a052605265a853a8a386a68565828250) = box36653_9_gram153_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x5430541053a850a840a843a6408680a5a06560a4a06364a0a6806580a360a685a0856085a365a065a052605265a853a8a386a68565828250 box36653_9_gram153_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x5430541053a850a840a843a6408680a5a06560a4a06364a0a6806580a360a685a0856085a365a065 box36653_9_gram153_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x5430541053a850a840a843a6408680a5a06560a4a06364a0 box36653_9_gram153_run16_eq (box36653_9_gram153_run24_eq)))

def box36653_9_gram153 : Tree 11 := .close 28 0x5430541053a850a840a843a6408680a5a06560a4a06364a0a6806580a360a685a0856085a365a065a052605265a853a8a386a68565828250
private theorem box36653_9_gram153_checked : box36653_9_gram153.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram152_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram153_run (by decide +kernel)

private def box36653_9_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram152_right.bind (run row36653Orientation.signs 8 0x4062604264a142a16051405154a642a640a64286a685a165618464536532325053a8a685a365a152a05265326132603261205310321053a8a386a685a28560856582318082508150))).map Grid.toRows)
private def box36653_9_gram154_run0 : Option (Grid 11) := box36653_9_gram154_run0Rows.map Grid.ofRows
private theorem box36653_9_gram154_run0_eq : (box36653_9_gram152_right.bind (run row36653Orientation.signs 8 0x4062604264a142a16051405154a642a640a64286a685a165618464536532325053a8a685a365a152a05265326132603261205310321053a8a386a685a28560856582318082508150)) = box36653_9_gram154_run0 := by decide +kernel

private def box36653_9_gram154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram154_run0.bind (run row36653Orientation.signs 8 0x4062604264a142a16051405154a642a640a64286a685a165618464536532325053a8a685a365a152a05265326132603261205310321053a8))).map Grid.toRows)
private def box36653_9_gram154_run8 : Option (Grid 11) := box36653_9_gram154_run8Rows.map Grid.ofRows
private theorem box36653_9_gram154_run8_eq : (box36653_9_gram154_run0.bind (run row36653Orientation.signs 8 0x4062604264a142a16051405154a642a640a64286a685a165618464536532325053a8a685a365a152a05265326132603261205310321053a8)) = box36653_9_gram154_run8 := by decide +kernel

private def box36653_9_gram154_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram154_run8.bind (run row36653Orientation.signs 8 0x4062604264a142a16051405154a642a640a64286a685a165618464536532325053a8a685a365a152))).map Grid.toRows)
private def box36653_9_gram154_run16 : Option (Grid 11) := box36653_9_gram154_run16Rows.map Grid.ofRows
private theorem box36653_9_gram154_run16_eq : (box36653_9_gram154_run8.bind (run row36653Orientation.signs 8 0x4062604264a142a16051405154a642a640a64286a685a165618464536532325053a8a685a365a152)) = box36653_9_gram154_run16 := by decide +kernel

private def box36653_9_gram154_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram154_run16.bind (run row36653Orientation.signs 8 0x4062604264a142a16051405154a642a640a64286a685a165))).map Grid.toRows)
private def box36653_9_gram154_run24 : Option (Grid 11) := box36653_9_gram154_run24Rows.map Grid.ofRows
private theorem box36653_9_gram154_run24_eq : (box36653_9_gram154_run16.bind (run row36653Orientation.signs 8 0x4062604264a142a16051405154a642a640a64286a685a165)) = box36653_9_gram154_run24 := by decide +kernel

private def box36653_9_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram154_run24.bind (run row36653Orientation.signs 4 0x4062604264a142a1))).map Grid.toRows)
private def box36653_9_gram154_run32 : Option (Grid 11) := box36653_9_gram154_run32Rows.map Grid.ofRows
private theorem box36653_9_gram154_run32_eq : (box36653_9_gram154_run24.bind (run row36653Orientation.signs 4 0x4062604264a142a1)) = box36653_9_gram154_run32 := by decide +kernel

private theorem box36653_9_gram154_run : box36653_9_gram152_right.bind (run row36653Orientation.signs 36 0x4062604264a142a16051405154a642a640a64286a685a165618464536532325053a8a685a365a152a05265326132603261205310321053a8a386a685a28560856582318082508150) = box36653_9_gram154_run32 :=
  run_from_eq row36653Orientation.signs 8 28 0x4062604264a142a16051405154a642a640a64286a685a165618464536532325053a8a685a365a152a05265326132603261205310321053a8a386a685a28560856582318082508150 box36653_9_gram154_run0_eq (run_from_eq row36653Orientation.signs 8 20 0x4062604264a142a16051405154a642a640a64286a685a165618464536532325053a8a685a365a152a05265326132603261205310321053a8 box36653_9_gram154_run8_eq (run_from_eq row36653Orientation.signs 8 12 0x4062604264a142a16051405154a642a640a64286a685a165618464536532325053a8a685a365a152 box36653_9_gram154_run16_eq (run_from_eq row36653Orientation.signs 8 4 0x4062604264a142a16051405154a642a640a64286a685a165 box36653_9_gram154_run24_eq (box36653_9_gram154_run32_eq))))

def box36653_9_gram154 : Tree 11 := .close 36 0x4062604264a142a16051405154a642a640a64286a685a165618464536532325053a8a685a365a152a05265326132603261205310321053a8a386a685a28560856582318082508150
private theorem box36653_9_gram154_checked : box36653_9_gram154.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram152_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram154_run (by decide +kernel)

def box36653_9_gram152 : Tree 11 := .split 6 0x531082104051318081502150 5 8 (-123071375937893) box36653_9_gram153 box36653_9_gram154
private theorem box36653_9_gram152_checked : box36653_9_gram152.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram148_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram152_run box36653_9_gram152_left_eq box36653_9_gram152_right_eq box36653_9_gram153_checked box36653_9_gram154_checked

def box36653_9_gram148 : Tree 11 := .split 1 0xa285 0 5 (123071375937892) box36653_9_gram149 box36653_9_gram152
private theorem box36653_9_gram148_checked : box36653_9_gram148.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram144_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram148_run box36653_9_gram148_left_eq box36653_9_gram148_right_eq box36653_9_gram149_checked box36653_9_gram152_checked

def box36653_9_gram144 : Tree 11 := .split 3 0x5310a0833180 5 8 (-148219712155364) box36653_9_gram145 box36653_9_gram148
private theorem box36653_9_gram144_checked : box36653_9_gram144.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram143_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram144_run box36653_9_gram144_left_eq box36653_9_gram144_right_eq box36653_9_gram145_checked box36653_9_gram148_checked

private def box36653_9_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram143_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_9_gram155_run0 : Option (Grid 11) := box36653_9_gram155_run0Rows.map Grid.ofRows
private theorem box36653_9_gram155_run0_eq : (box36653_9_gram143_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_9_gram155_run0 := by decide +kernel

private theorem box36653_9_gram155_run : box36653_9_gram143_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_9_gram155_run0 :=
  box36653_9_gram155_run0_eq

private def box36653_9_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram155_run0 0 0 5 8 (-148219712155364) false).map Grid.toRows)
private def box36653_9_gram155_left : Option (Grid 11) := box36653_9_gram155_leftRows.map Grid.ofRows
private theorem box36653_9_gram155_left_eq : splitChild? row36653Orientation.signs box36653_9_gram155_run0 0 0 5 8 (-148219712155364) false = box36653_9_gram155_left := by decide +kernel

private def box36653_9_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram155_run0 0 0 5 8 (-148219712155364) true).map Grid.toRows)
private def box36653_9_gram155_right : Option (Grid 11) := box36653_9_gram155_rightRows.map Grid.ofRows
private theorem box36653_9_gram155_right_eq : splitChild? row36653Orientation.signs box36653_9_gram155_run0 0 0 5 8 (-148219712155364) true = box36653_9_gram155_right := by decide +kernel

private def box36653_9_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram155_left.bind (run row36653Orientation.signs 7 0xa052a685a285605265a854a882a5))).map Grid.toRows)
private def box36653_9_gram156_run0 : Option (Grid 11) := box36653_9_gram156_run0Rows.map Grid.ofRows
private theorem box36653_9_gram156_run0_eq : (box36653_9_gram155_left.bind (run row36653Orientation.signs 7 0xa052a685a285605265a854a882a5)) = box36653_9_gram156_run0 := by decide +kernel

private theorem box36653_9_gram156_run : box36653_9_gram155_left.bind (run row36653Orientation.signs 7 0xa052a685a285605265a854a882a5) = box36653_9_gram156_run0 :=
  box36653_9_gram156_run0_eq

private def box36653_9_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram156_run0 0 0 0 5 (123071375937892) false).map Grid.toRows)
private def box36653_9_gram156_left : Option (Grid 11) := box36653_9_gram156_leftRows.map Grid.ofRows
private theorem box36653_9_gram156_left_eq : splitChild? row36653Orientation.signs box36653_9_gram156_run0 0 0 0 5 (123071375937892) false = box36653_9_gram156_left := by decide +kernel

private def box36653_9_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram156_run0 0 0 0 5 (123071375937892) true).map Grid.toRows)
private def box36653_9_gram156_right : Option (Grid 11) := box36653_9_gram156_rightRows.map Grid.ofRows
private theorem box36653_9_gram156_right_eq : splitChild? row36653Orientation.signs box36653_9_gram156_run0 0 0 0 5 (123071375937892) true = box36653_9_gram156_right := by decide +kernel

private def box36653_9_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram156_left.bind (run row36653Orientation.signs 6 0xa052a2858210405181502150))).map Grid.toRows)
private def box36653_9_gram157_run0 : Option (Grid 11) := box36653_9_gram157_run0Rows.map Grid.ofRows
private theorem box36653_9_gram157_run0_eq : (box36653_9_gram156_left.bind (run row36653Orientation.signs 6 0xa052a2858210405181502150)) = box36653_9_gram157_run0 := by decide +kernel

private theorem box36653_9_gram157_run : box36653_9_gram156_left.bind (run row36653Orientation.signs 6 0xa052a2858210405181502150) = box36653_9_gram157_run0 :=
  box36653_9_gram157_run0_eq

private def box36653_9_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram157_run0 0 0 0 8 (72774703502950) false).map Grid.toRows)
private def box36653_9_gram157_left : Option (Grid 11) := box36653_9_gram157_leftRows.map Grid.ofRows
private theorem box36653_9_gram157_left_eq : splitChild? row36653Orientation.signs box36653_9_gram157_run0 0 0 0 8 (72774703502950) false = box36653_9_gram157_left := by decide +kernel

private def box36653_9_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram157_run0 0 0 0 8 (72774703502950) true).map Grid.toRows)
private def box36653_9_gram157_right : Option (Grid 11) := box36653_9_gram157_rightRows.map Grid.ofRows
private theorem box36653_9_gram157_right_eq : splitChild? row36653Orientation.signs box36653_9_gram157_run0 0 0 0 8 (72774703502950) true = box36653_9_gram157_right := by decide +kernel

private def box36653_9_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram157_left.bind (run row36653Orientation.signs 8 0x80a5a054a083a3605410408664a0a680))).map Grid.toRows)
private def box36653_9_gram158_run0 : Option (Grid 11) := box36653_9_gram158_run0Rows.map Grid.ofRows
private theorem box36653_9_gram158_run0_eq : (box36653_9_gram157_left.bind (run row36653Orientation.signs 8 0x80a5a054a083a3605410408664a0a680)) = box36653_9_gram158_run0 := by decide +kernel

private theorem box36653_9_gram158_run : box36653_9_gram157_left.bind (run row36653Orientation.signs 8 0x80a5a054a083a3605410408664a0a680) = box36653_9_gram158_run0 :=
  box36653_9_gram158_run0_eq

def box36653_9_gram158 : Tree 11 := .close 8 0x80a5a054a083a3605410408664a0a680
private theorem box36653_9_gram158_checked : box36653_9_gram158.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram157_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram158_run (by decide +kernel)

private def box36653_9_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram157_right.bind (run row36653Orientation.signs 8 0xa45040a5a083a360a680a054a052a2858210))).map Grid.toRows)
private def box36653_9_gram159_run0 : Option (Grid 11) := box36653_9_gram159_run0Rows.map Grid.ofRows
private theorem box36653_9_gram159_run0_eq : (box36653_9_gram157_right.bind (run row36653Orientation.signs 8 0xa45040a5a083a360a680a054a052a2858210)) = box36653_9_gram159_run0 := by decide +kernel

private def box36653_9_gram159_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram159_run0.bind (run row36653Orientation.signs 1 0xa450))).map Grid.toRows)
private def box36653_9_gram159_run8 : Option (Grid 11) := box36653_9_gram159_run8Rows.map Grid.ofRows
private theorem box36653_9_gram159_run8_eq : (box36653_9_gram159_run0.bind (run row36653Orientation.signs 1 0xa450)) = box36653_9_gram159_run8 := by decide +kernel

private theorem box36653_9_gram159_run : box36653_9_gram157_right.bind (run row36653Orientation.signs 9 0xa45040a5a083a360a680a054a052a2858210) = box36653_9_gram159_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa45040a5a083a360a680a054a052a2858210 box36653_9_gram159_run0_eq (box36653_9_gram159_run8_eq)

def box36653_9_gram159 : Tree 11 := .close 9 0xa45040a5a083a360a680a054a052a2858210
private theorem box36653_9_gram159_checked : box36653_9_gram159.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram157_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram159_run (by decide +kernel)

def box36653_9_gram157 : Tree 11 := .split 6 0xa052a2858210405181502150 0 8 (72774703502950) box36653_9_gram158 box36653_9_gram159
private theorem box36653_9_gram157_checked : box36653_9_gram157.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram156_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram157_run box36653_9_gram157_left_eq box36653_9_gram157_right_eq box36653_9_gram158_checked box36653_9_gram159_checked

private def box36653_9_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram156_right.bind (run row36653Orientation.signs 8 0xa680a650a64065206084a054648054104086a08364a0a36040a6a083a052a360a685a285652082106052405181502150))).map Grid.toRows)
private def box36653_9_gram160_run0 : Option (Grid 11) := box36653_9_gram160_run0Rows.map Grid.ofRows
private theorem box36653_9_gram160_run0_eq : (box36653_9_gram156_right.bind (run row36653Orientation.signs 8 0xa680a650a64065206084a054648054104086a08364a0a36040a6a083a052a360a685a285652082106052405181502150)) = box36653_9_gram160_run0 := by decide +kernel

private def box36653_9_gram160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram160_run0.bind (run row36653Orientation.signs 8 0xa680a650a64065206084a054648054104086a08364a0a36040a6a083a052a360))).map Grid.toRows)
private def box36653_9_gram160_run8 : Option (Grid 11) := box36653_9_gram160_run8Rows.map Grid.ofRows
private theorem box36653_9_gram160_run8_eq : (box36653_9_gram160_run0.bind (run row36653Orientation.signs 8 0xa680a650a64065206084a054648054104086a08364a0a36040a6a083a052a360)) = box36653_9_gram160_run8 := by decide +kernel

private def box36653_9_gram160_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram160_run8.bind (run row36653Orientation.signs 8 0xa680a650a64065206084a05464805410))).map Grid.toRows)
private def box36653_9_gram160_run16 : Option (Grid 11) := box36653_9_gram160_run16Rows.map Grid.ofRows
private theorem box36653_9_gram160_run16_eq : (box36653_9_gram160_run8.bind (run row36653Orientation.signs 8 0xa680a650a64065206084a05464805410)) = box36653_9_gram160_run16 := by decide +kernel

private theorem box36653_9_gram160_run : box36653_9_gram156_right.bind (run row36653Orientation.signs 24 0xa680a650a64065206084a054648054104086a08364a0a36040a6a083a052a360a685a285652082106052405181502150) = box36653_9_gram160_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0xa680a650a64065206084a054648054104086a08364a0a36040a6a083a052a360a685a285652082106052405181502150 box36653_9_gram160_run0_eq (run_from_eq row36653Orientation.signs 8 8 0xa680a650a64065206084a054648054104086a08364a0a36040a6a083a052a360 box36653_9_gram160_run8_eq (box36653_9_gram160_run16_eq))

def box36653_9_gram160 : Tree 11 := .close 24 0xa680a650a64065206084a054648054104086a08364a0a36040a6a083a052a360a685a285652082106052405181502150
private theorem box36653_9_gram160_checked : box36653_9_gram160.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram156_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram160_run (by decide +kernel)

def box36653_9_gram156 : Tree 11 := .split 7 0xa052a685a285605265a854a882a5 0 5 (123071375937892) box36653_9_gram157 box36653_9_gram160
private theorem box36653_9_gram156_checked : box36653_9_gram156.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram155_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram156_run box36653_9_gram156_left_eq box36653_9_gram156_right_eq box36653_9_gram157_checked box36653_9_gram160_checked

private theorem box36653_9_gram161_run : box36653_9_gram155_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram155_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram155_right

private def box36653_9_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram155_right 0 0 0 5 (123071375937892) false).map Grid.toRows)
private def box36653_9_gram161_left : Option (Grid 11) := box36653_9_gram161_leftRows.map Grid.ofRows
private theorem box36653_9_gram161_left_eq : splitChild? row36653Orientation.signs box36653_9_gram155_right 0 0 0 5 (123071375937892) false = box36653_9_gram161_left := by decide +kernel

private def box36653_9_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram155_right 0 0 0 5 (123071375937892) true).map Grid.toRows)
private def box36653_9_gram161_right : Option (Grid 11) := box36653_9_gram161_rightRows.map Grid.ofRows
private theorem box36653_9_gram161_right_eq : splitChild? row36653Orientation.signs box36653_9_gram155_right 0 0 0 5 (123071375937892) true = box36653_9_gram161_right := by decide +kernel

private def box36653_9_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram161_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_9_gram162_run0 : Option (Grid 11) := box36653_9_gram162_run0Rows.map Grid.ofRows
private theorem box36653_9_gram162_run0_eq : (box36653_9_gram161_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_9_gram162_run0 := by decide +kernel

private theorem box36653_9_gram162_run : box36653_9_gram161_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_9_gram162_run0 :=
  box36653_9_gram162_run0_eq

private def box36653_9_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram162_run0 0 0 0 8 (72774703502950) false).map Grid.toRows)
private def box36653_9_gram162_left : Option (Grid 11) := box36653_9_gram162_leftRows.map Grid.ofRows
private theorem box36653_9_gram162_left_eq : splitChild? row36653Orientation.signs box36653_9_gram162_run0 0 0 0 8 (72774703502950) false = box36653_9_gram162_left := by decide +kernel

private def box36653_9_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram162_run0 0 0 0 8 (72774703502950) true).map Grid.toRows)
private def box36653_9_gram162_right : Option (Grid 11) := box36653_9_gram162_rightRows.map Grid.ofRows
private theorem box36653_9_gram162_right_eq : splitChild? row36653Orientation.signs box36653_9_gram162_run0 0 0 0 8 (72774703502950) true = box36653_9_gram162_right := by decide +kernel

private def box36653_9_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram162_left.bind (run row36653Orientation.signs 4 0x5310a08331808150))).map Grid.toRows)
private def box36653_9_gram163_run0 : Option (Grid 11) := box36653_9_gram163_run0Rows.map Grid.ofRows
private theorem box36653_9_gram163_run0_eq : (box36653_9_gram162_left.bind (run row36653Orientation.signs 4 0x5310a08331808150)) = box36653_9_gram163_run0 := by decide +kernel

private theorem box36653_9_gram163_run : box36653_9_gram162_left.bind (run row36653Orientation.signs 4 0x5310a08331808150) = box36653_9_gram163_run0 :=
  box36653_9_gram163_run0_eq

private def box36653_9_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram163_run0 0 0 5 8 (-123071375937893) false).map Grid.toRows)
private def box36653_9_gram163_left : Option (Grid 11) := box36653_9_gram163_leftRows.map Grid.ofRows
private theorem box36653_9_gram163_left_eq : splitChild? row36653Orientation.signs box36653_9_gram163_run0 0 0 5 8 (-123071375937893) false = box36653_9_gram163_left := by decide +kernel

private def box36653_9_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram163_run0 0 0 5 8 (-123071375937893) true).map Grid.toRows)
private def box36653_9_gram163_right : Option (Grid 11) := box36653_9_gram163_rightRows.map Grid.ofRows
private theorem box36653_9_gram163_right_eq : splitChild? row36653Orientation.signs box36653_9_gram163_run0 0 0 5 8 (-123071375937893) true = box36653_9_gram163_right := by decide +kernel

private def box36653_9_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram163_left.bind (run row36653Orientation.signs 8 0xa380a360a35050a880a5a685a0856582a052605253805310821065a8a28531808150))).map Grid.toRows)
private def box36653_9_gram164_run0 : Option (Grid 11) := box36653_9_gram164_run0Rows.map Grid.ofRows
private theorem box36653_9_gram164_run0_eq : (box36653_9_gram163_left.bind (run row36653Orientation.signs 8 0xa380a360a35050a880a5a685a0856582a052605253805310821065a8a28531808150)) = box36653_9_gram164_run0 := by decide +kernel

private def box36653_9_gram164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram164_run0.bind (run row36653Orientation.signs 8 0xa380a360a35050a880a5a685a0856582a052))).map Grid.toRows)
private def box36653_9_gram164_run8 : Option (Grid 11) := box36653_9_gram164_run8Rows.map Grid.ofRows
private theorem box36653_9_gram164_run8_eq : (box36653_9_gram164_run0.bind (run row36653Orientation.signs 8 0xa380a360a35050a880a5a685a0856582a052)) = box36653_9_gram164_run8 := by decide +kernel

private def box36653_9_gram164_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram164_run8.bind (run row36653Orientation.signs 1 0xa380))).map Grid.toRows)
private def box36653_9_gram164_run16 : Option (Grid 11) := box36653_9_gram164_run16Rows.map Grid.ofRows
private theorem box36653_9_gram164_run16_eq : (box36653_9_gram164_run8.bind (run row36653Orientation.signs 1 0xa380)) = box36653_9_gram164_run16 := by decide +kernel

private theorem box36653_9_gram164_run : box36653_9_gram163_left.bind (run row36653Orientation.signs 17 0xa380a360a35050a880a5a685a0856582a052605253805310821065a8a28531808150) = box36653_9_gram164_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0xa380a360a35050a880a5a685a0856582a052605253805310821065a8a28531808150 box36653_9_gram164_run0_eq (run_from_eq row36653Orientation.signs 8 1 0xa380a360a35050a880a5a685a0856582a052 box36653_9_gram164_run8_eq (box36653_9_gram164_run16_eq))

def box36653_9_gram164 : Tree 11 := .close 17 0xa380a360a35050a880a5a685a0856582a052605253805310821065a8a28531808150
private theorem box36653_9_gram164_checked : box36653_9_gram164.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram163_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram164_run (by decide +kernel)

private def box36653_9_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram163_right.bind (run row36653Orientation.signs 8 0xa085a083a362a0523250321053a8a386a685a28565825380318082508150))).map Grid.toRows)
private def box36653_9_gram165_run0 : Option (Grid 11) := box36653_9_gram165_run0Rows.map Grid.ofRows
private theorem box36653_9_gram165_run0_eq : (box36653_9_gram163_right.bind (run row36653Orientation.signs 8 0xa085a083a362a0523250321053a8a386a685a28565825380318082508150)) = box36653_9_gram165_run0 := by decide +kernel

private def box36653_9_gram165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram165_run0.bind (run row36653Orientation.signs 7 0xa085a083a362a0523250321053a8))).map Grid.toRows)
private def box36653_9_gram165_run8 : Option (Grid 11) := box36653_9_gram165_run8Rows.map Grid.ofRows
private theorem box36653_9_gram165_run8_eq : (box36653_9_gram165_run0.bind (run row36653Orientation.signs 7 0xa085a083a362a0523250321053a8)) = box36653_9_gram165_run8 := by decide +kernel

private theorem box36653_9_gram165_run : box36653_9_gram163_right.bind (run row36653Orientation.signs 15 0xa085a083a362a0523250321053a8a386a685a28565825380318082508150) = box36653_9_gram165_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa085a083a362a0523250321053a8a386a685a28565825380318082508150 box36653_9_gram165_run0_eq (box36653_9_gram165_run8_eq)

def box36653_9_gram165 : Tree 11 := .close 15 0xa085a083a362a0523250321053a8a386a685a28565825380318082508150
private theorem box36653_9_gram165_checked : box36653_9_gram165.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram163_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram165_run (by decide +kernel)

def box36653_9_gram163 : Tree 11 := .split 4 0x5310a08331808150 5 8 (-123071375937893) box36653_9_gram164 box36653_9_gram165
private theorem box36653_9_gram163_checked : box36653_9_gram163.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram162_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram163_run box36653_9_gram163_left_eq box36653_9_gram163_right_eq box36653_9_gram164_checked box36653_9_gram165_checked

private def box36653_9_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram162_right.bind (run row36653Orientation.signs 2 0x82108150))).map Grid.toRows)
private def box36653_9_gram166_run0 : Option (Grid 11) := box36653_9_gram166_run0Rows.map Grid.ofRows
private theorem box36653_9_gram166_run0_eq : (box36653_9_gram162_right.bind (run row36653Orientation.signs 2 0x82108150)) = box36653_9_gram166_run0 := by decide +kernel

private theorem box36653_9_gram166_run : box36653_9_gram162_right.bind (run row36653Orientation.signs 2 0x82108150) = box36653_9_gram166_run0 :=
  box36653_9_gram166_run0_eq

private def box36653_9_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram166_run0 0 0 5 8 (-123071375937893) false).map Grid.toRows)
private def box36653_9_gram166_left : Option (Grid 11) := box36653_9_gram166_leftRows.map Grid.ofRows
private theorem box36653_9_gram166_left_eq : splitChild? row36653Orientation.signs box36653_9_gram166_run0 0 0 5 8 (-123071375937893) false = box36653_9_gram166_left := by decide +kernel

private def box36653_9_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram166_run0 0 0 5 8 (-123071375937893) true).map Grid.toRows)
private def box36653_9_gram166_right : Option (Grid 11) := box36653_9_gram166_rightRows.map Grid.ofRows
private theorem box36653_9_gram166_right_eq : splitChild? row36653Orientation.signs box36653_9_gram166_run0 0 0 5 8 (-123071375937893) true = box36653_9_gram166_right := by decide +kernel

private def box36653_9_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram166_left.bind (run row36653Orientation.signs 8 0x80a5a083a321a18031808150215050a8a085a083a386a685a2856582a052821065a8a2858150))).map Grid.toRows)
private def box36653_9_gram167_run0 : Option (Grid 11) := box36653_9_gram167_run0Rows.map Grid.ofRows
private theorem box36653_9_gram167_run0_eq : (box36653_9_gram166_left.bind (run row36653Orientation.signs 8 0x80a5a083a321a18031808150215050a8a085a083a386a685a2856582a052821065a8a2858150)) = box36653_9_gram167_run0 := by decide +kernel

private def box36653_9_gram167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram167_run0.bind (run row36653Orientation.signs 8 0x80a5a083a321a18031808150215050a8a085a083a386))).map Grid.toRows)
private def box36653_9_gram167_run8 : Option (Grid 11) := box36653_9_gram167_run8Rows.map Grid.ofRows
private theorem box36653_9_gram167_run8_eq : (box36653_9_gram167_run0.bind (run row36653Orientation.signs 8 0x80a5a083a321a18031808150215050a8a085a083a386)) = box36653_9_gram167_run8 := by decide +kernel

private def box36653_9_gram167_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram167_run8.bind (run row36653Orientation.signs 3 0x80a5a083a321))).map Grid.toRows)
private def box36653_9_gram167_run16 : Option (Grid 11) := box36653_9_gram167_run16Rows.map Grid.ofRows
private theorem box36653_9_gram167_run16_eq : (box36653_9_gram167_run8.bind (run row36653Orientation.signs 3 0x80a5a083a321)) = box36653_9_gram167_run16 := by decide +kernel

private theorem box36653_9_gram167_run : box36653_9_gram166_left.bind (run row36653Orientation.signs 19 0x80a5a083a321a18031808150215050a8a085a083a386a685a2856582a052821065a8a2858150) = box36653_9_gram167_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x80a5a083a321a18031808150215050a8a085a083a386a685a2856582a052821065a8a2858150 box36653_9_gram167_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x80a5a083a321a18031808150215050a8a085a083a386 box36653_9_gram167_run8_eq (box36653_9_gram167_run16_eq))

def box36653_9_gram167 : Tree 11 := .close 19 0x80a5a083a321a18031808150215050a8a085a083a386a685a2856582a052821065a8a2858150
private theorem box36653_9_gram167_checked : box36653_9_gram167.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram166_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram167_run (by decide +kernel)

private def box36653_9_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram166_right.bind (run row36653Orientation.signs 8 0xa083a350a085a05253805310a28531808150))).map Grid.toRows)
private def box36653_9_gram168_run0 : Option (Grid 11) := box36653_9_gram168_run0Rows.map Grid.ofRows
private theorem box36653_9_gram168_run0_eq : (box36653_9_gram166_right.bind (run row36653Orientation.signs 8 0xa083a350a085a05253805310a28531808150)) = box36653_9_gram168_run0 := by decide +kernel

private def box36653_9_gram168_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram168_run0.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_9_gram168_run8 : Option (Grid 11) := box36653_9_gram168_run8Rows.map Grid.ofRows
private theorem box36653_9_gram168_run8_eq : (box36653_9_gram168_run0.bind (run row36653Orientation.signs 1 0xa083)) = box36653_9_gram168_run8 := by decide +kernel

private theorem box36653_9_gram168_run : box36653_9_gram166_right.bind (run row36653Orientation.signs 9 0xa083a350a085a05253805310a28531808150) = box36653_9_gram168_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa083a350a085a05253805310a28531808150 box36653_9_gram168_run0_eq (box36653_9_gram168_run8_eq)

def box36653_9_gram168 : Tree 11 := .close 9 0xa083a350a085a05253805310a28531808150
private theorem box36653_9_gram168_checked : box36653_9_gram168.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram166_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram168_run (by decide +kernel)

def box36653_9_gram166 : Tree 11 := .split 2 0x82108150 5 8 (-123071375937893) box36653_9_gram167 box36653_9_gram168
private theorem box36653_9_gram166_checked : box36653_9_gram166.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram162_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram166_run box36653_9_gram166_left_eq box36653_9_gram166_right_eq box36653_9_gram167_checked box36653_9_gram168_checked

def box36653_9_gram162 : Tree 11 := .split 1 0x2150 0 8 (72774703502950) box36653_9_gram163 box36653_9_gram166
private theorem box36653_9_gram162_checked : box36653_9_gram162.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram161_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram162_run box36653_9_gram162_left_eq box36653_9_gram162_right_eq box36653_9_gram163_checked box36653_9_gram166_checked

private def box36653_9_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram161_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_9_gram169_run0 : Option (Grid 11) := box36653_9_gram169_run0Rows.map Grid.ofRows
private theorem box36653_9_gram169_run0_eq : (box36653_9_gram161_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_9_gram169_run0 := by decide +kernel

private theorem box36653_9_gram169_run : box36653_9_gram161_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_9_gram169_run0 :=
  box36653_9_gram169_run0_eq

private def box36653_9_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram169_run0 0 0 0 8 (72774703502950) false).map Grid.toRows)
private def box36653_9_gram169_left : Option (Grid 11) := box36653_9_gram169_leftRows.map Grid.ofRows
private theorem box36653_9_gram169_left_eq : splitChild? row36653Orientation.signs box36653_9_gram169_run0 0 0 0 8 (72774703502950) false = box36653_9_gram169_left := by decide +kernel

private def box36653_9_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram169_run0 0 0 0 8 (72774703502950) true).map Grid.toRows)
private def box36653_9_gram169_right : Option (Grid 11) := box36653_9_gram169_rightRows.map Grid.ofRows
private theorem box36653_9_gram169_right_eq : splitChild? row36653Orientation.signs box36653_9_gram169_run0 0 0 0 8 (72774703502950) true = box36653_9_gram169_right := by decide +kernel

private theorem box36653_9_gram170_run : box36653_9_gram169_left.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram169_left :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram169_left

private def box36653_9_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram169_left 0 0 5 8 (-123071375937893) false).map Grid.toRows)
private def box36653_9_gram170_left : Option (Grid 11) := box36653_9_gram170_leftRows.map Grid.ofRows
private theorem box36653_9_gram170_left_eq : splitChild? row36653Orientation.signs box36653_9_gram169_left 0 0 5 8 (-123071375937893) false = box36653_9_gram170_left := by decide +kernel

private def box36653_9_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram169_left 0 0 5 8 (-123071375937893) true).map Grid.toRows)
private def box36653_9_gram170_right : Option (Grid 11) := box36653_9_gram170_rightRows.map Grid.ofRows
private theorem box36653_9_gram170_right_eq : splitChild? row36653Orientation.signs box36653_9_gram169_left 0 0 5 8 (-123071375937893) true = box36653_9_gram170_right := by decide +kernel

private def box36653_9_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram170_left.bind (run row36653Orientation.signs 6 0xa052605265a8a28531808150))).map Grid.toRows)
private def box36653_9_gram171_run0 : Option (Grid 11) := box36653_9_gram171_run0Rows.map Grid.ofRows
private theorem box36653_9_gram171_run0_eq : (box36653_9_gram170_left.bind (run row36653Orientation.signs 6 0xa052605265a8a28531808150)) = box36653_9_gram171_run0 := by decide +kernel

private theorem box36653_9_gram171_run : box36653_9_gram170_left.bind (run row36653Orientation.signs 6 0xa052605265a8a28531808150) = box36653_9_gram171_run0 :=
  box36653_9_gram171_run0_eq

private def box36653_9_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram171_run0 0 0 0 5 (135645544046627) false).map Grid.toRows)
private def box36653_9_gram171_left : Option (Grid 11) := box36653_9_gram171_leftRows.map Grid.ofRows
private theorem box36653_9_gram171_left_eq : splitChild? row36653Orientation.signs box36653_9_gram171_run0 0 0 0 5 (135645544046627) false = box36653_9_gram171_left := by decide +kernel

private def box36653_9_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram171_run0 0 0 0 5 (135645544046627) true).map Grid.toRows)
private def box36653_9_gram171_right : Option (Grid 11) := box36653_9_gram171_rightRows.map Grid.ofRows
private theorem box36653_9_gram171_right_eq : splitChild? row36653Orientation.signs box36653_9_gram171_run0 0 0 0 5 (135645544046627) true = box36653_9_gram171_right := by decide +kernel

private def box36653_9_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram171_left.bind (run row36653Orientation.signs 8 0xa853a380a36053a8a386a685a0856582538082505310))).map Grid.toRows)
private def box36653_9_gram172_run0 : Option (Grid 11) := box36653_9_gram172_run0Rows.map Grid.ofRows
private theorem box36653_9_gram172_run0_eq : (box36653_9_gram171_left.bind (run row36653Orientation.signs 8 0xa853a380a36053a8a386a685a0856582538082505310)) = box36653_9_gram172_run0 := by decide +kernel

private def box36653_9_gram172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram172_run0.bind (run row36653Orientation.signs 3 0xa853a380a360))).map Grid.toRows)
private def box36653_9_gram172_run8 : Option (Grid 11) := box36653_9_gram172_run8Rows.map Grid.ofRows
private theorem box36653_9_gram172_run8_eq : (box36653_9_gram172_run0.bind (run row36653Orientation.signs 3 0xa853a380a360)) = box36653_9_gram172_run8 := by decide +kernel

private theorem box36653_9_gram172_run : box36653_9_gram171_left.bind (run row36653Orientation.signs 11 0xa853a380a36053a8a386a685a0856582538082505310) = box36653_9_gram172_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa853a380a36053a8a386a685a0856582538082505310 box36653_9_gram172_run0_eq (box36653_9_gram172_run8_eq)

def box36653_9_gram172 : Tree 11 := .close 11 0xa853a380a36053a8a386a685a0856582538082505310
private theorem box36653_9_gram172_checked : box36653_9_gram172.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram171_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram172_run (by decide +kernel)

private def box36653_9_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram171_right.bind (run row36653Orientation.signs 8 0x80a5a085a065a083a360a386a685658260528250))).map Grid.toRows)
private def box36653_9_gram173_run0 : Option (Grid 11) := box36653_9_gram173_run0Rows.map Grid.ofRows
private theorem box36653_9_gram173_run0_eq : (box36653_9_gram171_right.bind (run row36653Orientation.signs 8 0x80a5a085a065a083a360a386a685658260528250)) = box36653_9_gram173_run0 := by decide +kernel

private def box36653_9_gram173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram173_run0.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_9_gram173_run8 : Option (Grid 11) := box36653_9_gram173_run8Rows.map Grid.ofRows
private theorem box36653_9_gram173_run8_eq : (box36653_9_gram173_run0.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_9_gram173_run8 := by decide +kernel

private theorem box36653_9_gram173_run : box36653_9_gram171_right.bind (run row36653Orientation.signs 10 0x80a5a085a065a083a360a386a685658260528250) = box36653_9_gram173_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x80a5a085a065a083a360a386a685658260528250 box36653_9_gram173_run0_eq (box36653_9_gram173_run8_eq)

def box36653_9_gram173 : Tree 11 := .close 10 0x80a5a085a065a083a360a386a685658260528250
private theorem box36653_9_gram173_checked : box36653_9_gram173.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram171_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram173_run (by decide +kernel)

def box36653_9_gram171 : Tree 11 := .split 6 0xa052605265a8a28531808150 0 5 (135645544046627) box36653_9_gram172 box36653_9_gram173
private theorem box36653_9_gram171_checked : box36653_9_gram171.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram170_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram171_run box36653_9_gram171_left_eq box36653_9_gram171_right_eq box36653_9_gram172_checked box36653_9_gram173_checked

private def box36653_9_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram170_right.bind (run row36653Orientation.signs 8 0x853053a8a36553a8a350a085a05253805310a685a2856582318082508150))).map Grid.toRows)
private def box36653_9_gram174_run0 : Option (Grid 11) := box36653_9_gram174_run0Rows.map Grid.ofRows
private theorem box36653_9_gram174_run0_eq : (box36653_9_gram170_right.bind (run row36653Orientation.signs 8 0x853053a8a36553a8a350a085a05253805310a685a2856582318082508150)) = box36653_9_gram174_run0 := by decide +kernel

private def box36653_9_gram174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram174_run0.bind (run row36653Orientation.signs 7 0x853053a8a36553a8a350a085a052))).map Grid.toRows)
private def box36653_9_gram174_run8 : Option (Grid 11) := box36653_9_gram174_run8Rows.map Grid.ofRows
private theorem box36653_9_gram174_run8_eq : (box36653_9_gram174_run0.bind (run row36653Orientation.signs 7 0x853053a8a36553a8a350a085a052)) = box36653_9_gram174_run8 := by decide +kernel

private theorem box36653_9_gram174_run : box36653_9_gram170_right.bind (run row36653Orientation.signs 15 0x853053a8a36553a8a350a085a05253805310a685a2856582318082508150) = box36653_9_gram174_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x853053a8a36553a8a350a085a05253805310a685a2856582318082508150 box36653_9_gram174_run0_eq (box36653_9_gram174_run8_eq)

def box36653_9_gram174 : Tree 11 := .close 15 0x853053a8a36553a8a350a085a05253805310a685a2856582318082508150
private theorem box36653_9_gram174_checked : box36653_9_gram174.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram170_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram174_run (by decide +kernel)

def box36653_9_gram170 : Tree 11 := .split 0 0x0 5 8 (-123071375937893) box36653_9_gram171 box36653_9_gram174
private theorem box36653_9_gram170_checked : box36653_9_gram170.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram169_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram170_run box36653_9_gram170_left_eq box36653_9_gram170_right_eq box36653_9_gram171_checked box36653_9_gram174_checked

private def box36653_9_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram169_right.bind (run row36653Orientation.signs 2 0xa0834380))).map Grid.toRows)
private def box36653_9_gram175_run0 : Option (Grid 11) := box36653_9_gram175_run0Rows.map Grid.ofRows
private theorem box36653_9_gram175_run0_eq : (box36653_9_gram169_right.bind (run row36653Orientation.signs 2 0xa0834380)) = box36653_9_gram175_run0 := by decide +kernel

private theorem box36653_9_gram175_run : box36653_9_gram169_right.bind (run row36653Orientation.signs 2 0xa0834380) = box36653_9_gram175_run0 :=
  box36653_9_gram175_run0_eq

private def box36653_9_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram175_run0 0 0 5 8 (-123071375937893) false).map Grid.toRows)
private def box36653_9_gram175_left : Option (Grid 11) := box36653_9_gram175_leftRows.map Grid.ofRows
private theorem box36653_9_gram175_left_eq : splitChild? row36653Orientation.signs box36653_9_gram175_run0 0 0 5 8 (-123071375937893) false = box36653_9_gram175_left := by decide +kernel

private def box36653_9_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram175_run0 0 0 5 8 (-123071375937893) true).map Grid.toRows)
private def box36653_9_gram175_right : Option (Grid 11) := box36653_9_gram175_rightRows.map Grid.ofRows
private theorem box36653_9_gram175_right_eq : splitChild? row36653Orientation.signs box36653_9_gram175_run0 0 0 5 8 (-123071375937893) true = box36653_9_gram175_right := by decide +kernel

private def box36653_9_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram175_left.bind (run row36653Orientation.signs 8 0x64a0a0523260a685a2856052821065a88150))).map Grid.toRows)
private def box36653_9_gram176_run0 : Option (Grid 11) := box36653_9_gram176_run0Rows.map Grid.ofRows
private theorem box36653_9_gram176_run0_eq : (box36653_9_gram175_left.bind (run row36653Orientation.signs 8 0x64a0a0523260a685a2856052821065a88150)) = box36653_9_gram176_run0 := by decide +kernel

private def box36653_9_gram176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram176_run0.bind (run row36653Orientation.signs 1 0x64a0))).map Grid.toRows)
private def box36653_9_gram176_run8 : Option (Grid 11) := box36653_9_gram176_run8Rows.map Grid.ofRows
private theorem box36653_9_gram176_run8_eq : (box36653_9_gram176_run0.bind (run row36653Orientation.signs 1 0x64a0)) = box36653_9_gram176_run8 := by decide +kernel

private theorem box36653_9_gram176_run : box36653_9_gram175_left.bind (run row36653Orientation.signs 9 0x64a0a0523260a685a2856052821065a88150) = box36653_9_gram176_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x64a0a0523260a685a2856052821065a88150 box36653_9_gram176_run0_eq (box36653_9_gram176_run8_eq)

private def box36653_9_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram176_run8 0 0 0 5 (135645544046627) false).map Grid.toRows)
private def box36653_9_gram176_left : Option (Grid 11) := box36653_9_gram176_leftRows.map Grid.ofRows
private theorem box36653_9_gram176_left_eq : splitChild? row36653Orientation.signs box36653_9_gram176_run8 0 0 0 5 (135645544046627) false = box36653_9_gram176_left := by decide +kernel

private def box36653_9_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram176_run8 0 0 0 5 (135645544046627) true).map Grid.toRows)
private def box36653_9_gram176_right : Option (Grid 11) := box36653_9_gram176_rightRows.map Grid.ofRows
private theorem box36653_9_gram176_right_eq : splitChild? row36653Orientation.signs box36653_9_gram176_run8 0 0 0 5 (135645544046627) true = box36653_9_gram176_right := by decide +kernel

private def box36653_9_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram176_left.bind (run row36653Orientation.signs 8 0xa85050a880a5a085a083a052a3424286a28564a08210a6856582a05242515480825081502150))).map Grid.toRows)
private def box36653_9_gram177_run0 : Option (Grid 11) := box36653_9_gram177_run0Rows.map Grid.ofRows
private theorem box36653_9_gram177_run0_eq : (box36653_9_gram176_left.bind (run row36653Orientation.signs 8 0xa85050a880a5a085a083a052a3424286a28564a08210a6856582a05242515480825081502150)) = box36653_9_gram177_run0 := by decide +kernel

private def box36653_9_gram177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram177_run0.bind (run row36653Orientation.signs 8 0xa85050a880a5a085a083a052a3424286a28564a08210))).map Grid.toRows)
private def box36653_9_gram177_run8 : Option (Grid 11) := box36653_9_gram177_run8Rows.map Grid.ofRows
private theorem box36653_9_gram177_run8_eq : (box36653_9_gram177_run0.bind (run row36653Orientation.signs 8 0xa85050a880a5a085a083a052a3424286a28564a08210)) = box36653_9_gram177_run8 := by decide +kernel

private def box36653_9_gram177_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram177_run8.bind (run row36653Orientation.signs 3 0xa85050a880a5))).map Grid.toRows)
private def box36653_9_gram177_run16 : Option (Grid 11) := box36653_9_gram177_run16Rows.map Grid.ofRows
private theorem box36653_9_gram177_run16_eq : (box36653_9_gram177_run8.bind (run row36653Orientation.signs 3 0xa85050a880a5)) = box36653_9_gram177_run16 := by decide +kernel

private theorem box36653_9_gram177_run : box36653_9_gram176_left.bind (run row36653Orientation.signs 19 0xa85050a880a5a085a083a052a3424286a28564a08210a6856582a05242515480825081502150) = box36653_9_gram177_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0xa85050a880a5a085a083a052a3424286a28564a08210a6856582a05242515480825081502150 box36653_9_gram177_run0_eq (run_from_eq row36653Orientation.signs 8 3 0xa85050a880a5a085a083a052a3424286a28564a08210 box36653_9_gram177_run8_eq (box36653_9_gram177_run16_eq))

def box36653_9_gram177 : Tree 11 := .close 19 0xa85050a880a5a085a083a052a3424286a28564a08210a6856582a05242515480825081502150
private theorem box36653_9_gram177_checked : box36653_9_gram177.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram176_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram177_run (by decide +kernel)

private def box36653_9_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram176_right.bind (run row36653Orientation.signs 8 0x80a5a083a3424286a285a085a05442516431548043806120312082106184605240513180825081502150))).map Grid.toRows)
private def box36653_9_gram178_run0 : Option (Grid 11) := box36653_9_gram178_run0Rows.map Grid.ofRows
private theorem box36653_9_gram178_run0_eq : (box36653_9_gram176_right.bind (run row36653Orientation.signs 8 0x80a5a083a3424286a285a085a05442516431548043806120312082106184605240513180825081502150)) = box36653_9_gram178_run0 := by decide +kernel

private def box36653_9_gram178_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram178_run0.bind (run row36653Orientation.signs 8 0x80a5a083a3424286a285a085a054425164315480438061203120))).map Grid.toRows)
private def box36653_9_gram178_run8 : Option (Grid 11) := box36653_9_gram178_run8Rows.map Grid.ofRows
private theorem box36653_9_gram178_run8_eq : (box36653_9_gram178_run0.bind (run row36653Orientation.signs 8 0x80a5a083a3424286a285a085a054425164315480438061203120)) = box36653_9_gram178_run8 := by decide +kernel

private def box36653_9_gram178_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram178_run8.bind (run row36653Orientation.signs 5 0x80a5a083a3424286a285))).map Grid.toRows)
private def box36653_9_gram178_run16 : Option (Grid 11) := box36653_9_gram178_run16Rows.map Grid.ofRows
private theorem box36653_9_gram178_run16_eq : (box36653_9_gram178_run8.bind (run row36653Orientation.signs 5 0x80a5a083a3424286a285)) = box36653_9_gram178_run16 := by decide +kernel

private theorem box36653_9_gram178_run : box36653_9_gram176_right.bind (run row36653Orientation.signs 21 0x80a5a083a3424286a285a085a05442516431548043806120312082106184605240513180825081502150) = box36653_9_gram178_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x80a5a083a3424286a285a085a05442516431548043806120312082106184605240513180825081502150 box36653_9_gram178_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x80a5a083a3424286a285a085a054425164315480438061203120 box36653_9_gram178_run8_eq (box36653_9_gram178_run16_eq))

def box36653_9_gram178 : Tree 11 := .close 21 0x80a5a083a3424286a285a085a05442516431548043806120312082106184605240513180825081502150
private theorem box36653_9_gram178_checked : box36653_9_gram178.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram176_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram178_run (by decide +kernel)

def box36653_9_gram176 : Tree 11 := .split 9 0x64a0a0523260a685a2856052821065a88150 0 5 (135645544046627) box36653_9_gram177 box36653_9_gram178
private theorem box36653_9_gram176_checked : box36653_9_gram176.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram175_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram176_run box36653_9_gram176_left_eq box36653_9_gram176_right_eq box36653_9_gram177_checked box36653_9_gram178_checked

private def box36653_9_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram175_right.bind (run row36653Orientation.signs 5 0x5310a285318082508150))).map Grid.toRows)
private def box36653_9_gram179_run0 : Option (Grid 11) := box36653_9_gram179_run0Rows.map Grid.ofRows
private theorem box36653_9_gram179_run0_eq : (box36653_9_gram175_right.bind (run row36653Orientation.signs 5 0x5310a285318082508150)) = box36653_9_gram179_run0 := by decide +kernel

private theorem box36653_9_gram179_run : box36653_9_gram175_right.bind (run row36653Orientation.signs 5 0x5310a285318082508150) = box36653_9_gram179_run0 :=
  box36653_9_gram179_run0_eq

private def box36653_9_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram179_run0 0 0 0 5 (135645544046627) false).map Grid.toRows)
private def box36653_9_gram179_left : Option (Grid 11) := box36653_9_gram179_leftRows.map Grid.ofRows
private theorem box36653_9_gram179_left_eq : splitChild? row36653Orientation.signs box36653_9_gram179_run0 0 0 0 5 (135645544046627) false = box36653_9_gram179_left := by decide +kernel

private def box36653_9_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram179_run0 0 0 0 5 (135645544046627) true).map Grid.toRows)
private def box36653_9_gram179_right : Option (Grid 11) := box36653_9_gram179_rightRows.map Grid.ofRows
private theorem box36653_9_gram179_right_eq : splitChild? row36653Orientation.signs box36653_9_gram179_run0 0 0 0 5 (135645544046627) true = box36653_9_gram179_right := by decide +kernel

private def box36653_9_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram179_left.bind (run row36653Orientation.signs 5 0xa083a350a085a0525380))).map Grid.toRows)
private def box36653_9_gram180_run0 : Option (Grid 11) := box36653_9_gram180_run0Rows.map Grid.ofRows
private theorem box36653_9_gram180_run0_eq : (box36653_9_gram179_left.bind (run row36653Orientation.signs 5 0xa083a350a085a0525380)) = box36653_9_gram180_run0 := by decide +kernel

private theorem box36653_9_gram180_run : box36653_9_gram179_left.bind (run row36653Orientation.signs 5 0xa083a350a085a0525380) = box36653_9_gram180_run0 :=
  box36653_9_gram180_run0_eq

def box36653_9_gram180 : Tree 11 := .close 5 0xa083a350a085a0525380
private theorem box36653_9_gram180_checked : box36653_9_gram180.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram179_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram180_run (by decide +kernel)

private def box36653_9_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram179_right.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052a28553808250))).map Grid.toRows)
private def box36653_9_gram181_run0 : Option (Grid 11) := box36653_9_gram181_run0Rows.map Grid.ofRows
private theorem box36653_9_gram181_run0_eq : (box36653_9_gram179_right.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052a28553808250)) = box36653_9_gram181_run0 := by decide +kernel

private theorem box36653_9_gram181_run : box36653_9_gram179_right.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052a28553808250) = box36653_9_gram181_run0 :=
  box36653_9_gram181_run0_eq

def box36653_9_gram181 : Tree 11 := .close 8 0x80a5a083a350a085a052a28553808250
private theorem box36653_9_gram181_checked : box36653_9_gram181.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram179_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram181_run (by decide +kernel)

def box36653_9_gram179 : Tree 11 := .split 5 0x5310a285318082508150 0 5 (135645544046627) box36653_9_gram180 box36653_9_gram181
private theorem box36653_9_gram179_checked : box36653_9_gram179.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram175_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram179_run box36653_9_gram179_left_eq box36653_9_gram179_right_eq box36653_9_gram180_checked box36653_9_gram181_checked

def box36653_9_gram175 : Tree 11 := .split 2 0xa0834380 5 8 (-123071375937893) box36653_9_gram176 box36653_9_gram179
private theorem box36653_9_gram175_checked : box36653_9_gram175.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram169_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram175_run box36653_9_gram175_left_eq box36653_9_gram175_right_eq box36653_9_gram176_checked box36653_9_gram179_checked

def box36653_9_gram169 : Tree 11 := .split 2 0x40512150 0 8 (72774703502950) box36653_9_gram170 box36653_9_gram175
private theorem box36653_9_gram169_checked : box36653_9_gram169.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram161_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram169_run box36653_9_gram169_left_eq box36653_9_gram169_right_eq box36653_9_gram170_checked box36653_9_gram175_checked

def box36653_9_gram161 : Tree 11 := .split 0 0x0 0 5 (123071375937892) box36653_9_gram162 box36653_9_gram169
private theorem box36653_9_gram161_checked : box36653_9_gram161.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram155_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram161_run box36653_9_gram161_left_eq box36653_9_gram161_right_eq box36653_9_gram162_checked box36653_9_gram169_checked

def box36653_9_gram155 : Tree 11 := .split 1 0xa083 5 8 (-148219712155364) box36653_9_gram156 box36653_9_gram161
private theorem box36653_9_gram155_checked : box36653_9_gram155.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram143_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram155_run box36653_9_gram155_left_eq box36653_9_gram155_right_eq box36653_9_gram156_checked box36653_9_gram161_checked

def box36653_9_gram143 : Tree 11 := .split 1 0x2150 0 8 (47626367285479) box36653_9_gram144 box36653_9_gram155
theorem box36653_9_gram143_checked : box36653_9_gram143.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram142_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram143_run box36653_9_gram143_left_eq box36653_9_gram143_right_eq box36653_9_gram144_checked box36653_9_gram155_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
