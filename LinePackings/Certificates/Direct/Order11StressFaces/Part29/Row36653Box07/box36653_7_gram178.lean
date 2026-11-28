module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box07.Bounds

/-! # Gram checks for row 36653 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_7_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram158_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_7_gram178_run0 : Option (Grid 11) := box36653_7_gram178_run0Rows.map Grid.ofRows
private theorem box36653_7_gram178_run0_eq : (box36653_7_gram158_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_7_gram178_run0 := by decide +kernel

private theorem box36653_7_gram178_run : box36653_7_gram158_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_7_gram178_run0 :=
  box36653_7_gram178_run0_eq

private def box36653_7_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram178_run0 0 0 5 8 (-146971197012410) false).map Grid.toRows)
private def box36653_7_gram178_left : Option (Grid 11) := box36653_7_gram178_leftRows.map Grid.ofRows
private theorem box36653_7_gram178_left_eq : splitChild? row36653Orientation.signs box36653_7_gram178_run0 0 0 5 8 (-146971197012410) false = box36653_7_gram178_left := by decide +kernel

private def box36653_7_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram178_run0 0 0 5 8 (-146971197012410) true).map Grid.toRows)
private def box36653_7_gram178_right : Option (Grid 11) := box36653_7_gram178_rightRows.map Grid.ofRows
private theorem box36653_7_gram178_right_eq : splitChild? row36653Orientation.signs box36653_7_gram178_run0 0 0 5 8 (-146971197012410) true = box36653_7_gram178_right := by decide +kernel

private def box36653_7_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram178_left.bind (run row36653Orientation.signs 8 0x60526520605265206052652061846052405165a854a8538682a581a5))).map Grid.toRows)
private def box36653_7_gram179_run0 : Option (Grid 11) := box36653_7_gram179_run0Rows.map Grid.ofRows
private theorem box36653_7_gram179_run0_eq : (box36653_7_gram178_left.bind (run row36653Orientation.signs 8 0x60526520605265206052652061846052405165a854a8538682a581a5)) = box36653_7_gram179_run0 := by decide +kernel

private def box36653_7_gram179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram179_run0.bind (run row36653Orientation.signs 6 0x605265206052652060526520))).map Grid.toRows)
private def box36653_7_gram179_run8 : Option (Grid 11) := box36653_7_gram179_run8Rows.map Grid.ofRows
private theorem box36653_7_gram179_run8_eq : (box36653_7_gram179_run0.bind (run row36653Orientation.signs 6 0x605265206052652060526520)) = box36653_7_gram179_run8 := by decide +kernel

private theorem box36653_7_gram179_run : box36653_7_gram178_left.bind (run row36653Orientation.signs 14 0x60526520605265206052652061846052405165a854a8538682a581a5) = box36653_7_gram179_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x60526520605265206052652061846052405165a854a8538682a581a5 box36653_7_gram179_run0_eq (box36653_7_gram179_run8_eq)

private def box36653_7_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram179_run8 0 0 0 5 (172313925735362) false).map Grid.toRows)
private def box36653_7_gram179_left : Option (Grid 11) := box36653_7_gram179_leftRows.map Grid.ofRows
private theorem box36653_7_gram179_left_eq : splitChild? row36653Orientation.signs box36653_7_gram179_run8 0 0 0 5 (172313925735362) false = box36653_7_gram179_left := by decide +kernel

private def box36653_7_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram179_run8 0 0 0 5 (172313925735362) true).map Grid.toRows)
private def box36653_7_gram179_right : Option (Grid 11) := box36653_7_gram179_rightRows.map Grid.ofRows
private theorem box36653_7_gram179_right_eq : splitChild? row36653Orientation.signs box36653_7_gram179_run8 0 0 0 5 (172313925735362) true = box36653_7_gram179_right := by decide +kernel

private def box36653_7_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram179_left.bind (run row36653Orientation.signs 8 0x64a0a685a052605265206120a28560522150))).map Grid.toRows)
private def box36653_7_gram180_run0 : Option (Grid 11) := box36653_7_gram180_run0Rows.map Grid.ofRows
private theorem box36653_7_gram180_run0_eq : (box36653_7_gram179_left.bind (run row36653Orientation.signs 8 0x64a0a685a052605265206120a28560522150)) = box36653_7_gram180_run0 := by decide +kernel

private def box36653_7_gram180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram180_run0.bind (run row36653Orientation.signs 1 0x64a0))).map Grid.toRows)
private def box36653_7_gram180_run8 : Option (Grid 11) := box36653_7_gram180_run8Rows.map Grid.ofRows
private theorem box36653_7_gram180_run8_eq : (box36653_7_gram180_run0.bind (run row36653Orientation.signs 1 0x64a0)) = box36653_7_gram180_run8 := by decide +kernel

private theorem box36653_7_gram180_run : box36653_7_gram179_left.bind (run row36653Orientation.signs 9 0x64a0a685a052605265206120a28560522150) = box36653_7_gram180_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x64a0a685a052605265206120a28560522150 box36653_7_gram180_run0_eq (box36653_7_gram180_run8_eq)

private def box36653_7_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram180_run8 0 0 0 8 (70943010843551) false).map Grid.toRows)
private def box36653_7_gram180_left : Option (Grid 11) := box36653_7_gram180_leftRows.map Grid.ofRows
private theorem box36653_7_gram180_left_eq : splitChild? row36653Orientation.signs box36653_7_gram180_run8 0 0 0 8 (70943010843551) false = box36653_7_gram180_left := by decide +kernel

private def box36653_7_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram180_run8 0 0 0 8 (70943010843551) true).map Grid.toRows)
private def box36653_7_gram180_right : Option (Grid 11) := box36653_7_gram180_rightRows.map Grid.ofRows
private theorem box36653_7_gram180_right_eq : splitChild? row36653Orientation.signs box36653_7_gram180_run8 0 0 0 8 (70943010843551) true = box36653_7_gram180_right := by decide +kernel

private def box36653_7_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram180_left.bind (run row36653Orientation.signs 1 0x6480))).map Grid.toRows)
private def box36653_7_gram181_run0 : Option (Grid 11) := box36653_7_gram181_run0Rows.map Grid.ofRows
private theorem box36653_7_gram181_run0_eq : (box36653_7_gram180_left.bind (run row36653Orientation.signs 1 0x6480)) = box36653_7_gram181_run0 := by decide +kernel

private theorem box36653_7_gram181_run : box36653_7_gram180_left.bind (run row36653Orientation.signs 1 0x6480) = box36653_7_gram181_run0 :=
  box36653_7_gram181_run0_eq

def box36653_7_gram181 : Tree 11 := .close 1 0x6480
private theorem box36653_7_gram181_checked : box36653_7_gram181.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram180_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram181_run (by decide +kernel)

private def box36653_7_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram180_right.bind (run row36653Orientation.signs 5 0x40866431438031808150))).map Grid.toRows)
private def box36653_7_gram182_run0 : Option (Grid 11) := box36653_7_gram182_run0Rows.map Grid.ofRows
private theorem box36653_7_gram182_run0_eq : (box36653_7_gram180_right.bind (run row36653Orientation.signs 5 0x40866431438031808150)) = box36653_7_gram182_run0 := by decide +kernel

private theorem box36653_7_gram182_run : box36653_7_gram180_right.bind (run row36653Orientation.signs 5 0x40866431438031808150) = box36653_7_gram182_run0 :=
  box36653_7_gram182_run0_eq

def box36653_7_gram182 : Tree 11 := .close 5 0x40866431438031808150
private theorem box36653_7_gram182_checked : box36653_7_gram182.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram180_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram182_run (by decide +kernel)

def box36653_7_gram180 : Tree 11 := .split 9 0x64a0a685a052605265206120a28560522150 0 8 (70943010843551) box36653_7_gram181 box36653_7_gram182
private theorem box36653_7_gram180_checked : box36653_7_gram180.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram179_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram180_run box36653_7_gram180_left_eq box36653_7_gram180_right_eq box36653_7_gram181_checked box36653_7_gram182_checked

private def box36653_7_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram179_right.bind (run row36653Orientation.signs 8 0x546065406430652054104086645360524051548043805360652040856052405154806520))).map Grid.toRows)
private def box36653_7_gram183_run0 : Option (Grid 11) := box36653_7_gram183_run0Rows.map Grid.ofRows
private theorem box36653_7_gram183_run0_eq : (box36653_7_gram179_right.bind (run row36653Orientation.signs 8 0x546065406430652054104086645360524051548043805360652040856052405154806520)) = box36653_7_gram183_run0 := by decide +kernel

private def box36653_7_gram183_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram183_run0.bind (run row36653Orientation.signs 8 0x5460654064306520541040866453605240515480))).map Grid.toRows)
private def box36653_7_gram183_run8 : Option (Grid 11) := box36653_7_gram183_run8Rows.map Grid.ofRows
private theorem box36653_7_gram183_run8_eq : (box36653_7_gram183_run0.bind (run row36653Orientation.signs 8 0x5460654064306520541040866453605240515480)) = box36653_7_gram183_run8 := by decide +kernel

private def box36653_7_gram183_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram183_run8.bind (run row36653Orientation.signs 2 0x54606540))).map Grid.toRows)
private def box36653_7_gram183_run16 : Option (Grid 11) := box36653_7_gram183_run16Rows.map Grid.ofRows
private theorem box36653_7_gram183_run16_eq : (box36653_7_gram183_run8.bind (run row36653Orientation.signs 2 0x54606540)) = box36653_7_gram183_run16 := by decide +kernel

private theorem box36653_7_gram183_run : box36653_7_gram179_right.bind (run row36653Orientation.signs 18 0x546065406430652054104086645360524051548043805360652040856052405154806520) = box36653_7_gram183_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x546065406430652054104086645360524051548043805360652040856052405154806520 box36653_7_gram183_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x5460654064306520541040866453605240515480 box36653_7_gram183_run8_eq (box36653_7_gram183_run16_eq))

def box36653_7_gram183 : Tree 11 := .close 18 0x546065406430652054104086645360524051548043805360652040856052405154806520
private theorem box36653_7_gram183_checked : box36653_7_gram183.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram179_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram183_run (by decide +kernel)

def box36653_7_gram179 : Tree 11 := .split 14 0x60526520605265206052652061846052405165a854a8538682a581a5 0 5 (172313925735362) box36653_7_gram180 box36653_7_gram183
private theorem box36653_7_gram179_checked : box36653_7_gram179.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram178_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram179_run box36653_7_gram179_left_eq box36653_7_gram179_right_eq box36653_7_gram180_checked box36653_7_gram183_checked

private theorem box36653_7_gram184_run : box36653_7_gram178_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram178_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram178_right

private def box36653_7_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram178_right 0 0 0 5 (172313925735362) false).map Grid.toRows)
private def box36653_7_gram184_left : Option (Grid 11) := box36653_7_gram184_leftRows.map Grid.ofRows
private theorem box36653_7_gram184_left_eq : splitChild? row36653Orientation.signs box36653_7_gram178_right 0 0 0 5 (172313925735362) false = box36653_7_gram184_left := by decide +kernel

private def box36653_7_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram178_right 0 0 0 5 (172313925735362) true).map Grid.toRows)
private def box36653_7_gram184_right : Option (Grid 11) := box36653_7_gram184_rightRows.map Grid.ofRows
private theorem box36653_7_gram184_right_eq : splitChild? row36653Orientation.signs box36653_7_gram178_right 0 0 0 5 (172313925735362) true = box36653_7_gram184_right := by decide +kernel

private def box36653_7_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram184_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_7_gram185_run0 : Option (Grid 11) := box36653_7_gram185_run0Rows.map Grid.ofRows
private theorem box36653_7_gram185_run0_eq : (box36653_7_gram184_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_7_gram185_run0 := by decide +kernel

private theorem box36653_7_gram185_run : box36653_7_gram184_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_7_gram185_run0 :=
  box36653_7_gram185_run0_eq

private def box36653_7_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram185_run0 0 0 0 8 (70943010843551) false).map Grid.toRows)
private def box36653_7_gram185_left : Option (Grid 11) := box36653_7_gram185_leftRows.map Grid.ofRows
private theorem box36653_7_gram185_left_eq : splitChild? row36653Orientation.signs box36653_7_gram185_run0 0 0 0 8 (70943010843551) false = box36653_7_gram185_left := by decide +kernel

private def box36653_7_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram185_run0 0 0 0 8 (70943010843551) true).map Grid.toRows)
private def box36653_7_gram185_right : Option (Grid 11) := box36653_7_gram185_rightRows.map Grid.ofRows
private theorem box36653_7_gram185_right_eq : splitChild? row36653Orientation.signs box36653_7_gram185_run0 0 0 0 8 (70943010843551) true = box36653_7_gram185_right := by decide +kernel

private def box36653_7_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram185_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_7_gram186_run0 : Option (Grid 11) := box36653_7_gram186_run0Rows.map Grid.ofRows
private theorem box36653_7_gram186_run0_eq : (box36653_7_gram185_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_7_gram186_run0 := by decide +kernel

private theorem box36653_7_gram186_run : box36653_7_gram185_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_7_gram186_run0 :=
  box36653_7_gram186_run0_eq

private def box36653_7_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram186_run0 0 0 5 8 (-121628468289458) false).map Grid.toRows)
private def box36653_7_gram186_left : Option (Grid 11) := box36653_7_gram186_leftRows.map Grid.ofRows
private theorem box36653_7_gram186_left_eq : splitChild? row36653Orientation.signs box36653_7_gram186_run0 0 0 5 8 (-121628468289458) false = box36653_7_gram186_left := by decide +kernel

private def box36653_7_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram186_run0 0 0 5 8 (-121628468289458) true).map Grid.toRows)
private def box36653_7_gram186_right : Option (Grid 11) := box36653_7_gram186_rightRows.map Grid.ofRows
private theorem box36653_7_gram186_right_eq : splitChild? row36653Orientation.signs box36653_7_gram186_run0 0 0 5 8 (-121628468289458) true = box36653_7_gram186_right := by decide +kernel

private def box36653_7_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram186_left.bind (run row36653Orientation.signs 8 0x64a0405154806120a6856520605240516520a052605265a8a285))).map Grid.toRows)
private def box36653_7_gram187_run0 : Option (Grid 11) := box36653_7_gram187_run0Rows.map Grid.ofRows
private theorem box36653_7_gram187_run0_eq : (box36653_7_gram186_left.bind (run row36653Orientation.signs 8 0x64a0405154806120a6856520605240516520a052605265a8a285)) = box36653_7_gram187_run0 := by decide +kernel

private def box36653_7_gram187_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram187_run0.bind (run row36653Orientation.signs 5 0x64a0405154806120a685))).map Grid.toRows)
private def box36653_7_gram187_run8 : Option (Grid 11) := box36653_7_gram187_run8Rows.map Grid.ofRows
private theorem box36653_7_gram187_run8_eq : (box36653_7_gram187_run0.bind (run row36653Orientation.signs 5 0x64a0405154806120a685)) = box36653_7_gram187_run8 := by decide +kernel

private theorem box36653_7_gram187_run : box36653_7_gram186_left.bind (run row36653Orientation.signs 13 0x64a0405154806120a6856520605240516520a052605265a8a285) = box36653_7_gram187_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x64a0405154806120a6856520605240516520a052605265a8a285 box36653_7_gram187_run0_eq (box36653_7_gram187_run8_eq)

private def box36653_7_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram187_run8 0 0 0 5 (159642561373885) false).map Grid.toRows)
private def box36653_7_gram187_left : Option (Grid 11) := box36653_7_gram187_leftRows.map Grid.ofRows
private theorem box36653_7_gram187_left_eq : splitChild? row36653Orientation.signs box36653_7_gram187_run8 0 0 0 5 (159642561373885) false = box36653_7_gram187_left := by decide +kernel

private def box36653_7_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram187_run8 0 0 0 5 (159642561373885) true).map Grid.toRows)
private def box36653_7_gram187_right : Option (Grid 11) := box36653_7_gram187_rightRows.map Grid.ofRows
private theorem box36653_7_gram187_right_eq : splitChild? row36653Orientation.signs box36653_7_gram187_run8 0 0 0 5 (159642561373885) true = box36653_7_gram187_right := by decide +kernel

private def box36653_7_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram187_left.bind (run row36653Orientation.signs 8 0x61848162613232616431438031606120321061843180825081502150))).map Grid.toRows)
private def box36653_7_gram188_run0 : Option (Grid 11) := box36653_7_gram188_run0Rows.map Grid.ofRows
private theorem box36653_7_gram188_run0_eq : (box36653_7_gram187_left.bind (run row36653Orientation.signs 8 0x61848162613232616431438031606120321061843180825081502150)) = box36653_7_gram188_run0 := by decide +kernel

private def box36653_7_gram188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram188_run0.bind (run row36653Orientation.signs 6 0x618481626132326164314380))).map Grid.toRows)
private def box36653_7_gram188_run8 : Option (Grid 11) := box36653_7_gram188_run8Rows.map Grid.ofRows
private theorem box36653_7_gram188_run8_eq : (box36653_7_gram188_run0.bind (run row36653Orientation.signs 6 0x618481626132326164314380)) = box36653_7_gram188_run8 := by decide +kernel

private theorem box36653_7_gram188_run : box36653_7_gram187_left.bind (run row36653Orientation.signs 14 0x61848162613232616431438031606120321061843180825081502150) = box36653_7_gram188_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x61848162613232616431438031606120321061843180825081502150 box36653_7_gram188_run0_eq (box36653_7_gram188_run8_eq)

def box36653_7_gram188 : Tree 11 := .close 14 0x61848162613232616431438031606120321061843180825081502150
private theorem box36653_7_gram188_checked : box36653_7_gram188.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram187_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram188_run (by decide +kernel)

private def box36653_7_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram187_right.bind (run row36653Orientation.signs 8 0x4086605240516431548043806180316065206120651061846052405154803180815021506520))).map Grid.toRows)
private def box36653_7_gram189_run0 : Option (Grid 11) := box36653_7_gram189_run0Rows.map Grid.ofRows
private theorem box36653_7_gram189_run0_eq : (box36653_7_gram187_right.bind (run row36653Orientation.signs 8 0x4086605240516431548043806180316065206120651061846052405154803180815021506520)) = box36653_7_gram189_run0 := by decide +kernel

private def box36653_7_gram189_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram189_run0.bind (run row36653Orientation.signs 8 0x40866052405164315480438061803160652061206510))).map Grid.toRows)
private def box36653_7_gram189_run8 : Option (Grid 11) := box36653_7_gram189_run8Rows.map Grid.ofRows
private theorem box36653_7_gram189_run8_eq : (box36653_7_gram189_run0.bind (run row36653Orientation.signs 8 0x40866052405164315480438061803160652061206510)) = box36653_7_gram189_run8 := by decide +kernel

private def box36653_7_gram189_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram189_run8.bind (run row36653Orientation.signs 3 0x408660524051))).map Grid.toRows)
private def box36653_7_gram189_run16 : Option (Grid 11) := box36653_7_gram189_run16Rows.map Grid.ofRows
private theorem box36653_7_gram189_run16_eq : (box36653_7_gram189_run8.bind (run row36653Orientation.signs 3 0x408660524051)) = box36653_7_gram189_run16 := by decide +kernel

private theorem box36653_7_gram189_run : box36653_7_gram187_right.bind (run row36653Orientation.signs 19 0x4086605240516431548043806180316065206120651061846052405154803180815021506520) = box36653_7_gram189_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x4086605240516431548043806180316065206120651061846052405154803180815021506520 box36653_7_gram189_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x40866052405164315480438061803160652061206510 box36653_7_gram189_run8_eq (box36653_7_gram189_run16_eq))

def box36653_7_gram189 : Tree 11 := .close 19 0x4086605240516431548043806180316065206120651061846052405154803180815021506520
private theorem box36653_7_gram189_checked : box36653_7_gram189.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram187_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram189_run (by decide +kernel)

def box36653_7_gram187 : Tree 11 := .split 13 0x64a0405154806120a6856520605240516520a052605265a8a285 0 5 (159642561373885) box36653_7_gram188 box36653_7_gram189
private theorem box36653_7_gram187_checked : box36653_7_gram187.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram186_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram187_run box36653_7_gram187_left_eq box36653_7_gram187_right_eq box36653_7_gram188_checked box36653_7_gram189_checked

private def box36653_7_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram186_right.bind (run row36653Orientation.signs 5 0xa052a285318082508150))).map Grid.toRows)
private def box36653_7_gram190_run0 : Option (Grid 11) := box36653_7_gram190_run0Rows.map Grid.ofRows
private theorem box36653_7_gram190_run0_eq : (box36653_7_gram186_right.bind (run row36653Orientation.signs 5 0xa052a285318082508150)) = box36653_7_gram190_run0 := by decide +kernel

private theorem box36653_7_gram190_run : box36653_7_gram186_right.bind (run row36653Orientation.signs 5 0xa052a285318082508150) = box36653_7_gram190_run0 :=
  box36653_7_gram190_run0_eq

private def box36653_7_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram190_run0 0 0 0 5 (159642561373885) false).map Grid.toRows)
private def box36653_7_gram190_left : Option (Grid 11) := box36653_7_gram190_leftRows.map Grid.ofRows
private theorem box36653_7_gram190_left_eq : splitChild? row36653Orientation.signs box36653_7_gram190_run0 0 0 0 5 (159642561373885) false = box36653_7_gram190_left := by decide +kernel

private def box36653_7_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram190_run0 0 0 0 5 (159642561373885) true).map Grid.toRows)
private def box36653_7_gram190_right : Option (Grid 11) := box36653_7_gram190_rightRows.map Grid.ofRows
private theorem box36653_7_gram190_right_eq : splitChild? row36653Orientation.signs box36653_7_gram190_run0 0 0 0 5 (159642561373885) true = box36653_7_gram190_right := by decide +kernel

private def box36653_7_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram190_left.bind (run row36653Orientation.signs 6 0x80a5a083a350a08553805310))).map Grid.toRows)
private def box36653_7_gram191_run0 : Option (Grid 11) := box36653_7_gram191_run0Rows.map Grid.ofRows
private theorem box36653_7_gram191_run0_eq : (box36653_7_gram190_left.bind (run row36653Orientation.signs 6 0x80a5a083a350a08553805310)) = box36653_7_gram191_run0 := by decide +kernel

private theorem box36653_7_gram191_run : box36653_7_gram190_left.bind (run row36653Orientation.signs 6 0x80a5a083a350a08553805310) = box36653_7_gram191_run0 :=
  box36653_7_gram191_run0_eq

def box36653_7_gram191 : Tree 11 := .close 6 0x80a5a083a350a08553805310
private theorem box36653_7_gram191_checked : box36653_7_gram191.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram190_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram191_run (by decide +kernel)

private def box36653_7_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram190_right.bind (run row36653Orientation.signs 8 0x853053a8a365a6856582538082505310))).map Grid.toRows)
private def box36653_7_gram192_run0 : Option (Grid 11) := box36653_7_gram192_run0Rows.map Grid.ofRows
private theorem box36653_7_gram192_run0_eq : (box36653_7_gram190_right.bind (run row36653Orientation.signs 8 0x853053a8a365a6856582538082505310)) = box36653_7_gram192_run0 := by decide +kernel

private theorem box36653_7_gram192_run : box36653_7_gram190_right.bind (run row36653Orientation.signs 8 0x853053a8a365a6856582538082505310) = box36653_7_gram192_run0 :=
  box36653_7_gram192_run0_eq

def box36653_7_gram192 : Tree 11 := .close 8 0x853053a8a365a6856582538082505310
private theorem box36653_7_gram192_checked : box36653_7_gram192.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram190_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram192_run (by decide +kernel)

def box36653_7_gram190 : Tree 11 := .split 5 0xa052a285318082508150 0 5 (159642561373885) box36653_7_gram191 box36653_7_gram192
private theorem box36653_7_gram190_checked : box36653_7_gram190.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram186_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram190_run box36653_7_gram190_left_eq box36653_7_gram190_right_eq box36653_7_gram191_checked box36653_7_gram192_checked

def box36653_7_gram186 : Tree 11 := .split 1 0xa083 5 8 (-121628468289458) box36653_7_gram187 box36653_7_gram190
private theorem box36653_7_gram186_checked : box36653_7_gram186.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram185_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram186_run box36653_7_gram186_left_eq box36653_7_gram186_right_eq box36653_7_gram187_checked box36653_7_gram190_checked

private theorem box36653_7_gram193_run : box36653_7_gram185_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram185_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram185_right

private def box36653_7_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram185_right 0 0 5 8 (-121628468289458) false).map Grid.toRows)
private def box36653_7_gram193_left : Option (Grid 11) := box36653_7_gram193_leftRows.map Grid.ofRows
private theorem box36653_7_gram193_left_eq : splitChild? row36653Orientation.signs box36653_7_gram185_right 0 0 5 8 (-121628468289458) false = box36653_7_gram193_left := by decide +kernel

private def box36653_7_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram185_right 0 0 5 8 (-121628468289458) true).map Grid.toRows)
private def box36653_7_gram193_right : Option (Grid 11) := box36653_7_gram193_rightRows.map Grid.ofRows
private theorem box36653_7_gram193_right_eq : splitChild? row36653Orientation.signs box36653_7_gram185_right 0 0 5 8 (-121628468289458) true = box36653_7_gram193_right := by decide +kernel

private def box36653_7_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram193_left.bind (run row36653Orientation.signs 8 0xa364a08360526120a6854051548043806520a384a052605240515480438065a8a2854051))).map Grid.toRows)
private def box36653_7_gram194_run0 : Option (Grid 11) := box36653_7_gram194_run0Rows.map Grid.ofRows
private theorem box36653_7_gram194_run0_eq : (box36653_7_gram193_left.bind (run row36653Orientation.signs 8 0xa364a08360526120a6854051548043806520a384a052605240515480438065a8a2854051)) = box36653_7_gram194_run0 := by decide +kernel

private def box36653_7_gram194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram194_run0.bind (run row36653Orientation.signs 8 0xa364a08360526120a6854051548043806520a384))).map Grid.toRows)
private def box36653_7_gram194_run8 : Option (Grid 11) := box36653_7_gram194_run8Rows.map Grid.ofRows
private theorem box36653_7_gram194_run8_eq : (box36653_7_gram194_run0.bind (run row36653Orientation.signs 8 0xa364a08360526120a6854051548043806520a384)) = box36653_7_gram194_run8 := by decide +kernel

private def box36653_7_gram194_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram194_run8.bind (run row36653Orientation.signs 2 0xa364a083))).map Grid.toRows)
private def box36653_7_gram194_run16 : Option (Grid 11) := box36653_7_gram194_run16Rows.map Grid.ofRows
private theorem box36653_7_gram194_run16_eq : (box36653_7_gram194_run8.bind (run row36653Orientation.signs 2 0xa364a083)) = box36653_7_gram194_run16 := by decide +kernel

private theorem box36653_7_gram194_run : box36653_7_gram193_left.bind (run row36653Orientation.signs 18 0xa364a08360526120a6854051548043806520a384a052605240515480438065a8a2854051) = box36653_7_gram194_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0xa364a08360526120a6854051548043806520a384a052605240515480438065a8a2854051 box36653_7_gram194_run0_eq (run_from_eq row36653Orientation.signs 8 2 0xa364a08360526120a6854051548043806520a384 box36653_7_gram194_run8_eq (box36653_7_gram194_run16_eq))

private def box36653_7_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram194_run16 0 0 0 5 (159642561373885) false).map Grid.toRows)
private def box36653_7_gram194_left : Option (Grid 11) := box36653_7_gram194_leftRows.map Grid.ofRows
private theorem box36653_7_gram194_left_eq : splitChild? row36653Orientation.signs box36653_7_gram194_run16 0 0 0 5 (159642561373885) false = box36653_7_gram194_left := by decide +kernel

private def box36653_7_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram194_run16 0 0 0 5 (159642561373885) true).map Grid.toRows)
private def box36653_7_gram194_right : Option (Grid 11) := box36653_7_gram194_rightRows.map Grid.ofRows
private theorem box36653_7_gram194_right_eq : splitChild? row36653Orientation.signs box36653_7_gram194_run16 0 0 0 5 (159642561373885) true = box36653_7_gram194_right := by decide +kernel

private def box36653_7_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram194_left.bind (run row36653Orientation.signs 8 0x635065306520532053a860a4a054a083605240515480a360652065103210a6856184a054a083a0526052405164a05480318081506520))).map Grid.toRows)
private def box36653_7_gram195_run0 : Option (Grid 11) := box36653_7_gram195_run0Rows.map Grid.ofRows
private theorem box36653_7_gram195_run0_eq : (box36653_7_gram194_left.bind (run row36653Orientation.signs 8 0x635065306520532053a860a4a054a083605240515480a360652065103210a6856184a054a083a0526052405164a05480318081506520)) = box36653_7_gram195_run0 := by decide +kernel

private def box36653_7_gram195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram195_run0.bind (run row36653Orientation.signs 8 0x635065306520532053a860a4a054a083605240515480a360652065103210a6856184a054a083))).map Grid.toRows)
private def box36653_7_gram195_run8 : Option (Grid 11) := box36653_7_gram195_run8Rows.map Grid.ofRows
private theorem box36653_7_gram195_run8_eq : (box36653_7_gram195_run0.bind (run row36653Orientation.signs 8 0x635065306520532053a860a4a054a083605240515480a360652065103210a6856184a054a083)) = box36653_7_gram195_run8 := by decide +kernel

private def box36653_7_gram195_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram195_run8.bind (run row36653Orientation.signs 8 0x635065306520532053a860a4a054a083605240515480))).map Grid.toRows)
private def box36653_7_gram195_run16 : Option (Grid 11) := box36653_7_gram195_run16Rows.map Grid.ofRows
private theorem box36653_7_gram195_run16_eq : (box36653_7_gram195_run8.bind (run row36653Orientation.signs 8 0x635065306520532053a860a4a054a083605240515480)) = box36653_7_gram195_run16 := by decide +kernel

private def box36653_7_gram195_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram195_run16.bind (run row36653Orientation.signs 3 0x635065306520))).map Grid.toRows)
private def box36653_7_gram195_run24 : Option (Grid 11) := box36653_7_gram195_run24Rows.map Grid.ofRows
private theorem box36653_7_gram195_run24_eq : (box36653_7_gram195_run16.bind (run row36653Orientation.signs 3 0x635065306520)) = box36653_7_gram195_run24 := by decide +kernel

private theorem box36653_7_gram195_run : box36653_7_gram194_left.bind (run row36653Orientation.signs 27 0x635065306520532053a860a4a054a083605240515480a360652065103210a6856184a054a083a0526052405164a05480318081506520) = box36653_7_gram195_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x635065306520532053a860a4a054a083605240515480a360652065103210a6856184a054a083a0526052405164a05480318081506520 box36653_7_gram195_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x635065306520532053a860a4a054a083605240515480a360652065103210a6856184a054a083 box36653_7_gram195_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x635065306520532053a860a4a054a083605240515480 box36653_7_gram195_run16_eq (box36653_7_gram195_run24_eq)))

def box36653_7_gram195 : Tree 11 := .close 27 0x635065306520532053a860a4a054a083605240515480a360652065103210a6856184a054a083a0526052405164a05480318081506520
private theorem box36653_7_gram195_checked : box36653_7_gram195.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram194_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram195_run (by decide +kernel)

private def box36653_7_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram194_right.bind (run row36653Orientation.signs 8 0x64314380318031606350435061508140653065205320541065a853a8408660a4a083a643605264a04380a36065a840a6a685a054a643a05260524051548043806520321040a6a685a2856184a0836052405154803180825081506520))).map Grid.toRows)
private def box36653_7_gram196_run0 : Option (Grid 11) := box36653_7_gram196_run0Rows.map Grid.ofRows
private theorem box36653_7_gram196_run0_eq : (box36653_7_gram194_right.bind (run row36653Orientation.signs 8 0x64314380318031606350435061508140653065205320541065a853a8408660a4a083a643605264a04380a36065a840a6a685a054a643a05260524051548043806520321040a6a685a2856184a0836052405154803180825081506520)) = box36653_7_gram196_run0 := by decide +kernel

private def box36653_7_gram196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram196_run0.bind (run row36653Orientation.signs 8 0x64314380318031606350435061508140653065205320541065a853a8408660a4a083a643605264a04380a36065a840a6a685a054a643a05260524051548043806520321040a6a685a2856184))).map Grid.toRows)
private def box36653_7_gram196_run8 : Option (Grid 11) := box36653_7_gram196_run8Rows.map Grid.ofRows
private theorem box36653_7_gram196_run8_eq : (box36653_7_gram196_run0.bind (run row36653Orientation.signs 8 0x64314380318031606350435061508140653065205320541065a853a8408660a4a083a643605264a04380a36065a840a6a685a054a643a05260524051548043806520321040a6a685a2856184)) = box36653_7_gram196_run8 := by decide +kernel

private def box36653_7_gram196_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram196_run8.bind (run row36653Orientation.signs 8 0x64314380318031606350435061508140653065205320541065a853a8408660a4a083a643605264a04380a36065a840a6a685a054a643a05260524051))).map Grid.toRows)
private def box36653_7_gram196_run16 : Option (Grid 11) := box36653_7_gram196_run16Rows.map Grid.ofRows
private theorem box36653_7_gram196_run16_eq : (box36653_7_gram196_run8.bind (run row36653Orientation.signs 8 0x64314380318031606350435061508140653065205320541065a853a8408660a4a083a643605264a04380a36065a840a6a685a054a643a05260524051)) = box36653_7_gram196_run16 := by decide +kernel

private def box36653_7_gram196_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram196_run16.bind (run row36653Orientation.signs 8 0x64314380318031606350435061508140653065205320541065a853a8408660a4a083a643605264a04380a360))).map Grid.toRows)
private def box36653_7_gram196_run24 : Option (Grid 11) := box36653_7_gram196_run24Rows.map Grid.ofRows
private theorem box36653_7_gram196_run24_eq : (box36653_7_gram196_run16.bind (run row36653Orientation.signs 8 0x64314380318031606350435061508140653065205320541065a853a8408660a4a083a643605264a04380a360)) = box36653_7_gram196_run24 := by decide +kernel

private def box36653_7_gram196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram196_run24.bind (run row36653Orientation.signs 8 0x64314380318031606350435061508140653065205320541065a853a8))).map Grid.toRows)
private def box36653_7_gram196_run32 : Option (Grid 11) := box36653_7_gram196_run32Rows.map Grid.ofRows
private theorem box36653_7_gram196_run32_eq : (box36653_7_gram196_run24.bind (run row36653Orientation.signs 8 0x64314380318031606350435061508140653065205320541065a853a8)) = box36653_7_gram196_run32 := by decide +kernel

private def box36653_7_gram196_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram196_run32.bind (run row36653Orientation.signs 6 0x643143803180316063504350))).map Grid.toRows)
private def box36653_7_gram196_run40 : Option (Grid 11) := box36653_7_gram196_run40Rows.map Grid.ofRows
private theorem box36653_7_gram196_run40_eq : (box36653_7_gram196_run32.bind (run row36653Orientation.signs 6 0x643143803180316063504350)) = box36653_7_gram196_run40 := by decide +kernel

private theorem box36653_7_gram196_run : box36653_7_gram194_right.bind (run row36653Orientation.signs 46 0x64314380318031606350435061508140653065205320541065a853a8408660a4a083a643605264a04380a36065a840a6a685a054a643a05260524051548043806520321040a6a685a2856184a0836052405154803180825081506520) = box36653_7_gram196_run40 :=
  run_from_eq row36653Orientation.signs 8 38 0x64314380318031606350435061508140653065205320541065a853a8408660a4a083a643605264a04380a36065a840a6a685a054a643a05260524051548043806520321040a6a685a2856184a0836052405154803180825081506520 box36653_7_gram196_run0_eq (run_from_eq row36653Orientation.signs 8 30 0x64314380318031606350435061508140653065205320541065a853a8408660a4a083a643605264a04380a36065a840a6a685a054a643a05260524051548043806520321040a6a685a2856184 box36653_7_gram196_run8_eq (run_from_eq row36653Orientation.signs 8 22 0x64314380318031606350435061508140653065205320541065a853a8408660a4a083a643605264a04380a36065a840a6a685a054a643a05260524051 box36653_7_gram196_run16_eq (run_from_eq row36653Orientation.signs 8 14 0x64314380318031606350435061508140653065205320541065a853a8408660a4a083a643605264a04380a360 box36653_7_gram196_run24_eq (run_from_eq row36653Orientation.signs 8 6 0x64314380318031606350435061508140653065205320541065a853a8 box36653_7_gram196_run32_eq (box36653_7_gram196_run40_eq)))))

def box36653_7_gram196 : Tree 11 := .close 46 0x64314380318031606350435061508140653065205320541065a853a8408660a4a083a643605264a04380a36065a840a6a685a054a643a05260524051548043806520321040a6a685a2856184a0836052405154803180825081506520
private theorem box36653_7_gram196_checked : box36653_7_gram196.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram194_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram196_run (by decide +kernel)

def box36653_7_gram194 : Tree 11 := .split 18 0xa364a08360526120a6854051548043806520a384a052605240515480438065a8a2854051 0 5 (159642561373885) box36653_7_gram195 box36653_7_gram196
private theorem box36653_7_gram194_checked : box36653_7_gram194.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram193_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram194_run box36653_7_gram194_left_eq box36653_7_gram194_right_eq box36653_7_gram195_checked box36653_7_gram196_checked

private theorem box36653_7_gram197_run : box36653_7_gram193_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram193_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram193_right

private def box36653_7_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram193_right 0 0 0 5 (159642561373885) false).map Grid.toRows)
private def box36653_7_gram197_left : Option (Grid 11) := box36653_7_gram197_leftRows.map Grid.ofRows
private theorem box36653_7_gram197_left_eq : splitChild? row36653Orientation.signs box36653_7_gram193_right 0 0 0 5 (159642561373885) false = box36653_7_gram197_left := by decide +kernel

private def box36653_7_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram193_right 0 0 0 5 (159642561373885) true).map Grid.toRows)
private def box36653_7_gram197_right : Option (Grid 11) := box36653_7_gram197_rightRows.map Grid.ofRows
private theorem box36653_7_gram197_right_eq : splitChild? row36653Orientation.signs box36653_7_gram193_right 0 0 0 5 (159642561373885) true = box36653_7_gram197_right := by decide +kernel

private def box36653_7_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram197_left.bind (run row36653Orientation.signs 8 0xa85385a0a380a34053a8a083a350a085a052538043805310a2854051318082508150))).map Grid.toRows)
private def box36653_7_gram198_run0 : Option (Grid 11) := box36653_7_gram198_run0Rows.map Grid.ofRows
private theorem box36653_7_gram198_run0_eq : (box36653_7_gram197_left.bind (run row36653Orientation.signs 8 0xa85385a0a380a34053a8a083a350a085a052538043805310a2854051318082508150)) = box36653_7_gram198_run0 := by decide +kernel

private def box36653_7_gram198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram198_run0.bind (run row36653Orientation.signs 8 0xa85385a0a380a34053a8a083a350a085a052))).map Grid.toRows)
private def box36653_7_gram198_run8 : Option (Grid 11) := box36653_7_gram198_run8Rows.map Grid.ofRows
private theorem box36653_7_gram198_run8_eq : (box36653_7_gram198_run0.bind (run row36653Orientation.signs 8 0xa85385a0a380a34053a8a083a350a085a052)) = box36653_7_gram198_run8 := by decide +kernel

private def box36653_7_gram198_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram198_run8.bind (run row36653Orientation.signs 1 0xa853))).map Grid.toRows)
private def box36653_7_gram198_run16 : Option (Grid 11) := box36653_7_gram198_run16Rows.map Grid.ofRows
private theorem box36653_7_gram198_run16_eq : (box36653_7_gram198_run8.bind (run row36653Orientation.signs 1 0xa853)) = box36653_7_gram198_run16 := by decide +kernel

private theorem box36653_7_gram198_run : box36653_7_gram197_left.bind (run row36653Orientation.signs 17 0xa85385a0a380a34053a8a083a350a085a052538043805310a2854051318082508150) = box36653_7_gram198_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0xa85385a0a380a34053a8a083a350a085a052538043805310a2854051318082508150 box36653_7_gram198_run0_eq (run_from_eq row36653Orientation.signs 8 1 0xa85385a0a380a34053a8a083a350a085a052 box36653_7_gram198_run8_eq (box36653_7_gram198_run16_eq))

def box36653_7_gram198 : Tree 11 := .close 17 0xa85385a0a380a34053a8a083a350a085a052538043805310a2854051318082508150
private theorem box36653_7_gram198_checked : box36653_7_gram198.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram197_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram198_run (by decide +kernel)

private def box36653_7_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram197_right.bind (run row36653Orientation.signs 8 0x61206184648360324051548043805310421032104051318081502150))).map Grid.toRows)
private def box36653_7_gram199_run0 : Option (Grid 11) := box36653_7_gram199_run0Rows.map Grid.ofRows
private theorem box36653_7_gram199_run0_eq : (box36653_7_gram197_right.bind (run row36653Orientation.signs 8 0x61206184648360324051548043805310421032104051318081502150)) = box36653_7_gram199_run0 := by decide +kernel

private def box36653_7_gram199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram199_run0.bind (run row36653Orientation.signs 6 0x612061846483603240515480))).map Grid.toRows)
private def box36653_7_gram199_run8 : Option (Grid 11) := box36653_7_gram199_run8Rows.map Grid.ofRows
private theorem box36653_7_gram199_run8_eq : (box36653_7_gram199_run0.bind (run row36653Orientation.signs 6 0x612061846483603240515480)) = box36653_7_gram199_run8 := by decide +kernel

private theorem box36653_7_gram199_run : box36653_7_gram197_right.bind (run row36653Orientation.signs 14 0x61206184648360324051548043805310421032104051318081502150) = box36653_7_gram199_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x61206184648360324051548043805310421032104051318081502150 box36653_7_gram199_run0_eq (box36653_7_gram199_run8_eq)

private def box36653_7_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram199_run8 0 0 0 8 (83614375205027) false).map Grid.toRows)
private def box36653_7_gram199_left : Option (Grid 11) := box36653_7_gram199_leftRows.map Grid.ofRows
private theorem box36653_7_gram199_left_eq : splitChild? row36653Orientation.signs box36653_7_gram199_run8 0 0 0 8 (83614375205027) false = box36653_7_gram199_left := by decide +kernel

private def box36653_7_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram199_run8 0 0 0 8 (83614375205027) true).map Grid.toRows)
private def box36653_7_gram199_right : Option (Grid 11) := box36653_7_gram199_rightRows.map Grid.ofRows
private theorem box36653_7_gram199_right_eq : splitChild? row36653Orientation.signs box36653_7_gram199_run8 0 0 0 8 (83614375205027) true = box36653_7_gram199_right := by decide +kernel

private def box36653_7_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram199_left.bind (run row36653Orientation.signs 8 0x108381623162613232613210618464536582548053804380318082508150))).map Grid.toRows)
private def box36653_7_gram200_run0 : Option (Grid 11) := box36653_7_gram200_run0Rows.map Grid.ofRows
private theorem box36653_7_gram200_run0_eq : (box36653_7_gram199_left.bind (run row36653Orientation.signs 8 0x108381623162613232613210618464536582548053804380318082508150)) = box36653_7_gram200_run0 := by decide +kernel

private def box36653_7_gram200_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram200_run0.bind (run row36653Orientation.signs 7 0x1083816231626132326132106184))).map Grid.toRows)
private def box36653_7_gram200_run8 : Option (Grid 11) := box36653_7_gram200_run8Rows.map Grid.ofRows
private theorem box36653_7_gram200_run8_eq : (box36653_7_gram200_run0.bind (run row36653Orientation.signs 7 0x1083816231626132326132106184)) = box36653_7_gram200_run8 := by decide +kernel

private theorem box36653_7_gram200_run : box36653_7_gram199_left.bind (run row36653Orientation.signs 15 0x108381623162613232613210618464536582548053804380318082508150) = box36653_7_gram200_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x108381623162613232613210618464536582548053804380318082508150 box36653_7_gram200_run0_eq (box36653_7_gram200_run8_eq)

def box36653_7_gram200 : Tree 11 := .close 15 0x108381623162613232613210618464536582548053804380318082508150
private theorem box36653_7_gram200_checked : box36653_7_gram200.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram199_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram200_run (by decide +kernel)

private def box36653_7_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram199_right.bind (run row36653Orientation.signs 8 0x1084406381626152605240518241653154314231432153a84286a384618464314380318082508150))).map Grid.toRows)
private def box36653_7_gram201_run0 : Option (Grid 11) := box36653_7_gram201_run0Rows.map Grid.ofRows
private theorem box36653_7_gram201_run0_eq : (box36653_7_gram199_right.bind (run row36653Orientation.signs 8 0x1084406381626152605240518241653154314231432153a84286a384618464314380318082508150)) = box36653_7_gram201_run0 := by decide +kernel

private def box36653_7_gram201_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram201_run0.bind (run row36653Orientation.signs 8 0x1084406381626152605240518241653154314231432153a8))).map Grid.toRows)
private def box36653_7_gram201_run8 : Option (Grid 11) := box36653_7_gram201_run8Rows.map Grid.ofRows
private theorem box36653_7_gram201_run8_eq : (box36653_7_gram201_run0.bind (run row36653Orientation.signs 8 0x1084406381626152605240518241653154314231432153a8)) = box36653_7_gram201_run8 := by decide +kernel

private def box36653_7_gram201_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram201_run8.bind (run row36653Orientation.signs 4 0x1084406381626152))).map Grid.toRows)
private def box36653_7_gram201_run16 : Option (Grid 11) := box36653_7_gram201_run16Rows.map Grid.ofRows
private theorem box36653_7_gram201_run16_eq : (box36653_7_gram201_run8.bind (run row36653Orientation.signs 4 0x1084406381626152)) = box36653_7_gram201_run16 := by decide +kernel

private theorem box36653_7_gram201_run : box36653_7_gram199_right.bind (run row36653Orientation.signs 20 0x1084406381626152605240518241653154314231432153a84286a384618464314380318082508150) = box36653_7_gram201_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x1084406381626152605240518241653154314231432153a84286a384618464314380318082508150 box36653_7_gram201_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x1084406381626152605240518241653154314231432153a8 box36653_7_gram201_run8_eq (box36653_7_gram201_run16_eq))

def box36653_7_gram201 : Tree 11 := .close 20 0x1084406381626152605240518241653154314231432153a84286a384618464314380318082508150
private theorem box36653_7_gram201_checked : box36653_7_gram201.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram199_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram201_run (by decide +kernel)

def box36653_7_gram199 : Tree 11 := .split 14 0x61206184648360324051548043805310421032104051318081502150 0 8 (83614375205027) box36653_7_gram200 box36653_7_gram201
private theorem box36653_7_gram199_checked : box36653_7_gram199.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram197_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram199_run box36653_7_gram199_left_eq box36653_7_gram199_right_eq box36653_7_gram200_checked box36653_7_gram201_checked

def box36653_7_gram197 : Tree 11 := .split 0 0x0 0 5 (159642561373885) box36653_7_gram198 box36653_7_gram199
private theorem box36653_7_gram197_checked : box36653_7_gram197.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram193_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram197_run box36653_7_gram197_left_eq box36653_7_gram197_right_eq box36653_7_gram198_checked box36653_7_gram199_checked

def box36653_7_gram193 : Tree 11 := .split 0 0x0 5 8 (-121628468289458) box36653_7_gram194 box36653_7_gram197
private theorem box36653_7_gram193_checked : box36653_7_gram193.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram185_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram193_run box36653_7_gram193_left_eq box36653_7_gram193_right_eq box36653_7_gram194_checked box36653_7_gram197_checked

def box36653_7_gram185 : Tree 11 := .split 1 0x2150 0 8 (70943010843551) box36653_7_gram186 box36653_7_gram193
private theorem box36653_7_gram185_checked : box36653_7_gram185.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram184_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram185_run box36653_7_gram185_left_eq box36653_7_gram185_right_eq box36653_7_gram186_checked box36653_7_gram193_checked

private theorem box36653_7_gram202_run : box36653_7_gram184_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram184_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram184_right

private def box36653_7_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram184_right 0 0 0 8 (70943010843551) false).map Grid.toRows)
private def box36653_7_gram202_left : Option (Grid 11) := box36653_7_gram202_leftRows.map Grid.ofRows
private theorem box36653_7_gram202_left_eq : splitChild? row36653Orientation.signs box36653_7_gram184_right 0 0 0 8 (70943010843551) false = box36653_7_gram202_left := by decide +kernel

private def box36653_7_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram184_right 0 0 0 8 (70943010843551) true).map Grid.toRows)
private def box36653_7_gram202_right : Option (Grid 11) := box36653_7_gram202_rightRows.map Grid.ofRows
private theorem box36653_7_gram202_right_eq : splitChild? row36653Orientation.signs box36653_7_gram184_right 0 0 0 8 (70943010843551) true = box36653_7_gram202_right := by decide +kernel

private theorem box36653_7_gram203_run : box36653_7_gram202_left.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram202_left :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram202_left

private def box36653_7_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram202_left 0 0 5 8 (-121628468289458) false).map Grid.toRows)
private def box36653_7_gram203_left : Option (Grid 11) := box36653_7_gram203_leftRows.map Grid.ofRows
private theorem box36653_7_gram203_left_eq : splitChild? row36653Orientation.signs box36653_7_gram202_left 0 0 5 8 (-121628468289458) false = box36653_7_gram203_left := by decide +kernel

private def box36653_7_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram202_left 0 0 5 8 (-121628468289458) true).map Grid.toRows)
private def box36653_7_gram203_right : Option (Grid 11) := box36653_7_gram203_rightRows.map Grid.ofRows
private theorem box36653_7_gram203_right_eq : splitChild? row36653Orientation.signs box36653_7_gram202_left 0 0 5 8 (-121628468289458) true = box36653_7_gram203_right := by decide +kernel

private def box36653_7_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram203_left.bind (run row36653Orientation.signs 7 0x405160526520a052605265a8a285))).map Grid.toRows)
private def box36653_7_gram204_run0 : Option (Grid 11) := box36653_7_gram204_run0Rows.map Grid.ofRows
private theorem box36653_7_gram204_run0_eq : (box36653_7_gram203_left.bind (run row36653Orientation.signs 7 0x405160526520a052605265a8a285)) = box36653_7_gram204_run0 := by decide +kernel

private theorem box36653_7_gram204_run : box36653_7_gram203_left.bind (run row36653Orientation.signs 7 0x405160526520a052605265a8a285) = box36653_7_gram204_run0 :=
  box36653_7_gram204_run0_eq

private def box36653_7_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram204_run0 0 0 0 5 (184985290096838) false).map Grid.toRows)
private def box36653_7_gram204_left : Option (Grid 11) := box36653_7_gram204_leftRows.map Grid.ofRows
private theorem box36653_7_gram204_left_eq : splitChild? row36653Orientation.signs box36653_7_gram204_run0 0 0 0 5 (184985290096838) false = box36653_7_gram204_left := by decide +kernel

private def box36653_7_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram204_run0 0 0 0 5 (184985290096838) true).map Grid.toRows)
private def box36653_7_gram204_right : Option (Grid 11) := box36653_7_gram204_rightRows.map Grid.ofRows
private theorem box36653_7_gram204_right_eq : splitChild? row36653Orientation.signs box36653_7_gram204_run0 0 0 0 5 (184985290096838) true = box36653_7_gram204_right := by decide +kernel

private def box36653_7_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram204_left.bind (run row36653Orientation.signs 8 0x428682656584654342516480438053405410408664a2421040a64286a685a08364a26520421040a6a3864286a685a0836052405164a054804380825065208210a386a685a083a0526052405154808150215065205310))).map Grid.toRows)
private def box36653_7_gram205_run0 : Option (Grid 11) := box36653_7_gram205_run0Rows.map Grid.ofRows
private theorem box36653_7_gram205_run0_eq : (box36653_7_gram204_left.bind (run row36653Orientation.signs 8 0x428682656584654342516480438053405410408664a2421040a64286a685a08364a26520421040a6a3864286a685a0836052405164a054804380825065208210a386a685a083a0526052405154808150215065205310)) = box36653_7_gram205_run0 := by decide +kernel

private def box36653_7_gram205_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram205_run0.bind (run row36653Orientation.signs 8 0x428682656584654342516480438053405410408664a2421040a64286a685a08364a26520421040a6a3864286a685a0836052405164a054804380825065208210a386a685a083))).map Grid.toRows)
private def box36653_7_gram205_run8 : Option (Grid 11) := box36653_7_gram205_run8Rows.map Grid.ofRows
private theorem box36653_7_gram205_run8_eq : (box36653_7_gram205_run0.bind (run row36653Orientation.signs 8 0x428682656584654342516480438053405410408664a2421040a64286a685a08364a26520421040a6a3864286a685a0836052405164a054804380825065208210a386a685a083)) = box36653_7_gram205_run8 := by decide +kernel

private def box36653_7_gram205_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram205_run8.bind (run row36653Orientation.signs 8 0x428682656584654342516480438053405410408664a2421040a64286a685a08364a26520421040a6a3864286a685a0836052405164a0))).map Grid.toRows)
private def box36653_7_gram205_run16 : Option (Grid 11) := box36653_7_gram205_run16Rows.map Grid.ofRows
private theorem box36653_7_gram205_run16_eq : (box36653_7_gram205_run8.bind (run row36653Orientation.signs 8 0x428682656584654342516480438053405410408664a2421040a64286a685a08364a26520421040a6a3864286a685a0836052405164a0)) = box36653_7_gram205_run16 := by decide +kernel

private def box36653_7_gram205_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram205_run16.bind (run row36653Orientation.signs 8 0x428682656584654342516480438053405410408664a2421040a64286a685a08364a265204210))).map Grid.toRows)
private def box36653_7_gram205_run24 : Option (Grid 11) := box36653_7_gram205_run24Rows.map Grid.ofRows
private theorem box36653_7_gram205_run24_eq : (box36653_7_gram205_run16.bind (run row36653Orientation.signs 8 0x428682656584654342516480438053405410408664a2421040a64286a685a08364a265204210)) = box36653_7_gram205_run24 := by decide +kernel

private def box36653_7_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram205_run24.bind (run row36653Orientation.signs 8 0x428682656584654342516480438053405410408664a2))).map Grid.toRows)
private def box36653_7_gram205_run32 : Option (Grid 11) := box36653_7_gram205_run32Rows.map Grid.ofRows
private theorem box36653_7_gram205_run32_eq : (box36653_7_gram205_run24.bind (run row36653Orientation.signs 8 0x428682656584654342516480438053405410408664a2)) = box36653_7_gram205_run32 := by decide +kernel

private def box36653_7_gram205_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram205_run32.bind (run row36653Orientation.signs 3 0x428682656584))).map Grid.toRows)
private def box36653_7_gram205_run40 : Option (Grid 11) := box36653_7_gram205_run40Rows.map Grid.ofRows
private theorem box36653_7_gram205_run40_eq : (box36653_7_gram205_run32.bind (run row36653Orientation.signs 3 0x428682656584)) = box36653_7_gram205_run40 := by decide +kernel

private theorem box36653_7_gram205_run : box36653_7_gram204_left.bind (run row36653Orientation.signs 43 0x428682656584654342516480438053405410408664a2421040a64286a685a08364a26520421040a6a3864286a685a0836052405164a054804380825065208210a386a685a083a0526052405154808150215065205310) = box36653_7_gram205_run40 :=
  run_from_eq row36653Orientation.signs 8 35 0x428682656584654342516480438053405410408664a2421040a64286a685a08364a26520421040a6a3864286a685a0836052405164a054804380825065208210a386a685a083a0526052405154808150215065205310 box36653_7_gram205_run0_eq (run_from_eq row36653Orientation.signs 8 27 0x428682656584654342516480438053405410408664a2421040a64286a685a08364a26520421040a6a3864286a685a0836052405164a054804380825065208210a386a685a083 box36653_7_gram205_run8_eq (run_from_eq row36653Orientation.signs 8 19 0x428682656584654342516480438053405410408664a2421040a64286a685a08364a26520421040a6a3864286a685a0836052405164a0 box36653_7_gram205_run16_eq (run_from_eq row36653Orientation.signs 8 11 0x428682656584654342516480438053405410408664a2421040a64286a685a08364a265204210 box36653_7_gram205_run24_eq (run_from_eq row36653Orientation.signs 8 3 0x428682656584654342516480438053405410408664a2 box36653_7_gram205_run32_eq (box36653_7_gram205_run40_eq)))))

def box36653_7_gram205 : Tree 11 := .close 43 0x428682656584654342516480438053405410408664a2421040a64286a685a08364a26520421040a6a3864286a685a0836052405164a054804380825065208210a386a685a083a0526052405154808150215065205310
private theorem box36653_7_gram205_checked : box36653_7_gram205.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram204_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram205_run (by decide +kernel)

private def box36653_7_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram204_right.bind (run row36653Orientation.signs 8 0x40a6a08364a2421040a64286a685a354a08364a260526520421053a840a64286a685a354a08364a2605240515480438065204286405154806430421043a640a6a685a364a083605240515480438064306520532043a640a6a386a685a0836052405154804380652082103210a386a685408561846052405154803180815021506520))).map Grid.toRows)
private def box36653_7_gram206_run0 : Option (Grid 11) := box36653_7_gram206_run0Rows.map Grid.ofRows
private theorem box36653_7_gram206_run0_eq : (box36653_7_gram204_right.bind (run row36653Orientation.signs 8 0x40a6a08364a2421040a64286a685a354a08364a260526520421053a840a64286a685a354a08364a2605240515480438065204286405154806430421043a640a6a685a364a083605240515480438064306520532043a640a6a386a685a0836052405154804380652082103210a386a685408561846052405154803180815021506520)) = box36653_7_gram206_run0 := by decide +kernel

private def box36653_7_gram206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram206_run0.bind (run row36653Orientation.signs 8 0x40a6a08364a2421040a64286a685a354a08364a260526520421053a840a64286a685a354a08364a2605240515480438065204286405154806430421043a640a6a685a364a083605240515480438064306520532043a640a6a386a685a0836052405154804380652082103210a386a6854085))).map Grid.toRows)
private def box36653_7_gram206_run8 : Option (Grid 11) := box36653_7_gram206_run8Rows.map Grid.ofRows
private theorem box36653_7_gram206_run8_eq : (box36653_7_gram206_run0.bind (run row36653Orientation.signs 8 0x40a6a08364a2421040a64286a685a354a08364a260526520421053a840a64286a685a354a08364a2605240515480438065204286405154806430421043a640a6a685a364a083605240515480438064306520532043a640a6a386a685a0836052405154804380652082103210a386a6854085)) = box36653_7_gram206_run8 := by decide +kernel

private def box36653_7_gram206_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram206_run8.bind (run row36653Orientation.signs 8 0x40a6a08364a2421040a64286a685a354a08364a260526520421053a840a64286a685a354a08364a2605240515480438065204286405154806430421043a640a6a685a364a083605240515480438064306520532043a640a6a386a685a08360524051))).map Grid.toRows)
private def box36653_7_gram206_run16 : Option (Grid 11) := box36653_7_gram206_run16Rows.map Grid.ofRows
private theorem box36653_7_gram206_run16_eq : (box36653_7_gram206_run8.bind (run row36653Orientation.signs 8 0x40a6a08364a2421040a64286a685a354a08364a260526520421053a840a64286a685a354a08364a2605240515480438065204286405154806430421043a640a6a685a364a083605240515480438064306520532043a640a6a386a685a08360524051)) = box36653_7_gram206_run16 := by decide +kernel

private def box36653_7_gram206_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram206_run16.bind (run row36653Orientation.signs 8 0x40a6a08364a2421040a64286a685a354a08364a260526520421053a840a64286a685a354a08364a2605240515480438065204286405154806430421043a640a6a685a364a083605240515480438064306520))).map Grid.toRows)
private def box36653_7_gram206_run24 : Option (Grid 11) := box36653_7_gram206_run24Rows.map Grid.ofRows
private theorem box36653_7_gram206_run24_eq : (box36653_7_gram206_run16.bind (run row36653Orientation.signs 8 0x40a6a08364a2421040a64286a685a354a08364a260526520421053a840a64286a685a354a08364a2605240515480438065204286405154806430421043a640a6a685a364a083605240515480438064306520)) = box36653_7_gram206_run24 := by decide +kernel

private def box36653_7_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram206_run24.bind (run row36653Orientation.signs 8 0x40a6a08364a2421040a64286a685a354a08364a260526520421053a840a64286a685a354a08364a2605240515480438065204286405154806430421043a640a6a685))).map Grid.toRows)
private def box36653_7_gram206_run32 : Option (Grid 11) := box36653_7_gram206_run32Rows.map Grid.ofRows
private theorem box36653_7_gram206_run32_eq : (box36653_7_gram206_run24.bind (run row36653Orientation.signs 8 0x40a6a08364a2421040a64286a685a354a08364a260526520421053a840a64286a685a354a08364a2605240515480438065204286405154806430421043a640a6a685)) = box36653_7_gram206_run32 := by decide +kernel

private def box36653_7_gram206_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram206_run32.bind (run row36653Orientation.signs 8 0x40a6a08364a2421040a64286a685a354a08364a260526520421053a840a64286a685a354a08364a260524051548043806520))).map Grid.toRows)
private def box36653_7_gram206_run40 : Option (Grid 11) := box36653_7_gram206_run40Rows.map Grid.ofRows
private theorem box36653_7_gram206_run40_eq : (box36653_7_gram206_run32.bind (run row36653Orientation.signs 8 0x40a6a08364a2421040a64286a685a354a08364a260526520421053a840a64286a685a354a08364a260524051548043806520)) = box36653_7_gram206_run40 := by decide +kernel

private def box36653_7_gram206_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram206_run40.bind (run row36653Orientation.signs 8 0x40a6a08364a2421040a64286a685a354a08364a260526520421053a840a64286a685))).map Grid.toRows)
private def box36653_7_gram206_run48 : Option (Grid 11) := box36653_7_gram206_run48Rows.map Grid.ofRows
private theorem box36653_7_gram206_run48_eq : (box36653_7_gram206_run40.bind (run row36653Orientation.signs 8 0x40a6a08364a2421040a64286a685a354a08364a260526520421053a840a64286a685)) = box36653_7_gram206_run48 := by decide +kernel

private def box36653_7_gram206_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram206_run48.bind (run row36653Orientation.signs 8 0x40a6a08364a2421040a64286a685a354a083))).map Grid.toRows)
private def box36653_7_gram206_run56 : Option (Grid 11) := box36653_7_gram206_run56Rows.map Grid.ofRows
private theorem box36653_7_gram206_run56_eq : (box36653_7_gram206_run48.bind (run row36653Orientation.signs 8 0x40a6a08364a2421040a64286a685a354a083)) = box36653_7_gram206_run56 := by decide +kernel

private def box36653_7_gram206_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram206_run56.bind (run row36653Orientation.signs 1 0x40a6))).map Grid.toRows)
private def box36653_7_gram206_run64 : Option (Grid 11) := box36653_7_gram206_run64Rows.map Grid.ofRows
private theorem box36653_7_gram206_run64_eq : (box36653_7_gram206_run56.bind (run row36653Orientation.signs 1 0x40a6)) = box36653_7_gram206_run64 := by decide +kernel

private theorem box36653_7_gram206_run : box36653_7_gram204_right.bind (run row36653Orientation.signs 65 0x40a6a08364a2421040a64286a685a354a08364a260526520421053a840a64286a685a354a08364a2605240515480438065204286405154806430421043a640a6a685a364a083605240515480438064306520532043a640a6a386a685a0836052405154804380652082103210a386a685408561846052405154803180815021506520) = box36653_7_gram206_run64 :=
  run_from_eq row36653Orientation.signs 8 57 0x40a6a08364a2421040a64286a685a354a08364a260526520421053a840a64286a685a354a08364a2605240515480438065204286405154806430421043a640a6a685a364a083605240515480438064306520532043a640a6a386a685a0836052405154804380652082103210a386a685408561846052405154803180815021506520 box36653_7_gram206_run0_eq (run_from_eq row36653Orientation.signs 8 49 0x40a6a08364a2421040a64286a685a354a08364a260526520421053a840a64286a685a354a08364a2605240515480438065204286405154806430421043a640a6a685a364a083605240515480438064306520532043a640a6a386a685a0836052405154804380652082103210a386a6854085 box36653_7_gram206_run8_eq (run_from_eq row36653Orientation.signs 8 41 0x40a6a08364a2421040a64286a685a354a08364a260526520421053a840a64286a685a354a08364a2605240515480438065204286405154806430421043a640a6a685a364a083605240515480438064306520532043a640a6a386a685a08360524051 box36653_7_gram206_run16_eq (run_from_eq row36653Orientation.signs 8 33 0x40a6a08364a2421040a64286a685a354a08364a260526520421053a840a64286a685a354a08364a2605240515480438065204286405154806430421043a640a6a685a364a083605240515480438064306520 box36653_7_gram206_run24_eq (run_from_eq row36653Orientation.signs 8 25 0x40a6a08364a2421040a64286a685a354a08364a260526520421053a840a64286a685a354a08364a2605240515480438065204286405154806430421043a640a6a685 box36653_7_gram206_run32_eq (run_from_eq row36653Orientation.signs 8 17 0x40a6a08364a2421040a64286a685a354a08364a260526520421053a840a64286a685a354a08364a260524051548043806520 box36653_7_gram206_run40_eq (run_from_eq row36653Orientation.signs 8 9 0x40a6a08364a2421040a64286a685a354a08364a260526520421053a840a64286a685 box36653_7_gram206_run48_eq (run_from_eq row36653Orientation.signs 8 1 0x40a6a08364a2421040a64286a685a354a083 box36653_7_gram206_run56_eq (box36653_7_gram206_run64_eq))))))))

private def box36653_7_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram206_run64 0 0 0 8 (58271646482075) false).map Grid.toRows)
private def box36653_7_gram206_left : Option (Grid 11) := box36653_7_gram206_leftRows.map Grid.ofRows
private theorem box36653_7_gram206_left_eq : splitChild? row36653Orientation.signs box36653_7_gram206_run64 0 0 0 8 (58271646482075) false = box36653_7_gram206_left := by decide +kernel

private def box36653_7_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram206_run64 0 0 0 8 (58271646482075) true).map Grid.toRows)
private def box36653_7_gram206_right : Option (Grid 11) := box36653_7_gram206_rightRows.map Grid.ofRows
private theorem box36653_7_gram206_right_eq : splitChild? row36653Orientation.signs box36653_7_gram206_run64 0 0 0 8 (58271646482075) true = box36653_7_gram206_right := by decide +kernel

private def box36653_7_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram206_left.bind (run row36653Orientation.signs 8 0x42104286218640866194918460849864816464808250815061208210))).map Grid.toRows)
private def box36653_7_gram207_run0 : Option (Grid 11) := box36653_7_gram207_run0Rows.map Grid.ofRows
private theorem box36653_7_gram207_run0_eq : (box36653_7_gram206_left.bind (run row36653Orientation.signs 8 0x42104286218640866194918460849864816464808250815061208210)) = box36653_7_gram207_run0 := by decide +kernel

private def box36653_7_gram207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram207_run0.bind (run row36653Orientation.signs 6 0x421042862186408661949184))).map Grid.toRows)
private def box36653_7_gram207_run8 : Option (Grid 11) := box36653_7_gram207_run8Rows.map Grid.ofRows
private theorem box36653_7_gram207_run8_eq : (box36653_7_gram207_run0.bind (run row36653Orientation.signs 6 0x421042862186408661949184)) = box36653_7_gram207_run8 := by decide +kernel

private theorem box36653_7_gram207_run : box36653_7_gram206_left.bind (run row36653Orientation.signs 14 0x42104286218640866194918460849864816464808250815061208210) = box36653_7_gram207_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x42104286218640866194918460849864816464808250815061208210 box36653_7_gram207_run0_eq (box36653_7_gram207_run8_eq)

def box36653_7_gram207 : Tree 11 := .close 14 0x42104286218640866194918460849864816464808250815061208210
private theorem box36653_7_gram207_checked : box36653_7_gram207.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram206_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram207_run (by decide +kernel)

private def box36653_7_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram206_right.bind (run row36653Orientation.signs 8 0x50414086608440636052405164316580548043806120))).map Grid.toRows)
private def box36653_7_gram208_run0 : Option (Grid 11) := box36653_7_gram208_run0Rows.map Grid.ofRows
private theorem box36653_7_gram208_run0_eq : (box36653_7_gram206_right.bind (run row36653Orientation.signs 8 0x50414086608440636052405164316580548043806120)) = box36653_7_gram208_run0 := by decide +kernel

private def box36653_7_gram208_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram208_run0.bind (run row36653Orientation.signs 3 0x504140866084))).map Grid.toRows)
private def box36653_7_gram208_run8 : Option (Grid 11) := box36653_7_gram208_run8Rows.map Grid.ofRows
private theorem box36653_7_gram208_run8_eq : (box36653_7_gram208_run0.bind (run row36653Orientation.signs 3 0x504140866084)) = box36653_7_gram208_run8 := by decide +kernel

private theorem box36653_7_gram208_run : box36653_7_gram206_right.bind (run row36653Orientation.signs 11 0x50414086608440636052405164316580548043806120) = box36653_7_gram208_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x50414086608440636052405164316580548043806120 box36653_7_gram208_run0_eq (box36653_7_gram208_run8_eq)

def box36653_7_gram208 : Tree 11 := .close 11 0x50414086608440636052405164316580548043806120
private theorem box36653_7_gram208_checked : box36653_7_gram208.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram206_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram208_run (by decide +kernel)

def box36653_7_gram206 : Tree 11 := .split 65 0x40a6a08364a2421040a64286a685a354a08364a260526520421053a840a64286a685a354a08364a2605240515480438065204286405154806430421043a640a6a685a364a083605240515480438064306520532043a640a6a386a685a0836052405154804380652082103210a386a685408561846052405154803180815021506520 0 8 (58271646482075) box36653_7_gram207 box36653_7_gram208
private theorem box36653_7_gram206_checked : box36653_7_gram206.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram204_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram206_run box36653_7_gram206_left_eq box36653_7_gram206_right_eq box36653_7_gram207_checked box36653_7_gram208_checked

def box36653_7_gram204 : Tree 11 := .split 7 0x405160526520a052605265a8a285 0 5 (184985290096838) box36653_7_gram205 box36653_7_gram206
private theorem box36653_7_gram204_checked : box36653_7_gram204.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram203_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram204_run box36653_7_gram204_left_eq box36653_7_gram204_right_eq box36653_7_gram205_checked box36653_7_gram206_checked

private theorem box36653_7_gram209_run : box36653_7_gram203_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram203_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram203_right

private def box36653_7_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram203_right 0 0 0 5 (184985290096838) false).map Grid.toRows)
private def box36653_7_gram209_left : Option (Grid 11) := box36653_7_gram209_leftRows.map Grid.ofRows
private theorem box36653_7_gram209_left_eq : splitChild? row36653Orientation.signs box36653_7_gram203_right 0 0 0 5 (184985290096838) false = box36653_7_gram209_left := by decide +kernel

private def box36653_7_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram203_right 0 0 0 5 (184985290096838) true).map Grid.toRows)
private def box36653_7_gram209_right : Option (Grid 11) := box36653_7_gram209_rightRows.map Grid.ofRows
private theorem box36653_7_gram209_right_eq : splitChild? row36653Orientation.signs box36653_7_gram203_right 0 0 0 5 (184985290096838) true = box36653_7_gram209_right := by decide +kernel

private def box36653_7_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram209_left.bind (run row36653Orientation.signs 8 0x6120a052531064a8a685a28565823180825081502150))).map Grid.toRows)
private def box36653_7_gram210_run0 : Option (Grid 11) := box36653_7_gram210_run0Rows.map Grid.ofRows
private theorem box36653_7_gram210_run0_eq : (box36653_7_gram209_left.bind (run row36653Orientation.signs 8 0x6120a052531064a8a685a28565823180825081502150)) = box36653_7_gram210_run0 := by decide +kernel

private def box36653_7_gram210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram210_run0.bind (run row36653Orientation.signs 3 0x6120a0525310))).map Grid.toRows)
private def box36653_7_gram210_run8 : Option (Grid 11) := box36653_7_gram210_run8Rows.map Grid.ofRows
private theorem box36653_7_gram210_run8_eq : (box36653_7_gram210_run0.bind (run row36653Orientation.signs 3 0x6120a0525310)) = box36653_7_gram210_run8 := by decide +kernel

private theorem box36653_7_gram210_run : box36653_7_gram209_left.bind (run row36653Orientation.signs 11 0x6120a052531064a8a685a28565823180825081502150) = box36653_7_gram210_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x6120a052531064a8a685a28565823180825081502150 box36653_7_gram210_run0_eq (box36653_7_gram210_run8_eq)

private def box36653_7_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram210_run8 0 0 5 8 (-108957103927982) false).map Grid.toRows)
private def box36653_7_gram210_left : Option (Grid 11) := box36653_7_gram210_leftRows.map Grid.ofRows
private theorem box36653_7_gram210_left_eq : splitChild? row36653Orientation.signs box36653_7_gram210_run8 0 0 5 8 (-108957103927982) false = box36653_7_gram210_left := by decide +kernel

private def box36653_7_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram210_run8 0 0 5 8 (-108957103927982) true).map Grid.toRows)
private def box36653_7_gram210_right : Option (Grid 11) := box36653_7_gram210_rightRows.map Grid.ofRows
private theorem box36653_7_gram210_right_eq : splitChild? row36653Orientation.signs box36653_7_gram210_run8 0 0 5 8 (-108957103927982) true = box36653_7_gram210_right := by decide +kernel

private def box36653_7_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram210_left.bind (run row36653Orientation.signs 8 0x803282613261612060a46184a0836032326164a0a350a685a0856184658240815380318082508150))).map Grid.toRows)
private def box36653_7_gram211_run0 : Option (Grid 11) := box36653_7_gram211_run0Rows.map Grid.ofRows
private theorem box36653_7_gram211_run0_eq : (box36653_7_gram210_left.bind (run row36653Orientation.signs 8 0x803282613261612060a46184a0836032326164a0a350a685a0856184658240815380318082508150)) = box36653_7_gram211_run0 := by decide +kernel

private def box36653_7_gram211_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram211_run0.bind (run row36653Orientation.signs 8 0x803282613261612060a46184a0836032326164a0a350a685))).map Grid.toRows)
private def box36653_7_gram211_run8 : Option (Grid 11) := box36653_7_gram211_run8Rows.map Grid.ofRows
private theorem box36653_7_gram211_run8_eq : (box36653_7_gram211_run0.bind (run row36653Orientation.signs 8 0x803282613261612060a46184a0836032326164a0a350a685)) = box36653_7_gram211_run8 := by decide +kernel

private def box36653_7_gram211_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram211_run8.bind (run row36653Orientation.signs 4 0x8032826132616120))).map Grid.toRows)
private def box36653_7_gram211_run16 : Option (Grid 11) := box36653_7_gram211_run16Rows.map Grid.ofRows
private theorem box36653_7_gram211_run16_eq : (box36653_7_gram211_run8.bind (run row36653Orientation.signs 4 0x8032826132616120)) = box36653_7_gram211_run16 := by decide +kernel

private theorem box36653_7_gram211_run : box36653_7_gram210_left.bind (run row36653Orientation.signs 20 0x803282613261612060a46184a0836032326164a0a350a685a0856184658240815380318082508150) = box36653_7_gram211_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x803282613261612060a46184a0836032326164a0a350a685a0856184658240815380318082508150 box36653_7_gram211_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x803282613261612060a46184a0836032326164a0a350a685 box36653_7_gram211_run8_eq (box36653_7_gram211_run16_eq))

def box36653_7_gram211 : Tree 11 := .close 20 0x803282613261612060a46184a0836032326164a0a350a685a0856184658240815380318082508150
private theorem box36653_7_gram211_checked : box36653_7_gram211.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram210_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram211_run (by decide +kernel)

private def box36653_7_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram210_right.bind (run row36653Orientation.signs 7 0x853053a8a365a685658253808250))).map Grid.toRows)
private def box36653_7_gram212_run0 : Option (Grid 11) := box36653_7_gram212_run0Rows.map Grid.ofRows
private theorem box36653_7_gram212_run0_eq : (box36653_7_gram210_right.bind (run row36653Orientation.signs 7 0x853053a8a365a685658253808250)) = box36653_7_gram212_run0 := by decide +kernel

private theorem box36653_7_gram212_run : box36653_7_gram210_right.bind (run row36653Orientation.signs 7 0x853053a8a365a685658253808250) = box36653_7_gram212_run0 :=
  box36653_7_gram212_run0_eq

def box36653_7_gram212 : Tree 11 := .close 7 0x853053a8a365a685658253808250
private theorem box36653_7_gram212_checked : box36653_7_gram212.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram210_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram212_run (by decide +kernel)

def box36653_7_gram210 : Tree 11 := .split 11 0x6120a052531064a8a685a28565823180825081502150 5 8 (-108957103927982) box36653_7_gram211 box36653_7_gram212
private theorem box36653_7_gram210_checked : box36653_7_gram210.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram209_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram210_run box36653_7_gram210_left_eq box36653_7_gram210_right_eq box36653_7_gram211_checked box36653_7_gram212_checked

private def box36653_7_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram209_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_7_gram213_run0 : Option (Grid 11) := box36653_7_gram213_run0Rows.map Grid.ofRows
private theorem box36653_7_gram213_run0_eq : (box36653_7_gram209_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_7_gram213_run0 := by decide +kernel

private theorem box36653_7_gram213_run : box36653_7_gram209_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_7_gram213_run0 :=
  box36653_7_gram213_run0_eq

private def box36653_7_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram213_run0 0 0 5 8 (-108957103927982) false).map Grid.toRows)
private def box36653_7_gram213_left : Option (Grid 11) := box36653_7_gram213_leftRows.map Grid.ofRows
private theorem box36653_7_gram213_left_eq : splitChild? row36653Orientation.signs box36653_7_gram213_run0 0 0 5 8 (-108957103927982) false = box36653_7_gram213_left := by decide +kernel

private def box36653_7_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram213_run0 0 0 5 8 (-108957103927982) true).map Grid.toRows)
private def box36653_7_gram213_right : Option (Grid 11) := box36653_7_gram213_rightRows.map Grid.ofRows
private theorem box36653_7_gram213_right_eq : splitChild? row36653Orientation.signs box36653_7_gram213_run0 0 0 5 8 (-108957103927982) true = box36653_7_gram213_right := by decide +kernel

private def box36653_7_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram213_left.bind (run row36653Orientation.signs 8 0x42514051548061206032405154805310321031808150))).map Grid.toRows)
private def box36653_7_gram214_run0 : Option (Grid 11) := box36653_7_gram214_run0Rows.map Grid.ofRows
private theorem box36653_7_gram214_run0_eq : (box36653_7_gram213_left.bind (run row36653Orientation.signs 8 0x42514051548061206032405154805310321031808150)) = box36653_7_gram214_run0 := by decide +kernel

private def box36653_7_gram214_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram214_run0.bind (run row36653Orientation.signs 3 0x425140515480))).map Grid.toRows)
private def box36653_7_gram214_run8 : Option (Grid 11) := box36653_7_gram214_run8Rows.map Grid.ofRows
private theorem box36653_7_gram214_run8_eq : (box36653_7_gram214_run0.bind (run row36653Orientation.signs 3 0x425140515480)) = box36653_7_gram214_run8 := by decide +kernel

private theorem box36653_7_gram214_run : box36653_7_gram213_left.bind (run row36653Orientation.signs 11 0x42514051548061206032405154805310321031808150) = box36653_7_gram214_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x42514051548061206032405154805310321031808150 box36653_7_gram214_run0_eq (box36653_7_gram214_run8_eq)

private def box36653_7_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram214_run8 0 0 0 8 (58271646482075) false).map Grid.toRows)
private def box36653_7_gram214_left : Option (Grid 11) := box36653_7_gram214_leftRows.map Grid.ofRows
private theorem box36653_7_gram214_left_eq : splitChild? row36653Orientation.signs box36653_7_gram214_run8 0 0 0 8 (58271646482075) false = box36653_7_gram214_left := by decide +kernel

private def box36653_7_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram214_run8 0 0 0 8 (58271646482075) true).map Grid.toRows)
private def box36653_7_gram214_right : Option (Grid 11) := box36653_7_gram214_rightRows.map Grid.ofRows
private theorem box36653_7_gram214_right_eq : splitChild? row36653Orientation.signs box36653_7_gram214_run8 0 0 0 8 (58271646482075) true = box36653_7_gram214_right := by decide +kernel

private def box36653_7_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram214_left.bind (run row36653Orientation.signs 8 0x6351652163216520612021866184608464536153658240815480538043803280318082508150))).map Grid.toRows)
private def box36653_7_gram215_run0 : Option (Grid 11) := box36653_7_gram215_run0Rows.map Grid.ofRows
private theorem box36653_7_gram215_run0_eq : (box36653_7_gram214_left.bind (run row36653Orientation.signs 8 0x6351652163216520612021866184608464536153658240815480538043803280318082508150)) = box36653_7_gram215_run0 := by decide +kernel

private def box36653_7_gram215_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram215_run0.bind (run row36653Orientation.signs 8 0x63516521632165206120218661846084645361536582))).map Grid.toRows)
private def box36653_7_gram215_run8 : Option (Grid 11) := box36653_7_gram215_run8Rows.map Grid.ofRows
private theorem box36653_7_gram215_run8_eq : (box36653_7_gram215_run0.bind (run row36653Orientation.signs 8 0x63516521632165206120218661846084645361536582)) = box36653_7_gram215_run8 := by decide +kernel

private def box36653_7_gram215_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram215_run8.bind (run row36653Orientation.signs 3 0x635165216321))).map Grid.toRows)
private def box36653_7_gram215_run16 : Option (Grid 11) := box36653_7_gram215_run16Rows.map Grid.ofRows
private theorem box36653_7_gram215_run16_eq : (box36653_7_gram215_run8.bind (run row36653Orientation.signs 3 0x635165216321)) = box36653_7_gram215_run16 := by decide +kernel

private theorem box36653_7_gram215_run : box36653_7_gram214_left.bind (run row36653Orientation.signs 19 0x6351652163216520612021866184608464536153658240815480538043803280318082508150) = box36653_7_gram215_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x6351652163216520612021866184608464536153658240815480538043803280318082508150 box36653_7_gram215_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x63516521632165206120218661846084645361536582 box36653_7_gram215_run8_eq (box36653_7_gram215_run16_eq))

def box36653_7_gram215 : Tree 11 := .close 19 0x6351652163216520612021866184608464536153658240815480538043803280318082508150
private theorem box36653_7_gram215_checked : box36653_7_gram215.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram214_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram215_run (by decide +kernel)

private def box36653_7_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram214_right.bind (run row36653Orientation.signs 8 0x80328261326182414231428621866184645361536582548053804380318082508150))).map Grid.toRows)
private def box36653_7_gram216_run0 : Option (Grid 11) := box36653_7_gram216_run0Rows.map Grid.ofRows
private theorem box36653_7_gram216_run0_eq : (box36653_7_gram214_right.bind (run row36653Orientation.signs 8 0x80328261326182414231428621866184645361536582548053804380318082508150)) = box36653_7_gram216_run0 := by decide +kernel

private def box36653_7_gram216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram216_run0.bind (run row36653Orientation.signs 8 0x803282613261824142314286218661846453))).map Grid.toRows)
private def box36653_7_gram216_run8 : Option (Grid 11) := box36653_7_gram216_run8Rows.map Grid.ofRows
private theorem box36653_7_gram216_run8_eq : (box36653_7_gram216_run0.bind (run row36653Orientation.signs 8 0x803282613261824142314286218661846453)) = box36653_7_gram216_run8 := by decide +kernel

private def box36653_7_gram216_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram216_run8.bind (run row36653Orientation.signs 1 0x8032))).map Grid.toRows)
private def box36653_7_gram216_run16 : Option (Grid 11) := box36653_7_gram216_run16Rows.map Grid.ofRows
private theorem box36653_7_gram216_run16_eq : (box36653_7_gram216_run8.bind (run row36653Orientation.signs 1 0x8032)) = box36653_7_gram216_run16 := by decide +kernel

private theorem box36653_7_gram216_run : box36653_7_gram214_right.bind (run row36653Orientation.signs 17 0x80328261326182414231428621866184645361536582548053804380318082508150) = box36653_7_gram216_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x80328261326182414231428621866184645361536582548053804380318082508150 box36653_7_gram216_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x803282613261824142314286218661846453 box36653_7_gram216_run8_eq (box36653_7_gram216_run16_eq))

def box36653_7_gram216 : Tree 11 := .close 17 0x80328261326182414231428621866184645361536582548053804380318082508150
private theorem box36653_7_gram216_checked : box36653_7_gram216.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram214_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram216_run (by decide +kernel)

def box36653_7_gram214 : Tree 11 := .split 11 0x42514051548061206032405154805310321031808150 0 8 (58271646482075) box36653_7_gram215 box36653_7_gram216
private theorem box36653_7_gram214_checked : box36653_7_gram214.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram213_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram214_run box36653_7_gram214_left_eq box36653_7_gram214_right_eq box36653_7_gram215_checked box36653_7_gram216_checked

private def box36653_7_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram213_right.bind (run row36653Orientation.signs 8 0x318081603160612060a46184a08381626032326164a0a36032606120312060a46184a08360323261405164a06120a085a3656184a052605254a15380531064a8a685a285a1856582318082508150))).map Grid.toRows)
private def box36653_7_gram217_run0 : Option (Grid 11) := box36653_7_gram217_run0Rows.map Grid.ofRows
private theorem box36653_7_gram217_run0_eq : (box36653_7_gram213_right.bind (run row36653Orientation.signs 8 0x318081603160612060a46184a08381626032326164a0a36032606120312060a46184a08360323261405164a06120a085a3656184a052605254a15380531064a8a685a285a1856582318082508150)) = box36653_7_gram217_run0 := by decide +kernel

private def box36653_7_gram217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram217_run0.bind (run row36653Orientation.signs 8 0x318081603160612060a46184a08381626032326164a0a36032606120312060a46184a08360323261405164a06120a085a3656184a052605254a153805310))).map Grid.toRows)
private def box36653_7_gram217_run8 : Option (Grid 11) := box36653_7_gram217_run8Rows.map Grid.ofRows
private theorem box36653_7_gram217_run8_eq : (box36653_7_gram217_run0.bind (run row36653Orientation.signs 8 0x318081603160612060a46184a08381626032326164a0a36032606120312060a46184a08360323261405164a06120a085a3656184a052605254a153805310)) = box36653_7_gram217_run8 := by decide +kernel

private def box36653_7_gram217_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram217_run8.bind (run row36653Orientation.signs 8 0x318081603160612060a46184a08381626032326164a0a36032606120312060a46184a08360323261405164a06120))).map Grid.toRows)
private def box36653_7_gram217_run16 : Option (Grid 11) := box36653_7_gram217_run16Rows.map Grid.ofRows
private theorem box36653_7_gram217_run16_eq : (box36653_7_gram217_run8.bind (run row36653Orientation.signs 8 0x318081603160612060a46184a08381626032326164a0a36032606120312060a46184a08360323261405164a06120)) = box36653_7_gram217_run16 := by decide +kernel

private def box36653_7_gram217_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram217_run16.bind (run row36653Orientation.signs 8 0x318081603160612060a46184a08381626032326164a0a360326061203120))).map Grid.toRows)
private def box36653_7_gram217_run24 : Option (Grid 11) := box36653_7_gram217_run24Rows.map Grid.ofRows
private theorem box36653_7_gram217_run24_eq : (box36653_7_gram217_run16.bind (run row36653Orientation.signs 8 0x318081603160612060a46184a08381626032326164a0a360326061203120)) = box36653_7_gram217_run24 := by decide +kernel

private def box36653_7_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram217_run24.bind (run row36653Orientation.signs 7 0x318081603160612060a46184a083))).map Grid.toRows)
private def box36653_7_gram217_run32 : Option (Grid 11) := box36653_7_gram217_run32Rows.map Grid.ofRows
private theorem box36653_7_gram217_run32_eq : (box36653_7_gram217_run24.bind (run row36653Orientation.signs 7 0x318081603160612060a46184a083)) = box36653_7_gram217_run32 := by decide +kernel

private theorem box36653_7_gram217_run : box36653_7_gram213_right.bind (run row36653Orientation.signs 39 0x318081603160612060a46184a08381626032326164a0a36032606120312060a46184a08360323261405164a06120a085a3656184a052605254a15380531064a8a685a285a1856582318082508150) = box36653_7_gram217_run32 :=
  run_from_eq row36653Orientation.signs 8 31 0x318081603160612060a46184a08381626032326164a0a36032606120312060a46184a08360323261405164a06120a085a3656184a052605254a15380531064a8a685a285a1856582318082508150 box36653_7_gram217_run0_eq (run_from_eq row36653Orientation.signs 8 23 0x318081603160612060a46184a08381626032326164a0a36032606120312060a46184a08360323261405164a06120a085a3656184a052605254a153805310 box36653_7_gram217_run8_eq (run_from_eq row36653Orientation.signs 8 15 0x318081603160612060a46184a08381626032326164a0a36032606120312060a46184a08360323261405164a06120 box36653_7_gram217_run16_eq (run_from_eq row36653Orientation.signs 8 7 0x318081603160612060a46184a08381626032326164a0a360326061203120 box36653_7_gram217_run24_eq (box36653_7_gram217_run32_eq))))

def box36653_7_gram217 : Tree 11 := .close 39 0x318081603160612060a46184a08381626032326164a0a36032606120312060a46184a08360323261405164a06120a085a3656184a052605254a15380531064a8a685a285a1856582318082508150
private theorem box36653_7_gram217_checked : box36653_7_gram217.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram213_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram217_run (by decide +kernel)

def box36653_7_gram213 : Tree 11 := .split 2 0x40512150 5 8 (-108957103927982) box36653_7_gram214 box36653_7_gram217
private theorem box36653_7_gram213_checked : box36653_7_gram213.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram209_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram213_run box36653_7_gram213_left_eq box36653_7_gram213_right_eq box36653_7_gram214_checked box36653_7_gram217_checked

def box36653_7_gram209 : Tree 11 := .split 0 0x0 0 5 (184985290096838) box36653_7_gram210 box36653_7_gram213
private theorem box36653_7_gram209_checked : box36653_7_gram209.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram203_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram209_run box36653_7_gram209_left_eq box36653_7_gram209_right_eq box36653_7_gram210_checked box36653_7_gram213_checked

def box36653_7_gram203 : Tree 11 := .split 0 0x0 5 8 (-121628468289458) box36653_7_gram204 box36653_7_gram209
private theorem box36653_7_gram203_checked : box36653_7_gram203.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram202_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram203_run box36653_7_gram203_left_eq box36653_7_gram203_right_eq box36653_7_gram204_checked box36653_7_gram209_checked

private def box36653_7_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram202_right.bind (run row36653Orientation.signs 3 0x405154804051))).map Grid.toRows)
private def box36653_7_gram218_run0 : Option (Grid 11) := box36653_7_gram218_run0Rows.map Grid.ofRows
private theorem box36653_7_gram218_run0_eq : (box36653_7_gram202_right.bind (run row36653Orientation.signs 3 0x405154804051)) = box36653_7_gram218_run0 := by decide +kernel

private theorem box36653_7_gram218_run : box36653_7_gram202_right.bind (run row36653Orientation.signs 3 0x405154804051) = box36653_7_gram218_run0 :=
  box36653_7_gram218_run0_eq

private def box36653_7_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram218_run0 0 0 5 8 (-121628468289458) false).map Grid.toRows)
private def box36653_7_gram218_left : Option (Grid 11) := box36653_7_gram218_leftRows.map Grid.ofRows
private theorem box36653_7_gram218_left_eq : splitChild? row36653Orientation.signs box36653_7_gram218_run0 0 0 5 8 (-121628468289458) false = box36653_7_gram218_left := by decide +kernel

private def box36653_7_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram218_run0 0 0 5 8 (-121628468289458) true).map Grid.toRows)
private def box36653_7_gram218_right : Option (Grid 11) := box36653_7_gram218_rightRows.map Grid.ofRows
private theorem box36653_7_gram218_right_eq : splitChild? row36653Orientation.signs box36653_7_gram218_run0 0 0 5 8 (-121628468289458) true = box36653_7_gram218_right := by decide +kernel

private def box36653_7_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram218_left.bind (run row36653Orientation.signs 8 0x504140864063605243806430652065a843a6a685a6436052405154804380652040856052405165805480))).map Grid.toRows)
private def box36653_7_gram219_run0 : Option (Grid 11) := box36653_7_gram219_run0Rows.map Grid.ofRows
private theorem box36653_7_gram219_run0_eq : (box36653_7_gram218_left.bind (run row36653Orientation.signs 8 0x504140864063605243806430652065a843a6a685a6436052405154804380652040856052405165805480)) = box36653_7_gram219_run0 := by decide +kernel

private def box36653_7_gram219_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram219_run0.bind (run row36653Orientation.signs 8 0x504140864063605243806430652065a843a6a685a64360524051))).map Grid.toRows)
private def box36653_7_gram219_run8 : Option (Grid 11) := box36653_7_gram219_run8Rows.map Grid.ofRows
private theorem box36653_7_gram219_run8_eq : (box36653_7_gram219_run0.bind (run row36653Orientation.signs 8 0x504140864063605243806430652065a843a6a685a64360524051)) = box36653_7_gram219_run8 := by decide +kernel

private def box36653_7_gram219_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram219_run8.bind (run row36653Orientation.signs 5 0x50414086406360524380))).map Grid.toRows)
private def box36653_7_gram219_run16 : Option (Grid 11) := box36653_7_gram219_run16Rows.map Grid.ofRows
private theorem box36653_7_gram219_run16_eq : (box36653_7_gram219_run8.bind (run row36653Orientation.signs 5 0x50414086406360524380)) = box36653_7_gram219_run16 := by decide +kernel

private theorem box36653_7_gram219_run : box36653_7_gram218_left.bind (run row36653Orientation.signs 21 0x504140864063605243806430652065a843a6a685a6436052405154804380652040856052405165805480) = box36653_7_gram219_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x504140864063605243806430652065a843a6a685a6436052405154804380652040856052405165805480 box36653_7_gram219_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x504140864063605243806430652065a843a6a685a64360524051 box36653_7_gram219_run8_eq (box36653_7_gram219_run16_eq))

def box36653_7_gram219 : Tree 11 := .close 21 0x504140864063605243806430652065a843a6a685a6436052405154804380652040856052405165805480
private theorem box36653_7_gram219_checked : box36653_7_gram219.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram218_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram219_run (by decide +kernel)

private theorem box36653_7_gram220_run : box36653_7_gram218_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram218_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram218_right

private def box36653_7_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram218_right 0 0 0 5 (184985290096838) false).map Grid.toRows)
private def box36653_7_gram220_left : Option (Grid 11) := box36653_7_gram220_leftRows.map Grid.ofRows
private theorem box36653_7_gram220_left_eq : splitChild? row36653Orientation.signs box36653_7_gram218_right 0 0 0 5 (184985290096838) false = box36653_7_gram220_left := by decide +kernel

private def box36653_7_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram218_right 0 0 0 5 (184985290096838) true).map Grid.toRows)
private def box36653_7_gram220_right : Option (Grid 11) := box36653_7_gram220_rightRows.map Grid.ofRows
private theorem box36653_7_gram220_right_eq : splitChild? row36653Orientation.signs box36653_7_gram218_right 0 0 0 5 (184985290096838) true = box36653_7_gram220_right := by decide +kernel

private def box36653_7_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram220_left.bind (run row36653Orientation.signs 8 0x61846483405154804380326061206032405154803210425140515480318081502150))).map Grid.toRows)
private def box36653_7_gram221_run0 : Option (Grid 11) := box36653_7_gram221_run0Rows.map Grid.ofRows
private theorem box36653_7_gram221_run0_eq : (box36653_7_gram220_left.bind (run row36653Orientation.signs 8 0x61846483405154804380326061206032405154803210425140515480318081502150)) = box36653_7_gram221_run0 := by decide +kernel

private def box36653_7_gram221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram221_run0.bind (run row36653Orientation.signs 8 0x618464834051548043803260612060324051))).map Grid.toRows)
private def box36653_7_gram221_run8 : Option (Grid 11) := box36653_7_gram221_run8Rows.map Grid.ofRows
private theorem box36653_7_gram221_run8_eq : (box36653_7_gram221_run0.bind (run row36653Orientation.signs 8 0x618464834051548043803260612060324051)) = box36653_7_gram221_run8 := by decide +kernel

private def box36653_7_gram221_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram221_run8.bind (run row36653Orientation.signs 1 0x6184))).map Grid.toRows)
private def box36653_7_gram221_run16 : Option (Grid 11) := box36653_7_gram221_run16Rows.map Grid.ofRows
private theorem box36653_7_gram221_run16_eq : (box36653_7_gram221_run8.bind (run row36653Orientation.signs 1 0x6184)) = box36653_7_gram221_run16 := by decide +kernel

private theorem box36653_7_gram221_run : box36653_7_gram220_left.bind (run row36653Orientation.signs 17 0x61846483405154804380326061206032405154803210425140515480318081502150) = box36653_7_gram221_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x61846483405154804380326061206032405154803210425140515480318081502150 box36653_7_gram221_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x618464834051548043803260612060324051 box36653_7_gram221_run8_eq (box36653_7_gram221_run16_eq))

private def box36653_7_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram221_run16 0 0 0 8 (83614375205027) false).map Grid.toRows)
private def box36653_7_gram221_left : Option (Grid 11) := box36653_7_gram221_leftRows.map Grid.ofRows
private theorem box36653_7_gram221_left_eq : splitChild? row36653Orientation.signs box36653_7_gram221_run16 0 0 0 8 (83614375205027) false = box36653_7_gram221_left := by decide +kernel

private def box36653_7_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram221_run16 0 0 0 8 (83614375205027) true).map Grid.toRows)
private def box36653_7_gram221_right : Option (Grid 11) := box36653_7_gram221_rightRows.map Grid.ofRows
private theorem box36653_7_gram221_right_eq : splitChild? row36653Orientation.signs box36653_7_gram221_run16 0 0 0 8 (83614375205027) true = box36653_7_gram221_right := by decide +kernel

private def box36653_7_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram221_left.bind (run row36653Orientation.signs 8 0x3210218681a561a5a685618431848263a64365828162a1423261824165316431423143214380326061204286618460323261405164315480538043805310a28561846483405154804380318082508150))).map Grid.toRows)
private def box36653_7_gram222_run0 : Option (Grid 11) := box36653_7_gram222_run0Rows.map Grid.ofRows
private theorem box36653_7_gram222_run0_eq : (box36653_7_gram221_left.bind (run row36653Orientation.signs 8 0x3210218681a561a5a685618431848263a64365828162a1423261824165316431423143214380326061204286618460323261405164315480538043805310a28561846483405154804380318082508150)) = box36653_7_gram222_run0 := by decide +kernel

private def box36653_7_gram222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram222_run0.bind (run row36653Orientation.signs 8 0x3210218681a561a5a685618431848263a64365828162a1423261824165316431423143214380326061204286618460323261405164315480538043805310a285))).map Grid.toRows)
private def box36653_7_gram222_run8 : Option (Grid 11) := box36653_7_gram222_run8Rows.map Grid.ofRows
private theorem box36653_7_gram222_run8_eq : (box36653_7_gram222_run0.bind (run row36653Orientation.signs 8 0x3210218681a561a5a685618431848263a64365828162a1423261824165316431423143214380326061204286618460323261405164315480538043805310a285)) = box36653_7_gram222_run8 := by decide +kernel

private def box36653_7_gram222_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram222_run8.bind (run row36653Orientation.signs 8 0x3210218681a561a5a685618431848263a64365828162a142326182416531643142314321438032606120428661846032))).map Grid.toRows)
private def box36653_7_gram222_run16 : Option (Grid 11) := box36653_7_gram222_run16Rows.map Grid.ofRows
private theorem box36653_7_gram222_run16_eq : (box36653_7_gram222_run8.bind (run row36653Orientation.signs 8 0x3210218681a561a5a685618431848263a64365828162a142326182416531643142314321438032606120428661846032)) = box36653_7_gram222_run16 := by decide +kernel

private def box36653_7_gram222_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram222_run16.bind (run row36653Orientation.signs 8 0x3210218681a561a5a685618431848263a64365828162a1423261824165316431))).map Grid.toRows)
private def box36653_7_gram222_run24 : Option (Grid 11) := box36653_7_gram222_run24Rows.map Grid.ofRows
private theorem box36653_7_gram222_run24_eq : (box36653_7_gram222_run16.bind (run row36653Orientation.signs 8 0x3210218681a561a5a685618431848263a64365828162a1423261824165316431)) = box36653_7_gram222_run24 := by decide +kernel

private def box36653_7_gram222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram222_run24.bind (run row36653Orientation.signs 8 0x3210218681a561a5a685618431848263))).map Grid.toRows)
private def box36653_7_gram222_run32 : Option (Grid 11) := box36653_7_gram222_run32Rows.map Grid.ofRows
private theorem box36653_7_gram222_run32_eq : (box36653_7_gram222_run24.bind (run row36653Orientation.signs 8 0x3210218681a561a5a685618431848263)) = box36653_7_gram222_run32 := by decide +kernel

private theorem box36653_7_gram222_run : box36653_7_gram221_left.bind (run row36653Orientation.signs 40 0x3210218681a561a5a685618431848263a64365828162a1423261824165316431423143214380326061204286618460323261405164315480538043805310a28561846483405154804380318082508150) = box36653_7_gram222_run32 :=
  run_from_eq row36653Orientation.signs 8 32 0x3210218681a561a5a685618431848263a64365828162a1423261824165316431423143214380326061204286618460323261405164315480538043805310a28561846483405154804380318082508150 box36653_7_gram222_run0_eq (run_from_eq row36653Orientation.signs 8 24 0x3210218681a561a5a685618431848263a64365828162a1423261824165316431423143214380326061204286618460323261405164315480538043805310a285 box36653_7_gram222_run8_eq (run_from_eq row36653Orientation.signs 8 16 0x3210218681a561a5a685618431848263a64365828162a142326182416531643142314321438032606120428661846032 box36653_7_gram222_run16_eq (run_from_eq row36653Orientation.signs 8 8 0x3210218681a561a5a685618431848263a64365828162a1423261824165316431 box36653_7_gram222_run24_eq (box36653_7_gram222_run32_eq))))

def box36653_7_gram222 : Tree 11 := .close 40 0x3210218681a561a5a685618431848263a64365828162a1423261824165316431423143214380326061204286618460323261405164315480538043805310a28561846483405154804380318082508150
private theorem box36653_7_gram222_checked : box36653_7_gram222.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram221_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram222_run (by decide +kernel)

private def box36653_7_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram221_right.bind (run row36653Orientation.signs 8 0x408660844063605240516531643154314321531053a84286a384618464314380318082508150))).map Grid.toRows)
private def box36653_7_gram223_run0 : Option (Grid 11) := box36653_7_gram223_run0Rows.map Grid.ofRows
private theorem box36653_7_gram223_run0_eq : (box36653_7_gram221_right.bind (run row36653Orientation.signs 8 0x408660844063605240516531643154314321531053a84286a384618464314380318082508150)) = box36653_7_gram223_run0 := by decide +kernel

private def box36653_7_gram223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram223_run0.bind (run row36653Orientation.signs 8 0x408660844063605240516531643154314321531053a8))).map Grid.toRows)
private def box36653_7_gram223_run8 : Option (Grid 11) := box36653_7_gram223_run8Rows.map Grid.ofRows
private theorem box36653_7_gram223_run8_eq : (box36653_7_gram223_run0.bind (run row36653Orientation.signs 8 0x408660844063605240516531643154314321531053a8)) = box36653_7_gram223_run8 := by decide +kernel

private def box36653_7_gram223_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram223_run8.bind (run row36653Orientation.signs 3 0x408660844063))).map Grid.toRows)
private def box36653_7_gram223_run16 : Option (Grid 11) := box36653_7_gram223_run16Rows.map Grid.ofRows
private theorem box36653_7_gram223_run16_eq : (box36653_7_gram223_run8.bind (run row36653Orientation.signs 3 0x408660844063)) = box36653_7_gram223_run16 := by decide +kernel

private theorem box36653_7_gram223_run : box36653_7_gram221_right.bind (run row36653Orientation.signs 19 0x408660844063605240516531643154314321531053a84286a384618464314380318082508150) = box36653_7_gram223_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x408660844063605240516531643154314321531053a84286a384618464314380318082508150 box36653_7_gram223_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x408660844063605240516531643154314321531053a8 box36653_7_gram223_run8_eq (box36653_7_gram223_run16_eq))

def box36653_7_gram223 : Tree 11 := .close 19 0x408660844063605240516531643154314321531053a84286a384618464314380318082508150
private theorem box36653_7_gram223_checked : box36653_7_gram223.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram221_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram223_run (by decide +kernel)

def box36653_7_gram221 : Tree 11 := .split 17 0x61846483405154804380326061206032405154803210425140515480318081502150 0 8 (83614375205027) box36653_7_gram222 box36653_7_gram223
private theorem box36653_7_gram221_checked : box36653_7_gram221.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram220_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram221_run box36653_7_gram221_left_eq box36653_7_gram221_right_eq box36653_7_gram222_checked box36653_7_gram223_checked

private def box36653_7_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram220_right.bind (run row36653Orientation.signs 8 0xa38461206032405154804380532032104251318081502150))).map Grid.toRows)
private def box36653_7_gram224_run0 : Option (Grid 11) := box36653_7_gram224_run0Rows.map Grid.ofRows
private theorem box36653_7_gram224_run0_eq : (box36653_7_gram220_right.bind (run row36653Orientation.signs 8 0xa38461206032405154804380532032104251318081502150)) = box36653_7_gram224_run0 := by decide +kernel

private def box36653_7_gram224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram224_run0.bind (run row36653Orientation.signs 4 0xa384612060324051))).map Grid.toRows)
private def box36653_7_gram224_run8 : Option (Grid 11) := box36653_7_gram224_run8Rows.map Grid.ofRows
private theorem box36653_7_gram224_run8_eq : (box36653_7_gram224_run0.bind (run row36653Orientation.signs 4 0xa384612060324051)) = box36653_7_gram224_run8 := by decide +kernel

private theorem box36653_7_gram224_run : box36653_7_gram220_right.bind (run row36653Orientation.signs 12 0xa38461206032405154804380532032104251318081502150) = box36653_7_gram224_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa38461206032405154804380532032104251318081502150 box36653_7_gram224_run0_eq (box36653_7_gram224_run8_eq)

private def box36653_7_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram224_run8 0 0 0 8 (83614375205027) false).map Grid.toRows)
private def box36653_7_gram224_left : Option (Grid 11) := box36653_7_gram224_leftRows.map Grid.ofRows
private theorem box36653_7_gram224_left_eq : splitChild? row36653Orientation.signs box36653_7_gram224_run8 0 0 0 8 (83614375205027) false = box36653_7_gram224_left := by decide +kernel

private def box36653_7_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram224_run8 0 0 0 8 (83614375205027) true).map Grid.toRows)
private def box36653_7_gram224_right : Option (Grid 11) := box36653_7_gram224_rightRows.map Grid.ofRows
private theorem box36653_7_gram224_right_eq : splitChild? row36653Orientation.signs box36653_7_gram224_run8 0 0 0 8 (83614375205027) true = box36653_7_gram224_right := by decide +kernel

private def box36653_7_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram224_left.bind (run row36653Orientation.signs 8 0x40866084406360524052405165316431543143216520612053a842866184a354605264315431423143805320321065a861846453a6434051543153804380318082508150))).map Grid.toRows)
private def box36653_7_gram225_run0 : Option (Grid 11) := box36653_7_gram225_run0Rows.map Grid.ofRows
private theorem box36653_7_gram225_run0_eq : (box36653_7_gram224_left.bind (run row36653Orientation.signs 8 0x40866084406360524052405165316431543143216520612053a842866184a354605264315431423143805320321065a861846453a6434051543153804380318082508150)) = box36653_7_gram225_run0 := by decide +kernel

private def box36653_7_gram225_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram225_run0.bind (run row36653Orientation.signs 8 0x40866084406360524052405165316431543143216520612053a842866184a354605264315431423143805320321065a861846453))).map Grid.toRows)
private def box36653_7_gram225_run8 : Option (Grid 11) := box36653_7_gram225_run8Rows.map Grid.ofRows
private theorem box36653_7_gram225_run8_eq : (box36653_7_gram225_run0.bind (run row36653Orientation.signs 8 0x40866084406360524052405165316431543143216520612053a842866184a354605264315431423143805320321065a861846453)) = box36653_7_gram225_run8 := by decide +kernel

private def box36653_7_gram225_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram225_run8.bind (run row36653Orientation.signs 8 0x40866084406360524052405165316431543143216520612053a842866184a35460526431))).map Grid.toRows)
private def box36653_7_gram225_run16 : Option (Grid 11) := box36653_7_gram225_run16Rows.map Grid.ofRows
private theorem box36653_7_gram225_run16_eq : (box36653_7_gram225_run8.bind (run row36653Orientation.signs 8 0x40866084406360524052405165316431543143216520612053a842866184a35460526431)) = box36653_7_gram225_run16 := by decide +kernel

private def box36653_7_gram225_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram225_run16.bind (run row36653Orientation.signs 8 0x4086608440636052405240516531643154314321))).map Grid.toRows)
private def box36653_7_gram225_run24 : Option (Grid 11) := box36653_7_gram225_run24Rows.map Grid.ofRows
private theorem box36653_7_gram225_run24_eq : (box36653_7_gram225_run16.bind (run row36653Orientation.signs 8 0x4086608440636052405240516531643154314321)) = box36653_7_gram225_run24 := by decide +kernel

private def box36653_7_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram225_run24.bind (run row36653Orientation.signs 2 0x40866084))).map Grid.toRows)
private def box36653_7_gram225_run32 : Option (Grid 11) := box36653_7_gram225_run32Rows.map Grid.ofRows
private theorem box36653_7_gram225_run32_eq : (box36653_7_gram225_run24.bind (run row36653Orientation.signs 2 0x40866084)) = box36653_7_gram225_run32 := by decide +kernel

private theorem box36653_7_gram225_run : box36653_7_gram224_left.bind (run row36653Orientation.signs 34 0x40866084406360524052405165316431543143216520612053a842866184a354605264315431423143805320321065a861846453a6434051543153804380318082508150) = box36653_7_gram225_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x40866084406360524052405165316431543143216520612053a842866184a354605264315431423143805320321065a861846453a6434051543153804380318082508150 box36653_7_gram225_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x40866084406360524052405165316431543143216520612053a842866184a354605264315431423143805320321065a861846453 box36653_7_gram225_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x40866084406360524052405165316431543143216520612053a842866184a35460526431 box36653_7_gram225_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x4086608440636052405240516531643154314321 box36653_7_gram225_run24_eq (box36653_7_gram225_run32_eq))))

def box36653_7_gram225 : Tree 11 := .close 34 0x40866084406360524052405165316431543143216520612053a842866184a354605264315431423143805320321065a861846453a6434051543153804380318082508150
private theorem box36653_7_gram225_checked : box36653_7_gram225.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram224_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram225_run (by decide +kernel)

private def box36653_7_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram224_right.bind (run row36653Orientation.signs 8 0x4086608440636453605240515431438065205320321065a8a64360524051543165805380438031808150))).map Grid.toRows)
private def box36653_7_gram226_run0 : Option (Grid 11) := box36653_7_gram226_run0Rows.map Grid.ofRows
private theorem box36653_7_gram226_run0_eq : (box36653_7_gram224_right.bind (run row36653Orientation.signs 8 0x4086608440636453605240515431438065205320321065a8a64360524051543165805380438031808150)) = box36653_7_gram226_run0 := by decide +kernel

private def box36653_7_gram226_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram226_run0.bind (run row36653Orientation.signs 8 0x4086608440636453605240515431438065205320321065a8a643))).map Grid.toRows)
private def box36653_7_gram226_run8 : Option (Grid 11) := box36653_7_gram226_run8Rows.map Grid.ofRows
private theorem box36653_7_gram226_run8_eq : (box36653_7_gram226_run0.bind (run row36653Orientation.signs 8 0x4086608440636453605240515431438065205320321065a8a643)) = box36653_7_gram226_run8 := by decide +kernel

private def box36653_7_gram226_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram226_run8.bind (run row36653Orientation.signs 5 0x40866084406364536052))).map Grid.toRows)
private def box36653_7_gram226_run16 : Option (Grid 11) := box36653_7_gram226_run16Rows.map Grid.ofRows
private theorem box36653_7_gram226_run16_eq : (box36653_7_gram226_run8.bind (run row36653Orientation.signs 5 0x40866084406364536052)) = box36653_7_gram226_run16 := by decide +kernel

private theorem box36653_7_gram226_run : box36653_7_gram224_right.bind (run row36653Orientation.signs 21 0x4086608440636453605240515431438065205320321065a8a64360524051543165805380438031808150) = box36653_7_gram226_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x4086608440636453605240515431438065205320321065a8a64360524051543165805380438031808150 box36653_7_gram226_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x4086608440636453605240515431438065205320321065a8a643 box36653_7_gram226_run8_eq (box36653_7_gram226_run16_eq))

def box36653_7_gram226 : Tree 11 := .close 21 0x4086608440636453605240515431438065205320321065a8a64360524051543165805380438031808150
private theorem box36653_7_gram226_checked : box36653_7_gram226.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram224_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram226_run (by decide +kernel)

def box36653_7_gram224 : Tree 11 := .split 12 0xa38461206032405154804380532032104251318081502150 0 8 (83614375205027) box36653_7_gram225 box36653_7_gram226
private theorem box36653_7_gram224_checked : box36653_7_gram224.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram220_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram224_run box36653_7_gram224_left_eq box36653_7_gram224_right_eq box36653_7_gram225_checked box36653_7_gram226_checked

def box36653_7_gram220 : Tree 11 := .split 0 0x0 0 5 (184985290096838) box36653_7_gram221 box36653_7_gram224
private theorem box36653_7_gram220_checked : box36653_7_gram220.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram218_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram220_run box36653_7_gram220_left_eq box36653_7_gram220_right_eq box36653_7_gram221_checked box36653_7_gram224_checked

def box36653_7_gram218 : Tree 11 := .split 3 0x405154804051 5 8 (-121628468289458) box36653_7_gram219 box36653_7_gram220
private theorem box36653_7_gram218_checked : box36653_7_gram218.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram202_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram218_run box36653_7_gram218_left_eq box36653_7_gram218_right_eq box36653_7_gram219_checked box36653_7_gram220_checked

def box36653_7_gram202 : Tree 11 := .split 0 0x0 0 8 (70943010843551) box36653_7_gram203 box36653_7_gram218
private theorem box36653_7_gram202_checked : box36653_7_gram202.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram184_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram202_run box36653_7_gram202_left_eq box36653_7_gram202_right_eq box36653_7_gram203_checked box36653_7_gram218_checked

def box36653_7_gram184 : Tree 11 := .split 0 0x0 0 5 (172313925735362) box36653_7_gram185 box36653_7_gram202
private theorem box36653_7_gram184_checked : box36653_7_gram184.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram178_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram184_run box36653_7_gram184_left_eq box36653_7_gram184_right_eq box36653_7_gram185_checked box36653_7_gram202_checked

def box36653_7_gram178 : Tree 11 := .split 1 0xa083 5 8 (-146971197012410) box36653_7_gram179 box36653_7_gram184
theorem box36653_7_gram178_checked : box36653_7_gram178.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram158_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram178_run box36653_7_gram178_left_eq box36653_7_gram178_right_eq box36653_7_gram179_checked box36653_7_gram184_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
