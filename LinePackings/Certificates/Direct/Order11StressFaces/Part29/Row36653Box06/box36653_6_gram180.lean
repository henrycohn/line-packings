module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box06.Bounds

/-! # Gram checks for row 36653 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_6_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram160_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_6_gram180_run0 : Option (Grid 11) := box36653_6_gram180_run0Rows.map Grid.ofRows
private theorem box36653_6_gram180_run0_eq : (box36653_6_gram160_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_6_gram180_run0 := by decide +kernel

private theorem box36653_6_gram180_run : box36653_6_gram160_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_6_gram180_run0 :=
  box36653_6_gram180_run0_eq

private def box36653_6_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram180_run0 0 0 5 8 (-146347924167766) false).map Grid.toRows)
private def box36653_6_gram180_left : Option (Grid 11) := box36653_6_gram180_leftRows.map Grid.ofRows
private theorem box36653_6_gram180_left_eq : splitChild? row36653Orientation.signs box36653_6_gram180_run0 0 0 5 8 (-146347924167766) false = box36653_6_gram180_left := by decide +kernel

private def box36653_6_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram180_run0 0 0 5 8 (-146347924167766) true).map Grid.toRows)
private def box36653_6_gram180_right : Option (Grid 11) := box36653_6_gram180_rightRows.map Grid.ofRows
private theorem box36653_6_gram180_right_eq : splitChild? row36653Orientation.signs box36653_6_gram180_run0 0 0 5 8 (-146347924167766) true = box36653_6_gram180_right := by decide +kernel

private def box36653_6_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram180_left.bind (run row36653Orientation.signs 8 0x60526520a2856052405165a854a882a5))).map Grid.toRows)
private def box36653_6_gram181_run0 : Option (Grid 11) := box36653_6_gram181_run0Rows.map Grid.ofRows
private theorem box36653_6_gram181_run0_eq : (box36653_6_gram180_left.bind (run row36653Orientation.signs 8 0x60526520a2856052405165a854a882a5)) = box36653_6_gram181_run0 := by decide +kernel

private theorem box36653_6_gram181_run : box36653_6_gram180_left.bind (run row36653Orientation.signs 8 0x60526520a2856052405165a854a882a5) = box36653_6_gram181_run0 :=
  box36653_6_gram181_run0_eq

private def box36653_6_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram181_run0 0 0 0 5 (171787356780042) false).map Grid.toRows)
private def box36653_6_gram181_left : Option (Grid 11) := box36653_6_gram181_leftRows.map Grid.ofRows
private theorem box36653_6_gram181_left_eq : splitChild? row36653Orientation.signs box36653_6_gram181_run0 0 0 0 5 (171787356780042) false = box36653_6_gram181_left := by decide +kernel

private def box36653_6_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram181_run0 0 0 0 5 (171787356780042) true).map Grid.toRows)
private def box36653_6_gram181_right : Option (Grid 11) := box36653_6_gram181_rightRows.map Grid.ofRows
private theorem box36653_6_gram181_right_eq : splitChild? row36653Orientation.signs box36653_6_gram181_run0 0 0 0 5 (171787356780042) true = box36653_6_gram181_right := by decide +kernel

private def box36653_6_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram181_left.bind (run row36653Orientation.signs 8 0x50415460645065405410408664a040a6a68560526520a0526052))).map Grid.toRows)
private def box36653_6_gram182_run0 : Option (Grid 11) := box36653_6_gram182_run0Rows.map Grid.ofRows
private theorem box36653_6_gram182_run0_eq : (box36653_6_gram181_left.bind (run row36653Orientation.signs 8 0x50415460645065405410408664a040a6a68560526520a0526052)) = box36653_6_gram182_run0 := by decide +kernel

private def box36653_6_gram182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram182_run0.bind (run row36653Orientation.signs 5 0x50415460645065405410))).map Grid.toRows)
private def box36653_6_gram182_run8 : Option (Grid 11) := box36653_6_gram182_run8Rows.map Grid.ofRows
private theorem box36653_6_gram182_run8_eq : (box36653_6_gram182_run0.bind (run row36653Orientation.signs 5 0x50415460645065405410)) = box36653_6_gram182_run8 := by decide +kernel

private theorem box36653_6_gram182_run : box36653_6_gram181_left.bind (run row36653Orientation.signs 13 0x50415460645065405410408664a040a6a68560526520a0526052) = box36653_6_gram182_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x50415460645065405410408664a040a6a68560526520a0526052 box36653_6_gram182_run0_eq (box36653_6_gram182_run8_eq)

def box36653_6_gram182 : Tree 11 := .close 13 0x50415460645065405410408664a040a6a68560526520a0526052
private theorem box36653_6_gram182_checked : box36653_6_gram182.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram181_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram182_run (by decide +kernel)

private def box36653_6_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram181_right.bind (run row36653Orientation.signs 8 0x546065406430541040866453605240515480438053606520408560524051548065205320))).map Grid.toRows)
private def box36653_6_gram183_run0 : Option (Grid 11) := box36653_6_gram183_run0Rows.map Grid.ofRows
private theorem box36653_6_gram183_run0_eq : (box36653_6_gram181_right.bind (run row36653Orientation.signs 8 0x546065406430541040866453605240515480438053606520408560524051548065205320)) = box36653_6_gram183_run0 := by decide +kernel

private def box36653_6_gram183_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram183_run0.bind (run row36653Orientation.signs 8 0x5460654064305410408664536052405154804380))).map Grid.toRows)
private def box36653_6_gram183_run8 : Option (Grid 11) := box36653_6_gram183_run8Rows.map Grid.ofRows
private theorem box36653_6_gram183_run8_eq : (box36653_6_gram183_run0.bind (run row36653Orientation.signs 8 0x5460654064305410408664536052405154804380)) = box36653_6_gram183_run8 := by decide +kernel

private def box36653_6_gram183_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram183_run8.bind (run row36653Orientation.signs 2 0x54606540))).map Grid.toRows)
private def box36653_6_gram183_run16 : Option (Grid 11) := box36653_6_gram183_run16Rows.map Grid.ofRows
private theorem box36653_6_gram183_run16_eq : (box36653_6_gram183_run8.bind (run row36653Orientation.signs 2 0x54606540)) = box36653_6_gram183_run16 := by decide +kernel

private theorem box36653_6_gram183_run : box36653_6_gram181_right.bind (run row36653Orientation.signs 18 0x546065406430541040866453605240515480438053606520408560524051548065205320) = box36653_6_gram183_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x546065406430541040866453605240515480438053606520408560524051548065205320 box36653_6_gram183_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x5460654064305410408664536052405154804380 box36653_6_gram183_run8_eq (box36653_6_gram183_run16_eq))

def box36653_6_gram183 : Tree 11 := .close 18 0x546065406430541040866453605240515480438053606520408560524051548065205320
private theorem box36653_6_gram183_checked : box36653_6_gram183.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram181_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram183_run (by decide +kernel)

def box36653_6_gram181 : Tree 11 := .split 8 0x60526520a2856052405165a854a882a5 0 5 (171787356780042) box36653_6_gram182 box36653_6_gram183
private theorem box36653_6_gram181_checked : box36653_6_gram181.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram180_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram181_run box36653_6_gram181_left_eq box36653_6_gram181_right_eq box36653_6_gram182_checked box36653_6_gram183_checked

private theorem box36653_6_gram184_run : box36653_6_gram180_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram180_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram180_right

private def box36653_6_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram180_right 0 0 0 5 (171787356780042) false).map Grid.toRows)
private def box36653_6_gram184_left : Option (Grid 11) := box36653_6_gram184_leftRows.map Grid.ofRows
private theorem box36653_6_gram184_left_eq : splitChild? row36653Orientation.signs box36653_6_gram180_right 0 0 0 5 (171787356780042) false = box36653_6_gram184_left := by decide +kernel

private def box36653_6_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram180_right 0 0 0 5 (171787356780042) true).map Grid.toRows)
private def box36653_6_gram184_right : Option (Grid 11) := box36653_6_gram184_rightRows.map Grid.ofRows
private theorem box36653_6_gram184_right_eq : splitChild? row36653Orientation.signs box36653_6_gram180_right 0 0 0 5 (171787356780042) true = box36653_6_gram184_right := by decide +kernel

private def box36653_6_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram184_left.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_6_gram185_run0 : Option (Grid 11) := box36653_6_gram185_run0Rows.map Grid.ofRows
private theorem box36653_6_gram185_run0_eq : (box36653_6_gram184_left.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_6_gram185_run0 := by decide +kernel

private theorem box36653_6_gram185_run : box36653_6_gram184_left.bind (run row36653Orientation.signs 2 0x40512150) = box36653_6_gram185_run0 :=
  box36653_6_gram185_run0_eq

private def box36653_6_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram185_run0 0 0 0 8 (70029626330934) false).map Grid.toRows)
private def box36653_6_gram185_left : Option (Grid 11) := box36653_6_gram185_leftRows.map Grid.ofRows
private theorem box36653_6_gram185_left_eq : splitChild? row36653Orientation.signs box36653_6_gram185_run0 0 0 0 8 (70029626330934) false = box36653_6_gram185_left := by decide +kernel

private def box36653_6_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram185_run0 0 0 0 8 (70029626330934) true).map Grid.toRows)
private def box36653_6_gram185_right : Option (Grid 11) := box36653_6_gram185_rightRows.map Grid.ofRows
private theorem box36653_6_gram185_right_eq : splitChild? row36653Orientation.signs box36653_6_gram185_run0 0 0 0 8 (70029626330934) true = box36653_6_gram185_right := by decide +kernel

private def box36653_6_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram185_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_6_gram186_run0 : Option (Grid 11) := box36653_6_gram186_run0Rows.map Grid.ofRows
private theorem box36653_6_gram186_run0_eq : (box36653_6_gram185_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_6_gram186_run0 := by decide +kernel

private theorem box36653_6_gram186_run : box36653_6_gram185_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_6_gram186_run0 :=
  box36653_6_gram186_run0_eq

private def box36653_6_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram186_run0 0 0 5 8 (-120908491555489) false).map Grid.toRows)
private def box36653_6_gram186_left : Option (Grid 11) := box36653_6_gram186_leftRows.map Grid.ofRows
private theorem box36653_6_gram186_left_eq : splitChild? row36653Orientation.signs box36653_6_gram186_run0 0 0 5 8 (-120908491555489) false = box36653_6_gram186_left := by decide +kernel

private def box36653_6_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram186_run0 0 0 5 8 (-120908491555489) true).map Grid.toRows)
private def box36653_6_gram186_right : Option (Grid 11) := box36653_6_gram186_rightRows.map Grid.ofRows
private theorem box36653_6_gram186_right_eq : splitChild? row36653Orientation.signs box36653_6_gram186_run0 0 0 5 8 (-120908491555489) true = box36653_6_gram186_right := by decide +kernel

private def box36653_6_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram186_left.bind (run row36653Orientation.signs 8 0x64a0a685605265206120a0526052405165a854a8a285))).map Grid.toRows)
private def box36653_6_gram187_run0 : Option (Grid 11) := box36653_6_gram187_run0Rows.map Grid.ofRows
private theorem box36653_6_gram187_run0_eq : (box36653_6_gram186_left.bind (run row36653Orientation.signs 8 0x64a0a685605265206120a0526052405165a854a8a285)) = box36653_6_gram187_run0 := by decide +kernel

private def box36653_6_gram187_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram187_run0.bind (run row36653Orientation.signs 3 0x64a0a6856052))).map Grid.toRows)
private def box36653_6_gram187_run8 : Option (Grid 11) := box36653_6_gram187_run8Rows.map Grid.ofRows
private theorem box36653_6_gram187_run8_eq : (box36653_6_gram187_run0.bind (run row36653Orientation.signs 3 0x64a0a6856052)) = box36653_6_gram187_run8 := by decide +kernel

private theorem box36653_6_gram187_run : box36653_6_gram186_left.bind (run row36653Orientation.signs 11 0x64a0a685605265206120a0526052405165a854a8a285) = box36653_6_gram187_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x64a0a685605265206120a0526052405165a854a8a285 box36653_6_gram187_run0_eq (box36653_6_gram187_run8_eq)

private def box36653_6_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram187_run8 0 0 0 5 (159067640473903) false).map Grid.toRows)
private def box36653_6_gram187_left : Option (Grid 11) := box36653_6_gram187_leftRows.map Grid.ofRows
private theorem box36653_6_gram187_left_eq : splitChild? row36653Orientation.signs box36653_6_gram187_run8 0 0 0 5 (159067640473903) false = box36653_6_gram187_left := by decide +kernel

private def box36653_6_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram187_run8 0 0 0 5 (159067640473903) true).map Grid.toRows)
private def box36653_6_gram187_right : Option (Grid 11) := box36653_6_gram187_rightRows.map Grid.ofRows
private theorem box36653_6_gram187_right_eq : splitChild? row36653Orientation.signs box36653_6_gram187_run8 0 0 0 5 (159067640473903) true = box36653_6_gram187_right := by decide +kernel

private def box36653_6_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram187_left.bind (run row36653Orientation.signs 8 0x60516521602165806180612065106184658260528250815021506520))).map Grid.toRows)
private def box36653_6_gram188_run0 : Option (Grid 11) := box36653_6_gram188_run0Rows.map Grid.ofRows
private theorem box36653_6_gram188_run0_eq : (box36653_6_gram187_left.bind (run row36653Orientation.signs 8 0x60516521602165806180612065106184658260528250815021506520)) = box36653_6_gram188_run0 := by decide +kernel

private def box36653_6_gram188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram188_run0.bind (run row36653Orientation.signs 6 0x605165216021658061806120))).map Grid.toRows)
private def box36653_6_gram188_run8 : Option (Grid 11) := box36653_6_gram188_run8Rows.map Grid.ofRows
private theorem box36653_6_gram188_run8_eq : (box36653_6_gram188_run0.bind (run row36653Orientation.signs 6 0x605165216021658061806120)) = box36653_6_gram188_run8 := by decide +kernel

private theorem box36653_6_gram188_run : box36653_6_gram187_left.bind (run row36653Orientation.signs 14 0x60516521602165806180612065106184658260528250815021506520) = box36653_6_gram188_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x60516521602165806180612065106184658260528250815021506520 box36653_6_gram188_run0_eq (box36653_6_gram188_run8_eq)

def box36653_6_gram188 : Tree 11 := .close 14 0x60516521602165806180612065106184658260528250815021506520
private theorem box36653_6_gram188_checked : box36653_6_gram188.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram187_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram188_run (by decide +kernel)

private def box36653_6_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram187_right.bind (run row36653Orientation.signs 8 0x1086618481626052618061206510618460528250815021506520))).map Grid.toRows)
private def box36653_6_gram189_run0 : Option (Grid 11) := box36653_6_gram189_run0Rows.map Grid.ofRows
private theorem box36653_6_gram189_run0_eq : (box36653_6_gram187_right.bind (run row36653Orientation.signs 8 0x1086618481626052618061206510618460528250815021506520)) = box36653_6_gram189_run0 := by decide +kernel

private def box36653_6_gram189_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram189_run0.bind (run row36653Orientation.signs 5 0x10866184816260526180))).map Grid.toRows)
private def box36653_6_gram189_run8 : Option (Grid 11) := box36653_6_gram189_run8Rows.map Grid.ofRows
private theorem box36653_6_gram189_run8_eq : (box36653_6_gram189_run0.bind (run row36653Orientation.signs 5 0x10866184816260526180)) = box36653_6_gram189_run8 := by decide +kernel

private theorem box36653_6_gram189_run : box36653_6_gram187_right.bind (run row36653Orientation.signs 13 0x1086618481626052618061206510618460528250815021506520) = box36653_6_gram189_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x1086618481626052618061206510618460528250815021506520 box36653_6_gram189_run0_eq (box36653_6_gram189_run8_eq)

def box36653_6_gram189 : Tree 11 := .close 13 0x1086618481626052618061206510618460528250815021506520
private theorem box36653_6_gram189_checked : box36653_6_gram189.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram187_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram189_run (by decide +kernel)

def box36653_6_gram187 : Tree 11 := .split 11 0x64a0a685605265206120a0526052405165a854a8a285 0 5 (159067640473903) box36653_6_gram188 box36653_6_gram189
private theorem box36653_6_gram187_checked : box36653_6_gram187.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram186_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram187_run box36653_6_gram187_left_eq box36653_6_gram187_right_eq box36653_6_gram188_checked box36653_6_gram189_checked

private def box36653_6_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram186_right.bind (run row36653Orientation.signs 5 0xa052a285318082508150))).map Grid.toRows)
private def box36653_6_gram190_run0 : Option (Grid 11) := box36653_6_gram190_run0Rows.map Grid.ofRows
private theorem box36653_6_gram190_run0_eq : (box36653_6_gram186_right.bind (run row36653Orientation.signs 5 0xa052a285318082508150)) = box36653_6_gram190_run0 := by decide +kernel

private theorem box36653_6_gram190_run : box36653_6_gram186_right.bind (run row36653Orientation.signs 5 0xa052a285318082508150) = box36653_6_gram190_run0 :=
  box36653_6_gram190_run0_eq

private def box36653_6_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram190_run0 0 0 0 5 (159067640473903) false).map Grid.toRows)
private def box36653_6_gram190_left : Option (Grid 11) := box36653_6_gram190_leftRows.map Grid.ofRows
private theorem box36653_6_gram190_left_eq : splitChild? row36653Orientation.signs box36653_6_gram190_run0 0 0 0 5 (159067640473903) false = box36653_6_gram190_left := by decide +kernel

private def box36653_6_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram190_run0 0 0 0 5 (159067640473903) true).map Grid.toRows)
private def box36653_6_gram190_right : Option (Grid 11) := box36653_6_gram190_rightRows.map Grid.ofRows
private theorem box36653_6_gram190_right_eq : splitChild? row36653Orientation.signs box36653_6_gram190_run0 0 0 0 5 (159067640473903) true = box36653_6_gram190_right := by decide +kernel

private def box36653_6_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram190_left.bind (run row36653Orientation.signs 7 0x80a5a083a386a685a08565828250))).map Grid.toRows)
private def box36653_6_gram191_run0 : Option (Grid 11) := box36653_6_gram191_run0Rows.map Grid.ofRows
private theorem box36653_6_gram191_run0_eq : (box36653_6_gram190_left.bind (run row36653Orientation.signs 7 0x80a5a083a386a685a08565828250)) = box36653_6_gram191_run0 := by decide +kernel

private theorem box36653_6_gram191_run : box36653_6_gram190_left.bind (run row36653Orientation.signs 7 0x80a5a083a386a685a08565828250) = box36653_6_gram191_run0 :=
  box36653_6_gram191_run0_eq

def box36653_6_gram191 : Tree 11 := .close 7 0x80a5a083a386a685a08565828250
private theorem box36653_6_gram191_checked : box36653_6_gram191.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram190_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram191_run (by decide +kernel)

private def box36653_6_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram190_right.bind (run row36653Orientation.signs 8 0x853053a8a365a6856582538082505310))).map Grid.toRows)
private def box36653_6_gram192_run0 : Option (Grid 11) := box36653_6_gram192_run0Rows.map Grid.ofRows
private theorem box36653_6_gram192_run0_eq : (box36653_6_gram190_right.bind (run row36653Orientation.signs 8 0x853053a8a365a6856582538082505310)) = box36653_6_gram192_run0 := by decide +kernel

private theorem box36653_6_gram192_run : box36653_6_gram190_right.bind (run row36653Orientation.signs 8 0x853053a8a365a6856582538082505310) = box36653_6_gram192_run0 :=
  box36653_6_gram192_run0_eq

def box36653_6_gram192 : Tree 11 := .close 8 0x853053a8a365a6856582538082505310
private theorem box36653_6_gram192_checked : box36653_6_gram192.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram190_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram192_run (by decide +kernel)

def box36653_6_gram190 : Tree 11 := .split 5 0xa052a285318082508150 0 5 (159067640473903) box36653_6_gram191 box36653_6_gram192
private theorem box36653_6_gram190_checked : box36653_6_gram190.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram186_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram190_run box36653_6_gram190_left_eq box36653_6_gram190_right_eq box36653_6_gram191_checked box36653_6_gram192_checked

def box36653_6_gram186 : Tree 11 := .split 1 0xa083 5 8 (-120908491555489) box36653_6_gram187 box36653_6_gram190
private theorem box36653_6_gram186_checked : box36653_6_gram186.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram185_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram186_run box36653_6_gram186_left_eq box36653_6_gram186_right_eq box36653_6_gram187_checked box36653_6_gram190_checked

private def box36653_6_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram185_right.bind (run row36653Orientation.signs 3 0xa083a3844380))).map Grid.toRows)
private def box36653_6_gram193_run0 : Option (Grid 11) := box36653_6_gram193_run0Rows.map Grid.ofRows
private theorem box36653_6_gram193_run0_eq : (box36653_6_gram185_right.bind (run row36653Orientation.signs 3 0xa083a3844380)) = box36653_6_gram193_run0 := by decide +kernel

private theorem box36653_6_gram193_run : box36653_6_gram185_right.bind (run row36653Orientation.signs 3 0xa083a3844380) = box36653_6_gram193_run0 :=
  box36653_6_gram193_run0_eq

private def box36653_6_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram193_run0 0 0 5 8 (-120908491555489) false).map Grid.toRows)
private def box36653_6_gram193_left : Option (Grid 11) := box36653_6_gram193_leftRows.map Grid.ofRows
private theorem box36653_6_gram193_left_eq : splitChild? row36653Orientation.signs box36653_6_gram193_run0 0 0 5 8 (-120908491555489) false = box36653_6_gram193_left := by decide +kernel

private def box36653_6_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram193_run0 0 0 5 8 (-120908491555489) true).map Grid.toRows)
private def box36653_6_gram193_right : Option (Grid 11) := box36653_6_gram193_rightRows.map Grid.ofRows
private theorem box36653_6_gram193_right_eq : splitChild? row36653Orientation.signs box36653_6_gram193_run0 0 0 5 8 (-120908491555489) true = box36653_6_gram193_right := by decide +kernel

private def box36653_6_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram193_left.bind (run row36653Orientation.signs 8 0xa364605264a043806120a68565206052405154806520a05260524051548065a8a285))).map Grid.toRows)
private def box36653_6_gram194_run0 : Option (Grid 11) := box36653_6_gram194_run0Rows.map Grid.ofRows
private theorem box36653_6_gram194_run0_eq : (box36653_6_gram193_left.bind (run row36653Orientation.signs 8 0xa364605264a043806120a68565206052405154806520a05260524051548065a8a285)) = box36653_6_gram194_run0 := by decide +kernel

private def box36653_6_gram194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram194_run0.bind (run row36653Orientation.signs 8 0xa364605264a043806120a685652060524051))).map Grid.toRows)
private def box36653_6_gram194_run8 : Option (Grid 11) := box36653_6_gram194_run8Rows.map Grid.ofRows
private theorem box36653_6_gram194_run8_eq : (box36653_6_gram194_run0.bind (run row36653Orientation.signs 8 0xa364605264a043806120a685652060524051)) = box36653_6_gram194_run8 := by decide +kernel

private def box36653_6_gram194_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram194_run8.bind (run row36653Orientation.signs 1 0xa364))).map Grid.toRows)
private def box36653_6_gram194_run16 : Option (Grid 11) := box36653_6_gram194_run16Rows.map Grid.ofRows
private theorem box36653_6_gram194_run16_eq : (box36653_6_gram194_run8.bind (run row36653Orientation.signs 1 0xa364)) = box36653_6_gram194_run16 := by decide +kernel

private theorem box36653_6_gram194_run : box36653_6_gram193_left.bind (run row36653Orientation.signs 17 0xa364605264a043806120a68565206052405154806520a05260524051548065a8a285) = box36653_6_gram194_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0xa364605264a043806120a68565206052405154806520a05260524051548065a8a285 box36653_6_gram194_run0_eq (run_from_eq row36653Orientation.signs 8 1 0xa364605264a043806120a685652060524051 box36653_6_gram194_run8_eq (box36653_6_gram194_run16_eq))

private def box36653_6_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram194_run16 0 0 0 5 (159067640473903) false).map Grid.toRows)
private def box36653_6_gram194_left : Option (Grid 11) := box36653_6_gram194_leftRows.map Grid.ofRows
private theorem box36653_6_gram194_left_eq : splitChild? row36653Orientation.signs box36653_6_gram194_run16 0 0 0 5 (159067640473903) false = box36653_6_gram194_left := by decide +kernel

private def box36653_6_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram194_run16 0 0 0 5 (159067640473903) true).map Grid.toRows)
private def box36653_6_gram194_right : Option (Grid 11) := box36653_6_gram194_rightRows.map Grid.ofRows
private theorem box36653_6_gram194_right_eq : splitChild? row36653Orientation.signs box36653_6_gram194_run16 0 0 0 5 (159067640473903) true = box36653_6_gram194_right := by decide +kernel

private def box36653_6_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram194_left.bind (run row36653Orientation.signs 8 0x4086605264a065106184a083a05260528150))).map Grid.toRows)
private def box36653_6_gram195_run0 : Option (Grid 11) := box36653_6_gram195_run0Rows.map Grid.ofRows
private theorem box36653_6_gram195_run0_eq : (box36653_6_gram194_left.bind (run row36653Orientation.signs 8 0x4086605264a065106184a083a05260528150)) = box36653_6_gram195_run0 := by decide +kernel

private def box36653_6_gram195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram195_run0.bind (run row36653Orientation.signs 1 0x4086))).map Grid.toRows)
private def box36653_6_gram195_run8 : Option (Grid 11) := box36653_6_gram195_run8Rows.map Grid.ofRows
private theorem box36653_6_gram195_run8_eq : (box36653_6_gram195_run0.bind (run row36653Orientation.signs 1 0x4086)) = box36653_6_gram195_run8 := by decide +kernel

private theorem box36653_6_gram195_run : box36653_6_gram194_left.bind (run row36653Orientation.signs 9 0x4086605264a065106184a083a05260528150) = box36653_6_gram195_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x4086605264a065106184a083a05260528150 box36653_6_gram195_run0_eq (box36653_6_gram195_run8_eq)

def box36653_6_gram195 : Tree 11 := .close 9 0x4086605264a065106184a083a05260528150
private theorem box36653_6_gram195_checked : box36653_6_gram195.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram194_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram195_run (by decide +kernel)

private def box36653_6_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram194_right.bind (run row36653Orientation.signs 8 0x408660a4a054a083a6436052405164a04380a3606520541065a840a6a685a054a643a0526052405154804380652040a6a685a285a08360524051548082506520))).map Grid.toRows)
private def box36653_6_gram196_run0 : Option (Grid 11) := box36653_6_gram196_run0Rows.map Grid.ofRows
private theorem box36653_6_gram196_run0_eq : (box36653_6_gram194_right.bind (run row36653Orientation.signs 8 0x408660a4a054a083a6436052405164a04380a3606520541065a840a6a685a054a643a0526052405154804380652040a6a685a285a08360524051548082506520)) = box36653_6_gram196_run0 := by decide +kernel

private def box36653_6_gram196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram196_run0.bind (run row36653Orientation.signs 8 0x408660a4a054a083a6436052405164a04380a3606520541065a840a6a685a054a643a0526052405154804380652040a6))).map Grid.toRows)
private def box36653_6_gram196_run8 : Option (Grid 11) := box36653_6_gram196_run8Rows.map Grid.ofRows
private theorem box36653_6_gram196_run8_eq : (box36653_6_gram196_run0.bind (run row36653Orientation.signs 8 0x408660a4a054a083a6436052405164a04380a3606520541065a840a6a685a054a643a0526052405154804380652040a6)) = box36653_6_gram196_run8 := by decide +kernel

private def box36653_6_gram196_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram196_run8.bind (run row36653Orientation.signs 8 0x408660a4a054a083a6436052405164a04380a3606520541065a840a6a685a054))).map Grid.toRows)
private def box36653_6_gram196_run16 : Option (Grid 11) := box36653_6_gram196_run16Rows.map Grid.ofRows
private theorem box36653_6_gram196_run16_eq : (box36653_6_gram196_run8.bind (run row36653Orientation.signs 8 0x408660a4a054a083a6436052405164a04380a3606520541065a840a6a685a054)) = box36653_6_gram196_run16 := by decide +kernel

private def box36653_6_gram196_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram196_run16.bind (run row36653Orientation.signs 8 0x408660a4a054a083a6436052405164a0))).map Grid.toRows)
private def box36653_6_gram196_run24 : Option (Grid 11) := box36653_6_gram196_run24Rows.map Grid.ofRows
private theorem box36653_6_gram196_run24_eq : (box36653_6_gram196_run16.bind (run row36653Orientation.signs 8 0x408660a4a054a083a6436052405164a0)) = box36653_6_gram196_run24 := by decide +kernel

private theorem box36653_6_gram196_run : box36653_6_gram194_right.bind (run row36653Orientation.signs 32 0x408660a4a054a083a6436052405164a04380a3606520541065a840a6a685a054a643a0526052405154804380652040a6a685a285a08360524051548082506520) = box36653_6_gram196_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0x408660a4a054a083a6436052405164a04380a3606520541065a840a6a685a054a643a0526052405154804380652040a6a685a285a08360524051548082506520 box36653_6_gram196_run0_eq (run_from_eq row36653Orientation.signs 8 16 0x408660a4a054a083a6436052405164a04380a3606520541065a840a6a685a054a643a0526052405154804380652040a6 box36653_6_gram196_run8_eq (run_from_eq row36653Orientation.signs 8 8 0x408660a4a054a083a6436052405164a04380a3606520541065a840a6a685a054 box36653_6_gram196_run16_eq (box36653_6_gram196_run24_eq)))

def box36653_6_gram196 : Tree 11 := .close 32 0x408660a4a054a083a6436052405164a04380a3606520541065a840a6a685a054a643a0526052405154804380652040a6a685a285a08360524051548082506520
private theorem box36653_6_gram196_checked : box36653_6_gram196.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram194_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram196_run (by decide +kernel)

def box36653_6_gram194 : Tree 11 := .split 17 0xa364605264a043806120a68565206052405154806520a05260524051548065a8a285 0 5 (159067640473903) box36653_6_gram195 box36653_6_gram196
private theorem box36653_6_gram194_checked : box36653_6_gram194.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram193_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram194_run box36653_6_gram194_left_eq box36653_6_gram194_right_eq box36653_6_gram195_checked box36653_6_gram196_checked

private theorem box36653_6_gram197_run : box36653_6_gram193_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram193_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram193_right

private def box36653_6_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram193_right 0 0 0 5 (159067640473903) false).map Grid.toRows)
private def box36653_6_gram197_left : Option (Grid 11) := box36653_6_gram197_leftRows.map Grid.ofRows
private theorem box36653_6_gram197_left_eq : splitChild? row36653Orientation.signs box36653_6_gram193_right 0 0 0 5 (159067640473903) false = box36653_6_gram197_left := by decide +kernel

private def box36653_6_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram193_right 0 0 0 5 (159067640473903) true).map Grid.toRows)
private def box36653_6_gram197_right : Option (Grid 11) := box36653_6_gram197_rightRows.map Grid.ofRows
private theorem box36653_6_gram197_right_eq : splitChild? row36653Orientation.signs box36653_6_gram193_right 0 0 0 5 (159067640473903) true = box36653_6_gram197_right := by decide +kernel

private def box36653_6_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram197_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a364a0524380a685a285658240518250))).map Grid.toRows)
private def box36653_6_gram198_run0 : Option (Grid 11) := box36653_6_gram198_run0Rows.map Grid.ofRows
private theorem box36653_6_gram198_run0_eq : (box36653_6_gram197_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a364a0524380a685a285658240518250)) = box36653_6_gram198_run0 := by decide +kernel

private def box36653_6_gram198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram198_run0.bind (run row36653Orientation.signs 4 0x80a5a083a340a085))).map Grid.toRows)
private def box36653_6_gram198_run8 : Option (Grid 11) := box36653_6_gram198_run8Rows.map Grid.ofRows
private theorem box36653_6_gram198_run8_eq : (box36653_6_gram198_run0.bind (run row36653Orientation.signs 4 0x80a5a083a340a085)) = box36653_6_gram198_run8 := by decide +kernel

private theorem box36653_6_gram198_run : box36653_6_gram197_left.bind (run row36653Orientation.signs 12 0x80a5a083a340a085a364a0524380a685a285658240518250) = box36653_6_gram198_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x80a5a083a340a085a364a0524380a685a285658240518250 box36653_6_gram198_run0_eq (box36653_6_gram198_run8_eq)

def box36653_6_gram198 : Tree 11 := .close 12 0x80a5a083a340a085a364a0524380a685a285658240518250
private theorem box36653_6_gram198_checked : box36653_6_gram198.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram197_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram198_run (by decide +kernel)

private def box36653_6_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram197_right.bind (run row36653Orientation.signs 8 0x61206184648360324051548053104210321040515480318081502150))).map Grid.toRows)
private def box36653_6_gram199_run0 : Option (Grid 11) := box36653_6_gram199_run0Rows.map Grid.ofRows
private theorem box36653_6_gram199_run0_eq : (box36653_6_gram197_right.bind (run row36653Orientation.signs 8 0x61206184648360324051548053104210321040515480318081502150)) = box36653_6_gram199_run0 := by decide +kernel

private def box36653_6_gram199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram199_run0.bind (run row36653Orientation.signs 6 0x612061846483603240515480))).map Grid.toRows)
private def box36653_6_gram199_run8 : Option (Grid 11) := box36653_6_gram199_run8Rows.map Grid.ofRows
private theorem box36653_6_gram199_run8_eq : (box36653_6_gram199_run0.bind (run row36653Orientation.signs 6 0x612061846483603240515480)) = box36653_6_gram199_run8 := by decide +kernel

private theorem box36653_6_gram199_run : box36653_6_gram197_right.bind (run row36653Orientation.signs 14 0x61206184648360324051548053104210321040515480318081502150) = box36653_6_gram199_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x61206184648360324051548053104210321040515480318081502150 box36653_6_gram199_run0_eq (box36653_6_gram199_run8_eq)

private def box36653_6_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram199_run8 0 0 0 8 (82749342637072) false).map Grid.toRows)
private def box36653_6_gram199_left : Option (Grid 11) := box36653_6_gram199_leftRows.map Grid.ofRows
private theorem box36653_6_gram199_left_eq : splitChild? row36653Orientation.signs box36653_6_gram199_run8 0 0 0 8 (82749342637072) false = box36653_6_gram199_left := by decide +kernel

private def box36653_6_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram199_run8 0 0 0 8 (82749342637072) true).map Grid.toRows)
private def box36653_6_gram199_right : Option (Grid 11) := box36653_6_gram199_rightRows.map Grid.ofRows
private theorem box36653_6_gram199_right_eq : splitChild? row36653Orientation.signs box36653_6_gram199_run8 0 0 0 8 (82749342637072) true = box36653_6_gram199_right := by decide +kernel

private def box36653_6_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram199_left.bind (run row36653Orientation.signs 8 0x316261323210618464536582548053804380318082508150))).map Grid.toRows)
private def box36653_6_gram200_run0 : Option (Grid 11) := box36653_6_gram200_run0Rows.map Grid.ofRows
private theorem box36653_6_gram200_run0_eq : (box36653_6_gram199_left.bind (run row36653Orientation.signs 8 0x316261323210618464536582548053804380318082508150)) = box36653_6_gram200_run0 := by decide +kernel

private def box36653_6_gram200_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram200_run0.bind (run row36653Orientation.signs 4 0x3162613232106184))).map Grid.toRows)
private def box36653_6_gram200_run8 : Option (Grid 11) := box36653_6_gram200_run8Rows.map Grid.ofRows
private theorem box36653_6_gram200_run8_eq : (box36653_6_gram200_run0.bind (run row36653Orientation.signs 4 0x3162613232106184)) = box36653_6_gram200_run8 := by decide +kernel

private theorem box36653_6_gram200_run : box36653_6_gram199_left.bind (run row36653Orientation.signs 12 0x316261323210618464536582548053804380318082508150) = box36653_6_gram200_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x316261323210618464536582548053804380318082508150 box36653_6_gram200_run0_eq (box36653_6_gram200_run8_eq)

def box36653_6_gram200 : Tree 11 := .close 12 0x316261323210618464536582548053804380318082508150
private theorem box36653_6_gram200_checked : box36653_6_gram200.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram199_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram200_run (by decide +kernel)

private def box36653_6_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram199_right.bind (run row36653Orientation.signs 8 0x81646453615381436582816231626152314282415431423143214380321065a853a84286a3846184a64365824081643153804380318082508150))).map Grid.toRows)
private def box36653_6_gram201_run0 : Option (Grid 11) := box36653_6_gram201_run0Rows.map Grid.ofRows
private theorem box36653_6_gram201_run0_eq : (box36653_6_gram199_right.bind (run row36653Orientation.signs 8 0x81646453615381436582816231626152314282415431423143214380321065a853a84286a3846184a64365824081643153804380318082508150)) = box36653_6_gram201_run0 := by decide +kernel

private def box36653_6_gram201_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram201_run0.bind (run row36653Orientation.signs 8 0x81646453615381436582816231626152314282415431423143214380321065a853a84286a3846184a643))).map Grid.toRows)
private def box36653_6_gram201_run8 : Option (Grid 11) := box36653_6_gram201_run8Rows.map Grid.ofRows
private theorem box36653_6_gram201_run8_eq : (box36653_6_gram201_run0.bind (run row36653Orientation.signs 8 0x81646453615381436582816231626152314282415431423143214380321065a853a84286a3846184a643)) = box36653_6_gram201_run8 := by decide +kernel

private def box36653_6_gram201_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram201_run8.bind (run row36653Orientation.signs 8 0x8164645361538143658281623162615231428241543142314321))).map Grid.toRows)
private def box36653_6_gram201_run16 : Option (Grid 11) := box36653_6_gram201_run16Rows.map Grid.ofRows
private theorem box36653_6_gram201_run16_eq : (box36653_6_gram201_run8.bind (run row36653Orientation.signs 8 0x8164645361538143658281623162615231428241543142314321)) = box36653_6_gram201_run16 := by decide +kernel

private def box36653_6_gram201_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram201_run16.bind (run row36653Orientation.signs 5 0x81646453615381436582))).map Grid.toRows)
private def box36653_6_gram201_run24 : Option (Grid 11) := box36653_6_gram201_run24Rows.map Grid.ofRows
private theorem box36653_6_gram201_run24_eq : (box36653_6_gram201_run16.bind (run row36653Orientation.signs 5 0x81646453615381436582)) = box36653_6_gram201_run24 := by decide +kernel

private theorem box36653_6_gram201_run : box36653_6_gram199_right.bind (run row36653Orientation.signs 29 0x81646453615381436582816231626152314282415431423143214380321065a853a84286a3846184a64365824081643153804380318082508150) = box36653_6_gram201_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x81646453615381436582816231626152314282415431423143214380321065a853a84286a3846184a64365824081643153804380318082508150 box36653_6_gram201_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x81646453615381436582816231626152314282415431423143214380321065a853a84286a3846184a643 box36653_6_gram201_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x8164645361538143658281623162615231428241543142314321 box36653_6_gram201_run16_eq (box36653_6_gram201_run24_eq)))

def box36653_6_gram201 : Tree 11 := .close 29 0x81646453615381436582816231626152314282415431423143214380321065a853a84286a3846184a64365824081643153804380318082508150
private theorem box36653_6_gram201_checked : box36653_6_gram201.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram199_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram201_run (by decide +kernel)

def box36653_6_gram199 : Tree 11 := .split 14 0x61206184648360324051548053104210321040515480318081502150 0 8 (82749342637072) box36653_6_gram200 box36653_6_gram201
private theorem box36653_6_gram199_checked : box36653_6_gram199.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram197_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram199_run box36653_6_gram199_left_eq box36653_6_gram199_right_eq box36653_6_gram200_checked box36653_6_gram201_checked

def box36653_6_gram197 : Tree 11 := .split 0 0x0 0 5 (159067640473903) box36653_6_gram198 box36653_6_gram199
private theorem box36653_6_gram197_checked : box36653_6_gram197.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram193_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram197_run box36653_6_gram197_left_eq box36653_6_gram197_right_eq box36653_6_gram198_checked box36653_6_gram199_checked

def box36653_6_gram193 : Tree 11 := .split 3 0xa083a3844380 5 8 (-120908491555489) box36653_6_gram194 box36653_6_gram197
private theorem box36653_6_gram193_checked : box36653_6_gram193.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram185_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram193_run box36653_6_gram193_left_eq box36653_6_gram193_right_eq box36653_6_gram194_checked box36653_6_gram197_checked

def box36653_6_gram185 : Tree 11 := .split 2 0x40512150 0 8 (70029626330934) box36653_6_gram186 box36653_6_gram193
private theorem box36653_6_gram185_checked : box36653_6_gram185.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram184_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram185_run box36653_6_gram185_left_eq box36653_6_gram185_right_eq box36653_6_gram186_checked box36653_6_gram193_checked

private theorem box36653_6_gram202_run : box36653_6_gram184_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram184_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram184_right

private def box36653_6_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram184_right 0 0 0 8 (70029626330934) false).map Grid.toRows)
private def box36653_6_gram202_left : Option (Grid 11) := box36653_6_gram202_leftRows.map Grid.ofRows
private theorem box36653_6_gram202_left_eq : splitChild? row36653Orientation.signs box36653_6_gram184_right 0 0 0 8 (70029626330934) false = box36653_6_gram202_left := by decide +kernel

private def box36653_6_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram184_right 0 0 0 8 (70029626330934) true).map Grid.toRows)
private def box36653_6_gram202_right : Option (Grid 11) := box36653_6_gram202_rightRows.map Grid.ofRows
private theorem box36653_6_gram202_right_eq : splitChild? row36653Orientation.signs box36653_6_gram184_right 0 0 0 8 (70029626330934) true = box36653_6_gram202_right := by decide +kernel

private theorem box36653_6_gram203_run : box36653_6_gram202_left.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram202_left :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram202_left

private def box36653_6_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram202_left 0 0 5 8 (-120908491555489) false).map Grid.toRows)
private def box36653_6_gram203_left : Option (Grid 11) := box36653_6_gram203_leftRows.map Grid.ofRows
private theorem box36653_6_gram203_left_eq : splitChild? row36653Orientation.signs box36653_6_gram202_left 0 0 5 8 (-120908491555489) false = box36653_6_gram203_left := by decide +kernel

private def box36653_6_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram202_left 0 0 5 8 (-120908491555489) true).map Grid.toRows)
private def box36653_6_gram203_right : Option (Grid 11) := box36653_6_gram203_rightRows.map Grid.ofRows
private theorem box36653_6_gram203_right_eq : splitChild? row36653Orientation.signs box36653_6_gram202_left 0 0 5 8 (-120908491555489) true = box36653_6_gram203_right := by decide +kernel

private def box36653_6_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram203_left.bind (run row36653Orientation.signs 8 0x60524051652060526520a052605265a8a285))).map Grid.toRows)
private def box36653_6_gram204_run0 : Option (Grid 11) := box36653_6_gram204_run0Rows.map Grid.ofRows
private theorem box36653_6_gram204_run0_eq : (box36653_6_gram203_left.bind (run row36653Orientation.signs 8 0x60524051652060526520a052605265a8a285)) = box36653_6_gram204_run0 := by decide +kernel

private def box36653_6_gram204_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram204_run0.bind (run row36653Orientation.signs 1 0x6052))).map Grid.toRows)
private def box36653_6_gram204_run8 : Option (Grid 11) := box36653_6_gram204_run8Rows.map Grid.ofRows
private theorem box36653_6_gram204_run8_eq : (box36653_6_gram204_run0.bind (run row36653Orientation.signs 1 0x6052)) = box36653_6_gram204_run8 := by decide +kernel

private theorem box36653_6_gram204_run : box36653_6_gram203_left.bind (run row36653Orientation.signs 9 0x60524051652060526520a052605265a8a285) = box36653_6_gram204_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x60524051652060526520a052605265a8a285 box36653_6_gram204_run0_eq (box36653_6_gram204_run8_eq)

private def box36653_6_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram204_run8 0 0 0 5 (184507073086180) false).map Grid.toRows)
private def box36653_6_gram204_left : Option (Grid 11) := box36653_6_gram204_leftRows.map Grid.ofRows
private theorem box36653_6_gram204_left_eq : splitChild? row36653Orientation.signs box36653_6_gram204_run8 0 0 0 5 (184507073086180) false = box36653_6_gram204_left := by decide +kernel

private def box36653_6_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram204_run8 0 0 0 5 (184507073086180) true).map Grid.toRows)
private def box36653_6_gram204_right : Option (Grid 11) := box36653_6_gram204_rightRows.map Grid.ofRows
private theorem box36653_6_gram204_right_eq : splitChild? row36653Orientation.signs box36653_6_gram204_run8 0 0 0 5 (184507073086180) true = box36653_6_gram204_right := by decide +kernel

private def box36653_6_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram204_left.bind (run row36653Orientation.signs 8 0x50424251405154104286408664a240515480421040a64286a685a0836052405164a05480825065208210a386a685a083a0526052815021506520))).map Grid.toRows)
private def box36653_6_gram205_run0 : Option (Grid 11) := box36653_6_gram205_run0Rows.map Grid.ofRows
private theorem box36653_6_gram205_run0_eq : (box36653_6_gram204_left.bind (run row36653Orientation.signs 8 0x50424251405154104286408664a240515480421040a64286a685a0836052405164a05480825065208210a386a685a083a0526052815021506520)) = box36653_6_gram205_run0 := by decide +kernel

private def box36653_6_gram205_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram205_run0.bind (run row36653Orientation.signs 8 0x50424251405154104286408664a240515480421040a64286a685a0836052405164a05480825065208210))).map Grid.toRows)
private def box36653_6_gram205_run8 : Option (Grid 11) := box36653_6_gram205_run8Rows.map Grid.ofRows
private theorem box36653_6_gram205_run8_eq : (box36653_6_gram205_run0.bind (run row36653Orientation.signs 8 0x50424251405154104286408664a240515480421040a64286a685a0836052405164a05480825065208210)) = box36653_6_gram205_run8 := by decide +kernel

private def box36653_6_gram205_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram205_run8.bind (run row36653Orientation.signs 8 0x50424251405154104286408664a240515480421040a64286a685))).map Grid.toRows)
private def box36653_6_gram205_run16 : Option (Grid 11) := box36653_6_gram205_run16Rows.map Grid.ofRows
private theorem box36653_6_gram205_run16_eq : (box36653_6_gram205_run8.bind (run row36653Orientation.signs 8 0x50424251405154104286408664a240515480421040a64286a685)) = box36653_6_gram205_run16 := by decide +kernel

private def box36653_6_gram205_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram205_run16.bind (run row36653Orientation.signs 5 0x50424251405154104286))).map Grid.toRows)
private def box36653_6_gram205_run24 : Option (Grid 11) := box36653_6_gram205_run24Rows.map Grid.ofRows
private theorem box36653_6_gram205_run24_eq : (box36653_6_gram205_run16.bind (run row36653Orientation.signs 5 0x50424251405154104286)) = box36653_6_gram205_run24 := by decide +kernel

private theorem box36653_6_gram205_run : box36653_6_gram204_left.bind (run row36653Orientation.signs 29 0x50424251405154104286408664a240515480421040a64286a685a0836052405164a05480825065208210a386a685a083a0526052815021506520) = box36653_6_gram205_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x50424251405154104286408664a240515480421040a64286a685a0836052405164a05480825065208210a386a685a083a0526052815021506520 box36653_6_gram205_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x50424251405154104286408664a240515480421040a64286a685a0836052405164a05480825065208210 box36653_6_gram205_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x50424251405154104286408664a240515480421040a64286a685 box36653_6_gram205_run16_eq (box36653_6_gram205_run24_eq)))

def box36653_6_gram205 : Tree 11 := .close 29 0x50424251405154104286408664a240515480421040a64286a685a0836052405164a05480825065208210a386a685a083a0526052815021506520
private theorem box36653_6_gram205_checked : box36653_6_gram205.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram204_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram205_run (by decide +kernel)

private def box36653_6_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram204_right.bind (run row36653Orientation.signs 8 0x80646052405150416480652054104086608464a240515480421040a64286a685a08364a260524051548064306520421043a640a6a3864286a685a08360524051548043806520821064a8a386a685605240515480815021506520))).map Grid.toRows)
private def box36653_6_gram206_run0 : Option (Grid 11) := box36653_6_gram206_run0Rows.map Grid.ofRows
private theorem box36653_6_gram206_run0_eq : (box36653_6_gram204_right.bind (run row36653Orientation.signs 8 0x80646052405150416480652054104086608464a240515480421040a64286a685a08364a260524051548064306520421043a640a6a3864286a685a08360524051548043806520821064a8a386a685605240515480815021506520)) = box36653_6_gram206_run0 := by decide +kernel

private def box36653_6_gram206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram206_run0.bind (run row36653Orientation.signs 8 0x80646052405150416480652054104086608464a240515480421040a64286a685a08364a260524051548064306520421043a640a6a3864286a685a08360524051548043806520821064a8))).map Grid.toRows)
private def box36653_6_gram206_run8 : Option (Grid 11) := box36653_6_gram206_run8Rows.map Grid.ofRows
private theorem box36653_6_gram206_run8_eq : (box36653_6_gram206_run0.bind (run row36653Orientation.signs 8 0x80646052405150416480652054104086608464a240515480421040a64286a685a08364a260524051548064306520421043a640a6a3864286a685a08360524051548043806520821064a8)) = box36653_6_gram206_run8 := by decide +kernel

private def box36653_6_gram206_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram206_run8.bind (run row36653Orientation.signs 8 0x80646052405150416480652054104086608464a240515480421040a64286a685a08364a260524051548064306520421043a640a6a3864286a685))).map Grid.toRows)
private def box36653_6_gram206_run16 : Option (Grid 11) := box36653_6_gram206_run16Rows.map Grid.ofRows
private theorem box36653_6_gram206_run16_eq : (box36653_6_gram206_run8.bind (run row36653Orientation.signs 8 0x80646052405150416480652054104086608464a240515480421040a64286a685a08364a260524051548064306520421043a640a6a3864286a685)) = box36653_6_gram206_run16 := by decide +kernel

private def box36653_6_gram206_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram206_run16.bind (run row36653Orientation.signs 8 0x80646052405150416480652054104086608464a240515480421040a64286a685a08364a2605240515480))).map Grid.toRows)
private def box36653_6_gram206_run24 : Option (Grid 11) := box36653_6_gram206_run24Rows.map Grid.ofRows
private theorem box36653_6_gram206_run24_eq : (box36653_6_gram206_run16.bind (run row36653Orientation.signs 8 0x80646052405150416480652054104086608464a240515480421040a64286a685a08364a2605240515480)) = box36653_6_gram206_run24 := by decide +kernel

private def box36653_6_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram206_run24.bind (run row36653Orientation.signs 8 0x80646052405150416480652054104086608464a2405154804210))).map Grid.toRows)
private def box36653_6_gram206_run32 : Option (Grid 11) := box36653_6_gram206_run32Rows.map Grid.ofRows
private theorem box36653_6_gram206_run32_eq : (box36653_6_gram206_run24.bind (run row36653Orientation.signs 8 0x80646052405150416480652054104086608464a2405154804210)) = box36653_6_gram206_run32 := by decide +kernel

private def box36653_6_gram206_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram206_run32.bind (run row36653Orientation.signs 5 0x80646052405150416480))).map Grid.toRows)
private def box36653_6_gram206_run40 : Option (Grid 11) := box36653_6_gram206_run40Rows.map Grid.ofRows
private theorem box36653_6_gram206_run40_eq : (box36653_6_gram206_run32.bind (run row36653Orientation.signs 5 0x80646052405150416480)) = box36653_6_gram206_run40 := by decide +kernel

private theorem box36653_6_gram206_run : box36653_6_gram204_right.bind (run row36653Orientation.signs 45 0x80646052405150416480652054104086608464a240515480421040a64286a685a08364a260524051548064306520421043a640a6a3864286a685a08360524051548043806520821064a8a386a685605240515480815021506520) = box36653_6_gram206_run40 :=
  run_from_eq row36653Orientation.signs 8 37 0x80646052405150416480652054104086608464a240515480421040a64286a685a08364a260524051548064306520421043a640a6a3864286a685a08360524051548043806520821064a8a386a685605240515480815021506520 box36653_6_gram206_run0_eq (run_from_eq row36653Orientation.signs 8 29 0x80646052405150416480652054104086608464a240515480421040a64286a685a08364a260524051548064306520421043a640a6a3864286a685a08360524051548043806520821064a8 box36653_6_gram206_run8_eq (run_from_eq row36653Orientation.signs 8 21 0x80646052405150416480652054104086608464a240515480421040a64286a685a08364a260524051548064306520421043a640a6a3864286a685 box36653_6_gram206_run16_eq (run_from_eq row36653Orientation.signs 8 13 0x80646052405150416480652054104086608464a240515480421040a64286a685a08364a2605240515480 box36653_6_gram206_run24_eq (run_from_eq row36653Orientation.signs 8 5 0x80646052405150416480652054104086608464a2405154804210 box36653_6_gram206_run32_eq (box36653_6_gram206_run40_eq)))))

def box36653_6_gram206 : Tree 11 := .close 45 0x80646052405150416480652054104086608464a240515480421040a64286a685a08364a260524051548064306520421043a640a6a3864286a685a08360524051548043806520821064a8a386a685605240515480815021506520
private theorem box36653_6_gram206_checked : box36653_6_gram206.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram204_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram206_run (by decide +kernel)

def box36653_6_gram204 : Tree 11 := .split 9 0x60524051652060526520a052605265a8a285 0 5 (184507073086180) box36653_6_gram205 box36653_6_gram206
private theorem box36653_6_gram204_checked : box36653_6_gram204.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram203_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram204_run box36653_6_gram204_left_eq box36653_6_gram204_right_eq box36653_6_gram205_checked box36653_6_gram206_checked

private theorem box36653_6_gram207_run : box36653_6_gram203_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram203_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram203_right

private def box36653_6_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram203_right 0 0 0 5 (184507073086180) false).map Grid.toRows)
private def box36653_6_gram207_left : Option (Grid 11) := box36653_6_gram207_leftRows.map Grid.ofRows
private theorem box36653_6_gram207_left_eq : splitChild? row36653Orientation.signs box36653_6_gram203_right 0 0 0 5 (184507073086180) false = box36653_6_gram207_left := by decide +kernel

private def box36653_6_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram203_right 0 0 0 5 (184507073086180) true).map Grid.toRows)
private def box36653_6_gram207_right : Option (Grid 11) := box36653_6_gram207_rightRows.map Grid.ofRows
private theorem box36653_6_gram207_right_eq : splitChild? row36653Orientation.signs box36653_6_gram203_right 0 0 0 5 (184507073086180) true = box36653_6_gram207_right := by decide +kernel

private def box36653_6_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram207_left.bind (run row36653Orientation.signs 8 0x4286618464a04210405154a1a1806120a085a083a05260525310a386a685a28565823180825081502150))).map Grid.toRows)
private def box36653_6_gram208_run0 : Option (Grid 11) := box36653_6_gram208_run0Rows.map Grid.ofRows
private theorem box36653_6_gram208_run0_eq : (box36653_6_gram207_left.bind (run row36653Orientation.signs 8 0x4286618464a04210405154a1a1806120a085a083a05260525310a386a685a28565823180825081502150)) = box36653_6_gram208_run0 := by decide +kernel

private def box36653_6_gram208_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram208_run0.bind (run row36653Orientation.signs 8 0x4286618464a04210405154a1a1806120a085a083a05260525310))).map Grid.toRows)
private def box36653_6_gram208_run8 : Option (Grid 11) := box36653_6_gram208_run8Rows.map Grid.ofRows
private theorem box36653_6_gram208_run8_eq : (box36653_6_gram208_run0.bind (run row36653Orientation.signs 8 0x4286618464a04210405154a1a1806120a085a083a05260525310)) = box36653_6_gram208_run8 := by decide +kernel

private def box36653_6_gram208_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram208_run8.bind (run row36653Orientation.signs 5 0x4286618464a042104051))).map Grid.toRows)
private def box36653_6_gram208_run16 : Option (Grid 11) := box36653_6_gram208_run16Rows.map Grid.ofRows
private theorem box36653_6_gram208_run16_eq : (box36653_6_gram208_run8.bind (run row36653Orientation.signs 5 0x4286618464a042104051)) = box36653_6_gram208_run16 := by decide +kernel

private theorem box36653_6_gram208_run : box36653_6_gram207_left.bind (run row36653Orientation.signs 21 0x4286618464a04210405154a1a1806120a085a083a05260525310a386a685a28565823180825081502150) = box36653_6_gram208_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x4286618464a04210405154a1a1806120a085a083a05260525310a386a685a28565823180825081502150 box36653_6_gram208_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x4286618464a04210405154a1a1806120a085a083a05260525310 box36653_6_gram208_run8_eq (box36653_6_gram208_run16_eq))

private def box36653_6_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram208_run16 0 0 0 8 (57309910024795) false).map Grid.toRows)
private def box36653_6_gram208_left : Option (Grid 11) := box36653_6_gram208_leftRows.map Grid.ofRows
private theorem box36653_6_gram208_left_eq : splitChild? row36653Orientation.signs box36653_6_gram208_run16 0 0 0 8 (57309910024795) false = box36653_6_gram208_left := by decide +kernel

private def box36653_6_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram208_run16 0 0 0 8 (57309910024795) true).map Grid.toRows)
private def box36653_6_gram208_right : Option (Grid 11) := box36653_6_gram208_rightRows.map Grid.ofRows
private theorem box36653_6_gram208_right_eq : splitChild? row36653Orientation.signs box36653_6_gram208_run16 0 0 0 8 (57309910024795) true = box36653_6_gram208_right := by decide +kernel

private def box36653_6_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram208_left.bind (run row36653Orientation.signs 8 0x632132503150321053a8a36561846582316253803280318082508150))).map Grid.toRows)
private def box36653_6_gram209_run0 : Option (Grid 11) := box36653_6_gram209_run0Rows.map Grid.ofRows
private theorem box36653_6_gram209_run0_eq : (box36653_6_gram208_left.bind (run row36653Orientation.signs 8 0x632132503150321053a8a36561846582316253803280318082508150)) = box36653_6_gram209_run0 := by decide +kernel

private def box36653_6_gram209_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram209_run0.bind (run row36653Orientation.signs 6 0x632132503150321053a8a365))).map Grid.toRows)
private def box36653_6_gram209_run8 : Option (Grid 11) := box36653_6_gram209_run8Rows.map Grid.ofRows
private theorem box36653_6_gram209_run8_eq : (box36653_6_gram209_run0.bind (run row36653Orientation.signs 6 0x632132503150321053a8a365)) = box36653_6_gram209_run8 := by decide +kernel

private theorem box36653_6_gram209_run : box36653_6_gram208_left.bind (run row36653Orientation.signs 14 0x632132503150321053a8a36561846582316253803280318082508150) = box36653_6_gram209_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x632132503150321053a8a36561846582316253803280318082508150 box36653_6_gram209_run0_eq (box36653_6_gram209_run8_eq)

def box36653_6_gram209 : Tree 11 := .close 14 0x632132503150321053a8a36561846582316253803280318082508150
private theorem box36653_6_gram209_checked : box36653_6_gram209.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram208_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram209_run (by decide +kernel)

private def box36653_6_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram208_right.bind (run row36653Orientation.signs 8 0x60323261605165316321652061203120321053a8a36560a46184a08364a26032408132614231538043803280318082508150))).map Grid.toRows)
private def box36653_6_gram210_run0 : Option (Grid 11) := box36653_6_gram210_run0Rows.map Grid.ofRows
private theorem box36653_6_gram210_run0_eq : (box36653_6_gram208_right.bind (run row36653Orientation.signs 8 0x60323261605165316321652061203120321053a8a36560a46184a08364a26032408132614231538043803280318082508150)) = box36653_6_gram210_run0 := by decide +kernel

private def box36653_6_gram210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram210_run0.bind (run row36653Orientation.signs 8 0x60323261605165316321652061203120321053a8a36560a46184a08364a260324081))).map Grid.toRows)
private def box36653_6_gram210_run8 : Option (Grid 11) := box36653_6_gram210_run8Rows.map Grid.ofRows
private theorem box36653_6_gram210_run8_eq : (box36653_6_gram210_run0.bind (run row36653Orientation.signs 8 0x60323261605165316321652061203120321053a8a36560a46184a08364a260324081)) = box36653_6_gram210_run8 := by decide +kernel

private def box36653_6_gram210_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram210_run8.bind (run row36653Orientation.signs 8 0x603232616051653163216520612031203210))).map Grid.toRows)
private def box36653_6_gram210_run16 : Option (Grid 11) := box36653_6_gram210_run16Rows.map Grid.ofRows
private theorem box36653_6_gram210_run16_eq : (box36653_6_gram210_run8.bind (run row36653Orientation.signs 8 0x603232616051653163216520612031203210)) = box36653_6_gram210_run16 := by decide +kernel

private def box36653_6_gram210_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram210_run16.bind (run row36653Orientation.signs 1 0x6032))).map Grid.toRows)
private def box36653_6_gram210_run24 : Option (Grid 11) := box36653_6_gram210_run24Rows.map Grid.ofRows
private theorem box36653_6_gram210_run24_eq : (box36653_6_gram210_run16.bind (run row36653Orientation.signs 1 0x6032)) = box36653_6_gram210_run24 := by decide +kernel

private theorem box36653_6_gram210_run : box36653_6_gram208_right.bind (run row36653Orientation.signs 25 0x60323261605165316321652061203120321053a8a36560a46184a08364a26032408132614231538043803280318082508150) = box36653_6_gram210_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x60323261605165316321652061203120321053a8a36560a46184a08364a26032408132614231538043803280318082508150 box36653_6_gram210_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x60323261605165316321652061203120321053a8a36560a46184a08364a260324081 box36653_6_gram210_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x603232616051653163216520612031203210 box36653_6_gram210_run16_eq (box36653_6_gram210_run24_eq)))

def box36653_6_gram210 : Tree 11 := .close 25 0x60323261605165316321652061203120321053a8a36560a46184a08364a26032408132614231538043803280318082508150
private theorem box36653_6_gram210_checked : box36653_6_gram210.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram208_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram210_run (by decide +kernel)

def box36653_6_gram208 : Tree 11 := .split 21 0x4286618464a04210405154a1a1806120a085a083a05260525310a386a685a28565823180825081502150 0 8 (57309910024795) box36653_6_gram209 box36653_6_gram210
private theorem box36653_6_gram208_checked : box36653_6_gram208.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram207_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram208_run box36653_6_gram208_left_eq box36653_6_gram208_right_eq box36653_6_gram209_checked box36653_6_gram210_checked

private def box36653_6_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram207_right.bind (run row36653Orientation.signs 5 0x53104051318081502150))).map Grid.toRows)
private def box36653_6_gram211_run0 : Option (Grid 11) := box36653_6_gram211_run0Rows.map Grid.ofRows
private theorem box36653_6_gram211_run0_eq : (box36653_6_gram207_right.bind (run row36653Orientation.signs 5 0x53104051318081502150)) = box36653_6_gram211_run0 := by decide +kernel

private theorem box36653_6_gram211_run : box36653_6_gram207_right.bind (run row36653Orientation.signs 5 0x53104051318081502150) = box36653_6_gram211_run0 :=
  box36653_6_gram211_run0_eq

private def box36653_6_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram211_run0 0 0 0 8 (57309910024795) false).map Grid.toRows)
private def box36653_6_gram211_left : Option (Grid 11) := box36653_6_gram211_leftRows.map Grid.ofRows
private theorem box36653_6_gram211_left_eq : splitChild? row36653Orientation.signs box36653_6_gram211_run0 0 0 0 8 (57309910024795) false = box36653_6_gram211_left := by decide +kernel

private def box36653_6_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram211_run0 0 0 0 8 (57309910024795) true).map Grid.toRows)
private def box36653_6_gram211_right : Option (Grid 11) := box36653_6_gram211_rightRows.map Grid.ofRows
private theorem box36653_6_gram211_right_eq : splitChild? row36653Orientation.signs box36653_6_gram211_run0 0 0 0 8 (57309910024795) true = box36653_6_gram211_right := by decide +kernel

private def box36653_6_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram211_left.bind (run row36653Orientation.signs 8 0x318081603160813061306184608464538162316261526032326154804380612032106184645365824081548053804380318082508150))).map Grid.toRows)
private def box36653_6_gram212_run0 : Option (Grid 11) := box36653_6_gram212_run0Rows.map Grid.ofRows
private theorem box36653_6_gram212_run0_eq : (box36653_6_gram211_left.bind (run row36653Orientation.signs 8 0x318081603160813061306184608464538162316261526032326154804380612032106184645365824081548053804380318082508150)) = box36653_6_gram212_run0 := by decide +kernel

private def box36653_6_gram212_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram212_run0.bind (run row36653Orientation.signs 8 0x3180816031608130613061846084645381623162615260323261548043806120321061846453))).map Grid.toRows)
private def box36653_6_gram212_run8 : Option (Grid 11) := box36653_6_gram212_run8Rows.map Grid.ofRows
private theorem box36653_6_gram212_run8_eq : (box36653_6_gram212_run0.bind (run row36653Orientation.signs 8 0x3180816031608130613061846084645381623162615260323261548043806120321061846453)) = box36653_6_gram212_run8 := by decide +kernel

private def box36653_6_gram212_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram212_run8.bind (run row36653Orientation.signs 8 0x31808160316081306130618460846453816231626152))).map Grid.toRows)
private def box36653_6_gram212_run16 : Option (Grid 11) := box36653_6_gram212_run16Rows.map Grid.ofRows
private theorem box36653_6_gram212_run16_eq : (box36653_6_gram212_run8.bind (run row36653Orientation.signs 8 0x31808160316081306130618460846453816231626152)) = box36653_6_gram212_run16 := by decide +kernel

private def box36653_6_gram212_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram212_run16.bind (run row36653Orientation.signs 3 0x318081603160))).map Grid.toRows)
private def box36653_6_gram212_run24 : Option (Grid 11) := box36653_6_gram212_run24Rows.map Grid.ofRows
private theorem box36653_6_gram212_run24_eq : (box36653_6_gram212_run16.bind (run row36653Orientation.signs 3 0x318081603160)) = box36653_6_gram212_run24 := by decide +kernel

private theorem box36653_6_gram212_run : box36653_6_gram211_left.bind (run row36653Orientation.signs 27 0x318081603160813061306184608464538162316261526032326154804380612032106184645365824081548053804380318082508150) = box36653_6_gram212_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x318081603160813061306184608464538162316261526032326154804380612032106184645365824081548053804380318082508150 box36653_6_gram212_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x3180816031608130613061846084645381623162615260323261548043806120321061846453 box36653_6_gram212_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x31808160316081306130618460846453816231626152 box36653_6_gram212_run16_eq (box36653_6_gram212_run24_eq)))

def box36653_6_gram212 : Tree 11 := .close 27 0x318081603160813061306184608464538162316261526032326154804380612032106184645365824081548053804380318082508150
private theorem box36653_6_gram212_checked : box36653_6_gram212.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram211_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram212_run (by decide +kernel)

private def box36653_6_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram211_right.bind (run row36653Orientation.signs 8 0x826182308130612031206184816260323261643161846431618464535480438032606520612060324051548053805310321040515480318082508150))).map Grid.toRows)
private def box36653_6_gram213_run0 : Option (Grid 11) := box36653_6_gram213_run0Rows.map Grid.ofRows
private theorem box36653_6_gram213_run0_eq : (box36653_6_gram211_right.bind (run row36653Orientation.signs 8 0x826182308130612031206184816260323261643161846431618464535480438032606520612060324051548053805310321040515480318082508150)) = box36653_6_gram213_run0 := by decide +kernel

private def box36653_6_gram213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram213_run0.bind (run row36653Orientation.signs 8 0x8261823081306120312061848162603232616431618464316184645354804380326065206120603240515480))).map Grid.toRows)
private def box36653_6_gram213_run8 : Option (Grid 11) := box36653_6_gram213_run8Rows.map Grid.ofRows
private theorem box36653_6_gram213_run8_eq : (box36653_6_gram213_run0.bind (run row36653Orientation.signs 8 0x8261823081306120312061848162603232616431618464316184645354804380326065206120603240515480)) = box36653_6_gram213_run8 := by decide +kernel

private def box36653_6_gram213_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram213_run8.bind (run row36653Orientation.signs 8 0x82618230813061203120618481626032326164316184643161846453))).map Grid.toRows)
private def box36653_6_gram213_run16 : Option (Grid 11) := box36653_6_gram213_run16Rows.map Grid.ofRows
private theorem box36653_6_gram213_run16_eq : (box36653_6_gram213_run8.bind (run row36653Orientation.signs 8 0x82618230813061203120618481626032326164316184643161846453)) = box36653_6_gram213_run16 := by decide +kernel

private def box36653_6_gram213_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram213_run16.bind (run row36653Orientation.signs 6 0x826182308130612031206184))).map Grid.toRows)
private def box36653_6_gram213_run24 : Option (Grid 11) := box36653_6_gram213_run24Rows.map Grid.ofRows
private theorem box36653_6_gram213_run24_eq : (box36653_6_gram213_run16.bind (run row36653Orientation.signs 6 0x826182308130612031206184)) = box36653_6_gram213_run24 := by decide +kernel

private theorem box36653_6_gram213_run : box36653_6_gram211_right.bind (run row36653Orientation.signs 30 0x826182308130612031206184816260323261643161846431618464535480438032606520612060324051548053805310321040515480318082508150) = box36653_6_gram213_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x826182308130612031206184816260323261643161846431618464535480438032606520612060324051548053805310321040515480318082508150 box36653_6_gram213_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x8261823081306120312061848162603232616431618464316184645354804380326065206120603240515480 box36653_6_gram213_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x82618230813061203120618481626032326164316184643161846453 box36653_6_gram213_run16_eq (box36653_6_gram213_run24_eq)))

def box36653_6_gram213 : Tree 11 := .close 30 0x826182308130612031206184816260323261643161846431618464535480438032606520612060324051548053805310321040515480318082508150
private theorem box36653_6_gram213_checked : box36653_6_gram213.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram211_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram213_run (by decide +kernel)

def box36653_6_gram211 : Tree 11 := .split 5 0x53104051318081502150 0 8 (57309910024795) box36653_6_gram212 box36653_6_gram213
private theorem box36653_6_gram211_checked : box36653_6_gram211.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram207_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram211_run box36653_6_gram211_left_eq box36653_6_gram211_right_eq box36653_6_gram212_checked box36653_6_gram213_checked

def box36653_6_gram207 : Tree 11 := .split 0 0x0 0 5 (184507073086180) box36653_6_gram208 box36653_6_gram211
private theorem box36653_6_gram207_checked : box36653_6_gram207.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram203_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram207_run box36653_6_gram207_left_eq box36653_6_gram207_right_eq box36653_6_gram208_checked box36653_6_gram211_checked

def box36653_6_gram203 : Tree 11 := .split 0 0x0 5 8 (-120908491555489) box36653_6_gram204 box36653_6_gram207
private theorem box36653_6_gram203_checked : box36653_6_gram203.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram202_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram203_run box36653_6_gram203_left_eq box36653_6_gram203_right_eq box36653_6_gram204_checked box36653_6_gram207_checked

private def box36653_6_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram202_right.bind (run row36653Orientation.signs 3 0x405154804051))).map Grid.toRows)
private def box36653_6_gram214_run0 : Option (Grid 11) := box36653_6_gram214_run0Rows.map Grid.ofRows
private theorem box36653_6_gram214_run0_eq : (box36653_6_gram202_right.bind (run row36653Orientation.signs 3 0x405154804051)) = box36653_6_gram214_run0 := by decide +kernel

private theorem box36653_6_gram214_run : box36653_6_gram202_right.bind (run row36653Orientation.signs 3 0x405154804051) = box36653_6_gram214_run0 :=
  box36653_6_gram214_run0_eq

private def box36653_6_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram214_run0 0 0 5 8 (-120908491555489) false).map Grid.toRows)
private def box36653_6_gram214_left : Option (Grid 11) := box36653_6_gram214_leftRows.map Grid.ofRows
private theorem box36653_6_gram214_left_eq : splitChild? row36653Orientation.signs box36653_6_gram214_run0 0 0 5 8 (-120908491555489) false = box36653_6_gram214_left := by decide +kernel

private def box36653_6_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram214_run0 0 0 5 8 (-120908491555489) true).map Grid.toRows)
private def box36653_6_gram214_right : Option (Grid 11) := box36653_6_gram214_rightRows.map Grid.ofRows
private theorem box36653_6_gram214_right_eq : splitChild? row36653Orientation.signs box36653_6_gram214_run0 0 0 5 8 (-120908491555489) true = box36653_6_gram214_right := by decide +kernel

private def box36653_6_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram214_left.bind (run row36653Orientation.signs 8 0x608480644063605240516480438064306520541065a843a6a6854063a6436052405154804380652065a8a6436052405154804380652040856052405165805480))).map Grid.toRows)
private def box36653_6_gram215_run0 : Option (Grid 11) := box36653_6_gram215_run0Rows.map Grid.ofRows
private theorem box36653_6_gram215_run0_eq : (box36653_6_gram214_left.bind (run row36653Orientation.signs 8 0x608480644063605240516480438064306520541065a843a6a6854063a6436052405154804380652065a8a6436052405154804380652040856052405165805480)) = box36653_6_gram215_run0 := by decide +kernel

private def box36653_6_gram215_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram215_run0.bind (run row36653Orientation.signs 8 0x608480644063605240516480438064306520541065a843a6a6854063a6436052405154804380652065a8a64360524051))).map Grid.toRows)
private def box36653_6_gram215_run8 : Option (Grid 11) := box36653_6_gram215_run8Rows.map Grid.ofRows
private theorem box36653_6_gram215_run8_eq : (box36653_6_gram215_run0.bind (run row36653Orientation.signs 8 0x608480644063605240516480438064306520541065a843a6a6854063a6436052405154804380652065a8a64360524051)) = box36653_6_gram215_run8 := by decide +kernel

private def box36653_6_gram215_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram215_run8.bind (run row36653Orientation.signs 8 0x608480644063605240516480438064306520541065a843a6a6854063a6436052))).map Grid.toRows)
private def box36653_6_gram215_run16 : Option (Grid 11) := box36653_6_gram215_run16Rows.map Grid.ofRows
private theorem box36653_6_gram215_run16_eq : (box36653_6_gram215_run8.bind (run row36653Orientation.signs 8 0x608480644063605240516480438064306520541065a843a6a6854063a6436052)) = box36653_6_gram215_run16 := by decide +kernel

private def box36653_6_gram215_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram215_run16.bind (run row36653Orientation.signs 8 0x60848064406360524051648043806430))).map Grid.toRows)
private def box36653_6_gram215_run24 : Option (Grid 11) := box36653_6_gram215_run24Rows.map Grid.ofRows
private theorem box36653_6_gram215_run24_eq : (box36653_6_gram215_run16.bind (run row36653Orientation.signs 8 0x60848064406360524051648043806430)) = box36653_6_gram215_run24 := by decide +kernel

private theorem box36653_6_gram215_run : box36653_6_gram214_left.bind (run row36653Orientation.signs 32 0x608480644063605240516480438064306520541065a843a6a6854063a6436052405154804380652065a8a6436052405154804380652040856052405165805480) = box36653_6_gram215_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0x608480644063605240516480438064306520541065a843a6a6854063a6436052405154804380652065a8a6436052405154804380652040856052405165805480 box36653_6_gram215_run0_eq (run_from_eq row36653Orientation.signs 8 16 0x608480644063605240516480438064306520541065a843a6a6854063a6436052405154804380652065a8a64360524051 box36653_6_gram215_run8_eq (run_from_eq row36653Orientation.signs 8 8 0x608480644063605240516480438064306520541065a843a6a6854063a6436052 box36653_6_gram215_run16_eq (box36653_6_gram215_run24_eq)))

def box36653_6_gram215 : Tree 11 := .close 32 0x608480644063605240516480438064306520541065a843a6a6854063a6436052405154804380652065a8a6436052405154804380652040856052405165805480
private theorem box36653_6_gram215_checked : box36653_6_gram215.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram214_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram215_run (by decide +kernel)

private theorem box36653_6_gram216_run : box36653_6_gram214_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram214_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram214_right

private def box36653_6_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram214_right 0 0 0 5 (184507073086180) false).map Grid.toRows)
private def box36653_6_gram216_left : Option (Grid 11) := box36653_6_gram216_leftRows.map Grid.ofRows
private theorem box36653_6_gram216_left_eq : splitChild? row36653Orientation.signs box36653_6_gram214_right 0 0 0 5 (184507073086180) false = box36653_6_gram216_left := by decide +kernel

private def box36653_6_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram214_right 0 0 0 5 (184507073086180) true).map Grid.toRows)
private def box36653_6_gram216_right : Option (Grid 11) := box36653_6_gram216_rightRows.map Grid.ofRows
private theorem box36653_6_gram216_right_eq : splitChild? row36653Orientation.signs box36653_6_gram214_right 0 0 0 5 (184507073086180) true = box36653_6_gram216_right := by decide +kernel

private def box36653_6_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram216_left.bind (run row36653Orientation.signs 8 0x618464834380326061206032405154804210321040515480318081502150))).map Grid.toRows)
private def box36653_6_gram217_run0 : Option (Grid 11) := box36653_6_gram217_run0Rows.map Grid.ofRows
private theorem box36653_6_gram217_run0_eq : (box36653_6_gram216_left.bind (run row36653Orientation.signs 8 0x618464834380326061206032405154804210321040515480318081502150)) = box36653_6_gram217_run0 := by decide +kernel

private def box36653_6_gram217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram217_run0.bind (run row36653Orientation.signs 7 0x6184648343803260612060324051))).map Grid.toRows)
private def box36653_6_gram217_run8 : Option (Grid 11) := box36653_6_gram217_run8Rows.map Grid.ofRows
private theorem box36653_6_gram217_run8_eq : (box36653_6_gram217_run0.bind (run row36653Orientation.signs 7 0x6184648343803260612060324051)) = box36653_6_gram217_run8 := by decide +kernel

private theorem box36653_6_gram217_run : box36653_6_gram216_left.bind (run row36653Orientation.signs 15 0x618464834380326061206032405154804210321040515480318081502150) = box36653_6_gram217_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x618464834380326061206032405154804210321040515480318081502150 box36653_6_gram217_run0_eq (box36653_6_gram217_run8_eq)

private def box36653_6_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram217_run8 0 0 0 8 (82749342637072) false).map Grid.toRows)
private def box36653_6_gram217_left : Option (Grid 11) := box36653_6_gram217_leftRows.map Grid.ofRows
private theorem box36653_6_gram217_left_eq : splitChild? row36653Orientation.signs box36653_6_gram217_run8 0 0 0 8 (82749342637072) false = box36653_6_gram217_left := by decide +kernel

private def box36653_6_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram217_run8 0 0 0 8 (82749342637072) true).map Grid.toRows)
private def box36653_6_gram217_right : Option (Grid 11) := box36653_6_gram217_rightRows.map Grid.ofRows
private theorem box36653_6_gram217_right_eq : splitChild? row36653Orientation.signs box36653_6_gram217_run8 0 0 0 8 (82749342637072) true = box36653_6_gram217_right := by decide +kernel

private def box36653_6_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram217_left.bind (run row36653Orientation.signs 8 0x108681a561a5a685a185618460844083a6436582816261526052a142824165316431423143214380326061204286618460323261405164315480538043805310a285618464836582405154804380318082508150))).map Grid.toRows)
private def box36653_6_gram218_run0 : Option (Grid 11) := box36653_6_gram218_run0Rows.map Grid.ofRows
private theorem box36653_6_gram218_run0_eq : (box36653_6_gram217_left.bind (run row36653Orientation.signs 8 0x108681a561a5a685a185618460844083a6436582816261526052a142824165316431423143214380326061204286618460323261405164315480538043805310a285618464836582405154804380318082508150)) = box36653_6_gram218_run0 := by decide +kernel

private def box36653_6_gram218_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram218_run0.bind (run row36653Orientation.signs 8 0x108681a561a5a685a185618460844083a6436582816261526052a142824165316431423143214380326061204286618460323261405164315480538043805310a2856184))).map Grid.toRows)
private def box36653_6_gram218_run8 : Option (Grid 11) := box36653_6_gram218_run8Rows.map Grid.ofRows
private theorem box36653_6_gram218_run8_eq : (box36653_6_gram218_run0.bind (run row36653Orientation.signs 8 0x108681a561a5a685a185618460844083a6436582816261526052a142824165316431423143214380326061204286618460323261405164315480538043805310a2856184)) = box36653_6_gram218_run8 := by decide +kernel

private def box36653_6_gram218_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram218_run8.bind (run row36653Orientation.signs 8 0x108681a561a5a685a185618460844083a6436582816261526052a142824165316431423143214380326061204286618460323261))).map Grid.toRows)
private def box36653_6_gram218_run16 : Option (Grid 11) := box36653_6_gram218_run16Rows.map Grid.ofRows
private theorem box36653_6_gram218_run16_eq : (box36653_6_gram218_run8.bind (run row36653Orientation.signs 8 0x108681a561a5a685a185618460844083a6436582816261526052a142824165316431423143214380326061204286618460323261)) = box36653_6_gram218_run16 := by decide +kernel

private def box36653_6_gram218_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram218_run16.bind (run row36653Orientation.signs 8 0x108681a561a5a685a185618460844083a6436582816261526052a1428241653164314231))).map Grid.toRows)
private def box36653_6_gram218_run24 : Option (Grid 11) := box36653_6_gram218_run24Rows.map Grid.ofRows
private theorem box36653_6_gram218_run24_eq : (box36653_6_gram218_run16.bind (run row36653Orientation.signs 8 0x108681a561a5a685a185618460844083a6436582816261526052a1428241653164314231)) = box36653_6_gram218_run24 := by decide +kernel

private def box36653_6_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram218_run24.bind (run row36653Orientation.signs 8 0x108681a561a5a685a185618460844083a6436582))).map Grid.toRows)
private def box36653_6_gram218_run32 : Option (Grid 11) := box36653_6_gram218_run32Rows.map Grid.ofRows
private theorem box36653_6_gram218_run32_eq : (box36653_6_gram218_run24.bind (run row36653Orientation.signs 8 0x108681a561a5a685a185618460844083a6436582)) = box36653_6_gram218_run32 := by decide +kernel

private def box36653_6_gram218_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram218_run32.bind (run row36653Orientation.signs 2 0x108681a5))).map Grid.toRows)
private def box36653_6_gram218_run40 : Option (Grid 11) := box36653_6_gram218_run40Rows.map Grid.ofRows
private theorem box36653_6_gram218_run40_eq : (box36653_6_gram218_run32.bind (run row36653Orientation.signs 2 0x108681a5)) = box36653_6_gram218_run40 := by decide +kernel

private theorem box36653_6_gram218_run : box36653_6_gram217_left.bind (run row36653Orientation.signs 42 0x108681a561a5a685a185618460844083a6436582816261526052a142824165316431423143214380326061204286618460323261405164315480538043805310a285618464836582405154804380318082508150) = box36653_6_gram218_run40 :=
  run_from_eq row36653Orientation.signs 8 34 0x108681a561a5a685a185618460844083a6436582816261526052a142824165316431423143214380326061204286618460323261405164315480538043805310a285618464836582405154804380318082508150 box36653_6_gram218_run0_eq (run_from_eq row36653Orientation.signs 8 26 0x108681a561a5a685a185618460844083a6436582816261526052a142824165316431423143214380326061204286618460323261405164315480538043805310a2856184 box36653_6_gram218_run8_eq (run_from_eq row36653Orientation.signs 8 18 0x108681a561a5a685a185618460844083a6436582816261526052a142824165316431423143214380326061204286618460323261 box36653_6_gram218_run16_eq (run_from_eq row36653Orientation.signs 8 10 0x108681a561a5a685a185618460844083a6436582816261526052a1428241653164314231 box36653_6_gram218_run24_eq (run_from_eq row36653Orientation.signs 8 2 0x108681a561a5a685a185618460844083a6436582 box36653_6_gram218_run32_eq (box36653_6_gram218_run40_eq)))))

def box36653_6_gram218 : Tree 11 := .close 42 0x108681a561a5a685a185618460844083a6436582816261526052a142824165316431423143214380326061204286618460323261405164315480538043805310a285618464836582405154804380318082508150
private theorem box36653_6_gram218_checked : box36653_6_gram218.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram217_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram218_run (by decide +kernel)

private def box36653_6_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram217_right.bind (run row36653Orientation.signs 8 0x4086608440636052405240516531643154314321538053204286618464314380318082508150))).map Grid.toRows)
private def box36653_6_gram219_run0 : Option (Grid 11) := box36653_6_gram219_run0Rows.map Grid.ofRows
private theorem box36653_6_gram219_run0_eq : (box36653_6_gram217_right.bind (run row36653Orientation.signs 8 0x4086608440636052405240516531643154314321538053204286618464314380318082508150)) = box36653_6_gram219_run0 := by decide +kernel

private def box36653_6_gram219_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram219_run0.bind (run row36653Orientation.signs 8 0x40866084406360524052405165316431543143215380))).map Grid.toRows)
private def box36653_6_gram219_run8 : Option (Grid 11) := box36653_6_gram219_run8Rows.map Grid.ofRows
private theorem box36653_6_gram219_run8_eq : (box36653_6_gram219_run0.bind (run row36653Orientation.signs 8 0x40866084406360524052405165316431543143215380)) = box36653_6_gram219_run8 := by decide +kernel

private def box36653_6_gram219_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram219_run8.bind (run row36653Orientation.signs 3 0x408660844063))).map Grid.toRows)
private def box36653_6_gram219_run16 : Option (Grid 11) := box36653_6_gram219_run16Rows.map Grid.ofRows
private theorem box36653_6_gram219_run16_eq : (box36653_6_gram219_run8.bind (run row36653Orientation.signs 3 0x408660844063)) = box36653_6_gram219_run16 := by decide +kernel

private theorem box36653_6_gram219_run : box36653_6_gram217_right.bind (run row36653Orientation.signs 19 0x4086608440636052405240516531643154314321538053204286618464314380318082508150) = box36653_6_gram219_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x4086608440636052405240516531643154314321538053204286618464314380318082508150 box36653_6_gram219_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x40866084406360524052405165316431543143215380 box36653_6_gram219_run8_eq (box36653_6_gram219_run16_eq))

def box36653_6_gram219 : Tree 11 := .close 19 0x4086608440636052405240516531643154314321538053204286618464314380318082508150
private theorem box36653_6_gram219_checked : box36653_6_gram219.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram217_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram219_run (by decide +kernel)

def box36653_6_gram217 : Tree 11 := .split 15 0x618464834380326061206032405154804210321040515480318081502150 0 8 (82749342637072) box36653_6_gram218 box36653_6_gram219
private theorem box36653_6_gram217_checked : box36653_6_gram217.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram216_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram217_run box36653_6_gram217_left_eq box36653_6_gram217_right_eq box36653_6_gram218_checked box36653_6_gram219_checked

private def box36653_6_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram216_right.bind (run row36653Orientation.signs 8 0x65206120a384603240515480438053203210425140515480318081502150))).map Grid.toRows)
private def box36653_6_gram220_run0 : Option (Grid 11) := box36653_6_gram220_run0Rows.map Grid.ofRows
private theorem box36653_6_gram220_run0_eq : (box36653_6_gram216_right.bind (run row36653Orientation.signs 8 0x65206120a384603240515480438053203210425140515480318081502150)) = box36653_6_gram220_run0 := by decide +kernel

private def box36653_6_gram220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram220_run0.bind (run row36653Orientation.signs 7 0x65206120a3846032405154804380))).map Grid.toRows)
private def box36653_6_gram220_run8 : Option (Grid 11) := box36653_6_gram220_run8Rows.map Grid.ofRows
private theorem box36653_6_gram220_run8_eq : (box36653_6_gram220_run0.bind (run row36653Orientation.signs 7 0x65206120a3846032405154804380)) = box36653_6_gram220_run8 := by decide +kernel

private theorem box36653_6_gram220_run : box36653_6_gram216_right.bind (run row36653Orientation.signs 15 0x65206120a384603240515480438053203210425140515480318081502150) = box36653_6_gram220_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x65206120a384603240515480438053203210425140515480318081502150 box36653_6_gram220_run0_eq (box36653_6_gram220_run8_eq)

private def box36653_6_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram220_run8 0 0 0 8 (82749342637072) false).map Grid.toRows)
private def box36653_6_gram220_left : Option (Grid 11) := box36653_6_gram220_leftRows.map Grid.ofRows
private theorem box36653_6_gram220_left_eq : splitChild? row36653Orientation.signs box36653_6_gram220_run8 0 0 0 8 (82749342637072) false = box36653_6_gram220_left := by decide +kernel

private def box36653_6_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram220_run8 0 0 0 8 (82749342637072) true).map Grid.toRows)
private def box36653_6_gram220_right : Option (Grid 11) := box36653_6_gram220_rightRows.map Grid.ofRows
private theorem box36653_6_gram220_right_eq : splitChild? row36653Orientation.signs box36653_6_gram220_run8 0 0 0 8 (82749342637072) true = box36653_6_gram220_right := by decide +kernel

private def box36653_6_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram220_left.bind (run row36653Orientation.signs 8 0x10844063816260524052613232614251405165315431432132606520612053a842866184a354605264314380531065a861846453a6434051543153804380318082508150))).map Grid.toRows)
private def box36653_6_gram221_run0 : Option (Grid 11) := box36653_6_gram221_run0Rows.map Grid.ofRows
private theorem box36653_6_gram221_run0_eq : (box36653_6_gram220_left.bind (run row36653Orientation.signs 8 0x10844063816260524052613232614251405165315431432132606520612053a842866184a354605264314380531065a861846453a6434051543153804380318082508150)) = box36653_6_gram221_run0 := by decide +kernel

private def box36653_6_gram221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram221_run0.bind (run row36653Orientation.signs 8 0x10844063816260524052613232614251405165315431432132606520612053a842866184a354605264314380531065a861846453))).map Grid.toRows)
private def box36653_6_gram221_run8 : Option (Grid 11) := box36653_6_gram221_run8Rows.map Grid.ofRows
private theorem box36653_6_gram221_run8_eq : (box36653_6_gram221_run0.bind (run row36653Orientation.signs 8 0x10844063816260524052613232614251405165315431432132606520612053a842866184a354605264314380531065a861846453)) = box36653_6_gram221_run8 := by decide +kernel

private def box36653_6_gram221_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram221_run8.bind (run row36653Orientation.signs 8 0x10844063816260524052613232614251405165315431432132606520612053a842866184))).map Grid.toRows)
private def box36653_6_gram221_run16 : Option (Grid 11) := box36653_6_gram221_run16Rows.map Grid.ofRows
private theorem box36653_6_gram221_run16_eq : (box36653_6_gram221_run8.bind (run row36653Orientation.signs 8 0x10844063816260524052613232614251405165315431432132606520612053a842866184)) = box36653_6_gram221_run16 := by decide +kernel

private def box36653_6_gram221_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram221_run16.bind (run row36653Orientation.signs 8 0x1084406381626052405261323261425140516531))).map Grid.toRows)
private def box36653_6_gram221_run24 : Option (Grid 11) := box36653_6_gram221_run24Rows.map Grid.ofRows
private theorem box36653_6_gram221_run24_eq : (box36653_6_gram221_run16.bind (run row36653Orientation.signs 8 0x1084406381626052405261323261425140516531)) = box36653_6_gram221_run24 := by decide +kernel

private def box36653_6_gram221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram221_run24.bind (run row36653Orientation.signs 2 0x10844063))).map Grid.toRows)
private def box36653_6_gram221_run32 : Option (Grid 11) := box36653_6_gram221_run32Rows.map Grid.ofRows
private theorem box36653_6_gram221_run32_eq : (box36653_6_gram221_run24.bind (run row36653Orientation.signs 2 0x10844063)) = box36653_6_gram221_run32 := by decide +kernel

private theorem box36653_6_gram221_run : box36653_6_gram220_left.bind (run row36653Orientation.signs 34 0x10844063816260524052613232614251405165315431432132606520612053a842866184a354605264314380531065a861846453a6434051543153804380318082508150) = box36653_6_gram221_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x10844063816260524052613232614251405165315431432132606520612053a842866184a354605264314380531065a861846453a6434051543153804380318082508150 box36653_6_gram221_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x10844063816260524052613232614251405165315431432132606520612053a842866184a354605264314380531065a861846453 box36653_6_gram221_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x10844063816260524052613232614251405165315431432132606520612053a842866184 box36653_6_gram221_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x1084406381626052405261323261425140516531 box36653_6_gram221_run24_eq (box36653_6_gram221_run32_eq))))

def box36653_6_gram221 : Tree 11 := .close 34 0x10844063816260524052613232614251405165315431432132606520612053a842866184a354605264314380531065a861846453a6434051543153804380318082508150
private theorem box36653_6_gram221_checked : box36653_6_gram221.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram220_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram221_run (by decide +kernel)

private def box36653_6_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram220_right.bind (run row36653Orientation.signs 8 0x408660844063645360524051543165205320321065a8a64360526580438031808150))).map Grid.toRows)
private def box36653_6_gram222_run0 : Option (Grid 11) := box36653_6_gram222_run0Rows.map Grid.ofRows
private theorem box36653_6_gram222_run0_eq : (box36653_6_gram220_right.bind (run row36653Orientation.signs 8 0x408660844063645360524051543165205320321065a8a64360526580438031808150)) = box36653_6_gram222_run0 := by decide +kernel

private def box36653_6_gram222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram222_run0.bind (run row36653Orientation.signs 8 0x408660844063645360524051543165205320))).map Grid.toRows)
private def box36653_6_gram222_run8 : Option (Grid 11) := box36653_6_gram222_run8Rows.map Grid.ofRows
private theorem box36653_6_gram222_run8_eq : (box36653_6_gram222_run0.bind (run row36653Orientation.signs 8 0x408660844063645360524051543165205320)) = box36653_6_gram222_run8 := by decide +kernel

private def box36653_6_gram222_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram222_run8.bind (run row36653Orientation.signs 1 0x4086))).map Grid.toRows)
private def box36653_6_gram222_run16 : Option (Grid 11) := box36653_6_gram222_run16Rows.map Grid.ofRows
private theorem box36653_6_gram222_run16_eq : (box36653_6_gram222_run8.bind (run row36653Orientation.signs 1 0x4086)) = box36653_6_gram222_run16 := by decide +kernel

private theorem box36653_6_gram222_run : box36653_6_gram220_right.bind (run row36653Orientation.signs 17 0x408660844063645360524051543165205320321065a8a64360526580438031808150) = box36653_6_gram222_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x408660844063645360524051543165205320321065a8a64360526580438031808150 box36653_6_gram222_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x408660844063645360524051543165205320 box36653_6_gram222_run8_eq (box36653_6_gram222_run16_eq))

def box36653_6_gram222 : Tree 11 := .close 17 0x408660844063645360524051543165205320321065a8a64360526580438031808150
private theorem box36653_6_gram222_checked : box36653_6_gram222.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram220_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram222_run (by decide +kernel)

def box36653_6_gram220 : Tree 11 := .split 15 0x65206120a384603240515480438053203210425140515480318081502150 0 8 (82749342637072) box36653_6_gram221 box36653_6_gram222
private theorem box36653_6_gram220_checked : box36653_6_gram220.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram216_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram220_run box36653_6_gram220_left_eq box36653_6_gram220_right_eq box36653_6_gram221_checked box36653_6_gram222_checked

def box36653_6_gram216 : Tree 11 := .split 0 0x0 0 5 (184507073086180) box36653_6_gram217 box36653_6_gram220
private theorem box36653_6_gram216_checked : box36653_6_gram216.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram214_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram216_run box36653_6_gram216_left_eq box36653_6_gram216_right_eq box36653_6_gram217_checked box36653_6_gram220_checked

def box36653_6_gram214 : Tree 11 := .split 3 0x405154804051 5 8 (-120908491555489) box36653_6_gram215 box36653_6_gram216
private theorem box36653_6_gram214_checked : box36653_6_gram214.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram202_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram214_run box36653_6_gram214_left_eq box36653_6_gram214_right_eq box36653_6_gram215_checked box36653_6_gram216_checked

def box36653_6_gram202 : Tree 11 := .split 0 0x0 0 8 (70029626330934) box36653_6_gram203 box36653_6_gram214
private theorem box36653_6_gram202_checked : box36653_6_gram202.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram184_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram202_run box36653_6_gram202_left_eq box36653_6_gram202_right_eq box36653_6_gram203_checked box36653_6_gram214_checked

def box36653_6_gram184 : Tree 11 := .split 0 0x0 0 5 (171787356780042) box36653_6_gram185 box36653_6_gram202
private theorem box36653_6_gram184_checked : box36653_6_gram184.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram180_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram184_run box36653_6_gram184_left_eq box36653_6_gram184_right_eq box36653_6_gram185_checked box36653_6_gram202_checked

def box36653_6_gram180 : Tree 11 := .split 1 0xa083 5 8 (-146347924167766) box36653_6_gram181 box36653_6_gram184
theorem box36653_6_gram180_checked : box36653_6_gram180.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram160_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram180_run box36653_6_gram180_left_eq box36653_6_gram180_right_eq box36653_6_gram181_checked box36653_6_gram184_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
