module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box13.Bounds

/-! # Gram checks for row 12134 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12134_13_gram177_run : box12134_13_gram141_right.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram141_right :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram141_right

private def box12134_13_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram141_right 0 0 3 10 (-73001715535640) false).map Grid.toRows)
private def box12134_13_gram177_left : Option (Grid 12) := box12134_13_gram177_leftRows.map Grid.ofRows
private theorem box12134_13_gram177_left_eq : splitChild? row12134Orientation.signs box12134_13_gram141_right 0 0 3 10 (-73001715535640) false = box12134_13_gram177_left := by decide +kernel

private def box12134_13_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram141_right 0 0 3 10 (-73001715535640) true).map Grid.toRows)
private def box12134_13_gram177_right : Option (Grid 12) := box12134_13_gram177_rightRows.map Grid.ofRows
private theorem box12134_13_gram177_right_eq : splitChild? row12134Orientation.signs box12134_13_gram141_right 0 0 3 10 (-73001715535640) true = box12134_13_gram177_right := by decide +kernel

private theorem box12134_13_gram178_run : box12134_13_gram177_left.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram177_left :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram177_left

private def box12134_13_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram177_left 0 0 9 10 (73001715535639) false).map Grid.toRows)
private def box12134_13_gram178_left : Option (Grid 12) := box12134_13_gram178_leftRows.map Grid.ofRows
private theorem box12134_13_gram178_left_eq : splitChild? row12134Orientation.signs box12134_13_gram177_left 0 0 9 10 (73001715535639) false = box12134_13_gram178_left := by decide +kernel

private def box12134_13_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram177_left 0 0 9 10 (73001715535639) true).map Grid.toRows)
private def box12134_13_gram178_right : Option (Grid 12) := box12134_13_gram178_rightRows.map Grid.ofRows
private theorem box12134_13_gram178_right_eq : splitChild? row12134Orientation.signs box12134_13_gram177_left 0 0 9 10 (73001715535639) true = box12134_13_gram178_right := by decide +kernel

private def box12134_13_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram178_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_13_gram179_run0 : Option (Grid 12) := box12134_13_gram179_run0Rows.map Grid.ofRows
private theorem box12134_13_gram179_run0_eq : (box12134_13_gram178_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_13_gram179_run0 := by decide +kernel

private theorem box12134_13_gram179_run : box12134_13_gram178_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_13_gram179_run0 :=
  box12134_13_gram179_run0_eq

def box12134_13_gram179 : Tree 12 := .close 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_13_gram179_checked : box12134_13_gram179.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram178_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram179_run (by decide +kernel)

private def box12134_13_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram178_right.bind (run row12134Orientation.signs 2 0x84b9b4a9))).map Grid.toRows)
private def box12134_13_gram180_run0 : Option (Grid 12) := box12134_13_gram180_run0Rows.map Grid.ofRows
private theorem box12134_13_gram180_run0_eq : (box12134_13_gram178_right.bind (run row12134Orientation.signs 2 0x84b9b4a9)) = box12134_13_gram180_run0 := by decide +kernel

private theorem box12134_13_gram180_run : box12134_13_gram178_right.bind (run row12134Orientation.signs 2 0x84b9b4a9) = box12134_13_gram180_run0 :=
  box12134_13_gram180_run0_eq

private def box12134_13_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram180_run0 0 0 3 9 (186300274118917) false).map Grid.toRows)
private def box12134_13_gram180_left : Option (Grid 12) := box12134_13_gram180_leftRows.map Grid.ofRows
private theorem box12134_13_gram180_left_eq : splitChild? row12134Orientation.signs box12134_13_gram180_run0 0 0 3 9 (186300274118917) false = box12134_13_gram180_left := by decide +kernel

private def box12134_13_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram180_run0 0 0 3 9 (186300274118917) true).map Grid.toRows)
private def box12134_13_gram180_right : Option (Grid 12) := box12134_13_gram180_rightRows.map Grid.ofRows
private theorem box12134_13_gram180_right_eq : splitChild? row12134Orientation.signs box12134_13_gram180_run0 0 0 3 9 (186300274118917) true = box12134_13_gram180_right := by decide +kernel

private def box12134_13_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram180_left.bind (run row12134Orientation.signs 3 0x873181939183))).map Grid.toRows)
private def box12134_13_gram181_run0 : Option (Grid 12) := box12134_13_gram181_run0Rows.map Grid.ofRows
private theorem box12134_13_gram181_run0_eq : (box12134_13_gram180_left.bind (run row12134Orientation.signs 3 0x873181939183)) = box12134_13_gram181_run0 := by decide +kernel

private theorem box12134_13_gram181_run : box12134_13_gram180_left.bind (run row12134Orientation.signs 3 0x873181939183) = box12134_13_gram181_run0 :=
  box12134_13_gram181_run0_eq

private def box12134_13_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram181_run0 0 0 3 10 (-95661427252296) false).map Grid.toRows)
private def box12134_13_gram181_left : Option (Grid 12) := box12134_13_gram181_leftRows.map Grid.ofRows
private theorem box12134_13_gram181_left_eq : splitChild? row12134Orientation.signs box12134_13_gram181_run0 0 0 3 10 (-95661427252296) false = box12134_13_gram181_left := by decide +kernel

private def box12134_13_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram181_run0 0 0 3 10 (-95661427252296) true).map Grid.toRows)
private def box12134_13_gram181_right : Option (Grid 12) := box12134_13_gram181_rightRows.map Grid.ofRows
private theorem box12134_13_gram181_right_eq : splitChild? row12134Orientation.signs box12134_13_gram181_run0 0 0 3 10 (-95661427252296) true = box12134_13_gram181_right := by decide +kernel

private def box12134_13_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram181_left.bind (run row12134Orientation.signs 27 0xa073a04370818741403143a08490439890a4a09490a38493a093a073708184718731903140314398849391838173847143a787a3a893))).map Grid.toRows)
private def box12134_13_gram182_run0 : Option (Grid 12) := box12134_13_gram182_run0Rows.map Grid.ofRows
private theorem box12134_13_gram182_run0_eq : (box12134_13_gram181_left.bind (run row12134Orientation.signs 27 0xa073a04370818741403143a08490439890a4a09490a38493a093a073708184718731903140314398849391838173847143a787a3a893)) = box12134_13_gram182_run0 := by decide +kernel

private theorem box12134_13_gram182_run : box12134_13_gram181_left.bind (run row12134Orientation.signs 27 0xa073a04370818741403143a08490439890a4a09490a38493a093a073708184718731903140314398849391838173847143a787a3a893) = box12134_13_gram182_run0 :=
  box12134_13_gram182_run0_eq

def box12134_13_gram182 : Tree 12 := .close 27 0xa073a04370818741403143a08490439890a4a09490a38493a093a073708184718731903140314398849391838173847143a787a3a893
private theorem box12134_13_gram182_checked : box12134_13_gram182.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram181_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram182_run (by decide +kernel)

private theorem box12134_13_gram183_run : box12134_13_gram181_right.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram181_right :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram181_right

private def box12134_13_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram181_right 0 0 9 10 (95661427252294) false).map Grid.toRows)
private def box12134_13_gram183_left : Option (Grid 12) := box12134_13_gram183_leftRows.map Grid.ofRows
private theorem box12134_13_gram183_left_eq : splitChild? row12134Orientation.signs box12134_13_gram181_right 0 0 9 10 (95661427252294) false = box12134_13_gram183_left := by decide +kernel

private def box12134_13_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram181_right 0 0 9 10 (95661427252294) true).map Grid.toRows)
private def box12134_13_gram183_right : Option (Grid 12) := box12134_13_gram183_rightRows.map Grid.ofRows
private theorem box12134_13_gram183_right_eq : splitChild? row12134Orientation.signs box12134_13_gram181_right 0 0 9 10 (95661427252294) true = box12134_13_gram183_right := by decide +kernel

private theorem box12134_13_gram184_run : box12134_13_gram183_left.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram183_left :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram183_left

private def box12134_13_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram183_left 0 0 3 9 (174970418260589) false).map Grid.toRows)
private def box12134_13_gram184_left : Option (Grid 12) := box12134_13_gram184_leftRows.map Grid.ofRows
private theorem box12134_13_gram184_left_eq : splitChild? row12134Orientation.signs box12134_13_gram183_left 0 0 3 9 (174970418260589) false = box12134_13_gram184_left := by decide +kernel

private def box12134_13_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram183_left 0 0 3 9 (174970418260589) true).map Grid.toRows)
private def box12134_13_gram184_right : Option (Grid 12) := box12134_13_gram184_rightRows.map Grid.ofRows
private theorem box12134_13_gram184_right_eq : splitChild? row12134Orientation.signs box12134_13_gram183_left 0 0 3 9 (174970418260589) true = box12134_13_gram184_right := by decide +kernel

private def box12134_13_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram184_left.bind (run row12134Orientation.signs 15 0x304140a990a4a09490a3a093a073904370819031403143a987a3a8938193))).map Grid.toRows)
private def box12134_13_gram185_run0 : Option (Grid 12) := box12134_13_gram185_run0Rows.map Grid.ofRows
private theorem box12134_13_gram185_run0_eq : (box12134_13_gram184_left.bind (run row12134Orientation.signs 15 0x304140a990a4a09490a3a093a073904370819031403143a987a3a8938193)) = box12134_13_gram185_run0 := by decide +kernel

private theorem box12134_13_gram185_run : box12134_13_gram184_left.bind (run row12134Orientation.signs 15 0x304140a990a4a09490a3a093a073904370819031403143a987a3a8938193) = box12134_13_gram185_run0 :=
  box12134_13_gram185_run0_eq

def box12134_13_gram185 : Tree 12 := .close 15 0x304140a990a4a09490a3a093a073904370819031403143a987a3a8938193
private theorem box12134_13_gram185_checked : box12134_13_gram185.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram184_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram185_run (by decide +kernel)

private def box12134_13_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram184_right.bind (run row12134Orientation.signs 19 0xa910a197a194917497a390a3a093978391838173a07370819741903197a387a3a89381939183))).map Grid.toRows)
private def box12134_13_gram186_run0 : Option (Grid 12) := box12134_13_gram186_run0Rows.map Grid.ofRows
private theorem box12134_13_gram186_run0_eq : (box12134_13_gram184_right.bind (run row12134Orientation.signs 19 0xa910a197a194917497a390a3a093978391838173a07370819741903197a387a3a89381939183)) = box12134_13_gram186_run0 := by decide +kernel

private theorem box12134_13_gram186_run : box12134_13_gram184_right.bind (run row12134Orientation.signs 19 0xa910a197a194917497a390a3a093978391838173a07370819741903197a387a3a89381939183) = box12134_13_gram186_run0 :=
  box12134_13_gram186_run0_eq

def box12134_13_gram186 : Tree 12 := .close 19 0xa910a197a194917497a390a3a093978391838173a07370819741903197a387a3a89381939183
private theorem box12134_13_gram186_checked : box12134_13_gram186.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram184_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram186_run (by decide +kernel)

def box12134_13_gram184 : Tree 12 := .split 0 0x0 3 9 (174970418260589) box12134_13_gram185 box12134_13_gram186
private theorem box12134_13_gram184_checked : box12134_13_gram184.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram183_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram184_run box12134_13_gram184_left_eq box12134_13_gram184_right_eq box12134_13_gram185_checked box12134_13_gram186_checked

private def box12134_13_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram183_right.bind (run row12134Orientation.signs 19 0x40314390431040a990a4a094a093403143a943988471903190a391838173a073708187a3a893))).map Grid.toRows)
private def box12134_13_gram187_run0 : Option (Grid 12) := box12134_13_gram187_run0Rows.map Grid.ofRows
private theorem box12134_13_gram187_run0_eq : (box12134_13_gram183_right.bind (run row12134Orientation.signs 19 0x40314390431040a990a4a094a093403143a943988471903190a391838173a073708187a3a893)) = box12134_13_gram187_run0 := by decide +kernel

private theorem box12134_13_gram187_run : box12134_13_gram183_right.bind (run row12134Orientation.signs 19 0x40314390431040a990a4a094a093403143a943988471903190a391838173a073708187a3a893) = box12134_13_gram187_run0 :=
  box12134_13_gram187_run0_eq

def box12134_13_gram187 : Tree 12 := .close 19 0x40314390431040a990a4a094a093403143a943988471903190a391838173a073708187a3a893
private theorem box12134_13_gram187_checked : box12134_13_gram187.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram183_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram187_run (by decide +kernel)

def box12134_13_gram183 : Tree 12 := .split 0 0x0 9 10 (95661427252294) box12134_13_gram184 box12134_13_gram187
private theorem box12134_13_gram183_checked : box12134_13_gram183.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram181_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram183_run box12134_13_gram183_left_eq box12134_13_gram183_right_eq box12134_13_gram184_checked box12134_13_gram187_checked

def box12134_13_gram181 : Tree 12 := .split 3 0x873181939183 3 10 (-95661427252296) box12134_13_gram182 box12134_13_gram183
private theorem box12134_13_gram181_checked : box12134_13_gram181.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram180_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram181_run box12134_13_gram181_left_eq box12134_13_gram181_right_eq box12134_13_gram182_checked box12134_13_gram183_checked

private def box12134_13_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram180_right.bind (run row12134Orientation.signs 10 0x40314310403170818731903143a9439881939183))).map Grid.toRows)
private def box12134_13_gram188_run0 : Option (Grid 12) := box12134_13_gram188_run0Rows.map Grid.ofRows
private theorem box12134_13_gram188_run0_eq : (box12134_13_gram180_right.bind (run row12134Orientation.signs 10 0x40314310403170818731903143a9439881939183)) = box12134_13_gram188_run0 := by decide +kernel

private theorem box12134_13_gram188_run : box12134_13_gram180_right.bind (run row12134Orientation.signs 10 0x40314310403170818731903143a9439881939183) = box12134_13_gram188_run0 :=
  box12134_13_gram188_run0_eq

private def box12134_13_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram188_run0 0 0 3 10 (-95661427252296) false).map Grid.toRows)
private def box12134_13_gram188_left : Option (Grid 12) := box12134_13_gram188_leftRows.map Grid.ofRows
private theorem box12134_13_gram188_left_eq : splitChild? row12134Orientation.signs box12134_13_gram188_run0 0 0 3 10 (-95661427252296) false = box12134_13_gram188_left := by decide +kernel

private def box12134_13_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram188_run0 0 0 3 10 (-95661427252296) true).map Grid.toRows)
private def box12134_13_gram188_right : Option (Grid 12) := box12134_13_gram188_rightRows.map Grid.ofRows
private theorem box12134_13_gram188_right_eq : splitChild? row12134Orientation.signs box12134_13_gram188_run0 0 0 3 10 (-95661427252296) true = box12134_13_gram188_right := by decide +kernel

private def box12134_13_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram188_left.bind (run row12134Orientation.signs 10 0x90a490a3a07370814081849087a390a3a893a073))).map Grid.toRows)
private def box12134_13_gram189_run0 : Option (Grid 12) := box12134_13_gram189_run0Rows.map Grid.ofRows
private theorem box12134_13_gram189_run0_eq : (box12134_13_gram188_left.bind (run row12134Orientation.signs 10 0x90a490a3a07370814081849087a390a3a893a073)) = box12134_13_gram189_run0 := by decide +kernel

private theorem box12134_13_gram189_run : box12134_13_gram188_left.bind (run row12134Orientation.signs 10 0x90a490a3a07370814081849087a390a3a893a073) = box12134_13_gram189_run0 :=
  box12134_13_gram189_run0_eq

def box12134_13_gram189 : Tree 12 := .close 10 0x90a490a3a07370814081849087a390a3a893a073
private theorem box12134_13_gram189_checked : box12134_13_gram189.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram188_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram189_run (by decide +kernel)

private def box12134_13_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram188_right.bind (run row12134Orientation.signs 25 0xa073a39090a4a094708490a3a073708140818741849090a4a0934081849090a490a3a07370814031431087a3a89340314310))).map Grid.toRows)
private def box12134_13_gram190_run0 : Option (Grid 12) := box12134_13_gram190_run0Rows.map Grid.ofRows
private theorem box12134_13_gram190_run0_eq : (box12134_13_gram188_right.bind (run row12134Orientation.signs 25 0xa073a39090a4a094708490a3a073708140818741849090a4a0934081849090a490a3a07370814031431087a3a89340314310)) = box12134_13_gram190_run0 := by decide +kernel

private theorem box12134_13_gram190_run : box12134_13_gram188_right.bind (run row12134Orientation.signs 25 0xa073a39090a4a094708490a3a073708140818741849090a4a0934081849090a490a3a07370814031431087a3a89340314310) = box12134_13_gram190_run0 :=
  box12134_13_gram190_run0_eq

def box12134_13_gram190 : Tree 12 := .close 25 0xa073a39090a4a094708490a3a073708140818741849090a4a0934081849090a490a3a07370814031431087a3a89340314310
private theorem box12134_13_gram190_checked : box12134_13_gram190.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram188_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram190_run (by decide +kernel)

def box12134_13_gram188 : Tree 12 := .split 10 0x40314310403170818731903143a9439881939183 3 10 (-95661427252296) box12134_13_gram189 box12134_13_gram190
private theorem box12134_13_gram188_checked : box12134_13_gram188.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram180_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram188_run box12134_13_gram188_left_eq box12134_13_gram188_right_eq box12134_13_gram189_checked box12134_13_gram190_checked

def box12134_13_gram180 : Tree 12 := .split 2 0x84b9b4a9 3 9 (186300274118917) box12134_13_gram181 box12134_13_gram188
private theorem box12134_13_gram180_checked : box12134_13_gram180.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram178_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram180_run box12134_13_gram180_left_eq box12134_13_gram180_right_eq box12134_13_gram181_checked box12134_13_gram188_checked

def box12134_13_gram178 : Tree 12 := .split 0 0x0 9 10 (73001715535639) box12134_13_gram179 box12134_13_gram180
private theorem box12134_13_gram178_checked : box12134_13_gram178.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram177_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram178_run box12134_13_gram178_left_eq box12134_13_gram178_right_eq box12134_13_gram179_checked box12134_13_gram180_checked

private theorem box12134_13_gram191_run : box12134_13_gram177_right.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram177_right :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram177_right

private def box12134_13_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram177_right 0 0 9 10 (73001715535639) false).map Grid.toRows)
private def box12134_13_gram191_left : Option (Grid 12) := box12134_13_gram191_leftRows.map Grid.ofRows
private theorem box12134_13_gram191_left_eq : splitChild? row12134Orientation.signs box12134_13_gram177_right 0 0 9 10 (73001715535639) false = box12134_13_gram191_left := by decide +kernel

private def box12134_13_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram177_right 0 0 9 10 (73001715535639) true).map Grid.toRows)
private def box12134_13_gram191_right : Option (Grid 12) := box12134_13_gram191_rightRows.map Grid.ofRows
private theorem box12134_13_gram191_right_eq : splitChild? row12134Orientation.signs box12134_13_gram177_right 0 0 9 10 (73001715535639) true = box12134_13_gram191_right := by decide +kernel

private def box12134_13_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram191_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_13_gram192_run0 : Option (Grid 12) := box12134_13_gram192_run0Rows.map Grid.ofRows
private theorem box12134_13_gram192_run0_eq : (box12134_13_gram191_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_13_gram192_run0 := by decide +kernel

private theorem box12134_13_gram192_run : box12134_13_gram191_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_13_gram192_run0 :=
  box12134_13_gram192_run0_eq

def box12134_13_gram192 : Tree 12 := .close 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_13_gram192_checked : box12134_13_gram192.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram191_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram192_run (by decide +kernel)

private def box12134_13_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram191_right.bind (run row12134Orientation.signs 2 0x84b9b4a9))).map Grid.toRows)
private def box12134_13_gram193_run0 : Option (Grid 12) := box12134_13_gram193_run0Rows.map Grid.ofRows
private theorem box12134_13_gram193_run0_eq : (box12134_13_gram191_right.bind (run row12134Orientation.signs 2 0x84b9b4a9)) = box12134_13_gram193_run0 := by decide +kernel

private theorem box12134_13_gram193_run : box12134_13_gram191_right.bind (run row12134Orientation.signs 2 0x84b9b4a9) = box12134_13_gram193_run0 :=
  box12134_13_gram193_run0_eq

private def box12134_13_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram193_run0 0 0 3 9 (186300274118917) false).map Grid.toRows)
private def box12134_13_gram193_left : Option (Grid 12) := box12134_13_gram193_leftRows.map Grid.ofRows
private theorem box12134_13_gram193_left_eq : splitChild? row12134Orientation.signs box12134_13_gram193_run0 0 0 3 9 (186300274118917) false = box12134_13_gram193_left := by decide +kernel

private def box12134_13_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram193_run0 0 0 3 9 (186300274118917) true).map Grid.toRows)
private def box12134_13_gram193_right : Option (Grid 12) := box12134_13_gram193_rightRows.map Grid.ofRows
private theorem box12134_13_gram193_right_eq : splitChild? row12134Orientation.signs box12134_13_gram193_run0 0 0 3 9 (186300274118917) true = box12134_13_gram193_right := by decide +kernel

private def box12134_13_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram193_left.bind (run row12134Orientation.signs 1 0x9183))).map Grid.toRows)
private def box12134_13_gram194_run0 : Option (Grid 12) := box12134_13_gram194_run0Rows.map Grid.ofRows
private theorem box12134_13_gram194_run0_eq : (box12134_13_gram193_left.bind (run row12134Orientation.signs 1 0x9183)) = box12134_13_gram194_run0 := by decide +kernel

private theorem box12134_13_gram194_run : box12134_13_gram193_left.bind (run row12134Orientation.signs 1 0x9183) = box12134_13_gram194_run0 :=
  box12134_13_gram194_run0_eq

private def box12134_13_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram194_run0 0 0 3 10 (-50342003818984) false).map Grid.toRows)
private def box12134_13_gram194_left : Option (Grid 12) := box12134_13_gram194_leftRows.map Grid.ofRows
private theorem box12134_13_gram194_left_eq : splitChild? row12134Orientation.signs box12134_13_gram194_run0 0 0 3 10 (-50342003818984) false = box12134_13_gram194_left := by decide +kernel

private def box12134_13_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram194_run0 0 0 3 10 (-50342003818984) true).map Grid.toRows)
private def box12134_13_gram194_right : Option (Grid 12) := box12134_13_gram194_rightRows.map Grid.ofRows
private theorem box12134_13_gram194_right_eq : splitChild? row12134Orientation.signs box12134_13_gram194_run0 0 0 3 10 (-50342003818984) true = box12134_13_gram194_right := by decide +kernel

private theorem box12134_13_gram195_run : box12134_13_gram194_left.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram194_left :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram194_left

private def box12134_13_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram194_left 0 0 9 10 (95661427252294) false).map Grid.toRows)
private def box12134_13_gram195_left : Option (Grid 12) := box12134_13_gram195_leftRows.map Grid.ofRows
private theorem box12134_13_gram195_left_eq : splitChild? row12134Orientation.signs box12134_13_gram194_left 0 0 9 10 (95661427252294) false = box12134_13_gram195_left := by decide +kernel

private def box12134_13_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram194_left 0 0 9 10 (95661427252294) true).map Grid.toRows)
private def box12134_13_gram195_right : Option (Grid 12) := box12134_13_gram195_rightRows.map Grid.ofRows
private theorem box12134_13_gram195_right_eq : splitChild? row12134Orientation.signs box12134_13_gram194_left 0 0 9 10 (95661427252294) true = box12134_13_gram195_right := by decide +kernel

private def box12134_13_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram195_left.bind (run row12134Orientation.signs 3 0x403164b9b4a9))).map Grid.toRows)
private def box12134_13_gram196_run0 : Option (Grid 12) := box12134_13_gram196_run0Rows.map Grid.ofRows
private theorem box12134_13_gram196_run0_eq : (box12134_13_gram195_left.bind (run row12134Orientation.signs 3 0x403164b9b4a9)) = box12134_13_gram196_run0 := by decide +kernel

private theorem box12134_13_gram196_run : box12134_13_gram195_left.bind (run row12134Orientation.signs 3 0x403164b9b4a9) = box12134_13_gram196_run0 :=
  box12134_13_gram196_run0_eq

private def box12134_13_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram196_run0 0 0 3 9 (174970418260589) false).map Grid.toRows)
private def box12134_13_gram196_left : Option (Grid 12) := box12134_13_gram196_leftRows.map Grid.ofRows
private theorem box12134_13_gram196_left_eq : splitChild? row12134Orientation.signs box12134_13_gram196_run0 0 0 3 9 (174970418260589) false = box12134_13_gram196_left := by decide +kernel

private def box12134_13_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram196_run0 0 0 3 9 (174970418260589) true).map Grid.toRows)
private def box12134_13_gram196_right : Option (Grid 12) := box12134_13_gram196_rightRows.map Grid.ofRows
private theorem box12134_13_gram196_right_eq : splitChild? row12134Orientation.signs box12134_13_gram196_run0 0 0 3 9 (174970418260589) true = box12134_13_gram196_right := by decide +kernel

private def box12134_13_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram196_left.bind (run row12134Orientation.signs 32 0xb076b0a4b794a094608470a3849370937483807364524231403154a021a084903240a1304310421086a790a4a09487a342a390a3a07387314031a89043a9a69781937193a09370939173a07343917091973190314310917497a390a39783a0737081408184a987a3a8938193))).map Grid.toRows)
private def box12134_13_gram197_run0 : Option (Grid 12) := box12134_13_gram197_run0Rows.map Grid.ofRows
private theorem box12134_13_gram197_run0_eq : (box12134_13_gram196_left.bind (run row12134Orientation.signs 32 0xb076b0a4b794a094608470a3849370937483807364524231403154a021a084903240a1304310421086a790a4a09487a342a390a3a07387314031a89043a9a69781937193a09370939173a07343917091973190314310917497a390a39783a0737081408184a987a3a8938193)) = box12134_13_gram197_run0 := by decide +kernel

private def box12134_13_gram197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram197_run0.bind (run row12134Orientation.signs 22 0xb076b0a4b794a094608470a3849370937483807364524231403154a021a084903240a1304310421086a790a4))).map Grid.toRows)
private def box12134_13_gram197_run32 : Option (Grid 12) := box12134_13_gram197_run32Rows.map Grid.ofRows
private theorem box12134_13_gram197_run32_eq : (box12134_13_gram197_run0.bind (run row12134Orientation.signs 22 0xb076b0a4b794a094608470a3849370937483807364524231403154a021a084903240a1304310421086a790a4)) = box12134_13_gram197_run32 := by decide +kernel

private theorem box12134_13_gram197_run : box12134_13_gram196_left.bind (run row12134Orientation.signs 54 0xb076b0a4b794a094608470a3849370937483807364524231403154a021a084903240a1304310421086a790a4a09487a342a390a3a07387314031a89043a9a69781937193a09370939173a07343917091973190314310917497a390a39783a0737081408184a987a3a8938193) = box12134_13_gram197_run32 :=
  run_from_eq row12134Orientation.signs 32 22 0xb076b0a4b794a094608470a3849370937483807364524231403154a021a084903240a1304310421086a790a4a09487a342a390a3a07387314031a89043a9a69781937193a09370939173a07343917091973190314310917497a390a39783a0737081408184a987a3a8938193 box12134_13_gram197_run0_eq (box12134_13_gram197_run32_eq)

def box12134_13_gram197 : Tree 12 := .close 54 0xb076b0a4b794a094608470a3849370937483807364524231403154a021a084903240a1304310421086a790a4a09487a342a390a3a07387314031a89043a9a69781937193a09370939173a07343917091973190314310917497a390a39783a0737081408184a987a3a8938193
private theorem box12134_13_gram197_checked : box12134_13_gram197.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram196_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram197_run (by decide +kernel)

private def box12134_13_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram196_right.bind (run row12134Orientation.signs 22 0x4390431040a990a4a09490a3a0734031431043a97093439140819031917497a3978384a987a3a89381939183))).map Grid.toRows)
private def box12134_13_gram198_run0 : Option (Grid 12) := box12134_13_gram198_run0Rows.map Grid.ofRows
private theorem box12134_13_gram198_run0_eq : (box12134_13_gram196_right.bind (run row12134Orientation.signs 22 0x4390431040a990a4a09490a3a0734031431043a97093439140819031917497a3978384a987a3a89381939183)) = box12134_13_gram198_run0 := by decide +kernel

private theorem box12134_13_gram198_run : box12134_13_gram196_right.bind (run row12134Orientation.signs 22 0x4390431040a990a4a09490a3a0734031431043a97093439140819031917497a3978384a987a3a89381939183) = box12134_13_gram198_run0 :=
  box12134_13_gram198_run0_eq

def box12134_13_gram198 : Tree 12 := .close 22 0x4390431040a990a4a09490a3a0734031431043a97093439140819031917497a3978384a987a3a89381939183
private theorem box12134_13_gram198_checked : box12134_13_gram198.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram196_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram198_run (by decide +kernel)

def box12134_13_gram196 : Tree 12 := .split 3 0x403164b9b4a9 3 9 (174970418260589) box12134_13_gram197 box12134_13_gram198
private theorem box12134_13_gram196_checked : box12134_13_gram196.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram195_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram196_run box12134_13_gram196_left_eq box12134_13_gram196_right_eq box12134_13_gram197_checked box12134_13_gram198_checked

private def box12134_13_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram195_right.bind (run row12134Orientation.signs 3 0x84b9b8a9b4a9))).map Grid.toRows)
private def box12134_13_gram199_run0 : Option (Grid 12) := box12134_13_gram199_run0Rows.map Grid.ofRows
private theorem box12134_13_gram199_run0_eq : (box12134_13_gram195_right.bind (run row12134Orientation.signs 3 0x84b9b8a9b4a9)) = box12134_13_gram199_run0 := by decide +kernel

private theorem box12134_13_gram199_run : box12134_13_gram195_right.bind (run row12134Orientation.signs 3 0x84b9b8a9b4a9) = box12134_13_gram199_run0 :=
  box12134_13_gram199_run0_eq

private def box12134_13_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram199_run0 0 0 3 9 (174970418260589) false).map Grid.toRows)
private def box12134_13_gram199_left : Option (Grid 12) := box12134_13_gram199_leftRows.map Grid.ofRows
private theorem box12134_13_gram199_left_eq : splitChild? row12134Orientation.signs box12134_13_gram199_run0 0 0 3 9 (174970418260589) false = box12134_13_gram199_left := by decide +kernel

private def box12134_13_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram199_run0 0 0 3 9 (174970418260589) true).map Grid.toRows)
private def box12134_13_gram199_right : Option (Grid 12) := box12134_13_gram199_rightRows.map Grid.ofRows
private theorem box12134_13_gram199_right_eq : splitChild? row12134Orientation.signs box12134_13_gram199_run0 0 0 3 9 (174970418260589) true = box12134_13_gram199_right := by decide +kernel

private def box12134_13_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram199_left.bind (run row12134Orientation.signs 15 0x431040a990a4a09490a3a0737081a0419031403143a9a19487a3a8938193))).map Grid.toRows)
private def box12134_13_gram200_run0 : Option (Grid 12) := box12134_13_gram200_run0Rows.map Grid.ofRows
private theorem box12134_13_gram200_run0_eq : (box12134_13_gram199_left.bind (run row12134Orientation.signs 15 0x431040a990a4a09490a3a0737081a0419031403143a9a19487a3a8938193)) = box12134_13_gram200_run0 := by decide +kernel

private theorem box12134_13_gram200_run : box12134_13_gram199_left.bind (run row12134Orientation.signs 15 0x431040a990a4a09490a3a0737081a0419031403143a9a19487a3a8938193) = box12134_13_gram200_run0 :=
  box12134_13_gram200_run0_eq

def box12134_13_gram200 : Tree 12 := .close 15 0x431040a990a4a09490a3a0737081a0419031403143a9a19487a3a8938193
private theorem box12134_13_gram200_checked : box12134_13_gram200.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram199_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram200_run (by decide +kernel)

private def box12134_13_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram199_right.bind (run row12134Orientation.signs 17 0x30a1a130a0944081849090a3a093a0737081408190314031a19487a3a89381939183))).map Grid.toRows)
private def box12134_13_gram201_run0 : Option (Grid 12) := box12134_13_gram201_run0Rows.map Grid.ofRows
private theorem box12134_13_gram201_run0_eq : (box12134_13_gram199_right.bind (run row12134Orientation.signs 17 0x30a1a130a0944081849090a3a093a0737081408190314031a19487a3a89381939183)) = box12134_13_gram201_run0 := by decide +kernel

private theorem box12134_13_gram201_run : box12134_13_gram199_right.bind (run row12134Orientation.signs 17 0x30a1a130a0944081849090a3a093a0737081408190314031a19487a3a89381939183) = box12134_13_gram201_run0 :=
  box12134_13_gram201_run0_eq

def box12134_13_gram201 : Tree 12 := .close 17 0x30a1a130a0944081849090a3a093a0737081408190314031a19487a3a89381939183
private theorem box12134_13_gram201_checked : box12134_13_gram201.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram199_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram201_run (by decide +kernel)

def box12134_13_gram199 : Tree 12 := .split 3 0x84b9b8a9b4a9 3 9 (174970418260589) box12134_13_gram200 box12134_13_gram201
private theorem box12134_13_gram199_checked : box12134_13_gram199.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram195_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram199_run box12134_13_gram199_left_eq box12134_13_gram199_right_eq box12134_13_gram200_checked box12134_13_gram201_checked

def box12134_13_gram195 : Tree 12 := .split 0 0x0 9 10 (95661427252294) box12134_13_gram196 box12134_13_gram199
private theorem box12134_13_gram195_checked : box12134_13_gram195.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram194_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram195_run box12134_13_gram195_left_eq box12134_13_gram195_right_eq box12134_13_gram196_checked box12134_13_gram199_checked

private def box12134_13_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram194_right.bind (run row12134Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box12134_13_gram202_run0 : Option (Grid 12) := box12134_13_gram202_run0Rows.map Grid.ofRows
private theorem box12134_13_gram202_run0_eq : (box12134_13_gram194_right.bind (run row12134Orientation.signs 1 0x87a3)) = box12134_13_gram202_run0 := by decide +kernel

private theorem box12134_13_gram202_run : box12134_13_gram194_right.bind (run row12134Orientation.signs 1 0x87a3) = box12134_13_gram202_run0 :=
  box12134_13_gram202_run0_eq

private def box12134_13_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram202_run0 0 0 9 10 (95661427252294) false).map Grid.toRows)
private def box12134_13_gram202_left : Option (Grid 12) := box12134_13_gram202_leftRows.map Grid.ofRows
private theorem box12134_13_gram202_left_eq : splitChild? row12134Orientation.signs box12134_13_gram202_run0 0 0 9 10 (95661427252294) false = box12134_13_gram202_left := by decide +kernel

private def box12134_13_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram202_run0 0 0 9 10 (95661427252294) true).map Grid.toRows)
private def box12134_13_gram202_right : Option (Grid 12) := box12134_13_gram202_rightRows.map Grid.ofRows
private theorem box12134_13_gram202_right_eq : splitChild? row12134Orientation.signs box12134_13_gram202_run0 0 0 9 10 (95661427252294) true = box12134_13_gram202_right := by decide +kernel

private def box12134_13_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram202_left.bind (run row12134Orientation.signs 5 0x43919174978387a3a893))).map Grid.toRows)
private def box12134_13_gram203_run0 : Option (Grid 12) := box12134_13_gram203_run0Rows.map Grid.ofRows
private theorem box12134_13_gram203_run0_eq : (box12134_13_gram202_left.bind (run row12134Orientation.signs 5 0x43919174978387a3a893)) = box12134_13_gram203_run0 := by decide +kernel

private theorem box12134_13_gram203_run : box12134_13_gram202_left.bind (run row12134Orientation.signs 5 0x43919174978387a3a893) = box12134_13_gram203_run0 :=
  box12134_13_gram203_run0_eq

private def box12134_13_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram203_run0 0 0 3 9 (174970418260589) false).map Grid.toRows)
private def box12134_13_gram203_left : Option (Grid 12) := box12134_13_gram203_leftRows.map Grid.ofRows
private theorem box12134_13_gram203_left_eq : splitChild? row12134Orientation.signs box12134_13_gram203_run0 0 0 3 9 (174970418260589) false = box12134_13_gram203_left := by decide +kernel

private def box12134_13_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram203_run0 0 0 3 9 (174970418260589) true).map Grid.toRows)
private def box12134_13_gram203_right : Option (Grid 12) := box12134_13_gram203_rightRows.map Grid.ofRows
private theorem box12134_13_gram203_right_eq : splitChild? row12134Orientation.signs box12134_13_gram203_run0 0 0 3 9 (174970418260589) true = box12134_13_gram203_right := by decide +kernel

private def box12134_13_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram203_left.bind (run row12134Orientation.signs 2 0x304143a9))).map Grid.toRows)
private def box12134_13_gram204_run0 : Option (Grid 12) := box12134_13_gram204_run0Rows.map Grid.ofRows
private theorem box12134_13_gram204_run0_eq : (box12134_13_gram203_left.bind (run row12134Orientation.signs 2 0x304143a9)) = box12134_13_gram204_run0 := by decide +kernel

private theorem box12134_13_gram204_run : box12134_13_gram203_left.bind (run row12134Orientation.signs 2 0x304143a9) = box12134_13_gram204_run0 :=
  box12134_13_gram204_run0_eq

def box12134_13_gram204 : Tree 12 := .close 2 0x304143a9
private theorem box12134_13_gram204_checked : box12134_13_gram204.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram203_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram204_run (by decide +kernel)

private def box12134_13_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram203_right.bind (run row12134Orientation.signs 3 0x304143a94391))).map Grid.toRows)
private def box12134_13_gram205_run0 : Option (Grid 12) := box12134_13_gram205_run0Rows.map Grid.ofRows
private theorem box12134_13_gram205_run0_eq : (box12134_13_gram203_right.bind (run row12134Orientation.signs 3 0x304143a94391)) = box12134_13_gram205_run0 := by decide +kernel

private theorem box12134_13_gram205_run : box12134_13_gram203_right.bind (run row12134Orientation.signs 3 0x304143a94391) = box12134_13_gram205_run0 :=
  box12134_13_gram205_run0_eq

def box12134_13_gram205 : Tree 12 := .close 3 0x304143a94391
private theorem box12134_13_gram205_checked : box12134_13_gram205.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram203_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram205_run (by decide +kernel)

def box12134_13_gram203 : Tree 12 := .split 5 0x43919174978387a3a893 3 9 (174970418260589) box12134_13_gram204 box12134_13_gram205
private theorem box12134_13_gram203_checked : box12134_13_gram203.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram202_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram203_run box12134_13_gram203_left_eq box12134_13_gram203_right_eq box12134_13_gram204_checked box12134_13_gram205_checked

private theorem box12134_13_gram206_run : box12134_13_gram202_right.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram202_right :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram202_right

private def box12134_13_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram202_right 0 0 3 9 (174970418260589) false).map Grid.toRows)
private def box12134_13_gram206_left : Option (Grid 12) := box12134_13_gram206_leftRows.map Grid.ofRows
private theorem box12134_13_gram206_left_eq : splitChild? row12134Orientation.signs box12134_13_gram202_right 0 0 3 9 (174970418260589) false = box12134_13_gram206_left := by decide +kernel

private def box12134_13_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram202_right 0 0 3 9 (174970418260589) true).map Grid.toRows)
private def box12134_13_gram206_right : Option (Grid 12) := box12134_13_gram206_rightRows.map Grid.ofRows
private theorem box12134_13_gram206_right_eq : splitChild? row12134Orientation.signs box12134_13_gram202_right 0 0 3 9 (174970418260589) true = box12134_13_gram206_right := by decide +kernel

private def box12134_13_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram206_left.bind (run row12134Orientation.signs 2 0x304143a9))).map Grid.toRows)
private def box12134_13_gram207_run0 : Option (Grid 12) := box12134_13_gram207_run0Rows.map Grid.ofRows
private theorem box12134_13_gram207_run0_eq : (box12134_13_gram206_left.bind (run row12134Orientation.signs 2 0x304143a9)) = box12134_13_gram207_run0 := by decide +kernel

private theorem box12134_13_gram207_run : box12134_13_gram206_left.bind (run row12134Orientation.signs 2 0x304143a9) = box12134_13_gram207_run0 :=
  box12134_13_gram207_run0_eq

def box12134_13_gram207 : Tree 12 := .close 2 0x304143a9
private theorem box12134_13_gram207_checked : box12134_13_gram207.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram206_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram207_run (by decide +kernel)

private def box12134_13_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram206_right.bind (run row12134Orientation.signs 5 0x304143a9439191749783))).map Grid.toRows)
private def box12134_13_gram208_run0 : Option (Grid 12) := box12134_13_gram208_run0Rows.map Grid.ofRows
private theorem box12134_13_gram208_run0_eq : (box12134_13_gram206_right.bind (run row12134Orientation.signs 5 0x304143a9439191749783)) = box12134_13_gram208_run0 := by decide +kernel

private theorem box12134_13_gram208_run : box12134_13_gram206_right.bind (run row12134Orientation.signs 5 0x304143a9439191749783) = box12134_13_gram208_run0 :=
  box12134_13_gram208_run0_eq

def box12134_13_gram208 : Tree 12 := .close 5 0x304143a9439191749783
private theorem box12134_13_gram208_checked : box12134_13_gram208.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram206_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram208_run (by decide +kernel)

def box12134_13_gram206 : Tree 12 := .split 0 0x0 3 9 (174970418260589) box12134_13_gram207 box12134_13_gram208
private theorem box12134_13_gram206_checked : box12134_13_gram206.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram202_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram206_run box12134_13_gram206_left_eq box12134_13_gram206_right_eq box12134_13_gram207_checked box12134_13_gram208_checked

def box12134_13_gram202 : Tree 12 := .split 1 0x87a3 9 10 (95661427252294) box12134_13_gram203 box12134_13_gram206
private theorem box12134_13_gram202_checked : box12134_13_gram202.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram194_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram202_run box12134_13_gram202_left_eq box12134_13_gram202_right_eq box12134_13_gram203_checked box12134_13_gram206_checked

def box12134_13_gram194 : Tree 12 := .split 1 0x9183 3 10 (-50342003818984) box12134_13_gram195 box12134_13_gram202
private theorem box12134_13_gram194_checked : box12134_13_gram194.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram193_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram194_run box12134_13_gram194_left_eq box12134_13_gram194_right_eq box12134_13_gram195_checked box12134_13_gram202_checked

private def box12134_13_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram193_right.bind (run row12134Orientation.signs 6 0x90314398a194819391839083))).map Grid.toRows)
private def box12134_13_gram209_run0 : Option (Grid 12) := box12134_13_gram209_run0Rows.map Grid.ofRows
private theorem box12134_13_gram209_run0_eq : (box12134_13_gram193_right.bind (run row12134Orientation.signs 6 0x90314398a194819391839083)) = box12134_13_gram209_run0 := by decide +kernel

private theorem box12134_13_gram209_run : box12134_13_gram193_right.bind (run row12134Orientation.signs 6 0x90314398a194819391839083) = box12134_13_gram209_run0 :=
  box12134_13_gram209_run0_eq

private def box12134_13_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram209_run0 0 0 3 10 (-50342003818984) false).map Grid.toRows)
private def box12134_13_gram209_left : Option (Grid 12) := box12134_13_gram209_leftRows.map Grid.ofRows
private theorem box12134_13_gram209_left_eq : splitChild? row12134Orientation.signs box12134_13_gram209_run0 0 0 3 10 (-50342003818984) false = box12134_13_gram209_left := by decide +kernel

private def box12134_13_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram209_run0 0 0 3 10 (-50342003818984) true).map Grid.toRows)
private def box12134_13_gram209_right : Option (Grid 12) := box12134_13_gram209_rightRows.map Grid.ofRows
private theorem box12134_13_gram209_right_eq : splitChild? row12134Orientation.signs box12134_13_gram209_run0 0 0 3 10 (-50342003818984) true = box12134_13_gram209_right := by decide +kernel

private def box12134_13_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram209_left.bind (run row12134Orientation.signs 7 0x4031431040314310a07370814031))).map Grid.toRows)
private def box12134_13_gram210_run0 : Option (Grid 12) := box12134_13_gram210_run0Rows.map Grid.ofRows
private theorem box12134_13_gram210_run0_eq : (box12134_13_gram209_left.bind (run row12134Orientation.signs 7 0x4031431040314310a07370814031)) = box12134_13_gram210_run0 := by decide +kernel

private theorem box12134_13_gram210_run : box12134_13_gram209_left.bind (run row12134Orientation.signs 7 0x4031431040314310a07370814031) = box12134_13_gram210_run0 :=
  box12134_13_gram210_run0_eq

private def box12134_13_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram210_run0 0 0 9 10 (95661427252294) false).map Grid.toRows)
private def box12134_13_gram210_left : Option (Grid 12) := box12134_13_gram210_leftRows.map Grid.ofRows
private theorem box12134_13_gram210_left_eq : splitChild? row12134Orientation.signs box12134_13_gram210_run0 0 0 9 10 (95661427252294) false = box12134_13_gram210_left := by decide +kernel

private def box12134_13_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram210_run0 0 0 9 10 (95661427252294) true).map Grid.toRows)
private def box12134_13_gram210_right : Option (Grid 12) := box12134_13_gram210_rightRows.map Grid.ofRows
private theorem box12134_13_gram210_right_eq : splitChild? row12134Orientation.signs box12134_13_gram210_run0 0 0 9 10 (95661427252294) true = box12134_13_gram210_right := by decide +kernel

private def box12134_13_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram210_left.bind (run row12134Orientation.signs 32 0xb562b231b3a021a021303210b1a9b1a491a4b0a44081a03121a08490a130a0944081849090a4a0934081849090a44081849090a44081849090a4a0414031431043984031849043104031439890a3a073708184b9b8a9b4a9b3a987a3a893))).map Grid.toRows)
private def box12134_13_gram211_run0 : Option (Grid 12) := box12134_13_gram211_run0Rows.map Grid.ofRows
private theorem box12134_13_gram211_run0_eq : (box12134_13_gram210_left.bind (run row12134Orientation.signs 32 0xb562b231b3a021a021303210b1a9b1a491a4b0a44081a03121a08490a130a0944081849090a4a0934081849090a44081849090a44081849090a4a0414031431043984031849043104031439890a3a073708184b9b8a9b4a9b3a987a3a893)) = box12134_13_gram211_run0 := by decide +kernel

private def box12134_13_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram211_run0.bind (run row12134Orientation.signs 15 0xb562b231b3a021a021303210b1a9b1a491a4b0a44081a03121a08490a130))).map Grid.toRows)
private def box12134_13_gram211_run32 : Option (Grid 12) := box12134_13_gram211_run32Rows.map Grid.ofRows
private theorem box12134_13_gram211_run32_eq : (box12134_13_gram211_run0.bind (run row12134Orientation.signs 15 0xb562b231b3a021a021303210b1a9b1a491a4b0a44081a03121a08490a130)) = box12134_13_gram211_run32 := by decide +kernel

private theorem box12134_13_gram211_run : box12134_13_gram210_left.bind (run row12134Orientation.signs 47 0xb562b231b3a021a021303210b1a9b1a491a4b0a44081a03121a08490a130a0944081849090a4a0934081849090a44081849090a44081849090a4a0414031431043984031849043104031439890a3a073708184b9b8a9b4a9b3a987a3a893) = box12134_13_gram211_run32 :=
  run_from_eq row12134Orientation.signs 32 15 0xb562b231b3a021a021303210b1a9b1a491a4b0a44081a03121a08490a130a0944081849090a4a0934081849090a44081849090a44081849090a4a0414031431043984031849043104031439890a3a073708184b9b8a9b4a9b3a987a3a893 box12134_13_gram211_run0_eq (box12134_13_gram211_run32_eq)

def box12134_13_gram211 : Tree 12 := .close 47 0xb562b231b3a021a021303210b1a9b1a491a4b0a44081a03121a08490a130a0944081849090a4a0934081849090a44081849090a44081849090a4a0414031431043984031849043104031439890a3a073708184b9b8a9b4a9b3a987a3a893
private theorem box12134_13_gram211_checked : box12134_13_gram211.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram210_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram211_run (by decide +kernel)

private def box12134_13_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram210_right.bind (run row12134Orientation.signs 14 0xa310a0944081849090a4a0934081849084b9b8a9b4a990a4a19490a3))).map Grid.toRows)
private def box12134_13_gram212_run0 : Option (Grid 12) := box12134_13_gram212_run0Rows.map Grid.ofRows
private theorem box12134_13_gram212_run0_eq : (box12134_13_gram210_right.bind (run row12134Orientation.signs 14 0xa310a0944081849090a4a0934081849084b9b8a9b4a990a4a19490a3)) = box12134_13_gram212_run0 := by decide +kernel

private theorem box12134_13_gram212_run : box12134_13_gram210_right.bind (run row12134Orientation.signs 14 0xa310a0944081849090a4a0934081849084b9b8a9b4a990a4a19490a3) = box12134_13_gram212_run0 :=
  box12134_13_gram212_run0_eq

def box12134_13_gram212 : Tree 12 := .close 14 0xa310a0944081849090a4a0934081849084b9b8a9b4a990a4a19490a3
private theorem box12134_13_gram212_checked : box12134_13_gram212.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram210_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram212_run (by decide +kernel)

def box12134_13_gram210 : Tree 12 := .split 7 0x4031431040314310a07370814031 9 10 (95661427252294) box12134_13_gram211 box12134_13_gram212
private theorem box12134_13_gram210_checked : box12134_13_gram210.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram209_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram210_run box12134_13_gram210_left_eq box12134_13_gram210_right_eq box12134_13_gram211_checked box12134_13_gram212_checked

private def box12134_13_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram209_right.bind (run row12134Orientation.signs 3 0x4310a0734031))).map Grid.toRows)
private def box12134_13_gram213_run0 : Option (Grid 12) := box12134_13_gram213_run0Rows.map Grid.ofRows
private theorem box12134_13_gram213_run0_eq : (box12134_13_gram209_right.bind (run row12134Orientation.signs 3 0x4310a0734031)) = box12134_13_gram213_run0 := by decide +kernel

private theorem box12134_13_gram213_run : box12134_13_gram209_right.bind (run row12134Orientation.signs 3 0x4310a0734031) = box12134_13_gram213_run0 :=
  box12134_13_gram213_run0_eq

private def box12134_13_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram213_run0 0 0 9 10 (95661427252294) false).map Grid.toRows)
private def box12134_13_gram213_left : Option (Grid 12) := box12134_13_gram213_leftRows.map Grid.ofRows
private theorem box12134_13_gram213_left_eq : splitChild? row12134Orientation.signs box12134_13_gram213_run0 0 0 9 10 (95661427252294) false = box12134_13_gram213_left := by decide +kernel

private def box12134_13_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram213_run0 0 0 9 10 (95661427252294) true).map Grid.toRows)
private def box12134_13_gram213_right : Option (Grid 12) := box12134_13_gram213_rightRows.map Grid.ofRows
private theorem box12134_13_gram213_right_eq : splitChild? row12134Orientation.signs box12134_13_gram213_run0 0 0 9 10 (95661427252294) true = box12134_13_gram213_right := by decide +kernel

private def box12134_13_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram213_left.bind (run row12134Orientation.signs 32 0xa3203210a03121a0a130a031a130a0944081a0419041849040818490408190418490408190418490408184904081849081939031403143989174978384b9b8a987a3a893))).map Grid.toRows)
private def box12134_13_gram214_run0 : Option (Grid 12) := box12134_13_gram214_run0Rows.map Grid.ofRows
private theorem box12134_13_gram214_run0_eq : (box12134_13_gram213_left.bind (run row12134Orientation.signs 32 0xa3203210a03121a0a130a031a130a0944081a0419041849040818490408190418490408190418490408184904081849081939031403143989174978384b9b8a987a3a893)) = box12134_13_gram214_run0 := by decide +kernel

private def box12134_13_gram214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram214_run0.bind (run row12134Orientation.signs 2 0xa3203210))).map Grid.toRows)
private def box12134_13_gram214_run32 : Option (Grid 12) := box12134_13_gram214_run32Rows.map Grid.ofRows
private theorem box12134_13_gram214_run32_eq : (box12134_13_gram214_run0.bind (run row12134Orientation.signs 2 0xa3203210)) = box12134_13_gram214_run32 := by decide +kernel

private theorem box12134_13_gram214_run : box12134_13_gram213_left.bind (run row12134Orientation.signs 34 0xa3203210a03121a0a130a031a130a0944081a0419041849040818490408190418490408190418490408184904081849081939031403143989174978384b9b8a987a3a893) = box12134_13_gram214_run32 :=
  run_from_eq row12134Orientation.signs 32 2 0xa3203210a03121a0a130a031a130a0944081a0419041849040818490408190418490408190418490408184904081849081939031403143989174978384b9b8a987a3a893 box12134_13_gram214_run0_eq (box12134_13_gram214_run32_eq)

def box12134_13_gram214 : Tree 12 := .close 34 0xa3203210a03121a0a130a031a130a0944081a0419041849040818490408190418490408190418490408184904081849081939031403143989174978384b9b8a987a3a893
private theorem box12134_13_gram214_checked : box12134_13_gram214.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram213_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram214_run (by decide +kernel)

private def box12134_13_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram213_right.bind (run row12134Orientation.signs 1 0xa194))).map Grid.toRows)
private def box12134_13_gram215_run0 : Option (Grid 12) := box12134_13_gram215_run0Rows.map Grid.ofRows
private theorem box12134_13_gram215_run0_eq : (box12134_13_gram213_right.bind (run row12134Orientation.signs 1 0xa194)) = box12134_13_gram215_run0 := by decide +kernel

private theorem box12134_13_gram215_run : box12134_13_gram213_right.bind (run row12134Orientation.signs 1 0xa194) = box12134_13_gram215_run0 :=
  box12134_13_gram215_run0_eq

private def box12134_13_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram215_run0 0 0 3 9 (197630129977245) false).map Grid.toRows)
private def box12134_13_gram215_left : Option (Grid 12) := box12134_13_gram215_leftRows.map Grid.ofRows
private theorem box12134_13_gram215_left_eq : splitChild? row12134Orientation.signs box12134_13_gram215_run0 0 0 3 9 (197630129977245) false = box12134_13_gram215_left := by decide +kernel

private def box12134_13_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram215_run0 0 0 3 9 (197630129977245) true).map Grid.toRows)
private def box12134_13_gram215_right : Option (Grid 12) := box12134_13_gram215_rightRows.map Grid.ofRows
private theorem box12134_13_gram215_right_eq : splitChild? row12134Orientation.signs box12134_13_gram215_run0 0 0 3 9 (197630129977245) true = box12134_13_gram215_right := by decide +kernel

private def box12134_13_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram215_left.bind (run row12134Orientation.signs 4 0x304143a9439191a3))).map Grid.toRows)
private def box12134_13_gram216_run0 : Option (Grid 12) := box12134_13_gram216_run0Rows.map Grid.ofRows
private theorem box12134_13_gram216_run0_eq : (box12134_13_gram215_left.bind (run row12134Orientation.signs 4 0x304143a9439191a3)) = box12134_13_gram216_run0 := by decide +kernel

private theorem box12134_13_gram216_run : box12134_13_gram215_left.bind (run row12134Orientation.signs 4 0x304143a9439191a3) = box12134_13_gram216_run0 :=
  box12134_13_gram216_run0_eq

def box12134_13_gram216 : Tree 12 := .close 4 0x304143a9439191a3
private theorem box12134_13_gram216_checked : box12134_13_gram216.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram215_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram216_run (by decide +kernel)

private def box12134_13_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram215_right.bind (run row12134Orientation.signs 11 0x30a1a031a130a081a0414031a19491a381a3a8939183))).map Grid.toRows)
private def box12134_13_gram217_run0 : Option (Grid 12) := box12134_13_gram217_run0Rows.map Grid.ofRows
private theorem box12134_13_gram217_run0_eq : (box12134_13_gram215_right.bind (run row12134Orientation.signs 11 0x30a1a031a130a081a0414031a19491a381a3a8939183)) = box12134_13_gram217_run0 := by decide +kernel

private theorem box12134_13_gram217_run : box12134_13_gram215_right.bind (run row12134Orientation.signs 11 0x30a1a031a130a081a0414031a19491a381a3a8939183) = box12134_13_gram217_run0 :=
  box12134_13_gram217_run0_eq

def box12134_13_gram217 : Tree 12 := .close 11 0x30a1a031a130a081a0414031a19491a381a3a8939183
private theorem box12134_13_gram217_checked : box12134_13_gram217.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram215_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram217_run (by decide +kernel)

def box12134_13_gram215 : Tree 12 := .split 1 0xa194 3 9 (197630129977245) box12134_13_gram216 box12134_13_gram217
private theorem box12134_13_gram215_checked : box12134_13_gram215.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram213_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram215_run box12134_13_gram215_left_eq box12134_13_gram215_right_eq box12134_13_gram216_checked box12134_13_gram217_checked

def box12134_13_gram213 : Tree 12 := .split 3 0x4310a0734031 9 10 (95661427252294) box12134_13_gram214 box12134_13_gram215
private theorem box12134_13_gram213_checked : box12134_13_gram213.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram209_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram213_run box12134_13_gram213_left_eq box12134_13_gram213_right_eq box12134_13_gram214_checked box12134_13_gram215_checked

def box12134_13_gram209 : Tree 12 := .split 6 0x90314398a194819391839083 3 10 (-50342003818984) box12134_13_gram210 box12134_13_gram213
private theorem box12134_13_gram209_checked : box12134_13_gram209.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram193_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram209_run box12134_13_gram209_left_eq box12134_13_gram209_right_eq box12134_13_gram210_checked box12134_13_gram213_checked

def box12134_13_gram193 : Tree 12 := .split 2 0x84b9b4a9 3 9 (186300274118917) box12134_13_gram194 box12134_13_gram209
private theorem box12134_13_gram193_checked : box12134_13_gram193.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram191_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram193_run box12134_13_gram193_left_eq box12134_13_gram193_right_eq box12134_13_gram194_checked box12134_13_gram209_checked

def box12134_13_gram191 : Tree 12 := .split 0 0x0 9 10 (73001715535639) box12134_13_gram192 box12134_13_gram193
private theorem box12134_13_gram191_checked : box12134_13_gram191.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram177_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram191_run box12134_13_gram191_left_eq box12134_13_gram191_right_eq box12134_13_gram192_checked box12134_13_gram193_checked

def box12134_13_gram177 : Tree 12 := .split 0 0x0 3 10 (-73001715535640) box12134_13_gram178 box12134_13_gram191
theorem box12134_13_gram177_checked : box12134_13_gram177.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram141_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram177_run box12134_13_gram177_left_eq box12134_13_gram177_right_eq box12134_13_gram178_checked box12134_13_gram191_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
