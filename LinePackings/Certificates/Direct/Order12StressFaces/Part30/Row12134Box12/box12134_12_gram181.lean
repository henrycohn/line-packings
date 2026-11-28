module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box12.Bounds

/-! # Gram checks for row 12134 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12134_12_gram181_run : box12134_12_gram149_right.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram149_right :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram149_right

private def box12134_12_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram149_right 0 0 3 10 (-72088758595504) false).map Grid.toRows)
private def box12134_12_gram181_left : Option (Grid 12) := box12134_12_gram181_leftRows.map Grid.ofRows
private theorem box12134_12_gram181_left_eq : splitChild? row12134Orientation.signs box12134_12_gram149_right 0 0 3 10 (-72088758595504) false = box12134_12_gram181_left := by decide +kernel

private def box12134_12_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram149_right 0 0 3 10 (-72088758595504) true).map Grid.toRows)
private def box12134_12_gram181_right : Option (Grid 12) := box12134_12_gram181_rightRows.map Grid.ofRows
private theorem box12134_12_gram181_right_eq : splitChild? row12134Orientation.signs box12134_12_gram149_right 0 0 3 10 (-72088758595504) true = box12134_12_gram181_right := by decide +kernel

private theorem box12134_12_gram182_run : box12134_12_gram181_left.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram181_left :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram181_left

private def box12134_12_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram181_left 0 0 9 10 (72088758595503) false).map Grid.toRows)
private def box12134_12_gram182_left : Option (Grid 12) := box12134_12_gram182_leftRows.map Grid.ofRows
private theorem box12134_12_gram182_left_eq : splitChild? row12134Orientation.signs box12134_12_gram181_left 0 0 9 10 (72088758595503) false = box12134_12_gram182_left := by decide +kernel

private def box12134_12_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram181_left 0 0 9 10 (72088758595503) true).map Grid.toRows)
private def box12134_12_gram182_right : Option (Grid 12) := box12134_12_gram182_rightRows.map Grid.ofRows
private theorem box12134_12_gram182_right_eq : splitChild? row12134Orientation.signs box12134_12_gram181_left 0 0 9 10 (72088758595503) true = box12134_12_gram182_right := by decide +kernel

private def box12134_12_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram182_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_12_gram183_run0 : Option (Grid 12) := box12134_12_gram183_run0Rows.map Grid.ofRows
private theorem box12134_12_gram183_run0_eq : (box12134_12_gram182_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_12_gram183_run0 := by decide +kernel

private theorem box12134_12_gram183_run : box12134_12_gram182_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_12_gram183_run0 :=
  box12134_12_gram183_run0_eq

def box12134_12_gram183 : Tree 12 := .close 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_12_gram183_checked : box12134_12_gram183.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram182_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram183_run (by decide +kernel)

private def box12134_12_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram182_right.bind (run row12134Orientation.signs 2 0x84b9b4a9))).map Grid.toRows)
private def box12134_12_gram184_run0 : Option (Grid 12) := box12134_12_gram184_run0Rows.map Grid.ofRows
private theorem box12134_12_gram184_run0_eq : (box12134_12_gram182_right.bind (run row12134Orientation.signs 2 0x84b9b4a9)) = box12134_12_gram184_run0 := by decide +kernel

private theorem box12134_12_gram184_run : box12134_12_gram182_right.bind (run row12134Orientation.signs 2 0x84b9b4a9) = box12134_12_gram184_run0 :=
  box12134_12_gram184_run0_eq

private def box12134_12_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram184_run0 0 0 3 9 (185840251373117) false).map Grid.toRows)
private def box12134_12_gram184_left : Option (Grid 12) := box12134_12_gram184_leftRows.map Grid.ofRows
private theorem box12134_12_gram184_left_eq : splitChild? row12134Orientation.signs box12134_12_gram184_run0 0 0 3 9 (185840251373117) false = box12134_12_gram184_left := by decide +kernel

private def box12134_12_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram184_run0 0 0 3 9 (185840251373117) true).map Grid.toRows)
private def box12134_12_gram184_right : Option (Grid 12) := box12134_12_gram184_rightRows.map Grid.ofRows
private theorem box12134_12_gram184_right_eq : splitChild? row12134Orientation.signs box12134_12_gram184_run0 0 0 3 9 (185840251373117) true = box12134_12_gram184_right := by decide +kernel

private def box12134_12_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram184_left.bind (run row12134Orientation.signs 3 0x903181939183))).map Grid.toRows)
private def box12134_12_gram185_run0 : Option (Grid 12) := box12134_12_gram185_run0Rows.map Grid.ofRows
private theorem box12134_12_gram185_run0_eq : (box12134_12_gram184_left.bind (run row12134Orientation.signs 3 0x903181939183)) = box12134_12_gram185_run0 := by decide +kernel

private theorem box12134_12_gram185_run : box12134_12_gram184_left.bind (run row12134Orientation.signs 3 0x903181939183) = box12134_12_gram185_run0 :=
  box12134_12_gram185_run0_eq

private def box12134_12_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram185_run0 0 0 9 10 (94839057151026) false).map Grid.toRows)
private def box12134_12_gram185_left : Option (Grid 12) := box12134_12_gram185_leftRows.map Grid.ofRows
private theorem box12134_12_gram185_left_eq : splitChild? row12134Orientation.signs box12134_12_gram185_run0 0 0 9 10 (94839057151026) false = box12134_12_gram185_left := by decide +kernel

private def box12134_12_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram185_run0 0 0 9 10 (94839057151026) true).map Grid.toRows)
private def box12134_12_gram185_right : Option (Grid 12) := box12134_12_gram185_rightRows.map Grid.ofRows
private theorem box12134_12_gram185_right_eq : splitChild? row12134Orientation.signs box12134_12_gram185_run0 0 0 9 10 (94839057151026) true = box12134_12_gram185_right := by decide +kernel

private theorem box12134_12_gram186_run : box12134_12_gram185_left.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram185_left :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram185_left

private def box12134_12_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram185_left 0 0 3 10 (-94839057151027) false).map Grid.toRows)
private def box12134_12_gram186_left : Option (Grid 12) := box12134_12_gram186_leftRows.map Grid.ofRows
private theorem box12134_12_gram186_left_eq : splitChild? row12134Orientation.signs box12134_12_gram185_left 0 0 3 10 (-94839057151027) false = box12134_12_gram186_left := by decide +kernel

private def box12134_12_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram185_left 0 0 3 10 (-94839057151027) true).map Grid.toRows)
private def box12134_12_gram186_right : Option (Grid 12) := box12134_12_gram186_rightRows.map Grid.ofRows
private theorem box12134_12_gram186_right_eq : splitChild? row12134Orientation.signs box12134_12_gram185_left 0 0 3 10 (-94839057151027) true = box12134_12_gram186_right := by decide +kernel

private def box12134_12_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram186_left.bind (run row12134Orientation.signs 16 0x431040a9439890a4a09490a38493a073a043708140314398847143a987a3a893))).map Grid.toRows)
private def box12134_12_gram187_run0 : Option (Grid 12) := box12134_12_gram187_run0Rows.map Grid.ofRows
private theorem box12134_12_gram187_run0_eq : (box12134_12_gram186_left.bind (run row12134Orientation.signs 16 0x431040a9439890a4a09490a38493a073a043708140314398847143a987a3a893)) = box12134_12_gram187_run0 := by decide +kernel

private theorem box12134_12_gram187_run : box12134_12_gram186_left.bind (run row12134Orientation.signs 16 0x431040a9439890a4a09490a38493a073a043708140314398847143a987a3a893) = box12134_12_gram187_run0 :=
  box12134_12_gram187_run0_eq

def box12134_12_gram187 : Tree 12 := .close 16 0x431040a9439890a4a09490a38493a073a043708140314398847143a987a3a893
private theorem box12134_12_gram187_checked : box12134_12_gram187.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram186_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram187_run (by decide +kernel)

private theorem box12134_12_gram188_run : box12134_12_gram186_right.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram186_right :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram186_right

private def box12134_12_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram186_right 0 0 3 9 (174465102095355) false).map Grid.toRows)
private def box12134_12_gram188_left : Option (Grid 12) := box12134_12_gram188_leftRows.map Grid.ofRows
private theorem box12134_12_gram188_left_eq : splitChild? row12134Orientation.signs box12134_12_gram186_right 0 0 3 9 (174465102095355) false = box12134_12_gram188_left := by decide +kernel

private def box12134_12_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram186_right 0 0 3 9 (174465102095355) true).map Grid.toRows)
private def box12134_12_gram188_right : Option (Grid 12) := box12134_12_gram188_rightRows.map Grid.ofRows
private theorem box12134_12_gram188_right_eq : splitChild? row12134Orientation.signs box12134_12_gram186_right 0 0 3 9 (174465102095355) true = box12134_12_gram188_right := by decide +kernel

private def box12134_12_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram188_left.bind (run row12134Orientation.signs 20 0x91a0a190a14040a990a4a094917497a390a39783a073a043904370819031403143a987a3a8938193))).map Grid.toRows)
private def box12134_12_gram189_run0 : Option (Grid 12) := box12134_12_gram189_run0Rows.map Grid.ofRows
private theorem box12134_12_gram189_run0_eq : (box12134_12_gram188_left.bind (run row12134Orientation.signs 20 0x91a0a190a14040a990a4a094917497a390a39783a073a043904370819031403143a987a3a8938193)) = box12134_12_gram189_run0 := by decide +kernel

private theorem box12134_12_gram189_run : box12134_12_gram188_left.bind (run row12134Orientation.signs 20 0x91a0a190a14040a990a4a094917497a390a39783a073a043904370819031403143a987a3a8938193) = box12134_12_gram189_run0 :=
  box12134_12_gram189_run0_eq

def box12134_12_gram189 : Tree 12 := .close 20 0x91a0a190a14040a990a4a094917497a390a39783a073a043904370819031403143a987a3a8938193
private theorem box12134_12_gram189_checked : box12134_12_gram189.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram188_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram189_run (by decide +kernel)

private def box12134_12_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram188_right.bind (run row12134Orientation.signs 20 0xa09390a1a091a197a194917497a390a3978391838173a07370819741903197a387a3a89381939183))).map Grid.toRows)
private def box12134_12_gram190_run0 : Option (Grid 12) := box12134_12_gram190_run0Rows.map Grid.ofRows
private theorem box12134_12_gram190_run0_eq : (box12134_12_gram188_right.bind (run row12134Orientation.signs 20 0xa09390a1a091a197a194917497a390a3978391838173a07370819741903197a387a3a89381939183)) = box12134_12_gram190_run0 := by decide +kernel

private theorem box12134_12_gram190_run : box12134_12_gram188_right.bind (run row12134Orientation.signs 20 0xa09390a1a091a197a194917497a390a3978391838173a07370819741903197a387a3a89381939183) = box12134_12_gram190_run0 :=
  box12134_12_gram190_run0_eq

def box12134_12_gram190 : Tree 12 := .close 20 0xa09390a1a091a197a194917497a390a3978391838173a07370819741903197a387a3a89381939183
private theorem box12134_12_gram190_checked : box12134_12_gram190.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram188_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram190_run (by decide +kernel)

def box12134_12_gram188 : Tree 12 := .split 0 0x0 3 9 (174465102095355) box12134_12_gram189 box12134_12_gram190
private theorem box12134_12_gram188_checked : box12134_12_gram188.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram186_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram188_run box12134_12_gram188_left_eq box12134_12_gram188_right_eq box12134_12_gram189_checked box12134_12_gram190_checked

def box12134_12_gram186 : Tree 12 := .split 0 0x0 3 10 (-94839057151027) box12134_12_gram187 box12134_12_gram188
private theorem box12134_12_gram186_checked : box12134_12_gram186.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram185_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram186_run box12134_12_gram186_left_eq box12134_12_gram186_right_eq box12134_12_gram187_checked box12134_12_gram188_checked

private def box12134_12_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram185_right.bind (run row12134Orientation.signs 6 0x4081403184b9b8a9b4a943a9))).map Grid.toRows)
private def box12134_12_gram191_run0 : Option (Grid 12) := box12134_12_gram191_run0Rows.map Grid.ofRows
private theorem box12134_12_gram191_run0_eq : (box12134_12_gram185_right.bind (run row12134Orientation.signs 6 0x4081403184b9b8a9b4a943a9)) = box12134_12_gram191_run0 := by decide +kernel

private theorem box12134_12_gram191_run : box12134_12_gram185_right.bind (run row12134Orientation.signs 6 0x4081403184b9b8a9b4a943a9) = box12134_12_gram191_run0 :=
  box12134_12_gram191_run0_eq

private def box12134_12_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram191_run0 0 0 3 10 (-94839057151027) false).map Grid.toRows)
private def box12134_12_gram191_left : Option (Grid 12) := box12134_12_gram191_leftRows.map Grid.ofRows
private theorem box12134_12_gram191_left_eq : splitChild? row12134Orientation.signs box12134_12_gram191_run0 0 0 3 10 (-94839057151027) false = box12134_12_gram191_left := by decide +kernel

private def box12134_12_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram191_run0 0 0 3 10 (-94839057151027) true).map Grid.toRows)
private def box12134_12_gram191_right : Option (Grid 12) := box12134_12_gram191_rightRows.map Grid.ofRows
private theorem box12134_12_gram191_right_eq : splitChild? row12134Orientation.signs box12134_12_gram191_run0 0 0 3 10 (-94839057151027) true = box12134_12_gram191_right := by decide +kernel

private def box12134_12_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram191_left.bind (run row12134Orientation.signs 11 0x431040a9439890a490a3a0737081847187a3a893a093))).map Grid.toRows)
private def box12134_12_gram192_run0 : Option (Grid 12) := box12134_12_gram192_run0Rows.map Grid.ofRows
private theorem box12134_12_gram192_run0_eq : (box12134_12_gram191_left.bind (run row12134Orientation.signs 11 0x431040a9439890a490a3a0737081847187a3a893a093)) = box12134_12_gram192_run0 := by decide +kernel

private theorem box12134_12_gram192_run : box12134_12_gram191_left.bind (run row12134Orientation.signs 11 0x431040a9439890a490a3a0737081847187a3a893a093) = box12134_12_gram192_run0 :=
  box12134_12_gram192_run0_eq

def box12134_12_gram192 : Tree 12 := .close 11 0x431040a9439890a490a3a0737081847187a3a893a093
private theorem box12134_12_gram192_checked : box12134_12_gram192.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram191_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram192_run (by decide +kernel)

private def box12134_12_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram191_right.bind (run row12134Orientation.signs 18 0x9430431040a990a4a094a0934031439890a490a3a0737081408184718731817387a3a893))).map Grid.toRows)
private def box12134_12_gram193_run0 : Option (Grid 12) := box12134_12_gram193_run0Rows.map Grid.ofRows
private theorem box12134_12_gram193_run0_eq : (box12134_12_gram191_right.bind (run row12134Orientation.signs 18 0x9430431040a990a4a094a0934031439890a490a3a0737081408184718731817387a3a893)) = box12134_12_gram193_run0 := by decide +kernel

private theorem box12134_12_gram193_run : box12134_12_gram191_right.bind (run row12134Orientation.signs 18 0x9430431040a990a4a094a0934031439890a490a3a0737081408184718731817387a3a893) = box12134_12_gram193_run0 :=
  box12134_12_gram193_run0_eq

def box12134_12_gram193 : Tree 12 := .close 18 0x9430431040a990a4a094a0934031439890a490a3a0737081408184718731817387a3a893
private theorem box12134_12_gram193_checked : box12134_12_gram193.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram191_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram193_run (by decide +kernel)

def box12134_12_gram191 : Tree 12 := .split 6 0x4081403184b9b8a9b4a943a9 3 10 (-94839057151027) box12134_12_gram192 box12134_12_gram193
private theorem box12134_12_gram191_checked : box12134_12_gram191.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram185_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram191_run box12134_12_gram191_left_eq box12134_12_gram191_right_eq box12134_12_gram192_checked box12134_12_gram193_checked

def box12134_12_gram185 : Tree 12 := .split 3 0x903181939183 9 10 (94839057151026) box12134_12_gram186 box12134_12_gram191
private theorem box12134_12_gram185_checked : box12134_12_gram185.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram184_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram185_run box12134_12_gram185_left_eq box12134_12_gram185_right_eq box12134_12_gram186_checked box12134_12_gram191_checked

private def box12134_12_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram184_right.bind (run row12134Orientation.signs 10 0x403143104031a073708187319031439881939183))).map Grid.toRows)
private def box12134_12_gram194_run0 : Option (Grid 12) := box12134_12_gram194_run0Rows.map Grid.ofRows
private theorem box12134_12_gram194_run0_eq : (box12134_12_gram184_right.bind (run row12134Orientation.signs 10 0x403143104031a073708187319031439881939183)) = box12134_12_gram194_run0 := by decide +kernel

private theorem box12134_12_gram194_run : box12134_12_gram184_right.bind (run row12134Orientation.signs 10 0x403143104031a073708187319031439881939183) = box12134_12_gram194_run0 :=
  box12134_12_gram194_run0_eq

private def box12134_12_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram194_run0 0 0 9 10 (94839057151026) false).map Grid.toRows)
private def box12134_12_gram194_left : Option (Grid 12) := box12134_12_gram194_leftRows.map Grid.ofRows
private theorem box12134_12_gram194_left_eq : splitChild? row12134Orientation.signs box12134_12_gram194_run0 0 0 9 10 (94839057151026) false = box12134_12_gram194_left := by decide +kernel

private def box12134_12_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram194_run0 0 0 9 10 (94839057151026) true).map Grid.toRows)
private def box12134_12_gram194_right : Option (Grid 12) := box12134_12_gram194_rightRows.map Grid.ofRows
private theorem box12134_12_gram194_right_eq : splitChild? row12134Orientation.signs box12134_12_gram194_run0 0 0 9 10 (94839057151026) true = box12134_12_gram194_right := by decide +kernel

private def box12134_12_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram194_left.bind (run row12134Orientation.signs 10 0x403143104031431040314310439884b9b8a9b4a9))).map Grid.toRows)
private def box12134_12_gram195_run0 : Option (Grid 12) := box12134_12_gram195_run0Rows.map Grid.ofRows
private theorem box12134_12_gram195_run0_eq : (box12134_12_gram194_left.bind (run row12134Orientation.signs 10 0x403143104031431040314310439884b9b8a9b4a9)) = box12134_12_gram195_run0 := by decide +kernel

private theorem box12134_12_gram195_run : box12134_12_gram194_left.bind (run row12134Orientation.signs 10 0x403143104031431040314310439884b9b8a9b4a9) = box12134_12_gram195_run0 :=
  box12134_12_gram195_run0_eq

private def box12134_12_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram195_run0 0 0 3 10 (-94839057151027) false).map Grid.toRows)
private def box12134_12_gram195_left : Option (Grid 12) := box12134_12_gram195_leftRows.map Grid.ofRows
private theorem box12134_12_gram195_left_eq : splitChild? row12134Orientation.signs box12134_12_gram195_run0 0 0 3 10 (-94839057151027) false = box12134_12_gram195_left := by decide +kernel

private def box12134_12_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram195_run0 0 0 3 10 (-94839057151027) true).map Grid.toRows)
private def box12134_12_gram195_right : Option (Grid 12) := box12134_12_gram195_rightRows.map Grid.ofRows
private theorem box12134_12_gram195_right_eq : splitChild? row12134Orientation.signs box12134_12_gram195_run0 0 0 3 10 (-94839057151027) true = box12134_12_gram195_right := by decide +kernel

private def box12134_12_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram195_left.bind (run row12134Orientation.signs 12 0xa09490a3a093a07370814081849090a487a390a3a893a073))).map Grid.toRows)
private def box12134_12_gram196_run0 : Option (Grid 12) := box12134_12_gram196_run0Rows.map Grid.ofRows
private theorem box12134_12_gram196_run0_eq : (box12134_12_gram195_left.bind (run row12134Orientation.signs 12 0xa09490a3a093a07370814081849090a487a390a3a893a073)) = box12134_12_gram196_run0 := by decide +kernel

private theorem box12134_12_gram196_run : box12134_12_gram195_left.bind (run row12134Orientation.signs 12 0xa09490a3a093a07370814081849090a487a390a3a893a073) = box12134_12_gram196_run0 :=
  box12134_12_gram196_run0_eq

def box12134_12_gram196 : Tree 12 := .close 12 0xa09490a3a093a07370814081849090a487a390a3a893a073
private theorem box12134_12_gram196_checked : box12134_12_gram196.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram195_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram196_run (by decide +kernel)

private def box12134_12_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram195_right.bind (run row12134Orientation.signs 20 0x847387418490431040a9439890a490a3a093a07370814081849090a487a390a3a893a07340314310))).map Grid.toRows)
private def box12134_12_gram197_run0 : Option (Grid 12) := box12134_12_gram197_run0Rows.map Grid.ofRows
private theorem box12134_12_gram197_run0_eq : (box12134_12_gram195_right.bind (run row12134Orientation.signs 20 0x847387418490431040a9439890a490a3a093a07370814081849090a487a390a3a893a07340314310)) = box12134_12_gram197_run0 := by decide +kernel

private theorem box12134_12_gram197_run : box12134_12_gram195_right.bind (run row12134Orientation.signs 20 0x847387418490431040a9439890a490a3a093a07370814081849090a487a390a3a893a07340314310) = box12134_12_gram197_run0 :=
  box12134_12_gram197_run0_eq

def box12134_12_gram197 : Tree 12 := .close 20 0x847387418490431040a9439890a490a3a093a07370814081849090a487a390a3a893a07340314310
private theorem box12134_12_gram197_checked : box12134_12_gram197.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram195_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram197_run (by decide +kernel)

def box12134_12_gram195 : Tree 12 := .split 10 0x403143104031431040314310439884b9b8a9b4a9 3 10 (-94839057151027) box12134_12_gram196 box12134_12_gram197
private theorem box12134_12_gram195_checked : box12134_12_gram195.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram194_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram195_run box12134_12_gram195_left_eq box12134_12_gram195_right_eq box12134_12_gram196_checked box12134_12_gram197_checked

private def box12134_12_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram194_right.bind (run row12134Orientation.signs 32 0xa91090a4a194a094917490a39783a073708140819741874191a08490a13090a4a09487a390a39783a07370814081a890849084b9b8a9b4a9a194a09487a390a3a893a09340314310))).map Grid.toRows)
private def box12134_12_gram198_run0 : Option (Grid 12) := box12134_12_gram198_run0Rows.map Grid.ofRows
private theorem box12134_12_gram198_run0_eq : (box12134_12_gram194_right.bind (run row12134Orientation.signs 32 0xa91090a4a194a094917490a39783a073708140819741874191a08490a13090a4a09487a390a39783a07370814081a890849084b9b8a9b4a9a194a09487a390a3a893a09340314310)) = box12134_12_gram198_run0 := by decide +kernel

private def box12134_12_gram198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram198_run0.bind (run row12134Orientation.signs 4 0xa91090a4a194a094))).map Grid.toRows)
private def box12134_12_gram198_run32 : Option (Grid 12) := box12134_12_gram198_run32Rows.map Grid.ofRows
private theorem box12134_12_gram198_run32_eq : (box12134_12_gram198_run0.bind (run row12134Orientation.signs 4 0xa91090a4a194a094)) = box12134_12_gram198_run32 := by decide +kernel

private theorem box12134_12_gram198_run : box12134_12_gram194_right.bind (run row12134Orientation.signs 36 0xa91090a4a194a094917490a39783a073708140819741874191a08490a13090a4a09487a390a39783a07370814081a890849084b9b8a9b4a9a194a09487a390a3a893a09340314310) = box12134_12_gram198_run32 :=
  run_from_eq row12134Orientation.signs 32 4 0xa91090a4a194a094917490a39783a073708140819741874191a08490a13090a4a09487a390a39783a07370814081a890849084b9b8a9b4a9a194a09487a390a3a893a09340314310 box12134_12_gram198_run0_eq (box12134_12_gram198_run32_eq)

def box12134_12_gram198 : Tree 12 := .close 36 0xa91090a4a194a094917490a39783a073708140819741874191a08490a13090a4a09487a390a39783a07370814081a890849084b9b8a9b4a9a194a09487a390a3a893a09340314310
private theorem box12134_12_gram198_checked : box12134_12_gram198.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram194_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram198_run (by decide +kernel)

def box12134_12_gram194 : Tree 12 := .split 10 0x403143104031a073708187319031439881939183 9 10 (94839057151026) box12134_12_gram195 box12134_12_gram198
private theorem box12134_12_gram194_checked : box12134_12_gram194.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram184_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram194_run box12134_12_gram194_left_eq box12134_12_gram194_right_eq box12134_12_gram195_checked box12134_12_gram198_checked

def box12134_12_gram184 : Tree 12 := .split 2 0x84b9b4a9 3 9 (185840251373117) box12134_12_gram185 box12134_12_gram194
private theorem box12134_12_gram184_checked : box12134_12_gram184.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram182_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram184_run box12134_12_gram184_left_eq box12134_12_gram184_right_eq box12134_12_gram185_checked box12134_12_gram194_checked

def box12134_12_gram182 : Tree 12 := .split 0 0x0 9 10 (72088758595503) box12134_12_gram183 box12134_12_gram184
private theorem box12134_12_gram182_checked : box12134_12_gram182.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram181_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram182_run box12134_12_gram182_left_eq box12134_12_gram182_right_eq box12134_12_gram183_checked box12134_12_gram184_checked

private theorem box12134_12_gram199_run : box12134_12_gram181_right.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram181_right :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram181_right

private def box12134_12_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram181_right 0 0 9 10 (72088758595503) false).map Grid.toRows)
private def box12134_12_gram199_left : Option (Grid 12) := box12134_12_gram199_leftRows.map Grid.ofRows
private theorem box12134_12_gram199_left_eq : splitChild? row12134Orientation.signs box12134_12_gram181_right 0 0 9 10 (72088758595503) false = box12134_12_gram199_left := by decide +kernel

private def box12134_12_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram181_right 0 0 9 10 (72088758595503) true).map Grid.toRows)
private def box12134_12_gram199_right : Option (Grid 12) := box12134_12_gram199_rightRows.map Grid.ofRows
private theorem box12134_12_gram199_right_eq : splitChild? row12134Orientation.signs box12134_12_gram181_right 0 0 9 10 (72088758595503) true = box12134_12_gram199_right := by decide +kernel

private def box12134_12_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram199_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_12_gram200_run0 : Option (Grid 12) := box12134_12_gram200_run0Rows.map Grid.ofRows
private theorem box12134_12_gram200_run0_eq : (box12134_12_gram199_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_12_gram200_run0 := by decide +kernel

private theorem box12134_12_gram200_run : box12134_12_gram199_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_12_gram200_run0 :=
  box12134_12_gram200_run0_eq

def box12134_12_gram200 : Tree 12 := .close 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_12_gram200_checked : box12134_12_gram200.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram199_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram200_run (by decide +kernel)

private def box12134_12_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram199_right.bind (run row12134Orientation.signs 2 0x84b9b4a9))).map Grid.toRows)
private def box12134_12_gram201_run0 : Option (Grid 12) := box12134_12_gram201_run0Rows.map Grid.ofRows
private theorem box12134_12_gram201_run0_eq : (box12134_12_gram199_right.bind (run row12134Orientation.signs 2 0x84b9b4a9)) = box12134_12_gram201_run0 := by decide +kernel

private theorem box12134_12_gram201_run : box12134_12_gram199_right.bind (run row12134Orientation.signs 2 0x84b9b4a9) = box12134_12_gram201_run0 :=
  box12134_12_gram201_run0_eq

private def box12134_12_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram201_run0 0 0 3 9 (185840251373117) false).map Grid.toRows)
private def box12134_12_gram201_left : Option (Grid 12) := box12134_12_gram201_leftRows.map Grid.ofRows
private theorem box12134_12_gram201_left_eq : splitChild? row12134Orientation.signs box12134_12_gram201_run0 0 0 3 9 (185840251373117) false = box12134_12_gram201_left := by decide +kernel

private def box12134_12_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram201_run0 0 0 3 9 (185840251373117) true).map Grid.toRows)
private def box12134_12_gram201_right : Option (Grid 12) := box12134_12_gram201_rightRows.map Grid.ofRows
private theorem box12134_12_gram201_right_eq : splitChild? row12134Orientation.signs box12134_12_gram201_run0 0 0 3 9 (185840251373117) true = box12134_12_gram201_right := by decide +kernel

private def box12134_12_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram201_left.bind (run row12134Orientation.signs 1 0x9183))).map Grid.toRows)
private def box12134_12_gram202_run0 : Option (Grid 12) := box12134_12_gram202_run0Rows.map Grid.ofRows
private theorem box12134_12_gram202_run0_eq : (box12134_12_gram201_left.bind (run row12134Orientation.signs 1 0x9183)) = box12134_12_gram202_run0 := by decide +kernel

private theorem box12134_12_gram202_run : box12134_12_gram201_left.bind (run row12134Orientation.signs 1 0x9183) = box12134_12_gram202_run0 :=
  box12134_12_gram202_run0_eq

private def box12134_12_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram202_run0 0 0 3 10 (-49338460039981) false).map Grid.toRows)
private def box12134_12_gram202_left : Option (Grid 12) := box12134_12_gram202_leftRows.map Grid.ofRows
private theorem box12134_12_gram202_left_eq : splitChild? row12134Orientation.signs box12134_12_gram202_run0 0 0 3 10 (-49338460039981) false = box12134_12_gram202_left := by decide +kernel

private def box12134_12_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram202_run0 0 0 3 10 (-49338460039981) true).map Grid.toRows)
private def box12134_12_gram202_right : Option (Grid 12) := box12134_12_gram202_rightRows.map Grid.ofRows
private theorem box12134_12_gram202_right_eq : splitChild? row12134Orientation.signs box12134_12_gram202_run0 0 0 3 10 (-49338460039981) true = box12134_12_gram202_right := by decide +kernel

private theorem box12134_12_gram203_run : box12134_12_gram202_left.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram202_left :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram202_left

private def box12134_12_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram202_left 0 0 9 10 (94839057151026) false).map Grid.toRows)
private def box12134_12_gram203_left : Option (Grid 12) := box12134_12_gram203_leftRows.map Grid.ofRows
private theorem box12134_12_gram203_left_eq : splitChild? row12134Orientation.signs box12134_12_gram202_left 0 0 9 10 (94839057151026) false = box12134_12_gram203_left := by decide +kernel

private def box12134_12_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram202_left 0 0 9 10 (94839057151026) true).map Grid.toRows)
private def box12134_12_gram203_right : Option (Grid 12) := box12134_12_gram203_rightRows.map Grid.ofRows
private theorem box12134_12_gram203_right_eq : splitChild? row12134Orientation.signs box12134_12_gram202_left 0 0 9 10 (94839057151026) true = box12134_12_gram203_right := by decide +kernel

private def box12134_12_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram203_left.bind (run row12134Orientation.signs 3 0x64b987a3a893))).map Grid.toRows)
private def box12134_12_gram204_run0 : Option (Grid 12) := box12134_12_gram204_run0Rows.map Grid.ofRows
private theorem box12134_12_gram204_run0_eq : (box12134_12_gram203_left.bind (run row12134Orientation.signs 3 0x64b987a3a893)) = box12134_12_gram204_run0 := by decide +kernel

private theorem box12134_12_gram204_run : box12134_12_gram203_left.bind (run row12134Orientation.signs 3 0x64b987a3a893) = box12134_12_gram204_run0 :=
  box12134_12_gram204_run0_eq

private def box12134_12_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram204_run0 0 0 3 9 (174465102095355) false).map Grid.toRows)
private def box12134_12_gram204_left : Option (Grid 12) := box12134_12_gram204_leftRows.map Grid.ofRows
private theorem box12134_12_gram204_left_eq : splitChild? row12134Orientation.signs box12134_12_gram204_run0 0 0 3 9 (174465102095355) false = box12134_12_gram204_left := by decide +kernel

private def box12134_12_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram204_run0 0 0 3 9 (174465102095355) true).map Grid.toRows)
private def box12134_12_gram204_right : Option (Grid 12) := box12134_12_gram204_rightRows.map Grid.ofRows
private theorem box12134_12_gram204_right_eq : splitChild? row12134Orientation.signs box12134_12_gram204_run0 0 0 3 9 (174465102095355) true = box12134_12_gram204_right := by decide +kernel

private def box12134_12_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram204_left.bind (run row12134Orientation.signs 32 0xb076b0a4b794a0946084867497a38493709374836452904187314231403121a0a9403240a13043104210a09487a342a390a384937193a0734031431043a981937093917343914081903184a9917497a3a89381939783))).map Grid.toRows)
private def box12134_12_gram205_run0 : Option (Grid 12) := box12134_12_gram205_run0Rows.map Grid.ofRows
private theorem box12134_12_gram205_run0_eq : (box12134_12_gram204_left.bind (run row12134Orientation.signs 32 0xb076b0a4b794a0946084867497a38493709374836452904187314231403121a0a9403240a13043104210a09487a342a390a384937193a0734031431043a981937093917343914081903184a9917497a3a89381939783)) = box12134_12_gram205_run0 := by decide +kernel

private def box12134_12_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram205_run0.bind (run row12134Orientation.signs 11 0xb076b0a4b794a0946084867497a38493709374836452))).map Grid.toRows)
private def box12134_12_gram205_run32 : Option (Grid 12) := box12134_12_gram205_run32Rows.map Grid.ofRows
private theorem box12134_12_gram205_run32_eq : (box12134_12_gram205_run0.bind (run row12134Orientation.signs 11 0xb076b0a4b794a0946084867497a38493709374836452)) = box12134_12_gram205_run32 := by decide +kernel

private theorem box12134_12_gram205_run : box12134_12_gram204_left.bind (run row12134Orientation.signs 43 0xb076b0a4b794a0946084867497a38493709374836452904187314231403121a0a9403240a13043104210a09487a342a390a384937193a0734031431043a981937093917343914081903184a9917497a3a89381939783) = box12134_12_gram205_run32 :=
  run_from_eq row12134Orientation.signs 32 11 0xb076b0a4b794a0946084867497a38493709374836452904187314231403121a0a9403240a13043104210a09487a342a390a384937193a0734031431043a981937093917343914081903184a9917497a3a89381939783 box12134_12_gram205_run0_eq (box12134_12_gram205_run32_eq)

def box12134_12_gram205 : Tree 12 := .close 43 0xb076b0a4b794a0946084867497a38493709374836452904187314231403121a0a9403240a13043104210a09487a342a390a384937193a0734031431043a981937093917343914081903184a9917497a3a89381939783
private theorem box12134_12_gram205_checked : box12134_12_gram205.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram204_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram205_run (by decide +kernel)

private def box12134_12_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram204_right.bind (run row12134Orientation.signs 24 0x431040a990a4a09490414031431043a990a3a073439170914081917497a390a39783a0737081903184a987a3a8938193))).map Grid.toRows)
private def box12134_12_gram206_run0 : Option (Grid 12) := box12134_12_gram206_run0Rows.map Grid.ofRows
private theorem box12134_12_gram206_run0_eq : (box12134_12_gram204_right.bind (run row12134Orientation.signs 24 0x431040a990a4a09490414031431043a990a3a073439170914081917497a390a39783a0737081903184a987a3a8938193)) = box12134_12_gram206_run0 := by decide +kernel

private theorem box12134_12_gram206_run : box12134_12_gram204_right.bind (run row12134Orientation.signs 24 0x431040a990a4a09490414031431043a990a3a073439170914081917497a390a39783a0737081903184a987a3a8938193) = box12134_12_gram206_run0 :=
  box12134_12_gram206_run0_eq

def box12134_12_gram206 : Tree 12 := .close 24 0x431040a990a4a09490414031431043a990a3a073439170914081917497a390a39783a0737081903184a987a3a8938193
private theorem box12134_12_gram206_checked : box12134_12_gram206.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram204_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram206_run (by decide +kernel)

def box12134_12_gram204 : Tree 12 := .split 3 0x64b987a3a893 3 9 (174465102095355) box12134_12_gram205 box12134_12_gram206
private theorem box12134_12_gram204_checked : box12134_12_gram204.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram203_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram204_run box12134_12_gram204_left_eq box12134_12_gram204_right_eq box12134_12_gram205_checked box12134_12_gram206_checked

private def box12134_12_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram203_right.bind (run row12134Orientation.signs 3 0x84b9b8a9b4a9))).map Grid.toRows)
private def box12134_12_gram207_run0 : Option (Grid 12) := box12134_12_gram207_run0Rows.map Grid.ofRows
private theorem box12134_12_gram207_run0_eq : (box12134_12_gram203_right.bind (run row12134Orientation.signs 3 0x84b9b8a9b4a9)) = box12134_12_gram207_run0 := by decide +kernel

private theorem box12134_12_gram207_run : box12134_12_gram203_right.bind (run row12134Orientation.signs 3 0x84b9b8a9b4a9) = box12134_12_gram207_run0 :=
  box12134_12_gram207_run0_eq

private def box12134_12_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram207_run0 0 0 3 9 (174465102095355) false).map Grid.toRows)
private def box12134_12_gram207_left : Option (Grid 12) := box12134_12_gram207_leftRows.map Grid.ofRows
private theorem box12134_12_gram207_left_eq : splitChild? row12134Orientation.signs box12134_12_gram207_run0 0 0 3 9 (174465102095355) false = box12134_12_gram207_left := by decide +kernel

private def box12134_12_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram207_run0 0 0 3 9 (174465102095355) true).map Grid.toRows)
private def box12134_12_gram207_right : Option (Grid 12) := box12134_12_gram207_rightRows.map Grid.ofRows
private theorem box12134_12_gram207_right_eq : splitChild? row12134Orientation.signs box12134_12_gram207_run0 0 0 3 9 (174465102095355) true = box12134_12_gram207_right := by decide +kernel

private def box12134_12_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram207_left.bind (run row12134Orientation.signs 15 0x431040a990a4a09490a3a0737081a0419031403143a9a19487a3a8938193))).map Grid.toRows)
private def box12134_12_gram208_run0 : Option (Grid 12) := box12134_12_gram208_run0Rows.map Grid.ofRows
private theorem box12134_12_gram208_run0_eq : (box12134_12_gram207_left.bind (run row12134Orientation.signs 15 0x431040a990a4a09490a3a0737081a0419031403143a9a19487a3a8938193)) = box12134_12_gram208_run0 := by decide +kernel

private theorem box12134_12_gram208_run : box12134_12_gram207_left.bind (run row12134Orientation.signs 15 0x431040a990a4a09490a3a0737081a0419031403143a9a19487a3a8938193) = box12134_12_gram208_run0 :=
  box12134_12_gram208_run0_eq

def box12134_12_gram208 : Tree 12 := .close 15 0x431040a990a4a09490a3a0737081a0419031403143a9a19487a3a8938193
private theorem box12134_12_gram208_checked : box12134_12_gram208.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram207_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram208_run (by decide +kernel)

private def box12134_12_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram207_right.bind (run row12134Orientation.signs 16 0x30a1a130a0944081849090a3a093a073708140819031a19487a3a89381939183))).map Grid.toRows)
private def box12134_12_gram209_run0 : Option (Grid 12) := box12134_12_gram209_run0Rows.map Grid.ofRows
private theorem box12134_12_gram209_run0_eq : (box12134_12_gram207_right.bind (run row12134Orientation.signs 16 0x30a1a130a0944081849090a3a093a073708140819031a19487a3a89381939183)) = box12134_12_gram209_run0 := by decide +kernel

private theorem box12134_12_gram209_run : box12134_12_gram207_right.bind (run row12134Orientation.signs 16 0x30a1a130a0944081849090a3a093a073708140819031a19487a3a89381939183) = box12134_12_gram209_run0 :=
  box12134_12_gram209_run0_eq

def box12134_12_gram209 : Tree 12 := .close 16 0x30a1a130a0944081849090a3a093a073708140819031a19487a3a89381939183
private theorem box12134_12_gram209_checked : box12134_12_gram209.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram207_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram209_run (by decide +kernel)

def box12134_12_gram207 : Tree 12 := .split 3 0x84b9b8a9b4a9 3 9 (174465102095355) box12134_12_gram208 box12134_12_gram209
private theorem box12134_12_gram207_checked : box12134_12_gram207.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram203_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram207_run box12134_12_gram207_left_eq box12134_12_gram207_right_eq box12134_12_gram208_checked box12134_12_gram209_checked

def box12134_12_gram203 : Tree 12 := .split 0 0x0 9 10 (94839057151026) box12134_12_gram204 box12134_12_gram207
private theorem box12134_12_gram203_checked : box12134_12_gram203.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram202_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram203_run box12134_12_gram203_left_eq box12134_12_gram203_right_eq box12134_12_gram204_checked box12134_12_gram207_checked

private def box12134_12_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram202_right.bind (run row12134Orientation.signs 3 0x978387a3a893))).map Grid.toRows)
private def box12134_12_gram210_run0 : Option (Grid 12) := box12134_12_gram210_run0Rows.map Grid.ofRows
private theorem box12134_12_gram210_run0_eq : (box12134_12_gram202_right.bind (run row12134Orientation.signs 3 0x978387a3a893)) = box12134_12_gram210_run0 := by decide +kernel

private theorem box12134_12_gram210_run : box12134_12_gram202_right.bind (run row12134Orientation.signs 3 0x978387a3a893) = box12134_12_gram210_run0 :=
  box12134_12_gram210_run0_eq

private def box12134_12_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram210_run0 0 0 9 10 (94839057151026) false).map Grid.toRows)
private def box12134_12_gram210_left : Option (Grid 12) := box12134_12_gram210_leftRows.map Grid.ofRows
private theorem box12134_12_gram210_left_eq : splitChild? row12134Orientation.signs box12134_12_gram210_run0 0 0 9 10 (94839057151026) false = box12134_12_gram210_left := by decide +kernel

private def box12134_12_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram210_run0 0 0 9 10 (94839057151026) true).map Grid.toRows)
private def box12134_12_gram210_right : Option (Grid 12) := box12134_12_gram210_rightRows.map Grid.ofRows
private theorem box12134_12_gram210_right_eq : splitChild? row12134Orientation.signs box12134_12_gram210_run0 0 0 9 10 (94839057151026) true = box12134_12_gram210_right := by decide +kernel

private def box12134_12_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram210_left.bind (run row12134Orientation.signs 5 0x304143a94391917497a3))).map Grid.toRows)
private def box12134_12_gram211_run0 : Option (Grid 12) := box12134_12_gram211_run0Rows.map Grid.ofRows
private theorem box12134_12_gram211_run0_eq : (box12134_12_gram210_left.bind (run row12134Orientation.signs 5 0x304143a94391917497a3)) = box12134_12_gram211_run0 := by decide +kernel

private theorem box12134_12_gram211_run : box12134_12_gram210_left.bind (run row12134Orientation.signs 5 0x304143a94391917497a3) = box12134_12_gram211_run0 :=
  box12134_12_gram211_run0_eq

def box12134_12_gram211 : Tree 12 := .close 5 0x304143a94391917497a3
private theorem box12134_12_gram211_checked : box12134_12_gram211.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram210_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram211_run (by decide +kernel)

private theorem box12134_12_gram212_run : box12134_12_gram210_right.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram210_right :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram210_right

private def box12134_12_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram210_right 0 0 3 9 (174465102095355) false).map Grid.toRows)
private def box12134_12_gram212_left : Option (Grid 12) := box12134_12_gram212_leftRows.map Grid.ofRows
private theorem box12134_12_gram212_left_eq : splitChild? row12134Orientation.signs box12134_12_gram210_right 0 0 3 9 (174465102095355) false = box12134_12_gram212_left := by decide +kernel

private def box12134_12_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram210_right 0 0 3 9 (174465102095355) true).map Grid.toRows)
private def box12134_12_gram212_right : Option (Grid 12) := box12134_12_gram212_rightRows.map Grid.ofRows
private theorem box12134_12_gram212_right_eq : splitChild? row12134Orientation.signs box12134_12_gram210_right 0 0 3 9 (174465102095355) true = box12134_12_gram212_right := by decide +kernel

private def box12134_12_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram212_left.bind (run row12134Orientation.signs 2 0x304143a9))).map Grid.toRows)
private def box12134_12_gram213_run0 : Option (Grid 12) := box12134_12_gram213_run0Rows.map Grid.ofRows
private theorem box12134_12_gram213_run0_eq : (box12134_12_gram212_left.bind (run row12134Orientation.signs 2 0x304143a9)) = box12134_12_gram213_run0 := by decide +kernel

private theorem box12134_12_gram213_run : box12134_12_gram212_left.bind (run row12134Orientation.signs 2 0x304143a9) = box12134_12_gram213_run0 :=
  box12134_12_gram213_run0_eq

def box12134_12_gram213 : Tree 12 := .close 2 0x304143a9
private theorem box12134_12_gram213_checked : box12134_12_gram213.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram212_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram213_run (by decide +kernel)

private def box12134_12_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram212_right.bind (run row12134Orientation.signs 5 0x304143a94391917497a3))).map Grid.toRows)
private def box12134_12_gram214_run0 : Option (Grid 12) := box12134_12_gram214_run0Rows.map Grid.ofRows
private theorem box12134_12_gram214_run0_eq : (box12134_12_gram212_right.bind (run row12134Orientation.signs 5 0x304143a94391917497a3)) = box12134_12_gram214_run0 := by decide +kernel

private theorem box12134_12_gram214_run : box12134_12_gram212_right.bind (run row12134Orientation.signs 5 0x304143a94391917497a3) = box12134_12_gram214_run0 :=
  box12134_12_gram214_run0_eq

def box12134_12_gram214 : Tree 12 := .close 5 0x304143a94391917497a3
private theorem box12134_12_gram214_checked : box12134_12_gram214.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram212_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram214_run (by decide +kernel)

def box12134_12_gram212 : Tree 12 := .split 0 0x0 3 9 (174465102095355) box12134_12_gram213 box12134_12_gram214
private theorem box12134_12_gram212_checked : box12134_12_gram212.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram210_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram212_run box12134_12_gram212_left_eq box12134_12_gram212_right_eq box12134_12_gram213_checked box12134_12_gram214_checked

def box12134_12_gram210 : Tree 12 := .split 3 0x978387a3a893 9 10 (94839057151026) box12134_12_gram211 box12134_12_gram212
private theorem box12134_12_gram210_checked : box12134_12_gram210.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram202_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram210_run box12134_12_gram210_left_eq box12134_12_gram210_right_eq box12134_12_gram211_checked box12134_12_gram212_checked

def box12134_12_gram202 : Tree 12 := .split 1 0x9183 3 10 (-49338460039981) box12134_12_gram203 box12134_12_gram210
private theorem box12134_12_gram202_checked : box12134_12_gram202.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram201_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram202_run box12134_12_gram202_left_eq box12134_12_gram202_right_eq box12134_12_gram203_checked box12134_12_gram210_checked

private def box12134_12_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram201_right.bind (run row12134Orientation.signs 7 0x903140314398a194819391839083))).map Grid.toRows)
private def box12134_12_gram215_run0 : Option (Grid 12) := box12134_12_gram215_run0Rows.map Grid.ofRows
private theorem box12134_12_gram215_run0_eq : (box12134_12_gram201_right.bind (run row12134Orientation.signs 7 0x903140314398a194819391839083)) = box12134_12_gram215_run0 := by decide +kernel

private theorem box12134_12_gram215_run : box12134_12_gram201_right.bind (run row12134Orientation.signs 7 0x903140314398a194819391839083) = box12134_12_gram215_run0 :=
  box12134_12_gram215_run0_eq

private def box12134_12_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram215_run0 0 0 3 10 (-49338460039981) false).map Grid.toRows)
private def box12134_12_gram215_left : Option (Grid 12) := box12134_12_gram215_leftRows.map Grid.ofRows
private theorem box12134_12_gram215_left_eq : splitChild? row12134Orientation.signs box12134_12_gram215_run0 0 0 3 10 (-49338460039981) false = box12134_12_gram215_left := by decide +kernel

private def box12134_12_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram215_run0 0 0 3 10 (-49338460039981) true).map Grid.toRows)
private def box12134_12_gram215_right : Option (Grid 12) := box12134_12_gram215_rightRows.map Grid.ofRows
private theorem box12134_12_gram215_right_eq : splitChild? row12134Orientation.signs box12134_12_gram215_run0 0 0 3 10 (-49338460039981) true = box12134_12_gram215_right := by decide +kernel

private def box12134_12_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram215_left.bind (run row12134Orientation.signs 11 0x4031431040314310a07370814031431087a340314310))).map Grid.toRows)
private def box12134_12_gram216_run0 : Option (Grid 12) := box12134_12_gram216_run0Rows.map Grid.ofRows
private theorem box12134_12_gram216_run0_eq : (box12134_12_gram215_left.bind (run row12134Orientation.signs 11 0x4031431040314310a07370814031431087a340314310)) = box12134_12_gram216_run0 := by decide +kernel

private theorem box12134_12_gram216_run : box12134_12_gram215_left.bind (run row12134Orientation.signs 11 0x4031431040314310a07370814031431087a340314310) = box12134_12_gram216_run0 :=
  box12134_12_gram216_run0_eq

private def box12134_12_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram216_run0 0 0 9 10 (94839057151026) false).map Grid.toRows)
private def box12134_12_gram216_left : Option (Grid 12) := box12134_12_gram216_leftRows.map Grid.ofRows
private theorem box12134_12_gram216_left_eq : splitChild? row12134Orientation.signs box12134_12_gram216_run0 0 0 9 10 (94839057151026) false = box12134_12_gram216_left := by decide +kernel

private def box12134_12_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram216_run0 0 0 9 10 (94839057151026) true).map Grid.toRows)
private def box12134_12_gram216_right : Option (Grid 12) := box12134_12_gram216_rightRows.map Grid.ofRows
private theorem box12134_12_gram216_right_eq : splitChild? row12134Orientation.signs box12134_12_gram216_run0 0 0 9 10 (94839057151026) true = box12134_12_gram216_right := by decide +kernel

private def box12134_12_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram216_left.bind (run row12134Orientation.signs 32 0xa91091a490a3a073a13070a990a4a094a0939783a073708140818741849090a44081849090a44081849090a4a04140314310439890a3a07370814081849084b9b8a9b4a987a390a3a893))).map Grid.toRows)
private def box12134_12_gram217_run0 : Option (Grid 12) := box12134_12_gram217_run0Rows.map Grid.ofRows
private theorem box12134_12_gram217_run0_eq : (box12134_12_gram216_left.bind (run row12134Orientation.signs 32 0xa91091a490a3a073a13070a990a4a094a0939783a073708140818741849090a44081849090a44081849090a4a04140314310439890a3a07370814081849084b9b8a9b4a987a390a3a893)) = box12134_12_gram217_run0 := by decide +kernel

private def box12134_12_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram217_run0.bind (run row12134Orientation.signs 5 0xa91091a490a3a073a130))).map Grid.toRows)
private def box12134_12_gram217_run32 : Option (Grid 12) := box12134_12_gram217_run32Rows.map Grid.ofRows
private theorem box12134_12_gram217_run32_eq : (box12134_12_gram217_run0.bind (run row12134Orientation.signs 5 0xa91091a490a3a073a130)) = box12134_12_gram217_run32 := by decide +kernel

private theorem box12134_12_gram217_run : box12134_12_gram216_left.bind (run row12134Orientation.signs 37 0xa91091a490a3a073a13070a990a4a094a0939783a073708140818741849090a44081849090a44081849090a4a04140314310439890a3a07370814081849084b9b8a9b4a987a390a3a893) = box12134_12_gram217_run32 :=
  run_from_eq row12134Orientation.signs 32 5 0xa91091a490a3a073a13070a990a4a094a0939783a073708140818741849090a44081849090a44081849090a4a04140314310439890a3a07370814081849084b9b8a9b4a987a390a3a893 box12134_12_gram217_run0_eq (box12134_12_gram217_run32_eq)

def box12134_12_gram217 : Tree 12 := .close 37 0xa91091a490a3a073a13070a990a4a094a0939783a073708140818741849090a44081849090a44081849090a4a04140314310439890a3a07370814081849084b9b8a9b4a987a390a3a893
private theorem box12134_12_gram217_checked : box12134_12_gram217.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram216_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram217_run (by decide +kernel)

private def box12134_12_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram216_right.bind (run row12134Orientation.signs 10 0xa130a310a094a0934081849090a4a19490a3a093))).map Grid.toRows)
private def box12134_12_gram218_run0 : Option (Grid 12) := box12134_12_gram218_run0Rows.map Grid.ofRows
private theorem box12134_12_gram218_run0_eq : (box12134_12_gram216_right.bind (run row12134Orientation.signs 10 0xa130a310a094a0934081849090a4a19490a3a093)) = box12134_12_gram218_run0 := by decide +kernel

private theorem box12134_12_gram218_run : box12134_12_gram216_right.bind (run row12134Orientation.signs 10 0xa130a310a094a0934081849090a4a19490a3a093) = box12134_12_gram218_run0 :=
  box12134_12_gram218_run0_eq

def box12134_12_gram218 : Tree 12 := .close 10 0xa130a310a094a0934081849090a4a19490a3a093
private theorem box12134_12_gram218_checked : box12134_12_gram218.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram216_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram218_run (by decide +kernel)

def box12134_12_gram216 : Tree 12 := .split 11 0x4031431040314310a07370814031431087a340314310 9 10 (94839057151026) box12134_12_gram217 box12134_12_gram218
private theorem box12134_12_gram216_checked : box12134_12_gram216.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram215_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram216_run box12134_12_gram216_left_eq box12134_12_gram216_right_eq box12134_12_gram217_checked box12134_12_gram218_checked

private def box12134_12_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram215_right.bind (run row12134Orientation.signs 5 0x97834031431087a3a073))).map Grid.toRows)
private def box12134_12_gram219_run0 : Option (Grid 12) := box12134_12_gram219_run0Rows.map Grid.ofRows
private theorem box12134_12_gram219_run0_eq : (box12134_12_gram215_right.bind (run row12134Orientation.signs 5 0x97834031431087a3a073)) = box12134_12_gram219_run0 := by decide +kernel

private theorem box12134_12_gram219_run : box12134_12_gram215_right.bind (run row12134Orientation.signs 5 0x97834031431087a3a073) = box12134_12_gram219_run0 :=
  box12134_12_gram219_run0_eq

private def box12134_12_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram219_run0 0 0 9 10 (94839057151026) false).map Grid.toRows)
private def box12134_12_gram219_left : Option (Grid 12) := box12134_12_gram219_leftRows.map Grid.ofRows
private theorem box12134_12_gram219_left_eq : splitChild? row12134Orientation.signs box12134_12_gram219_run0 0 0 9 10 (94839057151026) false = box12134_12_gram219_left := by decide +kernel

private def box12134_12_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram219_run0 0 0 9 10 (94839057151026) true).map Grid.toRows)
private def box12134_12_gram219_right : Option (Grid 12) := box12134_12_gram219_rightRows.map Grid.ofRows
private theorem box12134_12_gram219_right_eq : splitChild? row12134Orientation.signs box12134_12_gram219_run0 0 0 9 10 (94839057151026) true = box12134_12_gram219_right := by decide +kernel

private def box12134_12_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram219_left.bind (run row12134Orientation.signs 26 0xa320321021a0a130a031a0944081a04190418490408184904081849081934081903184909174819397839031917497a387a3a893))).map Grid.toRows)
private def box12134_12_gram220_run0 : Option (Grid 12) := box12134_12_gram220_run0Rows.map Grid.ofRows
private theorem box12134_12_gram220_run0_eq : (box12134_12_gram219_left.bind (run row12134Orientation.signs 26 0xa320321021a0a130a031a0944081a04190418490408184904081849081934081903184909174819397839031917497a387a3a893)) = box12134_12_gram220_run0 := by decide +kernel

private theorem box12134_12_gram220_run : box12134_12_gram219_left.bind (run row12134Orientation.signs 26 0xa320321021a0a130a031a0944081a04190418490408184904081849081934081903184909174819397839031917497a387a3a893) = box12134_12_gram220_run0 :=
  box12134_12_gram220_run0_eq

def box12134_12_gram220 : Tree 12 := .close 26 0xa320321021a0a130a031a0944081a04190418490408184904081849081934081903184909174819397839031917497a387a3a893
private theorem box12134_12_gram220_checked : box12134_12_gram220.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram219_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram220_run (by decide +kernel)

private def box12134_12_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram219_right.bind (run row12134Orientation.signs 8 0x403143104031439884b9b8a9b4a9a194))).map Grid.toRows)
private def box12134_12_gram221_run0 : Option (Grid 12) := box12134_12_gram221_run0Rows.map Grid.ofRows
private theorem box12134_12_gram221_run0_eq : (box12134_12_gram219_right.bind (run row12134Orientation.signs 8 0x403143104031439884b9b8a9b4a9a194)) = box12134_12_gram221_run0 := by decide +kernel

private theorem box12134_12_gram221_run : box12134_12_gram219_right.bind (run row12134Orientation.signs 8 0x403143104031439884b9b8a9b4a9a194) = box12134_12_gram221_run0 :=
  box12134_12_gram221_run0_eq

private def box12134_12_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram221_run0 0 0 3 9 (197215400650878) false).map Grid.toRows)
private def box12134_12_gram221_left : Option (Grid 12) := box12134_12_gram221_leftRows.map Grid.ofRows
private theorem box12134_12_gram221_left_eq : splitChild? row12134Orientation.signs box12134_12_gram221_run0 0 0 3 9 (197215400650878) false = box12134_12_gram221_left := by decide +kernel

private def box12134_12_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram221_run0 0 0 3 9 (197215400650878) true).map Grid.toRows)
private def box12134_12_gram221_right : Option (Grid 12) := box12134_12_gram221_rightRows.map Grid.ofRows
private theorem box12134_12_gram221_right_eq : splitChild? row12134Orientation.signs box12134_12_gram221_run0 0 0 3 9 (197215400650878) true = box12134_12_gram221_right := by decide +kernel

private def box12134_12_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram221_left.bind (run row12134Orientation.signs 4 0x304143a9439191a3))).map Grid.toRows)
private def box12134_12_gram222_run0 : Option (Grid 12) := box12134_12_gram222_run0Rows.map Grid.ofRows
private theorem box12134_12_gram222_run0_eq : (box12134_12_gram221_left.bind (run row12134Orientation.signs 4 0x304143a9439191a3)) = box12134_12_gram222_run0 := by decide +kernel

private theorem box12134_12_gram222_run : box12134_12_gram221_left.bind (run row12134Orientation.signs 4 0x304143a9439191a3) = box12134_12_gram222_run0 :=
  box12134_12_gram222_run0_eq

def box12134_12_gram222 : Tree 12 := .close 4 0x304143a9439191a3
private theorem box12134_12_gram222_checked : box12134_12_gram222.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram221_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram222_run (by decide +kernel)

private def box12134_12_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram221_right.bind (run row12134Orientation.signs 9 0x30a1a031a194917497839183a04140314310))).map Grid.toRows)
private def box12134_12_gram223_run0 : Option (Grid 12) := box12134_12_gram223_run0Rows.map Grid.ofRows
private theorem box12134_12_gram223_run0_eq : (box12134_12_gram221_right.bind (run row12134Orientation.signs 9 0x30a1a031a194917497839183a04140314310)) = box12134_12_gram223_run0 := by decide +kernel

private theorem box12134_12_gram223_run : box12134_12_gram221_right.bind (run row12134Orientation.signs 9 0x30a1a031a194917497839183a04140314310) = box12134_12_gram223_run0 :=
  box12134_12_gram223_run0_eq

def box12134_12_gram223 : Tree 12 := .close 9 0x30a1a031a194917497839183a04140314310
private theorem box12134_12_gram223_checked : box12134_12_gram223.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram221_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram223_run (by decide +kernel)

def box12134_12_gram221 : Tree 12 := .split 8 0x403143104031439884b9b8a9b4a9a194 3 9 (197215400650878) box12134_12_gram222 box12134_12_gram223
private theorem box12134_12_gram221_checked : box12134_12_gram221.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram219_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram221_run box12134_12_gram221_left_eq box12134_12_gram221_right_eq box12134_12_gram222_checked box12134_12_gram223_checked

def box12134_12_gram219 : Tree 12 := .split 5 0x97834031431087a3a073 9 10 (94839057151026) box12134_12_gram220 box12134_12_gram221
private theorem box12134_12_gram219_checked : box12134_12_gram219.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram215_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram219_run box12134_12_gram219_left_eq box12134_12_gram219_right_eq box12134_12_gram220_checked box12134_12_gram221_checked

def box12134_12_gram215 : Tree 12 := .split 7 0x903140314398a194819391839083 3 10 (-49338460039981) box12134_12_gram216 box12134_12_gram219
private theorem box12134_12_gram215_checked : box12134_12_gram215.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram201_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram215_run box12134_12_gram215_left_eq box12134_12_gram215_right_eq box12134_12_gram216_checked box12134_12_gram219_checked

def box12134_12_gram201 : Tree 12 := .split 2 0x84b9b4a9 3 9 (185840251373117) box12134_12_gram202 box12134_12_gram215
private theorem box12134_12_gram201_checked : box12134_12_gram201.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram199_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram201_run box12134_12_gram201_left_eq box12134_12_gram201_right_eq box12134_12_gram202_checked box12134_12_gram215_checked

def box12134_12_gram199 : Tree 12 := .split 0 0x0 9 10 (72088758595503) box12134_12_gram200 box12134_12_gram201
private theorem box12134_12_gram199_checked : box12134_12_gram199.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram181_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram199_run box12134_12_gram199_left_eq box12134_12_gram199_right_eq box12134_12_gram200_checked box12134_12_gram201_checked

def box12134_12_gram181 : Tree 12 := .split 0 0x0 3 10 (-72088758595504) box12134_12_gram182 box12134_12_gram199
theorem box12134_12_gram181_checked : box12134_12_gram181.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram149_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram181_run box12134_12_gram181_left_eq box12134_12_gram181_right_eq box12134_12_gram182_checked box12134_12_gram199_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
