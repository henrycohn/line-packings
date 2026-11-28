module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.Bounds

/-! # Gram checks for row 30328 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_3_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram69_right.bind (run row30328Orientation.signs 4 0x75a6605265b765a7))).map Grid.toRows)
private def box30328_3_gram177_run0 : Option (Grid 12) := box30328_3_gram177_run0Rows.map Grid.ofRows
private theorem box30328_3_gram177_run0_eq : (box30328_3_gram69_right.bind (run row30328Orientation.signs 4 0x75a6605265b765a7)) = box30328_3_gram177_run0 := by decide +kernel

private theorem box30328_3_gram177_run : box30328_3_gram69_right.bind (run row30328Orientation.signs 4 0x75a6605265b765a7) = box30328_3_gram177_run0 :=
  box30328_3_gram177_run0_eq

private def box30328_3_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram177_run0 0 0 0 5 (157199288622896) false).map Grid.toRows)
private def box30328_3_gram177_left : Option (Grid 12) := box30328_3_gram177_leftRows.map Grid.ofRows
private theorem box30328_3_gram177_left_eq : splitChild? row30328Orientation.signs box30328_3_gram177_run0 0 0 0 5 (157199288622896) false = box30328_3_gram177_left := by decide +kernel

private def box30328_3_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram177_run0 0 0 0 5 (157199288622896) true).map Grid.toRows)
private def box30328_3_gram177_right : Option (Grid 12) := box30328_3_gram177_rightRows.map Grid.ofRows
private theorem box30328_3_gram177_right_eq : splitChild? row30328Orientation.signs box30328_3_gram177_run0 0 0 0 5 (157199288622896) true = box30328_3_gram177_right := by decide +kernel

private def box30328_3_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram177_left.bind (run row30328Orientation.signs 19 0x50a770a6a076a6b5ba756052a05165707560a120a0765076a6b5ba75a0626052a05165702150))).map Grid.toRows)
private def box30328_3_gram178_run0 : Option (Grid 12) := box30328_3_gram178_run0Rows.map Grid.ofRows
private theorem box30328_3_gram178_run0_eq : (box30328_3_gram177_left.bind (run row30328Orientation.signs 19 0x50a770a6a076a6b5ba756052a05165707560a120a0765076a6b5ba75a0626052a05165702150)) = box30328_3_gram178_run0 := by decide +kernel

private theorem box30328_3_gram178_run : box30328_3_gram177_left.bind (run row30328Orientation.signs 19 0x50a770a6a076a6b5ba756052a05165707560a120a0765076a6b5ba75a0626052a05165702150) = box30328_3_gram178_run0 :=
  box30328_3_gram178_run0_eq

def box30328_3_gram178 : Tree 12 := .close 19 0x50a770a6a076a6b5ba756052a05165707560a120a0765076a6b5ba75a0626052a05165702150
private theorem box30328_3_gram178_checked : box30328_3_gram178.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram177_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram178_run (by decide +kernel)

private def box30328_3_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram177_right.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_3_gram179_run0 : Option (Grid 12) := box30328_3_gram179_run0Rows.map Grid.ofRows
private theorem box30328_3_gram179_run0_eq : (box30328_3_gram177_right.bind (run row30328Orientation.signs 1 0x6052)) = box30328_3_gram179_run0 := by decide +kernel

private theorem box30328_3_gram179_run : box30328_3_gram177_right.bind (run row30328Orientation.signs 1 0x6052) = box30328_3_gram179_run0 :=
  box30328_3_gram179_run0_eq

private def box30328_3_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram179_run0 0 0 0 7 (62544355963930) false).map Grid.toRows)
private def box30328_3_gram179_left : Option (Grid 12) := box30328_3_gram179_leftRows.map Grid.ofRows
private theorem box30328_3_gram179_left_eq : splitChild? row30328Orientation.signs box30328_3_gram179_run0 0 0 0 7 (62544355963930) false = box30328_3_gram179_left := by decide +kernel

private def box30328_3_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram179_run0 0 0 0 7 (62544355963930) true).map Grid.toRows)
private def box30328_3_gram179_right : Option (Grid 12) := box30328_3_gram179_rightRows.map Grid.ofRows
private theorem box30328_3_gram179_right_eq : splitChild? row30328Orientation.signs box30328_3_gram179_run0 0 0 0 7 (62544355963930) true = box30328_3_gram179_right := by decide +kernel

private def box30328_3_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram179_left.bind (run row30328Orientation.signs 8 0x60755062657075606520506260526570))).map Grid.toRows)
private def box30328_3_gram180_run0 : Option (Grid 12) := box30328_3_gram180_run0Rows.map Grid.ofRows
private theorem box30328_3_gram180_run0_eq : (box30328_3_gram179_left.bind (run row30328Orientation.signs 8 0x60755062657075606520506260526570)) = box30328_3_gram180_run0 := by decide +kernel

private theorem box30328_3_gram180_run : box30328_3_gram179_left.bind (run row30328Orientation.signs 8 0x60755062657075606520506260526570) = box30328_3_gram180_run0 :=
  box30328_3_gram180_run0_eq

def box30328_3_gram180 : Tree 12 := .close 8 0x60755062657075606520506260526570
private theorem box30328_3_gram180_checked : box30328_3_gram180.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram179_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram180_run (by decide +kernel)

private def box30328_3_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram179_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_3_gram181_run0 : Option (Grid 12) := box30328_3_gram181_run0Rows.map Grid.ofRows
private theorem box30328_3_gram181_run0_eq : (box30328_3_gram179_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_3_gram181_run0 := by decide +kernel

private theorem box30328_3_gram181_run : box30328_3_gram179_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_3_gram181_run0 :=
  box30328_3_gram181_run0_eq

private def box30328_3_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram181_run0 0 0 5 7 (-70715930272099) false).map Grid.toRows)
private def box30328_3_gram181_left : Option (Grid 12) := box30328_3_gram181_leftRows.map Grid.ofRows
private theorem box30328_3_gram181_left_eq : splitChild? row30328Orientation.signs box30328_3_gram181_run0 0 0 5 7 (-70715930272099) false = box30328_3_gram181_left := by decide +kernel

private def box30328_3_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram181_run0 0 0 5 7 (-70715930272099) true).map Grid.toRows)
private def box30328_3_gram181_right : Option (Grid 12) := box30328_3_gram181_rightRows.map Grid.ofRows
private theorem box30328_3_gram181_right_eq : splitChild? row30328Orientation.signs box30328_3_gram181_run0 0 0 5 7 (-70715930272099) true = box30328_3_gram181_right := by decide +kernel

private def box30328_3_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram181_left.bind (run row30328Orientation.signs 6 0x807365b772a687b5a6b5ba75))).map Grid.toRows)
private def box30328_3_gram182_run0 : Option (Grid 12) := box30328_3_gram182_run0Rows.map Grid.ofRows
private theorem box30328_3_gram182_run0_eq : (box30328_3_gram181_left.bind (run row30328Orientation.signs 6 0x807365b772a687b5a6b5ba75)) = box30328_3_gram182_run0 := by decide +kernel

private theorem box30328_3_gram182_run : box30328_3_gram181_left.bind (run row30328Orientation.signs 6 0x807365b772a687b5a6b5ba75) = box30328_3_gram182_run0 :=
  box30328_3_gram182_run0_eq

private def box30328_3_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram182_run0 0 0 0 5 (180863021787637) false).map Grid.toRows)
private def box30328_3_gram182_left : Option (Grid 12) := box30328_3_gram182_leftRows.map Grid.ofRows
private theorem box30328_3_gram182_left_eq : splitChild? row30328Orientation.signs box30328_3_gram182_run0 0 0 0 5 (180863021787637) false = box30328_3_gram182_left := by decide +kernel

private def box30328_3_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram182_run0 0 0 0 5 (180863021787637) true).map Grid.toRows)
private def box30328_3_gram182_right : Option (Grid 12) := box30328_3_gram182_rightRows.map Grid.ofRows
private theorem box30328_3_gram182_right_eq : splitChild? row30328Orientation.signs box30328_3_gram182_run0 0 0 0 5 (180863021787637) true = box30328_3_gram182_right := by decide +kernel

private def box30328_3_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram182_left.bind (run row30328Orientation.signs 29 0x87608650873080b6b065807360528670657087606520b0a78065b0526052a051867065706520a120b2a6a076a6b56052a0516570652060522150))).map Grid.toRows)
private def box30328_3_gram183_run0 : Option (Grid 12) := box30328_3_gram183_run0Rows.map Grid.ofRows
private theorem box30328_3_gram183_run0_eq : (box30328_3_gram182_left.bind (run row30328Orientation.signs 29 0x87608650873080b6b065807360528670657087606520b0a78065b0526052a051867065706520a120b2a6a076a6b56052a0516570652060522150)) = box30328_3_gram183_run0 := by decide +kernel

private theorem box30328_3_gram183_run : box30328_3_gram182_left.bind (run row30328Orientation.signs 29 0x87608650873080b6b065807360528670657087606520b0a78065b0526052a051867065706520a120b2a6a076a6b56052a0516570652060522150) = box30328_3_gram183_run0 :=
  box30328_3_gram183_run0_eq

def box30328_3_gram183 : Tree 12 := .close 29 0x87608650873080b6b065807360528670657087606520b0a78065b0526052a051867065706520a120b2a6a076a6b56052a0516570652060522150
private theorem box30328_3_gram183_checked : box30328_3_gram183.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram182_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram183_run (by decide +kernel)

private def box30328_3_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram182_right.bind (run row30328Orientation.signs 11 0x8765605265206052652072b5a0526052b25121506520))).map Grid.toRows)
private def box30328_3_gram184_run0 : Option (Grid 12) := box30328_3_gram184_run0Rows.map Grid.ofRows
private theorem box30328_3_gram184_run0_eq : (box30328_3_gram182_right.bind (run row30328Orientation.signs 11 0x8765605265206052652072b5a0526052b25121506520)) = box30328_3_gram184_run0 := by decide +kernel

private theorem box30328_3_gram184_run : box30328_3_gram182_right.bind (run row30328Orientation.signs 11 0x8765605265206052652072b5a0526052b25121506520) = box30328_3_gram184_run0 :=
  box30328_3_gram184_run0_eq

private def box30328_3_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram184_run0 0 0 0 7 (86208089128671) false).map Grid.toRows)
private def box30328_3_gram184_left : Option (Grid 12) := box30328_3_gram184_leftRows.map Grid.ofRows
private theorem box30328_3_gram184_left_eq : splitChild? row30328Orientation.signs box30328_3_gram184_run0 0 0 0 7 (86208089128671) false = box30328_3_gram184_left := by decide +kernel

private def box30328_3_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram184_run0 0 0 0 7 (86208089128671) true).map Grid.toRows)
private def box30328_3_gram184_right : Option (Grid 12) := box30328_3_gram184_rightRows.map Grid.ofRows
private theorem box30328_3_gram184_right_eq : splitChild? row30328Orientation.signs box30328_3_gram184_run0 0 0 0 7 (86208089128671) true = box30328_3_gram184_right := by decide +kernel

private def box30328_3_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram184_left.bind (run row30328Orientation.signs 5 0x65208073605272a06520))).map Grid.toRows)
private def box30328_3_gram185_run0 : Option (Grid 12) := box30328_3_gram185_run0Rows.map Grid.ofRows
private theorem box30328_3_gram185_run0_eq : (box30328_3_gram184_left.bind (run row30328Orientation.signs 5 0x65208073605272a06520)) = box30328_3_gram185_run0 := by decide +kernel

private theorem box30328_3_gram185_run : box30328_3_gram184_left.bind (run row30328Orientation.signs 5 0x65208073605272a06520) = box30328_3_gram185_run0 :=
  box30328_3_gram185_run0_eq

private def box30328_3_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram185_run0 0 0 5 7 (-91756204898682) false).map Grid.toRows)
private def box30328_3_gram185_left : Option (Grid 12) := box30328_3_gram185_leftRows.map Grid.ofRows
private theorem box30328_3_gram185_left_eq : splitChild? row30328Orientation.signs box30328_3_gram185_run0 0 0 5 7 (-91756204898682) false = box30328_3_gram185_left := by decide +kernel

private def box30328_3_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram185_run0 0 0 5 7 (-91756204898682) true).map Grid.toRows)
private def box30328_3_gram185_right : Option (Grid 12) := box30328_3_gram185_rightRows.map Grid.ofRows
private theorem box30328_3_gram185_right_eq : splitChild? row30328Orientation.signs box30328_3_gram185_run0 0 0 5 7 (-91756204898682) true = box30328_3_gram185_right := by decide +kernel

private def box30328_3_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram185_left.bind (run row30328Orientation.signs 32 0x52808250852082b68073805282a0867087608730a8b78073805282a086708760a8b782b68073805282a0867087608230a8b782b6b2a6a0768073605286703270a6b765b772b5ba758765))).map Grid.toRows)
private def box30328_3_gram186_run0 : Option (Grid 12) := box30328_3_gram186_run0Rows.map Grid.ofRows
private theorem box30328_3_gram186_run0_eq : (box30328_3_gram185_left.bind (run row30328Orientation.signs 32 0x52808250852082b68073805282a0867087608730a8b78073805282a086708760a8b782b68073805282a0867087608230a8b782b6b2a6a0768073605286703270a6b765b772b5ba758765)) = box30328_3_gram186_run0 := by decide +kernel

private def box30328_3_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram186_run0.bind (run row30328Orientation.signs 5 0x52808250852082b68073))).map Grid.toRows)
private def box30328_3_gram186_run32 : Option (Grid 12) := box30328_3_gram186_run32Rows.map Grid.ofRows
private theorem box30328_3_gram186_run32_eq : (box30328_3_gram186_run0.bind (run row30328Orientation.signs 5 0x52808250852082b68073)) = box30328_3_gram186_run32 := by decide +kernel

private theorem box30328_3_gram186_run : box30328_3_gram185_left.bind (run row30328Orientation.signs 37 0x52808250852082b68073805282a0867087608730a8b78073805282a086708760a8b782b68073805282a0867087608230a8b782b6b2a6a0768073605286703270a6b765b772b5ba758765) = box30328_3_gram186_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x52808250852082b68073805282a0867087608730a8b78073805282a086708760a8b782b68073805282a0867087608230a8b782b6b2a6a0768073605286703270a6b765b772b5ba758765 box30328_3_gram186_run0_eq (box30328_3_gram186_run32_eq)

def box30328_3_gram186 : Tree 12 := .close 37 0x52808250852082b68073805282a0867087608730a8b78073805282a086708760a8b782b68073805282a0867087608230a8b782b6b2a6a0768073605286703270a6b765b772b5ba758765
private theorem box30328_3_gram186_checked : box30328_3_gram186.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram185_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram186_run (by decide +kernel)

private def box30328_3_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram185_right.bind (run row30328Orientation.signs 8 0x80b68675b0756075b065b06250626570))).map Grid.toRows)
private def box30328_3_gram187_run0 : Option (Grid 12) := box30328_3_gram187_run0Rows.map Grid.ofRows
private theorem box30328_3_gram187_run0_eq : (box30328_3_gram185_right.bind (run row30328Orientation.signs 8 0x80b68675b0756075b065b06250626570)) = box30328_3_gram187_run0 := by decide +kernel

private theorem box30328_3_gram187_run : box30328_3_gram185_right.bind (run row30328Orientation.signs 8 0x80b68675b0756075b065b06250626570) = box30328_3_gram187_run0 :=
  box30328_3_gram187_run0_eq

def box30328_3_gram187 : Tree 12 := .close 8 0x80b68675b0756075b065b06250626570
private theorem box30328_3_gram187_checked : box30328_3_gram187.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram185_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram187_run (by decide +kernel)

def box30328_3_gram185 : Tree 12 := .split 5 0x65208073605272a06520 5 7 (-91756204898682) box30328_3_gram186 box30328_3_gram187
private theorem box30328_3_gram185_checked : box30328_3_gram185.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram184_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram185_run box30328_3_gram185_left_eq box30328_3_gram185_right_eq box30328_3_gram186_checked box30328_3_gram187_checked

private def box30328_3_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram184_right.bind (run row30328Orientation.signs 16 0x52808250852082b6807382a0867087608230a8b78765a0738073867032706520))).map Grid.toRows)
private def box30328_3_gram188_run0 : Option (Grid 12) := box30328_3_gram188_run0Rows.map Grid.ofRows
private theorem box30328_3_gram188_run0_eq : (box30328_3_gram184_right.bind (run row30328Orientation.signs 16 0x52808250852082b6807382a0867087608230a8b78765a0738073867032706520)) = box30328_3_gram188_run0 := by decide +kernel

private theorem box30328_3_gram188_run : box30328_3_gram184_right.bind (run row30328Orientation.signs 16 0x52808250852082b6807382a0867087608230a8b78765a0738073867032706520) = box30328_3_gram188_run0 :=
  box30328_3_gram188_run0_eq

def box30328_3_gram188 : Tree 12 := .close 16 0x52808250852082b6807382a0867087608230a8b78765a0738073867032706520
private theorem box30328_3_gram188_checked : box30328_3_gram188.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram184_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram188_run (by decide +kernel)

def box30328_3_gram184 : Tree 12 := .split 11 0x8765605265206052652072b5a0526052b25121506520 0 7 (86208089128671) box30328_3_gram185 box30328_3_gram188
private theorem box30328_3_gram184_checked : box30328_3_gram184.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram182_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram184_run box30328_3_gram184_left_eq box30328_3_gram184_right_eq box30328_3_gram185_checked box30328_3_gram188_checked

def box30328_3_gram182 : Tree 12 := .split 6 0x807365b772a687b5a6b5ba75 0 5 (180863021787637) box30328_3_gram183 box30328_3_gram184
private theorem box30328_3_gram182_checked : box30328_3_gram182.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram181_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram182_run box30328_3_gram182_left_eq box30328_3_gram182_right_eq box30328_3_gram183_checked box30328_3_gram184_checked

private def box30328_3_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram181_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_3_gram189_run0 : Option (Grid 12) := box30328_3_gram189_run0Rows.map Grid.ofRows
private theorem box30328_3_gram189_run0_eq : (box30328_3_gram181_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_3_gram189_run0 := by decide +kernel

private theorem box30328_3_gram189_run : box30328_3_gram181_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_3_gram189_run0 :=
  box30328_3_gram189_run0_eq

def box30328_3_gram189 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_3_gram189_checked : box30328_3_gram189.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram181_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram189_run (by decide +kernel)

def box30328_3_gram181 : Tree 12 := .split 1 0xa073 5 7 (-70715930272099) box30328_3_gram182 box30328_3_gram189
private theorem box30328_3_gram181_checked : box30328_3_gram181.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram179_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram181_run box30328_3_gram181_left_eq box30328_3_gram181_right_eq box30328_3_gram182_checked box30328_3_gram189_checked

def box30328_3_gram179 : Tree 12 := .split 1 0x6052 0 7 (62544355963930) box30328_3_gram180 box30328_3_gram181
private theorem box30328_3_gram179_checked : box30328_3_gram179.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram177_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram179_run box30328_3_gram179_left_eq box30328_3_gram179_right_eq box30328_3_gram180_checked box30328_3_gram181_checked

def box30328_3_gram177 : Tree 12 := .split 4 0x75a6605265b765a7 0 5 (157199288622896) box30328_3_gram178 box30328_3_gram179
theorem box30328_3_gram177_checked : box30328_3_gram177.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram69_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram177_run box30328_3_gram177_left_eq box30328_3_gram177_right_eq box30328_3_gram178_checked box30328_3_gram179_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
