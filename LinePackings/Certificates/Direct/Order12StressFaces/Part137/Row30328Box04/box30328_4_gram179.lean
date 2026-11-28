module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.Bounds

/-! # Gram checks for row 30328 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_4_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram71_right.bind (run row30328Orientation.signs 7 0x605265b775a665b765a771b572a5))).map Grid.toRows)
private def box30328_4_gram179_run0 : Option (Grid 12) := box30328_4_gram179_run0Rows.map Grid.ofRows
private theorem box30328_4_gram179_run0_eq : (box30328_4_gram71_right.bind (run row30328Orientation.signs 7 0x605265b775a665b765a771b572a5)) = box30328_4_gram179_run0 := by decide +kernel

private theorem box30328_4_gram179_run : box30328_4_gram71_right.bind (run row30328Orientation.signs 7 0x605265b775a665b765a771b572a5) = box30328_4_gram179_run0 :=
  box30328_4_gram179_run0_eq

private def box30328_4_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram179_run0 0 0 0 5 (157471987160355) false).map Grid.toRows)
private def box30328_4_gram179_left : Option (Grid 12) := box30328_4_gram179_leftRows.map Grid.ofRows
private theorem box30328_4_gram179_left_eq : splitChild? row30328Orientation.signs box30328_4_gram179_run0 0 0 0 5 (157471987160355) false = box30328_4_gram179_left := by decide +kernel

private def box30328_4_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram179_run0 0 0 0 5 (157471987160355) true).map Grid.toRows)
private def box30328_4_gram179_right : Option (Grid 12) := box30328_4_gram179_rightRows.map Grid.ofRows
private theorem box30328_4_gram179_right_eq : splitChild? row30328Orientation.signs box30328_4_gram179_run0 0 0 0 5 (157471987160355) true = box30328_4_gram179_right := by decide +kernel

private def box30328_4_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram179_left.bind (run row30328Orientation.signs 23 0x652060a750a770a6a076a6b5ba756052a051657075607650a120a0765076a6b5ba757065a0626052a05165702150))).map Grid.toRows)
private def box30328_4_gram180_run0 : Option (Grid 12) := box30328_4_gram180_run0Rows.map Grid.ofRows
private theorem box30328_4_gram180_run0_eq : (box30328_4_gram179_left.bind (run row30328Orientation.signs 23 0x652060a750a770a6a076a6b5ba756052a051657075607650a120a0765076a6b5ba757065a0626052a05165702150)) = box30328_4_gram180_run0 := by decide +kernel

private theorem box30328_4_gram180_run : box30328_4_gram179_left.bind (run row30328Orientation.signs 23 0x652060a750a770a6a076a6b5ba756052a051657075607650a120a0765076a6b5ba757065a0626052a05165702150) = box30328_4_gram180_run0 :=
  box30328_4_gram180_run0_eq

def box30328_4_gram180 : Tree 12 := .close 23 0x652060a750a770a6a076a6b5ba756052a051657075607650a120a0765076a6b5ba757065a0626052a05165702150
private theorem box30328_4_gram180_checked : box30328_4_gram180.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram179_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram180_run (by decide +kernel)

private def box30328_4_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram179_right.bind (run row30328Orientation.signs 3 0x612060522150))).map Grid.toRows)
private def box30328_4_gram181_run0 : Option (Grid 12) := box30328_4_gram181_run0Rows.map Grid.ofRows
private theorem box30328_4_gram181_run0_eq : (box30328_4_gram179_right.bind (run row30328Orientation.signs 3 0x612060522150)) = box30328_4_gram181_run0 := by decide +kernel

private theorem box30328_4_gram181_run : box30328_4_gram179_right.bind (run row30328Orientation.signs 3 0x612060522150) = box30328_4_gram181_run0 :=
  box30328_4_gram181_run0_eq

private def box30328_4_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram181_run0 0 0 0 7 (62993015669375) false).map Grid.toRows)
private def box30328_4_gram181_left : Option (Grid 12) := box30328_4_gram181_leftRows.map Grid.ofRows
private theorem box30328_4_gram181_left_eq : splitChild? row30328Orientation.signs box30328_4_gram181_run0 0 0 0 7 (62993015669375) false = box30328_4_gram181_left := by decide +kernel

private def box30328_4_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram181_run0 0 0 0 7 (62993015669375) true).map Grid.toRows)
private def box30328_4_gram181_right : Option (Grid 12) := box30328_4_gram181_rightRows.map Grid.ofRows
private theorem box30328_4_gram181_right_eq : splitChild? row30328Orientation.signs box30328_4_gram181_run0 0 0 0 7 (62993015669375) true = box30328_4_gram181_right := by decide +kernel

private def box30328_4_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram181_left.bind (run row30328Orientation.signs 22 0x7150712072a65076a6b521b571a5ba756075b2657265a1657065506265706170756065205062605265707130))).map Grid.toRows)
private def box30328_4_gram182_run0 : Option (Grid 12) := box30328_4_gram182_run0Rows.map Grid.ofRows
private theorem box30328_4_gram182_run0_eq : (box30328_4_gram181_left.bind (run row30328Orientation.signs 22 0x7150712072a65076a6b521b571a5ba756075b2657265a1657065506265706170756065205062605265707130)) = box30328_4_gram182_run0 := by decide +kernel

private theorem box30328_4_gram182_run : box30328_4_gram181_left.bind (run row30328Orientation.signs 22 0x7150712072a65076a6b521b571a5ba756075b2657265a1657065506265706170756065205062605265707130) = box30328_4_gram182_run0 :=
  box30328_4_gram182_run0_eq

def box30328_4_gram182 : Tree 12 := .close 22 0x7150712072a65076a6b521b571a5ba756075b2657265a1657065506265706170756065205062605265707130
private theorem box30328_4_gram182_checked : box30328_4_gram182.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram181_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram182_run (by decide +kernel)

private def box30328_4_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram181_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_4_gram183_run0 : Option (Grid 12) := box30328_4_gram183_run0Rows.map Grid.ofRows
private theorem box30328_4_gram183_run0_eq : (box30328_4_gram181_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_4_gram183_run0 := by decide +kernel

private theorem box30328_4_gram183_run : box30328_4_gram181_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_4_gram183_run0 :=
  box30328_4_gram183_run0_eq

private def box30328_4_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram183_run0 0 0 5 7 (-71464558360759) false).map Grid.toRows)
private def box30328_4_gram183_left : Option (Grid 12) := box30328_4_gram183_leftRows.map Grid.ofRows
private theorem box30328_4_gram183_left_eq : splitChild? row30328Orientation.signs box30328_4_gram183_run0 0 0 5 7 (-71464558360759) false = box30328_4_gram183_left := by decide +kernel

private def box30328_4_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram183_run0 0 0 5 7 (-71464558360759) true).map Grid.toRows)
private def box30328_4_gram183_right : Option (Grid 12) := box30328_4_gram183_rightRows.map Grid.ofRows
private theorem box30328_4_gram183_right_eq : splitChild? row30328Orientation.signs box30328_4_gram183_run0 0 0 5 7 (-71464558360759) true = box30328_4_gram183_right := by decide +kernel

private def box30328_4_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram183_left.bind (run row30328Orientation.signs 6 0x807365b772a687b5a6b5ba75))).map Grid.toRows)
private def box30328_4_gram184_run0 : Option (Grid 12) := box30328_4_gram184_run0Rows.map Grid.ofRows
private theorem box30328_4_gram184_run0_eq : (box30328_4_gram183_left.bind (run row30328Orientation.signs 6 0x807365b772a687b5a6b5ba75)) = box30328_4_gram184_run0 := by decide +kernel

private theorem box30328_4_gram184_run : box30328_4_gram183_left.bind (run row30328Orientation.signs 6 0x807365b772a687b5a6b5ba75) = box30328_4_gram184_run0 :=
  box30328_4_gram184_run0_eq

private def box30328_4_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram184_run0 0 0 0 5 (181091730033100) false).map Grid.toRows)
private def box30328_4_gram184_left : Option (Grid 12) := box30328_4_gram184_leftRows.map Grid.ofRows
private theorem box30328_4_gram184_left_eq : splitChild? row30328Orientation.signs box30328_4_gram184_run0 0 0 0 5 (181091730033100) false = box30328_4_gram184_left := by decide +kernel

private def box30328_4_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram184_run0 0 0 0 5 (181091730033100) true).map Grid.toRows)
private def box30328_4_gram184_right : Option (Grid 12) := box30328_4_gram184_rightRows.map Grid.ofRows
private theorem box30328_4_gram184_right_eq : splitChild? row30328Orientation.signs box30328_4_gram184_run0 0 0 0 5 (181091730033100) true = box30328_4_gram184_right := by decide +kernel

private def box30328_4_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram184_left.bind (run row30328Orientation.signs 32 0x807380528760865082508730821082b680b6b065807360528670657087606520b0a78065b0526052a051867065706520a120b2a6a076a6b560526570652060522150))).map Grid.toRows)
private def box30328_4_gram185_run0 : Option (Grid 12) := box30328_4_gram185_run0Rows.map Grid.ofRows
private theorem box30328_4_gram185_run0_eq : (box30328_4_gram184_left.bind (run row30328Orientation.signs 32 0x807380528760865082508730821082b680b6b065807360528670657087606520b0a78065b0526052a051867065706520a120b2a6a076a6b560526570652060522150)) = box30328_4_gram185_run0 := by decide +kernel

private def box30328_4_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram185_run0.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_4_gram185_run32 : Option (Grid 12) := box30328_4_gram185_run32Rows.map Grid.ofRows
private theorem box30328_4_gram185_run32_eq : (box30328_4_gram185_run0.bind (run row30328Orientation.signs 1 0x8073)) = box30328_4_gram185_run32 := by decide +kernel

private theorem box30328_4_gram185_run : box30328_4_gram184_left.bind (run row30328Orientation.signs 33 0x807380528760865082508730821082b680b6b065807360528670657087606520b0a78065b0526052a051867065706520a120b2a6a076a6b560526570652060522150) = box30328_4_gram185_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x807380528760865082508730821082b680b6b065807360528670657087606520b0a78065b0526052a051867065706520a120b2a6a076a6b560526570652060522150 box30328_4_gram185_run0_eq (box30328_4_gram185_run32_eq)

def box30328_4_gram185 : Tree 12 := .close 33 0x807380528760865082508730821082b680b6b065807360528670657087606520b0a78065b0526052a051867065706520a120b2a6a076a6b560526570652060522150
private theorem box30328_4_gram185_checked : box30328_4_gram185.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram184_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram185_run (by decide +kernel)

private def box30328_4_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram184_right.bind (run row30328Orientation.signs 15 0x86758765652060526520605265206052652072b5a0526052b25121506520))).map Grid.toRows)
private def box30328_4_gram186_run0 : Option (Grid 12) := box30328_4_gram186_run0Rows.map Grid.ofRows
private theorem box30328_4_gram186_run0_eq : (box30328_4_gram184_right.bind (run row30328Orientation.signs 15 0x86758765652060526520605265206052652072b5a0526052b25121506520)) = box30328_4_gram186_run0 := by decide +kernel

private theorem box30328_4_gram186_run : box30328_4_gram184_right.bind (run row30328Orientation.signs 15 0x86758765652060526520605265206052652072b5a0526052b25121506520) = box30328_4_gram186_run0 :=
  box30328_4_gram186_run0_eq

private def box30328_4_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram186_run0 0 0 0 7 (86612758542120) false).map Grid.toRows)
private def box30328_4_gram186_left : Option (Grid 12) := box30328_4_gram186_leftRows.map Grid.ofRows
private theorem box30328_4_gram186_left_eq : splitChild? row30328Orientation.signs box30328_4_gram186_run0 0 0 0 7 (86612758542120) false = box30328_4_gram186_left := by decide +kernel

private def box30328_4_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram186_run0 0 0 0 7 (86612758542120) true).map Grid.toRows)
private def box30328_4_gram186_right : Option (Grid 12) := box30328_4_gram186_rightRows.map Grid.ofRows
private theorem box30328_4_gram186_right_eq : splitChild? row30328Orientation.signs box30328_4_gram186_run0 0 0 0 7 (86612758542120) true = box30328_4_gram186_right := by decide +kernel

private def box30328_4_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram186_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_4_gram187_run0 : Option (Grid 12) := box30328_4_gram187_run0Rows.map Grid.ofRows
private theorem box30328_4_gram187_run0_eq : (box30328_4_gram186_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_4_gram187_run0 := by decide +kernel

private theorem box30328_4_gram187_run : box30328_4_gram186_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_4_gram187_run0 :=
  box30328_4_gram187_run0_eq

private def box30328_4_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram187_run0 0 0 5 7 (-92406504234252) false).map Grid.toRows)
private def box30328_4_gram187_left : Option (Grid 12) := box30328_4_gram187_leftRows.map Grid.ofRows
private theorem box30328_4_gram187_left_eq : splitChild? row30328Orientation.signs box30328_4_gram187_run0 0 0 5 7 (-92406504234252) false = box30328_4_gram187_left := by decide +kernel

private def box30328_4_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram187_run0 0 0 5 7 (-92406504234252) true).map Grid.toRows)
private def box30328_4_gram187_right : Option (Grid 12) := box30328_4_gram187_rightRows.map Grid.ofRows
private theorem box30328_4_gram187_right_eq : splitChild? row30328Orientation.signs box30328_4_gram187_run0 0 0 5 7 (-92406504234252) true = box30328_4_gram187_right := by decide +kernel

private def box30328_4_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram187_left.bind (run row30328Orientation.signs 32 0x52808250852082b68073805282a0867087608730a8b782b6a07680738052605282a0867087606520a8b782b68073805282a08670876080738052605282a0867082306520a8b782b6a076a2b587656052867032706520b2a672b58073605272a0a6b765b7ba758765))).map Grid.toRows)
private def box30328_4_gram188_run0 : Option (Grid 12) := box30328_4_gram188_run0Rows.map Grid.ofRows
private theorem box30328_4_gram188_run0_eq : (box30328_4_gram187_left.bind (run row30328Orientation.signs 32 0x52808250852082b68073805282a0867087608730a8b782b6a07680738052605282a0867087606520a8b782b68073805282a08670876080738052605282a0867082306520a8b782b6a076a2b587656052867032706520b2a672b58073605272a0a6b765b7ba758765)) = box30328_4_gram188_run0 := by decide +kernel

private def box30328_4_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram188_run0.bind (run row30328Orientation.signs 20 0x52808250852082b68073805282a0867087608730a8b782b6a07680738052605282a0867087606520))).map Grid.toRows)
private def box30328_4_gram188_run32 : Option (Grid 12) := box30328_4_gram188_run32Rows.map Grid.ofRows
private theorem box30328_4_gram188_run32_eq : (box30328_4_gram188_run0.bind (run row30328Orientation.signs 20 0x52808250852082b68073805282a0867087608730a8b782b6a07680738052605282a0867087606520)) = box30328_4_gram188_run32 := by decide +kernel

private theorem box30328_4_gram188_run : box30328_4_gram187_left.bind (run row30328Orientation.signs 52 0x52808250852082b68073805282a0867087608730a8b782b6a07680738052605282a0867087606520a8b782b68073805282a08670876080738052605282a0867082306520a8b782b6a076a2b587656052867032706520b2a672b58073605272a0a6b765b7ba758765) = box30328_4_gram188_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x52808250852082b68073805282a0867087608730a8b782b6a07680738052605282a0867087606520a8b782b68073805282a08670876080738052605282a0867082306520a8b782b6a076a2b587656052867032706520b2a672b58073605272a0a6b765b7ba758765 box30328_4_gram188_run0_eq (box30328_4_gram188_run32_eq)

def box30328_4_gram188 : Tree 12 := .close 52 0x52808250852082b68073805282a0867087608730a8b782b6a07680738052605282a0867087606520a8b782b68073805282a08670876080738052605282a0867082306520a8b782b6a076a2b587656052867032706520b2a672b58073605272a0a6b765b7ba758765
private theorem box30328_4_gram188_checked : box30328_4_gram188.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram187_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram188_run (by decide +kernel)

private def box30328_4_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram187_right.bind (run row30328Orientation.signs 11 0x80b6b0a6a076a6b5ba75b0756075b065b06250626570))).map Grid.toRows)
private def box30328_4_gram189_run0 : Option (Grid 12) := box30328_4_gram189_run0Rows.map Grid.ofRows
private theorem box30328_4_gram189_run0_eq : (box30328_4_gram187_right.bind (run row30328Orientation.signs 11 0x80b6b0a6a076a6b5ba75b0756075b065b06250626570)) = box30328_4_gram189_run0 := by decide +kernel

private theorem box30328_4_gram189_run : box30328_4_gram187_right.bind (run row30328Orientation.signs 11 0x80b6b0a6a076a6b5ba75b0756075b065b06250626570) = box30328_4_gram189_run0 :=
  box30328_4_gram189_run0_eq

def box30328_4_gram189 : Tree 12 := .close 11 0x80b6b0a6a076a6b5ba75b0756075b065b06250626570
private theorem box30328_4_gram189_checked : box30328_4_gram189.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram187_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram189_run (by decide +kernel)

def box30328_4_gram187 : Tree 12 := .split 1 0x8073 5 7 (-92406504234252) box30328_4_gram188 box30328_4_gram189
private theorem box30328_4_gram187_checked : box30328_4_gram187.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram186_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram187_run box30328_4_gram187_left_eq box30328_4_gram187_right_eq box30328_4_gram188_checked box30328_4_gram189_checked

private def box30328_4_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram186_right.bind (run row30328Orientation.signs 15 0x52808250852082b68073805282a0867087608230a8b782b6a07380733270))).map Grid.toRows)
private def box30328_4_gram190_run0 : Option (Grid 12) := box30328_4_gram190_run0Rows.map Grid.ofRows
private theorem box30328_4_gram190_run0_eq : (box30328_4_gram186_right.bind (run row30328Orientation.signs 15 0x52808250852082b68073805282a0867087608230a8b782b6a07380733270)) = box30328_4_gram190_run0 := by decide +kernel

private theorem box30328_4_gram190_run : box30328_4_gram186_right.bind (run row30328Orientation.signs 15 0x52808250852082b68073805282a0867087608230a8b782b6a07380733270) = box30328_4_gram190_run0 :=
  box30328_4_gram190_run0_eq

def box30328_4_gram190 : Tree 12 := .close 15 0x52808250852082b68073805282a0867087608230a8b782b6a07380733270
private theorem box30328_4_gram190_checked : box30328_4_gram190.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram186_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram190_run (by decide +kernel)

def box30328_4_gram186 : Tree 12 := .split 15 0x86758765652060526520605265206052652072b5a0526052b25121506520 0 7 (86612758542120) box30328_4_gram187 box30328_4_gram190
private theorem box30328_4_gram186_checked : box30328_4_gram186.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram184_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram186_run box30328_4_gram186_left_eq box30328_4_gram186_right_eq box30328_4_gram187_checked box30328_4_gram190_checked

def box30328_4_gram184 : Tree 12 := .split 6 0x807365b772a687b5a6b5ba75 0 5 (181091730033100) box30328_4_gram185 box30328_4_gram186
private theorem box30328_4_gram184_checked : box30328_4_gram184.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram183_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram184_run box30328_4_gram184_left_eq box30328_4_gram184_right_eq box30328_4_gram185_checked box30328_4_gram186_checked

private def box30328_4_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram183_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_4_gram191_run0 : Option (Grid 12) := box30328_4_gram191_run0Rows.map Grid.ofRows
private theorem box30328_4_gram191_run0_eq : (box30328_4_gram183_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_4_gram191_run0 := by decide +kernel

private theorem box30328_4_gram191_run : box30328_4_gram183_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_4_gram191_run0 :=
  box30328_4_gram191_run0_eq

def box30328_4_gram191 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_4_gram191_checked : box30328_4_gram191.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram183_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram191_run (by decide +kernel)

def box30328_4_gram183 : Tree 12 := .split 1 0xa073 5 7 (-71464558360759) box30328_4_gram184 box30328_4_gram191
private theorem box30328_4_gram183_checked : box30328_4_gram183.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram181_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram183_run box30328_4_gram183_left_eq box30328_4_gram183_right_eq box30328_4_gram184_checked box30328_4_gram191_checked

def box30328_4_gram181 : Tree 12 := .split 3 0x612060522150 0 7 (62993015669375) box30328_4_gram182 box30328_4_gram183
private theorem box30328_4_gram181_checked : box30328_4_gram181.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram179_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram181_run box30328_4_gram181_left_eq box30328_4_gram181_right_eq box30328_4_gram182_checked box30328_4_gram183_checked

def box30328_4_gram179 : Tree 12 := .split 7 0x605265b775a665b765a771b572a5 0 5 (157471987160355) box30328_4_gram180 box30328_4_gram181
theorem box30328_4_gram179_checked : box30328_4_gram179.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram71_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram179_run box30328_4_gram179_left_eq box30328_4_gram179_right_eq box30328_4_gram180_checked box30328_4_gram181_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
