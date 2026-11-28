module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_14_gram175_run : box17503_14_gram174_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram174_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram174_left

private def box17503_14_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram174_left 0 0 8 10 (-176009099206376) false).map Grid.toRows)
private def box17503_14_gram175_left : Option (Grid 11) := box17503_14_gram175_leftRows.map Grid.ofRows
private theorem box17503_14_gram175_left_eq : splitChild? row17503Orientation.signs box17503_14_gram174_left 0 0 8 10 (-176009099206376) false = box17503_14_gram175_left := by decide +kernel

private def box17503_14_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram174_left 0 0 8 10 (-176009099206376) true).map Grid.toRows)
private def box17503_14_gram175_right : Option (Grid 11) := box17503_14_gram175_rightRows.map Grid.ofRows
private theorem box17503_14_gram175_right_eq : splitChild? row17503Orientation.signs box17503_14_gram174_left 0 0 8 10 (-176009099206376) true = box17503_14_gram175_right := by decide +kernel

private def box17503_14_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram175_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_14_gram176_run0 : Option (Grid 11) := box17503_14_gram176_run0Rows.map Grid.ofRows
private theorem box17503_14_gram176_run0_eq : (box17503_14_gram175_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_14_gram176_run0 := by decide +kernel

private theorem box17503_14_gram176_run : box17503_14_gram175_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_14_gram176_run0 :=
  box17503_14_gram176_run0_eq

private def box17503_14_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram176_run0 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram176_left : Option (Grid 11) := box17503_14_gram176_leftRows.map Grid.ofRows
private theorem box17503_14_gram176_left_eq : splitChild? row17503Orientation.signs box17503_14_gram176_run0 0 0 1 8 (128795131357800) false = box17503_14_gram176_left := by decide +kernel

private def box17503_14_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram176_run0 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram176_right : Option (Grid 11) := box17503_14_gram176_rightRows.map Grid.ofRows
private theorem box17503_14_gram176_right_eq : splitChild? row17503Orientation.signs box17503_14_gram176_run0 0 0 1 8 (128795131357800) true = box17503_14_gram176_right := by decide +kernel

private def box17503_14_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram176_left.bind (run row17503Orientation.signs 8 0xa98090a1a0419041a984918484a1a08140818031))).map Grid.toRows)
private def box17503_14_gram177_run0 : Option (Grid 11) := box17503_14_gram177_run0Rows.map Grid.ofRows
private theorem box17503_14_gram177_run0_eq : (box17503_14_gram176_left.bind (run row17503Orientation.signs 8 0xa98090a1a0419041a984918484a1a08140818031)) = box17503_14_gram177_run0 := by decide +kernel

private def box17503_14_gram177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram177_run0.bind (run row17503Orientation.signs 2 0xa98090a1))).map Grid.toRows)
private def box17503_14_gram177_run8 : Option (Grid 11) := box17503_14_gram177_run8Rows.map Grid.ofRows
private theorem box17503_14_gram177_run8_eq : (box17503_14_gram177_run0.bind (run row17503Orientation.signs 2 0xa98090a1)) = box17503_14_gram177_run8 := by decide +kernel

private theorem box17503_14_gram177_run : box17503_14_gram176_left.bind (run row17503Orientation.signs 10 0xa98090a1a0419041a984918484a1a08140818031) = box17503_14_gram177_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa98090a1a0419041a984918484a1a08140818031 box17503_14_gram177_run0_eq (box17503_14_gram177_run8_eq)

private def box17503_14_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram177_run8 0 0 1 10 (65054350993799) false).map Grid.toRows)
private def box17503_14_gram177_left : Option (Grid 11) := box17503_14_gram177_leftRows.map Grid.ofRows
private theorem box17503_14_gram177_left_eq : splitChild? row17503Orientation.signs box17503_14_gram177_run8 0 0 1 10 (65054350993799) false = box17503_14_gram177_left := by decide +kernel

private def box17503_14_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram177_run8 0 0 1 10 (65054350993799) true).map Grid.toRows)
private def box17503_14_gram177_right : Option (Grid 11) := box17503_14_gram177_rightRows.map Grid.ofRows
private theorem box17503_14_gram177_right_eq : splitChild? row17503Orientation.signs box17503_14_gram177_run8 0 0 1 10 (65054350993799) true = box17503_14_gram177_right := by decide +kernel

private def box17503_14_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram177_left.bind (run row17503Orientation.signs 8 0x6194518364a953a8a697a310908497a184a1a041))).map Grid.toRows)
private def box17503_14_gram178_run0 : Option (Grid 11) := box17503_14_gram178_run0Rows.map Grid.ofRows
private theorem box17503_14_gram178_run0_eq : (box17503_14_gram177_left.bind (run row17503Orientation.signs 8 0x6194518364a953a8a697a310908497a184a1a041)) = box17503_14_gram178_run0 := by decide +kernel

private def box17503_14_gram178_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram178_run0.bind (run row17503Orientation.signs 2 0x61945183))).map Grid.toRows)
private def box17503_14_gram178_run8 : Option (Grid 11) := box17503_14_gram178_run8Rows.map Grid.ofRows
private theorem box17503_14_gram178_run8_eq : (box17503_14_gram178_run0.bind (run row17503Orientation.signs 2 0x61945183)) = box17503_14_gram178_run8 := by decide +kernel

private theorem box17503_14_gram178_run : box17503_14_gram177_left.bind (run row17503Orientation.signs 10 0x6194518364a953a8a697a310908497a184a1a041) = box17503_14_gram178_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x6194518364a953a8a697a310908497a184a1a041 box17503_14_gram178_run0_eq (box17503_14_gram178_run8_eq)

private def box17503_14_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram178_run8 0 0 8 10 (-188337404563329) false).map Grid.toRows)
private def box17503_14_gram178_left : Option (Grid 11) := box17503_14_gram178_leftRows.map Grid.ofRows
private theorem box17503_14_gram178_left_eq : splitChild? row17503Orientation.signs box17503_14_gram178_run8 0 0 8 10 (-188337404563329) false = box17503_14_gram178_left := by decide +kernel

private def box17503_14_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram178_run8 0 0 8 10 (-188337404563329) true).map Grid.toRows)
private def box17503_14_gram178_right : Option (Grid 11) := box17503_14_gram178_rightRows.map Grid.ofRows
private theorem box17503_14_gram178_right_eq : splitChild? row17503Orientation.signs box17503_14_gram178_run8 0 0 8 10 (-188337404563329) true = box17503_14_gram178_right := by decide +kernel

private def box17503_14_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram178_left.bind (run row17503Orientation.signs 8 0x605265a160a1a67161a9a671a98061a991a851a850a8a69797a697a190a1a081a980))).map Grid.toRows)
private def box17503_14_gram179_run0 : Option (Grid 11) := box17503_14_gram179_run0Rows.map Grid.ofRows
private theorem box17503_14_gram179_run0_eq : (box17503_14_gram178_left.bind (run row17503Orientation.signs 8 0x605265a160a1a67161a9a671a98061a991a851a850a8a69797a697a190a1a081a980)) = box17503_14_gram179_run0 := by decide +kernel

private def box17503_14_gram179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram179_run0.bind (run row17503Orientation.signs 8 0x605265a160a1a67161a9a671a98061a991a8))).map Grid.toRows)
private def box17503_14_gram179_run8 : Option (Grid 11) := box17503_14_gram179_run8Rows.map Grid.ofRows
private theorem box17503_14_gram179_run8_eq : (box17503_14_gram179_run0.bind (run row17503Orientation.signs 8 0x605265a160a1a67161a9a671a98061a991a8)) = box17503_14_gram179_run8 := by decide +kernel

private def box17503_14_gram179_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram179_run8.bind (run row17503Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17503_14_gram179_run16 : Option (Grid 11) := box17503_14_gram179_run16Rows.map Grid.ofRows
private theorem box17503_14_gram179_run16_eq : (box17503_14_gram179_run8.bind (run row17503Orientation.signs 1 0x6052)) = box17503_14_gram179_run16 := by decide +kernel

private theorem box17503_14_gram179_run : box17503_14_gram178_left.bind (run row17503Orientation.signs 17 0x605265a160a1a67161a9a671a98061a991a851a850a8a69797a697a190a1a081a980) = box17503_14_gram179_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x605265a160a1a67161a9a671a98061a991a851a850a8a69797a697a190a1a081a980 box17503_14_gram179_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x605265a160a1a67161a9a671a98061a991a8 box17503_14_gram179_run8_eq (box17503_14_gram179_run16_eq))

def box17503_14_gram179 : Tree 11 := .close 17 0x605265a160a1a67161a9a671a98061a991a851a850a8a69797a697a190a1a081a980
private theorem box17503_14_gram179_checked : box17503_14_gram179.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram178_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram179_run (by decide +kernel)

private def box17503_14_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram178_right.bind (run row17503Orientation.signs 6 0x87a582a575a1a25175a851a8))).map Grid.toRows)
private def box17503_14_gram180_run0 : Option (Grid 11) := box17503_14_gram180_run0Rows.map Grid.ofRows
private theorem box17503_14_gram180_run0_eq : (box17503_14_gram178_right.bind (run row17503Orientation.signs 6 0x87a582a575a1a25175a851a8)) = box17503_14_gram180_run0 := by decide +kernel

private theorem box17503_14_gram180_run : box17503_14_gram178_right.bind (run row17503Orientation.signs 6 0x87a582a575a1a25175a851a8) = box17503_14_gram180_run0 :=
  box17503_14_gram180_run0_eq

private def box17503_14_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram180_run0 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram180_left : Option (Grid 11) := box17503_14_gram180_leftRows.map Grid.ofRows
private theorem box17503_14_gram180_left_eq : splitChild? row17503Orientation.signs box17503_14_gram180_run0 0 0 1 8 (116816701597386) false = box17503_14_gram180_left := by decide +kernel

private def box17503_14_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram180_run0 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram180_right : Option (Grid 11) := box17503_14_gram180_rightRows.map Grid.ofRows
private theorem box17503_14_gram180_right_eq : splitChild? row17503Orientation.signs box17503_14_gram180_run0 0 0 1 8 (116816701597386) true = box17503_14_gram180_right := by decide +kernel

private def box17503_14_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram180_left.bind (run row17503Orientation.signs 7 0x9276728587a192a182a1a2512180))).map Grid.toRows)
private def box17503_14_gram181_run0 : Option (Grid 11) := box17503_14_gram181_run0Rows.map Grid.ofRows
private theorem box17503_14_gram181_run0_eq : (box17503_14_gram180_left.bind (run row17503Orientation.signs 7 0x9276728587a192a182a1a2512180)) = box17503_14_gram181_run0 := by decide +kernel

private theorem box17503_14_gram181_run : box17503_14_gram180_left.bind (run row17503Orientation.signs 7 0x9276728587a192a182a1a2512180) = box17503_14_gram181_run0 :=
  box17503_14_gram181_run0_eq

def box17503_14_gram181 : Tree 11 := .close 7 0x9276728587a192a182a1a2512180
private theorem box17503_14_gram181_checked : box17503_14_gram181.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram180_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram181_run (by decide +kernel)

private def box17503_14_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram180_right.bind (run row17503Orientation.signs 8 0x927692a172a1a2512180215051a850a8a0818031))).map Grid.toRows)
private def box17503_14_gram182_run0 : Option (Grid 11) := box17503_14_gram182_run0Rows.map Grid.ofRows
private theorem box17503_14_gram182_run0_eq : (box17503_14_gram180_right.bind (run row17503Orientation.signs 8 0x927692a172a1a2512180215051a850a8a0818031)) = box17503_14_gram182_run0 := by decide +kernel

private def box17503_14_gram182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram182_run0.bind (run row17503Orientation.signs 2 0x927692a1))).map Grid.toRows)
private def box17503_14_gram182_run8 : Option (Grid 11) := box17503_14_gram182_run8Rows.map Grid.ofRows
private theorem box17503_14_gram182_run8_eq : (box17503_14_gram182_run0.bind (run row17503Orientation.signs 2 0x927692a1)) = box17503_14_gram182_run8 := by decide +kernel

private theorem box17503_14_gram182_run : box17503_14_gram180_right.bind (run row17503Orientation.signs 10 0x927692a172a1a2512180215051a850a8a0818031) = box17503_14_gram182_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x927692a172a1a2512180215051a850a8a0818031 box17503_14_gram182_run0_eq (box17503_14_gram182_run8_eq)

def box17503_14_gram182 : Tree 11 := .close 10 0x927692a172a1a2512180215051a850a8a0818031
private theorem box17503_14_gram182_checked : box17503_14_gram182.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram180_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram182_run (by decide +kernel)

def box17503_14_gram180 : Tree 11 := .split 6 0x87a582a575a1a25175a851a8 1 8 (116816701597386) box17503_14_gram181 box17503_14_gram182
private theorem box17503_14_gram180_checked : box17503_14_gram180.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram178_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram180_run box17503_14_gram180_left_eq box17503_14_gram180_right_eq box17503_14_gram181_checked box17503_14_gram182_checked

def box17503_14_gram178 : Tree 11 := .split 10 0x6194518364a953a8a697a310908497a184a1a041 8 10 (-188337404563329) box17503_14_gram179 box17503_14_gram180
private theorem box17503_14_gram178_checked : box17503_14_gram178.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram177_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram178_run box17503_14_gram178_left_eq box17503_14_gram178_right_eq box17503_14_gram179_checked box17503_14_gram180_checked

private def box17503_14_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram177_right.bind (run row17503Orientation.signs 8 0x6194518364a953a8a980a310918497a187a184a1a081a371))).map Grid.toRows)
private def box17503_14_gram183_run0 : Option (Grid 11) := box17503_14_gram183_run0Rows.map Grid.ofRows
private theorem box17503_14_gram183_run0_eq : (box17503_14_gram177_right.bind (run row17503Orientation.signs 8 0x6194518364a953a8a980a310918497a187a184a1a081a371)) = box17503_14_gram183_run0 := by decide +kernel

private def box17503_14_gram183_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram183_run0.bind (run row17503Orientation.signs 4 0x6194518364a953a8))).map Grid.toRows)
private def box17503_14_gram183_run8 : Option (Grid 11) := box17503_14_gram183_run8Rows.map Grid.ofRows
private theorem box17503_14_gram183_run8_eq : (box17503_14_gram183_run0.bind (run row17503Orientation.signs 4 0x6194518364a953a8)) = box17503_14_gram183_run8 := by decide +kernel

private theorem box17503_14_gram183_run : box17503_14_gram177_right.bind (run row17503Orientation.signs 12 0x6194518364a953a8a980a310918497a187a184a1a081a371) = box17503_14_gram183_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x6194518364a953a8a980a310918497a187a184a1a081a371 box17503_14_gram183_run0_eq (box17503_14_gram183_run8_eq)

private def box17503_14_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram183_run8 0 0 8 10 (-188337404563329) false).map Grid.toRows)
private def box17503_14_gram183_left : Option (Grid 11) := box17503_14_gram183_leftRows.map Grid.ofRows
private theorem box17503_14_gram183_left_eq : splitChild? row17503Orientation.signs box17503_14_gram183_run8 0 0 8 10 (-188337404563329) false = box17503_14_gram183_left := by decide +kernel

private def box17503_14_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram183_run8 0 0 8 10 (-188337404563329) true).map Grid.toRows)
private def box17503_14_gram183_right : Option (Grid 11) := box17503_14_gram183_rightRows.map Grid.ofRows
private theorem box17503_14_gram183_right_eq : splitChild? row17503Orientation.signs box17503_14_gram183_run8 0 0 8 10 (-188337404563329) true = box17503_14_gram183_right := by decide +kernel

private def box17503_14_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram183_left.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a95183a67161a953a8a3989381a671a98061a991a851a850a8a697978487a184a174a190a17481a381a08184a0a980))).map Grid.toRows)
private def box17503_14_gram184_run0 : Option (Grid 11) := box17503_14_gram184_run0Rows.map Grid.ofRows
private theorem box17503_14_gram184_run0_eq : (box17503_14_gram183_left.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a95183a67161a953a8a3989381a671a98061a991a851a850a8a697978487a184a174a190a17481a381a08184a0a980)) = box17503_14_gram184_run0 := by decide +kernel

private def box17503_14_gram184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram184_run0.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a95183a67161a953a8a3989381a671a98061a991a851a850a8a697978487a1))).map Grid.toRows)
private def box17503_14_gram184_run8 : Option (Grid 11) := box17503_14_gram184_run8Rows.map Grid.ofRows
private theorem box17503_14_gram184_run8_eq : (box17503_14_gram184_run0.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a95183a67161a953a8a3989381a671a98061a991a851a850a8a697978487a1)) = box17503_14_gram184_run8 := by decide +kernel

private def box17503_14_gram184_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram184_run8.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a95183a67161a953a8a3989381a671))).map Grid.toRows)
private def box17503_14_gram184_run16 : Option (Grid 11) := box17503_14_gram184_run16Rows.map Grid.ofRows
private theorem box17503_14_gram184_run16_eq : (box17503_14_gram184_run8.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a95183a67161a953a8a3989381a671)) = box17503_14_gram184_run16 := by decide +kernel

private def box17503_14_gram184_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram184_run16.bind (run row17503Orientation.signs 5 0xa085506265a160a1a671))).map Grid.toRows)
private def box17503_14_gram184_run24 : Option (Grid 11) := box17503_14_gram184_run24Rows.map Grid.ofRows
private theorem box17503_14_gram184_run24_eq : (box17503_14_gram184_run16.bind (run row17503Orientation.signs 5 0xa085506265a160a1a671)) = box17503_14_gram184_run24 := by decide +kernel

private theorem box17503_14_gram184_run : box17503_14_gram183_left.bind (run row17503Orientation.signs 29 0xa085506265a160a1a67161a95183a67161a953a8a3989381a671a98061a991a851a850a8a697978487a184a174a190a17481a381a08184a0a980) = box17503_14_gram184_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa085506265a160a1a67161a95183a67161a953a8a3989381a671a98061a991a851a850a8a697978487a184a174a190a17481a381a08184a0a980 box17503_14_gram184_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa085506265a160a1a67161a95183a67161a953a8a3989381a671a98061a991a851a850a8a697978487a1 box17503_14_gram184_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa085506265a160a1a67161a95183a67161a953a8a3989381a671 box17503_14_gram184_run16_eq (box17503_14_gram184_run24_eq)))

def box17503_14_gram184 : Tree 11 := .close 29 0xa085506265a160a1a67161a95183a67161a953a8a3989381a671a98061a991a851a850a8a697978487a184a174a190a17481a381a08184a0a980
private theorem box17503_14_gram184_checked : box17503_14_gram184.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram183_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram184_run (by decide +kernel)

private def box17503_14_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram183_right.bind (run row17503Orientation.signs 7 0x64a975a1a98075a851a890a1a081))).map Grid.toRows)
private def box17503_14_gram185_run0 : Option (Grid 11) := box17503_14_gram185_run0Rows.map Grid.ofRows
private theorem box17503_14_gram185_run0_eq : (box17503_14_gram183_right.bind (run row17503Orientation.signs 7 0x64a975a1a98075a851a890a1a081)) = box17503_14_gram185_run0 := by decide +kernel

private theorem box17503_14_gram185_run : box17503_14_gram183_right.bind (run row17503Orientation.signs 7 0x64a975a1a98075a851a890a1a081) = box17503_14_gram185_run0 :=
  box17503_14_gram185_run0_eq

private def box17503_14_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram185_run0 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram185_left : Option (Grid 11) := box17503_14_gram185_leftRows.map Grid.ofRows
private theorem box17503_14_gram185_left_eq : splitChild? row17503Orientation.signs box17503_14_gram185_run0 0 0 1 8 (116816701597386) false = box17503_14_gram185_left := by decide +kernel

private def box17503_14_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram185_run0 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram185_right : Option (Grid 11) := box17503_14_gram185_rightRows.map Grid.ofRows
private theorem box17503_14_gram185_right_eq : splitChild? row17503Orientation.signs box17503_14_gram185_run0 0 0 1 8 (116816701597386) true = box17503_14_gram185_right := by decide +kernel

private def box17503_14_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram185_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a1a25121808031))).map Grid.toRows)
private def box17503_14_gram186_run0 : Option (Grid 11) := box17503_14_gram186_run0Rows.map Grid.ofRows
private theorem box17503_14_gram186_run0_eq : (box17503_14_gram185_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a1a25121808031)) = box17503_14_gram186_run0 := by decide +kernel

private theorem box17503_14_gram186_run : box17503_14_gram185_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a1a25121808031) = box17503_14_gram186_run0 :=
  box17503_14_gram186_run0_eq

def box17503_14_gram186 : Tree 11 := .close 8 0x21a77296a28592a182a1a25121808031
private theorem box17503_14_gram186_checked : box17503_14_gram186.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram185_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram186_run (by decide +kernel)

private def box17503_14_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram185_right.bind (run row17503Orientation.signs 8 0x84204296927682a592a14081a251725142a021a0a98051a884a190a1a0818031))).map Grid.toRows)
private def box17503_14_gram187_run0 : Option (Grid 11) := box17503_14_gram187_run0Rows.map Grid.ofRows
private theorem box17503_14_gram187_run0_eq : (box17503_14_gram185_right.bind (run row17503Orientation.signs 8 0x84204296927682a592a14081a251725142a021a0a98051a884a190a1a0818031)) = box17503_14_gram187_run0 := by decide +kernel

private def box17503_14_gram187_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram187_run0.bind (run row17503Orientation.signs 8 0x84204296927682a592a14081a2517251))).map Grid.toRows)
private def box17503_14_gram187_run8 : Option (Grid 11) := box17503_14_gram187_run8Rows.map Grid.ofRows
private theorem box17503_14_gram187_run8_eq : (box17503_14_gram187_run0.bind (run row17503Orientation.signs 8 0x84204296927682a592a14081a2517251)) = box17503_14_gram187_run8 := by decide +kernel

private theorem box17503_14_gram187_run : box17503_14_gram185_right.bind (run row17503Orientation.signs 16 0x84204296927682a592a14081a251725142a021a0a98051a884a190a1a0818031) = box17503_14_gram187_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x84204296927682a592a14081a251725142a021a0a98051a884a190a1a0818031 box17503_14_gram187_run0_eq (box17503_14_gram187_run8_eq)

def box17503_14_gram187 : Tree 11 := .close 16 0x84204296927682a592a14081a251725142a021a0a98051a884a190a1a0818031
private theorem box17503_14_gram187_checked : box17503_14_gram187.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram185_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram187_run (by decide +kernel)

def box17503_14_gram185 : Tree 11 := .split 7 0x64a975a1a98075a851a890a1a081 1 8 (116816701597386) box17503_14_gram186 box17503_14_gram187
private theorem box17503_14_gram185_checked : box17503_14_gram185.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram183_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram185_run box17503_14_gram185_left_eq box17503_14_gram185_right_eq box17503_14_gram186_checked box17503_14_gram187_checked

def box17503_14_gram183 : Tree 11 := .split 12 0x6194518364a953a8a980a310918497a187a184a1a081a371 8 10 (-188337404563329) box17503_14_gram184 box17503_14_gram185
private theorem box17503_14_gram183_checked : box17503_14_gram183.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram177_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram183_run box17503_14_gram183_left_eq box17503_14_gram183_right_eq box17503_14_gram184_checked box17503_14_gram185_checked

def box17503_14_gram177 : Tree 11 := .split 10 0xa98090a1a0419041a984918484a1a08140818031 1 10 (65054350993799) box17503_14_gram178 box17503_14_gram183
private theorem box17503_14_gram177_checked : box17503_14_gram177.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram176_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram177_run box17503_14_gram177_left_eq box17503_14_gram177_right_eq box17503_14_gram178_checked box17503_14_gram183_checked

private def box17503_14_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram176_right.bind (run row17503Orientation.signs 8 0x619464a9a9809081a041403190a14381a041903191a8a9849384718387a184a14381a08140818031))).map Grid.toRows)
private def box17503_14_gram188_run0 : Option (Grid 11) := box17503_14_gram188_run0Rows.map Grid.ofRows
private theorem box17503_14_gram188_run0_eq : (box17503_14_gram176_right.bind (run row17503Orientation.signs 8 0x619464a9a9809081a041403190a14381a041903191a8a9849384718387a184a14381a08140818031)) = box17503_14_gram188_run0 := by decide +kernel

private def box17503_14_gram188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram188_run0.bind (run row17503Orientation.signs 8 0x619464a9a9809081a041403190a14381a041903191a8a984))).map Grid.toRows)
private def box17503_14_gram188_run8 : Option (Grid 11) := box17503_14_gram188_run8Rows.map Grid.ofRows
private theorem box17503_14_gram188_run8_eq : (box17503_14_gram188_run0.bind (run row17503Orientation.signs 8 0x619464a9a9809081a041403190a14381a041903191a8a984)) = box17503_14_gram188_run8 := by decide +kernel

private def box17503_14_gram188_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram188_run8.bind (run row17503Orientation.signs 4 0x619464a9a9809081))).map Grid.toRows)
private def box17503_14_gram188_run16 : Option (Grid 11) := box17503_14_gram188_run16Rows.map Grid.ofRows
private theorem box17503_14_gram188_run16_eq : (box17503_14_gram188_run8.bind (run row17503Orientation.signs 4 0x619464a9a9809081)) = box17503_14_gram188_run16 := by decide +kernel

private theorem box17503_14_gram188_run : box17503_14_gram176_right.bind (run row17503Orientation.signs 20 0x619464a9a9809081a041403190a14381a041903191a8a9849384718387a184a14381a08140818031) = box17503_14_gram188_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x619464a9a9809081a041403190a14381a041903191a8a9849384718387a184a14381a08140818031 box17503_14_gram188_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x619464a9a9809081a041403190a14381a041903191a8a984 box17503_14_gram188_run8_eq (box17503_14_gram188_run16_eq))

private def box17503_14_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram188_run16 0 0 1 10 (65054350993799) false).map Grid.toRows)
private def box17503_14_gram188_left : Option (Grid 11) := box17503_14_gram188_leftRows.map Grid.ofRows
private theorem box17503_14_gram188_left_eq : splitChild? row17503Orientation.signs box17503_14_gram188_run16 0 0 1 10 (65054350993799) false = box17503_14_gram188_left := by decide +kernel

private def box17503_14_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram188_run16 0 0 1 10 (65054350993799) true).map Grid.toRows)
private def box17503_14_gram188_right : Option (Grid 11) := box17503_14_gram188_rightRows.map Grid.ofRows
private theorem box17503_14_gram188_right_eq : splitChild? row17503Orientation.signs box17503_14_gram188_run16 0 0 1 10 (65054350993799) true = box17503_14_gram188_right := by decide +kernel

private def box17503_14_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram188_left.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a9a671a98061a990a1a671a041403161a9a69797a14381a98084a190a1a041))).map Grid.toRows)
private def box17503_14_gram189_run0 : Option (Grid 11) := box17503_14_gram189_run0Rows.map Grid.ofRows
private theorem box17503_14_gram189_run0_eq : (box17503_14_gram188_left.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a9a671a98061a990a1a671a041403161a9a69797a14381a98084a190a1a041)) = box17503_14_gram189_run0 := by decide +kernel

private def box17503_14_gram189_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram189_run0.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a9a671a98061a990a1a671a0414031))).map Grid.toRows)
private def box17503_14_gram189_run8 : Option (Grid 11) := box17503_14_gram189_run8Rows.map Grid.ofRows
private theorem box17503_14_gram189_run8_eq : (box17503_14_gram189_run0.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a9a671a98061a990a1a671a0414031)) = box17503_14_gram189_run8 := by decide +kernel

private def box17503_14_gram189_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram189_run8.bind (run row17503Orientation.signs 4 0x61a9a67161a9a671))).map Grid.toRows)
private def box17503_14_gram189_run16 : Option (Grid 11) := box17503_14_gram189_run16Rows.map Grid.ofRows
private theorem box17503_14_gram189_run16_eq : (box17503_14_gram189_run8.bind (run row17503Orientation.signs 4 0x61a9a67161a9a671)) = box17503_14_gram189_run16 := by decide +kernel

private theorem box17503_14_gram189_run : box17503_14_gram188_left.bind (run row17503Orientation.signs 20 0x61a9a67161a9a67161a9a671a98061a990a1a671a041403161a9a69797a14381a98084a190a1a041) = box17503_14_gram189_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x61a9a67161a9a67161a9a671a98061a990a1a671a041403161a9a69797a14381a98084a190a1a041 box17503_14_gram189_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x61a9a67161a9a67161a9a671a98061a990a1a671a0414031 box17503_14_gram189_run8_eq (box17503_14_gram189_run16_eq))

private def box17503_14_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram189_run16 0 0 8 10 (-188337404563329) false).map Grid.toRows)
private def box17503_14_gram189_left : Option (Grid 11) := box17503_14_gram189_leftRows.map Grid.ofRows
private theorem box17503_14_gram189_left_eq : splitChild? row17503Orientation.signs box17503_14_gram189_run16 0 0 8 10 (-188337404563329) false = box17503_14_gram189_left := by decide +kernel

private def box17503_14_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram189_run16 0 0 8 10 (-188337404563329) true).map Grid.toRows)
private def box17503_14_gram189_right : Option (Grid 11) := box17503_14_gram189_rightRows.map Grid.ofRows
private theorem box17503_14_gram189_right_eq : splitChild? row17503Orientation.signs box17503_14_gram189_run16 0 0 8 10 (-188337404563329) true = box17503_14_gram189_right := by decide +kernel

private def box17503_14_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram189_left.bind (run row17503Orientation.signs 8 0x605265a160a1512061a991a851a850a8))).map Grid.toRows)
private def box17503_14_gram190_run0 : Option (Grid 11) := box17503_14_gram190_run0Rows.map Grid.ofRows
private theorem box17503_14_gram190_run0_eq : (box17503_14_gram189_left.bind (run row17503Orientation.signs 8 0x605265a160a1512061a991a851a850a8)) = box17503_14_gram190_run0 := by decide +kernel

private theorem box17503_14_gram190_run : box17503_14_gram189_left.bind (run row17503Orientation.signs 8 0x605265a160a1512061a991a851a850a8) = box17503_14_gram190_run0 :=
  box17503_14_gram190_run0_eq

def box17503_14_gram190 : Tree 11 := .close 8 0x605265a160a1512061a991a851a850a8
private theorem box17503_14_gram190_checked : box17503_14_gram190.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram189_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram190_run (by decide +kernel)

private def box17503_14_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram189_right.bind (run row17503Orientation.signs 8 0xa65161a051a06520512060a950a890a6a0965062605265a160a1512051a850a8a671))).map Grid.toRows)
private def box17503_14_gram191_run0 : Option (Grid 11) := box17503_14_gram191_run0Rows.map Grid.ofRows
private theorem box17503_14_gram191_run0_eq : (box17503_14_gram189_right.bind (run row17503Orientation.signs 8 0xa65161a051a06520512060a950a890a6a0965062605265a160a1512051a850a8a671)) = box17503_14_gram191_run0 := by decide +kernel

private def box17503_14_gram191_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram191_run0.bind (run row17503Orientation.signs 8 0xa65161a051a06520512060a950a890a6a096))).map Grid.toRows)
private def box17503_14_gram191_run8 : Option (Grid 11) := box17503_14_gram191_run8Rows.map Grid.ofRows
private theorem box17503_14_gram191_run8_eq : (box17503_14_gram191_run0.bind (run row17503Orientation.signs 8 0xa65161a051a06520512060a950a890a6a096)) = box17503_14_gram191_run8 := by decide +kernel

private def box17503_14_gram191_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram191_run8.bind (run row17503Orientation.signs 1 0xa651))).map Grid.toRows)
private def box17503_14_gram191_run16 : Option (Grid 11) := box17503_14_gram191_run16Rows.map Grid.ofRows
private theorem box17503_14_gram191_run16_eq : (box17503_14_gram191_run8.bind (run row17503Orientation.signs 1 0xa651)) = box17503_14_gram191_run16 := by decide +kernel

private theorem box17503_14_gram191_run : box17503_14_gram189_right.bind (run row17503Orientation.signs 17 0xa65161a051a06520512060a950a890a6a0965062605265a160a1512051a850a8a671) = box17503_14_gram191_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa65161a051a06520512060a950a890a6a0965062605265a160a1512051a850a8a671 box17503_14_gram191_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa65161a051a06520512060a950a890a6a096 box17503_14_gram191_run8_eq (box17503_14_gram191_run16_eq))

def box17503_14_gram191 : Tree 11 := .close 17 0xa65161a051a06520512060a950a890a6a0965062605265a160a1512051a850a8a671
private theorem box17503_14_gram191_checked : box17503_14_gram191.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram189_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram191_run (by decide +kernel)

def box17503_14_gram189 : Tree 11 := .split 20 0x61a9a67161a9a67161a9a671a98061a990a1a671a041403161a9a69797a14381a98084a190a1a041 8 10 (-188337404563329) box17503_14_gram190 box17503_14_gram191
private theorem box17503_14_gram189_checked : box17503_14_gram189.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram188_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram189_run box17503_14_gram189_left_eq box17503_14_gram189_right_eq box17503_14_gram190_checked box17503_14_gram191_checked

private def box17503_14_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram188_right.bind (run row17503Orientation.signs 8 0x876187212180862082a560a1a271726161a9a67161a9729692a1a67121a0a98061a990a1a671a041403161a9a69797a14381a98091a8718387a184a190a1a081))).map Grid.toRows)
private def box17503_14_gram192_run0 : Option (Grid 11) := box17503_14_gram192_run0Rows.map Grid.ofRows
private theorem box17503_14_gram192_run0_eq : (box17503_14_gram188_right.bind (run row17503Orientation.signs 8 0x876187212180862082a560a1a271726161a9a67161a9729692a1a67121a0a98061a990a1a671a041403161a9a69797a14381a98091a8718387a184a190a1a081)) = box17503_14_gram192_run0 := by decide +kernel

private def box17503_14_gram192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram192_run0.bind (run row17503Orientation.signs 8 0x876187212180862082a560a1a271726161a9a67161a9729692a1a67121a0a98061a990a1a671a041403161a9a69797a1))).map Grid.toRows)
private def box17503_14_gram192_run8 : Option (Grid 11) := box17503_14_gram192_run8Rows.map Grid.ofRows
private theorem box17503_14_gram192_run8_eq : (box17503_14_gram192_run0.bind (run row17503Orientation.signs 8 0x876187212180862082a560a1a271726161a9a67161a9729692a1a67121a0a98061a990a1a671a041403161a9a69797a1)) = box17503_14_gram192_run8 := by decide +kernel

private def box17503_14_gram192_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram192_run8.bind (run row17503Orientation.signs 8 0x876187212180862082a560a1a271726161a9a67161a9729692a1a67121a0a980))).map Grid.toRows)
private def box17503_14_gram192_run16 : Option (Grid 11) := box17503_14_gram192_run16Rows.map Grid.ofRows
private theorem box17503_14_gram192_run16_eq : (box17503_14_gram192_run8.bind (run row17503Orientation.signs 8 0x876187212180862082a560a1a271726161a9a67161a9729692a1a67121a0a980)) = box17503_14_gram192_run16 := by decide +kernel

private def box17503_14_gram192_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram192_run16.bind (run row17503Orientation.signs 8 0x876187212180862082a560a1a2717261))).map Grid.toRows)
private def box17503_14_gram192_run24 : Option (Grid 11) := box17503_14_gram192_run24Rows.map Grid.ofRows
private theorem box17503_14_gram192_run24_eq : (box17503_14_gram192_run16.bind (run row17503Orientation.signs 8 0x876187212180862082a560a1a2717261)) = box17503_14_gram192_run24 := by decide +kernel

private theorem box17503_14_gram192_run : box17503_14_gram188_right.bind (run row17503Orientation.signs 32 0x876187212180862082a560a1a271726161a9a67161a9729692a1a67121a0a98061a990a1a671a041403161a9a69797a14381a98091a8718387a184a190a1a081) = box17503_14_gram192_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x876187212180862082a560a1a271726161a9a67161a9729692a1a67121a0a98061a990a1a671a041403161a9a69797a14381a98091a8718387a184a190a1a081 box17503_14_gram192_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x876187212180862082a560a1a271726161a9a67161a9729692a1a67121a0a98061a990a1a671a041403161a9a69797a1 box17503_14_gram192_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x876187212180862082a560a1a271726161a9a67161a9729692a1a67121a0a980 box17503_14_gram192_run16_eq (box17503_14_gram192_run24_eq)))

def box17503_14_gram192 : Tree 11 := .close 32 0x876187212180862082a560a1a271726161a9a67161a9729692a1a67121a0a98061a990a1a671a041403161a9a69797a14381a98091a8718387a184a190a1a081
private theorem box17503_14_gram192_checked : box17503_14_gram192.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram188_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram192_run (by decide +kernel)

def box17503_14_gram188 : Tree 11 := .split 20 0x619464a9a9809081a041403190a14381a041903191a8a9849384718387a184a14381a08140818031 1 10 (65054350993799) box17503_14_gram189 box17503_14_gram192
private theorem box17503_14_gram188_checked : box17503_14_gram188.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram176_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram188_run box17503_14_gram188_left_eq box17503_14_gram188_right_eq box17503_14_gram189_checked box17503_14_gram192_checked

def box17503_14_gram176 : Tree 11 := .split 1 0x84a1 1 8 (128795131357800) box17503_14_gram177 box17503_14_gram188
private theorem box17503_14_gram176_checked : box17503_14_gram176.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram175_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram176_run box17503_14_gram176_left_eq box17503_14_gram176_right_eq box17503_14_gram177_checked box17503_14_gram188_checked

private theorem box17503_14_gram193_run : box17503_14_gram175_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram175_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram175_right

private def box17503_14_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram175_right 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram193_left : Option (Grid 11) := box17503_14_gram193_leftRows.map Grid.ofRows
private theorem box17503_14_gram193_left_eq : splitChild? row17503Orientation.signs box17503_14_gram175_right 0 0 1 8 (128795131357800) false = box17503_14_gram193_left := by decide +kernel

private def box17503_14_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram175_right 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram193_right : Option (Grid 11) := box17503_14_gram193_rightRows.map Grid.ofRows
private theorem box17503_14_gram193_right_eq : splitChild? row17503Orientation.signs box17503_14_gram175_right 0 0 1 8 (128795131357800) true = box17503_14_gram193_right := by decide +kernel

private def box17503_14_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram193_left.bind (run row17503Orientation.signs 7 0x518353a8a041904175a840818031))).map Grid.toRows)
private def box17503_14_gram194_run0 : Option (Grid 11) := box17503_14_gram194_run0Rows.map Grid.ofRows
private theorem box17503_14_gram194_run0_eq : (box17503_14_gram193_left.bind (run row17503Orientation.signs 7 0x518353a8a041904175a840818031)) = box17503_14_gram194_run0 := by decide +kernel

private theorem box17503_14_gram194_run : box17503_14_gram193_left.bind (run row17503Orientation.signs 7 0x518353a8a041904175a840818031) = box17503_14_gram194_run0 :=
  box17503_14_gram194_run0_eq

private def box17503_14_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram194_run0 0 0 1 10 (65054350993799) false).map Grid.toRows)
private def box17503_14_gram194_left : Option (Grid 11) := box17503_14_gram194_leftRows.map Grid.ofRows
private theorem box17503_14_gram194_left_eq : splitChild? row17503Orientation.signs box17503_14_gram194_run0 0 0 1 10 (65054350993799) false = box17503_14_gram194_left := by decide +kernel

private def box17503_14_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram194_run0 0 0 1 10 (65054350993799) true).map Grid.toRows)
private def box17503_14_gram194_right : Option (Grid 11) := box17503_14_gram194_rightRows.map Grid.ofRows
private theorem box17503_14_gram194_right_eq : splitChild? row17503Orientation.signs box17503_14_gram194_run0 0 0 1 10 (65054350993799) true = box17503_14_gram194_right := by decide +kernel

private def box17503_14_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram194_left.bind (run row17503Orientation.signs 6 0xa3717183708350a287a1a081))).map Grid.toRows)
private def box17503_14_gram195_run0 : Option (Grid 11) := box17503_14_gram195_run0Rows.map Grid.ofRows
private theorem box17503_14_gram195_run0_eq : (box17503_14_gram194_left.bind (run row17503Orientation.signs 6 0xa3717183708350a287a1a081)) = box17503_14_gram195_run0 := by decide +kernel

private theorem box17503_14_gram195_run : box17503_14_gram194_left.bind (run row17503Orientation.signs 6 0xa3717183708350a287a1a081) = box17503_14_gram195_run0 :=
  box17503_14_gram195_run0_eq

private def box17503_14_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram195_run0 0 0 8 10 (-163680793849423) false).map Grid.toRows)
private def box17503_14_gram195_left : Option (Grid 11) := box17503_14_gram195_leftRows.map Grid.ofRows
private theorem box17503_14_gram195_left_eq : splitChild? row17503Orientation.signs box17503_14_gram195_run0 0 0 8 10 (-163680793849423) false = box17503_14_gram195_left := by decide +kernel

private def box17503_14_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram195_run0 0 0 8 10 (-163680793849423) true).map Grid.toRows)
private def box17503_14_gram195_right : Option (Grid 11) := box17503_14_gram195_rightRows.map Grid.ofRows
private theorem box17503_14_gram195_right_eq : splitChild? row17503Orientation.signs box17503_14_gram195_run0 0 0 8 10 (-163680793849423) true = box17503_14_gram195_right := by decide +kernel

private def box17503_14_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram195_left.bind (run row17503Orientation.signs 8 0x9276728597a192a182a1a281a9802180215087a582a5a2859184908450a275a182a1a251215051a850a884a1a081))).map Grid.toRows)
private def box17503_14_gram196_run0 : Option (Grid 11) := box17503_14_gram196_run0Rows.map Grid.ofRows
private theorem box17503_14_gram196_run0_eq : (box17503_14_gram195_left.bind (run row17503Orientation.signs 8 0x9276728597a192a182a1a281a9802180215087a582a5a2859184908450a275a182a1a251215051a850a884a1a081)) = box17503_14_gram196_run0 := by decide +kernel

private def box17503_14_gram196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram196_run0.bind (run row17503Orientation.signs 8 0x9276728597a192a182a1a281a9802180215087a582a5a2859184908450a2))).map Grid.toRows)
private def box17503_14_gram196_run8 : Option (Grid 11) := box17503_14_gram196_run8Rows.map Grid.ofRows
private theorem box17503_14_gram196_run8_eq : (box17503_14_gram196_run0.bind (run row17503Orientation.signs 8 0x9276728597a192a182a1a281a9802180215087a582a5a2859184908450a2)) = box17503_14_gram196_run8 := by decide +kernel

private def box17503_14_gram196_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram196_run8.bind (run row17503Orientation.signs 7 0x9276728597a192a182a1a281a980))).map Grid.toRows)
private def box17503_14_gram196_run16 : Option (Grid 11) := box17503_14_gram196_run16Rows.map Grid.ofRows
private theorem box17503_14_gram196_run16_eq : (box17503_14_gram196_run8.bind (run row17503Orientation.signs 7 0x9276728597a192a182a1a281a980)) = box17503_14_gram196_run16 := by decide +kernel

private theorem box17503_14_gram196_run : box17503_14_gram195_left.bind (run row17503Orientation.signs 23 0x9276728597a192a182a1a281a9802180215087a582a5a2859184908450a275a182a1a251215051a850a884a1a081) = box17503_14_gram196_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x9276728597a192a182a1a281a9802180215087a582a5a2859184908450a275a182a1a251215051a850a884a1a081 box17503_14_gram196_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x9276728597a192a182a1a281a9802180215087a582a5a2859184908450a2 box17503_14_gram196_run8_eq (box17503_14_gram196_run16_eq))

def box17503_14_gram196 : Tree 11 := .close 23 0x9276728597a192a182a1a281a9802180215087a582a5a2859184908450a275a182a1a251215051a850a884a1a081
private theorem box17503_14_gram196_checked : box17503_14_gram196.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram195_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram196_run (by decide +kernel)

private def box17503_14_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram195_right.bind (run row17503Orientation.signs 8 0x92767285976297a175a192a182a172a1a2818731a98021802130321051a821a882a5a285918490847183a07387a184a182a1a381))).map Grid.toRows)
private def box17503_14_gram197_run0 : Option (Grid 11) := box17503_14_gram197_run0Rows.map Grid.ofRows
private theorem box17503_14_gram197_run0_eq : (box17503_14_gram195_right.bind (run row17503Orientation.signs 8 0x92767285976297a175a192a182a172a1a2818731a98021802130321051a821a882a5a285918490847183a07387a184a182a1a381)) = box17503_14_gram197_run0 := by decide +kernel

private def box17503_14_gram197_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram197_run0.bind (run row17503Orientation.signs 8 0x92767285976297a175a192a182a172a1a2818731a98021802130321051a821a882a5a285))).map Grid.toRows)
private def box17503_14_gram197_run8 : Option (Grid 11) := box17503_14_gram197_run8Rows.map Grid.ofRows
private theorem box17503_14_gram197_run8_eq : (box17503_14_gram197_run0.bind (run row17503Orientation.signs 8 0x92767285976297a175a192a182a172a1a2818731a98021802130321051a821a882a5a285)) = box17503_14_gram197_run8 := by decide +kernel

private def box17503_14_gram197_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram197_run8.bind (run row17503Orientation.signs 8 0x92767285976297a175a192a182a172a1a2818731))).map Grid.toRows)
private def box17503_14_gram197_run16 : Option (Grid 11) := box17503_14_gram197_run16Rows.map Grid.ofRows
private theorem box17503_14_gram197_run16_eq : (box17503_14_gram197_run8.bind (run row17503Orientation.signs 8 0x92767285976297a175a192a182a172a1a2818731)) = box17503_14_gram197_run16 := by decide +kernel

private def box17503_14_gram197_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram197_run16.bind (run row17503Orientation.signs 2 0x92767285))).map Grid.toRows)
private def box17503_14_gram197_run24 : Option (Grid 11) := box17503_14_gram197_run24Rows.map Grid.ofRows
private theorem box17503_14_gram197_run24_eq : (box17503_14_gram197_run16.bind (run row17503Orientation.signs 2 0x92767285)) = box17503_14_gram197_run24 := by decide +kernel

private theorem box17503_14_gram197_run : box17503_14_gram195_right.bind (run row17503Orientation.signs 26 0x92767285976297a175a192a182a172a1a2818731a98021802130321051a821a882a5a285918490847183a07387a184a182a1a381) = box17503_14_gram197_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x92767285976297a175a192a182a172a1a2818731a98021802130321051a821a882a5a285918490847183a07387a184a182a1a381 box17503_14_gram197_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x92767285976297a175a192a182a172a1a2818731a98021802130321051a821a882a5a285 box17503_14_gram197_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x92767285976297a175a192a182a172a1a2818731 box17503_14_gram197_run16_eq (box17503_14_gram197_run24_eq)))

def box17503_14_gram197 : Tree 11 := .close 26 0x92767285976297a175a192a182a172a1a2818731a98021802130321051a821a882a5a285918490847183a07387a184a182a1a381
private theorem box17503_14_gram197_checked : box17503_14_gram197.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram195_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram197_run (by decide +kernel)

def box17503_14_gram195 : Tree 11 := .split 6 0xa3717183708350a287a1a081 8 10 (-163680793849423) box17503_14_gram196 box17503_14_gram197
private theorem box17503_14_gram195_checked : box17503_14_gram195.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram194_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram195_run box17503_14_gram195_left_eq box17503_14_gram195_right_eq box17503_14_gram196_checked box17503_14_gram197_checked

private theorem box17503_14_gram198_run : box17503_14_gram194_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram194_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram194_right

private def box17503_14_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram194_right 0 0 8 10 (-163680793849423) false).map Grid.toRows)
private def box17503_14_gram198_left : Option (Grid 11) := box17503_14_gram198_leftRows.map Grid.ofRows
private theorem box17503_14_gram198_left_eq : splitChild? row17503Orientation.signs box17503_14_gram194_right 0 0 8 10 (-163680793849423) false = box17503_14_gram198_left := by decide +kernel

private def box17503_14_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram194_right 0 0 8 10 (-163680793849423) true).map Grid.toRows)
private def box17503_14_gram198_right : Option (Grid 11) := box17503_14_gram198_rightRows.map Grid.ofRows
private theorem box17503_14_gram198_right_eq : splitChild? row17503Orientation.signs box17503_14_gram194_right 0 0 8 10 (-163680793849423) true = box17503_14_gram198_right := by decide +kernel

private def box17503_14_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram198_left.bind (run row17503Orientation.signs 6 0x97a182a5a251a98051a8a081))).map Grid.toRows)
private def box17503_14_gram199_run0 : Option (Grid 11) := box17503_14_gram199_run0Rows.map Grid.ofRows
private theorem box17503_14_gram199_run0_eq : (box17503_14_gram198_left.bind (run row17503Orientation.signs 6 0x97a182a5a251a98051a8a081)) = box17503_14_gram199_run0 := by decide +kernel

private theorem box17503_14_gram199_run : box17503_14_gram198_left.bind (run row17503Orientation.signs 6 0x97a182a5a251a98051a8a081) = box17503_14_gram199_run0 :=
  box17503_14_gram199_run0_eq

private def box17503_14_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram199_run0 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram199_left : Option (Grid 11) := box17503_14_gram199_leftRows.map Grid.ofRows
private theorem box17503_14_gram199_left_eq : splitChild? row17503Orientation.signs box17503_14_gram199_run0 0 0 1 8 (116816701597386) false = box17503_14_gram199_left := by decide +kernel

private def box17503_14_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram199_run0 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram199_right : Option (Grid 11) := box17503_14_gram199_rightRows.map Grid.ofRows
private theorem box17503_14_gram199_right_eq : splitChild? row17503Orientation.signs box17503_14_gram199_run0 0 0 1 8 (116816701597386) true = box17503_14_gram199_right := by decide +kernel

private def box17503_14_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram199_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a1a281a2512180))).map Grid.toRows)
private def box17503_14_gram200_run0 : Option (Grid 11) := box17503_14_gram200_run0Rows.map Grid.ofRows
private theorem box17503_14_gram200_run0_eq : (box17503_14_gram199_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a1a281a2512180)) = box17503_14_gram200_run0 := by decide +kernel

private theorem box17503_14_gram200_run : box17503_14_gram199_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a1a281a2512180) = box17503_14_gram200_run0 :=
  box17503_14_gram200_run0_eq

def box17503_14_gram200 : Tree 11 := .close 8 0x21a77296a28592a182a1a281a2512180
private theorem box17503_14_gram200_checked : box17503_14_gram200.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram199_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram200_run (by decide +kernel)

private def box17503_14_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram199_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a1a2512180215051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_14_gram201_run0 : Option (Grid 11) := box17503_14_gram201_run0Rows.map Grid.ofRows
private theorem box17503_14_gram201_run0_eq : (box17503_14_gram199_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a1a2512180215051a850a8918484a1a0818031)) = box17503_14_gram201_run0 := by decide +kernel

private def box17503_14_gram201_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram201_run0.bind (run row17503Orientation.signs 6 0x21a77296a28592a182a1a251))).map Grid.toRows)
private def box17503_14_gram201_run8 : Option (Grid 11) := box17503_14_gram201_run8Rows.map Grid.ofRows
private theorem box17503_14_gram201_run8_eq : (box17503_14_gram201_run0.bind (run row17503Orientation.signs 6 0x21a77296a28592a182a1a251)) = box17503_14_gram201_run8 := by decide +kernel

private theorem box17503_14_gram201_run : box17503_14_gram199_right.bind (run row17503Orientation.signs 14 0x21a77296a28592a182a1a2512180215051a850a8918484a1a0818031) = box17503_14_gram201_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x21a77296a28592a182a1a2512180215051a850a8918484a1a0818031 box17503_14_gram201_run0_eq (box17503_14_gram201_run8_eq)

def box17503_14_gram201 : Tree 11 := .close 14 0x21a77296a28592a182a1a2512180215051a850a8918484a1a0818031
private theorem box17503_14_gram201_checked : box17503_14_gram201.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram199_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram201_run (by decide +kernel)

def box17503_14_gram199 : Tree 11 := .split 6 0x97a182a5a251a98051a8a081 1 8 (116816701597386) box17503_14_gram200 box17503_14_gram201
private theorem box17503_14_gram199_checked : box17503_14_gram199.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram198_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram199_run box17503_14_gram199_left_eq box17503_14_gram199_right_eq box17503_14_gram200_checked box17503_14_gram201_checked

private def box17503_14_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram198_right.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285728597a182a0a980a28591849084a05275a182a1a371a2519041873184a0215051a850a8718350a287a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram202_run0 : Option (Grid 11) := box17503_14_gram202_run0Rows.map Grid.ofRows
private theorem box17503_14_gram202_run0_eq : (box17503_14_gram198_right.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285728597a182a0a980a28591849084a05275a182a1a371a2519041873184a0215051a850a8718350a287a140a1a381a081)) = box17503_14_gram202_run0 := by decide +kernel

private def box17503_14_gram202_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram202_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285728597a182a0a980a28591849084a05275a182a1a371a2519041873184a02150))).map Grid.toRows)
private def box17503_14_gram202_run8 : Option (Grid 11) := box17503_14_gram202_run8Rows.map Grid.ofRows
private theorem box17503_14_gram202_run8_eq : (box17503_14_gram202_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285728597a182a0a980a28591849084a05275a182a1a371a2519041873184a02150)) = box17503_14_gram202_run8 := by decide +kernel

private def box17503_14_gram202_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram202_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285728597a182a0a980a28591849084a052))).map Grid.toRows)
private def box17503_14_gram202_run16 : Option (Grid 11) := box17503_14_gram202_run16Rows.map Grid.ofRows
private theorem box17503_14_gram202_run16_eq : (box17503_14_gram202_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285728597a182a0a980a28591849084a052)) = box17503_14_gram202_run16 := by decide +kernel

private def box17503_14_gram202_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram202_run16.bind (run row17503Orientation.signs 6 0x312021a932a8927682a5a285))).map Grid.toRows)
private def box17503_14_gram202_run24 : Option (Grid 11) := box17503_14_gram202_run24Rows.map Grid.ofRows
private theorem box17503_14_gram202_run24_eq : (box17503_14_gram202_run16.bind (run row17503Orientation.signs 6 0x312021a932a8927682a5a285)) = box17503_14_gram202_run24 := by decide +kernel

private theorem box17503_14_gram202_run : box17503_14_gram198_right.bind (run row17503Orientation.signs 30 0x312021a932a8927682a5a285728597a182a0a980a28591849084a05275a182a1a371a2519041873184a0215051a850a8718350a287a140a1a381a081) = box17503_14_gram202_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x312021a932a8927682a5a285728597a182a0a980a28591849084a05275a182a1a371a2519041873184a0215051a850a8718350a287a140a1a381a081 box17503_14_gram202_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x312021a932a8927682a5a285728597a182a0a980a28591849084a05275a182a1a371a2519041873184a02150 box17503_14_gram202_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x312021a932a8927682a5a285728597a182a0a980a28591849084a052 box17503_14_gram202_run16_eq (box17503_14_gram202_run24_eq)))

def box17503_14_gram202 : Tree 11 := .close 30 0x312021a932a8927682a5a285728597a182a0a980a28591849084a05275a182a1a371a2519041873184a0215051a850a8718350a287a140a1a381a081
private theorem box17503_14_gram202_checked : box17503_14_gram202.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram198_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram202_run (by decide +kernel)

def box17503_14_gram198 : Tree 11 := .split 0 0x0 8 10 (-163680793849423) box17503_14_gram199 box17503_14_gram202
private theorem box17503_14_gram198_checked : box17503_14_gram198.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram194_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram198_run box17503_14_gram198_left_eq box17503_14_gram198_right_eq box17503_14_gram199_checked box17503_14_gram202_checked

def box17503_14_gram194 : Tree 11 := .split 7 0x518353a8a041904175a840818031 1 10 (65054350993799) box17503_14_gram195 box17503_14_gram198
private theorem box17503_14_gram194_checked : box17503_14_gram194.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram193_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram194_run box17503_14_gram194_left_eq box17503_14_gram194_right_eq box17503_14_gram195_checked box17503_14_gram198_checked

private def box17503_14_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram193_right.bind (run row17503Orientation.signs 4 0x4031438184a18031))).map Grid.toRows)
private def box17503_14_gram203_run0 : Option (Grid 11) := box17503_14_gram203_run0Rows.map Grid.ofRows
private theorem box17503_14_gram203_run0_eq : (box17503_14_gram193_right.bind (run row17503Orientation.signs 4 0x4031438184a18031)) = box17503_14_gram203_run0 := by decide +kernel

private theorem box17503_14_gram203_run : box17503_14_gram193_right.bind (run row17503Orientation.signs 4 0x4031438184a18031) = box17503_14_gram203_run0 :=
  box17503_14_gram203_run0_eq

private def box17503_14_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram203_run0 0 0 1 10 (65054350993799) false).map Grid.toRows)
private def box17503_14_gram203_left : Option (Grid 11) := box17503_14_gram203_leftRows.map Grid.ofRows
private theorem box17503_14_gram203_left_eq : splitChild? row17503Orientation.signs box17503_14_gram203_run0 0 0 1 10 (65054350993799) false = box17503_14_gram203_left := by decide +kernel

private def box17503_14_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram203_run0 0 0 1 10 (65054350993799) true).map Grid.toRows)
private def box17503_14_gram203_right : Option (Grid 11) := box17503_14_gram203_rightRows.map Grid.ofRows
private theorem box17503_14_gram203_right_eq : splitChild? row17503Orientation.signs box17503_14_gram203_run0 0 0 1 10 (65054350993799) true = box17503_14_gram203_right := by decide +kernel

private def box17503_14_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram203_left.bind (run row17503Orientation.signs 8 0x51839083938153a891849084a341a041))).map Grid.toRows)
private def box17503_14_gram204_run0 : Option (Grid 11) := box17503_14_gram204_run0Rows.map Grid.ofRows
private theorem box17503_14_gram204_run0_eq : (box17503_14_gram203_left.bind (run row17503Orientation.signs 8 0x51839083938153a891849084a341a041)) = box17503_14_gram204_run0 := by decide +kernel

private theorem box17503_14_gram204_run : box17503_14_gram203_left.bind (run row17503Orientation.signs 8 0x51839083938153a891849084a341a041) = box17503_14_gram204_run0 :=
  box17503_14_gram204_run0_eq

private def box17503_14_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram204_run0 0 0 8 10 (-163680793849423) false).map Grid.toRows)
private def box17503_14_gram204_left : Option (Grid 11) := box17503_14_gram204_leftRows.map Grid.ofRows
private theorem box17503_14_gram204_left_eq : splitChild? row17503Orientation.signs box17503_14_gram204_run0 0 0 8 10 (-163680793849423) false = box17503_14_gram204_left := by decide +kernel

private def box17503_14_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram204_run0 0 0 8 10 (-163680793849423) true).map Grid.toRows)
private def box17503_14_gram204_right : Option (Grid 11) := box17503_14_gram204_rightRows.map Grid.ofRows
private theorem box17503_14_gram204_right_eq : splitChild? row17503Orientation.signs box17503_14_gram204_run0 0 0 8 10 (-163680793849423) true = box17503_14_gram204_right := by decide +kernel

private def box17503_14_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram204_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a2518231a9802130321021a9927697a190a1a251725121a0a98075a190a1a251a98051a8512050a8918484a1a081))).map Grid.toRows)
private def box17503_14_gram205_run0 : Option (Grid 11) := box17503_14_gram205_run0Rows.map Grid.ofRows
private theorem box17503_14_gram205_run0_eq : (box17503_14_gram204_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a2518231a9802130321021a9927697a190a1a251725121a0a98075a190a1a251a98051a8512050a8918484a1a081)) = box17503_14_gram205_run0 := by decide +kernel

private def box17503_14_gram205_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram205_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a2518231a9802130321021a9927697a190a1a251725121a0a98075a190a1))).map Grid.toRows)
private def box17503_14_gram205_run8 : Option (Grid 11) := box17503_14_gram205_run8Rows.map Grid.ofRows
private theorem box17503_14_gram205_run8_eq : (box17503_14_gram205_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a2518231a9802130321021a9927697a190a1a251725121a0a98075a190a1)) = box17503_14_gram205_run8 := by decide +kernel

private def box17503_14_gram205_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram205_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a2518231a9802130321021a99276))).map Grid.toRows)
private def box17503_14_gram205_run16 : Option (Grid 11) := box17503_14_gram205_run16Rows.map Grid.ofRows
private theorem box17503_14_gram205_run16_eq : (box17503_14_gram205_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a2518231a9802130321021a99276)) = box17503_14_gram205_run16 := by decide +kernel

private def box17503_14_gram205_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram205_run16.bind (run row17503Orientation.signs 3 0x21a77296a285))).map Grid.toRows)
private def box17503_14_gram205_run24 : Option (Grid 11) := box17503_14_gram205_run24Rows.map Grid.ofRows
private theorem box17503_14_gram205_run24_eq : (box17503_14_gram205_run16.bind (run row17503Orientation.signs 3 0x21a77296a285)) = box17503_14_gram205_run24 := by decide +kernel

private theorem box17503_14_gram205_run : box17503_14_gram204_left.bind (run row17503Orientation.signs 27 0x21a77296a28592a1a2518231a9802130321021a9927697a190a1a251725121a0a98075a190a1a251a98051a8512050a8918484a1a081) = box17503_14_gram205_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x21a77296a28592a1a2518231a9802130321021a9927697a190a1a251725121a0a98075a190a1a251a98051a8512050a8918484a1a081 box17503_14_gram205_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x21a77296a28592a1a2518231a9802130321021a9927697a190a1a251725121a0a98075a190a1 box17503_14_gram205_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x21a77296a28592a1a2518231a9802130321021a99276 box17503_14_gram205_run16_eq (box17503_14_gram205_run24_eq)))

def box17503_14_gram205 : Tree 11 := .close 27 0x21a77296a28592a1a2518231a9802130321021a9927697a190a1a251725121a0a98075a190a1a251a98051a8512050a8918484a1a081
private theorem box17503_14_gram205_checked : box17503_14_gram205.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram204_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram205_run (by decide +kernel)

private def box17503_14_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram204_right.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a572a5a28597a182a021a0a98090a1a25121a0a98075a190a1a251a98051a8918484a1a081))).map Grid.toRows)
private def box17503_14_gram206_run0 : Option (Grid 11) := box17503_14_gram206_run0Rows.map Grid.ofRows
private theorem box17503_14_gram206_run0_eq : (box17503_14_gram204_right.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a572a5a28597a182a021a0a98090a1a25121a0a98075a190a1a251a98051a8918484a1a081)) = box17503_14_gram206_run0 := by decide +kernel

private def box17503_14_gram206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram206_run0.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a572a5a28597a182a021a0a98090a1a25121a0a980))).map Grid.toRows)
private def box17503_14_gram206_run8 : Option (Grid 11) := box17503_14_gram206_run8Rows.map Grid.ofRows
private theorem box17503_14_gram206_run8_eq : (box17503_14_gram206_run0.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a572a5a28597a182a021a0a98090a1a25121a0a980)) = box17503_14_gram206_run8 := by decide +kernel

private def box17503_14_gram206_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram206_run8.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a572a5a285))).map Grid.toRows)
private def box17503_14_gram206_run16 : Option (Grid 11) := box17503_14_gram206_run16Rows.map Grid.ofRows
private theorem box17503_14_gram206_run16_eq : (box17503_14_gram206_run8.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a572a5a285)) = box17503_14_gram206_run16 := by decide +kernel

private def box17503_14_gram206_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram206_run16.bind (run row17503Orientation.signs 2 0x80212180))).map Grid.toRows)
private def box17503_14_gram206_run24 : Option (Grid 11) := box17503_14_gram206_run24Rows.map Grid.ofRows
private theorem box17503_14_gram206_run24_eq : (box17503_14_gram206_run16.bind (run row17503Orientation.signs 2 0x80212180)) = box17503_14_gram206_run24 := by decide +kernel

private theorem box17503_14_gram206_run : box17503_14_gram204_right.bind (run row17503Orientation.signs 26 0x8021218021308210321021a9927682a572a5a28597a182a021a0a98090a1a25121a0a98075a190a1a251a98051a8918484a1a081) = box17503_14_gram206_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x8021218021308210321021a9927682a572a5a28597a182a021a0a98090a1a25121a0a98075a190a1a251a98051a8918484a1a081 box17503_14_gram206_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x8021218021308210321021a9927682a572a5a28597a182a021a0a98090a1a25121a0a980 box17503_14_gram206_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x8021218021308210321021a9927682a572a5a285 box17503_14_gram206_run16_eq (box17503_14_gram206_run24_eq)))

def box17503_14_gram206 : Tree 11 := .close 26 0x8021218021308210321021a9927682a572a5a28597a182a021a0a98090a1a25121a0a98075a190a1a251a98051a8918484a1a081
private theorem box17503_14_gram206_checked : box17503_14_gram206.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram204_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram206_run (by decide +kernel)

def box17503_14_gram204 : Tree 11 := .split 8 0x51839083938153a891849084a341a041 8 10 (-163680793849423) box17503_14_gram205 box17503_14_gram206
private theorem box17503_14_gram204_checked : box17503_14_gram204.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram203_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram204_run box17503_14_gram204_left_eq box17503_14_gram204_right_eq box17503_14_gram205_checked box17503_14_gram206_checked

private def box17503_14_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram203_right.bind (run row17503Orientation.signs 5 0xa04190839381918484a1))).map Grid.toRows)
private def box17503_14_gram207_run0 : Option (Grid 11) := box17503_14_gram207_run0Rows.map Grid.ofRows
private theorem box17503_14_gram207_run0_eq : (box17503_14_gram203_right.bind (run row17503Orientation.signs 5 0xa04190839381918484a1)) = box17503_14_gram207_run0 := by decide +kernel

private theorem box17503_14_gram207_run : box17503_14_gram203_right.bind (run row17503Orientation.signs 5 0xa04190839381918484a1) = box17503_14_gram207_run0 :=
  box17503_14_gram207_run0_eq

private def box17503_14_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram207_run0 0 0 8 10 (-163680793849423) false).map Grid.toRows)
private def box17503_14_gram207_left : Option (Grid 11) := box17503_14_gram207_leftRows.map Grid.ofRows
private theorem box17503_14_gram207_left_eq : splitChild? row17503Orientation.signs box17503_14_gram207_run0 0 0 8 10 (-163680793849423) false = box17503_14_gram207_left := by decide +kernel

private def box17503_14_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram207_run0 0 0 8 10 (-163680793849423) true).map Grid.toRows)
private def box17503_14_gram207_right : Option (Grid 11) := box17503_14_gram207_rightRows.map Grid.ofRows
private theorem box17503_14_gram207_right_eq : splitChild? row17503Orientation.signs box17503_14_gram207_run0 0 0 8 10 (-163680793849423) true = box17503_14_gram207_right := by decide +kernel

private def box17503_14_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram207_left.bind (run row17503Orientation.signs 8 0x97a1a98053a89081a34190a1a98091a890a1a981a081))).map Grid.toRows)
private def box17503_14_gram208_run0 : Option (Grid 11) := box17503_14_gram208_run0Rows.map Grid.ofRows
private theorem box17503_14_gram208_run0_eq : (box17503_14_gram207_left.bind (run row17503Orientation.signs 8 0x97a1a98053a89081a34190a1a98091a890a1a981a081)) = box17503_14_gram208_run0 := by decide +kernel

private def box17503_14_gram208_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram208_run0.bind (run row17503Orientation.signs 3 0x97a1a98053a8))).map Grid.toRows)
private def box17503_14_gram208_run8 : Option (Grid 11) := box17503_14_gram208_run8Rows.map Grid.ofRows
private theorem box17503_14_gram208_run8_eq : (box17503_14_gram208_run0.bind (run row17503Orientation.signs 3 0x97a1a98053a8)) = box17503_14_gram208_run8 := by decide +kernel

private theorem box17503_14_gram208_run : box17503_14_gram207_left.bind (run row17503Orientation.signs 11 0x97a1a98053a89081a34190a1a98091a890a1a981a081) = box17503_14_gram208_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x97a1a98053a89081a34190a1a98091a890a1a981a081 box17503_14_gram208_run0_eq (box17503_14_gram208_run8_eq)

private def box17503_14_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram208_run8 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram208_left : Option (Grid 11) := box17503_14_gram208_leftRows.map Grid.ofRows
private theorem box17503_14_gram208_left_eq : splitChild? row17503Orientation.signs box17503_14_gram208_run8 0 0 1 8 (140773561118213) false = box17503_14_gram208_left := by decide +kernel

private def box17503_14_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram208_run8 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram208_right : Option (Grid 11) := box17503_14_gram208_rightRows.map Grid.ofRows
private theorem box17503_14_gram208_right_eq : splitChild? row17503Orientation.signs box17503_14_gram208_run8 0 0 1 8 (140773561118213) true = box17503_14_gram208_right := by decide +kernel

private def box17503_14_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram208_left.bind (run row17503Orientation.signs 8 0x802182a02130a210321021a932a8927682a572a1a25121a0a98051a85183a381a08190818031))).map Grid.toRows)
private def box17503_14_gram209_run0 : Option (Grid 11) := box17503_14_gram209_run0Rows.map Grid.ofRows
private theorem box17503_14_gram209_run0_eq : (box17503_14_gram208_left.bind (run row17503Orientation.signs 8 0x802182a02130a210321021a932a8927682a572a1a25121a0a98051a85183a381a08190818031)) = box17503_14_gram209_run0 := by decide +kernel

private def box17503_14_gram209_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram209_run0.bind (run row17503Orientation.signs 8 0x802182a02130a210321021a932a8927682a572a1a251))).map Grid.toRows)
private def box17503_14_gram209_run8 : Option (Grid 11) := box17503_14_gram209_run8Rows.map Grid.ofRows
private theorem box17503_14_gram209_run8_eq : (box17503_14_gram209_run0.bind (run row17503Orientation.signs 8 0x802182a02130a210321021a932a8927682a572a1a251)) = box17503_14_gram209_run8 := by decide +kernel

private def box17503_14_gram209_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram209_run8.bind (run row17503Orientation.signs 3 0x802182a02130))).map Grid.toRows)
private def box17503_14_gram209_run16 : Option (Grid 11) := box17503_14_gram209_run16Rows.map Grid.ofRows
private theorem box17503_14_gram209_run16_eq : (box17503_14_gram209_run8.bind (run row17503Orientation.signs 3 0x802182a02130)) = box17503_14_gram209_run16 := by decide +kernel

private theorem box17503_14_gram209_run : box17503_14_gram208_left.bind (run row17503Orientation.signs 19 0x802182a02130a210321021a932a8927682a572a1a25121a0a98051a85183a381a08190818031) = box17503_14_gram209_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x802182a02130a210321021a932a8927682a572a1a25121a0a98051a85183a381a08190818031 box17503_14_gram209_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x802182a02130a210321021a932a8927682a572a1a251 box17503_14_gram209_run8_eq (box17503_14_gram209_run16_eq))

def box17503_14_gram209 : Tree 11 := .close 19 0x802182a02130a210321021a932a8927682a572a1a25121a0a98051a85183a381a08190818031
private theorem box17503_14_gram209_checked : box17503_14_gram209.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram208_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram209_run (by decide +kernel)

private def box17503_14_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram208_right.bind (run row17503Orientation.signs 8 0xa17551a25172715275a172a1a271a2517521218051a8729697a192a1a25121a0a980512051a850a89184718387a184a1a08190818031))).map Grid.toRows)
private def box17503_14_gram210_run0 : Option (Grid 11) := box17503_14_gram210_run0Rows.map Grid.ofRows
private theorem box17503_14_gram210_run0_eq : (box17503_14_gram208_right.bind (run row17503Orientation.signs 8 0xa17551a25172715275a172a1a271a2517521218051a8729697a192a1a25121a0a980512051a850a89184718387a184a1a08190818031)) = box17503_14_gram210_run0 := by decide +kernel

private def box17503_14_gram210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram210_run0.bind (run row17503Orientation.signs 8 0xa17551a25172715275a172a1a271a2517521218051a8729697a192a1a25121a0a980512051a8))).map Grid.toRows)
private def box17503_14_gram210_run8 : Option (Grid 11) := box17503_14_gram210_run8Rows.map Grid.ofRows
private theorem box17503_14_gram210_run8_eq : (box17503_14_gram210_run0.bind (run row17503Orientation.signs 8 0xa17551a25172715275a172a1a271a2517521218051a8729697a192a1a25121a0a980512051a8)) = box17503_14_gram210_run8 := by decide +kernel

private def box17503_14_gram210_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram210_run8.bind (run row17503Orientation.signs 8 0xa17551a25172715275a172a1a271a2517521218051a8))).map Grid.toRows)
private def box17503_14_gram210_run16 : Option (Grid 11) := box17503_14_gram210_run16Rows.map Grid.ofRows
private theorem box17503_14_gram210_run16_eq : (box17503_14_gram210_run8.bind (run row17503Orientation.signs 8 0xa17551a25172715275a172a1a271a2517521218051a8)) = box17503_14_gram210_run16 := by decide +kernel

private def box17503_14_gram210_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram210_run16.bind (run row17503Orientation.signs 3 0xa17551a25172))).map Grid.toRows)
private def box17503_14_gram210_run24 : Option (Grid 11) := box17503_14_gram210_run24Rows.map Grid.ofRows
private theorem box17503_14_gram210_run24_eq : (box17503_14_gram210_run16.bind (run row17503Orientation.signs 3 0xa17551a25172)) = box17503_14_gram210_run24 := by decide +kernel

private theorem box17503_14_gram210_run : box17503_14_gram208_right.bind (run row17503Orientation.signs 27 0xa17551a25172715275a172a1a271a2517521218051a8729697a192a1a25121a0a980512051a850a89184718387a184a1a08190818031) = box17503_14_gram210_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa17551a25172715275a172a1a271a2517521218051a8729697a192a1a25121a0a980512051a850a89184718387a184a1a08190818031 box17503_14_gram210_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa17551a25172715275a172a1a271a2517521218051a8729697a192a1a25121a0a980512051a8 box17503_14_gram210_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa17551a25172715275a172a1a271a2517521218051a8 box17503_14_gram210_run16_eq (box17503_14_gram210_run24_eq)))

def box17503_14_gram210 : Tree 11 := .close 27 0xa17551a25172715275a172a1a271a2517521218051a8729697a192a1a25121a0a980512051a850a89184718387a184a1a08190818031
private theorem box17503_14_gram210_checked : box17503_14_gram210.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram208_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram210_run (by decide +kernel)

def box17503_14_gram208 : Tree 11 := .split 11 0x97a1a98053a89081a34190a1a98091a890a1a981a081 1 8 (140773561118213) box17503_14_gram209 box17503_14_gram210
private theorem box17503_14_gram208_checked : box17503_14_gram208.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram207_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram208_run box17503_14_gram208_left_eq box17503_14_gram208_right_eq box17503_14_gram209_checked box17503_14_gram210_checked

private def box17503_14_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram207_right.bind (run row17503Orientation.signs 8 0x80212180821021a921a77296927682a5a28592a172a182a021a082a5a28597a182a0a98082a5a25121a090a1a25121a0a25121a0a251a98051a8512050a8918484a1a081))).map Grid.toRows)
private def box17503_14_gram211_run0 : Option (Grid 11) := box17503_14_gram211_run0Rows.map Grid.ofRows
private theorem box17503_14_gram211_run0_eq : (box17503_14_gram207_right.bind (run row17503Orientation.signs 8 0x80212180821021a921a77296927682a5a28592a172a182a021a082a5a28597a182a0a98082a5a25121a090a1a25121a0a25121a0a251a98051a8512050a8918484a1a081)) = box17503_14_gram211_run0 := by decide +kernel

private def box17503_14_gram211_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram211_run0.bind (run row17503Orientation.signs 8 0x80212180821021a921a77296927682a5a28592a172a182a021a082a5a28597a182a0a98082a5a25121a090a1a25121a0a25121a0))).map Grid.toRows)
private def box17503_14_gram211_run8 : Option (Grid 11) := box17503_14_gram211_run8Rows.map Grid.ofRows
private theorem box17503_14_gram211_run8_eq : (box17503_14_gram211_run0.bind (run row17503Orientation.signs 8 0x80212180821021a921a77296927682a5a28592a172a182a021a082a5a28597a182a0a98082a5a25121a090a1a25121a0a25121a0)) = box17503_14_gram211_run8 := by decide +kernel

private def box17503_14_gram211_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram211_run8.bind (run row17503Orientation.signs 8 0x80212180821021a921a77296927682a5a28592a172a182a021a082a5a28597a182a0a980))).map Grid.toRows)
private def box17503_14_gram211_run16 : Option (Grid 11) := box17503_14_gram211_run16Rows.map Grid.ofRows
private theorem box17503_14_gram211_run16_eq : (box17503_14_gram211_run8.bind (run row17503Orientation.signs 8 0x80212180821021a921a77296927682a5a28592a172a182a021a082a5a28597a182a0a980)) = box17503_14_gram211_run16 := by decide +kernel

private def box17503_14_gram211_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram211_run16.bind (run row17503Orientation.signs 8 0x80212180821021a921a77296927682a5a28592a1))).map Grid.toRows)
private def box17503_14_gram211_run24 : Option (Grid 11) := box17503_14_gram211_run24Rows.map Grid.ofRows
private theorem box17503_14_gram211_run24_eq : (box17503_14_gram211_run16.bind (run row17503Orientation.signs 8 0x80212180821021a921a77296927682a5a28592a1)) = box17503_14_gram211_run24 := by decide +kernel

private def box17503_14_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram211_run24.bind (run row17503Orientation.signs 2 0x80212180))).map Grid.toRows)
private def box17503_14_gram211_run32 : Option (Grid 11) := box17503_14_gram211_run32Rows.map Grid.ofRows
private theorem box17503_14_gram211_run32_eq : (box17503_14_gram211_run24.bind (run row17503Orientation.signs 2 0x80212180)) = box17503_14_gram211_run32 := by decide +kernel

private theorem box17503_14_gram211_run : box17503_14_gram207_right.bind (run row17503Orientation.signs 34 0x80212180821021a921a77296927682a5a28592a172a182a021a082a5a28597a182a0a98082a5a25121a090a1a25121a0a25121a0a251a98051a8512050a8918484a1a081) = box17503_14_gram211_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x80212180821021a921a77296927682a5a28592a172a182a021a082a5a28597a182a0a98082a5a25121a090a1a25121a0a25121a0a251a98051a8512050a8918484a1a081 box17503_14_gram211_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x80212180821021a921a77296927682a5a28592a172a182a021a082a5a28597a182a0a98082a5a25121a090a1a25121a0a25121a0 box17503_14_gram211_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x80212180821021a921a77296927682a5a28592a172a182a021a082a5a28597a182a0a980 box17503_14_gram211_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x80212180821021a921a77296927682a5a28592a1 box17503_14_gram211_run24_eq (box17503_14_gram211_run32_eq))))

def box17503_14_gram211 : Tree 11 := .close 34 0x80212180821021a921a77296927682a5a28592a172a182a021a082a5a28597a182a0a98082a5a25121a090a1a25121a0a25121a0a251a98051a8512050a8918484a1a081
private theorem box17503_14_gram211_checked : box17503_14_gram211.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram207_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram211_run (by decide +kernel)

def box17503_14_gram207 : Tree 11 := .split 5 0xa04190839381918484a1 8 10 (-163680793849423) box17503_14_gram208 box17503_14_gram211
private theorem box17503_14_gram207_checked : box17503_14_gram207.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram203_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram207_run box17503_14_gram207_left_eq box17503_14_gram207_right_eq box17503_14_gram208_checked box17503_14_gram211_checked

def box17503_14_gram203 : Tree 11 := .split 4 0x4031438184a18031 1 10 (65054350993799) box17503_14_gram204 box17503_14_gram207
private theorem box17503_14_gram203_checked : box17503_14_gram203.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram193_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram203_run box17503_14_gram203_left_eq box17503_14_gram203_right_eq box17503_14_gram204_checked box17503_14_gram207_checked

def box17503_14_gram193 : Tree 11 := .split 0 0x0 1 8 (128795131357800) box17503_14_gram194 box17503_14_gram203
private theorem box17503_14_gram193_checked : box17503_14_gram193.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram175_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram193_run box17503_14_gram193_left_eq box17503_14_gram193_right_eq box17503_14_gram194_checked box17503_14_gram203_checked

def box17503_14_gram175 : Tree 11 := .split 0 0x0 8 10 (-176009099206376) box17503_14_gram176 box17503_14_gram193
theorem box17503_14_gram175_checked : box17503_14_gram175.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram174_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram175_run box17503_14_gram175_left_eq box17503_14_gram175_right_eq box17503_14_gram176_checked box17503_14_gram193_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
