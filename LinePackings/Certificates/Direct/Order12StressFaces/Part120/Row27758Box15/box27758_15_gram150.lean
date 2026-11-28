module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box15.Bounds

/-! # Gram checks for row 27758 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27758_15_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram104_right.bind (run row27758Orientation.signs 2 0x43966194))).map Grid.toRows)
private def box27758_15_gram150_run0 : Option (Grid 12) := box27758_15_gram150_run0Rows.map Grid.ofRows
private theorem box27758_15_gram150_run0_eq : (box27758_15_gram104_right.bind (run row27758Orientation.signs 2 0x43966194)) = box27758_15_gram150_run0 := by decide +kernel

private theorem box27758_15_gram150_run : box27758_15_gram104_right.bind (run row27758Orientation.signs 2 0x43966194) = box27758_15_gram150_run0 :=
  box27758_15_gram150_run0_eq

private def box27758_15_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram150_run0 0 0 1 9 (171771638454617) false).map Grid.toRows)
private def box27758_15_gram150_left : Option (Grid 12) := box27758_15_gram150_leftRows.map Grid.ofRows
private theorem box27758_15_gram150_left_eq : splitChild? row27758Orientation.signs box27758_15_gram150_run0 0 0 1 9 (171771638454617) false = box27758_15_gram150_left := by decide +kernel

private def box27758_15_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram150_run0 0 0 1 9 (171771638454617) true).map Grid.toRows)
private def box27758_15_gram150_right : Option (Grid 12) := box27758_15_gram150_rightRows.map Grid.ofRows
private theorem box27758_15_gram150_right_eq : splitChild? row27758Orientation.signs box27758_15_gram150_run0 0 0 1 9 (171771638454617) true = box27758_15_gram150_right := by decide +kernel

private def box27758_15_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram150_left.bind (run row27758Orientation.signs 1 0x4391))).map Grid.toRows)
private def box27758_15_gram151_run0 : Option (Grid 12) := box27758_15_gram151_run0Rows.map Grid.ofRows
private theorem box27758_15_gram151_run0_eq : (box27758_15_gram150_left.bind (run row27758Orientation.signs 1 0x4391)) = box27758_15_gram151_run0 := by decide +kernel

private theorem box27758_15_gram151_run : box27758_15_gram150_left.bind (run row27758Orientation.signs 1 0x4391) = box27758_15_gram151_run0 :=
  box27758_15_gram151_run0_eq

private def box27758_15_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram151_run0 0 0 4 6 (-55747005335961) false).map Grid.toRows)
private def box27758_15_gram151_left : Option (Grid 12) := box27758_15_gram151_leftRows.map Grid.ofRows
private theorem box27758_15_gram151_left_eq : splitChild? row27758Orientation.signs box27758_15_gram151_run0 0 0 4 6 (-55747005335961) false = box27758_15_gram151_left := by decide +kernel

private def box27758_15_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram151_run0 0 0 4 6 (-55747005335961) true).map Grid.toRows)
private def box27758_15_gram151_right : Option (Grid 12) := box27758_15_gram151_rightRows.map Grid.ofRows
private theorem box27758_15_gram151_right_eq : splitChild? row27758Orientation.signs box27758_15_gram151_run0 0 0 4 6 (-55747005335961) true = box27758_15_gram151_right := by decide +kernel

private theorem box27758_15_gram152_run : box27758_15_gram151_left.bind (run row27758Orientation.signs 0 0x0) = box27758_15_gram151_left :=
  run_from_zero row27758Orientation.signs 0 box27758_15_gram151_left

private def box27758_15_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram151_left 0 0 1 9 (152808028857206) false).map Grid.toRows)
private def box27758_15_gram152_left : Option (Grid 12) := box27758_15_gram152_leftRows.map Grid.ofRows
private theorem box27758_15_gram152_left_eq : splitChild? row27758Orientation.signs box27758_15_gram151_left 0 0 1 9 (152808028857206) false = box27758_15_gram152_left := by decide +kernel

private def box27758_15_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram151_left 0 0 1 9 (152808028857206) true).map Grid.toRows)
private def box27758_15_gram152_right : Option (Grid 12) := box27758_15_gram152_rightRows.map Grid.ofRows
private theorem box27758_15_gram152_right_eq : splitChild? row27758Orientation.signs box27758_15_gram151_left 0 0 1 9 (152808028857206) true = box27758_15_gram152_right := by decide +kernel

private def box27758_15_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram152_left.bind (run row27758Orientation.signs 10 0x6184659384938641534163946194819343919541))).map Grid.toRows)
private def box27758_15_gram153_run0 : Option (Grid 12) := box27758_15_gram153_run0Rows.map Grid.ofRows
private theorem box27758_15_gram153_run0_eq : (box27758_15_gram152_left.bind (run row27758Orientation.signs 10 0x6184659384938641534163946194819343919541)) = box27758_15_gram153_run0 := by decide +kernel

private theorem box27758_15_gram153_run : box27758_15_gram152_left.bind (run row27758Orientation.signs 10 0x6184659384938641534163946194819343919541) = box27758_15_gram153_run0 :=
  box27758_15_gram153_run0_eq

private def box27758_15_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram153_run0 0 0 4 6 (-66743566215495) false).map Grid.toRows)
private def box27758_15_gram153_left : Option (Grid 12) := box27758_15_gram153_leftRows.map Grid.ofRows
private theorem box27758_15_gram153_left_eq : splitChild? row27758Orientation.signs box27758_15_gram153_run0 0 0 4 6 (-66743566215495) false = box27758_15_gram153_left := by decide +kernel

private def box27758_15_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram153_run0 0 0 4 6 (-66743566215495) true).map Grid.toRows)
private def box27758_15_gram153_right : Option (Grid 12) := box27758_15_gram153_rightRows.map Grid.ofRows
private theorem box27758_15_gram153_right_eq : splitChild? row27758Orientation.signs box27758_15_gram153_run0 0 0 4 6 (-66743566215495) true = box27758_15_gram153_right := by decide +kernel

private def box27758_15_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram153_left.bind (run row27758Orientation.signs 17 0xa840a461a061a1656541609461846593849380438641534160314031439663946194))).map Grid.toRows)
private def box27758_15_gram154_run0 : Option (Grid 12) := box27758_15_gram154_run0Rows.map Grid.ofRows
private theorem box27758_15_gram154_run0_eq : (box27758_15_gram153_left.bind (run row27758Orientation.signs 17 0xa840a461a061a1656541609461846593849380438641534160314031439663946194)) = box27758_15_gram154_run0 := by decide +kernel

private theorem box27758_15_gram154_run : box27758_15_gram153_left.bind (run row27758Orientation.signs 17 0xa840a461a061a1656541609461846593849380438641534160314031439663946194) = box27758_15_gram154_run0 :=
  box27758_15_gram154_run0_eq

private def box27758_15_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram154_run0 0 0 1 9 (143326224058501) false).map Grid.toRows)
private def box27758_15_gram154_left : Option (Grid 12) := box27758_15_gram154_leftRows.map Grid.ofRows
private theorem box27758_15_gram154_left_eq : splitChild? row27758Orientation.signs box27758_15_gram154_run0 0 0 1 9 (143326224058501) false = box27758_15_gram154_left := by decide +kernel

private def box27758_15_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram154_run0 0 0 1 9 (143326224058501) true).map Grid.toRows)
private def box27758_15_gram154_right : Option (Grid 12) := box27758_15_gram154_rightRows.map Grid.ofRows
private theorem box27758_15_gram154_right_eq : splitChild? row27758Orientation.signs box27758_15_gram154_run0 0 0 1 9 (143326224058501) true = box27758_15_gram154_right := by decide +kernel

private def box27758_15_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram154_left.bind (run row27758Orientation.signs 25 0x50a660a5a0856094a084859380914081a061a45185416541534180314031a186a16586946194849381934391509195419031))).map Grid.toRows)
private def box27758_15_gram155_run0 : Option (Grid 12) := box27758_15_gram155_run0Rows.map Grid.ofRows
private theorem box27758_15_gram155_run0_eq : (box27758_15_gram154_left.bind (run row27758Orientation.signs 25 0x50a660a5a0856094a084859380914081a061a45185416541534180314031a186a16586946194849381934391509195419031)) = box27758_15_gram155_run0 := by decide +kernel

private theorem box27758_15_gram155_run : box27758_15_gram154_left.bind (run row27758Orientation.signs 25 0x50a660a5a0856094a084859380914081a061a45185416541534180314031a186a16586946194849381934391509195419031) = box27758_15_gram155_run0 :=
  box27758_15_gram155_run0_eq

def box27758_15_gram155 : Tree 12 := .close 25 0x50a660a5a0856094a084859380914081a061a45185416541534180314031a186a16586946194849381934391509195419031
private theorem box27758_15_gram155_checked : box27758_15_gram155.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram154_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram155_run (by decide +kernel)

private def box27758_15_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram154_right.bind (run row27758Orientation.signs 23 0x60a5a085a861a061a051864185416541a186a1658694619460946184659384938193654380434391509195419031))).map Grid.toRows)
private def box27758_15_gram156_run0 : Option (Grid 12) := box27758_15_gram156_run0Rows.map Grid.ofRows
private theorem box27758_15_gram156_run0_eq : (box27758_15_gram154_right.bind (run row27758Orientation.signs 23 0x60a5a085a861a061a051864185416541a186a1658694619460946184659384938193654380434391509195419031)) = box27758_15_gram156_run0 := by decide +kernel

private theorem box27758_15_gram156_run : box27758_15_gram154_right.bind (run row27758Orientation.signs 23 0x60a5a085a861a061a051864185416541a186a1658694619460946184659384938193654380434391509195419031) = box27758_15_gram156_run0 :=
  box27758_15_gram156_run0_eq

def box27758_15_gram156 : Tree 12 := .close 23 0x60a5a085a861a061a051864185416541a186a1658694619460946184659384938193654380434391509195419031
private theorem box27758_15_gram156_checked : box27758_15_gram156.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram154_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram156_run (by decide +kernel)

def box27758_15_gram154 : Tree 12 := .split 17 0xa840a461a061a1656541609461846593849380438641534160314031439663946194 1 9 (143326224058501) box27758_15_gram155 box27758_15_gram156
private theorem box27758_15_gram154_checked : box27758_15_gram154.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram153_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram154_run box27758_15_gram154_left_eq box27758_15_gram154_right_eq box27758_15_gram155_checked box27758_15_gram156_checked

private def box27758_15_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram153_right.bind (run row27758Orientation.signs 17 0x85a68694859365938493a8718741654153414396a165639471946194618497646541))).map Grid.toRows)
private def box27758_15_gram157_run0 : Option (Grid 12) := box27758_15_gram157_run0Rows.map Grid.ofRows
private theorem box27758_15_gram157_run0_eq : (box27758_15_gram153_right.bind (run row27758Orientation.signs 17 0x85a68694859365938493a8718741654153414396a165639471946194618497646541)) = box27758_15_gram157_run0 := by decide +kernel

private theorem box27758_15_gram157_run : box27758_15_gram153_right.bind (run row27758Orientation.signs 17 0x85a68694859365938493a8718741654153414396a165639471946194618497646541) = box27758_15_gram157_run0 :=
  box27758_15_gram157_run0_eq

def box27758_15_gram157 : Tree 12 := .close 17 0x85a68694859365938493a8718741654153414396a165639471946194618497646541
private theorem box27758_15_gram157_checked : box27758_15_gram157.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram153_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram157_run (by decide +kernel)

def box27758_15_gram153 : Tree 12 := .split 10 0x6184659384938641534163946194819343919541 4 6 (-66743566215495) box27758_15_gram154 box27758_15_gram157
private theorem box27758_15_gram153_checked : box27758_15_gram153.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram152_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram153_run box27758_15_gram153_left_eq box27758_15_gram153_right_eq box27758_15_gram154_checked box27758_15_gram157_checked

private def box27758_15_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram152_right.bind (run row27758Orientation.signs 28 0xa281a261826121608640a1656094618460846593849340818641654153418031439682966394619461848493819386434391809195419031))).map Grid.toRows)
private def box27758_15_gram158_run0 : Option (Grid 12) := box27758_15_gram158_run0Rows.map Grid.ofRows
private theorem box27758_15_gram158_run0_eq : (box27758_15_gram152_right.bind (run row27758Orientation.signs 28 0xa281a261826121608640a1656094618460846593849340818641654153418031439682966394619461848493819386434391809195419031)) = box27758_15_gram158_run0 := by decide +kernel

private theorem box27758_15_gram158_run : box27758_15_gram152_right.bind (run row27758Orientation.signs 28 0xa281a261826121608640a1656094618460846593849340818641654153418031439682966394619461848493819386434391809195419031) = box27758_15_gram158_run0 :=
  box27758_15_gram158_run0_eq

def box27758_15_gram158 : Tree 12 := .close 28 0xa281a261826121608640a1656094618460846593849340818641654153418031439682966394619461848493819386434391809195419031
private theorem box27758_15_gram158_checked : box27758_15_gram158.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram152_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram158_run (by decide +kernel)

def box27758_15_gram152 : Tree 12 := .split 0 0x0 1 9 (152808028857206) box27758_15_gram153 box27758_15_gram158
private theorem box27758_15_gram152_checked : box27758_15_gram152.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram151_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram152_run box27758_15_gram152_left_eq box27758_15_gram152_right_eq box27758_15_gram153_checked box27758_15_gram158_checked

private def box27758_15_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram151_right.bind (run row27758Orientation.signs 2 0x94314396))).map Grid.toRows)
private def box27758_15_gram159_run0 : Option (Grid 12) := box27758_15_gram159_run0Rows.map Grid.ofRows
private theorem box27758_15_gram159_run0_eq : (box27758_15_gram151_right.bind (run row27758Orientation.signs 2 0x94314396)) = box27758_15_gram159_run0 := by decide +kernel

private theorem box27758_15_gram159_run : box27758_15_gram151_right.bind (run row27758Orientation.signs 2 0x94314396) = box27758_15_gram159_run0 :=
  box27758_15_gram159_run0_eq

def box27758_15_gram159 : Tree 12 := .close 2 0x94314396
private theorem box27758_15_gram159_checked : box27758_15_gram159.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram151_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram159_run (by decide +kernel)

def box27758_15_gram151 : Tree 12 := .split 1 0x4391 4 6 (-55747005335961) box27758_15_gram152 box27758_15_gram159
private theorem box27758_15_gram151_checked : box27758_15_gram151.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram150_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram151_run box27758_15_gram151_left_eq box27758_15_gram151_right_eq box27758_15_gram152_checked box27758_15_gram159_checked

private def box27758_15_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram150_right.bind (run row27758Orientation.signs 6 0x109661848493819391434391))).map Grid.toRows)
private def box27758_15_gram160_run0 : Option (Grid 12) := box27758_15_gram160_run0Rows.map Grid.ofRows
private theorem box27758_15_gram160_run0_eq : (box27758_15_gram150_right.bind (run row27758Orientation.signs 6 0x109661848493819391434391)) = box27758_15_gram160_run0 := by decide +kernel

private theorem box27758_15_gram160_run : box27758_15_gram150_right.bind (run row27758Orientation.signs 6 0x109661848493819391434391) = box27758_15_gram160_run0 :=
  box27758_15_gram160_run0_eq

def box27758_15_gram160 : Tree 12 := .close 6 0x109661848493819391434391
private theorem box27758_15_gram160_checked : box27758_15_gram160.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram150_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram160_run (by decide +kernel)

def box27758_15_gram150 : Tree 12 := .split 2 0x43966194 1 9 (171771638454617) box27758_15_gram151 box27758_15_gram160
theorem box27758_15_gram150_checked : box27758_15_gram150.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram104_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram150_run box27758_15_gram150_left_eq box27758_15_gram150_right_eq box27758_15_gram151_checked box27758_15_gram160_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
