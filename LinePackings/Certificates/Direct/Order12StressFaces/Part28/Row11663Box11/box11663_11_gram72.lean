module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box11.Bounds

/-! # Gram checks for row 11663 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram71_left.bind (run row11663Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box11663_11_gram72_run0 : Option (Grid 12) := box11663_11_gram72_run0Rows.map Grid.ofRows
private theorem box11663_11_gram72_run0_eq : (box11663_11_gram71_left.bind (run row11663Orientation.signs 1 0x90b6)) = box11663_11_gram72_run0 := by decide +kernel

private theorem box11663_11_gram72_run : box11663_11_gram71_left.bind (run row11663Orientation.signs 1 0x90b6) = box11663_11_gram72_run0 :=
  box11663_11_gram72_run0_eq

private def box11663_11_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram72_run0 0 0 3 11 (94017899261326) false).map Grid.toRows)
private def box11663_11_gram72_left : Option (Grid 12) := box11663_11_gram72_leftRows.map Grid.ofRows
private theorem box11663_11_gram72_left_eq : splitChild? row11663Orientation.signs box11663_11_gram72_run0 0 0 3 11 (94017899261326) false = box11663_11_gram72_left := by decide +kernel

private def box11663_11_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram72_run0 0 0 3 11 (94017899261326) true).map Grid.toRows)
private def box11663_11_gram72_right : Option (Grid 12) := box11663_11_gram72_rightRows.map Grid.ofRows
private theorem box11663_11_gram72_right_eq : splitChild? row11663Orientation.signs box11663_11_gram72_run0 0 0 3 11 (94017899261326) true = box11663_11_gram72_right := by decide +kernel

private def box11663_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram72_left.bind (run row11663Orientation.signs 2 0x61b3b130))).map Grid.toRows)
private def box11663_11_gram73_run0 : Option (Grid 12) := box11663_11_gram73_run0Rows.map Grid.ofRows
private theorem box11663_11_gram73_run0_eq : (box11663_11_gram72_left.bind (run row11663Orientation.signs 2 0x61b3b130)) = box11663_11_gram73_run0 := by decide +kernel

private theorem box11663_11_gram73_run : box11663_11_gram72_left.bind (run row11663Orientation.signs 2 0x61b3b130) = box11663_11_gram73_run0 :=
  box11663_11_gram73_run0_eq

private def box11663_11_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram73_run0 0 0 8 11 (-92663385251509) false).map Grid.toRows)
private def box11663_11_gram73_left : Option (Grid 12) := box11663_11_gram73_leftRows.map Grid.ofRows
private theorem box11663_11_gram73_left_eq : splitChild? row11663Orientation.signs box11663_11_gram73_run0 0 0 8 11 (-92663385251509) false = box11663_11_gram73_left := by decide +kernel

private def box11663_11_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram73_run0 0 0 8 11 (-92663385251509) true).map Grid.toRows)
private def box11663_11_gram73_right : Option (Grid 12) := box11663_11_gram73_rightRows.map Grid.ofRows
private theorem box11663_11_gram73_right_eq : splitChild? row11663Orientation.signs box11663_11_gram73_run0 0 0 8 11 (-92663385251509) true = box11663_11_gram73_right := by decide +kernel

private def box11663_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram73_left.bind (run row11663Orientation.signs 21 0x80944093938143819081408184319031803181b991b891b6b19861989183938084b993b890b881b380b3))).map Grid.toRows)
private def box11663_11_gram74_run0 : Option (Grid 12) := box11663_11_gram74_run0Rows.map Grid.ofRows
private theorem box11663_11_gram74_run0_eq : (box11663_11_gram73_left.bind (run row11663Orientation.signs 21 0x80944093938143819081408184319031803181b991b891b6b19861989183938084b993b890b881b380b3)) = box11663_11_gram74_run0 := by decide +kernel

private theorem box11663_11_gram74_run : box11663_11_gram73_left.bind (run row11663Orientation.signs 21 0x80944093938143819081408184319031803181b991b891b6b19861989183938084b993b890b881b380b3) = box11663_11_gram74_run0 :=
  box11663_11_gram74_run0_eq

def box11663_11_gram74 : Tree 12 := .close 21 0x80944093938143819081408184319031803181b991b891b6b19861989183938084b993b890b881b380b3
private theorem box11663_11_gram74_checked : box11663_11_gram74.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram73_left = true :=
  Tree.checkToFrom_close_eq box11663_11_gram74_run (by decide +kernel)

private def box11663_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram73_right.bind (run row11663Orientation.signs 3 0x938096b890b8))).map Grid.toRows)
private def box11663_11_gram75_run0 : Option (Grid 12) := box11663_11_gram75_run0Rows.map Grid.ofRows
private theorem box11663_11_gram75_run0_eq : (box11663_11_gram73_right.bind (run row11663Orientation.signs 3 0x938096b890b8)) = box11663_11_gram75_run0 := by decide +kernel

private theorem box11663_11_gram75_run : box11663_11_gram73_right.bind (run row11663Orientation.signs 3 0x938096b890b8) = box11663_11_gram75_run0 :=
  box11663_11_gram75_run0_eq

private def box11663_11_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram75_run0 0 0 0 11 (84643050026030) false).map Grid.toRows)
private def box11663_11_gram75_left : Option (Grid 12) := box11663_11_gram75_leftRows.map Grid.ofRows
private theorem box11663_11_gram75_left_eq : splitChild? row11663Orientation.signs box11663_11_gram75_run0 0 0 0 11 (84643050026030) false = box11663_11_gram75_left := by decide +kernel

private def box11663_11_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram75_run0 0 0 0 11 (84643050026030) true).map Grid.toRows)
private def box11663_11_gram75_right : Option (Grid 12) := box11663_11_gram75_rightRows.map Grid.ofRows
private theorem box11663_11_gram75_right_eq : splitChild? row11663Orientation.signs box11663_11_gram75_run0 0 0 0 11 (84643050026030) true = box11663_11_gram75_right := by decide +kernel

private def box11663_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram75_left.bind (run row11663Orientation.signs 10 0xb86181b961b991b891b6619891b381b361b3b130))).map Grid.toRows)
private def box11663_11_gram76_run0 : Option (Grid 12) := box11663_11_gram76_run0Rows.map Grid.ofRows
private theorem box11663_11_gram76_run0_eq : (box11663_11_gram75_left.bind (run row11663Orientation.signs 10 0xb86181b961b991b891b6619891b381b361b3b130)) = box11663_11_gram76_run0 := by decide +kernel

private theorem box11663_11_gram76_run : box11663_11_gram75_left.bind (run row11663Orientation.signs 10 0xb86181b961b991b891b6619891b381b361b3b130) = box11663_11_gram76_run0 :=
  box11663_11_gram76_run0_eq

def box11663_11_gram76 : Tree 12 := .close 10 0xb86181b961b991b891b6619891b381b361b3b130
private theorem box11663_11_gram76_checked : box11663_11_gram76.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram75_left = true :=
  Tree.checkToFrom_close_eq box11663_11_gram76_run (by decide +kernel)

private def box11663_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram75_right.bind (run row11663Orientation.signs 21 0xb28682b032b0b28682b06198b28682b0b28682b091b6b28682b0b26060b8619881b3b263603291b0b130))).map Grid.toRows)
private def box11663_11_gram77_run0 : Option (Grid 12) := box11663_11_gram77_run0Rows.map Grid.ofRows
private theorem box11663_11_gram77_run0_eq : (box11663_11_gram75_right.bind (run row11663Orientation.signs 21 0xb28682b032b0b28682b06198b28682b0b28682b091b6b28682b0b26060b8619881b3b263603291b0b130)) = box11663_11_gram77_run0 := by decide +kernel

private theorem box11663_11_gram77_run : box11663_11_gram75_right.bind (run row11663Orientation.signs 21 0xb28682b032b0b28682b06198b28682b0b28682b091b6b28682b0b26060b8619881b3b263603291b0b130) = box11663_11_gram77_run0 :=
  box11663_11_gram77_run0_eq

private def box11663_11_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram77_run0 0 0 3 11 (82597577785288) false).map Grid.toRows)
private def box11663_11_gram77_left : Option (Grid 12) := box11663_11_gram77_leftRows.map Grid.ofRows
private theorem box11663_11_gram77_left_eq : splitChild? row11663Orientation.signs box11663_11_gram77_run0 0 0 3 11 (82597577785288) false = box11663_11_gram77_left := by decide +kernel

private def box11663_11_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram77_run0 0 0 3 11 (82597577785288) true).map Grid.toRows)
private def box11663_11_gram77_right : Option (Grid 12) := box11663_11_gram77_rightRows.map Grid.ofRows
private theorem box11663_11_gram77_right_eq : splitChild? row11663Orientation.signs box11663_11_gram77_run0 0 0 3 11 (82597577785288) true = box11663_11_gram77_right := by decide +kernel

private def box11663_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram77_left.bind (run row11663Orientation.signs 11 0x6321213061b991b8619891b681b3613232b0b1302130))).map Grid.toRows)
private def box11663_11_gram78_run0 : Option (Grid 12) := box11663_11_gram78_run0Rows.map Grid.ofRows
private theorem box11663_11_gram78_run0_eq : (box11663_11_gram77_left.bind (run row11663Orientation.signs 11 0x6321213061b991b8619891b681b3613232b0b1302130)) = box11663_11_gram78_run0 := by decide +kernel

private theorem box11663_11_gram78_run : box11663_11_gram77_left.bind (run row11663Orientation.signs 11 0x6321213061b991b8619891b681b3613232b0b1302130) = box11663_11_gram78_run0 :=
  box11663_11_gram78_run0_eq

def box11663_11_gram78 : Tree 12 := .close 11 0x6321213061b991b8619891b681b3613232b0b1302130
private theorem box11663_11_gram78_checked : box11663_11_gram78.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram77_left = true :=
  Tree.checkToFrom_close_eq box11663_11_gram78_run (by decide +kernel)

private def box11663_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram77_right.bind (run row11663Orientation.signs 12 0x761061b991b8619891b676b381b370b361326032b1302130))).map Grid.toRows)
private def box11663_11_gram79_run0 : Option (Grid 12) := box11663_11_gram79_run0Rows.map Grid.ofRows
private theorem box11663_11_gram79_run0_eq : (box11663_11_gram77_right.bind (run row11663Orientation.signs 12 0x761061b991b8619891b676b381b370b361326032b1302130)) = box11663_11_gram79_run0 := by decide +kernel

private theorem box11663_11_gram79_run : box11663_11_gram77_right.bind (run row11663Orientation.signs 12 0x761061b991b8619891b676b381b370b361326032b1302130) = box11663_11_gram79_run0 :=
  box11663_11_gram79_run0_eq

def box11663_11_gram79 : Tree 12 := .close 12 0x761061b991b8619891b676b381b370b361326032b1302130
private theorem box11663_11_gram79_checked : box11663_11_gram79.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram77_right = true :=
  Tree.checkToFrom_close_eq box11663_11_gram79_run (by decide +kernel)

def box11663_11_gram77 : Tree 12 := .split 21 0xb28682b032b0b28682b06198b28682b0b28682b091b6b28682b0b26060b8619881b3b263603291b0b130 3 11 (82597577785288) box11663_11_gram78 box11663_11_gram79
private theorem box11663_11_gram77_checked : box11663_11_gram77.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram75_right = true :=
  Tree.checkToFrom_split_eq box11663_11_gram77_run box11663_11_gram77_left_eq box11663_11_gram77_right_eq box11663_11_gram78_checked box11663_11_gram79_checked

def box11663_11_gram75 : Tree 12 := .split 3 0x938096b890b8 0 11 (84643050026030) box11663_11_gram76 box11663_11_gram77
private theorem box11663_11_gram75_checked : box11663_11_gram75.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram73_right = true :=
  Tree.checkToFrom_split_eq box11663_11_gram75_run box11663_11_gram75_left_eq box11663_11_gram75_right_eq box11663_11_gram76_checked box11663_11_gram77_checked

def box11663_11_gram73 : Tree 12 := .split 2 0x61b3b130 8 11 (-92663385251509) box11663_11_gram74 box11663_11_gram75
private theorem box11663_11_gram73_checked : box11663_11_gram73.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram72_left = true :=
  Tree.checkToFrom_split_eq box11663_11_gram73_run box11663_11_gram73_left_eq box11663_11_gram73_right_eq box11663_11_gram74_checked box11663_11_gram75_checked

private def box11663_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram72_right.bind (run row11663Orientation.signs 14 0x91b693b8619891b681b3b13096b8619891b381b361b3b083b830b130))).map Grid.toRows)
private def box11663_11_gram80_run0 : Option (Grid 12) := box11663_11_gram80_run0Rows.map Grid.ofRows
private theorem box11663_11_gram80_run0_eq : (box11663_11_gram72_right.bind (run row11663Orientation.signs 14 0x91b693b8619891b681b3b13096b8619891b381b361b3b083b830b130)) = box11663_11_gram80_run0 := by decide +kernel

private theorem box11663_11_gram80_run : box11663_11_gram72_right.bind (run row11663Orientation.signs 14 0x91b693b8619891b681b3b13096b8619891b381b361b3b083b830b130) = box11663_11_gram80_run0 :=
  box11663_11_gram80_run0_eq

private def box11663_11_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram80_run0 0 0 8 11 (-88620704958912) false).map Grid.toRows)
private def box11663_11_gram80_left : Option (Grid 12) := box11663_11_gram80_leftRows.map Grid.ofRows
private theorem box11663_11_gram80_left_eq : splitChild? row11663Orientation.signs box11663_11_gram80_run0 0 0 8 11 (-88620704958912) false = box11663_11_gram80_left := by decide +kernel

private def box11663_11_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram80_run0 0 0 8 11 (-88620704958912) true).map Grid.toRows)
private def box11663_11_gram80_right : Option (Grid 12) := box11663_11_gram80_rightRows.map Grid.ofRows
private theorem box11663_11_gram80_right_eq : splitChild? row11663Orientation.signs box11663_11_gram80_run0 0 0 8 11 (-88620704958912) true = box11663_11_gram80_right := by decide +kernel

private def box11663_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram80_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_11_gram81_run0 : Option (Grid 12) := box11663_11_gram81_run0Rows.map Grid.ofRows
private theorem box11663_11_gram81_run0_eq : (box11663_11_gram80_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_11_gram81_run0 := by decide +kernel

private theorem box11663_11_gram81_run : box11663_11_gram80_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_11_gram81_run0 :=
  box11663_11_gram81_run0_eq

def box11663_11_gram81 : Tree 12 := .close 1 0xb083
private theorem box11663_11_gram81_checked : box11663_11_gram81.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram80_left = true :=
  Tree.checkToFrom_close_eq box11663_11_gram81_run (by decide +kernel)

private def box11663_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram80_right.bind (run row11663Orientation.signs 24 0xb08380b9904140314310409343619031403164b9b480938061988491439190314031938096b893b891b890b880b34391))).map Grid.toRows)
private def box11663_11_gram82_run0 : Option (Grid 12) := box11663_11_gram82_run0Rows.map Grid.ofRows
private theorem box11663_11_gram82_run0_eq : (box11663_11_gram80_right.bind (run row11663Orientation.signs 24 0xb08380b9904140314310409343619031403164b9b480938061988491439190314031938096b893b891b890b880b34391)) = box11663_11_gram82_run0 := by decide +kernel

private theorem box11663_11_gram82_run : box11663_11_gram80_right.bind (run row11663Orientation.signs 24 0xb08380b9904140314310409343619031403164b9b480938061988491439190314031938096b893b891b890b880b34391) = box11663_11_gram82_run0 :=
  box11663_11_gram82_run0_eq

def box11663_11_gram82 : Tree 12 := .close 24 0xb08380b9904140314310409343619031403164b9b480938061988491439190314031938096b893b891b890b880b34391
private theorem box11663_11_gram82_checked : box11663_11_gram82.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram80_right = true :=
  Tree.checkToFrom_close_eq box11663_11_gram82_run (by decide +kernel)

def box11663_11_gram80 : Tree 12 := .split 14 0x91b693b8619891b681b3b13096b8619891b381b361b3b083b830b130 8 11 (-88620704958912) box11663_11_gram81 box11663_11_gram82
private theorem box11663_11_gram80_checked : box11663_11_gram80.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram72_right = true :=
  Tree.checkToFrom_split_eq box11663_11_gram80_run box11663_11_gram80_left_eq box11663_11_gram80_right_eq box11663_11_gram81_checked box11663_11_gram82_checked

def box11663_11_gram72 : Tree 12 := .split 1 0x90b6 3 11 (94017899261326) box11663_11_gram73 box11663_11_gram80
theorem box11663_11_gram72_checked : box11663_11_gram72.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram71_left = true :=
  Tree.checkToFrom_split_eq box11663_11_gram72_run box11663_11_gram72_left_eq box11663_11_gram72_right_eq box11663_11_gram73_checked box11663_11_gram80_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
