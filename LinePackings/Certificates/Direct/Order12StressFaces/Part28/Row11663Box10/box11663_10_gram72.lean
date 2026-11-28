module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box10.Bounds

/-! # Gram checks for row 11663 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram71_left.bind (run row11663Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box11663_10_gram72_run0 : Option (Grid 12) := box11663_10_gram72_run0Rows.map Grid.ofRows
private theorem box11663_10_gram72_run0_eq : (box11663_10_gram71_left.bind (run row11663Orientation.signs 1 0x90b6)) = box11663_10_gram72_run0 := by decide +kernel

private theorem box11663_10_gram72_run : box11663_10_gram71_left.bind (run row11663Orientation.signs 1 0x90b6) = box11663_10_gram72_run0 :=
  box11663_10_gram72_run0_eq

private def box11663_10_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram72_run0 0 0 3 11 (93197953583196) false).map Grid.toRows)
private def box11663_10_gram72_left : Option (Grid 12) := box11663_10_gram72_leftRows.map Grid.ofRows
private theorem box11663_10_gram72_left_eq : splitChild? row11663Orientation.signs box11663_10_gram72_run0 0 0 3 11 (93197953583196) false = box11663_10_gram72_left := by decide +kernel

private def box11663_10_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram72_run0 0 0 3 11 (93197953583196) true).map Grid.toRows)
private def box11663_10_gram72_right : Option (Grid 12) := box11663_10_gram72_rightRows.map Grid.ofRows
private theorem box11663_10_gram72_right_eq : splitChild? row11663Orientation.signs box11663_10_gram72_run0 0 0 3 11 (93197953583196) true = box11663_10_gram72_right := by decide +kernel

private def box11663_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram72_left.bind (run row11663Orientation.signs 6 0x807387b376b381b370b3b130))).map Grid.toRows)
private def box11663_10_gram73_run0 : Option (Grid 12) := box11663_10_gram73_run0Rows.map Grid.ofRows
private theorem box11663_10_gram73_run0_eq : (box11663_10_gram72_left.bind (run row11663Orientation.signs 6 0x807387b376b381b370b3b130)) = box11663_10_gram73_run0 := by decide +kernel

private theorem box11663_10_gram73_run : box11663_10_gram72_left.bind (run row11663Orientation.signs 6 0x807387b376b381b370b3b130) = box11663_10_gram73_run0 :=
  box11663_10_gram73_run0_eq

private def box11663_10_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram73_run0 0 0 8 11 (-92325316922573) false).map Grid.toRows)
private def box11663_10_gram73_left : Option (Grid 12) := box11663_10_gram73_leftRows.map Grid.ofRows
private theorem box11663_10_gram73_left_eq : splitChild? row11663Orientation.signs box11663_10_gram73_run0 0 0 8 11 (-92325316922573) false = box11663_10_gram73_left := by decide +kernel

private def box11663_10_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram73_run0 0 0 8 11 (-92325316922573) true).map Grid.toRows)
private def box11663_10_gram73_right : Option (Grid 12) := box11663_10_gram73_rightRows.map Grid.ofRows
private theorem box11663_10_gram73_right_eq : splitChild? row11663Orientation.signs box11663_10_gram73_run0 0 0 8 11 (-92325316922573) true = box11663_10_gram73_right := by decide +kernel

private def box11663_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram73_left.bind (run row11663Orientation.signs 20 0x8094409343819081408184319031803181b991b891b66170b19861989183938096b893b890b881b3))).map Grid.toRows)
private def box11663_10_gram74_run0 : Option (Grid 12) := box11663_10_gram74_run0Rows.map Grid.ofRows
private theorem box11663_10_gram74_run0_eq : (box11663_10_gram73_left.bind (run row11663Orientation.signs 20 0x8094409343819081408184319031803181b991b891b66170b19861989183938096b893b890b881b3)) = box11663_10_gram74_run0 := by decide +kernel

private theorem box11663_10_gram74_run : box11663_10_gram73_left.bind (run row11663Orientation.signs 20 0x8094409343819081408184319031803181b991b891b66170b19861989183938096b893b890b881b3) = box11663_10_gram74_run0 :=
  box11663_10_gram74_run0_eq

def box11663_10_gram74 : Tree 12 := .close 20 0x8094409343819081408184319031803181b991b891b66170b19861989183938096b893b890b881b3
private theorem box11663_10_gram74_checked : box11663_10_gram74.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram73_left = true :=
  Tree.checkToFrom_close_eq box11663_10_gram74_run (by decide +kernel)

private def box11663_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram73_right.bind (run row11663Orientation.signs 6 0x61989183938096b863b890b8))).map Grid.toRows)
private def box11663_10_gram75_run0 : Option (Grid 12) := box11663_10_gram75_run0Rows.map Grid.ofRows
private theorem box11663_10_gram75_run0_eq : (box11663_10_gram73_right.bind (run row11663Orientation.signs 6 0x61989183938096b863b890b8)) = box11663_10_gram75_run0 := by decide +kernel

private theorem box11663_10_gram75_run : box11663_10_gram73_right.bind (run row11663Orientation.signs 6 0x61989183938096b863b890b8) = box11663_10_gram75_run0 :=
  box11663_10_gram75_run0_eq

private def box11663_10_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram75_run0 0 0 0 11 (82862537261286) false).map Grid.toRows)
private def box11663_10_gram75_left : Option (Grid 12) := box11663_10_gram75_leftRows.map Grid.ofRows
private theorem box11663_10_gram75_left_eq : splitChild? row11663Orientation.signs box11663_10_gram75_run0 0 0 0 11 (82862537261286) false = box11663_10_gram75_left := by decide +kernel

private def box11663_10_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram75_run0 0 0 0 11 (82862537261286) true).map Grid.toRows)
private def box11663_10_gram75_right : Option (Grid 12) := box11663_10_gram75_rightRows.map Grid.ofRows
private theorem box11663_10_gram75_right_eq : splitChild? row11663Orientation.signs box11663_10_gram75_run0 0 0 0 11 (82862537261286) true = box11663_10_gram75_right := by decide +kernel

private def box11663_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram75_left.bind (run row11663Orientation.signs 10 0x81b991b891b681b9619891b691b381b361b3b130))).map Grid.toRows)
private def box11663_10_gram76_run0 : Option (Grid 12) := box11663_10_gram76_run0Rows.map Grid.ofRows
private theorem box11663_10_gram76_run0_eq : (box11663_10_gram75_left.bind (run row11663Orientation.signs 10 0x81b991b891b681b9619891b691b381b361b3b130)) = box11663_10_gram76_run0 := by decide +kernel

private theorem box11663_10_gram76_run : box11663_10_gram75_left.bind (run row11663Orientation.signs 10 0x81b991b891b681b9619891b691b381b361b3b130) = box11663_10_gram76_run0 :=
  box11663_10_gram76_run0_eq

def box11663_10_gram76 : Tree 12 := .close 10 0x81b991b891b681b9619891b691b381b361b3b130
private theorem box11663_10_gram76_checked : box11663_10_gram76.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram75_left = true :=
  Tree.checkToFrom_close_eq box11663_10_gram76_run (by decide +kernel)

private def box11663_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram75_right.bind (run row11663Orientation.signs 32 0x61b991b661323261632161b9619891b891b661322130619891b6613232b02130619891b6b28682b032b0b28682b0b26332b0b26060b8619881b361b3603291b0b130))).map Grid.toRows)
private def box11663_10_gram77_run0 : Option (Grid 12) := box11663_10_gram77_run0Rows.map Grid.ofRows
private theorem box11663_10_gram77_run0_eq : (box11663_10_gram75_right.bind (run row11663Orientation.signs 32 0x61b991b661323261632161b9619891b891b661322130619891b6613232b02130619891b6b28682b032b0b28682b0b26332b0b26060b8619881b361b3603291b0b130)) = box11663_10_gram77_run0 := by decide +kernel

private def box11663_10_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram77_run0.bind (run row11663Orientation.signs 1 0x61b9))).map Grid.toRows)
private def box11663_10_gram77_run32 : Option (Grid 12) := box11663_10_gram77_run32Rows.map Grid.ofRows
private theorem box11663_10_gram77_run32_eq : (box11663_10_gram77_run0.bind (run row11663Orientation.signs 1 0x61b9)) = box11663_10_gram77_run32 := by decide +kernel

private theorem box11663_10_gram77_run : box11663_10_gram75_right.bind (run row11663Orientation.signs 33 0x61b991b661323261632161b9619891b891b661322130619891b6613232b02130619891b6b28682b032b0b28682b0b26332b0b26060b8619881b361b3603291b0b130) = box11663_10_gram77_run32 :=
  run_from_eq row11663Orientation.signs 32 1 0x61b991b661323261632161b9619891b891b661322130619891b6613232b02130619891b6b28682b032b0b28682b0b26332b0b26060b8619881b361b3603291b0b130 box11663_10_gram77_run0_eq (box11663_10_gram77_run32_eq)

def box11663_10_gram77 : Tree 12 := .close 33 0x61b991b661323261632161b9619891b891b661322130619891b6613232b02130619891b6b28682b032b0b28682b0b26332b0b26060b8619881b361b3603291b0b130
private theorem box11663_10_gram77_checked : box11663_10_gram77.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram75_right = true :=
  Tree.checkToFrom_close_eq box11663_10_gram77_run (by decide +kernel)

def box11663_10_gram75 : Tree 12 := .split 6 0x61989183938096b863b890b8 0 11 (82862537261286) box11663_10_gram76 box11663_10_gram77
private theorem box11663_10_gram75_checked : box11663_10_gram75.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram73_right = true :=
  Tree.checkToFrom_split_eq box11663_10_gram75_run box11663_10_gram75_left_eq box11663_10_gram75_right_eq box11663_10_gram76_checked box11663_10_gram77_checked

def box11663_10_gram73 : Tree 12 := .split 6 0x807387b376b381b370b3b130 8 11 (-92325316922573) box11663_10_gram74 box11663_10_gram75
private theorem box11663_10_gram73_checked : box11663_10_gram73.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram72_left = true :=
  Tree.checkToFrom_split_eq box11663_10_gram73_run box11663_10_gram73_left_eq box11663_10_gram73_right_eq box11663_10_gram74_checked box11663_10_gram75_checked

private def box11663_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram72_right.bind (run row11663Orientation.signs 15 0x91b696b893b8619891b681b361b3b830b130619891b381b380b3b083b130))).map Grid.toRows)
private def box11663_10_gram78_run0 : Option (Grid 12) := box11663_10_gram78_run0Rows.map Grid.ofRows
private theorem box11663_10_gram78_run0_eq : (box11663_10_gram72_right.bind (run row11663Orientation.signs 15 0x91b696b893b8619891b681b361b3b830b130619891b381b380b3b083b130)) = box11663_10_gram78_run0 := by decide +kernel

private theorem box11663_10_gram78_run : box11663_10_gram72_right.bind (run row11663Orientation.signs 15 0x91b696b893b8619891b681b361b3b830b130619891b381b380b3b083b130) = box11663_10_gram78_run0 :=
  box11663_10_gram78_run0_eq

private def box11663_10_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram78_run0 0 0 8 11 (-88668913535159) false).map Grid.toRows)
private def box11663_10_gram78_left : Option (Grid 12) := box11663_10_gram78_leftRows.map Grid.ofRows
private theorem box11663_10_gram78_left_eq : splitChild? row11663Orientation.signs box11663_10_gram78_run0 0 0 8 11 (-88668913535159) false = box11663_10_gram78_left := by decide +kernel

private def box11663_10_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram78_run0 0 0 8 11 (-88668913535159) true).map Grid.toRows)
private def box11663_10_gram78_right : Option (Grid 12) := box11663_10_gram78_rightRows.map Grid.ofRows
private theorem box11663_10_gram78_right_eq : splitChild? row11663Orientation.signs box11663_10_gram78_run0 0 0 8 11 (-88668913535159) true = box11663_10_gram78_right := by decide +kernel

private def box11663_10_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram78_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_10_gram79_run0 : Option (Grid 12) := box11663_10_gram79_run0Rows.map Grid.ofRows
private theorem box11663_10_gram79_run0_eq : (box11663_10_gram78_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_10_gram79_run0 := by decide +kernel

private theorem box11663_10_gram79_run : box11663_10_gram78_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_10_gram79_run0 :=
  box11663_10_gram79_run0_eq

def box11663_10_gram79 : Tree 12 := .close 1 0xb083
private theorem box11663_10_gram79_checked : box11663_10_gram79.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram78_left = true :=
  Tree.checkToFrom_close_eq box11663_10_gram79_run (by decide +kernel)

private def box11663_10_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram78_right.bind (run row11663Orientation.signs 32 0xb831b180b83081b980b9b09891b6b163814343619041403163b0431084b964b961b961986098b1944093b480913040b8439190314031849093808491439190314031938096b893b891b890b880b34391))).map Grid.toRows)
private def box11663_10_gram80_run0 : Option (Grid 12) := box11663_10_gram80_run0Rows.map Grid.ofRows
private theorem box11663_10_gram80_run0_eq : (box11663_10_gram78_right.bind (run row11663Orientation.signs 32 0xb831b180b83081b980b9b09891b6b163814343619041403163b0431084b964b961b961986098b1944093b480913040b8439190314031849093808491439190314031938096b893b891b890b880b34391)) = box11663_10_gram80_run0 := by decide +kernel

private def box11663_10_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram80_run0.bind (run row11663Orientation.signs 8 0xb831b180b83081b980b9b09891b6b163))).map Grid.toRows)
private def box11663_10_gram80_run32 : Option (Grid 12) := box11663_10_gram80_run32Rows.map Grid.ofRows
private theorem box11663_10_gram80_run32_eq : (box11663_10_gram80_run0.bind (run row11663Orientation.signs 8 0xb831b180b83081b980b9b09891b6b163)) = box11663_10_gram80_run32 := by decide +kernel

private theorem box11663_10_gram80_run : box11663_10_gram78_right.bind (run row11663Orientation.signs 40 0xb831b180b83081b980b9b09891b6b163814343619041403163b0431084b964b961b961986098b1944093b480913040b8439190314031849093808491439190314031938096b893b891b890b880b34391) = box11663_10_gram80_run32 :=
  run_from_eq row11663Orientation.signs 32 8 0xb831b180b83081b980b9b09891b6b163814343619041403163b0431084b964b961b961986098b1944093b480913040b8439190314031849093808491439190314031938096b893b891b890b880b34391 box11663_10_gram80_run0_eq (box11663_10_gram80_run32_eq)

def box11663_10_gram80 : Tree 12 := .close 40 0xb831b180b83081b980b9b09891b6b163814343619041403163b0431084b964b961b961986098b1944093b480913040b8439190314031849093808491439190314031938096b893b891b890b880b34391
private theorem box11663_10_gram80_checked : box11663_10_gram80.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram78_right = true :=
  Tree.checkToFrom_close_eq box11663_10_gram80_run (by decide +kernel)

def box11663_10_gram78 : Tree 12 := .split 15 0x91b696b893b8619891b681b361b3b830b130619891b381b380b3b083b130 8 11 (-88668913535159) box11663_10_gram79 box11663_10_gram80
private theorem box11663_10_gram78_checked : box11663_10_gram78.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram72_right = true :=
  Tree.checkToFrom_split_eq box11663_10_gram78_run box11663_10_gram78_left_eq box11663_10_gram78_right_eq box11663_10_gram79_checked box11663_10_gram80_checked

def box11663_10_gram72 : Tree 12 := .split 1 0x90b6 3 11 (93197953583196) box11663_10_gram73 box11663_10_gram78
theorem box11663_10_gram72_checked : box11663_10_gram72.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram71_left = true :=
  Tree.checkToFrom_split_eq box11663_10_gram72_run box11663_10_gram72_left_eq box11663_10_gram72_right_eq box11663_10_gram73_checked box11663_10_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
