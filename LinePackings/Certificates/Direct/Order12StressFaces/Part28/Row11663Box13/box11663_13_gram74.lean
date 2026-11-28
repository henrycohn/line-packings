module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box13.Bounds

/-! # Gram checks for row 11663 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram73_left.bind (run row11663Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box11663_13_gram74_run0 : Option (Grid 12) := box11663_13_gram74_run0Rows.map Grid.ofRows
private theorem box11663_13_gram74_run0_eq : (box11663_13_gram73_left.bind (run row11663Orientation.signs 1 0x90b6)) = box11663_13_gram74_run0 := by decide +kernel

private theorem box11663_13_gram74_run : box11663_13_gram73_left.bind (run row11663Orientation.signs 1 0x90b6) = box11663_13_gram74_run0 :=
  box11663_13_gram74_run0_eq

private def box11663_13_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram74_run0 0 0 3 11 (95661427252294) false).map Grid.toRows)
private def box11663_13_gram74_left : Option (Grid 12) := box11663_13_gram74_leftRows.map Grid.ofRows
private theorem box11663_13_gram74_left_eq : splitChild? row11663Orientation.signs box11663_13_gram74_run0 0 0 3 11 (95661427252294) false = box11663_13_gram74_left := by decide +kernel

private def box11663_13_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram74_run0 0 0 3 11 (95661427252294) true).map Grid.toRows)
private def box11663_13_gram74_right : Option (Grid 12) := box11663_13_gram74_rightRows.map Grid.ofRows
private theorem box11663_13_gram74_right_eq : splitChild? row11663Orientation.signs box11663_13_gram74_run0 0 0 3 11 (95661427252294) true = box11663_13_gram74_right := by decide +kernel

private def box11663_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram74_left.bind (run row11663Orientation.signs 5 0x807387b361b370b3b130))).map Grid.toRows)
private def box11663_13_gram75_run0 : Option (Grid 12) := box11663_13_gram75_run0Rows.map Grid.ofRows
private theorem box11663_13_gram75_run0_eq : (box11663_13_gram74_left.bind (run row11663Orientation.signs 5 0x807387b361b370b3b130)) = box11663_13_gram75_run0 := by decide +kernel

private theorem box11663_13_gram75_run : box11663_13_gram74_left.bind (run row11663Orientation.signs 5 0x807387b361b370b3b130) = box11663_13_gram75_run0 :=
  box11663_13_gram75_run0_eq

private def box11663_13_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram75_run0 0 0 8 11 (-93328210768595) false).map Grid.toRows)
private def box11663_13_gram75_left : Option (Grid 12) := box11663_13_gram75_leftRows.map Grid.ofRows
private theorem box11663_13_gram75_left_eq : splitChild? row11663Orientation.signs box11663_13_gram75_run0 0 0 8 11 (-93328210768595) false = box11663_13_gram75_left := by decide +kernel

private def box11663_13_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram75_run0 0 0 8 11 (-93328210768595) true).map Grid.toRows)
private def box11663_13_gram75_right : Option (Grid 12) := box11663_13_gram75_rightRows.map Grid.ofRows
private theorem box11663_13_gram75_right_eq : splitChild? row11663Orientation.signs box11663_13_gram75_run0 0 0 8 11 (-93328210768595) true = box11663_13_gram75_right := by decide +kernel

private def box11663_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram75_left.bind (run row11663Orientation.signs 14 0x41b991b8b4988491b481843181b991b891b66198918396b893b881b3))).map Grid.toRows)
private def box11663_13_gram76_run0 : Option (Grid 12) := box11663_13_gram76_run0Rows.map Grid.ofRows
private theorem box11663_13_gram76_run0_eq : (box11663_13_gram75_left.bind (run row11663Orientation.signs 14 0x41b991b8b4988491b481843181b991b891b66198918396b893b881b3)) = box11663_13_gram76_run0 := by decide +kernel

private theorem box11663_13_gram76_run : box11663_13_gram75_left.bind (run row11663Orientation.signs 14 0x41b991b8b4988491b481843181b991b891b66198918396b893b881b3) = box11663_13_gram76_run0 :=
  box11663_13_gram76_run0_eq

def box11663_13_gram76 : Tree 12 := .close 14 0x41b991b8b4988491b481843181b991b891b66198918396b893b881b3
private theorem box11663_13_gram76_checked : box11663_13_gram76.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram75_left = true :=
  Tree.checkToFrom_close_eq box11663_13_gram76_run (by decide +kernel)

private def box11663_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram75_right.bind (run row11663Orientation.signs 4 0x938064b996b890b8))).map Grid.toRows)
private def box11663_13_gram77_run0 : Option (Grid 12) := box11663_13_gram77_run0Rows.map Grid.ofRows
private theorem box11663_13_gram77_run0_eq : (box11663_13_gram75_right.bind (run row11663Orientation.signs 4 0x938064b996b890b8)) = box11663_13_gram77_run0 := by decide +kernel

private theorem box11663_13_gram77_run : box11663_13_gram75_right.bind (run row11663Orientation.signs 4 0x938064b996b890b8) = box11663_13_gram77_run0 :=
  box11663_13_gram77_run0_eq

private def box11663_13_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram77_run0 0 0 0 11 (88286349848201) false).map Grid.toRows)
private def box11663_13_gram77_left : Option (Grid 12) := box11663_13_gram77_leftRows.map Grid.ofRows
private theorem box11663_13_gram77_left_eq : splitChild? row11663Orientation.signs box11663_13_gram77_run0 0 0 0 11 (88286349848201) false = box11663_13_gram77_left := by decide +kernel

private def box11663_13_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram77_run0 0 0 0 11 (88286349848201) true).map Grid.toRows)
private def box11663_13_gram77_right : Option (Grid 12) := box11663_13_gram77_rightRows.map Grid.ofRows
private theorem box11663_13_gram77_right_eq : splitChild? row11663Orientation.signs box11663_13_gram77_run0 0 0 0 11 (88286349848201) true = box11663_13_gram77_right := by decide +kernel

private def box11663_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram77_left.bind (run row11663Orientation.signs 10 0xb18681b961b991b891b6619891b381b361b3b130))).map Grid.toRows)
private def box11663_13_gram78_run0 : Option (Grid 12) := box11663_13_gram78_run0Rows.map Grid.ofRows
private theorem box11663_13_gram78_run0_eq : (box11663_13_gram77_left.bind (run row11663Orientation.signs 10 0xb18681b961b991b891b6619891b381b361b3b130)) = box11663_13_gram78_run0 := by decide +kernel

private theorem box11663_13_gram78_run : box11663_13_gram77_left.bind (run row11663Orientation.signs 10 0xb18681b961b991b891b6619891b381b361b3b130) = box11663_13_gram78_run0 :=
  box11663_13_gram78_run0_eq

def box11663_13_gram78 : Tree 12 := .close 10 0xb18681b961b991b891b6619891b381b361b3b130
private theorem box11663_13_gram78_checked : box11663_13_gram78.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram77_left = true :=
  Tree.checkToFrom_close_eq box11663_13_gram78_run (by decide +kernel)

private def box11663_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram77_right.bind (run row11663Orientation.signs 5 0x61b8619881b391b0b130))).map Grid.toRows)
private def box11663_13_gram79_run0 : Option (Grid 12) := box11663_13_gram79_run0Rows.map Grid.ofRows
private theorem box11663_13_gram79_run0_eq : (box11663_13_gram77_right.bind (run row11663Orientation.signs 5 0x61b8619881b391b0b130)) = box11663_13_gram79_run0 := by decide +kernel

private theorem box11663_13_gram79_run : box11663_13_gram77_right.bind (run row11663Orientation.signs 5 0x61b8619881b391b0b130) = box11663_13_gram79_run0 :=
  box11663_13_gram79_run0_eq

private def box11663_13_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram79_run0 0 0 3 11 (84331571393966) false).map Grid.toRows)
private def box11663_13_gram79_left : Option (Grid 12) := box11663_13_gram79_leftRows.map Grid.ofRows
private theorem box11663_13_gram79_left_eq : splitChild? row11663Orientation.signs box11663_13_gram79_run0 0 0 3 11 (84331571393966) false = box11663_13_gram79_left := by decide +kernel

private def box11663_13_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram79_run0 0 0 3 11 (84331571393966) true).map Grid.toRows)
private def box11663_13_gram79_right : Option (Grid 12) := box11663_13_gram79_rightRows.map Grid.ofRows
private theorem box11663_13_gram79_right_eq : splitChild? row11663Orientation.signs box11663_13_gram79_run0 0 0 3 11 (84331571393966) true = box11663_13_gram79_right := by decide +kernel

private def box11663_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram79_left.bind (run row11663Orientation.signs 9 0xb18681b961b991b8619891b681b361b3b130))).map Grid.toRows)
private def box11663_13_gram80_run0 : Option (Grid 12) := box11663_13_gram80_run0Rows.map Grid.ofRows
private theorem box11663_13_gram80_run0_eq : (box11663_13_gram79_left.bind (run row11663Orientation.signs 9 0xb18681b961b991b8619891b681b361b3b130)) = box11663_13_gram80_run0 := by decide +kernel

private theorem box11663_13_gram80_run : box11663_13_gram79_left.bind (run row11663Orientation.signs 9 0xb18681b961b991b8619891b681b361b3b130) = box11663_13_gram80_run0 :=
  box11663_13_gram80_run0_eq

def box11663_13_gram80 : Tree 12 := .close 9 0xb18681b961b991b8619891b681b361b3b130
private theorem box11663_13_gram80_checked : box11663_13_gram80.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram79_left = true :=
  Tree.checkToFrom_close_eq box11663_13_gram80_run (by decide +kernel)

private def box11663_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram79_right.bind (run row11663Orientation.signs 22 0x908490b3409384b18491938190814081436184318031938081b961b991b890b8619891b681b361b380b3b130))).map Grid.toRows)
private def box11663_13_gram81_run0 : Option (Grid 12) := box11663_13_gram81_run0Rows.map Grid.ofRows
private theorem box11663_13_gram81_run0_eq : (box11663_13_gram79_right.bind (run row11663Orientation.signs 22 0x908490b3409384b18491938190814081436184318031938081b961b991b890b8619891b681b361b380b3b130)) = box11663_13_gram81_run0 := by decide +kernel

private theorem box11663_13_gram81_run : box11663_13_gram79_right.bind (run row11663Orientation.signs 22 0x908490b3409384b18491938190814081436184318031938081b961b991b890b8619891b681b361b380b3b130) = box11663_13_gram81_run0 :=
  box11663_13_gram81_run0_eq

def box11663_13_gram81 : Tree 12 := .close 22 0x908490b3409384b18491938190814081436184318031938081b961b991b890b8619891b681b361b380b3b130
private theorem box11663_13_gram81_checked : box11663_13_gram81.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram79_right = true :=
  Tree.checkToFrom_close_eq box11663_13_gram81_run (by decide +kernel)

def box11663_13_gram79 : Tree 12 := .split 5 0x61b8619881b391b0b130 3 11 (84331571393966) box11663_13_gram80 box11663_13_gram81
private theorem box11663_13_gram79_checked : box11663_13_gram79.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram77_right = true :=
  Tree.checkToFrom_split_eq box11663_13_gram79_run box11663_13_gram79_left_eq box11663_13_gram79_right_eq box11663_13_gram80_checked box11663_13_gram81_checked

def box11663_13_gram77 : Tree 12 := .split 4 0x938064b996b890b8 0 11 (88286349848201) box11663_13_gram78 box11663_13_gram79
private theorem box11663_13_gram77_checked : box11663_13_gram77.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram75_right = true :=
  Tree.checkToFrom_split_eq box11663_13_gram77_run box11663_13_gram77_left_eq box11663_13_gram77_right_eq box11663_13_gram78_checked box11663_13_gram79_checked

def box11663_13_gram75 : Tree 12 := .split 5 0x807387b361b370b3b130 8 11 (-93328210768595) box11663_13_gram76 box11663_13_gram77
private theorem box11663_13_gram75_checked : box11663_13_gram75.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram74_left = true :=
  Tree.checkToFrom_split_eq box11663_13_gram75_run box11663_13_gram75_left_eq box11663_13_gram75_right_eq box11663_13_gram76_checked box11663_13_gram77_checked

private def box11663_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram74_right.bind (run row11663Orientation.signs 32 0x64b9b48084b9b48084b9b48084b9b48084b94031b48084b94391b4809380849190314031439191b891b684319380b83096b893b890b8619891b681b361b380b3b830b130619891b381b380b3b083b830b130))).map Grid.toRows)
private def box11663_13_gram82_run0 : Option (Grid 12) := box11663_13_gram82_run0Rows.map Grid.ofRows
private theorem box11663_13_gram82_run0_eq : (box11663_13_gram74_right.bind (run row11663Orientation.signs 32 0x64b9b48084b9b48084b9b48084b9b48084b94031b48084b94391b4809380849190314031439191b891b684319380b83096b893b890b8619891b681b361b380b3b830b130619891b381b380b3b083b830b130)) = box11663_13_gram82_run0 := by decide +kernel

private def box11663_13_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram82_run0.bind (run row11663Orientation.signs 9 0x64b9b48084b9b48084b9b48084b9b48084b9))).map Grid.toRows)
private def box11663_13_gram82_run32 : Option (Grid 12) := box11663_13_gram82_run32Rows.map Grid.ofRows
private theorem box11663_13_gram82_run32_eq : (box11663_13_gram82_run0.bind (run row11663Orientation.signs 9 0x64b9b48084b9b48084b9b48084b9b48084b9)) = box11663_13_gram82_run32 := by decide +kernel

private theorem box11663_13_gram82_run : box11663_13_gram74_right.bind (run row11663Orientation.signs 41 0x64b9b48084b9b48084b9b48084b9b48084b94031b48084b94391b4809380849190314031439191b891b684319380b83096b893b890b8619891b681b361b380b3b830b130619891b381b380b3b083b830b130) = box11663_13_gram82_run32 :=
  run_from_eq row11663Orientation.signs 32 9 0x64b9b48084b9b48084b9b48084b9b48084b94031b48084b94391b4809380849190314031439191b891b684319380b83096b893b890b8619891b681b361b380b3b830b130619891b381b380b3b083b830b130 box11663_13_gram82_run0_eq (box11663_13_gram82_run32_eq)

private def box11663_13_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram82_run32 0 0 8 11 (-88459938185375) false).map Grid.toRows)
private def box11663_13_gram82_left : Option (Grid 12) := box11663_13_gram82_leftRows.map Grid.ofRows
private theorem box11663_13_gram82_left_eq : splitChild? row11663Orientation.signs box11663_13_gram82_run32 0 0 8 11 (-88459938185375) false = box11663_13_gram82_left := by decide +kernel

private def box11663_13_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram82_run32 0 0 8 11 (-88459938185375) true).map Grid.toRows)
private def box11663_13_gram82_right : Option (Grid 12) := box11663_13_gram82_rightRows.map Grid.ofRows
private theorem box11663_13_gram82_right_eq : splitChild? row11663Orientation.signs box11663_13_gram82_run32 0 0 8 11 (-88459938185375) true = box11663_13_gram82_right := by decide +kernel

private def box11663_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram82_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_13_gram83_run0 : Option (Grid 12) := box11663_13_gram83_run0Rows.map Grid.ofRows
private theorem box11663_13_gram83_run0_eq : (box11663_13_gram82_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_13_gram83_run0 := by decide +kernel

private theorem box11663_13_gram83_run : box11663_13_gram82_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_13_gram83_run0 :=
  box11663_13_gram83_run0_eq

def box11663_13_gram83 : Tree 12 := .close 1 0xb083
private theorem box11663_13_gram83_checked : box11663_13_gram83.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram82_left = true :=
  Tree.checkToFrom_close_eq box11663_13_gram83_run (by decide +kernel)

private def box11663_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram82_right.bind (run row11663Orientation.signs 16 0xb08380b99041403143104093436190314031938064b996b893b890b880b34361))).map Grid.toRows)
private def box11663_13_gram84_run0 : Option (Grid 12) := box11663_13_gram84_run0Rows.map Grid.ofRows
private theorem box11663_13_gram84_run0_eq : (box11663_13_gram82_right.bind (run row11663Orientation.signs 16 0xb08380b99041403143104093436190314031938064b996b893b890b880b34361)) = box11663_13_gram84_run0 := by decide +kernel

private theorem box11663_13_gram84_run : box11663_13_gram82_right.bind (run row11663Orientation.signs 16 0xb08380b99041403143104093436190314031938064b996b893b890b880b34361) = box11663_13_gram84_run0 :=
  box11663_13_gram84_run0_eq

def box11663_13_gram84 : Tree 12 := .close 16 0xb08380b99041403143104093436190314031938064b996b893b890b880b34361
private theorem box11663_13_gram84_checked : box11663_13_gram84.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram82_right = true :=
  Tree.checkToFrom_close_eq box11663_13_gram84_run (by decide +kernel)

def box11663_13_gram82 : Tree 12 := .split 41 0x64b9b48084b9b48084b9b48084b9b48084b94031b48084b94391b4809380849190314031439191b891b684319380b83096b893b890b8619891b681b361b380b3b830b130619891b381b380b3b083b830b130 8 11 (-88459938185375) box11663_13_gram83 box11663_13_gram84
private theorem box11663_13_gram82_checked : box11663_13_gram82.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram74_right = true :=
  Tree.checkToFrom_split_eq box11663_13_gram82_run box11663_13_gram82_left_eq box11663_13_gram82_right_eq box11663_13_gram83_checked box11663_13_gram84_checked

def box11663_13_gram74 : Tree 12 := .split 1 0x90b6 3 11 (95661427252294) box11663_13_gram75 box11663_13_gram82
theorem box11663_13_gram74_checked : box11663_13_gram74.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram73_left = true :=
  Tree.checkToFrom_split_eq box11663_13_gram74_run box11663_13_gram74_left_eq box11663_13_gram74_right_eq box11663_13_gram75_checked box11663_13_gram82_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
