module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box14.Bounds

/-! # Gram checks for row 11663 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram83_left.bind (run row11663Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box11663_14_gram84_run0 : Option (Grid 12) := box11663_14_gram84_run0Rows.map Grid.ofRows
private theorem box11663_14_gram84_run0_eq : (box11663_14_gram83_left.bind (run row11663Orientation.signs 1 0x90b6)) = box11663_14_gram84_run0 := by decide +kernel

private theorem box11663_14_gram84_run : box11663_14_gram83_left.bind (run row11663Orientation.signs 1 0x90b6) = box11663_14_gram84_run0 :=
  box11663_14_gram84_run0_eq

private def box11663_14_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram84_run0 0 0 3 11 (96485009565133) false).map Grid.toRows)
private def box11663_14_gram84_left : Option (Grid 12) := box11663_14_gram84_leftRows.map Grid.ofRows
private theorem box11663_14_gram84_left_eq : splitChild? row11663Orientation.signs box11663_14_gram84_run0 0 0 3 11 (96485009565133) false = box11663_14_gram84_left := by decide +kernel

private def box11663_14_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram84_run0 0 0 3 11 (96485009565133) true).map Grid.toRows)
private def box11663_14_gram84_right : Option (Grid 12) := box11663_14_gram84_rightRows.map Grid.ofRows
private theorem box11663_14_gram84_right_eq : splitChild? row11663Orientation.signs box11663_14_gram84_run0 0 0 3 11 (96485009565133) true = box11663_14_gram84_right := by decide +kernel

private def box11663_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram84_left.bind (run row11663Orientation.signs 2 0x61b3b130))).map Grid.toRows)
private def box11663_14_gram85_run0 : Option (Grid 12) := box11663_14_gram85_run0Rows.map Grid.ofRows
private theorem box11663_14_gram85_run0_eq : (box11663_14_gram84_left.bind (run row11663Orientation.signs 2 0x61b3b130)) = box11663_14_gram85_run0 := by decide +kernel

private theorem box11663_14_gram85_run : box11663_14_gram84_left.bind (run row11663Orientation.signs 2 0x61b3b130) = box11663_14_gram85_run0 :=
  box11663_14_gram85_run0_eq

private def box11663_14_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram85_run0 0 0 8 11 (-93654743833776) false).map Grid.toRows)
private def box11663_14_gram85_left : Option (Grid 12) := box11663_14_gram85_leftRows.map Grid.ofRows
private theorem box11663_14_gram85_left_eq : splitChild? row11663Orientation.signs box11663_14_gram85_run0 0 0 8 11 (-93654743833776) false = box11663_14_gram85_left := by decide +kernel

private def box11663_14_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram85_run0 0 0 8 11 (-93654743833776) true).map Grid.toRows)
private def box11663_14_gram85_right : Option (Grid 12) := box11663_14_gram85_rightRows.map Grid.ofRows
private theorem box11663_14_gram85_right_eq : splitChild? row11663Orientation.signs box11663_14_gram85_run0 0 0 8 11 (-93654743833776) true = box11663_14_gram85_right := by decide +kernel

private def box11663_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram85_left.bind (run row11663Orientation.signs 11 0x81b991b881b991b891b661989183938096b890b881b3))).map Grid.toRows)
private def box11663_14_gram86_run0 : Option (Grid 12) := box11663_14_gram86_run0Rows.map Grid.ofRows
private theorem box11663_14_gram86_run0_eq : (box11663_14_gram85_left.bind (run row11663Orientation.signs 11 0x81b991b881b991b891b661989183938096b890b881b3)) = box11663_14_gram86_run0 := by decide +kernel

private theorem box11663_14_gram86_run : box11663_14_gram85_left.bind (run row11663Orientation.signs 11 0x81b991b881b991b891b661989183938096b890b881b3) = box11663_14_gram86_run0 :=
  box11663_14_gram86_run0_eq

def box11663_14_gram86 : Tree 12 := .close 11 0x81b991b881b991b891b661989183938096b890b881b3
private theorem box11663_14_gram86_checked : box11663_14_gram86.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram85_left = true :=
  Tree.checkToFrom_close_eq box11663_14_gram86_run (by decide +kernel)

private def box11663_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram85_right.bind (run row11663Orientation.signs 3 0x64b996b890b8))).map Grid.toRows)
private def box11663_14_gram87_run0 : Option (Grid 12) := box11663_14_gram87_run0Rows.map Grid.ofRows
private theorem box11663_14_gram87_run0_eq : (box11663_14_gram85_right.bind (run row11663Orientation.signs 3 0x64b996b890b8)) = box11663_14_gram87_run0 := by decide +kernel

private theorem box11663_14_gram87_run : box11663_14_gram85_right.bind (run row11663Orientation.signs 3 0x64b996b890b8) = box11663_14_gram87_run0 :=
  box11663_14_gram87_run0_eq

private def box11663_14_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram87_run0 0 0 0 11 (90150088691301) false).map Grid.toRows)
private def box11663_14_gram87_left : Option (Grid 12) := box11663_14_gram87_leftRows.map Grid.ofRows
private theorem box11663_14_gram87_left_eq : splitChild? row11663Orientation.signs box11663_14_gram87_run0 0 0 0 11 (90150088691301) false = box11663_14_gram87_left := by decide +kernel

private def box11663_14_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram87_run0 0 0 0 11 (90150088691301) true).map Grid.toRows)
private def box11663_14_gram87_right : Option (Grid 12) := box11663_14_gram87_rightRows.map Grid.ofRows
private theorem box11663_14_gram87_right_eq : splitChild? row11663Orientation.signs box11663_14_gram87_run0 0 0 0 11 (90150088691301) true = box11663_14_gram87_right := by decide +kernel

private def box11663_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram87_left.bind (run row11663Orientation.signs 9 0x81b991b881b991b6619891b381b361b3b130))).map Grid.toRows)
private def box11663_14_gram88_run0 : Option (Grid 12) := box11663_14_gram88_run0Rows.map Grid.ofRows
private theorem box11663_14_gram88_run0_eq : (box11663_14_gram87_left.bind (run row11663Orientation.signs 9 0x81b991b881b991b6619891b381b361b3b130)) = box11663_14_gram88_run0 := by decide +kernel

private theorem box11663_14_gram88_run : box11663_14_gram87_left.bind (run row11663Orientation.signs 9 0x81b991b881b991b6619891b381b361b3b130) = box11663_14_gram88_run0 :=
  box11663_14_gram88_run0_eq

def box11663_14_gram88 : Tree 12 := .close 9 0x81b991b881b991b6619891b381b361b3b130
private theorem box11663_14_gram88_checked : box11663_14_gram88.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram87_left = true :=
  Tree.checkToFrom_close_eq box11663_14_gram88_run (by decide +kernel)

private def box11663_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram87_right.bind (run row11663Orientation.signs 7 0x619891b6619881b361b391b0b130))).map Grid.toRows)
private def box11663_14_gram89_run0 : Option (Grid 12) := box11663_14_gram89_run0Rows.map Grid.ofRows
private theorem box11663_14_gram89_run0_eq : (box11663_14_gram87_right.bind (run row11663Orientation.signs 7 0x619891b6619881b361b391b0b130)) = box11663_14_gram89_run0 := by decide +kernel

private theorem box11663_14_gram89_run : box11663_14_gram87_right.bind (run row11663Orientation.signs 7 0x619891b6619881b361b391b0b130) = box11663_14_gram89_run0 :=
  box11663_14_gram89_run0_eq

private def box11663_14_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram89_run0 0 0 3 11 (85200568347396) false).map Grid.toRows)
private def box11663_14_gram89_left : Option (Grid 12) := box11663_14_gram89_leftRows.map Grid.ofRows
private theorem box11663_14_gram89_left_eq : splitChild? row11663Orientation.signs box11663_14_gram89_run0 0 0 3 11 (85200568347396) false = box11663_14_gram89_left := by decide +kernel

private def box11663_14_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram89_run0 0 0 3 11 (85200568347396) true).map Grid.toRows)
private def box11663_14_gram89_right : Option (Grid 12) := box11663_14_gram89_rightRows.map Grid.ofRows
private theorem box11663_14_gram89_right_eq : splitChild? row11663Orientation.signs box11663_14_gram89_run0 0 0 3 11 (85200568347396) true = box11663_14_gram89_right := by decide +kernel

private def box11663_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram89_left.bind (run row11663Orientation.signs 7 0xb19881b991b891b681b361b3b130))).map Grid.toRows)
private def box11663_14_gram90_run0 : Option (Grid 12) := box11663_14_gram90_run0Rows.map Grid.ofRows
private theorem box11663_14_gram90_run0_eq : (box11663_14_gram89_left.bind (run row11663Orientation.signs 7 0xb19881b991b891b681b361b3b130)) = box11663_14_gram90_run0 := by decide +kernel

private theorem box11663_14_gram90_run : box11663_14_gram89_left.bind (run row11663Orientation.signs 7 0xb19881b991b891b681b361b3b130) = box11663_14_gram90_run0 :=
  box11663_14_gram90_run0_eq

def box11663_14_gram90 : Tree 12 := .close 7 0xb19881b991b891b681b361b3b130
private theorem box11663_14_gram90_checked : box11663_14_gram90.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram89_left = true :=
  Tree.checkToFrom_close_eq box11663_14_gram90_run (by decide +kernel)

private def box11663_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram89_right.bind (run row11663Orientation.signs 18 0x8094409393819081408143618431803181b961b991b890b8619891b681b361b380b3b130))).map Grid.toRows)
private def box11663_14_gram91_run0 : Option (Grid 12) := box11663_14_gram91_run0Rows.map Grid.ofRows
private theorem box11663_14_gram91_run0_eq : (box11663_14_gram89_right.bind (run row11663Orientation.signs 18 0x8094409393819081408143618431803181b961b991b890b8619891b681b361b380b3b130)) = box11663_14_gram91_run0 := by decide +kernel

private theorem box11663_14_gram91_run : box11663_14_gram89_right.bind (run row11663Orientation.signs 18 0x8094409393819081408143618431803181b961b991b890b8619891b681b361b380b3b130) = box11663_14_gram91_run0 :=
  box11663_14_gram91_run0_eq

def box11663_14_gram91 : Tree 12 := .close 18 0x8094409393819081408143618431803181b961b991b890b8619891b681b361b380b3b130
private theorem box11663_14_gram91_checked : box11663_14_gram91.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram89_right = true :=
  Tree.checkToFrom_close_eq box11663_14_gram91_run (by decide +kernel)

def box11663_14_gram89 : Tree 12 := .split 7 0x619891b6619881b361b391b0b130 3 11 (85200568347396) box11663_14_gram90 box11663_14_gram91
private theorem box11663_14_gram89_checked : box11663_14_gram89.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram87_right = true :=
  Tree.checkToFrom_split_eq box11663_14_gram89_run box11663_14_gram89_left_eq box11663_14_gram89_right_eq box11663_14_gram90_checked box11663_14_gram91_checked

def box11663_14_gram87 : Tree 12 := .split 3 0x64b996b890b8 0 11 (90150088691301) box11663_14_gram88 box11663_14_gram89
private theorem box11663_14_gram87_checked : box11663_14_gram87.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram85_right = true :=
  Tree.checkToFrom_split_eq box11663_14_gram87_run box11663_14_gram87_left_eq box11663_14_gram87_right_eq box11663_14_gram88_checked box11663_14_gram89_checked

def box11663_14_gram85 : Tree 12 := .split 2 0x61b3b130 8 11 (-93654743833776) box11663_14_gram86 box11663_14_gram87
private theorem box11663_14_gram85_checked : box11663_14_gram85.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram84_left = true :=
  Tree.checkToFrom_split_eq box11663_14_gram85_run box11663_14_gram85_left_eq box11663_14_gram85_right_eq box11663_14_gram86_checked box11663_14_gram87_checked

private def box11663_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram84_right.bind (run row11663Orientation.signs 32 0x64b3b48084b964b9b48084b9b48084b9b48084b9b48084b94031b480849143914031938091b890b8439191b6908384319380b83096b893b890b8619891b681b361b380b3b830b130619891b381b380b3b083b830b130))).map Grid.toRows)
private def box11663_14_gram92_run0 : Option (Grid 12) := box11663_14_gram92_run0Rows.map Grid.ofRows
private theorem box11663_14_gram92_run0_eq : (box11663_14_gram84_right.bind (run row11663Orientation.signs 32 0x64b3b48084b964b9b48084b9b48084b9b48084b9b48084b94031b480849143914031938091b890b8439191b6908384319380b83096b893b890b8619891b681b361b380b3b830b130619891b381b380b3b083b830b130)) = box11663_14_gram92_run0 := by decide +kernel

private def box11663_14_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram92_run0.bind (run row11663Orientation.signs 11 0x64b3b48084b964b9b48084b9b48084b9b48084b9b480))).map Grid.toRows)
private def box11663_14_gram92_run32 : Option (Grid 12) := box11663_14_gram92_run32Rows.map Grid.ofRows
private theorem box11663_14_gram92_run32_eq : (box11663_14_gram92_run0.bind (run row11663Orientation.signs 11 0x64b3b48084b964b9b48084b9b48084b9b48084b9b480)) = box11663_14_gram92_run32 := by decide +kernel

private theorem box11663_14_gram92_run : box11663_14_gram84_right.bind (run row11663Orientation.signs 43 0x64b3b48084b964b9b48084b9b48084b9b48084b9b48084b94031b480849143914031938091b890b8439191b6908384319380b83096b893b890b8619891b681b361b380b3b830b130619891b381b380b3b083b830b130) = box11663_14_gram92_run32 :=
  run_from_eq row11663Orientation.signs 32 11 0x64b3b48084b964b9b48084b9b48084b9b48084b9b48084b94031b480849143914031938091b890b8439191b6908384319380b83096b893b890b8619891b681b361b380b3b830b130619891b381b380b3b083b830b130 box11663_14_gram92_run0_eq (box11663_14_gram92_run32_eq)

private def box11663_14_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram92_run32 0 0 8 11 (-88342363475494) false).map Grid.toRows)
private def box11663_14_gram92_left : Option (Grid 12) := box11663_14_gram92_leftRows.map Grid.ofRows
private theorem box11663_14_gram92_left_eq : splitChild? row11663Orientation.signs box11663_14_gram92_run32 0 0 8 11 (-88342363475494) false = box11663_14_gram92_left := by decide +kernel

private def box11663_14_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram92_run32 0 0 8 11 (-88342363475494) true).map Grid.toRows)
private def box11663_14_gram92_right : Option (Grid 12) := box11663_14_gram92_rightRows.map Grid.ofRows
private theorem box11663_14_gram92_right_eq : splitChild? row11663Orientation.signs box11663_14_gram92_run32 0 0 8 11 (-88342363475494) true = box11663_14_gram92_right := by decide +kernel

private def box11663_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram92_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_14_gram93_run0 : Option (Grid 12) := box11663_14_gram93_run0Rows.map Grid.ofRows
private theorem box11663_14_gram93_run0_eq : (box11663_14_gram92_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_14_gram93_run0 := by decide +kernel

private theorem box11663_14_gram93_run : box11663_14_gram92_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_14_gram93_run0 :=
  box11663_14_gram93_run0_eq

def box11663_14_gram93 : Tree 12 := .close 1 0xb083
private theorem box11663_14_gram93_checked : box11663_14_gram93.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram92_left = true :=
  Tree.checkToFrom_close_eq box11663_14_gram93_run (by decide +kernel)

private def box11663_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram92_right.bind (run row11663Orientation.signs 16 0xb08380b99041403143104093436190314031938064b996b893b890b880b34361))).map Grid.toRows)
private def box11663_14_gram94_run0 : Option (Grid 12) := box11663_14_gram94_run0Rows.map Grid.ofRows
private theorem box11663_14_gram94_run0_eq : (box11663_14_gram92_right.bind (run row11663Orientation.signs 16 0xb08380b99041403143104093436190314031938064b996b893b890b880b34361)) = box11663_14_gram94_run0 := by decide +kernel

private theorem box11663_14_gram94_run : box11663_14_gram92_right.bind (run row11663Orientation.signs 16 0xb08380b99041403143104093436190314031938064b996b893b890b880b34361) = box11663_14_gram94_run0 :=
  box11663_14_gram94_run0_eq

def box11663_14_gram94 : Tree 12 := .close 16 0xb08380b99041403143104093436190314031938064b996b893b890b880b34361
private theorem box11663_14_gram94_checked : box11663_14_gram94.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram92_right = true :=
  Tree.checkToFrom_close_eq box11663_14_gram94_run (by decide +kernel)

def box11663_14_gram92 : Tree 12 := .split 43 0x64b3b48084b964b9b48084b9b48084b9b48084b9b48084b94031b480849143914031938091b890b8439191b6908384319380b83096b893b890b8619891b681b361b380b3b830b130619891b381b380b3b083b830b130 8 11 (-88342363475494) box11663_14_gram93 box11663_14_gram94
private theorem box11663_14_gram92_checked : box11663_14_gram92.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram84_right = true :=
  Tree.checkToFrom_split_eq box11663_14_gram92_run box11663_14_gram92_left_eq box11663_14_gram92_right_eq box11663_14_gram93_checked box11663_14_gram94_checked

def box11663_14_gram84 : Tree 12 := .split 1 0x90b6 3 11 (96485009565133) box11663_14_gram85 box11663_14_gram92
theorem box11663_14_gram84_checked : box11663_14_gram84.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram83_left = true :=
  Tree.checkToFrom_split_eq box11663_14_gram84_run box11663_14_gram84_left_eq box11663_14_gram84_right_eq box11663_14_gram85_checked box11663_14_gram92_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
