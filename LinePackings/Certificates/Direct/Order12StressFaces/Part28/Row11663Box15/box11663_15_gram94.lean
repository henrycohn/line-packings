module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box15.Bounds

/-! # Gram checks for row 11663 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram93_left.bind (run row11663Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box11663_15_gram94_run0 : Option (Grid 12) := box11663_15_gram94_run0Rows.map Grid.ofRows
private theorem box11663_15_gram94_run0_eq : (box11663_15_gram93_left.bind (run row11663Orientation.signs 1 0x90b6)) = box11663_15_gram94_run0 := by decide +kernel

private theorem box11663_15_gram94_run : box11663_15_gram93_left.bind (run row11663Orientation.signs 1 0x90b6) = box11663_15_gram94_run0 :=
  box11663_15_gram94_run0_eq

private def box11663_15_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram94_run0 0 0 3 11 (97309804089540) false).map Grid.toRows)
private def box11663_15_gram94_left : Option (Grid 12) := box11663_15_gram94_leftRows.map Grid.ofRows
private theorem box11663_15_gram94_left_eq : splitChild? row11663Orientation.signs box11663_15_gram94_run0 0 0 3 11 (97309804089540) false = box11663_15_gram94_left := by decide +kernel

private def box11663_15_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram94_run0 0 0 3 11 (97309804089540) true).map Grid.toRows)
private def box11663_15_gram94_right : Option (Grid 12) := box11663_15_gram94_rightRows.map Grid.ofRows
private theorem box11663_15_gram94_right_eq : splitChild? row11663Orientation.signs box11663_15_gram94_run0 0 0 3 11 (97309804089540) true = box11663_15_gram94_right := by decide +kernel

private def box11663_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram94_left.bind (run row11663Orientation.signs 2 0x61b3b130))).map Grid.toRows)
private def box11663_15_gram95_run0 : Option (Grid 12) := box11663_15_gram95_run0Rows.map Grid.ofRows
private theorem box11663_15_gram95_run0_eq : (box11663_15_gram94_left.bind (run row11663Orientation.signs 2 0x61b3b130)) = box11663_15_gram95_run0 := by decide +kernel

private theorem box11663_15_gram95_run : box11663_15_gram94_left.bind (run row11663Orientation.signs 2 0x61b3b130) = box11663_15_gram95_run0 :=
  box11663_15_gram95_run0_eq

private def box11663_15_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram95_run0 0 0 8 11 (-93977199178330) false).map Grid.toRows)
private def box11663_15_gram95_left : Option (Grid 12) := box11663_15_gram95_leftRows.map Grid.ofRows
private theorem box11663_15_gram95_left_eq : splitChild? row11663Orientation.signs box11663_15_gram95_run0 0 0 8 11 (-93977199178330) false = box11663_15_gram95_left := by decide +kernel

private def box11663_15_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram95_run0 0 0 8 11 (-93977199178330) true).map Grid.toRows)
private def box11663_15_gram95_right : Option (Grid 12) := box11663_15_gram95_rightRows.map Grid.ofRows
private theorem box11663_15_gram95_right_eq : splitChild? row11663Orientation.signs box11663_15_gram95_run0 0 0 8 11 (-93977199178330) true = box11663_15_gram95_right := by decide +kernel

private def box11663_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram95_left.bind (run row11663Orientation.signs 12 0x81b991b8b19881b991b891b661989183938096b890b881b3))).map Grid.toRows)
private def box11663_15_gram96_run0 : Option (Grid 12) := box11663_15_gram96_run0Rows.map Grid.ofRows
private theorem box11663_15_gram96_run0_eq : (box11663_15_gram95_left.bind (run row11663Orientation.signs 12 0x81b991b8b19881b991b891b661989183938096b890b881b3)) = box11663_15_gram96_run0 := by decide +kernel

private theorem box11663_15_gram96_run : box11663_15_gram95_left.bind (run row11663Orientation.signs 12 0x81b991b8b19881b991b891b661989183938096b890b881b3) = box11663_15_gram96_run0 :=
  box11663_15_gram96_run0_eq

def box11663_15_gram96 : Tree 12 := .close 12 0x81b991b8b19881b991b891b661989183938096b890b881b3
private theorem box11663_15_gram96_checked : box11663_15_gram96.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram95_left = true :=
  Tree.checkToFrom_close_eq box11663_15_gram96_run (by decide +kernel)

private def box11663_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram95_right.bind (run row11663Orientation.signs 3 0x96b893b890b8))).map Grid.toRows)
private def box11663_15_gram97_run0 : Option (Grid 12) := box11663_15_gram97_run0Rows.map Grid.ofRows
private theorem box11663_15_gram97_run0_eq : (box11663_15_gram95_right.bind (run row11663Orientation.signs 3 0x96b893b890b8)) = box11663_15_gram97_run0 := by decide +kernel

private theorem box11663_15_gram97_run : box11663_15_gram95_right.bind (run row11663Orientation.signs 3 0x96b893b890b8) = box11663_15_gram97_run0 :=
  box11663_15_gram97_run0_eq

private def box11663_15_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram97_run0 0 0 0 11 (92042538097458) false).map Grid.toRows)
private def box11663_15_gram97_left : Option (Grid 12) := box11663_15_gram97_leftRows.map Grid.ofRows
private theorem box11663_15_gram97_left_eq : splitChild? row11663Orientation.signs box11663_15_gram97_run0 0 0 0 11 (92042538097458) false = box11663_15_gram97_left := by decide +kernel

private def box11663_15_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram97_run0 0 0 0 11 (92042538097458) true).map Grid.toRows)
private def box11663_15_gram97_right : Option (Grid 12) := box11663_15_gram97_rightRows.map Grid.ofRows
private theorem box11663_15_gram97_right_eq : splitChild? row11663Orientation.signs box11663_15_gram97_run0 0 0 0 11 (92042538097458) true = box11663_15_gram97_right := by decide +kernel

private def box11663_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram97_left.bind (run row11663Orientation.signs 9 0x81b991b881b991b6619891b381b361b3b130))).map Grid.toRows)
private def box11663_15_gram98_run0 : Option (Grid 12) := box11663_15_gram98_run0Rows.map Grid.ofRows
private theorem box11663_15_gram98_run0_eq : (box11663_15_gram97_left.bind (run row11663Orientation.signs 9 0x81b991b881b991b6619891b381b361b3b130)) = box11663_15_gram98_run0 := by decide +kernel

private theorem box11663_15_gram98_run : box11663_15_gram97_left.bind (run row11663Orientation.signs 9 0x81b991b881b991b6619891b381b361b3b130) = box11663_15_gram98_run0 :=
  box11663_15_gram98_run0_eq

def box11663_15_gram98 : Tree 12 := .close 9 0x81b991b881b991b6619891b381b361b3b130
private theorem box11663_15_gram98_checked : box11663_15_gram98.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram97_left = true :=
  Tree.checkToFrom_close_eq box11663_15_gram98_run (by decide +kernel)

private def box11663_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram97_right.bind (run row11663Orientation.signs 10 0xb26061986032913090b860b881b332b091b0b130))).map Grid.toRows)
private def box11663_15_gram99_run0 : Option (Grid 12) := box11663_15_gram99_run0Rows.map Grid.ofRows
private theorem box11663_15_gram99_run0_eq : (box11663_15_gram97_right.bind (run row11663Orientation.signs 10 0xb26061986032913090b860b881b332b091b0b130)) = box11663_15_gram99_run0 := by decide +kernel

private theorem box11663_15_gram99_run : box11663_15_gram97_right.bind (run row11663Orientation.signs 10 0xb26061986032913090b860b881b332b091b0b130) = box11663_15_gram99_run0 :=
  box11663_15_gram99_run0_eq

private def box11663_15_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram99_run0 0 0 3 11 (86070898733550) false).map Grid.toRows)
private def box11663_15_gram99_left : Option (Grid 12) := box11663_15_gram99_leftRows.map Grid.ofRows
private theorem box11663_15_gram99_left_eq : splitChild? row11663Orientation.signs box11663_15_gram99_run0 0 0 3 11 (86070898733550) false = box11663_15_gram99_left := by decide +kernel

private def box11663_15_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram99_run0 0 0 3 11 (86070898733550) true).map Grid.toRows)
private def box11663_15_gram99_right : Option (Grid 12) := box11663_15_gram99_rightRows.map Grid.ofRows
private theorem box11663_15_gram99_right_eq : splitChild? row11663Orientation.signs box11663_15_gram99_run0 0 0 3 11 (86070898733550) true = box11663_15_gram99_right := by decide +kernel

private def box11663_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram99_left.bind (run row11663Orientation.signs 20 0x63212130321061b991b6b163216363b132b0213061b96198b26332b063b891b891b681b361b3b130))).map Grid.toRows)
private def box11663_15_gram100_run0 : Option (Grid 12) := box11663_15_gram100_run0Rows.map Grid.ofRows
private theorem box11663_15_gram100_run0_eq : (box11663_15_gram99_left.bind (run row11663Orientation.signs 20 0x63212130321061b991b6b163216363b132b0213061b96198b26332b063b891b891b681b361b3b130)) = box11663_15_gram100_run0 := by decide +kernel

private theorem box11663_15_gram100_run : box11663_15_gram99_left.bind (run row11663Orientation.signs 20 0x63212130321061b991b6b163216363b132b0213061b96198b26332b063b891b891b681b361b3b130) = box11663_15_gram100_run0 :=
  box11663_15_gram100_run0_eq

def box11663_15_gram100 : Tree 12 := .close 20 0x63212130321061b991b6b163216363b132b0213061b96198b26332b063b891b891b681b361b3b130
private theorem box11663_15_gram100_checked : box11663_15_gram100.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram99_left = true :=
  Tree.checkToFrom_close_eq box11663_15_gram100_run (by decide +kernel)

private def box11663_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram99_right.bind (run row11663Orientation.signs 15 0x409890b69081408184318031603181b961b991b8619891b681b361b3b130))).map Grid.toRows)
private def box11663_15_gram101_run0 : Option (Grid 12) := box11663_15_gram101_run0Rows.map Grid.ofRows
private theorem box11663_15_gram101_run0_eq : (box11663_15_gram99_right.bind (run row11663Orientation.signs 15 0x409890b69081408184318031603181b961b991b8619891b681b361b3b130)) = box11663_15_gram101_run0 := by decide +kernel

private theorem box11663_15_gram101_run : box11663_15_gram99_right.bind (run row11663Orientation.signs 15 0x409890b69081408184318031603181b961b991b8619891b681b361b3b130) = box11663_15_gram101_run0 :=
  box11663_15_gram101_run0_eq

def box11663_15_gram101 : Tree 12 := .close 15 0x409890b69081408184318031603181b961b991b8619891b681b361b3b130
private theorem box11663_15_gram101_checked : box11663_15_gram101.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram99_right = true :=
  Tree.checkToFrom_close_eq box11663_15_gram101_run (by decide +kernel)

def box11663_15_gram99 : Tree 12 := .split 10 0xb26061986032913090b860b881b332b091b0b130 3 11 (86070898733550) box11663_15_gram100 box11663_15_gram101
private theorem box11663_15_gram99_checked : box11663_15_gram99.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram97_right = true :=
  Tree.checkToFrom_split_eq box11663_15_gram99_run box11663_15_gram99_left_eq box11663_15_gram99_right_eq box11663_15_gram100_checked box11663_15_gram101_checked

def box11663_15_gram97 : Tree 12 := .split 3 0x96b893b890b8 0 11 (92042538097458) box11663_15_gram98 box11663_15_gram99
private theorem box11663_15_gram97_checked : box11663_15_gram97.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram95_right = true :=
  Tree.checkToFrom_split_eq box11663_15_gram97_run box11663_15_gram97_left_eq box11663_15_gram97_right_eq box11663_15_gram98_checked box11663_15_gram99_checked

def box11663_15_gram95 : Tree 12 := .split 2 0x61b3b130 8 11 (-93977199178330) box11663_15_gram96 box11663_15_gram97
private theorem box11663_15_gram95_checked : box11663_15_gram95.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram94_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram95_run box11663_15_gram95_left_eq box11663_15_gram95_right_eq box11663_15_gram96_checked box11663_15_gram97_checked

private def box11663_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram94_right.bind (run row11663Orientation.signs 32 0x64b3b48084b94031b48084b94361b48084b964b9b48084b9b4804031849143919380b83096b893b891b890b880b3908391b68431b83093b8619891b681b361b380b3b130619891b381b3b083b830b130))).map Grid.toRows)
private def box11663_15_gram102_run0 : Option (Grid 12) := box11663_15_gram102_run0Rows.map Grid.ofRows
private theorem box11663_15_gram102_run0_eq : (box11663_15_gram94_right.bind (run row11663Orientation.signs 32 0x64b3b48084b94031b48084b94361b48084b964b9b48084b9b4804031849143919380b83096b893b891b890b880b3908391b68431b83093b8619891b681b361b380b3b130619891b381b3b083b830b130)) = box11663_15_gram102_run0 := by decide +kernel

private def box11663_15_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram102_run0.bind (run row11663Orientation.signs 8 0x64b3b48084b94031b48084b94361b480))).map Grid.toRows)
private def box11663_15_gram102_run32 : Option (Grid 12) := box11663_15_gram102_run32Rows.map Grid.ofRows
private theorem box11663_15_gram102_run32_eq : (box11663_15_gram102_run0.bind (run row11663Orientation.signs 8 0x64b3b48084b94031b48084b94361b480)) = box11663_15_gram102_run32 := by decide +kernel

private theorem box11663_15_gram102_run : box11663_15_gram94_right.bind (run row11663Orientation.signs 40 0x64b3b48084b94031b48084b94361b48084b964b9b48084b9b4804031849143919380b83096b893b891b890b880b3908391b68431b83093b8619891b681b361b380b3b130619891b381b3b083b830b130) = box11663_15_gram102_run32 :=
  run_from_eq row11663Orientation.signs 32 8 0x64b3b48084b94031b48084b94361b48084b964b9b48084b9b4804031849143919380b83096b893b891b890b880b3908391b68431b83093b8619891b681b361b380b3b130619891b381b3b083b830b130 box11663_15_gram102_run0_eq (box11663_15_gram102_run32_eq)

private def box11663_15_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram102_run32 0 0 8 11 (-88196171059915) false).map Grid.toRows)
private def box11663_15_gram102_left : Option (Grid 12) := box11663_15_gram102_leftRows.map Grid.ofRows
private theorem box11663_15_gram102_left_eq : splitChild? row11663Orientation.signs box11663_15_gram102_run32 0 0 8 11 (-88196171059915) false = box11663_15_gram102_left := by decide +kernel

private def box11663_15_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram102_run32 0 0 8 11 (-88196171059915) true).map Grid.toRows)
private def box11663_15_gram102_right : Option (Grid 12) := box11663_15_gram102_rightRows.map Grid.ofRows
private theorem box11663_15_gram102_right_eq : splitChild? row11663Orientation.signs box11663_15_gram102_run32 0 0 8 11 (-88196171059915) true = box11663_15_gram102_right := by decide +kernel

private def box11663_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram102_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_15_gram103_run0 : Option (Grid 12) := box11663_15_gram103_run0Rows.map Grid.ofRows
private theorem box11663_15_gram103_run0_eq : (box11663_15_gram102_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_15_gram103_run0 := by decide +kernel

private theorem box11663_15_gram103_run : box11663_15_gram102_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_15_gram103_run0 :=
  box11663_15_gram103_run0_eq

def box11663_15_gram103 : Tree 12 := .close 1 0xb083
private theorem box11663_15_gram103_checked : box11663_15_gram103.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram102_left = true :=
  Tree.checkToFrom_close_eq box11663_15_gram103_run (by decide +kernel)

private def box11663_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram102_right.bind (run row11663Orientation.signs 17 0xb08380b99041403143104093436190314031938064b996b893b891b890b880b34361))).map Grid.toRows)
private def box11663_15_gram104_run0 : Option (Grid 12) := box11663_15_gram104_run0Rows.map Grid.ofRows
private theorem box11663_15_gram104_run0_eq : (box11663_15_gram102_right.bind (run row11663Orientation.signs 17 0xb08380b99041403143104093436190314031938064b996b893b891b890b880b34361)) = box11663_15_gram104_run0 := by decide +kernel

private theorem box11663_15_gram104_run : box11663_15_gram102_right.bind (run row11663Orientation.signs 17 0xb08380b99041403143104093436190314031938064b996b893b891b890b880b34361) = box11663_15_gram104_run0 :=
  box11663_15_gram104_run0_eq

def box11663_15_gram104 : Tree 12 := .close 17 0xb08380b99041403143104093436190314031938064b996b893b891b890b880b34361
private theorem box11663_15_gram104_checked : box11663_15_gram104.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram102_right = true :=
  Tree.checkToFrom_close_eq box11663_15_gram104_run (by decide +kernel)

def box11663_15_gram102 : Tree 12 := .split 40 0x64b3b48084b94031b48084b94361b48084b964b9b48084b9b4804031849143919380b83096b893b891b890b880b3908391b68431b83093b8619891b681b361b380b3b130619891b381b3b083b830b130 8 11 (-88196171059915) box11663_15_gram103 box11663_15_gram104
private theorem box11663_15_gram102_checked : box11663_15_gram102.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram94_right = true :=
  Tree.checkToFrom_split_eq box11663_15_gram102_run box11663_15_gram102_left_eq box11663_15_gram102_right_eq box11663_15_gram103_checked box11663_15_gram104_checked

def box11663_15_gram94 : Tree 12 := .split 1 0x90b6 3 11 (97309804089540) box11663_15_gram95 box11663_15_gram102
theorem box11663_15_gram94_checked : box11663_15_gram94.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram93_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram94_run box11663_15_gram94_left_eq box11663_15_gram94_right_eq box11663_15_gram95_checked box11663_15_gram102_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
