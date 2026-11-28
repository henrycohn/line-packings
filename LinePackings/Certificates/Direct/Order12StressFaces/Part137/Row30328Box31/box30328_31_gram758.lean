module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

/-! # Gram checks for row 30328 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_31_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram757_left.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_31_gram758_run0 : Option (Grid 12) := box30328_31_gram758_run0Rows.map Grid.ofRows
private theorem box30328_31_gram758_run0_eq : (box30328_31_gram757_left.bind (run row30328Orientation.signs 1 0x6052)) = box30328_31_gram758_run0 := by decide +kernel

private theorem box30328_31_gram758_run : box30328_31_gram757_left.bind (run row30328Orientation.signs 1 0x6052) = box30328_31_gram758_run0 :=
  box30328_31_gram758_run0_eq

private def box30328_31_gram758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram758_run0 0 0 0 7 (75244292508352) false).map Grid.toRows)
private def box30328_31_gram758_left : Option (Grid 12) := box30328_31_gram758_leftRows.map Grid.ofRows
private theorem box30328_31_gram758_left_eq : splitChild? row30328Orientation.signs box30328_31_gram758_run0 0 0 0 7 (75244292508352) false = box30328_31_gram758_left := by decide +kernel

private def box30328_31_gram758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram758_run0 0 0 0 7 (75244292508352) true).map Grid.toRows)
private def box30328_31_gram758_right : Option (Grid 12) := box30328_31_gram758_rightRows.map Grid.ofRows
private theorem box30328_31_gram758_right_eq : splitChild? row30328Orientation.signs box30328_31_gram758_run0 0 0 0 7 (75244292508352) true = box30328_31_gram758_right := by decide +kernel

private def box30328_31_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram758_left.bind (run row30328Orientation.signs 3 0x607560526570))).map Grid.toRows)
private def box30328_31_gram759_run0 : Option (Grid 12) := box30328_31_gram759_run0Rows.map Grid.ofRows
private theorem box30328_31_gram759_run0_eq : (box30328_31_gram758_left.bind (run row30328Orientation.signs 3 0x607560526570)) = box30328_31_gram759_run0 := by decide +kernel

private theorem box30328_31_gram759_run : box30328_31_gram758_left.bind (run row30328Orientation.signs 3 0x607560526570) = box30328_31_gram759_run0 :=
  box30328_31_gram759_run0_eq

def box30328_31_gram759 : Tree 12 := .close 3 0x607560526570
private theorem box30328_31_gram759_checked : box30328_31_gram759.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram758_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram759_run (by decide +kernel)

private def box30328_31_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram758_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_31_gram760_run0 : Option (Grid 12) := box30328_31_gram760_run0Rows.map Grid.ofRows
private theorem box30328_31_gram760_run0_eq : (box30328_31_gram758_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_31_gram760_run0 := by decide +kernel

private theorem box30328_31_gram760_run : box30328_31_gram758_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_31_gram760_run0 :=
  box30328_31_gram760_run0_eq

private def box30328_31_gram760_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram760_run0 0 0 5 7 (-94207914851440) false).map Grid.toRows)
private def box30328_31_gram760_left : Option (Grid 12) := box30328_31_gram760_leftRows.map Grid.ofRows
private theorem box30328_31_gram760_left_eq : splitChild? row30328Orientation.signs box30328_31_gram760_run0 0 0 5 7 (-94207914851440) false = box30328_31_gram760_left := by decide +kernel

private def box30328_31_gram760_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram760_run0 0 0 5 7 (-94207914851440) true).map Grid.toRows)
private def box30328_31_gram760_right : Option (Grid 12) := box30328_31_gram760_rightRows.map Grid.ofRows
private theorem box30328_31_gram760_right_eq : splitChild? row30328Orientation.signs box30328_31_gram760_run0 0 0 5 7 (-94207914851440) true = box30328_31_gram760_right := by decide +kernel

private def box30328_31_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram760_left.bind (run row30328Orientation.signs 8 0xa07272b5b2a672a68765a6b765b7ba75))).map Grid.toRows)
private def box30328_31_gram761_run0 : Option (Grid 12) := box30328_31_gram761_run0Rows.map Grid.ofRows
private theorem box30328_31_gram761_run0_eq : (box30328_31_gram760_left.bind (run row30328Orientation.signs 8 0xa07272b5b2a672a68765a6b765b7ba75)) = box30328_31_gram761_run0 := by decide +kernel

private theorem box30328_31_gram761_run : box30328_31_gram760_left.bind (run row30328Orientation.signs 8 0xa07272b5b2a672a68765a6b765b7ba75) = box30328_31_gram761_run0 :=
  box30328_31_gram761_run0_eq

private def box30328_31_gram761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram761_run0 0 0 0 5 (142471575078895) false).map Grid.toRows)
private def box30328_31_gram761_left : Option (Grid 12) := box30328_31_gram761_leftRows.map Grid.ofRows
private theorem box30328_31_gram761_left_eq : splitChild? row30328Orientation.signs box30328_31_gram761_run0 0 0 0 5 (142471575078895) false = box30328_31_gram761_left := by decide +kernel

private def box30328_31_gram761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram761_run0 0 0 0 5 (142471575078895) true).map Grid.toRows)
private def box30328_31_gram761_right : Option (Grid 12) := box30328_31_gram761_rightRows.map Grid.ofRows
private theorem box30328_31_gram761_right_eq : splitChild? row30328Orientation.signs box30328_31_gram761_run0 0 0 0 5 (142471575078895) true = box30328_31_gram761_right := by decide +kernel

private def box30328_31_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram761_left.bind (run row30328Orientation.signs 32 0x532032105376317676b5638586757165637232a065707650652061205310a0b7537631766075a372637261b032a0ba6065206320612053a760756572a372607272a032a0a370b0a771a5a051a12071203120a0b7b0522150))).map Grid.toRows)
private def box30328_31_gram762_run0 : Option (Grid 12) := box30328_31_gram762_run0Rows.map Grid.ofRows
private theorem box30328_31_gram762_run0_eq : (box30328_31_gram761_left.bind (run row30328Orientation.signs 32 0x532032105376317676b5638586757165637232a065707650652061205310a0b7537631766075a372637261b032a0ba6065206320612053a760756572a372607272a032a0a370b0a771a5a051a12071203120a0b7b0522150)) = box30328_31_gram762_run0 := by decide +kernel

private def box30328_31_gram762_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram762_run0.bind (run row30328Orientation.signs 12 0x532032105376317676b5638586757165637232a065707650))).map Grid.toRows)
private def box30328_31_gram762_run32 : Option (Grid 12) := box30328_31_gram762_run32Rows.map Grid.ofRows
private theorem box30328_31_gram762_run32_eq : (box30328_31_gram762_run0.bind (run row30328Orientation.signs 12 0x532032105376317676b5638586757165637232a065707650)) = box30328_31_gram762_run32 := by decide +kernel

private theorem box30328_31_gram762_run : box30328_31_gram761_left.bind (run row30328Orientation.signs 44 0x532032105376317676b5638586757165637232a065707650652061205310a0b7537631766075a372637261b032a0ba6065206320612053a760756572a372607272a032a0a370b0a771a5a051a12071203120a0b7b0522150) = box30328_31_gram762_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x532032105376317676b5638586757165637232a065707650652061205310a0b7537631766075a372637261b032a0ba6065206320612053a760756572a372607272a032a0a370b0a771a5a051a12071203120a0b7b0522150 box30328_31_gram762_run0_eq (box30328_31_gram762_run32_eq)

def box30328_31_gram762 : Tree 12 := .close 44 0x532032105376317676b5638586757165637232a065707650652061205310a0b7537631766075a372637261b032a0ba6065206320612053a760756572a372607272a032a0a370b0a771a5a051a12071203120a0b7b0522150
private theorem box30328_31_gram762_checked : box30328_31_gram762.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram761_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram762_run (by decide +kernel)

private def box30328_31_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram761_right.bind (run row30328Orientation.signs 3 0xb05260522150))).map Grid.toRows)
private def box30328_31_gram763_run0 : Option (Grid 12) := box30328_31_gram763_run0Rows.map Grid.ofRows
private theorem box30328_31_gram763_run0_eq : (box30328_31_gram761_right.bind (run row30328Orientation.signs 3 0xb05260522150)) = box30328_31_gram763_run0 := by decide +kernel

private theorem box30328_31_gram763_run : box30328_31_gram761_right.bind (run row30328Orientation.signs 3 0xb05260522150) = box30328_31_gram763_run0 :=
  box30328_31_gram763_run0_eq

private def box30328_31_gram763_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram763_run0 0 0 0 7 (97653386698533) false).map Grid.toRows)
private def box30328_31_gram763_left : Option (Grid 12) := box30328_31_gram763_leftRows.map Grid.ofRows
private theorem box30328_31_gram763_left_eq : splitChild? row30328Orientation.signs box30328_31_gram763_run0 0 0 0 7 (97653386698533) false = box30328_31_gram763_left := by decide +kernel

private def box30328_31_gram763_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram763_run0 0 0 0 7 (97653386698533) true).map Grid.toRows)
private def box30328_31_gram763_right : Option (Grid 12) := box30328_31_gram763_rightRows.map Grid.ofRows
private theorem box30328_31_gram763_right_eq : splitChild? row30328Orientation.signs box30328_31_gram763_run0 0 0 0 7 (97653386698533) true = box30328_31_gram763_right := by decide +kernel

private def box30328_31_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram763_left.bind (run row30328Orientation.signs 5 0xa07575a0a051a120a0b7))).map Grid.toRows)
private def box30328_31_gram764_run0 : Option (Grid 12) := box30328_31_gram764_run0Rows.map Grid.ofRows
private theorem box30328_31_gram764_run0_eq : (box30328_31_gram763_left.bind (run row30328Orientation.signs 5 0xa07575a0a051a120a0b7)) = box30328_31_gram764_run0 := by decide +kernel

private theorem box30328_31_gram764_run : box30328_31_gram763_left.bind (run row30328Orientation.signs 5 0xa07575a0a051a120a0b7) = box30328_31_gram764_run0 :=
  box30328_31_gram764_run0_eq

def box30328_31_gram764 : Tree 12 := .close 5 0xa07575a0a051a120a0b7
private theorem box30328_31_gram764_checked : box30328_31_gram764.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram763_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram764_run (by decide +kernel)

private def box30328_31_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram763_right.bind (run row30328Orientation.signs 2 0xa0738073))).map Grid.toRows)
private def box30328_31_gram765_run0 : Option (Grid 12) := box30328_31_gram765_run0Rows.map Grid.ofRows
private theorem box30328_31_gram765_run0_eq : (box30328_31_gram763_right.bind (run row30328Orientation.signs 2 0xa0738073)) = box30328_31_gram765_run0 := by decide +kernel

private theorem box30328_31_gram765_run : box30328_31_gram763_right.bind (run row30328Orientation.signs 2 0xa0738073) = box30328_31_gram765_run0 :=
  box30328_31_gram765_run0_eq

private def box30328_31_gram765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram765_run0 0 0 5 7 (-112572254711389) false).map Grid.toRows)
private def box30328_31_gram765_left : Option (Grid 12) := box30328_31_gram765_leftRows.map Grid.ofRows
private theorem box30328_31_gram765_left_eq : splitChild? row30328Orientation.signs box30328_31_gram765_run0 0 0 5 7 (-112572254711389) false = box30328_31_gram765_left := by decide +kernel

private def box30328_31_gram765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram765_run0 0 0 5 7 (-112572254711389) true).map Grid.toRows)
private def box30328_31_gram765_right : Option (Grid 12) := box30328_31_gram765_rightRows.map Grid.ofRows
private theorem box30328_31_gram765_right_eq : splitChild? row30328Orientation.signs box30328_31_gram765_run0 0 0 5 7 (-112572254711389) true = box30328_31_gram765_right := by decide +kernel

private def box30328_31_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram765_left.bind (run row30328Orientation.signs 32 0x65306520531063b853b731b76587b387867560736052873063b86587b3878052873082b686758073805282a063708730a0b7a8b682b6a2b5b1a571a5a8758675876580736372b05280526052a051a6b082a03270a1207120a8b765b7a0b7b3a7b0a782b6b2a6a2b572b5ba7586758765))).map Grid.toRows)
private def box30328_31_gram766_run0 : Option (Grid 12) := box30328_31_gram766_run0Rows.map Grid.ofRows
private theorem box30328_31_gram766_run0_eq : (box30328_31_gram765_left.bind (run row30328Orientation.signs 32 0x65306520531063b853b731b76587b387867560736052873063b86587b3878052873082b686758073805282a063708730a0b7a8b682b6a2b5b1a571a5a8758675876580736372b05280526052a051a6b082a03270a1207120a8b765b7a0b7b3a7b0a782b6b2a6a2b572b5ba7586758765)) = box30328_31_gram766_run0 := by decide +kernel

private def box30328_31_gram766_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram766_run0.bind (run row30328Orientation.signs 24 0x65306520531063b853b731b76587b387867560736052873063b86587b3878052873082b686758073805282a063708730))).map Grid.toRows)
private def box30328_31_gram766_run32 : Option (Grid 12) := box30328_31_gram766_run32Rows.map Grid.ofRows
private theorem box30328_31_gram766_run32_eq : (box30328_31_gram766_run0.bind (run row30328Orientation.signs 24 0x65306520531063b853b731b76587b387867560736052873063b86587b3878052873082b686758073805282a063708730)) = box30328_31_gram766_run32 := by decide +kernel

private theorem box30328_31_gram766_run : box30328_31_gram765_left.bind (run row30328Orientation.signs 56 0x65306520531063b853b731b76587b387867560736052873063b86587b3878052873082b686758073805282a063708730a0b7a8b682b6a2b5b1a571a5a8758675876580736372b05280526052a051a6b082a03270a1207120a8b765b7a0b7b3a7b0a782b6b2a6a2b572b5ba7586758765) = box30328_31_gram766_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x65306520531063b853b731b76587b387867560736052873063b86587b3878052873082b686758073805282a063708730a0b7a8b682b6a2b5b1a571a5a8758675876580736372b05280526052a051a6b082a03270a1207120a8b765b7a0b7b3a7b0a782b6b2a6a2b572b5ba7586758765 box30328_31_gram766_run0_eq (box30328_31_gram766_run32_eq)

def box30328_31_gram766 : Tree 12 := .close 56 0x65306520531063b853b731b76587b387867560736052873063b86587b3878052873082b686758073805282a063708730a0b7a8b682b6a2b5b1a571a5a8758675876580736372b05280526052a051a6b082a03270a1207120a8b765b7a0b7b3a7b0a782b6b2a6a2b572b5ba7586758765
private theorem box30328_31_gram766_checked : box30328_31_gram766.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram765_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram766_run (by decide +kernel)

private def box30328_31_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram765_right.bind (run row30328Orientation.signs 7 0xb2656570765065b765a7b2a6ba75))).map Grid.toRows)
private def box30328_31_gram767_run0 : Option (Grid 12) := box30328_31_gram767_run0Rows.map Grid.ofRows
private theorem box30328_31_gram767_run0_eq : (box30328_31_gram765_right.bind (run row30328Orientation.signs 7 0xb2656570765065b765a7b2a6ba75)) = box30328_31_gram767_run0 := by decide +kernel

private theorem box30328_31_gram767_run : box30328_31_gram765_right.bind (run row30328Orientation.signs 7 0xb2656570765065b765a7b2a6ba75) = box30328_31_gram767_run0 :=
  box30328_31_gram767_run0_eq

def box30328_31_gram767 : Tree 12 := .close 7 0xb2656570765065b765a7b2a6ba75
private theorem box30328_31_gram767_checked : box30328_31_gram767.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram765_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram767_run (by decide +kernel)

def box30328_31_gram765 : Tree 12 := .split 2 0xa0738073 5 7 (-112572254711389) box30328_31_gram766 box30328_31_gram767
private theorem box30328_31_gram765_checked : box30328_31_gram765.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram763_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram765_run box30328_31_gram765_left_eq box30328_31_gram765_right_eq box30328_31_gram766_checked box30328_31_gram767_checked

def box30328_31_gram763 : Tree 12 := .split 3 0xb05260522150 0 7 (97653386698533) box30328_31_gram764 box30328_31_gram765
private theorem box30328_31_gram763_checked : box30328_31_gram763.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram761_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram763_run box30328_31_gram763_left_eq box30328_31_gram763_right_eq box30328_31_gram764_checked box30328_31_gram765_checked

def box30328_31_gram761 : Tree 12 := .split 8 0xa07272b5b2a672a68765a6b765b7ba75 0 5 (142471575078895) box30328_31_gram762 box30328_31_gram763
private theorem box30328_31_gram761_checked : box30328_31_gram761.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram760_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram761_run box30328_31_gram761_left_eq box30328_31_gram761_right_eq box30328_31_gram762_checked box30328_31_gram763_checked

private def box30328_31_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram760_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_31_gram768_run0 : Option (Grid 12) := box30328_31_gram768_run0Rows.map Grid.ofRows
private theorem box30328_31_gram768_run0_eq : (box30328_31_gram760_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_31_gram768_run0 := by decide +kernel

private theorem box30328_31_gram768_run : box30328_31_gram760_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_31_gram768_run0 :=
  box30328_31_gram768_run0_eq

def box30328_31_gram768 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_31_gram768_checked : box30328_31_gram768.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram760_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram768_run (by decide +kernel)

def box30328_31_gram760 : Tree 12 := .split 1 0xa073 5 7 (-94207914851440) box30328_31_gram761 box30328_31_gram768
private theorem box30328_31_gram760_checked : box30328_31_gram760.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram758_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram760_run box30328_31_gram760_left_eq box30328_31_gram760_right_eq box30328_31_gram761_checked box30328_31_gram768_checked

def box30328_31_gram758 : Tree 12 := .split 1 0x6052 0 7 (75244292508352) box30328_31_gram759 box30328_31_gram760
theorem box30328_31_gram758_checked : box30328_31_gram758.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram757_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram758_run box30328_31_gram758_left_eq box30328_31_gram758_right_eq box30328_31_gram759_checked box30328_31_gram760_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
