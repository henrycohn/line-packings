module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_5_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram653_left.bind (run row17503Orientation.signs 8 0x84a981a991a4a194a94191a891a4a981))).map Grid.toRows)
private def box17503_5_gram654_run0 : Option (Grid 11) := box17503_5_gram654_run0Rows.map Grid.ofRows
private theorem box17503_5_gram654_run0_eq : (box17503_5_gram653_left.bind (run row17503Orientation.signs 8 0x84a981a991a4a194a94191a891a4a981)) = box17503_5_gram654_run0 := by decide +kernel

private theorem box17503_5_gram654_run : box17503_5_gram653_left.bind (run row17503Orientation.signs 8 0x84a981a991a4a194a94191a891a4a981) = box17503_5_gram654_run0 :=
  box17503_5_gram654_run0_eq

private def box17503_5_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram654_run0 0 0 1 8 (130259178109529) false).map Grid.toRows)
private def box17503_5_gram654_left : Option (Grid 11) := box17503_5_gram654_leftRows.map Grid.ofRows
private theorem box17503_5_gram654_left_eq : splitChild? row17503Orientation.signs box17503_5_gram654_run0 0 0 1 8 (130259178109529) false = box17503_5_gram654_left := by decide +kernel

private def box17503_5_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram654_run0 0 0 1 8 (130259178109529) true).map Grid.toRows)
private def box17503_5_gram654_right : Option (Grid 11) := box17503_5_gram654_rightRows.map Grid.ofRows
private theorem box17503_5_gram654_right_eq : splitChild? row17503Orientation.signs box17503_5_gram654_run0 0 0 1 8 (130259178109529) true = box17503_5_gram654_right := by decide +kernel

private def box17503_5_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram654_left.bind (run row17503Orientation.signs 2 0x40818031))).map Grid.toRows)
private def box17503_5_gram655_run0 : Option (Grid 11) := box17503_5_gram655_run0Rows.map Grid.ofRows
private theorem box17503_5_gram655_run0_eq : (box17503_5_gram654_left.bind (run row17503Orientation.signs 2 0x40818031)) = box17503_5_gram655_run0 := by decide +kernel

private theorem box17503_5_gram655_run : box17503_5_gram654_left.bind (run row17503Orientation.signs 2 0x40818031) = box17503_5_gram655_run0 :=
  box17503_5_gram655_run0_eq

private def box17503_5_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram655_run0 0 0 8 10 (-171261116067001) false).map Grid.toRows)
private def box17503_5_gram655_left : Option (Grid 11) := box17503_5_gram655_leftRows.map Grid.ofRows
private theorem box17503_5_gram655_left_eq : splitChild? row17503Orientation.signs box17503_5_gram655_run0 0 0 8 10 (-171261116067001) false = box17503_5_gram655_left := by decide +kernel

private def box17503_5_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram655_run0 0 0 8 10 (-171261116067001) true).map Grid.toRows)
private def box17503_5_gram655_right : Option (Grid 11) := box17503_5_gram655_rightRows.map Grid.ofRows
private theorem box17503_5_gram655_right_eq : splitChild? row17503Orientation.signs box17503_5_gram655_run0 0 0 8 10 (-171261116067001) true = box17503_5_gram655_right := by decide +kernel

private def box17503_5_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram655_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_5_gram656_run0 : Option (Grid 11) := box17503_5_gram656_run0Rows.map Grid.ofRows
private theorem box17503_5_gram656_run0_eq : (box17503_5_gram655_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_5_gram656_run0 := by decide +kernel

private theorem box17503_5_gram656_run : box17503_5_gram655_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_5_gram656_run0 :=
  box17503_5_gram656_run0_eq

def box17503_5_gram656 : Tree 11 := .close 1 0x91a8
private theorem box17503_5_gram656_checked : box17503_5_gram656.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram655_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram656_run (by decide +kernel)

private def box17503_5_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram655_right.bind (run row17503Orientation.signs 3 0xa28582a5a285))).map Grid.toRows)
private def box17503_5_gram657_run0 : Option (Grid 11) := box17503_5_gram657_run0Rows.map Grid.ofRows
private theorem box17503_5_gram657_run0_eq : (box17503_5_gram655_right.bind (run row17503Orientation.signs 3 0xa28582a5a285)) = box17503_5_gram657_run0 := by decide +kernel

private theorem box17503_5_gram657_run : box17503_5_gram655_right.bind (run row17503Orientation.signs 3 0xa28582a5a285) = box17503_5_gram657_run0 :=
  box17503_5_gram657_run0_eq

private def box17503_5_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram657_run0 0 0 1 10 (170739105694154) false).map Grid.toRows)
private def box17503_5_gram657_left : Option (Grid 11) := box17503_5_gram657_leftRows.map Grid.ofRows
private theorem box17503_5_gram657_left_eq : splitChild? row17503Orientation.signs box17503_5_gram657_run0 0 0 1 10 (170739105694154) false = box17503_5_gram657_left := by decide +kernel

private def box17503_5_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram657_run0 0 0 1 10 (170739105694154) true).map Grid.toRows)
private def box17503_5_gram657_right : Option (Grid 11) := box17503_5_gram657_rightRows.map Grid.ofRows
private theorem box17503_5_gram657_right_eq : splitChild? row17503Orientation.signs box17503_5_gram657_run0 0 0 1 10 (170739105694154) true = box17503_5_gram657_right := by decide +kernel

private def box17503_5_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram657_left.bind (run row17503Orientation.signs 8 0x6084867161944251648054a186715198619495a39381903153a864a991a4718387a184a1a371a941))).map Grid.toRows)
private def box17503_5_gram658_run0 : Option (Grid 11) := box17503_5_gram658_run0Rows.map Grid.ofRows
private theorem box17503_5_gram658_run0_eq : (box17503_5_gram657_left.bind (run row17503Orientation.signs 8 0x6084867161944251648054a186715198619495a39381903153a864a991a4718387a184a1a371a941)) = box17503_5_gram658_run0 := by decide +kernel

private def box17503_5_gram658_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram658_run0.bind (run row17503Orientation.signs 8 0x6084867161944251648054a186715198619495a393819031))).map Grid.toRows)
private def box17503_5_gram658_run8 : Option (Grid 11) := box17503_5_gram658_run8Rows.map Grid.ofRows
private theorem box17503_5_gram658_run8_eq : (box17503_5_gram658_run0.bind (run row17503Orientation.signs 8 0x6084867161944251648054a186715198619495a393819031)) = box17503_5_gram658_run8 := by decide +kernel

private def box17503_5_gram658_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram658_run8.bind (run row17503Orientation.signs 4 0x6084867161944251))).map Grid.toRows)
private def box17503_5_gram658_run16 : Option (Grid 11) := box17503_5_gram658_run16Rows.map Grid.ofRows
private theorem box17503_5_gram658_run16_eq : (box17503_5_gram658_run8.bind (run row17503Orientation.signs 4 0x6084867161944251)) = box17503_5_gram658_run16 := by decide +kernel

private theorem box17503_5_gram658_run : box17503_5_gram657_left.bind (run row17503Orientation.signs 20 0x6084867161944251648054a186715198619495a39381903153a864a991a4718387a184a1a371a941) = box17503_5_gram658_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x6084867161944251648054a186715198619495a39381903153a864a991a4718387a184a1a371a941 box17503_5_gram658_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x6084867161944251648054a186715198619495a393819031 box17503_5_gram658_run8_eq (box17503_5_gram658_run16_eq))

private def box17503_5_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram658_run16 0 0 1 8 (114073159164732) false).map Grid.toRows)
private def box17503_5_gram658_left : Option (Grid 11) := box17503_5_gram658_leftRows.map Grid.ofRows
private theorem box17503_5_gram658_left_eq : splitChild? row17503Orientation.signs box17503_5_gram658_run16 0 0 1 8 (114073159164732) false = box17503_5_gram658_left := by decide +kernel

private def box17503_5_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram658_run16 0 0 1 8 (114073159164732) true).map Grid.toRows)
private def box17503_5_gram658_right : Option (Grid 11) := box17503_5_gram658_rightRows.map Grid.ofRows
private theorem box17503_5_gram658_right_eq : splitChild? row17503Orientation.signs box17503_5_gram658_run16 0 0 1 8 (114073159164732) true = box17503_5_gram658_right := by decide +kernel

private def box17503_5_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram658_left.bind (run row17503Orientation.signs 8 0x9280824084204296906292a14281908140814251803164802180))).map Grid.toRows)
private def box17503_5_gram659_run0 : Option (Grid 11) := box17503_5_gram659_run0Rows.map Grid.ofRows
private theorem box17503_5_gram659_run0_eq : (box17503_5_gram658_left.bind (run row17503Orientation.signs 8 0x9280824084204296906292a14281908140814251803164802180)) = box17503_5_gram659_run0 := by decide +kernel

private def box17503_5_gram659_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram659_run0.bind (run row17503Orientation.signs 5 0x92808240842042969062))).map Grid.toRows)
private def box17503_5_gram659_run8 : Option (Grid 11) := box17503_5_gram659_run8Rows.map Grid.ofRows
private theorem box17503_5_gram659_run8_eq : (box17503_5_gram659_run0.bind (run row17503Orientation.signs 5 0x92808240842042969062)) = box17503_5_gram659_run8 := by decide +kernel

private theorem box17503_5_gram659_run : box17503_5_gram658_left.bind (run row17503Orientation.signs 13 0x9280824084204296906292a14281908140814251803164802180) = box17503_5_gram659_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x9280824084204296906292a14281908140814251803164802180 box17503_5_gram659_run0_eq (box17503_5_gram659_run8_eq)

def box17503_5_gram659 : Tree 11 := .close 13 0x9280824084204296906292a14281908140814251803164802180
private theorem box17503_5_gram659_checked : box17503_5_gram659.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram658_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram659_run (by decide +kernel)

private def box17503_5_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram658_right.bind (run row17503Orientation.signs 8 0x7261725121808240213032a961a975a891a851984296619495a392a3718387a184a1a981a381938180316480))).map Grid.toRows)
private def box17503_5_gram660_run0 : Option (Grid 11) := box17503_5_gram660_run0Rows.map Grid.ofRows
private theorem box17503_5_gram660_run0_eq : (box17503_5_gram658_right.bind (run row17503Orientation.signs 8 0x7261725121808240213032a961a975a891a851984296619495a392a3718387a184a1a981a381938180316480)) = box17503_5_gram660_run0 := by decide +kernel

private def box17503_5_gram660_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram660_run0.bind (run row17503Orientation.signs 8 0x7261725121808240213032a961a975a891a851984296619495a392a3))).map Grid.toRows)
private def box17503_5_gram660_run8 : Option (Grid 11) := box17503_5_gram660_run8Rows.map Grid.ofRows
private theorem box17503_5_gram660_run8_eq : (box17503_5_gram660_run0.bind (run row17503Orientation.signs 8 0x7261725121808240213032a961a975a891a851984296619495a392a3)) = box17503_5_gram660_run8 := by decide +kernel

private def box17503_5_gram660_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram660_run8.bind (run row17503Orientation.signs 6 0x7261725121808240213032a9))).map Grid.toRows)
private def box17503_5_gram660_run16 : Option (Grid 11) := box17503_5_gram660_run16Rows.map Grid.ofRows
private theorem box17503_5_gram660_run16_eq : (box17503_5_gram660_run8.bind (run row17503Orientation.signs 6 0x7261725121808240213032a9)) = box17503_5_gram660_run16 := by decide +kernel

private theorem box17503_5_gram660_run : box17503_5_gram658_right.bind (run row17503Orientation.signs 22 0x7261725121808240213032a961a975a891a851984296619495a392a3718387a184a1a981a381938180316480) = box17503_5_gram660_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x7261725121808240213032a961a975a891a851984296619495a392a3718387a184a1a981a381938180316480 box17503_5_gram660_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x7261725121808240213032a961a975a891a851984296619495a392a3 box17503_5_gram660_run8_eq (box17503_5_gram660_run16_eq))

def box17503_5_gram660 : Tree 11 := .close 22 0x7261725121808240213032a961a975a891a851984296619495a392a3718387a184a1a981a381938180316480
private theorem box17503_5_gram660_checked : box17503_5_gram660.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram658_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram660_run (by decide +kernel)

def box17503_5_gram658 : Tree 11 := .split 20 0x6084867161944251648054a186715198619495a39381903153a864a991a4718387a184a1a371a941 1 8 (114073159164732) box17503_5_gram659 box17503_5_gram660
private theorem box17503_5_gram658_checked : box17503_5_gram658.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram657_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram658_run box17503_5_gram658_left_eq box17503_5_gram658_right_eq box17503_5_gram659_checked box17503_5_gram660_checked

private def box17503_5_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram657_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_5_gram661_run0 : Option (Grid 11) := box17503_5_gram661_run0Rows.map Grid.ofRows
private theorem box17503_5_gram661_run0_eq : (box17503_5_gram657_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_5_gram661_run0 := by decide +kernel

private theorem box17503_5_gram661_run : box17503_5_gram657_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_5_gram661_run0 :=
  box17503_5_gram661_run0_eq

def box17503_5_gram661 : Tree 11 := .close 1 0x91a8
private theorem box17503_5_gram661_checked : box17503_5_gram661.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram657_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram661_run (by decide +kernel)

def box17503_5_gram657 : Tree 11 := .split 3 0xa28582a5a285 1 10 (170739105694154) box17503_5_gram658 box17503_5_gram661
private theorem box17503_5_gram657_checked : box17503_5_gram657.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram655_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram657_run box17503_5_gram657_left_eq box17503_5_gram657_right_eq box17503_5_gram658_checked box17503_5_gram661_checked

def box17503_5_gram655 : Tree 11 := .split 2 0x40818031 8 10 (-171261116067001) box17503_5_gram656 box17503_5_gram657
private theorem box17503_5_gram655_checked : box17503_5_gram655.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram654_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram655_run box17503_5_gram655_left_eq box17503_5_gram655_right_eq box17503_5_gram656_checked box17503_5_gram657_checked

private def box17503_5_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram654_right.bind (run row17503Orientation.signs 1 0xa981))).map Grid.toRows)
private def box17503_5_gram662_run0 : Option (Grid 11) := box17503_5_gram662_run0Rows.map Grid.ofRows
private theorem box17503_5_gram662_run0_eq : (box17503_5_gram654_right.bind (run row17503Orientation.signs 1 0xa981)) = box17503_5_gram662_run0 := by decide +kernel

private theorem box17503_5_gram662_run : box17503_5_gram654_right.bind (run row17503Orientation.signs 1 0xa981) = box17503_5_gram662_run0 :=
  box17503_5_gram662_run0_eq

def box17503_5_gram662 : Tree 11 := .close 1 0xa981
private theorem box17503_5_gram662_checked : box17503_5_gram662.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram654_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram662_run (by decide +kernel)

def box17503_5_gram654 : Tree 11 := .split 8 0x84a981a991a4a194a94191a891a4a981 1 8 (130259178109529) box17503_5_gram655 box17503_5_gram662
theorem box17503_5_gram654_checked : box17503_5_gram654.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram653_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram654_run box17503_5_gram654_left_eq box17503_5_gram654_right_eq box17503_5_gram655_checked box17503_5_gram662_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
