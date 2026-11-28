module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_7_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram877_right.bind (run row27686Orientation.signs 6 0x54a1a17575a375a1a451a351))).map Grid.toRows)
private def box27686_7_gram949_run0 : Option (Grid 12) := box27686_7_gram949_run0Rows.map Grid.ofRows
private theorem box27686_7_gram949_run0_eq : (box27686_7_gram877_right.bind (run row27686Orientation.signs 6 0x54a1a17575a375a1a451a351)) = box27686_7_gram949_run0 := by decide +kernel

private theorem box27686_7_gram949_run : box27686_7_gram877_right.bind (run row27686Orientation.signs 6 0x54a1a17575a375a1a451a351) = box27686_7_gram949_run0 :=
  box27686_7_gram949_run0_eq

private def box27686_7_gram949_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram949_run0 0 0 3 7 (84636757684777) false).map Grid.toRows)
private def box27686_7_gram949_left : Option (Grid 12) := box27686_7_gram949_leftRows.map Grid.ofRows
private theorem box27686_7_gram949_left_eq : splitChild? row27686Orientation.signs box27686_7_gram949_run0 0 0 3 7 (84636757684777) false = box27686_7_gram949_left := by decide +kernel

private def box27686_7_gram949_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram949_run0 0 0 3 7 (84636757684777) true).map Grid.toRows)
private def box27686_7_gram949_right : Option (Grid 12) := box27686_7_gram949_rightRows.map Grid.ofRows
private theorem box27686_7_gram949_right_eq : splitChild? row27686Orientation.signs box27686_7_gram949_run0 0 0 3 7 (84636757684777) true = box27686_7_gram949_right := by decide +kernel

private def box27686_7_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram949_left.bind (run row27686Orientation.signs 11 0xa27332a0a27332a0a273a072a0317031327071a57031))).map Grid.toRows)
private def box27686_7_gram950_run0 : Option (Grid 12) := box27686_7_gram950_run0Rows.map Grid.ofRows
private theorem box27686_7_gram950_run0_eq : (box27686_7_gram949_left.bind (run row27686Orientation.signs 11 0xa27332a0a27332a0a273a072a0317031327071a57031)) = box27686_7_gram950_run0 := by decide +kernel

private theorem box27686_7_gram950_run : box27686_7_gram949_left.bind (run row27686Orientation.signs 11 0xa27332a0a27332a0a273a072a0317031327071a57031) = box27686_7_gram950_run0 :=
  box27686_7_gram950_run0_eq

private def box27686_7_gram950_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram950_run0 0 0 1 7 (-43367202357524) false).map Grid.toRows)
private def box27686_7_gram950_left : Option (Grid 12) := box27686_7_gram950_leftRows.map Grid.ofRows
private theorem box27686_7_gram950_left_eq : splitChild? row27686Orientation.signs box27686_7_gram950_run0 0 0 1 7 (-43367202357524) false = box27686_7_gram950_left := by decide +kernel

private def box27686_7_gram950_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram950_run0 0 0 1 7 (-43367202357524) true).map Grid.toRows)
private def box27686_7_gram950_right : Option (Grid 12) := box27686_7_gram950_rightRows.map Grid.ofRows
private theorem box27686_7_gram950_right_eq : splitChild? row27686Orientation.signs box27686_7_gram950_run0 0 0 1 7 (-43367202357524) true = box27686_7_gram950_right := by decide +kernel

private def box27686_7_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram950_left.bind (run row27686Orientation.signs 4 0x32a0a072a3717031))).map Grid.toRows)
private def box27686_7_gram951_run0 : Option (Grid 12) := box27686_7_gram951_run0Rows.map Grid.ofRows
private theorem box27686_7_gram951_run0_eq : (box27686_7_gram950_left.bind (run row27686Orientation.signs 4 0x32a0a072a3717031)) = box27686_7_gram951_run0 := by decide +kernel

private theorem box27686_7_gram951_run : box27686_7_gram950_left.bind (run row27686Orientation.signs 4 0x32a0a072a3717031) = box27686_7_gram951_run0 :=
  box27686_7_gram951_run0_eq

private def box27686_7_gram951_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram951_run0 0 0 1 10 (172854031650631) false).map Grid.toRows)
private def box27686_7_gram951_left : Option (Grid 12) := box27686_7_gram951_leftRows.map Grid.ofRows
private theorem box27686_7_gram951_left_eq : splitChild? row27686Orientation.signs box27686_7_gram951_run0 0 0 1 10 (172854031650631) false = box27686_7_gram951_left := by decide +kernel

private def box27686_7_gram951_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram951_run0 0 0 1 10 (172854031650631) true).map Grid.toRows)
private def box27686_7_gram951_right : Option (Grid 12) := box27686_7_gram951_rightRows.map Grid.ofRows
private theorem box27686_7_gram951_right_eq : splitChild? row27686Orientation.signs box27686_7_gram951_run0 0 0 1 10 (172854031650631) true = box27686_7_gram951_right := by decide +kernel

private def box27686_7_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram951_left.bind (run row27686Orientation.signs 12 0x32a0a27332a0a273a051503132a0a2735073537161a575a1))).map Grid.toRows)
private def box27686_7_gram952_run0 : Option (Grid 12) := box27686_7_gram952_run0Rows.map Grid.ofRows
private theorem box27686_7_gram952_run0_eq : (box27686_7_gram951_left.bind (run row27686Orientation.signs 12 0x32a0a27332a0a273a051503132a0a2735073537161a575a1)) = box27686_7_gram952_run0 := by decide +kernel

private theorem box27686_7_gram952_run : box27686_7_gram951_left.bind (run row27686Orientation.signs 12 0x32a0a27332a0a273a051503132a0a2735073537161a575a1) = box27686_7_gram952_run0 :=
  box27686_7_gram952_run0_eq

private def box27686_7_gram952_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram952_run0 0 0 3 7 (72573870776630) false).map Grid.toRows)
private def box27686_7_gram952_left : Option (Grid 12) := box27686_7_gram952_leftRows.map Grid.ofRows
private theorem box27686_7_gram952_left_eq : splitChild? row27686Orientation.signs box27686_7_gram952_run0 0 0 3 7 (72573870776630) false = box27686_7_gram952_left := by decide +kernel

private def box27686_7_gram952_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram952_run0 0 0 3 7 (72573870776630) true).map Grid.toRows)
private def box27686_7_gram952_right : Option (Grid 12) := box27686_7_gram952_rightRows.map Grid.ofRows
private theorem box27686_7_gram952_right_eq : splitChild? row27686Orientation.signs box27686_7_gram952_run0 0 0 3 7 (72573870776630) true = box27686_7_gram952_right := by decide +kernel

private def box27686_7_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram952_left.bind (run row27686Orientation.signs 32 0x21868675617587a385a375a382a381a371a321a38573a2738273a37282a17621a3212130321032a721a761a587a3a273a372a621a32132a02130321032a721a7a2732173a072a3717031))).map Grid.toRows)
private def box27686_7_gram953_run0 : Option (Grid 12) := box27686_7_gram953_run0Rows.map Grid.ofRows
private theorem box27686_7_gram953_run0_eq : (box27686_7_gram952_left.bind (run row27686Orientation.signs 32 0x21868675617587a385a375a382a381a371a321a38573a2738273a37282a17621a3212130321032a721a761a587a3a273a372a621a32132a02130321032a721a7a2732173a072a3717031)) = box27686_7_gram953_run0 := by decide +kernel

private def box27686_7_gram953_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram953_run0.bind (run row27686Orientation.signs 5 0x21868675617587a385a3))).map Grid.toRows)
private def box27686_7_gram953_run32 : Option (Grid 12) := box27686_7_gram953_run32Rows.map Grid.ofRows
private theorem box27686_7_gram953_run32_eq : (box27686_7_gram953_run0.bind (run row27686Orientation.signs 5 0x21868675617587a385a3)) = box27686_7_gram953_run32 := by decide +kernel

private theorem box27686_7_gram953_run : box27686_7_gram952_left.bind (run row27686Orientation.signs 37 0x21868675617587a385a375a382a381a371a321a38573a2738273a37282a17621a3212130321032a721a761a587a3a273a372a621a32132a02130321032a721a7a2732173a072a3717031) = box27686_7_gram953_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x21868675617587a385a375a382a381a371a321a38573a2738273a37282a17621a3212130321032a721a761a587a3a273a372a621a32132a02130321032a721a7a2732173a072a3717031 box27686_7_gram953_run0_eq (box27686_7_gram953_run32_eq)

def box27686_7_gram953 : Tree 12 := .close 37 0x21868675617587a385a375a382a381a371a321a38573a2738273a37282a17621a3212130321032a721a761a587a3a273a372a621a32132a02130321032a721a7a2732173a072a3717031
private theorem box27686_7_gram953_checked : box27686_7_gram953.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram952_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram953_run (by decide +kernel)

private def box27686_7_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram952_right.bind (run row27686Orientation.signs 8 0x321021a7a273a3723271213032a7a371))).map Grid.toRows)
private def box27686_7_gram954_run0 : Option (Grid 12) := box27686_7_gram954_run0Rows.map Grid.ofRows
private theorem box27686_7_gram954_run0_eq : (box27686_7_gram952_right.bind (run row27686Orientation.signs 8 0x321021a7a273a3723271213032a7a371)) = box27686_7_gram954_run0 := by decide +kernel

private theorem box27686_7_gram954_run : box27686_7_gram952_right.bind (run row27686Orientation.signs 8 0x321021a7a273a3723271213032a7a371) = box27686_7_gram954_run0 :=
  box27686_7_gram954_run0_eq

def box27686_7_gram954 : Tree 12 := .close 8 0x321021a7a273a3723271213032a7a371
private theorem box27686_7_gram954_checked : box27686_7_gram954.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram952_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram954_run (by decide +kernel)

def box27686_7_gram952 : Tree 12 := .split 12 0x32a0a27332a0a273a051503132a0a2735073537161a575a1 3 7 (72573870776630) box27686_7_gram953 box27686_7_gram954
private theorem box27686_7_gram952_checked : box27686_7_gram952.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram951_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram952_run box27686_7_gram952_left_eq box27686_7_gram952_right_eq box27686_7_gram953_checked box27686_7_gram954_checked

private def box27686_7_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram951_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371))).map Grid.toRows)
private def box27686_7_gram955_run0 : Option (Grid 12) := box27686_7_gram955_run0Rows.map Grid.ofRows
private theorem box27686_7_gram955_run0_eq : (box27686_7_gram951_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371)) = box27686_7_gram955_run0 := by decide +kernel

private theorem box27686_7_gram955_run : box27686_7_gram951_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371) = box27686_7_gram955_run0 :=
  box27686_7_gram955_run0_eq

def box27686_7_gram955 : Tree 12 := .close 5 0x312032a721a7a273a371
private theorem box27686_7_gram955_checked : box27686_7_gram955.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram951_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram955_run (by decide +kernel)

def box27686_7_gram951 : Tree 12 := .split 4 0x32a0a072a3717031 1 10 (172854031650631) box27686_7_gram952 box27686_7_gram955
private theorem box27686_7_gram951_checked : box27686_7_gram951.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram950_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram951_run box27686_7_gram951_left_eq box27686_7_gram951_right_eq box27686_7_gram952_checked box27686_7_gram955_checked

private def box27686_7_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram950_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a37132a0))).map Grid.toRows)
private def box27686_7_gram956_run0 : Option (Grid 12) := box27686_7_gram956_run0Rows.map Grid.ofRows
private theorem box27686_7_gram956_run0_eq : (box27686_7_gram950_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a37132a0)) = box27686_7_gram956_run0 := by decide +kernel

private theorem box27686_7_gram956_run : box27686_7_gram950_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a37132a0) = box27686_7_gram956_run0 :=
  box27686_7_gram956_run0_eq

def box27686_7_gram956 : Tree 12 := .close 6 0x312032a721a7a273a37132a0
private theorem box27686_7_gram956_checked : box27686_7_gram956.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram950_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram956_run (by decide +kernel)

def box27686_7_gram950 : Tree 12 := .split 11 0xa27332a0a27332a0a273a072a0317031327071a57031 1 7 (-43367202357524) box27686_7_gram951 box27686_7_gram956
private theorem box27686_7_gram950_checked : box27686_7_gram950.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram949_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram950_run box27686_7_gram950_left_eq box27686_7_gram950_right_eq box27686_7_gram951_checked box27686_7_gram956_checked

private def box27686_7_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram949_right.bind (run row27686Orientation.signs 20 0x10a3a372321021a7a273a3722130321021a7a27332712130321032a7a3515341213043a732a7a273))).map Grid.toRows)
private def box27686_7_gram957_run0 : Option (Grid 12) := box27686_7_gram957_run0Rows.map Grid.ofRows
private theorem box27686_7_gram957_run0_eq : (box27686_7_gram949_right.bind (run row27686Orientation.signs 20 0x10a3a372321021a7a273a3722130321021a7a27332712130321032a7a3515341213043a732a7a273)) = box27686_7_gram957_run0 := by decide +kernel

private theorem box27686_7_gram957_run : box27686_7_gram949_right.bind (run row27686Orientation.signs 20 0x10a3a372321021a7a273a3722130321021a7a27332712130321032a7a3515341213043a732a7a273) = box27686_7_gram957_run0 :=
  box27686_7_gram957_run0_eq

def box27686_7_gram957 : Tree 12 := .close 20 0x10a3a372321021a7a273a3722130321021a7a27332712130321032a7a3515341213043a732a7a273
private theorem box27686_7_gram957_checked : box27686_7_gram957.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram949_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram957_run (by decide +kernel)

def box27686_7_gram949 : Tree 12 := .split 6 0x54a1a17575a375a1a451a351 3 7 (84636757684777) box27686_7_gram950 box27686_7_gram957
theorem box27686_7_gram949_checked : box27686_7_gram949.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram877_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram949_run box27686_7_gram949_left_eq box27686_7_gram949_right_eq box27686_7_gram950_checked box27686_7_gram957_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
