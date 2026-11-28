module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram164_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_13_gram165_run0 : Option (Grid 11) := box17503_13_gram165_run0Rows.map Grid.ofRows
private theorem box17503_13_gram165_run0_eq : (box17503_13_gram164_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_13_gram165_run0 := by decide +kernel

private theorem box17503_13_gram165_run : box17503_13_gram164_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_13_gram165_run0 :=
  box17503_13_gram165_run0_eq

private def box17503_13_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram165_run0 0 0 8 10 (-175480232555113) false).map Grid.toRows)
private def box17503_13_gram165_left : Option (Grid 11) := box17503_13_gram165_leftRows.map Grid.ofRows
private theorem box17503_13_gram165_left_eq : splitChild? row17503Orientation.signs box17503_13_gram165_run0 0 0 8 10 (-175480232555113) false = box17503_13_gram165_left := by decide +kernel

private def box17503_13_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram165_run0 0 0 8 10 (-175480232555113) true).map Grid.toRows)
private def box17503_13_gram165_right : Option (Grid 11) := box17503_13_gram165_rightRows.map Grid.ofRows
private theorem box17503_13_gram165_right_eq : splitChild? row17503Orientation.signs box17503_13_gram165_run0 0 0 8 10 (-175480232555113) true = box17503_13_gram165_right := by decide +kernel

private theorem box17503_13_gram166_run : box17503_13_gram165_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram165_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram165_left

private def box17503_13_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram165_left 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram166_left : Option (Grid 11) := box17503_13_gram166_leftRows.map Grid.ofRows
private theorem box17503_13_gram166_left_eq : splitChild? row17503Orientation.signs box17503_13_gram165_left 0 0 1 8 (128102879811978) false = box17503_13_gram166_left := by decide +kernel

private def box17503_13_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram165_left 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram166_right : Option (Grid 11) := box17503_13_gram166_rightRows.map Grid.ofRows
private theorem box17503_13_gram166_right_eq : splitChild? row17503Orientation.signs box17503_13_gram165_left 0 0 1 8 (128102879811978) true = box17503_13_gram166_right := by decide +kernel

private def box17503_13_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram166_left.bind (run row17503Orientation.signs 8 0x908190a1a0419041a984918484a1a08140818031))).map Grid.toRows)
private def box17503_13_gram167_run0 : Option (Grid 11) := box17503_13_gram167_run0Rows.map Grid.ofRows
private theorem box17503_13_gram167_run0_eq : (box17503_13_gram166_left.bind (run row17503Orientation.signs 8 0x908190a1a0419041a984918484a1a08140818031)) = box17503_13_gram167_run0 := by decide +kernel

private def box17503_13_gram167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram167_run0.bind (run row17503Orientation.signs 2 0x908190a1))).map Grid.toRows)
private def box17503_13_gram167_run8 : Option (Grid 11) := box17503_13_gram167_run8Rows.map Grid.ofRows
private theorem box17503_13_gram167_run8_eq : (box17503_13_gram167_run0.bind (run row17503Orientation.signs 2 0x908190a1)) = box17503_13_gram167_run8 := by decide +kernel

private theorem box17503_13_gram167_run : box17503_13_gram166_left.bind (run row17503Orientation.signs 10 0x908190a1a0419041a984918484a1a08140818031) = box17503_13_gram167_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x908190a1a0419041a984918484a1a08140818031 box17503_13_gram167_run0_eq (box17503_13_gram167_run8_eq)

private def box17503_13_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram167_run8 0 0 1 10 (64079977208826) false).map Grid.toRows)
private def box17503_13_gram167_left : Option (Grid 11) := box17503_13_gram167_leftRows.map Grid.ofRows
private theorem box17503_13_gram167_left_eq : splitChild? row17503Orientation.signs box17503_13_gram167_run8 0 0 1 10 (64079977208826) false = box17503_13_gram167_left := by decide +kernel

private def box17503_13_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram167_run8 0 0 1 10 (64079977208826) true).map Grid.toRows)
private def box17503_13_gram167_right : Option (Grid 11) := box17503_13_gram167_rightRows.map Grid.ofRows
private theorem box17503_13_gram167_right_eq : splitChild? row17503Orientation.signs box17503_13_gram167_run8 0 0 1 10 (64079977208826) true = box17503_13_gram167_right := by decide +kernel

private def box17503_13_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram167_left.bind (run row17503Orientation.signs 8 0x6194518364a953a897a1a980a310908484a1))).map Grid.toRows)
private def box17503_13_gram168_run0 : Option (Grid 11) := box17503_13_gram168_run0Rows.map Grid.ofRows
private theorem box17503_13_gram168_run0_eq : (box17503_13_gram167_left.bind (run row17503Orientation.signs 8 0x6194518364a953a897a1a980a310908484a1)) = box17503_13_gram168_run0 := by decide +kernel

private def box17503_13_gram168_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram168_run0.bind (run row17503Orientation.signs 1 0x6194))).map Grid.toRows)
private def box17503_13_gram168_run8 : Option (Grid 11) := box17503_13_gram168_run8Rows.map Grid.ofRows
private theorem box17503_13_gram168_run8_eq : (box17503_13_gram168_run0.bind (run row17503Orientation.signs 1 0x6194)) = box17503_13_gram168_run8 := by decide +kernel

private theorem box17503_13_gram168_run : box17503_13_gram167_left.bind (run row17503Orientation.signs 9 0x6194518364a953a897a1a980a310908484a1) = box17503_13_gram168_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x6194518364a953a897a1a980a310908484a1 box17503_13_gram168_run0_eq (box17503_13_gram168_run8_eq)

private def box17503_13_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram168_run8 0 0 8 10 (-187858038704700) false).map Grid.toRows)
private def box17503_13_gram168_left : Option (Grid 11) := box17503_13_gram168_leftRows.map Grid.ofRows
private theorem box17503_13_gram168_left_eq : splitChild? row17503Orientation.signs box17503_13_gram168_run8 0 0 8 10 (-187858038704700) false = box17503_13_gram168_left := by decide +kernel

private def box17503_13_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram168_run8 0 0 8 10 (-187858038704700) true).map Grid.toRows)
private def box17503_13_gram168_right : Option (Grid 11) := box17503_13_gram168_rightRows.map Grid.ofRows
private theorem box17503_13_gram168_right_eq : splitChild? row17503Orientation.signs box17503_13_gram168_run8 0 0 8 10 (-187858038704700) true = box17503_13_gram168_right := by decide +kernel

private def box17503_13_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram168_left.bind (run row17503Orientation.signs 8 0x605265a160a1a67161a9a671a98061a991a851a850a8a697a081a980))).map Grid.toRows)
private def box17503_13_gram169_run0 : Option (Grid 11) := box17503_13_gram169_run0Rows.map Grid.ofRows
private theorem box17503_13_gram169_run0_eq : (box17503_13_gram168_left.bind (run row17503Orientation.signs 8 0x605265a160a1a67161a9a671a98061a991a851a850a8a697a081a980)) = box17503_13_gram169_run0 := by decide +kernel

private def box17503_13_gram169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram169_run0.bind (run row17503Orientation.signs 6 0x605265a160a1a67161a9a671))).map Grid.toRows)
private def box17503_13_gram169_run8 : Option (Grid 11) := box17503_13_gram169_run8Rows.map Grid.ofRows
private theorem box17503_13_gram169_run8_eq : (box17503_13_gram169_run0.bind (run row17503Orientation.signs 6 0x605265a160a1a67161a9a671)) = box17503_13_gram169_run8 := by decide +kernel

private theorem box17503_13_gram169_run : box17503_13_gram168_left.bind (run row17503Orientation.signs 14 0x605265a160a1a67161a9a671a98061a991a851a850a8a697a081a980) = box17503_13_gram169_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x605265a160a1a67161a9a671a98061a991a851a850a8a697a081a980 box17503_13_gram169_run0_eq (box17503_13_gram169_run8_eq)

def box17503_13_gram169 : Tree 11 := .close 14 0x605265a160a1a67161a9a671a98061a991a851a850a8a697a081a980
private theorem box17503_13_gram169_checked : box17503_13_gram169.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram168_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram169_run (by decide +kernel)

private def box17503_13_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram168_right.bind (run row17503Orientation.signs 2 0x51a887a1))).map Grid.toRows)
private def box17503_13_gram170_run0 : Option (Grid 11) := box17503_13_gram170_run0Rows.map Grid.ofRows
private theorem box17503_13_gram170_run0_eq : (box17503_13_gram168_right.bind (run row17503Orientation.signs 2 0x51a887a1)) = box17503_13_gram170_run0 := by decide +kernel

private theorem box17503_13_gram170_run : box17503_13_gram168_right.bind (run row17503Orientation.signs 2 0x51a887a1) = box17503_13_gram170_run0 :=
  box17503_13_gram170_run0_eq

private def box17503_13_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram170_run0 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram170_left : Option (Grid 11) := box17503_13_gram170_leftRows.map Grid.ofRows
private theorem box17503_13_gram170_left_eq : splitChild? row17503Orientation.signs box17503_13_gram170_run0 0 0 1 8 (116080718971593) false = box17503_13_gram170_left := by decide +kernel

private def box17503_13_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram170_run0 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram170_right : Option (Grid 11) := box17503_13_gram170_rightRows.map Grid.ofRows
private theorem box17503_13_gram170_right_eq : splitChild? row17503Orientation.signs box17503_13_gram170_run0 0 0 1 8 (116080718971593) true = box17503_13_gram170_right := by decide +kernel

private def box17503_13_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram170_left.bind (run row17503Orientation.signs 7 0x927692a172a1a2818271a2512180))).map Grid.toRows)
private def box17503_13_gram171_run0 : Option (Grid 11) := box17503_13_gram171_run0Rows.map Grid.ofRows
private theorem box17503_13_gram171_run0_eq : (box17503_13_gram170_left.bind (run row17503Orientation.signs 7 0x927692a172a1a2818271a2512180)) = box17503_13_gram171_run0 := by decide +kernel

private theorem box17503_13_gram171_run : box17503_13_gram170_left.bind (run row17503Orientation.signs 7 0x927692a172a1a2818271a2512180) = box17503_13_gram171_run0 :=
  box17503_13_gram171_run0_eq

def box17503_13_gram171 : Tree 11 := .close 7 0x927692a172a1a2818271a2512180
private theorem box17503_13_gram171_checked : box17503_13_gram171.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram170_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram171_run (by decide +kernel)

private def box17503_13_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram170_right.bind (run row17503Orientation.signs 8 0x927692a172a1a2512180215051a850a8a0818031))).map Grid.toRows)
private def box17503_13_gram172_run0 : Option (Grid 11) := box17503_13_gram172_run0Rows.map Grid.ofRows
private theorem box17503_13_gram172_run0_eq : (box17503_13_gram170_right.bind (run row17503Orientation.signs 8 0x927692a172a1a2512180215051a850a8a0818031)) = box17503_13_gram172_run0 := by decide +kernel

private def box17503_13_gram172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram172_run0.bind (run row17503Orientation.signs 2 0x927692a1))).map Grid.toRows)
private def box17503_13_gram172_run8 : Option (Grid 11) := box17503_13_gram172_run8Rows.map Grid.ofRows
private theorem box17503_13_gram172_run8_eq : (box17503_13_gram172_run0.bind (run row17503Orientation.signs 2 0x927692a1)) = box17503_13_gram172_run8 := by decide +kernel

private theorem box17503_13_gram172_run : box17503_13_gram170_right.bind (run row17503Orientation.signs 10 0x927692a172a1a2512180215051a850a8a0818031) = box17503_13_gram172_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x927692a172a1a2512180215051a850a8a0818031 box17503_13_gram172_run0_eq (box17503_13_gram172_run8_eq)

def box17503_13_gram172 : Tree 11 := .close 10 0x927692a172a1a2512180215051a850a8a0818031
private theorem box17503_13_gram172_checked : box17503_13_gram172.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram170_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram172_run (by decide +kernel)

def box17503_13_gram170 : Tree 11 := .split 2 0x51a887a1 1 8 (116080718971593) box17503_13_gram171 box17503_13_gram172
private theorem box17503_13_gram170_checked : box17503_13_gram170.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram168_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram170_run box17503_13_gram170_left_eq box17503_13_gram170_right_eq box17503_13_gram171_checked box17503_13_gram172_checked

def box17503_13_gram168 : Tree 11 := .split 9 0x6194518364a953a897a1a980a310908484a1 8 10 (-187858038704700) box17503_13_gram169 box17503_13_gram170
private theorem box17503_13_gram168_checked : box17503_13_gram168.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram167_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram168_run box17503_13_gram168_left_eq box17503_13_gram168_right_eq box17503_13_gram169_checked box17503_13_gram170_checked

private def box17503_13_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram167_right.bind (run row17503Orientation.signs 8 0x6194518364a953a8a980a31097a1a081))).map Grid.toRows)
private def box17503_13_gram173_run0 : Option (Grid 11) := box17503_13_gram173_run0Rows.map Grid.ofRows
private theorem box17503_13_gram173_run0_eq : (box17503_13_gram167_right.bind (run row17503Orientation.signs 8 0x6194518364a953a8a980a31097a1a081)) = box17503_13_gram173_run0 := by decide +kernel

private theorem box17503_13_gram173_run : box17503_13_gram167_right.bind (run row17503Orientation.signs 8 0x6194518364a953a8a980a31097a1a081) = box17503_13_gram173_run0 :=
  box17503_13_gram173_run0_eq

private def box17503_13_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram173_run0 0 0 8 10 (-187858038704700) false).map Grid.toRows)
private def box17503_13_gram173_left : Option (Grid 11) := box17503_13_gram173_leftRows.map Grid.ofRows
private theorem box17503_13_gram173_left_eq : splitChild? row17503Orientation.signs box17503_13_gram173_run0 0 0 8 10 (-187858038704700) false = box17503_13_gram173_left := by decide +kernel

private def box17503_13_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram173_run0 0 0 8 10 (-187858038704700) true).map Grid.toRows)
private def box17503_13_gram173_right : Option (Grid 11) := box17503_13_gram173_rightRows.map Grid.ofRows
private theorem box17503_13_gram173_right_eq : splitChild? row17503Orientation.signs box17503_13_gram173_run0 0 0 8 10 (-187858038704700) true = box17503_13_gram173_right := by decide +kernel

private def box17503_13_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram173_left.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a95183a67161a9a671a98061a953a891a851a850a8a697a381a081a980))).map Grid.toRows)
private def box17503_13_gram174_run0 : Option (Grid 11) := box17503_13_gram174_run0Rows.map Grid.ofRows
private theorem box17503_13_gram174_run0_eq : (box17503_13_gram173_left.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a95183a67161a9a671a98061a953a891a851a850a8a697a381a081a980)) = box17503_13_gram174_run0 := by decide +kernel

private def box17503_13_gram174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram174_run0.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a95183a67161a9a671a98061a9))).map Grid.toRows)
private def box17503_13_gram174_run8 : Option (Grid 11) := box17503_13_gram174_run8Rows.map Grid.ofRows
private theorem box17503_13_gram174_run8_eq : (box17503_13_gram174_run0.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a95183a67161a9a671a98061a9)) = box17503_13_gram174_run8 := by decide +kernel

private def box17503_13_gram174_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram174_run8.bind (run row17503Orientation.signs 4 0xa085506265a160a1))).map Grid.toRows)
private def box17503_13_gram174_run16 : Option (Grid 11) := box17503_13_gram174_run16Rows.map Grid.ofRows
private theorem box17503_13_gram174_run16_eq : (box17503_13_gram174_run8.bind (run row17503Orientation.signs 4 0xa085506265a160a1)) = box17503_13_gram174_run16 := by decide +kernel

private theorem box17503_13_gram174_run : box17503_13_gram173_left.bind (run row17503Orientation.signs 20 0xa085506265a160a1a67161a95183a67161a9a671a98061a953a891a851a850a8a697a381a081a980) = box17503_13_gram174_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa085506265a160a1a67161a95183a67161a9a671a98061a953a891a851a850a8a697a381a081a980 box17503_13_gram174_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa085506265a160a1a67161a95183a67161a9a671a98061a9 box17503_13_gram174_run8_eq (box17503_13_gram174_run16_eq))

def box17503_13_gram174 : Tree 11 := .close 20 0xa085506265a160a1a67161a95183a67161a9a671a98061a953a891a851a850a8a697a381a081a980
private theorem box17503_13_gram174_checked : box17503_13_gram174.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram173_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram174_run (by decide +kernel)

private def box17503_13_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram173_right.bind (run row17503Orientation.signs 1 0x51a8))).map Grid.toRows)
private def box17503_13_gram175_run0 : Option (Grid 11) := box17503_13_gram175_run0Rows.map Grid.ofRows
private theorem box17503_13_gram175_run0_eq : (box17503_13_gram173_right.bind (run row17503Orientation.signs 1 0x51a8)) = box17503_13_gram175_run0 := by decide +kernel

private theorem box17503_13_gram175_run : box17503_13_gram173_right.bind (run row17503Orientation.signs 1 0x51a8) = box17503_13_gram175_run0 :=
  box17503_13_gram175_run0_eq

private def box17503_13_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram175_run0 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram175_left : Option (Grid 11) := box17503_13_gram175_leftRows.map Grid.ofRows
private theorem box17503_13_gram175_left_eq : splitChild? row17503Orientation.signs box17503_13_gram175_run0 0 0 1 8 (116080718971593) false = box17503_13_gram175_left := by decide +kernel

private def box17503_13_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram175_run0 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram175_right : Option (Grid 11) := box17503_13_gram175_rightRows.map Grid.ofRows
private theorem box17503_13_gram175_right_eq : splitChild? row17503Orientation.signs box17503_13_gram175_run0 0 0 1 8 (116080718971593) true = box17503_13_gram175_right := by decide +kernel

private def box17503_13_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram175_left.bind (run row17503Orientation.signs 7 0x21a77296a28592a182a1a2512180))).map Grid.toRows)
private def box17503_13_gram176_run0 : Option (Grid 11) := box17503_13_gram176_run0Rows.map Grid.ofRows
private theorem box17503_13_gram176_run0_eq : (box17503_13_gram175_left.bind (run row17503Orientation.signs 7 0x21a77296a28592a182a1a2512180)) = box17503_13_gram176_run0 := by decide +kernel

private theorem box17503_13_gram176_run : box17503_13_gram175_left.bind (run row17503Orientation.signs 7 0x21a77296a28592a182a1a2512180) = box17503_13_gram176_run0 :=
  box17503_13_gram176_run0_eq

def box17503_13_gram176 : Tree 11 := .close 7 0x21a77296a28592a182a1a2512180
private theorem box17503_13_gram176_checked : box17503_13_gram176.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram175_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram176_run (by decide +kernel)

private def box17503_13_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram175_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a1a2512180215051a850a8a0818031))).map Grid.toRows)
private def box17503_13_gram177_run0 : Option (Grid 11) := box17503_13_gram177_run0Rows.map Grid.ofRows
private theorem box17503_13_gram177_run0_eq : (box17503_13_gram175_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a1a2512180215051a850a8a0818031)) = box17503_13_gram177_run0 := by decide +kernel

private def box17503_13_gram177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram177_run0.bind (run row17503Orientation.signs 4 0x21a77296a28592a1))).map Grid.toRows)
private def box17503_13_gram177_run8 : Option (Grid 11) := box17503_13_gram177_run8Rows.map Grid.ofRows
private theorem box17503_13_gram177_run8_eq : (box17503_13_gram177_run0.bind (run row17503Orientation.signs 4 0x21a77296a28592a1)) = box17503_13_gram177_run8 := by decide +kernel

private theorem box17503_13_gram177_run : box17503_13_gram175_right.bind (run row17503Orientation.signs 12 0x21a77296a28592a182a1a2512180215051a850a8a0818031) = box17503_13_gram177_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x21a77296a28592a182a1a2512180215051a850a8a0818031 box17503_13_gram177_run0_eq (box17503_13_gram177_run8_eq)

def box17503_13_gram177 : Tree 11 := .close 12 0x21a77296a28592a182a1a2512180215051a850a8a0818031
private theorem box17503_13_gram177_checked : box17503_13_gram177.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram175_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram177_run (by decide +kernel)

def box17503_13_gram175 : Tree 11 := .split 1 0x51a8 1 8 (116080718971593) box17503_13_gram176 box17503_13_gram177
private theorem box17503_13_gram175_checked : box17503_13_gram175.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram173_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram175_run box17503_13_gram175_left_eq box17503_13_gram175_right_eq box17503_13_gram176_checked box17503_13_gram177_checked

def box17503_13_gram173 : Tree 11 := .split 8 0x6194518364a953a8a980a31097a1a081 8 10 (-187858038704700) box17503_13_gram174 box17503_13_gram175
private theorem box17503_13_gram173_checked : box17503_13_gram173.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram167_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram173_run box17503_13_gram173_left_eq box17503_13_gram173_right_eq box17503_13_gram174_checked box17503_13_gram175_checked

def box17503_13_gram167 : Tree 11 := .split 10 0x908190a1a0419041a984918484a1a08140818031 1 10 (64079977208826) box17503_13_gram168 box17503_13_gram173
private theorem box17503_13_gram167_checked : box17503_13_gram167.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram166_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram167_run box17503_13_gram167_left_eq box17503_13_gram167_right_eq box17503_13_gram168_checked box17503_13_gram173_checked

private def box17503_13_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram166_right.bind (run row17503Orientation.signs 8 0xa9809081a041403190a14381a04191a8a984908384a19381a08140818031))).map Grid.toRows)
private def box17503_13_gram178_run0 : Option (Grid 11) := box17503_13_gram178_run0Rows.map Grid.ofRows
private theorem box17503_13_gram178_run0_eq : (box17503_13_gram166_right.bind (run row17503Orientation.signs 8 0xa9809081a041403190a14381a04191a8a984908384a19381a08140818031)) = box17503_13_gram178_run0 := by decide +kernel

private def box17503_13_gram178_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram178_run0.bind (run row17503Orientation.signs 7 0xa9809081a041403190a14381a041))).map Grid.toRows)
private def box17503_13_gram178_run8 : Option (Grid 11) := box17503_13_gram178_run8Rows.map Grid.ofRows
private theorem box17503_13_gram178_run8_eq : (box17503_13_gram178_run0.bind (run row17503Orientation.signs 7 0xa9809081a041403190a14381a041)) = box17503_13_gram178_run8 := by decide +kernel

private theorem box17503_13_gram178_run : box17503_13_gram166_right.bind (run row17503Orientation.signs 15 0xa9809081a041403190a14381a04191a8a984908384a19381a08140818031) = box17503_13_gram178_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa9809081a041403190a14381a04191a8a984908384a19381a08140818031 box17503_13_gram178_run0_eq (box17503_13_gram178_run8_eq)

private def box17503_13_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram178_run8 0 0 1 10 (64079977208826) false).map Grid.toRows)
private def box17503_13_gram178_left : Option (Grid 11) := box17503_13_gram178_leftRows.map Grid.ofRows
private theorem box17503_13_gram178_left_eq : splitChild? row17503Orientation.signs box17503_13_gram178_run8 0 0 1 10 (64079977208826) false = box17503_13_gram178_left := by decide +kernel

private def box17503_13_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram178_run8 0 0 1 10 (64079977208826) true).map Grid.toRows)
private def box17503_13_gram178_right : Option (Grid 11) := box17503_13_gram178_rightRows.map Grid.ofRows
private theorem box17503_13_gram178_right_eq : splitChild? row17503Orientation.signs box17503_13_gram178_run8 0 0 1 10 (64079977208826) true = box17503_13_gram178_right := by decide +kernel

private def box17503_13_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram178_left.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a9a67161a9a980619490a1a041403164a9a6974381a980918497a184a190a1a041))).map Grid.toRows)
private def box17503_13_gram179_run0 : Option (Grid 11) := box17503_13_gram179_run0Rows.map Grid.ofRows
private theorem box17503_13_gram179_run0_eq : (box17503_13_gram178_left.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a9a67161a9a980619490a1a041403164a9a6974381a980918497a184a190a1a041)) = box17503_13_gram179_run0 := by decide +kernel

private def box17503_13_gram179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram179_run0.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a9a67161a9a980619490a1a041403164a9))).map Grid.toRows)
private def box17503_13_gram179_run8 : Option (Grid 11) := box17503_13_gram179_run8Rows.map Grid.ofRows
private theorem box17503_13_gram179_run8_eq : (box17503_13_gram179_run0.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a9a67161a9a980619490a1a041403164a9)) = box17503_13_gram179_run8 := by decide +kernel

private def box17503_13_gram179_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram179_run8.bind (run row17503Orientation.signs 5 0x61a9a67161a9a67161a9))).map Grid.toRows)
private def box17503_13_gram179_run16 : Option (Grid 11) := box17503_13_gram179_run16Rows.map Grid.ofRows
private theorem box17503_13_gram179_run16_eq : (box17503_13_gram179_run8.bind (run row17503Orientation.signs 5 0x61a9a67161a9a67161a9)) = box17503_13_gram179_run16 := by decide +kernel

private theorem box17503_13_gram179_run : box17503_13_gram178_left.bind (run row17503Orientation.signs 21 0x61a9a67161a9a67161a9a67161a9a980619490a1a041403164a9a6974381a980918497a184a190a1a041) = box17503_13_gram179_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x61a9a67161a9a67161a9a67161a9a980619490a1a041403164a9a6974381a980918497a184a190a1a041 box17503_13_gram179_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x61a9a67161a9a67161a9a67161a9a980619490a1a041403164a9 box17503_13_gram179_run8_eq (box17503_13_gram179_run16_eq))

private def box17503_13_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram179_run16 0 0 8 10 (-187858038704700) false).map Grid.toRows)
private def box17503_13_gram179_left : Option (Grid 11) := box17503_13_gram179_leftRows.map Grid.ofRows
private theorem box17503_13_gram179_left_eq : splitChild? row17503Orientation.signs box17503_13_gram179_run16 0 0 8 10 (-187858038704700) false = box17503_13_gram179_left := by decide +kernel

private def box17503_13_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram179_run16 0 0 8 10 (-187858038704700) true).map Grid.toRows)
private def box17503_13_gram179_right : Option (Grid 11) := box17503_13_gram179_rightRows.map Grid.ofRows
private theorem box17503_13_gram179_right_eq : splitChild? row17503Orientation.signs box17503_13_gram179_run16 0 0 8 10 (-187858038704700) true = box17503_13_gram179_right := by decide +kernel

private def box17503_13_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram179_left.bind (run row17503Orientation.signs 8 0x605265a160a1a671512061a991a851a850a8))).map Grid.toRows)
private def box17503_13_gram180_run0 : Option (Grid 11) := box17503_13_gram180_run0Rows.map Grid.ofRows
private theorem box17503_13_gram180_run0_eq : (box17503_13_gram179_left.bind (run row17503Orientation.signs 8 0x605265a160a1a671512061a991a851a850a8)) = box17503_13_gram180_run0 := by decide +kernel

private def box17503_13_gram180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram180_run0.bind (run row17503Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17503_13_gram180_run8 : Option (Grid 11) := box17503_13_gram180_run8Rows.map Grid.ofRows
private theorem box17503_13_gram180_run8_eq : (box17503_13_gram180_run0.bind (run row17503Orientation.signs 1 0x6052)) = box17503_13_gram180_run8 := by decide +kernel

private theorem box17503_13_gram180_run : box17503_13_gram179_left.bind (run row17503Orientation.signs 9 0x605265a160a1a671512061a991a851a850a8) = box17503_13_gram180_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x605265a160a1a671512061a991a851a850a8 box17503_13_gram180_run0_eq (box17503_13_gram180_run8_eq)

def box17503_13_gram180 : Tree 11 := .close 9 0x605265a160a1a671512061a991a851a850a8
private theorem box17503_13_gram180_checked : box17503_13_gram180.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram179_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram180_run (by decide +kernel)

private def box17503_13_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram179_right.bind (run row17503Orientation.signs 8 0x605265a161a0613060a990a6605265a160a1a671512061a951a850a8a671))).map Grid.toRows)
private def box17503_13_gram181_run0 : Option (Grid 11) := box17503_13_gram181_run0Rows.map Grid.ofRows
private theorem box17503_13_gram181_run0_eq : (box17503_13_gram179_right.bind (run row17503Orientation.signs 8 0x605265a161a0613060a990a6605265a160a1a671512061a951a850a8a671)) = box17503_13_gram181_run0 := by decide +kernel

private def box17503_13_gram181_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram181_run0.bind (run row17503Orientation.signs 7 0x605265a161a0613060a990a66052))).map Grid.toRows)
private def box17503_13_gram181_run8 : Option (Grid 11) := box17503_13_gram181_run8Rows.map Grid.ofRows
private theorem box17503_13_gram181_run8_eq : (box17503_13_gram181_run0.bind (run row17503Orientation.signs 7 0x605265a161a0613060a990a66052)) = box17503_13_gram181_run8 := by decide +kernel

private theorem box17503_13_gram181_run : box17503_13_gram179_right.bind (run row17503Orientation.signs 15 0x605265a161a0613060a990a6605265a160a1a671512061a951a850a8a671) = box17503_13_gram181_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x605265a161a0613060a990a6605265a160a1a671512061a951a850a8a671 box17503_13_gram181_run0_eq (box17503_13_gram181_run8_eq)

def box17503_13_gram181 : Tree 11 := .close 15 0x605265a161a0613060a990a6605265a160a1a671512061a951a850a8a671
private theorem box17503_13_gram181_checked : box17503_13_gram181.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram179_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram181_run (by decide +kernel)

def box17503_13_gram179 : Tree 11 := .split 21 0x61a9a67161a9a67161a9a67161a9a980619490a1a041403164a9a6974381a980918497a184a190a1a041 8 10 (-187858038704700) box17503_13_gram180 box17503_13_gram181
private theorem box17503_13_gram179_checked : box17503_13_gram179.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram178_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram179_run box17503_13_gram179_left_eq box17503_13_gram179_right_eq box17503_13_gram180_checked box17503_13_gram181_checked

private def box17503_13_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram178_right.bind (run row17503Orientation.signs 8 0x8271876172612180862061a982a560a1a67161a9a296a67161a9a67161a992a1a67121a0a98061a9a697619497a190a1a041403164a94381a98091a8718387a184a190a1a081))).map Grid.toRows)
private def box17503_13_gram182_run0 : Option (Grid 11) := box17503_13_gram182_run0Rows.map Grid.ofRows
private theorem box17503_13_gram182_run0_eq : (box17503_13_gram178_right.bind (run row17503Orientation.signs 8 0x8271876172612180862061a982a560a1a67161a9a296a67161a9a67161a992a1a67121a0a98061a9a697619497a190a1a041403164a94381a98091a8718387a184a190a1a081)) = box17503_13_gram182_run0 := by decide +kernel

private def box17503_13_gram182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram182_run0.bind (run row17503Orientation.signs 8 0x8271876172612180862061a982a560a1a67161a9a296a67161a9a67161a992a1a67121a0a98061a9a697619497a190a1a041403164a9))).map Grid.toRows)
private def box17503_13_gram182_run8 : Option (Grid 11) := box17503_13_gram182_run8Rows.map Grid.ofRows
private theorem box17503_13_gram182_run8_eq : (box17503_13_gram182_run0.bind (run row17503Orientation.signs 8 0x8271876172612180862061a982a560a1a67161a9a296a67161a9a67161a992a1a67121a0a98061a9a697619497a190a1a041403164a9)) = box17503_13_gram182_run8 := by decide +kernel

private def box17503_13_gram182_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram182_run8.bind (run row17503Orientation.signs 8 0x8271876172612180862061a982a560a1a67161a9a296a67161a9a67161a992a1a67121a0a980))).map Grid.toRows)
private def box17503_13_gram182_run16 : Option (Grid 11) := box17503_13_gram182_run16Rows.map Grid.ofRows
private theorem box17503_13_gram182_run16_eq : (box17503_13_gram182_run8.bind (run row17503Orientation.signs 8 0x8271876172612180862061a982a560a1a67161a9a296a67161a9a67161a992a1a67121a0a980)) = box17503_13_gram182_run16 := by decide +kernel

private def box17503_13_gram182_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram182_run16.bind (run row17503Orientation.signs 8 0x8271876172612180862061a982a560a1a67161a9a296))).map Grid.toRows)
private def box17503_13_gram182_run24 : Option (Grid 11) := box17503_13_gram182_run24Rows.map Grid.ofRows
private theorem box17503_13_gram182_run24_eq : (box17503_13_gram182_run16.bind (run row17503Orientation.signs 8 0x8271876172612180862061a982a560a1a67161a9a296)) = box17503_13_gram182_run24 := by decide +kernel

private def box17503_13_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram182_run24.bind (run row17503Orientation.signs 3 0x827187617261))).map Grid.toRows)
private def box17503_13_gram182_run32 : Option (Grid 11) := box17503_13_gram182_run32Rows.map Grid.ofRows
private theorem box17503_13_gram182_run32_eq : (box17503_13_gram182_run24.bind (run row17503Orientation.signs 3 0x827187617261)) = box17503_13_gram182_run32 := by decide +kernel

private theorem box17503_13_gram182_run : box17503_13_gram178_right.bind (run row17503Orientation.signs 35 0x8271876172612180862061a982a560a1a67161a9a296a67161a9a67161a992a1a67121a0a98061a9a697619497a190a1a041403164a94381a98091a8718387a184a190a1a081) = box17503_13_gram182_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x8271876172612180862061a982a560a1a67161a9a296a67161a9a67161a992a1a67121a0a98061a9a697619497a190a1a041403164a94381a98091a8718387a184a190a1a081 box17503_13_gram182_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x8271876172612180862061a982a560a1a67161a9a296a67161a9a67161a992a1a67121a0a98061a9a697619497a190a1a041403164a9 box17503_13_gram182_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x8271876172612180862061a982a560a1a67161a9a296a67161a9a67161a992a1a67121a0a980 box17503_13_gram182_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x8271876172612180862061a982a560a1a67161a9a296 box17503_13_gram182_run24_eq (box17503_13_gram182_run32_eq))))

def box17503_13_gram182 : Tree 11 := .close 35 0x8271876172612180862061a982a560a1a67161a9a296a67161a9a67161a992a1a67121a0a98061a9a697619497a190a1a041403164a94381a98091a8718387a184a190a1a081
private theorem box17503_13_gram182_checked : box17503_13_gram182.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram178_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram182_run (by decide +kernel)

def box17503_13_gram178 : Tree 11 := .split 15 0xa9809081a041403190a14381a04191a8a984908384a19381a08140818031 1 10 (64079977208826) box17503_13_gram179 box17503_13_gram182
private theorem box17503_13_gram178_checked : box17503_13_gram178.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram166_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram178_run box17503_13_gram178_left_eq box17503_13_gram178_right_eq box17503_13_gram179_checked box17503_13_gram182_checked

def box17503_13_gram166 : Tree 11 := .split 0 0x0 1 8 (128102879811978) box17503_13_gram167 box17503_13_gram178
private theorem box17503_13_gram166_checked : box17503_13_gram166.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram165_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram166_run box17503_13_gram166_left_eq box17503_13_gram166_right_eq box17503_13_gram167_checked box17503_13_gram178_checked

private theorem box17503_13_gram183_run : box17503_13_gram165_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram165_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram165_right

private def box17503_13_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram165_right 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram183_left : Option (Grid 11) := box17503_13_gram183_leftRows.map Grid.ofRows
private theorem box17503_13_gram183_left_eq : splitChild? row17503Orientation.signs box17503_13_gram165_right 0 0 1 8 (128102879811978) false = box17503_13_gram183_left := by decide +kernel

private def box17503_13_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram165_right 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram183_right : Option (Grid 11) := box17503_13_gram183_rightRows.map Grid.ofRows
private theorem box17503_13_gram183_right_eq : splitChild? row17503Orientation.signs box17503_13_gram165_right 0 0 1 8 (128102879811978) true = box17503_13_gram183_right := by decide +kernel

private def box17503_13_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram183_left.bind (run row17503Orientation.signs 6 0x518353a8a041904140818031))).map Grid.toRows)
private def box17503_13_gram184_run0 : Option (Grid 11) := box17503_13_gram184_run0Rows.map Grid.ofRows
private theorem box17503_13_gram184_run0_eq : (box17503_13_gram183_left.bind (run row17503Orientation.signs 6 0x518353a8a041904140818031)) = box17503_13_gram184_run0 := by decide +kernel

private theorem box17503_13_gram184_run : box17503_13_gram183_left.bind (run row17503Orientation.signs 6 0x518353a8a041904140818031) = box17503_13_gram184_run0 :=
  box17503_13_gram184_run0_eq

private def box17503_13_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram184_run0 0 0 8 10 (-163102426405526) false).map Grid.toRows)
private def box17503_13_gram184_left : Option (Grid 11) := box17503_13_gram184_leftRows.map Grid.ofRows
private theorem box17503_13_gram184_left_eq : splitChild? row17503Orientation.signs box17503_13_gram184_run0 0 0 8 10 (-163102426405526) false = box17503_13_gram184_left := by decide +kernel

private def box17503_13_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram184_run0 0 0 8 10 (-163102426405526) true).map Grid.toRows)
private def box17503_13_gram184_right : Option (Grid 11) := box17503_13_gram184_rightRows.map Grid.ofRows
private theorem box17503_13_gram184_right_eq : splitChild? row17503Orientation.signs box17503_13_gram184_run0 0 0 8 10 (-163102426405526) true = box17503_13_gram184_right := by decide +kernel

private def box17503_13_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram184_left.bind (run row17503Orientation.signs 8 0x90a1a98050a891849084a05284a075a851a850a8a081))).map Grid.toRows)
private def box17503_13_gram185_run0 : Option (Grid 11) := box17503_13_gram185_run0Rows.map Grid.ofRows
private theorem box17503_13_gram185_run0_eq : (box17503_13_gram184_left.bind (run row17503Orientation.signs 8 0x90a1a98050a891849084a05284a075a851a850a8a081)) = box17503_13_gram185_run0 := by decide +kernel

private def box17503_13_gram185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram185_run0.bind (run row17503Orientation.signs 3 0x90a1a98050a8))).map Grid.toRows)
private def box17503_13_gram185_run8 : Option (Grid 11) := box17503_13_gram185_run8Rows.map Grid.ofRows
private theorem box17503_13_gram185_run8_eq : (box17503_13_gram185_run0.bind (run row17503Orientation.signs 3 0x90a1a98050a8)) = box17503_13_gram185_run8 := by decide +kernel

private theorem box17503_13_gram185_run : box17503_13_gram184_left.bind (run row17503Orientation.signs 11 0x90a1a98050a891849084a05284a075a851a850a8a081) = box17503_13_gram185_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x90a1a98050a891849084a05284a075a851a850a8a081 box17503_13_gram185_run0_eq (box17503_13_gram185_run8_eq)

private def box17503_13_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram185_run8 0 0 1 10 (64079977208826) false).map Grid.toRows)
private def box17503_13_gram185_left : Option (Grid 11) := box17503_13_gram185_leftRows.map Grid.ofRows
private theorem box17503_13_gram185_left_eq : splitChild? row17503Orientation.signs box17503_13_gram185_run8 0 0 1 10 (64079977208826) false = box17503_13_gram185_left := by decide +kernel

private def box17503_13_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram185_run8 0 0 1 10 (64079977208826) true).map Grid.toRows)
private def box17503_13_gram185_right : Option (Grid 11) := box17503_13_gram185_rightRows.map Grid.ofRows
private theorem box17503_13_gram185_right_eq : splitChild? row17503Orientation.signs box17503_13_gram185_run8 0 0 1 10 (64079977208826) true = box17503_13_gram185_right := by decide +kernel

private def box17503_13_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram185_left.bind (run row17503Orientation.signs 8 0x9276728597a175a192a182a1a2818271a2518731a9802180215051a850a882a550a2a05287a1a081a251))).map Grid.toRows)
private def box17503_13_gram186_run0 : Option (Grid 11) := box17503_13_gram186_run0Rows.map Grid.ofRows
private theorem box17503_13_gram186_run0_eq : (box17503_13_gram185_left.bind (run row17503Orientation.signs 8 0x9276728597a175a192a182a1a2818271a2518731a9802180215051a850a882a550a2a05287a1a081a251)) = box17503_13_gram186_run0 := by decide +kernel

private def box17503_13_gram186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram186_run0.bind (run row17503Orientation.signs 8 0x9276728597a175a192a182a1a2818271a2518731a98021802150))).map Grid.toRows)
private def box17503_13_gram186_run8 : Option (Grid 11) := box17503_13_gram186_run8Rows.map Grid.ofRows
private theorem box17503_13_gram186_run8_eq : (box17503_13_gram186_run0.bind (run row17503Orientation.signs 8 0x9276728597a175a192a182a1a2818271a2518731a98021802150)) = box17503_13_gram186_run8 := by decide +kernel

private def box17503_13_gram186_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram186_run8.bind (run row17503Orientation.signs 5 0x9276728597a175a192a1))).map Grid.toRows)
private def box17503_13_gram186_run16 : Option (Grid 11) := box17503_13_gram186_run16Rows.map Grid.ofRows
private theorem box17503_13_gram186_run16_eq : (box17503_13_gram186_run8.bind (run row17503Orientation.signs 5 0x9276728597a175a192a1)) = box17503_13_gram186_run16 := by decide +kernel

private theorem box17503_13_gram186_run : box17503_13_gram185_left.bind (run row17503Orientation.signs 21 0x9276728597a175a192a182a1a2818271a2518731a9802180215051a850a882a550a2a05287a1a081a251) = box17503_13_gram186_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x9276728597a175a192a182a1a2818271a2518731a9802180215051a850a882a550a2a05287a1a081a251 box17503_13_gram186_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x9276728597a175a192a182a1a2818271a2518731a98021802150 box17503_13_gram186_run8_eq (box17503_13_gram186_run16_eq))

def box17503_13_gram186 : Tree 11 := .close 21 0x9276728597a175a192a182a1a2818271a2518731a9802180215051a850a882a550a2a05287a1a081a251
private theorem box17503_13_gram186_checked : box17503_13_gram186.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram185_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram186_run (by decide +kernel)

private def box17503_13_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram185_right.bind (run row17503Orientation.signs 8 0x97a1a98082a591849084a25184a051a875a1a081))).map Grid.toRows)
private def box17503_13_gram187_run0 : Option (Grid 11) := box17503_13_gram187_run0Rows.map Grid.ofRows
private theorem box17503_13_gram187_run0_eq : (box17503_13_gram185_right.bind (run row17503Orientation.signs 8 0x97a1a98082a591849084a25184a051a875a1a081)) = box17503_13_gram187_run0 := by decide +kernel

private def box17503_13_gram187_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram187_run0.bind (run row17503Orientation.signs 2 0x97a1a980))).map Grid.toRows)
private def box17503_13_gram187_run8 : Option (Grid 11) := box17503_13_gram187_run8Rows.map Grid.ofRows
private theorem box17503_13_gram187_run8_eq : (box17503_13_gram187_run0.bind (run row17503Orientation.signs 2 0x97a1a980)) = box17503_13_gram187_run8 := by decide +kernel

private theorem box17503_13_gram187_run : box17503_13_gram185_right.bind (run row17503Orientation.signs 10 0x97a1a98082a591849084a25184a051a875a1a081) = box17503_13_gram187_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x97a1a98082a591849084a25184a051a875a1a081 box17503_13_gram187_run0_eq (box17503_13_gram187_run8_eq)

private def box17503_13_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram187_run8 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram187_left : Option (Grid 11) := box17503_13_gram187_leftRows.map Grid.ofRows
private theorem box17503_13_gram187_left_eq : splitChild? row17503Orientation.signs box17503_13_gram187_run8 0 0 1 8 (116080718971593) false = box17503_13_gram187_left := by decide +kernel

private def box17503_13_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram187_run8 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram187_right : Option (Grid 11) := box17503_13_gram187_rightRows.map Grid.ofRows
private theorem box17503_13_gram187_right_eq : splitChild? row17503Orientation.signs box17503_13_gram187_run8 0 0 1 8 (116080718971593) true = box17503_13_gram187_right := by decide +kernel

private def box17503_13_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram187_left.bind (run row17503Orientation.signs 8 0x9276728587a192a182a1a281a25187312180))).map Grid.toRows)
private def box17503_13_gram188_run0 : Option (Grid 11) := box17503_13_gram188_run0Rows.map Grid.ofRows
private theorem box17503_13_gram188_run0_eq : (box17503_13_gram187_left.bind (run row17503Orientation.signs 8 0x9276728587a192a182a1a281a25187312180)) = box17503_13_gram188_run0 := by decide +kernel

private def box17503_13_gram188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram188_run0.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_13_gram188_run8 : Option (Grid 11) := box17503_13_gram188_run8Rows.map Grid.ofRows
private theorem box17503_13_gram188_run8_eq : (box17503_13_gram188_run0.bind (run row17503Orientation.signs 1 0x9276)) = box17503_13_gram188_run8 := by decide +kernel

private theorem box17503_13_gram188_run : box17503_13_gram187_left.bind (run row17503Orientation.signs 9 0x9276728587a192a182a1a281a25187312180) = box17503_13_gram188_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x9276728587a192a182a1a281a25187312180 box17503_13_gram188_run0_eq (box17503_13_gram188_run8_eq)

def box17503_13_gram188 : Tree 11 := .close 9 0x9276728587a192a182a1a281a25187312180
private theorem box17503_13_gram188_checked : box17503_13_gram188.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram187_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram188_run (by decide +kernel)

private def box17503_13_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram187_right.bind (run row17503Orientation.signs 8 0x7296927672a5a28597a175a192a182a1a251a9802180215051a850a89184a08190818031))).map Grid.toRows)
private def box17503_13_gram189_run0 : Option (Grid 11) := box17503_13_gram189_run0Rows.map Grid.ofRows
private theorem box17503_13_gram189_run0_eq : (box17503_13_gram187_right.bind (run row17503Orientation.signs 8 0x7296927672a5a28597a175a192a182a1a251a9802180215051a850a89184a08190818031)) = box17503_13_gram189_run0 := by decide +kernel

private def box17503_13_gram189_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram189_run0.bind (run row17503Orientation.signs 8 0x7296927672a5a28597a175a192a182a1a251a980))).map Grid.toRows)
private def box17503_13_gram189_run8 : Option (Grid 11) := box17503_13_gram189_run8Rows.map Grid.ofRows
private theorem box17503_13_gram189_run8_eq : (box17503_13_gram189_run0.bind (run row17503Orientation.signs 8 0x7296927672a5a28597a175a192a182a1a251a980)) = box17503_13_gram189_run8 := by decide +kernel

private def box17503_13_gram189_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram189_run8.bind (run row17503Orientation.signs 2 0x72969276))).map Grid.toRows)
private def box17503_13_gram189_run16 : Option (Grid 11) := box17503_13_gram189_run16Rows.map Grid.ofRows
private theorem box17503_13_gram189_run16_eq : (box17503_13_gram189_run8.bind (run row17503Orientation.signs 2 0x72969276)) = box17503_13_gram189_run16 := by decide +kernel

private theorem box17503_13_gram189_run : box17503_13_gram187_right.bind (run row17503Orientation.signs 18 0x7296927672a5a28597a175a192a182a1a251a9802180215051a850a89184a08190818031) = box17503_13_gram189_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x7296927672a5a28597a175a192a182a1a251a9802180215051a850a89184a08190818031 box17503_13_gram189_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x7296927672a5a28597a175a192a182a1a251a980 box17503_13_gram189_run8_eq (box17503_13_gram189_run16_eq))

def box17503_13_gram189 : Tree 11 := .close 18 0x7296927672a5a28597a175a192a182a1a251a9802180215051a850a89184a08190818031
private theorem box17503_13_gram189_checked : box17503_13_gram189.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram187_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram189_run (by decide +kernel)

def box17503_13_gram187 : Tree 11 := .split 10 0x97a1a98082a591849084a25184a051a875a1a081 1 8 (116080718971593) box17503_13_gram188 box17503_13_gram189
private theorem box17503_13_gram187_checked : box17503_13_gram187.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram185_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram187_run box17503_13_gram187_left_eq box17503_13_gram187_right_eq box17503_13_gram188_checked box17503_13_gram189_checked

def box17503_13_gram185 : Tree 11 := .split 11 0x90a1a98050a891849084a05284a075a851a850a8a081 1 10 (64079977208826) box17503_13_gram186 box17503_13_gram187
private theorem box17503_13_gram185_checked : box17503_13_gram185.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram184_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram185_run box17503_13_gram185_left_eq box17503_13_gram185_right_eq box17503_13_gram186_checked box17503_13_gram187_checked

private def box17503_13_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram184_right.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a980a28021802130321021a882a5a28582a0a2859184908482a184a0a28582a1a25151a8a081))).map Grid.toRows)
private def box17503_13_gram190_run0 : Option (Grid 11) := box17503_13_gram190_run0Rows.map Grid.ofRows
private theorem box17503_13_gram190_run0_eq : (box17503_13_gram184_right.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a980a28021802130321021a882a5a28582a0a2859184908482a184a0a28582a1a25151a8a081)) = box17503_13_gram190_run0 := by decide +kernel

private def box17503_13_gram190_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram190_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a980a28021802130321021a882a5a28582a0a2859184))).map Grid.toRows)
private def box17503_13_gram190_run8 : Option (Grid 11) := box17503_13_gram190_run8Rows.map Grid.ofRows
private theorem box17503_13_gram190_run8_eq : (box17503_13_gram190_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a980a28021802130321021a882a5a28582a0a2859184)) = box17503_13_gram190_run8 := by decide +kernel

private def box17503_13_gram190_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram190_run8.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a980a2802180))).map Grid.toRows)
private def box17503_13_gram190_run16 : Option (Grid 11) := box17503_13_gram190_run16Rows.map Grid.ofRows
private theorem box17503_13_gram190_run16_eq : (box17503_13_gram190_run8.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a980a2802180)) = box17503_13_gram190_run16 := by decide +kernel

private theorem box17503_13_gram190_run : box17503_13_gram184_right.bind (run row17503Orientation.signs 24 0x9276976297a192a172a1a980a28021802130321021a882a5a28582a0a2859184908482a184a0a28582a1a25151a8a081) = box17503_13_gram190_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x9276976297a192a172a1a980a28021802130321021a882a5a28582a0a2859184908482a184a0a28582a1a25151a8a081 box17503_13_gram190_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x9276976297a192a172a1a980a28021802130321021a882a5a28582a0a2859184 box17503_13_gram190_run8_eq (box17503_13_gram190_run16_eq))

def box17503_13_gram190 : Tree 11 := .close 24 0x9276976297a192a172a1a980a28021802130321021a882a5a28582a0a2859184908482a184a0a28582a1a25151a8a081
private theorem box17503_13_gram190_checked : box17503_13_gram190.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram184_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram190_run (by decide +kernel)

def box17503_13_gram184 : Tree 11 := .split 6 0x518353a8a041904140818031 8 10 (-163102426405526) box17503_13_gram185 box17503_13_gram190
private theorem box17503_13_gram184_checked : box17503_13_gram184.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram183_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram184_run box17503_13_gram184_left_eq box17503_13_gram184_right_eq box17503_13_gram185_checked box17503_13_gram190_checked

private def box17503_13_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram183_right.bind (run row17503Orientation.signs 3 0xa04140818031))).map Grid.toRows)
private def box17503_13_gram191_run0 : Option (Grid 11) := box17503_13_gram191_run0Rows.map Grid.ofRows
private theorem box17503_13_gram191_run0_eq : (box17503_13_gram183_right.bind (run row17503Orientation.signs 3 0xa04140818031)) = box17503_13_gram191_run0 := by decide +kernel

private theorem box17503_13_gram191_run : box17503_13_gram183_right.bind (run row17503Orientation.signs 3 0xa04140818031) = box17503_13_gram191_run0 :=
  box17503_13_gram191_run0_eq

private def box17503_13_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram191_run0 0 0 8 10 (-163102426405526) false).map Grid.toRows)
private def box17503_13_gram191_left : Option (Grid 11) := box17503_13_gram191_leftRows.map Grid.ofRows
private theorem box17503_13_gram191_left_eq : splitChild? row17503Orientation.signs box17503_13_gram191_run0 0 0 8 10 (-163102426405526) false = box17503_13_gram191_left := by decide +kernel

private def box17503_13_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram191_run0 0 0 8 10 (-163102426405526) true).map Grid.toRows)
private def box17503_13_gram191_right : Option (Grid 11) := box17503_13_gram191_rightRows.map Grid.ofRows
private theorem box17503_13_gram191_right_eq : splitChild? row17503Orientation.signs box17503_13_gram191_run0 0 0 8 10 (-163102426405526) true = box17503_13_gram191_right := by decide +kernel

private def box17503_13_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram191_left.bind (run row17503Orientation.signs 2 0x90839381))).map Grid.toRows)
private def box17503_13_gram192_run0 : Option (Grid 11) := box17503_13_gram192_run0Rows.map Grid.ofRows
private theorem box17503_13_gram192_run0_eq : (box17503_13_gram191_left.bind (run row17503Orientation.signs 2 0x90839381)) = box17503_13_gram192_run0 := by decide +kernel

private theorem box17503_13_gram192_run : box17503_13_gram191_left.bind (run row17503Orientation.signs 2 0x90839381) = box17503_13_gram192_run0 :=
  box17503_13_gram192_run0_eq

private def box17503_13_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram192_run0 0 0 1 10 (64079977208826) false).map Grid.toRows)
private def box17503_13_gram192_left : Option (Grid 11) := box17503_13_gram192_leftRows.map Grid.ofRows
private theorem box17503_13_gram192_left_eq : splitChild? row17503Orientation.signs box17503_13_gram192_run0 0 0 1 10 (64079977208826) false = box17503_13_gram192_left := by decide +kernel

private def box17503_13_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram192_run0 0 0 1 10 (64079977208826) true).map Grid.toRows)
private def box17503_13_gram192_right : Option (Grid 11) := box17503_13_gram192_rightRows.map Grid.ofRows
private theorem box17503_13_gram192_right_eq : splitChild? row17503Orientation.signs box17503_13_gram192_run0 0 0 1 10 (64079977208826) true = box17503_13_gram192_right := by decide +kernel

private def box17503_13_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram192_left.bind (run row17503Orientation.signs 8 0x81323281218082302130321021a9927682a597a1a251725121a0a98075a190a1a251a98051a8512050a8918484a1a081a041))).map Grid.toRows)
private def box17503_13_gram193_run0 : Option (Grid 11) := box17503_13_gram193_run0Rows.map Grid.ofRows
private theorem box17503_13_gram193_run0_eq : (box17503_13_gram192_left.bind (run row17503Orientation.signs 8 0x81323281218082302130321021a9927682a597a1a251725121a0a98075a190a1a251a98051a8512050a8918484a1a081a041)) = box17503_13_gram193_run0 := by decide +kernel

private def box17503_13_gram193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram193_run0.bind (run row17503Orientation.signs 8 0x81323281218082302130321021a9927682a597a1a251725121a0a98075a190a1a251))).map Grid.toRows)
private def box17503_13_gram193_run8 : Option (Grid 11) := box17503_13_gram193_run8Rows.map Grid.ofRows
private theorem box17503_13_gram193_run8_eq : (box17503_13_gram193_run0.bind (run row17503Orientation.signs 8 0x81323281218082302130321021a9927682a597a1a251725121a0a98075a190a1a251)) = box17503_13_gram193_run8 := by decide +kernel

private def box17503_13_gram193_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram193_run8.bind (run row17503Orientation.signs 8 0x81323281218082302130321021a9927682a5))).map Grid.toRows)
private def box17503_13_gram193_run16 : Option (Grid 11) := box17503_13_gram193_run16Rows.map Grid.ofRows
private theorem box17503_13_gram193_run16_eq : (box17503_13_gram193_run8.bind (run row17503Orientation.signs 8 0x81323281218082302130321021a9927682a5)) = box17503_13_gram193_run16 := by decide +kernel

private def box17503_13_gram193_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram193_run16.bind (run row17503Orientation.signs 1 0x8132))).map Grid.toRows)
private def box17503_13_gram193_run24 : Option (Grid 11) := box17503_13_gram193_run24Rows.map Grid.ofRows
private theorem box17503_13_gram193_run24_eq : (box17503_13_gram193_run16.bind (run row17503Orientation.signs 1 0x8132)) = box17503_13_gram193_run24 := by decide +kernel

private theorem box17503_13_gram193_run : box17503_13_gram192_left.bind (run row17503Orientation.signs 25 0x81323281218082302130321021a9927682a597a1a251725121a0a98075a190a1a251a98051a8512050a8918484a1a081a041) = box17503_13_gram193_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x81323281218082302130321021a9927682a597a1a251725121a0a98075a190a1a251a98051a8512050a8918484a1a081a041 box17503_13_gram193_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x81323281218082302130321021a9927682a597a1a251725121a0a98075a190a1a251 box17503_13_gram193_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x81323281218082302130321021a9927682a5 box17503_13_gram193_run16_eq (box17503_13_gram193_run24_eq)))

def box17503_13_gram193 : Tree 11 := .close 25 0x81323281218082302130321021a9927682a597a1a251725121a0a98075a190a1a251a98051a8512050a8918484a1a081a041
private theorem box17503_13_gram193_checked : box17503_13_gram193.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram192_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram193_run (by decide +kernel)

private def box17503_13_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram192_right.bind (run row17503Orientation.signs 8 0xa34190a1438153a8918484a1a981a081))).map Grid.toRows)
private def box17503_13_gram194_run0 : Option (Grid 11) := box17503_13_gram194_run0Rows.map Grid.ofRows
private theorem box17503_13_gram194_run0_eq : (box17503_13_gram192_right.bind (run row17503Orientation.signs 8 0xa34190a1438153a8918484a1a981a081)) = box17503_13_gram194_run0 := by decide +kernel

private theorem box17503_13_gram194_run : box17503_13_gram192_right.bind (run row17503Orientation.signs 8 0xa34190a1438153a8918484a1a981a081) = box17503_13_gram194_run0 :=
  box17503_13_gram194_run0_eq

private def box17503_13_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram194_run0 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram194_left : Option (Grid 11) := box17503_13_gram194_leftRows.map Grid.ofRows
private theorem box17503_13_gram194_left_eq : splitChild? row17503Orientation.signs box17503_13_gram194_run0 0 0 1 8 (140125040652363) false = box17503_13_gram194_left := by decide +kernel

private def box17503_13_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram194_run0 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram194_right : Option (Grid 11) := box17503_13_gram194_rightRows.map Grid.ofRows
private theorem box17503_13_gram194_right_eq : splitChild? row17503Orientation.signs box17503_13_gram194_run0 0 0 1 8 (140125040652363) true = box17503_13_gram194_right := by decide +kernel

private def box17503_13_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram194_left.bind (run row17503Orientation.signs 8 0x312021a932a8927682a597a172a1a25121a0a98051a85183a381a0818031))).map Grid.toRows)
private def box17503_13_gram195_run0 : Option (Grid 11) := box17503_13_gram195_run0Rows.map Grid.ofRows
private theorem box17503_13_gram195_run0_eq : (box17503_13_gram194_left.bind (run row17503Orientation.signs 8 0x312021a932a8927682a597a172a1a25121a0a98051a85183a381a0818031)) = box17503_13_gram195_run0 := by decide +kernel

private def box17503_13_gram195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram195_run0.bind (run row17503Orientation.signs 7 0x312021a932a8927682a597a172a1))).map Grid.toRows)
private def box17503_13_gram195_run8 : Option (Grid 11) := box17503_13_gram195_run8Rows.map Grid.ofRows
private theorem box17503_13_gram195_run8_eq : (box17503_13_gram195_run0.bind (run row17503Orientation.signs 7 0x312021a932a8927682a597a172a1)) = box17503_13_gram195_run8 := by decide +kernel

private theorem box17503_13_gram195_run : box17503_13_gram194_left.bind (run row17503Orientation.signs 15 0x312021a932a8927682a597a172a1a25121a0a98051a85183a381a0818031) = box17503_13_gram195_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x312021a932a8927682a597a172a1a25121a0a98051a85183a381a0818031 box17503_13_gram195_run0_eq (box17503_13_gram195_run8_eq)

def box17503_13_gram195 : Tree 11 := .close 15 0x312021a932a8927682a597a172a1a25121a0a98051a85183a381a0818031
private theorem box17503_13_gram195_checked : box17503_13_gram195.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram194_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram195_run (by decide +kernel)

private def box17503_13_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram194_right.bind (run row17503Orientation.signs 8 0x51a2517275a1a271a2517251218051a8729697a175a192a1a25121a0a980512051a850a8718387a1a08190818031))).map Grid.toRows)
private def box17503_13_gram196_run0 : Option (Grid 11) := box17503_13_gram196_run0Rows.map Grid.ofRows
private theorem box17503_13_gram196_run0_eq : (box17503_13_gram194_right.bind (run row17503Orientation.signs 8 0x51a2517275a1a271a2517251218051a8729697a175a192a1a25121a0a980512051a850a8718387a1a08190818031)) = box17503_13_gram196_run0 := by decide +kernel

private def box17503_13_gram196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram196_run0.bind (run row17503Orientation.signs 8 0x51a2517275a1a271a2517251218051a8729697a175a192a1a25121a0a980))).map Grid.toRows)
private def box17503_13_gram196_run8 : Option (Grid 11) := box17503_13_gram196_run8Rows.map Grid.ofRows
private theorem box17503_13_gram196_run8_eq : (box17503_13_gram196_run0.bind (run row17503Orientation.signs 8 0x51a2517275a1a271a2517251218051a8729697a175a192a1a25121a0a980)) = box17503_13_gram196_run8 := by decide +kernel

private def box17503_13_gram196_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram196_run8.bind (run row17503Orientation.signs 7 0x51a2517275a1a271a25172512180))).map Grid.toRows)
private def box17503_13_gram196_run16 : Option (Grid 11) := box17503_13_gram196_run16Rows.map Grid.ofRows
private theorem box17503_13_gram196_run16_eq : (box17503_13_gram196_run8.bind (run row17503Orientation.signs 7 0x51a2517275a1a271a25172512180)) = box17503_13_gram196_run16 := by decide +kernel

private theorem box17503_13_gram196_run : box17503_13_gram194_right.bind (run row17503Orientation.signs 23 0x51a2517275a1a271a2517251218051a8729697a175a192a1a25121a0a980512051a850a8718387a1a08190818031) = box17503_13_gram196_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x51a2517275a1a271a2517251218051a8729697a175a192a1a25121a0a980512051a850a8718387a1a08190818031 box17503_13_gram196_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x51a2517275a1a271a2517251218051a8729697a175a192a1a25121a0a980 box17503_13_gram196_run8_eq (box17503_13_gram196_run16_eq))

def box17503_13_gram196 : Tree 11 := .close 23 0x51a2517275a1a271a2517251218051a8729697a175a192a1a25121a0a980512051a850a8718387a1a08190818031
private theorem box17503_13_gram196_checked : box17503_13_gram196.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram194_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram196_run (by decide +kernel)

def box17503_13_gram194 : Tree 11 := .split 8 0xa34190a1438153a8918484a1a981a081 1 8 (140125040652363) box17503_13_gram195 box17503_13_gram196
private theorem box17503_13_gram194_checked : box17503_13_gram194.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram192_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram194_run box17503_13_gram194_left_eq box17503_13_gram194_right_eq box17503_13_gram195_checked box17503_13_gram196_checked

def box17503_13_gram192 : Tree 11 := .split 2 0x90839381 1 10 (64079977208826) box17503_13_gram193 box17503_13_gram194
private theorem box17503_13_gram192_checked : box17503_13_gram192.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram191_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram192_run box17503_13_gram192_left_eq box17503_13_gram192_right_eq box17503_13_gram193_checked box17503_13_gram194_checked

private def box17503_13_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram191_right.bind (run row17503Orientation.signs 2 0x518353a8))).map Grid.toRows)
private def box17503_13_gram197_run0 : Option (Grid 11) := box17503_13_gram197_run0Rows.map Grid.ofRows
private theorem box17503_13_gram197_run0_eq : (box17503_13_gram191_right.bind (run row17503Orientation.signs 2 0x518353a8)) = box17503_13_gram197_run0 := by decide +kernel

private theorem box17503_13_gram197_run : box17503_13_gram191_right.bind (run row17503Orientation.signs 2 0x518353a8) = box17503_13_gram197_run0 :=
  box17503_13_gram197_run0_eq

private def box17503_13_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram197_run0 0 0 1 10 (64079977208826) false).map Grid.toRows)
private def box17503_13_gram197_left : Option (Grid 11) := box17503_13_gram197_leftRows.map Grid.ofRows
private theorem box17503_13_gram197_left_eq : splitChild? row17503Orientation.signs box17503_13_gram197_run0 0 0 1 10 (64079977208826) false = box17503_13_gram197_left := by decide +kernel

private def box17503_13_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram197_run0 0 0 1 10 (64079977208826) true).map Grid.toRows)
private def box17503_13_gram197_right : Option (Grid 11) := box17503_13_gram197_rightRows.map Grid.ofRows
private theorem box17503_13_gram197_right_eq : splitChild? row17503Orientation.signs box17503_13_gram197_run0 0 0 1 10 (64079977208826) true = box17503_13_gram197_right := by decide +kernel

private def box17503_13_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram197_left.bind (run row17503Orientation.signs 8 0x81323281218021308210321021a9927682a572a5a28597a182a021a0a98082a5908375a19381a25151a89184908484a140a1a081))).map Grid.toRows)
private def box17503_13_gram198_run0 : Option (Grid 11) := box17503_13_gram198_run0Rows.map Grid.ofRows
private theorem box17503_13_gram198_run0_eq : (box17503_13_gram197_left.bind (run row17503Orientation.signs 8 0x81323281218021308210321021a9927682a572a5a28597a182a021a0a98082a5908375a19381a25151a89184908484a140a1a081)) = box17503_13_gram198_run0 := by decide +kernel

private def box17503_13_gram198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram198_run0.bind (run row17503Orientation.signs 8 0x81323281218021308210321021a9927682a572a5a28597a182a021a0a98082a5908375a1))).map Grid.toRows)
private def box17503_13_gram198_run8 : Option (Grid 11) := box17503_13_gram198_run8Rows.map Grid.ofRows
private theorem box17503_13_gram198_run8_eq : (box17503_13_gram198_run0.bind (run row17503Orientation.signs 8 0x81323281218021308210321021a9927682a572a5a28597a182a021a0a98082a5908375a1)) = box17503_13_gram198_run8 := by decide +kernel

private def box17503_13_gram198_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram198_run8.bind (run row17503Orientation.signs 8 0x81323281218021308210321021a9927682a572a5))).map Grid.toRows)
private def box17503_13_gram198_run16 : Option (Grid 11) := box17503_13_gram198_run16Rows.map Grid.ofRows
private theorem box17503_13_gram198_run16_eq : (box17503_13_gram198_run8.bind (run row17503Orientation.signs 8 0x81323281218021308210321021a9927682a572a5)) = box17503_13_gram198_run16 := by decide +kernel

private def box17503_13_gram198_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram198_run16.bind (run row17503Orientation.signs 2 0x81323281))).map Grid.toRows)
private def box17503_13_gram198_run24 : Option (Grid 11) := box17503_13_gram198_run24Rows.map Grid.ofRows
private theorem box17503_13_gram198_run24_eq : (box17503_13_gram198_run16.bind (run row17503Orientation.signs 2 0x81323281)) = box17503_13_gram198_run24 := by decide +kernel

private theorem box17503_13_gram198_run : box17503_13_gram197_left.bind (run row17503Orientation.signs 26 0x81323281218021308210321021a9927682a572a5a28597a182a021a0a98082a5908375a19381a25151a89184908484a140a1a081) = box17503_13_gram198_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x81323281218021308210321021a9927682a572a5a28597a182a021a0a98082a5908375a19381a25151a89184908484a140a1a081 box17503_13_gram198_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x81323281218021308210321021a9927682a572a5a28597a182a021a0a98082a5908375a1 box17503_13_gram198_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x81323281218021308210321021a9927682a572a5 box17503_13_gram198_run16_eq (box17503_13_gram198_run24_eq)))

def box17503_13_gram198 : Tree 11 := .close 26 0x81323281218021308210321021a9927682a572a5a28597a182a021a0a98082a5908375a19381a25151a89184908484a140a1a081
private theorem box17503_13_gram198_checked : box17503_13_gram198.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram197_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram198_run (by decide +kernel)

private def box17503_13_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram197_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a021a021a99276a28597a1725182a021a0a98090a1a25121a0a98075a190a1a251a98051a890839381512050a8918484a1a081))).map Grid.toRows)
private def box17503_13_gram199_run0 : Option (Grid 11) := box17503_13_gram199_run0Rows.map Grid.ofRows
private theorem box17503_13_gram199_run0_eq : (box17503_13_gram197_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a021a021a99276a28597a1725182a021a0a98090a1a25121a0a98075a190a1a251a98051a890839381512050a8918484a1a081)) = box17503_13_gram199_run0 := by decide +kernel

private def box17503_13_gram199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram199_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a021a021a99276a28597a1725182a021a0a98090a1a25121a0a98075a190a1a251a980))).map Grid.toRows)
private def box17503_13_gram199_run8 : Option (Grid 11) := box17503_13_gram199_run8Rows.map Grid.ofRows
private theorem box17503_13_gram199_run8_eq : (box17503_13_gram199_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a021a021a99276a28597a1725182a021a0a98090a1a25121a0a98075a190a1a251a980)) = box17503_13_gram199_run8 := by decide +kernel

private def box17503_13_gram199_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram199_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a021a021a99276a28597a1725182a021a0a980))).map Grid.toRows)
private def box17503_13_gram199_run16 : Option (Grid 11) := box17503_13_gram199_run16Rows.map Grid.ofRows
private theorem box17503_13_gram199_run16_eq : (box17503_13_gram199_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a021a021a99276a28597a1725182a021a0a980)) = box17503_13_gram199_run16 := by decide +kernel

private def box17503_13_gram199_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram199_run16.bind (run row17503Orientation.signs 6 0x21a77296a28592a182a021a0))).map Grid.toRows)
private def box17503_13_gram199_run24 : Option (Grid 11) := box17503_13_gram199_run24Rows.map Grid.ofRows
private theorem box17503_13_gram199_run24_eq : (box17503_13_gram199_run16.bind (run row17503Orientation.signs 6 0x21a77296a28592a182a021a0)) = box17503_13_gram199_run24 := by decide +kernel

private theorem box17503_13_gram199_run : box17503_13_gram197_right.bind (run row17503Orientation.signs 30 0x21a77296a28592a182a021a021a99276a28597a1725182a021a0a98090a1a25121a0a98075a190a1a251a98051a890839381512050a8918484a1a081) = box17503_13_gram199_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x21a77296a28592a182a021a021a99276a28597a1725182a021a0a98090a1a25121a0a98075a190a1a251a98051a890839381512050a8918484a1a081 box17503_13_gram199_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x21a77296a28592a182a021a021a99276a28597a1725182a021a0a98090a1a25121a0a98075a190a1a251a980 box17503_13_gram199_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x21a77296a28592a182a021a021a99276a28597a1725182a021a0a980 box17503_13_gram199_run16_eq (box17503_13_gram199_run24_eq)))

def box17503_13_gram199 : Tree 11 := .close 30 0x21a77296a28592a182a021a021a99276a28597a1725182a021a0a98090a1a25121a0a98075a190a1a251a98051a890839381512050a8918484a1a081
private theorem box17503_13_gram199_checked : box17503_13_gram199.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram197_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram199_run (by decide +kernel)

def box17503_13_gram197 : Tree 11 := .split 2 0x518353a8 1 10 (64079977208826) box17503_13_gram198 box17503_13_gram199
private theorem box17503_13_gram197_checked : box17503_13_gram197.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram191_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram197_run box17503_13_gram197_left_eq box17503_13_gram197_right_eq box17503_13_gram198_checked box17503_13_gram199_checked

def box17503_13_gram191 : Tree 11 := .split 3 0xa04140818031 8 10 (-163102426405526) box17503_13_gram192 box17503_13_gram197
private theorem box17503_13_gram191_checked : box17503_13_gram191.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram183_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram191_run box17503_13_gram191_left_eq box17503_13_gram191_right_eq box17503_13_gram192_checked box17503_13_gram197_checked

def box17503_13_gram183 : Tree 11 := .split 0 0x0 1 8 (128102879811978) box17503_13_gram184 box17503_13_gram191
private theorem box17503_13_gram183_checked : box17503_13_gram183.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram165_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram183_run box17503_13_gram183_left_eq box17503_13_gram183_right_eq box17503_13_gram184_checked box17503_13_gram191_checked

def box17503_13_gram165 : Tree 11 := .split 1 0x84a1 8 10 (-175480232555113) box17503_13_gram166 box17503_13_gram183
theorem box17503_13_gram165_checked : box17503_13_gram165.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram164_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram165_run box17503_13_gram165_left_eq box17503_13_gram165_right_eq box17503_13_gram166_checked box17503_13_gram183_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
