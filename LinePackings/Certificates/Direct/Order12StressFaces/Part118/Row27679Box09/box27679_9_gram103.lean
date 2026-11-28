module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.Bounds

/-! # Gram checks for row 27679 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_9_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram51_right.bind (run row27679Orientation.signs 3 0xb38471939143))).map Grid.toRows)
private def box27679_9_gram103_run0 : Option (Grid 12) := box27679_9_gram103_run0Rows.map Grid.ofRows
private theorem box27679_9_gram103_run0_eq : (box27679_9_gram51_right.bind (run row27679Orientation.signs 3 0xb38471939143)) = box27679_9_gram103_run0 := by decide +kernel

private theorem box27679_9_gram103_run : box27679_9_gram51_right.bind (run row27679Orientation.signs 3 0xb38471939143) = box27679_9_gram103_run0 :=
  box27679_9_gram103_run0_eq

private def box27679_9_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram103_run0 0 0 1 7 (-131702433857641) false).map Grid.toRows)
private def box27679_9_gram103_left : Option (Grid 12) := box27679_9_gram103_leftRows.map Grid.ofRows
private theorem box27679_9_gram103_left_eq : splitChild? row27679Orientation.signs box27679_9_gram103_run0 0 0 1 7 (-131702433857641) false = box27679_9_gram103_left := by decide +kernel

private def box27679_9_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram103_run0 0 0 1 7 (-131702433857641) true).map Grid.toRows)
private def box27679_9_gram103_right : Option (Grid 12) := box27679_9_gram103_rightRows.map Grid.ofRows
private theorem box27679_9_gram103_right_eq : splitChild? row27679Orientation.signs box27679_9_gram103_run0 0 0 1 7 (-131702433857641) true = box27679_9_gram103_right := by decide +kernel

private def box27679_9_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram103_left.bind (run row27679Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27679_9_gram104_run0 : Option (Grid 12) := box27679_9_gram104_run0Rows.map Grid.ofRows
private theorem box27679_9_gram104_run0_eq : (box27679_9_gram103_left.bind (run row27679Orientation.signs 1 0x7341)) = box27679_9_gram104_run0 := by decide +kernel

private theorem box27679_9_gram104_run : box27679_9_gram103_left.bind (run row27679Orientation.signs 1 0x7341) = box27679_9_gram104_run0 :=
  box27679_9_gram104_run0_eq

def box27679_9_gram104 : Tree 12 := .close 1 0x7341
private theorem box27679_9_gram104_checked : box27679_9_gram104.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram103_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram104_run (by decide +kernel)

private def box27679_9_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram103_right.bind (run row27679Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27679_9_gram105_run0 : Option (Grid 12) := box27679_9_gram105_run0Rows.map Grid.ofRows
private theorem box27679_9_gram105_run0_eq : (box27679_9_gram103_right.bind (run row27679Orientation.signs 1 0x7341)) = box27679_9_gram105_run0 := by decide +kernel

private theorem box27679_9_gram105_run : box27679_9_gram103_right.bind (run row27679Orientation.signs 1 0x7341) = box27679_9_gram105_run0 :=
  box27679_9_gram105_run0_eq

private def box27679_9_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram105_run0 0 0 3 4 (183717031905681) false).map Grid.toRows)
private def box27679_9_gram105_left : Option (Grid 12) := box27679_9_gram105_leftRows.map Grid.ofRows
private theorem box27679_9_gram105_left_eq : splitChild? row27679Orientation.signs box27679_9_gram105_run0 0 0 3 4 (183717031905681) false = box27679_9_gram105_left := by decide +kernel

private def box27679_9_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram105_run0 0 0 3 4 (183717031905681) true).map Grid.toRows)
private def box27679_9_gram105_right : Option (Grid 12) := box27679_9_gram105_rightRows.map Grid.ofRows
private theorem box27679_9_gram105_right_eq : splitChild? row27679Orientation.signs box27679_9_gram105_run0 0 0 3 4 (183717031905681) true = box27679_9_gram105_right := by decide +kernel

private def box27679_9_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram105_left.bind (run row27679Orientation.signs 8 0xb490b084b08391439043804370434031))).map Grid.toRows)
private def box27679_9_gram106_run0 : Option (Grid 12) := box27679_9_gram106_run0Rows.map Grid.ofRows
private theorem box27679_9_gram106_run0_eq : (box27679_9_gram105_left.bind (run row27679Orientation.signs 8 0xb490b084b08391439043804370434031)) = box27679_9_gram106_run0 := by decide +kernel

private theorem box27679_9_gram106_run : box27679_9_gram105_left.bind (run row27679Orientation.signs 8 0xb490b084b08391439043804370434031) = box27679_9_gram106_run0 :=
  box27679_9_gram106_run0_eq

private def box27679_9_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram106_run0 0 0 1 7 (-115403769409094) false).map Grid.toRows)
private def box27679_9_gram106_left : Option (Grid 12) := box27679_9_gram106_leftRows.map Grid.ofRows
private theorem box27679_9_gram106_left_eq : splitChild? row27679Orientation.signs box27679_9_gram106_run0 0 0 1 7 (-115403769409094) false = box27679_9_gram106_left := by decide +kernel

private def box27679_9_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram106_run0 0 0 1 7 (-115403769409094) true).map Grid.toRows)
private def box27679_9_gram106_right : Option (Grid 12) := box27679_9_gram106_rightRows.map Grid.ofRows
private theorem box27679_9_gram106_right_eq : splitChild? row27679Orientation.signs box27679_9_gram106_run0 0 0 1 7 (-115403769409094) true = box27679_9_gram106_right := by decide +kernel

private def box27679_9_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram106_left.bind (run row27679Orientation.signs 32 0x9376637597659573756376537632537175bab5a76397b58476537632857154715371b790b49075ba6397b584b0849073763285715471b790b4903270974075bab584b084b79385739073807380437043547170314031b490974075bab584b084b79381938573847390739843974391435471437132717341973175317031))).map Grid.toRows)
private def box27679_9_gram107_run0 : Option (Grid 12) := box27679_9_gram107_run0Rows.map Grid.ofRows
private theorem box27679_9_gram107_run0_eq : (box27679_9_gram106_left.bind (run row27679Orientation.signs 32 0x9376637597659573756376537632537175bab5a76397b58476537632857154715371b790b49075ba6397b584b0849073763285715471b790b4903270974075bab584b084b79385739073807380437043547170314031b490974075bab584b084b79381938573847390739843974391435471437132717341973175317031)) = box27679_9_gram107_run0 := by decide +kernel

private def box27679_9_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram107_run0.bind (run row27679Orientation.signs 31 0x9376637597659573756376537632537175bab5a76397b58476537632857154715371b790b49075ba6397b584b0849073763285715471b790b49032709740))).map Grid.toRows)
private def box27679_9_gram107_run32 : Option (Grid 12) := box27679_9_gram107_run32Rows.map Grid.ofRows
private theorem box27679_9_gram107_run32_eq : (box27679_9_gram107_run0.bind (run row27679Orientation.signs 31 0x9376637597659573756376537632537175bab5a76397b58476537632857154715371b790b49075ba6397b584b0849073763285715471b790b49032709740)) = box27679_9_gram107_run32 := by decide +kernel

private theorem box27679_9_gram107_run : box27679_9_gram106_left.bind (run row27679Orientation.signs 63 0x9376637597659573756376537632537175bab5a76397b58476537632857154715371b790b49075ba6397b584b0849073763285715471b790b4903270974075bab584b084b79385739073807380437043547170314031b490974075bab584b084b79381938573847390739843974391435471437132717341973175317031) = box27679_9_gram107_run32 :=
  run_from_eq row27679Orientation.signs 32 31 0x9376637597659573756376537632537175bab5a76397b58476537632857154715371b790b49075ba6397b584b0849073763285715471b790b4903270974075bab584b084b79385739073807380437043547170314031b490974075bab584b084b79381938573847390739843974391435471437132717341973175317031 box27679_9_gram107_run0_eq (box27679_9_gram107_run32_eq)

def box27679_9_gram107 : Tree 12 := .close 63 0x9376637597659573756376537632537175bab5a76397b58476537632857154715371b790b49075ba6397b584b0849073763285715471b790b4903270974075bab584b084b79385739073807380437043547170314031b490974075bab584b084b79381938573847390739843974391435471437132717341973175317031
private theorem box27679_9_gram107_checked : box27679_9_gram107.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram106_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram107_run (by decide +kernel)

private def box27679_9_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram106_right.bind (run row27679Orientation.signs 3 0x703154717341))).map Grid.toRows)
private def box27679_9_gram108_run0 : Option (Grid 12) := box27679_9_gram108_run0Rows.map Grid.ofRows
private theorem box27679_9_gram108_run0_eq : (box27679_9_gram106_right.bind (run row27679Orientation.signs 3 0x703154717341)) = box27679_9_gram108_run0 := by decide +kernel

private theorem box27679_9_gram108_run : box27679_9_gram106_right.bind (run row27679Orientation.signs 3 0x703154717341) = box27679_9_gram108_run0 :=
  box27679_9_gram108_run0_eq

private def box27679_9_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram108_run0 0 0 3 4 (175210982461006) false).map Grid.toRows)
private def box27679_9_gram108_left : Option (Grid 12) := box27679_9_gram108_leftRows.map Grid.ofRows
private theorem box27679_9_gram108_left_eq : splitChild? row27679Orientation.signs box27679_9_gram108_run0 0 0 3 4 (175210982461006) false = box27679_9_gram108_left := by decide +kernel

private def box27679_9_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram108_run0 0 0 3 4 (175210982461006) true).map Grid.toRows)
private def box27679_9_gram108_right : Option (Grid 12) := box27679_9_gram108_rightRows.map Grid.ofRows
private theorem box27679_9_gram108_right_eq : splitChild? row27679Orientation.signs box27679_9_gram108_run0 0 0 3 4 (175210982461006) true = box27679_9_gram108_right := by decide +kernel

private def box27679_9_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram108_left.bind (run row27679Orientation.signs 32 0x75ba5471b790b490b54075bab08454715041b490b54075ba54715041b790b54075bab0845471b54075ba54715041b54075ba54715041b790b490b54075ba5471b54075bab584b08454718541504175bab5845471b790b49075bab584b084b790b490b0848541b49097409140b084819384739843914390438043704354314031))).map Grid.toRows)
private def box27679_9_gram109_run0 : Option (Grid 12) := box27679_9_gram109_run0Rows.map Grid.ofRows
private theorem box27679_9_gram109_run0_eq : (box27679_9_gram108_left.bind (run row27679Orientation.signs 32 0x75ba5471b790b490b54075bab08454715041b490b54075ba54715041b790b54075bab0845471b54075ba54715041b54075ba54715041b790b490b54075ba5471b54075bab584b08454718541504175bab5845471b790b49075bab584b084b790b490b0848541b49097409140b084819384739843914390438043704354314031)) = box27679_9_gram109_run0 := by decide +kernel

private def box27679_9_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram109_run0.bind (run row27679Orientation.signs 32 0x75ba5471b790b490b54075bab08454715041b490b54075ba54715041b790b54075bab0845471b54075ba54715041b54075ba54715041b790b490b54075ba5471))).map Grid.toRows)
private def box27679_9_gram109_run32 : Option (Grid 12) := box27679_9_gram109_run32Rows.map Grid.ofRows
private theorem box27679_9_gram109_run32_eq : (box27679_9_gram109_run0.bind (run row27679Orientation.signs 32 0x75ba5471b790b490b54075bab08454715041b490b54075ba54715041b790b54075bab0845471b54075ba54715041b54075ba54715041b790b490b54075ba5471)) = box27679_9_gram109_run32 := by decide +kernel

private theorem box27679_9_gram109_run : box27679_9_gram108_left.bind (run row27679Orientation.signs 64 0x75ba5471b790b490b54075bab08454715041b490b54075ba54715041b790b54075bab0845471b54075ba54715041b54075ba54715041b790b490b54075ba5471b54075bab584b08454718541504175bab5845471b790b49075bab584b084b790b490b0848541b49097409140b084819384739843914390438043704354314031) = box27679_9_gram109_run32 :=
  run_from_eq row27679Orientation.signs 32 32 0x75ba5471b790b490b54075bab08454715041b490b54075ba54715041b790b54075bab0845471b54075ba54715041b54075ba54715041b790b490b54075ba5471b54075bab584b08454718541504175bab5845471b790b49075bab584b084b790b490b0848541b49097409140b084819384739843914390438043704354314031 box27679_9_gram109_run0_eq (box27679_9_gram109_run32_eq)

private def box27679_9_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram109_run32 0 0 1 7 (-107254437184821) false).map Grid.toRows)
private def box27679_9_gram109_left : Option (Grid 12) := box27679_9_gram109_leftRows.map Grid.ofRows
private theorem box27679_9_gram109_left_eq : splitChild? row27679Orientation.signs box27679_9_gram109_run32 0 0 1 7 (-107254437184821) false = box27679_9_gram109_left := by decide +kernel

private def box27679_9_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram109_run32 0 0 1 7 (-107254437184821) true).map Grid.toRows)
private def box27679_9_gram109_right : Option (Grid 12) := box27679_9_gram109_rightRows.map Grid.ofRows
private theorem box27679_9_gram109_right_eq : splitChild? row27679Orientation.signs box27679_9_gram109_run32 0 0 1 7 (-107254437184821) true = box27679_9_gram109_right := by decide +kernel

private def box27679_9_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram109_left.bind (run row27679Orientation.signs 32 0x417373525371327075bab5a775965296b58492735273765376329571857154717031b790b4903270974075bab584b084b793b783847397438571547173417041973175317031))).map Grid.toRows)
private def box27679_9_gram110_run0 : Option (Grid 12) := box27679_9_gram110_run0Rows.map Grid.ofRows
private theorem box27679_9_gram110_run0_eq : (box27679_9_gram109_left.bind (run row27679Orientation.signs 32 0x417373525371327075bab5a775965296b58492735273765376329571857154717031b790b4903270974075bab584b084b793b783847397438571547173417041973175317031)) = box27679_9_gram110_run0 := by decide +kernel

private def box27679_9_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram110_run0.bind (run row27679Orientation.signs 3 0x417373525371))).map Grid.toRows)
private def box27679_9_gram110_run32 : Option (Grid 12) := box27679_9_gram110_run32Rows.map Grid.ofRows
private theorem box27679_9_gram110_run32_eq : (box27679_9_gram110_run0.bind (run row27679Orientation.signs 3 0x417373525371)) = box27679_9_gram110_run32 := by decide +kernel

private theorem box27679_9_gram110_run : box27679_9_gram109_left.bind (run row27679Orientation.signs 35 0x417373525371327075bab5a775965296b58492735273765376329571857154717031b790b4903270974075bab584b084b793b783847397438571547173417041973175317031) = box27679_9_gram110_run32 :=
  run_from_eq row27679Orientation.signs 32 3 0x417373525371327075bab5a775965296b58492735273765376329571857154717031b790b4903270974075bab584b084b793b783847397438571547173417041973175317031 box27679_9_gram110_run0_eq (box27679_9_gram110_run32_eq)

def box27679_9_gram110 : Tree 12 := .close 35 0x417373525371327075bab5a775965296b58492735273765376329571857154717031b790b4903270974075bab584b084b793b783847397438571547173417041973175317031
private theorem box27679_9_gram110_checked : box27679_9_gram110.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram109_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram110_run (by decide +kernel)

private def box27679_9_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram109_right.bind (run row27679Orientation.signs 32 0x217552732153537273527532537175bab5a775965296b58492735273217376329571857154715371b790b4903270974075ba63977596b084763295717031b790b49032709740b54075bab584b08484738571547197417341704150417031))).map Grid.toRows)
private def box27679_9_gram111_run0 : Option (Grid 12) := box27679_9_gram111_run0Rows.map Grid.ofRows
private theorem box27679_9_gram111_run0_eq : (box27679_9_gram109_right.bind (run row27679Orientation.signs 32 0x217552732153537273527532537175bab5a775965296b58492735273217376329571857154715371b790b4903270974075ba63977596b084763295717031b790b49032709740b54075bab584b08484738571547197417341704150417031)) = box27679_9_gram111_run0 := by decide +kernel

private def box27679_9_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram111_run0.bind (run row27679Orientation.signs 15 0x217552732153537273527532537175bab5a775965296b584927352732173))).map Grid.toRows)
private def box27679_9_gram111_run32 : Option (Grid 12) := box27679_9_gram111_run32Rows.map Grid.ofRows
private theorem box27679_9_gram111_run32_eq : (box27679_9_gram111_run0.bind (run row27679Orientation.signs 15 0x217552732153537273527532537175bab5a775965296b584927352732173)) = box27679_9_gram111_run32 := by decide +kernel

private theorem box27679_9_gram111_run : box27679_9_gram109_right.bind (run row27679Orientation.signs 47 0x217552732153537273527532537175bab5a775965296b58492735273217376329571857154715371b790b4903270974075ba63977596b084763295717031b790b49032709740b54075bab584b08484738571547197417341704150417031) = box27679_9_gram111_run32 :=
  run_from_eq row27679Orientation.signs 32 15 0x217552732153537273527532537175bab5a775965296b58492735273217376329571857154715371b790b4903270974075ba63977596b084763295717031b790b49032709740b54075bab584b08484738571547197417341704150417031 box27679_9_gram111_run0_eq (box27679_9_gram111_run32_eq)

def box27679_9_gram111 : Tree 12 := .close 47 0x217552732153537273527532537175bab5a775965296b58492735273217376329571857154715371b790b4903270974075ba63977596b084763295717031b790b49032709740b54075bab584b08484738571547197417341704150417031
private theorem box27679_9_gram111_checked : box27679_9_gram111.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram109_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram111_run (by decide +kernel)

def box27679_9_gram109 : Tree 12 := .split 64 0x75ba5471b790b490b54075bab08454715041b490b54075ba54715041b790b54075bab0845471b54075ba54715041b54075ba54715041b790b490b54075ba5471b54075bab584b08454718541504175bab5845471b790b49075bab584b084b790b490b0848541b49097409140b084819384739843914390438043704354314031 1 7 (-107254437184821) box27679_9_gram110 box27679_9_gram111
private theorem box27679_9_gram109_checked : box27679_9_gram109.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram108_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram109_run box27679_9_gram109_left_eq box27679_9_gram109_right_eq box27679_9_gram110_checked box27679_9_gram111_checked

private def box27679_9_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram108_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_9_gram112_run0 : Option (Grid 12) := box27679_9_gram112_run0Rows.map Grid.ofRows
private theorem box27679_9_gram112_run0_eq : (box27679_9_gram108_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_9_gram112_run0 := by decide +kernel

private theorem box27679_9_gram112_run : box27679_9_gram108_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_9_gram112_run0 :=
  box27679_9_gram112_run0_eq

def box27679_9_gram112 : Tree 12 := .close 1 0x7043
private theorem box27679_9_gram112_checked : box27679_9_gram112.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram108_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram112_run (by decide +kernel)

def box27679_9_gram108 : Tree 12 := .split 3 0x703154717341 3 4 (175210982461006) box27679_9_gram109 box27679_9_gram112
private theorem box27679_9_gram108_checked : box27679_9_gram108.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram106_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram108_run box27679_9_gram108_left_eq box27679_9_gram108_right_eq box27679_9_gram109_checked box27679_9_gram112_checked

def box27679_9_gram106 : Tree 12 := .split 8 0xb490b084b08391439043804370434031 1 7 (-115403769409094) box27679_9_gram107 box27679_9_gram108
private theorem box27679_9_gram106_checked : box27679_9_gram106.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram105_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram106_run box27679_9_gram106_left_eq box27679_9_gram106_right_eq box27679_9_gram107_checked box27679_9_gram108_checked

private def box27679_9_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram105_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_9_gram113_run0 : Option (Grid 12) := box27679_9_gram113_run0Rows.map Grid.ofRows
private theorem box27679_9_gram113_run0_eq : (box27679_9_gram105_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_9_gram113_run0 := by decide +kernel

private theorem box27679_9_gram113_run : box27679_9_gram105_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_9_gram113_run0 :=
  box27679_9_gram113_run0_eq

def box27679_9_gram113 : Tree 12 := .close 1 0x7043
private theorem box27679_9_gram113_checked : box27679_9_gram113.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram105_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram113_run (by decide +kernel)

def box27679_9_gram105 : Tree 12 := .split 1 0x7341 3 4 (183717031905681) box27679_9_gram106 box27679_9_gram113
private theorem box27679_9_gram105_checked : box27679_9_gram105.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram103_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram105_run box27679_9_gram105_left_eq box27679_9_gram105_right_eq box27679_9_gram106_checked box27679_9_gram113_checked

def box27679_9_gram103 : Tree 12 := .split 3 0xb38471939143 1 7 (-131702433857641) box27679_9_gram104 box27679_9_gram105
theorem box27679_9_gram103_checked : box27679_9_gram103.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram51_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram103_run box27679_9_gram103_left_eq box27679_9_gram103_right_eq box27679_9_gram104_checked box27679_9_gram105_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
