module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.Bounds

/-! # Gram checks for row 27679 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_12_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram104_left.bind (run row27679Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27679_12_gram105_run0 : Option (Grid 12) := box27679_12_gram105_run0Rows.map Grid.ofRows
private theorem box27679_12_gram105_run0_eq : (box27679_12_gram104_left.bind (run row27679Orientation.signs 1 0x7531)) = box27679_12_gram105_run0 := by decide +kernel

private theorem box27679_12_gram105_run : box27679_12_gram104_left.bind (run row27679Orientation.signs 1 0x7531) = box27679_12_gram105_run0 :=
  box27679_12_gram105_run0_eq

private def box27679_12_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram105_run0 0 0 3 4 (160413351561038) false).map Grid.toRows)
private def box27679_12_gram105_left : Option (Grid 12) := box27679_12_gram105_leftRows.map Grid.ofRows
private theorem box27679_12_gram105_left_eq : splitChild? row27679Orientation.signs box27679_12_gram105_run0 0 0 3 4 (160413351561038) false = box27679_12_gram105_left := by decide +kernel

private def box27679_12_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram105_run0 0 0 3 4 (160413351561038) true).map Grid.toRows)
private def box27679_12_gram105_right : Option (Grid 12) := box27679_12_gram105_rightRows.map Grid.ofRows
private theorem box27679_12_gram105_right_eq : splitChild? row27679Orientation.signs box27679_12_gram105_run0 0 0 3 4 (160413351561038) true = box27679_12_gram105_right := by decide +kernel

private def box27679_12_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram105_left.bind (run row27679Orientation.signs 4 0x9143904380434031))).map Grid.toRows)
private def box27679_12_gram106_run0 : Option (Grid 12) := box27679_12_gram106_run0Rows.map Grid.ofRows
private theorem box27679_12_gram106_run0_eq : (box27679_12_gram105_left.bind (run row27679Orientation.signs 4 0x9143904380434031)) = box27679_12_gram106_run0 := by decide +kernel

private theorem box27679_12_gram106_run : box27679_12_gram105_left.bind (run row27679Orientation.signs 4 0x9143904380434031) = box27679_12_gram106_run0 :=
  box27679_12_gram106_run0_eq

private def box27679_12_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram106_run0 0 0 1 7 (-110916704142552) false).map Grid.toRows)
private def box27679_12_gram106_left : Option (Grid 12) := box27679_12_gram106_leftRows.map Grid.ofRows
private theorem box27679_12_gram106_left_eq : splitChild? row27679Orientation.signs box27679_12_gram106_run0 0 0 1 7 (-110916704142552) false = box27679_12_gram106_left := by decide +kernel

private def box27679_12_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram106_run0 0 0 1 7 (-110916704142552) true).map Grid.toRows)
private def box27679_12_gram106_right : Option (Grid 12) := box27679_12_gram106_rightRows.map Grid.ofRows
private theorem box27679_12_gram106_right_eq : splitChild? row27679Orientation.signs box27679_12_gram106_run0 0 0 1 7 (-110916704142552) true = box27679_12_gram106_right := by decide +kernel

private def box27679_12_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram106_left.bind (run row27679Orientation.signs 21 0x75ba5041b790b54054715041b49075bab084b790b490b08384738073b543547132719741734170417531))).map Grid.toRows)
private def box27679_12_gram107_run0 : Option (Grid 12) := box27679_12_gram107_run0Rows.map Grid.ofRows
private theorem box27679_12_gram107_run0_eq : (box27679_12_gram106_left.bind (run row27679Orientation.signs 21 0x75ba5041b790b54054715041b49075bab084b790b490b08384738073b543547132719741734170417531)) = box27679_12_gram107_run0 := by decide +kernel

private theorem box27679_12_gram107_run : box27679_12_gram106_left.bind (run row27679Orientation.signs 21 0x75ba5041b790b54054715041b49075bab084b790b490b08384738073b543547132719741734170417531) = box27679_12_gram107_run0 :=
  box27679_12_gram107_run0_eq

private def box27679_12_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram107_run0 0 0 3 4 (158009631268824) false).map Grid.toRows)
private def box27679_12_gram107_left : Option (Grid 12) := box27679_12_gram107_leftRows.map Grid.ofRows
private theorem box27679_12_gram107_left_eq : splitChild? row27679Orientation.signs box27679_12_gram107_run0 0 0 3 4 (158009631268824) false = box27679_12_gram107_left := by decide +kernel

private def box27679_12_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram107_run0 0 0 3 4 (158009631268824) true).map Grid.toRows)
private def box27679_12_gram107_right : Option (Grid 12) := box27679_12_gram107_rightRows.map Grid.ofRows
private theorem box27679_12_gram107_right_eq : splitChild? row27679Orientation.signs box27679_12_gram107_run0 0 0 3 4 (158009631268824) true = box27679_12_gram107_right := by decide +kernel

private def box27679_12_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram107_left.bind (run row27679Orientation.signs 22 0x7352527175bab5a75296217395715371b790927032709740b540b08484738073914390435471734170414031))).map Grid.toRows)
private def box27679_12_gram108_run0 : Option (Grid 12) := box27679_12_gram108_run0Rows.map Grid.ofRows
private theorem box27679_12_gram108_run0_eq : (box27679_12_gram107_left.bind (run row27679Orientation.signs 22 0x7352527175bab5a75296217395715371b790927032709740b540b08484738073914390435471734170414031)) = box27679_12_gram108_run0 := by decide +kernel

private theorem box27679_12_gram108_run : box27679_12_gram107_left.bind (run row27679Orientation.signs 22 0x7352527175bab5a75296217395715371b790927032709740b540b08484738073914390435471734170414031) = box27679_12_gram108_run0 :=
  box27679_12_gram108_run0_eq

def box27679_12_gram108 : Tree 12 := .close 22 0x7352527175bab5a75296217395715371b790927032709740b540b08484738073914390435471734170414031
private theorem box27679_12_gram108_checked : box27679_12_gram108.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram107_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram108_run (by decide +kernel)

private def box27679_12_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram107_right.bind (run row27679Orientation.signs 26 0x73525371527175ba5296217395719741b790927032709740b54075bab584b0848473807391439043804385715471734170414031))).map Grid.toRows)
private def box27679_12_gram109_run0 : Option (Grid 12) := box27679_12_gram109_run0Rows.map Grid.ofRows
private theorem box27679_12_gram109_run0_eq : (box27679_12_gram107_right.bind (run row27679Orientation.signs 26 0x73525371527175ba5296217395719741b790927032709740b54075bab584b0848473807391439043804385715471734170414031)) = box27679_12_gram109_run0 := by decide +kernel

private theorem box27679_12_gram109_run : box27679_12_gram107_right.bind (run row27679Orientation.signs 26 0x73525371527175ba5296217395719741b790927032709740b54075bab584b0848473807391439043804385715471734170414031) = box27679_12_gram109_run0 :=
  box27679_12_gram109_run0_eq

def box27679_12_gram109 : Tree 12 := .close 26 0x73525371527175ba5296217395719741b790927032709740b54075bab584b0848473807391439043804385715471734170414031
private theorem box27679_12_gram109_checked : box27679_12_gram109.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram107_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram109_run (by decide +kernel)

def box27679_12_gram107 : Tree 12 := .split 21 0x75ba5041b790b54054715041b49075bab084b790b490b08384738073b543547132719741734170417531 3 4 (158009631268824) box27679_12_gram108 box27679_12_gram109
private theorem box27679_12_gram107_checked : box27679_12_gram107.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram106_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram107_run box27679_12_gram107_left_eq box27679_12_gram107_right_eq box27679_12_gram108_checked box27679_12_gram109_checked

private def box27679_12_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram106_right.bind (run row27679Orientation.signs 32 0x529675329571547175ba5296b0845273b54395715471b790b49075bab084b54354715431b790b49075bab084b790b490927032709740b08484738073b54354713271974173417041))).map Grid.toRows)
private def box27679_12_gram110_run0 : Option (Grid 12) := box27679_12_gram110_run0Rows.map Grid.ofRows
private theorem box27679_12_gram110_run0_eq : (box27679_12_gram106_right.bind (run row27679Orientation.signs 32 0x529675329571547175ba5296b0845273b54395715471b790b49075bab084b54354715431b790b49075bab084b790b490927032709740b08484738073b54354713271974173417041)) = box27679_12_gram110_run0 := by decide +kernel

private def box27679_12_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram110_run0.bind (run row27679Orientation.signs 4 0x5296753295715471))).map Grid.toRows)
private def box27679_12_gram110_run32 : Option (Grid 12) := box27679_12_gram110_run32Rows.map Grid.ofRows
private theorem box27679_12_gram110_run32_eq : (box27679_12_gram110_run0.bind (run row27679Orientation.signs 4 0x5296753295715471)) = box27679_12_gram110_run32 := by decide +kernel

private theorem box27679_12_gram110_run : box27679_12_gram106_right.bind (run row27679Orientation.signs 36 0x529675329571547175ba5296b0845273b54395715471b790b49075bab084b54354715431b790b49075bab084b790b490927032709740b08484738073b54354713271974173417041) = box27679_12_gram110_run32 :=
  run_from_eq row27679Orientation.signs 32 4 0x529675329571547175ba5296b0845273b54395715471b790b49075bab084b54354715431b790b49075bab084b790b490927032709740b08484738073b54354713271974173417041 box27679_12_gram110_run0_eq (box27679_12_gram110_run32_eq)

private def box27679_12_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram110_run32 0 0 3 4 (158009631268824) false).map Grid.toRows)
private def box27679_12_gram110_left : Option (Grid 12) := box27679_12_gram110_leftRows.map Grid.ofRows
private theorem box27679_12_gram110_left_eq : splitChild? row27679Orientation.signs box27679_12_gram110_run32 0 0 3 4 (158009631268824) false = box27679_12_gram110_left := by decide +kernel

private def box27679_12_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram110_run32 0 0 3 4 (158009631268824) true).map Grid.toRows)
private def box27679_12_gram110_right : Option (Grid 12) := box27679_12_gram110_rightRows.map Grid.ofRows
private theorem box27679_12_gram110_right_eq : splitChild? row27679Orientation.signs box27679_12_gram110_run32 0 0 3 4 (158009631268824) true = box27679_12_gram110_right := by decide +kernel

private def box27679_12_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram110_left.bind (run row27679Orientation.signs 32 0x73525371527175bab5a75296b783217395719741b790927032709740b54075bab08484738073b54391439043804375325471327173417041504154314031b790b490))).map Grid.toRows)
private def box27679_12_gram111_run0 : Option (Grid 12) := box27679_12_gram111_run0Rows.map Grid.ofRows
private theorem box27679_12_gram111_run0_eq : (box27679_12_gram110_left.bind (run row27679Orientation.signs 32 0x73525371527175bab5a75296b783217395719741b790927032709740b54075bab08484738073b54391439043804375325471327173417041504154314031b790b490)) = box27679_12_gram111_run0 := by decide +kernel

private def box27679_12_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram111_run0.bind (run row27679Orientation.signs 1 0x7352))).map Grid.toRows)
private def box27679_12_gram111_run32 : Option (Grid 12) := box27679_12_gram111_run32Rows.map Grid.ofRows
private theorem box27679_12_gram111_run32_eq : (box27679_12_gram111_run0.bind (run row27679Orientation.signs 1 0x7352)) = box27679_12_gram111_run32 := by decide +kernel

private theorem box27679_12_gram111_run : box27679_12_gram110_left.bind (run row27679Orientation.signs 33 0x73525371527175bab5a75296b783217395719741b790927032709740b54075bab08484738073b54391439043804375325471327173417041504154314031b790b490) = box27679_12_gram111_run32 :=
  run_from_eq row27679Orientation.signs 32 1 0x73525371527175bab5a75296b783217395719741b790927032709740b54075bab08484738073b54391439043804375325471327173417041504154314031b790b490 box27679_12_gram111_run0_eq (box27679_12_gram111_run32_eq)

def box27679_12_gram111 : Tree 12 := .close 33 0x73525371527175bab5a75296b783217395719741b790927032709740b54075bab08484738073b54391439043804375325471327173417041504154314031b790b490
private theorem box27679_12_gram111_checked : box27679_12_gram111.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram110_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram111_run (by decide +kernel)

private def box27679_12_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram110_right.bind (run row27679Orientation.signs 32 0x71baa1757532b790b19075ba5296b584b084957185715471b790b49092703270974075bab084b19381938473527380739843b543914390438043753254717341534170414031b790))).map Grid.toRows)
private def box27679_12_gram112_run0 : Option (Grid 12) := box27679_12_gram112_run0Rows.map Grid.ofRows
private theorem box27679_12_gram112_run0_eq : (box27679_12_gram110_right.bind (run row27679Orientation.signs 32 0x71baa1757532b790b19075ba5296b584b084957185715471b790b49092703270974075bab084b19381938473527380739843b543914390438043753254717341534170414031b790)) = box27679_12_gram112_run0 := by decide +kernel

private def box27679_12_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram112_run0.bind (run row27679Orientation.signs 4 0x71baa1757532b790))).map Grid.toRows)
private def box27679_12_gram112_run32 : Option (Grid 12) := box27679_12_gram112_run32Rows.map Grid.ofRows
private theorem box27679_12_gram112_run32_eq : (box27679_12_gram112_run0.bind (run row27679Orientation.signs 4 0x71baa1757532b790)) = box27679_12_gram112_run32 := by decide +kernel

private theorem box27679_12_gram112_run : box27679_12_gram110_right.bind (run row27679Orientation.signs 36 0x71baa1757532b790b19075ba5296b584b084957185715471b790b49092703270974075bab084b19381938473527380739843b543914390438043753254717341534170414031b790) = box27679_12_gram112_run32 :=
  run_from_eq row27679Orientation.signs 32 4 0x71baa1757532b790b19075ba5296b584b084957185715471b790b49092703270974075bab084b19381938473527380739843b543914390438043753254717341534170414031b790 box27679_12_gram112_run0_eq (box27679_12_gram112_run32_eq)

def box27679_12_gram112 : Tree 12 := .close 36 0x71baa1757532b790b19075ba5296b584b084957185715471b790b49092703270974075bab084b19381938473527380739843b543914390438043753254717341534170414031b790
private theorem box27679_12_gram112_checked : box27679_12_gram112.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram110_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram112_run (by decide +kernel)

def box27679_12_gram110 : Tree 12 := .split 36 0x529675329571547175ba5296b0845273b54395715471b790b49075bab084b54354715431b790b49075bab084b790b490927032709740b08484738073b54354713271974173417041 3 4 (158009631268824) box27679_12_gram111 box27679_12_gram112
private theorem box27679_12_gram110_checked : box27679_12_gram110.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram106_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram110_run box27679_12_gram110_left_eq box27679_12_gram110_right_eq box27679_12_gram111_checked box27679_12_gram112_checked

def box27679_12_gram106 : Tree 12 := .split 4 0x9143904380434031 1 7 (-110916704142552) box27679_12_gram107 box27679_12_gram110
private theorem box27679_12_gram106_checked : box27679_12_gram106.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram105_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram106_run box27679_12_gram106_left_eq box27679_12_gram106_right_eq box27679_12_gram107_checked box27679_12_gram110_checked

private def box27679_12_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram105_right.bind (run row27679Orientation.signs 32 0x75ba639776537632b790b490b54075ba6397b08476537632547153715031b790b490b54075ba6397b584b0847653763285715471537154315031b790b49075ba6397b584b08476328571547153715431b790b49075ba6397b584b08476328571547153715431b790b49075ba6397b540b0847632547153715041b790b49075ba6397b584b08485715471b790b49075bab084b790b49032709740b084b5437632827197417031b4903270b084b19381938473984391439043804354717341704154314031))).map Grid.toRows)
private def box27679_12_gram113_run0 : Option (Grid 12) := box27679_12_gram113_run0Rows.map Grid.ofRows
private theorem box27679_12_gram113_run0_eq : (box27679_12_gram105_right.bind (run row27679Orientation.signs 32 0x75ba639776537632b790b490b54075ba6397b08476537632547153715031b790b490b54075ba6397b584b0847653763285715471537154315031b790b49075ba6397b584b08476328571547153715431b790b49075ba6397b584b08476328571547153715431b790b49075ba6397b540b0847632547153715041b790b49075ba6397b584b08485715471b790b49075bab084b790b49032709740b084b5437632827197417031b4903270b084b19381938473984391439043804354717341704154314031)) = box27679_12_gram113_run0 := by decide +kernel

private def box27679_12_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram113_run0.bind (run row27679Orientation.signs 32 0x75ba639776537632b790b490b54075ba6397b08476537632547153715031b790b490b54075ba6397b584b0847653763285715471537154315031b790b49075ba6397b584b08476328571547153715431b790b49075ba6397b584b08476328571547153715431b790b49075ba6397b540b0847632547153715041b790b49075ba6397b584))).map Grid.toRows)
private def box27679_12_gram113_run32 : Option (Grid 12) := box27679_12_gram113_run32Rows.map Grid.ofRows
private theorem box27679_12_gram113_run32_eq : (box27679_12_gram113_run0.bind (run row27679Orientation.signs 32 0x75ba639776537632b790b490b54075ba6397b08476537632547153715031b790b490b54075ba6397b584b0847653763285715471537154315031b790b49075ba6397b584b08476328571547153715431b790b49075ba6397b584b08476328571547153715431b790b49075ba6397b540b0847632547153715041b790b49075ba6397b584)) = box27679_12_gram113_run32 := by decide +kernel

private def box27679_12_gram113_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram113_run32.bind (run row27679Orientation.signs 32 0x75ba639776537632b790b490b54075ba6397b08476537632547153715031b790b490b54075ba6397b584b0847653763285715471537154315031b790b49075ba6397b584))).map Grid.toRows)
private def box27679_12_gram113_run64 : Option (Grid 12) := box27679_12_gram113_run64Rows.map Grid.ofRows
private theorem box27679_12_gram113_run64_eq : (box27679_12_gram113_run32.bind (run row27679Orientation.signs 32 0x75ba639776537632b790b490b54075ba6397b08476537632547153715031b790b490b54075ba6397b584b0847653763285715471537154315031b790b49075ba6397b584)) = box27679_12_gram113_run64 := by decide +kernel

private def box27679_12_gram113_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram113_run64.bind (run row27679Orientation.signs 2 0x75ba6397))).map Grid.toRows)
private def box27679_12_gram113_run96 : Option (Grid 12) := box27679_12_gram113_run96Rows.map Grid.ofRows
private theorem box27679_12_gram113_run96_eq : (box27679_12_gram113_run64.bind (run row27679Orientation.signs 2 0x75ba6397)) = box27679_12_gram113_run96 := by decide +kernel

private theorem box27679_12_gram113_run : box27679_12_gram105_right.bind (run row27679Orientation.signs 98 0x75ba639776537632b790b490b54075ba6397b08476537632547153715031b790b490b54075ba6397b584b0847653763285715471537154315031b790b49075ba6397b584b08476328571547153715431b790b49075ba6397b584b08476328571547153715431b790b49075ba6397b540b0847632547153715041b790b49075ba6397b584b08485715471b790b49075bab084b790b49032709740b084b5437632827197417031b4903270b084b19381938473984391439043804354717341704154314031) = box27679_12_gram113_run96 :=
  run_from_eq row27679Orientation.signs 32 66 0x75ba639776537632b790b490b54075ba6397b08476537632547153715031b790b490b54075ba6397b584b0847653763285715471537154315031b790b49075ba6397b584b08476328571547153715431b790b49075ba6397b584b08476328571547153715431b790b49075ba6397b540b0847632547153715041b790b49075ba6397b584b08485715471b790b49075bab084b790b49032709740b084b5437632827197417031b4903270b084b19381938473984391439043804354717341704154314031 box27679_12_gram113_run0_eq (run_from_eq row27679Orientation.signs 32 34 0x75ba639776537632b790b490b54075ba6397b08476537632547153715031b790b490b54075ba6397b584b0847653763285715471537154315031b790b49075ba6397b584b08476328571547153715431b790b49075ba6397b584b08476328571547153715431b790b49075ba6397b540b0847632547153715041b790b49075ba6397b584 box27679_12_gram113_run32_eq (run_from_eq row27679Orientation.signs 32 2 0x75ba639776537632b790b490b54075ba6397b08476537632547153715031b790b490b54075ba6397b584b0847653763285715471537154315031b790b49075ba6397b584 box27679_12_gram113_run64_eq (box27679_12_gram113_run96_eq)))

private def box27679_12_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram113_run96 0 0 1 7 (-110916704142552) false).map Grid.toRows)
private def box27679_12_gram113_left : Option (Grid 12) := box27679_12_gram113_leftRows.map Grid.ofRows
private theorem box27679_12_gram113_left_eq : splitChild? row27679Orientation.signs box27679_12_gram113_run96 0 0 1 7 (-110916704142552) false = box27679_12_gram113_left := by decide +kernel

private def box27679_12_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram113_run96 0 0 1 7 (-110916704142552) true).map Grid.toRows)
private def box27679_12_gram113_right : Option (Grid 12) := box27679_12_gram113_rightRows.map Grid.ofRows
private theorem box27679_12_gram113_right_eq : splitChild? row27679Orientation.signs box27679_12_gram113_run96 0 0 1 7 (-110916704142552) true = box27679_12_gram113_right := by decide +kernel

private def box27679_12_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram113_left.bind (run row27679Orientation.signs 20 0x7352327075bab5a7529695717031b79092709740b540b08484735273807397417341704175317031))).map Grid.toRows)
private def box27679_12_gram114_run0 : Option (Grid 12) := box27679_12_gram114_run0Rows.map Grid.ofRows
private theorem box27679_12_gram114_run0_eq : (box27679_12_gram113_left.bind (run row27679Orientation.signs 20 0x7352327075bab5a7529695717031b79092709740b540b08484735273807397417341704175317031)) = box27679_12_gram114_run0 := by decide +kernel

private theorem box27679_12_gram114_run : box27679_12_gram113_left.bind (run row27679Orientation.signs 20 0x7352327075bab5a7529695717031b79092709740b540b08484735273807397417341704175317031) = box27679_12_gram114_run0 :=
  box27679_12_gram114_run0_eq

def box27679_12_gram114 : Tree 12 := .close 20 0x7352327075bab5a7529695717031b79092709740b540b08484735273807397417341704175317031
private theorem box27679_12_gram114_checked : box27679_12_gram114.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram113_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram114_run (by decide +kernel)

private def box27679_12_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram113_right.bind (run row27679Orientation.signs 32 0x70525271703121909270972075ba71ba75965296a1759265b584527376537632753295718571547153718521b790b490b19092703270974075bab5a7639775965296b584b08482735273217376537632957185715471537154317031b790b49092703270974075ba6397b584b08484737653763285715471537197417341704154317031))).map Grid.toRows)
private def box27679_12_gram115_run0 : Option (Grid 12) := box27679_12_gram115_run0Rows.map Grid.ofRows
private theorem box27679_12_gram115_run0_eq : (box27679_12_gram113_right.bind (run row27679Orientation.signs 32 0x70525271703121909270972075ba71ba75965296a1759265b584527376537632753295718571547153718521b790b490b19092703270974075bab5a7639775965296b584b08482735273217376537632957185715471537154317031b790b49092703270974075ba6397b584b08484737653763285715471537197417341704154317031)) = box27679_12_gram115_run0 := by decide +kernel

private def box27679_12_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram115_run0.bind (run row27679Orientation.signs 32 0x70525271703121909270972075ba71ba75965296a1759265b584527376537632753295718571547153718521b790b490b19092703270974075bab5a7639775965296b584))).map Grid.toRows)
private def box27679_12_gram115_run32 : Option (Grid 12) := box27679_12_gram115_run32Rows.map Grid.ofRows
private theorem box27679_12_gram115_run32_eq : (box27679_12_gram115_run0.bind (run row27679Orientation.signs 32 0x70525271703121909270972075ba71ba75965296a1759265b584527376537632753295718571547153718521b790b490b19092703270974075bab5a7639775965296b584)) = box27679_12_gram115_run32 := by decide +kernel

private def box27679_12_gram115_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram115_run32.bind (run row27679Orientation.signs 2 0x70525271))).map Grid.toRows)
private def box27679_12_gram115_run64 : Option (Grid 12) := box27679_12_gram115_run64Rows.map Grid.ofRows
private theorem box27679_12_gram115_run64_eq : (box27679_12_gram115_run32.bind (run row27679Orientation.signs 2 0x70525271)) = box27679_12_gram115_run64 := by decide +kernel

private theorem box27679_12_gram115_run : box27679_12_gram113_right.bind (run row27679Orientation.signs 66 0x70525271703121909270972075ba71ba75965296a1759265b584527376537632753295718571547153718521b790b490b19092703270974075bab5a7639775965296b584b08482735273217376537632957185715471537154317031b790b49092703270974075ba6397b584b08484737653763285715471537197417341704154317031) = box27679_12_gram115_run64 :=
  run_from_eq row27679Orientation.signs 32 34 0x70525271703121909270972075ba71ba75965296a1759265b584527376537632753295718571547153718521b790b490b19092703270974075bab5a7639775965296b584b08482735273217376537632957185715471537154317031b790b49092703270974075ba6397b584b08484737653763285715471537197417341704154317031 box27679_12_gram115_run0_eq (run_from_eq row27679Orientation.signs 32 2 0x70525271703121909270972075ba71ba75965296a1759265b584527376537632753295718571547153718521b790b490b19092703270974075bab5a7639775965296b584 box27679_12_gram115_run32_eq (box27679_12_gram115_run64_eq))

def box27679_12_gram115 : Tree 12 := .close 66 0x70525271703121909270972075ba71ba75965296a1759265b584527376537632753295718571547153718521b790b490b19092703270974075bab5a7639775965296b584b08482735273217376537632957185715471537154317031b790b49092703270974075ba6397b584b08484737653763285715471537197417341704154317031
private theorem box27679_12_gram115_checked : box27679_12_gram115.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram113_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram115_run (by decide +kernel)

def box27679_12_gram113 : Tree 12 := .split 98 0x75ba639776537632b790b490b54075ba6397b08476537632547153715031b790b490b54075ba6397b584b0847653763285715471537154315031b790b49075ba6397b584b08476328571547153715431b790b49075ba6397b584b08476328571547153715431b790b49075ba6397b540b0847632547153715041b790b49075ba6397b584b08485715471b790b49075bab084b790b49032709740b084b5437632827197417031b4903270b084b19381938473984391439043804354717341704154314031 1 7 (-110916704142552) box27679_12_gram114 box27679_12_gram115
private theorem box27679_12_gram113_checked : box27679_12_gram113.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram105_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram113_run box27679_12_gram113_left_eq box27679_12_gram113_right_eq box27679_12_gram114_checked box27679_12_gram115_checked

def box27679_12_gram105 : Tree 12 := .split 1 0x7531 3 4 (160413351561038) box27679_12_gram106 box27679_12_gram113
theorem box27679_12_gram105_checked : box27679_12_gram105.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram104_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram105_run box27679_12_gram105_left_eq box27679_12_gram105_right_eq box27679_12_gram106_checked box27679_12_gram113_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
