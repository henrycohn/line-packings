module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box14.Bounds

/-! # Gram checks for row 27758 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27758_14_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram102_right.bind (run row27758Orientation.signs 2 0x43966194))).map Grid.toRows)
private def box27758_14_gram138_run0 : Option (Grid 12) := box27758_14_gram138_run0Rows.map Grid.ofRows
private theorem box27758_14_gram138_run0_eq : (box27758_14_gram102_right.bind (run row27758Orientation.signs 2 0x43966194)) = box27758_14_gram138_run0 := by decide +kernel

private theorem box27758_14_gram138_run : box27758_14_gram102_right.bind (run row27758Orientation.signs 2 0x43966194) = box27758_14_gram138_run0 :=
  box27758_14_gram138_run0_eq

private def box27758_14_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram138_run0 0 0 1 9 (171265732903881) false).map Grid.toRows)
private def box27758_14_gram138_left : Option (Grid 12) := box27758_14_gram138_leftRows.map Grid.ofRows
private theorem box27758_14_gram138_left_eq : splitChild? row27758Orientation.signs box27758_14_gram138_run0 0 0 1 9 (171265732903881) false = box27758_14_gram138_left := by decide +kernel

private def box27758_14_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram138_run0 0 0 1 9 (171265732903881) true).map Grid.toRows)
private def box27758_14_gram138_right : Option (Grid 12) := box27758_14_gram138_rightRows.map Grid.ofRows
private theorem box27758_14_gram138_right_eq : splitChild? row27758Orientation.signs box27758_14_gram138_run0 0 0 1 9 (171265732903881) true = box27758_14_gram138_right := by decide +kernel

private def box27758_14_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram138_left.bind (run row27758Orientation.signs 1 0x4391))).map Grid.toRows)
private def box27758_14_gram139_run0 : Option (Grid 12) := box27758_14_gram139_run0Rows.map Grid.ofRows
private theorem box27758_14_gram139_run0_eq : (box27758_14_gram138_left.bind (run row27758Orientation.signs 1 0x4391)) = box27758_14_gram139_run0 := by decide +kernel

private theorem box27758_14_gram139_run : box27758_14_gram138_left.bind (run row27758Orientation.signs 1 0x4391) = box27758_14_gram139_run0 :=
  box27758_14_gram139_run0_eq

private def box27758_14_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram139_run0 0 0 4 6 (-54794006694653) false).map Grid.toRows)
private def box27758_14_gram139_left : Option (Grid 12) := box27758_14_gram139_leftRows.map Grid.ofRows
private theorem box27758_14_gram139_left_eq : splitChild? row27758Orientation.signs box27758_14_gram139_run0 0 0 4 6 (-54794006694653) false = box27758_14_gram139_left := by decide +kernel

private def box27758_14_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram139_run0 0 0 4 6 (-54794006694653) true).map Grid.toRows)
private def box27758_14_gram139_right : Option (Grid 12) := box27758_14_gram139_rightRows.map Grid.ofRows
private theorem box27758_14_gram139_right_eq : splitChild? row27758Orientation.signs box27758_14_gram139_run0 0 0 4 6 (-54794006694653) true = box27758_14_gram139_right := by decide +kernel

private theorem box27758_14_gram140_run : box27758_14_gram139_left.bind (run row27758Orientation.signs 0 0x0) = box27758_14_gram139_left :=
  run_from_zero row27758Orientation.signs 0 box27758_14_gram139_left

private def box27758_14_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram139_left 0 0 1 9 (152233888484568) false).map Grid.toRows)
private def box27758_14_gram140_left : Option (Grid 12) := box27758_14_gram140_leftRows.map Grid.ofRows
private theorem box27758_14_gram140_left_eq : splitChild? row27758Orientation.signs box27758_14_gram139_left 0 0 1 9 (152233888484568) false = box27758_14_gram140_left := by decide +kernel

private def box27758_14_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram139_left 0 0 1 9 (152233888484568) true).map Grid.toRows)
private def box27758_14_gram140_right : Option (Grid 12) := box27758_14_gram140_rightRows.map Grid.ofRows
private theorem box27758_14_gram140_right_eq : splitChild? row27758Orientation.signs box27758_14_gram139_left 0 0 1 9 (152233888484568) true = box27758_14_gram140_right := by decide +kernel

private def box27758_14_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram140_left.bind (run row27758Orientation.signs 13 0x6184659384938641854153418031439663946194819343919541))).map Grid.toRows)
private def box27758_14_gram141_run0 : Option (Grid 12) := box27758_14_gram141_run0Rows.map Grid.ofRows
private theorem box27758_14_gram141_run0_eq : (box27758_14_gram140_left.bind (run row27758Orientation.signs 13 0x6184659384938641854153418031439663946194819343919541)) = box27758_14_gram141_run0 := by decide +kernel

private theorem box27758_14_gram141_run : box27758_14_gram140_left.bind (run row27758Orientation.signs 13 0x6184659384938641854153418031439663946194819343919541) = box27758_14_gram141_run0 :=
  box27758_14_gram141_run0_eq

private def box27758_14_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram141_run0 0 0 4 6 (-65832250626643) false).map Grid.toRows)
private def box27758_14_gram141_left : Option (Grid 12) := box27758_14_gram141_leftRows.map Grid.ofRows
private theorem box27758_14_gram141_left_eq : splitChild? row27758Orientation.signs box27758_14_gram141_run0 0 0 4 6 (-65832250626643) false = box27758_14_gram141_left := by decide +kernel

private def box27758_14_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram141_run0 0 0 4 6 (-65832250626643) true).map Grid.toRows)
private def box27758_14_gram141_right : Option (Grid 12) := box27758_14_gram141_rightRows.map Grid.ofRows
private theorem box27758_14_gram141_right_eq : splitChild? row27758Orientation.signs box27758_14_gram141_run0 0 0 4 6 (-65832250626643) true = box27758_14_gram141_right := by decide +kernel

private def box27758_14_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram141_left.bind (run row27758Orientation.signs 32 0x615465a3a398a98686a5a365a951a841a34185bab584a184a451a18686a5a381a861a840a165659384938043a461a061654153414396a165639460946184a064859365938493864165415341603140314396639461946184))).map Grid.toRows)
private def box27758_14_gram142_run0 : Option (Grid 12) := box27758_14_gram142_run0Rows.map Grid.ofRows
private theorem box27758_14_gram142_run0_eq : (box27758_14_gram141_left.bind (run row27758Orientation.signs 32 0x615465a3a398a98686a5a365a951a841a34185bab584a184a451a18686a5a381a861a840a165659384938043a461a061654153414396a165639460946184a064859365938493864165415341603140314396639461946184)) = box27758_14_gram142_run0 := by decide +kernel

private def box27758_14_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram142_run0.bind (run row27758Orientation.signs 12 0x615465a3a398a98686a5a365a951a841a34185bab584a184))).map Grid.toRows)
private def box27758_14_gram142_run32 : Option (Grid 12) := box27758_14_gram142_run32Rows.map Grid.ofRows
private theorem box27758_14_gram142_run32_eq : (box27758_14_gram142_run0.bind (run row27758Orientation.signs 12 0x615465a3a398a98686a5a365a951a841a34185bab584a184)) = box27758_14_gram142_run32 := by decide +kernel

private theorem box27758_14_gram142_run : box27758_14_gram141_left.bind (run row27758Orientation.signs 44 0x615465a3a398a98686a5a365a951a841a34185bab584a184a451a18686a5a381a861a840a165659384938043a461a061654153414396a165639460946184a064859365938493864165415341603140314396639461946184) = box27758_14_gram142_run32 :=
  run_from_eq row27758Orientation.signs 32 12 0x615465a3a398a98686a5a365a951a841a34185bab584a184a451a18686a5a381a861a840a165659384938043a461a061654153414396a165639460946184a064859365938493864165415341603140314396639461946184 box27758_14_gram142_run0_eq (box27758_14_gram142_run32_eq)

def box27758_14_gram142 : Tree 12 := .close 44 0x615465a3a398a98686a5a365a951a841a34185bab584a184a451a18686a5a381a861a840a165659384938043a461a061654153414396a165639460946184a064859365938493864165415341603140314396639461946184
private theorem box27758_14_gram142_checked : box27758_14_gram142.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram141_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram142_run (by decide +kernel)

private def box27758_14_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram141_right.bind (run row27758Orientation.signs 14 0x85a68694859365938493a8718741654153414396a165639461946541))).map Grid.toRows)
private def box27758_14_gram143_run0 : Option (Grid 12) := box27758_14_gram143_run0Rows.map Grid.ofRows
private theorem box27758_14_gram143_run0_eq : (box27758_14_gram141_right.bind (run row27758Orientation.signs 14 0x85a68694859365938493a8718741654153414396a165639461946541)) = box27758_14_gram143_run0 := by decide +kernel

private theorem box27758_14_gram143_run : box27758_14_gram141_right.bind (run row27758Orientation.signs 14 0x85a68694859365938493a8718741654153414396a165639461946541) = box27758_14_gram143_run0 :=
  box27758_14_gram143_run0_eq

def box27758_14_gram143 : Tree 12 := .close 14 0x85a68694859365938493a8718741654153414396a165639461946541
private theorem box27758_14_gram143_checked : box27758_14_gram143.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram141_right = true :=
  Tree.checkToFrom_close_eq box27758_14_gram143_run (by decide +kernel)

def box27758_14_gram141 : Tree 12 := .split 13 0x6184659384938641854153418031439663946194819343919541 4 6 (-65832250626643) box27758_14_gram142 box27758_14_gram143
private theorem box27758_14_gram141_checked : box27758_14_gram141.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram140_left = true :=
  Tree.checkToFrom_split_eq box27758_14_gram141_run box27758_14_gram141_left_eq box27758_14_gram141_right_eq box27758_14_gram142_checked box27758_14_gram143_checked

private def box27758_14_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram140_right.bind (run row27758Orientation.signs 25 0xa281a261826121608640a1656094618460846593408165415341803182968694639461946184849381934391809195419031))).map Grid.toRows)
private def box27758_14_gram144_run0 : Option (Grid 12) := box27758_14_gram144_run0Rows.map Grid.ofRows
private theorem box27758_14_gram144_run0_eq : (box27758_14_gram140_right.bind (run row27758Orientation.signs 25 0xa281a261826121608640a1656094618460846593408165415341803182968694639461946184849381934391809195419031)) = box27758_14_gram144_run0 := by decide +kernel

private theorem box27758_14_gram144_run : box27758_14_gram140_right.bind (run row27758Orientation.signs 25 0xa281a261826121608640a1656094618460846593408165415341803182968694639461946184849381934391809195419031) = box27758_14_gram144_run0 :=
  box27758_14_gram144_run0_eq

def box27758_14_gram144 : Tree 12 := .close 25 0xa281a261826121608640a1656094618460846593408165415341803182968694639461946184849381934391809195419031
private theorem box27758_14_gram144_checked : box27758_14_gram144.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram140_right = true :=
  Tree.checkToFrom_close_eq box27758_14_gram144_run (by decide +kernel)

def box27758_14_gram140 : Tree 12 := .split 0 0x0 1 9 (152233888484568) box27758_14_gram141 box27758_14_gram144
private theorem box27758_14_gram140_checked : box27758_14_gram140.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram139_left = true :=
  Tree.checkToFrom_split_eq box27758_14_gram140_run box27758_14_gram140_left_eq box27758_14_gram140_right_eq box27758_14_gram141_checked box27758_14_gram144_checked

private def box27758_14_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram139_right.bind (run row27758Orientation.signs 2 0x94314396))).map Grid.toRows)
private def box27758_14_gram145_run0 : Option (Grid 12) := box27758_14_gram145_run0Rows.map Grid.ofRows
private theorem box27758_14_gram145_run0_eq : (box27758_14_gram139_right.bind (run row27758Orientation.signs 2 0x94314396)) = box27758_14_gram145_run0 := by decide +kernel

private theorem box27758_14_gram145_run : box27758_14_gram139_right.bind (run row27758Orientation.signs 2 0x94314396) = box27758_14_gram145_run0 :=
  box27758_14_gram145_run0_eq

def box27758_14_gram145 : Tree 12 := .close 2 0x94314396
private theorem box27758_14_gram145_checked : box27758_14_gram145.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram139_right = true :=
  Tree.checkToFrom_close_eq box27758_14_gram145_run (by decide +kernel)

def box27758_14_gram139 : Tree 12 := .split 1 0x4391 4 6 (-54794006694653) box27758_14_gram140 box27758_14_gram145
private theorem box27758_14_gram139_checked : box27758_14_gram139.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram138_left = true :=
  Tree.checkToFrom_split_eq box27758_14_gram139_run box27758_14_gram139_left_eq box27758_14_gram139_right_eq box27758_14_gram140_checked box27758_14_gram145_checked

private def box27758_14_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram138_right.bind (run row27758Orientation.signs 6 0x109661848493819391434391))).map Grid.toRows)
private def box27758_14_gram146_run0 : Option (Grid 12) := box27758_14_gram146_run0Rows.map Grid.ofRows
private theorem box27758_14_gram146_run0_eq : (box27758_14_gram138_right.bind (run row27758Orientation.signs 6 0x109661848493819391434391)) = box27758_14_gram146_run0 := by decide +kernel

private theorem box27758_14_gram146_run : box27758_14_gram138_right.bind (run row27758Orientation.signs 6 0x109661848493819391434391) = box27758_14_gram146_run0 :=
  box27758_14_gram146_run0_eq

def box27758_14_gram146 : Tree 12 := .close 6 0x109661848493819391434391
private theorem box27758_14_gram146_checked : box27758_14_gram146.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram138_right = true :=
  Tree.checkToFrom_close_eq box27758_14_gram146_run (by decide +kernel)

def box27758_14_gram138 : Tree 12 := .split 2 0x43966194 1 9 (171265732903881) box27758_14_gram139 box27758_14_gram146
theorem box27758_14_gram138_checked : box27758_14_gram138.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram102_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram138_run box27758_14_gram138_left_eq box27758_14_gram138_right_eq box27758_14_gram139_checked box27758_14_gram146_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
