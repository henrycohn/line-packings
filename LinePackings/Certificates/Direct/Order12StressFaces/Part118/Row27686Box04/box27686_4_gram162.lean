module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_4_gram162_run : box27686_4_gram161_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram161_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram161_left

private def box27686_4_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram161_left 0 0 3 7 (-37358548929089) false).map Grid.toRows)
private def box27686_4_gram162_left : Option (Grid 12) := box27686_4_gram162_leftRows.map Grid.ofRows
private theorem box27686_4_gram162_left_eq : splitChild? row27686Orientation.signs box27686_4_gram161_left 0 0 3 7 (-37358548929089) false = box27686_4_gram162_left := by decide +kernel

private def box27686_4_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram161_left 0 0 3 7 (-37358548929089) true).map Grid.toRows)
private def box27686_4_gram162_right : Option (Grid 12) := box27686_4_gram162_rightRows.map Grid.ofRows
private theorem box27686_4_gram162_right_eq : splitChild? row27686Orientation.signs box27686_4_gram161_left 0 0 3 7 (-37358548929089) true = box27686_4_gram162_right := by decide +kernel

private theorem box27686_4_gram163_run : box27686_4_gram162_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram162_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram162_left

private def box27686_4_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram162_left 0 0 1 7 (-62993015669376) false).map Grid.toRows)
private def box27686_4_gram163_left : Option (Grid 12) := box27686_4_gram163_leftRows.map Grid.ofRows
private theorem box27686_4_gram163_left_eq : splitChild? row27686Orientation.signs box27686_4_gram162_left 0 0 1 7 (-62993015669376) false = box27686_4_gram163_left := by decide +kernel

private def box27686_4_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram162_left 0 0 1 7 (-62993015669376) true).map Grid.toRows)
private def box27686_4_gram163_right : Option (Grid 12) := box27686_4_gram163_rightRows.map Grid.ofRows
private theorem box27686_4_gram163_right_eq : splitChild? row27686Orientation.signs box27686_4_gram162_left 0 0 1 7 (-62993015669376) true = box27686_4_gram163_right := by decide +kernel

private theorem box27686_4_gram164_run : box27686_4_gram163_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram163_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram163_left

private def box27686_4_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram163_left 0 0 1 10 (62993015669375) false).map Grid.toRows)
private def box27686_4_gram164_left : Option (Grid 12) := box27686_4_gram164_leftRows.map Grid.ofRows
private theorem box27686_4_gram164_left_eq : splitChild? row27686Orientation.signs box27686_4_gram163_left 0 0 1 10 (62993015669375) false = box27686_4_gram164_left := by decide +kernel

private def box27686_4_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram163_left 0 0 1 10 (62993015669375) true).map Grid.toRows)
private def box27686_4_gram164_right : Option (Grid 12) := box27686_4_gram164_rightRows.map Grid.ofRows
private theorem box27686_4_gram164_right_eq : splitChild? row27686Orientation.signs box27686_4_gram163_left 0 0 1 10 (62993015669375) true = box27686_4_gram164_right := by decide +kernel

private def box27686_4_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram164_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_4_gram165_run0 : Option (Grid 12) := box27686_4_gram165_run0Rows.map Grid.ofRows
private theorem box27686_4_gram165_run0_eq : (box27686_4_gram164_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_4_gram165_run0 := by decide +kernel

private theorem box27686_4_gram165_run : box27686_4_gram164_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_4_gram165_run0 :=
  box27686_4_gram165_run0_eq

private def box27686_4_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram165_run0 0 0 3 7 (-61565551112582) false).map Grid.toRows)
private def box27686_4_gram165_left : Option (Grid 12) := box27686_4_gram165_leftRows.map Grid.ofRows
private theorem box27686_4_gram165_left_eq : splitChild? row27686Orientation.signs box27686_4_gram165_run0 0 0 3 7 (-61565551112582) false = box27686_4_gram165_left := by decide +kernel

private def box27686_4_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram165_run0 0 0 3 7 (-61565551112582) true).map Grid.toRows)
private def box27686_4_gram165_right : Option (Grid 12) := box27686_4_gram165_rightRows.map Grid.ofRows
private theorem box27686_4_gram165_right_eq : splitChild? row27686Orientation.signs box27686_4_gram165_run0 0 0 3 7 (-61565551112582) true = box27686_4_gram165_right := by decide +kernel

private def box27686_4_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram165_left.bind (run row27686Orientation.signs 28 0x807484938073703287a143919871974184703270732070949174817380737032847197313270734184a743a7703287a1a371873170313270))).map Grid.toRows)
private def box27686_4_gram166_run0 : Option (Grid 12) := box27686_4_gram166_run0Rows.map Grid.ofRows
private theorem box27686_4_gram166_run0_eq : (box27686_4_gram165_left.bind (run row27686Orientation.signs 28 0x807484938073703287a143919871974184703270732070949174817380737032847197313270734184a743a7703287a1a371873170313270)) = box27686_4_gram166_run0 := by decide +kernel

private theorem box27686_4_gram166_run : box27686_4_gram165_left.bind (run row27686Orientation.signs 28 0x807484938073703287a143919871974184703270732070949174817380737032847197313270734184a743a7703287a1a371873170313270) = box27686_4_gram166_run0 :=
  box27686_4_gram166_run0_eq

def box27686_4_gram166 : Tree 12 := .close 28 0x807484938073703287a143919871974184703270732070949174817380737032847197313270734184a743a7703287a1a371873170313270
private theorem box27686_4_gram166_checked : box27686_4_gram166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram165_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram166_run (by decide +kernel)

private def box27686_4_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram165_right.bind (run row27686Orientation.signs 3 0x439191749731))).map Grid.toRows)
private def box27686_4_gram167_run0 : Option (Grid 12) := box27686_4_gram167_run0Rows.map Grid.ofRows
private theorem box27686_4_gram167_run0_eq : (box27686_4_gram165_right.bind (run row27686Orientation.signs 3 0x439191749731)) = box27686_4_gram167_run0 := by decide +kernel

private theorem box27686_4_gram167_run : box27686_4_gram165_right.bind (run row27686Orientation.signs 3 0x439191749731) = box27686_4_gram167_run0 :=
  box27686_4_gram167_run0_eq

private def box27686_4_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram167_run0 0 0 1 7 (-86612758542121) false).map Grid.toRows)
private def box27686_4_gram167_left : Option (Grid 12) := box27686_4_gram167_leftRows.map Grid.ofRows
private theorem box27686_4_gram167_left_eq : splitChild? row27686Orientation.signs box27686_4_gram167_run0 0 0 1 7 (-86612758542121) false = box27686_4_gram167_left := by decide +kernel

private def box27686_4_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram167_run0 0 0 1 7 (-86612758542121) true).map Grid.toRows)
private def box27686_4_gram167_right : Option (Grid 12) := box27686_4_gram167_rightRows.map Grid.ofRows
private theorem box27686_4_gram167_right_eq : splitChild? row27686Orientation.signs box27686_4_gram167_run0 0 0 1 7 (-86612758542121) true = box27686_4_gram167_right := by decide +kernel

private def box27686_4_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram167_left.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_4_gram168_run0 : Option (Grid 12) := box27686_4_gram168_run0Rows.map Grid.ofRows
private theorem box27686_4_gram168_run0_eq : (box27686_4_gram167_left.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_4_gram168_run0 := by decide +kernel

private theorem box27686_4_gram168_run : box27686_4_gram167_left.bind (run row27686Orientation.signs 2 0x71434371) = box27686_4_gram168_run0 :=
  box27686_4_gram168_run0_eq

def box27686_4_gram168 : Tree 12 := .close 2 0x71434371
private theorem box27686_4_gram168_checked : box27686_4_gram168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram167_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram168_run (by decide +kernel)

private def box27686_4_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram167_right.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_4_gram169_run0 : Option (Grid 12) := box27686_4_gram169_run0Rows.map Grid.ofRows
private theorem box27686_4_gram169_run0_eq : (box27686_4_gram167_right.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_4_gram169_run0 := by decide +kernel

private theorem box27686_4_gram169_run : box27686_4_gram167_right.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_4_gram169_run0 :=
  box27686_4_gram169_run0_eq

def box27686_4_gram169 : Tree 12 := .close 3 0x714343717341
private theorem box27686_4_gram169_checked : box27686_4_gram169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram167_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram169_run (by decide +kernel)

def box27686_4_gram167 : Tree 12 := .split 3 0x439191749731 1 7 (-86612758542121) box27686_4_gram168 box27686_4_gram169
private theorem box27686_4_gram167_checked : box27686_4_gram167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram165_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram167_run box27686_4_gram167_left_eq box27686_4_gram167_right_eq box27686_4_gram168_checked box27686_4_gram169_checked

def box27686_4_gram165 : Tree 12 := .split 1 0xa471 3 7 (-61565551112582) box27686_4_gram166 box27686_4_gram167
private theorem box27686_4_gram165_checked : box27686_4_gram165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram164_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram165_run box27686_4_gram165_left_eq box27686_4_gram165_right_eq box27686_4_gram166_checked box27686_4_gram167_checked

private def box27686_4_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram164_right.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_4_gram170_run0 : Option (Grid 12) := box27686_4_gram170_run0Rows.map Grid.ofRows
private theorem box27686_4_gram170_run0_eq : (box27686_4_gram164_right.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_4_gram170_run0 := by decide +kernel

private theorem box27686_4_gram170_run : box27686_4_gram164_right.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_4_gram170_run0 :=
  box27686_4_gram170_run0_eq

private def box27686_4_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram170_run0 0 0 3 7 (-61565551112582) false).map Grid.toRows)
private def box27686_4_gram170_left : Option (Grid 12) := box27686_4_gram170_leftRows.map Grid.ofRows
private theorem box27686_4_gram170_left_eq : splitChild? row27686Orientation.signs box27686_4_gram170_run0 0 0 3 7 (-61565551112582) false = box27686_4_gram170_left := by decide +kernel

private def box27686_4_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram170_run0 0 0 3 7 (-61565551112582) true).map Grid.toRows)
private def box27686_4_gram170_right : Option (Grid 12) := box27686_4_gram170_rightRows.map Grid.ofRows
private theorem box27686_4_gram170_right_eq : splitChild? row27686Orientation.signs box27686_4_gram170_run0 0 0 3 7 (-61565551112582) true = box27686_4_gram170_right := by decide +kernel

private def box27686_4_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram170_left.bind (run row27686Orientation.signs 23 0x73207094907470329731321021737341327021304375703273417031327043a770327341327043a775a3a3717031))).map Grid.toRows)
private def box27686_4_gram171_run0 : Option (Grid 12) := box27686_4_gram171_run0Rows.map Grid.ofRows
private theorem box27686_4_gram171_run0_eq : (box27686_4_gram170_left.bind (run row27686Orientation.signs 23 0x73207094907470329731321021737341327021304375703273417031327043a770327341327043a775a3a3717031)) = box27686_4_gram171_run0 := by decide +kernel

private theorem box27686_4_gram171_run : box27686_4_gram170_left.bind (run row27686Orientation.signs 23 0x73207094907470329731321021737341327021304375703273417031327043a770327341327043a775a3a3717031) = box27686_4_gram171_run0 :=
  box27686_4_gram171_run0_eq

def box27686_4_gram171 : Tree 12 := .close 23 0x73207094907470329731321021737341327021304375703273417031327043a770327341327043a775a3a3717031
private theorem box27686_4_gram171_checked : box27686_4_gram171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram170_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram171_run (by decide +kernel)

private def box27686_4_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram170_right.bind (run row27686Orientation.signs 3 0x439191749731))).map Grid.toRows)
private def box27686_4_gram172_run0 : Option (Grid 12) := box27686_4_gram172_run0Rows.map Grid.ofRows
private theorem box27686_4_gram172_run0_eq : (box27686_4_gram170_right.bind (run row27686Orientation.signs 3 0x439191749731)) = box27686_4_gram172_run0 := by decide +kernel

private theorem box27686_4_gram172_run : box27686_4_gram170_right.bind (run row27686Orientation.signs 3 0x439191749731) = box27686_4_gram172_run0 :=
  box27686_4_gram172_run0_eq

private def box27686_4_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram172_run0 0 0 1 7 (-86612758542121) false).map Grid.toRows)
private def box27686_4_gram172_left : Option (Grid 12) := box27686_4_gram172_leftRows.map Grid.ofRows
private theorem box27686_4_gram172_left_eq : splitChild? row27686Orientation.signs box27686_4_gram172_run0 0 0 1 7 (-86612758542121) false = box27686_4_gram172_left := by decide +kernel

private def box27686_4_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram172_run0 0 0 1 7 (-86612758542121) true).map Grid.toRows)
private def box27686_4_gram172_right : Option (Grid 12) := box27686_4_gram172_rightRows.map Grid.ofRows
private theorem box27686_4_gram172_right_eq : splitChild? row27686Orientation.signs box27686_4_gram172_run0 0 0 1 7 (-86612758542121) true = box27686_4_gram172_right := by decide +kernel

private def box27686_4_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram172_left.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_4_gram173_run0 : Option (Grid 12) := box27686_4_gram173_run0Rows.map Grid.ofRows
private theorem box27686_4_gram173_run0_eq : (box27686_4_gram172_left.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_4_gram173_run0 := by decide +kernel

private theorem box27686_4_gram173_run : box27686_4_gram172_left.bind (run row27686Orientation.signs 2 0x71434371) = box27686_4_gram173_run0 :=
  box27686_4_gram173_run0_eq

def box27686_4_gram173 : Tree 12 := .close 2 0x71434371
private theorem box27686_4_gram173_checked : box27686_4_gram173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram172_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram173_run (by decide +kernel)

private def box27686_4_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram172_right.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_4_gram174_run0 : Option (Grid 12) := box27686_4_gram174_run0Rows.map Grid.ofRows
private theorem box27686_4_gram174_run0_eq : (box27686_4_gram172_right.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_4_gram174_run0 := by decide +kernel

private theorem box27686_4_gram174_run : box27686_4_gram172_right.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_4_gram174_run0 :=
  box27686_4_gram174_run0_eq

def box27686_4_gram174 : Tree 12 := .close 3 0x714343717341
private theorem box27686_4_gram174_checked : box27686_4_gram174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram172_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram174_run (by decide +kernel)

def box27686_4_gram172 : Tree 12 := .split 3 0x439191749731 1 7 (-86612758542121) box27686_4_gram173 box27686_4_gram174
private theorem box27686_4_gram172_checked : box27686_4_gram172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram170_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram172_run box27686_4_gram172_left_eq box27686_4_gram172_right_eq box27686_4_gram173_checked box27686_4_gram174_checked

def box27686_4_gram170 : Tree 12 := .split 3 0x75a154a1a471 3 7 (-61565551112582) box27686_4_gram171 box27686_4_gram172
private theorem box27686_4_gram170_checked : box27686_4_gram170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram164_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram170_run box27686_4_gram170_left_eq box27686_4_gram170_right_eq box27686_4_gram171_checked box27686_4_gram172_checked

def box27686_4_gram164 : Tree 12 := .split 0 0x0 1 10 (62993015669375) box27686_4_gram165 box27686_4_gram170
private theorem box27686_4_gram164_checked : box27686_4_gram164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram163_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram164_run box27686_4_gram164_left_eq box27686_4_gram164_right_eq box27686_4_gram165_checked box27686_4_gram170_checked

private def box27686_4_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram163_right.bind (run row27686Orientation.signs 19 0x7321213073203210217370313270213073207032703132707320703270317320703173207031))).map Grid.toRows)
private def box27686_4_gram175_run0 : Option (Grid 12) := box27686_4_gram175_run0Rows.map Grid.ofRows
private theorem box27686_4_gram175_run0_eq : (box27686_4_gram163_right.bind (run row27686Orientation.signs 19 0x7321213073203210217370313270213073207032703132707320703270317320703173207031)) = box27686_4_gram175_run0 := by decide +kernel

private theorem box27686_4_gram175_run : box27686_4_gram163_right.bind (run row27686Orientation.signs 19 0x7321213073203210217370313270213073207032703132707320703270317320703173207031) = box27686_4_gram175_run0 :=
  box27686_4_gram175_run0_eq

def box27686_4_gram175 : Tree 12 := .close 19 0x7321213073203210217370313270213073207032703132707320703270317320703173207031
private theorem box27686_4_gram175_checked : box27686_4_gram175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram163_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram175_run (by decide +kernel)

def box27686_4_gram163 : Tree 12 := .split 0 0x0 1 7 (-62993015669376) box27686_4_gram164 box27686_4_gram175
private theorem box27686_4_gram163_checked : box27686_4_gram163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram162_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram163_run box27686_4_gram163_left_eq box27686_4_gram163_right_eq box27686_4_gram164_checked box27686_4_gram175_checked

private def box27686_4_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram162_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
private def box27686_4_gram176_run0 : Option (Grid 12) := box27686_4_gram176_run0Rows.map Grid.ofRows
private theorem box27686_4_gram176_run0_eq : (box27686_4_gram162_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_4_gram176_run0 := by decide +kernel

private theorem box27686_4_gram176_run : box27686_4_gram162_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_4_gram176_run0 :=
  box27686_4_gram176_run0_eq

private def box27686_4_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram176_run0 0 0 1 7 (-62993015669376) false).map Grid.toRows)
private def box27686_4_gram176_left : Option (Grid 12) := box27686_4_gram176_leftRows.map Grid.ofRows
private theorem box27686_4_gram176_left_eq : splitChild? row27686Orientation.signs box27686_4_gram176_run0 0 0 1 7 (-62993015669376) false = box27686_4_gram176_left := by decide +kernel

private def box27686_4_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram176_run0 0 0 1 7 (-62993015669376) true).map Grid.toRows)
private def box27686_4_gram176_right : Option (Grid 12) := box27686_4_gram176_rightRows.map Grid.ofRows
private theorem box27686_4_gram176_right_eq : splitChild? row27686Orientation.signs box27686_4_gram176_run0 0 0 1 7 (-62993015669376) true = box27686_4_gram176_right := by decide +kernel

private theorem box27686_4_gram177_run : box27686_4_gram176_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram176_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram176_left

private def box27686_4_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram176_left 0 0 1 10 (62993015669375) false).map Grid.toRows)
private def box27686_4_gram177_left : Option (Grid 12) := box27686_4_gram177_leftRows.map Grid.ofRows
private theorem box27686_4_gram177_left_eq : splitChild? row27686Orientation.signs box27686_4_gram176_left 0 0 1 10 (62993015669375) false = box27686_4_gram177_left := by decide +kernel

private def box27686_4_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram176_left 0 0 1 10 (62993015669375) true).map Grid.toRows)
private def box27686_4_gram177_right : Option (Grid 12) := box27686_4_gram177_rightRows.map Grid.ofRows
private theorem box27686_4_gram177_right_eq : splitChild? row27686Orientation.signs box27686_4_gram176_left 0 0 1 10 (62993015669375) true = box27686_4_gram177_right := by decide +kernel

private theorem box27686_4_gram178_run : box27686_4_gram177_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram177_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram177_left

private def box27686_4_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram177_left 0 0 3 7 (-13151546745596) false).map Grid.toRows)
private def box27686_4_gram178_left : Option (Grid 12) := box27686_4_gram178_leftRows.map Grid.ofRows
private theorem box27686_4_gram178_left_eq : splitChild? row27686Orientation.signs box27686_4_gram177_left 0 0 3 7 (-13151546745596) false = box27686_4_gram178_left := by decide +kernel

private def box27686_4_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram177_left 0 0 3 7 (-13151546745596) true).map Grid.toRows)
private def box27686_4_gram178_right : Option (Grid 12) := box27686_4_gram178_rightRows.map Grid.ofRows
private theorem box27686_4_gram178_right_eq : splitChild? row27686Orientation.signs box27686_4_gram177_left 0 0 3 7 (-13151546745596) true = box27686_4_gram178_right := by decide +kernel

private def box27686_4_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram178_left.bind (run row27686Orientation.signs 4 0x7032327070327031))).map Grid.toRows)
private def box27686_4_gram179_run0 : Option (Grid 12) := box27686_4_gram179_run0Rows.map Grid.ofRows
private theorem box27686_4_gram179_run0_eq : (box27686_4_gram178_left.bind (run row27686Orientation.signs 4 0x7032327070327031)) = box27686_4_gram179_run0 := by decide +kernel

private theorem box27686_4_gram179_run : box27686_4_gram178_left.bind (run row27686Orientation.signs 4 0x7032327070327031) = box27686_4_gram179_run0 :=
  box27686_4_gram179_run0_eq

private def box27686_4_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram179_run0 0 0 1 7 (-86612758542121) false).map Grid.toRows)
private def box27686_4_gram179_left : Option (Grid 12) := box27686_4_gram179_leftRows.map Grid.ofRows
private theorem box27686_4_gram179_left_eq : splitChild? row27686Orientation.signs box27686_4_gram179_run0 0 0 1 7 (-86612758542121) false = box27686_4_gram179_left := by decide +kernel

private def box27686_4_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram179_run0 0 0 1 7 (-86612758542121) true).map Grid.toRows)
private def box27686_4_gram179_right : Option (Grid 12) := box27686_4_gram179_rightRows.map Grid.ofRows
private theorem box27686_4_gram179_right_eq : splitChild? row27686Orientation.signs box27686_4_gram179_run0 0 0 1 7 (-86612758542121) true = box27686_4_gram179_right := by decide +kernel

private def box27686_4_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram179_left.bind (run row27686Orientation.signs 8 0x91739741917487a38471a37197317031))).map Grid.toRows)
private def box27686_4_gram180_run0 : Option (Grid 12) := box27686_4_gram180_run0Rows.map Grid.ofRows
private theorem box27686_4_gram180_run0_eq : (box27686_4_gram179_left.bind (run row27686Orientation.signs 8 0x91739741917487a38471a37197317031)) = box27686_4_gram180_run0 := by decide +kernel

private theorem box27686_4_gram180_run : box27686_4_gram179_left.bind (run row27686Orientation.signs 8 0x91739741917487a38471a37197317031) = box27686_4_gram180_run0 :=
  box27686_4_gram180_run0_eq

private def box27686_4_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram180_run0 0 0 1 10 (39373272796630) false).map Grid.toRows)
private def box27686_4_gram180_left : Option (Grid 12) := box27686_4_gram180_leftRows.map Grid.ofRows
private theorem box27686_4_gram180_left_eq : splitChild? row27686Orientation.signs box27686_4_gram180_run0 0 0 1 10 (39373272796630) false = box27686_4_gram180_left := by decide +kernel

private def box27686_4_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram180_run0 0 0 1 10 (39373272796630) true).map Grid.toRows)
private def box27686_4_gram180_right : Option (Grid 12) := box27686_4_gram180_rightRows.map Grid.ofRows
private theorem box27686_4_gram180_right_eq : splitChild? row27686Orientation.signs box27686_4_gram180_run0 0 0 1 10 (39373272796630) true = box27686_4_gram180_right := by decide +kernel

private def box27686_4_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram180_left.bind (run row27686Orientation.signs 11 0x849384a143719840981084a743a7807387a1a471a371))).map Grid.toRows)
private def box27686_4_gram181_run0 : Option (Grid 12) := box27686_4_gram181_run0Rows.map Grid.ofRows
private theorem box27686_4_gram181_run0_eq : (box27686_4_gram180_left.bind (run row27686Orientation.signs 11 0x849384a143719840981084a743a7807387a1a471a371)) = box27686_4_gram181_run0 := by decide +kernel

private theorem box27686_4_gram181_run : box27686_4_gram180_left.bind (run row27686Orientation.signs 11 0x849384a143719840981084a743a7807387a1a471a371) = box27686_4_gram181_run0 :=
  box27686_4_gram181_run0_eq

def box27686_4_gram181 : Tree 12 := .close 11 0x849384a143719840981084a743a7807387a1a471a371
private theorem box27686_4_gram181_checked : box27686_4_gram181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram180_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram181_run (by decide +kernel)

private def box27686_4_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram180_right.bind (run row27686Orientation.signs 15 0x8493847143719840981084a7437591738173807387a175a154a1a4719741))).map Grid.toRows)
private def box27686_4_gram182_run0 : Option (Grid 12) := box27686_4_gram182_run0Rows.map Grid.ofRows
private theorem box27686_4_gram182_run0_eq : (box27686_4_gram180_right.bind (run row27686Orientation.signs 15 0x8493847143719840981084a7437591738173807387a175a154a1a4719741)) = box27686_4_gram182_run0 := by decide +kernel

private theorem box27686_4_gram182_run : box27686_4_gram180_right.bind (run row27686Orientation.signs 15 0x8493847143719840981084a7437591738173807387a175a154a1a4719741) = box27686_4_gram182_run0 :=
  box27686_4_gram182_run0_eq

def box27686_4_gram182 : Tree 12 := .close 15 0x8493847143719840981084a7437591738173807387a175a154a1a4719741
private theorem box27686_4_gram182_checked : box27686_4_gram182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram180_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram182_run (by decide +kernel)

def box27686_4_gram180 : Tree 12 := .split 8 0x91739741917487a38471a37197317031 1 10 (39373272796630) box27686_4_gram181 box27686_4_gram182
private theorem box27686_4_gram180_checked : box27686_4_gram180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram179_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram180_run box27686_4_gram180_left_eq box27686_4_gram180_right_eq box27686_4_gram181_checked box27686_4_gram182_checked

private def box27686_4_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram179_right.bind (run row27686Orientation.signs 23 0x9843439184717184917484939783817387a14381847197419840981084a791748173807387a1a471847197317031))).map Grid.toRows)
private def box27686_4_gram183_run0 : Option (Grid 12) := box27686_4_gram183_run0Rows.map Grid.ofRows
private theorem box27686_4_gram183_run0_eq : (box27686_4_gram179_right.bind (run row27686Orientation.signs 23 0x9843439184717184917484939783817387a14381847197419840981084a791748173807387a1a471847197317031)) = box27686_4_gram183_run0 := by decide +kernel

private theorem box27686_4_gram183_run : box27686_4_gram179_right.bind (run row27686Orientation.signs 23 0x9843439184717184917484939783817387a14381847197419840981084a791748173807387a1a471847197317031) = box27686_4_gram183_run0 :=
  box27686_4_gram183_run0_eq

def box27686_4_gram183 : Tree 12 := .close 23 0x9843439184717184917484939783817387a14381847197419840981084a791748173807387a1a471847197317031
private theorem box27686_4_gram183_checked : box27686_4_gram183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram179_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram183_run (by decide +kernel)

def box27686_4_gram179 : Tree 12 := .split 4 0x7032327070327031 1 7 (-86612758542121) box27686_4_gram180 box27686_4_gram183
private theorem box27686_4_gram179_checked : box27686_4_gram179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram178_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram179_run box27686_4_gram179_left_eq box27686_4_gram179_right_eq box27686_4_gram180_checked box27686_4_gram183_checked

private theorem box27686_4_gram184_run : box27686_4_gram178_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram178_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram178_right

private def box27686_4_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram178_right 0 0 1 7 (-86612758542121) false).map Grid.toRows)
private def box27686_4_gram184_left : Option (Grid 12) := box27686_4_gram184_leftRows.map Grid.ofRows
private theorem box27686_4_gram184_left_eq : splitChild? row27686Orientation.signs box27686_4_gram178_right 0 0 1 7 (-86612758542121) false = box27686_4_gram184_left := by decide +kernel

private def box27686_4_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram178_right 0 0 1 7 (-86612758542121) true).map Grid.toRows)
private def box27686_4_gram184_right : Option (Grid 12) := box27686_4_gram184_rightRows.map Grid.ofRows
private theorem box27686_4_gram184_right_eq : splitChild? row27686Orientation.signs box27686_4_gram178_right 0 0 1 7 (-86612758542121) true = box27686_4_gram184_right := by decide +kernel

private def box27686_4_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram184_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_4_gram185_run0 : Option (Grid 12) := box27686_4_gram185_run0Rows.map Grid.ofRows
private theorem box27686_4_gram185_run0_eq : (box27686_4_gram184_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_4_gram185_run0 := by decide +kernel

private theorem box27686_4_gram185_run : box27686_4_gram184_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_4_gram185_run0 :=
  box27686_4_gram185_run0_eq

private def box27686_4_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram185_run0 0 0 1 10 (39373272796630) false).map Grid.toRows)
private def box27686_4_gram185_left : Option (Grid 12) := box27686_4_gram185_leftRows.map Grid.ofRows
private theorem box27686_4_gram185_left_eq : splitChild? row27686Orientation.signs box27686_4_gram185_run0 0 0 1 10 (39373272796630) false = box27686_4_gram185_left := by decide +kernel

private def box27686_4_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram185_run0 0 0 1 10 (39373272796630) true).map Grid.toRows)
private def box27686_4_gram185_right : Option (Grid 12) := box27686_4_gram185_rightRows.map Grid.ofRows
private theorem box27686_4_gram185_right_eq : splitChild? row27686Orientation.signs box27686_4_gram185_run0 0 0 1 10 (39373272796630) true = box27686_4_gram185_right := by decide +kernel

private def box27686_4_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram185_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471))).map Grid.toRows)
private def box27686_4_gram186_run0 : Option (Grid 12) := box27686_4_gram186_run0Rows.map Grid.ofRows
private theorem box27686_4_gram186_run0_eq : (box27686_4_gram185_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471)) = box27686_4_gram186_run0 := by decide +kernel

private theorem box27686_4_gram186_run : box27686_4_gram185_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471) = box27686_4_gram186_run0 :=
  box27686_4_gram186_run0_eq

def box27686_4_gram186 : Tree 12 := .close 8 0x874184909840983084a7807387a1a471
private theorem box27686_4_gram186_checked : box27686_4_gram186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram185_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram186_run (by decide +kernel)

private def box27686_4_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram185_right.bind (run row27686Orientation.signs 14 0x87418490984084938473807387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_4_gram187_run0 : Option (Grid 12) := box27686_4_gram187_run0Rows.map Grid.ofRows
private theorem box27686_4_gram187_run0_eq : (box27686_4_gram185_right.bind (run row27686Orientation.signs 14 0x87418490984084938473807387a14371437587a375a154a1a471a371)) = box27686_4_gram187_run0 := by decide +kernel

private theorem box27686_4_gram187_run : box27686_4_gram185_right.bind (run row27686Orientation.signs 14 0x87418490984084938473807387a14371437587a375a154a1a471a371) = box27686_4_gram187_run0 :=
  box27686_4_gram187_run0_eq

def box27686_4_gram187 : Tree 12 := .close 14 0x87418490984084938473807387a14371437587a375a154a1a471a371
private theorem box27686_4_gram187_checked : box27686_4_gram187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram185_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram187_run (by decide +kernel)

def box27686_4_gram185 : Tree 12 := .split 2 0x84717031 1 10 (39373272796630) box27686_4_gram186 box27686_4_gram187
private theorem box27686_4_gram185_checked : box27686_4_gram185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram184_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram185_run box27686_4_gram185_left_eq box27686_4_gram185_right_eq box27686_4_gram186_checked box27686_4_gram187_checked

private def box27686_4_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram184_right.bind (run row27686Orientation.signs 14 0x981091749783807387a19840983084a78173807387a1a47184717031))).map Grid.toRows)
private def box27686_4_gram188_run0 : Option (Grid 12) := box27686_4_gram188_run0Rows.map Grid.ofRows
private theorem box27686_4_gram188_run0_eq : (box27686_4_gram184_right.bind (run row27686Orientation.signs 14 0x981091749783807387a19840983084a78173807387a1a47184717031)) = box27686_4_gram188_run0 := by decide +kernel

private theorem box27686_4_gram188_run : box27686_4_gram184_right.bind (run row27686Orientation.signs 14 0x981091749783807387a19840983084a78173807387a1a47184717031) = box27686_4_gram188_run0 :=
  box27686_4_gram188_run0_eq

def box27686_4_gram188 : Tree 12 := .close 14 0x981091749783807387a19840983084a78173807387a1a47184717031
private theorem box27686_4_gram188_checked : box27686_4_gram188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram184_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram188_run (by decide +kernel)

def box27686_4_gram184 : Tree 12 := .split 0 0x0 1 7 (-86612758542121) box27686_4_gram185 box27686_4_gram188
private theorem box27686_4_gram184_checked : box27686_4_gram184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram178_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram184_run box27686_4_gram184_left_eq box27686_4_gram184_right_eq box27686_4_gram185_checked box27686_4_gram188_checked

def box27686_4_gram178 : Tree 12 := .split 0 0x0 3 7 (-13151546745596) box27686_4_gram179 box27686_4_gram184
private theorem box27686_4_gram178_checked : box27686_4_gram178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram177_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram178_run box27686_4_gram178_left_eq box27686_4_gram178_right_eq box27686_4_gram179_checked box27686_4_gram184_checked

private def box27686_4_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram177_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_4_gram189_run0 : Option (Grid 12) := box27686_4_gram189_run0Rows.map Grid.ofRows
private theorem box27686_4_gram189_run0_eq : (box27686_4_gram177_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_4_gram189_run0 := by decide +kernel

private theorem box27686_4_gram189_run : box27686_4_gram177_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_4_gram189_run0 :=
  box27686_4_gram189_run0_eq

private def box27686_4_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram189_run0 0 0 3 7 (-13151546745596) false).map Grid.toRows)
private def box27686_4_gram189_left : Option (Grid 12) := box27686_4_gram189_leftRows.map Grid.ofRows
private theorem box27686_4_gram189_left_eq : splitChild? row27686Orientation.signs box27686_4_gram189_run0 0 0 3 7 (-13151546745596) false = box27686_4_gram189_left := by decide +kernel

private def box27686_4_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram189_run0 0 0 3 7 (-13151546745596) true).map Grid.toRows)
private def box27686_4_gram189_right : Option (Grid 12) := box27686_4_gram189_rightRows.map Grid.ofRows
private theorem box27686_4_gram189_right_eq : splitChild? row27686Orientation.signs box27686_4_gram189_run0 0 0 3 7 (-13151546745596) true = box27686_4_gram189_right := by decide +kernel

private def box27686_4_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram189_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_4_gram190_run0 : Option (Grid 12) := box27686_4_gram190_run0Rows.map Grid.ofRows
private theorem box27686_4_gram190_run0_eq : (box27686_4_gram189_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_4_gram190_run0 := by decide +kernel

private theorem box27686_4_gram190_run : box27686_4_gram189_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_4_gram190_run0 :=
  box27686_4_gram190_run0_eq

private def box27686_4_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram190_run0 0 0 1 7 (-86612758542121) false).map Grid.toRows)
private def box27686_4_gram190_left : Option (Grid 12) := box27686_4_gram190_leftRows.map Grid.ofRows
private theorem box27686_4_gram190_left_eq : splitChild? row27686Orientation.signs box27686_4_gram190_run0 0 0 1 7 (-86612758542121) false = box27686_4_gram190_left := by decide +kernel

private def box27686_4_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram190_run0 0 0 1 7 (-86612758542121) true).map Grid.toRows)
private def box27686_4_gram190_right : Option (Grid 12) := box27686_4_gram190_rightRows.map Grid.ofRows
private theorem box27686_4_gram190_right_eq : splitChild? row27686Orientation.signs box27686_4_gram190_run0 0 0 1 7 (-86612758542121) true = box27686_4_gram190_right := by decide +kernel

private def box27686_4_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram190_left.bind (run row27686Orientation.signs 15 0xa98398319143a3714371a94173414375917487a375a1a4715471a3719731))).map Grid.toRows)
private def box27686_4_gram191_run0 : Option (Grid 12) := box27686_4_gram191_run0Rows.map Grid.ofRows
private theorem box27686_4_gram191_run0_eq : (box27686_4_gram190_left.bind (run row27686Orientation.signs 15 0xa98398319143a3714371a94173414375917487a375a1a4715471a3719731)) = box27686_4_gram191_run0 := by decide +kernel

private theorem box27686_4_gram191_run : box27686_4_gram190_left.bind (run row27686Orientation.signs 15 0xa98398319143a3714371a94173414375917487a375a1a4715471a3719731) = box27686_4_gram191_run0 :=
  box27686_4_gram191_run0_eq

private def box27686_4_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram191_run0 0 0 1 10 (86612758542120) false).map Grid.toRows)
private def box27686_4_gram191_left : Option (Grid 12) := box27686_4_gram191_leftRows.map Grid.ofRows
private theorem box27686_4_gram191_left_eq : splitChild? row27686Orientation.signs box27686_4_gram191_run0 0 0 1 10 (86612758542120) false = box27686_4_gram191_left := by decide +kernel

private def box27686_4_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram191_run0 0 0 1 10 (86612758542120) true).map Grid.toRows)
private def box27686_4_gram191_right : Option (Grid 12) := box27686_4_gram191_rightRows.map Grid.ofRows
private theorem box27686_4_gram191_right_eq : splitChild? row27686Orientation.signs box27686_4_gram191_run0 0 0 1 10 (86612758542120) true = box27686_4_gram191_right := by decide +kernel

private def box27686_4_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram191_left.bind (run row27686Orientation.signs 4 0x8174849398a187a1))).map Grid.toRows)
private def box27686_4_gram192_run0 : Option (Grid 12) := box27686_4_gram192_run0Rows.map Grid.ofRows
private theorem box27686_4_gram192_run0_eq : (box27686_4_gram191_left.bind (run row27686Orientation.signs 4 0x8174849398a187a1)) = box27686_4_gram192_run0 := by decide +kernel

private theorem box27686_4_gram192_run : box27686_4_gram191_left.bind (run row27686Orientation.signs 4 0x8174849398a187a1) = box27686_4_gram192_run0 :=
  box27686_4_gram192_run0_eq

def box27686_4_gram192 : Tree 12 := .close 4 0x8174849398a187a1
private theorem box27686_4_gram192_checked : box27686_4_gram192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram191_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram192_run (by decide +kernel)

private def box27686_4_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram191_right.bind (run row27686Orientation.signs 13 0x8174849398a1a9409174a9839783a083817387a1a371a341a041))).map Grid.toRows)
private def box27686_4_gram193_run0 : Option (Grid 12) := box27686_4_gram193_run0Rows.map Grid.ofRows
private theorem box27686_4_gram193_run0_eq : (box27686_4_gram191_right.bind (run row27686Orientation.signs 13 0x8174849398a1a9409174a9839783a083817387a1a371a341a041)) = box27686_4_gram193_run0 := by decide +kernel

private theorem box27686_4_gram193_run : box27686_4_gram191_right.bind (run row27686Orientation.signs 13 0x8174849398a1a9409174a9839783a083817387a1a371a341a041) = box27686_4_gram193_run0 :=
  box27686_4_gram193_run0_eq

def box27686_4_gram193 : Tree 12 := .close 13 0x8174849398a1a9409174a9839783a083817387a1a371a341a041
private theorem box27686_4_gram193_checked : box27686_4_gram193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram191_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram193_run (by decide +kernel)

def box27686_4_gram191 : Tree 12 := .split 15 0xa98398319143a3714371a94173414375917487a375a1a4715471a3719731 1 10 (86612758542120) box27686_4_gram192 box27686_4_gram193
private theorem box27686_4_gram191_checked : box27686_4_gram191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram190_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram191_run box27686_4_gram191_left_eq box27686_4_gram191_right_eq box27686_4_gram192_checked box27686_4_gram193_checked

private def box27686_4_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram190_right.bind (run row27686Orientation.signs 32 0x8731732121702130321071a881a7a187709471848174879384939783217387a14371974021303210a18770947184978390839873817321738073703287a1809184719741874132109174849397838173217387a18741984091402130321084938173217387a1987184719741403121303210847381732173914387a143712130321043a787a32173a471a3719731))).map Grid.toRows)
private def box27686_4_gram194_run0 : Option (Grid 12) := box27686_4_gram194_run0Rows.map Grid.ofRows
private theorem box27686_4_gram194_run0_eq : (box27686_4_gram190_right.bind (run row27686Orientation.signs 32 0x8731732121702130321071a881a7a187709471848174879384939783217387a14371974021303210a18770947184978390839873817321738073703287a1809184719741874132109174849397838173217387a18741984091402130321084938173217387a1987184719741403121303210847381732173914387a143712130321043a787a32173a471a3719731)) = box27686_4_gram194_run0 := by decide +kernel

private def box27686_4_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram194_run0.bind (run row27686Orientation.signs 32 0x8731732121702130321071a881a7a187709471848174879384939783217387a14371974021303210a18770947184978390839873817321738073703287a180918471974187413210917484939783))).map Grid.toRows)
private def box27686_4_gram194_run32 : Option (Grid 12) := box27686_4_gram194_run32Rows.map Grid.ofRows
private theorem box27686_4_gram194_run32_eq : (box27686_4_gram194_run0.bind (run row27686Orientation.signs 32 0x8731732121702130321071a881a7a187709471848174879384939783217387a14371974021303210a18770947184978390839873817321738073703287a180918471974187413210917484939783)) = box27686_4_gram194_run32 := by decide +kernel

private def box27686_4_gram194_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram194_run32.bind (run row27686Orientation.signs 7 0x8731732121702130321071a881a7))).map Grid.toRows)
private def box27686_4_gram194_run64 : Option (Grid 12) := box27686_4_gram194_run64Rows.map Grid.ofRows
private theorem box27686_4_gram194_run64_eq : (box27686_4_gram194_run32.bind (run row27686Orientation.signs 7 0x8731732121702130321071a881a7)) = box27686_4_gram194_run64 := by decide +kernel

private theorem box27686_4_gram194_run : box27686_4_gram190_right.bind (run row27686Orientation.signs 71 0x8731732121702130321071a881a7a187709471848174879384939783217387a14371974021303210a18770947184978390839873817321738073703287a1809184719741874132109174849397838173217387a18741984091402130321084938173217387a1987184719741403121303210847381732173914387a143712130321043a787a32173a471a3719731) = box27686_4_gram194_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x8731732121702130321071a881a7a187709471848174879384939783217387a14371974021303210a18770947184978390839873817321738073703287a1809184719741874132109174849397838173217387a18741984091402130321084938173217387a1987184719741403121303210847381732173914387a143712130321043a787a32173a471a3719731 box27686_4_gram194_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x8731732121702130321071a881a7a187709471848174879384939783217387a14371974021303210a18770947184978390839873817321738073703287a180918471974187413210917484939783 box27686_4_gram194_run32_eq (box27686_4_gram194_run64_eq))

def box27686_4_gram194 : Tree 12 := .close 71 0x8731732121702130321071a881a7a187709471848174879384939783217387a14371974021303210a18770947184978390839873817321738073703287a1809184719741874132109174849397838173217387a18741984091402130321084938173217387a1987184719741403121303210847381732173914387a143712130321043a787a32173a471a3719731
private theorem box27686_4_gram194_checked : box27686_4_gram194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram190_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram194_run (by decide +kernel)

def box27686_4_gram190 : Tree 12 := .split 2 0x32707031 1 7 (-86612758542121) box27686_4_gram191 box27686_4_gram194
private theorem box27686_4_gram190_checked : box27686_4_gram190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram189_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram190_run box27686_4_gram190_left_eq box27686_4_gram190_right_eq box27686_4_gram191_checked box27686_4_gram194_checked

private theorem box27686_4_gram195_run : box27686_4_gram189_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram189_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram189_right

private def box27686_4_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram189_right 0 0 1 7 (-86612758542121) false).map Grid.toRows)
private def box27686_4_gram195_left : Option (Grid 12) := box27686_4_gram195_leftRows.map Grid.ofRows
private theorem box27686_4_gram195_left_eq : splitChild? row27686Orientation.signs box27686_4_gram189_right 0 0 1 7 (-86612758542121) false = box27686_4_gram195_left := by decide +kernel

private def box27686_4_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram189_right 0 0 1 7 (-86612758542121) true).map Grid.toRows)
private def box27686_4_gram195_right : Option (Grid 12) := box27686_4_gram195_rightRows.map Grid.ofRows
private theorem box27686_4_gram195_right_eq : splitChild? row27686Orientation.signs box27686_4_gram189_right 0 0 1 7 (-86612758542121) true = box27686_4_gram195_right := by decide +kernel

private def box27686_4_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram195_left.bind (run row27686Orientation.signs 7 0x849391434371437575a154717031))).map Grid.toRows)
private def box27686_4_gram196_run0 : Option (Grid 12) := box27686_4_gram196_run0Rows.map Grid.ofRows
private theorem box27686_4_gram196_run0_eq : (box27686_4_gram195_left.bind (run row27686Orientation.signs 7 0x849391434371437575a154717031)) = box27686_4_gram196_run0 := by decide +kernel

private theorem box27686_4_gram196_run : box27686_4_gram195_left.bind (run row27686Orientation.signs 7 0x849391434371437575a154717031) = box27686_4_gram196_run0 :=
  box27686_4_gram196_run0_eq

private def box27686_4_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram196_run0 0 0 1 10 (86612758542120) false).map Grid.toRows)
private def box27686_4_gram196_left : Option (Grid 12) := box27686_4_gram196_leftRows.map Grid.ofRows
private theorem box27686_4_gram196_left_eq : splitChild? row27686Orientation.signs box27686_4_gram196_run0 0 0 1 10 (86612758542120) false = box27686_4_gram196_left := by decide +kernel

private def box27686_4_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram196_run0 0 0 1 10 (86612758542120) true).map Grid.toRows)
private def box27686_4_gram196_right : Option (Grid 12) := box27686_4_gram196_rightRows.map Grid.ofRows
private theorem box27686_4_gram196_right_eq : splitChild? row27686Orientation.signs box27686_4_gram196_run0 0 0 1 10 (86612758542120) true = box27686_4_gram196_right := by decide +kernel

private def box27686_4_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram196_left.bind (run row27686Orientation.signs 10 0x87418490984084a78173807387a187a3a471a371))).map Grid.toRows)
private def box27686_4_gram197_run0 : Option (Grid 12) := box27686_4_gram197_run0Rows.map Grid.ofRows
private theorem box27686_4_gram197_run0_eq : (box27686_4_gram196_left.bind (run row27686Orientation.signs 10 0x87418490984084a78173807387a187a3a471a371)) = box27686_4_gram197_run0 := by decide +kernel

private theorem box27686_4_gram197_run : box27686_4_gram196_left.bind (run row27686Orientation.signs 10 0x87418490984084a78173807387a187a3a471a371) = box27686_4_gram197_run0 :=
  box27686_4_gram197_run0_eq

def box27686_4_gram197 : Tree 12 := .close 10 0x87418490984084a78173807387a187a3a471a371
private theorem box27686_4_gram197_checked : box27686_4_gram197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram196_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram197_run (by decide +kernel)

private def box27686_4_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram196_right.bind (run row27686Orientation.signs 9 0x8174849387a198108173807387a187a3a371))).map Grid.toRows)
private def box27686_4_gram198_run0 : Option (Grid 12) := box27686_4_gram198_run0Rows.map Grid.ofRows
private theorem box27686_4_gram198_run0_eq : (box27686_4_gram196_right.bind (run row27686Orientation.signs 9 0x8174849387a198108173807387a187a3a371)) = box27686_4_gram198_run0 := by decide +kernel

private theorem box27686_4_gram198_run : box27686_4_gram196_right.bind (run row27686Orientation.signs 9 0x8174849387a198108173807387a187a3a371) = box27686_4_gram198_run0 :=
  box27686_4_gram198_run0_eq

def box27686_4_gram198 : Tree 12 := .close 9 0x8174849387a198108173807387a187a3a371
private theorem box27686_4_gram198_checked : box27686_4_gram198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram196_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram198_run (by decide +kernel)

def box27686_4_gram196 : Tree 12 := .split 7 0x849391434371437575a154717031 1 10 (86612758542120) box27686_4_gram197 box27686_4_gram198
private theorem box27686_4_gram196_checked : box27686_4_gram196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram195_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram196_run box27686_4_gram196_left_eq box27686_4_gram196_right_eq box27686_4_gram197_checked box27686_4_gram198_checked

private def box27686_4_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram195_right.bind (run row27686Orientation.signs 12 0x2173213032102173321021732130327087a38471a3717031))).map Grid.toRows)
private def box27686_4_gram199_run0 : Option (Grid 12) := box27686_4_gram199_run0Rows.map Grid.ofRows
private theorem box27686_4_gram199_run0_eq : (box27686_4_gram195_right.bind (run row27686Orientation.signs 12 0x2173213032102173321021732130327087a38471a3717031)) = box27686_4_gram199_run0 := by decide +kernel

private theorem box27686_4_gram199_run : box27686_4_gram195_right.bind (run row27686Orientation.signs 12 0x2173213032102173321021732130327087a38471a3717031) = box27686_4_gram199_run0 :=
  box27686_4_gram199_run0_eq

private def box27686_4_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram199_run0 0 0 1 10 (86612758542120) false).map Grid.toRows)
private def box27686_4_gram199_left : Option (Grid 12) := box27686_4_gram199_leftRows.map Grid.ofRows
private theorem box27686_4_gram199_left_eq : splitChild? row27686Orientation.signs box27686_4_gram199_run0 0 0 1 10 (86612758542120) false = box27686_4_gram199_left := by decide +kernel

private def box27686_4_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram199_run0 0 0 1 10 (86612758542120) true).map Grid.toRows)
private def box27686_4_gram199_right : Option (Grid 12) := box27686_4_gram199_rightRows.map Grid.ofRows
private theorem box27686_4_gram199_right_eq : splitChild? row27686Orientation.signs box27686_4_gram199_run0 0 0 1 10 (86612758542120) true = box27686_4_gram199_right := by decide +kernel

private def box27686_4_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram199_left.bind (run row27686Orientation.signs 17 0x9831917481748493978387a143719840983084a743758173807387a175a154a1a471))).map Grid.toRows)
private def box27686_4_gram200_run0 : Option (Grid 12) := box27686_4_gram200_run0Rows.map Grid.ofRows
private theorem box27686_4_gram200_run0_eq : (box27686_4_gram199_left.bind (run row27686Orientation.signs 17 0x9831917481748493978387a143719840983084a743758173807387a175a154a1a471)) = box27686_4_gram200_run0 := by decide +kernel

private theorem box27686_4_gram200_run : box27686_4_gram199_left.bind (run row27686Orientation.signs 17 0x9831917481748493978387a143719840983084a743758173807387a175a154a1a471) = box27686_4_gram200_run0 :=
  box27686_4_gram200_run0_eq

def box27686_4_gram200 : Tree 12 := .close 17 0x9831917481748493978387a143719840983084a743758173807387a175a154a1a471
private theorem box27686_4_gram200_checked : box27686_4_gram200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram199_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram200_run (by decide +kernel)

private def box27686_4_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram199_right.bind (run row27686Orientation.signs 32 0xa981a961a651a6906190a980961061a960a996b8a098a087a685a9749174817484939783908398738573917380736152605287a175a150a14391a0918091a981a4818571a4715371874197319031862191407184917484939783827352738173615287a18471974187414031849098402130321091748493a98397835273817321738073507398539543703287a185a184715371437195412130321084a5437585738173217387a175a154a1a47121303210))).map Grid.toRows)
private def box27686_4_gram201_run0 : Option (Grid 12) := box27686_4_gram201_run0Rows.map Grid.ofRows
private theorem box27686_4_gram201_run0_eq : (box27686_4_gram199_right.bind (run row27686Orientation.signs 32 0xa981a961a651a6906190a980961061a960a996b8a098a087a685a9749174817484939783908398738573917380736152605287a175a150a14391a0918091a981a4818571a4715371874197319031862191407184917484939783827352738173615287a18471974187414031849098402130321091748493a98397835273817321738073507398539543703287a185a184715371437195412130321084a5437585738173217387a175a154a1a47121303210)) = box27686_4_gram201_run0 := by decide +kernel

private def box27686_4_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram201_run0.bind (run row27686Orientation.signs 32 0xa981a961a651a6906190a980961061a960a996b8a098a087a685a9749174817484939783908398738573917380736152605287a175a150a14391a0918091a981a4818571a4715371874197319031862191407184917484939783827352738173615287a18471974187414031849098402130))).map Grid.toRows)
private def box27686_4_gram201_run32 : Option (Grid 12) := box27686_4_gram201_run32Rows.map Grid.ofRows
private theorem box27686_4_gram201_run32_eq : (box27686_4_gram201_run0.bind (run row27686Orientation.signs 32 0xa981a961a651a6906190a980961061a960a996b8a098a087a685a9749174817484939783908398738573917380736152605287a175a150a14391a0918091a981a4818571a4715371874197319031862191407184917484939783827352738173615287a18471974187414031849098402130)) = box27686_4_gram201_run32 := by decide +kernel

private def box27686_4_gram201_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram201_run32.bind (run row27686Orientation.signs 25 0xa981a961a651a6906190a980961061a960a996b8a098a087a685a97491748174849397839083987385739173807361526052))).map Grid.toRows)
private def box27686_4_gram201_run64 : Option (Grid 12) := box27686_4_gram201_run64Rows.map Grid.ofRows
private theorem box27686_4_gram201_run64_eq : (box27686_4_gram201_run32.bind (run row27686Orientation.signs 25 0xa981a961a651a6906190a980961061a960a996b8a098a087a685a97491748174849397839083987385739173807361526052)) = box27686_4_gram201_run64 := by decide +kernel

private theorem box27686_4_gram201_run : box27686_4_gram199_right.bind (run row27686Orientation.signs 89 0xa981a961a651a6906190a980961061a960a996b8a098a087a685a9749174817484939783908398738573917380736152605287a175a150a14391a0918091a981a4818571a4715371874197319031862191407184917484939783827352738173615287a18471974187414031849098402130321091748493a98397835273817321738073507398539543703287a185a184715371437195412130321084a5437585738173217387a175a154a1a47121303210) = box27686_4_gram201_run64 :=
  run_from_eq row27686Orientation.signs 32 57 0xa981a961a651a6906190a980961061a960a996b8a098a087a685a9749174817484939783908398738573917380736152605287a175a150a14391a0918091a981a4818571a4715371874197319031862191407184917484939783827352738173615287a18471974187414031849098402130321091748493a98397835273817321738073507398539543703287a185a184715371437195412130321084a5437585738173217387a175a154a1a47121303210 box27686_4_gram201_run0_eq (run_from_eq row27686Orientation.signs 32 25 0xa981a961a651a6906190a980961061a960a996b8a098a087a685a9749174817484939783908398738573917380736152605287a175a150a14391a0918091a981a4818571a4715371874197319031862191407184917484939783827352738173615287a18471974187414031849098402130 box27686_4_gram201_run32_eq (box27686_4_gram201_run64_eq))

def box27686_4_gram201 : Tree 12 := .close 89 0xa981a961a651a6906190a980961061a960a996b8a098a087a685a9749174817484939783908398738573917380736152605287a175a150a14391a0918091a981a4818571a4715371874197319031862191407184917484939783827352738173615287a18471974187414031849098402130321091748493a98397835273817321738073507398539543703287a185a184715371437195412130321084a5437585738173217387a175a154a1a47121303210
private theorem box27686_4_gram201_checked : box27686_4_gram201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram199_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram201_run (by decide +kernel)

def box27686_4_gram199 : Tree 12 := .split 12 0x2173213032102173321021732130327087a38471a3717031 1 10 (86612758542120) box27686_4_gram200 box27686_4_gram201
private theorem box27686_4_gram199_checked : box27686_4_gram199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram195_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram199_run box27686_4_gram199_left_eq box27686_4_gram199_right_eq box27686_4_gram200_checked box27686_4_gram201_checked

def box27686_4_gram195 : Tree 12 := .split 0 0x0 1 7 (-86612758542121) box27686_4_gram196 box27686_4_gram199
private theorem box27686_4_gram195_checked : box27686_4_gram195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram189_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram195_run box27686_4_gram195_left_eq box27686_4_gram195_right_eq box27686_4_gram196_checked box27686_4_gram199_checked

def box27686_4_gram189 : Tree 12 := .split 1 0x75a1 3 7 (-13151546745596) box27686_4_gram190 box27686_4_gram195
private theorem box27686_4_gram189_checked : box27686_4_gram189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram177_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram189_run box27686_4_gram189_left_eq box27686_4_gram189_right_eq box27686_4_gram190_checked box27686_4_gram195_checked

def box27686_4_gram177 : Tree 12 := .split 0 0x0 1 10 (62993015669375) box27686_4_gram178 box27686_4_gram189
private theorem box27686_4_gram177_checked : box27686_4_gram177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram176_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram177_run box27686_4_gram177_left_eq box27686_4_gram177_right_eq box27686_4_gram178_checked box27686_4_gram189_checked

private def box27686_4_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram176_right.bind (run row27686Orientation.signs 28 0x2130321021737132703273212130321021737321213032102173732121303210a273217373212130321021732130321021733270a3717031))).map Grid.toRows)
private def box27686_4_gram202_run0 : Option (Grid 12) := box27686_4_gram202_run0Rows.map Grid.ofRows
private theorem box27686_4_gram202_run0_eq : (box27686_4_gram176_right.bind (run row27686Orientation.signs 28 0x2130321021737132703273212130321021737321213032102173732121303210a273217373212130321021732130321021733270a3717031)) = box27686_4_gram202_run0 := by decide +kernel

private theorem box27686_4_gram202_run : box27686_4_gram176_right.bind (run row27686Orientation.signs 28 0x2130321021737132703273212130321021737321213032102173732121303210a273217373212130321021732130321021733270a3717031) = box27686_4_gram202_run0 :=
  box27686_4_gram202_run0_eq

private def box27686_4_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram202_run0 0 0 1 10 (62993015669375) false).map Grid.toRows)
private def box27686_4_gram202_left : Option (Grid 12) := box27686_4_gram202_leftRows.map Grid.ofRows
private theorem box27686_4_gram202_left_eq : splitChild? row27686Orientation.signs box27686_4_gram202_run0 0 0 1 10 (62993015669375) false = box27686_4_gram202_left := by decide +kernel

private def box27686_4_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram202_run0 0 0 1 10 (62993015669375) true).map Grid.toRows)
private def box27686_4_gram202_right : Option (Grid 12) := box27686_4_gram202_rightRows.map Grid.ofRows
private theorem box27686_4_gram202_right_eq : splitChild? row27686Orientation.signs box27686_4_gram202_run0 0 0 1 10 (62993015669375) true = box27686_4_gram202_right := by decide +kernel

private def box27686_4_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram202_left.bind (run row27686Orientation.signs 31 0x71a881a771848174713287a184718741849098402130321084a7849381732173807343729832713287a182a142a1a471a271823170317321923021303210))).map Grid.toRows)
private def box27686_4_gram203_run0 : Option (Grid 12) := box27686_4_gram203_run0Rows.map Grid.ofRows
private theorem box27686_4_gram203_run0_eq : (box27686_4_gram202_left.bind (run row27686Orientation.signs 31 0x71a881a771848174713287a184718741849098402130321084a7849381732173807343729832713287a182a142a1a471a271823170317321923021303210)) = box27686_4_gram203_run0 := by decide +kernel

private theorem box27686_4_gram203_run : box27686_4_gram202_left.bind (run row27686Orientation.signs 31 0x71a881a771848174713287a184718741849098402130321084a7849381732173807343729832713287a182a142a1a471a271823170317321923021303210) = box27686_4_gram203_run0 :=
  box27686_4_gram203_run0_eq

def box27686_4_gram203 : Tree 12 := .close 31 0x71a881a771848174713287a184718741849098402130321084a7849381732173807343729832713287a182a142a1a471a271823170317321923021303210
private theorem box27686_4_gram203_checked : box27686_4_gram203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram202_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram203_run (by decide +kernel)

private def box27686_4_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram202_right.bind (run row27686Orientation.signs 32 0x91766175917497836173756376536152763287a1537163b996b8b398973186217321984021303210917475a3849397838273527381732173807363726152713287a175a18471a37153714371973170314031732121309810321052738173217380739143713287a175a12130321075a3847381732173713287a1a37153714371703173212130321087a375a34372713275a142a1a471a371a271))).map Grid.toRows)
private def box27686_4_gram204_run0 : Option (Grid 12) := box27686_4_gram204_run0Rows.map Grid.ofRows
private theorem box27686_4_gram204_run0_eq : (box27686_4_gram202_right.bind (run row27686Orientation.signs 32 0x91766175917497836173756376536152763287a1537163b996b8b398973186217321984021303210917475a3849397838273527381732173807363726152713287a175a18471a37153714371973170314031732121309810321052738173217380739143713287a175a12130321075a3847381732173713287a1a37153714371703173212130321087a375a34372713275a142a1a471a371a271)) = box27686_4_gram204_run0 := by decide +kernel

private def box27686_4_gram204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram204_run0.bind (run row27686Orientation.signs 32 0x91766175917497836173756376536152763287a1537163b996b8b398973186217321984021303210917475a3849397838273527381732173807363726152713287a175a18471a371537143719731703140317321213098103210))).map Grid.toRows)
private def box27686_4_gram204_run32 : Option (Grid 12) := box27686_4_gram204_run32Rows.map Grid.ofRows
private theorem box27686_4_gram204_run32_eq : (box27686_4_gram204_run0.bind (run row27686Orientation.signs 32 0x91766175917497836173756376536152763287a1537163b996b8b398973186217321984021303210917475a3849397838273527381732173807363726152713287a175a18471a371537143719731703140317321213098103210)) = box27686_4_gram204_run32 := by decide +kernel

private def box27686_4_gram204_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram204_run32.bind (run row27686Orientation.signs 13 0x91766175917497836173756376536152763287a1537163b996b8))).map Grid.toRows)
private def box27686_4_gram204_run64 : Option (Grid 12) := box27686_4_gram204_run64Rows.map Grid.ofRows
private theorem box27686_4_gram204_run64_eq : (box27686_4_gram204_run32.bind (run row27686Orientation.signs 13 0x91766175917497836173756376536152763287a1537163b996b8)) = box27686_4_gram204_run64 := by decide +kernel

private theorem box27686_4_gram204_run : box27686_4_gram202_right.bind (run row27686Orientation.signs 77 0x91766175917497836173756376536152763287a1537163b996b8b398973186217321984021303210917475a3849397838273527381732173807363726152713287a175a18471a37153714371973170314031732121309810321052738173217380739143713287a175a12130321075a3847381732173713287a1a37153714371703173212130321087a375a34372713275a142a1a471a371a271) = box27686_4_gram204_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x91766175917497836173756376536152763287a1537163b996b8b398973186217321984021303210917475a3849397838273527381732173807363726152713287a175a18471a37153714371973170314031732121309810321052738173217380739143713287a175a12130321075a3847381732173713287a1a37153714371703173212130321087a375a34372713275a142a1a471a371a271 box27686_4_gram204_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x91766175917497836173756376536152763287a1537163b996b8b398973186217321984021303210917475a3849397838273527381732173807363726152713287a175a18471a371537143719731703140317321213098103210 box27686_4_gram204_run32_eq (box27686_4_gram204_run64_eq))

def box27686_4_gram204 : Tree 12 := .close 77 0x91766175917497836173756376536152763287a1537163b996b8b398973186217321984021303210917475a3849397838273527381732173807363726152713287a175a18471a37153714371973170314031732121309810321052738173217380739143713287a175a12130321075a3847381732173713287a1a37153714371703173212130321087a375a34372713275a142a1a471a371a271
private theorem box27686_4_gram204_checked : box27686_4_gram204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram202_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram204_run (by decide +kernel)

def box27686_4_gram202 : Tree 12 := .split 28 0x2130321021737132703273212130321021737321213032102173732121303210a273217373212130321021732130321021733270a3717031 1 10 (62993015669375) box27686_4_gram203 box27686_4_gram204
private theorem box27686_4_gram202_checked : box27686_4_gram202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram176_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram202_run box27686_4_gram202_left_eq box27686_4_gram202_right_eq box27686_4_gram203_checked box27686_4_gram204_checked

def box27686_4_gram176 : Tree 12 := .split 1 0x7032 1 7 (-62993015669376) box27686_4_gram177 box27686_4_gram202
private theorem box27686_4_gram176_checked : box27686_4_gram176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram162_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram176_run box27686_4_gram176_left_eq box27686_4_gram176_right_eq box27686_4_gram177_checked box27686_4_gram202_checked

def box27686_4_gram162 : Tree 12 := .split 0 0x0 3 7 (-37358548929089) box27686_4_gram163 box27686_4_gram176
theorem box27686_4_gram162_checked : box27686_4_gram162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram161_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram162_run box27686_4_gram162_left_eq box27686_4_gram162_right_eq box27686_4_gram163_checked box27686_4_gram176_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
