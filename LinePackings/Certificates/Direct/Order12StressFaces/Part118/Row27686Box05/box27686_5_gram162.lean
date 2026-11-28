module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

/-! # Gram checks for row 27686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_5_gram162_run : box27686_5_gram161_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram161_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram161_left

private def box27686_5_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram161_left 0 0 3 7 (-36904391749667) false).map Grid.toRows)
private def box27686_5_gram162_left : Option (Grid 12) := box27686_5_gram162_leftRows.map Grid.ofRows
private theorem box27686_5_gram162_left_eq : splitChild? row27686Orientation.signs box27686_5_gram161_left 0 0 3 7 (-36904391749667) false = box27686_5_gram162_left := by decide +kernel

private def box27686_5_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram161_left 0 0 3 7 (-36904391749667) true).map Grid.toRows)
private def box27686_5_gram162_right : Option (Grid 12) := box27686_5_gram162_rightRows.map Grid.ofRows
private theorem box27686_5_gram162_right_eq : splitChild? row27686Orientation.signs box27686_5_gram161_left 0 0 3 7 (-36904391749667) true = box27686_5_gram162_right := by decide +kernel

private theorem box27686_5_gram163_run : box27686_5_gram162_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram162_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram162_left

private def box27686_5_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram162_left 0 0 1 7 (-63442039038289) false).map Grid.toRows)
private def box27686_5_gram163_left : Option (Grid 12) := box27686_5_gram163_leftRows.map Grid.ofRows
private theorem box27686_5_gram163_left_eq : splitChild? row27686Orientation.signs box27686_5_gram162_left 0 0 1 7 (-63442039038289) false = box27686_5_gram163_left := by decide +kernel

private def box27686_5_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram162_left 0 0 1 7 (-63442039038289) true).map Grid.toRows)
private def box27686_5_gram163_right : Option (Grid 12) := box27686_5_gram163_rightRows.map Grid.ofRows
private theorem box27686_5_gram163_right_eq : splitChild? row27686Orientation.signs box27686_5_gram162_left 0 0 1 7 (-63442039038289) true = box27686_5_gram163_right := by decide +kernel

private theorem box27686_5_gram164_run : box27686_5_gram163_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram163_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram163_left

private def box27686_5_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram163_left 0 0 1 10 (63442039038289) false).map Grid.toRows)
private def box27686_5_gram164_left : Option (Grid 12) := box27686_5_gram164_leftRows.map Grid.ofRows
private theorem box27686_5_gram164_left_eq : splitChild? row27686Orientation.signs box27686_5_gram163_left 0 0 1 10 (63442039038289) false = box27686_5_gram164_left := by decide +kernel

private def box27686_5_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram163_left 0 0 1 10 (63442039038289) true).map Grid.toRows)
private def box27686_5_gram164_right : Option (Grid 12) := box27686_5_gram164_rightRows.map Grid.ofRows
private theorem box27686_5_gram164_right_eq : splitChild? row27686Orientation.signs box27686_5_gram163_left 0 0 1 10 (63442039038289) true = box27686_5_gram164_right := by decide +kernel

private def box27686_5_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram164_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_5_gram165_run0 : Option (Grid 12) := box27686_5_gram165_run0Rows.map Grid.ofRows
private theorem box27686_5_gram165_run0_eq : (box27686_5_gram164_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_5_gram165_run0 := by decide +kernel

private theorem box27686_5_gram165_run : box27686_5_gram164_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_5_gram165_run0 :=
  box27686_5_gram165_run0_eq

private def box27686_5_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram165_run0 0 0 3 7 (-61084450010565) false).map Grid.toRows)
private def box27686_5_gram165_left : Option (Grid 12) := box27686_5_gram165_leftRows.map Grid.ofRows
private theorem box27686_5_gram165_left_eq : splitChild? row27686Orientation.signs box27686_5_gram165_run0 0 0 3 7 (-61084450010565) false = box27686_5_gram165_left := by decide +kernel

private def box27686_5_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram165_run0 0 0 3 7 (-61084450010565) true).map Grid.toRows)
private def box27686_5_gram165_right : Option (Grid 12) := box27686_5_gram165_rightRows.map Grid.ofRows
private theorem box27686_5_gram165_right_eq : splitChild? row27686Orientation.signs box27686_5_gram165_run0 0 0 3 7 (-61084450010565) true = box27686_5_gram165_right := by decide +kernel

private def box27686_5_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram165_left.bind (run row27686Orientation.signs 14 0x90749783703287a19741983132707094917470329731734143a78731))).map Grid.toRows)
private def box27686_5_gram166_run0 : Option (Grid 12) := box27686_5_gram166_run0Rows.map Grid.ofRows
private theorem box27686_5_gram166_run0_eq : (box27686_5_gram165_left.bind (run row27686Orientation.signs 14 0x90749783703287a19741983132707094917470329731734143a78731)) = box27686_5_gram166_run0 := by decide +kernel

private theorem box27686_5_gram166_run : box27686_5_gram165_left.bind (run row27686Orientation.signs 14 0x90749783703287a19741983132707094917470329731734143a78731) = box27686_5_gram166_run0 :=
  box27686_5_gram166_run0_eq

def box27686_5_gram166 : Tree 12 := .close 14 0x90749783703287a19741983132707094917470329731734143a78731
private theorem box27686_5_gram166_checked : box27686_5_gram166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram165_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram166_run (by decide +kernel)

private def box27686_5_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram165_right.bind (run row27686Orientation.signs 3 0x439191749731))).map Grid.toRows)
private def box27686_5_gram167_run0 : Option (Grid 12) := box27686_5_gram167_run0Rows.map Grid.ofRows
private theorem box27686_5_gram167_run0_eq : (box27686_5_gram165_right.bind (run row27686Orientation.signs 3 0x439191749731)) = box27686_5_gram167_run0 := by decide +kernel

private theorem box27686_5_gram167_run : box27686_5_gram165_right.bind (run row27686Orientation.signs 3 0x439191749731) = box27686_5_gram167_run0 :=
  box27686_5_gram167_run0_eq

private def box27686_5_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram167_run0 0 0 1 7 (-87017731008460) false).map Grid.toRows)
private def box27686_5_gram167_left : Option (Grid 12) := box27686_5_gram167_leftRows.map Grid.ofRows
private theorem box27686_5_gram167_left_eq : splitChild? row27686Orientation.signs box27686_5_gram167_run0 0 0 1 7 (-87017731008460) false = box27686_5_gram167_left := by decide +kernel

private def box27686_5_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram167_run0 0 0 1 7 (-87017731008460) true).map Grid.toRows)
private def box27686_5_gram167_right : Option (Grid 12) := box27686_5_gram167_rightRows.map Grid.ofRows
private theorem box27686_5_gram167_right_eq : splitChild? row27686Orientation.signs box27686_5_gram167_run0 0 0 1 7 (-87017731008460) true = box27686_5_gram167_right := by decide +kernel

private def box27686_5_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram167_left.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_5_gram168_run0 : Option (Grid 12) := box27686_5_gram168_run0Rows.map Grid.ofRows
private theorem box27686_5_gram168_run0_eq : (box27686_5_gram167_left.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_5_gram168_run0 := by decide +kernel

private theorem box27686_5_gram168_run : box27686_5_gram167_left.bind (run row27686Orientation.signs 2 0x71434371) = box27686_5_gram168_run0 :=
  box27686_5_gram168_run0_eq

def box27686_5_gram168 : Tree 12 := .close 2 0x71434371
private theorem box27686_5_gram168_checked : box27686_5_gram168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram167_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram168_run (by decide +kernel)

private def box27686_5_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram167_right.bind (run row27686Orientation.signs 8 0x7143437143a7a38787a1a471a3717341))).map Grid.toRows)
private def box27686_5_gram169_run0 : Option (Grid 12) := box27686_5_gram169_run0Rows.map Grid.ofRows
private theorem box27686_5_gram169_run0_eq : (box27686_5_gram167_right.bind (run row27686Orientation.signs 8 0x7143437143a7a38787a1a471a3717341)) = box27686_5_gram169_run0 := by decide +kernel

private theorem box27686_5_gram169_run : box27686_5_gram167_right.bind (run row27686Orientation.signs 8 0x7143437143a7a38787a1a471a3717341) = box27686_5_gram169_run0 :=
  box27686_5_gram169_run0_eq

def box27686_5_gram169 : Tree 12 := .close 8 0x7143437143a7a38787a1a471a3717341
private theorem box27686_5_gram169_checked : box27686_5_gram169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram167_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram169_run (by decide +kernel)

def box27686_5_gram167 : Tree 12 := .split 3 0x439191749731 1 7 (-87017731008460) box27686_5_gram168 box27686_5_gram169
private theorem box27686_5_gram167_checked : box27686_5_gram167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram165_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram167_run box27686_5_gram167_left_eq box27686_5_gram167_right_eq box27686_5_gram168_checked box27686_5_gram169_checked

def box27686_5_gram165 : Tree 12 := .split 1 0xa471 3 7 (-61084450010565) box27686_5_gram166 box27686_5_gram167
private theorem box27686_5_gram165_checked : box27686_5_gram165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram164_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram165_run box27686_5_gram165_left_eq box27686_5_gram165_right_eq box27686_5_gram166_checked box27686_5_gram167_checked

private def box27686_5_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram164_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_5_gram170_run0 : Option (Grid 12) := box27686_5_gram170_run0Rows.map Grid.ofRows
private theorem box27686_5_gram170_run0_eq : (box27686_5_gram164_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_5_gram170_run0 := by decide +kernel

private theorem box27686_5_gram170_run : box27686_5_gram164_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_5_gram170_run0 :=
  box27686_5_gram170_run0_eq

private def box27686_5_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram170_run0 0 0 3 7 (-61084450010565) false).map Grid.toRows)
private def box27686_5_gram170_left : Option (Grid 12) := box27686_5_gram170_leftRows.map Grid.ofRows
private theorem box27686_5_gram170_left_eq : splitChild? row27686Orientation.signs box27686_5_gram170_run0 0 0 3 7 (-61084450010565) false = box27686_5_gram170_left := by decide +kernel

private def box27686_5_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram170_run0 0 0 3 7 (-61084450010565) true).map Grid.toRows)
private def box27686_5_gram170_right : Option (Grid 12) := box27686_5_gram170_rightRows.map Grid.ofRows
private theorem box27686_5_gram170_right_eq : splitChild? row27686Orientation.signs box27686_5_gram170_run0 0 0 3 7 (-61084450010565) true = box27686_5_gram170_right := by decide +kernel

private theorem box27686_5_gram171_run : box27686_5_gram170_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram170_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram170_left

private def box27686_5_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram170_left 0 0 1 7 (-87017731008460) false).map Grid.toRows)
private def box27686_5_gram171_left : Option (Grid 12) := box27686_5_gram171_leftRows.map Grid.ofRows
private theorem box27686_5_gram171_left_eq : splitChild? row27686Orientation.signs box27686_5_gram170_left 0 0 1 7 (-87017731008460) false = box27686_5_gram171_left := by decide +kernel

private def box27686_5_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram170_left 0 0 1 7 (-87017731008460) true).map Grid.toRows)
private def box27686_5_gram171_right : Option (Grid 12) := box27686_5_gram171_rightRows.map Grid.ofRows
private theorem box27686_5_gram171_right_eq : splitChild? row27686Orientation.signs box27686_5_gram170_left 0 0 1 7 (-87017731008460) true = box27686_5_gram171_right := by decide +kernel

private def box27686_5_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram171_left.bind (run row27686Orientation.signs 4 0x754375a154714371))).map Grid.toRows)
private def box27686_5_gram172_run0 : Option (Grid 12) := box27686_5_gram172_run0Rows.map Grid.ofRows
private theorem box27686_5_gram172_run0_eq : (box27686_5_gram171_left.bind (run row27686Orientation.signs 4 0x754375a154714371)) = box27686_5_gram172_run0 := by decide +kernel

private theorem box27686_5_gram172_run : box27686_5_gram171_left.bind (run row27686Orientation.signs 4 0x754375a154714371) = box27686_5_gram172_run0 :=
  box27686_5_gram172_run0_eq

def box27686_5_gram172 : Tree 12 := .close 4 0x754375a154714371
private theorem box27686_5_gram172_checked : box27686_5_gram172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram171_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram172_run (by decide +kernel)

private def box27686_5_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram171_right.bind (run row27686Orientation.signs 6 0x754375a154a1a47143717341))).map Grid.toRows)
private def box27686_5_gram173_run0 : Option (Grid 12) := box27686_5_gram173_run0Rows.map Grid.ofRows
private theorem box27686_5_gram173_run0_eq : (box27686_5_gram171_right.bind (run row27686Orientation.signs 6 0x754375a154a1a47143717341)) = box27686_5_gram173_run0 := by decide +kernel

private theorem box27686_5_gram173_run : box27686_5_gram171_right.bind (run row27686Orientation.signs 6 0x754375a154a1a47143717341) = box27686_5_gram173_run0 :=
  box27686_5_gram173_run0_eq

def box27686_5_gram173 : Tree 12 := .close 6 0x754375a154a1a47143717341
private theorem box27686_5_gram173_checked : box27686_5_gram173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram171_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram173_run (by decide +kernel)

def box27686_5_gram171 : Tree 12 := .split 0 0x0 1 7 (-87017731008460) box27686_5_gram172 box27686_5_gram173
private theorem box27686_5_gram171_checked : box27686_5_gram171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram170_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram171_run box27686_5_gram171_left_eq box27686_5_gram171_right_eq box27686_5_gram172_checked box27686_5_gram173_checked

private def box27686_5_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram170_right.bind (run row27686Orientation.signs 3 0x439191749731))).map Grid.toRows)
private def box27686_5_gram174_run0 : Option (Grid 12) := box27686_5_gram174_run0Rows.map Grid.ofRows
private theorem box27686_5_gram174_run0_eq : (box27686_5_gram170_right.bind (run row27686Orientation.signs 3 0x439191749731)) = box27686_5_gram174_run0 := by decide +kernel

private theorem box27686_5_gram174_run : box27686_5_gram170_right.bind (run row27686Orientation.signs 3 0x439191749731) = box27686_5_gram174_run0 :=
  box27686_5_gram174_run0_eq

private def box27686_5_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram174_run0 0 0 1 7 (-87017731008460) false).map Grid.toRows)
private def box27686_5_gram174_left : Option (Grid 12) := box27686_5_gram174_leftRows.map Grid.ofRows
private theorem box27686_5_gram174_left_eq : splitChild? row27686Orientation.signs box27686_5_gram174_run0 0 0 1 7 (-87017731008460) false = box27686_5_gram174_left := by decide +kernel

private def box27686_5_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram174_run0 0 0 1 7 (-87017731008460) true).map Grid.toRows)
private def box27686_5_gram174_right : Option (Grid 12) := box27686_5_gram174_rightRows.map Grid.ofRows
private theorem box27686_5_gram174_right_eq : splitChild? row27686Orientation.signs box27686_5_gram174_run0 0 0 1 7 (-87017731008460) true = box27686_5_gram174_right := by decide +kernel

private def box27686_5_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram174_left.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_5_gram175_run0 : Option (Grid 12) := box27686_5_gram175_run0Rows.map Grid.ofRows
private theorem box27686_5_gram175_run0_eq : (box27686_5_gram174_left.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_5_gram175_run0 := by decide +kernel

private theorem box27686_5_gram175_run : box27686_5_gram174_left.bind (run row27686Orientation.signs 2 0x71434371) = box27686_5_gram175_run0 :=
  box27686_5_gram175_run0_eq

def box27686_5_gram175 : Tree 12 := .close 2 0x71434371
private theorem box27686_5_gram175_checked : box27686_5_gram175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram174_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram175_run (by decide +kernel)

private def box27686_5_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram174_right.bind (run row27686Orientation.signs 8 0x714343717341437575a375a154a1a471))).map Grid.toRows)
private def box27686_5_gram176_run0 : Option (Grid 12) := box27686_5_gram176_run0Rows.map Grid.ofRows
private theorem box27686_5_gram176_run0_eq : (box27686_5_gram174_right.bind (run row27686Orientation.signs 8 0x714343717341437575a375a154a1a471)) = box27686_5_gram176_run0 := by decide +kernel

private theorem box27686_5_gram176_run : box27686_5_gram174_right.bind (run row27686Orientation.signs 8 0x714343717341437575a375a154a1a471) = box27686_5_gram176_run0 :=
  box27686_5_gram176_run0_eq

def box27686_5_gram176 : Tree 12 := .close 8 0x714343717341437575a375a154a1a471
private theorem box27686_5_gram176_checked : box27686_5_gram176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram174_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram176_run (by decide +kernel)

def box27686_5_gram174 : Tree 12 := .split 3 0x439191749731 1 7 (-87017731008460) box27686_5_gram175 box27686_5_gram176
private theorem box27686_5_gram174_checked : box27686_5_gram174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram170_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram174_run box27686_5_gram174_left_eq box27686_5_gram174_right_eq box27686_5_gram175_checked box27686_5_gram176_checked

def box27686_5_gram170 : Tree 12 := .split 1 0x75a1 3 7 (-61084450010565) box27686_5_gram171 box27686_5_gram174
private theorem box27686_5_gram170_checked : box27686_5_gram170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram164_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram170_run box27686_5_gram170_left_eq box27686_5_gram170_right_eq box27686_5_gram171_checked box27686_5_gram174_checked

def box27686_5_gram164 : Tree 12 := .split 0 0x0 1 10 (63442039038289) box27686_5_gram165 box27686_5_gram170
private theorem box27686_5_gram164_checked : box27686_5_gram164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram163_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram164_run box27686_5_gram164_left_eq box27686_5_gram164_right_eq box27686_5_gram165_checked box27686_5_gram170_checked

private def box27686_5_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram163_right.bind (run row27686Orientation.signs 19 0x7321213032102173327021307320703270313270732070327031732070317320703173207031))).map Grid.toRows)
private def box27686_5_gram177_run0 : Option (Grid 12) := box27686_5_gram177_run0Rows.map Grid.ofRows
private theorem box27686_5_gram177_run0_eq : (box27686_5_gram163_right.bind (run row27686Orientation.signs 19 0x7321213032102173327021307320703270313270732070327031732070317320703173207031)) = box27686_5_gram177_run0 := by decide +kernel

private theorem box27686_5_gram177_run : box27686_5_gram163_right.bind (run row27686Orientation.signs 19 0x7321213032102173327021307320703270313270732070327031732070317320703173207031) = box27686_5_gram177_run0 :=
  box27686_5_gram177_run0_eq

def box27686_5_gram177 : Tree 12 := .close 19 0x7321213032102173327021307320703270313270732070327031732070317320703173207031
private theorem box27686_5_gram177_checked : box27686_5_gram177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram163_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram177_run (by decide +kernel)

def box27686_5_gram163 : Tree 12 := .split 0 0x0 1 7 (-63442039038289) box27686_5_gram164 box27686_5_gram177
private theorem box27686_5_gram163_checked : box27686_5_gram163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram162_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram163_run box27686_5_gram163_left_eq box27686_5_gram163_right_eq box27686_5_gram164_checked box27686_5_gram177_checked

private def box27686_5_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram162_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
private def box27686_5_gram178_run0 : Option (Grid 12) := box27686_5_gram178_run0Rows.map Grid.ofRows
private theorem box27686_5_gram178_run0_eq : (box27686_5_gram162_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_5_gram178_run0 := by decide +kernel

private theorem box27686_5_gram178_run : box27686_5_gram162_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_5_gram178_run0 :=
  box27686_5_gram178_run0_eq

private def box27686_5_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram178_run0 0 0 1 7 (-63442039038289) false).map Grid.toRows)
private def box27686_5_gram178_left : Option (Grid 12) := box27686_5_gram178_leftRows.map Grid.ofRows
private theorem box27686_5_gram178_left_eq : splitChild? row27686Orientation.signs box27686_5_gram178_run0 0 0 1 7 (-63442039038289) false = box27686_5_gram178_left := by decide +kernel

private def box27686_5_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram178_run0 0 0 1 7 (-63442039038289) true).map Grid.toRows)
private def box27686_5_gram178_right : Option (Grid 12) := box27686_5_gram178_rightRows.map Grid.ofRows
private theorem box27686_5_gram178_right_eq : splitChild? row27686Orientation.signs box27686_5_gram178_run0 0 0 1 7 (-63442039038289) true = box27686_5_gram178_right := by decide +kernel

private theorem box27686_5_gram179_run : box27686_5_gram178_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram178_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram178_left

private def box27686_5_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram178_left 0 0 1 10 (63442039038289) false).map Grid.toRows)
private def box27686_5_gram179_left : Option (Grid 12) := box27686_5_gram179_leftRows.map Grid.ofRows
private theorem box27686_5_gram179_left_eq : splitChild? row27686Orientation.signs box27686_5_gram178_left 0 0 1 10 (63442039038289) false = box27686_5_gram179_left := by decide +kernel

private def box27686_5_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram178_left 0 0 1 10 (63442039038289) true).map Grid.toRows)
private def box27686_5_gram179_right : Option (Grid 12) := box27686_5_gram179_rightRows.map Grid.ofRows
private theorem box27686_5_gram179_right_eq : splitChild? row27686Orientation.signs box27686_5_gram178_left 0 0 1 10 (63442039038289) true = box27686_5_gram179_right := by decide +kernel

private theorem box27686_5_gram180_run : box27686_5_gram179_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram179_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram179_left

private def box27686_5_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram179_left 0 0 3 7 (-12724333488769) false).map Grid.toRows)
private def box27686_5_gram180_left : Option (Grid 12) := box27686_5_gram180_leftRows.map Grid.ofRows
private theorem box27686_5_gram180_left_eq : splitChild? row27686Orientation.signs box27686_5_gram179_left 0 0 3 7 (-12724333488769) false = box27686_5_gram180_left := by decide +kernel

private def box27686_5_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram179_left 0 0 3 7 (-12724333488769) true).map Grid.toRows)
private def box27686_5_gram180_right : Option (Grid 12) := box27686_5_gram180_rightRows.map Grid.ofRows
private theorem box27686_5_gram180_right_eq : splitChild? row27686Orientation.signs box27686_5_gram179_left 0 0 3 7 (-12724333488769) true = box27686_5_gram180_right := by decide +kernel

private def box27686_5_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram180_left.bind (run row27686Orientation.signs 3 0x703232707031))).map Grid.toRows)
private def box27686_5_gram181_run0 : Option (Grid 12) := box27686_5_gram181_run0Rows.map Grid.ofRows
private theorem box27686_5_gram181_run0_eq : (box27686_5_gram180_left.bind (run row27686Orientation.signs 3 0x703232707031)) = box27686_5_gram181_run0 := by decide +kernel

private theorem box27686_5_gram181_run : box27686_5_gram180_left.bind (run row27686Orientation.signs 3 0x703232707031) = box27686_5_gram181_run0 :=
  box27686_5_gram181_run0_eq

private def box27686_5_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram181_run0 0 0 1 7 (-87017731008460) false).map Grid.toRows)
private def box27686_5_gram181_left : Option (Grid 12) := box27686_5_gram181_leftRows.map Grid.ofRows
private theorem box27686_5_gram181_left_eq : splitChild? row27686Orientation.signs box27686_5_gram181_run0 0 0 1 7 (-87017731008460) false = box27686_5_gram181_left := by decide +kernel

private def box27686_5_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram181_run0 0 0 1 7 (-87017731008460) true).map Grid.toRows)
private def box27686_5_gram181_right : Option (Grid 12) := box27686_5_gram181_rightRows.map Grid.ofRows
private theorem box27686_5_gram181_right_eq : splitChild? row27686Orientation.signs box27686_5_gram181_run0 0 0 1 7 (-87017731008460) true = box27686_5_gram181_right := by decide +kernel

private def box27686_5_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram181_left.bind (run row27686Orientation.signs 14 0x91739741917397419173974191739741917487a38471a37197317031))).map Grid.toRows)
private def box27686_5_gram182_run0 : Option (Grid 12) := box27686_5_gram182_run0Rows.map Grid.ofRows
private theorem box27686_5_gram182_run0_eq : (box27686_5_gram181_left.bind (run row27686Orientation.signs 14 0x91739741917397419173974191739741917487a38471a37197317031)) = box27686_5_gram182_run0 := by decide +kernel

private theorem box27686_5_gram182_run : box27686_5_gram181_left.bind (run row27686Orientation.signs 14 0x91739741917397419173974191739741917487a38471a37197317031) = box27686_5_gram182_run0 :=
  box27686_5_gram182_run0_eq

private def box27686_5_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram182_run0 0 0 1 10 (39866347068118) false).map Grid.toRows)
private def box27686_5_gram182_left : Option (Grid 12) := box27686_5_gram182_leftRows.map Grid.ofRows
private theorem box27686_5_gram182_left_eq : splitChild? row27686Orientation.signs box27686_5_gram182_run0 0 0 1 10 (39866347068118) false = box27686_5_gram182_left := by decide +kernel

private def box27686_5_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram182_run0 0 0 1 10 (39866347068118) true).map Grid.toRows)
private def box27686_5_gram182_right : Option (Grid 12) := box27686_5_gram182_rightRows.map Grid.ofRows
private theorem box27686_5_gram182_right_eq : splitChild? row27686Orientation.signs box27686_5_gram182_run0 0 0 1 10 (39866347068118) true = box27686_5_gram182_right := by decide +kernel

private def box27686_5_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram182_left.bind (run row27686Orientation.signs 11 0x849384a143719840981084a743a7807387a1a471a371))).map Grid.toRows)
private def box27686_5_gram183_run0 : Option (Grid 12) := box27686_5_gram183_run0Rows.map Grid.ofRows
private theorem box27686_5_gram183_run0_eq : (box27686_5_gram182_left.bind (run row27686Orientation.signs 11 0x849384a143719840981084a743a7807387a1a471a371)) = box27686_5_gram183_run0 := by decide +kernel

private theorem box27686_5_gram183_run : box27686_5_gram182_left.bind (run row27686Orientation.signs 11 0x849384a143719840981084a743a7807387a1a471a371) = box27686_5_gram183_run0 :=
  box27686_5_gram183_run0_eq

def box27686_5_gram183 : Tree 12 := .close 11 0x849384a143719840981084a743a7807387a1a471a371
private theorem box27686_5_gram183_checked : box27686_5_gram183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram182_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram183_run (by decide +kernel)

private def box27686_5_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram182_right.bind (run row27686Orientation.signs 15 0x849384a143719840981084a7437591738173807387a175a154a1a4719741))).map Grid.toRows)
private def box27686_5_gram184_run0 : Option (Grid 12) := box27686_5_gram184_run0Rows.map Grid.ofRows
private theorem box27686_5_gram184_run0_eq : (box27686_5_gram182_right.bind (run row27686Orientation.signs 15 0x849384a143719840981084a7437591738173807387a175a154a1a4719741)) = box27686_5_gram184_run0 := by decide +kernel

private theorem box27686_5_gram184_run : box27686_5_gram182_right.bind (run row27686Orientation.signs 15 0x849384a143719840981084a7437591738173807387a175a154a1a4719741) = box27686_5_gram184_run0 :=
  box27686_5_gram184_run0_eq

def box27686_5_gram184 : Tree 12 := .close 15 0x849384a143719840981084a7437591738173807387a175a154a1a4719741
private theorem box27686_5_gram184_checked : box27686_5_gram184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram182_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram184_run (by decide +kernel)

def box27686_5_gram182 : Tree 12 := .split 14 0x91739741917397419173974191739741917487a38471a37197317031 1 10 (39866347068118) box27686_5_gram183 box27686_5_gram184
private theorem box27686_5_gram182_checked : box27686_5_gram182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram181_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram182_run box27686_5_gram182_left_eq box27686_5_gram182_right_eq box27686_5_gram183_checked box27686_5_gram184_checked

private def box27686_5_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram181_right.bind (run row27686Orientation.signs 25 0x8074849370838073439180914091847191749783703287a1974198409810321084a7917481732173807387a1a47184719731))).map Grid.toRows)
private def box27686_5_gram185_run0 : Option (Grid 12) := box27686_5_gram185_run0Rows.map Grid.ofRows
private theorem box27686_5_gram185_run0_eq : (box27686_5_gram181_right.bind (run row27686Orientation.signs 25 0x8074849370838073439180914091847191749783703287a1974198409810321084a7917481732173807387a1a47184719731)) = box27686_5_gram185_run0 := by decide +kernel

private theorem box27686_5_gram185_run : box27686_5_gram181_right.bind (run row27686Orientation.signs 25 0x8074849370838073439180914091847191749783703287a1974198409810321084a7917481732173807387a1a47184719731) = box27686_5_gram185_run0 :=
  box27686_5_gram185_run0_eq

def box27686_5_gram185 : Tree 12 := .close 25 0x8074849370838073439180914091847191749783703287a1974198409810321084a7917481732173807387a1a47184719731
private theorem box27686_5_gram185_checked : box27686_5_gram185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram181_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram185_run (by decide +kernel)

def box27686_5_gram181 : Tree 12 := .split 3 0x703232707031 1 7 (-87017731008460) box27686_5_gram182 box27686_5_gram185
private theorem box27686_5_gram181_checked : box27686_5_gram181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram180_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram181_run box27686_5_gram181_left_eq box27686_5_gram181_right_eq box27686_5_gram182_checked box27686_5_gram185_checked

private theorem box27686_5_gram186_run : box27686_5_gram180_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram180_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram180_right

private def box27686_5_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram180_right 0 0 1 7 (-87017731008460) false).map Grid.toRows)
private def box27686_5_gram186_left : Option (Grid 12) := box27686_5_gram186_leftRows.map Grid.ofRows
private theorem box27686_5_gram186_left_eq : splitChild? row27686Orientation.signs box27686_5_gram180_right 0 0 1 7 (-87017731008460) false = box27686_5_gram186_left := by decide +kernel

private def box27686_5_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram180_right 0 0 1 7 (-87017731008460) true).map Grid.toRows)
private def box27686_5_gram186_right : Option (Grid 12) := box27686_5_gram186_rightRows.map Grid.ofRows
private theorem box27686_5_gram186_right_eq : splitChild? row27686Orientation.signs box27686_5_gram180_right 0 0 1 7 (-87017731008460) true = box27686_5_gram186_right := by decide +kernel

private def box27686_5_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram186_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_5_gram187_run0 : Option (Grid 12) := box27686_5_gram187_run0Rows.map Grid.ofRows
private theorem box27686_5_gram187_run0_eq : (box27686_5_gram186_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_5_gram187_run0 := by decide +kernel

private theorem box27686_5_gram187_run : box27686_5_gram186_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_5_gram187_run0 :=
  box27686_5_gram187_run0_eq

private def box27686_5_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram187_run0 0 0 1 10 (39866347068118) false).map Grid.toRows)
private def box27686_5_gram187_left : Option (Grid 12) := box27686_5_gram187_leftRows.map Grid.ofRows
private theorem box27686_5_gram187_left_eq : splitChild? row27686Orientation.signs box27686_5_gram187_run0 0 0 1 10 (39866347068118) false = box27686_5_gram187_left := by decide +kernel

private def box27686_5_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram187_run0 0 0 1 10 (39866347068118) true).map Grid.toRows)
private def box27686_5_gram187_right : Option (Grid 12) := box27686_5_gram187_rightRows.map Grid.ofRows
private theorem box27686_5_gram187_right_eq : splitChild? row27686Orientation.signs box27686_5_gram187_run0 0 0 1 10 (39866347068118) true = box27686_5_gram187_right := by decide +kernel

private def box27686_5_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram187_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471))).map Grid.toRows)
private def box27686_5_gram188_run0 : Option (Grid 12) := box27686_5_gram188_run0Rows.map Grid.ofRows
private theorem box27686_5_gram188_run0_eq : (box27686_5_gram187_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471)) = box27686_5_gram188_run0 := by decide +kernel

private theorem box27686_5_gram188_run : box27686_5_gram187_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471) = box27686_5_gram188_run0 :=
  box27686_5_gram188_run0_eq

def box27686_5_gram188 : Tree 12 := .close 8 0x874184909840983084a7807387a1a471
private theorem box27686_5_gram188_checked : box27686_5_gram188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram187_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram188_run (by decide +kernel)

private def box27686_5_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram187_right.bind (run row27686Orientation.signs 14 0x87418490984084938473807387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_5_gram189_run0 : Option (Grid 12) := box27686_5_gram189_run0Rows.map Grid.ofRows
private theorem box27686_5_gram189_run0_eq : (box27686_5_gram187_right.bind (run row27686Orientation.signs 14 0x87418490984084938473807387a14371437587a375a154a1a471a371)) = box27686_5_gram189_run0 := by decide +kernel

private theorem box27686_5_gram189_run : box27686_5_gram187_right.bind (run row27686Orientation.signs 14 0x87418490984084938473807387a14371437587a375a154a1a471a371) = box27686_5_gram189_run0 :=
  box27686_5_gram189_run0_eq

def box27686_5_gram189 : Tree 12 := .close 14 0x87418490984084938473807387a14371437587a375a154a1a471a371
private theorem box27686_5_gram189_checked : box27686_5_gram189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram187_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram189_run (by decide +kernel)

def box27686_5_gram187 : Tree 12 := .split 2 0x84717031 1 10 (39866347068118) box27686_5_gram188 box27686_5_gram189
private theorem box27686_5_gram187_checked : box27686_5_gram187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram186_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram187_run box27686_5_gram187_left_eq box27686_5_gram187_right_eq box27686_5_gram188_checked box27686_5_gram189_checked

private def box27686_5_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram186_right.bind (run row27686Orientation.signs 15 0x9810809491749783807387a184719840983084a78173807387a1a4718471))).map Grid.toRows)
private def box27686_5_gram190_run0 : Option (Grid 12) := box27686_5_gram190_run0Rows.map Grid.ofRows
private theorem box27686_5_gram190_run0_eq : (box27686_5_gram186_right.bind (run row27686Orientation.signs 15 0x9810809491749783807387a184719840983084a78173807387a1a4718471)) = box27686_5_gram190_run0 := by decide +kernel

private theorem box27686_5_gram190_run : box27686_5_gram186_right.bind (run row27686Orientation.signs 15 0x9810809491749783807387a184719840983084a78173807387a1a4718471) = box27686_5_gram190_run0 :=
  box27686_5_gram190_run0_eq

def box27686_5_gram190 : Tree 12 := .close 15 0x9810809491749783807387a184719840983084a78173807387a1a4718471
private theorem box27686_5_gram190_checked : box27686_5_gram190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram186_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram190_run (by decide +kernel)

def box27686_5_gram186 : Tree 12 := .split 0 0x0 1 7 (-87017731008460) box27686_5_gram187 box27686_5_gram190
private theorem box27686_5_gram186_checked : box27686_5_gram186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram180_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram186_run box27686_5_gram186_left_eq box27686_5_gram186_right_eq box27686_5_gram187_checked box27686_5_gram190_checked

def box27686_5_gram180 : Tree 12 := .split 0 0x0 3 7 (-12724333488769) box27686_5_gram181 box27686_5_gram186
private theorem box27686_5_gram180_checked : box27686_5_gram180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram179_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram180_run box27686_5_gram180_left_eq box27686_5_gram180_right_eq box27686_5_gram181_checked box27686_5_gram186_checked

private def box27686_5_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram179_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_5_gram191_run0 : Option (Grid 12) := box27686_5_gram191_run0Rows.map Grid.ofRows
private theorem box27686_5_gram191_run0_eq : (box27686_5_gram179_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_5_gram191_run0 := by decide +kernel

private theorem box27686_5_gram191_run : box27686_5_gram179_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_5_gram191_run0 :=
  box27686_5_gram191_run0_eq

private def box27686_5_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram191_run0 0 0 3 7 (-12724333488769) false).map Grid.toRows)
private def box27686_5_gram191_left : Option (Grid 12) := box27686_5_gram191_leftRows.map Grid.ofRows
private theorem box27686_5_gram191_left_eq : splitChild? row27686Orientation.signs box27686_5_gram191_run0 0 0 3 7 (-12724333488769) false = box27686_5_gram191_left := by decide +kernel

private def box27686_5_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram191_run0 0 0 3 7 (-12724333488769) true).map Grid.toRows)
private def box27686_5_gram191_right : Option (Grid 12) := box27686_5_gram191_rightRows.map Grid.ofRows
private theorem box27686_5_gram191_right_eq : splitChild? row27686Orientation.signs box27686_5_gram191_run0 0 0 3 7 (-12724333488769) true = box27686_5_gram191_right := by decide +kernel

private def box27686_5_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram191_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_5_gram192_run0 : Option (Grid 12) := box27686_5_gram192_run0Rows.map Grid.ofRows
private theorem box27686_5_gram192_run0_eq : (box27686_5_gram191_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_5_gram192_run0 := by decide +kernel

private theorem box27686_5_gram192_run : box27686_5_gram191_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_5_gram192_run0 :=
  box27686_5_gram192_run0_eq

private def box27686_5_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram192_run0 0 0 1 7 (-87017731008460) false).map Grid.toRows)
private def box27686_5_gram192_left : Option (Grid 12) := box27686_5_gram192_leftRows.map Grid.ofRows
private theorem box27686_5_gram192_left_eq : splitChild? row27686Orientation.signs box27686_5_gram192_run0 0 0 1 7 (-87017731008460) false = box27686_5_gram192_left := by decide +kernel

private def box27686_5_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram192_run0 0 0 1 7 (-87017731008460) true).map Grid.toRows)
private def box27686_5_gram192_right : Option (Grid 12) := box27686_5_gram192_rightRows.map Grid.ofRows
private theorem box27686_5_gram192_right_eq : splitChild? row27686Orientation.signs box27686_5_gram192_run0 0 0 1 7 (-87017731008460) true = box27686_5_gram192_right := by decide +kernel

private def box27686_5_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram192_left.bind (run row27686Orientation.signs 19 0x9831a98391739831974087a3a371974173414031914343714375a974a4715471974197317031))).map Grid.toRows)
private def box27686_5_gram193_run0 : Option (Grid 12) := box27686_5_gram193_run0Rows.map Grid.ofRows
private theorem box27686_5_gram193_run0_eq : (box27686_5_gram192_left.bind (run row27686Orientation.signs 19 0x9831a98391739831974087a3a371974173414031914343714375a974a4715471974197317031)) = box27686_5_gram193_run0 := by decide +kernel

private theorem box27686_5_gram193_run : box27686_5_gram192_left.bind (run row27686Orientation.signs 19 0x9831a98391739831974087a3a371974173414031914343714375a974a4715471974197317031) = box27686_5_gram193_run0 :=
  box27686_5_gram193_run0_eq

private def box27686_5_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram193_run0 0 0 1 10 (87017731008459) false).map Grid.toRows)
private def box27686_5_gram193_left : Option (Grid 12) := box27686_5_gram193_leftRows.map Grid.ofRows
private theorem box27686_5_gram193_left_eq : splitChild? row27686Orientation.signs box27686_5_gram193_run0 0 0 1 10 (87017731008459) false = box27686_5_gram193_left := by decide +kernel

private def box27686_5_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram193_run0 0 0 1 10 (87017731008459) true).map Grid.toRows)
private def box27686_5_gram193_right : Option (Grid 12) := box27686_5_gram193_rightRows.map Grid.ofRows
private theorem box27686_5_gram193_right_eq : splitChild? row27686Orientation.signs box27686_5_gram193_run0 0 0 1 10 (87017731008459) true = box27686_5_gram193_right := by decide +kernel

private def box27686_5_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram193_left.bind (run row27686Orientation.signs 5 0x8174849398a187a1a971))).map Grid.toRows)
private def box27686_5_gram194_run0 : Option (Grid 12) := box27686_5_gram194_run0Rows.map Grid.ofRows
private theorem box27686_5_gram194_run0_eq : (box27686_5_gram193_left.bind (run row27686Orientation.signs 5 0x8174849398a187a1a971)) = box27686_5_gram194_run0 := by decide +kernel

private theorem box27686_5_gram194_run : box27686_5_gram193_left.bind (run row27686Orientation.signs 5 0x8174849398a187a1a971) = box27686_5_gram194_run0 :=
  box27686_5_gram194_run0_eq

def box27686_5_gram194 : Tree 12 := .close 5 0x8174849398a187a1a971
private theorem box27686_5_gram194_checked : box27686_5_gram194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram193_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram194_run (by decide +kernel)

private def box27686_5_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram193_right.bind (run row27686Orientation.signs 6 0x8174849387a19871817387a1))).map Grid.toRows)
private def box27686_5_gram195_run0 : Option (Grid 12) := box27686_5_gram195_run0Rows.map Grid.ofRows
private theorem box27686_5_gram195_run0_eq : (box27686_5_gram193_right.bind (run row27686Orientation.signs 6 0x8174849387a19871817387a1)) = box27686_5_gram195_run0 := by decide +kernel

private theorem box27686_5_gram195_run : box27686_5_gram193_right.bind (run row27686Orientation.signs 6 0x8174849387a19871817387a1) = box27686_5_gram195_run0 :=
  box27686_5_gram195_run0_eq

def box27686_5_gram195 : Tree 12 := .close 6 0x8174849387a19871817387a1
private theorem box27686_5_gram195_checked : box27686_5_gram195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram193_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram195_run (by decide +kernel)

def box27686_5_gram193 : Tree 12 := .split 19 0x9831a98391739831974087a3a371974173414031914343714375a974a4715471974197317031 1 10 (87017731008459) box27686_5_gram194 box27686_5_gram195
private theorem box27686_5_gram193_checked : box27686_5_gram193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram192_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram193_run box27686_5_gram193_left_eq box27686_5_gram193_right_eq box27686_5_gram194_checked box27686_5_gram195_checked

private def box27686_5_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram192_right.bind (run row27686Orientation.signs 32 0x536253716320321063b996b8b398718475a352a39873a2732173967287a18621974021303210a387a187709471849783928390839873827381732173703287a1809184719741874191402130321091749783908398738173217387a180919741874121303210917484939783817321738073703287a184718741984091402130321084938173217387a1987184719741403121303210847381732173914387a1537143712130321043a787a375a3217375a1a471a3719731))).map Grid.toRows)
private def box27686_5_gram196_run0 : Option (Grid 12) := box27686_5_gram196_run0Rows.map Grid.ofRows
private theorem box27686_5_gram196_run0_eq : (box27686_5_gram192_right.bind (run row27686Orientation.signs 32 0x536253716320321063b996b8b398718475a352a39873a2732173967287a18621974021303210a387a187709471849783928390839873827381732173703287a1809184719741874191402130321091749783908398738173217387a180919741874121303210917484939783817321738073703287a184718741984091402130321084938173217387a1987184719741403121303210847381732173914387a1537143712130321043a787a375a3217375a1a471a3719731)) = box27686_5_gram196_run0 := by decide +kernel

private def box27686_5_gram196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram196_run0.bind (run row27686Orientation.signs 32 0x536253716320321063b996b8b398718475a352a39873a2732173967287a18621974021303210a387a187709471849783928390839873827381732173703287a1809184719741874191402130321091749783908398738173217387a180919741874121303210917484939783817321738073703287a18471))).map Grid.toRows)
private def box27686_5_gram196_run32 : Option (Grid 12) := box27686_5_gram196_run32Rows.map Grid.ofRows
private theorem box27686_5_gram196_run32_eq : (box27686_5_gram196_run0.bind (run row27686Orientation.signs 32 0x536253716320321063b996b8b398718475a352a39873a2732173967287a18621974021303210a387a187709471849783928390839873827381732173703287a1809184719741874191402130321091749783908398738173217387a180919741874121303210917484939783817321738073703287a18471)) = box27686_5_gram196_run32 := by decide +kernel

private def box27686_5_gram196_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram196_run32.bind (run row27686Orientation.signs 28 0x536253716320321063b996b8b398718475a352a39873a2732173967287a18621974021303210a387a1877094718497839283908398738273))).map Grid.toRows)
private def box27686_5_gram196_run64 : Option (Grid 12) := box27686_5_gram196_run64Rows.map Grid.ofRows
private theorem box27686_5_gram196_run64_eq : (box27686_5_gram196_run32.bind (run row27686Orientation.signs 28 0x536253716320321063b996b8b398718475a352a39873a2732173967287a18621974021303210a387a1877094718497839283908398738273)) = box27686_5_gram196_run64 := by decide +kernel

private theorem box27686_5_gram196_run : box27686_5_gram192_right.bind (run row27686Orientation.signs 92 0x536253716320321063b996b8b398718475a352a39873a2732173967287a18621974021303210a387a187709471849783928390839873827381732173703287a1809184719741874191402130321091749783908398738173217387a180919741874121303210917484939783817321738073703287a184718741984091402130321084938173217387a1987184719741403121303210847381732173914387a1537143712130321043a787a375a3217375a1a471a3719731) = box27686_5_gram196_run64 :=
  run_from_eq row27686Orientation.signs 32 60 0x536253716320321063b996b8b398718475a352a39873a2732173967287a18621974021303210a387a187709471849783928390839873827381732173703287a1809184719741874191402130321091749783908398738173217387a180919741874121303210917484939783817321738073703287a184718741984091402130321084938173217387a1987184719741403121303210847381732173914387a1537143712130321043a787a375a3217375a1a471a3719731 box27686_5_gram196_run0_eq (run_from_eq row27686Orientation.signs 32 28 0x536253716320321063b996b8b398718475a352a39873a2732173967287a18621974021303210a387a187709471849783928390839873827381732173703287a1809184719741874191402130321091749783908398738173217387a180919741874121303210917484939783817321738073703287a18471 box27686_5_gram196_run32_eq (box27686_5_gram196_run64_eq))

def box27686_5_gram196 : Tree 12 := .close 92 0x536253716320321063b996b8b398718475a352a39873a2732173967287a18621974021303210a387a187709471849783928390839873827381732173703287a1809184719741874191402130321091749783908398738173217387a180919741874121303210917484939783817321738073703287a184718741984091402130321084938173217387a1987184719741403121303210847381732173914387a1537143712130321043a787a375a3217375a1a471a3719731
private theorem box27686_5_gram196_checked : box27686_5_gram196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram192_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram196_run (by decide +kernel)

def box27686_5_gram192 : Tree 12 := .split 2 0x32707031 1 7 (-87017731008460) box27686_5_gram193 box27686_5_gram196
private theorem box27686_5_gram192_checked : box27686_5_gram192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram191_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram192_run box27686_5_gram192_left_eq box27686_5_gram192_right_eq box27686_5_gram193_checked box27686_5_gram196_checked

private theorem box27686_5_gram197_run : box27686_5_gram191_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram191_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram191_right

private def box27686_5_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram191_right 0 0 1 7 (-87017731008460) false).map Grid.toRows)
private def box27686_5_gram197_left : Option (Grid 12) := box27686_5_gram197_leftRows.map Grid.ofRows
private theorem box27686_5_gram197_left_eq : splitChild? row27686Orientation.signs box27686_5_gram191_right 0 0 1 7 (-87017731008460) false = box27686_5_gram197_left := by decide +kernel

private def box27686_5_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram191_right 0 0 1 7 (-87017731008460) true).map Grid.toRows)
private def box27686_5_gram197_right : Option (Grid 12) := box27686_5_gram197_rightRows.map Grid.ofRows
private theorem box27686_5_gram197_right_eq : splitChild? row27686Orientation.signs box27686_5_gram191_right 0 0 1 7 (-87017731008460) true = box27686_5_gram197_right := by decide +kernel

private def box27686_5_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram197_left.bind (run row27686Orientation.signs 9 0x84939831403191434371437575a154717031))).map Grid.toRows)
private def box27686_5_gram198_run0 : Option (Grid 12) := box27686_5_gram198_run0Rows.map Grid.ofRows
private theorem box27686_5_gram198_run0_eq : (box27686_5_gram197_left.bind (run row27686Orientation.signs 9 0x84939831403191434371437575a154717031)) = box27686_5_gram198_run0 := by decide +kernel

private theorem box27686_5_gram198_run : box27686_5_gram197_left.bind (run row27686Orientation.signs 9 0x84939831403191434371437575a154717031) = box27686_5_gram198_run0 :=
  box27686_5_gram198_run0_eq

private def box27686_5_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram198_run0 0 0 1 10 (87017731008459) false).map Grid.toRows)
private def box27686_5_gram198_left : Option (Grid 12) := box27686_5_gram198_leftRows.map Grid.ofRows
private theorem box27686_5_gram198_left_eq : splitChild? row27686Orientation.signs box27686_5_gram198_run0 0 0 1 10 (87017731008459) false = box27686_5_gram198_left := by decide +kernel

private def box27686_5_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram198_run0 0 0 1 10 (87017731008459) true).map Grid.toRows)
private def box27686_5_gram198_right : Option (Grid 12) := box27686_5_gram198_rightRows.map Grid.ofRows
private theorem box27686_5_gram198_right_eq : splitChild? row27686Orientation.signs box27686_5_gram198_run0 0 0 1 10 (87017731008459) true = box27686_5_gram198_right := by decide +kernel

private def box27686_5_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram198_left.bind (run row27686Orientation.signs 10 0x87418490984084a78173807387a187a3a471a371))).map Grid.toRows)
private def box27686_5_gram199_run0 : Option (Grid 12) := box27686_5_gram199_run0Rows.map Grid.ofRows
private theorem box27686_5_gram199_run0_eq : (box27686_5_gram198_left.bind (run row27686Orientation.signs 10 0x87418490984084a78173807387a187a3a471a371)) = box27686_5_gram199_run0 := by decide +kernel

private theorem box27686_5_gram199_run : box27686_5_gram198_left.bind (run row27686Orientation.signs 10 0x87418490984084a78173807387a187a3a471a371) = box27686_5_gram199_run0 :=
  box27686_5_gram199_run0_eq

def box27686_5_gram199 : Tree 12 := .close 10 0x87418490984084a78173807387a187a3a471a371
private theorem box27686_5_gram199_checked : box27686_5_gram199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram198_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram199_run (by decide +kernel)

private def box27686_5_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram198_right.bind (run row27686Orientation.signs 19 0xa1848174849387a1a48184718490984084a585738173807387a1537187a375a154a1a471a371))).map Grid.toRows)
private def box27686_5_gram200_run0 : Option (Grid 12) := box27686_5_gram200_run0Rows.map Grid.ofRows
private theorem box27686_5_gram200_run0_eq : (box27686_5_gram198_right.bind (run row27686Orientation.signs 19 0xa1848174849387a1a48184718490984084a585738173807387a1537187a375a154a1a471a371)) = box27686_5_gram200_run0 := by decide +kernel

private theorem box27686_5_gram200_run : box27686_5_gram198_right.bind (run row27686Orientation.signs 19 0xa1848174849387a1a48184718490984084a585738173807387a1537187a375a154a1a471a371) = box27686_5_gram200_run0 :=
  box27686_5_gram200_run0_eq

def box27686_5_gram200 : Tree 12 := .close 19 0xa1848174849387a1a48184718490984084a585738173807387a1537187a375a154a1a471a371
private theorem box27686_5_gram200_checked : box27686_5_gram200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram198_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram200_run (by decide +kernel)

def box27686_5_gram198 : Tree 12 := .split 9 0x84939831403191434371437575a154717031 1 10 (87017731008459) box27686_5_gram199 box27686_5_gram200
private theorem box27686_5_gram198_checked : box27686_5_gram198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram197_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram198_run box27686_5_gram198_left_eq box27686_5_gram198_right_eq box27686_5_gram199_checked box27686_5_gram200_checked

private def box27686_5_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram197_right.bind (run row27686Orientation.signs 5 0x327087a38471a3717031))).map Grid.toRows)
private def box27686_5_gram201_run0 : Option (Grid 12) := box27686_5_gram201_run0Rows.map Grid.ofRows
private theorem box27686_5_gram201_run0_eq : (box27686_5_gram197_right.bind (run row27686Orientation.signs 5 0x327087a38471a3717031)) = box27686_5_gram201_run0 := by decide +kernel

private theorem box27686_5_gram201_run : box27686_5_gram197_right.bind (run row27686Orientation.signs 5 0x327087a38471a3717031) = box27686_5_gram201_run0 :=
  box27686_5_gram201_run0_eq

private def box27686_5_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram201_run0 0 0 1 10 (87017731008459) false).map Grid.toRows)
private def box27686_5_gram201_left : Option (Grid 12) := box27686_5_gram201_leftRows.map Grid.ofRows
private theorem box27686_5_gram201_left_eq : splitChild? row27686Orientation.signs box27686_5_gram201_run0 0 0 1 10 (87017731008459) false = box27686_5_gram201_left := by decide +kernel

private def box27686_5_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram201_run0 0 0 1 10 (87017731008459) true).map Grid.toRows)
private def box27686_5_gram201_right : Option (Grid 12) := box27686_5_gram201_rightRows.map Grid.ofRows
private theorem box27686_5_gram201_right_eq : splitChild? row27686Orientation.signs box27686_5_gram201_run0 0 0 1 10 (87017731008459) true = box27686_5_gram201_right := by decide +kernel

private def box27686_5_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram201_left.bind (run row27686Orientation.signs 23 0x8741849098104098809490849174849397838173807387a184a19840983084a743758173807387a175a154a1a471))).map Grid.toRows)
private def box27686_5_gram202_run0 : Option (Grid 12) := box27686_5_gram202_run0Rows.map Grid.ofRows
private theorem box27686_5_gram202_run0_eq : (box27686_5_gram201_left.bind (run row27686Orientation.signs 23 0x8741849098104098809490849174849397838173807387a184a19840983084a743758173807387a175a154a1a471)) = box27686_5_gram202_run0 := by decide +kernel

private theorem box27686_5_gram202_run : box27686_5_gram201_left.bind (run row27686Orientation.signs 23 0x8741849098104098809490849174849397838173807387a184a19840983084a743758173807387a175a154a1a471) = box27686_5_gram202_run0 :=
  box27686_5_gram202_run0_eq

def box27686_5_gram202 : Tree 12 := .close 23 0x8741849098104098809490849174849397838173807387a184a19840983084a743758173807387a175a154a1a471
private theorem box27686_5_gram202_checked : box27686_5_gram202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram201_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram202_run (by decide +kernel)

private def box27686_5_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram201_right.bind (run row27686Orientation.signs 32 0xb265b573b2735273b75375a1b781537187413210b398b198b794718481748493b1939873217343919731213032109174978387a19741213098103210917497838173217380739853954387a185a185715371437195414375817387a175a154a1a471))).map Grid.toRows)
private def box27686_5_gram203_run0 : Option (Grid 12) := box27686_5_gram203_run0Rows.map Grid.ofRows
private theorem box27686_5_gram203_run0_eq : (box27686_5_gram201_right.bind (run row27686Orientation.signs 32 0xb265b573b2735273b75375a1b781537187413210b398b198b794718481748493b1939873217343919731213032109174978387a19741213098103210917497838173217380739853954387a185a185715371437195414375817387a175a154a1a471)) = box27686_5_gram203_run0 := by decide +kernel

private def box27686_5_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram203_run0.bind (run row27686Orientation.signs 17 0xb265b573b2735273b75375a1b781537187413210b398b198b794718481748493b193))).map Grid.toRows)
private def box27686_5_gram203_run32 : Option (Grid 12) := box27686_5_gram203_run32Rows.map Grid.ofRows
private theorem box27686_5_gram203_run32_eq : (box27686_5_gram203_run0.bind (run row27686Orientation.signs 17 0xb265b573b2735273b75375a1b781537187413210b398b198b794718481748493b193)) = box27686_5_gram203_run32 := by decide +kernel

private theorem box27686_5_gram203_run : box27686_5_gram201_right.bind (run row27686Orientation.signs 49 0xb265b573b2735273b75375a1b781537187413210b398b198b794718481748493b1939873217343919731213032109174978387a19741213098103210917497838173217380739853954387a185a185715371437195414375817387a175a154a1a471) = box27686_5_gram203_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xb265b573b2735273b75375a1b781537187413210b398b198b794718481748493b1939873217343919731213032109174978387a19741213098103210917497838173217380739853954387a185a185715371437195414375817387a175a154a1a471 box27686_5_gram203_run0_eq (box27686_5_gram203_run32_eq)

def box27686_5_gram203 : Tree 12 := .close 49 0xb265b573b2735273b75375a1b781537187413210b398b198b794718481748493b1939873217343919731213032109174978387a19741213098103210917497838173217380739853954387a185a185715371437195414375817387a175a154a1a471
private theorem box27686_5_gram203_checked : box27686_5_gram203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram201_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram203_run (by decide +kernel)

def box27686_5_gram201 : Tree 12 := .split 5 0x327087a38471a3717031 1 10 (87017731008459) box27686_5_gram202 box27686_5_gram203
private theorem box27686_5_gram201_checked : box27686_5_gram201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram197_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram201_run box27686_5_gram201_left_eq box27686_5_gram201_right_eq box27686_5_gram202_checked box27686_5_gram203_checked

def box27686_5_gram197 : Tree 12 := .split 0 0x0 1 7 (-87017731008460) box27686_5_gram198 box27686_5_gram201
private theorem box27686_5_gram197_checked : box27686_5_gram197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram191_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram197_run box27686_5_gram197_left_eq box27686_5_gram197_right_eq box27686_5_gram198_checked box27686_5_gram201_checked

def box27686_5_gram191 : Tree 12 := .split 1 0x75a1 3 7 (-12724333488769) box27686_5_gram192 box27686_5_gram197
private theorem box27686_5_gram191_checked : box27686_5_gram191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram179_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram191_run box27686_5_gram191_left_eq box27686_5_gram191_right_eq box27686_5_gram192_checked box27686_5_gram197_checked

def box27686_5_gram179 : Tree 12 := .split 0 0x0 1 10 (63442039038289) box27686_5_gram180 box27686_5_gram191
private theorem box27686_5_gram179_checked : box27686_5_gram179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram178_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram179_run box27686_5_gram179_left_eq box27686_5_gram179_right_eq box27686_5_gram180_checked box27686_5_gram191_checked

private def box27686_5_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram178_right.bind (run row27686Orientation.signs 26 0x2130321021737132703273212130321021303210a2732173732121303210217373212130321021732130321021733270a3717031))).map Grid.toRows)
private def box27686_5_gram204_run0 : Option (Grid 12) := box27686_5_gram204_run0Rows.map Grid.ofRows
private theorem box27686_5_gram204_run0_eq : (box27686_5_gram178_right.bind (run row27686Orientation.signs 26 0x2130321021737132703273212130321021303210a2732173732121303210217373212130321021732130321021733270a3717031)) = box27686_5_gram204_run0 := by decide +kernel

private theorem box27686_5_gram204_run : box27686_5_gram178_right.bind (run row27686Orientation.signs 26 0x2130321021737132703273212130321021303210a2732173732121303210217373212130321021732130321021733270a3717031) = box27686_5_gram204_run0 :=
  box27686_5_gram204_run0_eq

private def box27686_5_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram204_run0 0 0 1 10 (63442039038289) false).map Grid.toRows)
private def box27686_5_gram204_left : Option (Grid 12) := box27686_5_gram204_leftRows.map Grid.ofRows
private theorem box27686_5_gram204_left_eq : splitChild? row27686Orientation.signs box27686_5_gram204_run0 0 0 1 10 (63442039038289) false = box27686_5_gram204_left := by decide +kernel

private def box27686_5_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram204_run0 0 0 1 10 (63442039038289) true).map Grid.toRows)
private def box27686_5_gram204_right : Option (Grid 12) := box27686_5_gram204_rightRows.map Grid.ofRows
private theorem box27686_5_gram204_right_eq : splitChild? row27686Orientation.signs box27686_5_gram204_run0 0 0 1 10 (63442039038289) true = box27686_5_gram204_right := by decide +kernel

private def box27686_5_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram204_left.bind (run row27686Orientation.signs 32 0xa871874184908190981040878094718490849174849397838073713287a140818471437197417321918098402130321084a791748493978381732173807343729832713287a182a142a1a471a271823170317321923021303210))).map Grid.toRows)
private def box27686_5_gram205_run0 : Option (Grid 12) := box27686_5_gram205_run0Rows.map Grid.ofRows
private theorem box27686_5_gram205_run0_eq : (box27686_5_gram204_left.bind (run row27686Orientation.signs 32 0xa871874184908190981040878094718490849174849397838073713287a140818471437197417321918098402130321084a791748493978381732173807343729832713287a182a142a1a471a271823170317321923021303210)) = box27686_5_gram205_run0 := by decide +kernel

private def box27686_5_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram205_run0.bind (run row27686Orientation.signs 13 0xa871874184908190981040878094718490849174849397838073))).map Grid.toRows)
private def box27686_5_gram205_run32 : Option (Grid 12) := box27686_5_gram205_run32Rows.map Grid.ofRows
private theorem box27686_5_gram205_run32_eq : (box27686_5_gram205_run0.bind (run row27686Orientation.signs 13 0xa871874184908190981040878094718490849174849397838073)) = box27686_5_gram205_run32 := by decide +kernel

private theorem box27686_5_gram205_run : box27686_5_gram204_left.bind (run row27686Orientation.signs 45 0xa871874184908190981040878094718490849174849397838073713287a140818471437197417321918098402130321084a791748493978381732173807343729832713287a182a142a1a471a271823170317321923021303210) = box27686_5_gram205_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xa871874184908190981040878094718490849174849397838073713287a140818471437197417321918098402130321084a791748493978381732173807343729832713287a182a142a1a471a271823170317321923021303210 box27686_5_gram205_run0_eq (box27686_5_gram205_run32_eq)

def box27686_5_gram205 : Tree 12 := .close 45 0xa871874184908190981040878094718490849174849397838073713287a140818471437197417321918098402130321084a791748493978381732173807343729832713287a182a142a1a471a271823170317321923021303210
private theorem box27686_5_gram205_checked : box27686_5_gram205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram204_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram205_run (by decide +kernel)

private def box27686_5_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram204_right.bind (run row27686Orientation.signs 32 0x719661759174978361737563763287a19671973163b996b8b398619761a5917497838173a632763287a186219840823063b996b8b39884939083827381737132803287a175a18091847153714371a271874197314031862173219840914021303210917475a38493978382738173217363727132803287a18471a37153714371973140317321984021303210827381732173807387a175a18471817391438432713287a12130321082738173217387a14371703173212130321087a321734372713242a1a471a371a2714231732121303210))).map Grid.toRows)
private def box27686_5_gram206_run0 : Option (Grid 12) := box27686_5_gram206_run0Rows.map Grid.ofRows
private theorem box27686_5_gram206_run0_eq : (box27686_5_gram204_right.bind (run row27686Orientation.signs 32 0x719661759174978361737563763287a19671973163b996b8b398619761a5917497838173a632763287a186219840823063b996b8b39884939083827381737132803287a175a18091847153714371a271874197314031862173219840914021303210917475a38493978382738173217363727132803287a18471a37153714371973140317321984021303210827381732173807387a175a18471817391438432713287a12130321082738173217387a14371703173212130321087a321734372713242a1a471a371a2714231732121303210)) = box27686_5_gram206_run0 := by decide +kernel

private def box27686_5_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram206_run0.bind (run row27686Orientation.signs 32 0x719661759174978361737563763287a19671973163b996b8b398619761a5917497838173a632763287a186219840823063b996b8b39884939083827381737132803287a175a18091847153714371a271874197314031862173219840914021303210917475a38493978382738173217363727132803287a18471a37153714371973140317321984021303210827381732173))).map Grid.toRows)
private def box27686_5_gram206_run32 : Option (Grid 12) := box27686_5_gram206_run32Rows.map Grid.ofRows
private theorem box27686_5_gram206_run32_eq : (box27686_5_gram206_run0.bind (run row27686Orientation.signs 32 0x719661759174978361737563763287a19671973163b996b8b398619761a5917497838173a632763287a186219840823063b996b8b39884939083827381737132803287a175a18091847153714371a271874197314031862173219840914021303210917475a38493978382738173217363727132803287a18471a37153714371973140317321984021303210827381732173)) = box27686_5_gram206_run32 := by decide +kernel

private def box27686_5_gram206_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram206_run32.bind (run row27686Orientation.signs 32 0x719661759174978361737563763287a19671973163b996b8b398619761a5917497838173a632763287a186219840823063b996b8b39884939083827381737132803287a175a18091847153714371a2718741))).map Grid.toRows)
private def box27686_5_gram206_run64 : Option (Grid 12) := box27686_5_gram206_run64Rows.map Grid.ofRows
private theorem box27686_5_gram206_run64_eq : (box27686_5_gram206_run32.bind (run row27686Orientation.signs 32 0x719661759174978361737563763287a19671973163b996b8b398619761a5917497838173a632763287a186219840823063b996b8b39884939083827381737132803287a175a18091847153714371a2718741)) = box27686_5_gram206_run64 := by decide +kernel

private def box27686_5_gram206_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram206_run64.bind (run row27686Orientation.signs 9 0x719661759174978361737563763287a19671))).map Grid.toRows)
private def box27686_5_gram206_run96 : Option (Grid 12) := box27686_5_gram206_run96Rows.map Grid.ofRows
private theorem box27686_5_gram206_run96_eq : (box27686_5_gram206_run64.bind (run row27686Orientation.signs 9 0x719661759174978361737563763287a19671)) = box27686_5_gram206_run96 := by decide +kernel

private theorem box27686_5_gram206_run : box27686_5_gram204_right.bind (run row27686Orientation.signs 105 0x719661759174978361737563763287a19671973163b996b8b398619761a5917497838173a632763287a186219840823063b996b8b39884939083827381737132803287a175a18091847153714371a271874197314031862173219840914021303210917475a38493978382738173217363727132803287a18471a37153714371973140317321984021303210827381732173807387a175a18471817391438432713287a12130321082738173217387a14371703173212130321087a321734372713242a1a471a371a2714231732121303210) = box27686_5_gram206_run96 :=
  run_from_eq row27686Orientation.signs 32 73 0x719661759174978361737563763287a19671973163b996b8b398619761a5917497838173a632763287a186219840823063b996b8b39884939083827381737132803287a175a18091847153714371a271874197314031862173219840914021303210917475a38493978382738173217363727132803287a18471a37153714371973140317321984021303210827381732173807387a175a18471817391438432713287a12130321082738173217387a14371703173212130321087a321734372713242a1a471a371a2714231732121303210 box27686_5_gram206_run0_eq (run_from_eq row27686Orientation.signs 32 41 0x719661759174978361737563763287a19671973163b996b8b398619761a5917497838173a632763287a186219840823063b996b8b39884939083827381737132803287a175a18091847153714371a271874197314031862173219840914021303210917475a38493978382738173217363727132803287a18471a37153714371973140317321984021303210827381732173 box27686_5_gram206_run32_eq (run_from_eq row27686Orientation.signs 32 9 0x719661759174978361737563763287a19671973163b996b8b398619761a5917497838173a632763287a186219840823063b996b8b39884939083827381737132803287a175a18091847153714371a2718741 box27686_5_gram206_run64_eq (box27686_5_gram206_run96_eq)))

def box27686_5_gram206 : Tree 12 := .close 105 0x719661759174978361737563763287a19671973163b996b8b398619761a5917497838173a632763287a186219840823063b996b8b39884939083827381737132803287a175a18091847153714371a271874197314031862173219840914021303210917475a38493978382738173217363727132803287a18471a37153714371973140317321984021303210827381732173807387a175a18471817391438432713287a12130321082738173217387a14371703173212130321087a321734372713242a1a471a371a2714231732121303210
private theorem box27686_5_gram206_checked : box27686_5_gram206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram204_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram206_run (by decide +kernel)

def box27686_5_gram204 : Tree 12 := .split 26 0x2130321021737132703273212130321021303210a2732173732121303210217373212130321021732130321021733270a3717031 1 10 (63442039038289) box27686_5_gram205 box27686_5_gram206
private theorem box27686_5_gram204_checked : box27686_5_gram204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram178_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram204_run box27686_5_gram204_left_eq box27686_5_gram204_right_eq box27686_5_gram205_checked box27686_5_gram206_checked

def box27686_5_gram178 : Tree 12 := .split 1 0x7032 1 7 (-63442039038289) box27686_5_gram179 box27686_5_gram204
private theorem box27686_5_gram178_checked : box27686_5_gram178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram162_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram178_run box27686_5_gram178_left_eq box27686_5_gram178_right_eq box27686_5_gram179_checked box27686_5_gram204_checked

def box27686_5_gram162 : Tree 12 := .split 0 0x0 3 7 (-36904391749667) box27686_5_gram163 box27686_5_gram178
theorem box27686_5_gram162_checked : box27686_5_gram162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram161_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram162_run box27686_5_gram162_left_eq box27686_5_gram162_right_eq box27686_5_gram163_checked box27686_5_gram178_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
