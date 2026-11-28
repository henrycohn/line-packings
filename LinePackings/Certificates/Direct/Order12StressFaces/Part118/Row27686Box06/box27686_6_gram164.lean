module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_6_gram164_run : box27686_6_gram163_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram163_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram163_left

private def box27686_6_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram163_left 0 0 3 7 (-36448912969870) false).map Grid.toRows)
private def box27686_6_gram164_left : Option (Grid 12) := box27686_6_gram164_leftRows.map Grid.ofRows
private theorem box27686_6_gram164_left_eq : splitChild? row27686Orientation.signs box27686_6_gram163_left 0 0 3 7 (-36448912969870) false = box27686_6_gram164_left := by decide +kernel

private def box27686_6_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram163_left 0 0 3 7 (-36448912969870) true).map Grid.toRows)
private def box27686_6_gram164_right : Option (Grid 12) := box27686_6_gram164_rightRows.map Grid.ofRows
private theorem box27686_6_gram164_right_eq : splitChild? row27686Orientation.signs box27686_6_gram163_left 0 0 3 7 (-36448912969870) true = box27686_6_gram164_right := by decide +kernel

private theorem box27686_6_gram165_run : box27686_6_gram164_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram164_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram164_left

private def box27686_6_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram164_left 0 0 1 7 (-63891426070676) false).map Grid.toRows)
private def box27686_6_gram165_left : Option (Grid 12) := box27686_6_gram165_leftRows.map Grid.ofRows
private theorem box27686_6_gram165_left_eq : splitChild? row27686Orientation.signs box27686_6_gram164_left 0 0 1 7 (-63891426070676) false = box27686_6_gram165_left := by decide +kernel

private def box27686_6_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram164_left 0 0 1 7 (-63891426070676) true).map Grid.toRows)
private def box27686_6_gram165_right : Option (Grid 12) := box27686_6_gram165_rightRows.map Grid.ofRows
private theorem box27686_6_gram165_right_eq : splitChild? row27686Orientation.signs box27686_6_gram164_left 0 0 1 7 (-63891426070676) true = box27686_6_gram165_right := by decide +kernel

private theorem box27686_6_gram166_run : box27686_6_gram165_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram165_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram165_left

private def box27686_6_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram165_left 0 0 1 10 (63891426070676) false).map Grid.toRows)
private def box27686_6_gram166_left : Option (Grid 12) := box27686_6_gram166_leftRows.map Grid.ofRows
private theorem box27686_6_gram166_left_eq : splitChild? row27686Orientation.signs box27686_6_gram165_left 0 0 1 10 (63891426070676) false = box27686_6_gram166_left := by decide +kernel

private def box27686_6_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram165_left 0 0 1 10 (63891426070676) true).map Grid.toRows)
private def box27686_6_gram166_right : Option (Grid 12) := box27686_6_gram166_rightRows.map Grid.ofRows
private theorem box27686_6_gram166_right_eq : splitChild? row27686Orientation.signs box27686_6_gram165_left 0 0 1 10 (63891426070676) true = box27686_6_gram166_right := by decide +kernel

private def box27686_6_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram166_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_6_gram167_run0 : Option (Grid 12) := box27686_6_gram167_run0Rows.map Grid.ofRows
private theorem box27686_6_gram167_run0_eq : (box27686_6_gram166_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_6_gram167_run0 := by decide +kernel

private theorem box27686_6_gram167_run : box27686_6_gram166_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_6_gram167_run0 :=
  box27686_6_gram167_run0_eq

private def box27686_6_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram167_run0 0 0 3 7 (-60601895148135) false).map Grid.toRows)
private def box27686_6_gram167_left : Option (Grid 12) := box27686_6_gram167_leftRows.map Grid.ofRows
private theorem box27686_6_gram167_left_eq : splitChild? row27686Orientation.signs box27686_6_gram167_run0 0 0 3 7 (-60601895148135) false = box27686_6_gram167_left := by decide +kernel

private def box27686_6_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram167_run0 0 0 3 7 (-60601895148135) true).map Grid.toRows)
private def box27686_6_gram167_right : Option (Grid 12) := box27686_6_gram167_rightRows.map Grid.ofRows
private theorem box27686_6_gram167_right_eq : splitChild? row27686Orientation.signs box27686_6_gram167_run0 0 0 3 7 (-60601895148135) true = box27686_6_gram167_right := by decide +kernel

private def box27686_6_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram167_left.bind (run row27686Orientation.signs 15 0x907497837032987197413270709491749731734143a7703287a1a3718731))).map Grid.toRows)
private def box27686_6_gram168_run0 : Option (Grid 12) := box27686_6_gram168_run0Rows.map Grid.ofRows
private theorem box27686_6_gram168_run0_eq : (box27686_6_gram167_left.bind (run row27686Orientation.signs 15 0x907497837032987197413270709491749731734143a7703287a1a3718731)) = box27686_6_gram168_run0 := by decide +kernel

private theorem box27686_6_gram168_run : box27686_6_gram167_left.bind (run row27686Orientation.signs 15 0x907497837032987197413270709491749731734143a7703287a1a3718731) = box27686_6_gram168_run0 :=
  box27686_6_gram168_run0_eq

def box27686_6_gram168 : Tree 12 := .close 15 0x907497837032987197413270709491749731734143a7703287a1a3718731
private theorem box27686_6_gram168_checked : box27686_6_gram168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram167_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram168_run (by decide +kernel)

private def box27686_6_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram167_right.bind (run row27686Orientation.signs 8 0x21303270703243913270917497317031))).map Grid.toRows)
private def box27686_6_gram169_run0 : Option (Grid 12) := box27686_6_gram169_run0Rows.map Grid.ofRows
private theorem box27686_6_gram169_run0_eq : (box27686_6_gram167_right.bind (run row27686Orientation.signs 8 0x21303270703243913270917497317031)) = box27686_6_gram169_run0 := by decide +kernel

private theorem box27686_6_gram169_run : box27686_6_gram167_right.bind (run row27686Orientation.signs 8 0x21303270703243913270917497317031) = box27686_6_gram169_run0 :=
  box27686_6_gram169_run0_eq

private def box27686_6_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram169_run0 0 0 1 7 (-87423006527693) false).map Grid.toRows)
private def box27686_6_gram169_left : Option (Grid 12) := box27686_6_gram169_leftRows.map Grid.ofRows
private theorem box27686_6_gram169_left_eq : splitChild? row27686Orientation.signs box27686_6_gram169_run0 0 0 1 7 (-87423006527693) false = box27686_6_gram169_left := by decide +kernel

private def box27686_6_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram169_run0 0 0 1 7 (-87423006527693) true).map Grid.toRows)
private def box27686_6_gram169_right : Option (Grid 12) := box27686_6_gram169_rightRows.map Grid.ofRows
private theorem box27686_6_gram169_right_eq : splitChild? row27686Orientation.signs box27686_6_gram169_run0 0 0 1 7 (-87423006527693) true = box27686_6_gram169_right := by decide +kernel

private def box27686_6_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram169_left.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_6_gram170_run0 : Option (Grid 12) := box27686_6_gram170_run0Rows.map Grid.ofRows
private theorem box27686_6_gram170_run0_eq : (box27686_6_gram169_left.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_6_gram170_run0 := by decide +kernel

private theorem box27686_6_gram170_run : box27686_6_gram169_left.bind (run row27686Orientation.signs 2 0x71434371) = box27686_6_gram170_run0 :=
  box27686_6_gram170_run0_eq

def box27686_6_gram170 : Tree 12 := .close 2 0x71434371
private theorem box27686_6_gram170_checked : box27686_6_gram170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram169_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram170_run (by decide +kernel)

private def box27686_6_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram169_right.bind (run row27686Orientation.signs 18 0x807484938073703287a14391847170319810321084a7917481732173807387a173419731))).map Grid.toRows)
private def box27686_6_gram171_run0 : Option (Grid 12) := box27686_6_gram171_run0Rows.map Grid.ofRows
private theorem box27686_6_gram171_run0_eq : (box27686_6_gram169_right.bind (run row27686Orientation.signs 18 0x807484938073703287a14391847170319810321084a7917481732173807387a173419731)) = box27686_6_gram171_run0 := by decide +kernel

private theorem box27686_6_gram171_run : box27686_6_gram169_right.bind (run row27686Orientation.signs 18 0x807484938073703287a14391847170319810321084a7917481732173807387a173419731) = box27686_6_gram171_run0 :=
  box27686_6_gram171_run0_eq

def box27686_6_gram171 : Tree 12 := .close 18 0x807484938073703287a14391847170319810321084a7917481732173807387a173419731
private theorem box27686_6_gram171_checked : box27686_6_gram171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram169_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram171_run (by decide +kernel)

def box27686_6_gram169 : Tree 12 := .split 8 0x21303270703243913270917497317031 1 7 (-87423006527693) box27686_6_gram170 box27686_6_gram171
private theorem box27686_6_gram169_checked : box27686_6_gram169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram167_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram169_run box27686_6_gram169_left_eq box27686_6_gram169_right_eq box27686_6_gram170_checked box27686_6_gram171_checked

def box27686_6_gram167 : Tree 12 := .split 1 0xa471 3 7 (-60601895148135) box27686_6_gram168 box27686_6_gram169
private theorem box27686_6_gram167_checked : box27686_6_gram167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram166_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram167_run box27686_6_gram167_left_eq box27686_6_gram167_right_eq box27686_6_gram168_checked box27686_6_gram169_checked

private def box27686_6_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram166_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_6_gram172_run0 : Option (Grid 12) := box27686_6_gram172_run0Rows.map Grid.ofRows
private theorem box27686_6_gram172_run0_eq : (box27686_6_gram166_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_6_gram172_run0 := by decide +kernel

private theorem box27686_6_gram172_run : box27686_6_gram166_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_6_gram172_run0 :=
  box27686_6_gram172_run0_eq

private def box27686_6_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram172_run0 0 0 3 7 (-60601895148135) false).map Grid.toRows)
private def box27686_6_gram172_left : Option (Grid 12) := box27686_6_gram172_leftRows.map Grid.ofRows
private theorem box27686_6_gram172_left_eq : splitChild? row27686Orientation.signs box27686_6_gram172_run0 0 0 3 7 (-60601895148135) false = box27686_6_gram172_left := by decide +kernel

private def box27686_6_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram172_run0 0 0 3 7 (-60601895148135) true).map Grid.toRows)
private def box27686_6_gram172_right : Option (Grid 12) := box27686_6_gram172_rightRows.map Grid.ofRows
private theorem box27686_6_gram172_right_eq : splitChild? row27686Orientation.signs box27686_6_gram172_run0 0 0 3 7 (-60601895148135) true = box27686_6_gram172_right := by decide +kernel

private theorem box27686_6_gram173_run : box27686_6_gram172_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram172_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram172_left

private def box27686_6_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram172_left 0 0 1 7 (-87423006527693) false).map Grid.toRows)
private def box27686_6_gram173_left : Option (Grid 12) := box27686_6_gram173_leftRows.map Grid.ofRows
private theorem box27686_6_gram173_left_eq : splitChild? row27686Orientation.signs box27686_6_gram172_left 0 0 1 7 (-87423006527693) false = box27686_6_gram173_left := by decide +kernel

private def box27686_6_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram172_left 0 0 1 7 (-87423006527693) true).map Grid.toRows)
private def box27686_6_gram173_right : Option (Grid 12) := box27686_6_gram173_rightRows.map Grid.ofRows
private theorem box27686_6_gram173_right_eq : splitChild? row27686Orientation.signs box27686_6_gram172_left 0 0 1 7 (-87423006527693) true = box27686_6_gram173_right := by decide +kernel

private def box27686_6_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram173_left.bind (run row27686Orientation.signs 4 0x7543547153714371))).map Grid.toRows)
private def box27686_6_gram174_run0 : Option (Grid 12) := box27686_6_gram174_run0Rows.map Grid.ofRows
private theorem box27686_6_gram174_run0_eq : (box27686_6_gram173_left.bind (run row27686Orientation.signs 4 0x7543547153714371)) = box27686_6_gram174_run0 := by decide +kernel

private theorem box27686_6_gram174_run : box27686_6_gram173_left.bind (run row27686Orientation.signs 4 0x7543547153714371) = box27686_6_gram174_run0 :=
  box27686_6_gram174_run0_eq

def box27686_6_gram174 : Tree 12 := .close 4 0x7543547153714371
private theorem box27686_6_gram174_checked : box27686_6_gram174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram173_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram174_run (by decide +kernel)

private def box27686_6_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram173_right.bind (run row27686Orientation.signs 6 0x754375a154a1a47143717341))).map Grid.toRows)
private def box27686_6_gram175_run0 : Option (Grid 12) := box27686_6_gram175_run0Rows.map Grid.ofRows
private theorem box27686_6_gram175_run0_eq : (box27686_6_gram173_right.bind (run row27686Orientation.signs 6 0x754375a154a1a47143717341)) = box27686_6_gram175_run0 := by decide +kernel

private theorem box27686_6_gram175_run : box27686_6_gram173_right.bind (run row27686Orientation.signs 6 0x754375a154a1a47143717341) = box27686_6_gram175_run0 :=
  box27686_6_gram175_run0_eq

def box27686_6_gram175 : Tree 12 := .close 6 0x754375a154a1a47143717341
private theorem box27686_6_gram175_checked : box27686_6_gram175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram173_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram175_run (by decide +kernel)

def box27686_6_gram173 : Tree 12 := .split 0 0x0 1 7 (-87423006527693) box27686_6_gram174 box27686_6_gram175
private theorem box27686_6_gram173_checked : box27686_6_gram173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram172_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram173_run box27686_6_gram173_left_eq box27686_6_gram173_right_eq box27686_6_gram174_checked box27686_6_gram175_checked

private def box27686_6_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram172_right.bind (run row27686Orientation.signs 3 0x439191749731))).map Grid.toRows)
private def box27686_6_gram176_run0 : Option (Grid 12) := box27686_6_gram176_run0Rows.map Grid.ofRows
private theorem box27686_6_gram176_run0_eq : (box27686_6_gram172_right.bind (run row27686Orientation.signs 3 0x439191749731)) = box27686_6_gram176_run0 := by decide +kernel

private theorem box27686_6_gram176_run : box27686_6_gram172_right.bind (run row27686Orientation.signs 3 0x439191749731) = box27686_6_gram176_run0 :=
  box27686_6_gram176_run0_eq

private def box27686_6_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram176_run0 0 0 1 7 (-87423006527693) false).map Grid.toRows)
private def box27686_6_gram176_left : Option (Grid 12) := box27686_6_gram176_leftRows.map Grid.ofRows
private theorem box27686_6_gram176_left_eq : splitChild? row27686Orientation.signs box27686_6_gram176_run0 0 0 1 7 (-87423006527693) false = box27686_6_gram176_left := by decide +kernel

private def box27686_6_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram176_run0 0 0 1 7 (-87423006527693) true).map Grid.toRows)
private def box27686_6_gram176_right : Option (Grid 12) := box27686_6_gram176_rightRows.map Grid.ofRows
private theorem box27686_6_gram176_right_eq : splitChild? row27686Orientation.signs box27686_6_gram176_run0 0 0 1 7 (-87423006527693) true = box27686_6_gram176_right := by decide +kernel

private def box27686_6_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram176_left.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_6_gram177_run0 : Option (Grid 12) := box27686_6_gram177_run0Rows.map Grid.ofRows
private theorem box27686_6_gram177_run0_eq : (box27686_6_gram176_left.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_6_gram177_run0 := by decide +kernel

private theorem box27686_6_gram177_run : box27686_6_gram176_left.bind (run row27686Orientation.signs 2 0x71434371) = box27686_6_gram177_run0 :=
  box27686_6_gram177_run0_eq

def box27686_6_gram177 : Tree 12 := .close 2 0x71434371
private theorem box27686_6_gram177_checked : box27686_6_gram177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram176_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram177_run (by decide +kernel)

private def box27686_6_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram176_right.bind (run row27686Orientation.signs 9 0x714343717341437575a375a154a1a4715471))).map Grid.toRows)
private def box27686_6_gram178_run0 : Option (Grid 12) := box27686_6_gram178_run0Rows.map Grid.ofRows
private theorem box27686_6_gram178_run0_eq : (box27686_6_gram176_right.bind (run row27686Orientation.signs 9 0x714343717341437575a375a154a1a4715471)) = box27686_6_gram178_run0 := by decide +kernel

private theorem box27686_6_gram178_run : box27686_6_gram176_right.bind (run row27686Orientation.signs 9 0x714343717341437575a375a154a1a4715471) = box27686_6_gram178_run0 :=
  box27686_6_gram178_run0_eq

def box27686_6_gram178 : Tree 12 := .close 9 0x714343717341437575a375a154a1a4715471
private theorem box27686_6_gram178_checked : box27686_6_gram178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram176_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram178_run (by decide +kernel)

def box27686_6_gram176 : Tree 12 := .split 3 0x439191749731 1 7 (-87423006527693) box27686_6_gram177 box27686_6_gram178
private theorem box27686_6_gram176_checked : box27686_6_gram176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram172_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram176_run box27686_6_gram176_left_eq box27686_6_gram176_right_eq box27686_6_gram177_checked box27686_6_gram178_checked

def box27686_6_gram172 : Tree 12 := .split 1 0x75a1 3 7 (-60601895148135) box27686_6_gram173 box27686_6_gram176
private theorem box27686_6_gram172_checked : box27686_6_gram172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram166_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram172_run box27686_6_gram172_left_eq box27686_6_gram172_right_eq box27686_6_gram173_checked box27686_6_gram176_checked

def box27686_6_gram166 : Tree 12 := .split 0 0x0 1 10 (63891426070676) box27686_6_gram167 box27686_6_gram172
private theorem box27686_6_gram166_checked : box27686_6_gram166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram165_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram166_run box27686_6_gram166_left_eq box27686_6_gram166_right_eq box27686_6_gram167_checked box27686_6_gram172_checked

private def box27686_6_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram165_right.bind (run row27686Orientation.signs 22 0x7321213032102173327021307320703270313270732070327031732070313270732070317320703173207031))).map Grid.toRows)
private def box27686_6_gram179_run0 : Option (Grid 12) := box27686_6_gram179_run0Rows.map Grid.ofRows
private theorem box27686_6_gram179_run0_eq : (box27686_6_gram165_right.bind (run row27686Orientation.signs 22 0x7321213032102173327021307320703270313270732070327031732070313270732070317320703173207031)) = box27686_6_gram179_run0 := by decide +kernel

private theorem box27686_6_gram179_run : box27686_6_gram165_right.bind (run row27686Orientation.signs 22 0x7321213032102173327021307320703270313270732070327031732070313270732070317320703173207031) = box27686_6_gram179_run0 :=
  box27686_6_gram179_run0_eq

def box27686_6_gram179 : Tree 12 := .close 22 0x7321213032102173327021307320703270313270732070327031732070313270732070317320703173207031
private theorem box27686_6_gram179_checked : box27686_6_gram179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram165_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram179_run (by decide +kernel)

def box27686_6_gram165 : Tree 12 := .split 0 0x0 1 7 (-63891426070676) box27686_6_gram166 box27686_6_gram179
private theorem box27686_6_gram165_checked : box27686_6_gram165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram164_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram165_run box27686_6_gram165_left_eq box27686_6_gram165_right_eq box27686_6_gram166_checked box27686_6_gram179_checked

private def box27686_6_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram164_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
private def box27686_6_gram180_run0 : Option (Grid 12) := box27686_6_gram180_run0Rows.map Grid.ofRows
private theorem box27686_6_gram180_run0_eq : (box27686_6_gram164_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_6_gram180_run0 := by decide +kernel

private theorem box27686_6_gram180_run : box27686_6_gram164_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_6_gram180_run0 :=
  box27686_6_gram180_run0_eq

private def box27686_6_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram180_run0 0 0 1 7 (-63891426070676) false).map Grid.toRows)
private def box27686_6_gram180_left : Option (Grid 12) := box27686_6_gram180_leftRows.map Grid.ofRows
private theorem box27686_6_gram180_left_eq : splitChild? row27686Orientation.signs box27686_6_gram180_run0 0 0 1 7 (-63891426070676) false = box27686_6_gram180_left := by decide +kernel

private def box27686_6_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram180_run0 0 0 1 7 (-63891426070676) true).map Grid.toRows)
private def box27686_6_gram180_right : Option (Grid 12) := box27686_6_gram180_rightRows.map Grid.ofRows
private theorem box27686_6_gram180_right_eq : splitChild? row27686Orientation.signs box27686_6_gram180_run0 0 0 1 7 (-63891426070676) true = box27686_6_gram180_right := by decide +kernel

private theorem box27686_6_gram181_run : box27686_6_gram180_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram180_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram180_left

private def box27686_6_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram180_left 0 0 1 10 (63891426070676) false).map Grid.toRows)
private def box27686_6_gram181_left : Option (Grid 12) := box27686_6_gram181_leftRows.map Grid.ofRows
private theorem box27686_6_gram181_left_eq : splitChild? row27686Orientation.signs box27686_6_gram180_left 0 0 1 10 (63891426070676) false = box27686_6_gram181_left := by decide +kernel

private def box27686_6_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram180_left 0 0 1 10 (63891426070676) true).map Grid.toRows)
private def box27686_6_gram181_right : Option (Grid 12) := box27686_6_gram181_rightRows.map Grid.ofRows
private theorem box27686_6_gram181_right_eq : splitChild? row27686Orientation.signs box27686_6_gram180_left 0 0 1 10 (63891426070676) true = box27686_6_gram181_right := by decide +kernel

private theorem box27686_6_gram182_run : box27686_6_gram181_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram181_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram181_left

private def box27686_6_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram181_left 0 0 3 7 (-12295930791605) false).map Grid.toRows)
private def box27686_6_gram182_left : Option (Grid 12) := box27686_6_gram182_leftRows.map Grid.ofRows
private theorem box27686_6_gram182_left_eq : splitChild? row27686Orientation.signs box27686_6_gram181_left 0 0 3 7 (-12295930791605) false = box27686_6_gram182_left := by decide +kernel

private def box27686_6_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram181_left 0 0 3 7 (-12295930791605) true).map Grid.toRows)
private def box27686_6_gram182_right : Option (Grid 12) := box27686_6_gram182_rightRows.map Grid.ofRows
private theorem box27686_6_gram182_right_eq : splitChild? row27686Orientation.signs box27686_6_gram181_left 0 0 3 7 (-12295930791605) true = box27686_6_gram182_right := by decide +kernel

private def box27686_6_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram182_left.bind (run row27686Orientation.signs 3 0x703232707031))).map Grid.toRows)
private def box27686_6_gram183_run0 : Option (Grid 12) := box27686_6_gram183_run0Rows.map Grid.ofRows
private theorem box27686_6_gram183_run0_eq : (box27686_6_gram182_left.bind (run row27686Orientation.signs 3 0x703232707031)) = box27686_6_gram183_run0 := by decide +kernel

private theorem box27686_6_gram183_run : box27686_6_gram182_left.bind (run row27686Orientation.signs 3 0x703232707031) = box27686_6_gram183_run0 :=
  box27686_6_gram183_run0_eq

private def box27686_6_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram183_run0 0 0 1 7 (-87423006527693) false).map Grid.toRows)
private def box27686_6_gram183_left : Option (Grid 12) := box27686_6_gram183_leftRows.map Grid.ofRows
private theorem box27686_6_gram183_left_eq : splitChild? row27686Orientation.signs box27686_6_gram183_run0 0 0 1 7 (-87423006527693) false = box27686_6_gram183_left := by decide +kernel

private def box27686_6_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram183_run0 0 0 1 7 (-87423006527693) true).map Grid.toRows)
private def box27686_6_gram183_right : Option (Grid 12) := box27686_6_gram183_rightRows.map Grid.ofRows
private theorem box27686_6_gram183_right_eq : splitChild? row27686Orientation.signs box27686_6_gram183_run0 0 0 1 7 (-87423006527693) true = box27686_6_gram183_right := by decide +kernel

private def box27686_6_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram183_left.bind (run row27686Orientation.signs 12 0x917397419173974191739741917397419174847197317031))).map Grid.toRows)
private def box27686_6_gram184_run0 : Option (Grid 12) := box27686_6_gram184_run0Rows.map Grid.ofRows
private theorem box27686_6_gram184_run0_eq : (box27686_6_gram183_left.bind (run row27686Orientation.signs 12 0x917397419173974191739741917397419174847197317031)) = box27686_6_gram184_run0 := by decide +kernel

private theorem box27686_6_gram184_run : box27686_6_gram183_left.bind (run row27686Orientation.signs 12 0x917397419173974191739741917397419174847197317031) = box27686_6_gram184_run0 :=
  box27686_6_gram184_run0_eq

private def box27686_6_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram184_run0 0 0 1 10 (40359845613659) false).map Grid.toRows)
private def box27686_6_gram184_left : Option (Grid 12) := box27686_6_gram184_leftRows.map Grid.ofRows
private theorem box27686_6_gram184_left_eq : splitChild? row27686Orientation.signs box27686_6_gram184_run0 0 0 1 10 (40359845613659) false = box27686_6_gram184_left := by decide +kernel

private def box27686_6_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram184_run0 0 0 1 10 (40359845613659) true).map Grid.toRows)
private def box27686_6_gram184_right : Option (Grid 12) := box27686_6_gram184_rightRows.map Grid.ofRows
private theorem box27686_6_gram184_right_eq : splitChild? row27686Orientation.signs box27686_6_gram184_run0 0 0 1 10 (40359845613659) true = box27686_6_gram184_right := by decide +kernel

private def box27686_6_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram184_left.bind (run row27686Orientation.signs 14 0x8493847143719840981084a743a791738173807387a1a471a3719741))).map Grid.toRows)
private def box27686_6_gram185_run0 : Option (Grid 12) := box27686_6_gram185_run0Rows.map Grid.ofRows
private theorem box27686_6_gram185_run0_eq : (box27686_6_gram184_left.bind (run row27686Orientation.signs 14 0x8493847143719840981084a743a791738173807387a1a471a3719741)) = box27686_6_gram185_run0 := by decide +kernel

private theorem box27686_6_gram185_run : box27686_6_gram184_left.bind (run row27686Orientation.signs 14 0x8493847143719840981084a743a791738173807387a1a471a3719741) = box27686_6_gram185_run0 :=
  box27686_6_gram185_run0_eq

def box27686_6_gram185 : Tree 12 := .close 14 0x8493847143719840981084a743a791738173807387a1a471a3719741
private theorem box27686_6_gram185_checked : box27686_6_gram185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram184_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram185_run (by decide +kernel)

private def box27686_6_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram184_right.bind (run row27686Orientation.signs 16 0x87418490981084a7849381738073914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_6_gram186_run0 : Option (Grid 12) := box27686_6_gram186_run0Rows.map Grid.ofRows
private theorem box27686_6_gram186_run0_eq : (box27686_6_gram184_right.bind (run row27686Orientation.signs 16 0x87418490981084a7849381738073914387a14371437587a375a154a1a471a371)) = box27686_6_gram186_run0 := by decide +kernel

private theorem box27686_6_gram186_run : box27686_6_gram184_right.bind (run row27686Orientation.signs 16 0x87418490981084a7849381738073914387a14371437587a375a154a1a471a371) = box27686_6_gram186_run0 :=
  box27686_6_gram186_run0_eq

def box27686_6_gram186 : Tree 12 := .close 16 0x87418490981084a7849381738073914387a14371437587a375a154a1a471a371
private theorem box27686_6_gram186_checked : box27686_6_gram186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram184_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram186_run (by decide +kernel)

def box27686_6_gram184 : Tree 12 := .split 12 0x917397419173974191739741917397419174847197317031 1 10 (40359845613659) box27686_6_gram185 box27686_6_gram186
private theorem box27686_6_gram184_checked : box27686_6_gram184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram183_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram184_run box27686_6_gram184_left_eq box27686_6_gram184_right_eq box27686_6_gram185_checked box27686_6_gram186_checked

private def box27686_6_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram183_right.bind (run row27686Orientation.signs 32 0x80748493708380739843703287a14391809140918471874184909174849397838173807387a14381974198409810321084a7917481732173807387a1a47184719731))).map Grid.toRows)
private def box27686_6_gram187_run0 : Option (Grid 12) := box27686_6_gram187_run0Rows.map Grid.ofRows
private theorem box27686_6_gram187_run0_eq : (box27686_6_gram183_right.bind (run row27686Orientation.signs 32 0x80748493708380739843703287a14391809140918471874184909174849397838173807387a14381974198409810321084a7917481732173807387a1a47184719731)) = box27686_6_gram187_run0 := by decide +kernel

private def box27686_6_gram187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram187_run0.bind (run row27686Orientation.signs 1 0x8074))).map Grid.toRows)
private def box27686_6_gram187_run32 : Option (Grid 12) := box27686_6_gram187_run32Rows.map Grid.ofRows
private theorem box27686_6_gram187_run32_eq : (box27686_6_gram187_run0.bind (run row27686Orientation.signs 1 0x8074)) = box27686_6_gram187_run32 := by decide +kernel

private theorem box27686_6_gram187_run : box27686_6_gram183_right.bind (run row27686Orientation.signs 33 0x80748493708380739843703287a14391809140918471874184909174849397838173807387a14381974198409810321084a7917481732173807387a1a47184719731) = box27686_6_gram187_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x80748493708380739843703287a14391809140918471874184909174849397838173807387a14381974198409810321084a7917481732173807387a1a47184719731 box27686_6_gram187_run0_eq (box27686_6_gram187_run32_eq)

def box27686_6_gram187 : Tree 12 := .close 33 0x80748493708380739843703287a14391809140918471874184909174849397838173807387a14381974198409810321084a7917481732173807387a1a47184719731
private theorem box27686_6_gram187_checked : box27686_6_gram187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram183_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram187_run (by decide +kernel)

def box27686_6_gram183 : Tree 12 := .split 3 0x703232707031 1 7 (-87423006527693) box27686_6_gram184 box27686_6_gram187
private theorem box27686_6_gram183_checked : box27686_6_gram183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram182_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram183_run box27686_6_gram183_left_eq box27686_6_gram183_right_eq box27686_6_gram184_checked box27686_6_gram187_checked

private theorem box27686_6_gram188_run : box27686_6_gram182_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram182_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram182_right

private def box27686_6_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram182_right 0 0 1 7 (-87423006527693) false).map Grid.toRows)
private def box27686_6_gram188_left : Option (Grid 12) := box27686_6_gram188_leftRows.map Grid.ofRows
private theorem box27686_6_gram188_left_eq : splitChild? row27686Orientation.signs box27686_6_gram182_right 0 0 1 7 (-87423006527693) false = box27686_6_gram188_left := by decide +kernel

private def box27686_6_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram182_right 0 0 1 7 (-87423006527693) true).map Grid.toRows)
private def box27686_6_gram188_right : Option (Grid 12) := box27686_6_gram188_rightRows.map Grid.ofRows
private theorem box27686_6_gram188_right_eq : splitChild? row27686Orientation.signs box27686_6_gram182_right 0 0 1 7 (-87423006527693) true = box27686_6_gram188_right := by decide +kernel

private def box27686_6_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram188_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_6_gram189_run0 : Option (Grid 12) := box27686_6_gram189_run0Rows.map Grid.ofRows
private theorem box27686_6_gram189_run0_eq : (box27686_6_gram188_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_6_gram189_run0 := by decide +kernel

private theorem box27686_6_gram189_run : box27686_6_gram188_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_6_gram189_run0 :=
  box27686_6_gram189_run0_eq

private def box27686_6_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram189_run0 0 0 1 10 (40359845613659) false).map Grid.toRows)
private def box27686_6_gram189_left : Option (Grid 12) := box27686_6_gram189_leftRows.map Grid.ofRows
private theorem box27686_6_gram189_left_eq : splitChild? row27686Orientation.signs box27686_6_gram189_run0 0 0 1 10 (40359845613659) false = box27686_6_gram189_left := by decide +kernel

private def box27686_6_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram189_run0 0 0 1 10 (40359845613659) true).map Grid.toRows)
private def box27686_6_gram189_right : Option (Grid 12) := box27686_6_gram189_rightRows.map Grid.ofRows
private theorem box27686_6_gram189_right_eq : splitChild? row27686Orientation.signs box27686_6_gram189_run0 0 0 1 10 (40359845613659) true = box27686_6_gram189_right := by decide +kernel

private def box27686_6_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram189_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471))).map Grid.toRows)
private def box27686_6_gram190_run0 : Option (Grid 12) := box27686_6_gram190_run0Rows.map Grid.ofRows
private theorem box27686_6_gram190_run0_eq : (box27686_6_gram189_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471)) = box27686_6_gram190_run0 := by decide +kernel

private theorem box27686_6_gram190_run : box27686_6_gram189_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471) = box27686_6_gram190_run0 :=
  box27686_6_gram190_run0_eq

def box27686_6_gram190 : Tree 12 := .close 8 0x874184909840983084a7807387a1a471
private theorem box27686_6_gram190_checked : box27686_6_gram190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram189_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram190_run (by decide +kernel)

private def box27686_6_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram189_right.bind (run row27686Orientation.signs 14 0x87418490984084938473807387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_6_gram191_run0 : Option (Grid 12) := box27686_6_gram191_run0Rows.map Grid.ofRows
private theorem box27686_6_gram191_run0_eq : (box27686_6_gram189_right.bind (run row27686Orientation.signs 14 0x87418490984084938473807387a14371437587a375a154a1a471a371)) = box27686_6_gram191_run0 := by decide +kernel

private theorem box27686_6_gram191_run : box27686_6_gram189_right.bind (run row27686Orientation.signs 14 0x87418490984084938473807387a14371437587a375a154a1a471a371) = box27686_6_gram191_run0 :=
  box27686_6_gram191_run0_eq

def box27686_6_gram191 : Tree 12 := .close 14 0x87418490984084938473807387a14371437587a375a154a1a471a371
private theorem box27686_6_gram191_checked : box27686_6_gram191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram189_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram191_run (by decide +kernel)

def box27686_6_gram189 : Tree 12 := .split 2 0x84717031 1 10 (40359845613659) box27686_6_gram190 box27686_6_gram191
private theorem box27686_6_gram189_checked : box27686_6_gram189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram188_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram189_run box27686_6_gram189_left_eq box27686_6_gram189_right_eq box27686_6_gram190_checked box27686_6_gram191_checked

private def box27686_6_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram188_right.bind (run row27686Orientation.signs 15 0x9810809491749783807387a184719840983084a78173807387a1a4718471))).map Grid.toRows)
private def box27686_6_gram192_run0 : Option (Grid 12) := box27686_6_gram192_run0Rows.map Grid.ofRows
private theorem box27686_6_gram192_run0_eq : (box27686_6_gram188_right.bind (run row27686Orientation.signs 15 0x9810809491749783807387a184719840983084a78173807387a1a4718471)) = box27686_6_gram192_run0 := by decide +kernel

private theorem box27686_6_gram192_run : box27686_6_gram188_right.bind (run row27686Orientation.signs 15 0x9810809491749783807387a184719840983084a78173807387a1a4718471) = box27686_6_gram192_run0 :=
  box27686_6_gram192_run0_eq

def box27686_6_gram192 : Tree 12 := .close 15 0x9810809491749783807387a184719840983084a78173807387a1a4718471
private theorem box27686_6_gram192_checked : box27686_6_gram192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram188_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram192_run (by decide +kernel)

def box27686_6_gram188 : Tree 12 := .split 0 0x0 1 7 (-87423006527693) box27686_6_gram189 box27686_6_gram192
private theorem box27686_6_gram188_checked : box27686_6_gram188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram182_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram188_run box27686_6_gram188_left_eq box27686_6_gram188_right_eq box27686_6_gram189_checked box27686_6_gram192_checked

def box27686_6_gram182 : Tree 12 := .split 0 0x0 3 7 (-12295930791605) box27686_6_gram183 box27686_6_gram188
private theorem box27686_6_gram182_checked : box27686_6_gram182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram181_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram182_run box27686_6_gram182_left_eq box27686_6_gram182_right_eq box27686_6_gram183_checked box27686_6_gram188_checked

private def box27686_6_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram181_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_6_gram193_run0 : Option (Grid 12) := box27686_6_gram193_run0Rows.map Grid.ofRows
private theorem box27686_6_gram193_run0_eq : (box27686_6_gram181_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_6_gram193_run0 := by decide +kernel

private theorem box27686_6_gram193_run : box27686_6_gram181_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_6_gram193_run0 :=
  box27686_6_gram193_run0_eq

private def box27686_6_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram193_run0 0 0 3 7 (-12295930791605) false).map Grid.toRows)
private def box27686_6_gram193_left : Option (Grid 12) := box27686_6_gram193_leftRows.map Grid.ofRows
private theorem box27686_6_gram193_left_eq : splitChild? row27686Orientation.signs box27686_6_gram193_run0 0 0 3 7 (-12295930791605) false = box27686_6_gram193_left := by decide +kernel

private def box27686_6_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram193_run0 0 0 3 7 (-12295930791605) true).map Grid.toRows)
private def box27686_6_gram193_right : Option (Grid 12) := box27686_6_gram193_rightRows.map Grid.ofRows
private theorem box27686_6_gram193_right_eq : splitChild? row27686Orientation.signs box27686_6_gram193_run0 0 0 3 7 (-12295930791605) true = box27686_6_gram193_right := by decide +kernel

private def box27686_6_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram193_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_6_gram194_run0 : Option (Grid 12) := box27686_6_gram194_run0Rows.map Grid.ofRows
private theorem box27686_6_gram194_run0_eq : (box27686_6_gram193_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_6_gram194_run0 := by decide +kernel

private theorem box27686_6_gram194_run : box27686_6_gram193_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_6_gram194_run0 :=
  box27686_6_gram194_run0_eq

private def box27686_6_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram194_run0 0 0 1 7 (-87423006527693) false).map Grid.toRows)
private def box27686_6_gram194_left : Option (Grid 12) := box27686_6_gram194_leftRows.map Grid.ofRows
private theorem box27686_6_gram194_left_eq : splitChild? row27686Orientation.signs box27686_6_gram194_run0 0 0 1 7 (-87423006527693) false = box27686_6_gram194_left := by decide +kernel

private def box27686_6_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram194_run0 0 0 1 7 (-87423006527693) true).map Grid.toRows)
private def box27686_6_gram194_right : Option (Grid 12) := box27686_6_gram194_rightRows.map Grid.ofRows
private theorem box27686_6_gram194_right_eq : splitChild? row27686Orientation.signs box27686_6_gram194_run0 0 0 1 7 (-87423006527693) true = box27686_6_gram194_right := by decide +kernel

private def box27686_6_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram194_left.bind (run row27686Orientation.signs 16 0x8793849398319173974097417341403191434371437587a3a4715471a3717031))).map Grid.toRows)
private def box27686_6_gram195_run0 : Option (Grid 12) := box27686_6_gram195_run0Rows.map Grid.ofRows
private theorem box27686_6_gram195_run0_eq : (box27686_6_gram194_left.bind (run row27686Orientation.signs 16 0x8793849398319173974097417341403191434371437587a3a4715471a3717031)) = box27686_6_gram195_run0 := by decide +kernel

private theorem box27686_6_gram195_run : box27686_6_gram194_left.bind (run row27686Orientation.signs 16 0x8793849398319173974097417341403191434371437587a3a4715471a3717031) = box27686_6_gram195_run0 :=
  box27686_6_gram195_run0_eq

private def box27686_6_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram195_run0 0 0 1 10 (87423006527693) false).map Grid.toRows)
private def box27686_6_gram195_left : Option (Grid 12) := box27686_6_gram195_leftRows.map Grid.ofRows
private theorem box27686_6_gram195_left_eq : splitChild? row27686Orientation.signs box27686_6_gram195_run0 0 0 1 10 (87423006527693) false = box27686_6_gram195_left := by decide +kernel

private def box27686_6_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram195_run0 0 0 1 10 (87423006527693) true).map Grid.toRows)
private def box27686_6_gram195_right : Option (Grid 12) := box27686_6_gram195_rightRows.map Grid.ofRows
private theorem box27686_6_gram195_right_eq : splitChild? row27686Orientation.signs box27686_6_gram195_run0 0 0 1 10 (87423006527693) true = box27686_6_gram195_right := by decide +kernel

private def box27686_6_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram195_left.bind (run row27686Orientation.signs 9 0xa87187418490981071a881748173807387a1))).map Grid.toRows)
private def box27686_6_gram196_run0 : Option (Grid 12) := box27686_6_gram196_run0Rows.map Grid.ofRows
private theorem box27686_6_gram196_run0_eq : (box27686_6_gram195_left.bind (run row27686Orientation.signs 9 0xa87187418490981071a881748173807387a1)) = box27686_6_gram196_run0 := by decide +kernel

private theorem box27686_6_gram196_run : box27686_6_gram195_left.bind (run row27686Orientation.signs 9 0xa87187418490981071a881748173807387a1) = box27686_6_gram196_run0 :=
  box27686_6_gram196_run0_eq

def box27686_6_gram196 : Tree 12 := .close 9 0xa87187418490981071a881748173807387a1
private theorem box27686_6_gram196_checked : box27686_6_gram196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram195_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram196_run (by decide +kernel)

private def box27686_6_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram195_right.bind (run row27686Orientation.signs 10 0x81a7817487938493987387a1987187a3a371a341))).map Grid.toRows)
private def box27686_6_gram197_run0 : Option (Grid 12) := box27686_6_gram197_run0Rows.map Grid.ofRows
private theorem box27686_6_gram197_run0_eq : (box27686_6_gram195_right.bind (run row27686Orientation.signs 10 0x81a7817487938493987387a1987187a3a371a341)) = box27686_6_gram197_run0 := by decide +kernel

private theorem box27686_6_gram197_run : box27686_6_gram195_right.bind (run row27686Orientation.signs 10 0x81a7817487938493987387a1987187a3a371a341) = box27686_6_gram197_run0 :=
  box27686_6_gram197_run0_eq

def box27686_6_gram197 : Tree 12 := .close 10 0x81a7817487938493987387a1987187a3a371a341
private theorem box27686_6_gram197_checked : box27686_6_gram197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram195_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram197_run (by decide +kernel)

def box27686_6_gram195 : Tree 12 := .split 16 0x8793849398319173974097417341403191434371437587a3a4715471a3717031 1 10 (87423006527693) box27686_6_gram196 box27686_6_gram197
private theorem box27686_6_gram195_checked : box27686_6_gram195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram194_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram195_run box27686_6_gram195_left_eq box27686_6_gram195_right_eq box27686_6_gram196_checked box27686_6_gram197_checked

private def box27686_6_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram194_right.bind (run row27686Orientation.signs 32 0xb26552a3b573b273a2735263b753b781537187416320321063b8b398b198a3877184917475a3b193978398735273607287a1537186219740a387a187b794709475a39783908398738273817321738073703287a1809197418741914021303210a3879174978390838173217387a180918741984021303210917484939783817321738073703287a184718741804198402130321084938173217387a1987184719741874191402130321084939783817387a1987197414031213081732173914387a1437143a787a3a471a371))).map Grid.toRows)
private def box27686_6_gram198_run0 : Option (Grid 12) := box27686_6_gram198_run0Rows.map Grid.ofRows
private theorem box27686_6_gram198_run0_eq : (box27686_6_gram194_right.bind (run row27686Orientation.signs 32 0xb26552a3b573b273a2735263b753b781537187416320321063b8b398b198a3877184917475a3b193978398735273607287a1537186219740a387a187b794709475a39783908398738273817321738073703287a1809197418741914021303210a3879174978390838173217387a180918741984021303210917484939783817321738073703287a184718741804198402130321084938173217387a1987184719741874191402130321084939783817387a1987197414031213081732173914387a1437143a787a3a471a371)) = box27686_6_gram198_run0 := by decide +kernel

private def box27686_6_gram198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram198_run0.bind (run row27686Orientation.signs 32 0xb26552a3b573b273a2735263b753b781537187416320321063b8b398b198a3877184917475a3b193978398735273607287a1537186219740a387a187b794709475a39783908398738273817321738073703287a1809197418741914021303210a3879174978390838173217387a180918741984021303210917484939783817321738073703287a184718741))).map Grid.toRows)
private def box27686_6_gram198_run32 : Option (Grid 12) := box27686_6_gram198_run32Rows.map Grid.ofRows
private theorem box27686_6_gram198_run32_eq : (box27686_6_gram198_run0.bind (run row27686Orientation.signs 32 0xb26552a3b573b273a2735263b753b781537187416320321063b8b398b198a3877184917475a3b193978398735273607287a1537186219740a387a187b794709475a39783908398738273817321738073703287a1809197418741914021303210a3879174978390838173217387a180918741984021303210917484939783817321738073703287a184718741)) = box27686_6_gram198_run32 := by decide +kernel

private def box27686_6_gram198_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram198_run32.bind (run row27686Orientation.signs 32 0xb26552a3b573b273a2735263b753b781537187416320321063b8b398b198a3877184917475a3b193978398735273607287a1537186219740a387a187b794709475a397839083987382738173))).map Grid.toRows)
private def box27686_6_gram198_run64 : Option (Grid 12) := box27686_6_gram198_run64Rows.map Grid.ofRows
private theorem box27686_6_gram198_run64_eq : (box27686_6_gram198_run32.bind (run row27686Orientation.signs 32 0xb26552a3b573b273a2735263b753b781537187416320321063b8b398b198a3877184917475a3b193978398735273607287a1537186219740a387a187b794709475a397839083987382738173)) = box27686_6_gram198_run64 := by decide +kernel

private def box27686_6_gram198_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram198_run64.bind (run row27686Orientation.signs 6 0xb26552a3b573b273a2735263))).map Grid.toRows)
private def box27686_6_gram198_run96 : Option (Grid 12) := box27686_6_gram198_run96Rows.map Grid.ofRows
private theorem box27686_6_gram198_run96_eq : (box27686_6_gram198_run64.bind (run row27686Orientation.signs 6 0xb26552a3b573b273a2735263)) = box27686_6_gram198_run96 := by decide +kernel

private theorem box27686_6_gram198_run : box27686_6_gram194_right.bind (run row27686Orientation.signs 102 0xb26552a3b573b273a2735263b753b781537187416320321063b8b398b198a3877184917475a3b193978398735273607287a1537186219740a387a187b794709475a39783908398738273817321738073703287a1809197418741914021303210a3879174978390838173217387a180918741984021303210917484939783817321738073703287a184718741804198402130321084938173217387a1987184719741874191402130321084939783817387a1987197414031213081732173914387a1437143a787a3a471a371) = box27686_6_gram198_run96 :=
  run_from_eq row27686Orientation.signs 32 70 0xb26552a3b573b273a2735263b753b781537187416320321063b8b398b198a3877184917475a3b193978398735273607287a1537186219740a387a187b794709475a39783908398738273817321738073703287a1809197418741914021303210a3879174978390838173217387a180918741984021303210917484939783817321738073703287a184718741804198402130321084938173217387a1987184719741874191402130321084939783817387a1987197414031213081732173914387a1437143a787a3a471a371 box27686_6_gram198_run0_eq (run_from_eq row27686Orientation.signs 32 38 0xb26552a3b573b273a2735263b753b781537187416320321063b8b398b198a3877184917475a3b193978398735273607287a1537186219740a387a187b794709475a39783908398738273817321738073703287a1809197418741914021303210a3879174978390838173217387a180918741984021303210917484939783817321738073703287a184718741 box27686_6_gram198_run32_eq (run_from_eq row27686Orientation.signs 32 6 0xb26552a3b573b273a2735263b753b781537187416320321063b8b398b198a3877184917475a3b193978398735273607287a1537186219740a387a187b794709475a397839083987382738173 box27686_6_gram198_run64_eq (box27686_6_gram198_run96_eq)))

def box27686_6_gram198 : Tree 12 := .close 102 0xb26552a3b573b273a2735263b753b781537187416320321063b8b398b198a3877184917475a3b193978398735273607287a1537186219740a387a187b794709475a39783908398738273817321738073703287a1809197418741914021303210a3879174978390838173217387a180918741984021303210917484939783817321738073703287a184718741804198402130321084938173217387a1987184719741874191402130321084939783817387a1987197414031213081732173914387a1437143a787a3a471a371
private theorem box27686_6_gram198_checked : box27686_6_gram198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram194_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram198_run (by decide +kernel)

def box27686_6_gram194 : Tree 12 := .split 2 0x32707031 1 7 (-87423006527693) box27686_6_gram195 box27686_6_gram198
private theorem box27686_6_gram194_checked : box27686_6_gram194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram193_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram194_run box27686_6_gram194_left_eq box27686_6_gram194_right_eq box27686_6_gram195_checked box27686_6_gram198_checked

private theorem box27686_6_gram199_run : box27686_6_gram193_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram193_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram193_right

private def box27686_6_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram193_right 0 0 1 7 (-87423006527693) false).map Grid.toRows)
private def box27686_6_gram199_left : Option (Grid 12) := box27686_6_gram199_leftRows.map Grid.ofRows
private theorem box27686_6_gram199_left_eq : splitChild? row27686Orientation.signs box27686_6_gram193_right 0 0 1 7 (-87423006527693) false = box27686_6_gram199_left := by decide +kernel

private def box27686_6_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram193_right 0 0 1 7 (-87423006527693) true).map Grid.toRows)
private def box27686_6_gram199_right : Option (Grid 12) := box27686_6_gram199_rightRows.map Grid.ofRows
private theorem box27686_6_gram199_right_eq : splitChild? row27686Orientation.signs box27686_6_gram193_right 0 0 1 7 (-87423006527693) true = box27686_6_gram199_right := by decide +kernel

private def box27686_6_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram199_left.bind (run row27686Orientation.signs 8 0x8493974191434371437575a154717031))).map Grid.toRows)
private def box27686_6_gram200_run0 : Option (Grid 12) := box27686_6_gram200_run0Rows.map Grid.ofRows
private theorem box27686_6_gram200_run0_eq : (box27686_6_gram199_left.bind (run row27686Orientation.signs 8 0x8493974191434371437575a154717031)) = box27686_6_gram200_run0 := by decide +kernel

private theorem box27686_6_gram200_run : box27686_6_gram199_left.bind (run row27686Orientation.signs 8 0x8493974191434371437575a154717031) = box27686_6_gram200_run0 :=
  box27686_6_gram200_run0_eq

private def box27686_6_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram200_run0 0 0 1 10 (87423006527693) false).map Grid.toRows)
private def box27686_6_gram200_left : Option (Grid 12) := box27686_6_gram200_leftRows.map Grid.ofRows
private theorem box27686_6_gram200_left_eq : splitChild? row27686Orientation.signs box27686_6_gram200_run0 0 0 1 10 (87423006527693) false = box27686_6_gram200_left := by decide +kernel

private def box27686_6_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram200_run0 0 0 1 10 (87423006527693) true).map Grid.toRows)
private def box27686_6_gram200_right : Option (Grid 12) := box27686_6_gram200_rightRows.map Grid.ofRows
private theorem box27686_6_gram200_right_eq : splitChild? row27686Orientation.signs box27686_6_gram200_run0 0 0 1 10 (87423006527693) true = box27686_6_gram200_right := by decide +kernel

private def box27686_6_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram200_left.bind (run row27686Orientation.signs 10 0x87418490984084a78173807387a187a3a471a371))).map Grid.toRows)
private def box27686_6_gram201_run0 : Option (Grid 12) := box27686_6_gram201_run0Rows.map Grid.ofRows
private theorem box27686_6_gram201_run0_eq : (box27686_6_gram200_left.bind (run row27686Orientation.signs 10 0x87418490984084a78173807387a187a3a471a371)) = box27686_6_gram201_run0 := by decide +kernel

private theorem box27686_6_gram201_run : box27686_6_gram200_left.bind (run row27686Orientation.signs 10 0x87418490984084a78173807387a187a3a471a371) = box27686_6_gram201_run0 :=
  box27686_6_gram201_run0_eq

def box27686_6_gram201 : Tree 12 := .close 10 0x87418490984084a78173807387a187a3a471a371
private theorem box27686_6_gram201_checked : box27686_6_gram201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram200_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram201_run (by decide +kernel)

private def box27686_6_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram200_right.bind (run row27686Orientation.signs 10 0x97319174978387a198108173807387a187a3a371))).map Grid.toRows)
private def box27686_6_gram202_run0 : Option (Grid 12) := box27686_6_gram202_run0Rows.map Grid.ofRows
private theorem box27686_6_gram202_run0_eq : (box27686_6_gram200_right.bind (run row27686Orientation.signs 10 0x97319174978387a198108173807387a187a3a371)) = box27686_6_gram202_run0 := by decide +kernel

private theorem box27686_6_gram202_run : box27686_6_gram200_right.bind (run row27686Orientation.signs 10 0x97319174978387a198108173807387a187a3a371) = box27686_6_gram202_run0 :=
  box27686_6_gram202_run0_eq

def box27686_6_gram202 : Tree 12 := .close 10 0x97319174978387a198108173807387a187a3a371
private theorem box27686_6_gram202_checked : box27686_6_gram202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram200_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram202_run (by decide +kernel)

def box27686_6_gram200 : Tree 12 := .split 8 0x8493974191434371437575a154717031 1 10 (87423006527693) box27686_6_gram201 box27686_6_gram202
private theorem box27686_6_gram200_checked : box27686_6_gram200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram199_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram200_run box27686_6_gram200_left_eq box27686_6_gram200_right_eq box27686_6_gram201_checked box27686_6_gram202_checked

private def box27686_6_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram199_right.bind (run row27686Orientation.signs 14 0x213032102173213032102173321021732130327087a38471a3717031))).map Grid.toRows)
private def box27686_6_gram203_run0 : Option (Grid 12) := box27686_6_gram203_run0Rows.map Grid.ofRows
private theorem box27686_6_gram203_run0_eq : (box27686_6_gram199_right.bind (run row27686Orientation.signs 14 0x213032102173213032102173321021732130327087a38471a3717031)) = box27686_6_gram203_run0 := by decide +kernel

private theorem box27686_6_gram203_run : box27686_6_gram199_right.bind (run row27686Orientation.signs 14 0x213032102173213032102173321021732130327087a38471a3717031) = box27686_6_gram203_run0 :=
  box27686_6_gram203_run0_eq

private def box27686_6_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram203_run0 0 0 1 10 (87423006527693) false).map Grid.toRows)
private def box27686_6_gram203_left : Option (Grid 12) := box27686_6_gram203_leftRows.map Grid.ofRows
private theorem box27686_6_gram203_left_eq : splitChild? row27686Orientation.signs box27686_6_gram203_run0 0 0 1 10 (87423006527693) false = box27686_6_gram203_left := by decide +kernel

private def box27686_6_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram203_run0 0 0 1 10 (87423006527693) true).map Grid.toRows)
private def box27686_6_gram203_right : Option (Grid 12) := box27686_6_gram203_rightRows.map Grid.ofRows
private theorem box27686_6_gram203_right_eq : splitChild? row27686Orientation.signs box27686_6_gram203_run0 0 0 1 10 (87423006527693) true = box27686_6_gram203_right := by decide +kernel

private def box27686_6_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram203_left.bind (run row27686Orientation.signs 22 0x8741849080947184908481748493807387a184a143719840983084a7437581738073703287a175a154a1a471))).map Grid.toRows)
private def box27686_6_gram204_run0 : Option (Grid 12) := box27686_6_gram204_run0Rows.map Grid.ofRows
private theorem box27686_6_gram204_run0_eq : (box27686_6_gram203_left.bind (run row27686Orientation.signs 22 0x8741849080947184908481748493807387a184a143719840983084a7437581738073703287a175a154a1a471)) = box27686_6_gram204_run0 := by decide +kernel

private theorem box27686_6_gram204_run : box27686_6_gram203_left.bind (run row27686Orientation.signs 22 0x8741849080947184908481748493807387a184a143719840983084a7437581738073703287a175a154a1a471) = box27686_6_gram204_run0 :=
  box27686_6_gram204_run0_eq

def box27686_6_gram204 : Tree 12 := .close 22 0x8741849080947184908481748493807387a184a143719840983084a7437581738073703287a175a154a1a471
private theorem box27686_6_gram204_checked : box27686_6_gram204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram203_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram204_run (by decide +kernel)

private def box27686_6_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram203_right.bind (run row27686Orientation.signs 32 0x536253716320321063b996b8b398218771848174849398735273967287a175a143919281847153718741973186218230213098103210718491748493978382739173817321738073615287a14391809184718741914021309810321091748493978352738173217387a18471974140312130981032109174978384738173217380739853954387a185a185715471537143719541923021303210437581732173703287a175a154a1a47121303210))).map Grid.toRows)
private def box27686_6_gram205_run0 : Option (Grid 12) := box27686_6_gram205_run0Rows.map Grid.ofRows
private theorem box27686_6_gram205_run0_eq : (box27686_6_gram203_right.bind (run row27686Orientation.signs 32 0x536253716320321063b996b8b398218771848174849398735273967287a175a143919281847153718741973186218230213098103210718491748493978382739173817321738073615287a14391809184718741914021309810321091748493978352738173217387a18471974140312130981032109174978384738173217380739853954387a185a185715471537143719541923021303210437581732173703287a175a154a1a47121303210)) = box27686_6_gram205_run0 := by decide +kernel

private def box27686_6_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram205_run0.bind (run row27686Orientation.signs 32 0x536253716320321063b996b8b398218771848174849398735273967287a175a143919281847153718741973186218230213098103210718491748493978382739173817321738073615287a14391809184718741914021309810321091748493978352738173217387a184719741))).map Grid.toRows)
private def box27686_6_gram205_run32 : Option (Grid 12) := box27686_6_gram205_run32Rows.map Grid.ofRows
private theorem box27686_6_gram205_run32_eq : (box27686_6_gram205_run0.bind (run row27686Orientation.signs 32 0x536253716320321063b996b8b398218771848174849398735273967287a175a143919281847153718741973186218230213098103210718491748493978382739173817321738073615287a14391809184718741914021309810321091748493978352738173217387a184719741)) = box27686_6_gram205_run32 := by decide +kernel

private def box27686_6_gram205_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram205_run32.bind (run row27686Orientation.signs 23 0x536253716320321063b996b8b398218771848174849398735273967287a175a14391928184715371874197318621))).map Grid.toRows)
private def box27686_6_gram205_run64 : Option (Grid 12) := box27686_6_gram205_run64Rows.map Grid.ofRows
private theorem box27686_6_gram205_run64_eq : (box27686_6_gram205_run32.bind (run row27686Orientation.signs 23 0x536253716320321063b996b8b398218771848174849398735273967287a175a14391928184715371874197318621)) = box27686_6_gram205_run64 := by decide +kernel

private theorem box27686_6_gram205_run : box27686_6_gram203_right.bind (run row27686Orientation.signs 87 0x536253716320321063b996b8b398218771848174849398735273967287a175a143919281847153718741973186218230213098103210718491748493978382739173817321738073615287a14391809184718741914021309810321091748493978352738173217387a18471974140312130981032109174978384738173217380739853954387a185a185715471537143719541923021303210437581732173703287a175a154a1a47121303210) = box27686_6_gram205_run64 :=
  run_from_eq row27686Orientation.signs 32 55 0x536253716320321063b996b8b398218771848174849398735273967287a175a143919281847153718741973186218230213098103210718491748493978382739173817321738073615287a14391809184718741914021309810321091748493978352738173217387a18471974140312130981032109174978384738173217380739853954387a185a185715471537143719541923021303210437581732173703287a175a154a1a47121303210 box27686_6_gram205_run0_eq (run_from_eq row27686Orientation.signs 32 23 0x536253716320321063b996b8b398218771848174849398735273967287a175a143919281847153718741973186218230213098103210718491748493978382739173817321738073615287a14391809184718741914021309810321091748493978352738173217387a184719741 box27686_6_gram205_run32_eq (box27686_6_gram205_run64_eq))

def box27686_6_gram205 : Tree 12 := .close 87 0x536253716320321063b996b8b398218771848174849398735273967287a175a143919281847153718741973186218230213098103210718491748493978382739173817321738073615287a14391809184718741914021309810321091748493978352738173217387a18471974140312130981032109174978384738173217380739853954387a185a185715471537143719541923021303210437581732173703287a175a154a1a47121303210
private theorem box27686_6_gram205_checked : box27686_6_gram205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram203_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram205_run (by decide +kernel)

def box27686_6_gram203 : Tree 12 := .split 14 0x213032102173213032102173321021732130327087a38471a3717031 1 10 (87423006527693) box27686_6_gram204 box27686_6_gram205
private theorem box27686_6_gram203_checked : box27686_6_gram203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram199_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram203_run box27686_6_gram203_left_eq box27686_6_gram203_right_eq box27686_6_gram204_checked box27686_6_gram205_checked

def box27686_6_gram199 : Tree 12 := .split 0 0x0 1 7 (-87423006527693) box27686_6_gram200 box27686_6_gram203
private theorem box27686_6_gram199_checked : box27686_6_gram199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram193_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram199_run box27686_6_gram199_left_eq box27686_6_gram199_right_eq box27686_6_gram200_checked box27686_6_gram203_checked

def box27686_6_gram193 : Tree 12 := .split 1 0x75a1 3 7 (-12295930791605) box27686_6_gram194 box27686_6_gram199
private theorem box27686_6_gram193_checked : box27686_6_gram193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram181_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram193_run box27686_6_gram193_left_eq box27686_6_gram193_right_eq box27686_6_gram194_checked box27686_6_gram199_checked

def box27686_6_gram181 : Tree 12 := .split 0 0x0 1 10 (63891426070676) box27686_6_gram182 box27686_6_gram193
private theorem box27686_6_gram181_checked : box27686_6_gram181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram180_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram181_run box27686_6_gram181_left_eq box27686_6_gram181_right_eq box27686_6_gram182_checked box27686_6_gram193_checked

private def box27686_6_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram180_right.bind (run row27686Orientation.signs 32 0x2173713273212130321021737321213032102173732121303210217321303210217373212130321021737321213032102173732121303210217321303210217321303210217332707031))).map Grid.toRows)
private def box27686_6_gram206_run0 : Option (Grid 12) := box27686_6_gram206_run0Rows.map Grid.ofRows
private theorem box27686_6_gram206_run0_eq : (box27686_6_gram180_right.bind (run row27686Orientation.signs 32 0x2173713273212130321021737321213032102173732121303210217321303210217373212130321021737321213032102173732121303210217321303210217321303210217332707031)) = box27686_6_gram206_run0 := by decide +kernel

private def box27686_6_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram206_run0.bind (run row27686Orientation.signs 5 0x21737132732121303210))).map Grid.toRows)
private def box27686_6_gram206_run32 : Option (Grid 12) := box27686_6_gram206_run32Rows.map Grid.ofRows
private theorem box27686_6_gram206_run32_eq : (box27686_6_gram206_run0.bind (run row27686Orientation.signs 5 0x21737132732121303210)) = box27686_6_gram206_run32 := by decide +kernel

private theorem box27686_6_gram206_run : box27686_6_gram180_right.bind (run row27686Orientation.signs 37 0x2173713273212130321021737321213032102173732121303210217321303210217373212130321021737321213032102173732121303210217321303210217321303210217332707031) = box27686_6_gram206_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x2173713273212130321021737321213032102173732121303210217321303210217373212130321021737321213032102173732121303210217321303210217321303210217332707031 box27686_6_gram206_run0_eq (box27686_6_gram206_run32_eq)

private def box27686_6_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram206_run32 0 0 1 10 (63891426070676) false).map Grid.toRows)
private def box27686_6_gram206_left : Option (Grid 12) := box27686_6_gram206_leftRows.map Grid.ofRows
private theorem box27686_6_gram206_left_eq : splitChild? row27686Orientation.signs box27686_6_gram206_run32 0 0 1 10 (63891426070676) false = box27686_6_gram206_left := by decide +kernel

private def box27686_6_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram206_run32 0 0 1 10 (63891426070676) true).map Grid.toRows)
private def box27686_6_gram206_right : Option (Grid 12) := box27686_6_gram206_rightRows.map Grid.ofRows
private theorem box27686_6_gram206_right_eq : splitChild? row27686Orientation.signs box27686_6_gram206_run32 0 0 1 10 (63891426070676) true = box27686_6_gram206_right := by decide +kernel

private def box27686_6_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram206_left.bind (run row27686Orientation.signs 32 0x918798b671949174917381739672713287a192a1a9819781a271974187418621732184909180981096b8809471849874917484939783827381738073713287a1847143718621732198402130321084a7827381732173807343727132703287a142a1a4718471a271732121303210))).map Grid.toRows)
private def box27686_6_gram207_run0 : Option (Grid 12) := box27686_6_gram207_run0Rows.map Grid.ofRows
private theorem box27686_6_gram207_run0_eq : (box27686_6_gram206_left.bind (run row27686Orientation.signs 32 0x918798b671949174917381739672713287a192a1a9819781a271974187418621732184909180981096b8809471849874917484939783827381738073713287a1847143718621732198402130321084a7827381732173807343727132703287a142a1a4718471a271732121303210)) = box27686_6_gram207_run0 := by decide +kernel

private def box27686_6_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram207_run0.bind (run row27686Orientation.signs 23 0x918798b671949174917381739672713287a192a1a9819781a271974187418621732184909180981096b880947184))).map Grid.toRows)
private def box27686_6_gram207_run32 : Option (Grid 12) := box27686_6_gram207_run32Rows.map Grid.ofRows
private theorem box27686_6_gram207_run32_eq : (box27686_6_gram207_run0.bind (run row27686Orientation.signs 23 0x918798b671949174917381739672713287a192a1a9819781a271974187418621732184909180981096b880947184)) = box27686_6_gram207_run32 := by decide +kernel

private theorem box27686_6_gram207_run : box27686_6_gram206_left.bind (run row27686Orientation.signs 55 0x918798b671949174917381739672713287a192a1a9819781a271974187418621732184909180981096b8809471849874917484939783827381738073713287a1847143718621732198402130321084a7827381732173807343727132703287a142a1a4718471a271732121303210) = box27686_6_gram207_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x918798b671949174917381739672713287a192a1a9819781a271974187418621732184909180981096b8809471849874917484939783827381738073713287a1847143718621732198402130321084a7827381732173807343727132703287a142a1a4718471a271732121303210 box27686_6_gram207_run0_eq (box27686_6_gram207_run32_eq)

def box27686_6_gram207 : Tree 12 := .close 55 0x918798b671949174917381739672713287a192a1a9819781a271974187418621732184909180981096b8809471849874917484939783827381738073713287a1847143718621732198402130321084a7827381732173807343727132703287a142a1a4718471a271732121303210
private theorem box27686_6_gram207_checked : box27686_6_gram207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram206_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram207_run (by decide +kernel)

private def box27686_6_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram206_right.bind (run row27686Orientation.signs 32 0x63b996b8b39882738173803287a180918471862198409174978382738173803287a180918471917497838273817387a1973191749783817387a1817387a1914084938173637287a15371423140319840321075a381732173803287a184715371437181738432713287a175a1437142317321827381732173437287a142312130321043a787a3a471a371))).map Grid.toRows)
private def box27686_6_gram208_run0 : Option (Grid 12) := box27686_6_gram208_run0Rows.map Grid.ofRows
private theorem box27686_6_gram208_run0_eq : (box27686_6_gram206_right.bind (run row27686Orientation.signs 32 0x63b996b8b39882738173803287a180918471862198409174978382738173803287a180918471917497838273817387a1973191749783817387a1817387a1914084938173637287a15371423140319840321075a381732173803287a184715371437181738432713287a175a1437142317321827381732173437287a142312130321043a787a3a471a371)) = box27686_6_gram208_run0 := by decide +kernel

private def box27686_6_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram208_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39882738173803287a180918471862198409174978382738173803287a180918471917497838273817387a1973191749783817387a1817387a1914084938173637287a15371))).map Grid.toRows)
private def box27686_6_gram208_run32 : Option (Grid 12) := box27686_6_gram208_run32Rows.map Grid.ofRows
private theorem box27686_6_gram208_run32_eq : (box27686_6_gram208_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39882738173803287a180918471862198409174978382738173803287a180918471917497838273817387a1973191749783817387a1817387a1914084938173637287a15371)) = box27686_6_gram208_run32 := by decide +kernel

private def box27686_6_gram208_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram208_run32.bind (run row27686Orientation.signs 5 0x63b996b8b39882738173))).map Grid.toRows)
private def box27686_6_gram208_run64 : Option (Grid 12) := box27686_6_gram208_run64Rows.map Grid.ofRows
private theorem box27686_6_gram208_run64_eq : (box27686_6_gram208_run32.bind (run row27686Orientation.signs 5 0x63b996b8b39882738173)) = box27686_6_gram208_run64 := by decide +kernel

private theorem box27686_6_gram208_run : box27686_6_gram206_right.bind (run row27686Orientation.signs 69 0x63b996b8b39882738173803287a180918471862198409174978382738173803287a180918471917497838273817387a1973191749783817387a1817387a1914084938173637287a15371423140319840321075a381732173803287a184715371437181738432713287a175a1437142317321827381732173437287a142312130321043a787a3a471a371) = box27686_6_gram208_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x63b996b8b39882738173803287a180918471862198409174978382738173803287a180918471917497838273817387a1973191749783817387a1817387a1914084938173637287a15371423140319840321075a381732173803287a184715371437181738432713287a175a1437142317321827381732173437287a142312130321043a787a3a471a371 box27686_6_gram208_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x63b996b8b39882738173803287a180918471862198409174978382738173803287a180918471917497838273817387a1973191749783817387a1817387a1914084938173637287a15371 box27686_6_gram208_run32_eq (box27686_6_gram208_run64_eq))

private def box27686_6_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram208_run64 0 0 1 10 (87423006527693) false).map Grid.toRows)
private def box27686_6_gram208_left : Option (Grid 12) := box27686_6_gram208_leftRows.map Grid.ofRows
private theorem box27686_6_gram208_left_eq : splitChild? row27686Orientation.signs box27686_6_gram208_run64 0 0 1 10 (87423006527693) false = box27686_6_gram208_left := by decide +kernel

private def box27686_6_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram208_run64 0 0 1 10 (87423006527693) true).map Grid.toRows)
private def box27686_6_gram208_right : Option (Grid 12) := box27686_6_gram208_rightRows.map Grid.ofRows
private theorem box27686_6_gram208_right_eq : splitChild? row27686Orientation.signs box27686_6_gram208_run64 0 0 1 10 (87423006527693) true = box27686_6_gram208_right := by decide +kernel

private def box27686_6_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram208_left.bind (run row27686Orientation.signs 22 0x8621823086b996b8867382739672635261527632809197319810927491749783527381738073765387a175a1))).map Grid.toRows)
private def box27686_6_gram209_run0 : Option (Grid 12) := box27686_6_gram209_run0Rows.map Grid.ofRows
private theorem box27686_6_gram209_run0_eq : (box27686_6_gram208_left.bind (run row27686Orientation.signs 22 0x8621823086b996b8867382739672635261527632809197319810927491749783527381738073765387a175a1)) = box27686_6_gram209_run0 := by decide +kernel

private theorem box27686_6_gram209_run : box27686_6_gram208_left.bind (run row27686Orientation.signs 22 0x8621823086b996b8867382739672635261527632809197319810927491749783527381738073765387a175a1) = box27686_6_gram209_run0 :=
  box27686_6_gram209_run0_eq

def box27686_6_gram209 : Tree 12 := .close 22 0x8621823086b996b8867382739672635261527632809197319810927491749783527381738073765387a175a1
private theorem box27686_6_gram209_checked : box27686_6_gram209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram208_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram209_run (by decide +kernel)

private def box27686_6_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram208_right.bind (run row27686Orientation.signs 23 0x32656394649364926432967163b996b8867363526152763287a1537163b996b8b39892745273765375a186219840))).map Grid.toRows)
private def box27686_6_gram210_run0 : Option (Grid 12) := box27686_6_gram210_run0Rows.map Grid.ofRows
private theorem box27686_6_gram210_run0_eq : (box27686_6_gram208_right.bind (run row27686Orientation.signs 23 0x32656394649364926432967163b996b8867363526152763287a1537163b996b8b39892745273765375a186219840)) = box27686_6_gram210_run0 := by decide +kernel

private theorem box27686_6_gram210_run : box27686_6_gram208_right.bind (run row27686Orientation.signs 23 0x32656394649364926432967163b996b8867363526152763287a1537163b996b8b39892745273765375a186219840) = box27686_6_gram210_run0 :=
  box27686_6_gram210_run0_eq

def box27686_6_gram210 : Tree 12 := .close 23 0x32656394649364926432967163b996b8867363526152763287a1537163b996b8b39892745273765375a186219840
private theorem box27686_6_gram210_checked : box27686_6_gram210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram208_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram210_run (by decide +kernel)

def box27686_6_gram208 : Tree 12 := .split 69 0x63b996b8b39882738173803287a180918471862198409174978382738173803287a180918471917497838273817387a1973191749783817387a1817387a1914084938173637287a15371423140319840321075a381732173803287a184715371437181738432713287a175a1437142317321827381732173437287a142312130321043a787a3a471a371 1 10 (87423006527693) box27686_6_gram209 box27686_6_gram210
private theorem box27686_6_gram208_checked : box27686_6_gram208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram206_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram208_run box27686_6_gram208_left_eq box27686_6_gram208_right_eq box27686_6_gram209_checked box27686_6_gram210_checked

def box27686_6_gram206 : Tree 12 := .split 37 0x2173713273212130321021737321213032102173732121303210217321303210217373212130321021737321213032102173732121303210217321303210217321303210217332707031 1 10 (63891426070676) box27686_6_gram207 box27686_6_gram208
private theorem box27686_6_gram206_checked : box27686_6_gram206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram180_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram206_run box27686_6_gram206_left_eq box27686_6_gram206_right_eq box27686_6_gram207_checked box27686_6_gram208_checked

def box27686_6_gram180 : Tree 12 := .split 1 0x7032 1 7 (-63891426070676) box27686_6_gram181 box27686_6_gram206
private theorem box27686_6_gram180_checked : box27686_6_gram180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram164_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram180_run box27686_6_gram180_left_eq box27686_6_gram180_right_eq box27686_6_gram181_checked box27686_6_gram206_checked

def box27686_6_gram164 : Tree 12 := .split 0 0x0 3 7 (-36448912969870) box27686_6_gram165 box27686_6_gram180
theorem box27686_6_gram164_checked : box27686_6_gram164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram163_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram164_run box27686_6_gram164_left_eq box27686_6_gram164_right_eq box27686_6_gram165_checked box27686_6_gram180_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
