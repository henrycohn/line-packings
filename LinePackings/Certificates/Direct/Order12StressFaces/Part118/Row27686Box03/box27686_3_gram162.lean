module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_3_gram162_run : box27686_3_gram161_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram161_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram161_left

private def box27686_3_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram161_left 0 0 3 7 (-37811385701198) false).map Grid.toRows)
private def box27686_3_gram162_left : Option (Grid 12) := box27686_3_gram162_leftRows.map Grid.ofRows
private theorem box27686_3_gram162_left_eq : splitChild? row27686Orientation.signs box27686_3_gram161_left 0 0 3 7 (-37811385701198) false = box27686_3_gram162_left := by decide +kernel

private def box27686_3_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram161_left 0 0 3 7 (-37811385701198) true).map Grid.toRows)
private def box27686_3_gram162_right : Option (Grid 12) := box27686_3_gram162_rightRows.map Grid.ofRows
private theorem box27686_3_gram162_right_eq : splitChild? row27686Orientation.signs box27686_3_gram161_left 0 0 3 7 (-37811385701198) true = box27686_3_gram162_right := by decide +kernel

private theorem box27686_3_gram163_run : box27686_3_gram162_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram162_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram162_left

private def box27686_3_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram162_left 0 0 1 7 (-62544355963931) false).map Grid.toRows)
private def box27686_3_gram163_left : Option (Grid 12) := box27686_3_gram163_leftRows.map Grid.ofRows
private theorem box27686_3_gram163_left_eq : splitChild? row27686Orientation.signs box27686_3_gram162_left 0 0 1 7 (-62544355963931) false = box27686_3_gram163_left := by decide +kernel

private def box27686_3_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram162_left 0 0 1 7 (-62544355963931) true).map Grid.toRows)
private def box27686_3_gram163_right : Option (Grid 12) := box27686_3_gram163_rightRows.map Grid.ofRows
private theorem box27686_3_gram163_right_eq : splitChild? row27686Orientation.signs box27686_3_gram162_left 0 0 1 7 (-62544355963931) true = box27686_3_gram163_right := by decide +kernel

private def box27686_3_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram163_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_3_gram164_run0 : Option (Grid 12) := box27686_3_gram164_run0Rows.map Grid.ofRows
private theorem box27686_3_gram164_run0_eq : (box27686_3_gram163_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_3_gram164_run0 := by decide +kernel

private theorem box27686_3_gram164_run : box27686_3_gram163_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_3_gram164_run0 :=
  box27686_3_gram164_run0_eq

private def box27686_3_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram164_run0 0 0 1 10 (62544355963930) false).map Grid.toRows)
private def box27686_3_gram164_left : Option (Grid 12) := box27686_3_gram164_leftRows.map Grid.ofRows
private theorem box27686_3_gram164_left_eq : splitChild? row27686Orientation.signs box27686_3_gram164_run0 0 0 1 10 (62544355963930) false = box27686_3_gram164_left := by decide +kernel

private def box27686_3_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram164_run0 0 0 1 10 (62544355963930) true).map Grid.toRows)
private def box27686_3_gram164_right : Option (Grid 12) := box27686_3_gram164_rightRows.map Grid.ofRows
private theorem box27686_3_gram164_right_eq : splitChild? row27686Orientation.signs box27686_3_gram164_run0 0 0 1 10 (62544355963930) true = box27686_3_gram164_right := by decide +kernel

private def box27686_3_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram164_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_3_gram165_run0 : Option (Grid 12) := box27686_3_gram165_run0Rows.map Grid.ofRows
private theorem box27686_3_gram165_run0_eq : (box27686_3_gram164_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_3_gram165_run0 := by decide +kernel

private theorem box27686_3_gram165_run : box27686_3_gram164_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_3_gram165_run0 :=
  box27686_3_gram165_run0_eq

private def box27686_3_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram165_run0 0 0 3 7 (-61929612570279) false).map Grid.toRows)
private def box27686_3_gram165_left : Option (Grid 12) := box27686_3_gram165_leftRows.map Grid.ofRows
private theorem box27686_3_gram165_left_eq : splitChild? row27686Orientation.signs box27686_3_gram165_run0 0 0 3 7 (-61929612570279) false = box27686_3_gram165_left := by decide +kernel

private def box27686_3_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram165_run0 0 0 3 7 (-61929612570279) true).map Grid.toRows)
private def box27686_3_gram165_right : Option (Grid 12) := box27686_3_gram165_rightRows.map Grid.ofRows
private theorem box27686_3_gram165_right_eq : splitChild? row27686Orientation.signs box27686_3_gram165_run0 0 0 3 7 (-61929612570279) true = box27686_3_gram165_right := by decide +kernel

private def box27686_3_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram165_left.bind (run row27686Orientation.signs 20 0x1094917490749783703287a198719741917381737341327043a791749783703287a1a37187313270))).map Grid.toRows)
private def box27686_3_gram166_run0 : Option (Grid 12) := box27686_3_gram166_run0Rows.map Grid.ofRows
private theorem box27686_3_gram166_run0_eq : (box27686_3_gram165_left.bind (run row27686Orientation.signs 20 0x1094917490749783703287a198719741917381737341327043a791749783703287a1a37187313270)) = box27686_3_gram166_run0 := by decide +kernel

private theorem box27686_3_gram166_run : box27686_3_gram165_left.bind (run row27686Orientation.signs 20 0x1094917490749783703287a198719741917381737341327043a791749783703287a1a37187313270) = box27686_3_gram166_run0 :=
  box27686_3_gram166_run0_eq

def box27686_3_gram166 : Tree 12 := .close 20 0x1094917490749783703287a198719741917381737341327043a791749783703287a1a37187313270
private theorem box27686_3_gram166_checked : box27686_3_gram166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram165_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram166_run (by decide +kernel)

private def box27686_3_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram165_right.bind (run row27686Orientation.signs 3 0x439191749731))).map Grid.toRows)
private def box27686_3_gram167_run0 : Option (Grid 12) := box27686_3_gram167_run0Rows.map Grid.ofRows
private theorem box27686_3_gram167_run0_eq : (box27686_3_gram165_right.bind (run row27686Orientation.signs 3 0x439191749731)) = box27686_3_gram167_run0 := by decide +kernel

private theorem box27686_3_gram167_run : box27686_3_gram165_right.bind (run row27686Orientation.signs 3 0x439191749731) = box27686_3_gram167_run0 :=
  box27686_3_gram167_run0_eq

private def box27686_3_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram167_run0 0 0 1 7 (-86208089128673) false).map Grid.toRows)
private def box27686_3_gram167_left : Option (Grid 12) := box27686_3_gram167_leftRows.map Grid.ofRows
private theorem box27686_3_gram167_left_eq : splitChild? row27686Orientation.signs box27686_3_gram167_run0 0 0 1 7 (-86208089128673) false = box27686_3_gram167_left := by decide +kernel

private def box27686_3_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram167_run0 0 0 1 7 (-86208089128673) true).map Grid.toRows)
private def box27686_3_gram167_right : Option (Grid 12) := box27686_3_gram167_rightRows.map Grid.ofRows
private theorem box27686_3_gram167_right_eq : splitChild? row27686Orientation.signs box27686_3_gram167_run0 0 0 1 7 (-86208089128673) true = box27686_3_gram167_right := by decide +kernel

private def box27686_3_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram167_left.bind (run row27686Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27686_3_gram168_run0 : Option (Grid 12) := box27686_3_gram168_run0Rows.map Grid.ofRows
private theorem box27686_3_gram168_run0_eq : (box27686_3_gram167_left.bind (run row27686Orientation.signs 1 0x7341)) = box27686_3_gram168_run0 := by decide +kernel

private theorem box27686_3_gram168_run : box27686_3_gram167_left.bind (run row27686Orientation.signs 1 0x7341) = box27686_3_gram168_run0 :=
  box27686_3_gram168_run0_eq

def box27686_3_gram168 : Tree 12 := .close 1 0x7341
private theorem box27686_3_gram168_checked : box27686_3_gram168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram167_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram168_run (by decide +kernel)

private def box27686_3_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram167_right.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_3_gram169_run0 : Option (Grid 12) := box27686_3_gram169_run0Rows.map Grid.ofRows
private theorem box27686_3_gram169_run0_eq : (box27686_3_gram167_right.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_3_gram169_run0 := by decide +kernel

private theorem box27686_3_gram169_run : box27686_3_gram167_right.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_3_gram169_run0 :=
  box27686_3_gram169_run0_eq

def box27686_3_gram169 : Tree 12 := .close 3 0x714343717341
private theorem box27686_3_gram169_checked : box27686_3_gram169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram167_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram169_run (by decide +kernel)

def box27686_3_gram167 : Tree 12 := .split 3 0x439191749731 1 7 (-86208089128673) box27686_3_gram168 box27686_3_gram169
private theorem box27686_3_gram167_checked : box27686_3_gram167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram165_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram167_run box27686_3_gram167_left_eq box27686_3_gram167_right_eq box27686_3_gram168_checked box27686_3_gram169_checked

def box27686_3_gram165 : Tree 12 := .split 1 0xa471 3 7 (-61929612570279) box27686_3_gram166 box27686_3_gram167
private theorem box27686_3_gram165_checked : box27686_3_gram165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram164_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram165_run box27686_3_gram165_left_eq box27686_3_gram165_right_eq box27686_3_gram166_checked box27686_3_gram167_checked

private def box27686_3_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram164_right.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_3_gram170_run0 : Option (Grid 12) := box27686_3_gram170_run0Rows.map Grid.ofRows
private theorem box27686_3_gram170_run0_eq : (box27686_3_gram164_right.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_3_gram170_run0 := by decide +kernel

private theorem box27686_3_gram170_run : box27686_3_gram164_right.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_3_gram170_run0 :=
  box27686_3_gram170_run0_eq

private def box27686_3_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram170_run0 0 0 3 7 (-61929612570279) false).map Grid.toRows)
private def box27686_3_gram170_left : Option (Grid 12) := box27686_3_gram170_leftRows.map Grid.ofRows
private theorem box27686_3_gram170_left_eq : splitChild? row27686Orientation.signs box27686_3_gram170_run0 0 0 3 7 (-61929612570279) false = box27686_3_gram170_left := by decide +kernel

private def box27686_3_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram170_run0 0 0 3 7 (-61929612570279) true).map Grid.toRows)
private def box27686_3_gram170_right : Option (Grid 12) := box27686_3_gram170_rightRows.map Grid.ofRows
private theorem box27686_3_gram170_right_eq : splitChild? row27686Orientation.signs box27686_3_gram170_run0 0 0 3 7 (-61929612570279) true = box27686_3_gram170_right := by decide +kernel

private def box27686_3_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram170_left.bind (run row27686Orientation.signs 21 0x931091749074703297419731321091732173734132702130437570327341327043a775a37032a3713270))).map Grid.toRows)
private def box27686_3_gram171_run0 : Option (Grid 12) := box27686_3_gram171_run0Rows.map Grid.ofRows
private theorem box27686_3_gram171_run0_eq : (box27686_3_gram170_left.bind (run row27686Orientation.signs 21 0x931091749074703297419731321091732173734132702130437570327341327043a775a37032a3713270)) = box27686_3_gram171_run0 := by decide +kernel

private theorem box27686_3_gram171_run : box27686_3_gram170_left.bind (run row27686Orientation.signs 21 0x931091749074703297419731321091732173734132702130437570327341327043a775a37032a3713270) = box27686_3_gram171_run0 :=
  box27686_3_gram171_run0_eq

def box27686_3_gram171 : Tree 12 := .close 21 0x931091749074703297419731321091732173734132702130437570327341327043a775a37032a3713270
private theorem box27686_3_gram171_checked : box27686_3_gram171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram170_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram171_run (by decide +kernel)

private def box27686_3_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram170_right.bind (run row27686Orientation.signs 3 0x439191749731))).map Grid.toRows)
private def box27686_3_gram172_run0 : Option (Grid 12) := box27686_3_gram172_run0Rows.map Grid.ofRows
private theorem box27686_3_gram172_run0_eq : (box27686_3_gram170_right.bind (run row27686Orientation.signs 3 0x439191749731)) = box27686_3_gram172_run0 := by decide +kernel

private theorem box27686_3_gram172_run : box27686_3_gram170_right.bind (run row27686Orientation.signs 3 0x439191749731) = box27686_3_gram172_run0 :=
  box27686_3_gram172_run0_eq

private def box27686_3_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram172_run0 0 0 1 7 (-86208089128673) false).map Grid.toRows)
private def box27686_3_gram172_left : Option (Grid 12) := box27686_3_gram172_leftRows.map Grid.ofRows
private theorem box27686_3_gram172_left_eq : splitChild? row27686Orientation.signs box27686_3_gram172_run0 0 0 1 7 (-86208089128673) false = box27686_3_gram172_left := by decide +kernel

private def box27686_3_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram172_run0 0 0 1 7 (-86208089128673) true).map Grid.toRows)
private def box27686_3_gram172_right : Option (Grid 12) := box27686_3_gram172_rightRows.map Grid.ofRows
private theorem box27686_3_gram172_right_eq : splitChild? row27686Orientation.signs box27686_3_gram172_run0 0 0 1 7 (-86208089128673) true = box27686_3_gram172_right := by decide +kernel

private def box27686_3_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram172_left.bind (run row27686Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27686_3_gram173_run0 : Option (Grid 12) := box27686_3_gram173_run0Rows.map Grid.ofRows
private theorem box27686_3_gram173_run0_eq : (box27686_3_gram172_left.bind (run row27686Orientation.signs 1 0x7341)) = box27686_3_gram173_run0 := by decide +kernel

private theorem box27686_3_gram173_run : box27686_3_gram172_left.bind (run row27686Orientation.signs 1 0x7341) = box27686_3_gram173_run0 :=
  box27686_3_gram173_run0_eq

def box27686_3_gram173 : Tree 12 := .close 1 0x7341
private theorem box27686_3_gram173_checked : box27686_3_gram173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram172_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram173_run (by decide +kernel)

private def box27686_3_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram172_right.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_3_gram174_run0 : Option (Grid 12) := box27686_3_gram174_run0Rows.map Grid.ofRows
private theorem box27686_3_gram174_run0_eq : (box27686_3_gram172_right.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_3_gram174_run0 := by decide +kernel

private theorem box27686_3_gram174_run : box27686_3_gram172_right.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_3_gram174_run0 :=
  box27686_3_gram174_run0_eq

def box27686_3_gram174 : Tree 12 := .close 3 0x714343717341
private theorem box27686_3_gram174_checked : box27686_3_gram174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram172_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram174_run (by decide +kernel)

def box27686_3_gram172 : Tree 12 := .split 3 0x439191749731 1 7 (-86208089128673) box27686_3_gram173 box27686_3_gram174
private theorem box27686_3_gram172_checked : box27686_3_gram172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram170_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram172_run box27686_3_gram172_left_eq box27686_3_gram172_right_eq box27686_3_gram173_checked box27686_3_gram174_checked

def box27686_3_gram170 : Tree 12 := .split 3 0x75a154a1a471 3 7 (-61929612570279) box27686_3_gram171 box27686_3_gram172
private theorem box27686_3_gram170_checked : box27686_3_gram170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram164_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram170_run box27686_3_gram170_left_eq box27686_3_gram170_right_eq box27686_3_gram171_checked box27686_3_gram172_checked

def box27686_3_gram164 : Tree 12 := .split 1 0x7031 1 10 (62544355963930) box27686_3_gram165 box27686_3_gram170
private theorem box27686_3_gram164_checked : box27686_3_gram164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram163_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram164_run box27686_3_gram164_left_eq box27686_3_gram164_right_eq box27686_3_gram165_checked box27686_3_gram170_checked

private def box27686_3_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram163_right.bind (run row27686Orientation.signs 17 0x73212130732032102173703132707320703270313270732070317320703173207031))).map Grid.toRows)
private def box27686_3_gram175_run0 : Option (Grid 12) := box27686_3_gram175_run0Rows.map Grid.ofRows
private theorem box27686_3_gram175_run0_eq : (box27686_3_gram163_right.bind (run row27686Orientation.signs 17 0x73212130732032102173703132707320703270313270732070317320703173207031)) = box27686_3_gram175_run0 := by decide +kernel

private theorem box27686_3_gram175_run : box27686_3_gram163_right.bind (run row27686Orientation.signs 17 0x73212130732032102173703132707320703270313270732070317320703173207031) = box27686_3_gram175_run0 :=
  box27686_3_gram175_run0_eq

def box27686_3_gram175 : Tree 12 := .close 17 0x73212130732032102173703132707320703270313270732070317320703173207031
private theorem box27686_3_gram175_checked : box27686_3_gram175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram163_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram175_run (by decide +kernel)

def box27686_3_gram163 : Tree 12 := .split 0 0x0 1 7 (-62544355963931) box27686_3_gram164 box27686_3_gram175
private theorem box27686_3_gram163_checked : box27686_3_gram163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram162_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram163_run box27686_3_gram163_left_eq box27686_3_gram163_right_eq box27686_3_gram164_checked box27686_3_gram175_checked

private def box27686_3_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram162_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
private def box27686_3_gram176_run0 : Option (Grid 12) := box27686_3_gram176_run0Rows.map Grid.ofRows
private theorem box27686_3_gram176_run0_eq : (box27686_3_gram162_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_3_gram176_run0 := by decide +kernel

private theorem box27686_3_gram176_run : box27686_3_gram162_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_3_gram176_run0 :=
  box27686_3_gram176_run0_eq

private def box27686_3_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram176_run0 0 0 1 7 (-62544355963931) false).map Grid.toRows)
private def box27686_3_gram176_left : Option (Grid 12) := box27686_3_gram176_leftRows.map Grid.ofRows
private theorem box27686_3_gram176_left_eq : splitChild? row27686Orientation.signs box27686_3_gram176_run0 0 0 1 7 (-62544355963931) false = box27686_3_gram176_left := by decide +kernel

private def box27686_3_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram176_run0 0 0 1 7 (-62544355963931) true).map Grid.toRows)
private def box27686_3_gram176_right : Option (Grid 12) := box27686_3_gram176_rightRows.map Grid.ofRows
private theorem box27686_3_gram176_right_eq : splitChild? row27686Orientation.signs box27686_3_gram176_run0 0 0 1 7 (-62544355963931) true = box27686_3_gram176_right := by decide +kernel

private theorem box27686_3_gram177_run : box27686_3_gram176_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram176_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram176_left

private def box27686_3_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram176_left 0 0 1 10 (62544355963930) false).map Grid.toRows)
private def box27686_3_gram177_left : Option (Grid 12) := box27686_3_gram177_leftRows.map Grid.ofRows
private theorem box27686_3_gram177_left_eq : splitChild? row27686Orientation.signs box27686_3_gram176_left 0 0 1 10 (62544355963930) false = box27686_3_gram177_left := by decide +kernel

private def box27686_3_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram176_left 0 0 1 10 (62544355963930) true).map Grid.toRows)
private def box27686_3_gram177_right : Option (Grid 12) := box27686_3_gram177_rightRows.map Grid.ofRows
private theorem box27686_3_gram177_right_eq : splitChild? row27686Orientation.signs box27686_3_gram176_left 0 0 1 10 (62544355963930) true = box27686_3_gram177_right := by decide +kernel

private theorem box27686_3_gram178_run : box27686_3_gram177_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram177_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram177_left

private def box27686_3_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram177_left 0 0 3 7 (-13577571635840) false).map Grid.toRows)
private def box27686_3_gram178_left : Option (Grid 12) := box27686_3_gram178_leftRows.map Grid.ofRows
private theorem box27686_3_gram178_left_eq : splitChild? row27686Orientation.signs box27686_3_gram177_left 0 0 3 7 (-13577571635840) false = box27686_3_gram178_left := by decide +kernel

private def box27686_3_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram177_left 0 0 3 7 (-13577571635840) true).map Grid.toRows)
private def box27686_3_gram178_right : Option (Grid 12) := box27686_3_gram178_rightRows.map Grid.ofRows
private theorem box27686_3_gram178_right_eq : splitChild? row27686Orientation.signs box27686_3_gram177_left 0 0 3 7 (-13577571635840) true = box27686_3_gram178_right := by decide +kernel

private def box27686_3_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram178_left.bind (run row27686Orientation.signs 3 0x213032707031))).map Grid.toRows)
private def box27686_3_gram179_run0 : Option (Grid 12) := box27686_3_gram179_run0Rows.map Grid.ofRows
private theorem box27686_3_gram179_run0_eq : (box27686_3_gram178_left.bind (run row27686Orientation.signs 3 0x213032707031)) = box27686_3_gram179_run0 := by decide +kernel

private theorem box27686_3_gram179_run : box27686_3_gram178_left.bind (run row27686Orientation.signs 3 0x213032707031) = box27686_3_gram179_run0 :=
  box27686_3_gram179_run0_eq

private def box27686_3_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram179_run0 0 0 1 7 (-86208089128673) false).map Grid.toRows)
private def box27686_3_gram179_left : Option (Grid 12) := box27686_3_gram179_leftRows.map Grid.ofRows
private theorem box27686_3_gram179_left_eq : splitChild? row27686Orientation.signs box27686_3_gram179_run0 0 0 1 7 (-86208089128673) false = box27686_3_gram179_left := by decide +kernel

private def box27686_3_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram179_run0 0 0 1 7 (-86208089128673) true).map Grid.toRows)
private def box27686_3_gram179_right : Option (Grid 12) := box27686_3_gram179_rightRows.map Grid.ofRows
private theorem box27686_3_gram179_right_eq : splitChild? row27686Orientation.signs box27686_3_gram179_run0 0 0 1 7 (-86208089128673) true = box27686_3_gram179_right := by decide +kernel

private def box27686_3_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram179_left.bind (run row27686Orientation.signs 4 0x9174847197317031))).map Grid.toRows)
private def box27686_3_gram180_run0 : Option (Grid 12) := box27686_3_gram180_run0Rows.map Grid.ofRows
private theorem box27686_3_gram180_run0_eq : (box27686_3_gram179_left.bind (run row27686Orientation.signs 4 0x9174847197317031)) = box27686_3_gram180_run0 := by decide +kernel

private theorem box27686_3_gram180_run : box27686_3_gram179_left.bind (run row27686Orientation.signs 4 0x9174847197317031) = box27686_3_gram180_run0 :=
  box27686_3_gram180_run0_eq

private def box27686_3_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram180_run0 0 0 1 10 (38880622799189) false).map Grid.toRows)
private def box27686_3_gram180_left : Option (Grid 12) := box27686_3_gram180_leftRows.map Grid.ofRows
private theorem box27686_3_gram180_left_eq : splitChild? row27686Orientation.signs box27686_3_gram180_run0 0 0 1 10 (38880622799189) false = box27686_3_gram180_left := by decide +kernel

private def box27686_3_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram180_run0 0 0 1 10 (38880622799189) true).map Grid.toRows)
private def box27686_3_gram180_right : Option (Grid 12) := box27686_3_gram180_rightRows.map Grid.ofRows
private theorem box27686_3_gram180_right_eq : splitChild? row27686Orientation.signs box27686_3_gram180_run0 0 0 1 10 (38880622799189) true = box27686_3_gram180_right := by decide +kernel

private def box27686_3_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram180_left.bind (run row27686Orientation.signs 12 0x948384a143719840981084a743a78173807387a1a471a371))).map Grid.toRows)
private def box27686_3_gram181_run0 : Option (Grid 12) := box27686_3_gram181_run0Rows.map Grid.ofRows
private theorem box27686_3_gram181_run0_eq : (box27686_3_gram180_left.bind (run row27686Orientation.signs 12 0x948384a143719840981084a743a78173807387a1a471a371)) = box27686_3_gram181_run0 := by decide +kernel

private theorem box27686_3_gram181_run : box27686_3_gram180_left.bind (run row27686Orientation.signs 12 0x948384a143719840981084a743a78173807387a1a471a371) = box27686_3_gram181_run0 :=
  box27686_3_gram181_run0_eq

def box27686_3_gram181 : Tree 12 := .close 12 0x948384a143719840981084a743a78173807387a1a471a371
private theorem box27686_3_gram181_checked : box27686_3_gram181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram180_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram181_run (by decide +kernel)

private def box27686_3_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram180_right.bind (run row27686Orientation.signs 15 0x8493847143719840981084a7437591738173807387a175a154a1a4719741))).map Grid.toRows)
private def box27686_3_gram182_run0 : Option (Grid 12) := box27686_3_gram182_run0Rows.map Grid.ofRows
private theorem box27686_3_gram182_run0_eq : (box27686_3_gram180_right.bind (run row27686Orientation.signs 15 0x8493847143719840981084a7437591738173807387a175a154a1a4719741)) = box27686_3_gram182_run0 := by decide +kernel

private theorem box27686_3_gram182_run : box27686_3_gram180_right.bind (run row27686Orientation.signs 15 0x8493847143719840981084a7437591738173807387a175a154a1a4719741) = box27686_3_gram182_run0 :=
  box27686_3_gram182_run0_eq

def box27686_3_gram182 : Tree 12 := .close 15 0x8493847143719840981084a7437591738173807387a175a154a1a4719741
private theorem box27686_3_gram182_checked : box27686_3_gram182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram180_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram182_run (by decide +kernel)

def box27686_3_gram180 : Tree 12 := .split 4 0x9174847197317031 1 10 (38880622799189) box27686_3_gram181 box27686_3_gram182
private theorem box27686_3_gram180_checked : box27686_3_gram180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram179_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram180_run box27686_3_gram180_left_eq box27686_3_gram180_right_eq box27686_3_gram181_checked box27686_3_gram182_checked

private def box27686_3_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram179_right.bind (run row27686Orientation.signs 24 0x9731974040878094709471849174849397838073703287a14381987184719741321084a791748173217387a1a4719731))).map Grid.toRows)
private def box27686_3_gram183_run0 : Option (Grid 12) := box27686_3_gram183_run0Rows.map Grid.ofRows
private theorem box27686_3_gram183_run0_eq : (box27686_3_gram179_right.bind (run row27686Orientation.signs 24 0x9731974040878094709471849174849397838073703287a14381987184719741321084a791748173217387a1a4719731)) = box27686_3_gram183_run0 := by decide +kernel

private theorem box27686_3_gram183_run : box27686_3_gram179_right.bind (run row27686Orientation.signs 24 0x9731974040878094709471849174849397838073703287a14381987184719741321084a791748173217387a1a4719731) = box27686_3_gram183_run0 :=
  box27686_3_gram183_run0_eq

def box27686_3_gram183 : Tree 12 := .close 24 0x9731974040878094709471849174849397838073703287a14381987184719741321084a791748173217387a1a4719731
private theorem box27686_3_gram183_checked : box27686_3_gram183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram179_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram183_run (by decide +kernel)

def box27686_3_gram179 : Tree 12 := .split 3 0x213032707031 1 7 (-86208089128673) box27686_3_gram180 box27686_3_gram183
private theorem box27686_3_gram179_checked : box27686_3_gram179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram178_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram179_run box27686_3_gram179_left_eq box27686_3_gram179_right_eq box27686_3_gram180_checked box27686_3_gram183_checked

private theorem box27686_3_gram184_run : box27686_3_gram178_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram178_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram178_right

private def box27686_3_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram178_right 0 0 1 7 (-86208089128673) false).map Grid.toRows)
private def box27686_3_gram184_left : Option (Grid 12) := box27686_3_gram184_leftRows.map Grid.ofRows
private theorem box27686_3_gram184_left_eq : splitChild? row27686Orientation.signs box27686_3_gram178_right 0 0 1 7 (-86208089128673) false = box27686_3_gram184_left := by decide +kernel

private def box27686_3_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram178_right 0 0 1 7 (-86208089128673) true).map Grid.toRows)
private def box27686_3_gram184_right : Option (Grid 12) := box27686_3_gram184_rightRows.map Grid.ofRows
private theorem box27686_3_gram184_right_eq : splitChild? row27686Orientation.signs box27686_3_gram178_right 0 0 1 7 (-86208089128673) true = box27686_3_gram184_right := by decide +kernel

private def box27686_3_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram184_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_3_gram185_run0 : Option (Grid 12) := box27686_3_gram185_run0Rows.map Grid.ofRows
private theorem box27686_3_gram185_run0_eq : (box27686_3_gram184_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_3_gram185_run0 := by decide +kernel

private theorem box27686_3_gram185_run : box27686_3_gram184_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_3_gram185_run0 :=
  box27686_3_gram185_run0_eq

private def box27686_3_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram185_run0 0 0 1 10 (38880622799189) false).map Grid.toRows)
private def box27686_3_gram185_left : Option (Grid 12) := box27686_3_gram185_leftRows.map Grid.ofRows
private theorem box27686_3_gram185_left_eq : splitChild? row27686Orientation.signs box27686_3_gram185_run0 0 0 1 10 (38880622799189) false = box27686_3_gram185_left := by decide +kernel

private def box27686_3_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram185_run0 0 0 1 10 (38880622799189) true).map Grid.toRows)
private def box27686_3_gram185_right : Option (Grid 12) := box27686_3_gram185_rightRows.map Grid.ofRows
private theorem box27686_3_gram185_right_eq : splitChild? row27686Orientation.signs box27686_3_gram185_run0 0 0 1 10 (38880622799189) true = box27686_3_gram185_right := by decide +kernel

private def box27686_3_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram185_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471))).map Grid.toRows)
private def box27686_3_gram186_run0 : Option (Grid 12) := box27686_3_gram186_run0Rows.map Grid.ofRows
private theorem box27686_3_gram186_run0_eq : (box27686_3_gram185_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471)) = box27686_3_gram186_run0 := by decide +kernel

private theorem box27686_3_gram186_run : box27686_3_gram185_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471) = box27686_3_gram186_run0 :=
  box27686_3_gram186_run0_eq

def box27686_3_gram186 : Tree 12 := .close 8 0x874184909840983084a7807387a1a471
private theorem box27686_3_gram186_checked : box27686_3_gram186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram185_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram186_run (by decide +kernel)

private def box27686_3_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram185_right.bind (run row27686Orientation.signs 13 0x849384a143719840983084a743758173807387a175a154a1a471))).map Grid.toRows)
private def box27686_3_gram187_run0 : Option (Grid 12) := box27686_3_gram187_run0Rows.map Grid.ofRows
private theorem box27686_3_gram187_run0_eq : (box27686_3_gram185_right.bind (run row27686Orientation.signs 13 0x849384a143719840983084a743758173807387a175a154a1a471)) = box27686_3_gram187_run0 := by decide +kernel

private theorem box27686_3_gram187_run : box27686_3_gram185_right.bind (run row27686Orientation.signs 13 0x849384a143719840983084a743758173807387a175a154a1a471) = box27686_3_gram187_run0 :=
  box27686_3_gram187_run0_eq

def box27686_3_gram187 : Tree 12 := .close 13 0x849384a143719840983084a743758173807387a175a154a1a471
private theorem box27686_3_gram187_checked : box27686_3_gram187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram185_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram187_run (by decide +kernel)

def box27686_3_gram185 : Tree 12 := .split 2 0x84717031 1 10 (38880622799189) box27686_3_gram186 box27686_3_gram187
private theorem box27686_3_gram185_checked : box27686_3_gram185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram184_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram185_run box27686_3_gram185_left_eq box27686_3_gram185_right_eq box27686_3_gram186_checked box27686_3_gram187_checked

private def box27686_3_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram184_right.bind (run row27686Orientation.signs 13 0x981091749783807387a19840983084a78173807387a1a4718471))).map Grid.toRows)
private def box27686_3_gram188_run0 : Option (Grid 12) := box27686_3_gram188_run0Rows.map Grid.ofRows
private theorem box27686_3_gram188_run0_eq : (box27686_3_gram184_right.bind (run row27686Orientation.signs 13 0x981091749783807387a19840983084a78173807387a1a4718471)) = box27686_3_gram188_run0 := by decide +kernel

private theorem box27686_3_gram188_run : box27686_3_gram184_right.bind (run row27686Orientation.signs 13 0x981091749783807387a19840983084a78173807387a1a4718471) = box27686_3_gram188_run0 :=
  box27686_3_gram188_run0_eq

def box27686_3_gram188 : Tree 12 := .close 13 0x981091749783807387a19840983084a78173807387a1a4718471
private theorem box27686_3_gram188_checked : box27686_3_gram188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram184_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram188_run (by decide +kernel)

def box27686_3_gram184 : Tree 12 := .split 0 0x0 1 7 (-86208089128673) box27686_3_gram185 box27686_3_gram188
private theorem box27686_3_gram184_checked : box27686_3_gram184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram178_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram184_run box27686_3_gram184_left_eq box27686_3_gram184_right_eq box27686_3_gram185_checked box27686_3_gram188_checked

def box27686_3_gram178 : Tree 12 := .split 0 0x0 3 7 (-13577571635840) box27686_3_gram179 box27686_3_gram184
private theorem box27686_3_gram178_checked : box27686_3_gram178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram177_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram178_run box27686_3_gram178_left_eq box27686_3_gram178_right_eq box27686_3_gram179_checked box27686_3_gram184_checked

private def box27686_3_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram177_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_3_gram189_run0 : Option (Grid 12) := box27686_3_gram189_run0Rows.map Grid.ofRows
private theorem box27686_3_gram189_run0_eq : (box27686_3_gram177_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_3_gram189_run0 := by decide +kernel

private theorem box27686_3_gram189_run : box27686_3_gram177_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_3_gram189_run0 :=
  box27686_3_gram189_run0_eq

private def box27686_3_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram189_run0 0 0 3 7 (-13577571635840) false).map Grid.toRows)
private def box27686_3_gram189_left : Option (Grid 12) := box27686_3_gram189_leftRows.map Grid.ofRows
private theorem box27686_3_gram189_left_eq : splitChild? row27686Orientation.signs box27686_3_gram189_run0 0 0 3 7 (-13577571635840) false = box27686_3_gram189_left := by decide +kernel

private def box27686_3_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram189_run0 0 0 3 7 (-13577571635840) true).map Grid.toRows)
private def box27686_3_gram189_right : Option (Grid 12) := box27686_3_gram189_rightRows.map Grid.ofRows
private theorem box27686_3_gram189_right_eq : splitChild? row27686Orientation.signs box27686_3_gram189_run0 0 0 3 7 (-13577571635840) true = box27686_3_gram189_right := by decide +kernel

private def box27686_3_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram189_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_3_gram190_run0 : Option (Grid 12) := box27686_3_gram190_run0Rows.map Grid.ofRows
private theorem box27686_3_gram190_run0_eq : (box27686_3_gram189_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_3_gram190_run0 := by decide +kernel

private theorem box27686_3_gram190_run : box27686_3_gram189_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_3_gram190_run0 :=
  box27686_3_gram190_run0_eq

private def box27686_3_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram190_run0 0 0 1 7 (-86208089128673) false).map Grid.toRows)
private def box27686_3_gram190_left : Option (Grid 12) := box27686_3_gram190_leftRows.map Grid.ofRows
private theorem box27686_3_gram190_left_eq : splitChild? row27686Orientation.signs box27686_3_gram190_run0 0 0 1 7 (-86208089128673) false = box27686_3_gram190_left := by decide +kernel

private def box27686_3_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram190_run0 0 0 1 7 (-86208089128673) true).map Grid.toRows)
private def box27686_3_gram190_right : Option (Grid 12) := box27686_3_gram190_rightRows.map Grid.ofRows
private theorem box27686_3_gram190_right_eq : splitChild? row27686Orientation.signs box27686_3_gram190_run0 0 0 1 7 (-86208089128673) true = box27686_3_gram190_right := by decide +kernel

private def box27686_3_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram190_left.bind (run row27686Orientation.signs 18 0x8793a9839831917397407031a37197417341403187a39143a3714371a9414375a4715471))).map Grid.toRows)
private def box27686_3_gram191_run0 : Option (Grid 12) := box27686_3_gram191_run0Rows.map Grid.ofRows
private theorem box27686_3_gram191_run0_eq : (box27686_3_gram190_left.bind (run row27686Orientation.signs 18 0x8793a9839831917397407031a37197417341403187a39143a3714371a9414375a4715471)) = box27686_3_gram191_run0 := by decide +kernel

private theorem box27686_3_gram191_run : box27686_3_gram190_left.bind (run row27686Orientation.signs 18 0x8793a9839831917397407031a37197417341403187a39143a3714371a9414375a4715471) = box27686_3_gram191_run0 :=
  box27686_3_gram191_run0_eq

private def box27686_3_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram191_run0 0 0 1 10 (86208089128671) false).map Grid.toRows)
private def box27686_3_gram191_left : Option (Grid 12) := box27686_3_gram191_leftRows.map Grid.ofRows
private theorem box27686_3_gram191_left_eq : splitChild? row27686Orientation.signs box27686_3_gram191_run0 0 0 1 10 (86208089128671) false = box27686_3_gram191_left := by decide +kernel

private def box27686_3_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram191_run0 0 0 1 10 (86208089128671) true).map Grid.toRows)
private def box27686_3_gram191_right : Option (Grid 12) := box27686_3_gram191_rightRows.map Grid.ofRows
private theorem box27686_3_gram191_right_eq : splitChild? row27686Orientation.signs box27686_3_gram191_run0 0 0 1 10 (86208089128671) true = box27686_3_gram191_right := by decide +kernel

private def box27686_3_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram191_left.bind (run row27686Orientation.signs 4 0x90749783987387a1))).map Grid.toRows)
private def box27686_3_gram192_run0 : Option (Grid 12) := box27686_3_gram192_run0Rows.map Grid.ofRows
private theorem box27686_3_gram192_run0_eq : (box27686_3_gram191_left.bind (run row27686Orientation.signs 4 0x90749783987387a1)) = box27686_3_gram192_run0 := by decide +kernel

private theorem box27686_3_gram192_run : box27686_3_gram191_left.bind (run row27686Orientation.signs 4 0x90749783987387a1) = box27686_3_gram192_run0 :=
  box27686_3_gram192_run0_eq

def box27686_3_gram192 : Tree 12 := .close 4 0x90749783987387a1
private theorem box27686_3_gram192_checked : box27686_3_gram192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram191_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram192_run (by decide +kernel)

private def box27686_3_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram191_right.bind (run row27686Orientation.signs 5 0x81748493987397a187a1))).map Grid.toRows)
private def box27686_3_gram193_run0 : Option (Grid 12) := box27686_3_gram193_run0Rows.map Grid.ofRows
private theorem box27686_3_gram193_run0_eq : (box27686_3_gram191_right.bind (run row27686Orientation.signs 5 0x81748493987397a187a1)) = box27686_3_gram193_run0 := by decide +kernel

private theorem box27686_3_gram193_run : box27686_3_gram191_right.bind (run row27686Orientation.signs 5 0x81748493987397a187a1) = box27686_3_gram193_run0 :=
  box27686_3_gram193_run0_eq

def box27686_3_gram193 : Tree 12 := .close 5 0x81748493987397a187a1
private theorem box27686_3_gram193_checked : box27686_3_gram193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram191_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram193_run (by decide +kernel)

def box27686_3_gram191 : Tree 12 := .split 18 0x8793a9839831917397407031a37197417341403187a39143a3714371a9414375a4715471 1 10 (86208089128671) box27686_3_gram192 box27686_3_gram193
private theorem box27686_3_gram191_checked : box27686_3_gram191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram190_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram191_run box27686_3_gram191_left_eq box27686_3_gram191_right_eq box27686_3_gram192_checked box27686_3_gram193_checked

private def box27686_3_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram190_right.bind (run row27686Orientation.signs 32 0x873171a881a7a187739471848174879387a197407094849397839083987381738073703287a1809197418741914032109174849397838173217387a1987184719741403121303210847381732173914387a143712130321043a787a32173a471a371))).map Grid.toRows)
private def box27686_3_gram194_run0 : Option (Grid 12) := box27686_3_gram194_run0Rows.map Grid.ofRows
private theorem box27686_3_gram194_run0_eq : (box27686_3_gram190_right.bind (run row27686Orientation.signs 32 0x873171a881a7a187739471848174879387a197407094849397839083987381738073703287a1809197418741914032109174849397838173217387a1987184719741403121303210847381732173914387a143712130321043a787a32173a471a371)) = box27686_3_gram194_run0 := by decide +kernel

private def box27686_3_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram194_run0.bind (run row27686Orientation.signs 17 0x873171a881a7a187739471848174879387a197407094849397839083987381738073))).map Grid.toRows)
private def box27686_3_gram194_run32 : Option (Grid 12) := box27686_3_gram194_run32Rows.map Grid.ofRows
private theorem box27686_3_gram194_run32_eq : (box27686_3_gram194_run0.bind (run row27686Orientation.signs 17 0x873171a881a7a187739471848174879387a197407094849397839083987381738073)) = box27686_3_gram194_run32 := by decide +kernel

private theorem box27686_3_gram194_run : box27686_3_gram190_right.bind (run row27686Orientation.signs 49 0x873171a881a7a187739471848174879387a197407094849397839083987381738073703287a1809197418741914032109174849397838173217387a1987184719741403121303210847381732173914387a143712130321043a787a32173a471a371) = box27686_3_gram194_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x873171a881a7a187739471848174879387a197407094849397839083987381738073703287a1809197418741914032109174849397838173217387a1987184719741403121303210847381732173914387a143712130321043a787a32173a471a371 box27686_3_gram194_run0_eq (box27686_3_gram194_run32_eq)

def box27686_3_gram194 : Tree 12 := .close 49 0x873171a881a7a187739471848174879387a197407094849397839083987381738073703287a1809197418741914032109174849397838173217387a1987184719741403121303210847381732173914387a143712130321043a787a32173a471a371
private theorem box27686_3_gram194_checked : box27686_3_gram194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram190_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram194_run (by decide +kernel)

def box27686_3_gram190 : Tree 12 := .split 2 0x32707031 1 7 (-86208089128673) box27686_3_gram191 box27686_3_gram194
private theorem box27686_3_gram190_checked : box27686_3_gram190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram189_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram190_run box27686_3_gram190_left_eq box27686_3_gram190_right_eq box27686_3_gram191_checked box27686_3_gram194_checked

private theorem box27686_3_gram195_run : box27686_3_gram189_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram189_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram189_right

private def box27686_3_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram189_right 0 0 1 7 (-86208089128673) false).map Grid.toRows)
private def box27686_3_gram195_left : Option (Grid 12) := box27686_3_gram195_leftRows.map Grid.ofRows
private theorem box27686_3_gram195_left_eq : splitChild? row27686Orientation.signs box27686_3_gram189_right 0 0 1 7 (-86208089128673) false = box27686_3_gram195_left := by decide +kernel

private def box27686_3_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram189_right 0 0 1 7 (-86208089128673) true).map Grid.toRows)
private def box27686_3_gram195_right : Option (Grid 12) := box27686_3_gram195_rightRows.map Grid.ofRows
private theorem box27686_3_gram195_right_eq : splitChild? row27686Orientation.signs box27686_3_gram189_right 0 0 1 7 (-86208089128673) true = box27686_3_gram195_right := by decide +kernel

private def box27686_3_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram195_left.bind (run row27686Orientation.signs 8 0x84934371437587a375a15471a3717031))).map Grid.toRows)
private def box27686_3_gram196_run0 : Option (Grid 12) := box27686_3_gram196_run0Rows.map Grid.ofRows
private theorem box27686_3_gram196_run0_eq : (box27686_3_gram195_left.bind (run row27686Orientation.signs 8 0x84934371437587a375a15471a3717031)) = box27686_3_gram196_run0 := by decide +kernel

private theorem box27686_3_gram196_run : box27686_3_gram195_left.bind (run row27686Orientation.signs 8 0x84934371437587a375a15471a3717031) = box27686_3_gram196_run0 :=
  box27686_3_gram196_run0_eq

private def box27686_3_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram196_run0 0 0 1 10 (86208089128671) false).map Grid.toRows)
private def box27686_3_gram196_left : Option (Grid 12) := box27686_3_gram196_leftRows.map Grid.ofRows
private theorem box27686_3_gram196_left_eq : splitChild? row27686Orientation.signs box27686_3_gram196_run0 0 0 1 10 (86208089128671) false = box27686_3_gram196_left := by decide +kernel

private def box27686_3_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram196_run0 0 0 1 10 (86208089128671) true).map Grid.toRows)
private def box27686_3_gram196_right : Option (Grid 12) := box27686_3_gram196_rightRows.map Grid.ofRows
private theorem box27686_3_gram196_right_eq : splitChild? row27686Orientation.signs box27686_3_gram196_run0 0 0 1 10 (86208089128671) true = box27686_3_gram196_right := by decide +kernel

private def box27686_3_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram196_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_3_gram197_run0 : Option (Grid 12) := box27686_3_gram197_run0Rows.map Grid.ofRows
private theorem box27686_3_gram197_run0_eq : (box27686_3_gram196_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_3_gram197_run0 := by decide +kernel

private theorem box27686_3_gram197_run : box27686_3_gram196_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_3_gram197_run0 :=
  box27686_3_gram197_run0_eq

def box27686_3_gram197 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_3_gram197_checked : box27686_3_gram197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram196_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram197_run (by decide +kernel)

private def box27686_3_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram196_right.bind (run row27686Orientation.signs 14 0x8174849387a1984084a585738173807387a187a375a154a1a471a371))).map Grid.toRows)
private def box27686_3_gram198_run0 : Option (Grid 12) := box27686_3_gram198_run0Rows.map Grid.ofRows
private theorem box27686_3_gram198_run0_eq : (box27686_3_gram196_right.bind (run row27686Orientation.signs 14 0x8174849387a1984084a585738173807387a187a375a154a1a471a371)) = box27686_3_gram198_run0 := by decide +kernel

private theorem box27686_3_gram198_run : box27686_3_gram196_right.bind (run row27686Orientation.signs 14 0x8174849387a1984084a585738173807387a187a375a154a1a471a371) = box27686_3_gram198_run0 :=
  box27686_3_gram198_run0_eq

def box27686_3_gram198 : Tree 12 := .close 14 0x8174849387a1984084a585738173807387a187a375a154a1a471a371
private theorem box27686_3_gram198_checked : box27686_3_gram198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram196_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram198_run (by decide +kernel)

def box27686_3_gram196 : Tree 12 := .split 8 0x84934371437587a375a15471a3717031 1 10 (86208089128671) box27686_3_gram197 box27686_3_gram198
private theorem box27686_3_gram196_checked : box27686_3_gram196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram195_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram196_run box27686_3_gram196_left_eq box27686_3_gram196_right_eq box27686_3_gram197_checked box27686_3_gram198_checked

private def box27686_3_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram195_right.bind (run row27686Orientation.signs 32 0x8174849387a14391a1877184917481748493978387a14391a187917497839173817387a1874197319174849397834371984098308173807387a14381847184a7817387a1817387a187a3a471a3717031))).map Grid.toRows)
private def box27686_3_gram199_run0 : Option (Grid 12) := box27686_3_gram199_run0Rows.map Grid.ofRows
private theorem box27686_3_gram199_run0_eq : (box27686_3_gram195_right.bind (run row27686Orientation.signs 32 0x8174849387a14391a1877184917481748493978387a14391a187917497839173817387a1874197319174849397834371984098308173807387a14381847184a7817387a1817387a187a3a471a3717031)) = box27686_3_gram199_run0 := by decide +kernel

private def box27686_3_gram199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram199_run0.bind (run row27686Orientation.signs 8 0x8174849387a14391a187718491748174))).map Grid.toRows)
private def box27686_3_gram199_run32 : Option (Grid 12) := box27686_3_gram199_run32Rows.map Grid.ofRows
private theorem box27686_3_gram199_run32_eq : (box27686_3_gram199_run0.bind (run row27686Orientation.signs 8 0x8174849387a14391a187718491748174)) = box27686_3_gram199_run32 := by decide +kernel

private theorem box27686_3_gram199_run : box27686_3_gram195_right.bind (run row27686Orientation.signs 40 0x8174849387a14391a1877184917481748493978387a14391a187917497839173817387a1874197319174849397834371984098308173807387a14381847184a7817387a1817387a187a3a471a3717031) = box27686_3_gram199_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x8174849387a14391a1877184917481748493978387a14391a187917497839173817387a1874197319174849397834371984098308173807387a14381847184a7817387a1817387a187a3a471a3717031 box27686_3_gram199_run0_eq (box27686_3_gram199_run32_eq)

def box27686_3_gram199 : Tree 12 := .close 40 0x8174849387a14391a1877184917481748493978387a14391a187917497839173817387a1874197319174849397834371984098308173807387a14381847184a7817387a1817387a187a3a471a3717031
private theorem box27686_3_gram199_checked : box27686_3_gram199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram195_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram199_run (by decide +kernel)

def box27686_3_gram195 : Tree 12 := .split 0 0x0 1 7 (-86208089128673) box27686_3_gram196 box27686_3_gram199
private theorem box27686_3_gram195_checked : box27686_3_gram195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram189_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram195_run box27686_3_gram195_left_eq box27686_3_gram195_right_eq box27686_3_gram196_checked box27686_3_gram199_checked

def box27686_3_gram189 : Tree 12 := .split 1 0x75a1 3 7 (-13577571635840) box27686_3_gram190 box27686_3_gram195
private theorem box27686_3_gram189_checked : box27686_3_gram189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram177_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram189_run box27686_3_gram189_left_eq box27686_3_gram189_right_eq box27686_3_gram190_checked box27686_3_gram195_checked

def box27686_3_gram177 : Tree 12 := .split 0 0x0 1 10 (62544355963930) box27686_3_gram178 box27686_3_gram189
private theorem box27686_3_gram177_checked : box27686_3_gram177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram176_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram177_run box27686_3_gram177_left_eq box27686_3_gram177_right_eq box27686_3_gram178_checked box27686_3_gram189_checked

private def box27686_3_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram176_right.bind (run row27686Orientation.signs 23 0x21303210a27321737132732121303210217373213210213032102173732121303210217321303210217332707031))).map Grid.toRows)
private def box27686_3_gram200_run0 : Option (Grid 12) := box27686_3_gram200_run0Rows.map Grid.ofRows
private theorem box27686_3_gram200_run0_eq : (box27686_3_gram176_right.bind (run row27686Orientation.signs 23 0x21303210a27321737132732121303210217373213210213032102173732121303210217321303210217332707031)) = box27686_3_gram200_run0 := by decide +kernel

private theorem box27686_3_gram200_run : box27686_3_gram176_right.bind (run row27686Orientation.signs 23 0x21303210a27321737132732121303210217373213210213032102173732121303210217321303210217332707031) = box27686_3_gram200_run0 :=
  box27686_3_gram200_run0_eq

private def box27686_3_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram200_run0 0 0 1 10 (62544355963930) false).map Grid.toRows)
private def box27686_3_gram200_left : Option (Grid 12) := box27686_3_gram200_leftRows.map Grid.ofRows
private theorem box27686_3_gram200_left_eq : splitChild? row27686Orientation.signs box27686_3_gram200_run0 0 0 1 10 (62544355963930) false = box27686_3_gram200_left := by decide +kernel

private def box27686_3_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram200_run0 0 0 1 10 (62544355963930) true).map Grid.toRows)
private def box27686_3_gram200_right : Option (Grid 12) := box27686_3_gram200_rightRows.map Grid.ofRows
private theorem box27686_3_gram200_right_eq : splitChild? row27686Orientation.signs box27686_3_gram200_run0 0 0 1 10 (62544355963930) true = box27686_3_gram200_right := by decide +kernel

private def box27686_3_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram200_left.bind (run row27686Orientation.signs 28 0x8174713287a17321849021309810321084a791748493978381732173807398327132703287a182a1a471a271823170317321923021303210))).map Grid.toRows)
private def box27686_3_gram201_run0 : Option (Grid 12) := box27686_3_gram201_run0Rows.map Grid.ofRows
private theorem box27686_3_gram201_run0_eq : (box27686_3_gram200_left.bind (run row27686Orientation.signs 28 0x8174713287a17321849021309810321084a791748493978381732173807398327132703287a182a1a471a271823170317321923021303210)) = box27686_3_gram201_run0 := by decide +kernel

private theorem box27686_3_gram201_run : box27686_3_gram200_left.bind (run row27686Orientation.signs 28 0x8174713287a17321849021309810321084a791748493978381732173807398327132703287a182a1a471a271823170317321923021303210) = box27686_3_gram201_run0 :=
  box27686_3_gram201_run0_eq

def box27686_3_gram201 : Tree 12 := .close 28 0x8174713287a17321849021309810321084a791748493978381732173807398327132703287a182a1a471a271823170317321923021303210
private theorem box27686_3_gram201_checked : box27686_3_gram201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram200_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram201_run (by decide +kernel)

private def box27686_3_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram200_right.bind (run row27686Orientation.signs 32 0xa96595745493978375639562a632763287a1a981a97196715471a2719731762163b996b8b39861a5a974957492749174978381736352763287a19731a62186216321984032108493827352738173217380737653914363526152713287a1847153714371a2714271703140317321632121309810321075a35273817321738073914363728432713287a175a182a1a371537143712130321087a375a3217343727132703275a142a1a471a371a27182317031732121303210))).map Grid.toRows)
private def box27686_3_gram202_run0 : Option (Grid 12) := box27686_3_gram202_run0Rows.map Grid.ofRows
private theorem box27686_3_gram202_run0_eq : (box27686_3_gram200_right.bind (run row27686Orientation.signs 32 0xa96595745493978375639562a632763287a1a981a97196715471a2719731762163b996b8b39861a5a974957492749174978381736352763287a19731a62186216321984032108493827352738173217380737653914363526152713287a1847153714371a2714271703140317321632121309810321075a35273817321738073914363728432713287a175a182a1a371537143712130321087a375a3217343727132703275a142a1a471a371a27182317031732121303210)) = box27686_3_gram202_run0 := by decide +kernel

private def box27686_3_gram202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram202_run0.bind (run row27686Orientation.signs 32 0xa96595745493978375639562a632763287a1a981a97196715471a2719731762163b996b8b39861a5a974957492749174978381736352763287a19731a62186216321984032108493827352738173217380737653914363526152713287a1847153714371a2714271703140317321632121309810321075a3))).map Grid.toRows)
private def box27686_3_gram202_run32 : Option (Grid 12) := box27686_3_gram202_run32Rows.map Grid.ofRows
private theorem box27686_3_gram202_run32_eq : (box27686_3_gram202_run0.bind (run row27686Orientation.signs 32 0xa96595745493978375639562a632763287a1a981a97196715471a2719731762163b996b8b39861a5a974957492749174978381736352763287a19731a62186216321984032108493827352738173217380737653914363526152713287a1847153714371a2714271703140317321632121309810321075a3)) = box27686_3_gram202_run32 := by decide +kernel

private def box27686_3_gram202_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram202_run32.bind (run row27686Orientation.signs 28 0xa96595745493978375639562a632763287a1a981a97196715471a2719731762163b996b8b39861a5a9749574927491749783817363527632))).map Grid.toRows)
private def box27686_3_gram202_run64 : Option (Grid 12) := box27686_3_gram202_run64Rows.map Grid.ofRows
private theorem box27686_3_gram202_run64_eq : (box27686_3_gram202_run32.bind (run row27686Orientation.signs 28 0xa96595745493978375639562a632763287a1a981a97196715471a2719731762163b996b8b39861a5a9749574927491749783817363527632)) = box27686_3_gram202_run64 := by decide +kernel

private theorem box27686_3_gram202_run : box27686_3_gram200_right.bind (run row27686Orientation.signs 92 0xa96595745493978375639562a632763287a1a981a97196715471a2719731762163b996b8b39861a5a974957492749174978381736352763287a19731a62186216321984032108493827352738173217380737653914363526152713287a1847153714371a2714271703140317321632121309810321075a35273817321738073914363728432713287a175a182a1a371537143712130321087a375a3217343727132703275a142a1a471a371a27182317031732121303210) = box27686_3_gram202_run64 :=
  run_from_eq row27686Orientation.signs 32 60 0xa96595745493978375639562a632763287a1a981a97196715471a2719731762163b996b8b39861a5a974957492749174978381736352763287a19731a62186216321984032108493827352738173217380737653914363526152713287a1847153714371a2714271703140317321632121309810321075a35273817321738073914363728432713287a175a182a1a371537143712130321087a375a3217343727132703275a142a1a471a371a27182317031732121303210 box27686_3_gram202_run0_eq (run_from_eq row27686Orientation.signs 32 28 0xa96595745493978375639562a632763287a1a981a97196715471a2719731762163b996b8b39861a5a974957492749174978381736352763287a19731a62186216321984032108493827352738173217380737653914363526152713287a1847153714371a2714271703140317321632121309810321075a3 box27686_3_gram202_run32_eq (box27686_3_gram202_run64_eq))

def box27686_3_gram202 : Tree 12 := .close 92 0xa96595745493978375639562a632763287a1a981a97196715471a2719731762163b996b8b39861a5a974957492749174978381736352763287a19731a62186216321984032108493827352738173217380737653914363526152713287a1847153714371a2714271703140317321632121309810321075a35273817321738073914363728432713287a175a182a1a371537143712130321087a375a3217343727132703275a142a1a471a371a27182317031732121303210
private theorem box27686_3_gram202_checked : box27686_3_gram202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram200_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram202_run (by decide +kernel)

def box27686_3_gram200 : Tree 12 := .split 23 0x21303210a27321737132732121303210217373213210213032102173732121303210217321303210217332707031 1 10 (62544355963930) box27686_3_gram201 box27686_3_gram202
private theorem box27686_3_gram200_checked : box27686_3_gram200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram176_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram200_run box27686_3_gram200_left_eq box27686_3_gram200_right_eq box27686_3_gram201_checked box27686_3_gram202_checked

def box27686_3_gram176 : Tree 12 := .split 1 0x7032 1 7 (-62544355963931) box27686_3_gram177 box27686_3_gram200
private theorem box27686_3_gram176_checked : box27686_3_gram176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram162_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram176_run box27686_3_gram176_left_eq box27686_3_gram176_right_eq box27686_3_gram177_checked box27686_3_gram200_checked

def box27686_3_gram162 : Tree 12 := .split 0 0x0 3 7 (-37811385701198) box27686_3_gram163 box27686_3_gram176
theorem box27686_3_gram162_checked : box27686_3_gram162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram161_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram162_run box27686_3_gram162_left_eq box27686_3_gram162_right_eq box27686_3_gram163_checked box27686_3_gram176_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
