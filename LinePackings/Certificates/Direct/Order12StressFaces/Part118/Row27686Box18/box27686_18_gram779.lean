module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_18_gram779_run : box27686_18_gram778_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram778_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram778_left

private def box27686_18_gram779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram778_left 0 0 1 10 (69312436210029) false).map Grid.toRows)
private def box27686_18_gram779_left : Option (Grid 12) := box27686_18_gram779_leftRows.map Grid.ofRows
private theorem box27686_18_gram779_left_eq : splitChild? row27686Orientation.signs box27686_18_gram778_left 0 0 1 10 (69312436210029) false = box27686_18_gram779_left := by decide +kernel

private def box27686_18_gram779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram778_left 0 0 1 10 (69312436210029) true).map Grid.toRows)
private def box27686_18_gram779_right : Option (Grid 12) := box27686_18_gram779_rightRows.map Grid.ofRows
private theorem box27686_18_gram779_right_eq : splitChild? row27686Orientation.signs box27686_18_gram778_left 0 0 1 10 (69312436210029) true = box27686_18_gram779_right := by decide +kernel

private theorem box27686_18_gram780_run : box27686_18_gram779_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram779_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram779_left

private def box27686_18_gram780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram779_left 0 0 3 7 (88208937866328) false).map Grid.toRows)
private def box27686_18_gram780_left : Option (Grid 12) := box27686_18_gram780_leftRows.map Grid.ofRows
private theorem box27686_18_gram780_left_eq : splitChild? row27686Orientation.signs box27686_18_gram779_left 0 0 3 7 (88208937866328) false = box27686_18_gram780_left := by decide +kernel

private def box27686_18_gram780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram779_left 0 0 3 7 (88208937866328) true).map Grid.toRows)
private def box27686_18_gram780_right : Option (Grid 12) := box27686_18_gram780_rightRows.map Grid.ofRows
private theorem box27686_18_gram780_right_eq : splitChild? row27686Orientation.signs box27686_18_gram779_left 0 0 3 7 (88208937866328) true = box27686_18_gram780_right := by decide +kernel

private theorem box27686_18_gram781_run : box27686_18_gram780_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram780_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram780_left

private def box27686_18_gram781_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram780_left 0 0 1 7 (-92309950884087) false).map Grid.toRows)
private def box27686_18_gram781_left : Option (Grid 12) := box27686_18_gram781_leftRows.map Grid.ofRows
private theorem box27686_18_gram781_left_eq : splitChild? row27686Orientation.signs box27686_18_gram780_left 0 0 1 7 (-92309950884087) false = box27686_18_gram781_left := by decide +kernel

private def box27686_18_gram781_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram780_left 0 0 1 7 (-92309950884087) true).map Grid.toRows)
private def box27686_18_gram781_right : Option (Grid 12) := box27686_18_gram781_rightRows.map Grid.ofRows
private theorem box27686_18_gram781_right_eq : splitChild? row27686Orientation.signs box27686_18_gram780_left 0 0 1 7 (-92309950884087) true = box27686_18_gram781_right := by decide +kernel

private def box27686_18_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram781_left.bind (run row27686Orientation.signs 13 0x21303210827321303210a2519230823021303210217332718731))).map Grid.toRows)
private def box27686_18_gram782_run0 : Option (Grid 12) := box27686_18_gram782_run0Rows.map Grid.ofRows
private theorem box27686_18_gram782_run0_eq : (box27686_18_gram781_left.bind (run row27686Orientation.signs 13 0x21303210827321303210a2519230823021303210217332718731)) = box27686_18_gram782_run0 := by decide +kernel

private theorem box27686_18_gram782_run : box27686_18_gram781_left.bind (run row27686Orientation.signs 13 0x21303210827321303210a2519230823021303210217332718731) = box27686_18_gram782_run0 :=
  box27686_18_gram782_run0_eq

private def box27686_18_gram782_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram782_run0 0 0 1 10 (46314921535971) false).map Grid.toRows)
private def box27686_18_gram782_left : Option (Grid 12) := box27686_18_gram782_leftRows.map Grid.ofRows
private theorem box27686_18_gram782_left_eq : splitChild? row27686Orientation.signs box27686_18_gram782_run0 0 0 1 10 (46314921535971) false = box27686_18_gram782_left := by decide +kernel

private def box27686_18_gram782_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram782_run0 0 0 1 10 (46314921535971) true).map Grid.toRows)
private def box27686_18_gram782_right : Option (Grid 12) := box27686_18_gram782_rightRows.map Grid.ofRows
private theorem box27686_18_gram782_right_eq : splitChild? row27686Orientation.signs box27686_18_gram782_run0 0 0 1 10 (46314921535971) true = box27686_18_gram782_right := by decide +kernel

private def box27686_18_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram782_left.bind (run row27686Orientation.signs 5 0x81a787a1872182a1a271))).map Grid.toRows)
private def box27686_18_gram783_run0 : Option (Grid 12) := box27686_18_gram783_run0Rows.map Grid.ofRows
private theorem box27686_18_gram783_run0_eq : (box27686_18_gram782_left.bind (run row27686Orientation.signs 5 0x81a787a1872182a1a271)) = box27686_18_gram783_run0 := by decide +kernel

private theorem box27686_18_gram783_run : box27686_18_gram782_left.bind (run row27686Orientation.signs 5 0x81a787a1872182a1a271) = box27686_18_gram783_run0 :=
  box27686_18_gram783_run0_eq

def box27686_18_gram783 : Tree 12 := .close 5 0x81a787a1872182a1a271
private theorem box27686_18_gram783_checked : box27686_18_gram783.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram782_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram783_run (by decide +kernel)

private def box27686_18_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram782_right.bind (run row27686Orientation.signs 4 0xa083a321a471a271))).map Grid.toRows)
private def box27686_18_gram784_run0 : Option (Grid 12) := box27686_18_gram784_run0Rows.map Grid.ofRows
private theorem box27686_18_gram784_run0_eq : (box27686_18_gram782_right.bind (run row27686Orientation.signs 4 0xa083a321a471a271)) = box27686_18_gram784_run0 := by decide +kernel

private theorem box27686_18_gram784_run : box27686_18_gram782_right.bind (run row27686Orientation.signs 4 0xa083a321a471a271) = box27686_18_gram784_run0 :=
  box27686_18_gram784_run0_eq

private def box27686_18_gram784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram784_run0 0 0 3 7 (76300079227523) false).map Grid.toRows)
private def box27686_18_gram784_left : Option (Grid 12) := box27686_18_gram784_leftRows.map Grid.ofRows
private theorem box27686_18_gram784_left_eq : splitChild? row27686Orientation.signs box27686_18_gram784_run0 0 0 3 7 (76300079227523) false = box27686_18_gram784_left := by decide +kernel

private def box27686_18_gram784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram784_run0 0 0 3 7 (76300079227523) true).map Grid.toRows)
private def box27686_18_gram784_right : Option (Grid 12) := box27686_18_gram784_rightRows.map Grid.ofRows
private theorem box27686_18_gram784_right_eq : splitChild? row27686Orientation.signs box27686_18_gram784_run0 0 0 3 7 (76300079227523) true = box27686_18_gram784_right := by decide +kernel

private def box27686_18_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram784_left.bind (run row27686Orientation.signs 4 0x9231827391737031))).map Grid.toRows)
private def box27686_18_gram785_run0 : Option (Grid 12) := box27686_18_gram785_run0Rows.map Grid.ofRows
private theorem box27686_18_gram785_run0_eq : (box27686_18_gram784_left.bind (run row27686Orientation.signs 4 0x9231827391737031)) = box27686_18_gram785_run0 := by decide +kernel

private theorem box27686_18_gram785_run : box27686_18_gram784_left.bind (run row27686Orientation.signs 4 0x9231827391737031) = box27686_18_gram785_run0 :=
  box27686_18_gram785_run0_eq

private def box27686_18_gram785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram785_run0 0 0 1 10 (57813678873000) false).map Grid.toRows)
private def box27686_18_gram785_left : Option (Grid 12) := box27686_18_gram785_leftRows.map Grid.ofRows
private theorem box27686_18_gram785_left_eq : splitChild? row27686Orientation.signs box27686_18_gram785_run0 0 0 1 10 (57813678873000) false = box27686_18_gram785_left := by decide +kernel

private def box27686_18_gram785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram785_run0 0 0 1 10 (57813678873000) true).map Grid.toRows)
private def box27686_18_gram785_right : Option (Grid 12) := box27686_18_gram785_rightRows.map Grid.ofRows
private theorem box27686_18_gram785_right_eq : splitChild? row27686Orientation.signs box27686_18_gram785_run0 0 0 1 10 (57813678873000) true = box27686_18_gram785_right := by decide +kernel

private def box27686_18_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram785_left.bind (run row27686Orientation.signs 21 0x849384a14371435198a084a0983084a5a983a083a073807385a29832873285a154a182a1a471a371a941))).map Grid.toRows)
private def box27686_18_gram786_run0 : Option (Grid 12) := box27686_18_gram786_run0Rows.map Grid.ofRows
private theorem box27686_18_gram786_run0_eq : (box27686_18_gram785_left.bind (run row27686Orientation.signs 21 0x849384a14371435198a084a0983084a5a983a083a073807385a29832873285a154a182a1a471a371a941)) = box27686_18_gram786_run0 := by decide +kernel

private theorem box27686_18_gram786_run : box27686_18_gram785_left.bind (run row27686Orientation.signs 21 0x849384a14371435198a084a0983084a5a983a083a073807385a29832873285a154a182a1a471a371a941) = box27686_18_gram786_run0 :=
  box27686_18_gram786_run0_eq

def box27686_18_gram786 : Tree 12 := .close 21 0x849384a14371435198a084a0983084a5a983a083a073807385a29832873285a154a182a1a471a371a941
private theorem box27686_18_gram786_checked : box27686_18_gram786.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram785_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram786_run (by decide +kernel)

private def box27686_18_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram785_right.bind (run row27686Orientation.signs 14 0x817484938173847287a14371435198308073873254a182a142a1a271))).map Grid.toRows)
private def box27686_18_gram787_run0 : Option (Grid 12) := box27686_18_gram787_run0Rows.map Grid.ofRows
private theorem box27686_18_gram787_run0_eq : (box27686_18_gram785_right.bind (run row27686Orientation.signs 14 0x817484938173847287a14371435198308073873254a182a142a1a271)) = box27686_18_gram787_run0 := by decide +kernel

private theorem box27686_18_gram787_run : box27686_18_gram785_right.bind (run row27686Orientation.signs 14 0x817484938173847287a14371435198308073873254a182a142a1a271) = box27686_18_gram787_run0 :=
  box27686_18_gram787_run0_eq

def box27686_18_gram787 : Tree 12 := .close 14 0x817484938173847287a14371435198308073873254a182a142a1a271
private theorem box27686_18_gram787_checked : box27686_18_gram787.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram785_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram787_run (by decide +kernel)

def box27686_18_gram785 : Tree 12 := .split 4 0x9231827391737031 1 10 (57813678873000) box27686_18_gram786 box27686_18_gram787
private theorem box27686_18_gram785_checked : box27686_18_gram785.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram784_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram785_run box27686_18_gram785_left_eq box27686_18_gram785_right_eq box27686_18_gram786_checked box27686_18_gram787_checked

private def box27686_18_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram784_right.bind (run row27686Orientation.signs 20 0x70a880a7a073807387a2708282a1a281a081a27180318230213081a782738073a371327187317031))).map Grid.toRows)
private def box27686_18_gram788_run0 : Option (Grid 12) := box27686_18_gram788_run0Rows.map Grid.ofRows
private theorem box27686_18_gram788_run0_eq : (box27686_18_gram784_right.bind (run row27686Orientation.signs 20 0x70a880a7a073807387a2708282a1a281a081a27180318230213081a782738073a371327187317031)) = box27686_18_gram788_run0 := by decide +kernel

private theorem box27686_18_gram788_run : box27686_18_gram784_right.bind (run row27686Orientation.signs 20 0x70a880a7a073807387a2708282a1a281a081a27180318230213081a782738073a371327187317031) = box27686_18_gram788_run0 :=
  box27686_18_gram788_run0_eq

def box27686_18_gram788 : Tree 12 := .close 20 0x70a880a7a073807387a2708282a1a281a081a27180318230213081a782738073a371327187317031
private theorem box27686_18_gram788_checked : box27686_18_gram788.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram784_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram788_run (by decide +kernel)

def box27686_18_gram784 : Tree 12 := .split 4 0xa083a321a471a271 3 7 (76300079227523) box27686_18_gram785 box27686_18_gram788
private theorem box27686_18_gram784_checked : box27686_18_gram784.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram782_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram784_run box27686_18_gram784_left_eq box27686_18_gram784_right_eq box27686_18_gram785_checked box27686_18_gram788_checked

def box27686_18_gram782 : Tree 12 := .split 13 0x21303210827321303210a2519230823021303210217332718731 1 10 (46314921535971) box27686_18_gram783 box27686_18_gram784
private theorem box27686_18_gram782_checked : box27686_18_gram782.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram781_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram782_run box27686_18_gram782_left_eq box27686_18_gram782_right_eq box27686_18_gram783_checked box27686_18_gram784_checked

private def box27686_18_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram781_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_18_gram789_run0 : Option (Grid 12) := box27686_18_gram789_run0Rows.map Grid.ofRows
private theorem box27686_18_gram789_run0_eq : (box27686_18_gram781_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_18_gram789_run0 := by decide +kernel

private theorem box27686_18_gram789_run : box27686_18_gram781_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_18_gram789_run0 :=
  box27686_18_gram789_run0_eq

private def box27686_18_gram789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram789_run0 0 0 1 10 (46314921535971) false).map Grid.toRows)
private def box27686_18_gram789_left : Option (Grid 12) := box27686_18_gram789_leftRows.map Grid.ofRows
private theorem box27686_18_gram789_left_eq : splitChild? row27686Orientation.signs box27686_18_gram789_run0 0 0 1 10 (46314921535971) false = box27686_18_gram789_left := by decide +kernel

private def box27686_18_gram789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram789_run0 0 0 1 10 (46314921535971) true).map Grid.toRows)
private def box27686_18_gram789_right : Option (Grid 12) := box27686_18_gram789_rightRows.map Grid.ofRows
private theorem box27686_18_gram789_right_eq : splitChild? row27686Orientation.signs box27686_18_gram789_run0 0 0 1 10 (46314921535971) true = box27686_18_gram789_right := by decide +kernel

private def box27686_18_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram789_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_18_gram790_run0 : Option (Grid 12) := box27686_18_gram790_run0Rows.map Grid.ofRows
private theorem box27686_18_gram790_run0_eq : (box27686_18_gram789_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_18_gram790_run0 := by decide +kernel

private theorem box27686_18_gram790_run : box27686_18_gram789_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_18_gram790_run0 :=
  box27686_18_gram790_run0_eq

def box27686_18_gram790 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_18_gram790_checked : box27686_18_gram790.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram789_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram790_run (by decide +kernel)

private def box27686_18_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram789_right.bind (run row27686Orientation.signs 8 0x87418490984084a78173807387a1a471))).map Grid.toRows)
private def box27686_18_gram791_run0 : Option (Grid 12) := box27686_18_gram791_run0Rows.map Grid.ofRows
private theorem box27686_18_gram791_run0_eq : (box27686_18_gram789_right.bind (run row27686Orientation.signs 8 0x87418490984084a78173807387a1a471)) = box27686_18_gram791_run0 := by decide +kernel

private theorem box27686_18_gram791_run : box27686_18_gram789_right.bind (run row27686Orientation.signs 8 0x87418490984084a78173807387a1a471) = box27686_18_gram791_run0 :=
  box27686_18_gram791_run0_eq

def box27686_18_gram791 : Tree 12 := .close 8 0x87418490984084a78173807387a1a471
private theorem box27686_18_gram791_checked : box27686_18_gram791.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram789_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram791_run (by decide +kernel)

def box27686_18_gram789 : Tree 12 := .split 2 0x84717031 1 10 (46314921535971) box27686_18_gram790 box27686_18_gram791
private theorem box27686_18_gram789_checked : box27686_18_gram789.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram781_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram789_run box27686_18_gram789_left_eq box27686_18_gram789_right_eq box27686_18_gram790_checked box27686_18_gram791_checked

def box27686_18_gram781 : Tree 12 := .split 0 0x0 1 7 (-92309950884087) box27686_18_gram782 box27686_18_gram789
private theorem box27686_18_gram781_checked : box27686_18_gram781.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram780_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram781_run box27686_18_gram781_left_eq box27686_18_gram781_right_eq box27686_18_gram782_checked box27686_18_gram789_checked

private def box27686_18_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram780_right.bind (run row27686Orientation.signs 8 0x827321303210a2732130321021303271))).map Grid.toRows)
private def box27686_18_gram792_run0 : Option (Grid 12) := box27686_18_gram792_run0Rows.map Grid.ofRows
private theorem box27686_18_gram792_run0_eq : (box27686_18_gram780_right.bind (run row27686Orientation.signs 8 0x827321303210a2732130321021303271)) = box27686_18_gram792_run0 := by decide +kernel

private theorem box27686_18_gram792_run : box27686_18_gram780_right.bind (run row27686Orientation.signs 8 0x827321303210a2732130321021303271) = box27686_18_gram792_run0 :=
  box27686_18_gram792_run0_eq

private def box27686_18_gram792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram792_run0 0 0 1 7 (-92309950884087) false).map Grid.toRows)
private def box27686_18_gram792_left : Option (Grid 12) := box27686_18_gram792_leftRows.map Grid.ofRows
private theorem box27686_18_gram792_left_eq : splitChild? row27686Orientation.signs box27686_18_gram792_run0 0 0 1 7 (-92309950884087) false = box27686_18_gram792_left := by decide +kernel

private def box27686_18_gram792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram792_run0 0 0 1 7 (-92309950884087) true).map Grid.toRows)
private def box27686_18_gram792_right : Option (Grid 12) := box27686_18_gram792_rightRows.map Grid.ofRows
private theorem box27686_18_gram792_right_eq : splitChild? row27686Orientation.signs box27686_18_gram792_run0 0 0 1 7 (-92309950884087) true = box27686_18_gram792_right := by decide +kernel

private def box27686_18_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram792_left.bind (run row27686Orientation.signs 7 0x817287a182a1a281a27182718731))).map Grid.toRows)
private def box27686_18_gram793_run0 : Option (Grid 12) := box27686_18_gram793_run0Rows.map Grid.ofRows
private theorem box27686_18_gram793_run0_eq : (box27686_18_gram792_left.bind (run row27686Orientation.signs 7 0x817287a182a1a281a27182718731)) = box27686_18_gram793_run0 := by decide +kernel

private theorem box27686_18_gram793_run : box27686_18_gram792_left.bind (run row27686Orientation.signs 7 0x817287a182a1a281a27182718731) = box27686_18_gram793_run0 :=
  box27686_18_gram793_run0_eq

def box27686_18_gram793 : Tree 12 := .close 7 0x817287a182a1a281a27182718731
private theorem box27686_18_gram793_checked : box27686_18_gram793.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram792_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram793_run (by decide +kernel)

private def box27686_18_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram792_right.bind (run row27686Orientation.signs 7 0x71a881a787a1872182a1a2718731))).map Grid.toRows)
private def box27686_18_gram794_run0 : Option (Grid 12) := box27686_18_gram794_run0Rows.map Grid.ofRows
private theorem box27686_18_gram794_run0_eq : (box27686_18_gram792_right.bind (run row27686Orientation.signs 7 0x71a881a787a1872182a1a2718731)) = box27686_18_gram794_run0 := by decide +kernel

private theorem box27686_18_gram794_run : box27686_18_gram792_right.bind (run row27686Orientation.signs 7 0x71a881a787a1872182a1a2718731) = box27686_18_gram794_run0 :=
  box27686_18_gram794_run0_eq

def box27686_18_gram794 : Tree 12 := .close 7 0x71a881a787a1872182a1a2718731
private theorem box27686_18_gram794_checked : box27686_18_gram794.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram792_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram794_run (by decide +kernel)

def box27686_18_gram792 : Tree 12 := .split 8 0x827321303210a2732130321021303271 1 7 (-92309950884087) box27686_18_gram793 box27686_18_gram794
private theorem box27686_18_gram792_checked : box27686_18_gram792.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram780_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram792_run box27686_18_gram792_left_eq box27686_18_gram792_right_eq box27686_18_gram793_checked box27686_18_gram794_checked

def box27686_18_gram780 : Tree 12 := .split 0 0x0 3 7 (88208937866328) box27686_18_gram781 box27686_18_gram792
private theorem box27686_18_gram780_checked : box27686_18_gram780.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram779_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram780_run box27686_18_gram780_left_eq box27686_18_gram780_right_eq box27686_18_gram781_checked box27686_18_gram792_checked

private theorem box27686_18_gram795_run : box27686_18_gram779_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram779_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram779_right

private def box27686_18_gram795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram779_right 0 0 3 7 (88208937866328) false).map Grid.toRows)
private def box27686_18_gram795_left : Option (Grid 12) := box27686_18_gram795_leftRows.map Grid.ofRows
private theorem box27686_18_gram795_left_eq : splitChild? row27686Orientation.signs box27686_18_gram779_right 0 0 3 7 (88208937866328) false = box27686_18_gram795_left := by decide +kernel

private def box27686_18_gram795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram779_right 0 0 3 7 (88208937866328) true).map Grid.toRows)
private def box27686_18_gram795_right : Option (Grid 12) := box27686_18_gram795_rightRows.map Grid.ofRows
private theorem box27686_18_gram795_right_eq : splitChild? row27686Orientation.signs box27686_18_gram779_right 0 0 3 7 (88208937866328) true = box27686_18_gram795_right := by decide +kernel

private theorem box27686_18_gram796_run : box27686_18_gram795_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram795_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram795_left

private def box27686_18_gram796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram795_left 0 0 1 7 (-92309950884087) false).map Grid.toRows)
private def box27686_18_gram796_left : Option (Grid 12) := box27686_18_gram796_leftRows.map Grid.ofRows
private theorem box27686_18_gram796_left_eq : splitChild? row27686Orientation.signs box27686_18_gram795_left 0 0 1 7 (-92309950884087) false = box27686_18_gram796_left := by decide +kernel

private def box27686_18_gram796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram795_left 0 0 1 7 (-92309950884087) true).map Grid.toRows)
private def box27686_18_gram796_right : Option (Grid 12) := box27686_18_gram796_rightRows.map Grid.ofRows
private theorem box27686_18_gram796_right_eq : splitChild? row27686Orientation.signs box27686_18_gram795_left 0 0 1 7 (-92309950884087) true = box27686_18_gram796_right := by decide +kernel

private def box27686_18_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram796_left.bind (run row27686Orientation.signs 14 0x32102130321021303210a2732130321091732173a371437132717031))).map Grid.toRows)
private def box27686_18_gram797_run0 : Option (Grid 12) := box27686_18_gram797_run0Rows.map Grid.ofRows
private theorem box27686_18_gram797_run0_eq : (box27686_18_gram796_left.bind (run row27686Orientation.signs 14 0x32102130321021303210a2732130321091732173a371437132717031)) = box27686_18_gram797_run0 := by decide +kernel

private theorem box27686_18_gram797_run : box27686_18_gram796_left.bind (run row27686Orientation.signs 14 0x32102130321021303210a2732130321091732173a371437132717031) = box27686_18_gram797_run0 :=
  box27686_18_gram797_run0_eq

private def box27686_18_gram797_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram797_run0 0 0 1 10 (92309950884086) false).map Grid.toRows)
private def box27686_18_gram797_left : Option (Grid 12) := box27686_18_gram797_leftRows.map Grid.ofRows
private theorem box27686_18_gram797_left_eq : splitChild? row27686Orientation.signs box27686_18_gram797_run0 0 0 1 10 (92309950884086) false = box27686_18_gram797_left := by decide +kernel

private def box27686_18_gram797_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram797_run0 0 0 1 10 (92309950884086) true).map Grid.toRows)
private def box27686_18_gram797_right : Option (Grid 12) := box27686_18_gram797_rightRows.map Grid.ofRows
private theorem box27686_18_gram797_right_eq : splitChild? row27686Orientation.signs box27686_18_gram797_run0 0 0 1 10 (92309950884086) true = box27686_18_gram797_right := by decide +kernel

private def box27686_18_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram797_left.bind (run row27686Orientation.signs 10 0xa34140314351a051a321507375a154a1a471a271))).map Grid.toRows)
private def box27686_18_gram798_run0 : Option (Grid 12) := box27686_18_gram798_run0Rows.map Grid.ofRows
private theorem box27686_18_gram798_run0_eq : (box27686_18_gram797_left.bind (run row27686Orientation.signs 10 0xa34140314351a051a321507375a154a1a471a271)) = box27686_18_gram798_run0 := by decide +kernel

private theorem box27686_18_gram798_run : box27686_18_gram797_left.bind (run row27686Orientation.signs 10 0xa34140314351a051a321507375a154a1a471a271) = box27686_18_gram798_run0 :=
  box27686_18_gram798_run0_eq

private def box27686_18_gram798_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram798_run0 0 0 3 7 (76300079227523) false).map Grid.toRows)
private def box27686_18_gram798_left : Option (Grid 12) := box27686_18_gram798_leftRows.map Grid.ofRows
private theorem box27686_18_gram798_left_eq : splitChild? row27686Orientation.signs box27686_18_gram798_run0 0 0 3 7 (76300079227523) false = box27686_18_gram798_left := by decide +kernel

private def box27686_18_gram798_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram798_run0 0 0 3 7 (76300079227523) true).map Grid.toRows)
private def box27686_18_gram798_right : Option (Grid 12) := box27686_18_gram798_rightRows.map Grid.ofRows
private theorem box27686_18_gram798_right_eq : splitChild? row27686Orientation.signs box27686_18_gram798_run0 0 0 3 7 (76300079227523) true = box27686_18_gram798_right := by decide +kernel

private def box27686_18_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram798_left.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_18_gram799_run0 : Option (Grid 12) := box27686_18_gram799_run0Rows.map Grid.ofRows
private theorem box27686_18_gram799_run0_eq : (box27686_18_gram798_left.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_18_gram799_run0 := by decide +kernel

private theorem box27686_18_gram799_run : box27686_18_gram798_left.bind (run row27686Orientation.signs 2 0x40314371) = box27686_18_gram799_run0 :=
  box27686_18_gram799_run0_eq

private def box27686_18_gram799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram799_run0 0 0 1 7 (-103808708221116) false).map Grid.toRows)
private def box27686_18_gram799_left : Option (Grid 12) := box27686_18_gram799_leftRows.map Grid.ofRows
private theorem box27686_18_gram799_left_eq : splitChild? row27686Orientation.signs box27686_18_gram799_run0 0 0 1 7 (-103808708221116) false = box27686_18_gram799_left := by decide +kernel

private def box27686_18_gram799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram799_run0 0 0 1 7 (-103808708221116) true).map Grid.toRows)
private def box27686_18_gram799_right : Option (Grid 12) := box27686_18_gram799_rightRows.map Grid.ofRows
private theorem box27686_18_gram799_right_eq : splitChild? row27686Orientation.signs box27686_18_gram799_run0 0 0 1 7 (-103808708221116) true = box27686_18_gram799_right := by decide +kernel

private def box27686_18_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram799_left.bind (run row27686Orientation.signs 15 0x987387a19841974084a781a7917487a384939173a471a371437187317031))).map Grid.toRows)
private def box27686_18_gram800_run0 : Option (Grid 12) := box27686_18_gram800_run0Rows.map Grid.ofRows
private theorem box27686_18_gram800_run0_eq : (box27686_18_gram799_left.bind (run row27686Orientation.signs 15 0x987387a19841974084a781a7917487a384939173a471a371437187317031)) = box27686_18_gram800_run0 := by decide +kernel

private theorem box27686_18_gram800_run : box27686_18_gram799_left.bind (run row27686Orientation.signs 15 0x987387a19841974084a781a7917487a384939173a471a371437187317031) = box27686_18_gram800_run0 :=
  box27686_18_gram800_run0_eq

def box27686_18_gram800 : Tree 12 := .close 15 0x987387a19841974084a781a7917487a384939173a471a371437187317031
private theorem box27686_18_gram800_checked : box27686_18_gram800.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram799_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram800_run (by decide +kernel)

private def box27686_18_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram799_right.bind (run row27686Orientation.signs 12 0x849384a18471984084a787a384938073a471a37143718731))).map Grid.toRows)
private def box27686_18_gram801_run0 : Option (Grid 12) := box27686_18_gram801_run0Rows.map Grid.ofRows
private theorem box27686_18_gram801_run0_eq : (box27686_18_gram799_right.bind (run row27686Orientation.signs 12 0x849384a18471984084a787a384938073a471a37143718731)) = box27686_18_gram801_run0 := by decide +kernel

private theorem box27686_18_gram801_run : box27686_18_gram799_right.bind (run row27686Orientation.signs 12 0x849384a18471984084a787a384938073a471a37143718731) = box27686_18_gram801_run0 :=
  box27686_18_gram801_run0_eq

def box27686_18_gram801 : Tree 12 := .close 12 0x849384a18471984084a787a384938073a471a37143718731
private theorem box27686_18_gram801_checked : box27686_18_gram801.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram799_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram801_run (by decide +kernel)

def box27686_18_gram799 : Tree 12 := .split 2 0x40314371 1 7 (-103808708221116) box27686_18_gram800 box27686_18_gram801
private theorem box27686_18_gram799_checked : box27686_18_gram799.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram798_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram799_run box27686_18_gram799_left_eq box27686_18_gram799_right_eq box27686_18_gram800_checked box27686_18_gram801_checked

private def box27686_18_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram798_right.bind (run row27686Orientation.signs 15 0x9074978387a198418431403187a084a0983084a7a0738073437187317031))).map Grid.toRows)
private def box27686_18_gram802_run0 : Option (Grid 12) := box27686_18_gram802_run0Rows.map Grid.ofRows
private theorem box27686_18_gram802_run0_eq : (box27686_18_gram798_right.bind (run row27686Orientation.signs 15 0x9074978387a198418431403187a084a0983084a7a0738073437187317031)) = box27686_18_gram802_run0 := by decide +kernel

private theorem box27686_18_gram802_run : box27686_18_gram798_right.bind (run row27686Orientation.signs 15 0x9074978387a198418431403187a084a0983084a7a0738073437187317031) = box27686_18_gram802_run0 :=
  box27686_18_gram802_run0_eq

def box27686_18_gram802 : Tree 12 := .close 15 0x9074978387a198418431403187a084a0983084a7a0738073437187317031
private theorem box27686_18_gram802_checked : box27686_18_gram802.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram798_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram802_run (by decide +kernel)

def box27686_18_gram798 : Tree 12 := .split 10 0xa34140314351a051a321507375a154a1a471a271 3 7 (76300079227523) box27686_18_gram799 box27686_18_gram802
private theorem box27686_18_gram798_checked : box27686_18_gram798.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram797_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram798_run box27686_18_gram798_left_eq box27686_18_gram798_right_eq box27686_18_gram799_checked box27686_18_gram802_checked

private def box27686_18_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram797_right.bind (run row27686Orientation.signs 9 0xa34140314351a051507375a154a1a471a941))).map Grid.toRows)
private def box27686_18_gram803_run0 : Option (Grid 12) := box27686_18_gram803_run0Rows.map Grid.ofRows
private theorem box27686_18_gram803_run0_eq : (box27686_18_gram797_right.bind (run row27686Orientation.signs 9 0xa34140314351a051507375a154a1a471a941)) = box27686_18_gram803_run0 := by decide +kernel

private theorem box27686_18_gram803_run : box27686_18_gram797_right.bind (run row27686Orientation.signs 9 0xa34140314351a051507375a154a1a471a941) = box27686_18_gram803_run0 :=
  box27686_18_gram803_run0_eq

private def box27686_18_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram803_run0 0 0 3 7 (76300079227523) false).map Grid.toRows)
private def box27686_18_gram803_left : Option (Grid 12) := box27686_18_gram803_leftRows.map Grid.ofRows
private theorem box27686_18_gram803_left_eq : splitChild? row27686Orientation.signs box27686_18_gram803_run0 0 0 3 7 (76300079227523) false = box27686_18_gram803_left := by decide +kernel

private def box27686_18_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram803_run0 0 0 3 7 (76300079227523) true).map Grid.toRows)
private def box27686_18_gram803_right : Option (Grid 12) := box27686_18_gram803_rightRows.map Grid.ofRows
private theorem box27686_18_gram803_right_eq : splitChild? row27686Orientation.signs box27686_18_gram803_run0 0 0 3 7 (76300079227523) true = box27686_18_gram803_right := by decide +kernel

private def box27686_18_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram803_left.bind (run row27686Orientation.signs 17 0x9174978387a198a087a0807387a0a983807387a09830807387a0a940a07380737031))).map Grid.toRows)
private def box27686_18_gram804_run0 : Option (Grid 12) := box27686_18_gram804_run0Rows.map Grid.ofRows
private theorem box27686_18_gram804_run0_eq : (box27686_18_gram803_left.bind (run row27686Orientation.signs 17 0x9174978387a198a087a0807387a0a983807387a09830807387a0a940a07380737031)) = box27686_18_gram804_run0 := by decide +kernel

private theorem box27686_18_gram804_run : box27686_18_gram803_left.bind (run row27686Orientation.signs 17 0x9174978387a198a087a0807387a0a983807387a09830807387a0a940a07380737031) = box27686_18_gram804_run0 :=
  box27686_18_gram804_run0_eq

def box27686_18_gram804 : Tree 12 := .close 17 0x9174978387a198a087a0807387a0a983807387a09830807387a0a940a07380737031
private theorem box27686_18_gram804_checked : box27686_18_gram804.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram803_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram804_run (by decide +kernel)

private def box27686_18_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram803_right.bind (run row27686Orientation.signs 15 0x90a8a98380739841843187a084a0a940983084a79173a073807387317031))).map Grid.toRows)
private def box27686_18_gram805_run0 : Option (Grid 12) := box27686_18_gram805_run0Rows.map Grid.ofRows
private theorem box27686_18_gram805_run0_eq : (box27686_18_gram803_right.bind (run row27686Orientation.signs 15 0x90a8a98380739841843187a084a0a940983084a79173a073807387317031)) = box27686_18_gram805_run0 := by decide +kernel

private theorem box27686_18_gram805_run : box27686_18_gram803_right.bind (run row27686Orientation.signs 15 0x90a8a98380739841843187a084a0a940983084a79173a073807387317031) = box27686_18_gram805_run0 :=
  box27686_18_gram805_run0_eq

def box27686_18_gram805 : Tree 12 := .close 15 0x90a8a98380739841843187a084a0a940983084a79173a073807387317031
private theorem box27686_18_gram805_checked : box27686_18_gram805.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram803_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram805_run (by decide +kernel)

def box27686_18_gram803 : Tree 12 := .split 9 0xa34140314351a051507375a154a1a471a941 3 7 (76300079227523) box27686_18_gram804 box27686_18_gram805
private theorem box27686_18_gram803_checked : box27686_18_gram803.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram797_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram803_run box27686_18_gram803_left_eq box27686_18_gram803_right_eq box27686_18_gram804_checked box27686_18_gram805_checked

def box27686_18_gram797 : Tree 12 := .split 14 0x32102130321021303210a2732130321091732173a371437132717031 1 10 (92309950884086) box27686_18_gram798 box27686_18_gram803
private theorem box27686_18_gram797_checked : box27686_18_gram797.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram796_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram797_run box27686_18_gram797_left_eq box27686_18_gram797_right_eq box27686_18_gram798_checked box27686_18_gram803_checked

private def box27686_18_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram796_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_18_gram806_run0 : Option (Grid 12) := box27686_18_gram806_run0Rows.map Grid.ofRows
private theorem box27686_18_gram806_run0_eq : (box27686_18_gram796_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_18_gram806_run0 := by decide +kernel

private theorem box27686_18_gram806_run : box27686_18_gram796_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_18_gram806_run0 :=
  box27686_18_gram806_run0_eq

private def box27686_18_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram806_run0 0 0 1 10 (92309950884086) false).map Grid.toRows)
private def box27686_18_gram806_left : Option (Grid 12) := box27686_18_gram806_leftRows.map Grid.ofRows
private theorem box27686_18_gram806_left_eq : splitChild? row27686Orientation.signs box27686_18_gram806_run0 0 0 1 10 (92309950884086) false = box27686_18_gram806_left := by decide +kernel

private def box27686_18_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram806_run0 0 0 1 10 (92309950884086) true).map Grid.toRows)
private def box27686_18_gram806_right : Option (Grid 12) := box27686_18_gram806_rightRows.map Grid.ofRows
private theorem box27686_18_gram806_right_eq : splitChild? row27686Orientation.signs box27686_18_gram806_run0 0 0 1 10 (92309950884086) true = box27686_18_gram806_right := by decide +kernel

private def box27686_18_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram806_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_18_gram807_run0 : Option (Grid 12) := box27686_18_gram807_run0Rows.map Grid.ofRows
private theorem box27686_18_gram807_run0_eq : (box27686_18_gram806_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_18_gram807_run0 := by decide +kernel

private theorem box27686_18_gram807_run : box27686_18_gram806_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_18_gram807_run0 :=
  box27686_18_gram807_run0_eq

private def box27686_18_gram807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram807_run0 0 0 3 7 (76300079227523) false).map Grid.toRows)
private def box27686_18_gram807_left : Option (Grid 12) := box27686_18_gram807_leftRows.map Grid.ofRows
private theorem box27686_18_gram807_left_eq : splitChild? row27686Orientation.signs box27686_18_gram807_run0 0 0 3 7 (76300079227523) false = box27686_18_gram807_left := by decide +kernel

private def box27686_18_gram807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram807_run0 0 0 3 7 (76300079227523) true).map Grid.toRows)
private def box27686_18_gram807_right : Option (Grid 12) := box27686_18_gram807_rightRows.map Grid.ofRows
private theorem box27686_18_gram807_right_eq : splitChild? row27686Orientation.signs box27686_18_gram807_run0 0 0 3 7 (76300079227523) true = box27686_18_gram807_right := by decide +kernel

private def box27686_18_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram807_left.bind (run row27686Orientation.signs 12 0x817481738490983084a7807387a187a38493a37143717031))).map Grid.toRows)
private def box27686_18_gram808_run0 : Option (Grid 12) := box27686_18_gram808_run0Rows.map Grid.ofRows
private theorem box27686_18_gram808_run0_eq : (box27686_18_gram807_left.bind (run row27686Orientation.signs 12 0x817481738490983084a7807387a187a38493a37143717031)) = box27686_18_gram808_run0 := by decide +kernel

private theorem box27686_18_gram808_run : box27686_18_gram807_left.bind (run row27686Orientation.signs 12 0x817481738490983084a7807387a187a38493a37143717031) = box27686_18_gram808_run0 :=
  box27686_18_gram808_run0_eq

def box27686_18_gram808 : Tree 12 := .close 12 0x817481738490983084a7807387a187a38493a37143717031
private theorem box27686_18_gram808_checked : box27686_18_gram808.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram807_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram808_run (by decide +kernel)

private def box27686_18_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram807_right.bind (run row27686Orientation.signs 14 0x874184a08490983084938173807387a1403187a3a073a37143717031))).map Grid.toRows)
private def box27686_18_gram809_run0 : Option (Grid 12) := box27686_18_gram809_run0Rows.map Grid.ofRows
private theorem box27686_18_gram809_run0_eq : (box27686_18_gram807_right.bind (run row27686Orientation.signs 14 0x874184a08490983084938173807387a1403187a3a073a37143717031)) = box27686_18_gram809_run0 := by decide +kernel

private theorem box27686_18_gram809_run : box27686_18_gram807_right.bind (run row27686Orientation.signs 14 0x874184a08490983084938173807387a1403187a3a073a37143717031) = box27686_18_gram809_run0 :=
  box27686_18_gram809_run0_eq

def box27686_18_gram809 : Tree 12 := .close 14 0x874184a08490983084938173807387a1403187a3a073a37143717031
private theorem box27686_18_gram809_checked : box27686_18_gram809.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram807_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram809_run (by decide +kernel)

def box27686_18_gram807 : Tree 12 := .split 3 0x435154a1a471 3 7 (76300079227523) box27686_18_gram808 box27686_18_gram809
private theorem box27686_18_gram807_checked : box27686_18_gram807.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram806_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram807_run box27686_18_gram807_left_eq box27686_18_gram807_right_eq box27686_18_gram808_checked box27686_18_gram809_checked

private def box27686_18_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram806_right.bind (run row27686Orientation.signs 6 0x4351a051507375a154a1a471))).map Grid.toRows)
private def box27686_18_gram810_run0 : Option (Grid 12) := box27686_18_gram810_run0Rows.map Grid.ofRows
private theorem box27686_18_gram810_run0_eq : (box27686_18_gram806_right.bind (run row27686Orientation.signs 6 0x4351a051507375a154a1a471)) = box27686_18_gram810_run0 := by decide +kernel

private theorem box27686_18_gram810_run : box27686_18_gram806_right.bind (run row27686Orientation.signs 6 0x4351a051507375a154a1a471) = box27686_18_gram810_run0 :=
  box27686_18_gram810_run0_eq

private def box27686_18_gram810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram810_run0 0 0 3 7 (76300079227523) false).map Grid.toRows)
private def box27686_18_gram810_left : Option (Grid 12) := box27686_18_gram810_leftRows.map Grid.ofRows
private theorem box27686_18_gram810_left_eq : splitChild? row27686Orientation.signs box27686_18_gram810_run0 0 0 3 7 (76300079227523) false = box27686_18_gram810_left := by decide +kernel

private def box27686_18_gram810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram810_run0 0 0 3 7 (76300079227523) true).map Grid.toRows)
private def box27686_18_gram810_right : Option (Grid 12) := box27686_18_gram810_rightRows.map Grid.ofRows
private theorem box27686_18_gram810_right_eq : splitChild? row27686Orientation.signs box27686_18_gram810_run0 0 0 3 7 (76300079227523) true = box27686_18_gram810_right := by decide +kernel

private def box27686_18_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram810_left.bind (run row27686Orientation.signs 3 0x403191734371))).map Grid.toRows)
private def box27686_18_gram811_run0 : Option (Grid 12) := box27686_18_gram811_run0Rows.map Grid.ofRows
private theorem box27686_18_gram811_run0_eq : (box27686_18_gram810_left.bind (run row27686Orientation.signs 3 0x403191734371)) = box27686_18_gram811_run0 := by decide +kernel

private theorem box27686_18_gram811_run : box27686_18_gram810_left.bind (run row27686Orientation.signs 3 0x403191734371) = box27686_18_gram811_run0 :=
  box27686_18_gram811_run0_eq

private def box27686_18_gram811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram811_run0 0 0 1 7 (-80811193547058) false).map Grid.toRows)
private def box27686_18_gram811_left : Option (Grid 12) := box27686_18_gram811_leftRows.map Grid.ofRows
private theorem box27686_18_gram811_left_eq : splitChild? row27686Orientation.signs box27686_18_gram811_run0 0 0 1 7 (-80811193547058) false = box27686_18_gram811_left := by decide +kernel

private def box27686_18_gram811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram811_run0 0 0 1 7 (-80811193547058) true).map Grid.toRows)
private def box27686_18_gram811_right : Option (Grid 12) := box27686_18_gram811_rightRows.map Grid.ofRows
private theorem box27686_18_gram811_right_eq : splitChild? row27686Orientation.signs box27686_18_gram811_run0 0 0 1 7 (-80811193547058) true = box27686_18_gram811_right := by decide +kernel

private def box27686_18_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram811_left.bind (run row27686Orientation.signs 18 0xa0848493807387a19871847184a0974084a787a380a3a0739143a471a371437197417031))).map Grid.toRows)
private def box27686_18_gram812_run0 : Option (Grid 12) := box27686_18_gram812_run0Rows.map Grid.ofRows
private theorem box27686_18_gram812_run0_eq : (box27686_18_gram811_left.bind (run row27686Orientation.signs 18 0xa0848493807387a19871847184a0974084a787a380a3a0739143a471a371437197417031)) = box27686_18_gram812_run0 := by decide +kernel

private theorem box27686_18_gram812_run : box27686_18_gram811_left.bind (run row27686Orientation.signs 18 0xa0848493807387a19871847184a0974084a787a380a3a0739143a471a371437197417031) = box27686_18_gram812_run0 :=
  box27686_18_gram812_run0_eq

def box27686_18_gram812 : Tree 12 := .close 18 0xa0848493807387a19871847184a0974084a787a380a3a0739143a471a371437197417031
private theorem box27686_18_gram812_checked : box27686_18_gram812.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram811_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram812_run (by decide +kernel)

private def box27686_18_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram811_right.bind (run row27686Orientation.signs 32 0x10a881a780a4a184a08487938493819398739173807387a1a0918741973184a08190a48091748493a98397838473807387a198714031974087a3a0739143a471a371437197417031))).map Grid.toRows)
private def box27686_18_gram813_run0 : Option (Grid 12) := box27686_18_gram813_run0Rows.map Grid.ofRows
private theorem box27686_18_gram813_run0_eq : (box27686_18_gram811_right.bind (run row27686Orientation.signs 32 0x10a881a780a4a184a08487938493819398739173807387a1a0918741973184a08190a48091748493a98397838473807387a198714031974087a3a0739143a471a371437197417031)) = box27686_18_gram813_run0 := by decide +kernel

private def box27686_18_gram813_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram813_run0.bind (run row27686Orientation.signs 4 0x10a881a780a4a184))).map Grid.toRows)
private def box27686_18_gram813_run32 : Option (Grid 12) := box27686_18_gram813_run32Rows.map Grid.ofRows
private theorem box27686_18_gram813_run32_eq : (box27686_18_gram813_run0.bind (run row27686Orientation.signs 4 0x10a881a780a4a184)) = box27686_18_gram813_run32 := by decide +kernel

private theorem box27686_18_gram813_run : box27686_18_gram811_right.bind (run row27686Orientation.signs 36 0x10a881a780a4a184a08487938493819398739173807387a1a0918741973184a08190a48091748493a98397838473807387a198714031974087a3a0739143a471a371437197417031) = box27686_18_gram813_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x10a881a780a4a184a08487938493819398739173807387a1a0918741973184a08190a48091748493a98397838473807387a198714031974087a3a0739143a471a371437197417031 box27686_18_gram813_run0_eq (box27686_18_gram813_run32_eq)

def box27686_18_gram813 : Tree 12 := .close 36 0x10a881a780a4a184a08487938493819398739173807387a1a0918741973184a08190a48091748493a98397838473807387a198714031974087a3a0739143a471a371437197417031
private theorem box27686_18_gram813_checked : box27686_18_gram813.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram811_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram813_run (by decide +kernel)

def box27686_18_gram811 : Tree 12 := .split 3 0x403191734371 1 7 (-80811193547058) box27686_18_gram812 box27686_18_gram813
private theorem box27686_18_gram811_checked : box27686_18_gram811.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram810_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram811_run box27686_18_gram811_left_eq box27686_18_gram811_right_eq box27686_18_gram812_checked box27686_18_gram813_checked

private def box27686_18_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram810_right.bind (run row27686Orientation.signs 1 0xa941))).map Grid.toRows)
private def box27686_18_gram814_run0 : Option (Grid 12) := box27686_18_gram814_run0Rows.map Grid.ofRows
private theorem box27686_18_gram814_run0_eq : (box27686_18_gram810_right.bind (run row27686Orientation.signs 1 0xa941)) = box27686_18_gram814_run0 := by decide +kernel

private theorem box27686_18_gram814_run : box27686_18_gram810_right.bind (run row27686Orientation.signs 1 0xa941) = box27686_18_gram814_run0 :=
  box27686_18_gram814_run0_eq

private def box27686_18_gram814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram814_run0 0 0 1 7 (-80811193547058) false).map Grid.toRows)
private def box27686_18_gram814_left : Option (Grid 12) := box27686_18_gram814_leftRows.map Grid.ofRows
private theorem box27686_18_gram814_left_eq : splitChild? row27686Orientation.signs box27686_18_gram814_run0 0 0 1 7 (-80811193547058) false = box27686_18_gram814_left := by decide +kernel

private def box27686_18_gram814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram814_run0 0 0 1 7 (-80811193547058) true).map Grid.toRows)
private def box27686_18_gram814_right : Option (Grid 12) := box27686_18_gram814_rightRows.map Grid.ofRows
private theorem box27686_18_gram814_right_eq : splitChild? row27686Orientation.signs box27686_18_gram814_run0 0 0 1 7 (-80811193547058) true = box27686_18_gram814_right := by decide +kernel

private def box27686_18_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram814_left.bind (run row27686Orientation.signs 19 0xa0848493807387a198a084a0a940984084a787a38493a983a0738073a471a371437187317031))).map Grid.toRows)
private def box27686_18_gram815_run0 : Option (Grid 12) := box27686_18_gram815_run0Rows.map Grid.ofRows
private theorem box27686_18_gram815_run0_eq : (box27686_18_gram814_left.bind (run row27686Orientation.signs 19 0xa0848493807387a198a084a0a940984084a787a38493a983a0738073a471a371437187317031)) = box27686_18_gram815_run0 := by decide +kernel

private theorem box27686_18_gram815_run : box27686_18_gram814_left.bind (run row27686Orientation.signs 19 0xa0848493807387a198a084a0a940984084a787a38493a983a0738073a471a371437187317031) = box27686_18_gram815_run0 :=
  box27686_18_gram815_run0_eq

def box27686_18_gram815 : Tree 12 := .close 19 0xa0848493807387a198a084a0a940984084a787a38493a983a0738073a471a371437187317031
private theorem box27686_18_gram815_checked : box27686_18_gram815.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram814_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram815_run (by decide +kernel)

private def box27686_18_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram814_right.bind (run row27686Orientation.signs 26 0x10a881a780a4a184a084819391739843874184a08490917484939783807387a198719741403187a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_18_gram816_run0 : Option (Grid 12) := box27686_18_gram816_run0Rows.map Grid.ofRows
private theorem box27686_18_gram816_run0_eq : (box27686_18_gram814_right.bind (run row27686Orientation.signs 26 0x10a881a780a4a184a084819391739843874184a08490917484939783807387a198719741403187a3a0739143a471a37143717031)) = box27686_18_gram816_run0 := by decide +kernel

private theorem box27686_18_gram816_run : box27686_18_gram814_right.bind (run row27686Orientation.signs 26 0x10a881a780a4a184a084819391739843874184a08490917484939783807387a198719741403187a3a0739143a471a37143717031) = box27686_18_gram816_run0 :=
  box27686_18_gram816_run0_eq

def box27686_18_gram816 : Tree 12 := .close 26 0x10a881a780a4a184a084819391739843874184a08490917484939783807387a198719741403187a3a0739143a471a37143717031
private theorem box27686_18_gram816_checked : box27686_18_gram816.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram814_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram816_run (by decide +kernel)

def box27686_18_gram814 : Tree 12 := .split 1 0xa941 1 7 (-80811193547058) box27686_18_gram815 box27686_18_gram816
private theorem box27686_18_gram814_checked : box27686_18_gram814.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram810_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram814_run box27686_18_gram814_left_eq box27686_18_gram814_right_eq box27686_18_gram815_checked box27686_18_gram816_checked

def box27686_18_gram810 : Tree 12 := .split 6 0x4351a051507375a154a1a471 3 7 (76300079227523) box27686_18_gram811 box27686_18_gram814
private theorem box27686_18_gram810_checked : box27686_18_gram810.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram806_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram810_run box27686_18_gram810_left_eq box27686_18_gram810_right_eq box27686_18_gram811_checked box27686_18_gram814_checked

def box27686_18_gram806 : Tree 12 := .split 1 0x7031 1 10 (92309950884086) box27686_18_gram807 box27686_18_gram810
private theorem box27686_18_gram806_checked : box27686_18_gram806.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram796_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram806_run box27686_18_gram806_left_eq box27686_18_gram806_right_eq box27686_18_gram807_checked box27686_18_gram810_checked

def box27686_18_gram796 : Tree 12 := .split 0 0x0 1 7 (-92309950884087) box27686_18_gram797 box27686_18_gram806
private theorem box27686_18_gram796_checked : box27686_18_gram796.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram795_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram796_run box27686_18_gram796_left_eq box27686_18_gram796_right_eq box27686_18_gram797_checked box27686_18_gram806_checked

private def box27686_18_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram795_right.bind (run row27686Orientation.signs 7 0x21303210a2732130321021303271))).map Grid.toRows)
private def box27686_18_gram817_run0 : Option (Grid 12) := box27686_18_gram817_run0Rows.map Grid.ofRows
private theorem box27686_18_gram817_run0_eq : (box27686_18_gram795_right.bind (run row27686Orientation.signs 7 0x21303210a2732130321021303271)) = box27686_18_gram817_run0 := by decide +kernel

private theorem box27686_18_gram817_run : box27686_18_gram795_right.bind (run row27686Orientation.signs 7 0x21303210a2732130321021303271) = box27686_18_gram817_run0 :=
  box27686_18_gram817_run0_eq

private def box27686_18_gram817_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram817_run0 0 0 1 7 (-92309950884087) false).map Grid.toRows)
private def box27686_18_gram817_left : Option (Grid 12) := box27686_18_gram817_leftRows.map Grid.ofRows
private theorem box27686_18_gram817_left_eq : splitChild? row27686Orientation.signs box27686_18_gram817_run0 0 0 1 7 (-92309950884087) false = box27686_18_gram817_left := by decide +kernel

private def box27686_18_gram817_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram817_run0 0 0 1 7 (-92309950884087) true).map Grid.toRows)
private def box27686_18_gram817_right : Option (Grid 12) := box27686_18_gram817_rightRows.map Grid.ofRows
private theorem box27686_18_gram817_right_eq : splitChild? row27686Orientation.signs box27686_18_gram817_run0 0 0 1 7 (-92309950884087) true = box27686_18_gram817_right := by decide +kernel

private def box27686_18_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram817_left.bind (run row27686Orientation.signs 22 0x917497839832873282a1a2719231823173212130321081a27132a27192308230213032108273917321733271))).map Grid.toRows)
private def box27686_18_gram818_run0 : Option (Grid 12) := box27686_18_gram818_run0Rows.map Grid.ofRows
private theorem box27686_18_gram818_run0_eq : (box27686_18_gram817_left.bind (run row27686Orientation.signs 22 0x917497839832873282a1a2719231823173212130321081a27132a27192308230213032108273917321733271)) = box27686_18_gram818_run0 := by decide +kernel

private theorem box27686_18_gram818_run : box27686_18_gram817_left.bind (run row27686Orientation.signs 22 0x917497839832873282a1a2719231823173212130321081a27132a27192308230213032108273917321733271) = box27686_18_gram818_run0 :=
  box27686_18_gram818_run0_eq

def box27686_18_gram818 : Tree 12 := .close 22 0x917497839832873282a1a2719231823173212130321081a27132a27192308230213032108273917321733271
private theorem box27686_18_gram818_checked : box27686_18_gram818.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram817_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram818_run (by decide +kernel)

private def box27686_18_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram817_right.bind (run row27686Orientation.signs 4 0x8073437187317031))).map Grid.toRows)
private def box27686_18_gram819_run0 : Option (Grid 12) := box27686_18_gram819_run0Rows.map Grid.ofRows
private theorem box27686_18_gram819_run0_eq : (box27686_18_gram817_right.bind (run row27686Orientation.signs 4 0x8073437187317031)) = box27686_18_gram819_run0 := by decide +kernel

private theorem box27686_18_gram819_run : box27686_18_gram817_right.bind (run row27686Orientation.signs 4 0x8073437187317031) = box27686_18_gram819_run0 :=
  box27686_18_gram819_run0_eq

private def box27686_18_gram819_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram819_run0 0 0 1 10 (92309950884086) false).map Grid.toRows)
private def box27686_18_gram819_left : Option (Grid 12) := box27686_18_gram819_leftRows.map Grid.ofRows
private theorem box27686_18_gram819_left_eq : splitChild? row27686Orientation.signs box27686_18_gram819_run0 0 0 1 10 (92309950884086) false = box27686_18_gram819_left := by decide +kernel

private def box27686_18_gram819_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram819_run0 0 0 1 10 (92309950884086) true).map Grid.toRows)
private def box27686_18_gram819_right : Option (Grid 12) := box27686_18_gram819_rightRows.map Grid.ofRows
private theorem box27686_18_gram819_right_eq : splitChild? row27686Orientation.signs box27686_18_gram819_run0 0 0 1 10 (92309950884086) true = box27686_18_gram819_right := by decide +kernel

private def box27686_18_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram819_left.bind (run row27686Orientation.signs 12 0x984084934031984084934351a05184a7504354a1a471a271))).map Grid.toRows)
private def box27686_18_gram820_run0 : Option (Grid 12) := box27686_18_gram820_run0Rows.map Grid.ofRows
private theorem box27686_18_gram820_run0_eq : (box27686_18_gram819_left.bind (run row27686Orientation.signs 12 0x984084934031984084934351a05184a7504354a1a471a271)) = box27686_18_gram820_run0 := by decide +kernel

private theorem box27686_18_gram820_run : box27686_18_gram819_left.bind (run row27686Orientation.signs 12 0x984084934031984084934351a05184a7504354a1a471a271) = box27686_18_gram820_run0 :=
  box27686_18_gram820_run0_eq

private def box27686_18_gram820_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram820_run0 0 0 3 7 (100117796505132) false).map Grid.toRows)
private def box27686_18_gram820_left : Option (Grid 12) := box27686_18_gram820_leftRows.map Grid.ofRows
private theorem box27686_18_gram820_left_eq : splitChild? row27686Orientation.signs box27686_18_gram820_run0 0 0 3 7 (100117796505132) false = box27686_18_gram820_left := by decide +kernel

private def box27686_18_gram820_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram820_run0 0 0 3 7 (100117796505132) true).map Grid.toRows)
private def box27686_18_gram820_right : Option (Grid 12) := box27686_18_gram820_rightRows.map Grid.ofRows
private theorem box27686_18_gram820_right_eq : splitChild? row27686Orientation.signs box27686_18_gram820_run0 0 0 3 7 (100117796505132) true = box27686_18_gram820_right := by decide +kernel

private def box27686_18_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram820_left.bind (run row27686Orientation.signs 19 0x8174817387a184a08490984084a7807387a282a14031849084938273a0738073a37143717031))).map Grid.toRows)
private def box27686_18_gram821_run0 : Option (Grid 12) := box27686_18_gram821_run0Rows.map Grid.ofRows
private theorem box27686_18_gram821_run0_eq : (box27686_18_gram820_left.bind (run row27686Orientation.signs 19 0x8174817387a184a08490984084a7807387a282a14031849084938273a0738073a37143717031)) = box27686_18_gram821_run0 := by decide +kernel

private theorem box27686_18_gram821_run : box27686_18_gram820_left.bind (run row27686Orientation.signs 19 0x8174817387a184a08490984084a7807387a282a14031849084938273a0738073a37143717031) = box27686_18_gram821_run0 :=
  box27686_18_gram821_run0_eq

def box27686_18_gram821 : Tree 12 := .close 19 0x8174817387a184a08490984084a7807387a282a14031849084938273a0738073a37143717031
private theorem box27686_18_gram821_checked : box27686_18_gram821.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram820_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram821_run (by decide +kernel)

private def box27686_18_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram820_right.bind (run row27686Orientation.signs 9 0x87a1873187a071a8a0738073a37187317031))).map Grid.toRows)
private def box27686_18_gram822_run0 : Option (Grid 12) := box27686_18_gram822_run0Rows.map Grid.ofRows
private theorem box27686_18_gram822_run0_eq : (box27686_18_gram820_right.bind (run row27686Orientation.signs 9 0x87a1873187a071a8a0738073a37187317031)) = box27686_18_gram822_run0 := by decide +kernel

private theorem box27686_18_gram822_run : box27686_18_gram820_right.bind (run row27686Orientation.signs 9 0x87a1873187a071a8a0738073a37187317031) = box27686_18_gram822_run0 :=
  box27686_18_gram822_run0_eq

def box27686_18_gram822 : Tree 12 := .close 9 0x87a1873187a071a8a0738073a37187317031
private theorem box27686_18_gram822_checked : box27686_18_gram822.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram820_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram822_run (by decide +kernel)

def box27686_18_gram820 : Tree 12 := .split 12 0x984084934031984084934351a05184a7504354a1a471a271 3 7 (100117796505132) box27686_18_gram821 box27686_18_gram822
private theorem box27686_18_gram820_checked : box27686_18_gram820.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram819_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram820_run box27686_18_gram820_left_eq box27686_18_gram820_right_eq box27686_18_gram821_checked box27686_18_gram822_checked

private def box27686_18_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram819_right.bind (run row27686Orientation.signs 9 0xa051403150734351a94184a775a154a1a471))).map Grid.toRows)
private def box27686_18_gram823_run0 : Option (Grid 12) := box27686_18_gram823_run0Rows.map Grid.ofRows
private theorem box27686_18_gram823_run0_eq : (box27686_18_gram819_right.bind (run row27686Orientation.signs 9 0xa051403150734351a94184a775a154a1a471)) = box27686_18_gram823_run0 := by decide +kernel

private theorem box27686_18_gram823_run : box27686_18_gram819_right.bind (run row27686Orientation.signs 9 0xa051403150734351a94184a775a154a1a471) = box27686_18_gram823_run0 :=
  box27686_18_gram823_run0_eq

private def box27686_18_gram823_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram823_run0 0 0 3 7 (100117796505132) false).map Grid.toRows)
private def box27686_18_gram823_left : Option (Grid 12) := box27686_18_gram823_leftRows.map Grid.ofRows
private theorem box27686_18_gram823_left_eq : splitChild? row27686Orientation.signs box27686_18_gram823_run0 0 0 3 7 (100117796505132) false = box27686_18_gram823_left := by decide +kernel

private def box27686_18_gram823_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram823_run0 0 0 3 7 (100117796505132) true).map Grid.toRows)
private def box27686_18_gram823_right : Option (Grid 12) := box27686_18_gram823_rightRows.map Grid.ofRows
private theorem box27686_18_gram823_right_eq : splitChild? row27686Orientation.signs box27686_18_gram823_run0 0 0 3 7 (100117796505132) true = box27686_18_gram823_right := by decide +kernel

private def box27686_18_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram823_left.bind (run row27686Orientation.signs 27 0x807387a0807387a084a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031))).map Grid.toRows)
private def box27686_18_gram824_run0 : Option (Grid 12) := box27686_18_gram824_run0Rows.map Grid.ofRows
private theorem box27686_18_gram824_run0_eq : (box27686_18_gram823_left.bind (run row27686Orientation.signs 27 0x807387a0807387a084a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031)) = box27686_18_gram824_run0 := by decide +kernel

private theorem box27686_18_gram824_run : box27686_18_gram823_left.bind (run row27686Orientation.signs 27 0x807387a0807387a084a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031) = box27686_18_gram824_run0 :=
  box27686_18_gram824_run0_eq

private def box27686_18_gram824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram824_run0 0 0 1 7 (-80811193547058) false).map Grid.toRows)
private def box27686_18_gram824_left : Option (Grid 12) := box27686_18_gram824_leftRows.map Grid.ofRows
private theorem box27686_18_gram824_left_eq : splitChild? row27686Orientation.signs box27686_18_gram824_run0 0 0 1 7 (-80811193547058) false = box27686_18_gram824_left := by decide +kernel

private def box27686_18_gram824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram824_run0 0 0 1 7 (-80811193547058) true).map Grid.toRows)
private def box27686_18_gram824_right : Option (Grid 12) := box27686_18_gram824_rightRows.map Grid.ofRows
private theorem box27686_18_gram824_right_eq : splitChild? row27686Orientation.signs box27686_18_gram824_run0 0 0 1 7 (-80811193547058) true = box27686_18_gram824_right := by decide +kernel

private def box27686_18_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram824_left.bind (run row27686Orientation.signs 12 0x80a1813080a4a08484938073a4714371703187a084a09840))).map Grid.toRows)
private def box27686_18_gram825_run0 : Option (Grid 12) := box27686_18_gram825_run0Rows.map Grid.ofRows
private theorem box27686_18_gram825_run0_eq : (box27686_18_gram824_left.bind (run row27686Orientation.signs 12 0x80a1813080a4a08484938073a4714371703187a084a09840)) = box27686_18_gram825_run0 := by decide +kernel

private theorem box27686_18_gram825_run : box27686_18_gram824_left.bind (run row27686Orientation.signs 12 0x80a1813080a4a08484938073a4714371703187a084a09840) = box27686_18_gram825_run0 :=
  box27686_18_gram825_run0_eq

def box27686_18_gram825 : Tree 12 := .close 12 0x80a1813080a4a08484938073a4714371703187a084a09840
private theorem box27686_18_gram825_checked : box27686_18_gram825.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram824_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram825_run (by decide +kernel)

private def box27686_18_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram824_right.bind (run row27686Orientation.signs 17 0x90a88073984387a1a940a08484938193a07380739143a471a3714371703187a09840))).map Grid.toRows)
private def box27686_18_gram826_run0 : Option (Grid 12) := box27686_18_gram826_run0Rows.map Grid.ofRows
private theorem box27686_18_gram826_run0_eq : (box27686_18_gram824_right.bind (run row27686Orientation.signs 17 0x90a88073984387a1a940a08484938193a07380739143a471a3714371703187a09840)) = box27686_18_gram826_run0 := by decide +kernel

private theorem box27686_18_gram826_run : box27686_18_gram824_right.bind (run row27686Orientation.signs 17 0x90a88073984387a1a940a08484938193a07380739143a471a3714371703187a09840) = box27686_18_gram826_run0 :=
  box27686_18_gram826_run0_eq

def box27686_18_gram826 : Tree 12 := .close 17 0x90a88073984387a1a940a08484938193a07380739143a471a3714371703187a09840
private theorem box27686_18_gram826_checked : box27686_18_gram826.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram824_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram826_run (by decide +kernel)

def box27686_18_gram824 : Tree 12 := .split 27 0x807387a0807387a084a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031 1 7 (-80811193547058) box27686_18_gram825 box27686_18_gram826
private theorem box27686_18_gram824_checked : box27686_18_gram824.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram823_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram824_run box27686_18_gram824_left_eq box27686_18_gram824_right_eq box27686_18_gram825_checked box27686_18_gram826_checked

private def box27686_18_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram823_right.bind (run row27686Orientation.signs 18 0xa9719731a980719491749783807387a198a087a0a940984084939173a0738073a3717031))).map Grid.toRows)
private def box27686_18_gram827_run0 : Option (Grid 12) := box27686_18_gram827_run0Rows.map Grid.ofRows
private theorem box27686_18_gram827_run0_eq : (box27686_18_gram823_right.bind (run row27686Orientation.signs 18 0xa9719731a980719491749783807387a198a087a0a940984084939173a0738073a3717031)) = box27686_18_gram827_run0 := by decide +kernel

private theorem box27686_18_gram827_run : box27686_18_gram823_right.bind (run row27686Orientation.signs 18 0xa9719731a980719491749783807387a198a087a0a940984084939173a0738073a3717031) = box27686_18_gram827_run0 :=
  box27686_18_gram827_run0_eq

def box27686_18_gram827 : Tree 12 := .close 18 0xa9719731a980719491749783807387a198a087a0a940984084939173a0738073a3717031
private theorem box27686_18_gram827_checked : box27686_18_gram827.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram823_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram827_run (by decide +kernel)

def box27686_18_gram823 : Tree 12 := .split 9 0xa051403150734351a94184a775a154a1a471 3 7 (100117796505132) box27686_18_gram824 box27686_18_gram827
private theorem box27686_18_gram823_checked : box27686_18_gram823.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram819_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram823_run box27686_18_gram823_left_eq box27686_18_gram823_right_eq box27686_18_gram824_checked box27686_18_gram827_checked

def box27686_18_gram819 : Tree 12 := .split 4 0x8073437187317031 1 10 (92309950884086) box27686_18_gram820 box27686_18_gram823
private theorem box27686_18_gram819_checked : box27686_18_gram819.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram817_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram819_run box27686_18_gram819_left_eq box27686_18_gram819_right_eq box27686_18_gram820_checked box27686_18_gram823_checked

def box27686_18_gram817 : Tree 12 := .split 7 0x21303210a2732130321021303271 1 7 (-92309950884087) box27686_18_gram818 box27686_18_gram819
private theorem box27686_18_gram817_checked : box27686_18_gram817.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram795_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram817_run box27686_18_gram817_left_eq box27686_18_gram817_right_eq box27686_18_gram818_checked box27686_18_gram819_checked

def box27686_18_gram795 : Tree 12 := .split 0 0x0 3 7 (88208937866328) box27686_18_gram796 box27686_18_gram817
private theorem box27686_18_gram795_checked : box27686_18_gram795.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram779_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram795_run box27686_18_gram795_left_eq box27686_18_gram795_right_eq box27686_18_gram796_checked box27686_18_gram817_checked

def box27686_18_gram779 : Tree 12 := .split 0 0x0 1 10 (69312436210029) box27686_18_gram780 box27686_18_gram795
theorem box27686_18_gram779_checked : box27686_18_gram779.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram778_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram779_run box27686_18_gram779_left_eq box27686_18_gram779_right_eq box27686_18_gram780_checked box27686_18_gram795_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
