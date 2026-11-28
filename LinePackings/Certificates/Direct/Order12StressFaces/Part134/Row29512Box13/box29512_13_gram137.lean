module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box13.Bounds

/-! # Gram checks for row 29512 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29512_13_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram123_right.bind (run row29512Orientation.signs 1 0x8320))).map Grid.toRows)
private def box29512_13_gram137_run0 : Option (Grid 12) := box29512_13_gram137_run0Rows.map Grid.ofRows
private theorem box29512_13_gram137_run0_eq : (box29512_13_gram123_right.bind (run row29512Orientation.signs 1 0x8320)) = box29512_13_gram137_run0 := by decide +kernel

private theorem box29512_13_gram137_run : box29512_13_gram123_right.bind (run row29512Orientation.signs 1 0x8320) = box29512_13_gram137_run0 :=
  box29512_13_gram137_run0_eq

private def box29512_13_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram137_run0 0 0 4 8 (-84331571393968) false).map Grid.toRows)
private def box29512_13_gram137_left : Option (Grid 12) := box29512_13_gram137_leftRows.map Grid.ofRows
private theorem box29512_13_gram137_left_eq : splitChild? row29512Orientation.signs box29512_13_gram137_run0 0 0 4 8 (-84331571393968) false = box29512_13_gram137_left := by decide +kernel

private def box29512_13_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram137_run0 0 0 4 8 (-84331571393968) true).map Grid.toRows)
private def box29512_13_gram137_right : Option (Grid 12) := box29512_13_gram137_rightRows.map Grid.ofRows
private theorem box29512_13_gram137_right_eq : splitChild? row29512Orientation.signs box29512_13_gram137_run0 0 0 4 8 (-84331571393968) true = box29512_13_gram137_right := by decide +kernel

private theorem box29512_13_gram138_run : box29512_13_gram137_left.bind (run row29512Orientation.signs 0 0x0) = box29512_13_gram137_left :=
  run_from_zero row29512Orientation.signs 0 box29512_13_gram137_left

private def box29512_13_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram137_left 0 0 0 8 (197880221854728) false).map Grid.toRows)
private def box29512_13_gram138_left : Option (Grid 12) := box29512_13_gram138_leftRows.map Grid.ofRows
private theorem box29512_13_gram138_left_eq : splitChild? row29512Orientation.signs box29512_13_gram137_left 0 0 0 8 (197880221854728) false = box29512_13_gram138_left := by decide +kernel

private def box29512_13_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram137_left 0 0 0 8 (197880221854728) true).map Grid.toRows)
private def box29512_13_gram138_right : Option (Grid 12) := box29512_13_gram138_rightRows.map Grid.ofRows
private theorem box29512_13_gram138_right_eq : splitChild? row29512Orientation.signs box29512_13_gram137_left 0 0 0 8 (197880221854728) true = box29512_13_gram138_right := by decide +kernel

private def box29512_13_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram138_left.bind (run row29512Orientation.signs 9 0x61a5a685a184a174a7848742428081408130))).map Grid.toRows)
private def box29512_13_gram139_run0 : Option (Grid 12) := box29512_13_gram139_run0Rows.map Grid.ofRows
private theorem box29512_13_gram139_run0_eq : (box29512_13_gram138_left.bind (run row29512Orientation.signs 9 0x61a5a685a184a174a7848742428081408130)) = box29512_13_gram139_run0 := by decide +kernel

private theorem box29512_13_gram139_run : box29512_13_gram138_left.bind (run row29512Orientation.signs 9 0x61a5a685a184a174a7848742428081408130) = box29512_13_gram139_run0 :=
  box29512_13_gram139_run0_eq

private def box29512_13_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram139_run0 0 0 4 8 (-89996499323132) false).map Grid.toRows)
private def box29512_13_gram139_left : Option (Grid 12) := box29512_13_gram139_leftRows.map Grid.ofRows
private theorem box29512_13_gram139_left_eq : splitChild? row29512Orientation.signs box29512_13_gram139_run0 0 0 4 8 (-89996499323132) false = box29512_13_gram139_left := by decide +kernel

private def box29512_13_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram139_run0 0 0 4 8 (-89996499323132) true).map Grid.toRows)
private def box29512_13_gram139_right : Option (Grid 12) := box29512_13_gram139_rightRows.map Grid.ofRows
private theorem box29512_13_gram139_right_eq : splitChild? row29512Orientation.signs box29512_13_gram139_run0 0 0 4 8 (-89996499323132) true = box29512_13_gram139_right := by decide +kernel

private def box29512_13_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram139_left.bind (run row29512Orientation.signs 9 0x61a5a651a184618464727681428087408140))).map Grid.toRows)
private def box29512_13_gram140_run0 : Option (Grid 12) := box29512_13_gram140_run0Rows.map Grid.ofRows
private theorem box29512_13_gram140_run0_eq : (box29512_13_gram139_left.bind (run row29512Orientation.signs 9 0x61a5a651a184618464727681428087408140)) = box29512_13_gram140_run0 := by decide +kernel

private theorem box29512_13_gram140_run : box29512_13_gram139_left.bind (run row29512Orientation.signs 9 0x61a5a651a184618464727681428087408140) = box29512_13_gram140_run0 :=
  box29512_13_gram140_run0_eq

private def box29512_13_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram140_run0 0 0 0 8 (192340339864306) false).map Grid.toRows)
private def box29512_13_gram140_left : Option (Grid 12) := box29512_13_gram140_leftRows.map Grid.ofRows
private theorem box29512_13_gram140_left_eq : splitChild? row29512Orientation.signs box29512_13_gram140_run0 0 0 0 8 (192340339864306) false = box29512_13_gram140_left := by decide +kernel

private def box29512_13_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram140_run0 0 0 0 8 (192340339864306) true).map Grid.toRows)
private def box29512_13_gram140_right : Option (Grid 12) := box29512_13_gram140_rightRows.map Grid.ofRows
private theorem box29512_13_gram140_right_eq : splitChild? row29512Orientation.signs box29512_13_gram140_run0 0 0 0 8 (192340339864306) true = box29512_13_gram140_right := by decide +kernel

private def box29512_13_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram140_left.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140))).map Grid.toRows)
private def box29512_13_gram141_run0 : Option (Grid 12) := box29512_13_gram141_run0Rows.map Grid.ofRows
private theorem box29512_13_gram141_run0_eq : (box29512_13_gram140_left.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140)) = box29512_13_gram141_run0 := by decide +kernel

private theorem box29512_13_gram141_run : box29512_13_gram140_left.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140) = box29512_13_gram141_run0 :=
  box29512_13_gram141_run0_eq

def box29512_13_gram141 : Tree 12 := .close 9 0xa165a684a184618464728642648142808140
private theorem box29512_13_gram141_checked : box29512_13_gram141.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram140_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram141_run (by decide +kernel)

private def box29512_13_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram140_right.bind (run row29512Orientation.signs 12 0xa165a68461848642648161a5a68464728642648142808140))).map Grid.toRows)
private def box29512_13_gram142_run0 : Option (Grid 12) := box29512_13_gram142_run0Rows.map Grid.ofRows
private theorem box29512_13_gram142_run0_eq : (box29512_13_gram140_right.bind (run row29512Orientation.signs 12 0xa165a68461848642648161a5a68464728642648142808140)) = box29512_13_gram142_run0 := by decide +kernel

private theorem box29512_13_gram142_run : box29512_13_gram140_right.bind (run row29512Orientation.signs 12 0xa165a68461848642648161a5a68464728642648142808140) = box29512_13_gram142_run0 :=
  box29512_13_gram142_run0_eq

def box29512_13_gram142 : Tree 12 := .close 12 0xa165a68461848642648161a5a68464728642648142808140
private theorem box29512_13_gram142_checked : box29512_13_gram142.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram140_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram142_run (by decide +kernel)

def box29512_13_gram140 : Tree 12 := .split 9 0x61a5a651a184618464727681428087408140 0 8 (192340339864306) box29512_13_gram141 box29512_13_gram142
private theorem box29512_13_gram140_checked : box29512_13_gram140.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram139_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram140_run box29512_13_gram140_left_eq box29512_13_gram140_right_eq box29512_13_gram141_checked box29512_13_gram142_checked

private def box29512_13_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram139_right.bind (run row29512Orientation.signs 14 0xa65161a561846481a6516487a1846184918364727681874083408140))).map Grid.toRows)
private def box29512_13_gram143_run0 : Option (Grid 12) := box29512_13_gram143_run0Rows.map Grid.ofRows
private theorem box29512_13_gram143_run0_eq : (box29512_13_gram139_right.bind (run row29512Orientation.signs 14 0xa65161a561846481a6516487a1846184918364727681874083408140)) = box29512_13_gram143_run0 := by decide +kernel

private theorem box29512_13_gram143_run : box29512_13_gram139_right.bind (run row29512Orientation.signs 14 0xa65161a561846481a6516487a1846184918364727681874083408140) = box29512_13_gram143_run0 :=
  box29512_13_gram143_run0_eq

private def box29512_13_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram143_run0 0 0 0 8 (192340339864306) false).map Grid.toRows)
private def box29512_13_gram143_left : Option (Grid 12) := box29512_13_gram143_leftRows.map Grid.ofRows
private theorem box29512_13_gram143_left_eq : splitChild? row29512Orientation.signs box29512_13_gram143_run0 0 0 0 8 (192340339864306) false = box29512_13_gram143_left := by decide +kernel

private def box29512_13_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram143_run0 0 0 0 8 (192340339864306) true).map Grid.toRows)
private def box29512_13_gram143_right : Option (Grid 12) := box29512_13_gram143_rightRows.map Grid.ofRows
private theorem box29512_13_gram143_right_eq : splitChild? row29512Orientation.signs box29512_13_gram143_run0 0 0 0 8 (192340339864306) true = box29512_13_gram143_right := by decide +kernel

private def box29512_13_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram143_left.bind (run row29512Orientation.signs 22 0x96b797b6768497819681648196b797b661a57684a18491836472874286429781968164814280874083408140))).map Grid.toRows)
private def box29512_13_gram144_run0 : Option (Grid 12) := box29512_13_gram144_run0Rows.map Grid.ofRows
private theorem box29512_13_gram144_run0_eq : (box29512_13_gram143_left.bind (run row29512Orientation.signs 22 0x96b797b6768497819681648196b797b661a57684a18491836472874286429781968164814280874083408140)) = box29512_13_gram144_run0 := by decide +kernel

private theorem box29512_13_gram144_run : box29512_13_gram143_left.bind (run row29512Orientation.signs 22 0x96b797b6768497819681648196b797b661a57684a18491836472874286429781968164814280874083408140) = box29512_13_gram144_run0 :=
  box29512_13_gram144_run0_eq

def box29512_13_gram144 : Tree 12 := .close 22 0x96b797b6768497819681648196b797b661a57684a18491836472874286429781968164814280874083408140
private theorem box29512_13_gram144_checked : box29512_13_gram144.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram143_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram144_run (by decide +kernel)

private def box29512_13_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram143_right.bind (run row29512Orientation.signs 29 0x64b996b7b49797b676849781968194816481943096b797b661a57684a18471846184918390836472874286429781968164814280874083408140))).map Grid.toRows)
private def box29512_13_gram145_run0 : Option (Grid 12) := box29512_13_gram145_run0Rows.map Grid.ofRows
private theorem box29512_13_gram145_run0_eq : (box29512_13_gram143_right.bind (run row29512Orientation.signs 29 0x64b996b7b49797b676849781968194816481943096b797b661a57684a18471846184918390836472874286429781968164814280874083408140)) = box29512_13_gram145_run0 := by decide +kernel

private theorem box29512_13_gram145_run : box29512_13_gram143_right.bind (run row29512Orientation.signs 29 0x64b996b7b49797b676849781968194816481943096b797b661a57684a18471846184918390836472874286429781968164814280874083408140) = box29512_13_gram145_run0 :=
  box29512_13_gram145_run0_eq

def box29512_13_gram145 : Tree 12 := .close 29 0x64b996b7b49797b676849781968194816481943096b797b661a57684a18471846184918390836472874286429781968164814280874083408140
private theorem box29512_13_gram145_checked : box29512_13_gram145.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram143_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram145_run (by decide +kernel)

def box29512_13_gram143 : Tree 12 := .split 14 0xa65161a561846481a6516487a1846184918364727681874083408140 0 8 (192340339864306) box29512_13_gram144 box29512_13_gram145
private theorem box29512_13_gram143_checked : box29512_13_gram143.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram139_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram143_run box29512_13_gram143_left_eq box29512_13_gram143_right_eq box29512_13_gram144_checked box29512_13_gram145_checked

def box29512_13_gram139 : Tree 12 := .split 9 0x61a5a685a184a174a7848742428081408130 4 8 (-89996499323132) box29512_13_gram140 box29512_13_gram143
private theorem box29512_13_gram139_checked : box29512_13_gram139.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram138_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram139_run box29512_13_gram139_left_eq box29512_13_gram139_right_eq box29512_13_gram140_checked box29512_13_gram143_checked

private def box29512_13_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram138_right.bind (run row29512Orientation.signs 15 0x6432638161a5a1846472a13221306320a284874242803280834081408130))).map Grid.toRows)
private def box29512_13_gram146_run0 : Option (Grid 12) := box29512_13_gram146_run0Rows.map Grid.ofRows
private theorem box29512_13_gram146_run0_eq : (box29512_13_gram138_right.bind (run row29512Orientation.signs 15 0x6432638161a5a1846472a13221306320a284874242803280834081408130)) = box29512_13_gram146_run0 := by decide +kernel

private theorem box29512_13_gram146_run : box29512_13_gram138_right.bind (run row29512Orientation.signs 15 0x6432638161a5a1846472a13221306320a284874242803280834081408130) = box29512_13_gram146_run0 :=
  box29512_13_gram146_run0_eq

private def box29512_13_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram146_run0 0 0 4 8 (-89996499323132) false).map Grid.toRows)
private def box29512_13_gram146_left : Option (Grid 12) := box29512_13_gram146_leftRows.map Grid.ofRows
private theorem box29512_13_gram146_left_eq : splitChild? row29512Orientation.signs box29512_13_gram146_run0 0 0 4 8 (-89996499323132) false = box29512_13_gram146_left := by decide +kernel

private def box29512_13_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram146_run0 0 0 4 8 (-89996499323132) true).map Grid.toRows)
private def box29512_13_gram146_right : Option (Grid 12) := box29512_13_gram146_rightRows.map Grid.ofRows
private theorem box29512_13_gram146_right_eq : splitChild? row29512Orientation.signs box29512_13_gram146_run0 0 0 4 8 (-89996499323132) true = box29512_13_gram146_right := by decide +kernel

private def box29512_13_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram146_left.bind (run row29512Orientation.signs 8 0x648761a5a684a1847681648187408140))).map Grid.toRows)
private def box29512_13_gram147_run0 : Option (Grid 12) := box29512_13_gram147_run0Rows.map Grid.ofRows
private theorem box29512_13_gram147_run0_eq : (box29512_13_gram146_left.bind (run row29512Orientation.signs 8 0x648761a5a684a1847681648187408140)) = box29512_13_gram147_run0 := by decide +kernel

private theorem box29512_13_gram147_run : box29512_13_gram146_left.bind (run row29512Orientation.signs 8 0x648761a5a684a1847681648187408140) = box29512_13_gram147_run0 :=
  box29512_13_gram147_run0_eq

private def box29512_13_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram147_run0 0 0 0 8 (203420103845150) false).map Grid.toRows)
private def box29512_13_gram147_left : Option (Grid 12) := box29512_13_gram147_leftRows.map Grid.ofRows
private theorem box29512_13_gram147_left_eq : splitChild? row29512Orientation.signs box29512_13_gram147_run0 0 0 0 8 (203420103845150) false = box29512_13_gram147_left := by decide +kernel

private def box29512_13_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram147_run0 0 0 0 8 (203420103845150) true).map Grid.toRows)
private def box29512_13_gram147_right : Option (Grid 12) := box29512_13_gram147_rightRows.map Grid.ofRows
private theorem box29512_13_gram147_right_eq : splitChild? row29512Orientation.signs box29512_13_gram147_run0 0 0 0 8 (203420103845150) true = box29512_13_gram147_right := by decide +kernel

private def box29512_13_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram147_left.bind (run row29512Orientation.signs 29 0x976176b996b797b676849681648196b797b661a576848642978196816481a65161a5a684a1847184618491836472874286426481428083408140))).map Grid.toRows)
private def box29512_13_gram148_run0 : Option (Grid 12) := box29512_13_gram148_run0Rows.map Grid.ofRows
private theorem box29512_13_gram148_run0_eq : (box29512_13_gram147_left.bind (run row29512Orientation.signs 29 0x976176b996b797b676849681648196b797b661a576848642978196816481a65161a5a684a1847184618491836472874286426481428083408140)) = box29512_13_gram148_run0 := by decide +kernel

private theorem box29512_13_gram148_run : box29512_13_gram147_left.bind (run row29512Orientation.signs 29 0x976176b996b797b676849681648196b797b661a576848642978196816481a65161a5a684a1847184618491836472874286426481428083408140) = box29512_13_gram148_run0 :=
  box29512_13_gram148_run0_eq

def box29512_13_gram148 : Tree 12 := .close 29 0x976176b996b797b676849681648196b797b661a576848642978196816481a65161a5a684a1847184618491836472874286426481428083408140
private theorem box29512_13_gram148_checked : box29512_13_gram148.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram147_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram148_run (by decide +kernel)

private def box29512_13_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram147_right.bind (run row29512Orientation.signs 4 0x6472874242808740))).map Grid.toRows)
private def box29512_13_gram149_run0 : Option (Grid 12) := box29512_13_gram149_run0Rows.map Grid.ofRows
private theorem box29512_13_gram149_run0_eq : (box29512_13_gram147_right.bind (run row29512Orientation.signs 4 0x6472874242808740)) = box29512_13_gram149_run0 := by decide +kernel

private theorem box29512_13_gram149_run : box29512_13_gram147_right.bind (run row29512Orientation.signs 4 0x6472874242808740) = box29512_13_gram149_run0 :=
  box29512_13_gram149_run0_eq

private def box29512_13_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram149_run0 0 0 4 8 (-92828963287714) false).map Grid.toRows)
private def box29512_13_gram149_left : Option (Grid 12) := box29512_13_gram149_leftRows.map Grid.ofRows
private theorem box29512_13_gram149_left_eq : splitChild? row29512Orientation.signs box29512_13_gram149_run0 0 0 4 8 (-92828963287714) false = box29512_13_gram149_left := by decide +kernel

private def box29512_13_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram149_run0 0 0 4 8 (-92828963287714) true).map Grid.toRows)
private def box29512_13_gram149_right : Option (Grid 12) := box29512_13_gram149_rightRows.map Grid.ofRows
private theorem box29512_13_gram149_right_eq : splitChild? row29512Orientation.signs box29512_13_gram149_run0 0 0 4 8 (-92828963287714) true = box29512_13_gram149_right := by decide +kernel

private def box29512_13_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram149_left.bind (run row29512Orientation.signs 17 0xa165a684618486426481648761a5a6847684a1846472874286426481428087408140))).map Grid.toRows)
private def box29512_13_gram150_run0 : Option (Grid 12) := box29512_13_gram150_run0Rows.map Grid.ofRows
private theorem box29512_13_gram150_run0_eq : (box29512_13_gram149_left.bind (run row29512Orientation.signs 17 0xa165a684618486426481648761a5a6847684a1846472874286426481428087408140)) = box29512_13_gram150_run0 := by decide +kernel

private theorem box29512_13_gram150_run : box29512_13_gram149_left.bind (run row29512Orientation.signs 17 0xa165a684618486426481648761a5a6847684a1846472874286426481428087408140) = box29512_13_gram150_run0 :=
  box29512_13_gram150_run0_eq

def box29512_13_gram150 : Tree 12 := .close 17 0xa165a684618486426481648761a5a6847684a1846472874286426481428087408140
private theorem box29512_13_gram150_checked : box29512_13_gram150.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram149_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram150_run (by decide +kernel)

private def box29512_13_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram149_right.bind (run row29512Orientation.signs 23 0x76b996b797b67684864297819681648196b761a5a6847684a1847184618491838742864297816481428083408140))).map Grid.toRows)
private def box29512_13_gram151_run0 : Option (Grid 12) := box29512_13_gram151_run0Rows.map Grid.ofRows
private theorem box29512_13_gram151_run0_eq : (box29512_13_gram149_right.bind (run row29512Orientation.signs 23 0x76b996b797b67684864297819681648196b761a5a6847684a1847184618491838742864297816481428083408140)) = box29512_13_gram151_run0 := by decide +kernel

private theorem box29512_13_gram151_run : box29512_13_gram149_right.bind (run row29512Orientation.signs 23 0x76b996b797b67684864297819681648196b761a5a6847684a1847184618491838742864297816481428083408140) = box29512_13_gram151_run0 :=
  box29512_13_gram151_run0_eq

def box29512_13_gram151 : Tree 12 := .close 23 0x76b996b797b67684864297819681648196b761a5a6847684a1847184618491838742864297816481428083408140
private theorem box29512_13_gram151_checked : box29512_13_gram151.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram149_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram151_run (by decide +kernel)

def box29512_13_gram149 : Tree 12 := .split 4 0x6472874242808740 4 8 (-92828963287714) box29512_13_gram150 box29512_13_gram151
private theorem box29512_13_gram149_checked : box29512_13_gram149.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram147_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram149_run box29512_13_gram149_left_eq box29512_13_gram149_right_eq box29512_13_gram150_checked box29512_13_gram151_checked

def box29512_13_gram147 : Tree 12 := .split 8 0x648761a5a684a1847681648187408140 0 8 (203420103845150) box29512_13_gram148 box29512_13_gram149
private theorem box29512_13_gram147_checked : box29512_13_gram147.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram146_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram147_run box29512_13_gram147_left_eq box29512_13_gram147_right_eq box29512_13_gram148_checked box29512_13_gram149_checked

private def box29512_13_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram146_right.bind (run row29512Orientation.signs 8 0x648761a5a684a1847681648187408140))).map Grid.toRows)
private def box29512_13_gram152_run0 : Option (Grid 12) := box29512_13_gram152_run0Rows.map Grid.ofRows
private theorem box29512_13_gram152_run0_eq : (box29512_13_gram146_right.bind (run row29512Orientation.signs 8 0x648761a5a684a1847681648187408140)) = box29512_13_gram152_run0 := by decide +kernel

private theorem box29512_13_gram152_run : box29512_13_gram146_right.bind (run row29512Orientation.signs 8 0x648761a5a684a1847681648187408140) = box29512_13_gram152_run0 :=
  box29512_13_gram152_run0_eq

private def box29512_13_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram152_run0 0 0 0 8 (203420103845150) false).map Grid.toRows)
private def box29512_13_gram152_left : Option (Grid 12) := box29512_13_gram152_leftRows.map Grid.ofRows
private theorem box29512_13_gram152_left_eq : splitChild? row29512Orientation.signs box29512_13_gram152_run0 0 0 0 8 (203420103845150) false = box29512_13_gram152_left := by decide +kernel

private def box29512_13_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram152_run0 0 0 0 8 (203420103845150) true).map Grid.toRows)
private def box29512_13_gram152_right : Option (Grid 12) := box29512_13_gram152_rightRows.map Grid.ofRows
private theorem box29512_13_gram152_right_eq : splitChild? row29512Orientation.signs box29512_13_gram152_run0 0 0 0 8 (203420103845150) true = box29512_13_gram152_right := by decide +kernel

private def box29512_13_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram152_left.bind (run row29512Orientation.signs 26 0x84728762867176b996b797b661a576848642978196816481a65161a5a684a1847184618491836472874286426481428083408140))).map Grid.toRows)
private def box29512_13_gram153_run0 : Option (Grid 12) := box29512_13_gram153_run0Rows.map Grid.ofRows
private theorem box29512_13_gram153_run0_eq : (box29512_13_gram152_left.bind (run row29512Orientation.signs 26 0x84728762867176b996b797b661a576848642978196816481a65161a5a684a1847184618491836472874286426481428083408140)) = box29512_13_gram153_run0 := by decide +kernel

private theorem box29512_13_gram153_run : box29512_13_gram152_left.bind (run row29512Orientation.signs 26 0x84728762867176b996b797b661a576848642978196816481a65161a5a684a1847184618491836472874286426481428083408140) = box29512_13_gram153_run0 :=
  box29512_13_gram153_run0_eq

def box29512_13_gram153 : Tree 12 := .close 26 0x84728762867176b996b797b661a576848642978196816481a65161a5a684a1847184618491836472874286426481428083408140
private theorem box29512_13_gram153_checked : box29512_13_gram153.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram152_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram153_run (by decide +kernel)

private def box29512_13_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram152_right.bind (run row29512Orientation.signs 32 0xa165a6846184647276b996b797b67684647276b996b797b6768486429681648196b797b661a576848642978196816481a18471846184918364728742864264814280874083408140))).map Grid.toRows)
private def box29512_13_gram154_run0 : Option (Grid 12) := box29512_13_gram154_run0Rows.map Grid.ofRows
private theorem box29512_13_gram154_run0_eq : (box29512_13_gram152_right.bind (run row29512Orientation.signs 32 0xa165a6846184647276b996b797b67684647276b996b797b6768486429681648196b797b661a576848642978196816481a18471846184918364728742864264814280874083408140)) = box29512_13_gram154_run0 := by decide +kernel

private def box29512_13_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram154_run0.bind (run row29512Orientation.signs 4 0xa165a68461846472))).map Grid.toRows)
private def box29512_13_gram154_run32 : Option (Grid 12) := box29512_13_gram154_run32Rows.map Grid.ofRows
private theorem box29512_13_gram154_run32_eq : (box29512_13_gram154_run0.bind (run row29512Orientation.signs 4 0xa165a68461846472)) = box29512_13_gram154_run32 := by decide +kernel

private theorem box29512_13_gram154_run : box29512_13_gram152_right.bind (run row29512Orientation.signs 36 0xa165a6846184647276b996b797b67684647276b996b797b6768486429681648196b797b661a576848642978196816481a18471846184918364728742864264814280874083408140) = box29512_13_gram154_run32 :=
  run_from_eq row29512Orientation.signs 32 4 0xa165a6846184647276b996b797b67684647276b996b797b6768486429681648196b797b661a576848642978196816481a18471846184918364728742864264814280874083408140 box29512_13_gram154_run0_eq (box29512_13_gram154_run32_eq)

def box29512_13_gram154 : Tree 12 := .close 36 0xa165a6846184647276b996b797b67684647276b996b797b6768486429681648196b797b661a576848642978196816481a18471846184918364728742864264814280874083408140
private theorem box29512_13_gram154_checked : box29512_13_gram154.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram152_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram154_run (by decide +kernel)

def box29512_13_gram152 : Tree 12 := .split 8 0x648761a5a684a1847681648187408140 0 8 (203420103845150) box29512_13_gram153 box29512_13_gram154
private theorem box29512_13_gram152_checked : box29512_13_gram152.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram146_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram152_run box29512_13_gram152_left_eq box29512_13_gram152_right_eq box29512_13_gram153_checked box29512_13_gram154_checked

def box29512_13_gram146 : Tree 12 := .split 15 0x6432638161a5a1846472a13221306320a284874242803280834081408130 4 8 (-89996499323132) box29512_13_gram147 box29512_13_gram152
private theorem box29512_13_gram146_checked : box29512_13_gram146.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram138_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram146_run box29512_13_gram146_left_eq box29512_13_gram146_right_eq box29512_13_gram147_checked box29512_13_gram152_checked

def box29512_13_gram138 : Tree 12 := .split 0 0x0 0 8 (197880221854728) box29512_13_gram139 box29512_13_gram146
private theorem box29512_13_gram138_checked : box29512_13_gram138.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram137_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram138_run box29512_13_gram138_left_eq box29512_13_gram138_right_eq box29512_13_gram139_checked box29512_13_gram146_checked

private theorem box29512_13_gram155_run : box29512_13_gram137_right.bind (run row29512Orientation.signs 0 0x0) = box29512_13_gram137_right :=
  run_from_zero row29512Orientation.signs 0 box29512_13_gram137_right

private def box29512_13_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram137_right 0 0 0 8 (197880221854728) false).map Grid.toRows)
private def box29512_13_gram155_left : Option (Grid 12) := box29512_13_gram155_leftRows.map Grid.ofRows
private theorem box29512_13_gram155_left_eq : splitChild? row29512Orientation.signs box29512_13_gram137_right 0 0 0 8 (197880221854728) false = box29512_13_gram155_left := by decide +kernel

private def box29512_13_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram137_right 0 0 0 8 (197880221854728) true).map Grid.toRows)
private def box29512_13_gram155_right : Option (Grid 12) := box29512_13_gram155_rightRows.map Grid.ofRows
private theorem box29512_13_gram155_right_eq : splitChild? row29512Orientation.signs box29512_13_gram137_right 0 0 0 8 (197880221854728) true = box29512_13_gram155_right := by decide +kernel

private def box29512_13_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram155_left.bind (run row29512Orientation.signs 15 0x6487768161a5a685a1847184a1748740a784718464728742428081408130))).map Grid.toRows)
private def box29512_13_gram156_run0 : Option (Grid 12) := box29512_13_gram156_run0Rows.map Grid.ofRows
private theorem box29512_13_gram156_run0_eq : (box29512_13_gram155_left.bind (run row29512Orientation.signs 15 0x6487768161a5a685a1847184a1748740a784718464728742428081408130)) = box29512_13_gram156_run0 := by decide +kernel

private theorem box29512_13_gram156_run : box29512_13_gram155_left.bind (run row29512Orientation.signs 15 0x6487768161a5a685a1847184a1748740a784718464728742428081408130) = box29512_13_gram156_run0 :=
  box29512_13_gram156_run0_eq

private def box29512_13_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram156_run0 0 0 4 8 (-78666643464804) false).map Grid.toRows)
private def box29512_13_gram156_left : Option (Grid 12) := box29512_13_gram156_leftRows.map Grid.ofRows
private theorem box29512_13_gram156_left_eq : splitChild? row29512Orientation.signs box29512_13_gram156_run0 0 0 4 8 (-78666643464804) false = box29512_13_gram156_left := by decide +kernel

private def box29512_13_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram156_run0 0 0 4 8 (-78666643464804) true).map Grid.toRows)
private def box29512_13_gram156_right : Option (Grid 12) := box29512_13_gram156_rightRows.map Grid.ofRows
private theorem box29512_13_gram156_right_eq : splitChild? row29512Orientation.signs box29512_13_gram156_run0 0 0 4 8 (-78666643464804) true = box29512_13_gram156_right := by decide +kernel

private def box29512_13_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram156_left.bind (run row29512Orientation.signs 32 0x976176b996b7618797b661a57684718486728791978196816481a65176b996b7648797b661a57684718461848791978196816481a65196b7648797b661a57684718461848791978196816481a65196b7648797b661a57684718461848791978196816481a65196b7648797b661a5768471846184879196816481a65196b7648797b696b797b661a57684618496816481a65196b7648797b661a57684618496816481a65196b7648797b661a57684978196816481a65196b7648761a5a6847684a1847184618491839781648183408140))).map Grid.toRows)
private def box29512_13_gram157_run0 : Option (Grid 12) := box29512_13_gram157_run0Rows.map Grid.ofRows
private theorem box29512_13_gram157_run0_eq : (box29512_13_gram156_left.bind (run row29512Orientation.signs 32 0x976176b996b7618797b661a57684718486728791978196816481a65176b996b7648797b661a57684718461848791978196816481a65196b7648797b661a57684718461848791978196816481a65196b7648797b661a57684718461848791978196816481a65196b7648797b661a5768471846184879196816481a65196b7648797b696b797b661a57684618496816481a65196b7648797b661a57684618496816481a65196b7648797b661a57684978196816481a65196b7648761a5a6847684a1847184618491839781648183408140)) = box29512_13_gram157_run0 := by decide +kernel

private def box29512_13_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram157_run0.bind (run row29512Orientation.signs 32 0x976176b996b7618797b661a57684718486728791978196816481a65176b996b7648797b661a57684718461848791978196816481a65196b7648797b661a57684718461848791978196816481a65196b7648797b661a57684718461848791978196816481a65196b7648797b661a5768471846184879196816481a65196b7648797b696b797b661a57684618496816481))).map Grid.toRows)
private def box29512_13_gram157_run32 : Option (Grid 12) := box29512_13_gram157_run32Rows.map Grid.ofRows
private theorem box29512_13_gram157_run32_eq : (box29512_13_gram157_run0.bind (run row29512Orientation.signs 32 0x976176b996b7618797b661a57684718486728791978196816481a65176b996b7648797b661a57684718461848791978196816481a65196b7648797b661a57684718461848791978196816481a65196b7648797b661a57684718461848791978196816481a65196b7648797b661a5768471846184879196816481a65196b7648797b696b797b661a57684618496816481)) = box29512_13_gram157_run32 := by decide +kernel

private def box29512_13_gram157_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram157_run32.bind (run row29512Orientation.signs 32 0x976176b996b7618797b661a57684718486728791978196816481a65176b996b7648797b661a57684718461848791978196816481a65196b7648797b661a57684718461848791978196816481a65196b7))).map Grid.toRows)
private def box29512_13_gram157_run64 : Option (Grid 12) := box29512_13_gram157_run64Rows.map Grid.ofRows
private theorem box29512_13_gram157_run64_eq : (box29512_13_gram157_run32.bind (run row29512Orientation.signs 32 0x976176b996b7618797b661a57684718486728791978196816481a65176b996b7648797b661a57684718461848791978196816481a65196b7648797b661a57684718461848791978196816481a65196b7)) = box29512_13_gram157_run64 := by decide +kernel

private def box29512_13_gram157_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram157_run64.bind (run row29512Orientation.signs 8 0x976176b996b7618797b661a576847184))).map Grid.toRows)
private def box29512_13_gram157_run96 : Option (Grid 12) := box29512_13_gram157_run96Rows.map Grid.ofRows
private theorem box29512_13_gram157_run96_eq : (box29512_13_gram157_run64.bind (run row29512Orientation.signs 8 0x976176b996b7618797b661a576847184)) = box29512_13_gram157_run96 := by decide +kernel

private theorem box29512_13_gram157_run : box29512_13_gram156_left.bind (run row29512Orientation.signs 104 0x976176b996b7618797b661a57684718486728791978196816481a65176b996b7648797b661a57684718461848791978196816481a65196b7648797b661a57684718461848791978196816481a65196b7648797b661a57684718461848791978196816481a65196b7648797b661a5768471846184879196816481a65196b7648797b696b797b661a57684618496816481a65196b7648797b661a57684618496816481a65196b7648797b661a57684978196816481a65196b7648761a5a6847684a1847184618491839781648183408140) = box29512_13_gram157_run96 :=
  run_from_eq row29512Orientation.signs 32 72 0x976176b996b7618797b661a57684718486728791978196816481a65176b996b7648797b661a57684718461848791978196816481a65196b7648797b661a57684718461848791978196816481a65196b7648797b661a57684718461848791978196816481a65196b7648797b661a5768471846184879196816481a65196b7648797b696b797b661a57684618496816481a65196b7648797b661a57684618496816481a65196b7648797b661a57684978196816481a65196b7648761a5a6847684a1847184618491839781648183408140 box29512_13_gram157_run0_eq (run_from_eq row29512Orientation.signs 32 40 0x976176b996b7618797b661a57684718486728791978196816481a65176b996b7648797b661a57684718461848791978196816481a65196b7648797b661a57684718461848791978196816481a65196b7648797b661a57684718461848791978196816481a65196b7648797b661a5768471846184879196816481a65196b7648797b696b797b661a57684618496816481 box29512_13_gram157_run32_eq (run_from_eq row29512Orientation.signs 32 8 0x976176b996b7618797b661a57684718486728791978196816481a65176b996b7648797b661a57684718461848791978196816481a65196b7648797b661a57684718461848791978196816481a65196b7 box29512_13_gram157_run64_eq (box29512_13_gram157_run96_eq)))

def box29512_13_gram157 : Tree 12 := .close 104 0x976176b996b7618797b661a57684718486728791978196816481a65176b996b7648797b661a57684718461848791978196816481a65196b7648797b661a57684718461848791978196816481a65196b7648797b661a57684718461848791978196816481a65196b7648797b661a5768471846184879196816481a65196b7648797b696b797b661a57684618496816481a65196b7648797b661a57684618496816481a65196b7648797b661a57684978196816481a65196b7648761a5a6847684a1847184618491839781648183408140
private theorem box29512_13_gram157_checked : box29512_13_gram157.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram156_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram157_run (by decide +kernel)

private def box29512_13_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram156_right.bind (run row29512Orientation.signs 23 0x867176b996b797b696b797b6768497819681648196b7648761a5a6847684a1847184918397816481874083408140))).map Grid.toRows)
private def box29512_13_gram158_run0 : Option (Grid 12) := box29512_13_gram158_run0Rows.map Grid.ofRows
private theorem box29512_13_gram158_run0_eq : (box29512_13_gram156_right.bind (run row29512Orientation.signs 23 0x867176b996b797b696b797b6768497819681648196b7648761a5a6847684a1847184918397816481874083408140)) = box29512_13_gram158_run0 := by decide +kernel

private theorem box29512_13_gram158_run : box29512_13_gram156_right.bind (run row29512Orientation.signs 23 0x867176b996b797b696b797b6768497819681648196b7648761a5a6847684a1847184918397816481874083408140) = box29512_13_gram158_run0 :=
  box29512_13_gram158_run0_eq

def box29512_13_gram158 : Tree 12 := .close 23 0x867176b996b797b696b797b6768497819681648196b7648761a5a6847684a1847184918397816481874083408140
private theorem box29512_13_gram158_checked : box29512_13_gram158.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram156_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram158_run (by decide +kernel)

def box29512_13_gram156 : Tree 12 := .split 15 0x6487768161a5a685a1847184a1748740a784718464728742428081408130 4 8 (-78666643464804) box29512_13_gram157 box29512_13_gram158
private theorem box29512_13_gram156_checked : box29512_13_gram156.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram155_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram156_run box29512_13_gram156_left_eq box29512_13_gram156_right_eq box29512_13_gram157_checked box29512_13_gram158_checked

private def box29512_13_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram155_right.bind (run row29512Orientation.signs 8 0xa187a685a78487408742428081408130))).map Grid.toRows)
private def box29512_13_gram159_run0 : Option (Grid 12) := box29512_13_gram159_run0Rows.map Grid.ofRows
private theorem box29512_13_gram159_run0_eq : (box29512_13_gram155_right.bind (run row29512Orientation.signs 8 0xa187a685a78487408742428081408130)) = box29512_13_gram159_run0 := by decide +kernel

private theorem box29512_13_gram159_run : box29512_13_gram155_right.bind (run row29512Orientation.signs 8 0xa187a685a78487408742428081408130) = box29512_13_gram159_run0 :=
  box29512_13_gram159_run0_eq

private def box29512_13_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram159_run0 0 0 4 8 (-78666643464804) false).map Grid.toRows)
private def box29512_13_gram159_left : Option (Grid 12) := box29512_13_gram159_leftRows.map Grid.ofRows
private theorem box29512_13_gram159_left_eq : splitChild? row29512Orientation.signs box29512_13_gram159_run0 0 0 4 8 (-78666643464804) false = box29512_13_gram159_left := by decide +kernel

private def box29512_13_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram159_run0 0 0 4 8 (-78666643464804) true).map Grid.toRows)
private def box29512_13_gram159_right : Option (Grid 12) := box29512_13_gram159_rightRows.map Grid.ofRows
private theorem box29512_13_gram159_right_eq : splitChild? row29512Orientation.signs box29512_13_gram159_run0 0 0 4 8 (-78666643464804) true = box29512_13_gram159_right := by decide +kernel

private def box29512_13_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram159_left.bind (run row29512Orientation.signs 4 0x6487768161a5a184))).map Grid.toRows)
private def box29512_13_gram160_run0 : Option (Grid 12) := box29512_13_gram160_run0Rows.map Grid.ofRows
private theorem box29512_13_gram160_run0_eq : (box29512_13_gram159_left.bind (run row29512Orientation.signs 4 0x6487768161a5a184)) = box29512_13_gram160_run0 := by decide +kernel

private theorem box29512_13_gram160_run : box29512_13_gram159_left.bind (run row29512Orientation.signs 4 0x6487768161a5a184) = box29512_13_gram160_run0 :=
  box29512_13_gram160_run0_eq

private def box29512_13_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram160_run0 0 0 0 8 (203420103845150) false).map Grid.toRows)
private def box29512_13_gram160_left : Option (Grid 12) := box29512_13_gram160_leftRows.map Grid.ofRows
private theorem box29512_13_gram160_left_eq : splitChild? row29512Orientation.signs box29512_13_gram160_run0 0 0 0 8 (203420103845150) false = box29512_13_gram160_left := by decide +kernel

private def box29512_13_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram160_run0 0 0 0 8 (203420103845150) true).map Grid.toRows)
private def box29512_13_gram160_right : Option (Grid 12) := box29512_13_gram160_rightRows.map Grid.ofRows
private theorem box29512_13_gram160_right_eq : splitChild? row29512Orientation.signs box29512_13_gram160_run0 0 0 0 8 (203420103845150) true = box29512_13_gram160_right := by decide +kernel

private def box29512_13_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram160_left.bind (run row29512Orientation.signs 21 0x76b996b797b67684864297819681648161a5a684a1847184618491836472874264814280874083408140))).map Grid.toRows)
private def box29512_13_gram161_run0 : Option (Grid 12) := box29512_13_gram161_run0Rows.map Grid.ofRows
private theorem box29512_13_gram161_run0_eq : (box29512_13_gram160_left.bind (run row29512Orientation.signs 21 0x76b996b797b67684864297819681648161a5a684a1847184618491836472874264814280874083408140)) = box29512_13_gram161_run0 := by decide +kernel

private theorem box29512_13_gram161_run : box29512_13_gram160_left.bind (run row29512Orientation.signs 21 0x76b996b797b67684864297819681648161a5a684a1847184618491836472874264814280874083408140) = box29512_13_gram161_run0 :=
  box29512_13_gram161_run0_eq

def box29512_13_gram161 : Tree 12 := .close 21 0x76b996b797b67684864297819681648161a5a684a1847184618491836472874264814280874083408140
private theorem box29512_13_gram161_checked : box29512_13_gram161.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram160_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram161_run (by decide +kernel)

private def box29512_13_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram160_right.bind (run row29512Orientation.signs 26 0x976176b996b797b676846184647276b996b797b6768497819681648161a5a1847184618491836472874264814280874083408140))).map Grid.toRows)
private def box29512_13_gram162_run0 : Option (Grid 12) := box29512_13_gram162_run0Rows.map Grid.ofRows
private theorem box29512_13_gram162_run0_eq : (box29512_13_gram160_right.bind (run row29512Orientation.signs 26 0x976176b996b797b676846184647276b996b797b6768497819681648161a5a1847184618491836472874264814280874083408140)) = box29512_13_gram162_run0 := by decide +kernel

private theorem box29512_13_gram162_run : box29512_13_gram160_right.bind (run row29512Orientation.signs 26 0x976176b996b797b676846184647276b996b797b6768497819681648161a5a1847184618491836472874264814280874083408140) = box29512_13_gram162_run0 :=
  box29512_13_gram162_run0_eq

def box29512_13_gram162 : Tree 12 := .close 26 0x976176b996b797b676846184647276b996b797b6768497819681648161a5a1847184618491836472874264814280874083408140
private theorem box29512_13_gram162_checked : box29512_13_gram162.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram160_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram162_run (by decide +kernel)

def box29512_13_gram160 : Tree 12 := .split 4 0x6487768161a5a184 0 8 (203420103845150) box29512_13_gram161 box29512_13_gram162
private theorem box29512_13_gram160_checked : box29512_13_gram160.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram159_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram160_run box29512_13_gram160_left_eq box29512_13_gram160_right_eq box29512_13_gram161_checked box29512_13_gram162_checked

private def box29512_13_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram159_right.bind (run row29512Orientation.signs 11 0x6184648164877681648161a5a1849183874083408140))).map Grid.toRows)
private def box29512_13_gram163_run0 : Option (Grid 12) := box29512_13_gram163_run0Rows.map Grid.ofRows
private theorem box29512_13_gram163_run0_eq : (box29512_13_gram159_right.bind (run row29512Orientation.signs 11 0x6184648164877681648161a5a1849183874083408140)) = box29512_13_gram163_run0 := by decide +kernel

private theorem box29512_13_gram163_run : box29512_13_gram159_right.bind (run row29512Orientation.signs 11 0x6184648164877681648161a5a1849183874083408140) = box29512_13_gram163_run0 :=
  box29512_13_gram163_run0_eq

private def box29512_13_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram163_run0 0 0 0 8 (203420103845150) false).map Grid.toRows)
private def box29512_13_gram163_left : Option (Grid 12) := box29512_13_gram163_leftRows.map Grid.ofRows
private theorem box29512_13_gram163_left_eq : splitChild? row29512Orientation.signs box29512_13_gram163_run0 0 0 0 8 (203420103845150) false = box29512_13_gram163_left := by decide +kernel

private def box29512_13_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram163_run0 0 0 0 8 (203420103845150) true).map Grid.toRows)
private def box29512_13_gram163_right : Option (Grid 12) := box29512_13_gram163_rightRows.map Grid.ofRows
private theorem box29512_13_gram163_right_eq : splitChild? row29512Orientation.signs box29512_13_gram163_run0 0 0 0 8 (203420103845150) true = box29512_13_gram163_right := by decide +kernel

private def box29512_13_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram163_left.bind (run row29512Orientation.signs 15 0x76b996b797b6768497819681718461849183647287426481428083408140))).map Grid.toRows)
private def box29512_13_gram164_run0 : Option (Grid 12) := box29512_13_gram164_run0Rows.map Grid.ofRows
private theorem box29512_13_gram164_run0_eq : (box29512_13_gram163_left.bind (run row29512Orientation.signs 15 0x76b996b797b6768497819681718461849183647287426481428083408140)) = box29512_13_gram164_run0 := by decide +kernel

private theorem box29512_13_gram164_run : box29512_13_gram163_left.bind (run row29512Orientation.signs 15 0x76b996b797b6768497819681718461849183647287426481428083408140) = box29512_13_gram164_run0 :=
  box29512_13_gram164_run0_eq

def box29512_13_gram164 : Tree 12 := .close 15 0x76b996b797b6768497819681718461849183647287426481428083408140
private theorem box29512_13_gram164_checked : box29512_13_gram164.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram163_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram164_run (by decide +kernel)

private def box29512_13_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram163_right.bind (run row29512Orientation.signs 25 0x867176b996b797b6768497819681648196b797b661a57684a184718461849183647287429781968164814280874083408140))).map Grid.toRows)
private def box29512_13_gram165_run0 : Option (Grid 12) := box29512_13_gram165_run0Rows.map Grid.ofRows
private theorem box29512_13_gram165_run0_eq : (box29512_13_gram163_right.bind (run row29512Orientation.signs 25 0x867176b996b797b6768497819681648196b797b661a57684a184718461849183647287429781968164814280874083408140)) = box29512_13_gram165_run0 := by decide +kernel

private theorem box29512_13_gram165_run : box29512_13_gram163_right.bind (run row29512Orientation.signs 25 0x867176b996b797b6768497819681648196b797b661a57684a184718461849183647287429781968164814280874083408140) = box29512_13_gram165_run0 :=
  box29512_13_gram165_run0_eq

def box29512_13_gram165 : Tree 12 := .close 25 0x867176b996b797b6768497819681648196b797b661a57684a184718461849183647287429781968164814280874083408140
private theorem box29512_13_gram165_checked : box29512_13_gram165.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram163_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram165_run (by decide +kernel)

def box29512_13_gram163 : Tree 12 := .split 11 0x6184648164877681648161a5a1849183874083408140 0 8 (203420103845150) box29512_13_gram164 box29512_13_gram165
private theorem box29512_13_gram163_checked : box29512_13_gram163.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram159_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram163_run box29512_13_gram163_left_eq box29512_13_gram163_right_eq box29512_13_gram164_checked box29512_13_gram165_checked

def box29512_13_gram159 : Tree 12 := .split 8 0xa187a685a78487408742428081408130 4 8 (-78666643464804) box29512_13_gram160 box29512_13_gram163
private theorem box29512_13_gram159_checked : box29512_13_gram159.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram155_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram159_run box29512_13_gram159_left_eq box29512_13_gram159_right_eq box29512_13_gram160_checked box29512_13_gram163_checked

def box29512_13_gram155 : Tree 12 := .split 0 0x0 0 8 (197880221854728) box29512_13_gram156 box29512_13_gram159
private theorem box29512_13_gram155_checked : box29512_13_gram155.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram137_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram155_run box29512_13_gram155_left_eq box29512_13_gram155_right_eq box29512_13_gram156_checked box29512_13_gram159_checked

def box29512_13_gram137 : Tree 12 := .split 1 0x8320 4 8 (-84331571393968) box29512_13_gram138 box29512_13_gram155
theorem box29512_13_gram137_checked : box29512_13_gram137.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram123_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram137_run box29512_13_gram137_left_eq box29512_13_gram137_right_eq box29512_13_gram138_checked box29512_13_gram155_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
