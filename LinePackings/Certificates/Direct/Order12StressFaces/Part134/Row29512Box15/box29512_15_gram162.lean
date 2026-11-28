module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15.Bounds

/-! # Gram checks for row 29512 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_15_gram162_run : box29512_15_gram161_left.bind (run row29512Orientation.signs 0 0x0) = box29512_15_gram161_left :=
  run_from_zero row29512Orientation.signs 0 box29512_15_gram161_left

private def box29512_15_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram161_left 0 0 0 8 (198702296769904) false).map Grid.toRows)
private def box29512_15_gram162_left : Option (Grid 12) := box29512_15_gram162_leftRows.map Grid.ofRows
private theorem box29512_15_gram162_left_eq : splitChild? row29512Orientation.signs box29512_15_gram161_left 0 0 0 8 (198702296769904) false = box29512_15_gram162_left := by decide +kernel

private def box29512_15_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram161_left 0 0 0 8 (198702296769904) true).map Grid.toRows)
private def box29512_15_gram162_right : Option (Grid 12) := box29512_15_gram162_rightRows.map Grid.ofRows
private theorem box29512_15_gram162_right_eq : splitChild? row29512Orientation.signs box29512_15_gram161_left 0 0 0 8 (198702296769904) true = box29512_15_gram162_right := by decide +kernel

private def box29512_15_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram162_left.bind (run row29512Orientation.signs 9 0xa174a685a784648287428532428032808130))).map Grid.toRows)
private def box29512_15_gram163_run0 : Option (Grid 12) := box29512_15_gram163_run0Rows.map Grid.ofRows
private theorem box29512_15_gram163_run0_eq : (box29512_15_gram162_left.bind (run row29512Orientation.signs 9 0xa174a685a784648287428532428032808130)) = box29512_15_gram163_run0 := by decide +kernel

private theorem box29512_15_gram163_run : box29512_15_gram162_left.bind (run row29512Orientation.signs 9 0xa174a685a784648287428532428032808130) = box29512_15_gram163_run0 :=
  box29512_15_gram163_run0_eq

private def box29512_15_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram163_run0 0 0 4 8 (-91690351411547) false).map Grid.toRows)
private def box29512_15_gram163_left : Option (Grid 12) := box29512_15_gram163_leftRows.map Grid.ofRows
private theorem box29512_15_gram163_left_eq : splitChild? row29512Orientation.signs box29512_15_gram163_run0 0 0 4 8 (-91690351411547) false = box29512_15_gram163_left := by decide +kernel

private def box29512_15_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram163_run0 0 0 4 8 (-91690351411547) true).map Grid.toRows)
private def box29512_15_gram163_right : Option (Grid 12) := box29512_15_gram163_rightRows.map Grid.ofRows
private theorem box29512_15_gram163_right_eq : splitChild? row29512Orientation.signs box29512_15_gram163_run0 0 0 4 8 (-91690351411547) true = box29512_15_gram163_right := by decide +kernel

private def box29512_15_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram163_left.bind (run row29512Orientation.signs 8 0x7684648161a5a1846184647276818140))).map Grid.toRows)
private def box29512_15_gram164_run0 : Option (Grid 12) := box29512_15_gram164_run0Rows.map Grid.ofRows
private theorem box29512_15_gram164_run0_eq : (box29512_15_gram163_left.bind (run row29512Orientation.signs 8 0x7684648161a5a1846184647276818140)) = box29512_15_gram164_run0 := by decide +kernel

private theorem box29512_15_gram164_run : box29512_15_gram163_left.bind (run row29512Orientation.signs 8 0x7684648161a5a1846184647276818140) = box29512_15_gram164_run0 :=
  box29512_15_gram164_run0_eq

private def box29512_15_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram164_run0 0 0 0 8 (193204016330137) false).map Grid.toRows)
private def box29512_15_gram164_left : Option (Grid 12) := box29512_15_gram164_leftRows.map Grid.ofRows
private theorem box29512_15_gram164_left_eq : splitChild? row29512Orientation.signs box29512_15_gram164_run0 0 0 0 8 (193204016330137) false = box29512_15_gram164_left := by decide +kernel

private def box29512_15_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram164_run0 0 0 0 8 (193204016330137) true).map Grid.toRows)
private def box29512_15_gram164_right : Option (Grid 12) := box29512_15_gram164_rightRows.map Grid.ofRows
private theorem box29512_15_gram164_right_eq : splitChild? row29512Orientation.signs box29512_15_gram164_run0 0 0 0 8 (193204016330137) true = box29512_15_gram164_right := by decide +kernel

private def box29512_15_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram164_left.bind (run row29512Orientation.signs 30 0xa165a684618464728642648176b996b797b661a576848642978196816481a65161a5a684a18471846184918364728742864264814280874083408140))).map Grid.toRows)
private def box29512_15_gram165_run0 : Option (Grid 12) := box29512_15_gram165_run0Rows.map Grid.ofRows
private theorem box29512_15_gram165_run0_eq : (box29512_15_gram164_left.bind (run row29512Orientation.signs 30 0xa165a684618464728642648176b996b797b661a576848642978196816481a65161a5a684a18471846184918364728742864264814280874083408140)) = box29512_15_gram165_run0 := by decide +kernel

private theorem box29512_15_gram165_run : box29512_15_gram164_left.bind (run row29512Orientation.signs 30 0xa165a684618464728642648176b996b797b661a576848642978196816481a65161a5a684a18471846184918364728742864264814280874083408140) = box29512_15_gram165_run0 :=
  box29512_15_gram165_run0_eq

def box29512_15_gram165 : Tree 12 := .close 30 0xa165a684618464728642648176b996b797b661a576848642978196816481a65161a5a684a18471846184918364728742864264814280874083408140
private theorem box29512_15_gram165_checked : box29512_15_gram165.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram164_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram165_run (by decide +kernel)

private def box29512_15_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram164_right.bind (run row29512Orientation.signs 32 0xa165a6846184647276b996b797b6968196b797b6768486429681648196b761a57684864297816481a65161a5a684a184718461849183647287424280874083408140))).map Grid.toRows)
private def box29512_15_gram166_run0 : Option (Grid 12) := box29512_15_gram166_run0Rows.map Grid.ofRows
private theorem box29512_15_gram166_run0_eq : (box29512_15_gram164_right.bind (run row29512Orientation.signs 32 0xa165a6846184647276b996b797b6968196b797b6768486429681648196b761a57684864297816481a65161a5a684a184718461849183647287424280874083408140)) = box29512_15_gram166_run0 := by decide +kernel

private def box29512_15_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram166_run0.bind (run row29512Orientation.signs 1 0xa165))).map Grid.toRows)
private def box29512_15_gram166_run32 : Option (Grid 12) := box29512_15_gram166_run32Rows.map Grid.ofRows
private theorem box29512_15_gram166_run32_eq : (box29512_15_gram166_run0.bind (run row29512Orientation.signs 1 0xa165)) = box29512_15_gram166_run32 := by decide +kernel

private theorem box29512_15_gram166_run : box29512_15_gram164_right.bind (run row29512Orientation.signs 33 0xa165a6846184647276b996b797b6968196b797b6768486429681648196b761a57684864297816481a65161a5a684a184718461849183647287424280874083408140) = box29512_15_gram166_run32 :=
  run_from_eq row29512Orientation.signs 32 1 0xa165a6846184647276b996b797b6968196b797b6768486429681648196b761a57684864297816481a65161a5a684a184718461849183647287424280874083408140 box29512_15_gram166_run0_eq (box29512_15_gram166_run32_eq)

def box29512_15_gram166 : Tree 12 := .close 33 0xa165a6846184647276b996b797b6968196b797b6768486429681648196b761a57684864297816481a65161a5a684a184718461849183647287424280874083408140
private theorem box29512_15_gram166_checked : box29512_15_gram166.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram164_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram166_run (by decide +kernel)

def box29512_15_gram164 : Tree 12 := .split 8 0x7684648161a5a1846184647276818140 0 8 (193204016330137) box29512_15_gram165 box29512_15_gram166
private theorem box29512_15_gram164_checked : box29512_15_gram164.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram163_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram164_run box29512_15_gram164_left_eq box29512_15_gram164_right_eq box29512_15_gram165_checked box29512_15_gram166_checked

private def box29512_15_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram163_right.bind (run row29512Orientation.signs 12 0x61a57684a684648161a5a184618464727681428087408140))).map Grid.toRows)
private def box29512_15_gram167_run0 : Option (Grid 12) := box29512_15_gram167_run0Rows.map Grid.ofRows
private theorem box29512_15_gram167_run0_eq : (box29512_15_gram163_right.bind (run row29512Orientation.signs 12 0x61a57684a684648161a5a184618464727681428087408140)) = box29512_15_gram167_run0 := by decide +kernel

private theorem box29512_15_gram167_run : box29512_15_gram163_right.bind (run row29512Orientation.signs 12 0x61a57684a684648161a5a184618464727681428087408140) = box29512_15_gram167_run0 :=
  box29512_15_gram167_run0_eq

private def box29512_15_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram167_run0 0 0 0 8 (193204016330137) false).map Grid.toRows)
private def box29512_15_gram167_left : Option (Grid 12) := box29512_15_gram167_leftRows.map Grid.ofRows
private theorem box29512_15_gram167_left_eq : splitChild? row29512Orientation.signs box29512_15_gram167_run0 0 0 0 8 (193204016330137) false = box29512_15_gram167_left := by decide +kernel

private def box29512_15_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram167_run0 0 0 0 8 (193204016330137) true).map Grid.toRows)
private def box29512_15_gram167_right : Option (Grid 12) := box29512_15_gram167_rightRows.map Grid.ofRows
private theorem box29512_15_gram167_right_eq : splitChild? row29512Orientation.signs box29512_15_gram167_run0 0 0 0 8 (193204016330137) true = box29512_15_gram167_right := by decide +kernel

private def box29512_15_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram167_left.bind (run row29512Orientation.signs 21 0x76b996b797b67684864297819681648161a5a684a1847184618491836472874286426481428083408140))).map Grid.toRows)
private def box29512_15_gram168_run0 : Option (Grid 12) := box29512_15_gram168_run0Rows.map Grid.ofRows
private theorem box29512_15_gram168_run0_eq : (box29512_15_gram167_left.bind (run row29512Orientation.signs 21 0x76b996b797b67684864297819681648161a5a684a1847184618491836472874286426481428083408140)) = box29512_15_gram168_run0 := by decide +kernel

private theorem box29512_15_gram168_run : box29512_15_gram167_left.bind (run row29512Orientation.signs 21 0x76b996b797b67684864297819681648161a5a684a1847184618491836472874286426481428083408140) = box29512_15_gram168_run0 :=
  box29512_15_gram168_run0_eq

def box29512_15_gram168 : Tree 12 := .close 21 0x76b996b797b67684864297819681648161a5a684a1847184618491836472874286426481428083408140
private theorem box29512_15_gram168_checked : box29512_15_gram168.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram167_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram168_run (by decide +kernel)

private def box29512_15_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram167_right.bind (run row29512Orientation.signs 30 0x76b996b797b676849681648176b996b797b661a576848642978196816481a65161a5a684a18471846184918364728742864264814280874083408140))).map Grid.toRows)
private def box29512_15_gram169_run0 : Option (Grid 12) := box29512_15_gram169_run0Rows.map Grid.ofRows
private theorem box29512_15_gram169_run0_eq : (box29512_15_gram167_right.bind (run row29512Orientation.signs 30 0x76b996b797b676849681648176b996b797b661a576848642978196816481a65161a5a684a18471846184918364728742864264814280874083408140)) = box29512_15_gram169_run0 := by decide +kernel

private theorem box29512_15_gram169_run : box29512_15_gram167_right.bind (run row29512Orientation.signs 30 0x76b996b797b676849681648176b996b797b661a576848642978196816481a65161a5a684a18471846184918364728742864264814280874083408140) = box29512_15_gram169_run0 :=
  box29512_15_gram169_run0_eq

def box29512_15_gram169 : Tree 12 := .close 30 0x76b996b797b676849681648176b996b797b661a576848642978196816481a65161a5a684a18471846184918364728742864264814280874083408140
private theorem box29512_15_gram169_checked : box29512_15_gram169.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram167_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram169_run (by decide +kernel)

def box29512_15_gram167 : Tree 12 := .split 12 0x61a57684a684648161a5a184618464727681428087408140 0 8 (193204016330137) box29512_15_gram168 box29512_15_gram169
private theorem box29512_15_gram167_checked : box29512_15_gram167.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram163_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram167_run box29512_15_gram167_left_eq box29512_15_gram167_right_eq box29512_15_gram168_checked box29512_15_gram169_checked

def box29512_15_gram163 : Tree 12 := .split 9 0xa174a685a784648287428532428032808130 4 8 (-91690351411547) box29512_15_gram164 box29512_15_gram167
private theorem box29512_15_gram163_checked : box29512_15_gram163.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram162_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram163_run box29512_15_gram163_left_eq box29512_15_gram163_right_eq box29512_15_gram164_checked box29512_15_gram167_checked

private def box29512_15_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram162_right.bind (run row29512Orientation.signs 6 0x2130a2844280328083408130))).map Grid.toRows)
private def box29512_15_gram170_run0 : Option (Grid 12) := box29512_15_gram170_run0Rows.map Grid.ofRows
private theorem box29512_15_gram170_run0_eq : (box29512_15_gram162_right.bind (run row29512Orientation.signs 6 0x2130a2844280328083408130)) = box29512_15_gram170_run0 := by decide +kernel

private theorem box29512_15_gram170_run : box29512_15_gram162_right.bind (run row29512Orientation.signs 6 0x2130a2844280328083408130) = box29512_15_gram170_run0 :=
  box29512_15_gram170_run0_eq

private def box29512_15_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram170_run0 0 0 4 8 (-91690351411547) false).map Grid.toRows)
private def box29512_15_gram170_left : Option (Grid 12) := box29512_15_gram170_leftRows.map Grid.ofRows
private theorem box29512_15_gram170_left_eq : splitChild? row29512Orientation.signs box29512_15_gram170_run0 0 0 4 8 (-91690351411547) false = box29512_15_gram170_left := by decide +kernel

private def box29512_15_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram170_run0 0 0 4 8 (-91690351411547) true).map Grid.toRows)
private def box29512_15_gram170_right : Option (Grid 12) := box29512_15_gram170_rightRows.map Grid.ofRows
private theorem box29512_15_gram170_right_eq : splitChild? row29512Orientation.signs box29512_15_gram170_run0 0 0 4 8 (-91690351411547) true = box29512_15_gram170_right := by decide +kernel

private def box29512_15_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram170_left.bind (run row29512Orientation.signs 12 0x643276816381a041632061a5a685a1848532a13287918140))).map Grid.toRows)
private def box29512_15_gram171_run0 : Option (Grid 12) := box29512_15_gram171_run0Rows.map Grid.ofRows
private theorem box29512_15_gram171_run0_eq : (box29512_15_gram170_left.bind (run row29512Orientation.signs 12 0x643276816381a041632061a5a685a1848532a13287918140)) = box29512_15_gram171_run0 := by decide +kernel

private theorem box29512_15_gram171_run : box29512_15_gram170_left.bind (run row29512Orientation.signs 12 0x643276816381a041632061a5a685a1848532a13287918140) = box29512_15_gram171_run0 :=
  box29512_15_gram171_run0_eq

private def box29512_15_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram171_run0 0 0 0 8 (204200577209671) false).map Grid.toRows)
private def box29512_15_gram171_left : Option (Grid 12) := box29512_15_gram171_leftRows.map Grid.ofRows
private theorem box29512_15_gram171_left_eq : splitChild? row29512Orientation.signs box29512_15_gram171_run0 0 0 0 8 (204200577209671) false = box29512_15_gram171_left := by decide +kernel

private def box29512_15_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram171_run0 0 0 0 8 (204200577209671) true).map Grid.toRows)
private def box29512_15_gram171_right : Option (Grid 12) := box29512_15_gram171_rightRows.map Grid.ofRows
private theorem box29512_15_gram171_right_eq : splitChild? row29512Orientation.signs box29512_15_gram171_run0 0 0 0 8 (204200577209671) true = box29512_15_gram171_right := by decide +kernel

private def box29512_15_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram171_left.bind (run row29512Orientation.signs 19 0x61a5768486426481a65161a58642a651a1847184618491836472874264814280874083408140))).map Grid.toRows)
private def box29512_15_gram172_run0 : Option (Grid 12) := box29512_15_gram172_run0Rows.map Grid.ofRows
private theorem box29512_15_gram172_run0_eq : (box29512_15_gram171_left.bind (run row29512Orientation.signs 19 0x61a5768486426481a65161a58642a651a1847184618491836472874264814280874083408140)) = box29512_15_gram172_run0 := by decide +kernel

private theorem box29512_15_gram172_run : box29512_15_gram171_left.bind (run row29512Orientation.signs 19 0x61a5768486426481a65161a58642a651a1847184618491836472874264814280874083408140) = box29512_15_gram172_run0 :=
  box29512_15_gram172_run0_eq

private def box29512_15_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram172_run0 0 0 4 8 (-94500077750545) false).map Grid.toRows)
private def box29512_15_gram172_left : Option (Grid 12) := box29512_15_gram172_leftRows.map Grid.ofRows
private theorem box29512_15_gram172_left_eq : splitChild? row29512Orientation.signs box29512_15_gram172_run0 0 0 4 8 (-94500077750545) false = box29512_15_gram172_left := by decide +kernel

private def box29512_15_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram172_run0 0 0 4 8 (-94500077750545) true).map Grid.toRows)
private def box29512_15_gram172_right : Option (Grid 12) := box29512_15_gram172_rightRows.map Grid.ofRows
private theorem box29512_15_gram172_right_eq : splitChild? row29512Orientation.signs box29512_15_gram172_run0 0 0 4 8 (-94500077750545) true = box29512_15_gram172_right := by decide +kernel

private def box29512_15_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram172_left.bind (run row29512Orientation.signs 32 0x867464728642648176b996b797b661a5a68476848642978196816481a65196b7648761a57684a184718461849183647287428642978164814280874083408140))).map Grid.toRows)
private def box29512_15_gram173_run0 : Option (Grid 12) := box29512_15_gram173_run0Rows.map Grid.ofRows
private theorem box29512_15_gram173_run0_eq : (box29512_15_gram172_left.bind (run row29512Orientation.signs 32 0x867464728642648176b996b797b661a5a68476848642978196816481a65196b7648761a57684a184718461849183647287428642978164814280874083408140)) = box29512_15_gram173_run0 := by decide +kernel

private theorem box29512_15_gram173_run : box29512_15_gram172_left.bind (run row29512Orientation.signs 32 0x867464728642648176b996b797b661a5a68476848642978196816481a65196b7648761a57684a184718461849183647287428642978164814280874083408140) = box29512_15_gram173_run0 :=
  box29512_15_gram173_run0_eq

def box29512_15_gram173 : Tree 12 := .close 32 0x867464728642648176b996b797b661a5a68476848642978196816481a65196b7648761a57684a184718461849183647287428642978164814280874083408140
private theorem box29512_15_gram173_checked : box29512_15_gram173.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram172_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram173_run (by decide +kernel)

private def box29512_15_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram172_right.bind (run row29512Orientation.signs 32 0x7364635454636472648163818671534176b996b797b661a57684864254a1978196816481a651734096b7648761a57684a184718461849183708264728742864297816481428083408140))).map Grid.toRows)
private def box29512_15_gram174_run0 : Option (Grid 12) := box29512_15_gram174_run0Rows.map Grid.ofRows
private theorem box29512_15_gram174_run0_eq : (box29512_15_gram172_right.bind (run row29512Orientation.signs 32 0x7364635454636472648163818671534176b996b797b661a57684864254a1978196816481a651734096b7648761a57684a184718461849183708264728742864297816481428083408140)) = box29512_15_gram174_run0 := by decide +kernel

private def box29512_15_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram174_run0.bind (run row29512Orientation.signs 5 0x73646354546364726481))).map Grid.toRows)
private def box29512_15_gram174_run32 : Option (Grid 12) := box29512_15_gram174_run32Rows.map Grid.ofRows
private theorem box29512_15_gram174_run32_eq : (box29512_15_gram174_run0.bind (run row29512Orientation.signs 5 0x73646354546364726481)) = box29512_15_gram174_run32 := by decide +kernel

private theorem box29512_15_gram174_run : box29512_15_gram172_right.bind (run row29512Orientation.signs 37 0x7364635454636472648163818671534176b996b797b661a57684864254a1978196816481a651734096b7648761a57684a184718461849183708264728742864297816481428083408140) = box29512_15_gram174_run32 :=
  run_from_eq row29512Orientation.signs 32 5 0x7364635454636472648163818671534176b996b797b661a57684864254a1978196816481a651734096b7648761a57684a184718461849183708264728742864297816481428083408140 box29512_15_gram174_run0_eq (box29512_15_gram174_run32_eq)

def box29512_15_gram174 : Tree 12 := .close 37 0x7364635454636472648163818671534176b996b797b661a57684864254a1978196816481a651734096b7648761a57684a184718461849183708264728742864297816481428083408140
private theorem box29512_15_gram174_checked : box29512_15_gram174.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram172_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram174_run (by decide +kernel)

def box29512_15_gram172 : Tree 12 := .split 19 0x61a5768486426481a65161a58642a651a1847184618491836472874264814280874083408140 4 8 (-94500077750545) box29512_15_gram173 box29512_15_gram174
private theorem box29512_15_gram172_checked : box29512_15_gram172.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram171_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram172_run box29512_15_gram172_left_eq box29512_15_gram172_right_eq box29512_15_gram173_checked box29512_15_gram174_checked

private def box29512_15_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram171_right.bind (run row29512Orientation.signs 3 0x504154a16472))).map Grid.toRows)
private def box29512_15_gram175_run0 : Option (Grid 12) := box29512_15_gram175_run0Rows.map Grid.ofRows
private theorem box29512_15_gram175_run0_eq : (box29512_15_gram171_right.bind (run row29512Orientation.signs 3 0x504154a16472)) = box29512_15_gram175_run0 := by decide +kernel

private theorem box29512_15_gram175_run : box29512_15_gram171_right.bind (run row29512Orientation.signs 3 0x504154a16472) = box29512_15_gram175_run0 :=
  box29512_15_gram175_run0_eq

private def box29512_15_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram175_run0 0 0 4 8 (-94500077750545) false).map Grid.toRows)
private def box29512_15_gram175_left : Option (Grid 12) := box29512_15_gram175_leftRows.map Grid.ofRows
private theorem box29512_15_gram175_left_eq : splitChild? row29512Orientation.signs box29512_15_gram175_run0 0 0 4 8 (-94500077750545) false = box29512_15_gram175_left := by decide +kernel

private def box29512_15_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram175_run0 0 0 4 8 (-94500077750545) true).map Grid.toRows)
private def box29512_15_gram175_right : Option (Grid 12) := box29512_15_gram175_rightRows.map Grid.ofRows
private theorem box29512_15_gram175_right_eq : splitChild? row29512Orientation.signs box29512_15_gram175_run0 0 0 4 8 (-94500077750545) true = box29512_15_gram175_right := by decide +kernel

private def box29512_15_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram175_left.bind (run row29512Orientation.signs 32 0xb187b18661a571a4a784a6846184867287b1b891874071406487b1867684b18370828642b8916481b38187406487b18676846184b18370828642b8916481b38187406487b1867684618470828642b891648187406487b186b16576846184b573708286426481534154a0874073406487758676847584618485a350a37082756286426481534154a0874050a37082864254a16481b871534154a08740a3406487b586b18661a57684a18471846184a084918370826472874286426481b8714280874083408140))).map Grid.toRows)
private def box29512_15_gram176_run0 : Option (Grid 12) := box29512_15_gram176_run0Rows.map Grid.ofRows
private theorem box29512_15_gram176_run0_eq : (box29512_15_gram175_left.bind (run row29512Orientation.signs 32 0xb187b18661a571a4a784a6846184867287b1b891874071406487b1867684b18370828642b8916481b38187406487b18676846184b18370828642b8916481b38187406487b1867684618470828642b891648187406487b186b16576846184b573708286426481534154a0874073406487758676847584618485a350a37082756286426481534154a0874050a37082864254a16481b871534154a08740a3406487b586b18661a57684a18471846184a084918370826472874286426481b8714280874083408140)) = box29512_15_gram176_run0 := by decide +kernel

private def box29512_15_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram176_run0.bind (run row29512Orientation.signs 32 0xb187b18661a571a4a784a6846184867287b1b891874071406487b1867684b18370828642b8916481b38187406487b18676846184b18370828642b8916481b38187406487b1867684618470828642b891648187406487b186b16576846184b573708286426481534154a0874073406487758676847584618485a350a370827562864264815341))).map Grid.toRows)
private def box29512_15_gram176_run32 : Option (Grid 12) := box29512_15_gram176_run32Rows.map Grid.ofRows
private theorem box29512_15_gram176_run32_eq : (box29512_15_gram176_run0.bind (run row29512Orientation.signs 32 0xb187b18661a571a4a784a6846184867287b1b891874071406487b1867684b18370828642b8916481b38187406487b18676846184b18370828642b8916481b38187406487b1867684618470828642b891648187406487b186b16576846184b573708286426481534154a0874073406487758676847584618485a350a370827562864264815341)) = box29512_15_gram176_run32 := by decide +kernel

private def box29512_15_gram176_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram176_run32.bind (run row29512Orientation.signs 32 0xb187b18661a571a4a784a6846184867287b1b891874071406487b1867684b18370828642b8916481b38187406487b18676846184b18370828642b8916481b38187406487b186))).map Grid.toRows)
private def box29512_15_gram176_run64 : Option (Grid 12) := box29512_15_gram176_run64Rows.map Grid.ofRows
private theorem box29512_15_gram176_run64_eq : (box29512_15_gram176_run32.bind (run row29512Orientation.signs 32 0xb187b18661a571a4a784a6846184867287b1b891874071406487b1867684b18370828642b8916481b38187406487b18676846184b18370828642b8916481b38187406487b186)) = box29512_15_gram176_run64 := by decide +kernel

private def box29512_15_gram176_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram176_run64.bind (run row29512Orientation.signs 3 0xb187b18661a5))).map Grid.toRows)
private def box29512_15_gram176_run96 : Option (Grid 12) := box29512_15_gram176_run96Rows.map Grid.ofRows
private theorem box29512_15_gram176_run96_eq : (box29512_15_gram176_run64.bind (run row29512Orientation.signs 3 0xb187b18661a5)) = box29512_15_gram176_run96 := by decide +kernel

private theorem box29512_15_gram176_run : box29512_15_gram175_left.bind (run row29512Orientation.signs 99 0xb187b18661a571a4a784a6846184867287b1b891874071406487b1867684b18370828642b8916481b38187406487b18676846184b18370828642b8916481b38187406487b1867684618470828642b891648187406487b186b16576846184b573708286426481534154a0874073406487758676847584618485a350a37082756286426481534154a0874050a37082864254a16481b871534154a08740a3406487b586b18661a57684a18471846184a084918370826472874286426481b8714280874083408140) = box29512_15_gram176_run96 :=
  run_from_eq row29512Orientation.signs 32 67 0xb187b18661a571a4a784a6846184867287b1b891874071406487b1867684b18370828642b8916481b38187406487b18676846184b18370828642b8916481b38187406487b1867684618470828642b891648187406487b186b16576846184b573708286426481534154a0874073406487758676847584618485a350a37082756286426481534154a0874050a37082864254a16481b871534154a08740a3406487b586b18661a57684a18471846184a084918370826472874286426481b8714280874083408140 box29512_15_gram176_run0_eq (run_from_eq row29512Orientation.signs 32 35 0xb187b18661a571a4a784a6846184867287b1b891874071406487b1867684b18370828642b8916481b38187406487b18676846184b18370828642b8916481b38187406487b1867684618470828642b891648187406487b186b16576846184b573708286426481534154a0874073406487758676847584618485a350a370827562864264815341 box29512_15_gram176_run32_eq (run_from_eq row29512Orientation.signs 32 3 0xb187b18661a571a4a784a6846184867287b1b891874071406487b1867684b18370828642b8916481b38187406487b18676846184b18370828642b8916481b38187406487b186 box29512_15_gram176_run64_eq (box29512_15_gram176_run96_eq)))

def box29512_15_gram176 : Tree 12 := .close 99 0xb187b18661a571a4a784a6846184867287b1b891874071406487b1867684b18370828642b8916481b38187406487b18676846184b18370828642b8916481b38187406487b1867684618470828642b891648187406487b186b16576846184b573708286426481534154a0874073406487758676847584618485a350a37082756286426481534154a0874050a37082864254a16481b871534154a08740a3406487b586b18661a57684a18471846184a084918370826472874286426481b8714280874083408140
private theorem box29512_15_gram176_checked : box29512_15_gram176.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram175_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram176_run (by decide +kernel)

private def box29512_15_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram175_right.bind (run row29512Orientation.signs 32 0x847287b1b891b197b186b18397b1b891b186b1838642b8916481b381b1868642b891648161a5b165b573a6515341b5867586b18671a476847584618485a37562864254a197816481534154a0a740a3407340648761a57684a18471846184a084918370826472874286426481b8714280874083408140))).map Grid.toRows)
private def box29512_15_gram177_run0 : Option (Grid 12) := box29512_15_gram177_run0Rows.map Grid.ofRows
private theorem box29512_15_gram177_run0_eq : (box29512_15_gram175_right.bind (run row29512Orientation.signs 32 0x847287b1b891b197b186b18397b1b891b186b1838642b8916481b381b1868642b891648161a5b165b573a6515341b5867586b18671a476847584618485a37562864254a197816481534154a0a740a3407340648761a57684a18471846184a084918370826472874286426481b8714280874083408140)) = box29512_15_gram177_run0 := by decide +kernel

private def box29512_15_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram177_run0.bind (run row29512Orientation.signs 27 0x847287b1b891b197b186b18397b1b891b186b1838642b8916481b381b1868642b891648161a5b165b573a6515341b5867586b18671a4))).map Grid.toRows)
private def box29512_15_gram177_run32 : Option (Grid 12) := box29512_15_gram177_run32Rows.map Grid.ofRows
private theorem box29512_15_gram177_run32_eq : (box29512_15_gram177_run0.bind (run row29512Orientation.signs 27 0x847287b1b891b197b186b18397b1b891b186b1838642b8916481b381b1868642b891648161a5b165b573a6515341b5867586b18671a4)) = box29512_15_gram177_run32 := by decide +kernel

private theorem box29512_15_gram177_run : box29512_15_gram175_right.bind (run row29512Orientation.signs 59 0x847287b1b891b197b186b18397b1b891b186b1838642b8916481b381b1868642b891648161a5b165b573a6515341b5867586b18671a476847584618485a37562864254a197816481534154a0a740a3407340648761a57684a18471846184a084918370826472874286426481b8714280874083408140) = box29512_15_gram177_run32 :=
  run_from_eq row29512Orientation.signs 32 27 0x847287b1b891b197b186b18397b1b891b186b1838642b8916481b381b1868642b891648161a5b165b573a6515341b5867586b18671a476847584618485a37562864254a197816481534154a0a740a3407340648761a57684a18471846184a084918370826472874286426481b8714280874083408140 box29512_15_gram177_run0_eq (box29512_15_gram177_run32_eq)

def box29512_15_gram177 : Tree 12 := .close 59 0x847287b1b891b197b186b18397b1b891b186b1838642b8916481b381b1868642b891648161a5b165b573a6515341b5867586b18671a476847584618485a37562864254a197816481534154a0a740a3407340648761a57684a18471846184a084918370826472874286426481b8714280874083408140
private theorem box29512_15_gram177_checked : box29512_15_gram177.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram175_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram177_run (by decide +kernel)

def box29512_15_gram175 : Tree 12 := .split 3 0x504154a16472 4 8 (-94500077750545) box29512_15_gram176 box29512_15_gram177
private theorem box29512_15_gram175_checked : box29512_15_gram175.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram171_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram175_run box29512_15_gram175_left_eq box29512_15_gram175_right_eq box29512_15_gram176_checked box29512_15_gram177_checked

def box29512_15_gram171 : Tree 12 := .split 12 0x643276816381a041632061a5a685a1848532a13287918140 0 8 (204200577209671) box29512_15_gram172 box29512_15_gram175
private theorem box29512_15_gram171_checked : box29512_15_gram171.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram170_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram171_run box29512_15_gram171_left_eq box29512_15_gram171_right_eq box29512_15_gram172_checked box29512_15_gram175_checked

private def box29512_15_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram170_right.bind (run row29512Orientation.signs 11 0x643276816381a041632061a5a1848742a13242808140))).map Grid.toRows)
private def box29512_15_gram178_run0 : Option (Grid 12) := box29512_15_gram178_run0Rows.map Grid.ofRows
private theorem box29512_15_gram178_run0_eq : (box29512_15_gram170_right.bind (run row29512Orientation.signs 11 0x643276816381a041632061a5a1848742a13242808140)) = box29512_15_gram178_run0 := by decide +kernel

private theorem box29512_15_gram178_run : box29512_15_gram170_right.bind (run row29512Orientation.signs 11 0x643276816381a041632061a5a1848742a13242808140) = box29512_15_gram178_run0 :=
  box29512_15_gram178_run0_eq

private def box29512_15_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram178_run0 0 0 0 8 (204200577209671) false).map Grid.toRows)
private def box29512_15_gram178_left : Option (Grid 12) := box29512_15_gram178_leftRows.map Grid.ofRows
private theorem box29512_15_gram178_left_eq : splitChild? row29512Orientation.signs box29512_15_gram178_run0 0 0 0 8 (204200577209671) false = box29512_15_gram178_left := by decide +kernel

private def box29512_15_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram178_run0 0 0 0 8 (204200577209671) true).map Grid.toRows)
private def box29512_15_gram178_right : Option (Grid 12) := box29512_15_gram178_rightRows.map Grid.ofRows
private theorem box29512_15_gram178_right_eq : splitChild? row29512Orientation.signs box29512_15_gram178_run0 0 0 0 8 (204200577209671) true = box29512_15_gram178_right := by decide +kernel

private def box29512_15_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram178_left.bind (run row29512Orientation.signs 32 0xb186b183b891b381b186b184b891b186b184b891b49797b6b184b89196b7b49797b6b186b16596b797b6b5867684618485a38642b89196816481534154a096b797b6b18661a5b16596b797b6b586768485a350a3864296816481a651534154a096b797b696b797b661a57684618450a3864296816481a651534196b761a576846184864254a197816481b871a651a340943061a5a684a18471846184a084918390836472874264814280874083408140))).map Grid.toRows)
private def box29512_15_gram179_run0 : Option (Grid 12) := box29512_15_gram179_run0Rows.map Grid.ofRows
private theorem box29512_15_gram179_run0_eq : (box29512_15_gram178_left.bind (run row29512Orientation.signs 32 0xb186b183b891b381b186b184b891b186b184b891b49797b6b184b89196b7b49797b6b186b16596b797b6b5867684618485a38642b89196816481534154a096b797b6b18661a5b16596b797b6b586768485a350a3864296816481a651534154a096b797b696b797b661a57684618450a3864296816481a651534196b761a576846184864254a197816481b871a651a340943061a5a684a18471846184a084918390836472874264814280874083408140)) = box29512_15_gram179_run0 := by decide +kernel

private def box29512_15_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram179_run0.bind (run row29512Orientation.signs 32 0xb186b183b891b381b186b184b891b186b184b891b49797b6b184b89196b7b49797b6b186b16596b797b6b5867684618485a38642b89196816481534154a096b797b6b18661a5b16596b797b6b586768485a350a3864296816481a651534154a096b797b696b797b661a57684618450a3))).map Grid.toRows)
private def box29512_15_gram179_run32 : Option (Grid 12) := box29512_15_gram179_run32Rows.map Grid.ofRows
private theorem box29512_15_gram179_run32_eq : (box29512_15_gram179_run0.bind (run row29512Orientation.signs 32 0xb186b183b891b381b186b184b891b186b184b891b49797b6b184b89196b7b49797b6b186b16596b797b6b5867684618485a38642b89196816481534154a096b797b6b18661a5b16596b797b6b586768485a350a3864296816481a651534154a096b797b696b797b661a57684618450a3)) = box29512_15_gram179_run32 := by decide +kernel

private def box29512_15_gram179_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram179_run32.bind (run row29512Orientation.signs 24 0xb186b183b891b381b186b184b891b186b184b891b49797b6b184b89196b7b49797b6b186b16596b797b6b58676846184))).map Grid.toRows)
private def box29512_15_gram179_run64 : Option (Grid 12) := box29512_15_gram179_run64Rows.map Grid.ofRows
private theorem box29512_15_gram179_run64_eq : (box29512_15_gram179_run32.bind (run row29512Orientation.signs 24 0xb186b183b891b381b186b184b891b186b184b891b49797b6b184b89196b7b49797b6b186b16596b797b6b58676846184)) = box29512_15_gram179_run64 := by decide +kernel

private theorem box29512_15_gram179_run : box29512_15_gram178_left.bind (run row29512Orientation.signs 88 0xb186b183b891b381b186b184b891b186b184b891b49797b6b184b89196b7b49797b6b186b16596b797b6b5867684618485a38642b89196816481534154a096b797b6b18661a5b16596b797b6b586768485a350a3864296816481a651534154a096b797b696b797b661a57684618450a3864296816481a651534196b761a576846184864254a197816481b871a651a340943061a5a684a18471846184a084918390836472874264814280874083408140) = box29512_15_gram179_run64 :=
  run_from_eq row29512Orientation.signs 32 56 0xb186b183b891b381b186b184b891b186b184b891b49797b6b184b89196b7b49797b6b186b16596b797b6b5867684618485a38642b89196816481534154a096b797b6b18661a5b16596b797b6b586768485a350a3864296816481a651534154a096b797b696b797b661a57684618450a3864296816481a651534196b761a576846184864254a197816481b871a651a340943061a5a684a18471846184a084918390836472874264814280874083408140 box29512_15_gram179_run0_eq (run_from_eq row29512Orientation.signs 32 24 0xb186b183b891b381b186b184b891b186b184b891b49797b6b184b89196b7b49797b6b186b16596b797b6b5867684618485a38642b89196816481534154a096b797b6b18661a5b16596b797b6b586768485a350a3864296816481a651534154a096b797b696b797b661a57684618450a3 box29512_15_gram179_run32_eq (box29512_15_gram179_run64_eq))

private def box29512_15_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram179_run64 0 0 4 8 (-88880625072550) false).map Grid.toRows)
private def box29512_15_gram179_left : Option (Grid 12) := box29512_15_gram179_leftRows.map Grid.ofRows
private theorem box29512_15_gram179_left_eq : splitChild? row29512Orientation.signs box29512_15_gram179_run64 0 0 4 8 (-88880625072550) false = box29512_15_gram179_left := by decide +kernel

private def box29512_15_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram179_run64 0 0 4 8 (-88880625072550) true).map Grid.toRows)
private def box29512_15_gram179_right : Option (Grid 12) := box29512_15_gram179_rightRows.map Grid.ofRows
private theorem box29512_15_gram179_right_eq : splitChild? row29512Orientation.signs box29512_15_gram179_run64 0 0 4 8 (-88880625072550) true = box29512_15_gram179_right := by decide +kernel

private def box29512_15_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram179_left.bind (run row29512Orientation.signs 21 0x847287b1b891b19797b6b18661a5b1947684b184a18471849183647287428642b8919481428083408140))).map Grid.toRows)
private def box29512_15_gram180_run0 : Option (Grid 12) := box29512_15_gram180_run0Rows.map Grid.ofRows
private theorem box29512_15_gram180_run0_eq : (box29512_15_gram179_left.bind (run row29512Orientation.signs 21 0x847287b1b891b19797b6b18661a5b1947684b184a18471849183647287428642b8919481428083408140)) = box29512_15_gram180_run0 := by decide +kernel

private theorem box29512_15_gram180_run : box29512_15_gram179_left.bind (run row29512Orientation.signs 21 0x847287b1b891b19797b6b18661a5b1947684b184a18471849183647287428642b8919481428083408140) = box29512_15_gram180_run0 :=
  box29512_15_gram180_run0_eq

def box29512_15_gram180 : Tree 12 := .close 21 0x847287b1b891b19797b6b18661a5b1947684b184a18471849183647287428642b8919481428083408140
private theorem box29512_15_gram180_checked : box29512_15_gram180.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram179_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram180_run (by decide +kernel)

private def box29512_15_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram179_right.bind (run row29512Orientation.signs 18 0x847287b1b891b19797b6b18661a5b1947684b184a184718487428642b891978142808140))).map Grid.toRows)
private def box29512_15_gram181_run0 : Option (Grid 12) := box29512_15_gram181_run0Rows.map Grid.ofRows
private theorem box29512_15_gram181_run0_eq : (box29512_15_gram179_right.bind (run row29512Orientation.signs 18 0x847287b1b891b19797b6b18661a5b1947684b184a184718487428642b891978142808140)) = box29512_15_gram181_run0 := by decide +kernel

private theorem box29512_15_gram181_run : box29512_15_gram179_right.bind (run row29512Orientation.signs 18 0x847287b1b891b19797b6b18661a5b1947684b184a184718487428642b891978142808140) = box29512_15_gram181_run0 :=
  box29512_15_gram181_run0_eq

def box29512_15_gram181 : Tree 12 := .close 18 0x847287b1b891b19797b6b18661a5b1947684b184a184718487428642b891978142808140
private theorem box29512_15_gram181_checked : box29512_15_gram181.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram179_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram181_run (by decide +kernel)

def box29512_15_gram179 : Tree 12 := .split 88 0xb186b183b891b381b186b184b891b186b184b891b49797b6b184b89196b7b49797b6b186b16596b797b6b5867684618485a38642b89196816481534154a096b797b6b18661a5b16596b797b6b586768485a350a3864296816481a651534154a096b797b696b797b661a57684618450a3864296816481a651534196b761a576846184864254a197816481b871a651a340943061a5a684a18471846184a084918390836472874264814280874083408140 4 8 (-88880625072550) box29512_15_gram180 box29512_15_gram181
private theorem box29512_15_gram179_checked : box29512_15_gram179.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram178_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram179_run box29512_15_gram179_left_eq box29512_15_gram179_right_eq box29512_15_gram180_checked box29512_15_gram181_checked

private def box29512_15_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram178_right.bind (run row29512Orientation.signs 15 0xa651504154a161a5a684a184718461849183647287424280874083408140))).map Grid.toRows)
private def box29512_15_gram182_run0 : Option (Grid 12) := box29512_15_gram182_run0Rows.map Grid.ofRows
private theorem box29512_15_gram182_run0_eq : (box29512_15_gram178_right.bind (run row29512Orientation.signs 15 0xa651504154a161a5a684a184718461849183647287424280874083408140)) = box29512_15_gram182_run0 := by decide +kernel

private theorem box29512_15_gram182_run : box29512_15_gram178_right.bind (run row29512Orientation.signs 15 0xa651504154a161a5a684a184718461849183647287424280874083408140) = box29512_15_gram182_run0 :=
  box29512_15_gram182_run0_eq

private def box29512_15_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram182_run0 0 0 4 8 (-88880625072550) false).map Grid.toRows)
private def box29512_15_gram182_left : Option (Grid 12) := box29512_15_gram182_leftRows.map Grid.ofRows
private theorem box29512_15_gram182_left_eq : splitChild? row29512Orientation.signs box29512_15_gram182_run0 0 0 4 8 (-88880625072550) false = box29512_15_gram182_left := by decide +kernel

private def box29512_15_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram182_run0 0 0 4 8 (-88880625072550) true).map Grid.toRows)
private def box29512_15_gram182_right : Option (Grid 12) := box29512_15_gram182_rightRows.map Grid.ofRows
private theorem box29512_15_gram182_right_eq : splitChild? row29512Orientation.signs box29512_15_gram182_run0 0 0 4 8 (-88880625072550) true = box29512_15_gram182_right := by decide +kernel

private def box29512_15_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram182_left.bind (run row29512Orientation.signs 32 0xa165a68461848672647287b1b891648176b996b7b19797b6b18661a5b19476846184b183a65364728642b89176b996b7b49797b6b3a6b18676846184b8919681648163815341ba7096b7648797b6b18661a5b165b09476846184b0938642b891978196816481a65196b7b4976487b3a6b586b18661a5b16571a47684618485a3864254a1978164816381a651534154a0ba70a740a3409430b0986487ba86b58661a5a7847684a18471846184b084a0849183908370826472874286426481b8714280874083408140))).map Grid.toRows)
private def box29512_15_gram183_run0 : Option (Grid 12) := box29512_15_gram183_run0Rows.map Grid.ofRows
private theorem box29512_15_gram183_run0_eq : (box29512_15_gram182_left.bind (run row29512Orientation.signs 32 0xa165a68461848672647287b1b891648176b996b7b19797b6b18661a5b19476846184b183a65364728642b89176b996b7b49797b6b3a6b18676846184b8919681648163815341ba7096b7648797b6b18661a5b165b09476846184b0938642b891978196816481a65196b7b4976487b3a6b586b18661a5b16571a47684618485a3864254a1978164816381a651534154a0ba70a740a3409430b0986487ba86b58661a5a7847684a18471846184b084a0849183908370826472874286426481b8714280874083408140)) = box29512_15_gram183_run0 := by decide +kernel

private def box29512_15_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram183_run0.bind (run row29512Orientation.signs 32 0xa165a68461848672647287b1b891648176b996b7b19797b6b18661a5b19476846184b183a65364728642b89176b996b7b49797b6b3a6b18676846184b8919681648163815341ba7096b7648797b6b18661a5b165b09476846184b0938642b891978196816481a65196b7b4976487b3a6b586b18661a5b16571a47684618485a3864254a197816481))).map Grid.toRows)
private def box29512_15_gram183_run32 : Option (Grid 12) := box29512_15_gram183_run32Rows.map Grid.ofRows
private theorem box29512_15_gram183_run32_eq : (box29512_15_gram183_run0.bind (run row29512Orientation.signs 32 0xa165a68461848672647287b1b891648176b996b7b19797b6b18661a5b19476846184b183a65364728642b89176b996b7b49797b6b3a6b18676846184b8919681648163815341ba7096b7648797b6b18661a5b165b09476846184b0938642b891978196816481a65196b7b4976487b3a6b586b18661a5b16571a47684618485a3864254a197816481)) = box29512_15_gram183_run32 := by decide +kernel

private def box29512_15_gram183_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram183_run32.bind (run row29512Orientation.signs 32 0xa165a68461848672647287b1b891648176b996b7b19797b6b18661a5b19476846184b183a65364728642b89176b996b7b49797b6b3a6b18676846184b8919681648163815341ba70))).map Grid.toRows)
private def box29512_15_gram183_run64 : Option (Grid 12) := box29512_15_gram183_run64Rows.map Grid.ofRows
private theorem box29512_15_gram183_run64_eq : (box29512_15_gram183_run32.bind (run row29512Orientation.signs 32 0xa165a68461848672647287b1b891648176b996b7b19797b6b18661a5b19476846184b183a65364728642b89176b996b7b49797b6b3a6b18676846184b8919681648163815341ba70)) = box29512_15_gram183_run64 := by decide +kernel

private def box29512_15_gram183_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram183_run64.bind (run row29512Orientation.signs 4 0xa165a68461848672))).map Grid.toRows)
private def box29512_15_gram183_run96 : Option (Grid 12) := box29512_15_gram183_run96Rows.map Grid.ofRows
private theorem box29512_15_gram183_run96_eq : (box29512_15_gram183_run64.bind (run row29512Orientation.signs 4 0xa165a68461848672)) = box29512_15_gram183_run96 := by decide +kernel

private theorem box29512_15_gram183_run : box29512_15_gram182_left.bind (run row29512Orientation.signs 100 0xa165a68461848672647287b1b891648176b996b7b19797b6b18661a5b19476846184b183a65364728642b89176b996b7b49797b6b3a6b18676846184b8919681648163815341ba7096b7648797b6b18661a5b165b09476846184b0938642b891978196816481a65196b7b4976487b3a6b586b18661a5b16571a47684618485a3864254a1978164816381a651534154a0ba70a740a3409430b0986487ba86b58661a5a7847684a18471846184b084a0849183908370826472874286426481b8714280874083408140) = box29512_15_gram183_run96 :=
  run_from_eq row29512Orientation.signs 32 68 0xa165a68461848672647287b1b891648176b996b7b19797b6b18661a5b19476846184b183a65364728642b89176b996b7b49797b6b3a6b18676846184b8919681648163815341ba7096b7648797b6b18661a5b165b09476846184b0938642b891978196816481a65196b7b4976487b3a6b586b18661a5b16571a47684618485a3864254a1978164816381a651534154a0ba70a740a3409430b0986487ba86b58661a5a7847684a18471846184b084a0849183908370826472874286426481b8714280874083408140 box29512_15_gram183_run0_eq (run_from_eq row29512Orientation.signs 32 36 0xa165a68461848672647287b1b891648176b996b7b19797b6b18661a5b19476846184b183a65364728642b89176b996b7b49797b6b3a6b18676846184b8919681648163815341ba7096b7648797b6b18661a5b165b09476846184b0938642b891978196816481a65196b7b4976487b3a6b586b18661a5b16571a47684618485a3864254a197816481 box29512_15_gram183_run32_eq (run_from_eq row29512Orientation.signs 32 4 0xa165a68461848672647287b1b891648176b996b7b19797b6b18661a5b19476846184b183a65364728642b89176b996b7b49797b6b3a6b18676846184b8919681648163815341ba70 box29512_15_gram183_run64_eq (box29512_15_gram183_run96_eq)))

def box29512_15_gram183 : Tree 12 := .close 100 0xa165a68461848672647287b1b891648176b996b7b19797b6b18661a5b19476846184b183a65364728642b89176b996b7b49797b6b3a6b18676846184b8919681648163815341ba7096b7648797b6b18661a5b165b09476846184b0938642b891978196816481a65196b7b4976487b3a6b586b18661a5b16571a47684618485a3864254a1978164816381a651534154a0ba70a740a3409430b0986487ba86b58661a5a7847684a18471846184b084a0849183908370826472874286426481b8714280874083408140
private theorem box29512_15_gram183_checked : box29512_15_gram183.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram182_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram183_run (by decide +kernel)

private def box29512_15_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram182_right.bind (run row29512Orientation.signs 32 0xa165a6846184647276b996b797b676849681648196b7648797b661a5768461848642978196816481a65196b7648761a57684a18471846184918364728742864297816481428083408140))).map Grid.toRows)
private def box29512_15_gram184_run0 : Option (Grid 12) := box29512_15_gram184_run0Rows.map Grid.ofRows
private theorem box29512_15_gram184_run0_eq : (box29512_15_gram182_right.bind (run row29512Orientation.signs 32 0xa165a6846184647276b996b797b676849681648196b7648797b661a5768461848642978196816481a65196b7648761a57684a18471846184918364728742864297816481428083408140)) = box29512_15_gram184_run0 := by decide +kernel

private def box29512_15_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram184_run0.bind (run row29512Orientation.signs 5 0xa165a6846184647276b9))).map Grid.toRows)
private def box29512_15_gram184_run32 : Option (Grid 12) := box29512_15_gram184_run32Rows.map Grid.ofRows
private theorem box29512_15_gram184_run32_eq : (box29512_15_gram184_run0.bind (run row29512Orientation.signs 5 0xa165a6846184647276b9)) = box29512_15_gram184_run32 := by decide +kernel

private theorem box29512_15_gram184_run : box29512_15_gram182_right.bind (run row29512Orientation.signs 37 0xa165a6846184647276b996b797b676849681648196b7648797b661a5768461848642978196816481a65196b7648761a57684a18471846184918364728742864297816481428083408140) = box29512_15_gram184_run32 :=
  run_from_eq row29512Orientation.signs 32 5 0xa165a6846184647276b996b797b676849681648196b7648797b661a5768461848642978196816481a65196b7648761a57684a18471846184918364728742864297816481428083408140 box29512_15_gram184_run0_eq (box29512_15_gram184_run32_eq)

def box29512_15_gram184 : Tree 12 := .close 37 0xa165a6846184647276b996b797b676849681648196b7648797b661a5768461848642978196816481a65196b7648761a57684a18471846184918364728742864297816481428083408140
private theorem box29512_15_gram184_checked : box29512_15_gram184.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram182_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram184_run (by decide +kernel)

def box29512_15_gram182 : Tree 12 := .split 15 0xa651504154a161a5a684a184718461849183647287424280874083408140 4 8 (-88880625072550) box29512_15_gram183 box29512_15_gram184
private theorem box29512_15_gram182_checked : box29512_15_gram182.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram178_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram182_run box29512_15_gram182_left_eq box29512_15_gram182_right_eq box29512_15_gram183_checked box29512_15_gram184_checked

def box29512_15_gram178 : Tree 12 := .split 11 0x643276816381a041632061a5a1848742a13242808140 0 8 (204200577209671) box29512_15_gram179 box29512_15_gram182
private theorem box29512_15_gram178_checked : box29512_15_gram178.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram170_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram178_run box29512_15_gram178_left_eq box29512_15_gram178_right_eq box29512_15_gram179_checked box29512_15_gram182_checked

def box29512_15_gram170 : Tree 12 := .split 6 0x2130a2844280328083408130 4 8 (-91690351411547) box29512_15_gram171 box29512_15_gram178
private theorem box29512_15_gram170_checked : box29512_15_gram170.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram162_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram170_run box29512_15_gram170_left_eq box29512_15_gram170_right_eq box29512_15_gram171_checked box29512_15_gram178_checked

def box29512_15_gram162 : Tree 12 := .split 0 0x0 0 8 (198702296769904) box29512_15_gram163 box29512_15_gram170
theorem box29512_15_gram162_checked : box29512_15_gram162.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram161_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram162_run box29512_15_gram162_left_eq box29512_15_gram162_right_eq box29512_15_gram163_checked box29512_15_gram170_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
