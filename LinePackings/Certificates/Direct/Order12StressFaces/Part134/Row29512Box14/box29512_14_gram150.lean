module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14.Bounds

/-! # Gram checks for row 29512 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_14_gram150_run : box29512_14_gram149_left.bind (run row29512Orientation.signs 0 0x0) = box29512_14_gram149_left :=
  run_from_zero row29512Orientation.signs 0 box29512_14_gram149_left

private def box29512_14_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram149_left 0 0 0 8 (198291177810516) false).map Grid.toRows)
private def box29512_14_gram150_left : Option (Grid 12) := box29512_14_gram150_leftRows.map Grid.ofRows
private theorem box29512_14_gram150_left_eq : splitChild? row29512Orientation.signs box29512_14_gram149_left 0 0 0 8 (198291177810516) false = box29512_14_gram150_left := by decide +kernel

private def box29512_14_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram149_left 0 0 0 8 (198291177810516) true).map Grid.toRows)
private def box29512_14_gram150_right : Option (Grid 12) := box29512_14_gram150_rightRows.map Grid.ofRows
private theorem box29512_14_gram150_right_eq : splitChild? row29512Orientation.signs box29512_14_gram149_left 0 0 0 8 (198291177810516) true = box29512_14_gram150_right := by decide +kernel

private def box29512_14_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram150_left.bind (run row29512Orientation.signs 8 0x61a5a184a174a7848742428081408130))).map Grid.toRows)
private def box29512_14_gram151_run0 : Option (Grid 12) := box29512_14_gram151_run0Rows.map Grid.ofRows
private theorem box29512_14_gram151_run0_eq : (box29512_14_gram150_left.bind (run row29512Orientation.signs 8 0x61a5a184a174a7848742428081408130)) = box29512_14_gram151_run0 := by decide +kernel

private theorem box29512_14_gram151_run : box29512_14_gram150_left.bind (run row29512Orientation.signs 8 0x61a5a184a174a7848742428081408130) = box29512_14_gram151_run0 :=
  box29512_14_gram151_run0_eq

private def box29512_14_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram151_run0 0 0 4 8 (-90842788956266) false).map Grid.toRows)
private def box29512_14_gram151_left : Option (Grid 12) := box29512_14_gram151_leftRows.map Grid.ofRows
private theorem box29512_14_gram151_left_eq : splitChild? row29512Orientation.signs box29512_14_gram151_run0 0 0 4 8 (-90842788956266) false = box29512_14_gram151_left := by decide +kernel

private def box29512_14_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram151_run0 0 0 4 8 (-90842788956266) true).map Grid.toRows)
private def box29512_14_gram151_right : Option (Grid 12) := box29512_14_gram151_rightRows.map Grid.ofRows
private theorem box29512_14_gram151_right_eq : splitChild? row29512Orientation.signs box29512_14_gram151_run0 0 0 4 8 (-90842788956266) true = box29512_14_gram151_right := by decide +kernel

private def box29512_14_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram151_left.bind (run row29512Orientation.signs 10 0xa65161a5a651a184618464727681428087408140))).map Grid.toRows)
private def box29512_14_gram152_run0 : Option (Grid 12) := box29512_14_gram152_run0Rows.map Grid.ofRows
private theorem box29512_14_gram152_run0_eq : (box29512_14_gram151_left.bind (run row29512Orientation.signs 10 0xa65161a5a651a184618464727681428087408140)) = box29512_14_gram152_run0 := by decide +kernel

private theorem box29512_14_gram152_run : box29512_14_gram151_left.bind (run row29512Orientation.signs 10 0xa65161a5a651a184618464727681428087408140) = box29512_14_gram152_run0 :=
  box29512_14_gram152_run0_eq

private def box29512_14_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram152_run0 0 0 0 8 (192772055844521) false).map Grid.toRows)
private def box29512_14_gram152_left : Option (Grid 12) := box29512_14_gram152_leftRows.map Grid.ofRows
private theorem box29512_14_gram152_left_eq : splitChild? row29512Orientation.signs box29512_14_gram152_run0 0 0 0 8 (192772055844521) false = box29512_14_gram152_left := by decide +kernel

private def box29512_14_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram152_run0 0 0 0 8 (192772055844521) true).map Grid.toRows)
private def box29512_14_gram152_right : Option (Grid 12) := box29512_14_gram152_rightRows.map Grid.ofRows
private theorem box29512_14_gram152_right_eq : splitChild? row29512Orientation.signs box29512_14_gram152_run0 0 0 0 8 (192772055844521) true = box29512_14_gram152_right := by decide +kernel

private def box29512_14_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram152_left.bind (run row29512Orientation.signs 20 0x76b996b797b67684864297819681648161a5a684a184618491836472874286426481428083408140))).map Grid.toRows)
private def box29512_14_gram153_run0 : Option (Grid 12) := box29512_14_gram153_run0Rows.map Grid.ofRows
private theorem box29512_14_gram153_run0_eq : (box29512_14_gram152_left.bind (run row29512Orientation.signs 20 0x76b996b797b67684864297819681648161a5a684a184618491836472874286426481428083408140)) = box29512_14_gram153_run0 := by decide +kernel

private theorem box29512_14_gram153_run : box29512_14_gram152_left.bind (run row29512Orientation.signs 20 0x76b996b797b67684864297819681648161a5a684a184618491836472874286426481428083408140) = box29512_14_gram153_run0 :=
  box29512_14_gram153_run0_eq

def box29512_14_gram153 : Tree 12 := .close 20 0x76b996b797b67684864297819681648161a5a684a184618491836472874286426481428083408140
private theorem box29512_14_gram153_checked : box29512_14_gram153.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram152_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram153_run (by decide +kernel)

private def box29512_14_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram152_right.bind (run row29512Orientation.signs 28 0xa165a684618464728642648176b996b797b661a57684978196816481a65161a5a18471846184918364728742864264814280874083408140))).map Grid.toRows)
private def box29512_14_gram154_run0 : Option (Grid 12) := box29512_14_gram154_run0Rows.map Grid.ofRows
private theorem box29512_14_gram154_run0_eq : (box29512_14_gram152_right.bind (run row29512Orientation.signs 28 0xa165a684618464728642648176b996b797b661a57684978196816481a65161a5a18471846184918364728742864264814280874083408140)) = box29512_14_gram154_run0 := by decide +kernel

private theorem box29512_14_gram154_run : box29512_14_gram152_right.bind (run row29512Orientation.signs 28 0xa165a684618464728642648176b996b797b661a57684978196816481a65161a5a18471846184918364728742864264814280874083408140) = box29512_14_gram154_run0 :=
  box29512_14_gram154_run0_eq

def box29512_14_gram154 : Tree 12 := .close 28 0xa165a684618464728642648176b996b797b661a57684978196816481a65161a5a18471846184918364728742864264814280874083408140
private theorem box29512_14_gram154_checked : box29512_14_gram154.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram152_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram154_run (by decide +kernel)

def box29512_14_gram152 : Tree 12 := .split 10 0xa65161a5a651a184618464727681428087408140 0 8 (192772055844521) box29512_14_gram153 box29512_14_gram154
private theorem box29512_14_gram152_checked : box29512_14_gram152.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram151_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram152_run box29512_14_gram152_left_eq box29512_14_gram152_right_eq box29512_14_gram153_checked box29512_14_gram154_checked

private def box29512_14_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram151_right.bind (run row29512Orientation.signs 14 0xa65161a561846481a65161a5a684a184618464727681428087408140))).map Grid.toRows)
private def box29512_14_gram155_run0 : Option (Grid 12) := box29512_14_gram155_run0Rows.map Grid.ofRows
private theorem box29512_14_gram155_run0_eq : (box29512_14_gram151_right.bind (run row29512Orientation.signs 14 0xa65161a561846481a65161a5a684a184618464727681428087408140)) = box29512_14_gram155_run0 := by decide +kernel

private theorem box29512_14_gram155_run : box29512_14_gram151_right.bind (run row29512Orientation.signs 14 0xa65161a561846481a65161a5a684a184618464727681428087408140) = box29512_14_gram155_run0 :=
  box29512_14_gram155_run0_eq

private def box29512_14_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram155_run0 0 0 0 8 (192772055844521) false).map Grid.toRows)
private def box29512_14_gram155_left : Option (Grid 12) := box29512_14_gram155_leftRows.map Grid.ofRows
private theorem box29512_14_gram155_left_eq : splitChild? row29512Orientation.signs box29512_14_gram155_run0 0 0 0 8 (192772055844521) false = box29512_14_gram155_left := by decide +kernel

private def box29512_14_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram155_run0 0 0 0 8 (192772055844521) true).map Grid.toRows)
private def box29512_14_gram155_right : Option (Grid 12) := box29512_14_gram155_rightRows.map Grid.ofRows
private theorem box29512_14_gram155_right_eq : splitChild? row29512Orientation.signs box29512_14_gram155_run0 0 0 0 8 (192772055844521) true = box29512_14_gram155_right := by decide +kernel

private def box29512_14_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram155_left.bind (run row29512Orientation.signs 15 0x76b996b797b6768497819681718491836472874286426481428083408140))).map Grid.toRows)
private def box29512_14_gram156_run0 : Option (Grid 12) := box29512_14_gram156_run0Rows.map Grid.ofRows
private theorem box29512_14_gram156_run0_eq : (box29512_14_gram155_left.bind (run row29512Orientation.signs 15 0x76b996b797b6768497819681718491836472874286426481428083408140)) = box29512_14_gram156_run0 := by decide +kernel

private theorem box29512_14_gram156_run : box29512_14_gram155_left.bind (run row29512Orientation.signs 15 0x76b996b797b6768497819681718491836472874286426481428083408140) = box29512_14_gram156_run0 :=
  box29512_14_gram156_run0_eq

def box29512_14_gram156 : Tree 12 := .close 15 0x76b996b797b6768497819681718491836472874286426481428083408140
private theorem box29512_14_gram156_checked : box29512_14_gram156.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram155_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram156_run (by decide +kernel)

private def box29512_14_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram155_right.bind (run row29512Orientation.signs 21 0x76b996b797b67684864297819681648161a5a18471846184918364728742864264814280874083408140))).map Grid.toRows)
private def box29512_14_gram157_run0 : Option (Grid 12) := box29512_14_gram157_run0Rows.map Grid.ofRows
private theorem box29512_14_gram157_run0_eq : (box29512_14_gram155_right.bind (run row29512Orientation.signs 21 0x76b996b797b67684864297819681648161a5a18471846184918364728742864264814280874083408140)) = box29512_14_gram157_run0 := by decide +kernel

private theorem box29512_14_gram157_run : box29512_14_gram155_right.bind (run row29512Orientation.signs 21 0x76b996b797b67684864297819681648161a5a18471846184918364728742864264814280874083408140) = box29512_14_gram157_run0 :=
  box29512_14_gram157_run0_eq

def box29512_14_gram157 : Tree 12 := .close 21 0x76b996b797b67684864297819681648161a5a18471846184918364728742864264814280874083408140
private theorem box29512_14_gram157_checked : box29512_14_gram157.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram155_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram157_run (by decide +kernel)

def box29512_14_gram155 : Tree 12 := .split 14 0xa65161a561846481a65161a5a684a184618464727681428087408140 0 8 (192772055844521) box29512_14_gram156 box29512_14_gram157
private theorem box29512_14_gram155_checked : box29512_14_gram155.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram151_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram155_run box29512_14_gram155_left_eq box29512_14_gram155_right_eq box29512_14_gram156_checked box29512_14_gram157_checked

def box29512_14_gram151 : Tree 12 := .split 8 0x61a5a184a174a7848742428081408130 4 8 (-90842788956266) box29512_14_gram152 box29512_14_gram155
private theorem box29512_14_gram151_checked : box29512_14_gram151.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram150_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram151_run box29512_14_gram151_left_eq box29512_14_gram151_right_eq box29512_14_gram152_checked box29512_14_gram155_checked

private def box29512_14_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram150_right.bind (run row29512Orientation.signs 17 0x6432638161a5a685a184a174a074a784874063206472874242803280834081408130))).map Grid.toRows)
private def box29512_14_gram158_run0 : Option (Grid 12) := box29512_14_gram158_run0Rows.map Grid.ofRows
private theorem box29512_14_gram158_run0_eq : (box29512_14_gram150_right.bind (run row29512Orientation.signs 17 0x6432638161a5a685a184a174a074a784874063206472874242803280834081408130)) = box29512_14_gram158_run0 := by decide +kernel

private theorem box29512_14_gram158_run : box29512_14_gram150_right.bind (run row29512Orientation.signs 17 0x6432638161a5a685a184a174a074a784874063206472874242803280834081408130) = box29512_14_gram158_run0 :=
  box29512_14_gram158_run0_eq

private def box29512_14_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram158_run0 0 0 4 8 (-90842788956266) false).map Grid.toRows)
private def box29512_14_gram158_left : Option (Grid 12) := box29512_14_gram158_leftRows.map Grid.ofRows
private theorem box29512_14_gram158_left_eq : splitChild? row29512Orientation.signs box29512_14_gram158_run0 0 0 4 8 (-90842788956266) false = box29512_14_gram158_left := by decide +kernel

private def box29512_14_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram158_run0 0 0 4 8 (-90842788956266) true).map Grid.toRows)
private def box29512_14_gram158_right : Option (Grid 12) := box29512_14_gram158_rightRows.map Grid.ofRows
private theorem box29512_14_gram158_right_eq : splitChild? row29512Orientation.signs box29512_14_gram158_run0 0 0 4 8 (-90842788956266) true = box29512_14_gram158_right := by decide +kernel

private def box29512_14_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram158_left.bind (run row29512Orientation.signs 6 0x648761a5a184768187408140))).map Grid.toRows)
private def box29512_14_gram159_run0 : Option (Grid 12) := box29512_14_gram159_run0Rows.map Grid.ofRows
private theorem box29512_14_gram159_run0_eq : (box29512_14_gram158_left.bind (run row29512Orientation.signs 6 0x648761a5a184768187408140)) = box29512_14_gram159_run0 := by decide +kernel

private theorem box29512_14_gram159_run : box29512_14_gram158_left.bind (run row29512Orientation.signs 6 0x648761a5a184768187408140) = box29512_14_gram159_run0 :=
  box29512_14_gram159_run0_eq

private def box29512_14_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram159_run0 0 0 0 8 (203810299776511) false).map Grid.toRows)
private def box29512_14_gram159_left : Option (Grid 12) := box29512_14_gram159_leftRows.map Grid.ofRows
private theorem box29512_14_gram159_left_eq : splitChild? row29512Orientation.signs box29512_14_gram159_run0 0 0 0 8 (203810299776511) false = box29512_14_gram159_left := by decide +kernel

private def box29512_14_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram159_run0 0 0 0 8 (203810299776511) true).map Grid.toRows)
private def box29512_14_gram159_right : Option (Grid 12) := box29512_14_gram159_rightRows.map Grid.ofRows
private theorem box29512_14_gram159_right_eq : splitChild? row29512Orientation.signs box29512_14_gram159_run0 0 0 0 8 (203810299776511) true = box29512_14_gram159_right := by decide +kernel

private def box29512_14_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram159_left.bind (run row29512Orientation.signs 32 0x817661a5a165a6847684718461846472864287916481a65176b996b797b676846184647276b996b797b6768464729681648176b996b797b696b797b6768486429681648196b797b661a57684864296816481a65196b761a576846184864297816481a65161a5a684a1847184618491836472874286426481428083408140))).map Grid.toRows)
private def box29512_14_gram160_run0 : Option (Grid 12) := box29512_14_gram160_run0Rows.map Grid.ofRows
private theorem box29512_14_gram160_run0_eq : (box29512_14_gram159_left.bind (run row29512Orientation.signs 32 0x817661a5a165a6847684718461846472864287916481a65176b996b797b676846184647276b996b797b6768464729681648176b996b797b696b797b6768486429681648196b797b661a57684864296816481a65196b761a576846184864297816481a65161a5a684a1847184618491836472874286426481428083408140)) = box29512_14_gram160_run0 := by decide +kernel

private def box29512_14_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram160_run0.bind (run row29512Orientation.signs 31 0x817661a5a165a6847684718461846472864287916481a65176b996b797b676846184647276b996b797b6768464729681648176b996b797b696b797b67684))).map Grid.toRows)
private def box29512_14_gram160_run32 : Option (Grid 12) := box29512_14_gram160_run32Rows.map Grid.ofRows
private theorem box29512_14_gram160_run32_eq : (box29512_14_gram160_run0.bind (run row29512Orientation.signs 31 0x817661a5a165a6847684718461846472864287916481a65176b996b797b676846184647276b996b797b6768464729681648176b996b797b696b797b67684)) = box29512_14_gram160_run32 := by decide +kernel

private theorem box29512_14_gram160_run : box29512_14_gram159_left.bind (run row29512Orientation.signs 63 0x817661a5a165a6847684718461846472864287916481a65176b996b797b676846184647276b996b797b6768464729681648176b996b797b696b797b6768486429681648196b797b661a57684864296816481a65196b761a576846184864297816481a65161a5a684a1847184618491836472874286426481428083408140) = box29512_14_gram160_run32 :=
  run_from_eq row29512Orientation.signs 32 31 0x817661a5a165a6847684718461846472864287916481a65176b996b797b676846184647276b996b797b6768464729681648176b996b797b696b797b6768486429681648196b797b661a57684864296816481a65196b761a576846184864297816481a65161a5a684a1847184618491836472874286426481428083408140 box29512_14_gram160_run0_eq (box29512_14_gram160_run32_eq)

def box29512_14_gram160 : Tree 12 := .close 63 0x817661a5a165a6847684718461846472864287916481a65176b996b797b676846184647276b996b797b6768464729681648176b996b797b696b797b6768486429681648196b797b661a57684864296816481a65196b761a576846184864297816481a65161a5a684a1847184618491836472874286426481428083408140
private theorem box29512_14_gram160_checked : box29512_14_gram160.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram159_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram160_run (by decide +kernel)

private def box29512_14_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram159_right.bind (run row29512Orientation.signs 15 0x8642a651714061a5a1846184918370826472874264814280874083408140))).map Grid.toRows)
private def box29512_14_gram161_run0 : Option (Grid 12) := box29512_14_gram161_run0Rows.map Grid.ofRows
private theorem box29512_14_gram161_run0_eq : (box29512_14_gram159_right.bind (run row29512Orientation.signs 15 0x8642a651714061a5a1846184918370826472874264814280874083408140)) = box29512_14_gram161_run0 := by decide +kernel

private theorem box29512_14_gram161_run : box29512_14_gram159_right.bind (run row29512Orientation.signs 15 0x8642a651714061a5a1846184918370826472874264814280874083408140) = box29512_14_gram161_run0 :=
  box29512_14_gram161_run0_eq

private def box29512_14_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram161_run0 0 0 4 8 (-93663899260700) false).map Grid.toRows)
private def box29512_14_gram161_left : Option (Grid 12) := box29512_14_gram161_leftRows.map Grid.ofRows
private theorem box29512_14_gram161_left_eq : splitChild? row29512Orientation.signs box29512_14_gram161_run0 0 0 4 8 (-93663899260700) false = box29512_14_gram161_left := by decide +kernel

private def box29512_14_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram161_run0 0 0 4 8 (-93663899260700) true).map Grid.toRows)
private def box29512_14_gram161_right : Option (Grid 12) := box29512_14_gram161_rightRows.map Grid.ofRows
private theorem box29512_14_gram161_right_eq : splitChild? row29512Orientation.signs box29512_14_gram161_run0 0 0 4 8 (-93663899260700) true = box29512_14_gram161_right := by decide +kernel

private def box29512_14_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram161_left.bind (run row29512Orientation.signs 32 0x60416031647076b9639896b797b661a5a165a684768461846084864296816481a65196b7648797b661a57684a6728642978196816481a651a74096b7648761a57684a284a18471846184a08491837082647287428642978164814280874083408140))).map Grid.toRows)
private def box29512_14_gram162_run0 : Option (Grid 12) := box29512_14_gram162_run0Rows.map Grid.ofRows
private theorem box29512_14_gram162_run0_eq : (box29512_14_gram161_left.bind (run row29512Orientation.signs 32 0x60416031647076b9639896b797b661a5a165a684768461846084864296816481a65196b7648797b661a57684a6728642978196816481a651a74096b7648761a57684a284a18471846184a08491837082647287428642978164814280874083408140)) = box29512_14_gram162_run0 := by decide +kernel

private def box29512_14_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram162_run0.bind (run row29512Orientation.signs 17 0x60416031647076b9639896b797b661a5a165a684768461846084864296816481a651))).map Grid.toRows)
private def box29512_14_gram162_run32 : Option (Grid 12) := box29512_14_gram162_run32Rows.map Grid.ofRows
private theorem box29512_14_gram162_run32_eq : (box29512_14_gram162_run0.bind (run row29512Orientation.signs 17 0x60416031647076b9639896b797b661a5a165a684768461846084864296816481a651)) = box29512_14_gram162_run32 := by decide +kernel

private theorem box29512_14_gram162_run : box29512_14_gram161_left.bind (run row29512Orientation.signs 49 0x60416031647076b9639896b797b661a5a165a684768461846084864296816481a65196b7648797b661a57684a6728642978196816481a651a74096b7648761a57684a284a18471846184a08491837082647287428642978164814280874083408140) = box29512_14_gram162_run32 :=
  run_from_eq row29512Orientation.signs 32 17 0x60416031647076b9639896b797b661a5a165a684768461846084864296816481a65196b7648797b661a57684a6728642978196816481a651a74096b7648761a57684a284a18471846184a08491837082647287428642978164814280874083408140 box29512_14_gram162_run0_eq (box29512_14_gram162_run32_eq)

def box29512_14_gram162 : Tree 12 := .close 49 0x60416031647076b9639896b797b661a5a165a684768461846084864296816481a65196b7648797b661a57684a6728642978196816481a651a74096b7648761a57684a284a18471846184a08491837082647287428642978164814280874083408140
private theorem box29512_14_gram162_checked : box29512_14_gram162.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram161_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram162_run (by decide +kernel)

private def box29512_14_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram161_right.bind (run row29512Orientation.signs 32 0x976176b996b797b661a5a684647286429681648176b996b797b676846184864297819681648196b7648761a57684a184718461849183647287428642978164814280874083408140))).map Grid.toRows)
private def box29512_14_gram163_run0 : Option (Grid 12) := box29512_14_gram163_run0Rows.map Grid.ofRows
private theorem box29512_14_gram163_run0_eq : (box29512_14_gram161_right.bind (run row29512Orientation.signs 32 0x976176b996b797b661a5a684647286429681648176b996b797b676846184864297819681648196b7648761a57684a184718461849183647287428642978164814280874083408140)) = box29512_14_gram163_run0 := by decide +kernel

private def box29512_14_gram163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram163_run0.bind (run row29512Orientation.signs 4 0x976176b996b797b6))).map Grid.toRows)
private def box29512_14_gram163_run32 : Option (Grid 12) := box29512_14_gram163_run32Rows.map Grid.ofRows
private theorem box29512_14_gram163_run32_eq : (box29512_14_gram163_run0.bind (run row29512Orientation.signs 4 0x976176b996b797b6)) = box29512_14_gram163_run32 := by decide +kernel

private theorem box29512_14_gram163_run : box29512_14_gram161_right.bind (run row29512Orientation.signs 36 0x976176b996b797b661a5a684647286429681648176b996b797b676846184864297819681648196b7648761a57684a184718461849183647287428642978164814280874083408140) = box29512_14_gram163_run32 :=
  run_from_eq row29512Orientation.signs 32 4 0x976176b996b797b661a5a684647286429681648176b996b797b676846184864297819681648196b7648761a57684a184718461849183647287428642978164814280874083408140 box29512_14_gram163_run0_eq (box29512_14_gram163_run32_eq)

def box29512_14_gram163 : Tree 12 := .close 36 0x976176b996b797b661a5a684647286429681648176b996b797b676846184864297819681648196b7648761a57684a184718461849183647287428642978164814280874083408140
private theorem box29512_14_gram163_checked : box29512_14_gram163.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram161_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram163_run (by decide +kernel)

def box29512_14_gram161 : Tree 12 := .split 15 0x8642a651714061a5a1846184918370826472874264814280874083408140 4 8 (-93663899260700) box29512_14_gram162 box29512_14_gram163
private theorem box29512_14_gram161_checked : box29512_14_gram161.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram159_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram161_run box29512_14_gram161_left_eq box29512_14_gram161_right_eq box29512_14_gram162_checked box29512_14_gram163_checked

def box29512_14_gram159 : Tree 12 := .split 6 0x648761a5a184768187408140 0 8 (203810299776511) box29512_14_gram160 box29512_14_gram161
private theorem box29512_14_gram159_checked : box29512_14_gram159.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram158_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram159_run box29512_14_gram159_left_eq box29512_14_gram159_right_eq box29512_14_gram160_checked box29512_14_gram161_checked

private def box29512_14_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram158_right.bind (run row29512Orientation.signs 6 0x648761a5a184768187408140))).map Grid.toRows)
private def box29512_14_gram164_run0 : Option (Grid 12) := box29512_14_gram164_run0Rows.map Grid.ofRows
private theorem box29512_14_gram164_run0_eq : (box29512_14_gram158_right.bind (run row29512Orientation.signs 6 0x648761a5a184768187408140)) = box29512_14_gram164_run0 := by decide +kernel

private theorem box29512_14_gram164_run : box29512_14_gram158_right.bind (run row29512Orientation.signs 6 0x648761a5a184768187408140) = box29512_14_gram164_run0 :=
  box29512_14_gram164_run0_eq

private def box29512_14_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram164_run0 0 0 0 8 (203810299776511) false).map Grid.toRows)
private def box29512_14_gram164_left : Option (Grid 12) := box29512_14_gram164_leftRows.map Grid.ofRows
private theorem box29512_14_gram164_left_eq : splitChild? row29512Orientation.signs box29512_14_gram164_run0 0 0 0 8 (203810299776511) false = box29512_14_gram164_left := by decide +kernel

private def box29512_14_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram164_run0 0 0 0 8 (203810299776511) true).map Grid.toRows)
private def box29512_14_gram164_right : Option (Grid 12) := box29512_14_gram164_rightRows.map Grid.ofRows
private theorem box29512_14_gram164_right_eq : splitChild? row29512Orientation.signs box29512_14_gram164_run0 0 0 0 8 (203810299776511) true = box29512_14_gram164_right := by decide +kernel

private def box29512_14_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram164_left.bind (run row29512Orientation.signs 32 0x86748764647264818671876176b996b797b6768486429681648196b797b661a5768461848642978196816481a65161a5a684a1847184618491836472874286426481428083408140))).map Grid.toRows)
private def box29512_14_gram165_run0 : Option (Grid 12) := box29512_14_gram165_run0Rows.map Grid.ofRows
private theorem box29512_14_gram165_run0_eq : (box29512_14_gram164_left.bind (run row29512Orientation.signs 32 0x86748764647264818671876176b996b797b6768486429681648196b797b661a5768461848642978196816481a65161a5a684a1847184618491836472874286426481428083408140)) = box29512_14_gram165_run0 := by decide +kernel

private def box29512_14_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram165_run0.bind (run row29512Orientation.signs 4 0x8674876464726481))).map Grid.toRows)
private def box29512_14_gram165_run32 : Option (Grid 12) := box29512_14_gram165_run32Rows.map Grid.ofRows
private theorem box29512_14_gram165_run32_eq : (box29512_14_gram165_run0.bind (run row29512Orientation.signs 4 0x8674876464726481)) = box29512_14_gram165_run32 := by decide +kernel

private theorem box29512_14_gram165_run : box29512_14_gram164_left.bind (run row29512Orientation.signs 36 0x86748764647264818671876176b996b797b6768486429681648196b797b661a5768461848642978196816481a65161a5a684a1847184618491836472874286426481428083408140) = box29512_14_gram165_run32 :=
  run_from_eq row29512Orientation.signs 32 4 0x86748764647264818671876176b996b797b6768486429681648196b797b661a5768461848642978196816481a65161a5a684a1847184618491836472874286426481428083408140 box29512_14_gram165_run0_eq (box29512_14_gram165_run32_eq)

def box29512_14_gram165 : Tree 12 := .close 36 0x86748764647264818671876176b996b797b6768486429681648196b797b661a5768461848642978196816481a65161a5a684a1847184618491836472874286426481428083408140
private theorem box29512_14_gram165_checked : box29512_14_gram165.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram164_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram165_run (by decide +kernel)

private def box29512_14_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram164_right.bind (run row29512Orientation.signs 15 0x86426481a65161a5a1847184618491836472874264814280874083408140))).map Grid.toRows)
private def box29512_14_gram166_run0 : Option (Grid 12) := box29512_14_gram166_run0Rows.map Grid.ofRows
private theorem box29512_14_gram166_run0_eq : (box29512_14_gram164_right.bind (run row29512Orientation.signs 15 0x86426481a65161a5a1847184618491836472874264814280874083408140)) = box29512_14_gram166_run0 := by decide +kernel

private theorem box29512_14_gram166_run : box29512_14_gram164_right.bind (run row29512Orientation.signs 15 0x86426481a65161a5a1847184618491836472874264814280874083408140) = box29512_14_gram166_run0 :=
  box29512_14_gram166_run0_eq

private def box29512_14_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram166_run0 0 0 4 8 (-88021678651832) false).map Grid.toRows)
private def box29512_14_gram166_left : Option (Grid 12) := box29512_14_gram166_leftRows.map Grid.ofRows
private theorem box29512_14_gram166_left_eq : splitChild? row29512Orientation.signs box29512_14_gram166_run0 0 0 4 8 (-88021678651832) false = box29512_14_gram166_left := by decide +kernel

private def box29512_14_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram166_run0 0 0 4 8 (-88021678651832) true).map Grid.toRows)
private def box29512_14_gram166_right : Option (Grid 12) := box29512_14_gram166_rightRows.map Grid.ofRows
private theorem box29512_14_gram166_right_eq : splitChild? row29512Orientation.signs box29512_14_gram166_run0 0 0 4 8 (-88021678651832) true = box29512_14_gram166_right := by decide +kernel

private def box29512_14_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram166_left.bind (run row29512Orientation.signs 32 0x7064605450a35463604363926472706296816481638186715341504176b996b797b661a576846084864254a1978196816481a651a34096b7648761a57684a18471846184a084928391836472874286429781648142803280874083408140))).map Grid.toRows)
private def box29512_14_gram167_run0 : Option (Grid 12) := box29512_14_gram167_run0Rows.map Grid.ofRows
private theorem box29512_14_gram167_run0_eq : (box29512_14_gram166_left.bind (run row29512Orientation.signs 32 0x7064605450a35463604363926472706296816481638186715341504176b996b797b661a576846084864254a1978196816481a651a34096b7648761a57684a18471846184a084928391836472874286429781648142803280874083408140)) = box29512_14_gram167_run0 := by decide +kernel

private def box29512_14_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram167_run0.bind (run row29512Orientation.signs 15 0x7064605450a35463604363926472706296816481638186715341504176b9))).map Grid.toRows)
private def box29512_14_gram167_run32 : Option (Grid 12) := box29512_14_gram167_run32Rows.map Grid.ofRows
private theorem box29512_14_gram167_run32_eq : (box29512_14_gram167_run0.bind (run row29512Orientation.signs 15 0x7064605450a35463604363926472706296816481638186715341504176b9)) = box29512_14_gram167_run32 := by decide +kernel

private theorem box29512_14_gram167_run : box29512_14_gram166_left.bind (run row29512Orientation.signs 47 0x7064605450a35463604363926472706296816481638186715341504176b996b797b661a576846084864254a1978196816481a651a34096b7648761a57684a18471846184a084928391836472874286429781648142803280874083408140) = box29512_14_gram167_run32 :=
  run_from_eq row29512Orientation.signs 32 15 0x7064605450a35463604363926472706296816481638186715341504176b996b797b661a576846084864254a1978196816481a651a34096b7648761a57684a18471846184a084928391836472874286429781648142803280874083408140 box29512_14_gram167_run0_eq (box29512_14_gram167_run32_eq)

def box29512_14_gram167 : Tree 12 := .close 47 0x7064605450a35463604363926472706296816481638186715341504176b996b797b661a576846084864254a1978196816481a651a34096b7648761a57684a18471846184a084928391836472874286429781648142803280874083408140
private theorem box29512_14_gram167_checked : box29512_14_gram167.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram166_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram167_run (by decide +kernel)

private def box29512_14_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram166_right.bind (run row29512Orientation.signs 23 0x76b996b797b67684864297819681648196b7648761a57684a1847184618491838742864297816481428083408140))).map Grid.toRows)
private def box29512_14_gram168_run0 : Option (Grid 12) := box29512_14_gram168_run0Rows.map Grid.ofRows
private theorem box29512_14_gram168_run0_eq : (box29512_14_gram166_right.bind (run row29512Orientation.signs 23 0x76b996b797b67684864297819681648196b7648761a57684a1847184618491838742864297816481428083408140)) = box29512_14_gram168_run0 := by decide +kernel

private theorem box29512_14_gram168_run : box29512_14_gram166_right.bind (run row29512Orientation.signs 23 0x76b996b797b67684864297819681648196b7648761a57684a1847184618491838742864297816481428083408140) = box29512_14_gram168_run0 :=
  box29512_14_gram168_run0_eq

def box29512_14_gram168 : Tree 12 := .close 23 0x76b996b797b67684864297819681648196b7648761a57684a1847184618491838742864297816481428083408140
private theorem box29512_14_gram168_checked : box29512_14_gram168.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram166_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram168_run (by decide +kernel)

def box29512_14_gram166 : Tree 12 := .split 15 0x86426481a65161a5a1847184618491836472874264814280874083408140 4 8 (-88021678651832) box29512_14_gram167 box29512_14_gram168
private theorem box29512_14_gram166_checked : box29512_14_gram166.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram164_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram166_run box29512_14_gram166_left_eq box29512_14_gram166_right_eq box29512_14_gram167_checked box29512_14_gram168_checked

def box29512_14_gram164 : Tree 12 := .split 6 0x648761a5a184768187408140 0 8 (203810299776511) box29512_14_gram165 box29512_14_gram166
private theorem box29512_14_gram164_checked : box29512_14_gram164.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram158_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram164_run box29512_14_gram164_left_eq box29512_14_gram164_right_eq box29512_14_gram165_checked box29512_14_gram166_checked

def box29512_14_gram158 : Tree 12 := .split 17 0x6432638161a5a685a184a174a074a784874063206472874242803280834081408130 4 8 (-90842788956266) box29512_14_gram159 box29512_14_gram164
private theorem box29512_14_gram158_checked : box29512_14_gram158.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram150_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram158_run box29512_14_gram158_left_eq box29512_14_gram158_right_eq box29512_14_gram159_checked box29512_14_gram164_checked

def box29512_14_gram150 : Tree 12 := .split 0 0x0 0 8 (198291177810516) box29512_14_gram151 box29512_14_gram158
theorem box29512_14_gram150_checked : box29512_14_gram150.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram149_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram150_run box29512_14_gram150_left_eq box29512_14_gram150_right_eq box29512_14_gram151_checked box29512_14_gram158_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
