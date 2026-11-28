module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_21_gram651_run : box27686_21_gram650_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram650_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram650_left

private def box27686_21_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram650_left 0 0 3 7 (65466274463128) false).map Grid.toRows)
private def box27686_21_gram651_left : Option (Grid 12) := box27686_21_gram651_leftRows.map Grid.ofRows
private theorem box27686_21_gram651_left_eq : splitChild? row27686Orientation.signs box27686_21_gram650_left 0 0 3 7 (65466274463128) false = box27686_21_gram651_left := by decide +kernel

private def box27686_21_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram650_left 0 0 3 7 (65466274463128) true).map Grid.toRows)
private def box27686_21_gram651_right : Option (Grid 12) := box27686_21_gram651_rightRows.map Grid.ofRows
private theorem box27686_21_gram651_right_eq : splitChild? row27686Orientation.signs box27686_21_gram650_left 0 0 3 7 (65466274463128) true = box27686_21_gram651_right := by decide +kernel

private theorem box27686_21_gram652_run : box27686_21_gram651_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram651_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram651_left

private def box27686_21_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram651_left 0 0 1 10 (70675871172963) false).map Grid.toRows)
private def box27686_21_gram652_left : Option (Grid 12) := box27686_21_gram652_leftRows.map Grid.ofRows
private theorem box27686_21_gram652_left_eq : splitChild? row27686Orientation.signs box27686_21_gram651_left 0 0 1 10 (70675871172963) false = box27686_21_gram652_left := by decide +kernel

private def box27686_21_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram651_left 0 0 1 10 (70675871172963) true).map Grid.toRows)
private def box27686_21_gram652_right : Option (Grid 12) := box27686_21_gram652_rightRows.map Grid.ofRows
private theorem box27686_21_gram652_right_eq : splitChild? row27686Orientation.signs box27686_21_gram651_left 0 0 1 10 (70675871172963) true = box27686_21_gram652_right := by decide +kernel

private theorem box27686_21_gram653_run : box27686_21_gram652_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram652_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram652_left

private def box27686_21_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram652_left 0 0 1 7 (-151005128332512) false).map Grid.toRows)
private def box27686_21_gram653_left : Option (Grid 12) := box27686_21_gram653_leftRows.map Grid.ofRows
private theorem box27686_21_gram653_left_eq : splitChild? row27686Orientation.signs box27686_21_gram652_left 0 0 1 7 (-151005128332512) false = box27686_21_gram653_left := by decide +kernel

private def box27686_21_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram652_left 0 0 1 7 (-151005128332512) true).map Grid.toRows)
private def box27686_21_gram653_right : Option (Grid 12) := box27686_21_gram653_rightRows.map Grid.ofRows
private theorem box27686_21_gram653_right_eq : splitChild? row27686Orientation.signs box27686_21_gram652_left 0 0 1 7 (-151005128332512) true = box27686_21_gram653_right := by decide +kernel

private def box27686_21_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram653_left.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_21_gram654_run0 : Option (Grid 12) := box27686_21_gram654_run0Rows.map Grid.ofRows
private theorem box27686_21_gram654_run0_eq : (box27686_21_gram653_left.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_21_gram654_run0 := by decide +kernel

private theorem box27686_21_gram654_run : box27686_21_gram653_left.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_21_gram654_run0 :=
  box27686_21_gram654_run0_eq

def box27686_21_gram654 : Tree 12 := .close 3 0x321021733271
private theorem box27686_21_gram654_checked : box27686_21_gram654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram653_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram654_run (by decide +kernel)

private def box27686_21_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram653_right.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_21_gram655_run0 : Option (Grid 12) := box27686_21_gram655_run0Rows.map Grid.ofRows
private theorem box27686_21_gram655_run0_eq : (box27686_21_gram653_right.bind (run row27686Orientation.signs 1 0x9741)) = box27686_21_gram655_run0 := by decide +kernel

private theorem box27686_21_gram655_run : box27686_21_gram653_right.bind (run row27686Orientation.signs 1 0x9741) = box27686_21_gram655_run0 :=
  box27686_21_gram655_run0_eq

private def box27686_21_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram655_run0 0 0 3 7 (41735373854520) false).map Grid.toRows)
private def box27686_21_gram655_left : Option (Grid 12) := box27686_21_gram655_leftRows.map Grid.ofRows
private theorem box27686_21_gram655_left_eq : splitChild? row27686Orientation.signs box27686_21_gram655_run0 0 0 3 7 (41735373854520) false = box27686_21_gram655_left := by decide +kernel

private def box27686_21_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram655_run0 0 0 3 7 (41735373854520) true).map Grid.toRows)
private def box27686_21_gram655_right : Option (Grid 12) := box27686_21_gram655_rightRows.map Grid.ofRows
private theorem box27686_21_gram655_right_eq : splitChild? row27686Orientation.signs box27686_21_gram655_run0 0 0 3 7 (41735373854520) true = box27686_21_gram655_right := by decide +kernel

private def box27686_21_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram655_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_21_gram656_run0 : Option (Grid 12) := box27686_21_gram656_run0Rows.map Grid.ofRows
private theorem box27686_21_gram656_run0_eq : (box27686_21_gram655_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_21_gram656_run0 := by decide +kernel

private theorem box27686_21_gram656_run : box27686_21_gram655_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_21_gram656_run0 :=
  box27686_21_gram656_run0_eq

private def box27686_21_gram656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram656_run0 0 0 1 10 (47813236682661) false).map Grid.toRows)
private def box27686_21_gram656_left : Option (Grid 12) := box27686_21_gram656_leftRows.map Grid.ofRows
private theorem box27686_21_gram656_left_eq : splitChild? row27686Orientation.signs box27686_21_gram656_run0 0 0 1 10 (47813236682661) false = box27686_21_gram656_left := by decide +kernel

private def box27686_21_gram656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram656_run0 0 0 1 10 (47813236682661) true).map Grid.toRows)
private def box27686_21_gram656_right : Option (Grid 12) := box27686_21_gram656_rightRows.map Grid.ofRows
private theorem box27686_21_gram656_right_eq : splitChild? row27686Orientation.signs box27686_21_gram656_run0 0 0 1 10 (47813236682661) true = box27686_21_gram656_right := by decide +kernel

private def box27686_21_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram656_left.bind (run row27686Orientation.signs 19 0x63707563765360726370765360726370637576536072632076536072765275a154a152a1a271))).map Grid.toRows)
private def box27686_21_gram657_run0 : Option (Grid 12) := box27686_21_gram657_run0Rows.map Grid.ofRows
private theorem box27686_21_gram657_run0_eq : (box27686_21_gram656_left.bind (run row27686Orientation.signs 19 0x63707563765360726370765360726370637576536072632076536072765275a154a152a1a271)) = box27686_21_gram657_run0 := by decide +kernel

private theorem box27686_21_gram657_run : box27686_21_gram656_left.bind (run row27686Orientation.signs 19 0x63707563765360726370765360726370637576536072632076536072765275a154a152a1a271) = box27686_21_gram657_run0 :=
  box27686_21_gram657_run0_eq

private def box27686_21_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram657_run0 0 0 1 7 (-133703134243040) false).map Grid.toRows)
private def box27686_21_gram657_left : Option (Grid 12) := box27686_21_gram657_leftRows.map Grid.ofRows
private theorem box27686_21_gram657_left_eq : splitChild? row27686Orientation.signs box27686_21_gram657_run0 0 0 1 7 (-133703134243040) false = box27686_21_gram657_left := by decide +kernel

private def box27686_21_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram657_run0 0 0 1 7 (-133703134243040) true).map Grid.toRows)
private def box27686_21_gram657_right : Option (Grid 12) := box27686_21_gram657_rightRows.map Grid.ofRows
private theorem box27686_21_gram657_right_eq : splitChild? row27686Orientation.signs box27686_21_gram657_run0 0 0 1 7 (-133703134243040) true = box27686_21_gram657_right := by decide +kernel

private def box27686_21_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram657_left.bind (run row27686Orientation.signs 32 0xa175a194a98398637563765386a1a651a34153219670637097402130321021a74376527664a561a5a67564756375a275527391736173756376536372607275a1a4715471437132717031))).map Grid.toRows)
private def box27686_21_gram658_run0 : Option (Grid 12) := box27686_21_gram658_run0Rows.map Grid.ofRows
private theorem box27686_21_gram658_run0_eq : (box27686_21_gram657_left.bind (run row27686Orientation.signs 32 0xa175a194a98398637563765386a1a651a34153219670637097402130321021a74376527664a561a5a67564756375a275527391736173756376536372607275a1a4715471437132717031)) = box27686_21_gram658_run0 := by decide +kernel

private def box27686_21_gram658_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram658_run0.bind (run row27686Orientation.signs 5 0xa175a194a98398637563))).map Grid.toRows)
private def box27686_21_gram658_run32 : Option (Grid 12) := box27686_21_gram658_run32Rows.map Grid.ofRows
private theorem box27686_21_gram658_run32_eq : (box27686_21_gram658_run0.bind (run row27686Orientation.signs 5 0xa175a194a98398637563)) = box27686_21_gram658_run32 := by decide +kernel

private theorem box27686_21_gram658_run : box27686_21_gram657_left.bind (run row27686Orientation.signs 37 0xa175a194a98398637563765386a1a651a34153219670637097402130321021a74376527664a561a5a67564756375a275527391736173756376536372607275a1a4715471437132717031) = box27686_21_gram658_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xa175a194a98398637563765386a1a651a34153219670637097402130321021a74376527664a561a5a67564756375a275527391736173756376536372607275a1a4715471437132717031 box27686_21_gram658_run0_eq (box27686_21_gram658_run32_eq)

def box27686_21_gram658 : Tree 12 := .close 37 0xa175a194a98398637563765386a1a651a34153219670637097402130321021a74376527664a561a5a67564756375a275527391736173756376536372607275a1a4715471437132717031
private theorem box27686_21_gram658_checked : box27686_21_gram658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram657_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram658_run (by decide +kernel)

private def box27686_21_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram657_right.bind (run row27686Orientation.signs 13 0x987387a19870974087a380a3a083a341403143714370a4717031))).map Grid.toRows)
private def box27686_21_gram659_run0 : Option (Grid 12) := box27686_21_gram659_run0Rows.map Grid.ofRows
private theorem box27686_21_gram659_run0_eq : (box27686_21_gram657_right.bind (run row27686Orientation.signs 13 0x987387a19870974087a380a3a083a341403143714370a4717031)) = box27686_21_gram659_run0 := by decide +kernel

private theorem box27686_21_gram659_run : box27686_21_gram657_right.bind (run row27686Orientation.signs 13 0x987387a19870974087a380a3a083a341403143714370a4717031) = box27686_21_gram659_run0 :=
  box27686_21_gram659_run0_eq

def box27686_21_gram659 : Tree 12 := .close 13 0x987387a19870974087a380a3a083a341403143714370a4717031
private theorem box27686_21_gram659_checked : box27686_21_gram659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram657_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram659_run (by decide +kernel)

def box27686_21_gram657 : Tree 12 := .split 19 0x63707563765360726370765360726370637576536072632076536072765275a154a152a1a271 1 7 (-133703134243040) box27686_21_gram658 box27686_21_gram659
private theorem box27686_21_gram657_checked : box27686_21_gram657.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram656_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram657_run box27686_21_gram657_left_eq box27686_21_gram657_right_eq box27686_21_gram658_checked box27686_21_gram659_checked

private theorem box27686_21_gram660_run : box27686_21_gram656_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram656_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram656_right

private def box27686_21_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram656_right 0 0 1 7 (-133703134243040) false).map Grid.toRows)
private def box27686_21_gram660_left : Option (Grid 12) := box27686_21_gram660_leftRows.map Grid.ofRows
private theorem box27686_21_gram660_left_eq : splitChild? row27686Orientation.signs box27686_21_gram656_right 0 0 1 7 (-133703134243040) false = box27686_21_gram660_left := by decide +kernel

private def box27686_21_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram656_right 0 0 1 7 (-133703134243040) true).map Grid.toRows)
private def box27686_21_gram660_right : Option (Grid 12) := box27686_21_gram660_rightRows.map Grid.ofRows
private theorem box27686_21_gram660_right_eq : splitChild? row27686Orientation.signs box27686_21_gram656_right 0 0 1 7 (-133703134243040) true = box27686_21_gram660_right := by decide +kernel

private def box27686_21_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram660_left.bind (run row27686Orientation.signs 29 0x873080a990a8a09487a3a983a083a07380739871a34140319870974087a380a3a07390734371a941a34140314370974091749173a47143717031))).map Grid.toRows)
private def box27686_21_gram661_run0 : Option (Grid 12) := box27686_21_gram661_run0Rows.map Grid.ofRows
private theorem box27686_21_gram661_run0_eq : (box27686_21_gram660_left.bind (run row27686Orientation.signs 29 0x873080a990a8a09487a3a983a083a07380739871a34140319870974087a380a3a07390734371a941a34140314370974091749173a47143717031)) = box27686_21_gram661_run0 := by decide +kernel

private theorem box27686_21_gram661_run : box27686_21_gram660_left.bind (run row27686Orientation.signs 29 0x873080a990a8a09487a3a983a083a07380739871a34140319870974087a380a3a07390734371a941a34140314370974091749173a47143717031) = box27686_21_gram661_run0 :=
  box27686_21_gram661_run0_eq

def box27686_21_gram661 : Tree 12 := .close 29 0x873080a990a8a09487a3a983a083a07380739871a34140319870974087a380a3a07390734371a941a34140314370974091749173a47143717031
private theorem box27686_21_gram661_checked : box27686_21_gram661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram660_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram661_run (by decide +kernel)

private def box27686_21_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram660_right.bind (run row27686Orientation.signs 12 0x987387a19870974087a3a34140314371435154a1a4717031))).map Grid.toRows)
private def box27686_21_gram662_run0 : Option (Grid 12) := box27686_21_gram662_run0Rows.map Grid.ofRows
private theorem box27686_21_gram662_run0_eq : (box27686_21_gram660_right.bind (run row27686Orientation.signs 12 0x987387a19870974087a3a34140314371435154a1a4717031)) = box27686_21_gram662_run0 := by decide +kernel

private theorem box27686_21_gram662_run : box27686_21_gram660_right.bind (run row27686Orientation.signs 12 0x987387a19870974087a3a34140314371435154a1a4717031) = box27686_21_gram662_run0 :=
  box27686_21_gram662_run0_eq

def box27686_21_gram662 : Tree 12 := .close 12 0x987387a19870974087a3a34140314371435154a1a4717031
private theorem box27686_21_gram662_checked : box27686_21_gram662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram660_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram662_run (by decide +kernel)

def box27686_21_gram660 : Tree 12 := .split 0 0x0 1 7 (-133703134243040) box27686_21_gram661 box27686_21_gram662
private theorem box27686_21_gram660_checked : box27686_21_gram660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram656_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram660_run box27686_21_gram660_left_eq box27686_21_gram660_right_eq box27686_21_gram661_checked box27686_21_gram662_checked

def box27686_21_gram656 : Tree 12 := .split 1 0x7031 1 10 (47813236682661) box27686_21_gram657 box27686_21_gram660
private theorem box27686_21_gram656_checked : box27686_21_gram656.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram655_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram656_run box27686_21_gram656_left_eq box27686_21_gram656_right_eq box27686_21_gram657_checked box27686_21_gram660_checked

private def box27686_21_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram655_right.bind (run row27686Orientation.signs 15 0x32108273a271a25192315021213032102130321082302130917332717031))).map Grid.toRows)
private def box27686_21_gram663_run0 : Option (Grid 12) := box27686_21_gram663_run0Rows.map Grid.ofRows
private theorem box27686_21_gram663_run0_eq : (box27686_21_gram655_right.bind (run row27686Orientation.signs 15 0x32108273a271a25192315021213032102130321082302130917332717031)) = box27686_21_gram663_run0 := by decide +kernel

private theorem box27686_21_gram663_run : box27686_21_gram655_right.bind (run row27686Orientation.signs 15 0x32108273a271a25192315021213032102130321082302130917332717031) = box27686_21_gram663_run0 :=
  box27686_21_gram663_run0_eq

private def box27686_21_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram663_run0 0 0 1 10 (47813236682661) false).map Grid.toRows)
private def box27686_21_gram663_left : Option (Grid 12) := box27686_21_gram663_leftRows.map Grid.ofRows
private theorem box27686_21_gram663_left_eq : splitChild? row27686Orientation.signs box27686_21_gram663_run0 0 0 1 10 (47813236682661) false = box27686_21_gram663_left := by decide +kernel

private def box27686_21_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram663_run0 0 0 1 10 (47813236682661) true).map Grid.toRows)
private def box27686_21_gram663_right : Option (Grid 12) := box27686_21_gram663_rightRows.map Grid.ofRows
private theorem box27686_21_gram663_right_eq : splitChild? row27686Orientation.signs box27686_21_gram663_run0 0 0 1 10 (47813236682661) true = box27686_21_gram663_right := by decide +kernel

private def box27686_21_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram663_left.bind (run row27686Orientation.signs 17 0xa84184a084908190981091749783a08380739832873282a1a471a271a251a051a321))).map Grid.toRows)
private def box27686_21_gram664_run0 : Option (Grid 12) := box27686_21_gram664_run0Rows.map Grid.ofRows
private theorem box27686_21_gram664_run0_eq : (box27686_21_gram663_left.bind (run row27686Orientation.signs 17 0xa84184a084908190981091749783a08380739832873282a1a471a271a251a051a321)) = box27686_21_gram664_run0 := by decide +kernel

private theorem box27686_21_gram664_run : box27686_21_gram663_left.bind (run row27686Orientation.signs 17 0xa84184a084908190981091749783a08380739832873282a1a471a271a251a051a321) = box27686_21_gram664_run0 :=
  box27686_21_gram664_run0_eq

def box27686_21_gram664 : Tree 12 := .close 17 0xa84184a084908190981091749783a08380739832873282a1a471a271a251a051a321
private theorem box27686_21_gram664_checked : box27686_21_gram664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram663_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram664_run (by decide +kernel)

private def box27686_21_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram663_right.bind (run row27686Orientation.signs 2 0x42a1a471))).map Grid.toRows)
private def box27686_21_gram665_run0 : Option (Grid 12) := box27686_21_gram665_run0Rows.map Grid.ofRows
private theorem box27686_21_gram665_run0_eq : (box27686_21_gram663_right.bind (run row27686Orientation.signs 2 0x42a1a471)) = box27686_21_gram665_run0 := by decide +kernel

private theorem box27686_21_gram665_run : box27686_21_gram663_right.bind (run row27686Orientation.signs 2 0x42a1a471) = box27686_21_gram665_run0 :=
  box27686_21_gram665_run0_eq

private def box27686_21_gram665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram665_run0 0 0 1 7 (-133703134243040) false).map Grid.toRows)
private def box27686_21_gram665_left : Option (Grid 12) := box27686_21_gram665_leftRows.map Grid.ofRows
private theorem box27686_21_gram665_left_eq : splitChild? row27686Orientation.signs box27686_21_gram665_run0 0 0 1 7 (-133703134243040) false = box27686_21_gram665_left := by decide +kernel

private def box27686_21_gram665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram665_run0 0 0 1 7 (-133703134243040) true).map Grid.toRows)
private def box27686_21_gram665_right : Option (Grid 12) := box27686_21_gram665_rightRows.map Grid.ofRows
private theorem box27686_21_gram665_right_eq : splitChild? row27686Orientation.signs box27686_21_gram665_run0 0 0 1 7 (-133703134243040) true = box27686_21_gram665_right := by decide +kernel

private def box27686_21_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram665_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_21_gram666_run0 : Option (Grid 12) := box27686_21_gram666_run0Rows.map Grid.ofRows
private theorem box27686_21_gram666_run0_eq : (box27686_21_gram665_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_21_gram666_run0 := by decide +kernel

private theorem box27686_21_gram666_run : box27686_21_gram665_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_21_gram666_run0 :=
  box27686_21_gram666_run0_eq

def box27686_21_gram666 : Tree 12 := .close 1 0x3271
private theorem box27686_21_gram666_checked : box27686_21_gram666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram665_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram666_run (by decide +kernel)

private def box27686_21_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram665_right.bind (run row27686Orientation.signs 28 0x87a1874184a08490984084a584938073873282a1852198308273807387a3a083a073a3414031a321437254a152a1a4714371a27142717031))).map Grid.toRows)
private def box27686_21_gram667_run0 : Option (Grid 12) := box27686_21_gram667_run0Rows.map Grid.ofRows
private theorem box27686_21_gram667_run0_eq : (box27686_21_gram665_right.bind (run row27686Orientation.signs 28 0x87a1874184a08490984084a584938073873282a1852198308273807387a3a083a073a3414031a321437254a152a1a4714371a27142717031)) = box27686_21_gram667_run0 := by decide +kernel

private theorem box27686_21_gram667_run : box27686_21_gram665_right.bind (run row27686Orientation.signs 28 0x87a1874184a08490984084a584938073873282a1852198308273807387a3a083a073a3414031a321437254a152a1a4714371a27142717031) = box27686_21_gram667_run0 :=
  box27686_21_gram667_run0_eq

def box27686_21_gram667 : Tree 12 := .close 28 0x87a1874184a08490984084a584938073873282a1852198308273807387a3a083a073a3414031a321437254a152a1a4714371a27142717031
private theorem box27686_21_gram667_checked : box27686_21_gram667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram665_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram667_run (by decide +kernel)

def box27686_21_gram665 : Tree 12 := .split 2 0x42a1a471 1 7 (-133703134243040) box27686_21_gram666 box27686_21_gram667
private theorem box27686_21_gram665_checked : box27686_21_gram665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram663_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram665_run box27686_21_gram665_left_eq box27686_21_gram665_right_eq box27686_21_gram666_checked box27686_21_gram667_checked

def box27686_21_gram663 : Tree 12 := .split 15 0x32108273a271a25192315021213032102130321082302130917332717031 1 10 (47813236682661) box27686_21_gram664 box27686_21_gram665
private theorem box27686_21_gram663_checked : box27686_21_gram663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram655_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram663_run box27686_21_gram663_left_eq box27686_21_gram663_right_eq box27686_21_gram664_checked box27686_21_gram665_checked

def box27686_21_gram655 : Tree 12 := .split 1 0x9741 3 7 (41735373854520) box27686_21_gram656 box27686_21_gram663
private theorem box27686_21_gram655_checked : box27686_21_gram655.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram653_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram655_run box27686_21_gram655_left_eq box27686_21_gram655_right_eq box27686_21_gram656_checked box27686_21_gram663_checked

def box27686_21_gram653 : Tree 12 := .split 0 0x0 1 7 (-151005128332512) box27686_21_gram654 box27686_21_gram655
private theorem box27686_21_gram653_checked : box27686_21_gram653.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram652_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram653_run box27686_21_gram653_left_eq box27686_21_gram653_right_eq box27686_21_gram654_checked box27686_21_gram655_checked

private theorem box27686_21_gram668_run : box27686_21_gram652_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram652_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram652_right

private def box27686_21_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram652_right 0 0 1 7 (-151005128332512) false).map Grid.toRows)
private def box27686_21_gram668_left : Option (Grid 12) := box27686_21_gram668_leftRows.map Grid.ofRows
private theorem box27686_21_gram668_left_eq : splitChild? row27686Orientation.signs box27686_21_gram652_right 0 0 1 7 (-151005128332512) false = box27686_21_gram668_left := by decide +kernel

private def box27686_21_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram652_right 0 0 1 7 (-151005128332512) true).map Grid.toRows)
private def box27686_21_gram668_right : Option (Grid 12) := box27686_21_gram668_rightRows.map Grid.ofRows
private theorem box27686_21_gram668_right_eq : splitChild? row27686Orientation.signs box27686_21_gram652_right 0 0 1 7 (-151005128332512) true = box27686_21_gram668_right := by decide +kernel

private def box27686_21_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram668_left.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_21_gram669_run0 : Option (Grid 12) := box27686_21_gram669_run0Rows.map Grid.ofRows
private theorem box27686_21_gram669_run0_eq : (box27686_21_gram668_left.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_21_gram669_run0 := by decide +kernel

private theorem box27686_21_gram669_run : box27686_21_gram668_left.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_21_gram669_run0 :=
  box27686_21_gram669_run0_eq

def box27686_21_gram669 : Tree 12 := .close 3 0x321021733271
private theorem box27686_21_gram669_checked : box27686_21_gram669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram668_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram669_run (by decide +kernel)

private def box27686_21_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram668_right.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_21_gram670_run0 : Option (Grid 12) := box27686_21_gram670_run0Rows.map Grid.ofRows
private theorem box27686_21_gram670_run0_eq : (box27686_21_gram668_right.bind (run row27686Orientation.signs 1 0x9741)) = box27686_21_gram670_run0 := by decide +kernel

private theorem box27686_21_gram670_run : box27686_21_gram668_right.bind (run row27686Orientation.signs 1 0x9741) = box27686_21_gram670_run0 :=
  box27686_21_gram670_run0_eq

private def box27686_21_gram670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram670_run0 0 0 3 7 (41735373854520) false).map Grid.toRows)
private def box27686_21_gram670_left : Option (Grid 12) := box27686_21_gram670_leftRows.map Grid.ofRows
private theorem box27686_21_gram670_left_eq : splitChild? row27686Orientation.signs box27686_21_gram670_run0 0 0 3 7 (41735373854520) false = box27686_21_gram670_left := by decide +kernel

private def box27686_21_gram670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram670_run0 0 0 3 7 (41735373854520) true).map Grid.toRows)
private def box27686_21_gram670_right : Option (Grid 12) := box27686_21_gram670_rightRows.map Grid.ofRows
private theorem box27686_21_gram670_right_eq : splitChild? row27686Orientation.signs box27686_21_gram670_run0 0 0 3 7 (41735373854520) true = box27686_21_gram670_right := by decide +kernel

private def box27686_21_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram670_left.bind (run row27686Orientation.signs 2 0x91737031))).map Grid.toRows)
private def box27686_21_gram671_run0 : Option (Grid 12) := box27686_21_gram671_run0Rows.map Grid.ofRows
private theorem box27686_21_gram671_run0_eq : (box27686_21_gram670_left.bind (run row27686Orientation.signs 2 0x91737031)) = box27686_21_gram671_run0 := by decide +kernel

private theorem box27686_21_gram671_run : box27686_21_gram670_left.bind (run row27686Orientation.signs 2 0x91737031) = box27686_21_gram671_run0 :=
  box27686_21_gram671_run0_eq

private def box27686_21_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram671_run0 0 0 1 10 (93538505663265) false).map Grid.toRows)
private def box27686_21_gram671_left : Option (Grid 12) := box27686_21_gram671_leftRows.map Grid.ofRows
private theorem box27686_21_gram671_left_eq : splitChild? row27686Orientation.signs box27686_21_gram671_run0 0 0 1 10 (93538505663265) false = box27686_21_gram671_left := by decide +kernel

private def box27686_21_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram671_run0 0 0 1 10 (93538505663265) true).map Grid.toRows)
private def box27686_21_gram671_right : Option (Grid 12) := box27686_21_gram671_rightRows.map Grid.ofRows
private theorem box27686_21_gram671_right_eq : splitChild? row27686Orientation.signs box27686_21_gram671_run0 0 0 1 10 (93538505663265) true = box27686_21_gram671_right := by decide +kernel

private def box27686_21_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram671_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_21_gram672_run0 : Option (Grid 12) := box27686_21_gram672_run0Rows.map Grid.ofRows
private theorem box27686_21_gram672_run0_eq : (box27686_21_gram671_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_21_gram672_run0 := by decide +kernel

private theorem box27686_21_gram672_run : box27686_21_gram671_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_21_gram672_run0 :=
  box27686_21_gram672_run0_eq

private def box27686_21_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram672_run0 0 0 1 7 (-133703134243040) false).map Grid.toRows)
private def box27686_21_gram672_left : Option (Grid 12) := box27686_21_gram672_leftRows.map Grid.ofRows
private theorem box27686_21_gram672_left_eq : splitChild? row27686Orientation.signs box27686_21_gram672_run0 0 0 1 7 (-133703134243040) false = box27686_21_gram672_left := by decide +kernel

private def box27686_21_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram672_run0 0 0 1 7 (-133703134243040) true).map Grid.toRows)
private def box27686_21_gram672_right : Option (Grid 12) := box27686_21_gram672_rightRows.map Grid.ofRows
private theorem box27686_21_gram672_right_eq : splitChild? row27686Orientation.signs box27686_21_gram672_run0 0 0 1 7 (-133703134243040) true = box27686_21_gram672_right := by decide +kernel

private def box27686_21_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram672_left.bind (run row27686Orientation.signs 20 0xa9839870a940974087a380a3a0739073a3414031974043714351a051a941507375a154a1a4717031))).map Grid.toRows)
private def box27686_21_gram673_run0 : Option (Grid 12) := box27686_21_gram673_run0Rows.map Grid.ofRows
private theorem box27686_21_gram673_run0_eq : (box27686_21_gram672_left.bind (run row27686Orientation.signs 20 0xa9839870a940974087a380a3a0739073a3414031974043714351a051a941507375a154a1a4717031)) = box27686_21_gram673_run0 := by decide +kernel

private theorem box27686_21_gram673_run : box27686_21_gram672_left.bind (run row27686Orientation.signs 20 0xa9839870a940974087a380a3a0739073a3414031974043714351a051a941507375a154a1a4717031) = box27686_21_gram673_run0 :=
  box27686_21_gram673_run0_eq

def box27686_21_gram673 : Tree 12 := .close 20 0xa9839870a940974087a380a3a0739073a3414031974043714351a051a941507375a154a1a4717031
private theorem box27686_21_gram673_checked : box27686_21_gram673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram672_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram673_run (by decide +kernel)

private def box27686_21_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram672_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a380a3a073a341403143717031))).map Grid.toRows)
private def box27686_21_gram674_run0 : Option (Grid 12) := box27686_21_gram674_run0Rows.map Grid.ofRows
private theorem box27686_21_gram674_run0_eq : (box27686_21_gram672_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a380a3a073a341403143717031)) = box27686_21_gram674_run0 := by decide +kernel

private theorem box27686_21_gram674_run : box27686_21_gram672_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a380a3a073a341403143717031) = box27686_21_gram674_run0 :=
  box27686_21_gram674_run0_eq

def box27686_21_gram674 : Tree 12 := .close 11 0x987387a19870974087a380a3a073a341403143717031
private theorem box27686_21_gram674_checked : box27686_21_gram674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram672_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram674_run (by decide +kernel)

def box27686_21_gram672 : Tree 12 := .split 3 0x435154a1a471 1 7 (-133703134243040) box27686_21_gram673 box27686_21_gram674
private theorem box27686_21_gram672_checked : box27686_21_gram672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram671_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram672_run box27686_21_gram672_left_eq box27686_21_gram672_right_eq box27686_21_gram673_checked box27686_21_gram674_checked

private def box27686_21_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram671_right.bind (run row27686Orientation.signs 7 0x4351a051507375a154a1a471a941))).map Grid.toRows)
private def box27686_21_gram675_run0 : Option (Grid 12) := box27686_21_gram675_run0Rows.map Grid.ofRows
private theorem box27686_21_gram675_run0_eq : (box27686_21_gram671_right.bind (run row27686Orientation.signs 7 0x4351a051507375a154a1a471a941)) = box27686_21_gram675_run0 := by decide +kernel

private theorem box27686_21_gram675_run : box27686_21_gram671_right.bind (run row27686Orientation.signs 7 0x4351a051507375a154a1a471a941) = box27686_21_gram675_run0 :=
  box27686_21_gram675_run0_eq

private def box27686_21_gram675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram675_run0 0 0 1 7 (-133703134243040) false).map Grid.toRows)
private def box27686_21_gram675_left : Option (Grid 12) := box27686_21_gram675_leftRows.map Grid.ofRows
private theorem box27686_21_gram675_left_eq : splitChild? row27686Orientation.signs box27686_21_gram675_run0 0 0 1 7 (-133703134243040) false = box27686_21_gram675_left := by decide +kernel

private def box27686_21_gram675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram675_run0 0 0 1 7 (-133703134243040) true).map Grid.toRows)
private def box27686_21_gram675_right : Option (Grid 12) := box27686_21_gram675_rightRows.map Grid.ofRows
private theorem box27686_21_gram675_right_eq : splitChild? row27686Orientation.signs box27686_21_gram675_run0 0 0 1 7 (-133703134243040) true = box27686_21_gram675_right := by decide +kernel

private def box27686_21_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram675_left.bind (run row27686Orientation.signs 32 0x9740973040a990a4a094a983a0739073a3414031a321a4909870a94097402130321087a380a3a983a2739073a27143514031a321987097402130321087a380a3a273a07390735471a2714351a051a3414031a3709740213032102173507375a1a47154714371327175317031))).map Grid.toRows)
private def box27686_21_gram676_run0 : Option (Grid 12) := box27686_21_gram676_run0Rows.map Grid.ofRows
private theorem box27686_21_gram676_run0_eq : (box27686_21_gram675_left.bind (run row27686Orientation.signs 32 0x9740973040a990a4a094a983a0739073a3414031a321a4909870a94097402130321087a380a3a983a2739073a27143514031a321987097402130321087a380a3a273a07390735471a2714351a051a3414031a3709740213032102173507375a1a47154714371327175317031)) = box27686_21_gram676_run0 := by decide +kernel

private def box27686_21_gram676_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram676_run0.bind (run row27686Orientation.signs 22 0x9740973040a990a4a094a983a0739073a3414031a321a4909870a94097402130321087a380a3a983a2739073))).map Grid.toRows)
private def box27686_21_gram676_run32 : Option (Grid 12) := box27686_21_gram676_run32Rows.map Grid.ofRows
private theorem box27686_21_gram676_run32_eq : (box27686_21_gram676_run0.bind (run row27686Orientation.signs 22 0x9740973040a990a4a094a983a0739073a3414031a321a4909870a94097402130321087a380a3a983a2739073)) = box27686_21_gram676_run32 := by decide +kernel

private theorem box27686_21_gram676_run : box27686_21_gram675_left.bind (run row27686Orientation.signs 54 0x9740973040a990a4a094a983a0739073a3414031a321a4909870a94097402130321087a380a3a983a2739073a27143514031a321987097402130321087a380a3a273a07390735471a2714351a051a3414031a3709740213032102173507375a1a47154714371327175317031) = box27686_21_gram676_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x9740973040a990a4a094a983a0739073a3414031a321a4909870a94097402130321087a380a3a983a2739073a27143514031a321987097402130321087a380a3a273a07390735471a2714351a051a3414031a3709740213032102173507375a1a47154714371327175317031 box27686_21_gram676_run0_eq (box27686_21_gram676_run32_eq)

def box27686_21_gram676 : Tree 12 := .close 54 0x9740973040a990a4a094a983a0739073a3414031a321a4909870a94097402130321087a380a3a983a2739073a27143514031a321987097402130321087a380a3a273a07390735471a2714351a051a3414031a3709740213032102173507375a1a47154714371327175317031
private theorem box27686_21_gram676_checked : box27686_21_gram676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram675_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram676_run (by decide +kernel)

private def box27686_21_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram675_right.bind (run row27686Orientation.signs 13 0xa094a9839870a940974087a380a3a073a3414031a47143717031))).map Grid.toRows)
private def box27686_21_gram677_run0 : Option (Grid 12) := box27686_21_gram677_run0Rows.map Grid.ofRows
private theorem box27686_21_gram677_run0_eq : (box27686_21_gram675_right.bind (run row27686Orientation.signs 13 0xa094a9839870a940974087a380a3a073a3414031a47143717031)) = box27686_21_gram677_run0 := by decide +kernel

private theorem box27686_21_gram677_run : box27686_21_gram675_right.bind (run row27686Orientation.signs 13 0xa094a9839870a940974087a380a3a073a3414031a47143717031) = box27686_21_gram677_run0 :=
  box27686_21_gram677_run0_eq

def box27686_21_gram677 : Tree 12 := .close 13 0xa094a9839870a940974087a380a3a073a3414031a47143717031
private theorem box27686_21_gram677_checked : box27686_21_gram677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram675_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram677_run (by decide +kernel)

def box27686_21_gram675 : Tree 12 := .split 7 0x4351a051507375a154a1a471a941 1 7 (-133703134243040) box27686_21_gram676 box27686_21_gram677
private theorem box27686_21_gram675_checked : box27686_21_gram675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram671_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram675_run box27686_21_gram675_left_eq box27686_21_gram675_right_eq box27686_21_gram676_checked box27686_21_gram677_checked

def box27686_21_gram671 : Tree 12 := .split 2 0x91737031 1 10 (93538505663265) box27686_21_gram672 box27686_21_gram675
private theorem box27686_21_gram671_checked : box27686_21_gram671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram670_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram671_run box27686_21_gram671_left_eq box27686_21_gram671_right_eq box27686_21_gram672_checked box27686_21_gram675_checked

private def box27686_21_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram670_right.bind (run row27686Orientation.signs 10 0x7032213032102130321021303210917321733271))).map Grid.toRows)
private def box27686_21_gram678_run0 : Option (Grid 12) := box27686_21_gram678_run0Rows.map Grid.ofRows
private theorem box27686_21_gram678_run0_eq : (box27686_21_gram670_right.bind (run row27686Orientation.signs 10 0x7032213032102130321021303210917321733271)) = box27686_21_gram678_run0 := by decide +kernel

private theorem box27686_21_gram678_run : box27686_21_gram670_right.bind (run row27686Orientation.signs 10 0x7032213032102130321021303210917321733271) = box27686_21_gram678_run0 :=
  box27686_21_gram678_run0_eq

private def box27686_21_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram678_run0 0 0 1 10 (93538505663265) false).map Grid.toRows)
private def box27686_21_gram678_left : Option (Grid 12) := box27686_21_gram678_leftRows.map Grid.ofRows
private theorem box27686_21_gram678_left_eq : splitChild? row27686Orientation.signs box27686_21_gram678_run0 0 0 1 10 (93538505663265) false = box27686_21_gram678_left := by decide +kernel

private def box27686_21_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram678_run0 0 0 1 10 (93538505663265) true).map Grid.toRows)
private def box27686_21_gram678_right : Option (Grid 12) := box27686_21_gram678_rightRows.map Grid.ofRows
private theorem box27686_21_gram678_right_eq : splitChild? row27686Orientation.signs box27686_21_gram678_run0 0 0 1 10 (93538505663265) true = box27686_21_gram678_right := by decide +kernel

private def box27686_21_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram678_left.bind (run row27686Orientation.signs 5 0xa2734351a34154a1a471))).map Grid.toRows)
private def box27686_21_gram679_run0 : Option (Grid 12) := box27686_21_gram679_run0Rows.map Grid.ofRows
private theorem box27686_21_gram679_run0_eq : (box27686_21_gram678_left.bind (run row27686Orientation.signs 5 0xa2734351a34154a1a471)) = box27686_21_gram679_run0 := by decide +kernel

private theorem box27686_21_gram679_run : box27686_21_gram678_left.bind (run row27686Orientation.signs 5 0xa2734351a34154a1a471) = box27686_21_gram679_run0 :=
  box27686_21_gram679_run0_eq

private def box27686_21_gram679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram679_run0 0 0 1 7 (-133703134243040) false).map Grid.toRows)
private def box27686_21_gram679_left : Option (Grid 12) := box27686_21_gram679_leftRows.map Grid.ofRows
private theorem box27686_21_gram679_left_eq : splitChild? row27686Orientation.signs box27686_21_gram679_run0 0 0 1 7 (-133703134243040) false = box27686_21_gram679_left := by decide +kernel

private def box27686_21_gram679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram679_run0 0 0 1 7 (-133703134243040) true).map Grid.toRows)
private def box27686_21_gram679_right : Option (Grid 12) := box27686_21_gram679_rightRows.map Grid.ofRows
private theorem box27686_21_gram679_right_eq : splitChild? row27686Orientation.signs box27686_21_gram679_run0 0 0 1 7 (-133703134243040) true = box27686_21_gram679_right := by decide +kernel

private def box27686_21_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram679_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_21_gram680_run0 : Option (Grid 12) := box27686_21_gram680_run0Rows.map Grid.ofRows
private theorem box27686_21_gram680_run0_eq : (box27686_21_gram679_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_21_gram680_run0 := by decide +kernel

private theorem box27686_21_gram680_run : box27686_21_gram679_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_21_gram680_run0 :=
  box27686_21_gram680_run0_eq

def box27686_21_gram680 : Tree 12 := .close 1 0x3271
private theorem box27686_21_gram680_checked : box27686_21_gram680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram679_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram680_run (by decide +kernel)

private def box27686_21_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram679_right.bind (run row27686Orientation.signs 32 0x9084804384a1a48184a0a4908490987084a787a38493a983a07380739871a3414031a3219870974087a3a2734351a051a941a3414031a3218073507375a154a1a4714371a27187317031))).map Grid.toRows)
private def box27686_21_gram681_run0 : Option (Grid 12) := box27686_21_gram681_run0Rows.map Grid.ofRows
private theorem box27686_21_gram681_run0_eq : (box27686_21_gram679_right.bind (run row27686Orientation.signs 32 0x9084804384a1a48184a0a4908490987084a787a38493a983a07380739871a3414031a3219870974087a3a2734351a051a941a3414031a3218073507375a154a1a4714371a27187317031)) = box27686_21_gram681_run0 := by decide +kernel

private def box27686_21_gram681_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram681_run0.bind (run row27686Orientation.signs 5 0x9084804384a1a48184a0))).map Grid.toRows)
private def box27686_21_gram681_run32 : Option (Grid 12) := box27686_21_gram681_run32Rows.map Grid.ofRows
private theorem box27686_21_gram681_run32_eq : (box27686_21_gram681_run0.bind (run row27686Orientation.signs 5 0x9084804384a1a48184a0)) = box27686_21_gram681_run32 := by decide +kernel

private theorem box27686_21_gram681_run : box27686_21_gram679_right.bind (run row27686Orientation.signs 37 0x9084804384a1a48184a0a4908490987084a787a38493a983a07380739871a3414031a3219870974087a3a2734351a051a941a3414031a3218073507375a154a1a4714371a27187317031) = box27686_21_gram681_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x9084804384a1a48184a0a4908490987084a787a38493a983a07380739871a3414031a3219870974087a3a2734351a051a941a3414031a3218073507375a154a1a4714371a27187317031 box27686_21_gram681_run0_eq (box27686_21_gram681_run32_eq)

def box27686_21_gram681 : Tree 12 := .close 37 0x9084804384a1a48184a0a4908490987084a787a38493a983a07380739871a3414031a3219870974087a3a2734351a051a941a3414031a3218073507375a154a1a4714371a27187317031
private theorem box27686_21_gram681_checked : box27686_21_gram681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram679_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram681_run (by decide +kernel)

def box27686_21_gram679 : Tree 12 := .split 5 0xa2734351a34154a1a471 1 7 (-133703134243040) box27686_21_gram680 box27686_21_gram681
private theorem box27686_21_gram679_checked : box27686_21_gram679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram678_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram679_run box27686_21_gram679_left_eq box27686_21_gram679_right_eq box27686_21_gram680_checked box27686_21_gram681_checked

private def box27686_21_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram678_right.bind (run row27686Orientation.signs 10 0xa321a2734351a051a341507375a154a1a471a941))).map Grid.toRows)
private def box27686_21_gram682_run0 : Option (Grid 12) := box27686_21_gram682_run0Rows.map Grid.ofRows
private theorem box27686_21_gram682_run0_eq : (box27686_21_gram678_right.bind (run row27686Orientation.signs 10 0xa321a2734351a051a341507375a154a1a471a941)) = box27686_21_gram682_run0 := by decide +kernel

private theorem box27686_21_gram682_run : box27686_21_gram678_right.bind (run row27686Orientation.signs 10 0xa321a2734351a051a341507375a154a1a471a941) = box27686_21_gram682_run0 :=
  box27686_21_gram682_run0_eq

private def box27686_21_gram682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram682_run0 0 0 1 7 (-133703134243040) false).map Grid.toRows)
private def box27686_21_gram682_left : Option (Grid 12) := box27686_21_gram682_leftRows.map Grid.ofRows
private theorem box27686_21_gram682_left_eq : splitChild? row27686Orientation.signs box27686_21_gram682_run0 0 0 1 7 (-133703134243040) false = box27686_21_gram682_left := by decide +kernel

private def box27686_21_gram682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram682_run0 0 0 1 7 (-133703134243040) true).map Grid.toRows)
private def box27686_21_gram682_right : Option (Grid 12) := box27686_21_gram682_rightRows.map Grid.ofRows
private theorem box27686_21_gram682_right_eq : splitChild? row27686Orientation.signs box27686_21_gram682_run0 0 0 1 7 (-133703134243040) true = box27686_21_gram682_right := by decide +kernel

private def box27686_21_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram682_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_21_gram683_run0 : Option (Grid 12) := box27686_21_gram683_run0Rows.map Grid.ofRows
private theorem box27686_21_gram683_run0_eq : (box27686_21_gram682_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_21_gram683_run0 := by decide +kernel

private theorem box27686_21_gram683_run : box27686_21_gram682_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_21_gram683_run0 :=
  box27686_21_gram683_run0_eq

def box27686_21_gram683 : Tree 12 := .close 1 0x3271
private theorem box27686_21_gram683_checked : box27686_21_gram683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram682_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram683_run (by decide +kernel)

private def box27686_21_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram682_right.bind (run row27686Orientation.signs 29 0xa094a983a34198a0a4909870a940a983a07380739870974087a380734351a3414031a32187a3a273547143517051a34175a154a1a47143717031))).map Grid.toRows)
private def box27686_21_gram684_run0 : Option (Grid 12) := box27686_21_gram684_run0Rows.map Grid.ofRows
private theorem box27686_21_gram684_run0_eq : (box27686_21_gram682_right.bind (run row27686Orientation.signs 29 0xa094a983a34198a0a4909870a940a983a07380739870974087a380734351a3414031a32187a3a273547143517051a34175a154a1a47143717031)) = box27686_21_gram684_run0 := by decide +kernel

private theorem box27686_21_gram684_run : box27686_21_gram682_right.bind (run row27686Orientation.signs 29 0xa094a983a34198a0a4909870a940a983a07380739870974087a380734351a3414031a32187a3a273547143517051a34175a154a1a47143717031) = box27686_21_gram684_run0 :=
  box27686_21_gram684_run0_eq

def box27686_21_gram684 : Tree 12 := .close 29 0xa094a983a34198a0a4909870a940a983a07380739870974087a380734351a3414031a32187a3a273547143517051a34175a154a1a47143717031
private theorem box27686_21_gram684_checked : box27686_21_gram684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram682_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram684_run (by decide +kernel)

def box27686_21_gram682 : Tree 12 := .split 10 0xa321a2734351a051a341507375a154a1a471a941 1 7 (-133703134243040) box27686_21_gram683 box27686_21_gram684
private theorem box27686_21_gram682_checked : box27686_21_gram682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram678_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram682_run box27686_21_gram682_left_eq box27686_21_gram682_right_eq box27686_21_gram683_checked box27686_21_gram684_checked

def box27686_21_gram678 : Tree 12 := .split 10 0x7032213032102130321021303210917321733271 1 10 (93538505663265) box27686_21_gram679 box27686_21_gram682
private theorem box27686_21_gram678_checked : box27686_21_gram678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram670_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram678_run box27686_21_gram678_left_eq box27686_21_gram678_right_eq box27686_21_gram679_checked box27686_21_gram682_checked

def box27686_21_gram670 : Tree 12 := .split 1 0x9741 3 7 (41735373854520) box27686_21_gram671 box27686_21_gram678
private theorem box27686_21_gram670_checked : box27686_21_gram670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram668_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram670_run box27686_21_gram670_left_eq box27686_21_gram670_right_eq box27686_21_gram671_checked box27686_21_gram678_checked

def box27686_21_gram668 : Tree 12 := .split 0 0x0 1 7 (-151005128332512) box27686_21_gram669 box27686_21_gram670
private theorem box27686_21_gram668_checked : box27686_21_gram668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram652_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram668_run box27686_21_gram668_left_eq box27686_21_gram668_right_eq box27686_21_gram669_checked box27686_21_gram670_checked

def box27686_21_gram652 : Tree 12 := .split 0 0x0 1 10 (70675871172963) box27686_21_gram653 box27686_21_gram668
private theorem box27686_21_gram652_checked : box27686_21_gram652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram651_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram652_run box27686_21_gram652_left_eq box27686_21_gram652_right_eq box27686_21_gram653_checked box27686_21_gram668_checked

private def box27686_21_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram651_right.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_21_gram685_run0 : Option (Grid 12) := box27686_21_gram685_run0Rows.map Grid.ofRows
private theorem box27686_21_gram685_run0_eq : (box27686_21_gram651_right.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_21_gram685_run0 := by decide +kernel

private theorem box27686_21_gram685_run : box27686_21_gram651_right.bind (run row27686Orientation.signs 2 0x31203271) = box27686_21_gram685_run0 :=
  box27686_21_gram685_run0_eq

def box27686_21_gram685 : Tree 12 := .close 2 0x31203271
private theorem box27686_21_gram685_checked : box27686_21_gram685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram651_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram685_run (by decide +kernel)

def box27686_21_gram651 : Tree 12 := .split 0 0x0 3 7 (65466274463128) box27686_21_gram652 box27686_21_gram685
theorem box27686_21_gram651_checked : box27686_21_gram651.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram650_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram651_run box27686_21_gram651_left_eq box27686_21_gram651_right_eq box27686_21_gram652_checked box27686_21_gram685_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
