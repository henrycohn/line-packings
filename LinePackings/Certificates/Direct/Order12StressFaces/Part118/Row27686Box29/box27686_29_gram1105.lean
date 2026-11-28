module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1104_left.bind (run row27686Orientation.signs 9 0x32109230213032102130321021a791743271))).map Grid.toRows)
private def box27686_29_gram1105_run0 : Option (Grid 12) := box27686_29_gram1105_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1105_run0_eq : (box27686_29_gram1104_left.bind (run row27686Orientation.signs 9 0x32109230213032102130321021a791743271)) = box27686_29_gram1105_run0 := by decide +kernel

private theorem box27686_29_gram1105_run : box27686_29_gram1104_left.bind (run row27686Orientation.signs 9 0x32109230213032102130321021a791743271) = box27686_29_gram1105_run0 :=
  box27686_29_gram1105_run0_eq

private def box27686_29_gram1105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1105_run0 0 0 1 10 (74327698933506) false).map Grid.toRows)
private def box27686_29_gram1105_left : Option (Grid 12) := box27686_29_gram1105_leftRows.map Grid.ofRows
private theorem box27686_29_gram1105_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1105_run0 0 0 1 10 (74327698933506) false = box27686_29_gram1105_left := by decide +kernel

private def box27686_29_gram1105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1105_run0 0 0 1 10 (74327698933506) true).map Grid.toRows)
private def box27686_29_gram1105_right : Option (Grid 12) := box27686_29_gram1105_rightRows.map Grid.ofRows
private theorem box27686_29_gram1105_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1105_run0 0 0 1 10 (74327698933506) true = box27686_29_gram1105_right := by decide +kernel

private theorem box27686_29_gram1106_run : box27686_29_gram1105_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1105_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1105_left

private def box27686_29_gram1106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1105_left 0 0 3 7 (60613507004387) false).map Grid.toRows)
private def box27686_29_gram1106_left : Option (Grid 12) := box27686_29_gram1106_leftRows.map Grid.ofRows
private theorem box27686_29_gram1106_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1105_left 0 0 3 7 (60613507004387) false = box27686_29_gram1106_left := by decide +kernel

private def box27686_29_gram1106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1105_left 0 0 3 7 (60613507004387) true).map Grid.toRows)
private def box27686_29_gram1106_right : Option (Grid 12) := box27686_29_gram1106_rightRows.map Grid.ofRows
private theorem box27686_29_gram1106_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1105_left 0 0 3 7 (60613507004387) true = box27686_29_gram1106_right := by decide +kernel

private def box27686_29_gram1107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1106_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_29_gram1107_run0 : Option (Grid 12) := box27686_29_gram1107_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1107_run0_eq : (box27686_29_gram1106_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_29_gram1107_run0 := by decide +kernel

private theorem box27686_29_gram1107_run : box27686_29_gram1106_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_29_gram1107_run0 :=
  box27686_29_gram1107_run0_eq

private def box27686_29_gram1107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1107_run0 0 0 1 7 (-146591000919795) false).map Grid.toRows)
private def box27686_29_gram1107_left : Option (Grid 12) := box27686_29_gram1107_leftRows.map Grid.ofRows
private theorem box27686_29_gram1107_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1107_run0 0 0 1 7 (-146591000919795) false = box27686_29_gram1107_left := by decide +kernel

private def box27686_29_gram1107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1107_run0 0 0 1 7 (-146591000919795) true).map Grid.toRows)
private def box27686_29_gram1107_right : Option (Grid 12) := box27686_29_gram1107_rightRows.map Grid.ofRows
private theorem box27686_29_gram1107_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1107_run0 0 0 1 7 (-146591000919795) true = box27686_29_gram1107_right := by decide +kernel

private def box27686_29_gram1108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1107_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_29_gram1108_run0 : Option (Grid 12) := box27686_29_gram1108_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1108_run0_eq : (box27686_29_gram1107_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_29_gram1108_run0 := by decide +kernel

private theorem box27686_29_gram1108_run : box27686_29_gram1107_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_29_gram1108_run0 :=
  box27686_29_gram1108_run0_eq

def box27686_29_gram1108 : Tree 12 := .close 1 0x3271
private theorem box27686_29_gram1108_checked : box27686_29_gram1108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1107_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1108_run (by decide +kernel)

private def box27686_29_gram1109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1107_right.bind (run row27686Orientation.signs 2 0x97417031))).map Grid.toRows)
private def box27686_29_gram1109_run0 : Option (Grid 12) := box27686_29_gram1109_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1109_run0_eq : (box27686_29_gram1107_right.bind (run row27686Orientation.signs 2 0x97417031)) = box27686_29_gram1109_run0 := by decide +kernel

private theorem box27686_29_gram1109_run : box27686_29_gram1107_right.bind (run row27686Orientation.signs 2 0x97417031) = box27686_29_gram1109_run0 :=
  box27686_29_gram1109_run0_eq

private def box27686_29_gram1109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1109_run0 0 0 1 10 (51827411798673) false).map Grid.toRows)
private def box27686_29_gram1109_left : Option (Grid 12) := box27686_29_gram1109_leftRows.map Grid.ofRows
private theorem box27686_29_gram1109_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1109_run0 0 0 1 10 (51827411798673) false = box27686_29_gram1109_left := by decide +kernel

private def box27686_29_gram1109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1109_run0 0 0 1 10 (51827411798673) true).map Grid.toRows)
private def box27686_29_gram1109_right : Option (Grid 12) := box27686_29_gram1109_rightRows.map Grid.ofRows
private theorem box27686_29_gram1109_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1109_run0 0 0 1 10 (51827411798673) true = box27686_29_gram1109_right := by decide +kernel

private def box27686_29_gram1110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1109_left.bind (run row27686Orientation.signs 16 0x547163706375607375637653637563206072765275a154a152a1a471a271a251))).map Grid.toRows)
private def box27686_29_gram1110_run0 : Option (Grid 12) := box27686_29_gram1110_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1110_run0_eq : (box27686_29_gram1109_left.bind (run row27686Orientation.signs 16 0x547163706375607375637653637563206072765275a154a152a1a471a271a251)) = box27686_29_gram1110_run0 := by decide +kernel

private theorem box27686_29_gram1110_run : box27686_29_gram1109_left.bind (run row27686Orientation.signs 16 0x547163706375607375637653637563206072765275a154a152a1a471a271a251) = box27686_29_gram1110_run0 :=
  box27686_29_gram1110_run0_eq

private def box27686_29_gram1110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1110_run0 0 0 3 7 (40997537522698) false).map Grid.toRows)
private def box27686_29_gram1110_left : Option (Grid 12) := box27686_29_gram1110_leftRows.map Grid.ofRows
private theorem box27686_29_gram1110_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1110_run0 0 0 3 7 (40997537522698) false = box27686_29_gram1110_left := by decide +kernel

private def box27686_29_gram1110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1110_run0 0 0 3 7 (40997537522698) true).map Grid.toRows)
private def box27686_29_gram1110_right : Option (Grid 12) := box27686_29_gram1110_rightRows.map Grid.ofRows
private theorem box27686_29_gram1110_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1110_run0 0 0 3 7 (40997537522698) true = box27686_29_gram1110_right := by decide +kernel

private def box27686_29_gram1111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1110_left.bind (run row27686Orientation.signs 32 0x90839873807387a18721974071a5756382a170314031637071a582737563765375a143717031637071a587a360737563765375a1a3417031637071a5637560737563765375a1a471437170316370437664a571a563756073756376536451637061a5a675637561736073756376537031))).map Grid.toRows)
private def box27686_29_gram1111_run0 : Option (Grid 12) := box27686_29_gram1111_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1111_run0_eq : (box27686_29_gram1110_left.bind (run row27686Orientation.signs 32 0x90839873807387a18721974071a5756382a170314031637071a582737563765375a143717031637071a587a360737563765375a1a3417031637071a5637560737563765375a1a471437170316370437664a571a563756073756376536451637061a5a675637561736073756376537031)) = box27686_29_gram1111_run0 := by decide +kernel

private def box27686_29_gram1111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1111_run0.bind (run row27686Orientation.signs 24 0x90839873807387a18721974071a5756382a170314031637071a582737563765375a143717031637071a587a360737563))).map Grid.toRows)
private def box27686_29_gram1111_run32 : Option (Grid 12) := box27686_29_gram1111_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1111_run32_eq : (box27686_29_gram1111_run0.bind (run row27686Orientation.signs 24 0x90839873807387a18721974071a5756382a170314031637071a582737563765375a143717031637071a587a360737563)) = box27686_29_gram1111_run32 := by decide +kernel

private theorem box27686_29_gram1111_run : box27686_29_gram1110_left.bind (run row27686Orientation.signs 56 0x90839873807387a18721974071a5756382a170314031637071a582737563765375a143717031637071a587a360737563765375a1a3417031637071a5637560737563765375a1a471437170316370437664a571a563756073756376536451637061a5a675637561736073756376537031) = box27686_29_gram1111_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x90839873807387a18721974071a5756382a170314031637071a582737563765375a143717031637071a587a360737563765375a1a3417031637071a5637560737563765375a1a471437170316370437664a571a563756073756376536451637061a5a675637561736073756376537031 box27686_29_gram1111_run0_eq (box27686_29_gram1111_run32_eq)

def box27686_29_gram1111 : Tree 12 := .close 56 0x90839873807387a18721974071a5756382a170314031637071a582737563765375a143717031637071a587a360737563765375a1a3417031637071a5637560737563765375a1a471437170316370437664a571a563756073756376536451637061a5a675637561736073756376537031
private theorem box27686_29_gram1111_checked : box27686_29_gram1111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1110_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1111_run (by decide +kernel)

private def box27686_29_gram1112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1110_right.bind (run row27686Orientation.signs 32 0x9074978387a2985282a152a1a2718261a251405195419231703150318521532150212130321071a595736173756386a152a182302130632061a5a6756173607375633271))).map Grid.toRows)
private def box27686_29_gram1112_run0 : Option (Grid 12) := box27686_29_gram1112_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1112_run0_eq : (box27686_29_gram1110_right.bind (run row27686Orientation.signs 32 0x9074978387a2985282a152a1a2718261a251405195419231703150318521532150212130321071a595736173756386a152a182302130632061a5a6756173607375633271)) = box27686_29_gram1112_run0 := by decide +kernel

private def box27686_29_gram1112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1112_run0.bind (run row27686Orientation.signs 2 0x90749783))).map Grid.toRows)
private def box27686_29_gram1112_run32 : Option (Grid 12) := box27686_29_gram1112_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1112_run32_eq : (box27686_29_gram1112_run0.bind (run row27686Orientation.signs 2 0x90749783)) = box27686_29_gram1112_run32 := by decide +kernel

private theorem box27686_29_gram1112_run : box27686_29_gram1110_right.bind (run row27686Orientation.signs 34 0x9074978387a2985282a152a1a2718261a251405195419231703150318521532150212130321071a595736173756386a152a182302130632061a5a6756173607375633271) = box27686_29_gram1112_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x9074978387a2985282a152a1a2718261a251405195419231703150318521532150212130321071a595736173756386a152a182302130632061a5a6756173607375633271 box27686_29_gram1112_run0_eq (box27686_29_gram1112_run32_eq)

def box27686_29_gram1112 : Tree 12 := .close 34 0x9074978387a2985282a152a1a2718261a251405195419231703150318521532150212130321071a595736173756386a152a182302130632061a5a6756173607375633271
private theorem box27686_29_gram1112_checked : box27686_29_gram1112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1110_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1112_run (by decide +kernel)

def box27686_29_gram1110 : Tree 12 := .split 16 0x547163706375607375637653637563206072765275a154a152a1a471a271a251 3 7 (40997537522698) box27686_29_gram1111 box27686_29_gram1112
private theorem box27686_29_gram1110_checked : box27686_29_gram1110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1109_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1110_run box27686_29_gram1110_left_eq box27686_29_gram1110_right_eq box27686_29_gram1111_checked box27686_29_gram1112_checked

private theorem box27686_29_gram1113_run : box27686_29_gram1109_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1109_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1109_right

private def box27686_29_gram1113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1109_right 0 0 3 7 (40997537522698) false).map Grid.toRows)
private def box27686_29_gram1113_left : Option (Grid 12) := box27686_29_gram1113_leftRows.map Grid.ofRows
private theorem box27686_29_gram1113_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1109_right 0 0 3 7 (40997537522698) false = box27686_29_gram1113_left := by decide +kernel

private def box27686_29_gram1113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1109_right 0 0 3 7 (40997537522698) true).map Grid.toRows)
private def box27686_29_gram1113_right : Option (Grid 12) := box27686_29_gram1113_rightRows.map Grid.ofRows
private theorem box27686_29_gram1113_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1109_right 0 0 3 7 (40997537522698) true = box27686_29_gram1113_right := by decide +kernel

private def box27686_29_gram1114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1113_left.bind (run row27686Orientation.signs 2 0x43707031))).map Grid.toRows)
private def box27686_29_gram1114_run0 : Option (Grid 12) := box27686_29_gram1114_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1114_run0_eq : (box27686_29_gram1113_left.bind (run row27686Orientation.signs 2 0x43707031)) = box27686_29_gram1114_run0 := by decide +kernel

private theorem box27686_29_gram1114_run : box27686_29_gram1113_left.bind (run row27686Orientation.signs 2 0x43707031) = box27686_29_gram1114_run0 :=
  box27686_29_gram1114_run0_eq

private def box27686_29_gram1114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1114_run0 0 0 1 7 (-132082048294496) false).map Grid.toRows)
private def box27686_29_gram1114_left : Option (Grid 12) := box27686_29_gram1114_leftRows.map Grid.ofRows
private theorem box27686_29_gram1114_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1114_run0 0 0 1 7 (-132082048294496) false = box27686_29_gram1114_left := by decide +kernel

private def box27686_29_gram1114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1114_run0 0 0 1 7 (-132082048294496) true).map Grid.toRows)
private def box27686_29_gram1114_right : Option (Grid 12) := box27686_29_gram1114_rightRows.map Grid.ofRows
private theorem box27686_29_gram1114_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1114_run0 0 0 1 7 (-132082048294496) true = box27686_29_gram1114_right := by decide +kernel

private def box27686_29_gram1115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1114_left.bind (run row27686Orientation.signs 19 0xa094a983a34140319870974087a380a3a07390734371a941a341403143709740a47143717031))).map Grid.toRows)
private def box27686_29_gram1115_run0 : Option (Grid 12) := box27686_29_gram1115_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1115_run0_eq : (box27686_29_gram1114_left.bind (run row27686Orientation.signs 19 0xa094a983a34140319870974087a380a3a07390734371a941a341403143709740a47143717031)) = box27686_29_gram1115_run0 := by decide +kernel

private theorem box27686_29_gram1115_run : box27686_29_gram1114_left.bind (run row27686Orientation.signs 19 0xa094a983a34140319870974087a380a3a07390734371a941a341403143709740a47143717031) = box27686_29_gram1115_run0 :=
  box27686_29_gram1115_run0_eq

def box27686_29_gram1115 : Tree 12 := .close 19 0xa094a983a34140319870974087a380a3a07390734371a941a341403143709740a47143717031
private theorem box27686_29_gram1115_checked : box27686_29_gram1115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1114_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1115_run (by decide +kernel)

private def box27686_29_gram1116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1114_right.bind (run row27686Orientation.signs 14 0x987387a19840974084a787a380a3a083a073a34140318493a4714371))).map Grid.toRows)
private def box27686_29_gram1116_run0 : Option (Grid 12) := box27686_29_gram1116_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1116_run0_eq : (box27686_29_gram1114_right.bind (run row27686Orientation.signs 14 0x987387a19840974084a787a380a3a083a073a34140318493a4714371)) = box27686_29_gram1116_run0 := by decide +kernel

private theorem box27686_29_gram1116_run : box27686_29_gram1114_right.bind (run row27686Orientation.signs 14 0x987387a19840974084a787a380a3a083a073a34140318493a4714371) = box27686_29_gram1116_run0 :=
  box27686_29_gram1116_run0_eq

def box27686_29_gram1116 : Tree 12 := .close 14 0x987387a19840974084a787a380a3a083a073a34140318493a4714371
private theorem box27686_29_gram1116_checked : box27686_29_gram1116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1114_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1116_run (by decide +kernel)

def box27686_29_gram1114 : Tree 12 := .split 2 0x43707031 1 7 (-132082048294496) box27686_29_gram1115 box27686_29_gram1116
private theorem box27686_29_gram1114_checked : box27686_29_gram1114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1113_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1114_run box27686_29_gram1114_left_eq box27686_29_gram1114_right_eq box27686_29_gram1115_checked box27686_29_gram1116_checked

private def box27686_29_gram1117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1113_right.bind (run row27686Orientation.signs 10 0x437242a1a471a271a25132102130321021303271))).map Grid.toRows)
private def box27686_29_gram1117_run0 : Option (Grid 12) := box27686_29_gram1117_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1117_run0_eq : (box27686_29_gram1113_right.bind (run row27686Orientation.signs 10 0x437242a1a471a271a25132102130321021303271)) = box27686_29_gram1117_run0 := by decide +kernel

private theorem box27686_29_gram1117_run : box27686_29_gram1113_right.bind (run row27686Orientation.signs 10 0x437242a1a471a271a25132102130321021303271) = box27686_29_gram1117_run0 :=
  box27686_29_gram1117_run0_eq

private def box27686_29_gram1117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1117_run0 0 0 1 7 (-131428998208618) false).map Grid.toRows)
private def box27686_29_gram1117_left : Option (Grid 12) := box27686_29_gram1117_leftRows.map Grid.ofRows
private theorem box27686_29_gram1117_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1117_run0 0 0 1 7 (-131428998208618) false = box27686_29_gram1117_left := by decide +kernel

private def box27686_29_gram1117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1117_run0 0 0 1 7 (-131428998208618) true).map Grid.toRows)
private def box27686_29_gram1117_right : Option (Grid 12) := box27686_29_gram1117_rightRows.map Grid.ofRows
private theorem box27686_29_gram1117_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1117_run0 0 0 1 7 (-131428998208618) true = box27686_29_gram1117_right := by decide +kernel

private def box27686_29_gram1118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1117_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_29_gram1118_run0 : Option (Grid 12) := box27686_29_gram1118_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1118_run0_eq : (box27686_29_gram1117_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_29_gram1118_run0 := by decide +kernel

private theorem box27686_29_gram1118_run : box27686_29_gram1117_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_29_gram1118_run0 :=
  box27686_29_gram1118_run0_eq

def box27686_29_gram1118 : Tree 12 := .close 1 0x3271
private theorem box27686_29_gram1118_checked : box27686_29_gram1118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1117_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1118_run (by decide +kernel)

private def box27686_29_gram1119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1117_right.bind (run row27686Orientation.signs 12 0x987387a19871974087a3a3414031a321a4714371a2717031))).map Grid.toRows)
private def box27686_29_gram1119_run0 : Option (Grid 12) := box27686_29_gram1119_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1119_run0_eq : (box27686_29_gram1117_right.bind (run row27686Orientation.signs 12 0x987387a19871974087a3a3414031a321a4714371a2717031)) = box27686_29_gram1119_run0 := by decide +kernel

private theorem box27686_29_gram1119_run : box27686_29_gram1117_right.bind (run row27686Orientation.signs 12 0x987387a19871974087a3a3414031a321a4714371a2717031) = box27686_29_gram1119_run0 :=
  box27686_29_gram1119_run0_eq

def box27686_29_gram1119 : Tree 12 := .close 12 0x987387a19871974087a3a3414031a321a4714371a2717031
private theorem box27686_29_gram1119_checked : box27686_29_gram1119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1117_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1119_run (by decide +kernel)

def box27686_29_gram1117 : Tree 12 := .split 10 0x437242a1a471a271a25132102130321021303271 1 7 (-131428998208618) box27686_29_gram1118 box27686_29_gram1119
private theorem box27686_29_gram1117_checked : box27686_29_gram1117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1113_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1117_run box27686_29_gram1117_left_eq box27686_29_gram1117_right_eq box27686_29_gram1118_checked box27686_29_gram1119_checked

def box27686_29_gram1113 : Tree 12 := .split 0 0x0 3 7 (40997537522698) box27686_29_gram1114 box27686_29_gram1117
private theorem box27686_29_gram1113_checked : box27686_29_gram1113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1109_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1113_run box27686_29_gram1113_left_eq box27686_29_gram1113_right_eq box27686_29_gram1114_checked box27686_29_gram1117_checked

def box27686_29_gram1109 : Tree 12 := .split 2 0x97417031 1 10 (51827411798673) box27686_29_gram1110 box27686_29_gram1113
private theorem box27686_29_gram1109_checked : box27686_29_gram1109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1107_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1109_run box27686_29_gram1109_left_eq box27686_29_gram1109_right_eq box27686_29_gram1110_checked box27686_29_gram1113_checked

def box27686_29_gram1107 : Tree 12 := .split 1 0x9173 1 7 (-146591000919795) box27686_29_gram1108 box27686_29_gram1109
private theorem box27686_29_gram1107_checked : box27686_29_gram1107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1106_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1107_run box27686_29_gram1107_left_eq box27686_29_gram1107_right_eq box27686_29_gram1108_checked box27686_29_gram1109_checked

private def box27686_29_gram1120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1106_right.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_29_gram1120_run0 : Option (Grid 12) := box27686_29_gram1120_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1120_run0_eq : (box27686_29_gram1106_right.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_29_gram1120_run0 := by decide +kernel

private theorem box27686_29_gram1120_run : box27686_29_gram1106_right.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_29_gram1120_run0 :=
  box27686_29_gram1120_run0_eq

def box27686_29_gram1120 : Tree 12 := .close 3 0x321021733271
private theorem box27686_29_gram1120_checked : box27686_29_gram1120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1106_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1120_run (by decide +kernel)

def box27686_29_gram1106 : Tree 12 := .split 0 0x0 3 7 (60613507004387) box27686_29_gram1107 box27686_29_gram1120
private theorem box27686_29_gram1106_checked : box27686_29_gram1106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1105_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1106_run box27686_29_gram1106_left_eq box27686_29_gram1106_right_eq box27686_29_gram1107_checked box27686_29_gram1120_checked

private theorem box27686_29_gram1121_run : box27686_29_gram1105_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1105_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1105_right

private def box27686_29_gram1121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1105_right 0 0 3 7 (60613507004387) false).map Grid.toRows)
private def box27686_29_gram1121_left : Option (Grid 12) := box27686_29_gram1121_leftRows.map Grid.ofRows
private theorem box27686_29_gram1121_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1105_right 0 0 3 7 (60613507004387) false = box27686_29_gram1121_left := by decide +kernel

private def box27686_29_gram1121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1105_right 0 0 3 7 (60613507004387) true).map Grid.toRows)
private def box27686_29_gram1121_right : Option (Grid 12) := box27686_29_gram1121_rightRows.map Grid.ofRows
private theorem box27686_29_gram1121_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1105_right 0 0 3 7 (60613507004387) true = box27686_29_gram1121_right := by decide +kernel

private theorem box27686_29_gram1122_run : box27686_29_gram1121_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1121_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1121_left

private def box27686_29_gram1122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1121_left 0 0 1 7 (-146591000919795) false).map Grid.toRows)
private def box27686_29_gram1122_left : Option (Grid 12) := box27686_29_gram1122_leftRows.map Grid.ofRows
private theorem box27686_29_gram1122_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1121_left 0 0 1 7 (-146591000919795) false = box27686_29_gram1122_left := by decide +kernel

private def box27686_29_gram1122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1121_left 0 0 1 7 (-146591000919795) true).map Grid.toRows)
private def box27686_29_gram1122_right : Option (Grid 12) := box27686_29_gram1122_rightRows.map Grid.ofRows
private theorem box27686_29_gram1122_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1121_left 0 0 1 7 (-146591000919795) true = box27686_29_gram1122_right := by decide +kernel

private def box27686_29_gram1123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1122_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_29_gram1123_run0 : Option (Grid 12) := box27686_29_gram1123_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1123_run0_eq : (box27686_29_gram1122_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_29_gram1123_run0 := by decide +kernel

private theorem box27686_29_gram1123_run : box27686_29_gram1122_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_29_gram1123_run0 :=
  box27686_29_gram1123_run0_eq

def box27686_29_gram1123 : Tree 12 := .close 1 0x3271
private theorem box27686_29_gram1123_checked : box27686_29_gram1123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1122_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1123_run (by decide +kernel)

private def box27686_29_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1122_right.bind (run row27686Orientation.signs 2 0xa4719741))).map Grid.toRows)
private def box27686_29_gram1124_run0 : Option (Grid 12) := box27686_29_gram1124_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1124_run0_eq : (box27686_29_gram1122_right.bind (run row27686Orientation.signs 2 0xa4719741)) = box27686_29_gram1124_run0 := by decide +kernel

private theorem box27686_29_gram1124_run : box27686_29_gram1122_right.bind (run row27686Orientation.signs 2 0xa4719741) = box27686_29_gram1124_run0 :=
  box27686_29_gram1124_run0_eq

private def box27686_29_gram1124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1124_run0 0 0 1 10 (96827986068339) false).map Grid.toRows)
private def box27686_29_gram1124_left : Option (Grid 12) := box27686_29_gram1124_leftRows.map Grid.ofRows
private theorem box27686_29_gram1124_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1124_run0 0 0 1 10 (96827986068339) false = box27686_29_gram1124_left := by decide +kernel

private def box27686_29_gram1124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1124_run0 0 0 1 10 (96827986068339) true).map Grid.toRows)
private def box27686_29_gram1124_right : Option (Grid 12) := box27686_29_gram1124_rightRows.map Grid.ofRows
private theorem box27686_29_gram1124_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1124_run0 0 0 1 10 (96827986068339) true = box27686_29_gram1124_right := by decide +kernel

private def box27686_29_gram1125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1124_left.bind (run row27686Orientation.signs 2 0x435154a1))).map Grid.toRows)
private def box27686_29_gram1125_run0 : Option (Grid 12) := box27686_29_gram1125_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1125_run0_eq : (box27686_29_gram1124_left.bind (run row27686Orientation.signs 2 0x435154a1)) = box27686_29_gram1125_run0 := by decide +kernel

private theorem box27686_29_gram1125_run : box27686_29_gram1124_left.bind (run row27686Orientation.signs 2 0x435154a1) = box27686_29_gram1125_run0 :=
  box27686_29_gram1125_run0_eq

private def box27686_29_gram1125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1125_run0 0 0 3 7 (40997537522698) false).map Grid.toRows)
private def box27686_29_gram1125_left : Option (Grid 12) := box27686_29_gram1125_leftRows.map Grid.ofRows
private theorem box27686_29_gram1125_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1125_run0 0 0 3 7 (40997537522698) false = box27686_29_gram1125_left := by decide +kernel

private def box27686_29_gram1125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1125_run0 0 0 3 7 (40997537522698) true).map Grid.toRows)
private def box27686_29_gram1125_right : Option (Grid 12) := box27686_29_gram1125_rightRows.map Grid.ofRows
private theorem box27686_29_gram1125_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1125_run0 0 0 3 7 (40997537522698) true = box27686_29_gram1125_right := by decide +kernel

private theorem box27686_29_gram1126_run : box27686_29_gram1125_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1125_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1125_left

private def box27686_29_gram1126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1125_left 0 0 1 7 (-132082048294496) false).map Grid.toRows)
private def box27686_29_gram1126_left : Option (Grid 12) := box27686_29_gram1126_leftRows.map Grid.ofRows
private theorem box27686_29_gram1126_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1125_left 0 0 1 7 (-132082048294496) false = box27686_29_gram1126_left := by decide +kernel

private def box27686_29_gram1126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1125_left 0 0 1 7 (-132082048294496) true).map Grid.toRows)
private def box27686_29_gram1126_right : Option (Grid 12) := box27686_29_gram1126_rightRows.map Grid.ofRows
private theorem box27686_29_gram1126_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1125_left 0 0 1 7 (-132082048294496) true = box27686_29_gram1126_right := by decide +kernel

private def box27686_29_gram1127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1126_left.bind (run row27686Orientation.signs 24 0xa983a3219870a9402130321087a380a3a273a0739073a271a051a941a341403197402130507375a1a471437132717031))).map Grid.toRows)
private def box27686_29_gram1127_run0 : Option (Grid 12) := box27686_29_gram1127_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1127_run0_eq : (box27686_29_gram1126_left.bind (run row27686Orientation.signs 24 0xa983a3219870a9402130321087a380a3a273a0739073a271a051a941a341403197402130507375a1a471437132717031)) = box27686_29_gram1127_run0 := by decide +kernel

private theorem box27686_29_gram1127_run : box27686_29_gram1126_left.bind (run row27686Orientation.signs 24 0xa983a3219870a9402130321087a380a3a273a0739073a271a051a941a341403197402130507375a1a471437132717031) = box27686_29_gram1127_run0 :=
  box27686_29_gram1127_run0_eq

def box27686_29_gram1127 : Tree 12 := .close 24 0xa983a3219870a9402130321087a380a3a273a0739073a271a051a941a341403197402130507375a1a471437132717031
private theorem box27686_29_gram1127_checked : box27686_29_gram1127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1126_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1127_run (by decide +kernel)

private def box27686_29_gram1128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1126_right.bind (run row27686Orientation.signs 12 0x9783987387a19870974087a380a3a073a341403143717031))).map Grid.toRows)
private def box27686_29_gram1128_run0 : Option (Grid 12) := box27686_29_gram1128_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1128_run0_eq : (box27686_29_gram1126_right.bind (run row27686Orientation.signs 12 0x9783987387a19870974087a380a3a073a341403143717031)) = box27686_29_gram1128_run0 := by decide +kernel

private theorem box27686_29_gram1128_run : box27686_29_gram1126_right.bind (run row27686Orientation.signs 12 0x9783987387a19870974087a380a3a073a341403143717031) = box27686_29_gram1128_run0 :=
  box27686_29_gram1128_run0_eq

def box27686_29_gram1128 : Tree 12 := .close 12 0x9783987387a19870974087a380a3a073a341403143717031
private theorem box27686_29_gram1128_checked : box27686_29_gram1128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1126_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1128_run (by decide +kernel)

def box27686_29_gram1126 : Tree 12 := .split 0 0x0 1 7 (-132082048294496) box27686_29_gram1127 box27686_29_gram1128
private theorem box27686_29_gram1126_checked : box27686_29_gram1126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1125_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1126_run box27686_29_gram1126_left_eq box27686_29_gram1126_right_eq box27686_29_gram1127_checked box27686_29_gram1128_checked

private def box27686_29_gram1129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1125_right.bind (run row27686Orientation.signs 29 0x827387a3a321a273a271a341a32121303210a273a471a2714351a341a321a273713254a1a471a341213032107132213032102130321021303271))).map Grid.toRows)
private def box27686_29_gram1129_run0 : Option (Grid 12) := box27686_29_gram1129_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1129_run0_eq : (box27686_29_gram1125_right.bind (run row27686Orientation.signs 29 0x827387a3a321a273a271a341a32121303210a273a471a2714351a341a321a273713254a1a471a341213032107132213032102130321021303271)) = box27686_29_gram1129_run0 := by decide +kernel

private theorem box27686_29_gram1129_run : box27686_29_gram1125_right.bind (run row27686Orientation.signs 29 0x827387a3a321a273a271a341a32121303210a273a471a2714351a341a321a273713254a1a471a341213032107132213032102130321021303271) = box27686_29_gram1129_run0 :=
  box27686_29_gram1129_run0_eq

private def box27686_29_gram1129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1129_run0 0 0 1 7 (-131428998208618) false).map Grid.toRows)
private def box27686_29_gram1129_left : Option (Grid 12) := box27686_29_gram1129_leftRows.map Grid.ofRows
private theorem box27686_29_gram1129_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1129_run0 0 0 1 7 (-131428998208618) false = box27686_29_gram1129_left := by decide +kernel

private def box27686_29_gram1129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1129_run0 0 0 1 7 (-131428998208618) true).map Grid.toRows)
private def box27686_29_gram1129_right : Option (Grid 12) := box27686_29_gram1129_rightRows.map Grid.ofRows
private theorem box27686_29_gram1129_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1129_run0 0 0 1 7 (-131428998208618) true = box27686_29_gram1129_right := by decide +kernel

private def box27686_29_gram1130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1129_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_29_gram1130_run0 : Option (Grid 12) := box27686_29_gram1130_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1130_run0_eq : (box27686_29_gram1129_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_29_gram1130_run0 := by decide +kernel

private theorem box27686_29_gram1130_run : box27686_29_gram1129_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_29_gram1130_run0 :=
  box27686_29_gram1130_run0_eq

def box27686_29_gram1130 : Tree 12 := .close 1 0x3271
private theorem box27686_29_gram1130_checked : box27686_29_gram1130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1129_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1130_run (by decide +kernel)

private def box27686_29_gram1131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1129_right.bind (run row27686Orientation.signs 14 0x9074978387a140318721987097408073873282a14371a27197417031))).map Grid.toRows)
private def box27686_29_gram1131_run0 : Option (Grid 12) := box27686_29_gram1131_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1131_run0_eq : (box27686_29_gram1129_right.bind (run row27686Orientation.signs 14 0x9074978387a140318721987097408073873282a14371a27197417031)) = box27686_29_gram1131_run0 := by decide +kernel

private theorem box27686_29_gram1131_run : box27686_29_gram1129_right.bind (run row27686Orientation.signs 14 0x9074978387a140318721987097408073873282a14371a27197417031) = box27686_29_gram1131_run0 :=
  box27686_29_gram1131_run0_eq

def box27686_29_gram1131 : Tree 12 := .close 14 0x9074978387a140318721987097408073873282a14371a27197417031
private theorem box27686_29_gram1131_checked : box27686_29_gram1131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1129_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1131_run (by decide +kernel)

def box27686_29_gram1129 : Tree 12 := .split 29 0x827387a3a321a273a271a341a32121303210a273a471a2714351a341a321a273713254a1a471a341213032107132213032102130321021303271 1 7 (-131428998208618) box27686_29_gram1130 box27686_29_gram1131
private theorem box27686_29_gram1129_checked : box27686_29_gram1129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1125_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1129_run box27686_29_gram1129_left_eq box27686_29_gram1129_right_eq box27686_29_gram1130_checked box27686_29_gram1131_checked

def box27686_29_gram1125 : Tree 12 := .split 2 0x435154a1 3 7 (40997537522698) box27686_29_gram1126 box27686_29_gram1129
private theorem box27686_29_gram1125_checked : box27686_29_gram1125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1124_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1125_run box27686_29_gram1125_left_eq box27686_29_gram1125_right_eq box27686_29_gram1126_checked box27686_29_gram1129_checked

private def box27686_29_gram1132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1124_right.bind (run row27686Orientation.signs 5 0x435175a154a1a471a941))).map Grid.toRows)
private def box27686_29_gram1132_run0 : Option (Grid 12) := box27686_29_gram1132_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1132_run0_eq : (box27686_29_gram1124_right.bind (run row27686Orientation.signs 5 0x435175a154a1a471a941)) = box27686_29_gram1132_run0 := by decide +kernel

private theorem box27686_29_gram1132_run : box27686_29_gram1124_right.bind (run row27686Orientation.signs 5 0x435175a154a1a471a941) = box27686_29_gram1132_run0 :=
  box27686_29_gram1132_run0_eq

private def box27686_29_gram1132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1132_run0 0 0 3 7 (40997537522698) false).map Grid.toRows)
private def box27686_29_gram1132_left : Option (Grid 12) := box27686_29_gram1132_leftRows.map Grid.ofRows
private theorem box27686_29_gram1132_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1132_run0 0 0 3 7 (40997537522698) false = box27686_29_gram1132_left := by decide +kernel

private def box27686_29_gram1132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1132_run0 0 0 3 7 (40997537522698) true).map Grid.toRows)
private def box27686_29_gram1132_right : Option (Grid 12) := box27686_29_gram1132_rightRows.map Grid.ofRows
private theorem box27686_29_gram1132_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1132_run0 0 0 3 7 (40997537522698) true = box27686_29_gram1132_right := by decide +kernel

private def box27686_29_gram1133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1132_left.bind (run row27686Orientation.signs 6 0xa051a3414031507343717031))).map Grid.toRows)
private def box27686_29_gram1133_run0 : Option (Grid 12) := box27686_29_gram1133_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1133_run0_eq : (box27686_29_gram1132_left.bind (run row27686Orientation.signs 6 0xa051a3414031507343717031)) = box27686_29_gram1133_run0 := by decide +kernel

private theorem box27686_29_gram1133_run : box27686_29_gram1132_left.bind (run row27686Orientation.signs 6 0xa051a3414031507343717031) = box27686_29_gram1133_run0 :=
  box27686_29_gram1133_run0_eq

private def box27686_29_gram1133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1133_run0 0 0 1 7 (-132082048294496) false).map Grid.toRows)
private def box27686_29_gram1133_left : Option (Grid 12) := box27686_29_gram1133_leftRows.map Grid.ofRows
private theorem box27686_29_gram1133_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1133_run0 0 0 1 7 (-132082048294496) false = box27686_29_gram1133_left := by decide +kernel

private def box27686_29_gram1133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1133_run0 0 0 1 7 (-132082048294496) true).map Grid.toRows)
private def box27686_29_gram1133_right : Option (Grid 12) := box27686_29_gram1133_rightRows.map Grid.ofRows
private theorem box27686_29_gram1133_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1133_run0 0 0 1 7 (-132082048294496) true = box27686_29_gram1133_right := by decide +kernel

private def box27686_29_gram1134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1133_left.bind (run row27686Orientation.signs 30 0x9740973040a990a4a9839073a321987097402130321087a380a3a273a0739073a271a3414031a321974021303210a2732173a4714371a27132717031))).map Grid.toRows)
private def box27686_29_gram1134_run0 : Option (Grid 12) := box27686_29_gram1134_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1134_run0_eq : (box27686_29_gram1133_left.bind (run row27686Orientation.signs 30 0x9740973040a990a4a9839073a321987097402130321087a380a3a273a0739073a271a3414031a321974021303210a2732173a4714371a27132717031)) = box27686_29_gram1134_run0 := by decide +kernel

private theorem box27686_29_gram1134_run : box27686_29_gram1133_left.bind (run row27686Orientation.signs 30 0x9740973040a990a4a9839073a321987097402130321087a380a3a273a0739073a271a3414031a321974021303210a2732173a4714371a27132717031) = box27686_29_gram1134_run0 :=
  box27686_29_gram1134_run0_eq

def box27686_29_gram1134 : Tree 12 := .close 30 0x9740973040a990a4a9839073a321987097402130321087a380a3a273a0739073a271a3414031a321974021303210a2732173a4714371a27132717031
private theorem box27686_29_gram1134_checked : box27686_29_gram1134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1133_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1134_run (by decide +kernel)

private def box27686_29_gram1135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1133_right.bind (run row27686Orientation.signs 11 0xa094a9839870974087a380a3a073a3414031a4714371))).map Grid.toRows)
private def box27686_29_gram1135_run0 : Option (Grid 12) := box27686_29_gram1135_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1135_run0_eq : (box27686_29_gram1133_right.bind (run row27686Orientation.signs 11 0xa094a9839870974087a380a3a073a3414031a4714371)) = box27686_29_gram1135_run0 := by decide +kernel

private theorem box27686_29_gram1135_run : box27686_29_gram1133_right.bind (run row27686Orientation.signs 11 0xa094a9839870974087a380a3a073a3414031a4714371) = box27686_29_gram1135_run0 :=
  box27686_29_gram1135_run0_eq

def box27686_29_gram1135 : Tree 12 := .close 11 0xa094a9839870974087a380a3a073a3414031a4714371
private theorem box27686_29_gram1135_checked : box27686_29_gram1135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1133_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1135_run (by decide +kernel)

def box27686_29_gram1133 : Tree 12 := .split 6 0xa051a3414031507343717031 1 7 (-132082048294496) box27686_29_gram1134 box27686_29_gram1135
private theorem box27686_29_gram1133_checked : box27686_29_gram1133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1132_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1133_run box27686_29_gram1133_left_eq box27686_29_gram1133_right_eq box27686_29_gram1134_checked box27686_29_gram1135_checked

private def box27686_29_gram1136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1132_right.bind (run row27686Orientation.signs 21 0xa2737032a341a32121303210a27321303210a32121303210a05121303210917321735073437132717031))).map Grid.toRows)
private def box27686_29_gram1136_run0 : Option (Grid 12) := box27686_29_gram1136_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1136_run0_eq : (box27686_29_gram1132_right.bind (run row27686Orientation.signs 21 0xa2737032a341a32121303210a27321303210a32121303210a05121303210917321735073437132717031)) = box27686_29_gram1136_run0 := by decide +kernel

private theorem box27686_29_gram1136_run : box27686_29_gram1132_right.bind (run row27686Orientation.signs 21 0xa2737032a341a32121303210a27321303210a32121303210a05121303210917321735073437132717031) = box27686_29_gram1136_run0 :=
  box27686_29_gram1136_run0_eq

private def box27686_29_gram1136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1136_run0 0 0 1 7 (-131428998208618) false).map Grid.toRows)
private def box27686_29_gram1136_left : Option (Grid 12) := box27686_29_gram1136_leftRows.map Grid.ofRows
private theorem box27686_29_gram1136_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1136_run0 0 0 1 7 (-131428998208618) false = box27686_29_gram1136_left := by decide +kernel

private def box27686_29_gram1136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1136_run0 0 0 1 7 (-131428998208618) true).map Grid.toRows)
private def box27686_29_gram1136_right : Option (Grid 12) := box27686_29_gram1136_rightRows.map Grid.ofRows
private theorem box27686_29_gram1136_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1136_run0 0 0 1 7 (-131428998208618) true = box27686_29_gram1136_right := by decide +kernel

private def box27686_29_gram1137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1136_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_29_gram1137_run0 : Option (Grid 12) := box27686_29_gram1137_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1137_run0_eq : (box27686_29_gram1136_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_29_gram1137_run0 := by decide +kernel

private theorem box27686_29_gram1137_run : box27686_29_gram1136_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_29_gram1137_run0 :=
  box27686_29_gram1137_run0_eq

def box27686_29_gram1137 : Tree 12 := .close 1 0x3271
private theorem box27686_29_gram1137_checked : box27686_29_gram1137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1136_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1137_run (by decide +kernel)

private def box27686_29_gram1138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1136_right.bind (run row27686Orientation.signs 32 0xa84184a0a4908490983080a940a981a790a487a3879384938193a983987390738073a3414031a32198a0a4909870a940974087a3a983a273a073907380734351a3414031a3219870974087a3a273807354714351a3414031a32187a3a27375a154a1a4714371a27187317031a321))).map Grid.toRows)
private def box27686_29_gram1138_run0 : Option (Grid 12) := box27686_29_gram1138_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1138_run0_eq : (box27686_29_gram1136_right.bind (run row27686Orientation.signs 32 0xa84184a0a4908490983080a940a981a790a487a3879384938193a983987390738073a3414031a32198a0a4909870a940974087a3a983a273a073907380734351a3414031a3219870974087a3a273807354714351a3414031a32187a3a27375a154a1a4714371a27187317031a321)) = box27686_29_gram1138_run0 := by decide +kernel

private def box27686_29_gram1138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1138_run0.bind (run row27686Orientation.signs 23 0xa84184a0a4908490983080a940a981a790a487a3879384938193a983987390738073a3414031a32198a0a4909870))).map Grid.toRows)
private def box27686_29_gram1138_run32 : Option (Grid 12) := box27686_29_gram1138_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1138_run32_eq : (box27686_29_gram1138_run0.bind (run row27686Orientation.signs 23 0xa84184a0a4908490983080a940a981a790a487a3879384938193a983987390738073a3414031a32198a0a4909870)) = box27686_29_gram1138_run32 := by decide +kernel

private theorem box27686_29_gram1138_run : box27686_29_gram1136_right.bind (run row27686Orientation.signs 55 0xa84184a0a4908490983080a940a981a790a487a3879384938193a983987390738073a3414031a32198a0a4909870a940974087a3a983a273a073907380734351a3414031a3219870974087a3a273807354714351a3414031a32187a3a27375a154a1a4714371a27187317031a321) = box27686_29_gram1138_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xa84184a0a4908490983080a940a981a790a487a3879384938193a983987390738073a3414031a32198a0a4909870a940974087a3a983a273a073907380734351a3414031a3219870974087a3a273807354714351a3414031a32187a3a27375a154a1a4714371a27187317031a321 box27686_29_gram1138_run0_eq (box27686_29_gram1138_run32_eq)

def box27686_29_gram1138 : Tree 12 := .close 55 0xa84184a0a4908490983080a940a981a790a487a3879384938193a983987390738073a3414031a32198a0a4909870a940974087a3a983a273a073907380734351a3414031a3219870974087a3a273807354714351a3414031a32187a3a27375a154a1a4714371a27187317031a321
private theorem box27686_29_gram1138_checked : box27686_29_gram1138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1136_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1138_run (by decide +kernel)

def box27686_29_gram1136 : Tree 12 := .split 21 0xa2737032a341a32121303210a27321303210a32121303210a05121303210917321735073437132717031 1 7 (-131428998208618) box27686_29_gram1137 box27686_29_gram1138
private theorem box27686_29_gram1136_checked : box27686_29_gram1136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1132_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1136_run box27686_29_gram1136_left_eq box27686_29_gram1136_right_eq box27686_29_gram1137_checked box27686_29_gram1138_checked

def box27686_29_gram1132 : Tree 12 := .split 5 0x435175a154a1a471a941 3 7 (40997537522698) box27686_29_gram1133 box27686_29_gram1136
private theorem box27686_29_gram1132_checked : box27686_29_gram1132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1124_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1132_run box27686_29_gram1132_left_eq box27686_29_gram1132_right_eq box27686_29_gram1133_checked box27686_29_gram1136_checked

def box27686_29_gram1124 : Tree 12 := .split 2 0xa4719741 1 10 (96827986068339) box27686_29_gram1125 box27686_29_gram1132
private theorem box27686_29_gram1124_checked : box27686_29_gram1124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1122_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1124_run box27686_29_gram1124_left_eq box27686_29_gram1124_right_eq box27686_29_gram1125_checked box27686_29_gram1132_checked

def box27686_29_gram1122 : Tree 12 := .split 0 0x0 1 7 (-146591000919795) box27686_29_gram1123 box27686_29_gram1124
private theorem box27686_29_gram1122_checked : box27686_29_gram1122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1121_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1122_run box27686_29_gram1122_left_eq box27686_29_gram1122_right_eq box27686_29_gram1123_checked box27686_29_gram1124_checked

private def box27686_29_gram1139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1121_right.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_29_gram1139_run0 : Option (Grid 12) := box27686_29_gram1139_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1139_run0_eq : (box27686_29_gram1121_right.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_29_gram1139_run0 := by decide +kernel

private theorem box27686_29_gram1139_run : box27686_29_gram1121_right.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_29_gram1139_run0 :=
  box27686_29_gram1139_run0_eq

def box27686_29_gram1139 : Tree 12 := .close 3 0x321021733271
private theorem box27686_29_gram1139_checked : box27686_29_gram1139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1121_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1139_run (by decide +kernel)

def box27686_29_gram1121 : Tree 12 := .split 0 0x0 3 7 (60613507004387) box27686_29_gram1122 box27686_29_gram1139
private theorem box27686_29_gram1121_checked : box27686_29_gram1121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1105_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1121_run box27686_29_gram1121_left_eq box27686_29_gram1121_right_eq box27686_29_gram1122_checked box27686_29_gram1139_checked

def box27686_29_gram1105 : Tree 12 := .split 9 0x32109230213032102130321021a791743271 1 10 (74327698933506) box27686_29_gram1106 box27686_29_gram1121
theorem box27686_29_gram1105_checked : box27686_29_gram1105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1104_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1105_run box27686_29_gram1105_left_eq box27686_29_gram1105_right_eq box27686_29_gram1106_checked box27686_29_gram1121_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
