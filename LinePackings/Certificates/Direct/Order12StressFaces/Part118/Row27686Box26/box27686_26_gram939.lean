module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram938_left.bind (run row27686Orientation.signs 7 0x3210213032109230213091743271))).map Grid.toRows)
private def box27686_26_gram939_run0 : Option (Grid 12) := box27686_26_gram939_run0Rows.map Grid.ofRows
private theorem box27686_26_gram939_run0_eq : (box27686_26_gram938_left.bind (run row27686Orientation.signs 7 0x3210213032109230213091743271)) = box27686_26_gram939_run0 := by decide +kernel

private theorem box27686_26_gram939_run : box27686_26_gram938_left.bind (run row27686Orientation.signs 7 0x3210213032109230213091743271) = box27686_26_gram939_run0 :=
  box27686_26_gram939_run0_eq

private def box27686_26_gram939_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram939_run0 0 0 1 10 (72955536047272) false).map Grid.toRows)
private def box27686_26_gram939_left : Option (Grid 12) := box27686_26_gram939_leftRows.map Grid.ofRows
private theorem box27686_26_gram939_left_eq : splitChild? row27686Orientation.signs box27686_26_gram939_run0 0 0 1 10 (72955536047272) false = box27686_26_gram939_left := by decide +kernel

private def box27686_26_gram939_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram939_run0 0 0 1 10 (72955536047272) true).map Grid.toRows)
private def box27686_26_gram939_right : Option (Grid 12) := box27686_26_gram939_rightRows.map Grid.ofRows
private theorem box27686_26_gram939_right_eq : splitChild? row27686Orientation.signs box27686_26_gram939_run0 0 0 1 10 (72955536047272) true = box27686_26_gram939_right := by decide +kernel

private theorem box27686_26_gram940_run : box27686_26_gram939_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram939_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram939_left

private def box27686_26_gram940_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram939_left 0 0 3 7 (63964727181486) false).map Grid.toRows)
private def box27686_26_gram940_left : Option (Grid 12) := box27686_26_gram940_leftRows.map Grid.ofRows
private theorem box27686_26_gram940_left_eq : splitChild? row27686Orientation.signs box27686_26_gram939_left 0 0 3 7 (63964727181486) false = box27686_26_gram940_left := by decide +kernel

private def box27686_26_gram940_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram939_left 0 0 3 7 (63964727181486) true).map Grid.toRows)
private def box27686_26_gram940_right : Option (Grid 12) := box27686_26_gram940_rightRows.map Grid.ofRows
private theorem box27686_26_gram940_right_eq : splitChild? row27686Orientation.signs box27686_26_gram939_left 0 0 3 7 (63964727181486) true = box27686_26_gram940_right := by decide +kernel

private theorem box27686_26_gram941_run : box27686_26_gram940_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram940_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram940_left

private def box27686_26_gram941_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram940_left 0 0 1 7 (-148529642901054) false).map Grid.toRows)
private def box27686_26_gram941_left : Option (Grid 12) := box27686_26_gram941_leftRows.map Grid.ofRows
private theorem box27686_26_gram941_left_eq : splitChild? row27686Orientation.signs box27686_26_gram940_left 0 0 1 7 (-148529642901054) false = box27686_26_gram941_left := by decide +kernel

private def box27686_26_gram941_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram940_left 0 0 1 7 (-148529642901054) true).map Grid.toRows)
private def box27686_26_gram941_right : Option (Grid 12) := box27686_26_gram941_rightRows.map Grid.ofRows
private theorem box27686_26_gram941_right_eq : splitChild? row27686Orientation.signs box27686_26_gram940_left 0 0 1 7 (-148529642901054) true = box27686_26_gram941_right := by decide +kernel

private def box27686_26_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram941_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_26_gram942_run0 : Option (Grid 12) := box27686_26_gram942_run0Rows.map Grid.ofRows
private theorem box27686_26_gram942_run0_eq : (box27686_26_gram941_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_26_gram942_run0 := by decide +kernel

private theorem box27686_26_gram942_run : box27686_26_gram941_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_26_gram942_run0 :=
  box27686_26_gram942_run0_eq

def box27686_26_gram942 : Tree 12 := .close 1 0x3271
private theorem box27686_26_gram942_checked : box27686_26_gram942.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram941_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram942_run (by decide +kernel)

private def box27686_26_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram941_right.bind (run row27686Orientation.signs 2 0x97417031))).map Grid.toRows)
private def box27686_26_gram943_run0 : Option (Grid 12) := box27686_26_gram943_run0Rows.map Grid.ofRows
private theorem box27686_26_gram943_run0_eq : (box27686_26_gram941_right.bind (run row27686Orientation.signs 2 0x97417031)) = box27686_26_gram943_run0 := by decide +kernel

private theorem box27686_26_gram943_run : box27686_26_gram941_right.bind (run row27686Orientation.signs 2 0x97417031) = box27686_26_gram943_run0 :=
  box27686_26_gram943_run0_eq

private def box27686_26_gram943_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram943_run0 0 0 1 10 (50318914074800) false).map Grid.toRows)
private def box27686_26_gram943_left : Option (Grid 12) := box27686_26_gram943_leftRows.map Grid.ofRows
private theorem box27686_26_gram943_left_eq : splitChild? row27686Orientation.signs box27686_26_gram943_run0 0 0 1 10 (50318914074800) false = box27686_26_gram943_left := by decide +kernel

private def box27686_26_gram943_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram943_run0 0 0 1 10 (50318914074800) true).map Grid.toRows)
private def box27686_26_gram943_right : Option (Grid 12) := box27686_26_gram943_rightRows.map Grid.ofRows
private theorem box27686_26_gram943_right_eq : splitChild? row27686Orientation.signs box27686_26_gram943_run0 0 0 1 10 (50318914074800) true = box27686_26_gram943_right := by decide +kernel

private def box27686_26_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram943_left.bind (run row27686Orientation.signs 11 0x61a5a6757653637063206072765275a154a152a1a271))).map Grid.toRows)
private def box27686_26_gram944_run0 : Option (Grid 12) := box27686_26_gram944_run0Rows.map Grid.ofRows
private theorem box27686_26_gram944_run0_eq : (box27686_26_gram943_left.bind (run row27686Orientation.signs 11 0x61a5a6757653637063206072765275a154a152a1a271)) = box27686_26_gram944_run0 := by decide +kernel

private theorem box27686_26_gram944_run : box27686_26_gram943_left.bind (run row27686Orientation.signs 11 0x61a5a6757653637063206072765275a154a152a1a271) = box27686_26_gram944_run0 :=
  box27686_26_gram944_run0_eq

private def box27686_26_gram944_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram944_run0 0 0 3 7 (42035904762401) false).map Grid.toRows)
private def box27686_26_gram944_left : Option (Grid 12) := box27686_26_gram944_leftRows.map Grid.ofRows
private theorem box27686_26_gram944_left_eq : splitChild? row27686Orientation.signs box27686_26_gram944_run0 0 0 3 7 (42035904762401) false = box27686_26_gram944_left := by decide +kernel

private def box27686_26_gram944_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram944_run0 0 0 3 7 (42035904762401) true).map Grid.toRows)
private def box27686_26_gram944_right : Option (Grid 12) := box27686_26_gram944_rightRows.map Grid.ofRows
private theorem box27686_26_gram944_right_eq : splitChild? row27686Orientation.signs box27686_26_gram944_run0 0 0 3 7 (42035904762401) true = box27686_26_gram944_right := by decide +kernel

private def box27686_26_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram944_left.bind (run row27686Orientation.signs 16 0x437664a576536451637061a5a675637561737563765363706375a47154717031))).map Grid.toRows)
private def box27686_26_gram945_run0 : Option (Grid 12) := box27686_26_gram945_run0Rows.map Grid.ofRows
private theorem box27686_26_gram945_run0_eq : (box27686_26_gram944_left.bind (run row27686Orientation.signs 16 0x437664a576536451637061a5a675637561737563765363706375a47154717031)) = box27686_26_gram945_run0 := by decide +kernel

private theorem box27686_26_gram945_run : box27686_26_gram944_left.bind (run row27686Orientation.signs 16 0x437664a576536451637061a5a675637561737563765363706375a47154717031) = box27686_26_gram945_run0 :=
  box27686_26_gram945_run0_eq

private def box27686_26_gram945_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram945_run0 0 0 1 7 (-132497365400612) false).map Grid.toRows)
private def box27686_26_gram945_left : Option (Grid 12) := box27686_26_gram945_leftRows.map Grid.ofRows
private theorem box27686_26_gram945_left_eq : splitChild? row27686Orientation.signs box27686_26_gram945_run0 0 0 1 7 (-132497365400612) false = box27686_26_gram945_left := by decide +kernel

private def box27686_26_gram945_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram945_run0 0 0 1 7 (-132497365400612) true).map Grid.toRows)
private def box27686_26_gram945_right : Option (Grid 12) := box27686_26_gram945_rightRows.map Grid.ofRows
private theorem box27686_26_gram945_right_eq : splitChild? row27686Orientation.signs box27686_26_gram945_run0 0 0 1 7 (-132497365400612) true = box27686_26_gram945_right := by decide +kernel

private def box27686_26_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram945_left.bind (run row27686Orientation.signs 24 0x987387a29852853282a152a1a2718261a251954192319740823021303210927661a5a67591736173217375a132717031))).map Grid.toRows)
private def box27686_26_gram946_run0 : Option (Grid 12) := box27686_26_gram946_run0Rows.map Grid.ofRows
private theorem box27686_26_gram946_run0_eq : (box27686_26_gram945_left.bind (run row27686Orientation.signs 24 0x987387a29852853282a152a1a2718261a251954192319740823021303210927661a5a67591736173217375a132717031)) = box27686_26_gram946_run0 := by decide +kernel

private theorem box27686_26_gram946_run : box27686_26_gram945_left.bind (run row27686Orientation.signs 24 0x987387a29852853282a152a1a2718261a251954192319740823021303210927661a5a67591736173217375a132717031) = box27686_26_gram946_run0 :=
  box27686_26_gram946_run0_eq

def box27686_26_gram946 : Tree 12 := .close 24 0x987387a29852853282a152a1a2718261a251954192319740823021303210927661a5a67591736173217375a132717031
private theorem box27686_26_gram946_checked : box27686_26_gram946.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram945_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram946_run (by decide +kernel)

private def box27686_26_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram945_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a380a3a083a073a34140314371))).map Grid.toRows)
private def box27686_26_gram947_run0 : Option (Grid 12) := box27686_26_gram947_run0Rows.map Grid.ofRows
private theorem box27686_26_gram947_run0_eq : (box27686_26_gram945_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a380a3a083a073a34140314371)) = box27686_26_gram947_run0 := by decide +kernel

private theorem box27686_26_gram947_run : box27686_26_gram945_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a380a3a083a073a34140314371) = box27686_26_gram947_run0 :=
  box27686_26_gram947_run0_eq

def box27686_26_gram947 : Tree 12 := .close 11 0x987387a19870974087a380a3a083a073a34140314371
private theorem box27686_26_gram947_checked : box27686_26_gram947.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram945_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram947_run (by decide +kernel)

def box27686_26_gram945 : Tree 12 := .split 16 0x437664a576536451637061a5a675637561737563765363706375a47154717031 1 7 (-132497365400612) box27686_26_gram946 box27686_26_gram947
private theorem box27686_26_gram945_checked : box27686_26_gram945.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram944_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram945_run box27686_26_gram945_left_eq box27686_26_gram945_right_eq box27686_26_gram946_checked box27686_26_gram947_checked

private def box27686_26_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram944_right.bind (run row27686Orientation.signs 32 0x81748793849381939183987387a284724372985287328532813282a142a1a4714371a25142519741954192312130321071a57563826386a152a15471a271a6516321823021306320321061a5a675917361732173607375636371327170316370))).map Grid.toRows)
private def box27686_26_gram948_run0 : Option (Grid 12) := box27686_26_gram948_run0Rows.map Grid.ofRows
private theorem box27686_26_gram948_run0_eq : (box27686_26_gram944_right.bind (run row27686Orientation.signs 32 0x81748793849381939183987387a284724372985287328532813282a142a1a4714371a25142519741954192312130321071a57563826386a152a15471a271a6516321823021306320321061a5a675917361732173607375636371327170316370)) = box27686_26_gram948_run0 := by decide +kernel

private def box27686_26_gram948_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram948_run0.bind (run row27686Orientation.signs 16 0x81748793849381939183987387a284724372985287328532813282a142a1a471))).map Grid.toRows)
private def box27686_26_gram948_run32 : Option (Grid 12) := box27686_26_gram948_run32Rows.map Grid.ofRows
private theorem box27686_26_gram948_run32_eq : (box27686_26_gram948_run0.bind (run row27686Orientation.signs 16 0x81748793849381939183987387a284724372985287328532813282a142a1a471)) = box27686_26_gram948_run32 := by decide +kernel

private theorem box27686_26_gram948_run : box27686_26_gram944_right.bind (run row27686Orientation.signs 48 0x81748793849381939183987387a284724372985287328532813282a142a1a4714371a25142519741954192312130321071a57563826386a152a15471a271a6516321823021306320321061a5a675917361732173607375636371327170316370) = box27686_26_gram948_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x81748793849381939183987387a284724372985287328532813282a142a1a4714371a25142519741954192312130321071a57563826386a152a15471a271a6516321823021306320321061a5a675917361732173607375636371327170316370 box27686_26_gram948_run0_eq (box27686_26_gram948_run32_eq)

def box27686_26_gram948 : Tree 12 := .close 48 0x81748793849381939183987387a284724372985287328532813282a142a1a4714371a25142519741954192312130321071a57563826386a152a15471a271a6516321823021306320321061a5a675917361732173607375636371327170316370
private theorem box27686_26_gram948_checked : box27686_26_gram948.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram944_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram948_run (by decide +kernel)

def box27686_26_gram944 : Tree 12 := .split 11 0x61a5a6757653637063206072765275a154a152a1a271 3 7 (42035904762401) box27686_26_gram945 box27686_26_gram948
private theorem box27686_26_gram944_checked : box27686_26_gram944.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram943_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram944_run box27686_26_gram944_left_eq box27686_26_gram944_right_eq box27686_26_gram945_checked box27686_26_gram948_checked

private theorem box27686_26_gram949_run : box27686_26_gram943_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram943_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram943_right

private def box27686_26_gram949_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram943_right 0 0 3 7 (42035904762401) false).map Grid.toRows)
private def box27686_26_gram949_left : Option (Grid 12) := box27686_26_gram949_leftRows.map Grid.ofRows
private theorem box27686_26_gram949_left_eq : splitChild? row27686Orientation.signs box27686_26_gram943_right 0 0 3 7 (42035904762401) false = box27686_26_gram949_left := by decide +kernel

private def box27686_26_gram949_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram943_right 0 0 3 7 (42035904762401) true).map Grid.toRows)
private def box27686_26_gram949_right : Option (Grid 12) := box27686_26_gram949_rightRows.map Grid.ofRows
private theorem box27686_26_gram949_right_eq : splitChild? row27686Orientation.signs box27686_26_gram943_right 0 0 3 7 (42035904762401) true = box27686_26_gram949_right := by decide +kernel

private theorem box27686_26_gram950_run : box27686_26_gram949_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram949_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram949_left

private def box27686_26_gram950_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram949_left 0 0 1 7 (-133162140047801) false).map Grid.toRows)
private def box27686_26_gram950_left : Option (Grid 12) := box27686_26_gram950_leftRows.map Grid.ofRows
private theorem box27686_26_gram950_left_eq : splitChild? row27686Orientation.signs box27686_26_gram949_left 0 0 1 7 (-133162140047801) false = box27686_26_gram950_left := by decide +kernel

private def box27686_26_gram950_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram949_left 0 0 1 7 (-133162140047801) true).map Grid.toRows)
private def box27686_26_gram950_right : Option (Grid 12) := box27686_26_gram950_rightRows.map Grid.ofRows
private theorem box27686_26_gram950_right_eq : splitChild? row27686Orientation.signs box27686_26_gram949_left 0 0 1 7 (-133162140047801) true = box27686_26_gram950_right := by decide +kernel

private def box27686_26_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram950_left.bind (run row27686Orientation.signs 32 0x10a5a094a98390739871a3415031403153215021987097402130321087a380a3a07390734371a941a34140314370974021303210917491732173a471437132717031))).map Grid.toRows)
private def box27686_26_gram951_run0 : Option (Grid 12) := box27686_26_gram951_run0Rows.map Grid.ofRows
private theorem box27686_26_gram951_run0_eq : (box27686_26_gram950_left.bind (run row27686Orientation.signs 32 0x10a5a094a98390739871a3415031403153215021987097402130321087a380a3a07390734371a941a34140314370974021303210917491732173a471437132717031)) = box27686_26_gram951_run0 := by decide +kernel

private def box27686_26_gram951_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram951_run0.bind (run row27686Orientation.signs 1 0x10a5))).map Grid.toRows)
private def box27686_26_gram951_run32 : Option (Grid 12) := box27686_26_gram951_run32Rows.map Grid.ofRows
private theorem box27686_26_gram951_run32_eq : (box27686_26_gram951_run0.bind (run row27686Orientation.signs 1 0x10a5)) = box27686_26_gram951_run32 := by decide +kernel

private theorem box27686_26_gram951_run : box27686_26_gram950_left.bind (run row27686Orientation.signs 33 0x10a5a094a98390739871a3415031403153215021987097402130321087a380a3a07390734371a941a34140314370974021303210917491732173a471437132717031) = box27686_26_gram951_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x10a5a094a98390739871a3415031403153215021987097402130321087a380a3a07390734371a941a34140314370974021303210917491732173a471437132717031 box27686_26_gram951_run0_eq (box27686_26_gram951_run32_eq)

def box27686_26_gram951 : Tree 12 := .close 33 0x10a5a094a98390739871a3415031403153215021987097402130321087a380a3a07390734371a941a34140314370974021303210917491732173a471437132717031
private theorem box27686_26_gram951_checked : box27686_26_gram951.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram950_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram951_run (by decide +kernel)

private def box27686_26_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram950_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a3a341403143714370a4717031))).map Grid.toRows)
private def box27686_26_gram952_run0 : Option (Grid 12) := box27686_26_gram952_run0Rows.map Grid.ofRows
private theorem box27686_26_gram952_run0_eq : (box27686_26_gram950_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a3a341403143714370a4717031)) = box27686_26_gram952_run0 := by decide +kernel

private theorem box27686_26_gram952_run : box27686_26_gram950_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a3a341403143714370a4717031) = box27686_26_gram952_run0 :=
  box27686_26_gram952_run0_eq

def box27686_26_gram952 : Tree 12 := .close 11 0x987387a19870974087a3a341403143714370a4717031
private theorem box27686_26_gram952_checked : box27686_26_gram952.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram950_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram952_run (by decide +kernel)

def box27686_26_gram950 : Tree 12 := .split 0 0x0 1 7 (-133162140047801) box27686_26_gram951 box27686_26_gram952
private theorem box27686_26_gram950_checked : box27686_26_gram950.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram949_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram950_run box27686_26_gram950_left_eq box27686_26_gram950_right_eq box27686_26_gram951_checked box27686_26_gram952_checked

private def box27686_26_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram949_right.bind (run row27686Orientation.signs 8 0x42a1a47121303210a251213091733271))).map Grid.toRows)
private def box27686_26_gram953_run0 : Option (Grid 12) := box27686_26_gram953_run0Rows.map Grid.ofRows
private theorem box27686_26_gram953_run0_eq : (box27686_26_gram949_right.bind (run row27686Orientation.signs 8 0x42a1a47121303210a251213091733271)) = box27686_26_gram953_run0 := by decide +kernel

private theorem box27686_26_gram953_run : box27686_26_gram949_right.bind (run row27686Orientation.signs 8 0x42a1a47121303210a251213091733271) = box27686_26_gram953_run0 :=
  box27686_26_gram953_run0_eq

private def box27686_26_gram953_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram953_run0 0 0 1 7 (-131915289330375) false).map Grid.toRows)
private def box27686_26_gram953_left : Option (Grid 12) := box27686_26_gram953_leftRows.map Grid.ofRows
private theorem box27686_26_gram953_left_eq : splitChild? row27686Orientation.signs box27686_26_gram953_run0 0 0 1 7 (-131915289330375) false = box27686_26_gram953_left := by decide +kernel

private def box27686_26_gram953_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram953_run0 0 0 1 7 (-131915289330375) true).map Grid.toRows)
private def box27686_26_gram953_right : Option (Grid 12) := box27686_26_gram953_rightRows.map Grid.ofRows
private theorem box27686_26_gram953_right_eq : splitChild? row27686Orientation.signs box27686_26_gram953_run0 0 0 1 7 (-131915289330375) true = box27686_26_gram953_right := by decide +kernel

private def box27686_26_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram953_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_26_gram954_run0 : Option (Grid 12) := box27686_26_gram954_run0Rows.map Grid.ofRows
private theorem box27686_26_gram954_run0_eq : (box27686_26_gram953_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_26_gram954_run0 := by decide +kernel

private theorem box27686_26_gram954_run : box27686_26_gram953_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_26_gram954_run0 :=
  box27686_26_gram954_run0_eq

def box27686_26_gram954 : Tree 12 := .close 1 0x3271
private theorem box27686_26_gram954_checked : box27686_26_gram954.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram953_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram954_run (by decide +kernel)

private def box27686_26_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram953_right.bind (run row27686Orientation.signs 14 0x987387a19871974087a3a3414031a3214372a4714371a27142717031))).map Grid.toRows)
private def box27686_26_gram955_run0 : Option (Grid 12) := box27686_26_gram955_run0Rows.map Grid.ofRows
private theorem box27686_26_gram955_run0_eq : (box27686_26_gram953_right.bind (run row27686Orientation.signs 14 0x987387a19871974087a3a3414031a3214372a4714371a27142717031)) = box27686_26_gram955_run0 := by decide +kernel

private theorem box27686_26_gram955_run : box27686_26_gram953_right.bind (run row27686Orientation.signs 14 0x987387a19871974087a3a3414031a3214372a4714371a27142717031) = box27686_26_gram955_run0 :=
  box27686_26_gram955_run0_eq

def box27686_26_gram955 : Tree 12 := .close 14 0x987387a19871974087a3a3414031a3214372a4714371a27142717031
private theorem box27686_26_gram955_checked : box27686_26_gram955.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram953_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram955_run (by decide +kernel)

def box27686_26_gram953 : Tree 12 := .split 8 0x42a1a47121303210a251213091733271 1 7 (-131915289330375) box27686_26_gram954 box27686_26_gram955
private theorem box27686_26_gram953_checked : box27686_26_gram953.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram949_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram953_run box27686_26_gram953_left_eq box27686_26_gram953_right_eq box27686_26_gram954_checked box27686_26_gram955_checked

def box27686_26_gram949 : Tree 12 := .split 0 0x0 3 7 (42035904762401) box27686_26_gram950 box27686_26_gram953
private theorem box27686_26_gram949_checked : box27686_26_gram949.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram943_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram949_run box27686_26_gram949_left_eq box27686_26_gram949_right_eq box27686_26_gram950_checked box27686_26_gram953_checked

def box27686_26_gram943 : Tree 12 := .split 2 0x97417031 1 10 (50318914074800) box27686_26_gram944 box27686_26_gram949
private theorem box27686_26_gram943_checked : box27686_26_gram943.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram941_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram943_run box27686_26_gram943_left_eq box27686_26_gram943_right_eq box27686_26_gram944_checked box27686_26_gram949_checked

def box27686_26_gram941 : Tree 12 := .split 0 0x0 1 7 (-148529642901054) box27686_26_gram942 box27686_26_gram943
private theorem box27686_26_gram941_checked : box27686_26_gram941.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram940_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram941_run box27686_26_gram941_left_eq box27686_26_gram941_right_eq box27686_26_gram942_checked box27686_26_gram943_checked

private def box27686_26_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram940_right.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_26_gram956_run0 : Option (Grid 12) := box27686_26_gram956_run0Rows.map Grid.ofRows
private theorem box27686_26_gram956_run0_eq : (box27686_26_gram940_right.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_26_gram956_run0 := by decide +kernel

private theorem box27686_26_gram956_run : box27686_26_gram940_right.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_26_gram956_run0 :=
  box27686_26_gram956_run0_eq

def box27686_26_gram956 : Tree 12 := .close 3 0x321021733271
private theorem box27686_26_gram956_checked : box27686_26_gram956.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram940_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram956_run (by decide +kernel)

def box27686_26_gram940 : Tree 12 := .split 0 0x0 3 7 (63964727181486) box27686_26_gram941 box27686_26_gram956
private theorem box27686_26_gram940_checked : box27686_26_gram940.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram939_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram940_run box27686_26_gram940_left_eq box27686_26_gram940_right_eq box27686_26_gram941_checked box27686_26_gram956_checked

private theorem box27686_26_gram957_run : box27686_26_gram939_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram939_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram939_right

private def box27686_26_gram957_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram939_right 0 0 3 7 (63964727181486) false).map Grid.toRows)
private def box27686_26_gram957_left : Option (Grid 12) := box27686_26_gram957_leftRows.map Grid.ofRows
private theorem box27686_26_gram957_left_eq : splitChild? row27686Orientation.signs box27686_26_gram939_right 0 0 3 7 (63964727181486) false = box27686_26_gram957_left := by decide +kernel

private def box27686_26_gram957_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram939_right 0 0 3 7 (63964727181486) true).map Grid.toRows)
private def box27686_26_gram957_right : Option (Grid 12) := box27686_26_gram957_rightRows.map Grid.ofRows
private theorem box27686_26_gram957_right_eq : splitChild? row27686Orientation.signs box27686_26_gram939_right 0 0 3 7 (63964727181486) true = box27686_26_gram957_right := by decide +kernel

private theorem box27686_26_gram958_run : box27686_26_gram957_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram957_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram957_left

private def box27686_26_gram958_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram957_left 0 0 1 7 (-148529642901054) false).map Grid.toRows)
private def box27686_26_gram958_left : Option (Grid 12) := box27686_26_gram958_leftRows.map Grid.ofRows
private theorem box27686_26_gram958_left_eq : splitChild? row27686Orientation.signs box27686_26_gram957_left 0 0 1 7 (-148529642901054) false = box27686_26_gram958_left := by decide +kernel

private def box27686_26_gram958_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram957_left 0 0 1 7 (-148529642901054) true).map Grid.toRows)
private def box27686_26_gram958_right : Option (Grid 12) := box27686_26_gram958_rightRows.map Grid.ofRows
private theorem box27686_26_gram958_right_eq : splitChild? row27686Orientation.signs box27686_26_gram957_left 0 0 1 7 (-148529642901054) true = box27686_26_gram958_right := by decide +kernel

private def box27686_26_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram958_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_26_gram959_run0 : Option (Grid 12) := box27686_26_gram959_run0Rows.map Grid.ofRows
private theorem box27686_26_gram959_run0_eq : (box27686_26_gram958_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_26_gram959_run0 := by decide +kernel

private theorem box27686_26_gram959_run : box27686_26_gram958_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_26_gram959_run0 :=
  box27686_26_gram959_run0_eq

def box27686_26_gram959 : Tree 12 := .close 1 0x3271
private theorem box27686_26_gram959_checked : box27686_26_gram959.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram958_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram959_run (by decide +kernel)

private def box27686_26_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram958_right.bind (run row27686Orientation.signs 2 0xa4719741))).map Grid.toRows)
private def box27686_26_gram960_run0 : Option (Grid 12) := box27686_26_gram960_run0Rows.map Grid.ofRows
private theorem box27686_26_gram960_run0_eq : (box27686_26_gram958_right.bind (run row27686Orientation.signs 2 0xa4719741)) = box27686_26_gram960_run0 := by decide +kernel

private theorem box27686_26_gram960_run : box27686_26_gram958_right.bind (run row27686Orientation.signs 2 0xa4719741) = box27686_26_gram960_run0 :=
  box27686_26_gram960_run0_eq

private def box27686_26_gram960_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram960_run0 0 0 1 10 (95592158019744) false).map Grid.toRows)
private def box27686_26_gram960_left : Option (Grid 12) := box27686_26_gram960_leftRows.map Grid.ofRows
private theorem box27686_26_gram960_left_eq : splitChild? row27686Orientation.signs box27686_26_gram960_run0 0 0 1 10 (95592158019744) false = box27686_26_gram960_left := by decide +kernel

private def box27686_26_gram960_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram960_run0 0 0 1 10 (95592158019744) true).map Grid.toRows)
private def box27686_26_gram960_right : Option (Grid 12) := box27686_26_gram960_rightRows.map Grid.ofRows
private theorem box27686_26_gram960_right_eq : splitChild? row27686Orientation.signs box27686_26_gram960_run0 0 0 1 10 (95592158019744) true = box27686_26_gram960_right := by decide +kernel

private def box27686_26_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram960_left.bind (run row27686Orientation.signs 5 0xa341435175a154a1a471))).map Grid.toRows)
private def box27686_26_gram961_run0 : Option (Grid 12) := box27686_26_gram961_run0Rows.map Grid.ofRows
private theorem box27686_26_gram961_run0_eq : (box27686_26_gram960_left.bind (run row27686Orientation.signs 5 0xa341435175a154a1a471)) = box27686_26_gram961_run0 := by decide +kernel

private theorem box27686_26_gram961_run : box27686_26_gram960_left.bind (run row27686Orientation.signs 5 0xa341435175a154a1a471) = box27686_26_gram961_run0 :=
  box27686_26_gram961_run0_eq

private def box27686_26_gram961_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram961_run0 0 0 3 7 (42035904762401) false).map Grid.toRows)
private def box27686_26_gram961_left : Option (Grid 12) := box27686_26_gram961_leftRows.map Grid.ofRows
private theorem box27686_26_gram961_left_eq : splitChild? row27686Orientation.signs box27686_26_gram961_run0 0 0 3 7 (42035904762401) false = box27686_26_gram961_left := by decide +kernel

private def box27686_26_gram961_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram961_run0 0 0 3 7 (42035904762401) true).map Grid.toRows)
private def box27686_26_gram961_right : Option (Grid 12) := box27686_26_gram961_rightRows.map Grid.ofRows
private theorem box27686_26_gram961_right_eq : splitChild? row27686Orientation.signs box27686_26_gram961_run0 0 0 3 7 (42035904762401) true = box27686_26_gram961_right := by decide +kernel

private theorem box27686_26_gram962_run : box27686_26_gram961_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram961_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram961_left

private def box27686_26_gram962_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram961_left 0 0 1 7 (-133162140047801) false).map Grid.toRows)
private def box27686_26_gram962_left : Option (Grid 12) := box27686_26_gram962_leftRows.map Grid.ofRows
private theorem box27686_26_gram962_left_eq : splitChild? row27686Orientation.signs box27686_26_gram961_left 0 0 1 7 (-133162140047801) false = box27686_26_gram962_left := by decide +kernel

private def box27686_26_gram962_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram961_left 0 0 1 7 (-133162140047801) true).map Grid.toRows)
private def box27686_26_gram962_right : Option (Grid 12) := box27686_26_gram962_rightRows.map Grid.ofRows
private theorem box27686_26_gram962_right_eq : splitChild? row27686Orientation.signs box27686_26_gram961_left 0 0 1 7 (-133162140047801) true = box27686_26_gram962_right := by decide +kernel

private def box27686_26_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram962_left.bind (run row27686Orientation.signs 24 0xa983a3219870a94097402130321087a380a3a273a0739073a271a051a941a3414031974021305073a471437132717031))).map Grid.toRows)
private def box27686_26_gram963_run0 : Option (Grid 12) := box27686_26_gram963_run0Rows.map Grid.ofRows
private theorem box27686_26_gram963_run0_eq : (box27686_26_gram962_left.bind (run row27686Orientation.signs 24 0xa983a3219870a94097402130321087a380a3a273a0739073a271a051a941a3414031974021305073a471437132717031)) = box27686_26_gram963_run0 := by decide +kernel

private theorem box27686_26_gram963_run : box27686_26_gram962_left.bind (run row27686Orientation.signs 24 0xa983a3219870a94097402130321087a380a3a273a0739073a271a051a941a3414031974021305073a471437132717031) = box27686_26_gram963_run0 :=
  box27686_26_gram963_run0_eq

def box27686_26_gram963 : Tree 12 := .close 24 0xa983a3219870a94097402130321087a380a3a273a0739073a271a051a941a3414031974021305073a471437132717031
private theorem box27686_26_gram963_checked : box27686_26_gram963.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram962_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram963_run (by decide +kernel)

private def box27686_26_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram962_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a380a3a073a341403143717031))).map Grid.toRows)
private def box27686_26_gram964_run0 : Option (Grid 12) := box27686_26_gram964_run0Rows.map Grid.ofRows
private theorem box27686_26_gram964_run0_eq : (box27686_26_gram962_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a380a3a073a341403143717031)) = box27686_26_gram964_run0 := by decide +kernel

private theorem box27686_26_gram964_run : box27686_26_gram962_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a380a3a073a341403143717031) = box27686_26_gram964_run0 :=
  box27686_26_gram964_run0_eq

def box27686_26_gram964 : Tree 12 := .close 11 0x987387a19870974087a380a3a073a341403143717031
private theorem box27686_26_gram964_checked : box27686_26_gram964.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram962_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram964_run (by decide +kernel)

def box27686_26_gram962 : Tree 12 := .split 0 0x0 1 7 (-133162140047801) box27686_26_gram963 box27686_26_gram964
private theorem box27686_26_gram962_checked : box27686_26_gram962.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram961_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram962_run box27686_26_gram962_left_eq box27686_26_gram962_right_eq box27686_26_gram963_checked box27686_26_gram964_checked

private def box27686_26_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram961_right.bind (run row27686Orientation.signs 32 0x817487a1872184a0a490849084a78493a983a0738073873282a1a471a34170314031a32198709740321087a3a2738273807371324351a941a341873170314031a3212130321087a3a2737132703254a1a4714371a2714351a341a32121303210a273713254a1a471a271a32121303210a27371322130321021303210a271a0518230213032102173507332717031))).map Grid.toRows)
private def box27686_26_gram965_run0 : Option (Grid 12) := box27686_26_gram965_run0Rows.map Grid.ofRows
private theorem box27686_26_gram965_run0_eq : (box27686_26_gram961_right.bind (run row27686Orientation.signs 32 0x817487a1872184a0a490849084a78493a983a0738073873282a1a471a34170314031a32198709740321087a3a2738273807371324351a941a341873170314031a3212130321087a3a2737132703254a1a4714371a2714351a341a32121303210a273713254a1a471a271a32121303210a27371322130321021303210a271a0518230213032102173507332717031)) = box27686_26_gram965_run0 := by decide +kernel

private def box27686_26_gram965_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram965_run0.bind (run row27686Orientation.signs 32 0x817487a1872184a0a490849084a78493a983a0738073873282a1a471a34170314031a32198709740321087a3a2738273807371324351a941a341873170314031a3212130321087a3a27371327032))).map Grid.toRows)
private def box27686_26_gram965_run32 : Option (Grid 12) := box27686_26_gram965_run32Rows.map Grid.ofRows
private theorem box27686_26_gram965_run32_eq : (box27686_26_gram965_run0.bind (run row27686Orientation.signs 32 0x817487a1872184a0a490849084a78493a983a0738073873282a1a471a34170314031a32198709740321087a3a2738273807371324351a941a341873170314031a3212130321087a3a27371327032)) = box27686_26_gram965_run32 := by decide +kernel

private def box27686_26_gram965_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram965_run32.bind (run row27686Orientation.signs 7 0x817487a1872184a0a490849084a7))).map Grid.toRows)
private def box27686_26_gram965_run64 : Option (Grid 12) := box27686_26_gram965_run64Rows.map Grid.ofRows
private theorem box27686_26_gram965_run64_eq : (box27686_26_gram965_run32.bind (run row27686Orientation.signs 7 0x817487a1872184a0a490849084a7)) = box27686_26_gram965_run64 := by decide +kernel

private theorem box27686_26_gram965_run : box27686_26_gram961_right.bind (run row27686Orientation.signs 71 0x817487a1872184a0a490849084a78493a983a0738073873282a1a471a34170314031a32198709740321087a3a2738273807371324351a941a341873170314031a3212130321087a3a2737132703254a1a4714371a2714351a341a32121303210a273713254a1a471a271a32121303210a27371322130321021303210a271a0518230213032102173507332717031) = box27686_26_gram965_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x817487a1872184a0a490849084a78493a983a0738073873282a1a471a34170314031a32198709740321087a3a2738273807371324351a941a341873170314031a3212130321087a3a2737132703254a1a4714371a2714351a341a32121303210a273713254a1a471a271a32121303210a27371322130321021303210a271a0518230213032102173507332717031 box27686_26_gram965_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x817487a1872184a0a490849084a78493a983a0738073873282a1a471a34170314031a32198709740321087a3a2738273807371324351a941a341873170314031a3212130321087a3a27371327032 box27686_26_gram965_run32_eq (box27686_26_gram965_run64_eq))

def box27686_26_gram965 : Tree 12 := .close 71 0x817487a1872184a0a490849084a78493a983a0738073873282a1a471a34170314031a32198709740321087a3a2738273807371324351a941a341873170314031a3212130321087a3a2737132703254a1a4714371a2714351a341a32121303210a273713254a1a471a271a32121303210a27371322130321021303210a271a0518230213032102173507332717031
private theorem box27686_26_gram965_checked : box27686_26_gram965.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram961_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram965_run (by decide +kernel)

def box27686_26_gram961 : Tree 12 := .split 5 0xa341435175a154a1a471 3 7 (42035904762401) box27686_26_gram962 box27686_26_gram965
private theorem box27686_26_gram961_checked : box27686_26_gram961.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram960_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram961_run box27686_26_gram961_left_eq box27686_26_gram961_right_eq box27686_26_gram962_checked box27686_26_gram965_checked

private def box27686_26_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram960_right.bind (run row27686Orientation.signs 4 0x435175a154a1a941))).map Grid.toRows)
private def box27686_26_gram966_run0 : Option (Grid 12) := box27686_26_gram966_run0Rows.map Grid.ofRows
private theorem box27686_26_gram966_run0_eq : (box27686_26_gram960_right.bind (run row27686Orientation.signs 4 0x435175a154a1a941)) = box27686_26_gram966_run0 := by decide +kernel

private theorem box27686_26_gram966_run : box27686_26_gram960_right.bind (run row27686Orientation.signs 4 0x435175a154a1a941) = box27686_26_gram966_run0 :=
  box27686_26_gram966_run0_eq

private def box27686_26_gram966_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram966_run0 0 0 3 7 (42035904762401) false).map Grid.toRows)
private def box27686_26_gram966_left : Option (Grid 12) := box27686_26_gram966_leftRows.map Grid.ofRows
private theorem box27686_26_gram966_left_eq : splitChild? row27686Orientation.signs box27686_26_gram966_run0 0 0 3 7 (42035904762401) false = box27686_26_gram966_left := by decide +kernel

private def box27686_26_gram966_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram966_run0 0 0 3 7 (42035904762401) true).map Grid.toRows)
private def box27686_26_gram966_right : Option (Grid 12) := box27686_26_gram966_rightRows.map Grid.ofRows
private theorem box27686_26_gram966_right_eq : splitChild? row27686Orientation.signs box27686_26_gram966_run0 0 0 3 7 (42035904762401) true = box27686_26_gram966_right := by decide +kernel

private def box27686_26_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram966_left.bind (run row27686Orientation.signs 3 0xa05150737031))).map Grid.toRows)
private def box27686_26_gram967_run0 : Option (Grid 12) := box27686_26_gram967_run0Rows.map Grid.ofRows
private theorem box27686_26_gram967_run0_eq : (box27686_26_gram966_left.bind (run row27686Orientation.signs 3 0xa05150737031)) = box27686_26_gram967_run0 := by decide +kernel

private theorem box27686_26_gram967_run : box27686_26_gram966_left.bind (run row27686Orientation.signs 3 0xa05150737031) = box27686_26_gram967_run0 :=
  box27686_26_gram967_run0_eq

private def box27686_26_gram967_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram967_run0 0 0 1 7 (-133162140047801) false).map Grid.toRows)
private def box27686_26_gram967_left : Option (Grid 12) := box27686_26_gram967_leftRows.map Grid.ofRows
private theorem box27686_26_gram967_left_eq : splitChild? row27686Orientation.signs box27686_26_gram967_run0 0 0 1 7 (-133162140047801) false = box27686_26_gram967_left := by decide +kernel

private def box27686_26_gram967_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram967_run0 0 0 1 7 (-133162140047801) true).map Grid.toRows)
private def box27686_26_gram967_right : Option (Grid 12) := box27686_26_gram967_rightRows.map Grid.ofRows
private theorem box27686_26_gram967_right_eq : splitChild? row27686Orientation.signs box27686_26_gram967_run0 0 0 1 7 (-133162140047801) true = box27686_26_gram967_right := by decide +kernel

private def box27686_26_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram967_left.bind (run row27686Orientation.signs 31 0xa9839873a3219870a94097402130321087a380a3a273a0739073a2714031a321974021303210a273a2714351a341213032102173a4715471437132717031))).map Grid.toRows)
private def box27686_26_gram968_run0 : Option (Grid 12) := box27686_26_gram968_run0Rows.map Grid.ofRows
private theorem box27686_26_gram968_run0_eq : (box27686_26_gram967_left.bind (run row27686Orientation.signs 31 0xa9839873a3219870a94097402130321087a380a3a273a0739073a2714031a321974021303210a273a2714351a341213032102173a4715471437132717031)) = box27686_26_gram968_run0 := by decide +kernel

private theorem box27686_26_gram968_run : box27686_26_gram967_left.bind (run row27686Orientation.signs 31 0xa9839873a3219870a94097402130321087a380a3a273a0739073a2714031a321974021303210a273a2714351a341213032102173a4715471437132717031) = box27686_26_gram968_run0 :=
  box27686_26_gram968_run0_eq

def box27686_26_gram968 : Tree 12 := .close 31 0xa9839873a3219870a94097402130321087a380a3a273a0739073a2714031a321974021303210a273a2714351a341213032102173a4715471437132717031
private theorem box27686_26_gram968_checked : box27686_26_gram968.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram967_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram968_run (by decide +kernel)

private def box27686_26_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram967_right.bind (run row27686Orientation.signs 11 0xa094a9839870974087a380a3a073a3414031a4714371))).map Grid.toRows)
private def box27686_26_gram969_run0 : Option (Grid 12) := box27686_26_gram969_run0Rows.map Grid.ofRows
private theorem box27686_26_gram969_run0_eq : (box27686_26_gram967_right.bind (run row27686Orientation.signs 11 0xa094a9839870974087a380a3a073a3414031a4714371)) = box27686_26_gram969_run0 := by decide +kernel

private theorem box27686_26_gram969_run : box27686_26_gram967_right.bind (run row27686Orientation.signs 11 0xa094a9839870974087a380a3a073a3414031a4714371) = box27686_26_gram969_run0 :=
  box27686_26_gram969_run0_eq

def box27686_26_gram969 : Tree 12 := .close 11 0xa094a9839870974087a380a3a073a3414031a4714371
private theorem box27686_26_gram969_checked : box27686_26_gram969.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram967_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram969_run (by decide +kernel)

def box27686_26_gram967 : Tree 12 := .split 3 0xa05150737031 1 7 (-133162140047801) box27686_26_gram968 box27686_26_gram969
private theorem box27686_26_gram967_checked : box27686_26_gram967.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram966_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram967_run box27686_26_gram967_left_eq box27686_26_gram967_right_eq box27686_26_gram968_checked box27686_26_gram969_checked

private def box27686_26_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram966_right.bind (run row27686Orientation.signs 32 0xa47143714351321087a3a2737132703254a1a471a341a32121303210a27371324351a341a32121303210a27354a1a47121303210a051a3412130321021735073437132717031))).map Grid.toRows)
private def box27686_26_gram970_run0 : Option (Grid 12) := box27686_26_gram970_run0Rows.map Grid.ofRows
private theorem box27686_26_gram970_run0_eq : (box27686_26_gram966_right.bind (run row27686Orientation.signs 32 0xa47143714351321087a3a2737132703254a1a471a341a32121303210a27371324351a341a32121303210a27354a1a47121303210a051a3412130321021735073437132717031)) = box27686_26_gram970_run0 := by decide +kernel

private def box27686_26_gram970_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram970_run0.bind (run row27686Orientation.signs 3 0xa47143714351))).map Grid.toRows)
private def box27686_26_gram970_run32 : Option (Grid 12) := box27686_26_gram970_run32Rows.map Grid.ofRows
private theorem box27686_26_gram970_run32_eq : (box27686_26_gram970_run0.bind (run row27686Orientation.signs 3 0xa47143714351)) = box27686_26_gram970_run32 := by decide +kernel

private theorem box27686_26_gram970_run : box27686_26_gram966_right.bind (run row27686Orientation.signs 35 0xa47143714351321087a3a2737132703254a1a471a341a32121303210a27371324351a341a32121303210a27354a1a47121303210a051a3412130321021735073437132717031) = box27686_26_gram970_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xa47143714351321087a3a2737132703254a1a471a341a32121303210a27371324351a341a32121303210a27354a1a47121303210a051a3412130321021735073437132717031 box27686_26_gram970_run0_eq (box27686_26_gram970_run32_eq)

private def box27686_26_gram970_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram970_run32 0 0 1 7 (-131915289330375) false).map Grid.toRows)
private def box27686_26_gram970_left : Option (Grid 12) := box27686_26_gram970_leftRows.map Grid.ofRows
private theorem box27686_26_gram970_left_eq : splitChild? row27686Orientation.signs box27686_26_gram970_run32 0 0 1 7 (-131915289330375) false = box27686_26_gram970_left := by decide +kernel

private def box27686_26_gram970_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram970_run32 0 0 1 7 (-131915289330375) true).map Grid.toRows)
private def box27686_26_gram970_right : Option (Grid 12) := box27686_26_gram970_rightRows.map Grid.ofRows
private theorem box27686_26_gram970_right_eq : splitChild? row27686Orientation.signs box27686_26_gram970_run32 0 0 1 7 (-131915289330375) true = box27686_26_gram970_right := by decide +kernel

private def box27686_26_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram970_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_26_gram971_run0 : Option (Grid 12) := box27686_26_gram971_run0Rows.map Grid.ofRows
private theorem box27686_26_gram971_run0_eq : (box27686_26_gram970_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_26_gram971_run0 := by decide +kernel

private theorem box27686_26_gram971_run : box27686_26_gram970_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_26_gram971_run0 :=
  box27686_26_gram971_run0_eq

def box27686_26_gram971 : Tree 12 := .close 1 0x3271
private theorem box27686_26_gram971_checked : box27686_26_gram971.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram970_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram971_run (by decide +kernel)

private def box27686_26_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram970_right.bind (run row27686Orientation.signs 32 0x10a550a4a094a983a34154314031a32198a09870a940974087a3a983a27380734351a3414031a32187a09870974087a3a273a073807354a1a4714371a271a341873170314031a321))).map Grid.toRows)
private def box27686_26_gram972_run0 : Option (Grid 12) := box27686_26_gram972_run0Rows.map Grid.ofRows
private theorem box27686_26_gram972_run0_eq : (box27686_26_gram970_right.bind (run row27686Orientation.signs 32 0x10a550a4a094a983a34154314031a32198a09870a940974087a3a983a27380734351a3414031a32187a09870974087a3a273a073807354a1a4714371a271a341873170314031a321)) = box27686_26_gram972_run0 := by decide +kernel

private def box27686_26_gram972_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram972_run0.bind (run row27686Orientation.signs 4 0x10a550a4a094a983))).map Grid.toRows)
private def box27686_26_gram972_run32 : Option (Grid 12) := box27686_26_gram972_run32Rows.map Grid.ofRows
private theorem box27686_26_gram972_run32_eq : (box27686_26_gram972_run0.bind (run row27686Orientation.signs 4 0x10a550a4a094a983)) = box27686_26_gram972_run32 := by decide +kernel

private theorem box27686_26_gram972_run : box27686_26_gram970_right.bind (run row27686Orientation.signs 36 0x10a550a4a094a983a34154314031a32198a09870a940974087a3a983a27380734351a3414031a32187a09870974087a3a273a073807354a1a4714371a271a341873170314031a321) = box27686_26_gram972_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x10a550a4a094a983a34154314031a32198a09870a940974087a3a983a27380734351a3414031a32187a09870974087a3a273a073807354a1a4714371a271a341873170314031a321 box27686_26_gram972_run0_eq (box27686_26_gram972_run32_eq)

def box27686_26_gram972 : Tree 12 := .close 36 0x10a550a4a094a983a34154314031a32198a09870a940974087a3a983a27380734351a3414031a32187a09870974087a3a273a073807354a1a4714371a271a341873170314031a321
private theorem box27686_26_gram972_checked : box27686_26_gram972.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram970_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram972_run (by decide +kernel)

def box27686_26_gram970 : Tree 12 := .split 35 0xa47143714351321087a3a2737132703254a1a471a341a32121303210a27371324351a341a32121303210a27354a1a47121303210a051a3412130321021735073437132717031 1 7 (-131915289330375) box27686_26_gram971 box27686_26_gram972
private theorem box27686_26_gram970_checked : box27686_26_gram970.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram966_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram970_run box27686_26_gram970_left_eq box27686_26_gram970_right_eq box27686_26_gram971_checked box27686_26_gram972_checked

def box27686_26_gram966 : Tree 12 := .split 4 0x435175a154a1a941 3 7 (42035904762401) box27686_26_gram967 box27686_26_gram970
private theorem box27686_26_gram966_checked : box27686_26_gram966.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram960_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram966_run box27686_26_gram966_left_eq box27686_26_gram966_right_eq box27686_26_gram967_checked box27686_26_gram970_checked

def box27686_26_gram960 : Tree 12 := .split 2 0xa4719741 1 10 (95592158019744) box27686_26_gram961 box27686_26_gram966
private theorem box27686_26_gram960_checked : box27686_26_gram960.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram958_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram960_run box27686_26_gram960_left_eq box27686_26_gram960_right_eq box27686_26_gram961_checked box27686_26_gram966_checked

def box27686_26_gram958 : Tree 12 := .split 0 0x0 1 7 (-148529642901054) box27686_26_gram959 box27686_26_gram960
private theorem box27686_26_gram958_checked : box27686_26_gram958.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram957_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram958_run box27686_26_gram958_left_eq box27686_26_gram958_right_eq box27686_26_gram959_checked box27686_26_gram960_checked

private def box27686_26_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram957_right.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_26_gram973_run0 : Option (Grid 12) := box27686_26_gram973_run0Rows.map Grid.ofRows
private theorem box27686_26_gram973_run0_eq : (box27686_26_gram957_right.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_26_gram973_run0 := by decide +kernel

private theorem box27686_26_gram973_run : box27686_26_gram957_right.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_26_gram973_run0 :=
  box27686_26_gram973_run0_eq

def box27686_26_gram973 : Tree 12 := .close 3 0x321021733271
private theorem box27686_26_gram973_checked : box27686_26_gram973.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram957_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram973_run (by decide +kernel)

def box27686_26_gram957 : Tree 12 := .split 0 0x0 3 7 (63964727181486) box27686_26_gram958 box27686_26_gram973
private theorem box27686_26_gram957_checked : box27686_26_gram957.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram939_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram957_run box27686_26_gram957_left_eq box27686_26_gram957_right_eq box27686_26_gram958_checked box27686_26_gram973_checked

def box27686_26_gram939 : Tree 12 := .split 7 0x3210213032109230213091743271 1 10 (72955536047272) box27686_26_gram940 box27686_26_gram957
theorem box27686_26_gram939_checked : box27686_26_gram939.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram938_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram939_run box27686_26_gram939_left_eq box27686_26_gram939_right_eq box27686_26_gram940_checked box27686_26_gram957_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
