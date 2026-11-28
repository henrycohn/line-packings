module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box13.Bounds

/-! # Gram checks for row 12269 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12269_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram1_right.bind (run row12269Orientation.signs 12 0x321021303210213032102130321061302130321060322130))).map Grid.toRows)
private def box12269_13_gram47_run0 : Option (Grid 12) := box12269_13_gram47_run0Rows.map Grid.ofRows
private theorem box12269_13_gram47_run0_eq : (box12269_13_gram1_right.bind (run row12269Orientation.signs 12 0x321021303210213032102130321061302130321060322130)) = box12269_13_gram47_run0 := by decide +kernel

private theorem box12269_13_gram47_run : box12269_13_gram1_right.bind (run row12269Orientation.signs 12 0x321021303210213032102130321061302130321060322130) = box12269_13_gram47_run0 :=
  box12269_13_gram47_run0_eq

private def box12269_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram47_run0 0 0 2 8 (-86265662131829) false).map Grid.toRows)
private def box12269_13_gram47_left : Option (Grid 12) := box12269_13_gram47_leftRows.map Grid.ofRows
private theorem box12269_13_gram47_left_eq : splitChild? row12269Orientation.signs box12269_13_gram47_run0 0 0 2 8 (-86265662131829) false = box12269_13_gram47_left := by decide +kernel

private def box12269_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram47_run0 0 0 2 8 (-86265662131829) true).map Grid.toRows)
private def box12269_13_gram47_right : Option (Grid 12) := box12269_13_gram47_rightRows.map Grid.ofRows
private theorem box12269_13_gram47_right_eq : splitChild? row12269Orientation.signs box12269_13_gram47_run0 0 0 2 8 (-86265662131829) true = box12269_13_gram47_right := by decide +kernel

private def box12269_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram47_left.bind (run row12269Orientation.signs 25 0xb285b18282b5b28582b5b285b652813292b182b5b2856582b18282b5b28582b5b285b183b3828632813282b5b28582318120))).map Grid.toRows)
private def box12269_13_gram48_run0 : Option (Grid 12) := box12269_13_gram48_run0Rows.map Grid.ofRows
private theorem box12269_13_gram48_run0_eq : (box12269_13_gram47_left.bind (run row12269Orientation.signs 25 0xb285b18282b5b28582b5b285b652813292b182b5b2856582b18282b5b28582b5b285b183b3828632813282b5b28582318120)) = box12269_13_gram48_run0 := by decide +kernel

private theorem box12269_13_gram48_run : box12269_13_gram47_left.bind (run row12269Orientation.signs 25 0xb285b18282b5b28582b5b285b652813292b182b5b2856582b18282b5b28582b5b285b183b3828632813282b5b28582318120) = box12269_13_gram48_run0 :=
  box12269_13_gram48_run0_eq

private def box12269_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram48_run0 0 0 3 6 (73001715535639) false).map Grid.toRows)
private def box12269_13_gram48_left : Option (Grid 12) := box12269_13_gram48_leftRows.map Grid.ofRows
private theorem box12269_13_gram48_left_eq : splitChild? row12269Orientation.signs box12269_13_gram48_run0 0 0 3 6 (73001715535639) false = box12269_13_gram48_left := by decide +kernel

private def box12269_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram48_run0 0 0 3 6 (73001715535639) true).map Grid.toRows)
private def box12269_13_gram48_right : Option (Grid 12) := box12269_13_gram48_rightRows.map Grid.ofRows
private theorem box12269_13_gram48_right_eq : splitChild? row12269Orientation.signs box12269_13_gram48_run0 0 0 3 6 (73001715535639) true = box12269_13_gram48_right := by decide +kernel

private def box12269_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram48_left.bind (run row12269Orientation.signs 4 0xa67164b9b6326132))).map Grid.toRows)
private def box12269_13_gram49_run0 : Option (Grid 12) := box12269_13_gram49_run0Rows.map Grid.ofRows
private theorem box12269_13_gram49_run0_eq : (box12269_13_gram48_left.bind (run row12269Orientation.signs 4 0xa67164b9b6326132)) = box12269_13_gram49_run0 := by decide +kernel

private theorem box12269_13_gram49_run : box12269_13_gram48_left.bind (run row12269Orientation.signs 4 0xa67164b9b6326132) = box12269_13_gram49_run0 :=
  box12269_13_gram49_run0_eq

private def box12269_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram49_run0 0 0 3 6 (50342003818983) false).map Grid.toRows)
private def box12269_13_gram49_left : Option (Grid 12) := box12269_13_gram49_leftRows.map Grid.ofRows
private theorem box12269_13_gram49_left_eq : splitChild? row12269Orientation.signs box12269_13_gram49_run0 0 0 3 6 (50342003818983) false = box12269_13_gram49_left := by decide +kernel

private def box12269_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram49_run0 0 0 3 6 (50342003818983) true).map Grid.toRows)
private def box12269_13_gram49_right : Option (Grid 12) := box12269_13_gram49_rightRows.map Grid.ofRows
private theorem box12269_13_gram49_right_eq : splitChild? row12269Orientation.signs box12269_13_gram49_run0 0 0 3 6 (50342003818983) true = box12269_13_gram49_right := by decide +kernel

private def box12269_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram49_left.bind (run row12269Orientation.signs 8 0x42104031a19491b2a671927672636132))).map Grid.toRows)
private def box12269_13_gram50_run0 : Option (Grid 12) := box12269_13_gram50_run0Rows.map Grid.ofRows
private theorem box12269_13_gram50_run0_eq : (box12269_13_gram49_left.bind (run row12269Orientation.signs 8 0x42104031a19491b2a671927672636132)) = box12269_13_gram50_run0 := by decide +kernel

private theorem box12269_13_gram50_run : box12269_13_gram49_left.bind (run row12269Orientation.signs 8 0x42104031a19491b2a671927672636132) = box12269_13_gram50_run0 :=
  box12269_13_gram50_run0_eq

private def box12269_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram50_run0 0 0 3 6 (39012147960655) false).map Grid.toRows)
private def box12269_13_gram50_left : Option (Grid 12) := box12269_13_gram50_leftRows.map Grid.ofRows
private theorem box12269_13_gram50_left_eq : splitChild? row12269Orientation.signs box12269_13_gram50_run0 0 0 3 6 (39012147960655) false = box12269_13_gram50_left := by decide +kernel

private def box12269_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram50_run0 0 0 3 6 (39012147960655) true).map Grid.toRows)
private def box12269_13_gram50_right : Option (Grid 12) := box12269_13_gram50_rightRows.map Grid.ofRows
private theorem box12269_13_gram50_right_eq : splitChild? row12269Orientation.signs box12269_13_gram50_run0 0 0 3 6 (39012147960655) true = box12269_13_gram50_right := by decide +kernel

private def box12269_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram50_left.bind (run row12269Orientation.signs 13 0x61946430403143214296439191b2927697637263936261326032))).map Grid.toRows)
private def box12269_13_gram51_run0 : Option (Grid 12) := box12269_13_gram51_run0Rows.map Grid.ofRows
private theorem box12269_13_gram51_run0_eq : (box12269_13_gram50_left.bind (run row12269Orientation.signs 13 0x61946430403143214296439191b2927697637263936261326032)) = box12269_13_gram51_run0 := by decide +kernel

private theorem box12269_13_gram51_run : box12269_13_gram50_left.bind (run row12269Orientation.signs 13 0x61946430403143214296439191b2927697637263936261326032) = box12269_13_gram51_run0 :=
  box12269_13_gram51_run0_eq

def box12269_13_gram51 : Tree 12 := .close 13 0x61946430403143214296439191b2927697637263936261326032
private theorem box12269_13_gram51_checked : box12269_13_gram51.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram50_left = true :=
  Tree.checkToFrom_close_eq box12269_13_gram51_run (by decide +kernel)

private def box12269_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram50_right.bind (run row12269Orientation.signs 32 0x946164306194406391b2b1a264324031432142104296a276a19492b1a671a9414031643092b6a1b2b1a243914031b6a7a276a19491b2b1a2936292b14391a671a271a941b721a276a1b291b2b1a293627132a671a2769276726361326032))).map Grid.toRows)
private def box12269_13_gram52_run0 : Option (Grid 12) := box12269_13_gram52_run0Rows.map Grid.ofRows
private theorem box12269_13_gram52_run0_eq : (box12269_13_gram50_right.bind (run row12269Orientation.signs 32 0x946164306194406391b2b1a264324031432142104296a276a19492b1a671a9414031643092b6a1b2b1a243914031b6a7a276a19491b2b1a2936292b14391a671a271a941b721a276a1b291b2b1a293627132a671a2769276726361326032)) = box12269_13_gram52_run0 := by decide +kernel

private def box12269_13_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram52_run0.bind (run row12269Orientation.signs 15 0x946164306194406391b2b1a264324031432142104296a276a19492b1a671))).map Grid.toRows)
private def box12269_13_gram52_run32 : Option (Grid 12) := box12269_13_gram52_run32Rows.map Grid.ofRows
private theorem box12269_13_gram52_run32_eq : (box12269_13_gram52_run0.bind (run row12269Orientation.signs 15 0x946164306194406391b2b1a264324031432142104296a276a19492b1a671)) = box12269_13_gram52_run32 := by decide +kernel

private theorem box12269_13_gram52_run : box12269_13_gram50_right.bind (run row12269Orientation.signs 47 0x946164306194406391b2b1a264324031432142104296a276a19492b1a671a9414031643092b6a1b2b1a243914031b6a7a276a19491b2b1a2936292b14391a671a271a941b721a276a1b291b2b1a293627132a671a2769276726361326032) = box12269_13_gram52_run32 :=
  run_from_eq row12269Orientation.signs 32 15 0x946164306194406391b2b1a264324031432142104296a276a19492b1a671a9414031643092b6a1b2b1a243914031b6a7a276a19491b2b1a2936292b14391a671a271a941b721a276a1b291b2b1a293627132a671a2769276726361326032 box12269_13_gram52_run0_eq (box12269_13_gram52_run32_eq)

def box12269_13_gram52 : Tree 12 := .close 47 0x946164306194406391b2b1a264324031432142104296a276a19492b1a671a9414031643092b6a1b2b1a243914031b6a7a276a19491b2b1a2936292b14391a671a271a941b721a276a1b291b2b1a293627132a671a2769276726361326032
private theorem box12269_13_gram52_checked : box12269_13_gram52.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram50_right = true :=
  Tree.checkToFrom_close_eq box12269_13_gram52_run (by decide +kernel)

def box12269_13_gram50 : Tree 12 := .split 8 0x42104031a19491b2a671927672636132 3 6 (39012147960655) box12269_13_gram51 box12269_13_gram52
private theorem box12269_13_gram50_checked : box12269_13_gram50.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram49_left = true :=
  Tree.checkToFrom_split_eq box12269_13_gram50_run box12269_13_gram50_left_eq box12269_13_gram50_right_eq box12269_13_gram51_checked box12269_13_gram52_checked

private def box12269_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram49_right.bind (run row12269Orientation.signs 32 0x4271726172417421423074bab4a7429661946432713272b14031b721b42174214321423042104296b132713292b172b140314321643092b64296b982b362b13292b14391b6a792b691b2b3629362b13292b1a671b721b6a792b6a1b2b362b132a671b721b6a7a276a1b2b362b132a671a271b7214210b6a7a276b183a1b2b362a671a2714031b721b6a7a276b183a1b2b362a6714371a271b72174bab6a7a276a1b27132a671a271b72164b9a2767263b63261326032))).map Grid.toRows)
private def box12269_13_gram53_run0 : Option (Grid 12) := box12269_13_gram53_run0Rows.map Grid.ofRows
private theorem box12269_13_gram53_run0_eq : (box12269_13_gram49_right.bind (run row12269Orientation.signs 32 0x4271726172417421423074bab4a7429661946432713272b14031b721b42174214321423042104296b132713292b172b140314321643092b64296b982b362b13292b14391b6a792b691b2b3629362b13292b1a671b721b6a792b6a1b2b362b132a671b721b6a7a276a1b2b362b132a671a271b7214210b6a7a276b183a1b2b362a671a2714031b721b6a7a276b183a1b2b362a6714371a271b72174bab6a7a276a1b27132a671a271b72164b9a2767263b63261326032)) = box12269_13_gram53_run0 := by decide +kernel

private def box12269_13_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram53_run0.bind (run row12269Orientation.signs 32 0x4271726172417421423074bab4a7429661946432713272b14031b721b42174214321423042104296b132713292b172b140314321643092b64296b982b362b13292b14391b6a792b691b2b3629362b13292b1a671b721b6a792b6a1b2b362b132a671b721b6a7a276a1b2b362b132a671a271b7214210))).map Grid.toRows)
private def box12269_13_gram53_run32 : Option (Grid 12) := box12269_13_gram53_run32Rows.map Grid.ofRows
private theorem box12269_13_gram53_run32_eq : (box12269_13_gram53_run0.bind (run row12269Orientation.signs 32 0x4271726172417421423074bab4a7429661946432713272b14031b721b42174214321423042104296b132713292b172b140314321643092b64296b982b362b13292b14391b6a792b691b2b3629362b13292b1a671b721b6a792b6a1b2b362b132a671b721b6a7a276a1b2b362b132a671a271b7214210)) = box12269_13_gram53_run32 := by decide +kernel

private def box12269_13_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram53_run32.bind (run row12269Orientation.signs 27 0x4271726172417421423074bab4a7429661946432713272b14031b721b42174214321423042104296b132713292b172b1403143216430))).map Grid.toRows)
private def box12269_13_gram53_run64 : Option (Grid 12) := box12269_13_gram53_run64Rows.map Grid.ofRows
private theorem box12269_13_gram53_run64_eq : (box12269_13_gram53_run32.bind (run row12269Orientation.signs 27 0x4271726172417421423074bab4a7429661946432713272b14031b721b42174214321423042104296b132713292b172b1403143216430)) = box12269_13_gram53_run64 := by decide +kernel

private theorem box12269_13_gram53_run : box12269_13_gram49_right.bind (run row12269Orientation.signs 91 0x4271726172417421423074bab4a7429661946432713272b14031b721b42174214321423042104296b132713292b172b140314321643092b64296b982b362b13292b14391b6a792b691b2b3629362b13292b1a671b721b6a792b6a1b2b362b132a671b721b6a7a276a1b2b362b132a671a271b7214210b6a7a276b183a1b2b362a671a2714031b721b6a7a276b183a1b2b362a6714371a271b72174bab6a7a276a1b27132a671a271b72164b9a2767263b63261326032) = box12269_13_gram53_run64 :=
  run_from_eq row12269Orientation.signs 32 59 0x4271726172417421423074bab4a7429661946432713272b14031b721b42174214321423042104296b132713292b172b140314321643092b64296b982b362b13292b14391b6a792b691b2b3629362b13292b1a671b721b6a792b6a1b2b362b132a671b721b6a7a276a1b2b362b132a671a271b7214210b6a7a276b183a1b2b362a671a2714031b721b6a7a276b183a1b2b362a6714371a271b72174bab6a7a276a1b27132a671a271b72164b9a2767263b63261326032 box12269_13_gram53_run0_eq (run_from_eq row12269Orientation.signs 32 27 0x4271726172417421423074bab4a7429661946432713272b14031b721b42174214321423042104296b132713292b172b140314321643092b64296b982b362b13292b14391b6a792b691b2b3629362b13292b1a671b721b6a792b6a1b2b362b132a671b721b6a7a276a1b2b362b132a671a271b7214210 box12269_13_gram53_run32_eq (box12269_13_gram53_run64_eq))

def box12269_13_gram53 : Tree 12 := .close 91 0x4271726172417421423074bab4a7429661946432713272b14031b721b42174214321423042104296b132713292b172b140314321643092b64296b982b362b13292b14391b6a792b691b2b3629362b13292b1a671b721b6a792b6a1b2b362b132a671b721b6a7a276a1b2b362b132a671a271b7214210b6a7a276b183a1b2b362a671a2714031b721b6a7a276b183a1b2b362a6714371a271b72174bab6a7a276a1b27132a671a271b72164b9a2767263b63261326032
private theorem box12269_13_gram53_checked : box12269_13_gram53.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram49_right = true :=
  Tree.checkToFrom_close_eq box12269_13_gram53_run (by decide +kernel)

def box12269_13_gram49 : Tree 12 := .split 4 0xa67164b9b6326132 3 6 (50342003818983) box12269_13_gram50 box12269_13_gram53
private theorem box12269_13_gram49_checked : box12269_13_gram49.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram48_left = true :=
  Tree.checkToFrom_split_eq box12269_13_gram49_run box12269_13_gram49_left_eq box12269_13_gram49_right_eq box12269_13_gram50_checked box12269_13_gram53_checked

private def box12269_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram48_right.bind (run row12269Orientation.signs 32 0xb6a7b162713272b1a671b721b6a7a1b2b162713272b1a671a271b721b6a7a276a194a1b291b2b132713292b172b1a671a271b721a276a194a1b291b2b362b132713272b1a671a271b6a7a276a194a1b291b2b362b132713292b172b1a271b721b6a7a276a19491b2b362b132713292b172b1b721b6a7b362b132713272b1b721b6a7b362b132713272b1b721b6a7b362b132713272b1b721b6a7b362b162713272b1b721b6a77132a671b721b621b6857263658286326132))).map Grid.toRows)
private def box12269_13_gram54_run0 : Option (Grid 12) := box12269_13_gram54_run0Rows.map Grid.ofRows
private theorem box12269_13_gram54_run0_eq : (box12269_13_gram48_right.bind (run row12269Orientation.signs 32 0xb6a7b162713272b1a671b721b6a7a1b2b162713272b1a671a271b721b6a7a276a194a1b291b2b132713292b172b1a671a271b721a276a194a1b291b2b362b132713272b1a671a271b6a7a276a194a1b291b2b362b132713292b172b1a271b721b6a7a276a19491b2b362b132713292b172b1b721b6a7b362b132713272b1b721b6a7b362b132713272b1b721b6a7b362b132713272b1b721b6a7b362b162713272b1b721b6a77132a671b721b621b6857263658286326132)) = box12269_13_gram54_run0 := by decide +kernel

private def box12269_13_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram54_run0.bind (run row12269Orientation.signs 32 0xb6a7b162713272b1a671b721b6a7a1b2b162713272b1a671a271b721b6a7a276a194a1b291b2b132713292b172b1a671a271b721a276a194a1b291b2b362b132713272b1a671a271b6a7a276a194a1b291b2b362b132713292b172b1a271b721b6a7a276a19491b2b362b132713292b172b1b721b6a7b362))).map Grid.toRows)
private def box12269_13_gram54_run32 : Option (Grid 12) := box12269_13_gram54_run32Rows.map Grid.ofRows
private theorem box12269_13_gram54_run32_eq : (box12269_13_gram54_run0.bind (run row12269Orientation.signs 32 0xb6a7b162713272b1a671b721b6a7a1b2b162713272b1a671a271b721b6a7a276a194a1b291b2b132713292b172b1a671a271b721a276a194a1b291b2b362b132713272b1a671a271b6a7a276a194a1b291b2b362b132713292b172b1a271b721b6a7a276a19491b2b362b132713292b172b1b721b6a7b362)) = box12269_13_gram54_run32 := by decide +kernel

private def box12269_13_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram54_run32.bind (run row12269Orientation.signs 28 0xb6a7b162713272b1a671b721b6a7a1b2b162713272b1a671a271b721b6a7a276a194a1b291b2b132713292b172b1a671a271b721a276a194))).map Grid.toRows)
private def box12269_13_gram54_run64 : Option (Grid 12) := box12269_13_gram54_run64Rows.map Grid.ofRows
private theorem box12269_13_gram54_run64_eq : (box12269_13_gram54_run32.bind (run row12269Orientation.signs 28 0xb6a7b162713272b1a671b721b6a7a1b2b162713272b1a671a271b721b6a7a276a194a1b291b2b132713292b172b1a671a271b721a276a194)) = box12269_13_gram54_run64 := by decide +kernel

private theorem box12269_13_gram54_run : box12269_13_gram48_right.bind (run row12269Orientation.signs 92 0xb6a7b162713272b1a671b721b6a7a1b2b162713272b1a671a271b721b6a7a276a194a1b291b2b132713292b172b1a671a271b721a276a194a1b291b2b362b132713272b1a671a271b6a7a276a194a1b291b2b362b132713292b172b1a271b721b6a7a276a19491b2b362b132713292b172b1b721b6a7b362b132713272b1b721b6a7b362b132713272b1b721b6a7b362b132713272b1b721b6a7b362b162713272b1b721b6a77132a671b721b621b6857263658286326132) = box12269_13_gram54_run64 :=
  run_from_eq row12269Orientation.signs 32 60 0xb6a7b162713272b1a671b721b6a7a1b2b162713272b1a671a271b721b6a7a276a194a1b291b2b132713292b172b1a671a271b721a276a194a1b291b2b362b132713272b1a671a271b6a7a276a194a1b291b2b362b132713292b172b1a271b721b6a7a276a19491b2b362b132713292b172b1b721b6a7b362b132713272b1b721b6a7b362b132713272b1b721b6a7b362b132713272b1b721b6a7b362b162713272b1b721b6a77132a671b721b621b6857263658286326132 box12269_13_gram54_run0_eq (run_from_eq row12269Orientation.signs 32 28 0xb6a7b162713272b1a671b721b6a7a1b2b162713272b1a671a271b721b6a7a276a194a1b291b2b132713292b172b1a671a271b721a276a194a1b291b2b362b132713272b1a671a271b6a7a276a194a1b291b2b362b132713292b172b1a271b721b6a7a276a19491b2b362b132713292b172b1b721b6a7b362 box12269_13_gram54_run32_eq (box12269_13_gram54_run64_eq))

private def box12269_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram54_run64 0 0 3 6 (95661427252294) false).map Grid.toRows)
private def box12269_13_gram54_left : Option (Grid 12) := box12269_13_gram54_leftRows.map Grid.ofRows
private theorem box12269_13_gram54_left_eq : splitChild? row12269Orientation.signs box12269_13_gram54_run64 0 0 3 6 (95661427252294) false = box12269_13_gram54_left := by decide +kernel

private def box12269_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram54_run64 0 0 3 6 (95661427252294) true).map Grid.toRows)
private def box12269_13_gram54_right : Option (Grid 12) := box12269_13_gram54_rightRows.map Grid.ofRows
private theorem box12269_13_gram54_right_eq : splitChild? row12269Orientation.signs box12269_13_gram54_run64 0 0 3 6 (95661427252294) true = box12269_13_gram54_right := by decide +kernel

private def box12269_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram54_left.bind (run row12269Orientation.signs 12 0x107371b2b132713272b172637063b362b1627132603272b1))).map Grid.toRows)
private def box12269_13_gram55_run0 : Option (Grid 12) := box12269_13_gram55_run0Rows.map Grid.ofRows
private theorem box12269_13_gram55_run0_eq : (box12269_13_gram54_left.bind (run row12269Orientation.signs 12 0x107371b2b132713272b172637063b362b1627132603272b1)) = box12269_13_gram55_run0 := by decide +kernel

private theorem box12269_13_gram55_run : box12269_13_gram54_left.bind (run row12269Orientation.signs 12 0x107371b2b132713272b172637063b362b1627132603272b1) = box12269_13_gram55_run0 :=
  box12269_13_gram55_run0_eq

def box12269_13_gram55 : Tree 12 := .close 12 0x107371b2b132713272b172637063b362b1627132603272b1
private theorem box12269_13_gram55_checked : box12269_13_gram55.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram54_left = true :=
  Tree.checkToFrom_close_eq box12269_13_gram55_run (by decide +kernel)

private def box12269_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram54_right.bind (run row12269Orientation.signs 2 0x21b77263))).map Grid.toRows)
private def box12269_13_gram56_run0 : Option (Grid 12) := box12269_13_gram56_run0Rows.map Grid.ofRows
private theorem box12269_13_gram56_run0_eq : (box12269_13_gram54_right.bind (run row12269Orientation.signs 2 0x21b77263)) = box12269_13_gram56_run0 := by decide +kernel

private theorem box12269_13_gram56_run : box12269_13_gram54_right.bind (run row12269Orientation.signs 2 0x21b77263) = box12269_13_gram56_run0 :=
  box12269_13_gram56_run0_eq

def box12269_13_gram56 : Tree 12 := .close 2 0x21b77263
private theorem box12269_13_gram56_checked : box12269_13_gram56.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram54_right = true :=
  Tree.checkToFrom_close_eq box12269_13_gram56_run (by decide +kernel)

def box12269_13_gram54 : Tree 12 := .split 92 0xb6a7b162713272b1a671b721b6a7a1b2b162713272b1a671a271b721b6a7a276a194a1b291b2b132713292b172b1a671a271b721a276a194a1b291b2b362b132713272b1a671a271b6a7a276a194a1b291b2b362b132713292b172b1a271b721b6a7a276a19491b2b362b132713292b172b1b721b6a7b362b132713272b1b721b6a7b362b132713272b1b721b6a7b362b132713272b1b721b6a7b362b162713272b1b721b6a77132a671b721b621b6857263658286326132 3 6 (95661427252294) box12269_13_gram55 box12269_13_gram56
private theorem box12269_13_gram54_checked : box12269_13_gram54.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram48_right = true :=
  Tree.checkToFrom_split_eq box12269_13_gram54_run box12269_13_gram54_left_eq box12269_13_gram54_right_eq box12269_13_gram55_checked box12269_13_gram56_checked

def box12269_13_gram48 : Tree 12 := .split 25 0xb285b18282b5b28582b5b285b652813292b182b5b2856582b18282b5b28582b5b285b183b3828632813282b5b28582318120 3 6 (73001715535639) box12269_13_gram49 box12269_13_gram54
private theorem box12269_13_gram48_checked : box12269_13_gram48.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram47_left = true :=
  Tree.checkToFrom_split_eq box12269_13_gram48_run box12269_13_gram48_left_eq box12269_13_gram48_right_eq box12269_13_gram49_checked box12269_13_gram54_checked

private theorem box12269_13_gram57_run : box12269_13_gram47_right.bind (run row12269Orientation.signs 0 0x0) = box12269_13_gram47_right :=
  run_from_zero row12269Orientation.signs 0 box12269_13_gram47_right

private def box12269_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram47_right 0 0 3 6 (73001715535639) false).map Grid.toRows)
private def box12269_13_gram57_left : Option (Grid 12) := box12269_13_gram57_leftRows.map Grid.ofRows
private theorem box12269_13_gram57_left_eq : splitChild? row12269Orientation.signs box12269_13_gram47_right 0 0 3 6 (73001715535639) false = box12269_13_gram57_left := by decide +kernel

private def box12269_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram47_right 0 0 3 6 (73001715535639) true).map Grid.toRows)
private def box12269_13_gram57_right : Option (Grid 12) := box12269_13_gram57_rightRows.map Grid.ofRows
private theorem box12269_13_gram57_right_eq : splitChild? row12269Orientation.signs box12269_13_gram47_right 0 0 3 6 (73001715535639) true = box12269_13_gram57_right := by decide +kernel

private def box12269_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram57_left.bind (run row12269Orientation.signs 2 0x61326032))).map Grid.toRows)
private def box12269_13_gram58_run0 : Option (Grid 12) := box12269_13_gram58_run0Rows.map Grid.ofRows
private theorem box12269_13_gram58_run0_eq : (box12269_13_gram57_left.bind (run row12269Orientation.signs 2 0x61326032)) = box12269_13_gram58_run0 := by decide +kernel

private theorem box12269_13_gram58_run : box12269_13_gram57_left.bind (run row12269Orientation.signs 2 0x61326032) = box12269_13_gram58_run0 :=
  box12269_13_gram58_run0_eq

private def box12269_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram58_run0 0 0 2 8 (-56973977117079) false).map Grid.toRows)
private def box12269_13_gram58_left : Option (Grid 12) := box12269_13_gram58_leftRows.map Grid.ofRows
private theorem box12269_13_gram58_left_eq : splitChild? row12269Orientation.signs box12269_13_gram58_run0 0 0 2 8 (-56973977117079) false = box12269_13_gram58_left := by decide +kernel

private def box12269_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram58_run0 0 0 2 8 (-56973977117079) true).map Grid.toRows)
private def box12269_13_gram58_right : Option (Grid 12) := box12269_13_gram58_rightRows.map Grid.ofRows
private theorem box12269_13_gram58_right_eq : splitChild? row12269Orientation.signs box12269_13_gram58_run0 0 0 2 8 (-56973977117079) true = box12269_13_gram58_right := by decide +kernel

private def box12269_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram58_left.bind (run row12269Orientation.signs 2 0xb2858032))).map Grid.toRows)
private def box12269_13_gram59_run0 : Option (Grid 12) := box12269_13_gram59_run0Rows.map Grid.ofRows
private theorem box12269_13_gram59_run0_eq : (box12269_13_gram58_left.bind (run row12269Orientation.signs 2 0xb2858032)) = box12269_13_gram59_run0 := by decide +kernel

private theorem box12269_13_gram59_run : box12269_13_gram58_left.bind (run row12269Orientation.signs 2 0xb2858032) = box12269_13_gram59_run0 :=
  box12269_13_gram59_run0_eq

private def box12269_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram59_run0 0 0 3 6 (50342003818983) false).map Grid.toRows)
private def box12269_13_gram59_left : Option (Grid 12) := box12269_13_gram59_leftRows.map Grid.ofRows
private theorem box12269_13_gram59_left_eq : splitChild? row12269Orientation.signs box12269_13_gram59_run0 0 0 3 6 (50342003818983) false = box12269_13_gram59_left := by decide +kernel

private def box12269_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram59_run0 0 0 3 6 (50342003818983) true).map Grid.toRows)
private def box12269_13_gram59_right : Option (Grid 12) := box12269_13_gram59_rightRows.map Grid.ofRows
private theorem box12269_13_gram59_right_eq : splitChild? row12269Orientation.signs box12269_13_gram59_run0 0 0 3 6 (50342003818983) true = box12269_13_gram59_right := by decide +kernel

private def box12269_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram59_left.bind (run row12269Orientation.signs 9 0xb120a276b052a67192767263506365326132))).map Grid.toRows)
private def box12269_13_gram60_run0 : Option (Grid 12) := box12269_13_gram60_run0Rows.map Grid.ofRows
private theorem box12269_13_gram60_run0_eq : (box12269_13_gram59_left.bind (run row12269Orientation.signs 9 0xb120a276b052a67192767263506365326132)) = box12269_13_gram60_run0 := by decide +kernel

private theorem box12269_13_gram60_run : box12269_13_gram59_left.bind (run row12269Orientation.signs 9 0xb120a276b052a67192767263506365326132) = box12269_13_gram60_run0 :=
  box12269_13_gram60_run0_eq

private def box12269_13_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram60_run0 0 0 2 8 (-71619819624454) false).map Grid.toRows)
private def box12269_13_gram60_left : Option (Grid 12) := box12269_13_gram60_leftRows.map Grid.ofRows
private theorem box12269_13_gram60_left_eq : splitChild? row12269Orientation.signs box12269_13_gram60_run0 0 0 2 8 (-71619819624454) false = box12269_13_gram60_left := by decide +kernel

private def box12269_13_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram60_run0 0 0 2 8 (-71619819624454) true).map Grid.toRows)
private def box12269_13_gram60_right : Option (Grid 12) := box12269_13_gram60_rightRows.map Grid.ofRows
private theorem box12269_13_gram60_right_eq : splitChild? row12269Orientation.signs box12269_13_gram60_run0 0 0 2 8 (-71619819624454) true = box12269_13_gram60_right := by decide +kernel

private def box12269_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram60_left.bind (run row12269Orientation.signs 20 0xa194a9b2a1b2a276a2b39281a671a271a941a321a1b2b382b182918281328130b320b285b0828032))).map Grid.toRows)
private def box12269_13_gram61_run0 : Option (Grid 12) := box12269_13_gram61_run0Rows.map Grid.ofRows
private theorem box12269_13_gram61_run0_eq : (box12269_13_gram60_left.bind (run row12269Orientation.signs 20 0xa194a9b2a1b2a276a2b39281a671a271a941a321a1b2b382b182918281328130b320b285b0828032)) = box12269_13_gram61_run0 := by decide +kernel

private theorem box12269_13_gram61_run : box12269_13_gram60_left.bind (run row12269Orientation.signs 20 0xa194a9b2a1b2a276a2b39281a671a271a941a321a1b2b382b182918281328130b320b285b0828032) = box12269_13_gram61_run0 :=
  box12269_13_gram61_run0_eq

def box12269_13_gram61 : Tree 12 := .close 20 0xa194a9b2a1b2a276a2b39281a671a271a941a321a1b2b382b182918281328130b320b285b0828032
private theorem box12269_13_gram61_checked : box12269_13_gram61.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram60_left = true :=
  Tree.checkToFrom_close_eq box12269_13_gram61_run (by decide +kernel)

private def box12269_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram60_right.bind (run row12269Orientation.signs 20 0x32a7a3b672969286a6b3b682b3826382b6328632a2b1b621b321a321b285a194b182918286528132))).map Grid.toRows)
private def box12269_13_gram62_run0 : Option (Grid 12) := box12269_13_gram62_run0Rows.map Grid.ofRows
private theorem box12269_13_gram62_run0_eq : (box12269_13_gram60_right.bind (run row12269Orientation.signs 20 0x32a7a3b672969286a6b3b682b3826382b6328632a2b1b621b321a321b285a194b182918286528132)) = box12269_13_gram62_run0 := by decide +kernel

private theorem box12269_13_gram62_run : box12269_13_gram60_right.bind (run row12269Orientation.signs 20 0x32a7a3b672969286a6b3b682b3826382b6328632a2b1b621b321a321b285a194b182918286528132) = box12269_13_gram62_run0 :=
  box12269_13_gram62_run0_eq

def box12269_13_gram62 : Tree 12 := .close 20 0x32a7a3b672969286a6b3b682b3826382b6328632a2b1b621b321a321b285a194b182918286528132
private theorem box12269_13_gram62_checked : box12269_13_gram62.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram60_right = true :=
  Tree.checkToFrom_close_eq box12269_13_gram62_run (by decide +kernel)

def box12269_13_gram60 : Tree 12 := .split 9 0xb120a276b052a67192767263506365326132 2 8 (-71619819624454) box12269_13_gram61 box12269_13_gram62
private theorem box12269_13_gram60_checked : box12269_13_gram60.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram59_left = true :=
  Tree.checkToFrom_split_eq box12269_13_gram60_run box12269_13_gram60_left_eq box12269_13_gram60_right_eq box12269_13_gram61_checked box12269_13_gram62_checked

private def box12269_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram59_right.bind (run row12269Orientation.signs 29 0xa1b2b132b362b6a7a276a671b721a1b2b132a276b362b6a7a671a1b2b721b120a276b182b082b0527132a6717263816350638652653261326032))).map Grid.toRows)
private def box12269_13_gram63_run0 : Option (Grid 12) := box12269_13_gram63_run0Rows.map Grid.ofRows
private theorem box12269_13_gram63_run0_eq : (box12269_13_gram59_right.bind (run row12269Orientation.signs 29 0xa1b2b132b362b6a7a276a671b721a1b2b132a276b362b6a7a671a1b2b721b120a276b182b082b0527132a6717263816350638652653261326032)) = box12269_13_gram63_run0 := by decide +kernel

private theorem box12269_13_gram63_run : box12269_13_gram59_right.bind (run row12269Orientation.signs 29 0xa1b2b132b362b6a7a276a671b721a1b2b132a276b362b6a7a671a1b2b721b120a276b182b082b0527132a6717263816350638652653261326032) = box12269_13_gram63_run0 :=
  box12269_13_gram63_run0_eq

private def box12269_13_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram63_run0 0 0 2 8 (-71619819624454) false).map Grid.toRows)
private def box12269_13_gram63_left : Option (Grid 12) := box12269_13_gram63_leftRows.map Grid.ofRows
private theorem box12269_13_gram63_left_eq : splitChild? row12269Orientation.signs box12269_13_gram63_run0 0 0 2 8 (-71619819624454) false = box12269_13_gram63_left := by decide +kernel

private def box12269_13_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram63_run0 0 0 2 8 (-71619819624454) true).map Grid.toRows)
private def box12269_13_gram63_right : Option (Grid 12) := box12269_13_gram63_rightRows.map Grid.ofRows
private theorem box12269_13_gram63_right_eq : splitChild? row12269Orientation.signs box12269_13_gram63_run0 0 0 2 8 (-71619819624454) true = box12269_13_gram63_right := by decide +kernel

private def box12269_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram63_left.bind (run row12269Orientation.signs 9 0xb382b362b320b6a7b285b0828032a671b721))).map Grid.toRows)
private def box12269_13_gram64_run0 : Option (Grid 12) := box12269_13_gram64_run0Rows.map Grid.ofRows
private theorem box12269_13_gram64_run0_eq : (box12269_13_gram63_left.bind (run row12269Orientation.signs 9 0xb382b362b320b6a7b285b0828032a671b721)) = box12269_13_gram64_run0 := by decide +kernel

private theorem box12269_13_gram64_run : box12269_13_gram63_left.bind (run row12269Orientation.signs 9 0xb382b362b320b6a7b285b0828032a671b721) = box12269_13_gram64_run0 :=
  box12269_13_gram64_run0_eq

def box12269_13_gram64 : Tree 12 := .close 9 0xb382b362b320b6a7b285b0828032a671b721
private theorem box12269_13_gram64_checked : box12269_13_gram64.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram63_left = true :=
  Tree.checkToFrom_close_eq box12269_13_gram64_run (by decide +kernel)

private def box12269_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram63_right.bind (run row12269Orientation.signs 2 0x86328620))).map Grid.toRows)
private def box12269_13_gram65_run0 : Option (Grid 12) := box12269_13_gram65_run0Rows.map Grid.ofRows
private theorem box12269_13_gram65_run0_eq : (box12269_13_gram63_right.bind (run row12269Orientation.signs 2 0x86328620)) = box12269_13_gram65_run0 := by decide +kernel

private theorem box12269_13_gram65_run : box12269_13_gram63_right.bind (run row12269Orientation.signs 2 0x86328620) = box12269_13_gram65_run0 :=
  box12269_13_gram65_run0_eq

def box12269_13_gram65 : Tree 12 := .close 2 0x86328620
private theorem box12269_13_gram65_checked : box12269_13_gram65.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram63_right = true :=
  Tree.checkToFrom_close_eq box12269_13_gram65_run (by decide +kernel)

def box12269_13_gram63 : Tree 12 := .split 29 0xa1b2b132b362b6a7a276a671b721a1b2b132a276b362b6a7a671a1b2b721b120a276b182b082b0527132a6717263816350638652653261326032 2 8 (-71619819624454) box12269_13_gram64 box12269_13_gram65
private theorem box12269_13_gram63_checked : box12269_13_gram63.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram59_right = true :=
  Tree.checkToFrom_split_eq box12269_13_gram63_run box12269_13_gram63_left_eq box12269_13_gram63_right_eq box12269_13_gram64_checked box12269_13_gram65_checked

def box12269_13_gram59 : Tree 12 := .split 2 0xb2858032 3 6 (50342003818983) box12269_13_gram60 box12269_13_gram63
private theorem box12269_13_gram59_checked : box12269_13_gram59.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram58_left = true :=
  Tree.checkToFrom_split_eq box12269_13_gram59_run box12269_13_gram59_left_eq box12269_13_gram59_right_eq box12269_13_gram60_checked box12269_13_gram63_checked

private def box12269_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram58_right.bind (run row12269Orientation.signs 8 0x81608630631061838163863281328032))).map Grid.toRows)
private def box12269_13_gram66_run0 : Option (Grid 12) := box12269_13_gram66_run0Rows.map Grid.ofRows
private theorem box12269_13_gram66_run0_eq : (box12269_13_gram58_right.bind (run row12269Orientation.signs 8 0x81608630631061838163863281328032)) = box12269_13_gram66_run0 := by decide +kernel

private theorem box12269_13_gram66_run : box12269_13_gram58_right.bind (run row12269Orientation.signs 8 0x81608630631061838163863281328032) = box12269_13_gram66_run0 :=
  box12269_13_gram66_run0_eq

def box12269_13_gram66 : Tree 12 := .close 8 0x81608630631061838163863281328032
private theorem box12269_13_gram66_checked : box12269_13_gram66.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram58_right = true :=
  Tree.checkToFrom_close_eq box12269_13_gram66_run (by decide +kernel)

def box12269_13_gram58 : Tree 12 := .split 2 0x61326032 2 8 (-56973977117079) box12269_13_gram59 box12269_13_gram66
private theorem box12269_13_gram58_checked : box12269_13_gram58.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram57_left = true :=
  Tree.checkToFrom_split_eq box12269_13_gram58_run box12269_13_gram58_left_eq box12269_13_gram58_right_eq box12269_13_gram59_checked box12269_13_gram66_checked

private def box12269_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram57_right.bind (run row12269Orientation.signs 5 0x71327261726361326032))).map Grid.toRows)
private def box12269_13_gram67_run0 : Option (Grid 12) := box12269_13_gram67_run0Rows.map Grid.ofRows
private theorem box12269_13_gram67_run0_eq : (box12269_13_gram57_right.bind (run row12269Orientation.signs 5 0x71327261726361326032)) = box12269_13_gram67_run0 := by decide +kernel

private theorem box12269_13_gram67_run : box12269_13_gram57_right.bind (run row12269Orientation.signs 5 0x71327261726361326032) = box12269_13_gram67_run0 :=
  box12269_13_gram67_run0_eq

private def box12269_13_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram67_run0 0 0 2 8 (-56973977117079) false).map Grid.toRows)
private def box12269_13_gram67_left : Option (Grid 12) := box12269_13_gram67_leftRows.map Grid.ofRows
private theorem box12269_13_gram67_left_eq : splitChild? row12269Orientation.signs box12269_13_gram67_run0 0 0 2 8 (-56973977117079) false = box12269_13_gram67_left := by decide +kernel

private def box12269_13_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram67_run0 0 0 2 8 (-56973977117079) true).map Grid.toRows)
private def box12269_13_gram67_right : Option (Grid 12) := box12269_13_gram67_rightRows.map Grid.ofRows
private theorem box12269_13_gram67_right_eq : splitChild? row12269Orientation.signs box12269_13_gram67_run0 0 0 2 8 (-56973977117079) true = box12269_13_gram67_right := by decide +kernel

private def box12269_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram67_left.bind (run row12269Orientation.signs 9 0x6582b1826082b183b38281628630b2858032))).map Grid.toRows)
private def box12269_13_gram68_run0 : Option (Grid 12) := box12269_13_gram68_run0Rows.map Grid.ofRows
private theorem box12269_13_gram68_run0_eq : (box12269_13_gram67_left.bind (run row12269Orientation.signs 9 0x6582b1826082b183b38281628630b2858032)) = box12269_13_gram68_run0 := by decide +kernel

private theorem box12269_13_gram68_run : box12269_13_gram67_left.bind (run row12269Orientation.signs 9 0x6582b1826082b183b38281628630b2858032) = box12269_13_gram68_run0 :=
  box12269_13_gram68_run0_eq

private def box12269_13_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram68_run0 0 0 3 6 (95661427252294) false).map Grid.toRows)
private def box12269_13_gram68_left : Option (Grid 12) := box12269_13_gram68_leftRows.map Grid.ofRows
private theorem box12269_13_gram68_left_eq : splitChild? row12269Orientation.signs box12269_13_gram68_run0 0 0 3 6 (95661427252294) false = box12269_13_gram68_left := by decide +kernel

private def box12269_13_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram68_run0 0 0 3 6 (95661427252294) true).map Grid.toRows)
private def box12269_13_gram68_right : Option (Grid 12) := box12269_13_gram68_rightRows.map Grid.ofRows
private theorem box12269_13_gram68_right_eq : splitChild? row12269Orientation.signs box12269_13_gram68_run0 0 0 3 6 (95661427252294) true = box12269_13_gram68_right := by decide +kernel

private def box12269_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram68_left.bind (run row12269Orientation.signs 32 0x217371b2b16272b1b6a7b162713272b1a671b721b6a7a1b2b162a671a271b6a7a276a194a1b291b2a671a271b721b120a1b2b182b0828162b0527132a271a276b685726350638652653261326032a671))).map Grid.toRows)
private def box12269_13_gram69_run0 : Option (Grid 12) := box12269_13_gram69_run0Rows.map Grid.ofRows
private theorem box12269_13_gram69_run0_eq : (box12269_13_gram68_left.bind (run row12269Orientation.signs 32 0x217371b2b16272b1b6a7b162713272b1a671b721b6a7a1b2b162a671a271b6a7a276a194a1b291b2a671a271b721b120a1b2b182b0828162b0527132a271a276b685726350638652653261326032a671)) = box12269_13_gram69_run0 := by decide +kernel

private def box12269_13_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram69_run0.bind (run row12269Orientation.signs 8 0x217371b2b16272b1b6a7b162713272b1))).map Grid.toRows)
private def box12269_13_gram69_run32 : Option (Grid 12) := box12269_13_gram69_run32Rows.map Grid.ofRows
private theorem box12269_13_gram69_run32_eq : (box12269_13_gram69_run0.bind (run row12269Orientation.signs 8 0x217371b2b16272b1b6a7b162713272b1)) = box12269_13_gram69_run32 := by decide +kernel

private theorem box12269_13_gram69_run : box12269_13_gram68_left.bind (run row12269Orientation.signs 40 0x217371b2b16272b1b6a7b162713272b1a671b721b6a7a1b2b162a671a271b6a7a276a194a1b291b2a671a271b721b120a1b2b182b0828162b0527132a271a276b685726350638652653261326032a671) = box12269_13_gram69_run32 :=
  run_from_eq row12269Orientation.signs 32 8 0x217371b2b16272b1b6a7b162713272b1a671b721b6a7a1b2b162a671a271b6a7a276a194a1b291b2a671a271b721b120a1b2b182b0828162b0527132a271a276b685726350638652653261326032a671 box12269_13_gram69_run0_eq (box12269_13_gram69_run32_eq)

def box12269_13_gram69 : Tree 12 := .close 40 0x217371b2b16272b1b6a7b162713272b1a671b721b6a7a1b2b162a671a271b6a7a276a194a1b291b2a671a271b721b120a1b2b182b0828162b0527132a271a276b685726350638652653261326032a671
private theorem box12269_13_gram69_checked : box12269_13_gram69.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram68_left = true :=
  Tree.checkToFrom_close_eq box12269_13_gram69_run (by decide +kernel)

private def box12269_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram68_right.bind (run row12269Orientation.signs 11 0x21b721837263b182816286326132b721862186306130))).map Grid.toRows)
private def box12269_13_gram70_run0 : Option (Grid 12) := box12269_13_gram70_run0Rows.map Grid.ofRows
private theorem box12269_13_gram70_run0_eq : (box12269_13_gram68_right.bind (run row12269Orientation.signs 11 0x21b721837263b182816286326132b721862186306130)) = box12269_13_gram70_run0 := by decide +kernel

private theorem box12269_13_gram70_run : box12269_13_gram68_right.bind (run row12269Orientation.signs 11 0x21b721837263b182816286326132b721862186306130) = box12269_13_gram70_run0 :=
  box12269_13_gram70_run0_eq

def box12269_13_gram70 : Tree 12 := .close 11 0x21b721837263b182816286326132b721862186306130
private theorem box12269_13_gram70_checked : box12269_13_gram70.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram68_right = true :=
  Tree.checkToFrom_close_eq box12269_13_gram70_run (by decide +kernel)

def box12269_13_gram68 : Tree 12 := .split 9 0x6582b1826082b183b38281628630b2858032 3 6 (95661427252294) box12269_13_gram69 box12269_13_gram70
private theorem box12269_13_gram68_checked : box12269_13_gram68.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram67_left = true :=
  Tree.checkToFrom_split_eq box12269_13_gram68_run box12269_13_gram68_left_eq box12269_13_gram68_right_eq box12269_13_gram69_checked box12269_13_gram70_checked

private def box12269_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram67_right.bind (run row12269Orientation.signs 3 0x816286328132))).map Grid.toRows)
private def box12269_13_gram71_run0 : Option (Grid 12) := box12269_13_gram71_run0Rows.map Grid.ofRows
private theorem box12269_13_gram71_run0_eq : (box12269_13_gram67_right.bind (run row12269Orientation.signs 3 0x816286328132)) = box12269_13_gram71_run0 := by decide +kernel

private theorem box12269_13_gram71_run : box12269_13_gram67_right.bind (run row12269Orientation.signs 3 0x816286328132) = box12269_13_gram71_run0 :=
  box12269_13_gram71_run0_eq

def box12269_13_gram71 : Tree 12 := .close 3 0x816286328132
private theorem box12269_13_gram71_checked : box12269_13_gram71.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram67_right = true :=
  Tree.checkToFrom_close_eq box12269_13_gram71_run (by decide +kernel)

def box12269_13_gram67 : Tree 12 := .split 5 0x71327261726361326032 2 8 (-56973977117079) box12269_13_gram68 box12269_13_gram71
private theorem box12269_13_gram67_checked : box12269_13_gram67.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram57_right = true :=
  Tree.checkToFrom_split_eq box12269_13_gram67_run box12269_13_gram67_left_eq box12269_13_gram67_right_eq box12269_13_gram68_checked box12269_13_gram71_checked

def box12269_13_gram57 : Tree 12 := .split 0 0x0 3 6 (73001715535639) box12269_13_gram58 box12269_13_gram67
private theorem box12269_13_gram57_checked : box12269_13_gram57.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram47_right = true :=
  Tree.checkToFrom_split_eq box12269_13_gram57_run box12269_13_gram57_left_eq box12269_13_gram57_right_eq box12269_13_gram58_checked box12269_13_gram67_checked

def box12269_13_gram47 : Tree 12 := .split 12 0x321021303210213032102130321061302130321060322130 2 8 (-86265662131829) box12269_13_gram48 box12269_13_gram57
theorem box12269_13_gram47_checked : box12269_13_gram47.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box12269_13_gram47_run box12269_13_gram47_left_eq box12269_13_gram47_right_eq box12269_13_gram48_checked box12269_13_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
