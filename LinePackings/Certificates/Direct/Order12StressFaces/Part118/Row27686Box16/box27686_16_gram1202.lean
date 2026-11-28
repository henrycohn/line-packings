module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram1202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1086_right.bind (run row27686Orientation.signs 4 0x9230a0317031a351))).map Grid.toRows)
private def box27686_16_gram1202_run0 : Option (Grid 12) := box27686_16_gram1202_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1202_run0_eq : (box27686_16_gram1086_right.bind (run row27686Orientation.signs 4 0x9230a0317031a351)) = box27686_16_gram1202_run0 := by decide +kernel

private theorem box27686_16_gram1202_run : box27686_16_gram1086_right.bind (run row27686Orientation.signs 4 0x9230a0317031a351) = box27686_16_gram1202_run0 :=
  box27686_16_gram1202_run0_eq

private def box27686_16_gram1202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1202_run0 0 0 3 7 (39803604224388) false).map Grid.toRows)
private def box27686_16_gram1202_left : Option (Grid 12) := box27686_16_gram1202_leftRows.map Grid.ofRows
private theorem box27686_16_gram1202_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1202_run0 0 0 3 7 (39803604224388) false = box27686_16_gram1202_left := by decide +kernel

private def box27686_16_gram1202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1202_run0 0 0 3 7 (39803604224388) true).map Grid.toRows)
private def box27686_16_gram1202_right : Option (Grid 12) := box27686_16_gram1202_rightRows.map Grid.ofRows
private theorem box27686_16_gram1202_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1202_run0 0 0 3 7 (39803604224388) true = box27686_16_gram1202_right := by decide +kernel

private def box27686_16_gram1203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1202_left.bind (run row27686Orientation.signs 32 0xa653635287a1a47153714371a031403132a043a781a7a2735273a17332a087a375a371a3a2736372a07287a1a471a3715371a031703132a071a3a273a072a371703132a075a371a3a273a072a37170313270))).map Grid.toRows)
private def box27686_16_gram1203_run0 : Option (Grid 12) := box27686_16_gram1203_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1203_run0_eq : (box27686_16_gram1202_left.bind (run row27686Orientation.signs 32 0xa653635287a1a47153714371a031403132a043a781a7a2735273a17332a087a375a371a3a2736372a07287a1a471a3715371a031703132a071a3a273a072a371703132a075a371a3a273a072a37170313270)) = box27686_16_gram1203_run0 := by decide +kernel

private def box27686_16_gram1203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1203_run0.bind (run row27686Orientation.signs 9 0xa653635287a1a47153714371a031403132a0))).map Grid.toRows)
private def box27686_16_gram1203_run32 : Option (Grid 12) := box27686_16_gram1203_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1203_run32_eq : (box27686_16_gram1203_run0.bind (run row27686Orientation.signs 9 0xa653635287a1a47153714371a031403132a0)) = box27686_16_gram1203_run32 := by decide +kernel

private theorem box27686_16_gram1203_run : box27686_16_gram1202_left.bind (run row27686Orientation.signs 41 0xa653635287a1a47153714371a031403132a043a781a7a2735273a17332a087a375a371a3a2736372a07287a1a471a3715371a031703132a071a3a273a072a371703132a075a371a3a273a072a37170313270) = box27686_16_gram1203_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xa653635287a1a47153714371a031403132a043a781a7a2735273a17332a087a375a371a3a2736372a07287a1a471a3715371a031703132a071a3a273a072a371703132a075a371a3a273a072a37170313270 box27686_16_gram1203_run0_eq (box27686_16_gram1203_run32_eq)

private def box27686_16_gram1203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1203_run32 0 0 3 7 (27866141072741) false).map Grid.toRows)
private def box27686_16_gram1203_left : Option (Grid 12) := box27686_16_gram1203_leftRows.map Grid.ofRows
private theorem box27686_16_gram1203_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1203_run32 0 0 3 7 (27866141072741) false = box27686_16_gram1203_left := by decide +kernel

private def box27686_16_gram1203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1203_run32 0 0 3 7 (27866141072741) true).map Grid.toRows)
private def box27686_16_gram1203_right : Option (Grid 12) := box27686_16_gram1203_rightRows.map Grid.ofRows
private theorem box27686_16_gram1203_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1203_run32 0 0 3 7 (27866141072741) true = box27686_16_gram1203_right := by decide +kernel

private def box27686_16_gram1204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1203_left.bind (run row27686Orientation.signs 32 0x54939562967154715371437197419731762192a0a9409140617575a352a371a321a390a3a2732173a0739143a471a37153714371a03170314031762132a0a94043a761a5a67575a371a321a3a273a1732173a07376a2a371537143717031))).map Grid.toRows)
private def box27686_16_gram1204_run0 : Option (Grid 12) := box27686_16_gram1204_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1204_run0_eq : (box27686_16_gram1203_left.bind (run row27686Orientation.signs 32 0x54939562967154715371437197419731762192a0a9409140617575a352a371a321a390a3a2732173a0739143a471a37153714371a03170314031762132a0a94043a761a5a67575a371a321a3a273a1732173a07376a2a371537143717031)) = box27686_16_gram1204_run0 := by decide +kernel

private def box27686_16_gram1204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1204_run0.bind (run row27686Orientation.signs 15 0x54939562967154715371437197419731762192a0a9409140617575a352a3))).map Grid.toRows)
private def box27686_16_gram1204_run32 : Option (Grid 12) := box27686_16_gram1204_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1204_run32_eq : (box27686_16_gram1204_run0.bind (run row27686Orientation.signs 15 0x54939562967154715371437197419731762192a0a9409140617575a352a3)) = box27686_16_gram1204_run32 := by decide +kernel

private theorem box27686_16_gram1204_run : box27686_16_gram1203_left.bind (run row27686Orientation.signs 47 0x54939562967154715371437197419731762192a0a9409140617575a352a371a321a390a3a2732173a0739143a471a37153714371a03170314031762132a0a94043a761a5a67575a371a321a3a273a1732173a07376a2a371537143717031) = box27686_16_gram1204_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x54939562967154715371437197419731762192a0a9409140617575a352a371a321a390a3a2732173a0739143a471a37153714371a03170314031762132a0a94043a761a5a67575a371a321a3a273a1732173a07376a2a371537143717031 box27686_16_gram1204_run0_eq (box27686_16_gram1204_run32_eq)

def box27686_16_gram1204 : Tree 12 := .close 47 0x54939562967154715371437197419731762192a0a9409140617575a352a371a321a390a3a2732173a0739143a471a37153714371a03170314031762132a0a94043a761a5a67575a371a321a3a273a1732173a07376a2a371537143717031
private theorem box27686_16_gram1204_checked : box27686_16_gram1204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1203_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1204_run (by decide +kernel)

private def box27686_16_gram1205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1203_right.bind (run row27686Orientation.signs 32 0x76416431649063b960a996b8b39898b6617590a3649260529671645197414231a62186217621a9409840914086b9617597a375a392a321a390a380a350a3827352732173914381a2967184715471a3715371437197419731a03150314031762132a0a9409840914043a742a781a761a5a67587a375a371a321a390a380a3a2738273a17321738073914376a2a07287a1a4718471a37153714371a03170314031a62132a0a94084a743a781a761a5a67587a375a371a321a3a273a1732173a653a072a37153717031))).map Grid.toRows)
private def box27686_16_gram1205_run0 : Option (Grid 12) := box27686_16_gram1205_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1205_run0_eq : (box27686_16_gram1203_right.bind (run row27686Orientation.signs 32 0x76416431649063b960a996b8b39898b6617590a3649260529671645197414231a62186217621a9409840914086b9617597a375a392a321a390a380a350a3827352732173914381a2967184715471a3715371437197419731a03150314031762132a0a9409840914043a742a781a761a5a67587a375a371a321a390a380a3a2738273a17321738073914376a2a07287a1a4718471a37153714371a03170314031a62132a0a94084a743a781a761a5a67587a375a371a321a3a273a1732173a653a072a37153717031)) = box27686_16_gram1205_run0 := by decide +kernel

private def box27686_16_gram1205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1205_run0.bind (run row27686Orientation.signs 32 0x76416431649063b960a996b8b39898b6617590a3649260529671645197414231a62186217621a9409840914086b9617597a375a392a321a390a380a350a3827352732173914381a2967184715471a3715371437197419731a03150314031762132a0a9409840914043a742a781a761a5a67587a375a371a321a390a380a3a2738273a17321738073))).map Grid.toRows)
private def box27686_16_gram1205_run32 : Option (Grid 12) := box27686_16_gram1205_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1205_run32_eq : (box27686_16_gram1205_run0.bind (run row27686Orientation.signs 32 0x76416431649063b960a996b8b39898b6617590a3649260529671645197414231a62186217621a9409840914086b9617597a375a392a321a390a380a350a3827352732173914381a2967184715471a3715371437197419731a03150314031762132a0a9409840914043a742a781a761a5a67587a375a371a321a390a380a3a2738273a17321738073)) = box27686_16_gram1205_run32 := by decide +kernel

private def box27686_16_gram1205_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1205_run32.bind (run row27686Orientation.signs 32 0x76416431649063b960a996b8b39898b6617590a3649260529671645197414231a62186217621a9409840914086b9617597a375a392a321a390a380a350a3827352732173914381a2))).map Grid.toRows)
private def box27686_16_gram1205_run64 : Option (Grid 12) := box27686_16_gram1205_run64Rows.map Grid.ofRows
private theorem box27686_16_gram1205_run64_eq : (box27686_16_gram1205_run32.bind (run row27686Orientation.signs 32 0x76416431649063b960a996b8b39898b6617590a3649260529671645197414231a62186217621a9409840914086b9617597a375a392a321a390a380a350a3827352732173914381a2)) = box27686_16_gram1205_run64 := by decide +kernel

private def box27686_16_gram1205_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1205_run64.bind (run row27686Orientation.signs 4 0x76416431649063b9))).map Grid.toRows)
private def box27686_16_gram1205_run96 : Option (Grid 12) := box27686_16_gram1205_run96Rows.map Grid.ofRows
private theorem box27686_16_gram1205_run96_eq : (box27686_16_gram1205_run64.bind (run row27686Orientation.signs 4 0x76416431649063b9)) = box27686_16_gram1205_run96 := by decide +kernel

private theorem box27686_16_gram1205_run : box27686_16_gram1203_right.bind (run row27686Orientation.signs 100 0x76416431649063b960a996b8b39898b6617590a3649260529671645197414231a62186217621a9409840914086b9617597a375a392a321a390a380a350a3827352732173914381a2967184715471a3715371437197419731a03150314031762132a0a9409840914043a742a781a761a5a67587a375a371a321a390a380a3a2738273a17321738073914376a2a07287a1a4718471a37153714371a03170314031a62132a0a94084a743a781a761a5a67587a375a371a321a3a273a1732173a653a072a37153717031) = box27686_16_gram1205_run96 :=
  run_from_eq row27686Orientation.signs 32 68 0x76416431649063b960a996b8b39898b6617590a3649260529671645197414231a62186217621a9409840914086b9617597a375a392a321a390a380a350a3827352732173914381a2967184715471a3715371437197419731a03150314031762132a0a9409840914043a742a781a761a5a67587a375a371a321a390a380a3a2738273a17321738073914376a2a07287a1a4718471a37153714371a03170314031a62132a0a94084a743a781a761a5a67587a375a371a321a3a273a1732173a653a072a37153717031 box27686_16_gram1205_run0_eq (run_from_eq row27686Orientation.signs 32 36 0x76416431649063b960a996b8b39898b6617590a3649260529671645197414231a62186217621a9409840914086b9617597a375a392a321a390a380a350a3827352732173914381a2967184715471a3715371437197419731a03150314031762132a0a9409840914043a742a781a761a5a67587a375a371a321a390a380a3a2738273a17321738073 box27686_16_gram1205_run32_eq (run_from_eq row27686Orientation.signs 32 4 0x76416431649063b960a996b8b39898b6617590a3649260529671645197414231a62186217621a9409840914086b9617597a375a392a321a390a380a350a3827352732173914381a2 box27686_16_gram1205_run64_eq (box27686_16_gram1205_run96_eq)))

def box27686_16_gram1205 : Tree 12 := .close 100 0x76416431649063b960a996b8b39898b6617590a3649260529671645197414231a62186217621a9409840914086b9617597a375a392a321a390a380a350a3827352732173914381a2967184715471a3715371437197419731a03150314031762132a0a9409840914043a742a781a761a5a67587a375a371a321a390a380a3a2738273a17321738073914376a2a07287a1a4718471a37153714371a03170314031a62132a0a94084a743a781a761a5a67587a375a371a321a3a273a1732173a653a072a37153717031
private theorem box27686_16_gram1205_checked : box27686_16_gram1205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1203_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1205_run (by decide +kernel)

def box27686_16_gram1203 : Tree 12 := .split 41 0xa653635287a1a47153714371a031403132a043a781a7a2735273a17332a087a375a371a3a2736372a07287a1a471a3715371a031703132a071a3a273a072a371703132a075a371a3a273a072a37170313270 3 7 (27866141072741) box27686_16_gram1204 box27686_16_gram1205
private theorem box27686_16_gram1203_checked : box27686_16_gram1203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1202_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1203_run box27686_16_gram1203_left_eq box27686_16_gram1203_right_eq box27686_16_gram1204_checked box27686_16_gram1205_checked

private def box27686_16_gram1206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1202_right.bind (run row27686Orientation.signs 14 0x327070a2a273a031327071a5a17575a370a2a371703171a575a3a273))).map Grid.toRows)
private def box27686_16_gram1206_run0 : Option (Grid 12) := box27686_16_gram1206_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1206_run0_eq : (box27686_16_gram1202_right.bind (run row27686Orientation.signs 14 0x327070a2a273a031327071a5a17575a370a2a371703171a575a3a273)) = box27686_16_gram1206_run0 := by decide +kernel

private theorem box27686_16_gram1206_run : box27686_16_gram1202_right.bind (run row27686Orientation.signs 14 0x327070a2a273a031327071a5a17575a370a2a371703171a575a3a273) = box27686_16_gram1206_run0 :=
  box27686_16_gram1206_run0_eq

private def box27686_16_gram1206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1206_run0 0 0 1 7 (-47243310350400) false).map Grid.toRows)
private def box27686_16_gram1206_left : Option (Grid 12) := box27686_16_gram1206_leftRows.map Grid.ofRows
private theorem box27686_16_gram1206_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1206_run0 0 0 1 7 (-47243310350400) false = box27686_16_gram1206_left := by decide +kernel

private def box27686_16_gram1206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1206_run0 0 0 1 7 (-47243310350400) true).map Grid.toRows)
private def box27686_16_gram1206_right : Option (Grid 12) := box27686_16_gram1206_rightRows.map Grid.ofRows
private theorem box27686_16_gram1206_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1206_run0 0 0 1 7 (-47243310350400) true = box27686_16_gram1206_right := by decide +kernel

private def box27686_16_gram1207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1206_left.bind (run row27686Orientation.signs 7 0xa27376a232a0a273a072a3717031))).map Grid.toRows)
private def box27686_16_gram1207_run0 : Option (Grid 12) := box27686_16_gram1207_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1207_run0_eq : (box27686_16_gram1206_left.bind (run row27686Orientation.signs 7 0xa27376a232a0a273a072a3717031)) = box27686_16_gram1207_run0 := by decide +kernel

private theorem box27686_16_gram1207_run : box27686_16_gram1206_left.bind (run row27686Orientation.signs 7 0xa27376a232a0a273a072a3717031) = box27686_16_gram1207_run0 :=
  box27686_16_gram1207_run0_eq

private def box27686_16_gram1207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1207_run0 0 0 1 10 (174872703636134) false).map Grid.toRows)
private def box27686_16_gram1207_left : Option (Grid 12) := box27686_16_gram1207_leftRows.map Grid.ofRows
private theorem box27686_16_gram1207_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1207_run0 0 0 1 10 (174872703636134) false = box27686_16_gram1207_left := by decide +kernel

private def box27686_16_gram1207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1207_run0 0 0 1 10 (174872703636134) true).map Grid.toRows)
private def box27686_16_gram1207_right : Option (Grid 12) := box27686_16_gram1207_rightRows.map Grid.ofRows
private theorem box27686_16_gram1207_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1207_run0 0 0 1 10 (174872703636134) true = box27686_16_gram1207_right := by decide +kernel

private def box27686_16_gram1208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1207_left.bind (run row27686Orientation.signs 5 0x637287a175a1a47132a0))).map Grid.toRows)
private def box27686_16_gram1208_run0 : Option (Grid 12) := box27686_16_gram1208_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1208_run0_eq : (box27686_16_gram1207_left.bind (run row27686Orientation.signs 5 0x637287a175a1a47132a0)) = box27686_16_gram1208_run0 := by decide +kernel

private theorem box27686_16_gram1208_run : box27686_16_gram1207_left.bind (run row27686Orientation.signs 5 0x637287a175a1a47132a0) = box27686_16_gram1208_run0 :=
  box27686_16_gram1208_run0_eq

private def box27686_16_gram1208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1208_run0 0 0 3 7 (51741067376034) false).map Grid.toRows)
private def box27686_16_gram1208_left : Option (Grid 12) := box27686_16_gram1208_leftRows.map Grid.ofRows
private theorem box27686_16_gram1208_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1208_run0 0 0 3 7 (51741067376034) false = box27686_16_gram1208_left := by decide +kernel

private def box27686_16_gram1208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1208_run0 0 0 3 7 (51741067376034) true).map Grid.toRows)
private def box27686_16_gram1208_right : Option (Grid 12) := box27686_16_gram1208_rightRows.map Grid.ofRows
private theorem box27686_16_gram1208_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1208_run0 0 0 3 7 (51741067376034) true = box27686_16_gram1208_right := by decide +kernel

private def box27686_16_gram1209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1208_left.bind (run row27686Orientation.signs 32 0x61a581a2a62132a021a3a273827332a0a94084a721a761a5a2735471a62132a021a761a5a67575a321a3a273a65376536352a031403132a043a787a3a2735273a072a37153717031))).map Grid.toRows)
private def box27686_16_gram1209_run0 : Option (Grid 12) := box27686_16_gram1209_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1209_run0_eq : (box27686_16_gram1208_left.bind (run row27686Orientation.signs 32 0x61a581a2a62132a021a3a273827332a0a94084a721a761a5a2735471a62132a021a761a5a67575a321a3a273a65376536352a031403132a043a787a3a2735273a072a37153717031)) = box27686_16_gram1209_run0 := by decide +kernel

private def box27686_16_gram1209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1209_run0.bind (run row27686Orientation.signs 4 0x61a581a2a62132a0))).map Grid.toRows)
private def box27686_16_gram1209_run32 : Option (Grid 12) := box27686_16_gram1209_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1209_run32_eq : (box27686_16_gram1209_run0.bind (run row27686Orientation.signs 4 0x61a581a2a62132a0)) = box27686_16_gram1209_run32 := by decide +kernel

private theorem box27686_16_gram1209_run : box27686_16_gram1208_left.bind (run row27686Orientation.signs 36 0x61a581a2a62132a021a3a273827332a0a94084a721a761a5a2735471a62132a021a761a5a67575a321a3a273a65376536352a031403132a043a787a3a2735273a072a37153717031) = box27686_16_gram1209_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x61a581a2a62132a021a3a273827332a0a94084a721a761a5a2735471a62132a021a761a5a67575a321a3a273a65376536352a031403132a043a787a3a2735273a072a37153717031 box27686_16_gram1209_run0_eq (box27686_16_gram1209_run32_eq)

private def box27686_16_gram1209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1209_run32 0 0 1 7 (-57824304117915) false).map Grid.toRows)
private def box27686_16_gram1209_left : Option (Grid 12) := box27686_16_gram1209_leftRows.map Grid.ofRows
private theorem box27686_16_gram1209_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1209_run32 0 0 1 7 (-57824304117915) false = box27686_16_gram1209_left := by decide +kernel

private def box27686_16_gram1209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1209_run32 0 0 1 7 (-57824304117915) true).map Grid.toRows)
private def box27686_16_gram1209_right : Option (Grid 12) := box27686_16_gram1209_rightRows.map Grid.ofRows
private theorem box27686_16_gram1209_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1209_run32 0 0 1 7 (-57824304117915) true = box27686_16_gram1209_right := by decide +kernel

private def box27686_16_gram1210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1209_left.bind (run row27686Orientation.signs 32 0x769176819761762186b996b898b6617597a32173967197318621762132a0a9409840914081a721a7617587a375a390a380a3a2732173807391438471a371537143717621))).map Grid.toRows)
private def box27686_16_gram1210_run0 : Option (Grid 12) := box27686_16_gram1210_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1210_run0_eq : (box27686_16_gram1209_left.bind (run row27686Orientation.signs 32 0x769176819761762186b996b898b6617597a32173967197318621762132a0a9409840914081a721a7617587a375a390a380a3a2732173807391438471a371537143717621)) = box27686_16_gram1210_run0 := by decide +kernel

private def box27686_16_gram1210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1210_run0.bind (run row27686Orientation.signs 2 0x76917681))).map Grid.toRows)
private def box27686_16_gram1210_run32 : Option (Grid 12) := box27686_16_gram1210_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1210_run32_eq : (box27686_16_gram1210_run0.bind (run row27686Orientation.signs 2 0x76917681)) = box27686_16_gram1210_run32 := by decide +kernel

private theorem box27686_16_gram1210_run : box27686_16_gram1209_left.bind (run row27686Orientation.signs 34 0x769176819761762186b996b898b6617597a32173967197318621762132a0a9409840914081a721a7617587a375a390a380a3a2732173807391438471a371537143717621) = box27686_16_gram1210_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x769176819761762186b996b898b6617597a32173967197318621762132a0a9409840914081a721a7617587a375a390a380a3a2732173807391438471a371537143717621 box27686_16_gram1210_run0_eq (box27686_16_gram1210_run32_eq)

def box27686_16_gram1210 : Tree 12 := .close 34 0x769176819761762186b996b898b6617597a32173967197318621762132a0a9409840914081a721a7617587a375a390a380a3a2732173807391438471a371537143717621
private theorem box27686_16_gram1210_checked : box27686_16_gram1210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1209_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1210_run (by decide +kernel)

private def box27686_16_gram1211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1209_right.bind (run row27686Orientation.signs 32 0x649060a996b898b690a3967164719731a0314031a621862176216021a9409840914043a781a721a76475617587a375a321a390a380a3a27380739143a07287a1a47184715471a37153714371645170317621))).map Grid.toRows)
private def box27686_16_gram1211_run0 : Option (Grid 12) := box27686_16_gram1211_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1211_run0_eq : (box27686_16_gram1209_right.bind (run row27686Orientation.signs 32 0x649060a996b898b690a3967164719731a0314031a621862176216021a9409840914043a781a721a76475617587a375a321a390a380a3a27380739143a07287a1a47184715471a37153714371645170317621)) = box27686_16_gram1211_run0 := by decide +kernel

private def box27686_16_gram1211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1211_run0.bind (run row27686Orientation.signs 9 0x649060a996b898b690a3967164719731a031))).map Grid.toRows)
private def box27686_16_gram1211_run32 : Option (Grid 12) := box27686_16_gram1211_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1211_run32_eq : (box27686_16_gram1211_run0.bind (run row27686Orientation.signs 9 0x649060a996b898b690a3967164719731a031)) = box27686_16_gram1211_run32 := by decide +kernel

private theorem box27686_16_gram1211_run : box27686_16_gram1209_right.bind (run row27686Orientation.signs 41 0x649060a996b898b690a3967164719731a0314031a621862176216021a9409840914043a781a721a76475617587a375a321a390a380a3a27380739143a07287a1a47184715471a37153714371645170317621) = box27686_16_gram1211_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x649060a996b898b690a3967164719731a0314031a621862176216021a9409840914043a781a721a76475617587a375a321a390a380a3a27380739143a07287a1a47184715471a37153714371645170317621 box27686_16_gram1211_run0_eq (box27686_16_gram1211_run32_eq)

def box27686_16_gram1211 : Tree 12 := .close 41 0x649060a996b898b690a3967164719731a0314031a621862176216021a9409840914043a781a721a76475617587a375a321a390a380a3a27380739143a07287a1a47184715471a37153714371645170317621
private theorem box27686_16_gram1211_checked : box27686_16_gram1211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1209_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1211_run (by decide +kernel)

def box27686_16_gram1209 : Tree 12 := .split 36 0x61a581a2a62132a021a3a273827332a0a94084a721a761a5a2735471a62132a021a761a5a67575a321a3a273a65376536352a031403132a043a787a3a2735273a072a37153717031 1 7 (-57824304117915) box27686_16_gram1210 box27686_16_gram1211
private theorem box27686_16_gram1209_checked : box27686_16_gram1209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1208_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1209_run box27686_16_gram1209_left_eq box27686_16_gram1209_right_eq box27686_16_gram1210_checked box27686_16_gram1211_checked

private def box27686_16_gram1212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1208_right.bind (run row27686Orientation.signs 25 0x61a5a62161a576a2a62121a761a5a27382732173a653635232a0a2735273a031403132a043a787a3a273a072a37153717031))).map Grid.toRows)
private def box27686_16_gram1212_run0 : Option (Grid 12) := box27686_16_gram1212_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1212_run0_eq : (box27686_16_gram1208_right.bind (run row27686Orientation.signs 25 0x61a5a62161a576a2a62121a761a5a27382732173a653635232a0a2735273a031403132a043a787a3a273a072a37153717031)) = box27686_16_gram1212_run0 := by decide +kernel

private theorem box27686_16_gram1212_run : box27686_16_gram1208_right.bind (run row27686Orientation.signs 25 0x61a5a62161a576a2a62121a761a5a27382732173a653635232a0a2735273a031403132a043a787a3a273a072a37153717031) = box27686_16_gram1212_run0 :=
  box27686_16_gram1212_run0_eq

private def box27686_16_gram1212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1212_run0 0 0 1 7 (-57824304117915) false).map Grid.toRows)
private def box27686_16_gram1212_left : Option (Grid 12) := box27686_16_gram1212_leftRows.map Grid.ofRows
private theorem box27686_16_gram1212_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1212_run0 0 0 1 7 (-57824304117915) false = box27686_16_gram1212_left := by decide +kernel

private def box27686_16_gram1212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1212_run0 0 0 1 7 (-57824304117915) true).map Grid.toRows)
private def box27686_16_gram1212_right : Option (Grid 12) := box27686_16_gram1212_rightRows.map Grid.ofRows
private theorem box27686_16_gram1212_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1212_run0 0 0 1 7 (-57824304117915) true = box27686_16_gram1212_right := by decide +kernel

private def box27686_16_gram1213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1212_left.bind (run row27686Orientation.signs 32 0x63b8b39898b696718621762163219840974091402130321086b921a798b6617590a380a3a273827381a280a19671847197419731a03140318621762132a0a94098402130321084a743a732a721a7617587a381a380a3a27321739143a07275a1a471a371437170317621))).map Grid.toRows)
private def box27686_16_gram1213_run0 : Option (Grid 12) := box27686_16_gram1213_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1213_run0_eq : (box27686_16_gram1212_left.bind (run row27686Orientation.signs 32 0x63b8b39898b696718621762163219840974091402130321086b921a798b6617590a380a3a273827381a280a19671847197419731a03140318621762132a0a94098402130321084a743a732a721a7617587a381a380a3a27321739143a07275a1a471a371437170317621)) = box27686_16_gram1213_run0 := by decide +kernel

private def box27686_16_gram1213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1213_run0.bind (run row27686Orientation.signs 21 0x63b8b39898b696718621762163219840974091402130321086b921a798b6617590a380a3a273827381a2))).map Grid.toRows)
private def box27686_16_gram1213_run32 : Option (Grid 12) := box27686_16_gram1213_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1213_run32_eq : (box27686_16_gram1213_run0.bind (run row27686Orientation.signs 21 0x63b8b39898b696718621762163219840974091402130321086b921a798b6617590a380a3a273827381a2)) = box27686_16_gram1213_run32 := by decide +kernel

private theorem box27686_16_gram1213_run : box27686_16_gram1212_left.bind (run row27686Orientation.signs 53 0x63b8b39898b696718621762163219840974091402130321086b921a798b6617590a380a3a273827381a280a19671847197419731a03140318621762132a0a94098402130321084a743a732a721a7617587a381a380a3a27321739143a07275a1a471a371437170317621) = box27686_16_gram1213_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x63b8b39898b696718621762163219840974091402130321086b921a798b6617590a380a3a273827381a280a19671847197419731a03140318621762132a0a94098402130321084a743a732a721a7617587a381a380a3a27321739143a07275a1a471a371437170317621 box27686_16_gram1213_run0_eq (box27686_16_gram1213_run32_eq)

def box27686_16_gram1213 : Tree 12 := .close 53 0x63b8b39898b696718621762163219840974091402130321086b921a798b6617590a380a3a273827381a280a19671847197419731a03140318621762132a0a94098402130321084a743a732a721a7617587a381a380a3a27321739143a07275a1a471a371437170317621
private theorem box27686_16_gram1213_checked : box27686_16_gram1213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1212_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1213_run (by decide +kernel)

private def box27686_16_gram1214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1212_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371))).map Grid.toRows)
private def box27686_16_gram1214_run0 : Option (Grid 12) := box27686_16_gram1214_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1214_run0_eq : (box27686_16_gram1212_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371)) = box27686_16_gram1214_run0 := by decide +kernel

private theorem box27686_16_gram1214_run : box27686_16_gram1212_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371) = box27686_16_gram1214_run0 :=
  box27686_16_gram1214_run0_eq

def box27686_16_gram1214 : Tree 12 := .close 4 0x312032a721a7a371
private theorem box27686_16_gram1214_checked : box27686_16_gram1214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1212_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1214_run (by decide +kernel)

def box27686_16_gram1212 : Tree 12 := .split 25 0x61a5a62161a576a2a62121a761a5a27382732173a653635232a0a2735273a031403132a043a787a3a273a072a37153717031 1 7 (-57824304117915) box27686_16_gram1213 box27686_16_gram1214
private theorem box27686_16_gram1212_checked : box27686_16_gram1212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1208_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1212_run box27686_16_gram1212_left_eq box27686_16_gram1212_right_eq box27686_16_gram1213_checked box27686_16_gram1214_checked

def box27686_16_gram1208 : Tree 12 := .split 5 0x637287a175a1a47132a0 3 7 (51741067376034) box27686_16_gram1209 box27686_16_gram1212
private theorem box27686_16_gram1208_checked : box27686_16_gram1208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1207_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1208_run box27686_16_gram1208_left_eq box27686_16_gram1208_right_eq box27686_16_gram1209_checked box27686_16_gram1212_checked

private def box27686_16_gram1215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1207_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_16_gram1215_run0 : Option (Grid 12) := box27686_16_gram1215_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1215_run0_eq : (box27686_16_gram1207_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_16_gram1215_run0 := by decide +kernel

private theorem box27686_16_gram1215_run : box27686_16_gram1207_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_16_gram1215_run0 :=
  box27686_16_gram1215_run0_eq

def box27686_16_gram1215 : Tree 12 := .close 1 0xa031
private theorem box27686_16_gram1215_checked : box27686_16_gram1215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1207_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1215_run (by decide +kernel)

def box27686_16_gram1207 : Tree 12 := .split 7 0xa27376a232a0a273a072a3717031 1 10 (174872703636134) box27686_16_gram1208 box27686_16_gram1215
private theorem box27686_16_gram1207_checked : box27686_16_gram1207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1206_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1207_run box27686_16_gram1207_left_eq box27686_16_gram1207_right_eq box27686_16_gram1208_checked box27686_16_gram1215_checked

private def box27686_16_gram1216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1206_right.bind (run row27686Orientation.signs 23 0xa37273a132a1a231a321321021a7a17575a321a3a27373a1a37132a0a17575a371a3a273a07273a1a37153717031))).map Grid.toRows)
private def box27686_16_gram1216_run0 : Option (Grid 12) := box27686_16_gram1216_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1216_run0_eq : (box27686_16_gram1206_right.bind (run row27686Orientation.signs 23 0xa37273a132a1a231a321321021a7a17575a321a3a27373a1a37132a0a17575a371a3a273a07273a1a37153717031)) = box27686_16_gram1216_run0 := by decide +kernel

private theorem box27686_16_gram1216_run : box27686_16_gram1206_right.bind (run row27686Orientation.signs 23 0xa37273a132a1a231a321321021a7a17575a321a3a27373a1a37132a0a17575a371a3a273a07273a1a37153717031) = box27686_16_gram1216_run0 :=
  box27686_16_gram1216_run0_eq

def box27686_16_gram1216 : Tree 12 := .close 23 0xa37273a132a1a231a321321021a7a17575a321a3a27373a1a37132a0a17575a371a3a273a07273a1a37153717031
private theorem box27686_16_gram1216_checked : box27686_16_gram1216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1206_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1216_run (by decide +kernel)

def box27686_16_gram1206 : Tree 12 := .split 14 0x327070a2a273a031327071a5a17575a370a2a371703171a575a3a273 1 7 (-47243310350400) box27686_16_gram1207 box27686_16_gram1216
private theorem box27686_16_gram1206_checked : box27686_16_gram1206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1202_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1206_run box27686_16_gram1206_left_eq box27686_16_gram1206_right_eq box27686_16_gram1207_checked box27686_16_gram1216_checked

def box27686_16_gram1202 : Tree 12 := .split 4 0x9230a0317031a351 3 7 (39803604224388) box27686_16_gram1203 box27686_16_gram1206
theorem box27686_16_gram1202_checked : box27686_16_gram1202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1086_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1202_run box27686_16_gram1202_left_eq box27686_16_gram1202_right_eq box27686_16_gram1203_checked box27686_16_gram1206_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
