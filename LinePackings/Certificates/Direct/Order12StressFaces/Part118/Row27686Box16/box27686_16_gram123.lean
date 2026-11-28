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
private def box27686_16_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram122_left.bind (run row27686Orientation.signs 30 0x7031732171303210703173217130213032107031732171302130321070317321713021303210a9749740213032109574217354713271974170417531))).map Grid.toRows)
private def box27686_16_gram123_run0 : Option (Grid 12) := box27686_16_gram123_run0Rows.map Grid.ofRows
private theorem box27686_16_gram123_run0_eq : (box27686_16_gram122_left.bind (run row27686Orientation.signs 30 0x7031732171303210703173217130213032107031732171302130321070317321713021303210a9749740213032109574217354713271974170417531)) = box27686_16_gram123_run0 := by decide +kernel

private theorem box27686_16_gram123_run : box27686_16_gram122_left.bind (run row27686Orientation.signs 30 0x7031732171303210703173217130213032107031732171302130321070317321713021303210a9749740213032109574217354713271974170417531) = box27686_16_gram123_run0 :=
  box27686_16_gram123_run0_eq

private def box27686_16_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram123_run0 0 0 1 10 (160753824860104) false).map Grid.toRows)
private def box27686_16_gram123_left : Option (Grid 12) := box27686_16_gram123_leftRows.map Grid.ofRows
private theorem box27686_16_gram123_left_eq : splitChild? row27686Orientation.signs box27686_16_gram123_run0 0 0 1 10 (160753824860104) false = box27686_16_gram123_left := by decide +kernel

private def box27686_16_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram123_run0 0 0 1 10 (160753824860104) true).map Grid.toRows)
private def box27686_16_gram123_right : Option (Grid 12) := box27686_16_gram123_rightRows.map Grid.ofRows
private theorem box27686_16_gram123_right_eq : splitChild? row27686Orientation.signs box27686_16_gram123_run0 0 0 1 10 (160753824860104) true = box27686_16_gram123_right := by decide +kernel

private def box27686_16_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram123_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_16_gram124_run0 : Option (Grid 12) := box27686_16_gram124_run0Rows.map Grid.ofRows
private theorem box27686_16_gram124_run0_eq : (box27686_16_gram123_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_16_gram124_run0 := by decide +kernel

private theorem box27686_16_gram124_run : box27686_16_gram123_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_16_gram124_run0 :=
  box27686_16_gram124_run0_eq

private def box27686_16_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram124_run0 0 0 1 10 (137666693116435) false).map Grid.toRows)
private def box27686_16_gram124_left : Option (Grid 12) := box27686_16_gram124_leftRows.map Grid.ofRows
private theorem box27686_16_gram124_left_eq : splitChild? row27686Orientation.signs box27686_16_gram124_run0 0 0 1 10 (137666693116435) false = box27686_16_gram124_left := by decide +kernel

private def box27686_16_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram124_run0 0 0 1 10 (137666693116435) true).map Grid.toRows)
private def box27686_16_gram124_right : Option (Grid 12) := box27686_16_gram124_rightRows.map Grid.ofRows
private theorem box27686_16_gram124_right_eq : splitChild? row27686Orientation.signs box27686_16_gram124_run0 0 0 1 10 (137666693116435) true = box27686_16_gram124_right := by decide +kernel

private def box27686_16_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram124_left.bind (run row27686Orientation.signs 4 0xa051504154a1a341))).map Grid.toRows)
private def box27686_16_gram125_run0 : Option (Grid 12) := box27686_16_gram125_run0Rows.map Grid.ofRows
private theorem box27686_16_gram125_run0_eq : (box27686_16_gram124_left.bind (run row27686Orientation.signs 4 0xa051504154a1a341)) = box27686_16_gram125_run0 := by decide +kernel

private theorem box27686_16_gram125_run : box27686_16_gram124_left.bind (run row27686Orientation.signs 4 0xa051504154a1a341) = box27686_16_gram125_run0 :=
  box27686_16_gram125_run0_eq

private def box27686_16_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram125_run0 0 0 3 7 (-11927202408619) false).map Grid.toRows)
private def box27686_16_gram125_left : Option (Grid 12) := box27686_16_gram125_leftRows.map Grid.ofRows
private theorem box27686_16_gram125_left_eq : splitChild? row27686Orientation.signs box27686_16_gram125_run0 0 0 3 7 (-11927202408619) false = box27686_16_gram125_left := by decide +kernel

private def box27686_16_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram125_run0 0 0 3 7 (-11927202408619) true).map Grid.toRows)
private def box27686_16_gram125_right : Option (Grid 12) := box27686_16_gram125_rightRows.map Grid.ofRows
private theorem box27686_16_gram125_right_eq : splitChild? row27686Orientation.signs box27686_16_gram125_run0 0 0 3 7 (-11927202408619) true = box27686_16_gram125_right := by decide +kernel

private def box27686_16_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram125_left.bind (run row27686Orientation.signs 14 0x80a787939870974080a39073a04170319740713087a39073a4717031))).map Grid.toRows)
private def box27686_16_gram126_run0 : Option (Grid 12) := box27686_16_gram126_run0Rows.map Grid.ofRows
private theorem box27686_16_gram126_run0_eq : (box27686_16_gram125_left.bind (run row27686Orientation.signs 14 0x80a787939870974080a39073a04170319740713087a39073a4717031)) = box27686_16_gram126_run0 := by decide +kernel

private theorem box27686_16_gram126_run : box27686_16_gram125_left.bind (run row27686Orientation.signs 14 0x80a787939870974080a39073a04170319740713087a39073a4717031) = box27686_16_gram126_run0 :=
  box27686_16_gram126_run0_eq

private def box27686_16_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram126_run0 0 0 1 7 (-172975245751324) false).map Grid.toRows)
private def box27686_16_gram126_left : Option (Grid 12) := box27686_16_gram126_leftRows.map Grid.ofRows
private theorem box27686_16_gram126_left_eq : splitChild? row27686Orientation.signs box27686_16_gram126_run0 0 0 1 7 (-172975245751324) false = box27686_16_gram126_left := by decide +kernel

private def box27686_16_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram126_run0 0 0 1 7 (-172975245751324) true).map Grid.toRows)
private def box27686_16_gram126_right : Option (Grid 12) := box27686_16_gram126_rightRows.map Grid.ofRows
private theorem box27686_16_gram126_right_eq : splitChild? row27686Orientation.signs box27686_16_gram126_run0 0 0 1 7 (-172975245751324) true = box27686_16_gram126_right := by decide +kernel

private def box27686_16_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram126_left.bind (run row27686Orientation.signs 1 0x7321))).map Grid.toRows)
private def box27686_16_gram127_run0 : Option (Grid 12) := box27686_16_gram127_run0Rows.map Grid.ofRows
private theorem box27686_16_gram127_run0_eq : (box27686_16_gram126_left.bind (run row27686Orientation.signs 1 0x7321)) = box27686_16_gram127_run0 := by decide +kernel

private theorem box27686_16_gram127_run : box27686_16_gram126_left.bind (run row27686Orientation.signs 1 0x7321) = box27686_16_gram127_run0 :=
  box27686_16_gram127_run0_eq

def box27686_16_gram127 : Tree 12 := .close 1 0x7321
private theorem box27686_16_gram127_checked : box27686_16_gram127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram126_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram127_run (by decide +kernel)

private def box27686_16_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram126_right.bind (run row27686Orientation.signs 4 0x73a88793a3719870))).map Grid.toRows)
private def box27686_16_gram128_run0 : Option (Grid 12) := box27686_16_gram128_run0Rows.map Grid.ofRows
private theorem box27686_16_gram128_run0_eq : (box27686_16_gram126_right.bind (run row27686Orientation.signs 4 0x73a88793a3719870)) = box27686_16_gram128_run0 := by decide +kernel

private theorem box27686_16_gram128_run : box27686_16_gram126_right.bind (run row27686Orientation.signs 4 0x73a88793a3719870) = box27686_16_gram128_run0 :=
  box27686_16_gram128_run0_eq

def box27686_16_gram128 : Tree 12 := .close 4 0x73a88793a3719870
private theorem box27686_16_gram128_checked : box27686_16_gram128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram126_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram128_run (by decide +kernel)

def box27686_16_gram126 : Tree 12 := .split 14 0x80a787939870974080a39073a04170319740713087a39073a4717031 1 7 (-172975245751324) box27686_16_gram127 box27686_16_gram128
private theorem box27686_16_gram126_checked : box27686_16_gram126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram125_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram126_run box27686_16_gram126_left_eq box27686_16_gram126_right_eq box27686_16_gram127_checked box27686_16_gram128_checked

private def box27686_16_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram125_right.bind (run row27686Orientation.signs 12 0xa983a9709870a370974087a380a3a0739073703173217130))).map Grid.toRows)
private def box27686_16_gram129_run0 : Option (Grid 12) := box27686_16_gram129_run0Rows.map Grid.ofRows
private theorem box27686_16_gram129_run0_eq : (box27686_16_gram125_right.bind (run row27686Orientation.signs 12 0xa983a9709870a370974087a380a3a0739073703173217130)) = box27686_16_gram129_run0 := by decide +kernel

private theorem box27686_16_gram129_run : box27686_16_gram125_right.bind (run row27686Orientation.signs 12 0xa983a9709870a370974087a380a3a0739073703173217130) = box27686_16_gram129_run0 :=
  box27686_16_gram129_run0_eq

def box27686_16_gram129 : Tree 12 := .close 12 0xa983a9709870a370974087a380a3a0739073703173217130
private theorem box27686_16_gram129_checked : box27686_16_gram129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram125_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram129_run (by decide +kernel)

def box27686_16_gram125 : Tree 12 := .split 4 0xa051504154a1a341 3 7 (-11927202408619) box27686_16_gram126 box27686_16_gram129
private theorem box27686_16_gram125_checked : box27686_16_gram125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram124_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram125_run box27686_16_gram125_left_eq box27686_16_gram125_right_eq box27686_16_gram126_checked box27686_16_gram129_checked

private def box27686_16_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram124_right.bind (run row27686Orientation.signs 10 0x98708793a051987087a380a3507375a1a351a041))).map Grid.toRows)
private def box27686_16_gram130_run0 : Option (Grid 12) := box27686_16_gram130_run0Rows.map Grid.ofRows
private theorem box27686_16_gram130_run0_eq : (box27686_16_gram124_right.bind (run row27686Orientation.signs 10 0x98708793a051987087a380a3507375a1a351a041)) = box27686_16_gram130_run0 := by decide +kernel

private theorem box27686_16_gram130_run : box27686_16_gram124_right.bind (run row27686Orientation.signs 10 0x98708793a051987087a380a3507375a1a351a041) = box27686_16_gram130_run0 :=
  box27686_16_gram130_run0_eq

private def box27686_16_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram130_run0 0 0 3 7 (-11927202408619) false).map Grid.toRows)
private def box27686_16_gram130_left : Option (Grid 12) := box27686_16_gram130_leftRows.map Grid.ofRows
private theorem box27686_16_gram130_left_eq : splitChild? row27686Orientation.signs box27686_16_gram130_run0 0 0 3 7 (-11927202408619) false = box27686_16_gram130_left := by decide +kernel

private def box27686_16_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram130_run0 0 0 3 7 (-11927202408619) true).map Grid.toRows)
private def box27686_16_gram130_right : Option (Grid 12) := box27686_16_gram130_rightRows.map Grid.ofRows
private theorem box27686_16_gram130_right_eq : splitChild? row27686Orientation.signs box27686_16_gram130_run0 0 0 3 7 (-11927202408619) true = box27686_16_gram130_right := by decide +kernel

private def box27686_16_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram130_left.bind (run row27686Orientation.signs 5 0xa0414031a47043707031))).map Grid.toRows)
private def box27686_16_gram131_run0 : Option (Grid 12) := box27686_16_gram131_run0Rows.map Grid.ofRows
private theorem box27686_16_gram131_run0_eq : (box27686_16_gram130_left.bind (run row27686Orientation.signs 5 0xa0414031a47043707031)) = box27686_16_gram131_run0 := by decide +kernel

private theorem box27686_16_gram131_run : box27686_16_gram130_left.bind (run row27686Orientation.signs 5 0xa0414031a47043707031) = box27686_16_gram131_run0 :=
  box27686_16_gram131_run0_eq

private def box27686_16_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram131_run0 0 0 1 7 (-172975245751324) false).map Grid.toRows)
private def box27686_16_gram131_left : Option (Grid 12) := box27686_16_gram131_leftRows.map Grid.ofRows
private theorem box27686_16_gram131_left_eq : splitChild? row27686Orientation.signs box27686_16_gram131_run0 0 0 1 7 (-172975245751324) false = box27686_16_gram131_left := by decide +kernel

private def box27686_16_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram131_run0 0 0 1 7 (-172975245751324) true).map Grid.toRows)
private def box27686_16_gram131_right : Option (Grid 12) := box27686_16_gram131_rightRows.map Grid.ofRows
private theorem box27686_16_gram131_right_eq : splitChild? row27686Orientation.signs box27686_16_gram131_run0 0 0 1 7 (-172975245751324) true = box27686_16_gram131_right := by decide +kernel

private def box27686_16_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram131_left.bind (run row27686Orientation.signs 1 0x7321))).map Grid.toRows)
private def box27686_16_gram132_run0 : Option (Grid 12) := box27686_16_gram132_run0Rows.map Grid.ofRows
private theorem box27686_16_gram132_run0_eq : (box27686_16_gram131_left.bind (run row27686Orientation.signs 1 0x7321)) = box27686_16_gram132_run0 := by decide +kernel

private theorem box27686_16_gram132_run : box27686_16_gram131_left.bind (run row27686Orientation.signs 1 0x7321) = box27686_16_gram132_run0 :=
  box27686_16_gram132_run0_eq

def box27686_16_gram132 : Tree 12 := .close 1 0x7321
private theorem box27686_16_gram132_checked : box27686_16_gram132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram131_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram132_run (by decide +kernel)

private def box27686_16_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram131_right.bind (run row27686Orientation.signs 32 0x85738753753185b973a895b687a3879398739673b573957385737653537175316321a370974021306320b3a9b7a873a8b3988793a983b783987370316021a970974073a8b39885a787a387933271a3517031974073a8879398739073537140319870974087a380a3907375a1a37143717031403143709740))).map Grid.toRows)
private def box27686_16_gram133_run0 : Option (Grid 12) := box27686_16_gram133_run0Rows.map Grid.ofRows
private theorem box27686_16_gram133_run0_eq : (box27686_16_gram131_right.bind (run row27686Orientation.signs 32 0x85738753753185b973a895b687a3879398739673b573957385737653537175316321a370974021306320b3a9b7a873a8b3988793a983b783987370316021a970974073a8b39885a787a387933271a3517031974073a8879398739073537140319870974087a380a3907375a1a37143717031403143709740)) = box27686_16_gram133_run0 := by decide +kernel

private def box27686_16_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram133_run0.bind (run row27686Orientation.signs 28 0x85738753753185b973a895b687a3879398739673b573957385737653537175316321a370974021306320b3a9b7a873a8b3988793a983b783))).map Grid.toRows)
private def box27686_16_gram133_run32 : Option (Grid 12) := box27686_16_gram133_run32Rows.map Grid.ofRows
private theorem box27686_16_gram133_run32_eq : (box27686_16_gram133_run0.bind (run row27686Orientation.signs 28 0x85738753753185b973a895b687a3879398739673b573957385737653537175316321a370974021306320b3a9b7a873a8b3988793a983b783)) = box27686_16_gram133_run32 := by decide +kernel

private theorem box27686_16_gram133_run : box27686_16_gram131_right.bind (run row27686Orientation.signs 60 0x85738753753185b973a895b687a3879398739673b573957385737653537175316321a370974021306320b3a9b7a873a8b3988793a983b783987370316021a970974073a8b39885a787a387933271a3517031974073a8879398739073537140319870974087a380a3907375a1a37143717031403143709740) = box27686_16_gram133_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x85738753753185b973a895b687a3879398739673b573957385737653537175316321a370974021306320b3a9b7a873a8b3988793a983b783987370316021a970974073a8b39885a787a387933271a3517031974073a8879398739073537140319870974087a380a3907375a1a37143717031403143709740 box27686_16_gram133_run0_eq (box27686_16_gram133_run32_eq)

def box27686_16_gram133 : Tree 12 := .close 60 0x85738753753185b973a895b687a3879398739673b573957385737653537175316321a370974021306320b3a9b7a873a8b3988793a983b783987370316021a970974073a8b39885a787a387933271a3517031974073a8879398739073537140319870974087a380a3907375a1a37143717031403143709740
private theorem box27686_16_gram133_checked : box27686_16_gram133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram131_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram133_run (by decide +kernel)

def box27686_16_gram131 : Tree 12 := .split 5 0xa0414031a47043707031 1 7 (-172975245751324) box27686_16_gram132 box27686_16_gram133
private theorem box27686_16_gram131_checked : box27686_16_gram131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram130_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram131_run box27686_16_gram131_left_eq box27686_16_gram131_right_eq box27686_16_gram132_checked box27686_16_gram133_checked

private def box27686_16_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram130_right.bind (run row27686Orientation.signs 7 0x73a8a375879375a1537175317130))).map Grid.toRows)
private def box27686_16_gram134_run0 : Option (Grid 12) := box27686_16_gram134_run0Rows.map Grid.ofRows
private theorem box27686_16_gram134_run0_eq : (box27686_16_gram130_right.bind (run row27686Orientation.signs 7 0x73a8a375879375a1537175317130)) = box27686_16_gram134_run0 := by decide +kernel

private theorem box27686_16_gram134_run : box27686_16_gram130_right.bind (run row27686Orientation.signs 7 0x73a8a375879375a1537175317130) = box27686_16_gram134_run0 :=
  box27686_16_gram134_run0_eq

def box27686_16_gram134 : Tree 12 := .close 7 0x73a8a375879375a1537175317130
private theorem box27686_16_gram134_checked : box27686_16_gram134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram130_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram134_run (by decide +kernel)

def box27686_16_gram130 : Tree 12 := .split 10 0x98708793a051987087a380a3507375a1a351a041 3 7 (-11927202408619) box27686_16_gram131 box27686_16_gram134
private theorem box27686_16_gram130_checked : box27686_16_gram130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram124_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram130_run box27686_16_gram130_left_eq box27686_16_gram130_right_eq box27686_16_gram131_checked box27686_16_gram134_checked

def box27686_16_gram124 : Tree 12 := .split 1 0xa471 1 10 (137666693116435) box27686_16_gram125 box27686_16_gram130
private theorem box27686_16_gram124_checked : box27686_16_gram124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram123_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram124_run box27686_16_gram124_left_eq box27686_16_gram124_right_eq box27686_16_gram125_checked box27686_16_gram130_checked

private def box27686_16_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram123_right.bind (run row27686Orientation.signs 32 0x73a8a37575a3879398535371a35173519740713085b995b8b59885a795b687a375a3879398739673b5739573857376535371a3517351703140316321974071306320b7a8b398437587a375a38793b78398735371a351703140316021987097407130437587a38793907354715371735140319870437587a375a380a3a07354a1a471a451a351))).map Grid.toRows)
private def box27686_16_gram135_run0 : Option (Grid 12) := box27686_16_gram135_run0Rows.map Grid.ofRows
private theorem box27686_16_gram135_run0_eq : (box27686_16_gram123_right.bind (run row27686Orientation.signs 32 0x73a8a37575a3879398535371a35173519740713085b995b8b59885a795b687a375a3879398739673b5739573857376535371a3517351703140316321974071306320b7a8b398437587a375a38793b78398735371a351703140316021987097407130437587a38793907354715371735140319870437587a375a380a3a07354a1a471a451a351)) = box27686_16_gram135_run0 := by decide +kernel

private def box27686_16_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram135_run0.bind (run row27686Orientation.signs 32 0x73a8a37575a3879398535371a35173519740713085b995b8b59885a795b687a375a3879398739673b5739573857376535371a3517351703140316321974071306320b7a8b398))).map Grid.toRows)
private def box27686_16_gram135_run32 : Option (Grid 12) := box27686_16_gram135_run32Rows.map Grid.ofRows
private theorem box27686_16_gram135_run32_eq : (box27686_16_gram135_run0.bind (run row27686Orientation.signs 32 0x73a8a37575a3879398535371a35173519740713085b995b8b59885a795b687a375a3879398739673b5739573857376535371a3517351703140316321974071306320b7a8b398)) = box27686_16_gram135_run32 := by decide +kernel

private def box27686_16_gram135_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram135_run32.bind (run row27686Orientation.signs 3 0x73a8a37575a3))).map Grid.toRows)
private def box27686_16_gram135_run64 : Option (Grid 12) := box27686_16_gram135_run64Rows.map Grid.ofRows
private theorem box27686_16_gram135_run64_eq : (box27686_16_gram135_run32.bind (run row27686Orientation.signs 3 0x73a8a37575a3)) = box27686_16_gram135_run64 := by decide +kernel

private theorem box27686_16_gram135_run : box27686_16_gram123_right.bind (run row27686Orientation.signs 67 0x73a8a37575a3879398535371a35173519740713085b995b8b59885a795b687a375a3879398739673b5739573857376535371a3517351703140316321974071306320b7a8b398437587a375a38793b78398735371a351703140316021987097407130437587a38793907354715371735140319870437587a375a380a3a07354a1a471a451a351) = box27686_16_gram135_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x73a8a37575a3879398535371a35173519740713085b995b8b59885a795b687a375a3879398739673b5739573857376535371a3517351703140316321974071306320b7a8b398437587a375a38793b78398735371a351703140316021987097407130437587a38793907354715371735140319870437587a375a380a3a07354a1a471a451a351 box27686_16_gram135_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x73a8a37575a3879398535371a35173519740713085b995b8b59885a795b687a375a3879398739673b5739573857376535371a3517351703140316321974071306320b7a8b398 box27686_16_gram135_run32_eq (box27686_16_gram135_run64_eq))

def box27686_16_gram135 : Tree 12 := .close 67 0x73a8a37575a3879398535371a35173519740713085b995b8b59885a795b687a375a3879398739673b5739573857376535371a3517351703140316321974071306320b7a8b398437587a375a38793b78398735371a351703140316021987097407130437587a38793907354715371735140319870437587a375a380a3a07354a1a471a451a351
private theorem box27686_16_gram135_checked : box27686_16_gram135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram123_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram135_run (by decide +kernel)

def box27686_16_gram123 : Tree 12 := .split 30 0x7031732171303210703173217130213032107031732171302130321070317321713021303210a9749740213032109574217354713271974170417531 1 10 (160753824860104) box27686_16_gram124 box27686_16_gram135
theorem box27686_16_gram123_checked : box27686_16_gram123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram122_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram123_run box27686_16_gram123_left_eq box27686_16_gram123_right_eq box27686_16_gram124_checked box27686_16_gram135_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
