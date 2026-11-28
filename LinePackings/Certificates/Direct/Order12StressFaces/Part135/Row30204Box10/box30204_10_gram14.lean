module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box10.Bounds

/-! # Gram checks for row 30204 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30204_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_10_gram0_right.bind (run row30204Orientation.signs 4 0xa072a37253643264))).map Grid.toRows)
private def box30204_10_gram14_run0 : Option (Grid 12) := box30204_10_gram14_run0Rows.map Grid.ofRows
private theorem box30204_10_gram14_run0_eq : (box30204_10_gram0_right.bind (run row30204Orientation.signs 4 0xa072a37253643264)) = box30204_10_gram14_run0 := by decide +kernel

private theorem box30204_10_gram14_run : box30204_10_gram0_right.bind (run row30204Orientation.signs 4 0xa072a37253643264) = box30204_10_gram14_run0 :=
  box30204_10_gram14_run0_eq

private def box30204_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_10_gram14_run0 0 0 3 4 (108555077628606) false).map Grid.toRows)
private def box30204_10_gram14_left : Option (Grid 12) := box30204_10_gram14_leftRows.map Grid.ofRows
private theorem box30204_10_gram14_left_eq : splitChild? row30204Orientation.signs box30204_10_gram14_run0 0 0 3 4 (108555077628606) false = box30204_10_gram14_left := by decide +kernel

private def box30204_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_10_gram14_run0 0 0 3 4 (108555077628606) true).map Grid.toRows)
private def box30204_10_gram14_right : Option (Grid 12) := box30204_10_gram14_rightRows.map Grid.ofRows
private theorem box30204_10_gram14_right_eq : splitChild? row30204Orientation.signs box30204_10_gram14_run0 0 0 3 4 (108555077628606) true = box30204_10_gram14_right := by decide +kernel

private def box30204_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_10_gram14_left.bind (run row30204Orientation.signs 17 0x82bab2a882a3823080a28263a0632153607282ba32a7a8949864a364326486437643))).map Grid.toRows)
private def box30204_10_gram15_run0 : Option (Grid 12) := box30204_10_gram15_run0Rows.map Grid.ofRows
private theorem box30204_10_gram15_run0_eq : (box30204_10_gram14_left.bind (run row30204Orientation.signs 17 0x82bab2a882a3823080a28263a0632153607282ba32a7a8949864a364326486437643)) = box30204_10_gram15_run0 := by decide +kernel

private theorem box30204_10_gram15_run : box30204_10_gram14_left.bind (run row30204Orientation.signs 17 0x82bab2a882a3823080a28263a0632153607282ba32a7a8949864a364326486437643) = box30204_10_gram15_run0 :=
  box30204_10_gram15_run0_eq

private def box30204_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_10_gram15_run0 0 0 3 4 (94711893091354) false).map Grid.toRows)
private def box30204_10_gram15_left : Option (Grid 12) := box30204_10_gram15_leftRows.map Grid.ofRows
private theorem box30204_10_gram15_left_eq : splitChild? row30204Orientation.signs box30204_10_gram15_run0 0 0 3 4 (94711893091354) false = box30204_10_gram15_left := by decide +kernel

private def box30204_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_10_gram15_run0 0 0 3 4 (94711893091354) true).map Grid.toRows)
private def box30204_10_gram15_right : Option (Grid 12) := box30204_10_gram15_rightRows.map Grid.ofRows
private theorem box30204_10_gram15_right_eq : splitChild? row30204Orientation.signs box30204_10_gram15_run0 0 0 3 4 (94711893091354) true = box30204_10_gram15_right := by decide +kernel

private def box30204_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_10_gram15_left.bind (run row30204Orientation.signs 32 0x3210319721b5719591a43264a16495b3b193b39153913120539742862186619591a49564a164816495b371936143b3915431312082bab2a865a7539754b62186619591a43264a164816495b382a3a593a19361433120539742866195326495b38673654361432143312082bab6a8b3a897a64286ba94326487a376a32143312082bab4a8b2a8ba98b49853a732a793a6a5864286a8948794b3949864a3643264749342638643))).map Grid.toRows)
private def box30204_10_gram16_run0 : Option (Grid 12) := box30204_10_gram16_run0Rows.map Grid.ofRows
private theorem box30204_10_gram16_run0_eq : (box30204_10_gram15_left.bind (run row30204Orientation.signs 32 0x3210319721b5719591a43264a16495b3b193b39153913120539742862186619591a49564a164816495b371936143b3915431312082bab2a865a7539754b62186619591a43264a164816495b382a3a593a19361433120539742866195326495b38673654361432143312082bab6a8b3a897a64286ba94326487a376a32143312082bab4a8b2a8ba98b49853a732a793a6a5864286a8948794b3949864a3643264749342638643)) = box30204_10_gram16_run0 := by decide +kernel

private def box30204_10_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_10_gram16_run0.bind (run row30204Orientation.signs 32 0x3210319721b5719591a43264a16495b3b193b39153913120539742862186619591a49564a164816495b371936143b3915431312082bab2a865a7539754b62186619591a43264a164816495b382a3a593a19361433120539742866195326495b3867365436143))).map Grid.toRows)
private def box30204_10_gram16_run32 : Option (Grid 12) := box30204_10_gram16_run32Rows.map Grid.ofRows
private theorem box30204_10_gram16_run32_eq : (box30204_10_gram16_run0.bind (run row30204Orientation.signs 32 0x3210319721b5719591a43264a16495b3b193b39153913120539742862186619591a49564a164816495b371936143b3915431312082bab2a865a7539754b62186619591a43264a164816495b382a3a593a19361433120539742866195326495b3867365436143)) = box30204_10_gram16_run32 := by decide +kernel

private def box30204_10_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_10_gram16_run32.bind (run row30204Orientation.signs 19 0x3210319721b5719591a43264a16495b3b193b39153913120539742862186619591a49564a164))).map Grid.toRows)
private def box30204_10_gram16_run64 : Option (Grid 12) := box30204_10_gram16_run64Rows.map Grid.ofRows
private theorem box30204_10_gram16_run64_eq : (box30204_10_gram16_run32.bind (run row30204Orientation.signs 19 0x3210319721b5719591a43264a16495b3b193b39153913120539742862186619591a49564a164)) = box30204_10_gram16_run64 := by decide +kernel

private theorem box30204_10_gram16_run : box30204_10_gram15_left.bind (run row30204Orientation.signs 83 0x3210319721b5719591a43264a16495b3b193b39153913120539742862186619591a49564a164816495b371936143b3915431312082bab2a865a7539754b62186619591a43264a164816495b382a3a593a19361433120539742866195326495b38673654361432143312082bab6a8b3a897a64286ba94326487a376a32143312082bab4a8b2a8ba98b49853a732a793a6a5864286a8948794b3949864a3643264749342638643) = box30204_10_gram16_run64 :=
  run_from_eq row30204Orientation.signs 32 51 0x3210319721b5719591a43264a16495b3b193b39153913120539742862186619591a49564a164816495b371936143b3915431312082bab2a865a7539754b62186619591a43264a164816495b382a3a593a19361433120539742866195326495b38673654361432143312082bab6a8b3a897a64286ba94326487a376a32143312082bab4a8b2a8ba98b49853a732a793a6a5864286a8948794b3949864a3643264749342638643 box30204_10_gram16_run0_eq (run_from_eq row30204Orientation.signs 32 19 0x3210319721b5719591a43264a16495b3b193b39153913120539742862186619591a49564a164816495b371936143b3915431312082bab2a865a7539754b62186619591a43264a164816495b382a3a593a19361433120539742866195326495b3867365436143 box30204_10_gram16_run32_eq (box30204_10_gram16_run64_eq))

def box30204_10_gram16 : Tree 12 := .close 83 0x3210319721b5719591a43264a16495b3b193b39153913120539742862186619591a49564a164816495b371936143b3915431312082bab2a865a7539754b62186619591a43264a164816495b382a3a593a19361433120539742866195326495b38673654361432143312082bab6a8b3a897a64286ba94326487a376a32143312082bab4a8b2a8ba98b49853a732a793a6a5864286a8948794b3949864a3643264749342638643
private theorem box30204_10_gram16_checked : box30204_10_gram16.checkToFrom row30204Orientation.signs (fun _ => false) box30204_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box30204_10_gram16_run (by decide +kernel)

private def box30204_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_10_gram15_right.bind (run row30204Orientation.signs 32 0x53415431312032a65496a296218661953195926565749564816495b376a392a37493546365436152213082ba31b9b3a8b2a8ba9853a7a8949864a564a36493645364826432645463426386436543))).map Grid.toRows)
private def box30204_10_gram17_run0 : Option (Grid 12) := box30204_10_gram17_run0Rows.map Grid.ofRows
private theorem box30204_10_gram17_run0_eq : (box30204_10_gram15_right.bind (run row30204Orientation.signs 32 0x53415431312032a65496a296218661953195926565749564816495b376a392a37493546365436152213082ba31b9b3a8b2a8ba9853a7a8949864a564a36493645364826432645463426386436543)) = box30204_10_gram17_run0 := by decide +kernel

private def box30204_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_10_gram17_run0.bind (run row30204Orientation.signs 7 0x53415431312032a65496a2962186))).map Grid.toRows)
private def box30204_10_gram17_run32 : Option (Grid 12) := box30204_10_gram17_run32Rows.map Grid.ofRows
private theorem box30204_10_gram17_run32_eq : (box30204_10_gram17_run0.bind (run row30204Orientation.signs 7 0x53415431312032a65496a2962186)) = box30204_10_gram17_run32 := by decide +kernel

private theorem box30204_10_gram17_run : box30204_10_gram15_right.bind (run row30204Orientation.signs 39 0x53415431312032a65496a296218661953195926565749564816495b376a392a37493546365436152213082ba31b9b3a8b2a8ba9853a7a8949864a564a36493645364826432645463426386436543) = box30204_10_gram17_run32 :=
  run_from_eq row30204Orientation.signs 32 7 0x53415431312032a65496a296218661953195926565749564816495b376a392a37493546365436152213082ba31b9b3a8b2a8ba9853a7a8949864a564a36493645364826432645463426386436543 box30204_10_gram17_run0_eq (box30204_10_gram17_run32_eq)

def box30204_10_gram17 : Tree 12 := .close 39 0x53415431312032a65496a296218661953195926565749564816495b376a392a37493546365436152213082ba31b9b3a8b2a8ba9853a7a8949864a564a36493645364826432645463426386436543
private theorem box30204_10_gram17_checked : box30204_10_gram17.checkToFrom row30204Orientation.signs (fun _ => false) box30204_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box30204_10_gram17_run (by decide +kernel)

def box30204_10_gram15 : Tree 12 := .split 17 0x82bab2a882a3823080a28263a0632153607282ba32a7a8949864a364326486437643 3 4 (94711893091354) box30204_10_gram16 box30204_10_gram17
private theorem box30204_10_gram15_checked : box30204_10_gram15.checkToFrom row30204Orientation.signs (fun _ => false) box30204_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box30204_10_gram15_run box30204_10_gram15_left_eq box30204_10_gram15_right_eq box30204_10_gram16_checked box30204_10_gram17_checked

private def box30204_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_10_gram14_right.bind (run row30204Orientation.signs 2 0x70657643))).map Grid.toRows)
private def box30204_10_gram18_run0 : Option (Grid 12) := box30204_10_gram18_run0Rows.map Grid.ofRows
private theorem box30204_10_gram18_run0_eq : (box30204_10_gram14_right.bind (run row30204Orientation.signs 2 0x70657643)) = box30204_10_gram18_run0 := by decide +kernel

private theorem box30204_10_gram18_run : box30204_10_gram14_right.bind (run row30204Orientation.signs 2 0x70657643) = box30204_10_gram18_run0 :=
  box30204_10_gram18_run0_eq

def box30204_10_gram18 : Tree 12 := .close 2 0x70657643
private theorem box30204_10_gram18_checked : box30204_10_gram18.checkToFrom row30204Orientation.signs (fun _ => false) box30204_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box30204_10_gram18_run (by decide +kernel)

def box30204_10_gram14 : Tree 12 := .split 4 0xa072a37253643264 3 4 (108555077628606) box30204_10_gram15 box30204_10_gram18
theorem box30204_10_gram14_checked : box30204_10_gram14.checkToFrom row30204Orientation.signs (fun _ => false) box30204_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box30204_10_gram14_run box30204_10_gram14_left_eq box30204_10_gram14_right_eq box30204_10_gram15_checked box30204_10_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
