module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.Bounds

/-! # Gram checks for row 12112 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_10_gram124_run : box12112_10_gram123_left.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram123_left :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram123_left

private def box12112_10_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram123_left 0 0 2 3 (47817726452701) false).map Grid.toRows)
private def box12112_10_gram124_left : Option (Grid 12) := box12112_10_gram124_leftRows.map Grid.ofRows
private theorem box12112_10_gram124_left_eq : splitChild? row12112Orientation.signs box12112_10_gram123_left 0 0 2 3 (47817726452701) false = box12112_10_gram124_left := by decide +kernel

private def box12112_10_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram123_left 0 0 2 3 (47817726452701) true).map Grid.toRows)
private def box12112_10_gram124_right : Option (Grid 12) := box12112_10_gram124_rightRows.map Grid.ofRows
private theorem box12112_10_gram124_right_eq : splitChild? row12112Orientation.signs box12112_10_gram123_left 0 0 2 3 (47817726452701) true = box12112_10_gram124_right := by decide +kernel

private def box12112_10_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram124_left.bind (run row12112Orientation.signs 3 0x728386322130))).map Grid.toRows)
private def box12112_10_gram125_run0 : Option (Grid 12) := box12112_10_gram125_run0Rows.map Grid.ofRows
private theorem box12112_10_gram125_run0_eq : (box12112_10_gram124_left.bind (run row12112Orientation.signs 3 0x728386322130)) = box12112_10_gram125_run0 := by decide +kernel

private theorem box12112_10_gram125_run : box12112_10_gram124_left.bind (run row12112Orientation.signs 3 0x728386322130) = box12112_10_gram125_run0 :=
  box12112_10_gram125_run0_eq

private def box12112_10_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram125_run0 0 0 3 6 (-10570404125121) false).map Grid.toRows)
private def box12112_10_gram125_left : Option (Grid 12) := box12112_10_gram125_leftRows.map Grid.ofRows
private theorem box12112_10_gram125_left_eq : splitChild? row12112Orientation.signs box12112_10_gram125_run0 0 0 3 6 (-10570404125121) false = box12112_10_gram125_left := by decide +kernel

private def box12112_10_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram125_run0 0 0 3 6 (-10570404125121) true).map Grid.toRows)
private def box12112_10_gram125_right : Option (Grid 12) := box12112_10_gram125_rightRows.map Grid.ofRows
private theorem box12112_10_gram125_right_eq : splitChild? row12112Orientation.signs box12112_10_gram125_run0 0 0 3 6 (-10570404125121) true = box12112_10_gram125_right := by decide +kernel

private def box12112_10_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram125_left.bind (run row12112Orientation.signs 8 0x75637683867351635162863265326132))).map Grid.toRows)
private def box12112_10_gram126_run0 : Option (Grid 12) := box12112_10_gram126_run0Rows.map Grid.ofRows
private theorem box12112_10_gram126_run0_eq : (box12112_10_gram125_left.bind (run row12112Orientation.signs 8 0x75637683867351635162863265326132)) = box12112_10_gram126_run0 := by decide +kernel

private theorem box12112_10_gram126_run : box12112_10_gram125_left.bind (run row12112Orientation.signs 8 0x75637683867351635162863265326132) = box12112_10_gram126_run0 :=
  box12112_10_gram126_run0_eq

private def box12112_10_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram126_run0 0 0 2 8 (-182465252328024) false).map Grid.toRows)
private def box12112_10_gram126_left : Option (Grid 12) := box12112_10_gram126_leftRows.map Grid.ofRows
private theorem box12112_10_gram126_left_eq : splitChild? row12112Orientation.signs box12112_10_gram126_run0 0 0 2 8 (-182465252328024) false = box12112_10_gram126_left := by decide +kernel

private def box12112_10_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram126_run0 0 0 2 8 (-182465252328024) true).map Grid.toRows)
private def box12112_10_gram126_right : Option (Grid 12) := box12112_10_gram126_rightRows.map Grid.ofRows
private theorem box12112_10_gram126_right_eq : splitChild? row12112Orientation.signs box12112_10_gram126_run0 0 0 2 8 (-182465252328024) true = box12112_10_gram126_right := by decide +kernel

private def box12112_10_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram126_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_10_gram127_run0 : Option (Grid 12) := box12112_10_gram127_run0Rows.map Grid.ofRows
private theorem box12112_10_gram127_run0_eq : (box12112_10_gram126_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_10_gram127_run0 := by decide +kernel

private theorem box12112_10_gram127_run : box12112_10_gram126_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_10_gram127_run0 :=
  box12112_10_gram127_run0_eq

def box12112_10_gram127 : Tree 12 := .close 1 0x8120
private theorem box12112_10_gram127_checked : box12112_10_gram127.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram126_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram127_run (by decide +kernel)

private def box12112_10_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram126_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_10_gram128_run0 : Option (Grid 12) := box12112_10_gram128_run0Rows.map Grid.ofRows
private theorem box12112_10_gram128_run0_eq : (box12112_10_gram126_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_10_gram128_run0 := by decide +kernel

private theorem box12112_10_gram128_run : box12112_10_gram126_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_10_gram128_run0 :=
  box12112_10_gram128_run0_eq

private def box12112_10_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram128_run0 0 0 2 3 (33400640345193) false).map Grid.toRows)
private def box12112_10_gram128_left : Option (Grid 12) := box12112_10_gram128_leftRows.map Grid.ofRows
private theorem box12112_10_gram128_left_eq : splitChild? row12112Orientation.signs box12112_10_gram128_run0 0 0 2 3 (33400640345193) false = box12112_10_gram128_left := by decide +kernel

private def box12112_10_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram128_run0 0 0 2 3 (33400640345193) true).map Grid.toRows)
private def box12112_10_gram128_right : Option (Grid 12) := box12112_10_gram128_rightRows.map Grid.ofRows
private theorem box12112_10_gram128_right_eq : splitChild? row12112Orientation.signs box12112_10_gram128_run0 0 0 2 3 (33400640345193) true = box12112_10_gram128_right := by decide +kernel

private def box12112_10_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram128_left.bind (run row12112Orientation.signs 6 0x927172857532728386322130))).map Grid.toRows)
private def box12112_10_gram129_run0 : Option (Grid 12) := box12112_10_gram129_run0Rows.map Grid.ofRows
private theorem box12112_10_gram129_run0_eq : (box12112_10_gram128_left.bind (run row12112Orientation.signs 6 0x927172857532728386322130)) = box12112_10_gram129_run0 := by decide +kernel

private theorem box12112_10_gram129_run : box12112_10_gram128_left.bind (run row12112Orientation.signs 6 0x927172857532728386322130) = box12112_10_gram129_run0 :=
  box12112_10_gram129_run0_eq

private def box12112_10_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram129_run0 0 0 3 6 (-22592081055775) false).map Grid.toRows)
private def box12112_10_gram129_left : Option (Grid 12) := box12112_10_gram129_leftRows.map Grid.ofRows
private theorem box12112_10_gram129_left_eq : splitChild? row12112Orientation.signs box12112_10_gram129_run0 0 0 3 6 (-22592081055775) false = box12112_10_gram129_left := by decide +kernel

private def box12112_10_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram129_run0 0 0 3 6 (-22592081055775) true).map Grid.toRows)
private def box12112_10_gram129_right : Option (Grid 12) := box12112_10_gram129_rightRows.map Grid.ofRows
private theorem box12112_10_gram129_right_eq : splitChild? row12112Orientation.signs box12112_10_gram129_run0 0 0 3 6 (-22592081055775) true = box12112_10_gram129_right := by decide +kernel

private def box12112_10_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram129_left.bind (run row12112Orientation.signs 5 0x93625062863265326132))).map Grid.toRows)
private def box12112_10_gram130_run0 : Option (Grid 12) := box12112_10_gram130_run0Rows.map Grid.ofRows
private theorem box12112_10_gram130_run0_eq : (box12112_10_gram129_left.bind (run row12112Orientation.signs 5 0x93625062863265326132)) = box12112_10_gram130_run0 := by decide +kernel

private theorem box12112_10_gram130_run : box12112_10_gram129_left.bind (run row12112Orientation.signs 5 0x93625062863265326132) = box12112_10_gram130_run0 :=
  box12112_10_gram130_run0_eq

private def box12112_10_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram130_run0 0 0 2 8 (-170787988178714) false).map Grid.toRows)
private def box12112_10_gram130_left : Option (Grid 12) := box12112_10_gram130_leftRows.map Grid.ofRows
private theorem box12112_10_gram130_left_eq : splitChild? row12112Orientation.signs box12112_10_gram130_run0 0 0 2 8 (-170787988178714) false = box12112_10_gram130_left := by decide +kernel

private def box12112_10_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram130_run0 0 0 2 8 (-170787988178714) true).map Grid.toRows)
private def box12112_10_gram130_right : Option (Grid 12) := box12112_10_gram130_rightRows.map Grid.ofRows
private theorem box12112_10_gram130_right_eq : splitChild? row12112Orientation.signs box12112_10_gram130_run0 0 0 2 8 (-170787988178714) true = box12112_10_gram130_right := by decide +kernel

private def box12112_10_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram130_left.bind (run row12112Orientation.signs 32 0xa372a742a342743242314321439874834263a253a3416431432184904398a3b742632163b372a1729062648140819271436184904210439861978196b376a2857285a87597839062753281327132849143919271907140516031a7216197819691767695a285728593659065819397835163216395827532713270329271619772859365a1949582605275326532713292869176768372839183538250828652863281328032))).map Grid.toRows)
private def box12112_10_gram131_run0 : Option (Grid 12) := box12112_10_gram131_run0Rows.map Grid.ofRows
private theorem box12112_10_gram131_run0_eq : (box12112_10_gram130_left.bind (run row12112Orientation.signs 32 0xa372a742a342743242314321439874834263a253a3416431432184904398a3b742632163b372a1729062648140819271436184904210439861978196b376a2857285a87597839062753281327132849143919271907140516031a7216197819691767695a285728593659065819397835163216395827532713270329271619772859365a1949582605275326532713292869176768372839183538250828652863281328032)) = box12112_10_gram131_run0 := by decide +kernel

private def box12112_10_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram131_run0.bind (run row12112Orientation.signs 32 0xa372a742a342743242314321439874834263a253a3416431432184904398a3b742632163b372a1729062648140819271436184904210439861978196b376a2857285a87597839062753281327132849143919271907140516031a7216197819691767695a285))).map Grid.toRows)
private def box12112_10_gram131_run32 : Option (Grid 12) := box12112_10_gram131_run32Rows.map Grid.ofRows
private theorem box12112_10_gram131_run32_eq : (box12112_10_gram131_run0.bind (run row12112Orientation.signs 32 0xa372a742a342743242314321439874834263a253a3416431432184904398a3b742632163b372a1729062648140819271436184904210439861978196b376a2857285a87597839062753281327132849143919271907140516031a7216197819691767695a285)) = box12112_10_gram131_run32 := by decide +kernel

private def box12112_10_gram131_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram131_run32.bind (run row12112Orientation.signs 19 0xa372a742a342743242314321439874834263a253a3416431432184904398a3b742632163b372))).map Grid.toRows)
private def box12112_10_gram131_run64 : Option (Grid 12) := box12112_10_gram131_run64Rows.map Grid.ofRows
private theorem box12112_10_gram131_run64_eq : (box12112_10_gram131_run32.bind (run row12112Orientation.signs 19 0xa372a742a342743242314321439874834263a253a3416431432184904398a3b742632163b372)) = box12112_10_gram131_run64 := by decide +kernel

private theorem box12112_10_gram131_run : box12112_10_gram130_left.bind (run row12112Orientation.signs 83 0xa372a742a342743242314321439874834263a253a3416431432184904398a3b742632163b372a1729062648140819271436184904210439861978196b376a2857285a87597839062753281327132849143919271907140516031a7216197819691767695a285728593659065819397835163216395827532713270329271619772859365a1949582605275326532713292869176768372839183538250828652863281328032) = box12112_10_gram131_run64 :=
  run_from_eq row12112Orientation.signs 32 51 0xa372a742a342743242314321439874834263a253a3416431432184904398a3b742632163b372a1729062648140819271436184904210439861978196b376a2857285a87597839062753281327132849143919271907140516031a7216197819691767695a285728593659065819397835163216395827532713270329271619772859365a1949582605275326532713292869176768372839183538250828652863281328032 box12112_10_gram131_run0_eq (run_from_eq row12112Orientation.signs 32 19 0xa372a742a342743242314321439874834263a253a3416431432184904398a3b742632163b372a1729062648140819271436184904210439861978196b376a2857285a87597839062753281327132849143919271907140516031a7216197819691767695a285 box12112_10_gram131_run32_eq (box12112_10_gram131_run64_eq))

def box12112_10_gram131 : Tree 12 := .close 83 0xa372a742a342743242314321439874834263a253a3416431432184904398a3b742632163b372a1729062648140819271436184904210439861978196b376a2857285a87597839062753281327132849143919271907140516031a7216197819691767695a285728593659065819397835163216395827532713270329271619772859365a1949582605275326532713292869176768372839183538250828652863281328032
private theorem box12112_10_gram131_checked : box12112_10_gram131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram130_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram131_run (by decide +kernel)

private def box12112_10_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram130_right.bind (run row12112Orientation.signs 5 0x71329286728550828652))).map Grid.toRows)
private def box12112_10_gram132_run0 : Option (Grid 12) := box12112_10_gram132_run0Rows.map Grid.ofRows
private theorem box12112_10_gram132_run0_eq : (box12112_10_gram130_right.bind (run row12112Orientation.signs 5 0x71329286728550828652)) = box12112_10_gram132_run0 := by decide +kernel

private theorem box12112_10_gram132_run : box12112_10_gram130_right.bind (run row12112Orientation.signs 5 0x71329286728550828652) = box12112_10_gram132_run0 :=
  box12112_10_gram132_run0_eq

private def box12112_10_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram132_run0 0 0 2 3 (26192097291439) false).map Grid.toRows)
private def box12112_10_gram132_left : Option (Grid 12) := box12112_10_gram132_leftRows.map Grid.ofRows
private theorem box12112_10_gram132_left_eq : splitChild? row12112Orientation.signs box12112_10_gram132_run0 0 0 2 3 (26192097291439) false = box12112_10_gram132_left := by decide +kernel

private def box12112_10_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram132_run0 0 0 2 3 (26192097291439) true).map Grid.toRows)
private def box12112_10_gram132_right : Option (Grid 12) := box12112_10_gram132_rightRows.map Grid.ofRows
private theorem box12112_10_gram132_right_eq : splitChild? row12112Orientation.signs box12112_10_gram132_run0 0 0 2 3 (26192097291439) true = box12112_10_gram132_right := by decide +kernel

private def box12112_10_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram132_left.bind (run row12112Orientation.signs 32 0x9174916474b2b4327432743164314231431043b2b372b4324251405154ba51bab1a5a194b563b263b372b432b132425154bab563b263b163b372b263b372b263b372b263b37691769172763271324210728351636532613251322130))).map Grid.toRows)
private def box12112_10_gram133_run0 : Option (Grid 12) := box12112_10_gram133_run0Rows.map Grid.ofRows
private theorem box12112_10_gram133_run0_eq : (box12112_10_gram132_left.bind (run row12112Orientation.signs 32 0x9174916474b2b4327432743164314231431043b2b372b4324251405154ba51bab1a5a194b563b263b372b432b132425154bab563b263b163b372b263b372b263b372b263b37691769172763271324210728351636532613251322130)) = box12112_10_gram133_run0 := by decide +kernel

private def box12112_10_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram133_run0.bind (run row12112Orientation.signs 14 0x9174916474b2b4327432743164314231431043b2b372b43242514051))).map Grid.toRows)
private def box12112_10_gram133_run32 : Option (Grid 12) := box12112_10_gram133_run32Rows.map Grid.ofRows
private theorem box12112_10_gram133_run32_eq : (box12112_10_gram133_run0.bind (run row12112Orientation.signs 14 0x9174916474b2b4327432743164314231431043b2b372b43242514051)) = box12112_10_gram133_run32 := by decide +kernel

private theorem box12112_10_gram133_run : box12112_10_gram132_left.bind (run row12112Orientation.signs 46 0x9174916474b2b4327432743164314231431043b2b372b4324251405154ba51bab1a5a194b563b263b372b432b132425154bab563b263b163b372b263b372b263b372b263b37691769172763271324210728351636532613251322130) = box12112_10_gram133_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x9174916474b2b4327432743164314231431043b2b372b4324251405154ba51bab1a5a194b563b263b372b432b132425154bab563b263b163b372b263b372b263b372b263b37691769172763271324210728351636532613251322130 box12112_10_gram133_run0_eq (box12112_10_gram133_run32_eq)

def box12112_10_gram133 : Tree 12 := .close 46 0x9174916474b2b4327432743164314231431043b2b372b4324251405154ba51bab1a5a194b563b263b372b432b132425154bab563b263b163b372b263b372b263b372b263b37691769172763271324210728351636532613251322130
private theorem box12112_10_gram133_checked : box12112_10_gram133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram132_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram133_run (by decide +kernel)

private def box12112_10_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram132_right.bind (run row12112Orientation.signs 13 0x3261619771969783768391839362863276328132613292712130))).map Grid.toRows)
private def box12112_10_gram134_run0 : Option (Grid 12) := box12112_10_gram134_run0Rows.map Grid.ofRows
private theorem box12112_10_gram134_run0_eq : (box12112_10_gram132_right.bind (run row12112Orientation.signs 13 0x3261619771969783768391839362863276328132613292712130)) = box12112_10_gram134_run0 := by decide +kernel

private theorem box12112_10_gram134_run : box12112_10_gram132_right.bind (run row12112Orientation.signs 13 0x3261619771969783768391839362863276328132613292712130) = box12112_10_gram134_run0 :=
  box12112_10_gram134_run0_eq

def box12112_10_gram134 : Tree 12 := .close 13 0x3261619771969783768391839362863276328132613292712130
private theorem box12112_10_gram134_checked : box12112_10_gram134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram132_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram134_run (by decide +kernel)

def box12112_10_gram132 : Tree 12 := .split 5 0x71329286728550828652 2 3 (26192097291439) box12112_10_gram133 box12112_10_gram134
private theorem box12112_10_gram132_checked : box12112_10_gram132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram130_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram132_run box12112_10_gram132_left_eq box12112_10_gram132_right_eq box12112_10_gram133_checked box12112_10_gram134_checked

def box12112_10_gram130 : Tree 12 := .split 5 0x93625062863265326132 2 8 (-170787988178714) box12112_10_gram131 box12112_10_gram132
private theorem box12112_10_gram130_checked : box12112_10_gram130.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram129_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram130_run box12112_10_gram130_left_eq box12112_10_gram130_right_eq box12112_10_gram131_checked box12112_10_gram132_checked

private def box12112_10_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram129_right.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_10_gram135_run0 : Option (Grid 12) := box12112_10_gram135_run0Rows.map Grid.ofRows
private theorem box12112_10_gram135_run0_eq : (box12112_10_gram129_right.bind (run row12112Orientation.signs 1 0x6532)) = box12112_10_gram135_run0 := by decide +kernel

private theorem box12112_10_gram135_run : box12112_10_gram129_right.bind (run row12112Orientation.signs 1 0x6532) = box12112_10_gram135_run0 :=
  box12112_10_gram135_run0_eq

private def box12112_10_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram135_run0 0 0 2 8 (-170787988178714) false).map Grid.toRows)
private def box12112_10_gram135_left : Option (Grid 12) := box12112_10_gram135_leftRows.map Grid.ofRows
private theorem box12112_10_gram135_left_eq : splitChild? row12112Orientation.signs box12112_10_gram135_run0 0 0 2 8 (-170787988178714) false = box12112_10_gram135_left := by decide +kernel

private def box12112_10_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram135_run0 0 0 2 8 (-170787988178714) true).map Grid.toRows)
private def box12112_10_gram135_right : Option (Grid 12) := box12112_10_gram135_rightRows.map Grid.ofRows
private theorem box12112_10_gram135_right_eq : splitChild? row12112Orientation.signs box12112_10_gram135_run0 0 0 2 8 (-170787988178714) true = box12112_10_gram135_right := by decide +kernel

private def box12112_10_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram135_left.bind (run row12112Orientation.signs 32 0xa285a1949183b263b372a8b59365b563b2639582b372a172b263b372b8329271b263b372b263b372b263b372b263b372b263b376a285728576327532713292867285b16575326532728576837583728375638653538286328132))).map Grid.toRows)
private def box12112_10_gram136_run0 : Option (Grid 12) := box12112_10_gram136_run0Rows.map Grid.ofRows
private theorem box12112_10_gram136_run0_eq : (box12112_10_gram135_left.bind (run row12112Orientation.signs 32 0xa285a1949183b263b372a8b59365b563b2639582b372a172b263b372b8329271b263b372b263b372b263b372b263b372b263b376a285728576327532713292867285b16575326532728576837583728375638653538286328132)) = box12112_10_gram136_run0 := by decide +kernel

private def box12112_10_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram136_run0.bind (run row12112Orientation.signs 13 0xa285a1949183b263b372a8b59365b563b2639582b372a172b263))).map Grid.toRows)
private def box12112_10_gram136_run32 : Option (Grid 12) := box12112_10_gram136_run32Rows.map Grid.ofRows
private theorem box12112_10_gram136_run32_eq : (box12112_10_gram136_run0.bind (run row12112Orientation.signs 13 0xa285a1949183b263b372a8b59365b563b2639582b372a172b263)) = box12112_10_gram136_run32 := by decide +kernel

private theorem box12112_10_gram136_run : box12112_10_gram135_left.bind (run row12112Orientation.signs 45 0xa285a1949183b263b372a8b59365b563b2639582b372a172b263b372b8329271b263b372b263b372b263b372b263b372b263b376a285728576327532713292867285b16575326532728576837583728375638653538286328132) = box12112_10_gram136_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xa285a1949183b263b372a8b59365b563b2639582b372a172b263b372b8329271b263b372b263b372b263b372b263b372b263b376a285728576327532713292867285b16575326532728576837583728375638653538286328132 box12112_10_gram136_run0_eq (box12112_10_gram136_run32_eq)

private def box12112_10_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram136_run32 0 0 2 3 (26192097291439) false).map Grid.toRows)
private def box12112_10_gram136_left : Option (Grid 12) := box12112_10_gram136_leftRows.map Grid.ofRows
private theorem box12112_10_gram136_left_eq : splitChild? row12112Orientation.signs box12112_10_gram136_run32 0 0 2 3 (26192097291439) false = box12112_10_gram136_left := by decide +kernel

private def box12112_10_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram136_run32 0 0 2 3 (26192097291439) true).map Grid.toRows)
private def box12112_10_gram136_right : Option (Grid 12) := box12112_10_gram136_rightRows.map Grid.ofRows
private theorem box12112_10_gram136_right_eq : splitChild? row12112Orientation.signs box12112_10_gram136_run32 0 0 2 3 (26192097291439) true = box12112_10_gram136_right := by decide +kernel

private def box12112_10_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram136_left.bind (run row12112Orientation.signs 18 0x51baa1b7b1a5a1949183b56351635382b372a1726532b1328132713261325132a7212130))).map Grid.toRows)
private def box12112_10_gram137_run0 : Option (Grid 12) := box12112_10_gram137_run0Rows.map Grid.ofRows
private theorem box12112_10_gram137_run0_eq : (box12112_10_gram136_left.bind (run row12112Orientation.signs 18 0x51baa1b7b1a5a1949183b56351635382b372a1726532b1328132713261325132a7212130)) = box12112_10_gram137_run0 := by decide +kernel

private theorem box12112_10_gram137_run : box12112_10_gram136_left.bind (run row12112Orientation.signs 18 0x51baa1b7b1a5a1949183b56351635382b372a1726532b1328132713261325132a7212130) = box12112_10_gram137_run0 :=
  box12112_10_gram137_run0_eq

def box12112_10_gram137 : Tree 12 := .close 18 0x51baa1b7b1a5a1949183b56351635382b372a1726532b1328132713261325132a7212130
private theorem box12112_10_gram137_checked : box12112_10_gram137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram136_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram137_run (by decide +kernel)

private def box12112_10_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram136_right.bind (run row12112Orientation.signs 5 0x91839362813292712130))).map Grid.toRows)
private def box12112_10_gram138_run0 : Option (Grid 12) := box12112_10_gram138_run0Rows.map Grid.ofRows
private theorem box12112_10_gram138_run0_eq : (box12112_10_gram136_right.bind (run row12112Orientation.signs 5 0x91839362813292712130)) = box12112_10_gram138_run0 := by decide +kernel

private theorem box12112_10_gram138_run : box12112_10_gram136_right.bind (run row12112Orientation.signs 5 0x91839362813292712130) = box12112_10_gram138_run0 :=
  box12112_10_gram138_run0_eq

def box12112_10_gram138 : Tree 12 := .close 5 0x91839362813292712130
private theorem box12112_10_gram138_checked : box12112_10_gram138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram136_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram138_run (by decide +kernel)

def box12112_10_gram136 : Tree 12 := .split 45 0xa285a1949183b263b372a8b59365b563b2639582b372a172b263b372b8329271b263b372b263b372b263b372b263b372b263b376a285728576327532713292867285b16575326532728576837583728375638653538286328132 2 3 (26192097291439) box12112_10_gram137 box12112_10_gram138
private theorem box12112_10_gram136_checked : box12112_10_gram136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram135_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram136_run box12112_10_gram136_left_eq box12112_10_gram136_right_eq box12112_10_gram137_checked box12112_10_gram138_checked

private def box12112_10_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram135_right.bind (run row12112Orientation.signs 7 0xb376763292867285768350828652))).map Grid.toRows)
private def box12112_10_gram139_run0 : Option (Grid 12) := box12112_10_gram139_run0Rows.map Grid.ofRows
private theorem box12112_10_gram139_run0_eq : (box12112_10_gram135_right.bind (run row12112Orientation.signs 7 0xb376763292867285768350828652)) = box12112_10_gram139_run0 := by decide +kernel

private theorem box12112_10_gram139_run : box12112_10_gram135_right.bind (run row12112Orientation.signs 7 0xb376763292867285768350828652) = box12112_10_gram139_run0 :=
  box12112_10_gram139_run0_eq

private def box12112_10_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram139_run0 0 0 2 3 (26192097291439) false).map Grid.toRows)
private def box12112_10_gram139_left : Option (Grid 12) := box12112_10_gram139_leftRows.map Grid.ofRows
private theorem box12112_10_gram139_left_eq : splitChild? row12112Orientation.signs box12112_10_gram139_run0 0 0 2 3 (26192097291439) false = box12112_10_gram139_left := by decide +kernel

private def box12112_10_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram139_run0 0 0 2 3 (26192097291439) true).map Grid.toRows)
private def box12112_10_gram139_right : Option (Grid 12) := box12112_10_gram139_rightRows.map Grid.ofRows
private theorem box12112_10_gram139_right_eq : splitChild? row12112Orientation.signs box12112_10_gram139_run0 0 0 2 3 (26192097291439) true = box12112_10_gram139_right := by decide +kernel

private def box12112_10_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram139_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054bab563b26343b2b372b43242514051431054bab563b263b163b372405154bab563b263b372b263b37242107283b263516350626532613251322130))).map Grid.toRows)
private def box12112_10_gram140_run0 : Option (Grid 12) := box12112_10_gram140_run0Rows.map Grid.ofRows
private theorem box12112_10_gram140_run0_eq : (box12112_10_gram139_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054bab563b26343b2b372b43242514051431054bab563b263b163b372405154bab563b263b372b263b37242107283b263516350626532613251322130)) = box12112_10_gram140_run0 := by decide +kernel

private def box12112_10_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram140_run0.bind (run row12112Orientation.signs 4 0xb1a4a154b432b132))).map Grid.toRows)
private def box12112_10_gram140_run32 : Option (Grid 12) := box12112_10_gram140_run32Rows.map Grid.ofRows
private theorem box12112_10_gram140_run32_eq : (box12112_10_gram140_run0.bind (run row12112Orientation.signs 4 0xb1a4a154b432b132)) = box12112_10_gram140_run32 := by decide +kernel

private theorem box12112_10_gram140_run : box12112_10_gram139_left.bind (run row12112Orientation.signs 36 0xb1a4a154b432b1324231431054bab563b26343b2b372b43242514051431054bab563b263b163b372405154bab563b263b372b263b37242107283b263516350626532613251322130) = box12112_10_gram140_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb1a4a154b432b1324231431054bab563b26343b2b372b43242514051431054bab563b263b163b372405154bab563b263b372b263b37242107283b263516350626532613251322130 box12112_10_gram140_run0_eq (box12112_10_gram140_run32_eq)

def box12112_10_gram140 : Tree 12 := .close 36 0xb1a4a154b432b1324231431054bab563b26343b2b372b43242514051431054bab563b263b163b372405154bab563b263b372b263b37242107283b263516350626532613251322130
private theorem box12112_10_gram140_checked : box12112_10_gram140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram139_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram140_run (by decide +kernel)

private def box12112_10_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram139_right.bind (run row12112Orientation.signs 32 0x614343626481438142818461423186906480439861978196908642939783807393627032869176918491439170819271907161978196928672859065768372839183936281528632753281327132613251327032603292712130))).map Grid.toRows)
private def box12112_10_gram141_run0 : Option (Grid 12) := box12112_10_gram141_run0Rows.map Grid.ofRows
private theorem box12112_10_gram141_run0_eq : (box12112_10_gram139_right.bind (run row12112Orientation.signs 32 0x614343626481438142818461423186906480439861978196908642939783807393627032869176918491439170819271907161978196928672859065768372839183936281528632753281327132613251327032603292712130)) = box12112_10_gram141_run0 := by decide +kernel

private def box12112_10_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram141_run0.bind (run row12112Orientation.signs 13 0x6143436264814381428184614231869064804398619781969086))).map Grid.toRows)
private def box12112_10_gram141_run32 : Option (Grid 12) := box12112_10_gram141_run32Rows.map Grid.ofRows
private theorem box12112_10_gram141_run32_eq : (box12112_10_gram141_run0.bind (run row12112Orientation.signs 13 0x6143436264814381428184614231869064804398619781969086)) = box12112_10_gram141_run32 := by decide +kernel

private theorem box12112_10_gram141_run : box12112_10_gram139_right.bind (run row12112Orientation.signs 45 0x614343626481438142818461423186906480439861978196908642939783807393627032869176918491439170819271907161978196928672859065768372839183936281528632753281327132613251327032603292712130) = box12112_10_gram141_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x614343626481438142818461423186906480439861978196908642939783807393627032869176918491439170819271907161978196928672859065768372839183936281528632753281327132613251327032603292712130 box12112_10_gram141_run0_eq (box12112_10_gram141_run32_eq)

def box12112_10_gram141 : Tree 12 := .close 45 0x614343626481438142818461423186906480439861978196908642939783807393627032869176918491439170819271907161978196928672859065768372839183936281528632753281327132613251327032603292712130
private theorem box12112_10_gram141_checked : box12112_10_gram141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram139_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram141_run (by decide +kernel)

def box12112_10_gram139 : Tree 12 := .split 7 0xb376763292867285768350828652 2 3 (26192097291439) box12112_10_gram140 box12112_10_gram141
private theorem box12112_10_gram139_checked : box12112_10_gram139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram135_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram139_run box12112_10_gram139_left_eq box12112_10_gram139_right_eq box12112_10_gram140_checked box12112_10_gram141_checked

def box12112_10_gram135 : Tree 12 := .split 1 0x6532 2 8 (-170787988178714) box12112_10_gram136 box12112_10_gram139
private theorem box12112_10_gram135_checked : box12112_10_gram135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram129_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram135_run box12112_10_gram135_left_eq box12112_10_gram135_right_eq box12112_10_gram136_checked box12112_10_gram139_checked

def box12112_10_gram129 : Tree 12 := .split 6 0x927172857532728386322130 3 6 (-22592081055775) box12112_10_gram130 box12112_10_gram135
private theorem box12112_10_gram129_checked : box12112_10_gram129.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram128_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram129_run box12112_10_gram129_left_eq box12112_10_gram129_right_eq box12112_10_gram130_checked box12112_10_gram135_checked

private def box12112_10_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram128_right.bind (run row12112Orientation.signs 12 0x632161988196918393628152863281326132513292712130))).map Grid.toRows)
private def box12112_10_gram142_run0 : Option (Grid 12) := box12112_10_gram142_run0Rows.map Grid.ofRows
private theorem box12112_10_gram142_run0_eq : (box12112_10_gram128_right.bind (run row12112Orientation.signs 12 0x632161988196918393628152863281326132513292712130)) = box12112_10_gram142_run0 := by decide +kernel

private theorem box12112_10_gram142_run : box12112_10_gram128_right.bind (run row12112Orientation.signs 12 0x632161988196918393628152863281326132513292712130) = box12112_10_gram142_run0 :=
  box12112_10_gram142_run0_eq

def box12112_10_gram142 : Tree 12 := .close 12 0x632161988196918393628152863281326132513292712130
private theorem box12112_10_gram142_checked : box12112_10_gram142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram128_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram142_run (by decide +kernel)

def box12112_10_gram128 : Tree 12 := .split 1 0x7285 2 3 (33400640345193) box12112_10_gram129 box12112_10_gram142
private theorem box12112_10_gram128_checked : box12112_10_gram128.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram126_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram128_run box12112_10_gram128_left_eq box12112_10_gram128_right_eq box12112_10_gram129_checked box12112_10_gram142_checked

def box12112_10_gram126 : Tree 12 := .split 8 0x75637683867351635162863265326132 2 8 (-182465252328024) box12112_10_gram127 box12112_10_gram128
private theorem box12112_10_gram126_checked : box12112_10_gram126.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram125_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram126_run box12112_10_gram126_left_eq box12112_10_gram126_right_eq box12112_10_gram127_checked box12112_10_gram128_checked

private def box12112_10_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram125_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132))).map Grid.toRows)
private def box12112_10_gram143_run0 : Option (Grid 12) := box12112_10_gram143_run0Rows.map Grid.ofRows
private theorem box12112_10_gram143_run0_eq : (box12112_10_gram125_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132)) = box12112_10_gram143_run0 := by decide +kernel

private theorem box12112_10_gram143_run : box12112_10_gram125_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132) = box12112_10_gram143_run0 :=
  box12112_10_gram143_run0_eq

private def box12112_10_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram143_run0 0 0 2 8 (-182465252328024) false).map Grid.toRows)
private def box12112_10_gram143_left : Option (Grid 12) := box12112_10_gram143_leftRows.map Grid.ofRows
private theorem box12112_10_gram143_left_eq : splitChild? row12112Orientation.signs box12112_10_gram143_run0 0 0 2 8 (-182465252328024) false = box12112_10_gram143_left := by decide +kernel

private def box12112_10_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram143_run0 0 0 2 8 (-182465252328024) true).map Grid.toRows)
private def box12112_10_gram143_right : Option (Grid 12) := box12112_10_gram143_rightRows.map Grid.ofRows
private theorem box12112_10_gram143_right_eq : splitChild? row12112Orientation.signs box12112_10_gram143_run0 0 0 2 8 (-182465252328024) true = box12112_10_gram143_right := by decide +kernel

private def box12112_10_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram143_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_10_gram144_run0 : Option (Grid 12) := box12112_10_gram144_run0Rows.map Grid.ofRows
private theorem box12112_10_gram144_run0_eq : (box12112_10_gram143_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_10_gram144_run0 := by decide +kernel

private theorem box12112_10_gram144_run : box12112_10_gram143_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_10_gram144_run0 :=
  box12112_10_gram144_run0_eq

def box12112_10_gram144 : Tree 12 := .close 1 0x8120
private theorem box12112_10_gram144_checked : box12112_10_gram144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram143_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram144_run (by decide +kernel)

private def box12112_10_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram143_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_10_gram145_run0 : Option (Grid 12) := box12112_10_gram145_run0Rows.map Grid.ofRows
private theorem box12112_10_gram145_run0_eq : (box12112_10_gram143_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_10_gram145_run0 := by decide +kernel

private theorem box12112_10_gram145_run : box12112_10_gram143_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_10_gram145_run0 :=
  box12112_10_gram145_run0_eq

private def box12112_10_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram145_run0 0 0 2 3 (33400640345193) false).map Grid.toRows)
private def box12112_10_gram145_left : Option (Grid 12) := box12112_10_gram145_leftRows.map Grid.ofRows
private theorem box12112_10_gram145_left_eq : splitChild? row12112Orientation.signs box12112_10_gram145_run0 0 0 2 3 (33400640345193) false = box12112_10_gram145_left := by decide +kernel

private def box12112_10_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram145_run0 0 0 2 3 (33400640345193) true).map Grid.toRows)
private def box12112_10_gram145_right : Option (Grid 12) := box12112_10_gram145_rightRows.map Grid.ofRows
private theorem box12112_10_gram145_right_eq : splitChild? row12112Orientation.signs box12112_10_gram145_run0 0 0 2 3 (33400640345193) true = box12112_10_gram145_right := by decide +kernel

private def box12112_10_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram145_left.bind (run row12112Orientation.signs 8 0x72857532728575324210728351322130))).map Grid.toRows)
private def box12112_10_gram146_run0 : Option (Grid 12) := box12112_10_gram146_run0Rows.map Grid.ofRows
private theorem box12112_10_gram146_run0_eq : (box12112_10_gram145_left.bind (run row12112Orientation.signs 8 0x72857532728575324210728351322130)) = box12112_10_gram146_run0 := by decide +kernel

private theorem box12112_10_gram146_run : box12112_10_gram145_left.bind (run row12112Orientation.signs 8 0x72857532728575324210728351322130) = box12112_10_gram146_run0 :=
  box12112_10_gram146_run0_eq

private def box12112_10_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram146_run0 0 0 3 6 (1451272805532) false).map Grid.toRows)
private def box12112_10_gram146_left : Option (Grid 12) := box12112_10_gram146_leftRows.map Grid.ofRows
private theorem box12112_10_gram146_left_eq : splitChild? row12112Orientation.signs box12112_10_gram146_run0 0 0 3 6 (1451272805532) false = box12112_10_gram146_left := by decide +kernel

private def box12112_10_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram146_run0 0 0 3 6 (1451272805532) true).map Grid.toRows)
private def box12112_10_gram146_right : Option (Grid 12) := box12112_10_gram146_rightRows.map Grid.ofRows
private theorem box12112_10_gram146_right_eq : splitChild? row12112Orientation.signs box12112_10_gram146_run0 0 0 3 6 (1451272805532) true = box12112_10_gram146_right := by decide +kernel

private def box12112_10_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram146_left.bind (run row12112Orientation.signs 5 0xb2635163506265326132))).map Grid.toRows)
private def box12112_10_gram147_run0 : Option (Grid 12) := box12112_10_gram147_run0Rows.map Grid.ofRows
private theorem box12112_10_gram147_run0_eq : (box12112_10_gram146_left.bind (run row12112Orientation.signs 5 0xb2635163506265326132)) = box12112_10_gram147_run0 := by decide +kernel

private theorem box12112_10_gram147_run : box12112_10_gram146_left.bind (run row12112Orientation.signs 5 0xb2635163506265326132) = box12112_10_gram147_run0 :=
  box12112_10_gram147_run0_eq

private def box12112_10_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram147_run0 0 0 2 8 (-170787988178714) false).map Grid.toRows)
private def box12112_10_gram147_left : Option (Grid 12) := box12112_10_gram147_leftRows.map Grid.ofRows
private theorem box12112_10_gram147_left_eq : splitChild? row12112Orientation.signs box12112_10_gram147_run0 0 0 2 8 (-170787988178714) false = box12112_10_gram147_left := by decide +kernel

private def box12112_10_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram147_run0 0 0 2 8 (-170787988178714) true).map Grid.toRows)
private def box12112_10_gram147_right : Option (Grid 12) := box12112_10_gram147_rightRows.map Grid.ofRows
private theorem box12112_10_gram147_right_eq : splitChild? row12112Orientation.signs box12112_10_gram147_run0 0 0 2 8 (-170787988178714) true = box12112_10_gram147_right := by decide +kernel

private def box12112_10_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram147_left.bind (run row12112Orientation.signs 32 0x917474b2b43274327431423143214310429643659183b2636453b37242514051431054ba9365b43242514051431054bab563b2639582b3729271405154bab563b263b372b263b372b263b3727132928672857563b2635163b38776837283b86381638653538250828632))).map Grid.toRows)
private def box12112_10_gram148_run0 : Option (Grid 12) := box12112_10_gram148_run0Rows.map Grid.ofRows
private theorem box12112_10_gram148_run0_eq : (box12112_10_gram147_left.bind (run row12112Orientation.signs 32 0x917474b2b43274327431423143214310429643659183b2636453b37242514051431054ba9365b43242514051431054bab563b2639582b3729271405154bab563b263b372b263b372b263b3727132928672857563b2635163b38776837283b86381638653538250828632)) = box12112_10_gram148_run0 := by decide +kernel

private def box12112_10_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram148_run0.bind (run row12112Orientation.signs 21 0x917474b2b43274327431423143214310429643659183b2636453b37242514051431054ba9365b4324251))).map Grid.toRows)
private def box12112_10_gram148_run32 : Option (Grid 12) := box12112_10_gram148_run32Rows.map Grid.ofRows
private theorem box12112_10_gram148_run32_eq : (box12112_10_gram148_run0.bind (run row12112Orientation.signs 21 0x917474b2b43274327431423143214310429643659183b2636453b37242514051431054ba9365b4324251)) = box12112_10_gram148_run32 := by decide +kernel

private theorem box12112_10_gram148_run : box12112_10_gram147_left.bind (run row12112Orientation.signs 53 0x917474b2b43274327431423143214310429643659183b2636453b37242514051431054ba9365b43242514051431054bab563b2639582b3729271405154bab563b263b372b263b372b263b3727132928672857563b2635163b38776837283b86381638653538250828632) = box12112_10_gram148_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0x917474b2b43274327431423143214310429643659183b2636453b37242514051431054ba9365b43242514051431054bab563b2639582b3729271405154bab563b263b372b263b372b263b3727132928672857563b2635163b38776837283b86381638653538250828632 box12112_10_gram148_run0_eq (box12112_10_gram148_run32_eq)

def box12112_10_gram148 : Tree 12 := .close 53 0x917474b2b43274327431423143214310429643659183b2636453b37242514051431054ba9365b43242514051431054bab563b2639582b3729271405154bab563b263b372b263b372b263b3727132928672857563b2635163b38776837283b86381638653538250828632
private theorem box12112_10_gram148_checked : box12112_10_gram148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram147_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram148_run (by decide +kernel)

private def box12112_10_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram147_right.bind (run row12112Orientation.signs 32 0xb1a4a154b4636453b432431054bab43242314031431043b2b1324251405154bab4324251431054bab372b43242514051431054bab563b263b372405154bab563b263b3727285b263b3727532b263b163b372b263b3727285b263b372753272855082))).map Grid.toRows)
private def box12112_10_gram149_run0 : Option (Grid 12) := box12112_10_gram149_run0Rows.map Grid.ofRows
private theorem box12112_10_gram149_run0_eq : (box12112_10_gram147_right.bind (run row12112Orientation.signs 32 0xb1a4a154b4636453b432431054bab43242314031431043b2b1324251405154bab4324251431054bab372b43242514051431054bab563b263b372405154bab563b263b3727285b263b3727532b263b163b372b263b3727285b263b372753272855082)) = box12112_10_gram149_run0 := by decide +kernel

private def box12112_10_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram149_run0.bind (run row12112Orientation.signs 17 0xb1a4a154b4636453b432431054bab43242314031431043b2b1324251405154bab432))).map Grid.toRows)
private def box12112_10_gram149_run32 : Option (Grid 12) := box12112_10_gram149_run32Rows.map Grid.ofRows
private theorem box12112_10_gram149_run32_eq : (box12112_10_gram149_run0.bind (run row12112Orientation.signs 17 0xb1a4a154b4636453b432431054bab43242314031431043b2b1324251405154bab432)) = box12112_10_gram149_run32 := by decide +kernel

private theorem box12112_10_gram149_run : box12112_10_gram147_right.bind (run row12112Orientation.signs 49 0xb1a4a154b4636453b432431054bab43242314031431043b2b1324251405154bab4324251431054bab372b43242514051431054bab563b263b372405154bab563b263b3727285b263b3727532b263b163b372b263b3727285b263b372753272855082) = box12112_10_gram149_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0xb1a4a154b4636453b432431054bab43242314031431043b2b1324251405154bab4324251431054bab372b43242514051431054bab563b263b372405154bab563b263b3727285b263b3727532b263b163b372b263b3727285b263b372753272855082 box12112_10_gram149_run0_eq (box12112_10_gram149_run32_eq)

def box12112_10_gram149 : Tree 12 := .close 49 0xb1a4a154b4636453b432431054bab43242314031431043b2b1324251405154bab4324251431054bab372b43242514051431054bab563b263b372405154bab563b263b3727285b263b3727532b263b163b372b263b3727285b263b372753272855082
private theorem box12112_10_gram149_checked : box12112_10_gram149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram147_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram149_run (by decide +kernel)

def box12112_10_gram147 : Tree 12 := .split 5 0xb2635163506265326132 2 8 (-170787988178714) box12112_10_gram148 box12112_10_gram149
private theorem box12112_10_gram147_checked : box12112_10_gram147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram146_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram147_run box12112_10_gram147_left_eq box12112_10_gram147_right_eq box12112_10_gram148_checked box12112_10_gram149_checked

private def box12112_10_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram146_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b165b2635163506365326132))).map Grid.toRows)
private def box12112_10_gram150_run0 : Option (Grid 12) := box12112_10_gram150_run0Rows.map Grid.ofRows
private theorem box12112_10_gram150_run0_eq : (box12112_10_gram146_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b165b2635163506365326132)) = box12112_10_gram150_run0 := by decide +kernel

private theorem box12112_10_gram150_run : box12112_10_gram146_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b165b2635163506365326132) = box12112_10_gram150_run0 :=
  box12112_10_gram150_run0_eq

private def box12112_10_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram150_run0 0 0 2 8 (-170787988178714) false).map Grid.toRows)
private def box12112_10_gram150_left : Option (Grid 12) := box12112_10_gram150_leftRows.map Grid.ofRows
private theorem box12112_10_gram150_left_eq : splitChild? row12112Orientation.signs box12112_10_gram150_run0 0 0 2 8 (-170787988178714) false = box12112_10_gram150_left := by decide +kernel

private def box12112_10_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram150_run0 0 0 2 8 (-170787988178714) true).map Grid.toRows)
private def box12112_10_gram150_right : Option (Grid 12) := box12112_10_gram150_rightRows.map Grid.ofRows
private theorem box12112_10_gram150_right_eq : splitChild? row12112Orientation.signs box12112_10_gram150_run0 0 0 2 8 (-170787988178714) true = box12112_10_gram150_right := by decide +kernel

private def box12112_10_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram150_left.bind (run row12112Orientation.signs 32 0x51bab1a4a194b5635163b372a1729172b432b132a7b2a7214310a7b5a2857285b5637563b263b372653271324251405154ba53869286a8b57285768375837283b563b2635163865353825082b372b8328632))).map Grid.toRows)
private def box12112_10_gram151_run0 : Option (Grid 12) := box12112_10_gram151_run0Rows.map Grid.ofRows
private theorem box12112_10_gram151_run0_eq : (box12112_10_gram150_left.bind (run row12112Orientation.signs 32 0x51bab1a4a194b5635163b372a1729172b432b132a7b2a7214310a7b5a2857285b5637563b263b372653271324251405154ba53869286a8b57285768375837283b563b2635163865353825082b372b8328632)) = box12112_10_gram151_run0 := by decide +kernel

private def box12112_10_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram151_run0.bind (run row12112Orientation.signs 9 0x51bab1a4a194b5635163b372a1729172b432))).map Grid.toRows)
private def box12112_10_gram151_run32 : Option (Grid 12) := box12112_10_gram151_run32Rows.map Grid.ofRows
private theorem box12112_10_gram151_run32_eq : (box12112_10_gram151_run0.bind (run row12112Orientation.signs 9 0x51bab1a4a194b5635163b372a1729172b432)) = box12112_10_gram151_run32 := by decide +kernel

private theorem box12112_10_gram151_run : box12112_10_gram150_left.bind (run row12112Orientation.signs 41 0x51bab1a4a194b5635163b372a1729172b432b132a7b2a7214310a7b5a2857285b5637563b263b372653271324251405154ba53869286a8b57285768375837283b563b2635163865353825082b372b8328632) = box12112_10_gram151_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x51bab1a4a194b5635163b372a1729172b432b132a7b2a7214310a7b5a2857285b5637563b263b372653271324251405154ba53869286a8b57285768375837283b563b2635163865353825082b372b8328632 box12112_10_gram151_run0_eq (box12112_10_gram151_run32_eq)

def box12112_10_gram151 : Tree 12 := .close 41 0x51bab1a4a194b5635163b372a1729172b432b132a7b2a7214310a7b5a2857285b5637563b263b372653271324251405154ba53869286a8b57285768375837283b563b2635163865353825082b372b8328632
private theorem box12112_10_gram151_checked : box12112_10_gram151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram150_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram151_run (by decide +kernel)

private def box12112_10_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram150_right.bind (run row12112Orientation.signs 32 0xa254a2b35463426364534253a341431054ba43b2a172b432423140314310a3b6a7b5a285b56343b2b3724251403154ba7285b26343b2b3727532b43271324251431054baa8b5b863b563b263b372405154ba7285b5635082))).map Grid.toRows)
private def box12112_10_gram152_run0 : Option (Grid 12) := box12112_10_gram152_run0Rows.map Grid.ofRows
private theorem box12112_10_gram152_run0_eq : (box12112_10_gram150_right.bind (run row12112Orientation.signs 32 0xa254a2b35463426364534253a341431054ba43b2a172b432423140314310a3b6a7b5a285b56343b2b3724251403154ba7285b26343b2b3727532b43271324251431054baa8b5b863b563b263b372405154ba7285b5635082)) = box12112_10_gram152_run0 := by decide +kernel

private def box12112_10_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram152_run0.bind (run row12112Orientation.signs 12 0xa254a2b35463426364534253a341431054ba43b2a172b432))).map Grid.toRows)
private def box12112_10_gram152_run32 : Option (Grid 12) := box12112_10_gram152_run32Rows.map Grid.ofRows
private theorem box12112_10_gram152_run32_eq : (box12112_10_gram152_run0.bind (run row12112Orientation.signs 12 0xa254a2b35463426364534253a341431054ba43b2a172b432)) = box12112_10_gram152_run32 := by decide +kernel

private theorem box12112_10_gram152_run : box12112_10_gram150_right.bind (run row12112Orientation.signs 44 0xa254a2b35463426364534253a341431054ba43b2a172b432423140314310a3b6a7b5a285b56343b2b3724251403154ba7285b26343b2b3727532b43271324251431054baa8b5b863b563b263b372405154ba7285b5635082) = box12112_10_gram152_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xa254a2b35463426364534253a341431054ba43b2a172b432423140314310a3b6a7b5a285b56343b2b3724251403154ba7285b26343b2b3727532b43271324251431054baa8b5b863b563b263b372405154ba7285b5635082 box12112_10_gram152_run0_eq (box12112_10_gram152_run32_eq)

def box12112_10_gram152 : Tree 12 := .close 44 0xa254a2b35463426364534253a341431054ba43b2a172b432423140314310a3b6a7b5a285b56343b2b3724251403154ba7285b26343b2b3727532b43271324251431054baa8b5b863b563b263b372405154ba7285b5635082
private theorem box12112_10_gram152_checked : box12112_10_gram152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram150_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram152_run (by decide +kernel)

def box12112_10_gram150 : Tree 12 := .split 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b165b2635163506365326132 2 8 (-170787988178714) box12112_10_gram151 box12112_10_gram152
private theorem box12112_10_gram150_checked : box12112_10_gram150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram146_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram150_run box12112_10_gram150_left_eq box12112_10_gram150_right_eq box12112_10_gram151_checked box12112_10_gram152_checked

def box12112_10_gram146 : Tree 12 := .split 8 0x72857532728575324210728351322130 3 6 (1451272805532) box12112_10_gram147 box12112_10_gram150
private theorem box12112_10_gram146_checked : box12112_10_gram146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram145_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram146_run box12112_10_gram146_left_eq box12112_10_gram146_right_eq box12112_10_gram147_checked box12112_10_gram150_checked

private def box12112_10_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram145_right.bind (run row12112Orientation.signs 32 0x6310619860988196908661949071869064806098713270324081907140317285805275327032503284914391903172857283918371835063865393628152863275326532813261325132603292712130))).map Grid.toRows)
private def box12112_10_gram153_run0 : Option (Grid 12) := box12112_10_gram153_run0Rows.map Grid.ofRows
private theorem box12112_10_gram153_run0_eq : (box12112_10_gram145_right.bind (run row12112Orientation.signs 32 0x6310619860988196908661949071869064806098713270324081907140317285805275327032503284914391903172857283918371835063865393628152863275326532813261325132603292712130)) = box12112_10_gram153_run0 := by decide +kernel

private def box12112_10_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram153_run0.bind (run row12112Orientation.signs 8 0x63106198609881969086619490718690))).map Grid.toRows)
private def box12112_10_gram153_run32 : Option (Grid 12) := box12112_10_gram153_run32Rows.map Grid.ofRows
private theorem box12112_10_gram153_run32_eq : (box12112_10_gram153_run0.bind (run row12112Orientation.signs 8 0x63106198609881969086619490718690)) = box12112_10_gram153_run32 := by decide +kernel

private theorem box12112_10_gram153_run : box12112_10_gram145_right.bind (run row12112Orientation.signs 40 0x6310619860988196908661949071869064806098713270324081907140317285805275327032503284914391903172857283918371835063865393628152863275326532813261325132603292712130) = box12112_10_gram153_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x6310619860988196908661949071869064806098713270324081907140317285805275327032503284914391903172857283918371835063865393628152863275326532813261325132603292712130 box12112_10_gram153_run0_eq (box12112_10_gram153_run32_eq)

def box12112_10_gram153 : Tree 12 := .close 40 0x6310619860988196908661949071869064806098713270324081907140317285805275327032503284914391903172857283918371835063865393628152863275326532813261325132603292712130
private theorem box12112_10_gram153_checked : box12112_10_gram153.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram145_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram153_run (by decide +kernel)

def box12112_10_gram145 : Tree 12 := .split 1 0x7285 2 3 (33400640345193) box12112_10_gram146 box12112_10_gram153
private theorem box12112_10_gram145_checked : box12112_10_gram145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram143_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram145_run box12112_10_gram145_left_eq box12112_10_gram145_right_eq box12112_10_gram146_checked box12112_10_gram153_checked

def box12112_10_gram143 : Tree 12 := .split 6 0x756376835163516265326132 2 8 (-182465252328024) box12112_10_gram144 box12112_10_gram145
private theorem box12112_10_gram143_checked : box12112_10_gram143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram125_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram143_run box12112_10_gram143_left_eq box12112_10_gram143_right_eq box12112_10_gram144_checked box12112_10_gram145_checked

def box12112_10_gram125 : Tree 12 := .split 3 0x728386322130 3 6 (-10570404125121) box12112_10_gram126 box12112_10_gram143
private theorem box12112_10_gram125_checked : box12112_10_gram125.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram124_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram125_run box12112_10_gram125_left_eq box12112_10_gram125_right_eq box12112_10_gram126_checked box12112_10_gram143_checked

private def box12112_10_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram124_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_10_gram154_run0 : Option (Grid 12) := box12112_10_gram154_run0Rows.map Grid.ofRows
private theorem box12112_10_gram154_run0_eq : (box12112_10_gram124_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_10_gram154_run0 := by decide +kernel

private theorem box12112_10_gram154_run : box12112_10_gram124_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_10_gram154_run0 :=
  box12112_10_gram154_run0_eq

def box12112_10_gram154 : Tree 12 := .close 1 0x8032
private theorem box12112_10_gram154_checked : box12112_10_gram154.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram124_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram154_run (by decide +kernel)

def box12112_10_gram124 : Tree 12 := .split 0 0x0 2 3 (47817726452701) box12112_10_gram125 box12112_10_gram154
theorem box12112_10_gram124_checked : box12112_10_gram124.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram123_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram124_run box12112_10_gram124_left_eq box12112_10_gram124_right_eq box12112_10_gram125_checked box12112_10_gram154_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
