module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram2066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2065_left.bind (run row27686Orientation.signs 21 0x21303210217321303210217321303210a2732173213032102173765361522130321052732173a3712130))).map Grid.toRows)
private def box27686_27_gram2066_run0 : Option (Grid 12) := box27686_27_gram2066_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2066_run0_eq : (box27686_27_gram2065_left.bind (run row27686Orientation.signs 21 0x21303210217321303210217321303210a2732173213032102173765361522130321052732173a3712130)) = box27686_27_gram2066_run0 := by decide +kernel

private theorem box27686_27_gram2066_run : box27686_27_gram2065_left.bind (run row27686Orientation.signs 21 0x21303210217321303210217321303210a2732173213032102173765361522130321052732173a3712130) = box27686_27_gram2066_run0 :=
  box27686_27_gram2066_run0_eq

private def box27686_27_gram2066_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2066_run0 0 0 1 10 (129890654105473) false).map Grid.toRows)
private def box27686_27_gram2066_left : Option (Grid 12) := box27686_27_gram2066_leftRows.map Grid.ofRows
private theorem box27686_27_gram2066_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2066_run0 0 0 1 10 (129890654105473) false = box27686_27_gram2066_left := by decide +kernel

private def box27686_27_gram2066_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2066_run0 0 0 1 10 (129890654105473) true).map Grid.toRows)
private def box27686_27_gram2066_right : Option (Grid 12) := box27686_27_gram2066_rightRows.map Grid.ofRows
private theorem box27686_27_gram2066_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2066_run0 0 0 1 10 (129890654105473) true = box27686_27_gram2066_right := by decide +kernel

private def box27686_27_gram2067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2066_left.bind (run row27686Orientation.signs 8 0x9140403143a761a587a154a1a471a621))).map Grid.toRows)
private def box27686_27_gram2067_run0 : Option (Grid 12) := box27686_27_gram2067_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2067_run0_eq : (box27686_27_gram2066_left.bind (run row27686Orientation.signs 8 0x9140403143a761a587a154a1a471a621)) = box27686_27_gram2067_run0 := by decide +kernel

private theorem box27686_27_gram2067_run : box27686_27_gram2066_left.bind (run row27686Orientation.signs 8 0x9140403143a761a587a154a1a471a621) = box27686_27_gram2067_run0 :=
  box27686_27_gram2067_run0_eq

private def box27686_27_gram2067_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2067_run0 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram2067_left : Option (Grid 12) := box27686_27_gram2067_leftRows.map Grid.ofRows
private theorem box27686_27_gram2067_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2067_run0 0 0 1 7 (-39416545444152) false = box27686_27_gram2067_left := by decide +kernel

private def box27686_27_gram2067_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2067_run0 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram2067_right : Option (Grid 12) := box27686_27_gram2067_rightRows.map Grid.ofRows
private theorem box27686_27_gram2067_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2067_run0 0 0 1 7 (-39416545444152) true = box27686_27_gram2067_right := by decide +kernel

private def box27686_27_gram2068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2067_left.bind (run row27686Orientation.signs 4 0x61a5a62175a1a471))).map Grid.toRows)
private def box27686_27_gram2068_run0 : Option (Grid 12) := box27686_27_gram2068_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2068_run0_eq : (box27686_27_gram2067_left.bind (run row27686Orientation.signs 4 0x61a5a62175a1a471)) = box27686_27_gram2068_run0 := by decide +kernel

private theorem box27686_27_gram2068_run : box27686_27_gram2067_left.bind (run row27686Orientation.signs 4 0x61a5a62175a1a471) = box27686_27_gram2068_run0 :=
  box27686_27_gram2068_run0_eq

private def box27686_27_gram2068_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2068_run0 0 0 3 7 (26419243361390) false).map Grid.toRows)
private def box27686_27_gram2068_left : Option (Grid 12) := box27686_27_gram2068_leftRows.map Grid.ofRows
private theorem box27686_27_gram2068_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2068_run0 0 0 3 7 (26419243361390) false = box27686_27_gram2068_left := by decide +kernel

private def box27686_27_gram2068_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2068_run0 0 0 3 7 (26419243361390) true).map Grid.toRows)
private def box27686_27_gram2068_right : Option (Grid 12) := box27686_27_gram2068_rightRows.map Grid.ofRows
private theorem box27686_27_gram2068_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2068_run0 0 0 3 7 (26419243361390) true = box27686_27_gram2068_right := by decide +kernel

private def box27686_27_gram2069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2068_left.bind (run row27686Orientation.signs 21 0x5371a9402130321075a3a273827340312130321043a7a97487a32173a07391437032a371537143717031))).map Grid.toRows)
private def box27686_27_gram2069_run0 : Option (Grid 12) := box27686_27_gram2069_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2069_run0_eq : (box27686_27_gram2068_left.bind (run row27686Orientation.signs 21 0x5371a9402130321075a3a273827340312130321043a7a97487a32173a07391437032a371537143717031)) = box27686_27_gram2069_run0 := by decide +kernel

private theorem box27686_27_gram2069_run : box27686_27_gram2068_left.bind (run row27686Orientation.signs 21 0x5371a9402130321075a3a273827340312130321043a7a97487a32173a07391437032a371537143717031) = box27686_27_gram2069_run0 :=
  box27686_27_gram2069_run0_eq

private def box27686_27_gram2069_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2069_run0 0 0 1 10 (124242844696180) false).map Grid.toRows)
private def box27686_27_gram2069_left : Option (Grid 12) := box27686_27_gram2069_leftRows.map Grid.ofRows
private theorem box27686_27_gram2069_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2069_run0 0 0 1 10 (124242844696180) false = box27686_27_gram2069_left := by decide +kernel

private def box27686_27_gram2069_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2069_run0 0 0 1 10 (124242844696180) true).map Grid.toRows)
private def box27686_27_gram2069_right : Option (Grid 12) := box27686_27_gram2069_rightRows.map Grid.ofRows
private theorem box27686_27_gram2069_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2069_run0 0 0 1 10 (124242844696180) true = box27686_27_gram2069_right := by decide +kernel

private def box27686_27_gram2070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2069_left.bind (run row27686Orientation.signs 29 0x63b996b8b39898b66352967153719731862176219840914084a761a587a382a390a380a3a27352738173a073807387a175a182a1a471a371a621))).map Grid.toRows)
private def box27686_27_gram2070_run0 : Option (Grid 12) := box27686_27_gram2070_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2070_run0_eq : (box27686_27_gram2069_left.bind (run row27686Orientation.signs 29 0x63b996b8b39898b66352967153719731862176219840914084a761a587a382a390a380a3a27352738173a073807387a175a182a1a471a371a621)) = box27686_27_gram2070_run0 := by decide +kernel

private theorem box27686_27_gram2070_run : box27686_27_gram2069_left.bind (run row27686Orientation.signs 29 0x63b996b8b39898b66352967153719731862176219840914084a761a587a382a390a380a3a27352738173a073807387a175a182a1a471a371a621) = box27686_27_gram2070_run0 :=
  box27686_27_gram2070_run0_eq

def box27686_27_gram2070 : Tree 12 := .close 29 0x63b996b8b39898b66352967153719731862176219840914084a761a587a382a390a380a3a27352738173a073807387a175a182a1a471a371a621
private theorem box27686_27_gram2070_checked : box27686_27_gram2070.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2069_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2070_run (by decide +kernel)

private def box27686_27_gram2071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2069_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6635296719731862176219840914086b984a798b661a582a390a382735273817380739143763287a19671537197314031a621862176216321a9409840914084a743a761a587a375a390a380a3a2738173a073807387a175a182a1a471a371a621))).map Grid.toRows)
private def box27686_27_gram2071_run0 : Option (Grid 12) := box27686_27_gram2071_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2071_run0_eq : (box27686_27_gram2069_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6635296719731862176219840914086b984a798b661a582a390a382735273817380739143763287a19671537197314031a621862176216321a9409840914084a743a761a587a375a390a380a3a2738173a073807387a175a182a1a471a371a621)) = box27686_27_gram2071_run0 := by decide +kernel

private def box27686_27_gram2071_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2071_run0.bind (run row27686Orientation.signs 20 0x63b996b8b39898b6635296719731862176219840914086b984a798b661a582a390a3827352738173))).map Grid.toRows)
private def box27686_27_gram2071_run32 : Option (Grid 12) := box27686_27_gram2071_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2071_run32_eq : (box27686_27_gram2071_run0.bind (run row27686Orientation.signs 20 0x63b996b8b39898b6635296719731862176219840914086b984a798b661a582a390a3827352738173)) = box27686_27_gram2071_run32 := by decide +kernel

private theorem box27686_27_gram2071_run : box27686_27_gram2069_right.bind (run row27686Orientation.signs 52 0x63b996b8b39898b6635296719731862176219840914086b984a798b661a582a390a382735273817380739143763287a19671537197314031a621862176216321a9409840914084a743a761a587a375a390a380a3a2738173a073807387a175a182a1a471a371a621) = box27686_27_gram2071_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x63b996b8b39898b6635296719731862176219840914086b984a798b661a582a390a382735273817380739143763287a19671537197314031a621862176216321a9409840914084a743a761a587a375a390a380a3a2738173a073807387a175a182a1a471a371a621 box27686_27_gram2071_run0_eq (box27686_27_gram2071_run32_eq)

def box27686_27_gram2071 : Tree 12 := .close 52 0x63b996b8b39898b6635296719731862176219840914086b984a798b661a582a390a382735273817380739143763287a19671537197314031a621862176216321a9409840914084a743a761a587a375a390a380a3a2738173a073807387a175a182a1a471a371a621
private theorem box27686_27_gram2071_checked : box27686_27_gram2071.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2069_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2071_run (by decide +kernel)

def box27686_27_gram2069 : Tree 12 := .split 21 0x5371a9402130321075a3a273827340312130321043a7a97487a32173a07391437032a371537143717031 1 10 (124242844696180) box27686_27_gram2070 box27686_27_gram2071
private theorem box27686_27_gram2069_checked : box27686_27_gram2069.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2068_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2069_run box27686_27_gram2069_left_eq box27686_27_gram2069_right_eq box27686_27_gram2070_checked box27686_27_gram2071_checked

private def box27686_27_gram2072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2068_right.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b661a560726052967164715031a621862198402130321086b996b898b661a582a3a2738273527381732173807350737632843287a19671637153714231a62186217621632198402130321061a575a382a3a27382738173217380737632843287a1537197314231a621632191402130321061a582a3a273827381732173914390434031a6212130321084a743a787a3a2732173a371637143717031))).map Grid.toRows)
private def box27686_27_gram2072_run0 : Option (Grid 12) := box27686_27_gram2072_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2072_run0_eq : (box27686_27_gram2068_right.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b661a560726052967164715031a621862198402130321086b996b898b661a582a3a2738273527381732173807350737632843287a19671637153714231a62186217621632198402130321061a575a382a3a27382738173217380737632843287a1537197314231a621632191402130321061a582a3a273827381732173914390434031a6212130321084a743a787a3a2732173a371637143717031)) = box27686_27_gram2072_run0 := by decide +kernel

private def box27686_27_gram2072_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2072_run0.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b661a560726052967164715031a621862198402130321086b996b898b661a582a3a2738273527381732173807350737632843287a19671637153714231a62186217621632198402130321061a575a382a3a2738273817321738073))).map Grid.toRows)
private def box27686_27_gram2072_run32 : Option (Grid 12) := box27686_27_gram2072_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2072_run32_eq : (box27686_27_gram2072_run0.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b661a560726052967164715031a621862198402130321086b996b898b661a582a3a2738273527381732173807350737632843287a19671637153714231a62186217621632198402130321061a575a382a3a2738273817321738073)) = box27686_27_gram2072_run32 := by decide +kernel

private def box27686_27_gram2072_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2072_run32.bind (run row27686Orientation.signs 19 0x6431649063b996b8b39898b661a560726052967164715031a621862198402130321086b996b8))).map Grid.toRows)
private def box27686_27_gram2072_run64 : Option (Grid 12) := box27686_27_gram2072_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2072_run64_eq : (box27686_27_gram2072_run32.bind (run row27686Orientation.signs 19 0x6431649063b996b8b39898b661a560726052967164715031a621862198402130321086b996b8)) = box27686_27_gram2072_run64 := by decide +kernel

private theorem box27686_27_gram2072_run : box27686_27_gram2068_right.bind (run row27686Orientation.signs 83 0x6431649063b996b8b39898b661a560726052967164715031a621862198402130321086b996b898b661a582a3a2738273527381732173807350737632843287a19671637153714231a62186217621632198402130321061a575a382a3a27382738173217380737632843287a1537197314231a621632191402130321061a582a3a273827381732173914390434031a6212130321084a743a787a3a2732173a371637143717031) = box27686_27_gram2072_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0x6431649063b996b8b39898b661a560726052967164715031a621862198402130321086b996b898b661a582a3a2738273527381732173807350737632843287a19671637153714231a62186217621632198402130321061a575a382a3a27382738173217380737632843287a1537197314231a621632191402130321061a582a3a273827381732173914390434031a6212130321084a743a787a3a2732173a371637143717031 box27686_27_gram2072_run0_eq (run_from_eq row27686Orientation.signs 32 19 0x6431649063b996b8b39898b661a560726052967164715031a621862198402130321086b996b898b661a582a3a2738273527381732173807350737632843287a19671637153714231a62186217621632198402130321061a575a382a3a2738273817321738073 box27686_27_gram2072_run32_eq (box27686_27_gram2072_run64_eq))

def box27686_27_gram2072 : Tree 12 := .close 83 0x6431649063b996b8b39898b661a560726052967164715031a621862198402130321086b996b898b661a582a3a2738273527381732173807350737632843287a19671637153714231a62186217621632198402130321061a575a382a3a27382738173217380737632843287a1537197314231a621632191402130321061a582a3a273827381732173914390434031a6212130321084a743a787a3a2732173a371637143717031
private theorem box27686_27_gram2072_checked : box27686_27_gram2072.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2068_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2072_run (by decide +kernel)

def box27686_27_gram2068 : Tree 12 := .split 4 0x61a5a62175a1a471 3 7 (26419243361390) box27686_27_gram2069 box27686_27_gram2072
private theorem box27686_27_gram2068_checked : box27686_27_gram2068.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2067_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2068_run box27686_27_gram2068_left_eq box27686_27_gram2068_right_eq box27686_27_gram2069_checked box27686_27_gram2072_checked

private def box27686_27_gram2073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2067_right.bind (run row27686Orientation.signs 22 0x2130321064a5b162914061754031a62176212130321043a761759574217387a175a15471a371437197317621))).map Grid.toRows)
private def box27686_27_gram2073_run0 : Option (Grid 12) := box27686_27_gram2073_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2073_run0_eq : (box27686_27_gram2067_right.bind (run row27686Orientation.signs 22 0x2130321064a5b162914061754031a62176212130321043a761759574217387a175a15471a371437197317621)) = box27686_27_gram2073_run0 := by decide +kernel

private theorem box27686_27_gram2073_run : box27686_27_gram2067_right.bind (run row27686Orientation.signs 22 0x2130321064a5b162914061754031a62176212130321043a761759574217387a175a15471a371437197317621) = box27686_27_gram2073_run0 :=
  box27686_27_gram2073_run0_eq

private def box27686_27_gram2073_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2073_run0 0 0 3 7 (26419243361390) false).map Grid.toRows)
private def box27686_27_gram2073_left : Option (Grid 12) := box27686_27_gram2073_leftRows.map Grid.ofRows
private theorem box27686_27_gram2073_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2073_run0 0 0 3 7 (26419243361390) false = box27686_27_gram2073_left := by decide +kernel

private def box27686_27_gram2073_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2073_run0 0 0 3 7 (26419243361390) true).map Grid.toRows)
private def box27686_27_gram2073_right : Option (Grid 12) := box27686_27_gram2073_rightRows.map Grid.ofRows
private theorem box27686_27_gram2073_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2073_run0 0 0 3 7 (26419243361390) true = box27686_27_gram2073_right := by decide +kernel

private def box27686_27_gram2074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2073_left.bind (run row27686Orientation.signs 32 0x53625371321063b9b376b37575a3b78352732173637276327132b381b571a3715371964021303210b1766475b1756175b79475a3b783217360727632713270326471a371637153719731703176216321))).map Grid.toRows)
private def box27686_27_gram2074_run0 : Option (Grid 12) := box27686_27_gram2074_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2074_run0_eq : (box27686_27_gram2073_left.bind (run row27686Orientation.signs 32 0x53625371321063b9b376b37575a3b78352732173637276327132b381b571a3715371964021303210b1766475b1756175b79475a3b783217360727632713270326471a371637153719731703176216321)) = box27686_27_gram2074_run0 := by decide +kernel

private def box27686_27_gram2074_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2074_run0.bind (run row27686Orientation.signs 8 0x53625371321063b9b376b37575a3b783))).map Grid.toRows)
private def box27686_27_gram2074_run32 : Option (Grid 12) := box27686_27_gram2074_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2074_run32_eq : (box27686_27_gram2074_run0.bind (run row27686Orientation.signs 8 0x53625371321063b9b376b37575a3b783)) = box27686_27_gram2074_run32 := by decide +kernel

private theorem box27686_27_gram2074_run : box27686_27_gram2073_left.bind (run row27686Orientation.signs 40 0x53625371321063b9b376b37575a3b78352732173637276327132b381b571a3715371964021303210b1766475b1756175b79475a3b783217360727632713270326471a371637153719731703176216321) = box27686_27_gram2074_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x53625371321063b9b376b37575a3b78352732173637276327132b381b571a3715371964021303210b1766475b1756175b79475a3b783217360727632713270326471a371637153719731703176216321 box27686_27_gram2074_run0_eq (box27686_27_gram2074_run32_eq)

def box27686_27_gram2074 : Tree 12 := .close 40 0x53625371321063b9b376b37575a3b78352732173637276327132b381b571a3715371964021303210b1766475b1756175b79475a3b783217360727632713270326471a371637153719731703176216321
private theorem box27686_27_gram2074_checked : box27686_27_gram2074.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2073_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2074_run (by decide +kernel)

private def box27686_27_gram2075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2073_right.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b28382735273b3715371b193b381b571b17661a5b175b794b7839731a621762195409140a2738173217350739543914340312130321043a761a587a3a37143717031a621))).map Grid.toRows)
private def box27686_27_gram2075_run0 : Option (Grid 12) := box27686_27_gram2075_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2075_run0_eq : (box27686_27_gram2073_right.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b28382735273b3715371b193b381b571b17661a5b175b794b7839731a621762195409140a2738173217350739543914340312130321043a761a587a3a37143717031a621)) = box27686_27_gram2075_run0 := by decide +kernel

private def box27686_27_gram2075_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2075_run0.bind (run row27686Orientation.signs 6 0x21b6b265b593b193b2838273))).map Grid.toRows)
private def box27686_27_gram2075_run32 : Option (Grid 12) := box27686_27_gram2075_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2075_run32_eq : (box27686_27_gram2075_run0.bind (run row27686Orientation.signs 6 0x21b6b265b593b193b2838273)) = box27686_27_gram2075_run32 := by decide +kernel

private theorem box27686_27_gram2075_run : box27686_27_gram2073_right.bind (run row27686Orientation.signs 38 0x21b6b265b593b193b28382735273b3715371b193b381b571b17661a5b175b794b7839731a621762195409140a2738173217350739543914340312130321043a761a587a3a37143717031a621) = box27686_27_gram2075_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x21b6b265b593b193b28382735273b3715371b193b381b571b17661a5b175b794b7839731a621762195409140a2738173217350739543914340312130321043a761a587a3a37143717031a621 box27686_27_gram2075_run0_eq (box27686_27_gram2075_run32_eq)

def box27686_27_gram2075 : Tree 12 := .close 38 0x21b6b265b593b193b28382735273b3715371b193b381b571b17661a5b175b794b7839731a621762195409140a2738173217350739543914340312130321043a761a587a3a37143717031a621
private theorem box27686_27_gram2075_checked : box27686_27_gram2075.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2073_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2075_run (by decide +kernel)

def box27686_27_gram2073 : Tree 12 := .split 22 0x2130321064a5b162914061754031a62176212130321043a761759574217387a175a15471a371437197317621 3 7 (26419243361390) box27686_27_gram2074 box27686_27_gram2075
private theorem box27686_27_gram2073_checked : box27686_27_gram2073.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2067_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2073_run box27686_27_gram2073_left_eq box27686_27_gram2073_right_eq box27686_27_gram2074_checked box27686_27_gram2075_checked

def box27686_27_gram2067 : Tree 12 := .split 8 0x9140403143a761a587a154a1a471a621 1 7 (-39416545444152) box27686_27_gram2068 box27686_27_gram2073
private theorem box27686_27_gram2067_checked : box27686_27_gram2067.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2066_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2067_run box27686_27_gram2067_left_eq box27686_27_gram2067_right_eq box27686_27_gram2068_checked box27686_27_gram2073_checked

private def box27686_27_gram2076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2066_right.bind (run row27686Orientation.signs 3 0x61a554a1a621))).map Grid.toRows)
private def box27686_27_gram2076_run0 : Option (Grid 12) := box27686_27_gram2076_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2076_run0_eq : (box27686_27_gram2066_right.bind (run row27686Orientation.signs 3 0x61a554a1a621)) = box27686_27_gram2076_run0 := by decide +kernel

private theorem box27686_27_gram2076_run : box27686_27_gram2066_right.bind (run row27686Orientation.signs 3 0x61a554a1a621) = box27686_27_gram2076_run0 :=
  box27686_27_gram2076_run0_eq

private def box27686_27_gram2076_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2076_run0 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram2076_left : Option (Grid 12) := box27686_27_gram2076_leftRows.map Grid.ofRows
private theorem box27686_27_gram2076_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2076_run0 0 0 1 7 (-39416545444152) false = box27686_27_gram2076_left := by decide +kernel

private def box27686_27_gram2076_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2076_run0 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram2076_right : Option (Grid 12) := box27686_27_gram2076_rightRows.map Grid.ofRows
private theorem box27686_27_gram2076_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2076_run0 0 0 1 7 (-39416545444152) true = box27686_27_gram2076_right := by decide +kernel

private def box27686_27_gram2077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2076_left.bind (run row27686Orientation.signs 15 0x6052647161a5957452735073547153714031a62143a775a1a47170317621))).map Grid.toRows)
private def box27686_27_gram2077_run0 : Option (Grid 12) := box27686_27_gram2077_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2077_run0_eq : (box27686_27_gram2076_left.bind (run row27686Orientation.signs 15 0x6052647161a5957452735073547153714031a62143a775a1a47170317621)) = box27686_27_gram2077_run0 := by decide +kernel

private theorem box27686_27_gram2077_run : box27686_27_gram2076_left.bind (run row27686Orientation.signs 15 0x6052647161a5957452735073547153714031a62143a775a1a47170317621) = box27686_27_gram2077_run0 :=
  box27686_27_gram2077_run0_eq

private def box27686_27_gram2077_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2077_run0 0 0 3 7 (26419243361390) false).map Grid.toRows)
private def box27686_27_gram2077_left : Option (Grid 12) := box27686_27_gram2077_leftRows.map Grid.ofRows
private theorem box27686_27_gram2077_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2077_run0 0 0 3 7 (26419243361390) false = box27686_27_gram2077_left := by decide +kernel

private def box27686_27_gram2077_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2077_run0 0 0 3 7 (26419243361390) true).map Grid.toRows)
private def box27686_27_gram2077_right : Option (Grid 12) := box27686_27_gram2077_rightRows.map Grid.ofRows
private theorem box27686_27_gram2077_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2077_run0 0 0 3 7 (26419243361390) true = box27686_27_gram2077_right := by decide +kernel

private def box27686_27_gram2078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2077_left.bind (run row27686Orientation.signs 32 0x649090a364936072635260529671647163715371973150317621a94091402130321061a590a3a2738273527321737632a6216321a940213032106175a97475a3a273217353714031762164502130321043a787a375a32173a07350739143607276327032a3716371537143717031))).map Grid.toRows)
private def box27686_27_gram2078_run0 : Option (Grid 12) := box27686_27_gram2078_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2078_run0_eq : (box27686_27_gram2077_left.bind (run row27686Orientation.signs 32 0x649090a364936072635260529671647163715371973150317621a94091402130321061a590a3a2738273527321737632a6216321a940213032106175a97475a3a273217353714031762164502130321043a787a375a32173a07350739143607276327032a3716371537143717031)) = box27686_27_gram2078_run0 := by decide +kernel

private def box27686_27_gram2078_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2078_run0.bind (run row27686Orientation.signs 23 0x649090a364936072635260529671647163715371973150317621a94091402130321061a590a3a273827352732173))).map Grid.toRows)
private def box27686_27_gram2078_run32 : Option (Grid 12) := box27686_27_gram2078_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2078_run32_eq : (box27686_27_gram2078_run0.bind (run row27686Orientation.signs 23 0x649090a364936072635260529671647163715371973150317621a94091402130321061a590a3a273827352732173)) = box27686_27_gram2078_run32 := by decide +kernel

private theorem box27686_27_gram2078_run : box27686_27_gram2077_left.bind (run row27686Orientation.signs 55 0x649090a364936072635260529671647163715371973150317621a94091402130321061a590a3a2738273527321737632a6216321a940213032106175a97475a3a273217353714031762164502130321043a787a375a32173a07350739143607276327032a3716371537143717031) = box27686_27_gram2078_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x649090a364936072635260529671647163715371973150317621a94091402130321061a590a3a2738273527321737632a6216321a940213032106175a97475a3a273217353714031762164502130321043a787a375a32173a07350739143607276327032a3716371537143717031 box27686_27_gram2078_run0_eq (box27686_27_gram2078_run32_eq)

private def box27686_27_gram2078_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2078_run32 0 0 1 10 (135538463514766) false).map Grid.toRows)
private def box27686_27_gram2078_left : Option (Grid 12) := box27686_27_gram2078_leftRows.map Grid.ofRows
private theorem box27686_27_gram2078_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2078_run32 0 0 1 10 (135538463514766) false = box27686_27_gram2078_left := by decide +kernel

private def box27686_27_gram2078_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2078_run32 0 0 1 10 (135538463514766) true).map Grid.toRows)
private def box27686_27_gram2078_right : Option (Grid 12) := box27686_27_gram2078_rightRows.map Grid.ofRows
private theorem box27686_27_gram2078_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2078_run32 0 0 1 10 (135538463514766) true = box27686_27_gram2078_right := by decide +kernel

private def box27686_27_gram2079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2078_left.bind (run row27686Orientation.signs 32 0x81b6b17661a5b193a653b1627632a621862163b8b39898b6b29661a5914086b998b6964086b998b66490964086b998b66475b79475a392a390a3b7839853607260527632967154716371a05197315031a6218621762163216490a940914086b998b661a590a3857382735273817350739853954391436052763287a1967163715371a0514031a621862176216321a940954043a761a587a375a38573a27352738173a073507387a175a154a182a1a471a371a621))).map Grid.toRows)
private def box27686_27_gram2079_run0 : Option (Grid 12) := box27686_27_gram2079_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2079_run0_eq : (box27686_27_gram2078_left.bind (run row27686Orientation.signs 32 0x81b6b17661a5b193a653b1627632a621862163b8b39898b6b29661a5914086b998b6964086b998b66490964086b998b66475b79475a392a390a3b7839853607260527632967154716371a05197315031a6218621762163216490a940914086b998b661a590a3857382735273817350739853954391436052763287a1967163715371a0514031a621862176216321a940954043a761a587a375a38573a27352738173a073507387a175a154a182a1a471a371a621)) = box27686_27_gram2079_run0 := by decide +kernel

private def box27686_27_gram2079_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2079_run0.bind (run row27686Orientation.signs 32 0x81b6b17661a5b193a653b1627632a621862163b8b39898b6b29661a5914086b998b6964086b998b66490964086b998b66475b79475a392a390a3b7839853607260527632967154716371a05197315031a6218621762163216490a940914086b998b661a590a38573827352738173507398539543))).map Grid.toRows)
private def box27686_27_gram2079_run32 : Option (Grid 12) := box27686_27_gram2079_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2079_run32_eq : (box27686_27_gram2079_run0.bind (run row27686Orientation.signs 32 0x81b6b17661a5b193a653b1627632a621862163b8b39898b6b29661a5914086b998b6964086b998b66490964086b998b66475b79475a392a390a3b7839853607260527632967154716371a05197315031a6218621762163216490a940914086b998b661a590a38573827352738173507398539543)) = box27686_27_gram2079_run32 := by decide +kernel

private def box27686_27_gram2079_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2079_run32.bind (run row27686Orientation.signs 26 0x81b6b17661a5b193a653b1627632a621862163b8b39898b6b29661a5914086b998b6964086b998b66490964086b998b66475b794))).map Grid.toRows)
private def box27686_27_gram2079_run64 : Option (Grid 12) := box27686_27_gram2079_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2079_run64_eq : (box27686_27_gram2079_run32.bind (run row27686Orientation.signs 26 0x81b6b17661a5b193a653b1627632a621862163b8b39898b6b29661a5914086b998b6964086b998b66490964086b998b66475b794)) = box27686_27_gram2079_run64 := by decide +kernel

private theorem box27686_27_gram2079_run : box27686_27_gram2078_left.bind (run row27686Orientation.signs 90 0x81b6b17661a5b193a653b1627632a621862163b8b39898b6b29661a5914086b998b6964086b998b66490964086b998b66475b79475a392a390a3b7839853607260527632967154716371a05197315031a6218621762163216490a940914086b998b661a590a3857382735273817350739853954391436052763287a1967163715371a0514031a621862176216321a940954043a761a587a375a38573a27352738173a073507387a175a154a182a1a471a371a621) = box27686_27_gram2079_run64 :=
  run_from_eq row27686Orientation.signs 32 58 0x81b6b17661a5b193a653b1627632a621862163b8b39898b6b29661a5914086b998b6964086b998b66490964086b998b66475b79475a392a390a3b7839853607260527632967154716371a05197315031a6218621762163216490a940914086b998b661a590a3857382735273817350739853954391436052763287a1967163715371a0514031a621862176216321a940954043a761a587a375a38573a27352738173a073507387a175a154a182a1a471a371a621 box27686_27_gram2079_run0_eq (run_from_eq row27686Orientation.signs 32 26 0x81b6b17661a5b193a653b1627632a621862163b8b39898b6b29661a5914086b998b6964086b998b66490964086b998b66475b79475a392a390a3b7839853607260527632967154716371a05197315031a6218621762163216490a940914086b998b661a590a38573827352738173507398539543 box27686_27_gram2079_run32_eq (box27686_27_gram2079_run64_eq))

def box27686_27_gram2079 : Tree 12 := .close 90 0x81b6b17661a5b193a653b1627632a621862163b8b39898b6b29661a5914086b998b6964086b998b66490964086b998b66475b79475a392a390a3b7839853607260527632967154716371a05197315031a6218621762163216490a940914086b998b661a590a3857382735273817350739853954391436052763287a1967163715371a0514031a621862176216321a940954043a761a587a375a38573a27352738173a073507387a175a154a182a1a471a371a621
private theorem box27686_27_gram2079_checked : box27686_27_gram2079.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2078_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2079_run (by decide +kernel)

private def box27686_27_gram2080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2078_right.bind (run row27686Orientation.signs 32 0x536263b996b8b39898b6527398538621964086b998b661a5647575a390a3857382738173985395436052763287a1547163715371a0314031a621862176216490a9409640954043a761a5647587a375a390a38573a27352738173a07387a175a154a182a1a471a371a621))).map Grid.toRows)
private def box27686_27_gram2080_run0 : Option (Grid 12) := box27686_27_gram2080_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2080_run0_eq : (box27686_27_gram2078_right.bind (run row27686Orientation.signs 32 0x536263b996b8b39898b6527398538621964086b998b661a5647575a390a3857382738173985395436052763287a1547163715371a0314031a621862176216490a9409640954043a761a5647587a375a390a38573a27352738173a07387a175a154a182a1a471a371a621)) = box27686_27_gram2080_run0 := by decide +kernel

private def box27686_27_gram2080_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2080_run0.bind (run row27686Orientation.signs 21 0x536263b996b8b39898b6527398538621964086b998b661a5647575a390a3857382738173985395436052))).map Grid.toRows)
private def box27686_27_gram2080_run32 : Option (Grid 12) := box27686_27_gram2080_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2080_run32_eq : (box27686_27_gram2080_run0.bind (run row27686Orientation.signs 21 0x536263b996b8b39898b6527398538621964086b998b661a5647575a390a3857382738173985395436052)) = box27686_27_gram2080_run32 := by decide +kernel

private theorem box27686_27_gram2080_run : box27686_27_gram2078_right.bind (run row27686Orientation.signs 53 0x536263b996b8b39898b6527398538621964086b998b661a5647575a390a3857382738173985395436052763287a1547163715371a0314031a621862176216490a9409640954043a761a5647587a375a390a38573a27352738173a07387a175a154a182a1a471a371a621) = box27686_27_gram2080_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x536263b996b8b39898b6527398538621964086b998b661a5647575a390a3857382738173985395436052763287a1547163715371a0314031a621862176216490a9409640954043a761a5647587a375a390a38573a27352738173a07387a175a154a182a1a471a371a621 box27686_27_gram2080_run0_eq (box27686_27_gram2080_run32_eq)

def box27686_27_gram2080 : Tree 12 := .close 53 0x536263b996b8b39898b6527398538621964086b998b661a5647575a390a3857382738173985395436052763287a1547163715371a0314031a621862176216490a9409640954043a761a5647587a375a390a38573a27352738173a07387a175a154a182a1a471a371a621
private theorem box27686_27_gram2080_checked : box27686_27_gram2080.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2078_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2080_run (by decide +kernel)

def box27686_27_gram2078 : Tree 12 := .split 55 0x649090a364936072635260529671647163715371973150317621a94091402130321061a590a3a2738273527321737632a6216321a940213032106175a97475a3a273217353714031762164502130321043a787a375a32173a07350739143607276327032a3716371537143717031 1 10 (135538463514766) box27686_27_gram2079 box27686_27_gram2080
private theorem box27686_27_gram2078_checked : box27686_27_gram2078.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2077_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2078_run box27686_27_gram2078_left_eq box27686_27_gram2078_right_eq box27686_27_gram2079_checked box27686_27_gram2080_checked

private def box27686_27_gram2081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2077_right.bind (run row27686Orientation.signs 6 0x213032102130321021734371))).map Grid.toRows)
private def box27686_27_gram2081_run0 : Option (Grid 12) := box27686_27_gram2081_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2081_run0_eq : (box27686_27_gram2077_right.bind (run row27686Orientation.signs 6 0x213032102130321021734371)) = box27686_27_gram2081_run0 := by decide +kernel

private theorem box27686_27_gram2081_run : box27686_27_gram2077_right.bind (run row27686Orientation.signs 6 0x213032102130321021734371) = box27686_27_gram2081_run0 :=
  box27686_27_gram2081_run0_eq

private def box27686_27_gram2081_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2081_run0 0 0 1 10 (135538463514766) false).map Grid.toRows)
private def box27686_27_gram2081_left : Option (Grid 12) := box27686_27_gram2081_leftRows.map Grid.ofRows
private theorem box27686_27_gram2081_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2081_run0 0 0 1 10 (135538463514766) false = box27686_27_gram2081_left := by decide +kernel

private def box27686_27_gram2081_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2081_run0 0 0 1 10 (135538463514766) true).map Grid.toRows)
private def box27686_27_gram2081_right : Option (Grid 12) := box27686_27_gram2081_rightRows.map Grid.ofRows
private theorem box27686_27_gram2081_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2081_run0 0 0 1 10 (135538463514766) true = box27686_27_gram2081_right := by decide +kernel

private def box27686_27_gram2082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2081_left.bind (run row27686Orientation.signs 29 0x8621914061a590a38573817387a1a0515031a621a94061a5a97482738173914387a15371a0514031a62143a787a3a273507375a182a1a471a371))).map Grid.toRows)
private def box27686_27_gram2082_run0 : Option (Grid 12) := box27686_27_gram2082_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2082_run0_eq : (box27686_27_gram2081_left.bind (run row27686Orientation.signs 29 0x8621914061a590a38573817387a1a0515031a621a94061a5a97482738173914387a15371a0514031a62143a787a3a273507375a182a1a471a371)) = box27686_27_gram2082_run0 := by decide +kernel

private theorem box27686_27_gram2082_run : box27686_27_gram2081_left.bind (run row27686Orientation.signs 29 0x8621914061a590a38573817387a1a0515031a621a94061a5a97482738173914387a15371a0514031a62143a787a3a273507375a182a1a471a371) = box27686_27_gram2082_run0 :=
  box27686_27_gram2082_run0_eq

private def box27686_27_gram2082_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2082_run0 0 0 1 7 (-45009775797126) false).map Grid.toRows)
private def box27686_27_gram2082_left : Option (Grid 12) := box27686_27_gram2082_leftRows.map Grid.ofRows
private theorem box27686_27_gram2082_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2082_run0 0 0 1 7 (-45009775797126) false = box27686_27_gram2082_left := by decide +kernel

private def box27686_27_gram2082_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2082_run0 0 0 1 7 (-45009775797126) true).map Grid.toRows)
private def box27686_27_gram2082_right : Option (Grid 12) := box27686_27_gram2082_rightRows.map Grid.ofRows
private theorem box27686_27_gram2082_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2082_run0 0 0 1 7 (-45009775797126) true = box27686_27_gram2082_right := by decide +kernel

private def box27686_27_gram2083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2082_left.bind (run row27686Orientation.signs 32 0x98b6987387a196719731862176219840914086b984a798b687a382a380a3a27381732173a07380739853954391439043967195715471a37153714371973170317621))).map Grid.toRows)
private def box27686_27_gram2083_run0 : Option (Grid 12) := box27686_27_gram2083_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2083_run0_eq : (box27686_27_gram2082_left.bind (run row27686Orientation.signs 32 0x98b6987387a196719731862176219840914086b984a798b687a382a380a3a27381732173a07380739853954391439043967195715471a37153714371973170317621)) = box27686_27_gram2083_run0 := by decide +kernel

private def box27686_27_gram2083_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2083_run0.bind (run row27686Orientation.signs 1 0x98b6))).map Grid.toRows)
private def box27686_27_gram2083_run32 : Option (Grid 12) := box27686_27_gram2083_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2083_run32_eq : (box27686_27_gram2083_run0.bind (run row27686Orientation.signs 1 0x98b6)) = box27686_27_gram2083_run32 := by decide +kernel

private theorem box27686_27_gram2083_run : box27686_27_gram2082_left.bind (run row27686Orientation.signs 33 0x98b6987387a196719731862176219840914086b984a798b687a382a380a3a27381732173a07380739853954391439043967195715471a37153714371973170317621) = box27686_27_gram2083_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x98b6987387a196719731862176219840914086b984a798b687a382a380a3a27381732173a07380739853954391439043967195715471a37153714371973170317621 box27686_27_gram2083_run0_eq (box27686_27_gram2083_run32_eq)

def box27686_27_gram2083 : Tree 12 := .close 33 0x98b6987387a196719731862176219840914086b984a798b687a382a380a3a27381732173a07380739853954391439043967195715471a37153714371973170317621
private theorem box27686_27_gram2083_checked : box27686_27_gram2083.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2082_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2083_run (by decide +kernel)

private def box27686_27_gram2084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2082_right.bind (run row27686Orientation.signs 32 0x96b898b6967186719731762198402130321086b984a798b6617587a375a390a380a381732173a073807398539543914387a196719571a471a37153714371973170317621))).map Grid.toRows)
private def box27686_27_gram2084_run0 : Option (Grid 12) := box27686_27_gram2084_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2084_run0_eq : (box27686_27_gram2082_right.bind (run row27686Orientation.signs 32 0x96b898b6967186719731762198402130321086b984a798b6617587a375a390a380a381732173a073807398539543914387a196719571a471a37153714371973170317621)) = box27686_27_gram2084_run0 := by decide +kernel

private def box27686_27_gram2084_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2084_run0.bind (run row27686Orientation.signs 2 0x96b898b6))).map Grid.toRows)
private def box27686_27_gram2084_run32 : Option (Grid 12) := box27686_27_gram2084_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2084_run32_eq : (box27686_27_gram2084_run0.bind (run row27686Orientation.signs 2 0x96b898b6)) = box27686_27_gram2084_run32 := by decide +kernel

private theorem box27686_27_gram2084_run : box27686_27_gram2082_right.bind (run row27686Orientation.signs 34 0x96b898b6967186719731762198402130321086b984a798b6617587a375a390a380a381732173a073807398539543914387a196719571a471a37153714371973170317621) = box27686_27_gram2084_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x96b898b6967186719731762198402130321086b984a798b6617587a375a390a380a381732173a073807398539543914387a196719571a471a37153714371973170317621 box27686_27_gram2084_run0_eq (box27686_27_gram2084_run32_eq)

def box27686_27_gram2084 : Tree 12 := .close 34 0x96b898b6967186719731762198402130321086b984a798b6617587a375a390a380a381732173a073807398539543914387a196719571a471a37153714371973170317621
private theorem box27686_27_gram2084_checked : box27686_27_gram2084.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2082_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2084_run (by decide +kernel)

def box27686_27_gram2082 : Tree 12 := .split 29 0x8621914061a590a38573817387a1a0515031a621a94061a5a97482738173914387a15371a0514031a62143a787a3a273507375a182a1a471a371 1 7 (-45009775797126) box27686_27_gram2083 box27686_27_gram2084
private theorem box27686_27_gram2082_checked : box27686_27_gram2082.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2081_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2082_run box27686_27_gram2082_left_eq box27686_27_gram2082_right_eq box27686_27_gram2083_checked box27686_27_gram2084_checked

private def box27686_27_gram2085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2081_right.bind (run row27686Orientation.signs 17 0x85738621914061a58273817391434031a62143a787a3a27387a175a182a1a471a371))).map Grid.toRows)
private def box27686_27_gram2085_run0 : Option (Grid 12) := box27686_27_gram2085_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2085_run0_eq : (box27686_27_gram2081_right.bind (run row27686Orientation.signs 17 0x85738621914061a58273817391434031a62143a787a3a27387a175a182a1a471a371)) = box27686_27_gram2085_run0 := by decide +kernel

private theorem box27686_27_gram2085_run : box27686_27_gram2081_right.bind (run row27686Orientation.signs 17 0x85738621914061a58273817391434031a62143a787a3a27387a175a182a1a471a371) = box27686_27_gram2085_run0 :=
  box27686_27_gram2085_run0_eq

private def box27686_27_gram2085_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2085_run0 0 0 1 7 (-45009775797126) false).map Grid.toRows)
private def box27686_27_gram2085_left : Option (Grid 12) := box27686_27_gram2085_leftRows.map Grid.ofRows
private theorem box27686_27_gram2085_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2085_run0 0 0 1 7 (-45009775797126) false = box27686_27_gram2085_left := by decide +kernel

private def box27686_27_gram2085_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2085_run0 0 0 1 7 (-45009775797126) true).map Grid.toRows)
private def box27686_27_gram2085_right : Option (Grid 12) := box27686_27_gram2085_rightRows.map Grid.ofRows
private theorem box27686_27_gram2085_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2085_run0 0 0 1 7 (-45009775797126) true = box27686_27_gram2085_right := by decide +kernel

private def box27686_27_gram2086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2085_left.bind (run row27686Orientation.signs 31 0x96b898b698a29671826197318621762192a0a940914086b998b6a27381732173a073985395439143904396719571a4715471a37153714371973170317621))).map Grid.toRows)
private def box27686_27_gram2086_run0 : Option (Grid 12) := box27686_27_gram2086_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2086_run0_eq : (box27686_27_gram2085_left.bind (run row27686Orientation.signs 31 0x96b898b698a29671826197318621762192a0a940914086b998b6a27381732173a073985395439143904396719571a4715471a37153714371973170317621)) = box27686_27_gram2086_run0 := by decide +kernel

private theorem box27686_27_gram2086_run : box27686_27_gram2085_left.bind (run row27686Orientation.signs 31 0x96b898b698a29671826197318621762192a0a940914086b998b6a27381732173a073985395439143904396719571a4715471a37153714371973170317621) = box27686_27_gram2086_run0 :=
  box27686_27_gram2086_run0_eq

def box27686_27_gram2086 : Tree 12 := .close 31 0x96b898b698a29671826197318621762192a0a940914086b998b6a27381732173a073985395439143904396719571a4715471a37153714371973170317621
private theorem box27686_27_gram2086_checked : box27686_27_gram2086.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2085_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2086_run (by decide +kernel)

private def box27686_27_gram2087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2085_right.bind (run row27686Orientation.signs 25 0x63b996b8b39898b6637598539543967154715371973186b998b6617598539543914375a154a1967195715371437197317621))).map Grid.toRows)
private def box27686_27_gram2087_run0 : Option (Grid 12) := box27686_27_gram2087_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2087_run0_eq : (box27686_27_gram2085_right.bind (run row27686Orientation.signs 25 0x63b996b8b39898b6637598539543967154715371973186b998b6617598539543914375a154a1967195715371437197317621)) = box27686_27_gram2087_run0 := by decide +kernel

private theorem box27686_27_gram2087_run : box27686_27_gram2085_right.bind (run row27686Orientation.signs 25 0x63b996b8b39898b6637598539543967154715371973186b998b6617598539543914375a154a1967195715371437197317621) = box27686_27_gram2087_run0 :=
  box27686_27_gram2087_run0_eq

def box27686_27_gram2087 : Tree 12 := .close 25 0x63b996b8b39898b6637598539543967154715371973186b998b6617598539543914375a154a1967195715371437197317621
private theorem box27686_27_gram2087_checked : box27686_27_gram2087.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2085_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2087_run (by decide +kernel)

def box27686_27_gram2085 : Tree 12 := .split 17 0x85738621914061a58273817391434031a62143a787a3a27387a175a182a1a471a371 1 7 (-45009775797126) box27686_27_gram2086 box27686_27_gram2087
private theorem box27686_27_gram2085_checked : box27686_27_gram2085.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2081_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2085_run box27686_27_gram2085_left_eq box27686_27_gram2085_right_eq box27686_27_gram2086_checked box27686_27_gram2087_checked

def box27686_27_gram2081 : Tree 12 := .split 6 0x213032102130321021734371 1 10 (135538463514766) box27686_27_gram2082 box27686_27_gram2085
private theorem box27686_27_gram2081_checked : box27686_27_gram2081.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2077_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2081_run box27686_27_gram2081_left_eq box27686_27_gram2081_right_eq box27686_27_gram2082_checked box27686_27_gram2085_checked

def box27686_27_gram2077 : Tree 12 := .split 15 0x6052647161a5957452735073547153714031a62143a775a1a47170317621 3 7 (26419243361390) box27686_27_gram2078 box27686_27_gram2081
private theorem box27686_27_gram2077_checked : box27686_27_gram2077.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2076_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2077_run box27686_27_gram2077_left_eq box27686_27_gram2077_right_eq box27686_27_gram2078_checked box27686_27_gram2081_checked

private def box27686_27_gram2088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2076_right.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b2838273b3719540b176b794b193b783973150317621502191402130b38495749143b16253714031321084a743a7617587a375a35273217387a175a1a4715471a371537143717621))).map Grid.toRows)
private def box27686_27_gram2088_run0 : Option (Grid 12) := box27686_27_gram2088_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2088_run0_eq : (box27686_27_gram2076_right.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b2838273b3719540b176b794b193b783973150317621502191402130b38495749143b16253714031321084a743a7617587a375a35273217387a175a1a4715471a371537143717621)) = box27686_27_gram2088_run0 := by decide +kernel

private def box27686_27_gram2088_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2088_run0.bind (run row27686Orientation.signs 8 0x21b6b265b593b193b2838273b3719540))).map Grid.toRows)
private def box27686_27_gram2088_run32 : Option (Grid 12) := box27686_27_gram2088_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2088_run32_eq : (box27686_27_gram2088_run0.bind (run row27686Orientation.signs 8 0x21b6b265b593b193b2838273b3719540)) = box27686_27_gram2088_run32 := by decide +kernel

private theorem box27686_27_gram2088_run : box27686_27_gram2076_right.bind (run row27686Orientation.signs 40 0x21b6b265b593b193b2838273b3719540b176b794b193b783973150317621502191402130b38495749143b16253714031321084a743a7617587a375a35273217387a175a1a4715471a371537143717621) = box27686_27_gram2088_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x21b6b265b593b193b2838273b3719540b176b794b193b783973150317621502191402130b38495749143b16253714031321084a743a7617587a375a35273217387a175a1a4715471a371537143717621 box27686_27_gram2088_run0_eq (box27686_27_gram2088_run32_eq)

def box27686_27_gram2088 : Tree 12 := .close 40 0x21b6b265b593b193b2838273b3719540b176b794b193b783973150317621502191402130b38495749143b16253714031321084a743a7617587a375a35273217387a175a1a4715471a371537143717621
private theorem box27686_27_gram2088_checked : box27686_27_gram2088.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2076_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2088_run (by decide +kernel)

def box27686_27_gram2076 : Tree 12 := .split 3 0x61a554a1a621 1 7 (-39416545444152) box27686_27_gram2077 box27686_27_gram2088
private theorem box27686_27_gram2076_checked : box27686_27_gram2076.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2066_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2076_run box27686_27_gram2076_left_eq box27686_27_gram2076_right_eq box27686_27_gram2077_checked box27686_27_gram2088_checked

def box27686_27_gram2066 : Tree 12 := .split 21 0x21303210217321303210217321303210a2732173213032102173765361522130321052732173a3712130 1 10 (129890654105473) box27686_27_gram2067 box27686_27_gram2076
theorem box27686_27_gram2066_checked : box27686_27_gram2066.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2065_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2066_run box27686_27_gram2066_left_eq box27686_27_gram2066_right_eq box27686_27_gram2067_checked box27686_27_gram2076_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
