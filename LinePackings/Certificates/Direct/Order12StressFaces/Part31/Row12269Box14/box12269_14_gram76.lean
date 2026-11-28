module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box14.Bounds

/-! # Gram checks for row 12269 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12269_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram0_right.bind (run row12269Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12269_14_gram76_run0 : Option (Grid 12) := box12269_14_gram76_run0Rows.map Grid.ofRows
private theorem box12269_14_gram76_run0_eq : (box12269_14_gram0_right.bind (run row12269Orientation.signs 1 0x8673)) = box12269_14_gram76_run0 := by decide +kernel

private theorem box12269_14_gram76_run : box12269_14_gram0_right.bind (run row12269Orientation.signs 1 0x8673) = box12269_14_gram76_run0 :=
  box12269_14_gram76_run0_eq

private def box12269_14_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram76_run0 0 0 2 3 (92434833152021) false).map Grid.toRows)
private def box12269_14_gram76_left : Option (Grid 12) := box12269_14_gram76_leftRows.map Grid.ofRows
private theorem box12269_14_gram76_left_eq : splitChild? row12269Orientation.signs box12269_14_gram76_run0 0 0 2 3 (92434833152021) false = box12269_14_gram76_left := by decide +kernel

private def box12269_14_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram76_run0 0 0 2 3 (92434833152021) true).map Grid.toRows)
private def box12269_14_gram76_right : Option (Grid 12) := box12269_14_gram76_rightRows.map Grid.ofRows
private theorem box12269_14_gram76_right_eq : splitChild? row12269Orientation.signs box12269_14_gram76_run0 0 0 2 3 (92434833152021) true = box12269_14_gram76_right := by decide +kernel

private theorem box12269_14_gram77_run : box12269_14_gram76_left.bind (run row12269Orientation.signs 0 0x0) = box12269_14_gram76_left :=
  run_from_zero row12269Orientation.signs 0 box12269_14_gram76_left

private def box12269_14_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram76_left 0 0 2 8 (-92434832834618) false).map Grid.toRows)
private def box12269_14_gram77_left : Option (Grid 12) := box12269_14_gram77_leftRows.map Grid.ofRows
private theorem box12269_14_gram77_left_eq : splitChild? row12269Orientation.signs box12269_14_gram76_left 0 0 2 8 (-92434832834618) false = box12269_14_gram77_left := by decide +kernel

private def box12269_14_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram76_left 0 0 2 8 (-92434832834618) true).map Grid.toRows)
private def box12269_14_gram77_right : Option (Grid 12) := box12269_14_gram77_rightRows.map Grid.ofRows
private theorem box12269_14_gram77_right_eq : splitChild? row12269Orientation.signs box12269_14_gram76_left 0 0 2 8 (-92434832834618) true = box12269_14_gram77_right := by decide +kernel

private def box12269_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram77_left.bind (run row12269Orientation.signs 32 0x327672b1b1828130816280628632b132613260322130612032b8b38682b5b285b183b6828162863261322130612032b8b38682b5b285b6828632213032b8b38682b5b285b682863282b5b285b65282b5b2856582))).map Grid.toRows)
private def box12269_14_gram78_run0 : Option (Grid 12) := box12269_14_gram78_run0Rows.map Grid.ofRows
private theorem box12269_14_gram78_run0_eq : (box12269_14_gram77_left.bind (run row12269Orientation.signs 32 0x327672b1b1828130816280628632b132613260322130612032b8b38682b5b285b183b6828162863261322130612032b8b38682b5b285b6828632213032b8b38682b5b285b682863282b5b285b65282b5b2856582)) = box12269_14_gram78_run0 := by decide +kernel

private def box12269_14_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram78_run0.bind (run row12269Orientation.signs 10 0x327672b1b1828130816280628632b13261326032))).map Grid.toRows)
private def box12269_14_gram78_run32 : Option (Grid 12) := box12269_14_gram78_run32Rows.map Grid.ofRows
private theorem box12269_14_gram78_run32_eq : (box12269_14_gram78_run0.bind (run row12269Orientation.signs 10 0x327672b1b1828130816280628632b13261326032)) = box12269_14_gram78_run32 := by decide +kernel

private theorem box12269_14_gram78_run : box12269_14_gram77_left.bind (run row12269Orientation.signs 42 0x327672b1b1828130816280628632b132613260322130612032b8b38682b5b285b183b6828162863261322130612032b8b38682b5b285b6828632213032b8b38682b5b285b682863282b5b285b65282b5b2856582) = box12269_14_gram78_run32 :=
  run_from_eq row12269Orientation.signs 32 10 0x327672b1b1828130816280628632b132613260322130612032b8b38682b5b285b183b6828162863261322130612032b8b38682b5b285b6828632213032b8b38682b5b285b682863282b5b285b65282b5b2856582 box12269_14_gram78_run0_eq (box12269_14_gram78_run32_eq)

def box12269_14_gram78 : Tree 12 := .close 42 0x327672b1b1828130816280628632b132613260322130612032b8b38682b5b285b183b6828162863261322130612032b8b38682b5b285b6828632213032b8b38682b5b285b682863282b5b285b65282b5b2856582
private theorem box12269_14_gram78_checked : box12269_14_gram78.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram77_left = true :=
  Tree.checkToFrom_close_eq box12269_14_gram78_run (by decide +kernel)

private theorem box12269_14_gram79_run : box12269_14_gram77_right.bind (run row12269Orientation.signs 0 0x0) = box12269_14_gram77_right :=
  run_from_zero row12269Orientation.signs 0 box12269_14_gram77_right

private def box12269_14_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram77_right 0 0 3 6 (164191656871557) false).map Grid.toRows)
private def box12269_14_gram79_left : Option (Grid 12) := box12269_14_gram79_leftRows.map Grid.ofRows
private theorem box12269_14_gram79_left_eq : splitChild? row12269Orientation.signs box12269_14_gram77_right 0 0 3 6 (164191656871557) false = box12269_14_gram79_left := by decide +kernel

private def box12269_14_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram77_right 0 0 3 6 (164191656871557) true).map Grid.toRows)
private def box12269_14_gram79_right : Option (Grid 12) := box12269_14_gram79_rightRows.map Grid.ofRows
private theorem box12269_14_gram79_right_eq : splitChild? row12269Orientation.signs box12269_14_gram77_right 0 0 3 6 (164191656871557) true = box12269_14_gram79_right := by decide +kernel

private def box12269_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram79_left.bind (run row12269Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12269_14_gram80_run0 : Option (Grid 12) := box12269_14_gram80_run0Rows.map Grid.ofRows
private theorem box12269_14_gram80_run0_eq : (box12269_14_gram79_left.bind (run row12269Orientation.signs 1 0x6130)) = box12269_14_gram80_run0 := by decide +kernel

private theorem box12269_14_gram80_run : box12269_14_gram79_left.bind (run row12269Orientation.signs 1 0x6130) = box12269_14_gram80_run0 :=
  box12269_14_gram80_run0_eq

private def box12269_14_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram80_run0 0 0 2 3 (60606597705365) false).map Grid.toRows)
private def box12269_14_gram80_left : Option (Grid 12) := box12269_14_gram80_leftRows.map Grid.ofRows
private theorem box12269_14_gram80_left_eq : splitChild? row12269Orientation.signs box12269_14_gram80_run0 0 0 2 3 (60606597705365) false = box12269_14_gram80_left := by decide +kernel

private def box12269_14_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram80_run0 0 0 2 3 (60606597705365) true).map Grid.toRows)
private def box12269_14_gram80_right : Option (Grid 12) := box12269_14_gram80_rightRows.map Grid.ofRows
private theorem box12269_14_gram80_right_eq : splitChild? row12269Orientation.signs box12269_14_gram80_run0 0 0 2 3 (60606597705365) true = box12269_14_gram80_right := by decide +kernel

private def box12269_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram80_left.bind (run row12269Orientation.signs 16 0x32b8b386b685b285658286328231321021838172873287638620726360322130))).map Grid.toRows)
private def box12269_14_gram81_run0 : Option (Grid 12) := box12269_14_gram81_run0Rows.map Grid.ofRows
private theorem box12269_14_gram81_run0_eq : (box12269_14_gram80_left.bind (run row12269Orientation.signs 16 0x32b8b386b685b285658286328231321021838172873287638620726360322130)) = box12269_14_gram81_run0 := by decide +kernel

private theorem box12269_14_gram81_run : box12269_14_gram80_left.bind (run row12269Orientation.signs 16 0x32b8b386b685b285658286328231321021838172873287638620726360322130) = box12269_14_gram81_run0 :=
  box12269_14_gram81_run0_eq

def box12269_14_gram81 : Tree 12 := .close 16 0x32b8b386b685b285658286328231321021838172873287638620726360322130
private theorem box12269_14_gram81_checked : box12269_14_gram81.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram80_left = true :=
  Tree.checkToFrom_close_eq box12269_14_gram81_run (by decide +kernel)

private def box12269_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram80_right.bind (run row12269Orientation.signs 29 0x321032b8b3862183b6218130b6856582b18280628231813080628231b285b18386738162863282318721b3987263936281628632613260322130))).map Grid.toRows)
private def box12269_14_gram82_run0 : Option (Grid 12) := box12269_14_gram82_run0Rows.map Grid.ofRows
private theorem box12269_14_gram82_run0_eq : (box12269_14_gram80_right.bind (run row12269Orientation.signs 29 0x321032b8b3862183b6218130b6856582b18280628231813080628231b285b18386738162863282318721b3987263936281628632613260322130)) = box12269_14_gram82_run0 := by decide +kernel

private theorem box12269_14_gram82_run : box12269_14_gram80_right.bind (run row12269Orientation.signs 29 0x321032b8b3862183b6218130b6856582b18280628231813080628231b285b18386738162863282318721b3987263936281628632613260322130) = box12269_14_gram82_run0 :=
  box12269_14_gram82_run0_eq

def box12269_14_gram82 : Tree 12 := .close 29 0x321032b8b3862183b6218130b6856582b18280628231813080628231b285b18386738162863282318721b3987263936281628632613260322130
private theorem box12269_14_gram82_checked : box12269_14_gram82.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram80_right = true :=
  Tree.checkToFrom_close_eq box12269_14_gram82_run (by decide +kernel)

def box12269_14_gram80 : Tree 12 := .split 1 0x6130 2 3 (60606597705365) box12269_14_gram81 box12269_14_gram82
private theorem box12269_14_gram80_checked : box12269_14_gram80.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram79_left = true :=
  Tree.checkToFrom_split_eq box12269_14_gram80_run box12269_14_gram80_left_eq box12269_14_gram80_right_eq box12269_14_gram81_checked box12269_14_gram82_checked

private def box12269_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram79_right.bind (run row12269Orientation.signs 1 0x9063))).map Grid.toRows)
private def box12269_14_gram83_run0 : Option (Grid 12) := box12269_14_gram83_run0Rows.map Grid.ofRows
private theorem box12269_14_gram83_run0_eq : (box12269_14_gram79_right.bind (run row12269Orientation.signs 1 0x9063)) = box12269_14_gram83_run0 := by decide +kernel

private theorem box12269_14_gram83_run : box12269_14_gram79_right.bind (run row12269Orientation.signs 1 0x9063) = box12269_14_gram83_run0 :=
  box12269_14_gram83_run0_eq

def box12269_14_gram83 : Tree 12 := .close 1 0x9063
private theorem box12269_14_gram83_checked : box12269_14_gram83.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram79_right = true :=
  Tree.checkToFrom_close_eq box12269_14_gram83_run (by decide +kernel)

def box12269_14_gram79 : Tree 12 := .split 0 0x0 3 6 (164191656871557) box12269_14_gram80 box12269_14_gram83
private theorem box12269_14_gram79_checked : box12269_14_gram79.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram77_right = true :=
  Tree.checkToFrom_split_eq box12269_14_gram79_run box12269_14_gram79_left_eq box12269_14_gram79_right_eq box12269_14_gram80_checked box12269_14_gram83_checked

def box12269_14_gram77 : Tree 12 := .split 0 0x0 2 8 (-92434832834618) box12269_14_gram78 box12269_14_gram79
private theorem box12269_14_gram77_checked : box12269_14_gram77.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram76_left = true :=
  Tree.checkToFrom_split_eq box12269_14_gram77_run box12269_14_gram77_left_eq box12269_14_gram77_right_eq box12269_14_gram78_checked box12269_14_gram79_checked

private def box12269_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram76_right.bind (run row12269Orientation.signs 12 0x61323210b398936221303210213032102130612032102130))).map Grid.toRows)
private def box12269_14_gram84_run0 : Option (Grid 12) := box12269_14_gram84_run0Rows.map Grid.ofRows
private theorem box12269_14_gram84_run0_eq : (box12269_14_gram76_right.bind (run row12269Orientation.signs 12 0x61323210b398936221303210213032102130612032102130)) = box12269_14_gram84_run0 := by decide +kernel

private theorem box12269_14_gram84_run : box12269_14_gram76_right.bind (run row12269Orientation.signs 12 0x61323210b398936221303210213032102130612032102130) = box12269_14_gram84_run0 :=
  box12269_14_gram84_run0_eq

private def box12269_14_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram84_run0 0 0 2 8 (-86356749197977) false).map Grid.toRows)
private def box12269_14_gram84_left : Option (Grid 12) := box12269_14_gram84_leftRows.map Grid.ofRows
private theorem box12269_14_gram84_left_eq : splitChild? row12269Orientation.signs box12269_14_gram84_run0 0 0 2 8 (-86356749197977) false = box12269_14_gram84_left := by decide +kernel

private def box12269_14_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram84_run0 0 0 2 8 (-86356749197977) true).map Grid.toRows)
private def box12269_14_gram84_right : Option (Grid 12) := box12269_14_gram84_rightRows.map Grid.ofRows
private theorem box12269_14_gram84_right_eq : splitChild? row12269Orientation.signs box12269_14_gram84_run0 0 0 2 8 (-86356749197977) true = box12269_14_gram84_right := by decide +kernel

private def box12269_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram84_left.bind (run row12269Orientation.signs 15 0x71b2713272b17261b28572636382b1828162863282b5b285b18382318120))).map Grid.toRows)
private def box12269_14_gram85_run0 : Option (Grid 12) := box12269_14_gram85_run0Rows.map Grid.ofRows
private theorem box12269_14_gram85_run0_eq : (box12269_14_gram84_left.bind (run row12269Orientation.signs 15 0x71b2713272b17261b28572636382b1828162863282b5b285b18382318120)) = box12269_14_gram85_run0 := by decide +kernel

private theorem box12269_14_gram85_run : box12269_14_gram84_left.bind (run row12269Orientation.signs 15 0x71b2713272b17261b28572636382b1828162863282b5b285b18382318120) = box12269_14_gram85_run0 :=
  box12269_14_gram85_run0_eq

def box12269_14_gram85 : Tree 12 := .close 15 0x71b2713272b17261b28572636382b1828162863282b5b285b18382318120
private theorem box12269_14_gram85_checked : box12269_14_gram85.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram84_left = true :=
  Tree.checkToFrom_close_eq box12269_14_gram85_run (by decide +kernel)

private def box12269_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram84_right.bind (run row12269Orientation.signs 9 0x218381628632823181628632823181628632))).map Grid.toRows)
private def box12269_14_gram86_run0 : Option (Grid 12) := box12269_14_gram86_run0Rows.map Grid.ofRows
private theorem box12269_14_gram86_run0_eq : (box12269_14_gram84_right.bind (run row12269Orientation.signs 9 0x218381628632823181628632823181628632)) = box12269_14_gram86_run0 := by decide +kernel

private theorem box12269_14_gram86_run : box12269_14_gram84_right.bind (run row12269Orientation.signs 9 0x218381628632823181628632823181628632) = box12269_14_gram86_run0 :=
  box12269_14_gram86_run0_eq

def box12269_14_gram86 : Tree 12 := .close 9 0x218381628632823181628632823181628632
private theorem box12269_14_gram86_checked : box12269_14_gram86.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram84_right = true :=
  Tree.checkToFrom_close_eq box12269_14_gram86_run (by decide +kernel)

def box12269_14_gram84 : Tree 12 := .split 12 0x61323210b398936221303210213032102130612032102130 2 8 (-86356749197977) box12269_14_gram85 box12269_14_gram86
private theorem box12269_14_gram84_checked : box12269_14_gram84.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram76_right = true :=
  Tree.checkToFrom_split_eq box12269_14_gram84_run box12269_14_gram84_left_eq box12269_14_gram84_right_eq box12269_14_gram85_checked box12269_14_gram86_checked

def box12269_14_gram76 : Tree 12 := .split 1 0x8673 2 3 (92434833152021) box12269_14_gram77 box12269_14_gram84
theorem box12269_14_gram76_checked : box12269_14_gram76.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box12269_14_gram76_run box12269_14_gram76_left_eq box12269_14_gram76_right_eq box12269_14_gram77_checked box12269_14_gram84_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
