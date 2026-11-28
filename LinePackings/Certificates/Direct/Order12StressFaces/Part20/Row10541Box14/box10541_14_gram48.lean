module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box14.Bounds

/-! # Gram checks for row 10541 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10541_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram0_right.bind (run row10541Orientation.signs 1 0x6073))).map Grid.toRows)
private def box10541_14_gram48_run0 : Option (Grid 12) := box10541_14_gram48_run0Rows.map Grid.ofRows
private theorem box10541_14_gram48_run0_eq : (box10541_14_gram0_right.bind (run row10541Orientation.signs 1 0x6073)) = box10541_14_gram48_run0 := by decide +kernel

private theorem box10541_14_gram48_run : box10541_14_gram0_right.bind (run row10541Orientation.signs 1 0x6073) = box10541_14_gram48_run0 :=
  box10541_14_gram48_run0_eq

private def box10541_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram48_run0 0 0 4 6 (-119053892000608) false).map Grid.toRows)
private def box10541_14_gram48_left : Option (Grid 12) := box10541_14_gram48_leftRows.map Grid.ofRows
private theorem box10541_14_gram48_left_eq : splitChild? row10541Orientation.signs box10541_14_gram48_run0 0 0 4 6 (-119053892000608) false = box10541_14_gram48_left := by decide +kernel

private def box10541_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram48_run0 0 0 4 6 (-119053892000608) true).map Grid.toRows)
private def box10541_14_gram48_right : Option (Grid 12) := box10541_14_gram48_rightRows.map Grid.ofRows
private theorem box10541_14_gram48_right_eq : splitChild? row10541Orientation.signs box10541_14_gram48_run0 0 0 4 6 (-119053892000608) true = box10541_14_gram48_right := by decide +kernel

private def box10541_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram48_left.bind (run row10541Orientation.signs 1 0x4380))).map Grid.toRows)
private def box10541_14_gram49_run0 : Option (Grid 12) := box10541_14_gram49_run0Rows.map Grid.ofRows
private theorem box10541_14_gram49_run0_eq : (box10541_14_gram48_left.bind (run row10541Orientation.signs 1 0x4380)) = box10541_14_gram49_run0 := by decide +kernel

private theorem box10541_14_gram49_run : box10541_14_gram48_left.bind (run row10541Orientation.signs 1 0x4380) = box10541_14_gram49_run0 :=
  box10541_14_gram49_run0_eq

private def box10541_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram49_run0 0 0 3 4 (100065277872206) false).map Grid.toRows)
private def box10541_14_gram49_left : Option (Grid 12) := box10541_14_gram49_leftRows.map Grid.ofRows
private theorem box10541_14_gram49_left_eq : splitChild? row10541Orientation.signs box10541_14_gram49_run0 0 0 3 4 (100065277872206) false = box10541_14_gram49_left := by decide +kernel

private def box10541_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram49_run0 0 0 3 4 (100065277872206) true).map Grid.toRows)
private def box10541_14_gram49_right : Option (Grid 12) := box10541_14_gram49_rightRows.map Grid.ofRows
private theorem box10541_14_gram49_right_eq : splitChild? row10541Orientation.signs box10541_14_gram49_run0 0 0 3 4 (100065277872206) true = box10541_14_gram49_right := by decide +kernel

private def box10541_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram49_left.bind (run row10541Orientation.signs 2 0x90414031))).map Grid.toRows)
private def box10541_14_gram50_run0 : Option (Grid 12) := box10541_14_gram50_run0Rows.map Grid.ofRows
private theorem box10541_14_gram50_run0_eq : (box10541_14_gram49_left.bind (run row10541Orientation.signs 2 0x90414031)) = box10541_14_gram50_run0 := by decide +kernel

private theorem box10541_14_gram50_run : box10541_14_gram49_left.bind (run row10541Orientation.signs 2 0x90414031) = box10541_14_gram50_run0 :=
  box10541_14_gram50_run0_eq

private def box10541_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram50_run0 0 0 3 6 (164191656871557) false).map Grid.toRows)
private def box10541_14_gram50_left : Option (Grid 12) := box10541_14_gram50_leftRows.map Grid.ofRows
private theorem box10541_14_gram50_left_eq : splitChild? row10541Orientation.signs box10541_14_gram50_run0 0 0 3 6 (164191656871557) false = box10541_14_gram50_left := by decide +kernel

private def box10541_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram50_run0 0 0 3 6 (164191656871557) true).map Grid.toRows)
private def box10541_14_gram50_right : Option (Grid 12) := box10541_14_gram50_rightRows.map Grid.ofRows
private theorem box10541_14_gram50_right_eq : splitChild? row10541Orientation.signs box10541_14_gram50_run0 0 0 3 6 (164191656871557) true = box10541_14_gram50_right := by decide +kernel

private def box10541_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram50_left.bind (run row10541Orientation.signs 2 0x60737063))).map Grid.toRows)
private def box10541_14_gram51_run0 : Option (Grid 12) := box10541_14_gram51_run0Rows.map Grid.ofRows
private theorem box10541_14_gram51_run0_eq : (box10541_14_gram50_left.bind (run row10541Orientation.signs 2 0x60737063)) = box10541_14_gram51_run0 := by decide +kernel

private theorem box10541_14_gram51_run : box10541_14_gram50_left.bind (run row10541Orientation.signs 2 0x60737063) = box10541_14_gram51_run0 :=
  box10541_14_gram51_run0_eq

private def box10541_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram51_run0 0 0 4 6 (-164191656871557) false).map Grid.toRows)
private def box10541_14_gram51_left : Option (Grid 12) := box10541_14_gram51_leftRows.map Grid.ofRows
private theorem box10541_14_gram51_left_eq : splitChild? row10541Orientation.signs box10541_14_gram51_run0 0 0 4 6 (-164191656871557) false = box10541_14_gram51_left := by decide +kernel

private def box10541_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram51_run0 0 0 4 6 (-164191656871557) true).map Grid.toRows)
private def box10541_14_gram51_right : Option (Grid 12) := box10541_14_gram51_rightRows.map Grid.ofRows
private theorem box10541_14_gram51_right_eq : splitChild? row10541Orientation.signs box10541_14_gram51_run0 0 0 4 6 (-164191656871557) true = box10541_14_gram51_right := by decide +kernel

private def box10541_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram51_left.bind (run row10541Orientation.signs 2 0x74966194))).map Grid.toRows)
private def box10541_14_gram52_run0 : Option (Grid 12) := box10541_14_gram52_run0Rows.map Grid.ofRows
private theorem box10541_14_gram52_run0_eq : (box10541_14_gram51_left.bind (run row10541Orientation.signs 2 0x74966194)) = box10541_14_gram52_run0 := by decide +kernel

private theorem box10541_14_gram52_run : box10541_14_gram51_left.bind (run row10541Orientation.signs 2 0x74966194) = box10541_14_gram52_run0 :=
  box10541_14_gram52_run0_eq

private def box10541_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram52_run0 0 0 3 4 (76313230692939) false).map Grid.toRows)
private def box10541_14_gram52_left : Option (Grid 12) := box10541_14_gram52_leftRows.map Grid.ofRows
private theorem box10541_14_gram52_left_eq : splitChild? row10541Orientation.signs box10541_14_gram52_run0 0 0 3 4 (76313230692939) false = box10541_14_gram52_left := by decide +kernel

private def box10541_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram52_run0 0 0 3 4 (76313230692939) true).map Grid.toRows)
private def box10541_14_gram52_right : Option (Grid 12) := box10541_14_gram52_rightRows.map Grid.ofRows
private theorem box10541_14_gram52_right_eq : splitChild? row10541Orientation.signs box10541_14_gram52_run0 0 0 3 4 (76313230692939) true = box10541_14_gram52_right := by decide +kernel

private def box10541_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram52_left.bind (run row10541Orientation.signs 14 0x87a38031a3948143438080434380a964a64380434380408380439341))).map Grid.toRows)
private def box10541_14_gram53_run0 : Option (Grid 12) := box10541_14_gram53_run0Rows.map Grid.ofRows
private theorem box10541_14_gram53_run0_eq : (box10541_14_gram52_left.bind (run row10541Orientation.signs 14 0x87a38031a3948143438080434380a964a64380434380408380439341)) = box10541_14_gram53_run0 := by decide +kernel

private theorem box10541_14_gram53_run : box10541_14_gram52_left.bind (run row10541Orientation.signs 14 0x87a38031a3948143438080434380a964a64380434380408380439341) = box10541_14_gram53_run0 :=
  box10541_14_gram53_run0_eq

private def box10541_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram53_run0 0 0 3 6 (141622774436082) false).map Grid.toRows)
private def box10541_14_gram53_left : Option (Grid 12) := box10541_14_gram53_leftRows.map Grid.ofRows
private theorem box10541_14_gram53_left_eq : splitChild? row10541Orientation.signs box10541_14_gram53_run0 0 0 3 6 (141622774436082) false = box10541_14_gram53_left := by decide +kernel

private def box10541_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram53_run0 0 0 3 6 (141622774436082) true).map Grid.toRows)
private def box10541_14_gram53_right : Option (Grid 12) := box10541_14_gram53_rightRows.map Grid.ofRows
private theorem box10541_14_gram53_right_eq : splitChild? row10541Orientation.signs box10541_14_gram53_run0 0 0 3 6 (141622774436082) true = box10541_14_gram53_right := by decide +kernel

private def box10541_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram53_left.bind (run row10541Orientation.signs 5 0xa0432170743072637063))).map Grid.toRows)
private def box10541_14_gram54_run0 : Option (Grid 12) := box10541_14_gram54_run0Rows.map Grid.ofRows
private theorem box10541_14_gram54_run0_eq : (box10541_14_gram53_left.bind (run row10541Orientation.signs 5 0xa0432170743072637063)) = box10541_14_gram54_run0 := by decide +kernel

private theorem box10541_14_gram54_run : box10541_14_gram53_left.bind (run row10541Orientation.signs 5 0xa0432170743072637063) = box10541_14_gram54_run0 :=
  box10541_14_gram54_run0_eq

private def box10541_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram54_run0 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box10541_14_gram54_left : Option (Grid 12) := box10541_14_gram54_leftRows.map Grid.ofRows
private theorem box10541_14_gram54_left_eq : splitChild? row10541Orientation.signs box10541_14_gram54_run0 0 0 4 6 (-186760539307032) false = box10541_14_gram54_left := by decide +kernel

private def box10541_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram54_run0 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box10541_14_gram54_right : Option (Grid 12) := box10541_14_gram54_rightRows.map Grid.ofRows
private theorem box10541_14_gram54_right_eq : splitChild? row10541Orientation.signs box10541_14_gram54_run0 0 0 4 6 (-186760539307032) true = box10541_14_gram54_right := by decide +kernel

private def box10541_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram54_left.bind (run row10541Orientation.signs 28 0x64324290924032404296908492747263426390626032927198a032404296976490629271a04121707496a194a964976472634263a6433210))).map Grid.toRows)
private def box10541_14_gram55_run0 : Option (Grid 12) := box10541_14_gram55_run0Rows.map Grid.ofRows
private theorem box10541_14_gram55_run0_eq : (box10541_14_gram54_left.bind (run row10541Orientation.signs 28 0x64324290924032404296908492747263426390626032927198a032404296976490629271a04121707496a194a964976472634263a6433210)) = box10541_14_gram55_run0 := by decide +kernel

private theorem box10541_14_gram55_run : box10541_14_gram54_left.bind (run row10541Orientation.signs 28 0x64324290924032404296908492747263426390626032927198a032404296976490629271a04121707496a194a964976472634263a6433210) = box10541_14_gram55_run0 :=
  box10541_14_gram55_run0_eq

def box10541_14_gram55 : Tree 12 := .close 28 0x64324290924032404296908492747263426390626032927198a032404296976490629271a04121707496a194a964976472634263a6433210
private theorem box10541_14_gram55_checked : box10541_14_gram55.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram54_left = true :=
  Tree.checkToFrom_close_eq box10541_14_gram55_run (by decide +kernel)

private def box10541_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram54_right.bind (run row10541Orientation.signs 13 0x3190934093769084906298719271976161309764726360433210))).map Grid.toRows)
private def box10541_14_gram56_run0 : Option (Grid 12) := box10541_14_gram56_run0Rows.map Grid.ofRows
private theorem box10541_14_gram56_run0_eq : (box10541_14_gram54_right.bind (run row10541Orientation.signs 13 0x3190934093769084906298719271976161309764726360433210)) = box10541_14_gram56_run0 := by decide +kernel

private theorem box10541_14_gram56_run : box10541_14_gram54_right.bind (run row10541Orientation.signs 13 0x3190934093769084906298719271976161309764726360433210) = box10541_14_gram56_run0 :=
  box10541_14_gram56_run0_eq

def box10541_14_gram56 : Tree 12 := .close 13 0x3190934093769084906298719271976161309764726360433210
private theorem box10541_14_gram56_checked : box10541_14_gram56.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram54_right = true :=
  Tree.checkToFrom_close_eq box10541_14_gram56_run (by decide +kernel)

def box10541_14_gram54 : Tree 12 := .split 5 0xa0432170743072637063 4 6 (-186760539307032) box10541_14_gram55 box10541_14_gram56
private theorem box10541_14_gram54_checked : box10541_14_gram54.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram53_left = true :=
  Tree.checkToFrom_split_eq box10541_14_gram54_run box10541_14_gram54_left_eq box10541_14_gram54_right_eq box10541_14_gram55_checked box10541_14_gram56_checked

private def box10541_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram53_right.bind (run row10541Orientation.signs 32 0x319093409376908490629271972198a02140429697647263906274329271427021707240324074304296708360737263927132403210976487a342a0427021707430a3767083a073726342637063a643a0434380))).map Grid.toRows)
private def box10541_14_gram57_run0 : Option (Grid 12) := box10541_14_gram57_run0Rows.map Grid.ofRows
private theorem box10541_14_gram57_run0_eq : (box10541_14_gram53_right.bind (run row10541Orientation.signs 32 0x319093409376908490629271972198a02140429697647263906274329271427021707240324074304296708360737263927132403210976487a342a0427021707430a3767083a073726342637063a643a0434380)) = box10541_14_gram57_run0 := by decide +kernel

private def box10541_14_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram57_run0.bind (run row10541Orientation.signs 10 0x319093409376908490629271972198a021404296))).map Grid.toRows)
private def box10541_14_gram57_run32 : Option (Grid 12) := box10541_14_gram57_run32Rows.map Grid.ofRows
private theorem box10541_14_gram57_run32_eq : (box10541_14_gram57_run0.bind (run row10541Orientation.signs 10 0x319093409376908490629271972198a021404296)) = box10541_14_gram57_run32 := by decide +kernel

private theorem box10541_14_gram57_run : box10541_14_gram53_right.bind (run row10541Orientation.signs 42 0x319093409376908490629271972198a02140429697647263906274329271427021707240324074304296708360737263927132403210976487a342a0427021707430a3767083a073726342637063a643a0434380) = box10541_14_gram57_run32 :=
  run_from_eq row10541Orientation.signs 32 10 0x319093409376908490629271972198a02140429697647263906274329271427021707240324074304296708360737263927132403210976487a342a0427021707430a3767083a073726342637063a643a0434380 box10541_14_gram57_run0_eq (box10541_14_gram57_run32_eq)

def box10541_14_gram57 : Tree 12 := .close 42 0x319093409376908490629271972198a02140429697647263906274329271427021707240324074304296708360737263927132403210976487a342a0427021707430a3767083a073726342637063a643a0434380
private theorem box10541_14_gram57_checked : box10541_14_gram57.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram53_right = true :=
  Tree.checkToFrom_close_eq box10541_14_gram57_run (by decide +kernel)

def box10541_14_gram53 : Tree 12 := .split 14 0x87a38031a3948143438080434380a964a64380434380408380439341 3 6 (141622774436082) box10541_14_gram54 box10541_14_gram57
private theorem box10541_14_gram53_checked : box10541_14_gram53.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram52_left = true :=
  Tree.checkToFrom_split_eq box10541_14_gram53_run box10541_14_gram53_left_eq box10541_14_gram53_right_eq box10541_14_gram54_checked box10541_14_gram57_checked

private def box10541_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram52_right.bind (run row10541Orientation.signs 4 0xa964a643a0434031))).map Grid.toRows)
private def box10541_14_gram58_run0 : Option (Grid 12) := box10541_14_gram58_run0Rows.map Grid.ofRows
private theorem box10541_14_gram58_run0_eq : (box10541_14_gram52_right.bind (run row10541Orientation.signs 4 0xa964a643a0434031)) = box10541_14_gram58_run0 := by decide +kernel

private theorem box10541_14_gram58_run : box10541_14_gram52_right.bind (run row10541Orientation.signs 4 0xa964a643a0434031) = box10541_14_gram58_run0 :=
  box10541_14_gram58_run0_eq

private def box10541_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram58_run0 0 0 3 6 (141622774436082) false).map Grid.toRows)
private def box10541_14_gram58_left : Option (Grid 12) := box10541_14_gram58_leftRows.map Grid.ofRows
private theorem box10541_14_gram58_left_eq : splitChild? row10541Orientation.signs box10541_14_gram58_run0 0 0 3 6 (141622774436082) false = box10541_14_gram58_left := by decide +kernel

private def box10541_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram58_run0 0 0 3 6 (141622774436082) true).map Grid.toRows)
private def box10541_14_gram58_right : Option (Grid 12) := box10541_14_gram58_rightRows.map Grid.ofRows
private theorem box10541_14_gram58_right_eq : splitChild? row10541Orientation.signs box10541_14_gram58_run0 0 0 3 6 (141622774436082) true = box10541_14_gram58_right := by decide +kernel

private def box10541_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram58_left.bind (run row10541Orientation.signs 7 0x2170726332102170743072637063))).map Grid.toRows)
private def box10541_14_gram59_run0 : Option (Grid 12) := box10541_14_gram59_run0Rows.map Grid.ofRows
private theorem box10541_14_gram59_run0_eq : (box10541_14_gram58_left.bind (run row10541Orientation.signs 7 0x2170726332102170743072637063)) = box10541_14_gram59_run0 := by decide +kernel

private theorem box10541_14_gram59_run : box10541_14_gram58_left.bind (run row10541Orientation.signs 7 0x2170726332102170743072637063) = box10541_14_gram59_run0 :=
  box10541_14_gram59_run0_eq

private def box10541_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram59_run0 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box10541_14_gram59_left : Option (Grid 12) := box10541_14_gram59_leftRows.map Grid.ofRows
private theorem box10541_14_gram59_left_eq : splitChild? row10541Orientation.signs box10541_14_gram59_run0 0 0 4 6 (-186760539307032) false = box10541_14_gram59_left := by decide +kernel

private def box10541_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram59_run0 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box10541_14_gram59_right : Option (Grid 12) := box10541_14_gram59_rightRows.map Grid.ofRows
private theorem box10541_14_gram59_right_eq : splitChild? row10541Orientation.signs box10541_14_gram59_run0 0 0 4 6 (-186760539307032) true = box10541_14_gram59_right := by decide +kernel

private def box10541_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram59_left.bind (run row10541Orientation.signs 28 0x42909240429690849274726342639062603298a09270324042969084976490629271a041217097a6749698a4a194a96472634263a6433210))).map Grid.toRows)
private def box10541_14_gram60_run0 : Option (Grid 12) := box10541_14_gram60_run0Rows.map Grid.ofRows
private theorem box10541_14_gram60_run0_eq : (box10541_14_gram59_left.bind (run row10541Orientation.signs 28 0x42909240429690849274726342639062603298a09270324042969084976490629271a041217097a6749698a4a194a96472634263a6433210)) = box10541_14_gram60_run0 := by decide +kernel

private theorem box10541_14_gram60_run : box10541_14_gram59_left.bind (run row10541Orientation.signs 28 0x42909240429690849274726342639062603298a09270324042969084976490629271a041217097a6749698a4a194a96472634263a6433210) = box10541_14_gram60_run0 :=
  box10541_14_gram60_run0_eq

def box10541_14_gram60 : Tree 12 := .close 28 0x42909240429690849274726342639062603298a09270324042969084976490629271a041217097a6749698a4a194a96472634263a6433210
private theorem box10541_14_gram60_checked : box10541_14_gram60.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram59_left = true :=
  Tree.checkToFrom_close_eq box10541_14_gram60_run (by decide +kernel)

private def box10541_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram59_right.bind (run row10541Orientation.signs 18 0x9062603292719761213090847263613298a032402140429690629271a041a194a9649764))).map Grid.toRows)
private def box10541_14_gram61_run0 : Option (Grid 12) := box10541_14_gram61_run0Rows.map Grid.ofRows
private theorem box10541_14_gram61_run0_eq : (box10541_14_gram59_right.bind (run row10541Orientation.signs 18 0x9062603292719761213090847263613298a032402140429690629271a041a194a9649764)) = box10541_14_gram61_run0 := by decide +kernel

private theorem box10541_14_gram61_run : box10541_14_gram59_right.bind (run row10541Orientation.signs 18 0x9062603292719761213090847263613298a032402140429690629271a041a194a9649764) = box10541_14_gram61_run0 :=
  box10541_14_gram61_run0_eq

def box10541_14_gram61 : Tree 12 := .close 18 0x9062603292719761213090847263613298a032402140429690629271a041a194a9649764
private theorem box10541_14_gram61_checked : box10541_14_gram61.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram59_right = true :=
  Tree.checkToFrom_close_eq box10541_14_gram61_run (by decide +kernel)

def box10541_14_gram59 : Tree 12 := .split 7 0x2170726332102170743072637063 4 6 (-186760539307032) box10541_14_gram60 box10541_14_gram61
private theorem box10541_14_gram59_checked : box10541_14_gram59.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram58_left = true :=
  Tree.checkToFrom_split_eq box10541_14_gram59_run box10541_14_gram59_left_eq box10541_14_gram59_right_eq box10541_14_gram60_checked box10541_14_gram61_checked

private def box10541_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram58_right.bind (run row10541Orientation.signs 31 0x908490629271976198a0976474a29062a04261326032927121703240429672634263927132404296976474a2927142707263321021707430726342637063))).map Grid.toRows)
private def box10541_14_gram62_run0 : Option (Grid 12) := box10541_14_gram62_run0Rows.map Grid.ofRows
private theorem box10541_14_gram62_run0_eq : (box10541_14_gram58_right.bind (run row10541Orientation.signs 31 0x908490629271976198a0976474a29062a04261326032927121703240429672634263927132404296976474a2927142707263321021707430726342637063)) = box10541_14_gram62_run0 := by decide +kernel

private theorem box10541_14_gram62_run : box10541_14_gram58_right.bind (run row10541Orientation.signs 31 0x908490629271976198a0976474a29062a04261326032927121703240429672634263927132404296976474a2927142707263321021707430726342637063) = box10541_14_gram62_run0 :=
  box10541_14_gram62_run0_eq

def box10541_14_gram62 : Tree 12 := .close 31 0x908490629271976198a0976474a29062a04261326032927121703240429672634263927132404296976474a2927142707263321021707430726342637063
private theorem box10541_14_gram62_checked : box10541_14_gram62.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram58_right = true :=
  Tree.checkToFrom_close_eq box10541_14_gram62_run (by decide +kernel)

def box10541_14_gram58 : Tree 12 := .split 4 0xa964a643a0434031 3 6 (141622774436082) box10541_14_gram59 box10541_14_gram62
private theorem box10541_14_gram58_checked : box10541_14_gram58.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram52_right = true :=
  Tree.checkToFrom_split_eq box10541_14_gram58_run box10541_14_gram58_left_eq box10541_14_gram58_right_eq box10541_14_gram59_checked box10541_14_gram62_checked

def box10541_14_gram52 : Tree 12 := .split 2 0x74966194 3 4 (76313230692939) box10541_14_gram53 box10541_14_gram58
private theorem box10541_14_gram52_checked : box10541_14_gram52.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram51_left = true :=
  Tree.checkToFrom_split_eq box10541_14_gram52_run box10541_14_gram52_left_eq box10541_14_gram52_right_eq box10541_14_gram53_checked box10541_14_gram58_checked

private theorem box10541_14_gram63_run : box10541_14_gram51_right.bind (run row10541Orientation.signs 0 0x0) = box10541_14_gram51_right :=
  run_from_zero row10541Orientation.signs 0 box10541_14_gram51_right

private def box10541_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram51_right 0 0 3 4 (76313230692939) false).map Grid.toRows)
private def box10541_14_gram63_left : Option (Grid 12) := box10541_14_gram63_leftRows.map Grid.ofRows
private theorem box10541_14_gram63_left_eq : splitChild? row10541Orientation.signs box10541_14_gram51_right 0 0 3 4 (76313230692939) false = box10541_14_gram63_left := by decide +kernel

private def box10541_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram51_right 0 0 3 4 (76313230692939) true).map Grid.toRows)
private def box10541_14_gram63_right : Option (Grid 12) := box10541_14_gram63_rightRows.map Grid.ofRows
private theorem box10541_14_gram63_right_eq : splitChild? row10541Orientation.signs box10541_14_gram51_right 0 0 3 4 (76313230692939) true = box10541_14_gram63_right := by decide +kernel

private def box10541_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram63_left.bind (run row10541Orientation.signs 4 0x8043431040839341))).map Grid.toRows)
private def box10541_14_gram64_run0 : Option (Grid 12) := box10541_14_gram64_run0Rows.map Grid.ofRows
private theorem box10541_14_gram64_run0_eq : (box10541_14_gram63_left.bind (run row10541Orientation.signs 4 0x8043431040839341)) = box10541_14_gram64_run0 := by decide +kernel

private theorem box10541_14_gram64_run : box10541_14_gram63_left.bind (run row10541Orientation.signs 4 0x8043431040839341) = box10541_14_gram64_run0 :=
  box10541_14_gram64_run0_eq

private def box10541_14_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram64_run0 0 0 3 6 (141622774436082) false).map Grid.toRows)
private def box10541_14_gram64_left : Option (Grid 12) := box10541_14_gram64_leftRows.map Grid.ofRows
private theorem box10541_14_gram64_left_eq : splitChild? row10541Orientation.signs box10541_14_gram64_run0 0 0 3 6 (141622774436082) false = box10541_14_gram64_left := by decide +kernel

private def box10541_14_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram64_run0 0 0 3 6 (141622774436082) true).map Grid.toRows)
private def box10541_14_gram64_right : Option (Grid 12) := box10541_14_gram64_rightRows.map Grid.ofRows
private theorem box10541_14_gram64_right_eq : splitChild? row10541Orientation.signs box10541_14_gram64_run0 0 0 3 6 (141622774436082) true = box10541_14_gram64_right := by decide +kernel

private def box10541_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram64_left.bind (run row10541Orientation.signs 14 0x80949062987192719761217072606130976470638143604343807430))).map Grid.toRows)
private def box10541_14_gram65_run0 : Option (Grid 12) := box10541_14_gram65_run0Rows.map Grid.ofRows
private theorem box10541_14_gram65_run0_eq : (box10541_14_gram64_left.bind (run row10541Orientation.signs 14 0x80949062987192719761217072606130976470638143604343807430)) = box10541_14_gram65_run0 := by decide +kernel

private theorem box10541_14_gram65_run : box10541_14_gram64_left.bind (run row10541Orientation.signs 14 0x80949062987192719761217072606130976470638143604343807430) = box10541_14_gram65_run0 :=
  box10541_14_gram65_run0_eq

def box10541_14_gram65 : Tree 12 := .close 14 0x80949062987192719761217072606130976470638143604343807430
private theorem box10541_14_gram65_checked : box10541_14_gram65.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram64_left = true :=
  Tree.checkToFrom_close_eq box10541_14_gram65_run (by decide +kernel)

private def box10541_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram64_right.bind (run row10541Orientation.signs 21 0x931090439362906260329271976172613240613042104296604392714380217097646073726370637430))).map Grid.toRows)
private def box10541_14_gram66_run0 : Option (Grid 12) := box10541_14_gram66_run0Rows.map Grid.ofRows
private theorem box10541_14_gram66_run0_eq : (box10541_14_gram64_right.bind (run row10541Orientation.signs 21 0x931090439362906260329271976172613240613042104296604392714380217097646073726370637430)) = box10541_14_gram66_run0 := by decide +kernel

private theorem box10541_14_gram66_run : box10541_14_gram64_right.bind (run row10541Orientation.signs 21 0x931090439362906260329271976172613240613042104296604392714380217097646073726370637430) = box10541_14_gram66_run0 :=
  box10541_14_gram66_run0_eq

def box10541_14_gram66 : Tree 12 := .close 21 0x931090439362906260329271976172613240613042104296604392714380217097646073726370637430
private theorem box10541_14_gram66_checked : box10541_14_gram66.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram64_right = true :=
  Tree.checkToFrom_close_eq box10541_14_gram66_run (by decide +kernel)

def box10541_14_gram64 : Tree 12 := .split 4 0x8043431040839341 3 6 (141622774436082) box10541_14_gram65 box10541_14_gram66
private theorem box10541_14_gram64_checked : box10541_14_gram64.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram63_left = true :=
  Tree.checkToFrom_split_eq box10541_14_gram64_run box10541_14_gram64_left_eq box10541_14_gram64_right_eq box10541_14_gram65_checked box10541_14_gram66_checked

private def box10541_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram63_right.bind (run row10541Orientation.signs 5 0x97647430814380434031))).map Grid.toRows)
private def box10541_14_gram67_run0 : Option (Grid 12) := box10541_14_gram67_run0Rows.map Grid.ofRows
private theorem box10541_14_gram67_run0_eq : (box10541_14_gram63_right.bind (run row10541Orientation.signs 5 0x97647430814380434031)) = box10541_14_gram67_run0 := by decide +kernel

private theorem box10541_14_gram67_run : box10541_14_gram63_right.bind (run row10541Orientation.signs 5 0x97647430814380434031) = box10541_14_gram67_run0 :=
  box10541_14_gram67_run0_eq

private def box10541_14_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram67_run0 0 0 3 6 (141622774436082) false).map Grid.toRows)
private def box10541_14_gram67_left : Option (Grid 12) := box10541_14_gram67_leftRows.map Grid.ofRows
private theorem box10541_14_gram67_left_eq : splitChild? row10541Orientation.signs box10541_14_gram67_run0 0 0 3 6 (141622774436082) false = box10541_14_gram67_left := by decide +kernel

private def box10541_14_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram67_run0 0 0 3 6 (141622774436082) true).map Grid.toRows)
private def box10541_14_gram67_right : Option (Grid 12) := box10541_14_gram67_rightRows.map Grid.ofRows
private theorem box10541_14_gram67_right_eq : splitChild? row10541Orientation.signs box10541_14_gram67_run0 0 0 3 6 (141622774436082) true = box10541_14_gram67_right := by decide +kernel

private def box10541_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram67_left.bind (run row10541Orientation.signs 20 0x94809840809490849062987192719761613021307263604360323240421042969271217072637063))).map Grid.toRows)
private def box10541_14_gram68_run0 : Option (Grid 12) := box10541_14_gram68_run0Rows.map Grid.ofRows
private theorem box10541_14_gram68_run0_eq : (box10541_14_gram67_left.bind (run row10541Orientation.signs 20 0x94809840809490849062987192719761613021307263604360323240421042969271217072637063)) = box10541_14_gram68_run0 := by decide +kernel

private theorem box10541_14_gram68_run : box10541_14_gram67_left.bind (run row10541Orientation.signs 20 0x94809840809490849062987192719761613021307263604360323240421042969271217072637063) = box10541_14_gram68_run0 :=
  box10541_14_gram68_run0_eq

def box10541_14_gram68 : Tree 12 := .close 20 0x94809840809490849062987192719761613021307263604360323240421042969271217072637063
private theorem box10541_14_gram68_checked : box10541_14_gram68.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram67_left = true :=
  Tree.checkToFrom_close_eq box10541_14_gram68_run (by decide +kernel)

private def box10541_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram67_right.bind (run row10541Orientation.signs 22 0x9710908490627042987192719761423197212170613072636132603232402140421042969271217072637063))).map Grid.toRows)
private def box10541_14_gram69_run0 : Option (Grid 12) := box10541_14_gram69_run0Rows.map Grid.ofRows
private theorem box10541_14_gram69_run0_eq : (box10541_14_gram67_right.bind (run row10541Orientation.signs 22 0x9710908490627042987192719761423197212170613072636132603232402140421042969271217072637063)) = box10541_14_gram69_run0 := by decide +kernel

private theorem box10541_14_gram69_run : box10541_14_gram67_right.bind (run row10541Orientation.signs 22 0x9710908490627042987192719761423197212170613072636132603232402140421042969271217072637063) = box10541_14_gram69_run0 :=
  box10541_14_gram69_run0_eq

def box10541_14_gram69 : Tree 12 := .close 22 0x9710908490627042987192719761423197212170613072636132603232402140421042969271217072637063
private theorem box10541_14_gram69_checked : box10541_14_gram69.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram67_right = true :=
  Tree.checkToFrom_close_eq box10541_14_gram69_run (by decide +kernel)

def box10541_14_gram67 : Tree 12 := .split 5 0x97647430814380434031 3 6 (141622774436082) box10541_14_gram68 box10541_14_gram69
private theorem box10541_14_gram67_checked : box10541_14_gram67.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram63_right = true :=
  Tree.checkToFrom_split_eq box10541_14_gram67_run box10541_14_gram67_left_eq box10541_14_gram67_right_eq box10541_14_gram68_checked box10541_14_gram69_checked

def box10541_14_gram63 : Tree 12 := .split 0 0x0 3 4 (76313230692939) box10541_14_gram64 box10541_14_gram67
private theorem box10541_14_gram63_checked : box10541_14_gram63.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram51_right = true :=
  Tree.checkToFrom_split_eq box10541_14_gram63_run box10541_14_gram63_left_eq box10541_14_gram63_right_eq box10541_14_gram64_checked box10541_14_gram67_checked

def box10541_14_gram51 : Tree 12 := .split 2 0x60737063 4 6 (-164191656871557) box10541_14_gram52 box10541_14_gram63
private theorem box10541_14_gram51_checked : box10541_14_gram51.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram50_left = true :=
  Tree.checkToFrom_split_eq box10541_14_gram51_run box10541_14_gram51_left_eq box10541_14_gram51_right_eq box10541_14_gram52_checked box10541_14_gram63_checked

private def box10541_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram50_right.bind (run row10541Orientation.signs 11 0x43802130321021303210213032102130327660737063))).map Grid.toRows)
private def box10541_14_gram70_run0 : Option (Grid 12) := box10541_14_gram70_run0Rows.map Grid.ofRows
private theorem box10541_14_gram70_run0_eq : (box10541_14_gram50_right.bind (run row10541Orientation.signs 11 0x43802130321021303210213032102130327660737063)) = box10541_14_gram70_run0 := by decide +kernel

private theorem box10541_14_gram70_run : box10541_14_gram50_right.bind (run row10541Orientation.signs 11 0x43802130321021303210213032102130327660737063) = box10541_14_gram70_run0 :=
  box10541_14_gram70_run0_eq

private def box10541_14_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram70_run0 0 0 4 6 (-164191656871557) false).map Grid.toRows)
private def box10541_14_gram70_left : Option (Grid 12) := box10541_14_gram70_leftRows.map Grid.ofRows
private theorem box10541_14_gram70_left_eq : splitChild? row10541Orientation.signs box10541_14_gram70_run0 0 0 4 6 (-164191656871557) false = box10541_14_gram70_left := by decide +kernel

private def box10541_14_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram70_run0 0 0 4 6 (-164191656871557) true).map Grid.toRows)
private def box10541_14_gram70_right : Option (Grid 12) := box10541_14_gram70_rightRows.map Grid.ofRows
private theorem box10541_14_gram70_right_eq : splitChild? row10541Orientation.signs box10541_14_gram70_run0 0 0 4 6 (-164191656871557) true = box10541_14_gram70_right := by decide +kernel

private theorem box10541_14_gram71_run : box10541_14_gram70_left.bind (run row10541Orientation.signs 0 0x0) = box10541_14_gram70_left :=
  run_from_zero row10541Orientation.signs 0 box10541_14_gram70_left

private def box10541_14_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram70_left 0 0 3 4 (76416473462450) false).map Grid.toRows)
private def box10541_14_gram71_left : Option (Grid 12) := box10541_14_gram71_leftRows.map Grid.ofRows
private theorem box10541_14_gram71_left_eq : splitChild? row10541Orientation.signs box10541_14_gram70_left 0 0 3 4 (76416473462450) false = box10541_14_gram71_left := by decide +kernel

private def box10541_14_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram70_left 0 0 3 4 (76416473462450) true).map Grid.toRows)
private def box10541_14_gram71_right : Option (Grid 12) := box10541_14_gram71_rightRows.map Grid.ofRows
private theorem box10541_14_gram71_right_eq : splitChild? row10541Orientation.signs box10541_14_gram70_left 0 0 3 4 (76416473462450) true = box10541_14_gram71_right := by decide +kernel

private def box10541_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram71_left.bind (run row10541Orientation.signs 24 0x908490629871927197617261217061309764607372637063614374a274306430423063a74263a6434380408381438043))).map Grid.toRows)
private def box10541_14_gram72_run0 : Option (Grid 12) := box10541_14_gram72_run0Rows.map Grid.ofRows
private theorem box10541_14_gram72_run0_eq : (box10541_14_gram71_left.bind (run row10541Orientation.signs 24 0x908490629871927197617261217061309764607372637063614374a274306430423063a74263a6434380408381438043)) = box10541_14_gram72_run0 := by decide +kernel

private theorem box10541_14_gram72_run : box10541_14_gram71_left.bind (run row10541Orientation.signs 24 0x908490629871927197617261217061309764607372637063614374a274306430423063a74263a6434380408381438043) = box10541_14_gram72_run0 :=
  box10541_14_gram72_run0_eq

def box10541_14_gram72 : Tree 12 := .close 24 0x908490629871927197617261217061309764607372637063614374a274306430423063a74263a6434380408381438043
private theorem box10541_14_gram72_checked : box10541_14_gram72.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram71_left = true :=
  Tree.checkToFrom_close_eq box10541_14_gram72_run (by decide +kernel)

private def box10541_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram71_right.bind (run row10541Orientation.signs 2 0x63a7a643))).map Grid.toRows)
private def box10541_14_gram73_run0 : Option (Grid 12) := box10541_14_gram73_run0Rows.map Grid.ofRows
private theorem box10541_14_gram73_run0_eq : (box10541_14_gram71_right.bind (run row10541Orientation.signs 2 0x63a7a643)) = box10541_14_gram73_run0 := by decide +kernel

private theorem box10541_14_gram73_run : box10541_14_gram71_right.bind (run row10541Orientation.signs 2 0x63a7a643) = box10541_14_gram73_run0 :=
  box10541_14_gram73_run0_eq

def box10541_14_gram73 : Tree 12 := .close 2 0x63a7a643
private theorem box10541_14_gram73_checked : box10541_14_gram73.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram71_right = true :=
  Tree.checkToFrom_close_eq box10541_14_gram73_run (by decide +kernel)

def box10541_14_gram71 : Tree 12 := .split 0 0x0 3 4 (76416473462450) box10541_14_gram72 box10541_14_gram73
private theorem box10541_14_gram71_checked : box10541_14_gram71.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram70_left = true :=
  Tree.checkToFrom_split_eq box10541_14_gram71_run box10541_14_gram71_left_eq box10541_14_gram71_right_eq box10541_14_gram72_checked box10541_14_gram73_checked

private theorem box10541_14_gram74_run : box10541_14_gram70_right.bind (run row10541Orientation.signs 0 0x0) = box10541_14_gram70_right :=
  run_from_zero row10541Orientation.signs 0 box10541_14_gram70_right

private def box10541_14_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram70_right 0 0 3 4 (76416473462450) false).map Grid.toRows)
private def box10541_14_gram74_left : Option (Grid 12) := box10541_14_gram74_leftRows.map Grid.ofRows
private theorem box10541_14_gram74_left_eq : splitChild? row10541Orientation.signs box10541_14_gram70_right 0 0 3 4 (76416473462450) false = box10541_14_gram74_left := by decide +kernel

private def box10541_14_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram70_right 0 0 3 4 (76416473462450) true).map Grid.toRows)
private def box10541_14_gram74_right : Option (Grid 12) := box10541_14_gram74_rightRows.map Grid.ofRows
private theorem box10541_14_gram74_right_eq : splitChild? row10541Orientation.signs box10541_14_gram70_right 0 0 3 4 (76416473462450) true = box10541_14_gram74_right := by decide +kernel

private def box10541_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram74_left.bind (run row10541Orientation.signs 32 0x90439372936290627291927197617261972193217240324021407430723042302130632061204263613260324380324021404296927172a89764823180318730743081438043824143804210408380439341))).map Grid.toRows)
private def box10541_14_gram75_run0 : Option (Grid 12) := box10541_14_gram75_run0Rows.map Grid.ofRows
private theorem box10541_14_gram75_run0_eq : (box10541_14_gram74_left.bind (run row10541Orientation.signs 32 0x90439372936290627291927197617261972193217240324021407430723042302130632061204263613260324380324021404296927172a89764823180318730743081438043824143804210408380439341)) = box10541_14_gram75_run0 := by decide +kernel

private def box10541_14_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram75_run0.bind (run row10541Orientation.signs 9 0x904393729362906272919271976172619721))).map Grid.toRows)
private def box10541_14_gram75_run32 : Option (Grid 12) := box10541_14_gram75_run32Rows.map Grid.ofRows
private theorem box10541_14_gram75_run32_eq : (box10541_14_gram75_run0.bind (run row10541Orientation.signs 9 0x904393729362906272919271976172619721)) = box10541_14_gram75_run32 := by decide +kernel

private theorem box10541_14_gram75_run : box10541_14_gram74_left.bind (run row10541Orientation.signs 41 0x90439372936290627291927197617261972193217240324021407430723042302130632061204263613260324380324021404296927172a89764823180318730743081438043824143804210408380439341) = box10541_14_gram75_run32 :=
  run_from_eq row10541Orientation.signs 32 9 0x90439372936290627291927197617261972193217240324021407430723042302130632061204263613260324380324021404296927172a89764823180318730743081438043824143804210408380439341 box10541_14_gram75_run0_eq (box10541_14_gram75_run32_eq)

def box10541_14_gram75 : Tree 12 := .close 41 0x90439372936290627291927197617261972193217240324021407430723042302130632061204263613260324380324021404296927172a89764823180318730743081438043824143804210408380439341
private theorem box10541_14_gram75_checked : box10541_14_gram75.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram74_left = true :=
  Tree.checkToFrom_close_eq box10541_14_gram75_run (by decide +kernel)

private def box10541_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram74_right.bind (run row10541Orientation.signs 5 0x97647430421090414031))).map Grid.toRows)
private def box10541_14_gram76_run0 : Option (Grid 12) := box10541_14_gram76_run0Rows.map Grid.ofRows
private theorem box10541_14_gram76_run0_eq : (box10541_14_gram74_right.bind (run row10541Orientation.signs 5 0x97647430421090414031)) = box10541_14_gram76_run0 := by decide +kernel

private theorem box10541_14_gram76_run : box10541_14_gram74_right.bind (run row10541Orientation.signs 5 0x97647430421090414031) = box10541_14_gram76_run0 :=
  box10541_14_gram76_run0_eq

private def box10541_14_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram76_run0 0 0 3 6 (186760539307031) false).map Grid.toRows)
private def box10541_14_gram76_left : Option (Grid 12) := box10541_14_gram76_leftRows.map Grid.ofRows
private theorem box10541_14_gram76_left_eq : splitChild? row10541Orientation.signs box10541_14_gram76_run0 0 0 3 6 (186760539307031) false = box10541_14_gram76_left := by decide +kernel

private def box10541_14_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram76_run0 0 0 3 6 (186760539307031) true).map Grid.toRows)
private def box10541_14_gram76_right : Option (Grid 12) := box10541_14_gram76_rightRows.map Grid.ofRows
private theorem box10541_14_gram76_right_eq : splitChild? row10541Orientation.signs box10541_14_gram76_run0 0 0 3 6 (186760539307031) true = box10541_14_gram76_right := by decide +kernel

private def box10541_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram76_left.bind (run row10541Orientation.signs 13 0x7291217097407240742042969764906292712170743072637063))).map Grid.toRows)
private def box10541_14_gram77_run0 : Option (Grid 12) := box10541_14_gram77_run0Rows.map Grid.ofRows
private theorem box10541_14_gram77_run0_eq : (box10541_14_gram76_left.bind (run row10541Orientation.signs 13 0x7291217097407240742042969764906292712170743072637063)) = box10541_14_gram77_run0 := by decide +kernel

private theorem box10541_14_gram77_run : box10541_14_gram76_left.bind (run row10541Orientation.signs 13 0x7291217097407240742042969764906292712170743072637063) = box10541_14_gram77_run0 :=
  box10541_14_gram77_run0_eq

def box10541_14_gram77 : Tree 12 := .close 13 0x7291217097407240742042969764906292712170743072637063
private theorem box10541_14_gram77_checked : box10541_14_gram77.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram76_left = true :=
  Tree.checkToFrom_close_eq box10541_14_gram77_run (by decide +kernel)

private def box10541_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram76_right.bind (run row10541Orientation.signs 15 0x749272919271976172619721726074304230713061302130327660737063))).map Grid.toRows)
private def box10541_14_gram78_run0 : Option (Grid 12) := box10541_14_gram78_run0Rows.map Grid.ofRows
private theorem box10541_14_gram78_run0_eq : (box10541_14_gram76_right.bind (run row10541Orientation.signs 15 0x749272919271976172619721726074304230713061302130327660737063)) = box10541_14_gram78_run0 := by decide +kernel

private theorem box10541_14_gram78_run : box10541_14_gram76_right.bind (run row10541Orientation.signs 15 0x749272919271976172619721726074304230713061302130327660737063) = box10541_14_gram78_run0 :=
  box10541_14_gram78_run0_eq

def box10541_14_gram78 : Tree 12 := .close 15 0x749272919271976172619721726074304230713061302130327660737063
private theorem box10541_14_gram78_checked : box10541_14_gram78.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram76_right = true :=
  Tree.checkToFrom_close_eq box10541_14_gram78_run (by decide +kernel)

def box10541_14_gram76 : Tree 12 := .split 5 0x97647430421090414031 3 6 (186760539307031) box10541_14_gram77 box10541_14_gram78
private theorem box10541_14_gram76_checked : box10541_14_gram76.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram74_right = true :=
  Tree.checkToFrom_split_eq box10541_14_gram76_run box10541_14_gram76_left_eq box10541_14_gram76_right_eq box10541_14_gram77_checked box10541_14_gram78_checked

def box10541_14_gram74 : Tree 12 := .split 0 0x0 3 4 (76416473462450) box10541_14_gram75 box10541_14_gram76
private theorem box10541_14_gram74_checked : box10541_14_gram74.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram70_right = true :=
  Tree.checkToFrom_split_eq box10541_14_gram74_run box10541_14_gram74_left_eq box10541_14_gram74_right_eq box10541_14_gram75_checked box10541_14_gram76_checked

def box10541_14_gram70 : Tree 12 := .split 11 0x43802130321021303210213032102130327660737063 4 6 (-164191656871557) box10541_14_gram71 box10541_14_gram74
private theorem box10541_14_gram70_checked : box10541_14_gram70.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram50_right = true :=
  Tree.checkToFrom_split_eq box10541_14_gram70_run box10541_14_gram70_left_eq box10541_14_gram70_right_eq box10541_14_gram71_checked box10541_14_gram74_checked

def box10541_14_gram50 : Tree 12 := .split 2 0x90414031 3 6 (164191656871557) box10541_14_gram51 box10541_14_gram70
private theorem box10541_14_gram50_checked : box10541_14_gram50.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram49_left = true :=
  Tree.checkToFrom_split_eq box10541_14_gram50_run box10541_14_gram50_left_eq box10541_14_gram50_right_eq box10541_14_gram51_checked box10541_14_gram70_checked

private def box10541_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram49_right.bind (run row10541Orientation.signs 32 0x87a3a342a042423142a032402130a042423142a032402130a0428231423142a0324042a38143a0438043a342a0424231403121304310324042314031823021303240431042104031431040314310403143104031431042a34031))).map Grid.toRows)
private def box10541_14_gram79_run0 : Option (Grid 12) := box10541_14_gram79_run0Rows.map Grid.ofRows
private theorem box10541_14_gram79_run0_eq : (box10541_14_gram49_right.bind (run row10541Orientation.signs 32 0x87a3a342a042423142a032402130a042423142a032402130a0428231423142a0324042a38143a0438043a342a0424231403121304310324042314031823021303240431042104031431040314310403143104031431042a34031)) = box10541_14_gram79_run0 := by decide +kernel

private def box10541_14_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram79_run0.bind (run row10541Orientation.signs 13 0x87a3a342a042423142a032402130a042423142a032402130a042))).map Grid.toRows)
private def box10541_14_gram79_run32 : Option (Grid 12) := box10541_14_gram79_run32Rows.map Grid.ofRows
private theorem box10541_14_gram79_run32_eq : (box10541_14_gram79_run0.bind (run row10541Orientation.signs 13 0x87a3a342a042423142a032402130a042423142a032402130a042)) = box10541_14_gram79_run32 := by decide +kernel

private theorem box10541_14_gram79_run : box10541_14_gram49_right.bind (run row10541Orientation.signs 45 0x87a3a342a042423142a032402130a042423142a032402130a0428231423142a0324042a38143a0438043a342a0424231403121304310324042314031823021303240431042104031431040314310403143104031431042a34031) = box10541_14_gram79_run32 :=
  run_from_eq row10541Orientation.signs 32 13 0x87a3a342a042423142a032402130a042423142a032402130a0428231423142a0324042a38143a0438043a342a0424231403121304310324042314031823021303240431042104031431040314310403143104031431042a34031 box10541_14_gram79_run0_eq (box10541_14_gram79_run32_eq)

private def box10541_14_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram79_run32 0 0 3 6 (164191656871557) false).map Grid.toRows)
private def box10541_14_gram79_left : Option (Grid 12) := box10541_14_gram79_leftRows.map Grid.ofRows
private theorem box10541_14_gram79_left_eq : splitChild? row10541Orientation.signs box10541_14_gram79_run32 0 0 3 6 (164191656871557) false = box10541_14_gram79_left := by decide +kernel

private def box10541_14_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram79_run32 0 0 3 6 (164191656871557) true).map Grid.toRows)
private def box10541_14_gram79_right : Option (Grid 12) := box10541_14_gram79_rightRows.map Grid.ofRows
private theorem box10541_14_gram79_right_eq : splitChild? row10541Orientation.signs box10541_14_gram79_run32 0 0 3 6 (164191656871557) true = box10541_14_gram79_right := by decide +kernel

private def box10541_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram79_left.bind (run row10541Orientation.signs 27 0x423142a03240214021307083a04242a03240a042423142a02130324087a3726370638143a0438043a342a0424231403142a021304310))).map Grid.toRows)
private def box10541_14_gram80_run0 : Option (Grid 12) := box10541_14_gram80_run0Rows.map Grid.ofRows
private theorem box10541_14_gram80_run0_eq : (box10541_14_gram79_left.bind (run row10541Orientation.signs 27 0x423142a03240214021307083a04242a03240a042423142a02130324087a3726370638143a0438043a342a0424231403142a021304310)) = box10541_14_gram80_run0 := by decide +kernel

private theorem box10541_14_gram80_run : box10541_14_gram79_left.bind (run row10541Orientation.signs 27 0x423142a03240214021307083a04242a03240a042423142a02130324087a3726370638143a0438043a342a0424231403142a021304310) = box10541_14_gram80_run0 :=
  box10541_14_gram80_run0_eq

private def box10541_14_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram80_run0 0 0 4 6 (-164191656871557) false).map Grid.toRows)
private def box10541_14_gram80_left : Option (Grid 12) := box10541_14_gram80_leftRows.map Grid.ofRows
private theorem box10541_14_gram80_left_eq : splitChild? row10541Orientation.signs box10541_14_gram80_run0 0 0 4 6 (-164191656871557) false = box10541_14_gram80_left := by decide +kernel

private def box10541_14_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram80_run0 0 0 4 6 (-164191656871557) true).map Grid.toRows)
private def box10541_14_gram80_right : Option (Grid 12) := box10541_14_gram80_rightRows.map Grid.ofRows
private theorem box10541_14_gram80_right_eq : splitChild? row10541Orientation.signs box10541_14_gram80_run0 0 0 4 6 (-164191656871557) true = box10541_14_gram80_right := by decide +kernel

private def box10541_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram80_left.bind (run row10541Orientation.signs 10 0x90849062987192719761976474a2613261407430))).map Grid.toRows)
private def box10541_14_gram81_run0 : Option (Grid 12) := box10541_14_gram81_run0Rows.map Grid.ofRows
private theorem box10541_14_gram81_run0_eq : (box10541_14_gram80_left.bind (run row10541Orientation.signs 10 0x90849062987192719761976474a2613261407430)) = box10541_14_gram81_run0 := by decide +kernel

private theorem box10541_14_gram81_run : box10541_14_gram80_left.bind (run row10541Orientation.signs 10 0x90849062987192719761976474a2613261407430) = box10541_14_gram81_run0 :=
  box10541_14_gram81_run0_eq

def box10541_14_gram81 : Tree 12 := .close 10 0x90849062987192719761976474a2613261407430
private theorem box10541_14_gram81_checked : box10541_14_gram81.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram80_left = true :=
  Tree.checkToFrom_close_eq box10541_14_gram81_run (by decide +kernel)

private def box10541_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram80_right.bind (run row10541Orientation.signs 24 0x908490629871927197617240614021402130642042969274976487a36073726374a2a342613292714231324074302130))).map Grid.toRows)
private def box10541_14_gram82_run0 : Option (Grid 12) := box10541_14_gram82_run0Rows.map Grid.ofRows
private theorem box10541_14_gram82_run0_eq : (box10541_14_gram80_right.bind (run row10541Orientation.signs 24 0x908490629871927197617240614021402130642042969274976487a36073726374a2a342613292714231324074302130)) = box10541_14_gram82_run0 := by decide +kernel

private theorem box10541_14_gram82_run : box10541_14_gram80_right.bind (run row10541Orientation.signs 24 0x908490629871927197617240614021402130642042969274976487a36073726374a2a342613292714231324074302130) = box10541_14_gram82_run0 :=
  box10541_14_gram82_run0_eq

def box10541_14_gram82 : Tree 12 := .close 24 0x908490629871927197617240614021402130642042969274976487a36073726374a2a342613292714231324074302130
private theorem box10541_14_gram82_checked : box10541_14_gram82.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram80_right = true :=
  Tree.checkToFrom_close_eq box10541_14_gram82_run (by decide +kernel)

def box10541_14_gram80 : Tree 12 := .split 27 0x423142a03240214021307083a04242a03240a042423142a02130324087a3726370638143a0438043a342a0424231403142a021304310 4 6 (-164191656871557) box10541_14_gram81 box10541_14_gram82
private theorem box10541_14_gram80_checked : box10541_14_gram80.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram79_left = true :=
  Tree.checkToFrom_split_eq box10541_14_gram80_run box10541_14_gram80_left_eq box10541_14_gram80_right_eq box10541_14_gram81_checked box10541_14_gram82_checked

private def box10541_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram79_right.bind (run row10541Orientation.signs 24 0x432042969274976474a29271427072407430643072a832767083607342637063804374a2423142a08240324021304310))).map Grid.toRows)
private def box10541_14_gram83_run0 : Option (Grid 12) := box10541_14_gram83_run0Rows.map Grid.ofRows
private theorem box10541_14_gram83_run0_eq : (box10541_14_gram79_right.bind (run row10541Orientation.signs 24 0x432042969274976474a29271427072407430643072a832767083607342637063804374a2423142a08240324021304310)) = box10541_14_gram83_run0 := by decide +kernel

private theorem box10541_14_gram83_run : box10541_14_gram79_right.bind (run row10541Orientation.signs 24 0x432042969274976474a29271427072407430643072a832767083607342637063804374a2423142a08240324021304310) = box10541_14_gram83_run0 :=
  box10541_14_gram83_run0_eq

def box10541_14_gram83 : Tree 12 := .close 24 0x432042969274976474a29271427072407430643072a832767083607342637063804374a2423142a08240324021304310
private theorem box10541_14_gram83_checked : box10541_14_gram83.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram79_right = true :=
  Tree.checkToFrom_close_eq box10541_14_gram83_run (by decide +kernel)

def box10541_14_gram79 : Tree 12 := .split 45 0x87a3a342a042423142a032402130a042423142a032402130a0428231423142a0324042a38143a0438043a342a0424231403121304310324042314031823021303240431042104031431040314310403143104031431042a34031 3 6 (164191656871557) box10541_14_gram80 box10541_14_gram83
private theorem box10541_14_gram79_checked : box10541_14_gram79.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram49_right = true :=
  Tree.checkToFrom_split_eq box10541_14_gram79_run box10541_14_gram79_left_eq box10541_14_gram79_right_eq box10541_14_gram80_checked box10541_14_gram83_checked

def box10541_14_gram49 : Tree 12 := .split 1 0x4380 3 4 (100065277872206) box10541_14_gram50 box10541_14_gram79
private theorem box10541_14_gram49_checked : box10541_14_gram49.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram48_left = true :=
  Tree.checkToFrom_split_eq box10541_14_gram49_run box10541_14_gram49_left_eq box10541_14_gram49_right_eq box10541_14_gram50_checked box10541_14_gram79_checked

private theorem box10541_14_gram84_run : box10541_14_gram48_right.bind (run row10541Orientation.signs 0 0x0) = box10541_14_gram48_right :=
  run_from_zero row10541Orientation.signs 0 box10541_14_gram48_right

private def box10541_14_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram48_right 0 0 3 4 (100065277872206) false).map Grid.toRows)
private def box10541_14_gram84_left : Option (Grid 12) := box10541_14_gram84_leftRows.map Grid.ofRows
private theorem box10541_14_gram84_left_eq : splitChild? row10541Orientation.signs box10541_14_gram48_right 0 0 3 4 (100065277872206) false = box10541_14_gram84_left := by decide +kernel

private def box10541_14_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram48_right 0 0 3 4 (100065277872206) true).map Grid.toRows)
private def box10541_14_gram84_right : Option (Grid 12) := box10541_14_gram84_rightRows.map Grid.ofRows
private theorem box10541_14_gram84_right_eq : splitChild? row10541Orientation.signs box10541_14_gram48_right 0 0 3 4 (100065277872206) true = box10541_14_gram84_right := by decide +kernel

private def box10541_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram84_left.bind (run row10541Orientation.signs 7 0x4031438040314380403143804031))).map Grid.toRows)
private def box10541_14_gram85_run0 : Option (Grid 12) := box10541_14_gram85_run0Rows.map Grid.ofRows
private theorem box10541_14_gram85_run0_eq : (box10541_14_gram84_left.bind (run row10541Orientation.signs 7 0x4031438040314380403143804031)) = box10541_14_gram85_run0 := by decide +kernel

private theorem box10541_14_gram85_run : box10541_14_gram84_left.bind (run row10541Orientation.signs 7 0x4031438040314380403143804031) = box10541_14_gram85_run0 :=
  box10541_14_gram85_run0_eq

private def box10541_14_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram85_run0 0 0 3 6 (164191656871557) false).map Grid.toRows)
private def box10541_14_gram85_left : Option (Grid 12) := box10541_14_gram85_leftRows.map Grid.ofRows
private theorem box10541_14_gram85_left_eq : splitChild? row10541Orientation.signs box10541_14_gram85_run0 0 0 3 6 (164191656871557) false = box10541_14_gram85_left := by decide +kernel

private def box10541_14_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram85_run0 0 0 3 6 (164191656871557) true).map Grid.toRows)
private def box10541_14_gram85_right : Option (Grid 12) := box10541_14_gram85_rightRows.map Grid.ofRows
private theorem box10541_14_gram85_right_eq : splitChild? row10541Orientation.signs box10541_14_gram85_run0 0 0 3 6 (164191656871557) true = box10541_14_gram85_right := by decide +kernel

private def box10541_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram85_left.bind (run row10541Orientation.signs 1 0x6043))).map Grid.toRows)
private def box10541_14_gram86_run0 : Option (Grid 12) := box10541_14_gram86_run0Rows.map Grid.ofRows
private theorem box10541_14_gram86_run0_eq : (box10541_14_gram85_left.bind (run row10541Orientation.signs 1 0x6043)) = box10541_14_gram86_run0 := by decide +kernel

private theorem box10541_14_gram86_run : box10541_14_gram85_left.bind (run row10541Orientation.signs 1 0x6043) = box10541_14_gram86_run0 :=
  box10541_14_gram86_run0_eq

private def box10541_14_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram86_run0 0 0 4 6 (-91843735091048) false).map Grid.toRows)
private def box10541_14_gram86_left : Option (Grid 12) := box10541_14_gram86_leftRows.map Grid.ofRows
private theorem box10541_14_gram86_left_eq : splitChild? row10541Orientation.signs box10541_14_gram86_run0 0 0 4 6 (-91843735091048) false = box10541_14_gram86_left := by decide +kernel

private def box10541_14_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram86_run0 0 0 4 6 (-91843735091048) true).map Grid.toRows)
private def box10541_14_gram86_right : Option (Grid 12) := box10541_14_gram86_rightRows.map Grid.ofRows
private theorem box10541_14_gram86_right_eq : splitChild? row10541Orientation.signs box10541_14_gram86_run0 0 0 4 6 (-91843735091048) true = box10541_14_gram86_right := by decide +kernel

private theorem box10541_14_gram87_run : box10541_14_gram86_left.bind (run row10541Orientation.signs 0 0x0) = box10541_14_gram86_left :=
  run_from_zero row10541Orientation.signs 0 box10541_14_gram86_left

private def box10541_14_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram86_left 0 0 3 4 (76313230692939) false).map Grid.toRows)
private def box10541_14_gram87_left : Option (Grid 12) := box10541_14_gram87_leftRows.map Grid.ofRows
private theorem box10541_14_gram87_left_eq : splitChild? row10541Orientation.signs box10541_14_gram86_left 0 0 3 4 (76313230692939) false = box10541_14_gram87_left := by decide +kernel

private def box10541_14_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram86_left 0 0 3 4 (76313230692939) true).map Grid.toRows)
private def box10541_14_gram87_right : Option (Grid 12) := box10541_14_gram87_rightRows.map Grid.ofRows
private theorem box10541_14_gram87_right_eq : splitChild? row10541Orientation.signs box10541_14_gram86_left 0 0 3 4 (76313230692939) true = box10541_14_gram87_right := by decide +kernel

private def box10541_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram87_left.bind (run row10541Orientation.signs 3 0x643040836043))).map Grid.toRows)
private def box10541_14_gram88_run0 : Option (Grid 12) := box10541_14_gram88_run0Rows.map Grid.ofRows
private theorem box10541_14_gram88_run0_eq : (box10541_14_gram87_left.bind (run row10541Orientation.signs 3 0x643040836043)) = box10541_14_gram88_run0 := by decide +kernel

private theorem box10541_14_gram88_run : box10541_14_gram87_left.bind (run row10541Orientation.signs 3 0x643040836043) = box10541_14_gram88_run0 :=
  box10541_14_gram88_run0_eq

def box10541_14_gram88 : Tree 12 := .close 3 0x643040836043
private theorem box10541_14_gram88_checked : box10541_14_gram88.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram87_left = true :=
  Tree.checkToFrom_close_eq box10541_14_gram88_run (by decide +kernel)

private def box10541_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram87_right.bind (run row10541Orientation.signs 6 0x306460436340643060434031))).map Grid.toRows)
private def box10541_14_gram89_run0 : Option (Grid 12) := box10541_14_gram89_run0Rows.map Grid.ofRows
private theorem box10541_14_gram89_run0_eq : (box10541_14_gram87_right.bind (run row10541Orientation.signs 6 0x306460436340643060434031)) = box10541_14_gram89_run0 := by decide +kernel

private theorem box10541_14_gram89_run : box10541_14_gram87_right.bind (run row10541Orientation.signs 6 0x306460436340643060434031) = box10541_14_gram89_run0 :=
  box10541_14_gram89_run0_eq

def box10541_14_gram89 : Tree 12 := .close 6 0x306460436340643060434031
private theorem box10541_14_gram89_checked : box10541_14_gram89.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram87_right = true :=
  Tree.checkToFrom_close_eq box10541_14_gram89_run (by decide +kernel)

def box10541_14_gram87 : Tree 12 := .split 0 0x0 3 4 (76313230692939) box10541_14_gram88 box10541_14_gram89
private theorem box10541_14_gram87_checked : box10541_14_gram87.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram86_left = true :=
  Tree.checkToFrom_split_eq box10541_14_gram87_run box10541_14_gram87_left_eq box10541_14_gram87_right_eq box10541_14_gram88_checked box10541_14_gram89_checked

private def box10541_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram86_right.bind (run row10541Orientation.signs 3 0x643060436340))).map Grid.toRows)
private def box10541_14_gram90_run0 : Option (Grid 12) := box10541_14_gram90_run0Rows.map Grid.ofRows
private theorem box10541_14_gram90_run0_eq : (box10541_14_gram86_right.bind (run row10541Orientation.signs 3 0x643060436340)) = box10541_14_gram90_run0 := by decide +kernel

private theorem box10541_14_gram90_run : box10541_14_gram86_right.bind (run row10541Orientation.signs 3 0x643060436340) = box10541_14_gram90_run0 :=
  box10541_14_gram90_run0_eq

def box10541_14_gram90 : Tree 12 := .close 3 0x643060436340
private theorem box10541_14_gram90_checked : box10541_14_gram90.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram86_right = true :=
  Tree.checkToFrom_close_eq box10541_14_gram90_run (by decide +kernel)

def box10541_14_gram86 : Tree 12 := .split 1 0x6043 4 6 (-91843735091048) box10541_14_gram87 box10541_14_gram90
private theorem box10541_14_gram86_checked : box10541_14_gram86.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram85_left = true :=
  Tree.checkToFrom_split_eq box10541_14_gram86_run box10541_14_gram86_left_eq box10541_14_gram86_right_eq box10541_14_gram87_checked box10541_14_gram90_checked

private def box10541_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram85_right.bind (run row10541Orientation.signs 15 0x438021304210321040314380427672607430613021303276807360737063))).map Grid.toRows)
private def box10541_14_gram91_run0 : Option (Grid 12) := box10541_14_gram91_run0Rows.map Grid.ofRows
private theorem box10541_14_gram91_run0_eq : (box10541_14_gram85_right.bind (run row10541Orientation.signs 15 0x438021304210321040314380427672607430613021303276807360737063)) = box10541_14_gram91_run0 := by decide +kernel

private theorem box10541_14_gram91_run : box10541_14_gram85_right.bind (run row10541Orientation.signs 15 0x438021304210321040314380427672607430613021303276807360737063) = box10541_14_gram91_run0 :=
  box10541_14_gram91_run0_eq

private def box10541_14_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram91_run0 0 0 4 6 (-73916127129659) false).map Grid.toRows)
private def box10541_14_gram91_left : Option (Grid 12) := box10541_14_gram91_leftRows.map Grid.ofRows
private theorem box10541_14_gram91_left_eq : splitChild? row10541Orientation.signs box10541_14_gram91_run0 0 0 4 6 (-73916127129659) false = box10541_14_gram91_left := by decide +kernel

private def box10541_14_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram91_run0 0 0 4 6 (-73916127129659) true).map Grid.toRows)
private def box10541_14_gram91_right : Option (Grid 12) := box10541_14_gram91_rightRows.map Grid.ofRows
private theorem box10541_14_gram91_right_eq : splitChild? row10541Orientation.signs box10541_14_gram91_run0 0 0 4 6 (-73916127129659) true = box10541_14_gram91_right := by decide +kernel

private theorem box10541_14_gram92_run : box10541_14_gram91_left.bind (run row10541Orientation.signs 0 0x0) = box10541_14_gram91_left :=
  run_from_zero row10541Orientation.signs 0 box10541_14_gram91_left

private def box10541_14_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram91_left 0 0 3 4 (76416473462450) false).map Grid.toRows)
private def box10541_14_gram92_left : Option (Grid 12) := box10541_14_gram92_leftRows.map Grid.ofRows
private theorem box10541_14_gram92_left_eq : splitChild? row10541Orientation.signs box10541_14_gram91_left 0 0 3 4 (76416473462450) false = box10541_14_gram92_left := by decide +kernel

private def box10541_14_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram91_left 0 0 3 4 (76416473462450) true).map Grid.toRows)
private def box10541_14_gram92_right : Option (Grid 12) := box10541_14_gram92_rightRows.map Grid.ofRows
private theorem box10541_14_gram92_right_eq : splitChild? row10541Orientation.signs box10541_14_gram91_left 0 0 3 4 (76416473462450) true = box10541_14_gram92_right := by decide +kernel

private def box10541_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram92_left.bind (run row10541Orientation.signs 32 0x6042426042306420421042969271726161808640213072a897648143804382314380324087307430213042768043824143803240743042104083864381438043))).map Grid.toRows)
private def box10541_14_gram93_run0 : Option (Grid 12) := box10541_14_gram93_run0Rows.map Grid.ofRows
private theorem box10541_14_gram93_run0_eq : (box10541_14_gram92_left.bind (run row10541Orientation.signs 32 0x6042426042306420421042969271726161808640213072a897648143804382314380324087307430213042768043824143803240743042104083864381438043)) = box10541_14_gram93_run0 := by decide +kernel

private theorem box10541_14_gram93_run : box10541_14_gram92_left.bind (run row10541Orientation.signs 32 0x6042426042306420421042969271726161808640213072a897648143804382314380324087307430213042768043824143803240743042104083864381438043) = box10541_14_gram93_run0 :=
  box10541_14_gram93_run0_eq

def box10541_14_gram93 : Tree 12 := .close 32 0x6042426042306420421042969271726161808640213072a897648143804382314380324087307430213042768043824143803240743042104083864381438043
private theorem box10541_14_gram93_checked : box10541_14_gram93.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram92_left = true :=
  Tree.checkToFrom_close_eq box10541_14_gram93_run (by decide +kernel)

private def box10541_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram92_right.bind (run row10541Orientation.signs 4 0x9764743042104031))).map Grid.toRows)
private def box10541_14_gram94_run0 : Option (Grid 12) := box10541_14_gram94_run0Rows.map Grid.ofRows
private theorem box10541_14_gram94_run0_eq : (box10541_14_gram92_right.bind (run row10541Orientation.signs 4 0x9764743042104031)) = box10541_14_gram94_run0 := by decide +kernel

private theorem box10541_14_gram94_run : box10541_14_gram92_right.bind (run row10541Orientation.signs 4 0x9764743042104031) = box10541_14_gram94_run0 :=
  box10541_14_gram94_run0_eq

private def box10541_14_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram94_run0 0 0 3 6 (186760539307031) false).map Grid.toRows)
private def box10541_14_gram94_left : Option (Grid 12) := box10541_14_gram94_leftRows.map Grid.ofRows
private theorem box10541_14_gram94_left_eq : splitChild? row10541Orientation.signs box10541_14_gram94_run0 0 0 3 6 (186760539307031) false = box10541_14_gram94_left := by decide +kernel

private def box10541_14_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram94_run0 0 0 3 6 (186760539307031) true).map Grid.toRows)
private def box10541_14_gram94_right : Option (Grid 12) := box10541_14_gram94_rightRows.map Grid.ofRows
private theorem box10541_14_gram94_right_eq : splitChild? row10541Orientation.signs box10541_14_gram94_run0 0 0 3 6 (186760539307031) true = box10541_14_gram94_right := by decide +kernel

private def box10541_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram94_left.bind (run row10541Orientation.signs 7 0x6420429692714270217072637063))).map Grid.toRows)
private def box10541_14_gram95_run0 : Option (Grid 12) := box10541_14_gram95_run0Rows.map Grid.ofRows
private theorem box10541_14_gram95_run0_eq : (box10541_14_gram94_left.bind (run row10541Orientation.signs 7 0x6420429692714270217072637063)) = box10541_14_gram95_run0 := by decide +kernel

private theorem box10541_14_gram95_run : box10541_14_gram94_left.bind (run row10541Orientation.signs 7 0x6420429692714270217072637063) = box10541_14_gram95_run0 :=
  box10541_14_gram95_run0_eq

def box10541_14_gram95 : Tree 12 := .close 7 0x6420429692714270217072637063
private theorem box10541_14_gram95_checked : box10541_14_gram95.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram94_left = true :=
  Tree.checkToFrom_close_eq box10541_14_gram95_run (by decide +kernel)

private def box10541_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram94_right.bind (run row10541Orientation.signs 17 0x709490749764706474a2906292717261972172607430423061302130327660737063))).map Grid.toRows)
private def box10541_14_gram96_run0 : Option (Grid 12) := box10541_14_gram96_run0Rows.map Grid.ofRows
private theorem box10541_14_gram96_run0_eq : (box10541_14_gram94_right.bind (run row10541Orientation.signs 17 0x709490749764706474a2906292717261972172607430423061302130327660737063)) = box10541_14_gram96_run0 := by decide +kernel

private theorem box10541_14_gram96_run : box10541_14_gram94_right.bind (run row10541Orientation.signs 17 0x709490749764706474a2906292717261972172607430423061302130327660737063) = box10541_14_gram96_run0 :=
  box10541_14_gram96_run0_eq

def box10541_14_gram96 : Tree 12 := .close 17 0x709490749764706474a2906292717261972172607430423061302130327660737063
private theorem box10541_14_gram96_checked : box10541_14_gram96.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram94_right = true :=
  Tree.checkToFrom_close_eq box10541_14_gram96_run (by decide +kernel)

def box10541_14_gram94 : Tree 12 := .split 4 0x9764743042104031 3 6 (186760539307031) box10541_14_gram95 box10541_14_gram96
private theorem box10541_14_gram94_checked : box10541_14_gram94.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram92_right = true :=
  Tree.checkToFrom_split_eq box10541_14_gram94_run box10541_14_gram94_left_eq box10541_14_gram94_right_eq box10541_14_gram95_checked box10541_14_gram96_checked

def box10541_14_gram92 : Tree 12 := .split 0 0x0 3 4 (76416473462450) box10541_14_gram93 box10541_14_gram94
private theorem box10541_14_gram92_checked : box10541_14_gram92.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram91_left = true :=
  Tree.checkToFrom_split_eq box10541_14_gram92_run box10541_14_gram92_left_eq box10541_14_gram92_right_eq box10541_14_gram93_checked box10541_14_gram94_checked

private def box10541_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram91_right.bind (run row10541Orientation.signs 21 0x406242314031438032402130642042103276807370634031634021303240427632766043726063406043))).map Grid.toRows)
private def box10541_14_gram97_run0 : Option (Grid 12) := box10541_14_gram97_run0Rows.map Grid.ofRows
private theorem box10541_14_gram97_run0_eq : (box10541_14_gram91_right.bind (run row10541Orientation.signs 21 0x406242314031438032402130642042103276807370634031634021303240427632766043726063406043)) = box10541_14_gram97_run0 := by decide +kernel

private theorem box10541_14_gram97_run : box10541_14_gram91_right.bind (run row10541Orientation.signs 21 0x406242314031438032402130642042103276807370634031634021303240427632766043726063406043) = box10541_14_gram97_run0 :=
  box10541_14_gram97_run0_eq

def box10541_14_gram97 : Tree 12 := .close 21 0x406242314031438032402130642042103276807370634031634021303240427632766043726063406043
private theorem box10541_14_gram97_checked : box10541_14_gram97.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram91_right = true :=
  Tree.checkToFrom_close_eq box10541_14_gram97_run (by decide +kernel)

def box10541_14_gram91 : Tree 12 := .split 15 0x438021304210321040314380427672607430613021303276807360737063 4 6 (-73916127129659) box10541_14_gram92 box10541_14_gram97
private theorem box10541_14_gram91_checked : box10541_14_gram91.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram85_right = true :=
  Tree.checkToFrom_split_eq box10541_14_gram91_run box10541_14_gram91_left_eq box10541_14_gram91_right_eq box10541_14_gram92_checked box10541_14_gram97_checked

def box10541_14_gram85 : Tree 12 := .split 7 0x4031438040314380403143804031 3 6 (164191656871557) box10541_14_gram86 box10541_14_gram91
private theorem box10541_14_gram85_checked : box10541_14_gram85.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram84_left = true :=
  Tree.checkToFrom_split_eq box10541_14_gram85_run box10541_14_gram85_left_eq box10541_14_gram85_right_eq box10541_14_gram86_checked box10541_14_gram91_checked

private def box10541_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram84_right.bind (run row10541Orientation.signs 32 0x64204296927142314031324021306420431097647264423142a0324074302130642072a8a0428231423142a032402130a0424231a2403240213042313240823021304231403132404310421060738143a043403143107083804340314310403143104031431042a34031))).map Grid.toRows)
private def box10541_14_gram98_run0 : Option (Grid 12) := box10541_14_gram98_run0Rows.map Grid.ofRows
private theorem box10541_14_gram98_run0_eq : (box10541_14_gram84_right.bind (run row10541Orientation.signs 32 0x64204296927142314031324021306420431097647264423142a0324074302130642072a8a0428231423142a032402130a0424231a2403240213042313240823021304231403132404310421060738143a043403143107083804340314310403143104031431042a34031)) = box10541_14_gram98_run0 := by decide +kernel

private def box10541_14_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram98_run0.bind (run row10541Orientation.signs 21 0x64204296927142314031324021306420431097647264423142a0324074302130642072a8a04282314231))).map Grid.toRows)
private def box10541_14_gram98_run32 : Option (Grid 12) := box10541_14_gram98_run32Rows.map Grid.ofRows
private theorem box10541_14_gram98_run32_eq : (box10541_14_gram98_run0.bind (run row10541Orientation.signs 21 0x64204296927142314031324021306420431097647264423142a0324074302130642072a8a04282314231)) = box10541_14_gram98_run32 := by decide +kernel

private theorem box10541_14_gram98_run : box10541_14_gram84_right.bind (run row10541Orientation.signs 53 0x64204296927142314031324021306420431097647264423142a0324074302130642072a8a0428231423142a032402130a0424231a2403240213042313240823021304231403132404310421060738143a043403143107083804340314310403143104031431042a34031) = box10541_14_gram98_run32 :=
  run_from_eq row10541Orientation.signs 32 21 0x64204296927142314031324021306420431097647264423142a0324074302130642072a8a0428231423142a032402130a0424231a2403240213042313240823021304231403132404310421060738143a043403143107083804340314310403143104031431042a34031 box10541_14_gram98_run0_eq (box10541_14_gram98_run32_eq)

def box10541_14_gram98 : Tree 12 := .close 53 0x64204296927142314031324021306420431097647264423142a0324074302130642072a8a0428231423142a032402130a0424231a2403240213042313240823021304231403132404310421060738143a043403143107083804340314310403143104031431042a34031
private theorem box10541_14_gram98_checked : box10541_14_gram98.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram84_right = true :=
  Tree.checkToFrom_close_eq box10541_14_gram98_run (by decide +kernel)

def box10541_14_gram84 : Tree 12 := .split 0 0x0 3 4 (100065277872206) box10541_14_gram85 box10541_14_gram98
private theorem box10541_14_gram84_checked : box10541_14_gram84.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram48_right = true :=
  Tree.checkToFrom_split_eq box10541_14_gram84_run box10541_14_gram84_left_eq box10541_14_gram84_right_eq box10541_14_gram85_checked box10541_14_gram98_checked

def box10541_14_gram48 : Tree 12 := .split 1 0x6073 4 6 (-119053892000608) box10541_14_gram49 box10541_14_gram84
theorem box10541_14_gram48_checked : box10541_14_gram48.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box10541_14_gram48_run box10541_14_gram48_left_eq box10541_14_gram48_right_eq box10541_14_gram49_checked box10541_14_gram84_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
