module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

/-! # Gram checks for row 12112 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_24_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram223_right.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_24_gram327_run0 : Option (Grid 12) := box12112_24_gram327_run0Rows.map Grid.ofRows
private theorem box12112_24_gram327_run0_eq : (box12112_24_gram223_right.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_24_gram327_run0 := by decide +kernel

private theorem box12112_24_gram327_run : box12112_24_gram223_right.bind (run row12112Orientation.signs 2 0x72832130) = box12112_24_gram327_run0 :=
  box12112_24_gram327_run0_eq

private def box12112_24_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram327_run0 0 0 3 6 (-4380063903354) false).map Grid.toRows)
private def box12112_24_gram327_left : Option (Grid 12) := box12112_24_gram327_leftRows.map Grid.ofRows
private theorem box12112_24_gram327_left_eq : splitChild? row12112Orientation.signs box12112_24_gram327_run0 0 0 3 6 (-4380063903354) false = box12112_24_gram327_left := by decide +kernel

private def box12112_24_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram327_run0 0 0 3 6 (-4380063903354) true).map Grid.toRows)
private def box12112_24_gram327_right : Option (Grid 12) := box12112_24_gram327_rightRows.map Grid.ofRows
private theorem box12112_24_gram327_right_eq : splitChild? row12112Orientation.signs box12112_24_gram327_run0 0 0 3 6 (-4380063903354) true = box12112_24_gram327_right := by decide +kernel

private def box12112_24_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram327_left.bind (run row12112Orientation.signs 11 0x93625132927151635120867372635063653261326032))).map Grid.toRows)
private def box12112_24_gram328_run0 : Option (Grid 12) := box12112_24_gram328_run0Rows.map Grid.ofRows
private theorem box12112_24_gram328_run0_eq : (box12112_24_gram327_left.bind (run row12112Orientation.signs 11 0x93625132927151635120867372635063653261326032)) = box12112_24_gram328_run0 := by decide +kernel

private theorem box12112_24_gram328_run : box12112_24_gram327_left.bind (run row12112Orientation.signs 11 0x93625132927151635120867372635063653261326032) = box12112_24_gram328_run0 :=
  box12112_24_gram328_run0_eq

private def box12112_24_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram328_run0 0 0 2 8 (-140224205541156) false).map Grid.toRows)
private def box12112_24_gram328_left : Option (Grid 12) := box12112_24_gram328_leftRows.map Grid.ofRows
private theorem box12112_24_gram328_left_eq : splitChild? row12112Orientation.signs box12112_24_gram328_run0 0 0 2 8 (-140224205541156) false = box12112_24_gram328_left := by decide +kernel

private def box12112_24_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram328_run0 0 0 2 8 (-140224205541156) true).map Grid.toRows)
private def box12112_24_gram328_right : Option (Grid 12) := box12112_24_gram328_rightRows.map Grid.ofRows
private theorem box12112_24_gram328_right_eq : splitChild? row12112Orientation.signs box12112_24_gram328_run0 0 0 2 8 (-140224205541156) true = box12112_24_gram328_right := by decide +kernel

private def box12112_24_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram328_left.bind (run row12112Orientation.signs 21 0x918393829362815281325132927121303298829692868692936292719286728391837183815286328132))).map Grid.toRows)
private def box12112_24_gram329_run0 : Option (Grid 12) := box12112_24_gram329_run0Rows.map Grid.ofRows
private theorem box12112_24_gram329_run0_eq : (box12112_24_gram328_left.bind (run row12112Orientation.signs 21 0x918393829362815281325132927121303298829692868692936292719286728391837183815286328132)) = box12112_24_gram329_run0 := by decide +kernel

private theorem box12112_24_gram329_run : box12112_24_gram328_left.bind (run row12112Orientation.signs 21 0x918393829362815281325132927121303298829692868692936292719286728391837183815286328132) = box12112_24_gram329_run0 :=
  box12112_24_gram329_run0_eq

def box12112_24_gram329 : Tree 12 := .close 21 0x918393829362815281325132927121303298829692868692936292719286728391837183815286328132
private theorem box12112_24_gram329_checked : box12112_24_gram329.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram328_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram329_run (by decide +kernel)

private theorem box12112_24_gram330_run : box12112_24_gram328_right.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram328_right :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram328_right

private def box12112_24_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram328_right 0 0 2 3 (64986229860836) false).map Grid.toRows)
private def box12112_24_gram330_left : Option (Grid 12) := box12112_24_gram330_leftRows.map Grid.ofRows
private theorem box12112_24_gram330_left_eq : splitChild? row12112Orientation.signs box12112_24_gram328_right 0 0 2 3 (64986229860836) false = box12112_24_gram330_left := by decide +kernel

private def box12112_24_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram328_right 0 0 2 3 (64986229860836) true).map Grid.toRows)
private def box12112_24_gram330_right : Option (Grid 12) := box12112_24_gram330_rightRows.map Grid.ofRows
private theorem box12112_24_gram330_right_eq : splitChild? row12112Orientation.signs box12112_24_gram328_right 0 0 2 3 (64986229860836) true = box12112_24_gram330_right := by decide +kernel

private def box12112_24_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram330_left.bind (run row12112Orientation.signs 2 0x51322130))).map Grid.toRows)
private def box12112_24_gram331_run0 : Option (Grid 12) := box12112_24_gram331_run0Rows.map Grid.ofRows
private theorem box12112_24_gram331_run0_eq : (box12112_24_gram330_left.bind (run row12112Orientation.signs 2 0x51322130)) = box12112_24_gram331_run0 := by decide +kernel

private theorem box12112_24_gram331_run : box12112_24_gram330_left.bind (run row12112Orientation.signs 2 0x51322130) = box12112_24_gram331_run0 :=
  box12112_24_gram331_run0_eq

private def box12112_24_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram331_run0 0 0 3 6 (-16201502563272) false).map Grid.toRows)
private def box12112_24_gram331_left : Option (Grid 12) := box12112_24_gram331_leftRows.map Grid.ofRows
private theorem box12112_24_gram331_left_eq : splitChild? row12112Orientation.signs box12112_24_gram331_run0 0 0 3 6 (-16201502563272) false = box12112_24_gram331_left := by decide +kernel

private def box12112_24_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram331_run0 0 0 3 6 (-16201502563272) true).map Grid.toRows)
private def box12112_24_gram331_right : Option (Grid 12) := box12112_24_gram331_rightRows.map Grid.ofRows
private theorem box12112_24_gram331_right_eq : splitChild? row12112Orientation.signs box12112_24_gram331_run0 0 0 3 6 (-16201502563272) true = box12112_24_gram331_right := by decide +kernel

private def box12112_24_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram331_left.bind (run row12112Orientation.signs 7 0x7683867372639362863261326032))).map Grid.toRows)
private def box12112_24_gram332_run0 : Option (Grid 12) := box12112_24_gram332_run0Rows.map Grid.ofRows
private theorem box12112_24_gram332_run0_eq : (box12112_24_gram331_left.bind (run row12112Orientation.signs 7 0x7683867372639362863261326032)) = box12112_24_gram332_run0 := by decide +kernel

private theorem box12112_24_gram332_run : box12112_24_gram331_left.bind (run row12112Orientation.signs 7 0x7683867372639362863261326032) = box12112_24_gram332_run0 :=
  box12112_24_gram332_run0_eq

private def box12112_24_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram332_run0 0 0 2 8 (-128860601135486) false).map Grid.toRows)
private def box12112_24_gram332_left : Option (Grid 12) := box12112_24_gram332_leftRows.map Grid.ofRows
private theorem box12112_24_gram332_left_eq : splitChild? row12112Orientation.signs box12112_24_gram332_run0 0 0 2 8 (-128860601135486) false = box12112_24_gram332_left := by decide +kernel

private def box12112_24_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram332_run0 0 0 2 8 (-128860601135486) true).map Grid.toRows)
private def box12112_24_gram332_right : Option (Grid 12) := box12112_24_gram332_rightRows.map Grid.ofRows
private theorem box12112_24_gram332_right_eq : splitChild? row12112Orientation.signs box12112_24_gram332_run0 0 0 2 8 (-128860601135486) true = box12112_24_gram332_right := by decide +kernel

private def box12112_24_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram332_left.bind (run row12112Orientation.signs 21 0x619881968193918386929362927192867285918386929362927175219286728391837183815286328132))).map Grid.toRows)
private def box12112_24_gram333_run0 : Option (Grid 12) := box12112_24_gram333_run0Rows.map Grid.ofRows
private theorem box12112_24_gram333_run0_eq : (box12112_24_gram332_left.bind (run row12112Orientation.signs 21 0x619881968193918386929362927192867285918386929362927175219286728391837183815286328132)) = box12112_24_gram333_run0 := by decide +kernel

private theorem box12112_24_gram333_run : box12112_24_gram332_left.bind (run row12112Orientation.signs 21 0x619881968193918386929362927192867285918386929362927175219286728391837183815286328132) = box12112_24_gram333_run0 :=
  box12112_24_gram333_run0_eq

def box12112_24_gram333 : Tree 12 := .close 21 0x619881968193918386929362927192867285918386929362927175219286728391837183815286328132
private theorem box12112_24_gram333_checked : box12112_24_gram333.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram332_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram333_run (by decide +kernel)

private def box12112_24_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram332_right.bind (run row12112Orientation.signs 32 0x42b3b463b263426343b2b372b4326481428143218490648043104210429692864081869064809065b26380636582b372956284919071869090659183b2639582b37293629271907192869183b2638063b372936290628632813292719286b2768673817376326532713270325032728353825082))).map Grid.toRows)
private def box12112_24_gram334_run0 : Option (Grid 12) := box12112_24_gram334_run0Rows.map Grid.ofRows
private theorem box12112_24_gram334_run0_eq : (box12112_24_gram332_right.bind (run row12112Orientation.signs 32 0x42b3b463b263426343b2b372b4326481428143218490648043104210429692864081869064809065b26380636582b372956284919071869090659183b2639582b37293629271907192869183b2638063b372936290628632813292719286b2768673817376326532713270325032728353825082)) = box12112_24_gram334_run0 := by decide +kernel

private def box12112_24_gram334_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram334_run0.bind (run row12112Orientation.signs 26 0x42b3b463b263426343b2b372b4326481428143218490648043104210429692864081869064809065b26380636582b37295628491))).map Grid.toRows)
private def box12112_24_gram334_run32 : Option (Grid 12) := box12112_24_gram334_run32Rows.map Grid.ofRows
private theorem box12112_24_gram334_run32_eq : (box12112_24_gram334_run0.bind (run row12112Orientation.signs 26 0x42b3b463b263426343b2b372b4326481428143218490648043104210429692864081869064809065b26380636582b37295628491)) = box12112_24_gram334_run32 := by decide +kernel

private theorem box12112_24_gram334_run : box12112_24_gram332_right.bind (run row12112Orientation.signs 58 0x42b3b463b263426343b2b372b4326481428143218490648043104210429692864081869064809065b26380636582b372956284919071869090659183b2639582b37293629271907192869183b2638063b372936290628632813292719286b2768673817376326532713270325032728353825082) = box12112_24_gram334_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0x42b3b463b263426343b2b372b4326481428143218490648043104210429692864081869064809065b26380636582b372956284919071869090659183b2639582b37293629271907192869183b2638063b372936290628632813292719286b2768673817376326532713270325032728353825082 box12112_24_gram334_run0_eq (box12112_24_gram334_run32_eq)

def box12112_24_gram334 : Tree 12 := .close 58 0x42b3b463b263426343b2b372b4326481428143218490648043104210429692864081869064809065b26380636582b372956284919071869090659183b2639582b37293629271907192869183b2638063b372936290628632813292719286b2768673817376326532713270325032728353825082
private theorem box12112_24_gram334_checked : box12112_24_gram334.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram332_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram334_run (by decide +kernel)

def box12112_24_gram332 : Tree 12 := .split 7 0x7683867372639362863261326032 2 8 (-128860601135486) box12112_24_gram333 box12112_24_gram334
private theorem box12112_24_gram332_checked : box12112_24_gram332.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram331_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram332_run box12112_24_gram332_left_eq box12112_24_gram332_right_eq box12112_24_gram333_checked box12112_24_gram334_checked

private def box12112_24_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram331_right.bind (run row12112Orientation.signs 3 0x906265326032))).map Grid.toRows)
private def box12112_24_gram335_run0 : Option (Grid 12) := box12112_24_gram335_run0Rows.map Grid.ofRows
private theorem box12112_24_gram335_run0_eq : (box12112_24_gram331_right.bind (run row12112Orientation.signs 3 0x906265326032)) = box12112_24_gram335_run0 := by decide +kernel

private theorem box12112_24_gram335_run : box12112_24_gram331_right.bind (run row12112Orientation.signs 3 0x906265326032) = box12112_24_gram335_run0 :=
  box12112_24_gram335_run0_eq

private def box12112_24_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram335_run0 0 0 2 8 (-128860601135486) false).map Grid.toRows)
private def box12112_24_gram335_left : Option (Grid 12) := box12112_24_gram335_leftRows.map Grid.ofRows
private theorem box12112_24_gram335_left_eq : splitChild? row12112Orientation.signs box12112_24_gram335_run0 0 0 2 8 (-128860601135486) false = box12112_24_gram335_left := by decide +kernel

private def box12112_24_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram335_run0 0 0 2 8 (-128860601135486) true).map Grid.toRows)
private def box12112_24_gram335_right : Option (Grid 12) := box12112_24_gram335_rightRows.map Grid.ofRows
private theorem box12112_24_gram335_right_eq : splitChild? row12112Orientation.signs box12112_24_gram335_run0 0 0 2 8 (-128860601135486) true = box12112_24_gram335_right := by decide +kernel

private def box12112_24_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram335_left.bind (run row12112Orientation.signs 9 0x713272857063752176837283918386328132))).map Grid.toRows)
private def box12112_24_gram336_run0 : Option (Grid 12) := box12112_24_gram336_run0Rows.map Grid.ofRows
private theorem box12112_24_gram336_run0_eq : (box12112_24_gram335_left.bind (run row12112Orientation.signs 9 0x713272857063752176837283918386328132)) = box12112_24_gram336_run0 := by decide +kernel

private theorem box12112_24_gram336_run : box12112_24_gram335_left.bind (run row12112Orientation.signs 9 0x713272857063752176837283918386328132) = box12112_24_gram336_run0 :=
  box12112_24_gram336_run0_eq

private def box12112_24_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram336_run0 0 0 2 3 (58586551798106) false).map Grid.toRows)
private def box12112_24_gram336_left : Option (Grid 12) := box12112_24_gram336_leftRows.map Grid.ofRows
private theorem box12112_24_gram336_left_eq : splitChild? row12112Orientation.signs box12112_24_gram336_run0 0 0 2 3 (58586551798106) false = box12112_24_gram336_left := by decide +kernel

private def box12112_24_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram336_run0 0 0 2 3 (58586551798106) true).map Grid.toRows)
private def box12112_24_gram336_right : Option (Grid 12) := box12112_24_gram336_rightRows.map Grid.ofRows
private theorem box12112_24_gram336_right_eq : splitChild? row12112Orientation.signs box12112_24_gram336_run0 0 0 2 3 (58586551798106) true = box12112_24_gram336_right := by decide +kernel

private def box12112_24_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram336_left.bind (run row12112Orientation.signs 28 0x8491846186906198819690869183816380639362906292719071869092869183706393629062865286326532813271326132603290712130))).map Grid.toRows)
private def box12112_24_gram337_run0 : Option (Grid 12) := box12112_24_gram337_run0Rows.map Grid.ofRows
private theorem box12112_24_gram337_run0_eq : (box12112_24_gram336_left.bind (run row12112Orientation.signs 28 0x8491846186906198819690869183816380639362906292719071869092869183706393629062865286326532813271326132603290712130)) = box12112_24_gram337_run0 := by decide +kernel

private theorem box12112_24_gram337_run : box12112_24_gram336_left.bind (run row12112Orientation.signs 28 0x8491846186906198819690869183816380639362906292719071869092869183706393629062865286326532813271326132603290712130) = box12112_24_gram337_run0 :=
  box12112_24_gram337_run0_eq

def box12112_24_gram337 : Tree 12 := .close 28 0x8491846186906198819690869183816380639362906292719071869092869183706393629062865286326532813271326132603290712130
private theorem box12112_24_gram337_checked : box12112_24_gram337.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram336_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram337_run (by decide +kernel)

private def box12112_24_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram336_right.bind (run row12112Orientation.signs 5 0x82969286863292712130))).map Grid.toRows)
private def box12112_24_gram338_run0 : Option (Grid 12) := box12112_24_gram338_run0Rows.map Grid.ofRows
private theorem box12112_24_gram338_run0_eq : (box12112_24_gram336_right.bind (run row12112Orientation.signs 5 0x82969286863292712130)) = box12112_24_gram338_run0 := by decide +kernel

private theorem box12112_24_gram338_run : box12112_24_gram336_right.bind (run row12112Orientation.signs 5 0x82969286863292712130) = box12112_24_gram338_run0 :=
  box12112_24_gram338_run0_eq

def box12112_24_gram338 : Tree 12 := .close 5 0x82969286863292712130
private theorem box12112_24_gram338_checked : box12112_24_gram338.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram336_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram338_run (by decide +kernel)

def box12112_24_gram336 : Tree 12 := .split 9 0x713272857063752176837283918386328132 2 3 (58586551798106) box12112_24_gram337 box12112_24_gram338
private theorem box12112_24_gram336_checked : box12112_24_gram336.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram335_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram336_run box12112_24_gram336_left_eq box12112_24_gram336_right_eq box12112_24_gram337_checked box12112_24_gram338_checked

private def box12112_24_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram335_right.bind (run row12112Orientation.signs 32 0x51bab1a5b563a152b132a2b1b321b1a5b563b372b263b372b172b263b372b263b372a1949183b263b372936292719286b276b1657683863265327132513272839183538286528132))).map Grid.toRows)
private def box12112_24_gram339_run0 : Option (Grid 12) := box12112_24_gram339_run0Rows.map Grid.ofRows
private theorem box12112_24_gram339_run0_eq : (box12112_24_gram335_right.bind (run row12112Orientation.signs 32 0x51bab1a5b563a152b132a2b1b321b1a5b563b372b263b372b172b263b372b263b372a1949183b263b372936292719286b276b1657683863265327132513272839183538286528132)) = box12112_24_gram339_run0 := by decide +kernel

private def box12112_24_gram339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram339_run0.bind (run row12112Orientation.signs 4 0x51bab1a5b563a152))).map Grid.toRows)
private def box12112_24_gram339_run32 : Option (Grid 12) := box12112_24_gram339_run32Rows.map Grid.ofRows
private theorem box12112_24_gram339_run32_eq : (box12112_24_gram339_run0.bind (run row12112Orientation.signs 4 0x51bab1a5b563a152)) = box12112_24_gram339_run32 := by decide +kernel

private theorem box12112_24_gram339_run : box12112_24_gram335_right.bind (run row12112Orientation.signs 36 0x51bab1a5b563a152b132a2b1b321b1a5b563b372b263b372b172b263b372b263b372a1949183b263b372936292719286b276b1657683863265327132513272839183538286528132) = box12112_24_gram339_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x51bab1a5b563a152b132a2b1b321b1a5b563b372b263b372b172b263b372b263b372a1949183b263b372936292719286b276b1657683863265327132513272839183538286528132 box12112_24_gram339_run0_eq (box12112_24_gram339_run32_eq)

def box12112_24_gram339 : Tree 12 := .close 36 0x51bab1a5b563a152b132a2b1b321b1a5b563b372b263b372b172b263b372b263b372a1949183b263b372936292719286b276b1657683863265327132513272839183538286528132
private theorem box12112_24_gram339_checked : box12112_24_gram339.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram335_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram339_run (by decide +kernel)

def box12112_24_gram335 : Tree 12 := .split 3 0x906265326032 2 8 (-128860601135486) box12112_24_gram336 box12112_24_gram339
private theorem box12112_24_gram335_checked : box12112_24_gram335.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram331_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram335_run box12112_24_gram335_left_eq box12112_24_gram335_right_eq box12112_24_gram336_checked box12112_24_gram339_checked

def box12112_24_gram331 : Tree 12 := .split 2 0x51322130 3 6 (-16201502563272) box12112_24_gram332 box12112_24_gram335
private theorem box12112_24_gram331_checked : box12112_24_gram331.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram330_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram331_run box12112_24_gram331_left_eq box12112_24_gram331_right_eq box12112_24_gram332_checked box12112_24_gram335_checked

private def box12112_24_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram330_right.bind (run row12112Orientation.signs 9 0x927175217283918386328132513250322130))).map Grid.toRows)
private def box12112_24_gram340_run0 : Option (Grid 12) := box12112_24_gram340_run0Rows.map Grid.ofRows
private theorem box12112_24_gram340_run0_eq : (box12112_24_gram330_right.bind (run row12112Orientation.signs 9 0x927175217283918386328132513250322130)) = box12112_24_gram340_run0 := by decide +kernel

private theorem box12112_24_gram340_run : box12112_24_gram330_right.bind (run row12112Orientation.signs 9 0x927175217283918386328132513250322130) = box12112_24_gram340_run0 :=
  box12112_24_gram340_run0_eq

private def box12112_24_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram340_run0 0 0 3 6 (-16201502563272) false).map Grid.toRows)
private def box12112_24_gram340_left : Option (Grid 12) := box12112_24_gram340_leftRows.map Grid.ofRows
private theorem box12112_24_gram340_left_eq : splitChild? row12112Orientation.signs box12112_24_gram340_run0 0 0 3 6 (-16201502563272) false = box12112_24_gram340_left := by decide +kernel

private def box12112_24_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram340_run0 0 0 3 6 (-16201502563272) true).map Grid.toRows)
private def box12112_24_gram340_right : Option (Grid 12) := box12112_24_gram340_rightRows.map Grid.ofRows
private theorem box12112_24_gram340_right_eq : splitChild? row12112Orientation.signs box12112_24_gram340_run0 0 0 3 6 (-16201502563272) true = box12112_24_gram340_right := by decide +kernel

private def box12112_24_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram340_left.bind (run row12112Orientation.signs 6 0x986286328296928686738632))).map Grid.toRows)
private def box12112_24_gram341_run0 : Option (Grid 12) := box12112_24_gram341_run0Rows.map Grid.ofRows
private theorem box12112_24_gram341_run0_eq : (box12112_24_gram340_left.bind (run row12112Orientation.signs 6 0x986286328296928686738632)) = box12112_24_gram341_run0 := by decide +kernel

private theorem box12112_24_gram341_run : box12112_24_gram340_left.bind (run row12112Orientation.signs 6 0x986286328296928686738632) = box12112_24_gram341_run0 :=
  box12112_24_gram341_run0_eq

def box12112_24_gram341 : Tree 12 := .close 6 0x986286328296928686738632
private theorem box12112_24_gram341_checked : box12112_24_gram341.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram340_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram341_run (by decide +kernel)

private def box12112_24_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram340_right.bind (run row12112Orientation.signs 7 0x7063936292867683867365326032))).map Grid.toRows)
private def box12112_24_gram342_run0 : Option (Grid 12) := box12112_24_gram342_run0Rows.map Grid.ofRows
private theorem box12112_24_gram342_run0_eq : (box12112_24_gram340_right.bind (run row12112Orientation.signs 7 0x7063936292867683867365326032)) = box12112_24_gram342_run0 := by decide +kernel

private theorem box12112_24_gram342_run : box12112_24_gram340_right.bind (run row12112Orientation.signs 7 0x7063936292867683867365326032) = box12112_24_gram342_run0 :=
  box12112_24_gram342_run0_eq

private def box12112_24_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram342_run0 0 0 2 8 (-128860601135486) false).map Grid.toRows)
private def box12112_24_gram342_left : Option (Grid 12) := box12112_24_gram342_leftRows.map Grid.ofRows
private theorem box12112_24_gram342_left_eq : splitChild? row12112Orientation.signs box12112_24_gram342_run0 0 0 2 8 (-128860601135486) false = box12112_24_gram342_left := by decide +kernel

private def box12112_24_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram342_run0 0 0 2 8 (-128860601135486) true).map Grid.toRows)
private def box12112_24_gram342_right : Option (Grid 12) := box12112_24_gram342_rightRows.map Grid.ofRows
private theorem box12112_24_gram342_right_eq : splitChild? row12112Orientation.signs box12112_24_gram342_run0 0 0 2 8 (-128860601135486) true = box12112_24_gram342_right := by decide +kernel

private def box12112_24_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram342_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_24_gram343_run0 : Option (Grid 12) := box12112_24_gram343_run0Rows.map Grid.ofRows
private theorem box12112_24_gram343_run0_eq : (box12112_24_gram342_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_24_gram343_run0 := by decide +kernel

private theorem box12112_24_gram343_run : box12112_24_gram342_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_24_gram343_run0 :=
  box12112_24_gram343_run0_eq

def box12112_24_gram343 : Tree 12 := .close 2 0x82968632
private theorem box12112_24_gram343_checked : box12112_24_gram343.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram342_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram343_run (by decide +kernel)

private def box12112_24_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram342_right.bind (run row12112Orientation.signs 30 0x863286906098829680969286908680638632927190718690829692869065918386929582938293629271907190319286728591837183508281528132))).map Grid.toRows)
private def box12112_24_gram344_run0 : Option (Grid 12) := box12112_24_gram344_run0Rows.map Grid.ofRows
private theorem box12112_24_gram344_run0_eq : (box12112_24_gram342_right.bind (run row12112Orientation.signs 30 0x863286906098829680969286908680638632927190718690829692869065918386929582938293629271907190319286728591837183508281528132)) = box12112_24_gram344_run0 := by decide +kernel

private theorem box12112_24_gram344_run : box12112_24_gram342_right.bind (run row12112Orientation.signs 30 0x863286906098829680969286908680638632927190718690829692869065918386929582938293629271907190319286728591837183508281528132) = box12112_24_gram344_run0 :=
  box12112_24_gram344_run0_eq

def box12112_24_gram344 : Tree 12 := .close 30 0x863286906098829680969286908680638632927190718690829692869065918386929582938293629271907190319286728591837183508281528132
private theorem box12112_24_gram344_checked : box12112_24_gram344.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram342_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram344_run (by decide +kernel)

def box12112_24_gram342 : Tree 12 := .split 7 0x7063936292867683867365326032 2 8 (-128860601135486) box12112_24_gram343 box12112_24_gram344
private theorem box12112_24_gram342_checked : box12112_24_gram342.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram340_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram342_run box12112_24_gram342_left_eq box12112_24_gram342_right_eq box12112_24_gram343_checked box12112_24_gram344_checked

def box12112_24_gram340 : Tree 12 := .split 9 0x927175217283918386328132513250322130 3 6 (-16201502563272) box12112_24_gram341 box12112_24_gram342
private theorem box12112_24_gram340_checked : box12112_24_gram340.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram330_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram340_run box12112_24_gram340_left_eq box12112_24_gram340_right_eq box12112_24_gram341_checked box12112_24_gram342_checked

def box12112_24_gram330 : Tree 12 := .split 0 0x0 2 3 (64986229860836) box12112_24_gram331 box12112_24_gram340
private theorem box12112_24_gram330_checked : box12112_24_gram330.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram328_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram330_run box12112_24_gram330_left_eq box12112_24_gram330_right_eq box12112_24_gram331_checked box12112_24_gram340_checked

def box12112_24_gram328 : Tree 12 := .split 11 0x93625132927151635120867372635063653261326032 2 8 (-140224205541156) box12112_24_gram329 box12112_24_gram330
private theorem box12112_24_gram328_checked : box12112_24_gram328.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram327_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram328_run box12112_24_gram328_left_eq box12112_24_gram328_right_eq box12112_24_gram329_checked box12112_24_gram330_checked

private def box12112_24_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram327_right.bind (run row12112Orientation.signs 5 0x50635162653261326032))).map Grid.toRows)
private def box12112_24_gram345_run0 : Option (Grid 12) := box12112_24_gram345_run0Rows.map Grid.ofRows
private theorem box12112_24_gram345_run0_eq : (box12112_24_gram327_right.bind (run row12112Orientation.signs 5 0x50635162653261326032)) = box12112_24_gram345_run0 := by decide +kernel

private theorem box12112_24_gram345_run : box12112_24_gram327_right.bind (run row12112Orientation.signs 5 0x50635162653261326032) = box12112_24_gram345_run0 :=
  box12112_24_gram345_run0_eq

private def box12112_24_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram345_run0 0 0 2 8 (-140224205541156) false).map Grid.toRows)
private def box12112_24_gram345_left : Option (Grid 12) := box12112_24_gram345_leftRows.map Grid.ofRows
private theorem box12112_24_gram345_left_eq : splitChild? row12112Orientation.signs box12112_24_gram345_run0 0 0 2 8 (-140224205541156) false = box12112_24_gram345_left := by decide +kernel

private def box12112_24_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram345_run0 0 0 2 8 (-140224205541156) true).map Grid.toRows)
private def box12112_24_gram345_right : Option (Grid 12) := box12112_24_gram345_rightRows.map Grid.ofRows
private theorem box12112_24_gram345_right_eq : splitChild? row12112Orientation.signs box12112_24_gram345_run0 0 0 2 8 (-140224205541156) true = box12112_24_gram345_right := by decide +kernel

private def box12112_24_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram345_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_24_gram346_run0 : Option (Grid 12) := box12112_24_gram346_run0Rows.map Grid.ofRows
private theorem box12112_24_gram346_run0_eq : (box12112_24_gram345_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_24_gram346_run0 := by decide +kernel

private theorem box12112_24_gram346_run : box12112_24_gram345_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_24_gram346_run0 :=
  box12112_24_gram346_run0_eq

private def box12112_24_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram346_run0 0 0 2 3 (64986229860836) false).map Grid.toRows)
private def box12112_24_gram346_left : Option (Grid 12) := box12112_24_gram346_leftRows.map Grid.ofRows
private theorem box12112_24_gram346_left_eq : splitChild? row12112Orientation.signs box12112_24_gram346_run0 0 0 2 3 (64986229860836) false = box12112_24_gram346_left := by decide +kernel

private def box12112_24_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram346_run0 0 0 2 3 (64986229860836) true).map Grid.toRows)
private def box12112_24_gram346_right : Option (Grid 12) := box12112_24_gram346_rightRows.map Grid.ofRows
private theorem box12112_24_gram346_right_eq : splitChild? row12112Orientation.signs box12112_24_gram346_run0 0 0 2 3 (64986229860836) true = box12112_24_gram346_right := by decide +kernel

private def box12112_24_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram346_left.bind (run row12112Orientation.signs 20 0x90717032927172854031752143919031728391837183936281528052863281325132503292712130))).map Grid.toRows)
private def box12112_24_gram347_run0 : Option (Grid 12) := box12112_24_gram347_run0Rows.map Grid.ofRows
private theorem box12112_24_gram347_run0_eq : (box12112_24_gram346_left.bind (run row12112Orientation.signs 20 0x90717032927172854031752143919031728391837183936281528052863281325132503292712130)) = box12112_24_gram347_run0 := by decide +kernel

private theorem box12112_24_gram347_run : box12112_24_gram346_left.bind (run row12112Orientation.signs 20 0x90717032927172854031752143919031728391837183936281528052863281325132503292712130) = box12112_24_gram347_run0 :=
  box12112_24_gram347_run0_eq

private def box12112_24_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram347_run0 0 0 3 6 (7441374756564) false).map Grid.toRows)
private def box12112_24_gram347_left : Option (Grid 12) := box12112_24_gram347_leftRows.map Grid.ofRows
private theorem box12112_24_gram347_left_eq : splitChild? row12112Orientation.signs box12112_24_gram347_run0 0 0 3 6 (7441374756564) false = box12112_24_gram347_left := by decide +kernel

private def box12112_24_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram347_run0 0 0 3 6 (7441374756564) true).map Grid.toRows)
private def box12112_24_gram347_right : Option (Grid 12) := box12112_24_gram347_rightRows.map Grid.ofRows
private theorem box12112_24_gram347_right_eq : splitChild? row12112Orientation.signs box12112_24_gram347_run0 0 0 3 6 (7441374756564) true = box12112_24_gram347_right := by decide +kernel

private def box12112_24_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram347_left.bind (run row12112Orientation.signs 5 0x80328296928686738632))).map Grid.toRows)
private def box12112_24_gram348_run0 : Option (Grid 12) := box12112_24_gram348_run0Rows.map Grid.ofRows
private theorem box12112_24_gram348_run0_eq : (box12112_24_gram347_left.bind (run row12112Orientation.signs 5 0x80328296928686738632)) = box12112_24_gram348_run0 := by decide +kernel

private theorem box12112_24_gram348_run : box12112_24_gram347_left.bind (run row12112Orientation.signs 5 0x80328296928686738632) = box12112_24_gram348_run0 :=
  box12112_24_gram348_run0_eq

def box12112_24_gram348 : Tree 12 := .close 5 0x80328296928686738632
private theorem box12112_24_gram348_checked : box12112_24_gram348.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram347_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram348_run (by decide +kernel)

private def box12112_24_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram347_right.bind (run row12112Orientation.signs 18 0x864186908490619881969086918381639362849186909286918386739362763261326032))).map Grid.toRows)
private def box12112_24_gram349_run0 : Option (Grid 12) := box12112_24_gram349_run0Rows.map Grid.ofRows
private theorem box12112_24_gram349_run0_eq : (box12112_24_gram347_right.bind (run row12112Orientation.signs 18 0x864186908490619881969086918381639362849186909286918386739362763261326032)) = box12112_24_gram349_run0 := by decide +kernel

private theorem box12112_24_gram349_run : box12112_24_gram347_right.bind (run row12112Orientation.signs 18 0x864186908490619881969086918381639362849186909286918386739362763261326032) = box12112_24_gram349_run0 :=
  box12112_24_gram349_run0_eq

def box12112_24_gram349 : Tree 12 := .close 18 0x864186908490619881969086918381639362849186909286918386739362763261326032
private theorem box12112_24_gram349_checked : box12112_24_gram349.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram347_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram349_run (by decide +kernel)

def box12112_24_gram347 : Tree 12 := .split 20 0x90717032927172854031752143919031728391837183936281528052863281325132503292712130 3 6 (7441374756564) box12112_24_gram348 box12112_24_gram349
private theorem box12112_24_gram347_checked : box12112_24_gram347.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram346_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram347_run box12112_24_gram347_left_eq box12112_24_gram347_right_eq box12112_24_gram348_checked box12112_24_gram349_checked

private def box12112_24_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram346_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_24_gram350_run0 : Option (Grid 12) := box12112_24_gram350_run0Rows.map Grid.ofRows
private theorem box12112_24_gram350_run0_eq : (box12112_24_gram346_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_24_gram350_run0 := by decide +kernel

private theorem box12112_24_gram350_run : box12112_24_gram346_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_24_gram350_run0 :=
  box12112_24_gram350_run0_eq

def box12112_24_gram350 : Tree 12 := .close 1 0x8032
private theorem box12112_24_gram350_checked : box12112_24_gram350.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram346_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram350_run (by decide +kernel)

def box12112_24_gram346 : Tree 12 := .split 1 0x7283 2 3 (64986229860836) box12112_24_gram347 box12112_24_gram350
private theorem box12112_24_gram346_checked : box12112_24_gram346.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram345_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram346_run box12112_24_gram346_left_eq box12112_24_gram346_right_eq box12112_24_gram347_checked box12112_24_gram350_checked

private theorem box12112_24_gram351_run : box12112_24_gram345_right.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram345_right :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram345_right

private def box12112_24_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram345_right 0 0 2 3 (64986229860836) false).map Grid.toRows)
private def box12112_24_gram351_left : Option (Grid 12) := box12112_24_gram351_leftRows.map Grid.ofRows
private theorem box12112_24_gram351_left_eq : splitChild? row12112Orientation.signs box12112_24_gram345_right 0 0 2 3 (64986229860836) false = box12112_24_gram351_left := by decide +kernel

private def box12112_24_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram345_right 0 0 2 3 (64986229860836) true).map Grid.toRows)
private def box12112_24_gram351_right : Option (Grid 12) := box12112_24_gram351_rightRows.map Grid.ofRows
private theorem box12112_24_gram351_right_eq : splitChild? row12112Orientation.signs box12112_24_gram345_right 0 0 2 3 (64986229860836) true = box12112_24_gram351_right := by decide +kernel

private def box12112_24_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram351_left.bind (run row12112Orientation.signs 9 0x72859271752172857521b162728351322130))).map Grid.toRows)
private def box12112_24_gram352_run0 : Option (Grid 12) := box12112_24_gram352_run0Rows.map Grid.ofRows
private theorem box12112_24_gram352_run0_eq : (box12112_24_gram351_left.bind (run row12112Orientation.signs 9 0x72859271752172857521b162728351322130)) = box12112_24_gram352_run0 := by decide +kernel

private theorem box12112_24_gram352_run : box12112_24_gram351_left.bind (run row12112Orientation.signs 9 0x72859271752172857521b162728351322130) = box12112_24_gram352_run0 :=
  box12112_24_gram352_run0_eq

private def box12112_24_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram352_run0 0 0 3 6 (7441374756564) false).map Grid.toRows)
private def box12112_24_gram352_left : Option (Grid 12) := box12112_24_gram352_leftRows.map Grid.ofRows
private theorem box12112_24_gram352_left_eq : splitChild? row12112Orientation.signs box12112_24_gram352_run0 0 0 3 6 (7441374756564) false = box12112_24_gram352_left := by decide +kernel

private def box12112_24_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram352_run0 0 0 3 6 (7441374756564) true).map Grid.toRows)
private def box12112_24_gram352_right : Option (Grid 12) := box12112_24_gram352_rightRows.map Grid.ofRows
private theorem box12112_24_gram352_right_eq : splitChild? row12112Orientation.signs box12112_24_gram352_run0 0 0 3 6 (7441374756564) true = box12112_24_gram352_right := by decide +kernel

private def box12112_24_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram352_left.bind (run row12112Orientation.signs 3 0x936290626032))).map Grid.toRows)
private def box12112_24_gram353_run0 : Option (Grid 12) := box12112_24_gram353_run0Rows.map Grid.ofRows
private theorem box12112_24_gram353_run0_eq : (box12112_24_gram352_left.bind (run row12112Orientation.signs 3 0x936290626032)) = box12112_24_gram353_run0 := by decide +kernel

private theorem box12112_24_gram353_run : box12112_24_gram352_left.bind (run row12112Orientation.signs 3 0x936290626032) = box12112_24_gram353_run0 :=
  box12112_24_gram353_run0_eq

private def box12112_24_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram353_run0 0 0 2 8 (-128860601135486) false).map Grid.toRows)
private def box12112_24_gram353_left : Option (Grid 12) := box12112_24_gram353_leftRows.map Grid.ofRows
private theorem box12112_24_gram353_left_eq : splitChild? row12112Orientation.signs box12112_24_gram353_run0 0 0 2 8 (-128860601135486) false = box12112_24_gram353_left := by decide +kernel

private def box12112_24_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram353_run0 0 0 2 8 (-128860601135486) true).map Grid.toRows)
private def box12112_24_gram353_right : Option (Grid 12) := box12112_24_gram353_rightRows.map Grid.ofRows
private theorem box12112_24_gram353_right_eq : splitChild? row12112Orientation.signs box12112_24_gram353_run0 0 0 2 8 (-128860601135486) true = box12112_24_gram353_right := by decide +kernel

private def box12112_24_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram353_left.bind (run row12112Orientation.signs 11 0x71327285706375217683728391837183815286328132))).map Grid.toRows)
private def box12112_24_gram354_run0 : Option (Grid 12) := box12112_24_gram354_run0Rows.map Grid.ofRows
private theorem box12112_24_gram354_run0_eq : (box12112_24_gram353_left.bind (run row12112Orientation.signs 11 0x71327285706375217683728391837183815286328132)) = box12112_24_gram354_run0 := by decide +kernel

private theorem box12112_24_gram354_run : box12112_24_gram353_left.bind (run row12112Orientation.signs 11 0x71327285706375217683728391837183815286328132) = box12112_24_gram354_run0 :=
  box12112_24_gram354_run0_eq

private def box12112_24_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram354_run0 0 0 2 3 (58586551798106) false).map Grid.toRows)
private def box12112_24_gram354_left : Option (Grid 12) := box12112_24_gram354_leftRows.map Grid.ofRows
private theorem box12112_24_gram354_left_eq : splitChild? row12112Orientation.signs box12112_24_gram354_run0 0 0 2 3 (58586551798106) false = box12112_24_gram354_left := by decide +kernel

private def box12112_24_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram354_run0 0 0 2 3 (58586551798106) true).map Grid.toRows)
private def box12112_24_gram354_right : Option (Grid 12) := box12112_24_gram354_rightRows.map Grid.ofRows
private theorem box12112_24_gram354_right_eq : splitChild? row12112Orientation.signs box12112_24_gram354_run0 0 0 2 3 (58586551798106) true = box12112_24_gram354_right := by decide +kernel

private def box12112_24_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram354_left.bind (run row12112Orientation.signs 32 0x6194648186906480819690869183936290628491907140318690928691838163936290628632713270324391927190718690928672839183706393629062865280528632653281327132613260325032927190712130))).map Grid.toRows)
private def box12112_24_gram355_run0 : Option (Grid 12) := box12112_24_gram355_run0Rows.map Grid.ofRows
private theorem box12112_24_gram355_run0_eq : (box12112_24_gram354_left.bind (run row12112Orientation.signs 32 0x6194648186906480819690869183936290628491907140318690928691838163936290628632713270324391927190718690928672839183706393629062865280528632653281327132613260325032927190712130)) = box12112_24_gram355_run0 := by decide +kernel

private def box12112_24_gram355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram355_run0.bind (run row12112Orientation.signs 11 0x61946481869064808196908691839362906284919071))).map Grid.toRows)
private def box12112_24_gram355_run32 : Option (Grid 12) := box12112_24_gram355_run32Rows.map Grid.ofRows
private theorem box12112_24_gram355_run32_eq : (box12112_24_gram355_run0.bind (run row12112Orientation.signs 11 0x61946481869064808196908691839362906284919071)) = box12112_24_gram355_run32 := by decide +kernel

private theorem box12112_24_gram355_run : box12112_24_gram354_left.bind (run row12112Orientation.signs 43 0x6194648186906480819690869183936290628491907140318690928691838163936290628632713270324391927190718690928672839183706393629062865280528632653281327132613260325032927190712130) = box12112_24_gram355_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x6194648186906480819690869183936290628491907140318690928691838163936290628632713270324391927190718690928672839183706393629062865280528632653281327132613260325032927190712130 box12112_24_gram355_run0_eq (box12112_24_gram355_run32_eq)

def box12112_24_gram355 : Tree 12 := .close 43 0x6194648186906480819690869183936290628491907140318690928691838163936290628632713270324391927190718690928672839183706393629062865280528632653281327132613260325032927190712130
private theorem box12112_24_gram355_checked : box12112_24_gram355.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram354_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram355_run (by decide +kernel)

private def box12112_24_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram354_right.bind (run row12112Orientation.signs 16 0x6198819691838163869090628652805286326532813261326032503290712130))).map Grid.toRows)
private def box12112_24_gram356_run0 : Option (Grid 12) := box12112_24_gram356_run0Rows.map Grid.ofRows
private theorem box12112_24_gram356_run0_eq : (box12112_24_gram354_right.bind (run row12112Orientation.signs 16 0x6198819691838163869090628652805286326532813261326032503290712130)) = box12112_24_gram356_run0 := by decide +kernel

private theorem box12112_24_gram356_run : box12112_24_gram354_right.bind (run row12112Orientation.signs 16 0x6198819691838163869090628652805286326532813261326032503290712130) = box12112_24_gram356_run0 :=
  box12112_24_gram356_run0_eq

def box12112_24_gram356 : Tree 12 := .close 16 0x6198819691838163869090628652805286326532813261326032503290712130
private theorem box12112_24_gram356_checked : box12112_24_gram356.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram354_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram356_run (by decide +kernel)

def box12112_24_gram354 : Tree 12 := .split 11 0x71327285706375217683728391837183815286328132 2 3 (58586551798106) box12112_24_gram355 box12112_24_gram356
private theorem box12112_24_gram354_checked : box12112_24_gram354.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram353_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram354_run box12112_24_gram354_left_eq box12112_24_gram354_right_eq box12112_24_gram355_checked box12112_24_gram356_checked

private def box12112_24_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram353_right.bind (run row12112Orientation.signs 8 0xb372b263b372b263b372b26372835382))).map Grid.toRows)
private def box12112_24_gram357_run0 : Option (Grid 12) := box12112_24_gram357_run0Rows.map Grid.ofRows
private theorem box12112_24_gram357_run0_eq : (box12112_24_gram353_right.bind (run row12112Orientation.signs 8 0xb372b263b372b263b372b26372835382)) = box12112_24_gram357_run0 := by decide +kernel

private theorem box12112_24_gram357_run : box12112_24_gram353_right.bind (run row12112Orientation.signs 8 0xb372b263b372b263b372b26372835382) = box12112_24_gram357_run0 :=
  box12112_24_gram357_run0_eq

private def box12112_24_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram357_run0 0 0 2 3 (58586551798106) false).map Grid.toRows)
private def box12112_24_gram357_left : Option (Grid 12) := box12112_24_gram357_leftRows.map Grid.ofRows
private theorem box12112_24_gram357_left_eq : splitChild? row12112Orientation.signs box12112_24_gram357_run0 0 0 2 3 (58586551798106) false = box12112_24_gram357_left := by decide +kernel

private def box12112_24_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram357_run0 0 0 2 3 (58586551798106) true).map Grid.toRows)
private def box12112_24_gram357_right : Option (Grid 12) := box12112_24_gram357_rightRows.map Grid.ofRows
private theorem box12112_24_gram357_right_eq : splitChild? row12112Orientation.signs box12112_24_gram357_run0 0 0 2 3 (58586551798106) true = box12112_24_gram357_right := by decide +kernel

private def box12112_24_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram357_left.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563538293626532b132813251322130))).map Grid.toRows)
private def box12112_24_gram358_run0 : Option (Grid 12) := box12112_24_gram358_run0Rows.map Grid.ofRows
private theorem box12112_24_gram358_run0_eq : (box12112_24_gram357_left.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563538293626532b132813251322130)) = box12112_24_gram358_run0 := by decide +kernel

private theorem box12112_24_gram358_run : box12112_24_gram357_left.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563538293626532b132813251322130) = box12112_24_gram358_run0 :=
  box12112_24_gram358_run0_eq

def box12112_24_gram358 : Tree 12 := .close 11 0xb1a5a1949183b563538293626532b132813251322130
private theorem box12112_24_gram358_checked : box12112_24_gram358.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram357_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram358_run (by decide +kernel)

private def box12112_24_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram357_right.bind (run row12112Orientation.signs 9 0xb1a5a1949183b5636532b132813251322130))).map Grid.toRows)
private def box12112_24_gram359_run0 : Option (Grid 12) := box12112_24_gram359_run0Rows.map Grid.ofRows
private theorem box12112_24_gram359_run0_eq : (box12112_24_gram357_right.bind (run row12112Orientation.signs 9 0xb1a5a1949183b5636532b132813251322130)) = box12112_24_gram359_run0 := by decide +kernel

private theorem box12112_24_gram359_run : box12112_24_gram357_right.bind (run row12112Orientation.signs 9 0xb1a5a1949183b5636532b132813251322130) = box12112_24_gram359_run0 :=
  box12112_24_gram359_run0_eq

def box12112_24_gram359 : Tree 12 := .close 9 0xb1a5a1949183b5636532b132813251322130
private theorem box12112_24_gram359_checked : box12112_24_gram359.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram357_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram359_run (by decide +kernel)

def box12112_24_gram357 : Tree 12 := .split 8 0xb372b263b372b263b372b26372835382 2 3 (58586551798106) box12112_24_gram358 box12112_24_gram359
private theorem box12112_24_gram357_checked : box12112_24_gram357.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram353_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram357_run box12112_24_gram357_left_eq box12112_24_gram357_right_eq box12112_24_gram358_checked box12112_24_gram359_checked

def box12112_24_gram353 : Tree 12 := .split 3 0x936290626032 2 8 (-128860601135486) box12112_24_gram354 box12112_24_gram357
private theorem box12112_24_gram353_checked : box12112_24_gram353.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram352_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram353_run box12112_24_gram353_left_eq box12112_24_gram353_right_eq box12112_24_gram354_checked box12112_24_gram357_checked

private theorem box12112_24_gram360_run : box12112_24_gram352_right.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram352_right :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram352_right

private def box12112_24_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram352_right 0 0 2 8 (-128860601135486) false).map Grid.toRows)
private def box12112_24_gram360_left : Option (Grid 12) := box12112_24_gram360_leftRows.map Grid.ofRows
private theorem box12112_24_gram360_left_eq : splitChild? row12112Orientation.signs box12112_24_gram352_right 0 0 2 8 (-128860601135486) false = box12112_24_gram360_left := by decide +kernel

private def box12112_24_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram352_right 0 0 2 8 (-128860601135486) true).map Grid.toRows)
private def box12112_24_gram360_right : Option (Grid 12) := box12112_24_gram360_rightRows.map Grid.ofRows
private theorem box12112_24_gram360_right_eq : splitChild? row12112Orientation.signs box12112_24_gram352_right 0 0 2 8 (-128860601135486) true = box12112_24_gram360_right := by decide +kernel

private def box12112_24_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram360_left.bind (run row12112Orientation.signs 32 0x7285b263b372752172859183b263b3727132b263b372936275217285b263b372713275217285b263b372b263b372713275217285b263b372713275217285b26371327521728575217283718381528132))).map Grid.toRows)
private def box12112_24_gram361_run0 : Option (Grid 12) := box12112_24_gram361_run0Rows.map Grid.ofRows
private theorem box12112_24_gram361_run0_eq : (box12112_24_gram360_left.bind (run row12112Orientation.signs 32 0x7285b263b372752172859183b263b3727132b263b372936275217285b263b372713275217285b263b372b263b372713275217285b263b372713275217285b26371327521728575217283718381528132)) = box12112_24_gram361_run0 := by decide +kernel

private def box12112_24_gram361_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram361_run0.bind (run row12112Orientation.signs 8 0x7285b263b372752172859183b263b372))).map Grid.toRows)
private def box12112_24_gram361_run32 : Option (Grid 12) := box12112_24_gram361_run32Rows.map Grid.ofRows
private theorem box12112_24_gram361_run32_eq : (box12112_24_gram361_run0.bind (run row12112Orientation.signs 8 0x7285b263b372752172859183b263b372)) = box12112_24_gram361_run32 := by decide +kernel

private theorem box12112_24_gram361_run : box12112_24_gram360_left.bind (run row12112Orientation.signs 40 0x7285b263b372752172859183b263b3727132b263b372936275217285b263b372713275217285b263b372b263b372713275217285b263b372713275217285b26371327521728575217283718381528132) = box12112_24_gram361_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x7285b263b372752172859183b263b3727132b263b372936275217285b263b372713275217285b263b372b263b372713275217285b263b372713275217285b26371327521728575217283718381528132 box12112_24_gram361_run0_eq (box12112_24_gram361_run32_eq)

private def box12112_24_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram361_run32 0 0 2 3 (58586551798106) false).map Grid.toRows)
private def box12112_24_gram361_left : Option (Grid 12) := box12112_24_gram361_leftRows.map Grid.ofRows
private theorem box12112_24_gram361_left_eq : splitChild? row12112Orientation.signs box12112_24_gram361_run32 0 0 2 3 (58586551798106) false = box12112_24_gram361_left := by decide +kernel

private def box12112_24_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram361_run32 0 0 2 3 (58586551798106) true).map Grid.toRows)
private def box12112_24_gram361_right : Option (Grid 12) := box12112_24_gram361_rightRows.map Grid.ofRows
private theorem box12112_24_gram361_right_eq : splitChild? row12112Orientation.signs box12112_24_gram361_run32 0 0 2 3 (58586551798106) true = box12112_24_gram361_right := by decide +kernel

private def box12112_24_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram361_left.bind (run row12112Orientation.signs 18 0x21b3b263b37272b1b321b1a5a19472839183b563b263b37293626532b132713251322130))).map Grid.toRows)
private def box12112_24_gram362_run0 : Option (Grid 12) := box12112_24_gram362_run0Rows.map Grid.ofRows
private theorem box12112_24_gram362_run0_eq : (box12112_24_gram361_left.bind (run row12112Orientation.signs 18 0x21b3b263b37272b1b321b1a5a19472839183b563b263b37293626532b132713251322130)) = box12112_24_gram362_run0 := by decide +kernel

private theorem box12112_24_gram362_run : box12112_24_gram361_left.bind (run row12112Orientation.signs 18 0x21b3b263b37272b1b321b1a5a19472839183b563b263b37293626532b132713251322130) = box12112_24_gram362_run0 :=
  box12112_24_gram362_run0_eq

def box12112_24_gram362 : Tree 12 := .close 18 0x21b3b263b37272b1b321b1a5a19472839183b563b263b37293626532b132713251322130
private theorem box12112_24_gram362_checked : box12112_24_gram362.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram361_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram362_run (by decide +kernel)

private def box12112_24_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram361_right.bind (run row12112Orientation.signs 32 0xb164b463b432b132649164814361645143218690648054ba918342539362b432849143919071546142109286b1a5a19491837183b563b26370634253b37293628652815280528632763265328132613251326032503292712130))).map Grid.toRows)
private def box12112_24_gram363_run0 : Option (Grid 12) := box12112_24_gram363_run0Rows.map Grid.ofRows
private theorem box12112_24_gram363_run0_eq : (box12112_24_gram361_right.bind (run row12112Orientation.signs 32 0xb164b463b432b132649164814361645143218690648054ba918342539362b432849143919071546142109286b1a5a19491837183b563b26370634253b37293628652815280528632763265328132613251326032503292712130)) = box12112_24_gram363_run0 := by decide +kernel

private def box12112_24_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram363_run0.bind (run row12112Orientation.signs 13 0xb164b463b432b132649164814361645143218690648054ba9183))).map Grid.toRows)
private def box12112_24_gram363_run32 : Option (Grid 12) := box12112_24_gram363_run32Rows.map Grid.ofRows
private theorem box12112_24_gram363_run32_eq : (box12112_24_gram363_run0.bind (run row12112Orientation.signs 13 0xb164b463b432b132649164814361645143218690648054ba9183)) = box12112_24_gram363_run32 := by decide +kernel

private theorem box12112_24_gram363_run : box12112_24_gram361_right.bind (run row12112Orientation.signs 45 0xb164b463b432b132649164814361645143218690648054ba918342539362b432849143919071546142109286b1a5a19491837183b563b26370634253b37293628652815280528632763265328132613251326032503292712130) = box12112_24_gram363_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xb164b463b432b132649164814361645143218690648054ba918342539362b432849143919071546142109286b1a5a19491837183b563b26370634253b37293628652815280528632763265328132613251326032503292712130 box12112_24_gram363_run0_eq (box12112_24_gram363_run32_eq)

def box12112_24_gram363 : Tree 12 := .close 45 0xb164b463b432b132649164814361645143218690648054ba918342539362b432849143919071546142109286b1a5a19491837183b563b26370634253b37293628652815280528632763265328132613251326032503292712130
private theorem box12112_24_gram363_checked : box12112_24_gram363.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram361_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram363_run (by decide +kernel)

def box12112_24_gram361 : Tree 12 := .split 40 0x7285b263b372752172859183b263b3727132b263b372936275217285b263b372713275217285b263b372b263b372713275217285b263b372713275217285b26371327521728575217283718381528132 2 3 (58586551798106) box12112_24_gram362 box12112_24_gram363
private theorem box12112_24_gram361_checked : box12112_24_gram361.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram360_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram361_run box12112_24_gram361_left_eq box12112_24_gram361_right_eq box12112_24_gram362_checked box12112_24_gram363_checked

private def box12112_24_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram360_right.bind (run row12112Orientation.signs 7 0xb263b372b263b372b26372835382))).map Grid.toRows)
private def box12112_24_gram364_run0 : Option (Grid 12) := box12112_24_gram364_run0Rows.map Grid.ofRows
private theorem box12112_24_gram364_run0_eq : (box12112_24_gram360_right.bind (run row12112Orientation.signs 7 0xb263b372b263b372b26372835382)) = box12112_24_gram364_run0 := by decide +kernel

private theorem box12112_24_gram364_run : box12112_24_gram360_right.bind (run row12112Orientation.signs 7 0xb263b372b263b372b26372835382) = box12112_24_gram364_run0 :=
  box12112_24_gram364_run0_eq

private def box12112_24_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram364_run0 0 0 2 3 (58586551798106) false).map Grid.toRows)
private def box12112_24_gram364_left : Option (Grid 12) := box12112_24_gram364_leftRows.map Grid.ofRows
private theorem box12112_24_gram364_left_eq : splitChild? row12112Orientation.signs box12112_24_gram364_run0 0 0 2 3 (58586551798106) false = box12112_24_gram364_left := by decide +kernel

private def box12112_24_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram364_run0 0 0 2 3 (58586551798106) true).map Grid.toRows)
private def box12112_24_gram364_right : Option (Grid 12) := box12112_24_gram364_rightRows.map Grid.ofRows
private theorem box12112_24_gram364_right_eq : splitChild? row12112Orientation.signs box12112_24_gram364_run0 0 0 2 3 (58586551798106) true = box12112_24_gram364_right := by decide +kernel

private def box12112_24_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram364_left.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563538293626532b132813251322130))).map Grid.toRows)
private def box12112_24_gram365_run0 : Option (Grid 12) := box12112_24_gram365_run0Rows.map Grid.ofRows
private theorem box12112_24_gram365_run0_eq : (box12112_24_gram364_left.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563538293626532b132813251322130)) = box12112_24_gram365_run0 := by decide +kernel

private theorem box12112_24_gram365_run : box12112_24_gram364_left.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563538293626532b132813251322130) = box12112_24_gram365_run0 :=
  box12112_24_gram365_run0_eq

def box12112_24_gram365 : Tree 12 := .close 11 0xb1a5a1949183b563538293626532b132813251322130
private theorem box12112_24_gram365_checked : box12112_24_gram365.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram364_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram365_run (by decide +kernel)

private def box12112_24_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram364_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b56393626532b132813251322130))).map Grid.toRows)
private def box12112_24_gram366_run0 : Option (Grid 12) := box12112_24_gram366_run0Rows.map Grid.ofRows
private theorem box12112_24_gram366_run0_eq : (box12112_24_gram364_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b56393626532b132813251322130)) = box12112_24_gram366_run0 := by decide +kernel

private theorem box12112_24_gram366_run : box12112_24_gram364_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b56393626532b132813251322130) = box12112_24_gram366_run0 :=
  box12112_24_gram366_run0_eq

def box12112_24_gram366 : Tree 12 := .close 10 0xb1a5a1949183b56393626532b132813251322130
private theorem box12112_24_gram366_checked : box12112_24_gram366.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram364_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram366_run (by decide +kernel)

def box12112_24_gram364 : Tree 12 := .split 7 0xb263b372b263b372b26372835382 2 3 (58586551798106) box12112_24_gram365 box12112_24_gram366
private theorem box12112_24_gram364_checked : box12112_24_gram364.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram360_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram364_run box12112_24_gram364_left_eq box12112_24_gram364_right_eq box12112_24_gram365_checked box12112_24_gram366_checked

def box12112_24_gram360 : Tree 12 := .split 0 0x0 2 8 (-128860601135486) box12112_24_gram361 box12112_24_gram364
private theorem box12112_24_gram360_checked : box12112_24_gram360.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram352_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram360_run box12112_24_gram360_left_eq box12112_24_gram360_right_eq box12112_24_gram361_checked box12112_24_gram364_checked

def box12112_24_gram352 : Tree 12 := .split 9 0x72859271752172857521b162728351322130 3 6 (7441374756564) box12112_24_gram353 box12112_24_gram360
private theorem box12112_24_gram352_checked : box12112_24_gram352.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram351_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram352_run box12112_24_gram352_left_eq box12112_24_gram352_right_eq box12112_24_gram353_checked box12112_24_gram360_checked

private def box12112_24_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram351_right.bind (run row12112Orientation.signs 10 0x9271752172837183726381528632813251322130))).map Grid.toRows)
private def box12112_24_gram367_run0 : Option (Grid 12) := box12112_24_gram367_run0Rows.map Grid.ofRows
private theorem box12112_24_gram367_run0_eq : (box12112_24_gram351_right.bind (run row12112Orientation.signs 10 0x9271752172837183726381528632813251322130)) = box12112_24_gram367_run0 := by decide +kernel

private theorem box12112_24_gram367_run : box12112_24_gram351_right.bind (run row12112Orientation.signs 10 0x9271752172837183726381528632813251322130) = box12112_24_gram367_run0 :=
  box12112_24_gram367_run0_eq

private def box12112_24_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram367_run0 0 0 3 6 (7441374756564) false).map Grid.toRows)
private def box12112_24_gram367_left : Option (Grid 12) := box12112_24_gram367_leftRows.map Grid.ofRows
private theorem box12112_24_gram367_left_eq : splitChild? row12112Orientation.signs box12112_24_gram367_run0 0 0 3 6 (7441374756564) false = box12112_24_gram367_left := by decide +kernel

private def box12112_24_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram367_run0 0 0 3 6 (7441374756564) true).map Grid.toRows)
private def box12112_24_gram367_right : Option (Grid 12) := box12112_24_gram367_rightRows.map Grid.ofRows
private theorem box12112_24_gram367_right_eq : splitChild? row12112Orientation.signs box12112_24_gram367_run0 0 0 3 6 (7441374756564) true = box12112_24_gram367_right := by decide +kernel

private def box12112_24_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram367_left.bind (run row12112Orientation.signs 9 0x706392717683918386739362906286326032))).map Grid.toRows)
private def box12112_24_gram368_run0 : Option (Grid 12) := box12112_24_gram368_run0Rows.map Grid.ofRows
private theorem box12112_24_gram368_run0_eq : (box12112_24_gram367_left.bind (run row12112Orientation.signs 9 0x706392717683918386739362906286326032)) = box12112_24_gram368_run0 := by decide +kernel

private theorem box12112_24_gram368_run : box12112_24_gram367_left.bind (run row12112Orientation.signs 9 0x706392717683918386739362906286326032) = box12112_24_gram368_run0 :=
  box12112_24_gram368_run0_eq

private def box12112_24_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram368_run0 0 0 2 8 (-128860601135486) false).map Grid.toRows)
private def box12112_24_gram368_left : Option (Grid 12) := box12112_24_gram368_leftRows.map Grid.ofRows
private theorem box12112_24_gram368_left_eq : splitChild? row12112Orientation.signs box12112_24_gram368_run0 0 0 2 8 (-128860601135486) false = box12112_24_gram368_left := by decide +kernel

private def box12112_24_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram368_run0 0 0 2 8 (-128860601135486) true).map Grid.toRows)
private def box12112_24_gram368_right : Option (Grid 12) := box12112_24_gram368_rightRows.map Grid.ofRows
private theorem box12112_24_gram368_right_eq : splitChild? row12112Orientation.signs box12112_24_gram368_run0 0 0 2 8 (-128860601135486) true = box12112_24_gram368_right := by decide +kernel

private def box12112_24_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram368_left.bind (run row12112Orientation.signs 3 0x829692868632))).map Grid.toRows)
private def box12112_24_gram369_run0 : Option (Grid 12) := box12112_24_gram369_run0Rows.map Grid.ofRows
private theorem box12112_24_gram369_run0_eq : (box12112_24_gram368_left.bind (run row12112Orientation.signs 3 0x829692868632)) = box12112_24_gram369_run0 := by decide +kernel

private theorem box12112_24_gram369_run : box12112_24_gram368_left.bind (run row12112Orientation.signs 3 0x829692868632) = box12112_24_gram369_run0 :=
  box12112_24_gram369_run0_eq

def box12112_24_gram369 : Tree 12 := .close 3 0x829692868632
private theorem box12112_24_gram369_checked : box12112_24_gram369.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram368_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram369_run (by decide +kernel)

private def box12112_24_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram368_right.bind (run row12112Orientation.signs 7 0x9071728575217285718381528132))).map Grid.toRows)
private def box12112_24_gram370_run0 : Option (Grid 12) := box12112_24_gram370_run0Rows.map Grid.ofRows
private theorem box12112_24_gram370_run0_eq : (box12112_24_gram368_right.bind (run row12112Orientation.signs 7 0x9071728575217285718381528132)) = box12112_24_gram370_run0 := by decide +kernel

private theorem box12112_24_gram370_run : box12112_24_gram368_right.bind (run row12112Orientation.signs 7 0x9071728575217285718381528132) = box12112_24_gram370_run0 :=
  box12112_24_gram370_run0_eq

private def box12112_24_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram370_run0 0 0 2 3 (71385907923566) false).map Grid.toRows)
private def box12112_24_gram370_left : Option (Grid 12) := box12112_24_gram370_leftRows.map Grid.ofRows
private theorem box12112_24_gram370_left_eq : splitChild? row12112Orientation.signs box12112_24_gram370_run0 0 0 2 3 (71385907923566) false = box12112_24_gram370_left := by decide +kernel

private def box12112_24_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram370_run0 0 0 2 3 (71385907923566) true).map Grid.toRows)
private def box12112_24_gram370_right : Option (Grid 12) := box12112_24_gram370_rightRows.map Grid.ofRows
private theorem box12112_24_gram370_right_eq : splitChild? row12112Orientation.signs box12112_24_gram370_run0 0 0 2 3 (71385907923566) true = box12112_24_gram370_right := by decide +kernel

private def box12112_24_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram370_left.bind (run row12112Orientation.signs 24 0x631061988196819386929172936281329271928691839382936271328690728390628052863261326032503292712130))).map Grid.toRows)
private def box12112_24_gram371_run0 : Option (Grid 12) := box12112_24_gram371_run0Rows.map Grid.ofRows
private theorem box12112_24_gram371_run0_eq : (box12112_24_gram370_left.bind (run row12112Orientation.signs 24 0x631061988196819386929172936281329271928691839382936271328690728390628052863261326032503292712130)) = box12112_24_gram371_run0 := by decide +kernel

private theorem box12112_24_gram371_run : box12112_24_gram370_left.bind (run row12112Orientation.signs 24 0x631061988196819386929172936281329271928691839382936271328690728390628052863261326032503292712130) = box12112_24_gram371_run0 :=
  box12112_24_gram371_run0_eq

def box12112_24_gram371 : Tree 12 := .close 24 0x631061988196819386929172936281329271928691839382936271328690728390628052863261326032503292712130
private theorem box12112_24_gram371_checked : box12112_24_gram371.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram370_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram371_run (by decide +kernel)

private def box12112_24_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram370_right.bind (run row12112Orientation.signs 5 0x82969286863292712130))).map Grid.toRows)
private def box12112_24_gram372_run0 : Option (Grid 12) := box12112_24_gram372_run0Rows.map Grid.ofRows
private theorem box12112_24_gram372_run0_eq : (box12112_24_gram370_right.bind (run row12112Orientation.signs 5 0x82969286863292712130)) = box12112_24_gram372_run0 := by decide +kernel

private theorem box12112_24_gram372_run : box12112_24_gram370_right.bind (run row12112Orientation.signs 5 0x82969286863292712130) = box12112_24_gram372_run0 :=
  box12112_24_gram372_run0_eq

def box12112_24_gram372 : Tree 12 := .close 5 0x82969286863292712130
private theorem box12112_24_gram372_checked : box12112_24_gram372.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram370_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram372_run (by decide +kernel)

def box12112_24_gram370 : Tree 12 := .split 7 0x9071728575217285718381528132 2 3 (71385907923566) box12112_24_gram371 box12112_24_gram372
private theorem box12112_24_gram370_checked : box12112_24_gram370.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram368_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram370_run box12112_24_gram370_left_eq box12112_24_gram370_right_eq box12112_24_gram371_checked box12112_24_gram372_checked

def box12112_24_gram368 : Tree 12 := .split 9 0x706392717683918386739362906286326032 2 8 (-128860601135486) box12112_24_gram369 box12112_24_gram370
private theorem box12112_24_gram368_checked : box12112_24_gram368.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram367_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram368_run box12112_24_gram368_left_eq box12112_24_gram368_right_eq box12112_24_gram369_checked box12112_24_gram370_checked

private def box12112_24_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram367_right.bind (run row12112Orientation.signs 11 0x86909271907170637683918386739362906261326032))).map Grid.toRows)
private def box12112_24_gram373_run0 : Option (Grid 12) := box12112_24_gram373_run0Rows.map Grid.ofRows
private theorem box12112_24_gram373_run0_eq : (box12112_24_gram367_right.bind (run row12112Orientation.signs 11 0x86909271907170637683918386739362906261326032)) = box12112_24_gram373_run0 := by decide +kernel

private theorem box12112_24_gram373_run : box12112_24_gram367_right.bind (run row12112Orientation.signs 11 0x86909271907170637683918386739362906261326032) = box12112_24_gram373_run0 :=
  box12112_24_gram373_run0_eq

private def box12112_24_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram373_run0 0 0 2 8 (-128860601135486) false).map Grid.toRows)
private def box12112_24_gram373_left : Option (Grid 12) := box12112_24_gram373_leftRows.map Grid.ofRows
private theorem box12112_24_gram373_left_eq : splitChild? row12112Orientation.signs box12112_24_gram373_run0 0 0 2 8 (-128860601135486) false = box12112_24_gram373_left := by decide +kernel

private def box12112_24_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram373_run0 0 0 2 8 (-128860601135486) true).map Grid.toRows)
private def box12112_24_gram373_right : Option (Grid 12) := box12112_24_gram373_rightRows.map Grid.ofRows
private theorem box12112_24_gram373_right_eq : splitChild? row12112Orientation.signs box12112_24_gram373_run0 0 0 2 8 (-128860601135486) true = box12112_24_gram373_right := by decide +kernel

private def box12112_24_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram373_left.bind (run row12112Orientation.signs 7 0x3198819691839382815286328132))).map Grid.toRows)
private def box12112_24_gram374_run0 : Option (Grid 12) := box12112_24_gram374_run0Rows.map Grid.ofRows
private theorem box12112_24_gram374_run0_eq : (box12112_24_gram373_left.bind (run row12112Orientation.signs 7 0x3198819691839382815286328132)) = box12112_24_gram374_run0 := by decide +kernel

private theorem box12112_24_gram374_run : box12112_24_gram373_left.bind (run row12112Orientation.signs 7 0x3198819691839382815286328132) = box12112_24_gram374_run0 :=
  box12112_24_gram374_run0_eq

def box12112_24_gram374 : Tree 12 := .close 7 0x3198819691839382815286328132
private theorem box12112_24_gram374_checked : box12112_24_gram374.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram373_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram374_run (by decide +kernel)

private def box12112_24_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram373_right.bind (run row12112Orientation.signs 6 0xb38772857521b8607285b063))).map Grid.toRows)
private def box12112_24_gram375_run0 : Option (Grid 12) := box12112_24_gram375_run0Rows.map Grid.ofRows
private theorem box12112_24_gram375_run0_eq : (box12112_24_gram373_right.bind (run row12112Orientation.signs 6 0xb38772857521b8607285b063)) = box12112_24_gram375_run0 := by decide +kernel

private theorem box12112_24_gram375_run : box12112_24_gram373_right.bind (run row12112Orientation.signs 6 0xb38772857521b8607285b063) = box12112_24_gram375_run0 :=
  box12112_24_gram375_run0_eq

private def box12112_24_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram375_run0 0 0 2 3 (71385907923566) false).map Grid.toRows)
private def box12112_24_gram375_left : Option (Grid 12) := box12112_24_gram375_leftRows.map Grid.ofRows
private theorem box12112_24_gram375_left_eq : splitChild? row12112Orientation.signs box12112_24_gram375_run0 0 0 2 3 (71385907923566) false = box12112_24_gram375_left := by decide +kernel

private def box12112_24_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram375_run0 0 0 2 3 (71385907923566) true).map Grid.toRows)
private def box12112_24_gram375_right : Option (Grid 12) := box12112_24_gram375_rightRows.map Grid.ofRows
private theorem box12112_24_gram375_right_eq : splitChild? row12112Orientation.signs box12112_24_gram375_run0 0 0 2 3 (71385907923566) true = box12112_24_gram375_right := by decide +kernel

private def box12112_24_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram375_left.bind (run row12112Orientation.signs 32 0x916464b3b463b372b432649164814361869064309183b263816380634063b37293629062403143219286b2634253b37286328491439192719071546186904210728391837183b2639362906281526532813261325132603292712130))).map Grid.toRows)
private def box12112_24_gram376_run0 : Option (Grid 12) := box12112_24_gram376_run0Rows.map Grid.ofRows
private theorem box12112_24_gram376_run0_eq : (box12112_24_gram375_left.bind (run row12112Orientation.signs 32 0x916464b3b463b372b432649164814361869064309183b263816380634063b37293629062403143219286b2634253b37286328491439192719071546186904210728391837183b2639362906281526532813261325132603292712130)) = box12112_24_gram376_run0 := by decide +kernel

private def box12112_24_gram376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram376_run0.bind (run row12112Orientation.signs 14 0x916464b3b463b372b432649164814361869064309183b26381638063))).map Grid.toRows)
private def box12112_24_gram376_run32 : Option (Grid 12) := box12112_24_gram376_run32Rows.map Grid.ofRows
private theorem box12112_24_gram376_run32_eq : (box12112_24_gram376_run0.bind (run row12112Orientation.signs 14 0x916464b3b463b372b432649164814361869064309183b26381638063)) = box12112_24_gram376_run32 := by decide +kernel

private theorem box12112_24_gram376_run : box12112_24_gram375_left.bind (run row12112Orientation.signs 46 0x916464b3b463b372b432649164814361869064309183b263816380634063b37293629062403143219286b2634253b37286328491439192719071546186904210728391837183b2639362906281526532813261325132603292712130) = box12112_24_gram376_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x916464b3b463b372b432649164814361869064309183b263816380634063b37293629062403143219286b2634253b37286328491439192719071546186904210728391837183b2639362906281526532813261325132603292712130 box12112_24_gram376_run0_eq (box12112_24_gram376_run32_eq)

def box12112_24_gram376 : Tree 12 := .close 46 0x916464b3b463b372b432649164814361869064309183b263816380634063b37293629062403143219286b2634253b37286328491439192719071546186904210728391837183b2639362906281526532813261325132603292712130
private theorem box12112_24_gram376_checked : box12112_24_gram376.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram375_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram376_run (by decide +kernel)

private def box12112_24_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram375_right.bind (run row12112Orientation.signs 11 0x81969183869293629271928672838632813261322130))).map Grid.toRows)
private def box12112_24_gram377_run0 : Option (Grid 12) := box12112_24_gram377_run0Rows.map Grid.ofRows
private theorem box12112_24_gram377_run0_eq : (box12112_24_gram375_right.bind (run row12112Orientation.signs 11 0x81969183869293629271928672838632813261322130)) = box12112_24_gram377_run0 := by decide +kernel

private theorem box12112_24_gram377_run : box12112_24_gram375_right.bind (run row12112Orientation.signs 11 0x81969183869293629271928672838632813261322130) = box12112_24_gram377_run0 :=
  box12112_24_gram377_run0_eq

def box12112_24_gram377 : Tree 12 := .close 11 0x81969183869293629271928672838632813261322130
private theorem box12112_24_gram377_checked : box12112_24_gram377.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram375_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram377_run (by decide +kernel)

def box12112_24_gram375 : Tree 12 := .split 6 0xb38772857521b8607285b063 2 3 (71385907923566) box12112_24_gram376 box12112_24_gram377
private theorem box12112_24_gram375_checked : box12112_24_gram375.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram373_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram375_run box12112_24_gram375_left_eq box12112_24_gram375_right_eq box12112_24_gram376_checked box12112_24_gram377_checked

def box12112_24_gram373 : Tree 12 := .split 11 0x86909271907170637683918386739362906261326032 2 8 (-128860601135486) box12112_24_gram374 box12112_24_gram375
private theorem box12112_24_gram373_checked : box12112_24_gram373.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram367_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram373_run box12112_24_gram373_left_eq box12112_24_gram373_right_eq box12112_24_gram374_checked box12112_24_gram375_checked

def box12112_24_gram367 : Tree 12 := .split 10 0x9271752172837183726381528632813251322130 3 6 (7441374756564) box12112_24_gram368 box12112_24_gram373
private theorem box12112_24_gram367_checked : box12112_24_gram367.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram351_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram367_run box12112_24_gram367_left_eq box12112_24_gram367_right_eq box12112_24_gram368_checked box12112_24_gram373_checked

def box12112_24_gram351 : Tree 12 := .split 0 0x0 2 3 (64986229860836) box12112_24_gram352 box12112_24_gram367
private theorem box12112_24_gram351_checked : box12112_24_gram351.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram345_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram351_run box12112_24_gram351_left_eq box12112_24_gram351_right_eq box12112_24_gram352_checked box12112_24_gram367_checked

def box12112_24_gram345 : Tree 12 := .split 5 0x50635162653261326032 2 8 (-140224205541156) box12112_24_gram346 box12112_24_gram351
private theorem box12112_24_gram345_checked : box12112_24_gram345.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram327_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram345_run box12112_24_gram345_left_eq box12112_24_gram345_right_eq box12112_24_gram346_checked box12112_24_gram351_checked

def box12112_24_gram327 : Tree 12 := .split 2 0x72832130 3 6 (-4380063903354) box12112_24_gram328 box12112_24_gram345
theorem box12112_24_gram327_checked : box12112_24_gram327.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram223_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram327_run box12112_24_gram327_left_eq box12112_24_gram327_right_eq box12112_24_gram328_checked box12112_24_gram345_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
