module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_15_gram43_run : box27686_15_gram23_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram23_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram23_right

private def box27686_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram23_right 0 0 1 7 (-160479671668762) false).map Grid.toRows)
private def box27686_15_gram43_left : Option (Grid 12) := box27686_15_gram43_leftRows.map Grid.ofRows
private theorem box27686_15_gram43_left_eq : splitChild? row27686Orientation.signs box27686_15_gram23_right 0 0 1 7 (-160479671668762) false = box27686_15_gram43_left := by decide +kernel

private def box27686_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram23_right 0 0 1 7 (-160479671668762) true).map Grid.toRows)
private def box27686_15_gram43_right : Option (Grid 12) := box27686_15_gram43_rightRows.map Grid.ofRows
private theorem box27686_15_gram43_right_eq : splitChild? row27686Orientation.signs box27686_15_gram23_right 0 0 1 7 (-160479671668762) true = box27686_15_gram43_right := by decide +kernel

private def box27686_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram43_left.bind (run row27686Orientation.signs 19 0x703173217130213032109073703173219740713021303210213032102130321021a732717041))).map Grid.toRows)
private def box27686_15_gram44_run0 : Option (Grid 12) := box27686_15_gram44_run0Rows.map Grid.ofRows
private theorem box27686_15_gram44_run0_eq : (box27686_15_gram43_left.bind (run row27686Orientation.signs 19 0x703173217130213032109073703173219740713021303210213032102130321021a732717041)) = box27686_15_gram44_run0 := by decide +kernel

private theorem box27686_15_gram44_run : box27686_15_gram43_left.bind (run row27686Orientation.signs 19 0x703173217130213032109073703173219740713021303210213032102130321021a732717041) = box27686_15_gram44_run0 :=
  box27686_15_gram44_run0_eq

private def box27686_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram44_run0 0 0 1 10 (68365783909720) false).map Grid.toRows)
private def box27686_15_gram44_left : Option (Grid 12) := box27686_15_gram44_leftRows.map Grid.ofRows
private theorem box27686_15_gram44_left_eq : splitChild? row27686Orientation.signs box27686_15_gram44_run0 0 0 1 10 (68365783909720) false = box27686_15_gram44_left := by decide +kernel

private def box27686_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram44_run0 0 0 1 10 (68365783909720) true).map Grid.toRows)
private def box27686_15_gram44_right : Option (Grid 12) := box27686_15_gram44_rightRows.map Grid.ofRows
private theorem box27686_15_gram44_right_eq : splitChild? row27686Orientation.signs box27686_15_gram44_run0 0 0 1 10 (68365783909720) true = box27686_15_gram44_right := by decide +kernel

private def box27686_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram44_left.bind (run row27686Orientation.signs 32 0x21a882a721a7879398638263635286a1a271a25173216320321052a721a7967361737653a6526352a152615275a1a271a25173216320321052a721a760977652a15275a152a1a271a2519740))).map Grid.toRows)
private def box27686_15_gram45_run0 : Option (Grid 12) := box27686_15_gram45_run0Rows.map Grid.ofRows
private theorem box27686_15_gram45_run0_eq : (box27686_15_gram44_left.bind (run row27686Orientation.signs 32 0x21a882a721a7879398638263635286a1a271a25173216320321052a721a7967361737653a6526352a152615275a1a271a25173216320321052a721a760977652a15275a152a1a271a2519740)) = box27686_15_gram45_run0 := by decide +kernel

private def box27686_15_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram45_run0.bind (run row27686Orientation.signs 6 0x21a882a721a7879398638263))).map Grid.toRows)
private def box27686_15_gram45_run32 : Option (Grid 12) := box27686_15_gram45_run32Rows.map Grid.ofRows
private theorem box27686_15_gram45_run32_eq : (box27686_15_gram45_run0.bind (run row27686Orientation.signs 6 0x21a882a721a7879398638263)) = box27686_15_gram45_run32 := by decide +kernel

private theorem box27686_15_gram45_run : box27686_15_gram44_left.bind (run row27686Orientation.signs 38 0x21a882a721a7879398638263635286a1a271a25173216320321052a721a7967361737653a6526352a152615275a1a271a25173216320321052a721a760977652a15275a152a1a271a2519740) = box27686_15_gram45_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x21a882a721a7879398638263635286a1a271a25173216320321052a721a7967361737653a6526352a152615275a1a271a25173216320321052a721a760977652a15275a152a1a271a2519740 box27686_15_gram45_run0_eq (box27686_15_gram45_run32_eq)

def box27686_15_gram45 : Tree 12 := .close 38 0x21a882a721a7879398638263635286a1a271a25173216320321052a721a7967361737653a6526352a152615275a1a271a25173216320321052a721a760977652a15275a152a1a271a2519740
private theorem box27686_15_gram45_checked : box27686_15_gram45.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram44_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram45_run (by decide +kernel)

private def box27686_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram44_right.bind (run row27686Orientation.signs 3 0xa97443709740))).map Grid.toRows)
private def box27686_15_gram46_run0 : Option (Grid 12) := box27686_15_gram46_run0Rows.map Grid.ofRows
private theorem box27686_15_gram46_run0_eq : (box27686_15_gram44_right.bind (run row27686Orientation.signs 3 0xa97443709740)) = box27686_15_gram46_run0 := by decide +kernel

private theorem box27686_15_gram46_run : box27686_15_gram44_right.bind (run row27686Orientation.signs 3 0xa97443709740) = box27686_15_gram46_run0 :=
  box27686_15_gram46_run0_eq

private def box27686_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram46_run0 0 0 1 10 (91290878426634) false).map Grid.toRows)
private def box27686_15_gram46_left : Option (Grid 12) := box27686_15_gram46_leftRows.map Grid.ofRows
private theorem box27686_15_gram46_left_eq : splitChild? row27686Orientation.signs box27686_15_gram46_run0 0 0 1 10 (91290878426634) false = box27686_15_gram46_left := by decide +kernel

private def box27686_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram46_run0 0 0 1 10 (91290878426634) true).map Grid.toRows)
private def box27686_15_gram46_right : Option (Grid 12) := box27686_15_gram46_rightRows.map Grid.ofRows
private theorem box27686_15_gram46_right_eq : splitChild? row27686Orientation.signs box27686_15_gram46_run0 0 0 1 10 (91290878426634) true = box27686_15_gram46_right := by decide +kernel

private def box27686_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram46_left.bind (run row27686Orientation.signs 11 0x90a7a094a983a970987087a380a3a341a041a471a071))).map Grid.toRows)
private def box27686_15_gram47_run0 : Option (Grid 12) := box27686_15_gram47_run0Rows.map Grid.ofRows
private theorem box27686_15_gram47_run0_eq : (box27686_15_gram46_left.bind (run row27686Orientation.signs 11 0x90a7a094a983a970987087a380a3a341a041a471a071)) = box27686_15_gram47_run0 := by decide +kernel

private theorem box27686_15_gram47_run : box27686_15_gram46_left.bind (run row27686Orientation.signs 11 0x90a7a094a983a970987087a380a3a341a041a471a071) = box27686_15_gram47_run0 :=
  box27686_15_gram47_run0_eq

def box27686_15_gram47 : Tree 12 := .close 11 0x90a7a094a983a970987087a380a3a341a041a471a071
private theorem box27686_15_gram47_checked : box27686_15_gram47.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram46_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram47_run (by decide +kernel)

private def box27686_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram46_right.bind (run row27686Orientation.signs 8 0xa4717130a0517051504175a154a1a471))).map Grid.toRows)
private def box27686_15_gram48_run0 : Option (Grid 12) := box27686_15_gram48_run0Rows.map Grid.ofRows
private theorem box27686_15_gram48_run0_eq : (box27686_15_gram46_right.bind (run row27686Orientation.signs 8 0xa4717130a0517051504175a154a1a471)) = box27686_15_gram48_run0 := by decide +kernel

private theorem box27686_15_gram48_run : box27686_15_gram46_right.bind (run row27686Orientation.signs 8 0xa4717130a0517051504175a154a1a471) = box27686_15_gram48_run0 :=
  box27686_15_gram48_run0_eq

private def box27686_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram48_run0 0 0 3 7 (-10012657935311) false).map Grid.toRows)
private def box27686_15_gram48_left : Option (Grid 12) := box27686_15_gram48_leftRows.map Grid.ofRows
private theorem box27686_15_gram48_left_eq : splitChild? row27686Orientation.signs box27686_15_gram48_run0 0 0 3 7 (-10012657935311) false = box27686_15_gram48_left := by decide +kernel

private def box27686_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram48_run0 0 0 3 7 (-10012657935311) true).map Grid.toRows)
private def box27686_15_gram48_right : Option (Grid 12) := box27686_15_gram48_rightRows.map Grid.ofRows
private theorem box27686_15_gram48_right_eq : splitChild? row27686Orientation.signs box27686_15_gram48_run0 0 0 3 7 (-10012657935311) true = box27686_15_gram48_right := by decide +kernel

private def box27686_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram48_left.bind (run row27686Orientation.signs 21 0xa097a094a9839073a471a34170314031a970987043709740713087a380a39073a341a041703143707130))).map Grid.toRows)
private def box27686_15_gram49_run0 : Option (Grid 12) := box27686_15_gram49_run0Rows.map Grid.ofRows
private theorem box27686_15_gram49_run0_eq : (box27686_15_gram48_left.bind (run row27686Orientation.signs 21 0xa097a094a9839073a471a34170314031a970987043709740713087a380a39073a341a041703143707130)) = box27686_15_gram49_run0 := by decide +kernel

private theorem box27686_15_gram49_run : box27686_15_gram48_left.bind (run row27686Orientation.signs 21 0xa097a094a9839073a471a34170314031a970987043709740713087a380a39073a341a041703143707130) = box27686_15_gram49_run0 :=
  box27686_15_gram49_run0_eq

def box27686_15_gram49 : Tree 12 := .close 21 0xa097a094a9839073a471a34170314031a970987043709740713087a380a39073a341a041703143707130
private theorem box27686_15_gram49_checked : box27686_15_gram49.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram48_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram49_run (by decide +kernel)

private def box27686_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram48_right.bind (run row27686Orientation.signs 18 0xa983a372a271a9709870974071302130321087a380a32173a07390733271a34170317130))).map Grid.toRows)
private def box27686_15_gram50_run0 : Option (Grid 12) := box27686_15_gram50_run0Rows.map Grid.ofRows
private theorem box27686_15_gram50_run0_eq : (box27686_15_gram48_right.bind (run row27686Orientation.signs 18 0xa983a372a271a9709870974071302130321087a380a32173a07390733271a34170317130)) = box27686_15_gram50_run0 := by decide +kernel

private theorem box27686_15_gram50_run : box27686_15_gram48_right.bind (run row27686Orientation.signs 18 0xa983a372a271a9709870974071302130321087a380a32173a07390733271a34170317130) = box27686_15_gram50_run0 :=
  box27686_15_gram50_run0_eq

def box27686_15_gram50 : Tree 12 := .close 18 0xa983a372a271a9709870974071302130321087a380a32173a07390733271a34170317130
private theorem box27686_15_gram50_checked : box27686_15_gram50.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram48_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram50_run (by decide +kernel)

def box27686_15_gram48 : Tree 12 := .split 8 0xa4717130a0517051504175a154a1a471 3 7 (-10012657935311) box27686_15_gram49 box27686_15_gram50
private theorem box27686_15_gram48_checked : box27686_15_gram48.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram46_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram48_run box27686_15_gram48_left_eq box27686_15_gram48_right_eq box27686_15_gram49_checked box27686_15_gram50_checked

def box27686_15_gram46 : Tree 12 := .split 3 0xa97443709740 1 10 (91290878426634) box27686_15_gram47 box27686_15_gram48
private theorem box27686_15_gram46_checked : box27686_15_gram46.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram44_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram46_run box27686_15_gram46_left_eq box27686_15_gram46_right_eq box27686_15_gram47_checked box27686_15_gram48_checked

def box27686_15_gram44 : Tree 12 := .split 19 0x703173217130213032109073703173219740713021303210213032102130321021a732717041 1 10 (68365783909720) box27686_15_gram45 box27686_15_gram46
private theorem box27686_15_gram44_checked : box27686_15_gram44.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram43_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram44_run box27686_15_gram44_left_eq box27686_15_gram44_right_eq box27686_15_gram45_checked box27686_15_gram46_checked

private theorem box27686_15_gram51_run : box27686_15_gram43_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram43_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram43_right

private def box27686_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram43_right 0 0 1 10 (67952274218334) false).map Grid.toRows)
private def box27686_15_gram51_left : Option (Grid 12) := box27686_15_gram51_leftRows.map Grid.ofRows
private theorem box27686_15_gram51_left_eq : splitChild? row27686Orientation.signs box27686_15_gram43_right 0 0 1 10 (67952274218334) false = box27686_15_gram51_left := by decide +kernel

private def box27686_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram43_right 0 0 1 10 (67952274218334) true).map Grid.toRows)
private def box27686_15_gram51_right : Option (Grid 12) := box27686_15_gram51_rightRows.map Grid.ofRows
private theorem box27686_15_gram51_right_eq : splitChild? row27686Orientation.signs box27686_15_gram43_right 0 0 1 10 (67952274218334) true = box27686_15_gram51_right := by decide +kernel

private def box27686_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram51_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_15_gram52_run0 : Option (Grid 12) := box27686_15_gram52_run0Rows.map Grid.ofRows
private theorem box27686_15_gram52_run0_eq : (box27686_15_gram51_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_15_gram52_run0 := by decide +kernel

private theorem box27686_15_gram52_run : box27686_15_gram51_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_15_gram52_run0 :=
  box27686_15_gram52_run0_eq

private def box27686_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram52_run0 0 0 3 7 (-8386604537509) false).map Grid.toRows)
private def box27686_15_gram52_left : Option (Grid 12) := box27686_15_gram52_leftRows.map Grid.ofRows
private theorem box27686_15_gram52_left_eq : splitChild? row27686Orientation.signs box27686_15_gram52_run0 0 0 3 7 (-8386604537509) false = box27686_15_gram52_left := by decide +kernel

private def box27686_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram52_run0 0 0 3 7 (-8386604537509) true).map Grid.toRows)
private def box27686_15_gram52_right : Option (Grid 12) := box27686_15_gram52_rightRows.map Grid.ofRows
private theorem box27686_15_gram52_right_eq : splitChild? row27686Orientation.signs box27686_15_gram52_run0 0 0 3 7 (-8386604537509) true = box27686_15_gram52_right := by decide +kernel

private theorem box27686_15_gram53_run : box27686_15_gram52_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram52_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram52_left

private def box27686_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram52_left 0 0 1 7 (-137347822306155) false).map Grid.toRows)
private def box27686_15_gram53_left : Option (Grid 12) := box27686_15_gram53_leftRows.map Grid.ofRows
private theorem box27686_15_gram53_left_eq : splitChild? row27686Orientation.signs box27686_15_gram52_left 0 0 1 7 (-137347822306155) false = box27686_15_gram53_left := by decide +kernel

private def box27686_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram52_left 0 0 1 7 (-137347822306155) true).map Grid.toRows)
private def box27686_15_gram53_right : Option (Grid 12) := box27686_15_gram53_rightRows.map Grid.ofRows
private theorem box27686_15_gram53_right_eq : splitChild? row27686Orientation.signs box27686_15_gram52_left 0 0 1 7 (-137347822306155) true = box27686_15_gram53_right := by decide +kernel

private def box27686_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram53_left.bind (run row27686Orientation.signs 16 0x87939831917397409140403190734371437097404351a941a471547197417031))).map Grid.toRows)
private def box27686_15_gram54_run0 : Option (Grid 12) := box27686_15_gram54_run0Rows.map Grid.ofRows
private theorem box27686_15_gram54_run0_eq : (box27686_15_gram53_left.bind (run row27686Orientation.signs 16 0x87939831917397409140403190734371437097404351a941a471547197417031)) = box27686_15_gram54_run0 := by decide +kernel

private theorem box27686_15_gram54_run : box27686_15_gram53_left.bind (run row27686Orientation.signs 16 0x87939831917397409140403190734371437097404351a941a471547197417031) = box27686_15_gram54_run0 :=
  box27686_15_gram54_run0_eq

private def box27686_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram54_run0 0 0 1 10 (44820424855727) false).map Grid.toRows)
private def box27686_15_gram54_left : Option (Grid 12) := box27686_15_gram54_leftRows.map Grid.ofRows
private theorem box27686_15_gram54_left_eq : splitChild? row27686Orientation.signs box27686_15_gram54_run0 0 0 1 10 (44820424855727) false = box27686_15_gram54_left := by decide +kernel

private def box27686_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram54_run0 0 0 1 10 (44820424855727) true).map Grid.toRows)
private def box27686_15_gram54_right : Option (Grid 12) := box27686_15_gram54_rightRows.map Grid.ofRows
private theorem box27686_15_gram54_right_eq : splitChild? row27686Orientation.signs box27686_15_gram54_run0 0 0 1 10 (44820424855727) true = box27686_15_gram54_right := by decide +kernel

private def box27686_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram54_left.bind (run row27686Orientation.signs 2 0x73a8a341))).map Grid.toRows)
private def box27686_15_gram55_run0 : Option (Grid 12) := box27686_15_gram55_run0Rows.map Grid.ofRows
private theorem box27686_15_gram55_run0_eq : (box27686_15_gram54_left.bind (run row27686Orientation.signs 2 0x73a8a341)) = box27686_15_gram55_run0 := by decide +kernel

private theorem box27686_15_gram55_run : box27686_15_gram54_left.bind (run row27686Orientation.signs 2 0x73a8a341) = box27686_15_gram55_run0 :=
  box27686_15_gram55_run0_eq

def box27686_15_gram55 : Tree 12 := .close 2 0x73a8a341
private theorem box27686_15_gram55_checked : box27686_15_gram55.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram54_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram55_run (by decide +kernel)

private def box27686_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram54_right.bind (run row27686Orientation.signs 12 0xa094a983a08398a1a341a041983191a4a983a971a471a341))).map Grid.toRows)
private def box27686_15_gram56_run0 : Option (Grid 12) := box27686_15_gram56_run0Rows.map Grid.ofRows
private theorem box27686_15_gram56_run0_eq : (box27686_15_gram54_right.bind (run row27686Orientation.signs 12 0xa094a983a08398a1a341a041983191a4a983a971a471a341)) = box27686_15_gram56_run0 := by decide +kernel

private theorem box27686_15_gram56_run : box27686_15_gram54_right.bind (run row27686Orientation.signs 12 0xa094a983a08398a1a341a041983191a4a983a971a471a341) = box27686_15_gram56_run0 :=
  box27686_15_gram56_run0_eq

def box27686_15_gram56 : Tree 12 := .close 12 0xa094a983a08398a1a341a041983191a4a983a971a471a341
private theorem box27686_15_gram56_checked : box27686_15_gram56.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram54_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram56_run (by decide +kernel)

def box27686_15_gram54 : Tree 12 := .split 16 0x87939831917397409140403190734371437097404351a941a471547197417031 1 10 (44820424855727) box27686_15_gram55 box27686_15_gram56
private theorem box27686_15_gram54_checked : box27686_15_gram54.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram53_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram54_run box27686_15_gram54_left_eq box27686_15_gram54_right_eq box27686_15_gram55_checked box27686_15_gram56_checked

private def box27686_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram53_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_15_gram57_run0 : Option (Grid 12) := box27686_15_gram57_run0Rows.map Grid.ofRows
private theorem box27686_15_gram57_run0_eq : (box27686_15_gram53_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_15_gram57_run0 := by decide +kernel

private theorem box27686_15_gram57_run : box27686_15_gram53_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_15_gram57_run0 :=
  box27686_15_gram57_run0_eq

private def box27686_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram57_run0 0 0 1 10 (44820424855727) false).map Grid.toRows)
private def box27686_15_gram57_left : Option (Grid 12) := box27686_15_gram57_leftRows.map Grid.ofRows
private theorem box27686_15_gram57_left_eq : splitChild? row27686Orientation.signs box27686_15_gram57_run0 0 0 1 10 (44820424855727) false = box27686_15_gram57_left := by decide +kernel

private def box27686_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram57_run0 0 0 1 10 (44820424855727) true).map Grid.toRows)
private def box27686_15_gram57_right : Option (Grid 12) := box27686_15_gram57_rightRows.map Grid.ofRows
private theorem box27686_15_gram57_right_eq : splitChild? row27686Orientation.signs box27686_15_gram57_run0 0 0 1 10 (44820424855727) true = box27686_15_gram57_right := by decide +kernel

private def box27686_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram57_left.bind (run row27686Orientation.signs 14 0x90839873807387a1974087a39741a34140314371437575a154a1a471))).map Grid.toRows)
private def box27686_15_gram58_run0 : Option (Grid 12) := box27686_15_gram58_run0Rows.map Grid.ofRows
private theorem box27686_15_gram58_run0_eq : (box27686_15_gram57_left.bind (run row27686Orientation.signs 14 0x90839873807387a1974087a39741a34140314371437575a154a1a471)) = box27686_15_gram58_run0 := by decide +kernel

private theorem box27686_15_gram58_run : box27686_15_gram57_left.bind (run row27686Orientation.signs 14 0x90839873807387a1974087a39741a34140314371437575a154a1a471) = box27686_15_gram58_run0 :=
  box27686_15_gram58_run0_eq

def box27686_15_gram58 : Tree 12 := .close 14 0x90839873807387a1974087a39741a34140314371437575a154a1a471
private theorem box27686_15_gram58_checked : box27686_15_gram58.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram57_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram58_run (by decide +kernel)

private def box27686_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram57_right.bind (run row27686Orientation.signs 14 0x90839873807387a1974087a39741a34191434371437575a154a1a471))).map Grid.toRows)
private def box27686_15_gram59_run0 : Option (Grid 12) := box27686_15_gram59_run0Rows.map Grid.ofRows
private theorem box27686_15_gram59_run0_eq : (box27686_15_gram57_right.bind (run row27686Orientation.signs 14 0x90839873807387a1974087a39741a34191434371437575a154a1a471)) = box27686_15_gram59_run0 := by decide +kernel

private theorem box27686_15_gram59_run : box27686_15_gram57_right.bind (run row27686Orientation.signs 14 0x90839873807387a1974087a39741a34191434371437575a154a1a471) = box27686_15_gram59_run0 :=
  box27686_15_gram59_run0_eq

def box27686_15_gram59 : Tree 12 := .close 14 0x90839873807387a1974087a39741a34191434371437575a154a1a471
private theorem box27686_15_gram59_checked : box27686_15_gram59.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram57_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram59_run (by decide +kernel)

def box27686_15_gram57 : Tree 12 := .split 1 0x7031 1 10 (44820424855727) box27686_15_gram58 box27686_15_gram59
private theorem box27686_15_gram57_checked : box27686_15_gram57.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram53_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram57_run box27686_15_gram57_left_eq box27686_15_gram57_right_eq box27686_15_gram58_checked box27686_15_gram59_checked

def box27686_15_gram53 : Tree 12 := .split 0 0x0 1 7 (-137347822306155) box27686_15_gram54 box27686_15_gram57
private theorem box27686_15_gram53_checked : box27686_15_gram53.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram52_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram53_run box27686_15_gram53_left_eq box27686_15_gram53_right_eq box27686_15_gram54_checked box27686_15_gram57_checked

private def box27686_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram52_right.bind (run row27686Orientation.signs 1 0x7653))).map Grid.toRows)
private def box27686_15_gram60_run0 : Option (Grid 12) := box27686_15_gram60_run0Rows.map Grid.ofRows
private theorem box27686_15_gram60_run0_eq : (box27686_15_gram52_right.bind (run row27686Orientation.signs 1 0x7653)) = box27686_15_gram60_run0 := by decide +kernel

private theorem box27686_15_gram60_run : box27686_15_gram52_right.bind (run row27686Orientation.signs 1 0x7653) = box27686_15_gram60_run0 :=
  box27686_15_gram60_run0_eq

private def box27686_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram60_run0 0 0 1 7 (-137347822306155) false).map Grid.toRows)
private def box27686_15_gram60_left : Option (Grid 12) := box27686_15_gram60_leftRows.map Grid.ofRows
private theorem box27686_15_gram60_left_eq : splitChild? row27686Orientation.signs box27686_15_gram60_run0 0 0 1 7 (-137347822306155) false = box27686_15_gram60_left := by decide +kernel

private def box27686_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram60_run0 0 0 1 7 (-137347822306155) true).map Grid.toRows)
private def box27686_15_gram60_right : Option (Grid 12) := box27686_15_gram60_rightRows.map Grid.ofRows
private theorem box27686_15_gram60_right_eq : splitChild? row27686Orientation.signs box27686_15_gram60_run0 0 0 1 7 (-137347822306155) true = box27686_15_gram60_right := by decide +kernel

private def box27686_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram60_left.bind (run row27686Orientation.signs 18 0x917363709740765343719541437021306320321021a7607275a1a4715471327197417031))).map Grid.toRows)
private def box27686_15_gram61_run0 : Option (Grid 12) := box27686_15_gram61_run0Rows.map Grid.ofRows
private theorem box27686_15_gram61_run0_eq : (box27686_15_gram60_left.bind (run row27686Orientation.signs 18 0x917363709740765343719541437021306320321021a7607275a1a4715471327197417031)) = box27686_15_gram61_run0 := by decide +kernel

private theorem box27686_15_gram61_run : box27686_15_gram60_left.bind (run row27686Orientation.signs 18 0x917363709740765343719541437021306320321021a7607275a1a4715471327197417031) = box27686_15_gram61_run0 :=
  box27686_15_gram61_run0_eq

private def box27686_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram61_run0 0 0 1 10 (44820424855727) false).map Grid.toRows)
private def box27686_15_gram61_left : Option (Grid 12) := box27686_15_gram61_leftRows.map Grid.ofRows
private theorem box27686_15_gram61_left_eq : splitChild? row27686Orientation.signs box27686_15_gram61_run0 0 0 1 10 (44820424855727) false = box27686_15_gram61_left := by decide +kernel

private def box27686_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram61_run0 0 0 1 10 (44820424855727) true).map Grid.toRows)
private def box27686_15_gram61_right : Option (Grid 12) := box27686_15_gram61_rightRows.map Grid.ofRows
private theorem box27686_15_gram61_right_eq : splitChild? row27686Orientation.signs box27686_15_gram61_run0 0 0 1 10 (44820424855727) true = box27686_15_gram61_right := by decide +kernel

private def box27686_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram61_left.bind (run row27686Orientation.signs 32 0x9084849380739852873284a182a1a4714371a2517031321021a79276827684a571a587a39673957392737563765386a1a251a34153418521637082a752a721a761a5a67563756173765385a175a154a1a471a271a251))).map Grid.toRows)
private def box27686_15_gram62_run0 : Option (Grid 12) := box27686_15_gram62_run0Rows.map Grid.ofRows
private theorem box27686_15_gram62_run0_eq : (box27686_15_gram61_left.bind (run row27686Orientation.signs 32 0x9084849380739852873284a182a1a4714371a2517031321021a79276827684a571a587a39673957392737563765386a1a251a34153418521637082a752a721a761a5a67563756173765385a175a154a1a471a271a251)) = box27686_15_gram62_run0 := by decide +kernel

private def box27686_15_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram62_run0.bind (run row27686Orientation.signs 11 0x9084849380739852873284a182a1a4714371a2517031))).map Grid.toRows)
private def box27686_15_gram62_run32 : Option (Grid 12) := box27686_15_gram62_run32Rows.map Grid.ofRows
private theorem box27686_15_gram62_run32_eq : (box27686_15_gram62_run0.bind (run row27686Orientation.signs 11 0x9084849380739852873284a182a1a4714371a2517031)) = box27686_15_gram62_run32 := by decide +kernel

private theorem box27686_15_gram62_run : box27686_15_gram61_left.bind (run row27686Orientation.signs 43 0x9084849380739852873284a182a1a4714371a2517031321021a79276827684a571a587a39673957392737563765386a1a251a34153418521637082a752a721a761a5a67563756173765385a175a154a1a471a271a251) = box27686_15_gram62_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x9084849380739852873284a182a1a4714371a2517031321021a79276827684a571a587a39673957392737563765386a1a251a34153418521637082a752a721a761a5a67563756173765385a175a154a1a471a271a251 box27686_15_gram62_run0_eq (box27686_15_gram62_run32_eq)

def box27686_15_gram62 : Tree 12 := .close 43 0x9084849380739852873284a182a1a4714371a2517031321021a79276827684a571a587a39673957392737563765386a1a251a34153418521637082a752a721a761a5a67563756173765385a175a154a1a471a271a251
private theorem box27686_15_gram62_checked : box27686_15_gram62.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram61_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram62_run (by decide +kernel)

private def box27686_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram61_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_15_gram63_run0 : Option (Grid 12) := box27686_15_gram63_run0Rows.map Grid.ofRows
private theorem box27686_15_gram63_run0_eq : (box27686_15_gram61_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_15_gram63_run0 := by decide +kernel

private theorem box27686_15_gram63_run : box27686_15_gram61_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_15_gram63_run0 :=
  box27686_15_gram63_run0_eq

def box27686_15_gram63 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_15_gram63_checked : box27686_15_gram63.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram61_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram63_run (by decide +kernel)

def box27686_15_gram61 : Tree 12 := .split 18 0x917363709740765343719541437021306320321021a7607275a1a4715471327197417031 1 10 (44820424855727) box27686_15_gram62 box27686_15_gram63
private theorem box27686_15_gram61_checked : box27686_15_gram61.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram60_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram61_run box27686_15_gram61_left_eq box27686_15_gram61_right_eq box27686_15_gram62_checked box27686_15_gram63_checked

private def box27686_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram60_right.bind (run row27686Orientation.signs 3 0x547197417031))).map Grid.toRows)
private def box27686_15_gram64_run0 : Option (Grid 12) := box27686_15_gram64_run0Rows.map Grid.ofRows
private theorem box27686_15_gram64_run0_eq : (box27686_15_gram60_right.bind (run row27686Orientation.signs 3 0x547197417031)) = box27686_15_gram64_run0 := by decide +kernel

private theorem box27686_15_gram64_run : box27686_15_gram60_right.bind (run row27686Orientation.signs 3 0x547197417031) = box27686_15_gram64_run0 :=
  box27686_15_gram64_run0_eq

private def box27686_15_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram64_run0 0 0 1 10 (44820424855727) false).map Grid.toRows)
private def box27686_15_gram64_left : Option (Grid 12) := box27686_15_gram64_leftRows.map Grid.ofRows
private theorem box27686_15_gram64_left_eq : splitChild? row27686Orientation.signs box27686_15_gram64_run0 0 0 1 10 (44820424855727) false = box27686_15_gram64_left := by decide +kernel

private def box27686_15_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram64_run0 0 0 1 10 (44820424855727) true).map Grid.toRows)
private def box27686_15_gram64_right : Option (Grid 12) := box27686_15_gram64_rightRows.map Grid.ofRows
private theorem box27686_15_gram64_right_eq : splitChild? row27686Orientation.signs box27686_15_gram64_run0 0 0 1 10 (44820424855727) true = box27686_15_gram64_right := by decide +kernel

private def box27686_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram64_left.bind (run row27686Orientation.signs 3 0x437575a154a1))).map Grid.toRows)
private def box27686_15_gram65_run0 : Option (Grid 12) := box27686_15_gram65_run0Rows.map Grid.ofRows
private theorem box27686_15_gram65_run0_eq : (box27686_15_gram64_left.bind (run row27686Orientation.signs 3 0x437575a154a1)) = box27686_15_gram65_run0 := by decide +kernel

private theorem box27686_15_gram65_run : box27686_15_gram64_left.bind (run row27686Orientation.signs 3 0x437575a154a1) = box27686_15_gram65_run0 :=
  box27686_15_gram65_run0_eq

private def box27686_15_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram65_run0 0 0 3 7 (3565060736462) false).map Grid.toRows)
private def box27686_15_gram65_left : Option (Grid 12) := box27686_15_gram65_leftRows.map Grid.ofRows
private theorem box27686_15_gram65_left_eq : splitChild? row27686Orientation.signs box27686_15_gram65_run0 0 0 3 7 (3565060736462) false = box27686_15_gram65_left := by decide +kernel

private def box27686_15_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram65_run0 0 0 3 7 (3565060736462) true).map Grid.toRows)
private def box27686_15_gram65_right : Option (Grid 12) := box27686_15_gram65_rightRows.map Grid.ofRows
private theorem box27686_15_gram65_right_eq : splitChild? row27686Orientation.signs box27686_15_gram65_run0 0 0 3 7 (3565060736462) true = box27686_15_gram65_right := by decide +kernel

private def box27686_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram65_left.bind (run row27686Orientation.signs 12 0x987387a19871974087a3a3414031914343714375a3717031))).map Grid.toRows)
private def box27686_15_gram66_run0 : Option (Grid 12) := box27686_15_gram66_run0Rows.map Grid.ofRows
private theorem box27686_15_gram66_run0_eq : (box27686_15_gram65_left.bind (run row27686Orientation.signs 12 0x987387a19871974087a3a3414031914343714375a3717031)) = box27686_15_gram66_run0 := by decide +kernel

private theorem box27686_15_gram66_run : box27686_15_gram65_left.bind (run row27686Orientation.signs 12 0x987387a19871974087a3a3414031914343714375a3717031) = box27686_15_gram66_run0 :=
  box27686_15_gram66_run0_eq

def box27686_15_gram66 : Tree 12 := .close 12 0x987387a19871974087a3a3414031914343714375a3717031
private theorem box27686_15_gram66_checked : box27686_15_gram66.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram65_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram66_run (by decide +kernel)

private def box27686_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram65_right.bind (run row27686Orientation.signs 11 0x987387a19871974087a39173a34143714370a3717031))).map Grid.toRows)
private def box27686_15_gram67_run0 : Option (Grid 12) := box27686_15_gram67_run0Rows.map Grid.ofRows
private theorem box27686_15_gram67_run0_eq : (box27686_15_gram65_right.bind (run row27686Orientation.signs 11 0x987387a19871974087a39173a34143714370a3717031)) = box27686_15_gram67_run0 := by decide +kernel

private theorem box27686_15_gram67_run : box27686_15_gram65_right.bind (run row27686Orientation.signs 11 0x987387a19871974087a39173a34143714370a3717031) = box27686_15_gram67_run0 :=
  box27686_15_gram67_run0_eq

def box27686_15_gram67 : Tree 12 := .close 11 0x987387a19871974087a39173a34143714370a3717031
private theorem box27686_15_gram67_checked : box27686_15_gram67.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram65_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram67_run (by decide +kernel)

def box27686_15_gram65 : Tree 12 := .split 3 0x437575a154a1 3 7 (3565060736462) box27686_15_gram66 box27686_15_gram67
private theorem box27686_15_gram65_checked : box27686_15_gram65.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram64_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram65_run box27686_15_gram65_left_eq box27686_15_gram65_right_eq box27686_15_gram66_checked box27686_15_gram67_checked

private def box27686_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram64_right.bind (run row27686Orientation.signs 13 0x90839873807387a1974087a39741a34191434371435154a1a471))).map Grid.toRows)
private def box27686_15_gram68_run0 : Option (Grid 12) := box27686_15_gram68_run0Rows.map Grid.ofRows
private theorem box27686_15_gram68_run0_eq : (box27686_15_gram64_right.bind (run row27686Orientation.signs 13 0x90839873807387a1974087a39741a34191434371435154a1a471)) = box27686_15_gram68_run0 := by decide +kernel

private theorem box27686_15_gram68_run : box27686_15_gram64_right.bind (run row27686Orientation.signs 13 0x90839873807387a1974087a39741a34191434371435154a1a471) = box27686_15_gram68_run0 :=
  box27686_15_gram68_run0_eq

def box27686_15_gram68 : Tree 12 := .close 13 0x90839873807387a1974087a39741a34191434371435154a1a471
private theorem box27686_15_gram68_checked : box27686_15_gram68.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram64_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram68_run (by decide +kernel)

def box27686_15_gram64 : Tree 12 := .split 3 0x547197417031 1 10 (44820424855727) box27686_15_gram65 box27686_15_gram68
private theorem box27686_15_gram64_checked : box27686_15_gram64.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram60_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram64_run box27686_15_gram64_left_eq box27686_15_gram64_right_eq box27686_15_gram65_checked box27686_15_gram68_checked

def box27686_15_gram60 : Tree 12 := .split 1 0x7653 1 7 (-137347822306155) box27686_15_gram61 box27686_15_gram64
private theorem box27686_15_gram60_checked : box27686_15_gram60.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram52_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram60_run box27686_15_gram60_left_eq box27686_15_gram60_right_eq box27686_15_gram61_checked box27686_15_gram64_checked

def box27686_15_gram52 : Tree 12 := .split 1 0x75a1 3 7 (-8386604537509) box27686_15_gram53 box27686_15_gram60
private theorem box27686_15_gram52_checked : box27686_15_gram52.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram51_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram52_run box27686_15_gram52_left_eq box27686_15_gram52_right_eq box27686_15_gram53_checked box27686_15_gram60_checked

private theorem box27686_15_gram69_run : box27686_15_gram51_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram51_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram51_right

private def box27686_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram51_right 0 0 3 7 (-8386604537509) false).map Grid.toRows)
private def box27686_15_gram69_left : Option (Grid 12) := box27686_15_gram69_leftRows.map Grid.ofRows
private theorem box27686_15_gram69_left_eq : splitChild? row27686Orientation.signs box27686_15_gram51_right 0 0 3 7 (-8386604537509) false = box27686_15_gram69_left := by decide +kernel

private def box27686_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram51_right 0 0 3 7 (-8386604537509) true).map Grid.toRows)
private def box27686_15_gram69_right : Option (Grid 12) := box27686_15_gram69_rightRows.map Grid.ofRows
private theorem box27686_15_gram69_right_eq : splitChild? row27686Orientation.signs box27686_15_gram51_right 0 0 3 7 (-8386604537509) true = box27686_15_gram69_right := by decide +kernel

private theorem box27686_15_gram70_run : box27686_15_gram69_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram69_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram69_left

private def box27686_15_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram69_left 0 0 1 7 (-137347822306155) false).map Grid.toRows)
private def box27686_15_gram70_left : Option (Grid 12) := box27686_15_gram70_leftRows.map Grid.ofRows
private theorem box27686_15_gram70_left_eq : splitChild? row27686Orientation.signs box27686_15_gram69_left 0 0 1 7 (-137347822306155) false = box27686_15_gram70_left := by decide +kernel

private def box27686_15_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram69_left 0 0 1 7 (-137347822306155) true).map Grid.toRows)
private def box27686_15_gram70_right : Option (Grid 12) := box27686_15_gram70_rightRows.map Grid.ofRows
private theorem box27686_15_gram70_right_eq : splitChild? row27686Orientation.signs box27686_15_gram69_left 0 0 1 7 (-137347822306155) true = box27686_15_gram70_right := by decide +kernel

private def box27686_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram70_left.bind (run row27686Orientation.signs 14 0x9740809198314031a9749173907343714351974054a1a47197417031))).map Grid.toRows)
private def box27686_15_gram71_run0 : Option (Grid 12) := box27686_15_gram71_run0Rows.map Grid.ofRows
private theorem box27686_15_gram71_run0_eq : (box27686_15_gram70_left.bind (run row27686Orientation.signs 14 0x9740809198314031a9749173907343714351974054a1a47197417031)) = box27686_15_gram71_run0 := by decide +kernel

private theorem box27686_15_gram71_run : box27686_15_gram70_left.bind (run row27686Orientation.signs 14 0x9740809198314031a9749173907343714351974054a1a47197417031) = box27686_15_gram71_run0 :=
  box27686_15_gram71_run0_eq

private def box27686_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram71_run0 0 0 1 10 (91084123580941) false).map Grid.toRows)
private def box27686_15_gram71_left : Option (Grid 12) := box27686_15_gram71_leftRows.map Grid.ofRows
private theorem box27686_15_gram71_left_eq : splitChild? row27686Orientation.signs box27686_15_gram71_run0 0 0 1 10 (91084123580941) false = box27686_15_gram71_left := by decide +kernel

private def box27686_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram71_run0 0 0 1 10 (91084123580941) true).map Grid.toRows)
private def box27686_15_gram71_right : Option (Grid 12) := box27686_15_gram71_rightRows.map Grid.ofRows
private theorem box27686_15_gram71_right_eq : splitChild? row27686Orientation.signs box27686_15_gram71_run0 0 0 1 10 (91084123580941) true = box27686_15_gram71_right := by decide +kernel

private def box27686_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram71_left.bind (run row27686Orientation.signs 9 0xa19791a4a983987087a380a3a083a341a041))).map Grid.toRows)
private def box27686_15_gram72_run0 : Option (Grid 12) := box27686_15_gram72_run0Rows.map Grid.ofRows
private theorem box27686_15_gram72_run0_eq : (box27686_15_gram71_left.bind (run row27686Orientation.signs 9 0xa19791a4a983987087a380a3a083a341a041)) = box27686_15_gram72_run0 := by decide +kernel

private theorem box27686_15_gram72_run : box27686_15_gram71_left.bind (run row27686Orientation.signs 9 0xa19791a4a983987087a380a3a083a341a041) = box27686_15_gram72_run0 :=
  box27686_15_gram72_run0_eq

def box27686_15_gram72 : Tree 12 := .close 9 0xa19791a4a983987087a380a3a083a341a041
private theorem box27686_15_gram72_checked : box27686_15_gram72.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram71_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram72_run (by decide +kernel)

private def box27686_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram71_right.bind (run row27686Orientation.signs 17 0xa09790a4a094a983a341a4909870a94087a380a3a983a051a341a041504154a1a471))).map Grid.toRows)
private def box27686_15_gram73_run0 : Option (Grid 12) := box27686_15_gram73_run0Rows.map Grid.ofRows
private theorem box27686_15_gram73_run0_eq : (box27686_15_gram71_right.bind (run row27686Orientation.signs 17 0xa09790a4a094a983a341a4909870a94087a380a3a983a051a341a041504154a1a471)) = box27686_15_gram73_run0 := by decide +kernel

private theorem box27686_15_gram73_run : box27686_15_gram71_right.bind (run row27686Orientation.signs 17 0xa09790a4a094a983a341a4909870a94087a380a3a983a051a341a041504154a1a471) = box27686_15_gram73_run0 :=
  box27686_15_gram73_run0_eq

def box27686_15_gram73 : Tree 12 := .close 17 0xa09790a4a094a983a341a4909870a94087a380a3a983a051a341a041504154a1a471
private theorem box27686_15_gram73_checked : box27686_15_gram73.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram71_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram73_run (by decide +kernel)

def box27686_15_gram71 : Tree 12 := .split 14 0x9740809198314031a9749173907343714351974054a1a47197417031 1 10 (91084123580941) box27686_15_gram72 box27686_15_gram73
private theorem box27686_15_gram71_checked : box27686_15_gram71.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram70_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram71_run box27686_15_gram71_left_eq box27686_15_gram71_right_eq box27686_15_gram72_checked box27686_15_gram73_checked

private def box27686_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram70_right.bind (run row27686Orientation.signs 13 0x809191739740914040314371a941437575a154a1a47197417031))).map Grid.toRows)
private def box27686_15_gram74_run0 : Option (Grid 12) := box27686_15_gram74_run0Rows.map Grid.ofRows
private theorem box27686_15_gram74_run0_eq : (box27686_15_gram70_right.bind (run row27686Orientation.signs 13 0x809191739740914040314371a941437575a154a1a47197417031)) = box27686_15_gram74_run0 := by decide +kernel

private theorem box27686_15_gram74_run : box27686_15_gram70_right.bind (run row27686Orientation.signs 13 0x809191739740914040314371a941437575a154a1a47197417031) = box27686_15_gram74_run0 :=
  box27686_15_gram74_run0_eq

private def box27686_15_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram74_run0 0 0 1 10 (91084123580941) false).map Grid.toRows)
private def box27686_15_gram74_left : Option (Grid 12) := box27686_15_gram74_leftRows.map Grid.ofRows
private theorem box27686_15_gram74_left_eq : splitChild? row27686Orientation.signs box27686_15_gram74_run0 0 0 1 10 (91084123580941) false = box27686_15_gram74_left := by decide +kernel

private def box27686_15_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram74_run0 0 0 1 10 (91084123580941) true).map Grid.toRows)
private def box27686_15_gram74_right : Option (Grid 12) := box27686_15_gram74_rightRows.map Grid.ofRows
private theorem box27686_15_gram74_right_eq : splitChild? row27686Orientation.signs box27686_15_gram74_run0 0 0 1 10 (91084123580941) true = box27686_15_gram74_right := by decide +kernel

private def box27686_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram74_left.bind (run row27686Orientation.signs 14 0x8741849081908470981084a7917484939783807387a1987187a3a341))).map Grid.toRows)
private def box27686_15_gram75_run0 : Option (Grid 12) := box27686_15_gram75_run0Rows.map Grid.ofRows
private theorem box27686_15_gram75_run0_eq : (box27686_15_gram74_left.bind (run row27686Orientation.signs 14 0x8741849081908470981084a7917484939783807387a1987187a3a341)) = box27686_15_gram75_run0 := by decide +kernel

private theorem box27686_15_gram75_run : box27686_15_gram74_left.bind (run row27686Orientation.signs 14 0x8741849081908470981084a7917484939783807387a1987187a3a341) = box27686_15_gram75_run0 :=
  box27686_15_gram75_run0_eq

def box27686_15_gram75 : Tree 12 := .close 14 0x8741849081908470981084a7917484939783807387a1987187a3a341
private theorem box27686_15_gram75_checked : box27686_15_gram75.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram74_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram75_run (by decide +kernel)

private def box27686_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram74_right.bind (run row27686Orientation.signs 3 0xa341a041a471))).map Grid.toRows)
private def box27686_15_gram76_run0 : Option (Grid 12) := box27686_15_gram76_run0Rows.map Grid.ofRows
private theorem box27686_15_gram76_run0_eq : (box27686_15_gram74_right.bind (run row27686Orientation.signs 3 0xa341a041a471)) = box27686_15_gram76_run0 := by decide +kernel

private theorem box27686_15_gram76_run : box27686_15_gram74_right.bind (run row27686Orientation.signs 3 0xa341a041a471) = box27686_15_gram76_run0 :=
  box27686_15_gram76_run0_eq

private def box27686_15_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram76_run0 0 0 3 7 (-20338269811481) false).map Grid.toRows)
private def box27686_15_gram76_left : Option (Grid 12) := box27686_15_gram76_leftRows.map Grid.ofRows
private theorem box27686_15_gram76_left_eq : splitChild? row27686Orientation.signs box27686_15_gram76_run0 0 0 3 7 (-20338269811481) false = box27686_15_gram76_left := by decide +kernel

private def box27686_15_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram76_run0 0 0 3 7 (-20338269811481) true).map Grid.toRows)
private def box27686_15_gram76_right : Option (Grid 12) := box27686_15_gram76_rightRows.map Grid.ofRows
private theorem box27686_15_gram76_right_eq : splitChild? row27686Orientation.signs box27686_15_gram76_run0 0 0 3 7 (-20338269811481) true = box27686_15_gram76_right := by decide +kernel

private def box27686_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram76_left.bind (run row27686Orientation.signs 10 0x81748493987387a19871974087a3a37143717031))).map Grid.toRows)
private def box27686_15_gram77_run0 : Option (Grid 12) := box27686_15_gram77_run0Rows.map Grid.ofRows
private theorem box27686_15_gram77_run0_eq : (box27686_15_gram76_left.bind (run row27686Orientation.signs 10 0x81748493987387a19871974087a3a37143717031)) = box27686_15_gram77_run0 := by decide +kernel

private theorem box27686_15_gram77_run : box27686_15_gram76_left.bind (run row27686Orientation.signs 10 0x81748493987387a19871974087a3a37143717031) = box27686_15_gram77_run0 :=
  box27686_15_gram77_run0_eq

def box27686_15_gram77 : Tree 12 := .close 10 0x81748493987387a19871974087a3a37143717031
private theorem box27686_15_gram77_checked : box27686_15_gram77.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram76_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram77_run (by decide +kernel)

private def box27686_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram76_right.bind (run row27686Orientation.signs 17 0x319491749783987387a1987187a3a341a490a940a983a08390739871974087a37031))).map Grid.toRows)
private def box27686_15_gram78_run0 : Option (Grid 12) := box27686_15_gram78_run0Rows.map Grid.ofRows
private theorem box27686_15_gram78_run0_eq : (box27686_15_gram76_right.bind (run row27686Orientation.signs 17 0x319491749783987387a1987187a3a341a490a940a983a08390739871974087a37031)) = box27686_15_gram78_run0 := by decide +kernel

private theorem box27686_15_gram78_run : box27686_15_gram76_right.bind (run row27686Orientation.signs 17 0x319491749783987387a1987187a3a341a490a940a983a08390739871974087a37031) = box27686_15_gram78_run0 :=
  box27686_15_gram78_run0_eq

def box27686_15_gram78 : Tree 12 := .close 17 0x319491749783987387a1987187a3a341a490a940a983a08390739871974087a37031
private theorem box27686_15_gram78_checked : box27686_15_gram78.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram76_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram78_run (by decide +kernel)

def box27686_15_gram76 : Tree 12 := .split 3 0xa341a041a471 3 7 (-20338269811481) box27686_15_gram77 box27686_15_gram78
private theorem box27686_15_gram76_checked : box27686_15_gram76.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram74_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram76_run box27686_15_gram76_left_eq box27686_15_gram76_right_eq box27686_15_gram77_checked box27686_15_gram78_checked

def box27686_15_gram74 : Tree 12 := .split 13 0x809191739740914040314371a941437575a154a1a47197417031 1 10 (91084123580941) box27686_15_gram75 box27686_15_gram76
private theorem box27686_15_gram74_checked : box27686_15_gram74.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram70_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram74_run box27686_15_gram74_left_eq box27686_15_gram74_right_eq box27686_15_gram75_checked box27686_15_gram76_checked

def box27686_15_gram70 : Tree 12 := .split 0 0x0 1 7 (-137347822306155) box27686_15_gram71 box27686_15_gram74
private theorem box27686_15_gram70_checked : box27686_15_gram70.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram69_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram70_run box27686_15_gram70_left_eq box27686_15_gram70_right_eq box27686_15_gram71_checked box27686_15_gram74_checked

private theorem box27686_15_gram79_run : box27686_15_gram69_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram69_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram69_right

private def box27686_15_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram69_right 0 0 1 7 (-137347822306155) false).map Grid.toRows)
private def box27686_15_gram79_left : Option (Grid 12) := box27686_15_gram79_leftRows.map Grid.ofRows
private theorem box27686_15_gram79_left_eq : splitChild? row27686Orientation.signs box27686_15_gram69_right 0 0 1 7 (-137347822306155) false = box27686_15_gram79_left := by decide +kernel

private def box27686_15_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram69_right 0 0 1 7 (-137347822306155) true).map Grid.toRows)
private def box27686_15_gram79_right : Option (Grid 12) := box27686_15_gram79_rightRows.map Grid.ofRows
private theorem box27686_15_gram79_right_eq : splitChild? row27686Orientation.signs box27686_15_gram69_right 0 0 1 7 (-137347822306155) true = box27686_15_gram79_right := by decide +kernel

private def box27686_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram79_left.bind (run row27686Orientation.signs 10 0x91739740907397404371a9414370a47197417031))).map Grid.toRows)
private def box27686_15_gram80_run0 : Option (Grid 12) := box27686_15_gram80_run0Rows.map Grid.ofRows
private theorem box27686_15_gram80_run0_eq : (box27686_15_gram79_left.bind (run row27686Orientation.signs 10 0x91739740907397404371a9414370a47197417031)) = box27686_15_gram80_run0 := by decide +kernel

private theorem box27686_15_gram80_run : box27686_15_gram79_left.bind (run row27686Orientation.signs 10 0x91739740907397404371a9414370a47197417031) = box27686_15_gram80_run0 :=
  box27686_15_gram80_run0_eq

private def box27686_15_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram80_run0 0 0 1 10 (91084123580941) false).map Grid.toRows)
private def box27686_15_gram80_left : Option (Grid 12) := box27686_15_gram80_leftRows.map Grid.ofRows
private theorem box27686_15_gram80_left_eq : splitChild? row27686Orientation.signs box27686_15_gram80_run0 0 0 1 10 (91084123580941) false = box27686_15_gram80_left := by decide +kernel

private def box27686_15_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram80_run0 0 0 1 10 (91084123580941) true).map Grid.toRows)
private def box27686_15_gram80_right : Option (Grid 12) := box27686_15_gram80_rightRows.map Grid.ofRows
private theorem box27686_15_gram80_right_eq : splitChild? row27686Orientation.signs box27686_15_gram80_run0 0 0 1 10 (91084123580941) true = box27686_15_gram80_right := by decide +kernel

private def box27686_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram80_left.bind (run row27686Orientation.signs 10 0xa19791a4a9839871a341a94087a3a073a471a341))).map Grid.toRows)
private def box27686_15_gram81_run0 : Option (Grid 12) := box27686_15_gram81_run0Rows.map Grid.ofRows
private theorem box27686_15_gram81_run0_eq : (box27686_15_gram80_left.bind (run row27686Orientation.signs 10 0xa19791a4a9839871a341a94087a3a073a471a341)) = box27686_15_gram81_run0 := by decide +kernel

private theorem box27686_15_gram81_run : box27686_15_gram80_left.bind (run row27686Orientation.signs 10 0xa19791a4a9839871a341a94087a3a073a471a341) = box27686_15_gram81_run0 :=
  box27686_15_gram81_run0_eq

def box27686_15_gram81 : Tree 12 := .close 10 0xa19791a4a9839871a341a94087a3a073a471a341
private theorem box27686_15_gram81_checked : box27686_15_gram81.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram80_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram81_run (by decide +kernel)

private def box27686_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram80_right.bind (run row27686Orientation.signs 6 0xa05187a3507375a1a471a341))).map Grid.toRows)
private def box27686_15_gram82_run0 : Option (Grid 12) := box27686_15_gram82_run0Rows.map Grid.ofRows
private theorem box27686_15_gram82_run0_eq : (box27686_15_gram80_right.bind (run row27686Orientation.signs 6 0xa05187a3507375a1a471a341)) = box27686_15_gram82_run0 := by decide +kernel

private theorem box27686_15_gram82_run : box27686_15_gram80_right.bind (run row27686Orientation.signs 6 0xa05187a3507375a1a471a341) = box27686_15_gram82_run0 :=
  box27686_15_gram82_run0_eq

private def box27686_15_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram82_run0 0 0 3 7 (3565060736462) false).map Grid.toRows)
private def box27686_15_gram82_left : Option (Grid 12) := box27686_15_gram82_leftRows.map Grid.ofRows
private theorem box27686_15_gram82_left_eq : splitChild? row27686Orientation.signs box27686_15_gram82_run0 0 0 3 7 (3565060736462) false = box27686_15_gram82_left := by decide +kernel

private def box27686_15_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram82_run0 0 0 3 7 (3565060736462) true).map Grid.toRows)
private def box27686_15_gram82_right : Option (Grid 12) := box27686_15_gram82_rightRows.map Grid.ofRows
private theorem box27686_15_gram82_right_eq : splitChild? row27686Orientation.signs box27686_15_gram82_run0 0 0 3 7 (3565060736462) true = box27686_15_gram82_right := by decide +kernel

private def box27686_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram82_left.bind (run row27686Orientation.signs 21 0x87a387939873a341a4909870a94073a887a38793a9838073a341a0419870974087a39073807343717031))).map Grid.toRows)
private def box27686_15_gram83_run0 : Option (Grid 12) := box27686_15_gram83_run0Rows.map Grid.ofRows
private theorem box27686_15_gram83_run0_eq : (box27686_15_gram82_left.bind (run row27686Orientation.signs 21 0x87a387939873a341a4909870a94073a887a38793a9838073a341a0419870974087a39073807343717031)) = box27686_15_gram83_run0 := by decide +kernel

private theorem box27686_15_gram83_run : box27686_15_gram82_left.bind (run row27686Orientation.signs 21 0x87a387939873a341a4909870a94073a887a38793a9838073a341a0419870974087a39073807343717031) = box27686_15_gram83_run0 :=
  box27686_15_gram83_run0_eq

def box27686_15_gram83 : Tree 12 := .close 21 0x87a387939873a341a4909870a94073a887a38793a9838073a341a0419870974087a39073807343717031
private theorem box27686_15_gram83_checked : box27686_15_gram83.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram82_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram83_run (by decide +kernel)

private def box27686_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram82_right.bind (run row27686Orientation.signs 11 0xa094a983a073a3414031987097409073807343717031))).map Grid.toRows)
private def box27686_15_gram84_run0 : Option (Grid 12) := box27686_15_gram84_run0Rows.map Grid.ofRows
private theorem box27686_15_gram84_run0_eq : (box27686_15_gram82_right.bind (run row27686Orientation.signs 11 0xa094a983a073a3414031987097409073807343717031)) = box27686_15_gram84_run0 := by decide +kernel

private theorem box27686_15_gram84_run : box27686_15_gram82_right.bind (run row27686Orientation.signs 11 0xa094a983a073a3414031987097409073807343717031) = box27686_15_gram84_run0 :=
  box27686_15_gram84_run0_eq

def box27686_15_gram84 : Tree 12 := .close 11 0xa094a983a073a3414031987097409073807343717031
private theorem box27686_15_gram84_checked : box27686_15_gram84.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram82_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram84_run (by decide +kernel)

def box27686_15_gram82 : Tree 12 := .split 6 0xa05187a3507375a1a471a341 3 7 (3565060736462) box27686_15_gram83 box27686_15_gram84
private theorem box27686_15_gram82_checked : box27686_15_gram82.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram80_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram82_run box27686_15_gram82_left_eq box27686_15_gram82_right_eq box27686_15_gram83_checked box27686_15_gram84_checked

def box27686_15_gram80 : Tree 12 := .split 10 0x91739740907397404371a9414370a47197417031 1 10 (91084123580941) box27686_15_gram81 box27686_15_gram82
private theorem box27686_15_gram80_checked : box27686_15_gram80.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram79_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram80_run box27686_15_gram80_left_eq box27686_15_gram80_right_eq box27686_15_gram81_checked box27686_15_gram82_checked

private def box27686_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram79_right.bind (run row27686Orientation.signs 11 0x9740974140318493914343714351a94154a1a4717031))).map Grid.toRows)
private def box27686_15_gram85_run0 : Option (Grid 12) := box27686_15_gram85_run0Rows.map Grid.ofRows
private theorem box27686_15_gram85_run0_eq : (box27686_15_gram79_right.bind (run row27686Orientation.signs 11 0x9740974140318493914343714351a94154a1a4717031)) = box27686_15_gram85_run0 := by decide +kernel

private theorem box27686_15_gram85_run : box27686_15_gram79_right.bind (run row27686Orientation.signs 11 0x9740974140318493914343714351a94154a1a4717031) = box27686_15_gram85_run0 :=
  box27686_15_gram85_run0_eq

private def box27686_15_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram85_run0 0 0 1 10 (91084123580941) false).map Grid.toRows)
private def box27686_15_gram85_left : Option (Grid 12) := box27686_15_gram85_leftRows.map Grid.ofRows
private theorem box27686_15_gram85_left_eq : splitChild? row27686Orientation.signs box27686_15_gram85_run0 0 0 1 10 (91084123580941) false = box27686_15_gram85_left := by decide +kernel

private def box27686_15_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram85_run0 0 0 1 10 (91084123580941) true).map Grid.toRows)
private def box27686_15_gram85_right : Option (Grid 12) := box27686_15_gram85_rightRows.map Grid.ofRows
private theorem box27686_15_gram85_right_eq : splitChild? row27686Orientation.signs box27686_15_gram85_run0 0 0 1 10 (91084123580941) true = box27686_15_gram85_right := by decide +kernel

private def box27686_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram85_left.bind (run row27686Orientation.signs 8 0x87418490987084a7807387a187a3a341))).map Grid.toRows)
private def box27686_15_gram86_run0 : Option (Grid 12) := box27686_15_gram86_run0Rows.map Grid.ofRows
private theorem box27686_15_gram86_run0_eq : (box27686_15_gram85_left.bind (run row27686Orientation.signs 8 0x87418490987084a7807387a187a3a341)) = box27686_15_gram86_run0 := by decide +kernel

private theorem box27686_15_gram86_run : box27686_15_gram85_left.bind (run row27686Orientation.signs 8 0x87418490987084a7807387a187a3a341) = box27686_15_gram86_run0 :=
  box27686_15_gram86_run0_eq

def box27686_15_gram86 : Tree 12 := .close 8 0x87418490987084a7807387a187a3a341
private theorem box27686_15_gram86_checked : box27686_15_gram86.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram85_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram86_run (by decide +kernel)

private def box27686_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram85_right.bind (run row27686Orientation.signs 3 0xa34175a1a471))).map Grid.toRows)
private def box27686_15_gram87_run0 : Option (Grid 12) := box27686_15_gram87_run0Rows.map Grid.ofRows
private theorem box27686_15_gram87_run0_eq : (box27686_15_gram85_right.bind (run row27686Orientation.signs 3 0xa34175a1a471)) = box27686_15_gram87_run0 := by decide +kernel

private theorem box27686_15_gram87_run : box27686_15_gram85_right.bind (run row27686Orientation.signs 3 0xa34175a1a471) = box27686_15_gram87_run0 :=
  box27686_15_gram87_run0_eq

private def box27686_15_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram87_run0 0 0 3 7 (3565060736462) false).map Grid.toRows)
private def box27686_15_gram87_left : Option (Grid 12) := box27686_15_gram87_leftRows.map Grid.ofRows
private theorem box27686_15_gram87_left_eq : splitChild? row27686Orientation.signs box27686_15_gram87_run0 0 0 3 7 (3565060736462) false = box27686_15_gram87_left := by decide +kernel

private def box27686_15_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram87_run0 0 0 3 7 (3565060736462) true).map Grid.toRows)
private def box27686_15_gram87_right : Option (Grid 12) := box27686_15_gram87_rightRows.map Grid.ofRows
private theorem box27686_15_gram87_right_eq : splitChild? row27686Orientation.signs box27686_15_gram87_run0 0 0 3 7 (3565060736462) true = box27686_15_gram87_right := by decide +kernel

private def box27686_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram87_left.bind (run row27686Orientation.signs 32 0x73a88793a341a490984084a787a387938493a9838073a341a490984084a787a387938493a983a341a490a940984084a787938493a9839073807380919871974087a391739073a051a341a0414031974090735073a37143717031))).map Grid.toRows)
private def box27686_15_gram88_run0 : Option (Grid 12) := box27686_15_gram88_run0Rows.map Grid.ofRows
private theorem box27686_15_gram88_run0_eq : (box27686_15_gram87_left.bind (run row27686Orientation.signs 32 0x73a88793a341a490984084a787a387938493a9838073a341a490984084a787a387938493a983a341a490a940984084a787938493a9839073807380919871974087a391739073a051a341a0414031974090735073a37143717031)) = box27686_15_gram88_run0 := by decide +kernel

private def box27686_15_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram88_run0.bind (run row27686Orientation.signs 13 0x73a88793a341a490984084a787a387938493a9838073a341a490))).map Grid.toRows)
private def box27686_15_gram88_run32 : Option (Grid 12) := box27686_15_gram88_run32Rows.map Grid.ofRows
private theorem box27686_15_gram88_run32_eq : (box27686_15_gram88_run0.bind (run row27686Orientation.signs 13 0x73a88793a341a490984084a787a387938493a9838073a341a490)) = box27686_15_gram88_run32 := by decide +kernel

private theorem box27686_15_gram88_run : box27686_15_gram87_left.bind (run row27686Orientation.signs 45 0x73a88793a341a490984084a787a387938493a9838073a341a490984084a787a387938493a983a341a490a940984084a787938493a9839073807380919871974087a391739073a051a341a0414031974090735073a37143717031) = box27686_15_gram88_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x73a88793a341a490984084a787a387938493a9838073a341a490984084a787a387938493a983a341a490a940984084a787938493a9839073807380919871974087a391739073a051a341a0414031974090735073a37143717031 box27686_15_gram88_run0_eq (box27686_15_gram88_run32_eq)

def box27686_15_gram88 : Tree 12 := .close 45 0x73a88793a341a490984084a787a387938493a9838073a341a490984084a787a387938493a983a341a490a940984084a787938493a9839073807380919871974087a391739073a051a341a0414031974090735073a37143717031
private theorem box27686_15_gram88_checked : box27686_15_gram88.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram87_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram88_run (by decide +kernel)

private def box27686_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram87_right.bind (run row27686Orientation.signs 32 0x80a4a0948493a9839873a07380734371a3417031a490984073a884a787a38793a983a073a341a490984084a787a387938493a983a0738073a341a490a940984084a787938493a9838073984084a78793849390739870974090738073a051974087a3a07390735073a3717031))).map Grid.toRows)
private def box27686_15_gram89_run0 : Option (Grid 12) := box27686_15_gram89_run0Rows.map Grid.ofRows
private theorem box27686_15_gram89_run0_eq : (box27686_15_gram87_right.bind (run row27686Orientation.signs 32 0x80a4a0948493a9839873a07380734371a3417031a490984073a884a787a38793a983a073a341a490984084a787a387938493a983a0738073a341a490a940984084a787938493a9838073984084a78793849390739870974090738073a051974087a3a07390735073a3717031)) = box27686_15_gram89_run0 := by decide +kernel

private def box27686_15_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram89_run0.bind (run row27686Orientation.signs 22 0x80a4a0948493a9839873a07380734371a3417031a490984073a884a787a38793a983a073a341a490984084a7))).map Grid.toRows)
private def box27686_15_gram89_run32 : Option (Grid 12) := box27686_15_gram89_run32Rows.map Grid.ofRows
private theorem box27686_15_gram89_run32_eq : (box27686_15_gram89_run0.bind (run row27686Orientation.signs 22 0x80a4a0948493a9839873a07380734371a3417031a490984073a884a787a38793a983a073a341a490984084a7)) = box27686_15_gram89_run32 := by decide +kernel

private theorem box27686_15_gram89_run : box27686_15_gram87_right.bind (run row27686Orientation.signs 54 0x80a4a0948493a9839873a07380734371a3417031a490984073a884a787a38793a983a073a341a490984084a787a387938493a983a0738073a341a490a940984084a787938493a9838073984084a78793849390739870974090738073a051974087a3a07390735073a3717031) = box27686_15_gram89_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x80a4a0948493a9839873a07380734371a3417031a490984073a884a787a38793a983a073a341a490984084a787a387938493a983a0738073a341a490a940984084a787938493a9838073984084a78793849390739870974090738073a051974087a3a07390735073a3717031 box27686_15_gram89_run0_eq (box27686_15_gram89_run32_eq)

def box27686_15_gram89 : Tree 12 := .close 54 0x80a4a0948493a9839873a07380734371a3417031a490984073a884a787a38793a983a073a341a490984084a787a387938493a983a0738073a341a490a940984084a787938493a9838073984084a78793849390739870974090738073a051974087a3a07390735073a3717031
private theorem box27686_15_gram89_checked : box27686_15_gram89.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram87_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram89_run (by decide +kernel)

def box27686_15_gram87 : Tree 12 := .split 3 0xa34175a1a471 3 7 (3565060736462) box27686_15_gram88 box27686_15_gram89
private theorem box27686_15_gram87_checked : box27686_15_gram87.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram85_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram87_run box27686_15_gram87_left_eq box27686_15_gram87_right_eq box27686_15_gram88_checked box27686_15_gram89_checked

def box27686_15_gram85 : Tree 12 := .split 11 0x9740974140318493914343714351a94154a1a4717031 1 10 (91084123580941) box27686_15_gram86 box27686_15_gram87
private theorem box27686_15_gram85_checked : box27686_15_gram85.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram79_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram85_run box27686_15_gram85_left_eq box27686_15_gram85_right_eq box27686_15_gram86_checked box27686_15_gram87_checked

def box27686_15_gram79 : Tree 12 := .split 0 0x0 1 7 (-137347822306155) box27686_15_gram80 box27686_15_gram85
private theorem box27686_15_gram79_checked : box27686_15_gram79.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram69_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram79_run box27686_15_gram79_left_eq box27686_15_gram79_right_eq box27686_15_gram80_checked box27686_15_gram85_checked

def box27686_15_gram69 : Tree 12 := .split 0 0x0 3 7 (-8386604537509) box27686_15_gram70 box27686_15_gram79
private theorem box27686_15_gram69_checked : box27686_15_gram69.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram51_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram69_run box27686_15_gram69_left_eq box27686_15_gram69_right_eq box27686_15_gram70_checked box27686_15_gram79_checked

def box27686_15_gram51 : Tree 12 := .split 0 0x0 1 10 (67952274218334) box27686_15_gram52 box27686_15_gram69
private theorem box27686_15_gram51_checked : box27686_15_gram51.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram43_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram51_run box27686_15_gram51_left_eq box27686_15_gram51_right_eq box27686_15_gram52_checked box27686_15_gram69_checked

def box27686_15_gram43 : Tree 12 := .split 0 0x0 1 7 (-160479671668762) box27686_15_gram44 box27686_15_gram51
theorem box27686_15_gram43_checked : box27686_15_gram43.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram23_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram43_run box27686_15_gram43_left_eq box27686_15_gram43_right_eq box27686_15_gram44_checked box27686_15_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
