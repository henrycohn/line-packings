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
private theorem box27686_27_gram34_run : box27686_27_gram33_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram33_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram33_left

private def box27686_27_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram33_left 0 0 1 7 (-163777510561231) false).map Grid.toRows)
private def box27686_27_gram34_left : Option (Grid 12) := box27686_27_gram34_leftRows.map Grid.ofRows
private theorem box27686_27_gram34_left_eq : splitChild? row27686Orientation.signs box27686_27_gram33_left 0 0 1 7 (-163777510561231) false = box27686_27_gram34_left := by decide +kernel

private def box27686_27_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram33_left 0 0 1 7 (-163777510561231) true).map Grid.toRows)
private def box27686_27_gram34_right : Option (Grid 12) := box27686_27_gram34_rightRows.map Grid.ofRows
private theorem box27686_27_gram34_right_eq : splitChild? row27686Orientation.signs box27686_27_gram33_left 0 0 1 7 (-163777510561231) true = box27686_27_gram34_right := by decide +kernel

private def box27686_27_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram34_left.bind (run row27686Orientation.signs 12 0x4370435170317130547175a1703175212170974071307041))).map Grid.toRows)
private def box27686_27_gram35_run0 : Option (Grid 12) := box27686_27_gram35_run0Rows.map Grid.ofRows
private theorem box27686_27_gram35_run0_eq : (box27686_27_gram34_left.bind (run row27686Orientation.signs 12 0x4370435170317130547175a1703175212170974071307041)) = box27686_27_gram35_run0 := by decide +kernel

private theorem box27686_27_gram35_run : box27686_27_gram34_left.bind (run row27686Orientation.signs 12 0x4370435170317130547175a1703175212170974071307041) = box27686_27_gram35_run0 :=
  box27686_27_gram35_run0_eq

private def box27686_27_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram35_run0 0 0 1 10 (73412560012546) false).map Grid.toRows)
private def box27686_27_gram35_left : Option (Grid 12) := box27686_27_gram35_leftRows.map Grid.ofRows
private theorem box27686_27_gram35_left_eq : splitChild? row27686Orientation.signs box27686_27_gram35_run0 0 0 1 10 (73412560012546) false = box27686_27_gram35_left := by decide +kernel

private def box27686_27_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram35_run0 0 0 1 10 (73412560012546) true).map Grid.toRows)
private def box27686_27_gram35_right : Option (Grid 12) := box27686_27_gram35_rightRows.map Grid.ofRows
private theorem box27686_27_gram35_right_eq : splitChild? row27686Orientation.signs box27686_27_gram35_run0 0 0 1 10 (73412560012546) true = box27686_27_gram35_right := by decide +kernel

private def box27686_27_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram35_left.bind (run row27686Orientation.signs 3 0xa75275a1a271))).map Grid.toRows)
private def box27686_27_gram36_run0 : Option (Grid 12) := box27686_27_gram36_run0Rows.map Grid.ofRows
private theorem box27686_27_gram36_run0_eq : (box27686_27_gram35_left.bind (run row27686Orientation.signs 3 0xa75275a1a271)) = box27686_27_gram36_run0 := by decide +kernel

private theorem box27686_27_gram36_run : box27686_27_gram35_left.bind (run row27686Orientation.signs 3 0xa75275a1a271) = box27686_27_gram36_run0 :=
  box27686_27_gram36_run0_eq

def box27686_27_gram36 : Tree 12 := .close 3 0xa75275a1a271
private theorem box27686_27_gram36_checked : box27686_27_gram36.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram35_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram36_run (by decide +kernel)

private def box27686_27_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram35_right.bind (run row27686Orientation.signs 32 0x21a790734371a071a2517341a04140317021a4709740713021a790734371a071a2517341a04140317021a4709740713021a74371a071a2517341a04140317021a470713021a74371a071a2517341a04140317021a470713021a74371a071a2517341a04140317021a470713021a791744371a071a2517341a04140317021a470713021a74371a071a2517341a0417021a470713021a7a071a2517341a04140317021a470713021a74371a071a2517021713021a7a25121a7a251a04121a7a974a471a251))).map Grid.toRows)
private def box27686_27_gram37_run0 : Option (Grid 12) := box27686_27_gram37_run0Rows.map Grid.ofRows
private theorem box27686_27_gram37_run0_eq : (box27686_27_gram35_right.bind (run row27686Orientation.signs 32 0x21a790734371a071a2517341a04140317021a4709740713021a790734371a071a2517341a04140317021a4709740713021a74371a071a2517341a04140317021a470713021a74371a071a2517341a04140317021a470713021a74371a071a2517341a04140317021a470713021a791744371a071a2517341a04140317021a470713021a74371a071a2517341a0417021a470713021a7a071a2517341a04140317021a470713021a74371a071a2517021713021a7a25121a7a251a04121a7a974a471a251)) = box27686_27_gram37_run0 := by decide +kernel

private def box27686_27_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram37_run0.bind (run row27686Orientation.signs 32 0x21a790734371a071a2517341a04140317021a4709740713021a790734371a071a2517341a04140317021a4709740713021a74371a071a2517341a04140317021a470713021a74371a071a2517341a04140317021a470713021a74371a071a2517341a04140317021a470713021a791744371a071a2517341a04140317021a470713021a7))).map Grid.toRows)
private def box27686_27_gram37_run32 : Option (Grid 12) := box27686_27_gram37_run32Rows.map Grid.ofRows
private theorem box27686_27_gram37_run32_eq : (box27686_27_gram37_run0.bind (run row27686Orientation.signs 32 0x21a790734371a071a2517341a04140317021a4709740713021a790734371a071a2517341a04140317021a4709740713021a74371a071a2517341a04140317021a470713021a74371a071a2517341a04140317021a470713021a74371a071a2517341a04140317021a470713021a791744371a071a2517341a04140317021a470713021a7)) = box27686_27_gram37_run32 := by decide +kernel

private def box27686_27_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram37_run32.bind (run row27686Orientation.signs 32 0x21a790734371a071a2517341a04140317021a4709740713021a790734371a071a2517341a04140317021a4709740713021a74371a071a2517341a04140317021a4707130))).map Grid.toRows)
private def box27686_27_gram37_run64 : Option (Grid 12) := box27686_27_gram37_run64Rows.map Grid.ofRows
private theorem box27686_27_gram37_run64_eq : (box27686_27_gram37_run32.bind (run row27686Orientation.signs 32 0x21a790734371a071a2517341a04140317021a4709740713021a790734371a071a2517341a04140317021a4709740713021a74371a071a2517341a04140317021a4707130)) = box27686_27_gram37_run64 := by decide +kernel

private def box27686_27_gram37_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram37_run64.bind (run row27686Orientation.signs 2 0x21a79073))).map Grid.toRows)
private def box27686_27_gram37_run96 : Option (Grid 12) := box27686_27_gram37_run96Rows.map Grid.ofRows
private theorem box27686_27_gram37_run96_eq : (box27686_27_gram37_run64.bind (run row27686Orientation.signs 2 0x21a79073)) = box27686_27_gram37_run96 := by decide +kernel

private theorem box27686_27_gram37_run : box27686_27_gram35_right.bind (run row27686Orientation.signs 98 0x21a790734371a071a2517341a04140317021a4709740713021a790734371a071a2517341a04140317021a4709740713021a74371a071a2517341a04140317021a470713021a74371a071a2517341a04140317021a470713021a74371a071a2517341a04140317021a470713021a791744371a071a2517341a04140317021a470713021a74371a071a2517341a0417021a470713021a7a071a2517341a04140317021a470713021a74371a071a2517021713021a7a25121a7a251a04121a7a974a471a251) = box27686_27_gram37_run96 :=
  run_from_eq row27686Orientation.signs 32 66 0x21a790734371a071a2517341a04140317021a4709740713021a790734371a071a2517341a04140317021a4709740713021a74371a071a2517341a04140317021a470713021a74371a071a2517341a04140317021a470713021a74371a071a2517341a04140317021a470713021a791744371a071a2517341a04140317021a470713021a74371a071a2517341a0417021a470713021a7a071a2517341a04140317021a470713021a74371a071a2517021713021a7a25121a7a251a04121a7a974a471a251 box27686_27_gram37_run0_eq (run_from_eq row27686Orientation.signs 32 34 0x21a790734371a071a2517341a04140317021a4709740713021a790734371a071a2517341a04140317021a4709740713021a74371a071a2517341a04140317021a470713021a74371a071a2517341a04140317021a470713021a74371a071a2517341a04140317021a470713021a791744371a071a2517341a04140317021a470713021a7 box27686_27_gram37_run32_eq (run_from_eq row27686Orientation.signs 32 2 0x21a790734371a071a2517341a04140317021a4709740713021a790734371a071a2517341a04140317021a4709740713021a74371a071a2517341a04140317021a4707130 box27686_27_gram37_run64_eq (box27686_27_gram37_run96_eq)))

private def box27686_27_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram37_run96 0 0 1 10 (96003797649717) false).map Grid.toRows)
private def box27686_27_gram37_left : Option (Grid 12) := box27686_27_gram37_leftRows.map Grid.ofRows
private theorem box27686_27_gram37_left_eq : splitChild? row27686Orientation.signs box27686_27_gram37_run96 0 0 1 10 (96003797649717) false = box27686_27_gram37_left := by decide +kernel

private def box27686_27_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram37_run96 0 0 1 10 (96003797649717) true).map Grid.toRows)
private def box27686_27_gram37_right : Option (Grid 12) := box27686_27_gram37_rightRows.map Grid.ofRows
private theorem box27686_27_gram37_right_eq : splitChild? row27686Orientation.signs box27686_27_gram37_run96 0 0 1 10 (96003797649717) true = box27686_27_gram37_right := by decide +kernel

private def box27686_27_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram37_left.bind (run row27686Orientation.signs 32 0x90319140913090a7a9839073a072a071a2517051a34173414031752173215021987097407130321021a787a380a39073807375a1a4714371a071a251a051a3417341403170215021a47097407130))).map Grid.toRows)
private def box27686_27_gram38_run0 : Option (Grid 12) := box27686_27_gram38_run0Rows.map Grid.ofRows
private theorem box27686_27_gram38_run0_eq : (box27686_27_gram37_left.bind (run row27686Orientation.signs 32 0x90319140913090a7a9839073a072a071a2517051a34173414031752173215021987097407130321021a787a380a39073807375a1a4714371a071a251a051a3417341403170215021a47097407130)) = box27686_27_gram38_run0 := by decide +kernel

private def box27686_27_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram38_run0.bind (run row27686Orientation.signs 7 0x90319140913090a7a9839073a072))).map Grid.toRows)
private def box27686_27_gram38_run32 : Option (Grid 12) := box27686_27_gram38_run32Rows.map Grid.ofRows
private theorem box27686_27_gram38_run32_eq : (box27686_27_gram38_run0.bind (run row27686Orientation.signs 7 0x90319140913090a7a9839073a072)) = box27686_27_gram38_run32 := by decide +kernel

private theorem box27686_27_gram38_run : box27686_27_gram37_left.bind (run row27686Orientation.signs 39 0x90319140913090a7a9839073a072a071a2517051a34173414031752173215021987097407130321021a787a380a39073807375a1a4714371a071a251a051a3417341403170215021a47097407130) = box27686_27_gram38_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x90319140913090a7a9839073a072a071a2517051a34173414031752173215021987097407130321021a787a380a39073807375a1a4714371a071a251a051a3417341403170215021a47097407130 box27686_27_gram38_run0_eq (box27686_27_gram38_run32_eq)

def box27686_27_gram38 : Tree 12 := .close 39 0x90319140913090a7a9839073a072a071a2517051a34173414031752173215021987097407130321021a787a380a39073807375a1a4714371a071a251a051a3417341403170215021a47097407130
private theorem box27686_27_gram38_checked : box27686_27_gram38.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram37_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram38_run (by decide +kernel)

private def box27686_27_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram37_right.bind (run row27686Orientation.signs 17 0xa097a094a9839870a470974087a380a390738073a341a0417021a47021a7a251a041))).map Grid.toRows)
private def box27686_27_gram39_run0 : Option (Grid 12) := box27686_27_gram39_run0Rows.map Grid.ofRows
private theorem box27686_27_gram39_run0_eq : (box27686_27_gram37_right.bind (run row27686Orientation.signs 17 0xa097a094a9839870a470974087a380a390738073a341a0417021a47021a7a251a041)) = box27686_27_gram39_run0 := by decide +kernel

private theorem box27686_27_gram39_run : box27686_27_gram37_right.bind (run row27686Orientation.signs 17 0xa097a094a9839870a470974087a380a390738073a341a0417021a47021a7a251a041) = box27686_27_gram39_run0 :=
  box27686_27_gram39_run0_eq

def box27686_27_gram39 : Tree 12 := .close 17 0xa097a094a9839870a470974087a380a390738073a341a0417021a47021a7a251a041
private theorem box27686_27_gram39_checked : box27686_27_gram39.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram37_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram39_run (by decide +kernel)

def box27686_27_gram37 : Tree 12 := .split 98 0x21a790734371a071a2517341a04140317021a4709740713021a790734371a071a2517341a04140317021a4709740713021a74371a071a2517341a04140317021a470713021a74371a071a2517341a04140317021a470713021a74371a071a2517341a04140317021a470713021a791744371a071a2517341a04140317021a470713021a74371a071a2517341a0417021a470713021a7a071a2517341a04140317021a470713021a74371a071a2517021713021a7a25121a7a251a04121a7a974a471a251 1 10 (96003797649717) box27686_27_gram38 box27686_27_gram39
private theorem box27686_27_gram37_checked : box27686_27_gram37.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram35_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram37_run box27686_27_gram37_left_eq box27686_27_gram37_right_eq box27686_27_gram38_checked box27686_27_gram39_checked

def box27686_27_gram35 : Tree 12 := .split 12 0x4370435170317130547175a1703175212170974071307041 1 10 (73412560012546) box27686_27_gram36 box27686_27_gram37
private theorem box27686_27_gram35_checked : box27686_27_gram35.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram34_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram35_run box27686_27_gram35_left_eq box27686_27_gram35_right_eq box27686_27_gram36_checked box27686_27_gram37_checked

private theorem box27686_27_gram40_run : box27686_27_gram34_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram34_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram34_right

private def box27686_27_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram34_right 0 0 1 10 (73412560012546) false).map Grid.toRows)
private def box27686_27_gram40_left : Option (Grid 12) := box27686_27_gram40_leftRows.map Grid.ofRows
private theorem box27686_27_gram40_left_eq : splitChild? row27686Orientation.signs box27686_27_gram34_right 0 0 1 10 (73412560012546) false = box27686_27_gram40_left := by decide +kernel

private def box27686_27_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram34_right 0 0 1 10 (73412560012546) true).map Grid.toRows)
private def box27686_27_gram40_right : Option (Grid 12) := box27686_27_gram40_rightRows.map Grid.ofRows
private theorem box27686_27_gram40_right_eq : splitChild? row27686Orientation.signs box27686_27_gram34_right 0 0 1 10 (73412560012546) true = box27686_27_gram40_right := by decide +kernel

private theorem box27686_27_gram41_run : box27686_27_gram40_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram40_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram40_left

private def box27686_27_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram40_left 0 0 3 7 (-50130100256815) false).map Grid.toRows)
private def box27686_27_gram41_left : Option (Grid 12) := box27686_27_gram41_leftRows.map Grid.ofRows
private theorem box27686_27_gram41_left_eq : splitChild? row27686Orientation.signs box27686_27_gram40_left 0 0 3 7 (-50130100256815) false = box27686_27_gram41_left := by decide +kernel

private def box27686_27_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram40_left 0 0 3 7 (-50130100256815) true).map Grid.toRows)
private def box27686_27_gram41_right : Option (Grid 12) := box27686_27_gram41_rightRows.map Grid.ofRows
private theorem box27686_27_gram41_right_eq : splitChild? row27686Orientation.signs box27686_27_gram40_left 0 0 3 7 (-50130100256815) true = box27686_27_gram41_right := by decide +kernel

private theorem box27686_27_gram42_run : box27686_27_gram41_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram41_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram41_left

private def box27686_27_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram41_left 0 0 1 7 (-141186272924060) false).map Grid.toRows)
private def box27686_27_gram42_left : Option (Grid 12) := box27686_27_gram42_leftRows.map Grid.ofRows
private theorem box27686_27_gram42_left_eq : splitChild? row27686Orientation.signs box27686_27_gram41_left 0 0 1 7 (-141186272924060) false = box27686_27_gram42_left := by decide +kernel

private def box27686_27_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram41_left 0 0 1 7 (-141186272924060) true).map Grid.toRows)
private def box27686_27_gram42_right : Option (Grid 12) := box27686_27_gram42_rightRows.map Grid.ofRows
private theorem box27686_27_gram42_right_eq : splitChild? row27686Orientation.signs box27686_27_gram41_left 0 0 1 7 (-141186272924060) true = box27686_27_gram42_right := by decide +kernel

private def box27686_27_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram42_left.bind (run row27686Orientation.signs 6 0x41734371734143a7a471a371))).map Grid.toRows)
private def box27686_27_gram43_run0 : Option (Grid 12) := box27686_27_gram43_run0Rows.map Grid.ofRows
private theorem box27686_27_gram43_run0_eq : (box27686_27_gram42_left.bind (run row27686Orientation.signs 6 0x41734371734143a7a471a371)) = box27686_27_gram43_run0 := by decide +kernel

private theorem box27686_27_gram43_run : box27686_27_gram42_left.bind (run row27686Orientation.signs 6 0x41734371734143a7a471a371) = box27686_27_gram43_run0 :=
  box27686_27_gram43_run0_eq

def box27686_27_gram43 : Tree 12 := .close 6 0x41734371734143a7a471a371
private theorem box27686_27_gram43_checked : box27686_27_gram43.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram42_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram43_run (by decide +kernel)

private def box27686_27_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram42_right.bind (run row27686Orientation.signs 5 0x7143437143a7a471a371))).map Grid.toRows)
private def box27686_27_gram44_run0 : Option (Grid 12) := box27686_27_gram44_run0Rows.map Grid.ofRows
private theorem box27686_27_gram44_run0_eq : (box27686_27_gram42_right.bind (run row27686Orientation.signs 5 0x7143437143a7a471a371)) = box27686_27_gram44_run0 := by decide +kernel

private theorem box27686_27_gram44_run : box27686_27_gram42_right.bind (run row27686Orientation.signs 5 0x7143437143a7a471a371) = box27686_27_gram44_run0 :=
  box27686_27_gram44_run0_eq

def box27686_27_gram44 : Tree 12 := .close 5 0x7143437143a7a471a371
private theorem box27686_27_gram44_checked : box27686_27_gram44.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram42_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram44_run (by decide +kernel)

def box27686_27_gram42 : Tree 12 := .split 0 0x0 1 7 (-141186272924060) box27686_27_gram43 box27686_27_gram44
private theorem box27686_27_gram42_checked : box27686_27_gram42.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram41_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram42_run box27686_27_gram42_left_eq box27686_27_gram42_right_eq box27686_27_gram43_checked box27686_27_gram44_checked

private theorem box27686_27_gram45_run : box27686_27_gram41_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram41_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram41_right

private def box27686_27_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram41_right 0 0 1 7 (-141186272924060) false).map Grid.toRows)
private def box27686_27_gram45_left : Option (Grid 12) := box27686_27_gram45_leftRows.map Grid.ofRows
private theorem box27686_27_gram45_left_eq : splitChild? row27686Orientation.signs box27686_27_gram41_right 0 0 1 7 (-141186272924060) false = box27686_27_gram45_left := by decide +kernel

private def box27686_27_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram41_right 0 0 1 7 (-141186272924060) true).map Grid.toRows)
private def box27686_27_gram45_right : Option (Grid 12) := box27686_27_gram45_rightRows.map Grid.ofRows
private theorem box27686_27_gram45_right_eq : splitChild? row27686Orientation.signs box27686_27_gram41_right 0 0 1 7 (-141186272924060) true = box27686_27_gram45_right := by decide +kernel

private def box27686_27_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram45_left.bind (run row27686Orientation.signs 22 0x73a887939831914073a88793917373a887939831917397409073a34140314371439191739740a47197417031))).map Grid.toRows)
private def box27686_27_gram46_run0 : Option (Grid 12) := box27686_27_gram46_run0Rows.map Grid.ofRows
private theorem box27686_27_gram46_run0_eq : (box27686_27_gram45_left.bind (run row27686Orientation.signs 22 0x73a887939831914073a88793917373a887939831917397409073a34140314371439191739740a47197417031)) = box27686_27_gram46_run0 := by decide +kernel

private theorem box27686_27_gram46_run : box27686_27_gram45_left.bind (run row27686Orientation.signs 22 0x73a887939831914073a88793917373a887939831917397409073a34140314371439191739740a47197417031) = box27686_27_gram46_run0 :=
  box27686_27_gram46_run0_eq

def box27686_27_gram46 : Tree 12 := .close 22 0x73a887939831914073a88793917373a887939831917397409073a34140314371439191739740a47197417031
private theorem box27686_27_gram46_checked : box27686_27_gram46.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram45_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram46_run (by decide +kernel)

private def box27686_27_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram45_right.bind (run row27686Orientation.signs 2 0xa4717031))).map Grid.toRows)
private def box27686_27_gram47_run0 : Option (Grid 12) := box27686_27_gram47_run0Rows.map Grid.ofRows
private theorem box27686_27_gram47_run0_eq : (box27686_27_gram45_right.bind (run row27686Orientation.signs 2 0xa4717031)) = box27686_27_gram47_run0 := by decide +kernel

private theorem box27686_27_gram47_run : box27686_27_gram45_right.bind (run row27686Orientation.signs 2 0xa4717031) = box27686_27_gram47_run0 :=
  box27686_27_gram47_run0_eq

private def box27686_27_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram47_run0 0 0 1 10 (50821322375375) false).map Grid.toRows)
private def box27686_27_gram47_left : Option (Grid 12) := box27686_27_gram47_leftRows.map Grid.ofRows
private theorem box27686_27_gram47_left_eq : splitChild? row27686Orientation.signs box27686_27_gram47_run0 0 0 1 10 (50821322375375) false = box27686_27_gram47_left := by decide +kernel

private def box27686_27_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram47_run0 0 0 1 10 (50821322375375) true).map Grid.toRows)
private def box27686_27_gram47_right : Option (Grid 12) := box27686_27_gram47_rightRows.map Grid.ofRows
private theorem box27686_27_gram47_right_eq : splitChild? row27686Orientation.signs box27686_27_gram47_run0 0 0 1 10 (50821322375375) true = box27686_27_gram47_right := by decide +kernel

private def box27686_27_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram47_left.bind (run row27686Orientation.signs 19 0x8793987398a187a1974087a3a9839741a34173419831403191434371437575a154a1a471a941))).map Grid.toRows)
private def box27686_27_gram48_run0 : Option (Grid 12) := box27686_27_gram48_run0Rows.map Grid.ofRows
private theorem box27686_27_gram48_run0_eq : (box27686_27_gram47_left.bind (run row27686Orientation.signs 19 0x8793987398a187a1974087a3a9839741a34173419831403191434371437575a154a1a471a941)) = box27686_27_gram48_run0 := by decide +kernel

private theorem box27686_27_gram48_run : box27686_27_gram47_left.bind (run row27686Orientation.signs 19 0x8793987398a187a1974087a3a9839741a34173419831403191434371437575a154a1a471a941) = box27686_27_gram48_run0 :=
  box27686_27_gram48_run0_eq

def box27686_27_gram48 : Tree 12 := .close 19 0x8793987398a187a1974087a3a9839741a34173419831403191434371437575a154a1a471a941
private theorem box27686_27_gram48_checked : box27686_27_gram48.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram47_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram48_run (by decide +kernel)

private def box27686_27_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram47_right.bind (run row27686Orientation.signs 26 0x9873981073a88793807387a198409740843087a380a3849380919741a3417341a04198314031914343714375a07375a154a1a471))).map Grid.toRows)
private def box27686_27_gram49_run0 : Option (Grid 12) := box27686_27_gram49_run0Rows.map Grid.ofRows
private theorem box27686_27_gram49_run0_eq : (box27686_27_gram47_right.bind (run row27686Orientation.signs 26 0x9873981073a88793807387a198409740843087a380a3849380919741a3417341a04198314031914343714375a07375a154a1a471)) = box27686_27_gram49_run0 := by decide +kernel

private theorem box27686_27_gram49_run : box27686_27_gram47_right.bind (run row27686Orientation.signs 26 0x9873981073a88793807387a198409740843087a380a3849380919741a3417341a04198314031914343714375a07375a154a1a471) = box27686_27_gram49_run0 :=
  box27686_27_gram49_run0_eq

def box27686_27_gram49 : Tree 12 := .close 26 0x9873981073a88793807387a198409740843087a380a3849380919741a3417341a04198314031914343714375a07375a154a1a471
private theorem box27686_27_gram49_checked : box27686_27_gram49.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram47_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram49_run (by decide +kernel)

def box27686_27_gram47 : Tree 12 := .split 2 0xa4717031 1 10 (50821322375375) box27686_27_gram48 box27686_27_gram49
private theorem box27686_27_gram47_checked : box27686_27_gram47.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram45_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram47_run box27686_27_gram47_left_eq box27686_27_gram47_right_eq box27686_27_gram48_checked box27686_27_gram49_checked

def box27686_27_gram45 : Tree 12 := .split 0 0x0 1 7 (-141186272924060) box27686_27_gram46 box27686_27_gram47
private theorem box27686_27_gram45_checked : box27686_27_gram45.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram41_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram45_run box27686_27_gram45_left_eq box27686_27_gram45_right_eq box27686_27_gram46_checked box27686_27_gram47_checked

def box27686_27_gram41 : Tree 12 := .split 0 0x0 3 7 (-50130100256815) box27686_27_gram42 box27686_27_gram45
private theorem box27686_27_gram41_checked : box27686_27_gram41.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram40_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram41_run box27686_27_gram41_left_eq box27686_27_gram41_right_eq box27686_27_gram42_checked box27686_27_gram45_checked

private theorem box27686_27_gram50_run : box27686_27_gram40_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram40_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram40_right

private def box27686_27_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram40_right 0 0 3 7 (-50130100256815) false).map Grid.toRows)
private def box27686_27_gram50_left : Option (Grid 12) := box27686_27_gram50_leftRows.map Grid.ofRows
private theorem box27686_27_gram50_left_eq : splitChild? row27686Orientation.signs box27686_27_gram40_right 0 0 3 7 (-50130100256815) false = box27686_27_gram50_left := by decide +kernel

private def box27686_27_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram40_right 0 0 3 7 (-50130100256815) true).map Grid.toRows)
private def box27686_27_gram50_right : Option (Grid 12) := box27686_27_gram50_rightRows.map Grid.ofRows
private theorem box27686_27_gram50_right_eq : splitChild? row27686Orientation.signs box27686_27_gram40_right 0 0 3 7 (-50130100256815) true = box27686_27_gram50_right := by decide +kernel

private theorem box27686_27_gram51_run : box27686_27_gram50_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram50_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram50_left

private def box27686_27_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram50_left 0 0 1 7 (-141186272924060) false).map Grid.toRows)
private def box27686_27_gram51_left : Option (Grid 12) := box27686_27_gram51_leftRows.map Grid.ofRows
private theorem box27686_27_gram51_left_eq : splitChild? row27686Orientation.signs box27686_27_gram50_left 0 0 1 7 (-141186272924060) false = box27686_27_gram51_left := by decide +kernel

private def box27686_27_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram50_left 0 0 1 7 (-141186272924060) true).map Grid.toRows)
private def box27686_27_gram51_right : Option (Grid 12) := box27686_27_gram51_rightRows.map Grid.ofRows
private theorem box27686_27_gram51_right_eq : splitChild? row27686Orientation.signs box27686_27_gram50_left 0 0 1 7 (-141186272924060) true = box27686_27_gram51_right := by decide +kernel

private def box27686_27_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram51_left.bind (run row27686Orientation.signs 6 0x417373414371435154a1a471))).map Grid.toRows)
private def box27686_27_gram52_run0 : Option (Grid 12) := box27686_27_gram52_run0Rows.map Grid.ofRows
private theorem box27686_27_gram52_run0_eq : (box27686_27_gram51_left.bind (run row27686Orientation.signs 6 0x417373414371435154a1a471)) = box27686_27_gram52_run0 := by decide +kernel

private theorem box27686_27_gram52_run : box27686_27_gram51_left.bind (run row27686Orientation.signs 6 0x417373414371435154a1a471) = box27686_27_gram52_run0 :=
  box27686_27_gram52_run0_eq

def box27686_27_gram52 : Tree 12 := .close 6 0x417373414371435154a1a471
private theorem box27686_27_gram52_checked : box27686_27_gram52.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram51_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram52_run (by decide +kernel)

private def box27686_27_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram51_right.bind (run row27686Orientation.signs 6 0x71434371437575a154a1a471))).map Grid.toRows)
private def box27686_27_gram53_run0 : Option (Grid 12) := box27686_27_gram53_run0Rows.map Grid.ofRows
private theorem box27686_27_gram53_run0_eq : (box27686_27_gram51_right.bind (run row27686Orientation.signs 6 0x71434371437575a154a1a471)) = box27686_27_gram53_run0 := by decide +kernel

private theorem box27686_27_gram53_run : box27686_27_gram51_right.bind (run row27686Orientation.signs 6 0x71434371437575a154a1a471) = box27686_27_gram53_run0 :=
  box27686_27_gram53_run0_eq

def box27686_27_gram53 : Tree 12 := .close 6 0x71434371437575a154a1a471
private theorem box27686_27_gram53_checked : box27686_27_gram53.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram51_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram53_run (by decide +kernel)

def box27686_27_gram51 : Tree 12 := .split 0 0x0 1 7 (-141186272924060) box27686_27_gram52 box27686_27_gram53
private theorem box27686_27_gram51_checked : box27686_27_gram51.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram50_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram51_run box27686_27_gram51_left_eq box27686_27_gram51_right_eq box27686_27_gram52_checked box27686_27_gram53_checked

private theorem box27686_27_gram54_run : box27686_27_gram50_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram50_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram50_right

private def box27686_27_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram50_right 0 0 1 7 (-141186272924060) false).map Grid.toRows)
private def box27686_27_gram54_left : Option (Grid 12) := box27686_27_gram54_leftRows.map Grid.ofRows
private theorem box27686_27_gram54_left_eq : splitChild? row27686Orientation.signs box27686_27_gram50_right 0 0 1 7 (-141186272924060) false = box27686_27_gram54_left := by decide +kernel

private def box27686_27_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram50_right 0 0 1 7 (-141186272924060) true).map Grid.toRows)
private def box27686_27_gram54_right : Option (Grid 12) := box27686_27_gram54_rightRows.map Grid.ofRows
private theorem box27686_27_gram54_right_eq : splitChild? row27686Orientation.signs box27686_27_gram50_right 0 0 1 7 (-141186272924060) true = box27686_27_gram54_right := by decide +kernel

private def box27686_27_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram54_left.bind (run row27686Orientation.signs 16 0x9831917390738091974040319173907343714351a941974054a1a47197417031))).map Grid.toRows)
private def box27686_27_gram55_run0 : Option (Grid 12) := box27686_27_gram55_run0Rows.map Grid.ofRows
private theorem box27686_27_gram55_run0_eq : (box27686_27_gram54_left.bind (run row27686Orientation.signs 16 0x9831917390738091974040319173907343714351a941974054a1a47197417031)) = box27686_27_gram55_run0 := by decide +kernel

private theorem box27686_27_gram55_run : box27686_27_gram54_left.bind (run row27686Orientation.signs 16 0x9831917390738091974040319173907343714351a941974054a1a47197417031) = box27686_27_gram55_run0 :=
  box27686_27_gram55_run0_eq

private def box27686_27_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram55_run0 0 0 1 10 (96003797649717) false).map Grid.toRows)
private def box27686_27_gram55_left : Option (Grid 12) := box27686_27_gram55_leftRows.map Grid.ofRows
private theorem box27686_27_gram55_left_eq : splitChild? row27686Orientation.signs box27686_27_gram55_run0 0 0 1 10 (96003797649717) false = box27686_27_gram55_left := by decide +kernel

private def box27686_27_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram55_run0 0 0 1 10 (96003797649717) true).map Grid.toRows)
private def box27686_27_gram55_right : Option (Grid 12) := box27686_27_gram55_rightRows.map Grid.ofRows
private theorem box27686_27_gram55_right_eq : splitChild? row27686Orientation.signs box27686_27_gram55_run0 0 0 1 10 (96003797649717) true = box27686_27_gram55_right := by decide +kernel

private def box27686_27_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram55_left.bind (run row27686Orientation.signs 21 0xa08780a4a09487a380a387938493a983a0838091a341a4909870a94087a380a3a983a083a341a041a471))).map Grid.toRows)
private def box27686_27_gram56_run0 : Option (Grid 12) := box27686_27_gram56_run0Rows.map Grid.ofRows
private theorem box27686_27_gram56_run0_eq : (box27686_27_gram55_left.bind (run row27686Orientation.signs 21 0xa08780a4a09487a380a387938493a983a0838091a341a4909870a94087a380a3a983a083a341a041a471)) = box27686_27_gram56_run0 := by decide +kernel

private theorem box27686_27_gram56_run : box27686_27_gram55_left.bind (run row27686Orientation.signs 21 0xa08780a4a09487a380a387938493a983a0838091a341a4909870a94087a380a3a983a083a341a041a471) = box27686_27_gram56_run0 :=
  box27686_27_gram56_run0_eq

def box27686_27_gram56 : Tree 12 := .close 21 0xa08780a4a09487a380a387938493a983a0838091a341a4909870a94087a380a3a983a083a341a041a471
private theorem box27686_27_gram56_checked : box27686_27_gram56.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram55_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram56_run (by decide +kernel)

private def box27686_27_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram55_right.bind (run row27686Orientation.signs 2 0xa041a471))).map Grid.toRows)
private def box27686_27_gram57_run0 : Option (Grid 12) := box27686_27_gram57_run0Rows.map Grid.ofRows
private theorem box27686_27_gram57_run0_eq : (box27686_27_gram55_right.bind (run row27686Orientation.signs 2 0xa041a471)) = box27686_27_gram57_run0 := by decide +kernel

private theorem box27686_27_gram57_run : box27686_27_gram55_right.bind (run row27686Orientation.signs 2 0xa041a471) = box27686_27_gram57_run0 :=
  box27686_27_gram57_run0_eq

private def box27686_27_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram57_run0 0 0 3 7 (-38353278161707) false).map Grid.toRows)
private def box27686_27_gram57_left : Option (Grid 12) := box27686_27_gram57_leftRows.map Grid.ofRows
private theorem box27686_27_gram57_left_eq : splitChild? row27686Orientation.signs box27686_27_gram57_run0 0 0 3 7 (-38353278161707) false = box27686_27_gram57_left := by decide +kernel

private def box27686_27_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram57_run0 0 0 3 7 (-38353278161707) true).map Grid.toRows)
private def box27686_27_gram57_right : Option (Grid 12) := box27686_27_gram57_rightRows.map Grid.ofRows
private theorem box27686_27_gram57_right_eq : splitChild? row27686Orientation.signs box27686_27_gram57_run0 0 0 3 7 (-38353278161707) true = box27686_27_gram57_right := by decide +kernel

private def box27686_27_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram57_left.bind (run row27686Orientation.signs 6 0x73a88793987087a380a3a341))).map Grid.toRows)
private def box27686_27_gram58_run0 : Option (Grid 12) := box27686_27_gram58_run0Rows.map Grid.ofRows
private theorem box27686_27_gram58_run0_eq : (box27686_27_gram57_left.bind (run row27686Orientation.signs 6 0x73a88793987087a380a3a341)) = box27686_27_gram58_run0 := by decide +kernel

private theorem box27686_27_gram58_run : box27686_27_gram57_left.bind (run row27686Orientation.signs 6 0x73a88793987087a380a3a341) = box27686_27_gram58_run0 :=
  box27686_27_gram58_run0_eq

def box27686_27_gram58 : Tree 12 := .close 6 0x73a88793987087a380a3a341
private theorem box27686_27_gram58_checked : box27686_27_gram58.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram57_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram58_run (by decide +kernel)

private def box27686_27_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram57_right.bind (run row27686Orientation.signs 8 0x73a887939870974087a380a3a3417031))).map Grid.toRows)
private def box27686_27_gram59_run0 : Option (Grid 12) := box27686_27_gram59_run0Rows.map Grid.ofRows
private theorem box27686_27_gram59_run0_eq : (box27686_27_gram57_right.bind (run row27686Orientation.signs 8 0x73a887939870974087a380a3a3417031)) = box27686_27_gram59_run0 := by decide +kernel

private theorem box27686_27_gram59_run : box27686_27_gram57_right.bind (run row27686Orientation.signs 8 0x73a887939870974087a380a3a3417031) = box27686_27_gram59_run0 :=
  box27686_27_gram59_run0_eq

def box27686_27_gram59 : Tree 12 := .close 8 0x73a887939870974087a380a3a3417031
private theorem box27686_27_gram59_checked : box27686_27_gram59.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram57_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram59_run (by decide +kernel)

def box27686_27_gram57 : Tree 12 := .split 2 0xa041a471 3 7 (-38353278161707) box27686_27_gram58 box27686_27_gram59
private theorem box27686_27_gram57_checked : box27686_27_gram57.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram55_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram57_run box27686_27_gram57_left_eq box27686_27_gram57_right_eq box27686_27_gram58_checked box27686_27_gram59_checked

def box27686_27_gram55 : Tree 12 := .split 16 0x9831917390738091974040319173907343714351a941974054a1a47197417031 1 10 (96003797649717) box27686_27_gram56 box27686_27_gram57
private theorem box27686_27_gram55_checked : box27686_27_gram55.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram54_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram55_run box27686_27_gram55_left_eq box27686_27_gram55_right_eq box27686_27_gram56_checked box27686_27_gram57_checked

private def box27686_27_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram54_right.bind (run row27686Orientation.signs 8 0x974191434371437575a154a1a4717031))).map Grid.toRows)
private def box27686_27_gram60_run0 : Option (Grid 12) := box27686_27_gram60_run0Rows.map Grid.ofRows
private theorem box27686_27_gram60_run0_eq : (box27686_27_gram54_right.bind (run row27686Orientation.signs 8 0x974191434371437575a154a1a4717031)) = box27686_27_gram60_run0 := by decide +kernel

private theorem box27686_27_gram60_run : box27686_27_gram54_right.bind (run row27686Orientation.signs 8 0x974191434371437575a154a1a4717031) = box27686_27_gram60_run0 :=
  box27686_27_gram60_run0_eq

private def box27686_27_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram60_run0 0 0 1 10 (96003797649717) false).map Grid.toRows)
private def box27686_27_gram60_left : Option (Grid 12) := box27686_27_gram60_leftRows.map Grid.ofRows
private theorem box27686_27_gram60_left_eq : splitChild? row27686Orientation.signs box27686_27_gram60_run0 0 0 1 10 (96003797649717) false = box27686_27_gram60_left := by decide +kernel

private def box27686_27_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram60_run0 0 0 1 10 (96003797649717) true).map Grid.toRows)
private def box27686_27_gram60_right : Option (Grid 12) := box27686_27_gram60_rightRows.map Grid.ofRows
private theorem box27686_27_gram60_right_eq : splitChild? row27686Orientation.signs box27686_27_gram60_run0 0 0 1 10 (96003797649717) true = box27686_27_gram60_right := by decide +kernel

private def box27686_27_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram60_left.bind (run row27686Orientation.signs 10 0x81748493987397409810807387a187a3a341a471))).map Grid.toRows)
private def box27686_27_gram61_run0 : Option (Grid 12) := box27686_27_gram61_run0Rows.map Grid.ofRows
private theorem box27686_27_gram61_run0_eq : (box27686_27_gram60_left.bind (run row27686Orientation.signs 10 0x81748493987397409810807387a187a3a341a471)) = box27686_27_gram61_run0 := by decide +kernel

private theorem box27686_27_gram61_run : box27686_27_gram60_left.bind (run row27686Orientation.signs 10 0x81748493987397409810807387a187a3a341a471) = box27686_27_gram61_run0 :=
  box27686_27_gram61_run0_eq

def box27686_27_gram61 : Tree 12 := .close 10 0x81748493987397409810807387a187a3a341a471
private theorem box27686_27_gram61_checked : box27686_27_gram61.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram60_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram61_run (by decide +kernel)

private theorem box27686_27_gram62_run : box27686_27_gram60_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram60_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram60_right

private def box27686_27_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram60_right 0 0 1 7 (-129890654105475) false).map Grid.toRows)
private def box27686_27_gram62_left : Option (Grid 12) := box27686_27_gram62_leftRows.map Grid.ofRows
private theorem box27686_27_gram62_left_eq : splitChild? row27686Orientation.signs box27686_27_gram60_right 0 0 1 7 (-129890654105475) false = box27686_27_gram62_left := by decide +kernel

private def box27686_27_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram60_right 0 0 1 7 (-129890654105475) true).map Grid.toRows)
private def box27686_27_gram62_right : Option (Grid 12) := box27686_27_gram62_rightRows.map Grid.ofRows
private theorem box27686_27_gram62_right_eq : splitChild? row27686Orientation.signs box27686_27_gram60_right 0 0 1 7 (-129890654105475) true = box27686_27_gram62_right := by decide +kernel

private def box27686_27_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram62_left.bind (run row27686Orientation.signs 18 0xa094a08480a38493a98380919871a341a0414031974087a3a0839143a471a37143717341))).map Grid.toRows)
private def box27686_27_gram63_run0 : Option (Grid 12) := box27686_27_gram63_run0Rows.map Grid.ofRows
private theorem box27686_27_gram63_run0_eq : (box27686_27_gram62_left.bind (run row27686Orientation.signs 18 0xa094a08480a38493a98380919871a341a0414031974087a3a0839143a471a37143717341)) = box27686_27_gram63_run0 := by decide +kernel

private theorem box27686_27_gram63_run : box27686_27_gram62_left.bind (run row27686Orientation.signs 18 0xa094a08480a38493a98380919871a341a0414031974087a3a0839143a471a37143717341) = box27686_27_gram63_run0 :=
  box27686_27_gram63_run0_eq

def box27686_27_gram63 : Tree 12 := .close 18 0xa094a08480a38493a98380919871a341a0414031974087a3a0839143a471a37143717341
private theorem box27686_27_gram63_checked : box27686_27_gram63.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram62_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram63_run (by decide +kernel)

private def box27686_27_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram62_right.bind (run row27686Orientation.signs 18 0xa094a0848493a983a083807380919871a04170314031974087a39143a471a37143717341))).map Grid.toRows)
private def box27686_27_gram64_run0 : Option (Grid 12) := box27686_27_gram64_run0Rows.map Grid.ofRows
private theorem box27686_27_gram64_run0_eq : (box27686_27_gram62_right.bind (run row27686Orientation.signs 18 0xa094a0848493a983a083807380919871a04170314031974087a39143a471a37143717341)) = box27686_27_gram64_run0 := by decide +kernel

private theorem box27686_27_gram64_run : box27686_27_gram62_right.bind (run row27686Orientation.signs 18 0xa094a0848493a983a083807380919871a04170314031974087a39143a471a37143717341) = box27686_27_gram64_run0 :=
  box27686_27_gram64_run0_eq

def box27686_27_gram64 : Tree 12 := .close 18 0xa094a0848493a983a083807380919871a04170314031974087a39143a471a37143717341
private theorem box27686_27_gram64_checked : box27686_27_gram64.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram62_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram64_run (by decide +kernel)

def box27686_27_gram62 : Tree 12 := .split 0 0x0 1 7 (-129890654105475) box27686_27_gram63 box27686_27_gram64
private theorem box27686_27_gram62_checked : box27686_27_gram62.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram60_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram62_run box27686_27_gram62_left_eq box27686_27_gram62_right_eq box27686_27_gram63_checked box27686_27_gram64_checked

def box27686_27_gram60 : Tree 12 := .split 8 0x974191434371437575a154a1a4717031 1 10 (96003797649717) box27686_27_gram61 box27686_27_gram62
private theorem box27686_27_gram60_checked : box27686_27_gram60.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram54_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram60_run box27686_27_gram60_left_eq box27686_27_gram60_right_eq box27686_27_gram61_checked box27686_27_gram62_checked

def box27686_27_gram54 : Tree 12 := .split 0 0x0 1 7 (-141186272924060) box27686_27_gram55 box27686_27_gram60
private theorem box27686_27_gram54_checked : box27686_27_gram54.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram50_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram54_run box27686_27_gram54_left_eq box27686_27_gram54_right_eq box27686_27_gram55_checked box27686_27_gram60_checked

def box27686_27_gram50 : Tree 12 := .split 0 0x0 3 7 (-50130100256815) box27686_27_gram51 box27686_27_gram54
private theorem box27686_27_gram50_checked : box27686_27_gram50.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram40_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram50_run box27686_27_gram50_left_eq box27686_27_gram50_right_eq box27686_27_gram51_checked box27686_27_gram54_checked

def box27686_27_gram40 : Tree 12 := .split 0 0x0 1 10 (73412560012546) box27686_27_gram41 box27686_27_gram50
private theorem box27686_27_gram40_checked : box27686_27_gram40.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram34_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram40_run box27686_27_gram40_left_eq box27686_27_gram40_right_eq box27686_27_gram41_checked box27686_27_gram50_checked

def box27686_27_gram34 : Tree 12 := .split 0 0x0 1 7 (-163777510561231) box27686_27_gram35 box27686_27_gram40
theorem box27686_27_gram34_checked : box27686_27_gram34.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram33_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram34_run box27686_27_gram34_left_eq box27686_27_gram34_right_eq box27686_27_gram35_checked box27686_27_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
