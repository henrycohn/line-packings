module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10544 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10544_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10544Pattern row10544Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box10544_9_start : Option (Grid 12) := box10544_9_startRows.map Grid.ofRows
private theorem box10544_9_start_eq : (some (angleStart row10544Pattern row10544Cuts (207112806300908, 207482242207841))) = box10544_9_start := by decide +kernel

private def box10544_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_9_start.bind (run row10544Orientation.signs 15 0x4031213043103210903140312130321082b6b265908365b2439121303210))).map Grid.toRows)
private def box10544_9_gram0_run0 : Option (Grid 12) := box10544_9_gram0_run0Rows.map Grid.ofRows
private theorem box10544_9_gram0_run0_eq : (box10544_9_start.bind (run row10544Orientation.signs 15 0x4031213043103210903140312130321082b6b265908365b2439121303210)) = box10544_9_gram0_run0 := by decide +kernel

private theorem box10544_9_gram0_run : box10544_9_start.bind (run row10544Orientation.signs 15 0x4031213043103210903140312130321082b6b265908365b2439121303210) = box10544_9_gram0_run0 :=
  box10544_9_gram0_run0_eq

private def box10544_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_9_gram0_run0 0 0 7 8 (116175448108191) false).map Grid.toRows)
private def box10544_9_gram0_left : Option (Grid 12) := box10544_9_gram0_leftRows.map Grid.ofRows
private theorem box10544_9_gram0_left_eq : splitChild? row10544Orientation.signs box10544_9_gram0_run0 0 0 7 8 (116175448108191) false = box10544_9_gram0_left := by decide +kernel

private def box10544_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_9_gram0_run0 0 0 7 8 (116175448108191) true).map Grid.toRows)
private def box10544_9_gram0_right : Option (Grid 12) := box10544_9_gram0_rightRows.map Grid.ofRows
private theorem box10544_9_gram0_right_eq : splitChild? row10544Orientation.signs box10544_9_gram0_run0 0 0 7 8 (116175448108191) true = box10544_9_gram0_right := by decide +kernel

private def box10544_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_9_gram0_left.bind (run row10544Orientation.signs 13 0x814343104031431064984031431086b940314310708340314310))).map Grid.toRows)
private def box10544_9_gram1_run0 : Option (Grid 12) := box10544_9_gram1_run0Rows.map Grid.ofRows
private theorem box10544_9_gram1_run0_eq : (box10544_9_gram0_left.bind (run row10544Orientation.signs 13 0x814343104031431064984031431086b940314310708340314310)) = box10544_9_gram1_run0 := by decide +kernel

private theorem box10544_9_gram1_run : box10544_9_gram0_left.bind (run row10544Orientation.signs 13 0x814343104031431064984031431086b940314310708340314310) = box10544_9_gram1_run0 :=
  box10544_9_gram1_run0_eq

private def box10544_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_9_gram1_run0 0 0 4 7 (-99753677035160) false).map Grid.toRows)
private def box10544_9_gram1_left : Option (Grid 12) := box10544_9_gram1_leftRows.map Grid.ofRows
private theorem box10544_9_gram1_left_eq : splitChild? row10544Orientation.signs box10544_9_gram1_run0 0 0 4 7 (-99753677035160) false = box10544_9_gram1_left := by decide +kernel

private def box10544_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_9_gram1_run0 0 0 4 7 (-99753677035160) true).map Grid.toRows)
private def box10544_9_gram1_right : Option (Grid 12) := box10544_9_gram1_rightRows.map Grid.ofRows
private theorem box10544_9_gram1_right_eq : splitChild? row10544Orientation.signs box10544_9_gram1_run0 0 0 4 7 (-99753677035160) true = box10544_9_gram1_right := by decide +kernel

private theorem box10544_9_gram2_run : box10544_9_gram1_left.bind (run row10544Orientation.signs 0 0x0) = box10544_9_gram1_left :=
  run_from_zero row10544Orientation.signs 0 box10544_9_gram1_left

private def box10544_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_9_gram1_left 0 0 7 8 (71875172030143) false).map Grid.toRows)
private def box10544_9_gram2_left : Option (Grid 12) := box10544_9_gram2_leftRows.map Grid.ofRows
private theorem box10544_9_gram2_left_eq : splitChild? row10544Orientation.signs box10544_9_gram1_left 0 0 7 8 (71875172030143) false = box10544_9_gram2_left := by decide +kernel

private def box10544_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_9_gram1_left 0 0 7 8 (71875172030143) true).map Grid.toRows)
private def box10544_9_gram2_right : Option (Grid 12) := box10544_9_gram2_rightRows.map Grid.ofRows
private theorem box10544_9_gram2_right_eq : splitChild? row10544Orientation.signs box10544_9_gram1_left 0 0 7 8 (71875172030143) true = box10544_9_gram2_right := by decide +kernel

private def box10544_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_9_gram2_left.bind (run row10544Orientation.signs 31 0x9062926192312130321061876087219661b4869464b192b1b96161b06498b98661b48694b183b07364b061b0b480b38760b487b3b183b073b38770838173))).map Grid.toRows)
private def box10544_9_gram3_run0 : Option (Grid 12) := box10544_9_gram3_run0Rows.map Grid.ofRows
private theorem box10544_9_gram3_run0_eq : (box10544_9_gram2_left.bind (run row10544Orientation.signs 31 0x9062926192312130321061876087219661b4869464b192b1b96161b06498b98661b48694b183b07364b061b0b480b38760b487b3b183b073b38770838173)) = box10544_9_gram3_run0 := by decide +kernel

private theorem box10544_9_gram3_run : box10544_9_gram2_left.bind (run row10544Orientation.signs 31 0x9062926192312130321061876087219661b4869464b192b1b96161b06498b98661b48694b183b07364b061b0b480b38760b487b3b183b073b38770838173) = box10544_9_gram3_run0 :=
  box10544_9_gram3_run0_eq

def box10544_9_gram3 : Tree 12 := .close 31 0x9062926192312130321061876087219661b4869464b192b1b96161b06498b98661b48694b183b07364b061b0b480b38760b487b3b183b073b38770838173
private theorem box10544_9_gram3_checked : box10544_9_gram3.checkToFrom row10544Orientation.signs (fun _ => false) box10544_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box10544_9_gram3_run (by decide +kernel)

private def box10544_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_9_gram2_right.bind (run row10544Orientation.signs 2 0x42b66487))).map Grid.toRows)
private def box10544_9_gram4_run0 : Option (Grid 12) := box10544_9_gram4_run0Rows.map Grid.ofRows
private theorem box10544_9_gram4_run0_eq : (box10544_9_gram2_right.bind (run row10544Orientation.signs 2 0x42b66487)) = box10544_9_gram4_run0 := by decide +kernel

private theorem box10544_9_gram4_run : box10544_9_gram2_right.bind (run row10544Orientation.signs 2 0x42b66487) = box10544_9_gram4_run0 :=
  box10544_9_gram4_run0_eq

private def box10544_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_9_gram4_run0 0 0 4 7 (-130919582272602) false).map Grid.toRows)
private def box10544_9_gram4_left : Option (Grid 12) := box10544_9_gram4_leftRows.map Grid.ofRows
private theorem box10544_9_gram4_left_eq : splitChild? row10544Orientation.signs box10544_9_gram4_run0 0 0 4 7 (-130919582272602) false = box10544_9_gram4_left := by decide +kernel

private def box10544_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_9_gram4_run0 0 0 4 7 (-130919582272602) true).map Grid.toRows)
private def box10544_9_gram4_right : Option (Grid 12) := box10544_9_gram4_rightRows.map Grid.ofRows
private theorem box10544_9_gram4_right_eq : splitChild? row10544Orientation.signs box10544_9_gram4_run0 0 0 4 7 (-130919582272602) true = box10544_9_gram4_right := by decide +kernel

private def box10544_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_9_gram4_left.bind (run row10544Orientation.signs 1 0x8074))).map Grid.toRows)
private def box10544_9_gram5_run0 : Option (Grid 12) := box10544_9_gram5_run0Rows.map Grid.ofRows
private theorem box10544_9_gram5_run0_eq : (box10544_9_gram4_left.bind (run row10544Orientation.signs 1 0x8074)) = box10544_9_gram5_run0 := by decide +kernel

private theorem box10544_9_gram5_run : box10544_9_gram4_left.bind (run row10544Orientation.signs 1 0x8074) = box10544_9_gram5_run0 :=
  box10544_9_gram5_run0_eq

def box10544_9_gram5 : Tree 12 := .close 1 0x8074
private theorem box10544_9_gram5_checked : box10544_9_gram5.checkToFrom row10544Orientation.signs (fun _ => false) box10544_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box10544_9_gram5_run (by decide +kernel)

private def box10544_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_9_gram4_right.bind (run row10544Orientation.signs 19 0x6498869464988694649886946498869464988694a094a97443916498869497849184b1748174))).map Grid.toRows)
private def box10544_9_gram6_run0 : Option (Grid 12) := box10544_9_gram6_run0Rows.map Grid.ofRows
private theorem box10544_9_gram6_run0_eq : (box10544_9_gram4_right.bind (run row10544Orientation.signs 19 0x6498869464988694649886946498869464988694a094a97443916498869497849184b1748174)) = box10544_9_gram6_run0 := by decide +kernel

private theorem box10544_9_gram6_run : box10544_9_gram4_right.bind (run row10544Orientation.signs 19 0x6498869464988694649886946498869464988694a094a97443916498869497849184b1748174) = box10544_9_gram6_run0 :=
  box10544_9_gram6_run0_eq

private def box10544_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_9_gram6_run0 0 0 7 8 (94025310069167) false).map Grid.toRows)
private def box10544_9_gram6_left : Option (Grid 12) := box10544_9_gram6_leftRows.map Grid.ofRows
private theorem box10544_9_gram6_left_eq : splitChild? row10544Orientation.signs box10544_9_gram6_run0 0 0 7 8 (94025310069167) false = box10544_9_gram6_left := by decide +kernel

private def box10544_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_9_gram6_run0 0 0 7 8 (94025310069167) true).map Grid.toRows)
private def box10544_9_gram6_right : Option (Grid 12) := box10544_9_gram6_rightRows.map Grid.ofRows
private theorem box10544_9_gram6_right_eq : splitChild? row10544Orientation.signs box10544_9_gram6_run0 0 0 7 8 (94025310069167) true = box10544_9_gram6_right := by decide +kernel

private def box10544_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_9_gram6_left.bind (run row10544Orientation.signs 32 0x429692b13240213063b842968694618492b132406130213064984296b986869492b13240213064984296869492b1326063b86498b98686946084b183b94340316498a687b3876387438786947083))).map Grid.toRows)
private def box10544_9_gram7_run0 : Option (Grid 12) := box10544_9_gram7_run0Rows.map Grid.ofRows
private theorem box10544_9_gram7_run0_eq : (box10544_9_gram6_left.bind (run row10544Orientation.signs 32 0x429692b13240213063b842968694618492b132406130213064984296b986869492b13240213064984296869492b1326063b86498b98686946084b183b94340316498a687b3876387438786947083)) = box10544_9_gram7_run0 := by decide +kernel

private def box10544_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_9_gram7_run0.bind (run row10544Orientation.signs 7 0x429692b13240213063b842968694))).map Grid.toRows)
private def box10544_9_gram7_run32 : Option (Grid 12) := box10544_9_gram7_run32Rows.map Grid.ofRows
private theorem box10544_9_gram7_run32_eq : (box10544_9_gram7_run0.bind (run row10544Orientation.signs 7 0x429692b13240213063b842968694)) = box10544_9_gram7_run32 := by decide +kernel

private theorem box10544_9_gram7_run : box10544_9_gram6_left.bind (run row10544Orientation.signs 39 0x429692b13240213063b842968694618492b132406130213064984296b986869492b13240213064984296869492b1326063b86498b98686946084b183b94340316498a687b3876387438786947083) = box10544_9_gram7_run32 :=
  run_from_eq row10544Orientation.signs 32 7 0x429692b13240213063b842968694618492b132406130213064984296b986869492b13240213064984296869492b1326063b86498b98686946084b183b94340316498a687b3876387438786947083 box10544_9_gram7_run0_eq (box10544_9_gram7_run32_eq)

private def box10544_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_9_gram7_run32 0 0 4 7 (-115336629653881) false).map Grid.toRows)
private def box10544_9_gram7_left : Option (Grid 12) := box10544_9_gram7_leftRows.map Grid.ofRows
private theorem box10544_9_gram7_left_eq : splitChild? row10544Orientation.signs box10544_9_gram7_run32 0 0 4 7 (-115336629653881) false = box10544_9_gram7_left := by decide +kernel

private def box10544_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_9_gram7_run32 0 0 4 7 (-115336629653881) true).map Grid.toRows)
private def box10544_9_gram7_right : Option (Grid 12) := box10544_9_gram7_rightRows.map Grid.ofRows
private theorem box10544_9_gram7_right_eq : splitChild? row10544Orientation.signs box10544_9_gram7_run32 0 0 4 7 (-115336629653881) true = box10544_9_gram7_right := by decide +kernel

private def box10544_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_9_gram7_left.bind (run row10544Orientation.signs 10 0x9062926192316170217072607130708670848674))).map Grid.toRows)
private def box10544_9_gram8_run0 : Option (Grid 12) := box10544_9_gram8_run0Rows.map Grid.ofRows
private theorem box10544_9_gram8_run0_eq : (box10544_9_gram7_left.bind (run row10544Orientation.signs 10 0x9062926192316170217072607130708670848674)) = box10544_9_gram8_run0 := by decide +kernel

private theorem box10544_9_gram8_run : box10544_9_gram7_left.bind (run row10544Orientation.signs 10 0x9062926192316170217072607130708670848674) = box10544_9_gram8_run0 :=
  box10544_9_gram8_run0_eq

def box10544_9_gram8 : Tree 12 := .close 10 0x9062926192316170217072607130708670848674
private theorem box10544_9_gram8_checked : box10544_9_gram8.checkToFrom row10544Orientation.signs (fun _ => false) box10544_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box10544_9_gram8_run (by decide +kernel)

private def box10544_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_9_gram7_right.bind (run row10544Orientation.signs 32 0x40988094906292717261213072b4b240324042b6429697619231b24032406130213042966084b073923140313240213070a8429680a371834391923140313240213043874296a0869184a674817492b132402130))).map Grid.toRows)
private def box10544_9_gram9_run0 : Option (Grid 12) := box10544_9_gram9_run0Rows.map Grid.ofRows
private theorem box10544_9_gram9_run0_eq : (box10544_9_gram7_right.bind (run row10544Orientation.signs 32 0x40988094906292717261213072b4b240324042b6429697619231b24032406130213042966084b073923140313240213070a8429680a371834391923140313240213043874296a0869184a674817492b132402130)) = box10544_9_gram9_run0 := by decide +kernel

private def box10544_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_9_gram9_run0.bind (run row10544Orientation.signs 10 0x40988094906292717261213072b4b240324042b6))).map Grid.toRows)
private def box10544_9_gram9_run32 : Option (Grid 12) := box10544_9_gram9_run32Rows.map Grid.ofRows
private theorem box10544_9_gram9_run32_eq : (box10544_9_gram9_run0.bind (run row10544Orientation.signs 10 0x40988094906292717261213072b4b240324042b6)) = box10544_9_gram9_run32 := by decide +kernel

private theorem box10544_9_gram9_run : box10544_9_gram7_right.bind (run row10544Orientation.signs 42 0x40988094906292717261213072b4b240324042b6429697619231b24032406130213042966084b073923140313240213070a8429680a371834391923140313240213043874296a0869184a674817492b132402130) = box10544_9_gram9_run32 :=
  run_from_eq row10544Orientation.signs 32 10 0x40988094906292717261213072b4b240324042b6429697619231b24032406130213042966084b073923140313240213070a8429680a371834391923140313240213043874296a0869184a674817492b132402130 box10544_9_gram9_run0_eq (box10544_9_gram9_run32_eq)

def box10544_9_gram9 : Tree 12 := .close 42 0x40988094906292717261213072b4b240324042b6429697619231b24032406130213042966084b073923140313240213070a8429680a371834391923140313240213043874296a0869184a674817492b132402130
private theorem box10544_9_gram9_checked : box10544_9_gram9.checkToFrom row10544Orientation.signs (fun _ => false) box10544_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box10544_9_gram9_run (by decide +kernel)

def box10544_9_gram7 : Tree 12 := .split 39 0x429692b13240213063b842968694618492b132406130213064984296b986869492b13240213064984296869492b1326063b86498b98686946084b183b94340316498a687b3876387438786947083 4 7 (-115336629653881) box10544_9_gram8 box10544_9_gram9
private theorem box10544_9_gram7_checked : box10544_9_gram7.checkToFrom row10544Orientation.signs (fun _ => false) box10544_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box10544_9_gram7_run box10544_9_gram7_left_eq box10544_9_gram7_right_eq box10544_9_gram8_checked box10544_9_gram9_checked

private def box10544_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_9_gram6_right.bind (run row10544Orientation.signs 3 0x649864878674))).map Grid.toRows)
private def box10544_9_gram10_run0 : Option (Grid 12) := box10544_9_gram10_run0Rows.map Grid.ofRows
private theorem box10544_9_gram10_run0_eq : (box10544_9_gram6_right.bind (run row10544Orientation.signs 3 0x649864878674)) = box10544_9_gram10_run0 := by decide +kernel

private theorem box10544_9_gram10_run : box10544_9_gram6_right.bind (run row10544Orientation.signs 3 0x649864878674) = box10544_9_gram10_run0 :=
  box10544_9_gram10_run0_eq

def box10544_9_gram10 : Tree 12 := .close 3 0x649864878674
private theorem box10544_9_gram10_checked : box10544_9_gram10.checkToFrom row10544Orientation.signs (fun _ => false) box10544_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box10544_9_gram10_run (by decide +kernel)

def box10544_9_gram6 : Tree 12 := .split 19 0x6498869464988694649886946498869464988694a094a97443916498869497849184b1748174 7 8 (94025310069167) box10544_9_gram7 box10544_9_gram10
private theorem box10544_9_gram6_checked : box10544_9_gram6.checkToFrom row10544Orientation.signs (fun _ => false) box10544_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box10544_9_gram6_run box10544_9_gram6_left_eq box10544_9_gram6_right_eq box10544_9_gram7_checked box10544_9_gram10_checked

def box10544_9_gram4 : Tree 12 := .split 2 0x42b66487 4 7 (-130919582272602) box10544_9_gram5 box10544_9_gram6
private theorem box10544_9_gram4_checked : box10544_9_gram4.checkToFrom row10544Orientation.signs (fun _ => false) box10544_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box10544_9_gram4_run box10544_9_gram4_left_eq box10544_9_gram4_right_eq box10544_9_gram5_checked box10544_9_gram6_checked

def box10544_9_gram2 : Tree 12 := .split 0 0x0 7 8 (71875172030143) box10544_9_gram3 box10544_9_gram4
private theorem box10544_9_gram2_checked : box10544_9_gram2.checkToFrom row10544Orientation.signs (fun _ => false) box10544_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box10544_9_gram2_run box10544_9_gram2_left_eq box10544_9_gram2_right_eq box10544_9_gram3_checked box10544_9_gram4_checked

private theorem box10544_9_gram11_run : box10544_9_gram1_right.bind (run row10544Orientation.signs 0 0x0) = box10544_9_gram1_right :=
  run_from_zero row10544Orientation.signs 0 box10544_9_gram1_right

private def box10544_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_9_gram1_right 0 0 7 8 (71875172030143) false).map Grid.toRows)
private def box10544_9_gram11_left : Option (Grid 12) := box10544_9_gram11_leftRows.map Grid.ofRows
private theorem box10544_9_gram11_left_eq : splitChild? row10544Orientation.signs box10544_9_gram1_right 0 0 7 8 (71875172030143) false = box10544_9_gram11_left := by decide +kernel

private def box10544_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_9_gram1_right 0 0 7 8 (71875172030143) true).map Grid.toRows)
private def box10544_9_gram11_right : Option (Grid 12) := box10544_9_gram11_rightRows.map Grid.ofRows
private theorem box10544_9_gram11_right_eq : splitChild? row10544Orientation.signs box10544_9_gram1_right 0 0 7 8 (71875172030143) true = box10544_9_gram11_right := by decide +kernel

private def box10544_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_9_gram11_left.bind (run row10544Orientation.signs 19 0x9487978487b3976161b061b497b3b07364b061b0b480b38760b487b3b183b073b38770838173))).map Grid.toRows)
private def box10544_9_gram12_run0 : Option (Grid 12) := box10544_9_gram12_run0Rows.map Grid.ofRows
private theorem box10544_9_gram12_run0_eq : (box10544_9_gram11_left.bind (run row10544Orientation.signs 19 0x9487978487b3976161b061b497b3b07364b061b0b480b38760b487b3b183b073b38770838173)) = box10544_9_gram12_run0 := by decide +kernel

private theorem box10544_9_gram12_run : box10544_9_gram11_left.bind (run row10544Orientation.signs 19 0x9487978487b3976161b061b497b3b07364b061b0b480b38760b487b3b183b073b38770838173) = box10544_9_gram12_run0 :=
  box10544_9_gram12_run0_eq

def box10544_9_gram12 : Tree 12 := .close 19 0x9487978487b3976161b061b497b3b07364b061b0b480b38760b487b3b183b073b38770838173
private theorem box10544_9_gram12_checked : box10544_9_gram12.checkToFrom row10544Orientation.signs (fun _ => false) box10544_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box10544_9_gram12_run (by decide +kernel)

private def box10544_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_9_gram11_right.bind (run row10544Orientation.signs 1 0xb387))).map Grid.toRows)
private def box10544_9_gram13_run0 : Option (Grid 12) := box10544_9_gram13_run0Rows.map Grid.ofRows
private theorem box10544_9_gram13_run0_eq : (box10544_9_gram11_right.bind (run row10544Orientation.signs 1 0xb387)) = box10544_9_gram13_run0 := by decide +kernel

private theorem box10544_9_gram13_run : box10544_9_gram11_right.bind (run row10544Orientation.signs 1 0xb387) = box10544_9_gram13_run0 :=
  box10544_9_gram13_run0_eq

private def box10544_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_9_gram13_run0 0 0 4 7 (-61535541948537) false).map Grid.toRows)
private def box10544_9_gram13_left : Option (Grid 12) := box10544_9_gram13_leftRows.map Grid.ofRows
private theorem box10544_9_gram13_left_eq : splitChild? row10544Orientation.signs box10544_9_gram13_run0 0 0 4 7 (-61535541948537) false = box10544_9_gram13_left := by decide +kernel

private def box10544_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_9_gram13_run0 0 0 4 7 (-61535541948537) true).map Grid.toRows)
private def box10544_9_gram13_right : Option (Grid 12) := box10544_9_gram13_rightRows.map Grid.ofRows
private theorem box10544_9_gram13_right_eq : splitChild? row10544Orientation.signs box10544_9_gram13_run0 0 0 4 7 (-61535541948537) true = box10544_9_gram13_right := by decide +kernel

private theorem box10544_9_gram14_run : box10544_9_gram13_left.bind (run row10544Orientation.signs 0 0x0) = box10544_9_gram13_left :=
  run_from_zero row10544Orientation.signs 0 box10544_9_gram13_left

private def box10544_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_9_gram13_left 0 0 7 8 (94025310069167) false).map Grid.toRows)
private def box10544_9_gram14_left : Option (Grid 12) := box10544_9_gram14_leftRows.map Grid.ofRows
private theorem box10544_9_gram14_left_eq : splitChild? row10544Orientation.signs box10544_9_gram13_left 0 0 7 8 (94025310069167) false = box10544_9_gram14_left := by decide +kernel

private def box10544_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_9_gram13_left 0 0 7 8 (94025310069167) true).map Grid.toRows)
private def box10544_9_gram14_right : Option (Grid 12) := box10544_9_gram14_rightRows.map Grid.ofRows
private theorem box10544_9_gram14_right_eq : splitChild? row10544Orientation.signs box10544_9_gram13_left 0 0 7 8 (94025310069167) true = box10544_9_gram14_right := by decide +kernel

private def box10544_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_9_gram14_left.bind (run row10544Orientation.signs 6 0x64b0b183b073b38770838173))).map Grid.toRows)
private def box10544_9_gram15_run0 : Option (Grid 12) := box10544_9_gram15_run0Rows.map Grid.ofRows
private theorem box10544_9_gram15_run0_eq : (box10544_9_gram14_left.bind (run row10544Orientation.signs 6 0x64b0b183b073b38770838173)) = box10544_9_gram15_run0 := by decide +kernel

private theorem box10544_9_gram15_run : box10544_9_gram14_left.bind (run row10544Orientation.signs 6 0x64b0b183b073b38770838173) = box10544_9_gram15_run0 :=
  box10544_9_gram15_run0_eq

private def box10544_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_9_gram15_run0 0 0 4 7 (-80644609491849) false).map Grid.toRows)
private def box10544_9_gram15_left : Option (Grid 12) := box10544_9_gram15_leftRows.map Grid.ofRows
private theorem box10544_9_gram15_left_eq : splitChild? row10544Orientation.signs box10544_9_gram15_run0 0 0 4 7 (-80644609491849) false = box10544_9_gram15_left := by decide +kernel

private def box10544_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_9_gram15_run0 0 0 4 7 (-80644609491849) true).map Grid.toRows)
private def box10544_9_gram15_right : Option (Grid 12) := box10544_9_gram15_rightRows.map Grid.ofRows
private theorem box10544_9_gram15_right_eq : splitChild? row10544Orientation.signs box10544_9_gram15_run0 0 0 4 7 (-80644609491849) true = box10544_9_gram15_right := by decide +kernel

private def box10544_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_9_gram15_left.bind (run row10544Orientation.signs 3 0xba83a674b174))).map Grid.toRows)
private def box10544_9_gram16_run0 : Option (Grid 12) := box10544_9_gram16_run0Rows.map Grid.ofRows
private theorem box10544_9_gram16_run0_eq : (box10544_9_gram15_left.bind (run row10544Orientation.signs 3 0xba83a674b174)) = box10544_9_gram16_run0 := by decide +kernel

private theorem box10544_9_gram16_run : box10544_9_gram15_left.bind (run row10544Orientation.signs 3 0xba83a674b174) = box10544_9_gram16_run0 :=
  box10544_9_gram16_run0_eq

private def box10544_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_9_gram16_run0 0 0 7 8 (82950241049655) false).map Grid.toRows)
private def box10544_9_gram16_left : Option (Grid 12) := box10544_9_gram16_leftRows.map Grid.ofRows
private theorem box10544_9_gram16_left_eq : splitChild? row10544Orientation.signs box10544_9_gram16_run0 0 0 7 8 (82950241049655) false = box10544_9_gram16_left := by decide +kernel

private def box10544_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_9_gram16_run0 0 0 7 8 (82950241049655) true).map Grid.toRows)
private def box10544_9_gram16_right : Option (Grid 12) := box10544_9_gram16_rightRows.map Grid.ofRows
private theorem box10544_9_gram16_right_eq : splitChild? row10544Orientation.signs box10544_9_gram16_run0 0 0 7 8 (82950241049655) true = box10544_9_gram16_right := by decide +kernel

private def box10544_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_9_gram16_left.bind (run row10544Orientation.signs 18 0x62909270723060877096907660b486949084b073403164b06497b487b387438797847083))).map Grid.toRows)
private def box10544_9_gram17_run0 : Option (Grid 12) := box10544_9_gram17_run0Rows.map Grid.ofRows
private theorem box10544_9_gram17_run0_eq : (box10544_9_gram16_left.bind (run row10544Orientation.signs 18 0x62909270723060877096907660b486949084b073403164b06497b487b387438797847083)) = box10544_9_gram17_run0 := by decide +kernel

private theorem box10544_9_gram17_run : box10544_9_gram16_left.bind (run row10544Orientation.signs 18 0x62909270723060877096907660b486949084b073403164b06497b487b387438797847083) = box10544_9_gram17_run0 :=
  box10544_9_gram17_run0_eq

def box10544_9_gram17 : Tree 12 := .close 18 0x62909270723060877096907660b486949084b073403164b06497b487b387438797847083
private theorem box10544_9_gram17_checked : box10544_9_gram17.checkToFrom row10544Orientation.signs (fun _ => false) box10544_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box10544_9_gram17_run (by decide +kernel)

private def box10544_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_9_gram16_right.bind (run row10544Orientation.signs 32 0x319093a8a974906292717261729661b492716498729686949271649872968694927161b061306498729663b460b48694927164b06498869472a3b183b0736498a3b7b6a7ba87a687b4876487b38763879784a8748674))).map Grid.toRows)
private def box10544_9_gram18_run0 : Option (Grid 12) := box10544_9_gram18_run0Rows.map Grid.ofRows
private theorem box10544_9_gram18_run0_eq : (box10544_9_gram16_right.bind (run row10544Orientation.signs 32 0x319093a8a974906292717261729661b492716498729686949271649872968694927161b061306498729663b460b48694927164b06498869472a3b183b0736498a3b7b6a7ba87a687b4876487b38763879784a8748674)) = box10544_9_gram18_run0 := by decide +kernel

private def box10544_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_9_gram18_run0.bind (run row10544Orientation.signs 11 0x319093a8a974906292717261729661b4927164987296))).map Grid.toRows)
private def box10544_9_gram18_run32 : Option (Grid 12) := box10544_9_gram18_run32Rows.map Grid.ofRows
private theorem box10544_9_gram18_run32_eq : (box10544_9_gram18_run0.bind (run row10544Orientation.signs 11 0x319093a8a974906292717261729661b4927164987296)) = box10544_9_gram18_run32 := by decide +kernel

private theorem box10544_9_gram18_run : box10544_9_gram16_right.bind (run row10544Orientation.signs 43 0x319093a8a974906292717261729661b492716498729686949271649872968694927161b061306498729663b460b48694927164b06498869472a3b183b0736498a3b7b6a7ba87a687b4876487b38763879784a8748674) = box10544_9_gram18_run32 :=
  run_from_eq row10544Orientation.signs 32 11 0x319093a8a974906292717261729661b492716498729686949271649872968694927161b061306498729663b460b48694927164b06498869472a3b183b0736498a3b7b6a7ba87a687b4876487b38763879784a8748674 box10544_9_gram18_run0_eq (box10544_9_gram18_run32_eq)

def box10544_9_gram18 : Tree 12 := .close 43 0x319093a8a974906292717261729661b492716498729686949271649872968694927161b061306498729663b460b48694927164b06498869472a3b183b0736498a3b7b6a7ba87a687b4876487b38763879784a8748674
private theorem box10544_9_gram18_checked : box10544_9_gram18.checkToFrom row10544Orientation.signs (fun _ => false) box10544_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box10544_9_gram18_run (by decide +kernel)

def box10544_9_gram16 : Tree 12 := .split 3 0xba83a674b174 7 8 (82950241049655) box10544_9_gram17 box10544_9_gram18
private theorem box10544_9_gram16_checked : box10544_9_gram16.checkToFrom row10544Orientation.signs (fun _ => false) box10544_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box10544_9_gram16_run box10544_9_gram16_left_eq box10544_9_gram16_right_eq box10544_9_gram17_checked box10544_9_gram18_checked

private def box10544_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_9_gram15_right.bind (run row10544Orientation.signs 16 0x908490629271403143104387729660b492b1b971403143b7b487978491848174))).map Grid.toRows)
private def box10544_9_gram19_run0 : Option (Grid 12) := box10544_9_gram19_run0Rows.map Grid.ofRows
private theorem box10544_9_gram19_run0_eq : (box10544_9_gram15_right.bind (run row10544Orientation.signs 16 0x908490629271403143104387729660b492b1b971403143b7b487978491848174)) = box10544_9_gram19_run0 := by decide +kernel

private theorem box10544_9_gram19_run : box10544_9_gram15_right.bind (run row10544Orientation.signs 16 0x908490629271403143104387729660b492b1b971403143b7b487978491848174) = box10544_9_gram19_run0 :=
  box10544_9_gram19_run0_eq

def box10544_9_gram19 : Tree 12 := .close 16 0x908490629271403143104387729660b492b1b971403143b7b487978491848174
private theorem box10544_9_gram19_checked : box10544_9_gram19.checkToFrom row10544Orientation.signs (fun _ => false) box10544_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box10544_9_gram19_run (by decide +kernel)

def box10544_9_gram15 : Tree 12 := .split 6 0x64b0b183b073b38770838173 4 7 (-80644609491849) box10544_9_gram16 box10544_9_gram19
private theorem box10544_9_gram15_checked : box10544_9_gram15.checkToFrom row10544Orientation.signs (fun _ => false) box10544_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box10544_9_gram15_run box10544_9_gram15_left_eq box10544_9_gram15_right_eq box10544_9_gram16_checked box10544_9_gram19_checked

private def box10544_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_9_gram14_right.bind (run row10544Orientation.signs 15 0x64988694649886946498869464988694b183b073ba87a6876487b3878174))).map Grid.toRows)
private def box10544_9_gram20_run0 : Option (Grid 12) := box10544_9_gram20_run0Rows.map Grid.ofRows
private theorem box10544_9_gram20_run0_eq : (box10544_9_gram14_right.bind (run row10544Orientation.signs 15 0x64988694649886946498869464988694b183b073ba87a6876487b3878174)) = box10544_9_gram20_run0 := by decide +kernel

private theorem box10544_9_gram20_run : box10544_9_gram14_right.bind (run row10544Orientation.signs 15 0x64988694649886946498869464988694b183b073ba87a6876487b3878174) = box10544_9_gram20_run0 :=
  box10544_9_gram20_run0_eq

private def box10544_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_9_gram20_run0 0 0 4 7 (-80644609491849) false).map Grid.toRows)
private def box10544_9_gram20_left : Option (Grid 12) := box10544_9_gram20_leftRows.map Grid.ofRows
private theorem box10544_9_gram20_left_eq : splitChild? row10544Orientation.signs box10544_9_gram20_run0 0 0 4 7 (-80644609491849) false = box10544_9_gram20_left := by decide +kernel

private def box10544_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_9_gram20_run0 0 0 4 7 (-80644609491849) true).map Grid.toRows)
private def box10544_9_gram20_right : Option (Grid 12) := box10544_9_gram20_rightRows.map Grid.ofRows
private theorem box10544_9_gram20_right_eq : splitChild? row10544Orientation.signs box10544_9_gram20_run0 0 0 4 7 (-80644609491849) true = box10544_9_gram20_right := by decide +kernel

private def box10544_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_9_gram20_left.bind (run row10544Orientation.signs 32 0x90629271726190319130613021309310321093a8a3b7638721b461846084ba74a86472a380a3ba93b193906292b1b2402130b4986498a3b74296b986a086b26563b486946084a6746174ba93b193b04365b292b140313240431064984296b986869492b1b9714031649842b6b9868694a094a97471834391903164986487978491848674b1748174))).map Grid.toRows)
private def box10544_9_gram21_run0 : Option (Grid 12) := box10544_9_gram21_run0Rows.map Grid.ofRows
private theorem box10544_9_gram21_run0_eq : (box10544_9_gram20_left.bind (run row10544Orientation.signs 32 0x90629271726190319130613021309310321093a8a3b7638721b461846084ba74a86472a380a3ba93b193906292b1b2402130b4986498a3b74296b986a086b26563b486946084a6746174ba93b193b04365b292b140313240431064984296b986869492b1b9714031649842b6b9868694a094a97471834391903164986487978491848674b1748174)) = box10544_9_gram21_run0 := by decide +kernel

private def box10544_9_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_9_gram21_run0.bind (run row10544Orientation.signs 32 0x90629271726190319130613021309310321093a8a3b7638721b461846084ba74a86472a380a3ba93b193906292b1b2402130b4986498a3b74296b986a086b26563b486946084a674))).map Grid.toRows)
private def box10544_9_gram21_run32 : Option (Grid 12) := box10544_9_gram21_run32Rows.map Grid.ofRows
private theorem box10544_9_gram21_run32_eq : (box10544_9_gram21_run0.bind (run row10544Orientation.signs 32 0x90629271726190319130613021309310321093a8a3b7638721b461846084ba74a86472a380a3ba93b193906292b1b2402130b4986498a3b74296b986a086b26563b486946084a674)) = box10544_9_gram21_run32 := by decide +kernel

private def box10544_9_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_9_gram21_run32.bind (run row10544Orientation.signs 4 0x9062927172619031))).map Grid.toRows)
private def box10544_9_gram21_run64 : Option (Grid 12) := box10544_9_gram21_run64Rows.map Grid.ofRows
private theorem box10544_9_gram21_run64_eq : (box10544_9_gram21_run32.bind (run row10544Orientation.signs 4 0x9062927172619031)) = box10544_9_gram21_run64 := by decide +kernel

private theorem box10544_9_gram21_run : box10544_9_gram20_left.bind (run row10544Orientation.signs 68 0x90629271726190319130613021309310321093a8a3b7638721b461846084ba74a86472a380a3ba93b193906292b1b2402130b4986498a3b74296b986a086b26563b486946084a6746174ba93b193b04365b292b140313240431064984296b986869492b1b9714031649842b6b9868694a094a97471834391903164986487978491848674b1748174) = box10544_9_gram21_run64 :=
  run_from_eq row10544Orientation.signs 32 36 0x90629271726190319130613021309310321093a8a3b7638721b461846084ba74a86472a380a3ba93b193906292b1b2402130b4986498a3b74296b986a086b26563b486946084a6746174ba93b193b04365b292b140313240431064984296b986869492b1b9714031649842b6b9868694a094a97471834391903164986487978491848674b1748174 box10544_9_gram21_run0_eq (run_from_eq row10544Orientation.signs 32 4 0x90629271726190319130613021309310321093a8a3b7638721b461846084ba74a86472a380a3ba93b193906292b1b2402130b4986498a3b74296b986a086b26563b486946084a674 box10544_9_gram21_run32_eq (box10544_9_gram21_run64_eq))

def box10544_9_gram21 : Tree 12 := .close 68 0x90629271726190319130613021309310321093a8a3b7638721b461846084ba74a86472a380a3ba93b193906292b1b2402130b4986498a3b74296b986a086b26563b486946084a6746174ba93b193b04365b292b140313240431064984296b986869492b1b9714031649842b6b9868694a094a97471834391903164986487978491848674b1748174
private theorem box10544_9_gram21_checked : box10544_9_gram21.checkToFrom row10544Orientation.signs (fun _ => false) box10544_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box10544_9_gram21_run (by decide +kernel)

private theorem box10544_9_gram22_run : box10544_9_gram20_right.bind (run row10544Orientation.signs 0 0x0) = box10544_9_gram20_right :=
  run_from_zero row10544Orientation.signs 0 box10544_9_gram20_right

private def box10544_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_9_gram20_right 0 0 7 8 (105100379088679) false).map Grid.toRows)
private def box10544_9_gram22_left : Option (Grid 12) := box10544_9_gram22_leftRows.map Grid.ofRows
private theorem box10544_9_gram22_left_eq : splitChild? row10544Orientation.signs box10544_9_gram20_right 0 0 7 8 (105100379088679) false = box10544_9_gram22_left := by decide +kernel

private def box10544_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_9_gram20_right 0 0 7 8 (105100379088679) true).map Grid.toRows)
private def box10544_9_gram22_right : Option (Grid 12) := box10544_9_gram22_rightRows.map Grid.ofRows
private theorem box10544_9_gram22_right_eq : splitChild? row10544Orientation.signs box10544_9_gram20_right 0 0 7 8 (105100379088679) true = box10544_9_gram22_right := by decide +kernel

private def box10544_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_9_gram22_left.bind (run row10544Orientation.signs 18 0x908490629271403143104387729660b491849271403172a843b7b487b3879784a8748174))).map Grid.toRows)
private def box10544_9_gram23_run0 : Option (Grid 12) := box10544_9_gram23_run0Rows.map Grid.ofRows
private theorem box10544_9_gram23_run0_eq : (box10544_9_gram22_left.bind (run row10544Orientation.signs 18 0x908490629271403143104387729660b491849271403172a843b7b487b3879784a8748174)) = box10544_9_gram23_run0 := by decide +kernel

private theorem box10544_9_gram23_run : box10544_9_gram22_left.bind (run row10544Orientation.signs 18 0x908490629271403143104387729660b491849271403172a843b7b487b3879784a8748174) = box10544_9_gram23_run0 :=
  box10544_9_gram23_run0_eq

def box10544_9_gram23 : Tree 12 := .close 18 0x908490629271403143104387729660b491849271403172a843b7b487b3879784a8748174
private theorem box10544_9_gram23_checked : box10544_9_gram23.checkToFrom row10544Orientation.signs (fun _ => false) box10544_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box10544_9_gram23_run (by decide +kernel)

private def box10544_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_9_gram22_right.bind (run row10544Orientation.signs 32 0x4098809490629231403132409130431093b842b64296b9866074b9439062927170314031431064988694908460847183403172a8649843b7b4876487b387978486748174))).map Grid.toRows)
private def box10544_9_gram24_run0 : Option (Grid 12) := box10544_9_gram24_run0Rows.map Grid.ofRows
private theorem box10544_9_gram24_run0_eq : (box10544_9_gram22_right.bind (run row10544Orientation.signs 32 0x4098809490629231403132409130431093b842b64296b9866074b9439062927170314031431064988694908460847183403172a8649843b7b4876487b387978486748174)) = box10544_9_gram24_run0 := by decide +kernel

private def box10544_9_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_9_gram24_run0.bind (run row10544Orientation.signs 2 0x40988094))).map Grid.toRows)
private def box10544_9_gram24_run32 : Option (Grid 12) := box10544_9_gram24_run32Rows.map Grid.ofRows
private theorem box10544_9_gram24_run32_eq : (box10544_9_gram24_run0.bind (run row10544Orientation.signs 2 0x40988094)) = box10544_9_gram24_run32 := by decide +kernel

private theorem box10544_9_gram24_run : box10544_9_gram22_right.bind (run row10544Orientation.signs 34 0x4098809490629231403132409130431093b842b64296b9866074b9439062927170314031431064988694908460847183403172a8649843b7b4876487b387978486748174) = box10544_9_gram24_run32 :=
  run_from_eq row10544Orientation.signs 32 2 0x4098809490629231403132409130431093b842b64296b9866074b9439062927170314031431064988694908460847183403172a8649843b7b4876487b387978486748174 box10544_9_gram24_run0_eq (box10544_9_gram24_run32_eq)

def box10544_9_gram24 : Tree 12 := .close 34 0x4098809490629231403132409130431093b842b64296b9866074b9439062927170314031431064988694908460847183403172a8649843b7b4876487b387978486748174
private theorem box10544_9_gram24_checked : box10544_9_gram24.checkToFrom row10544Orientation.signs (fun _ => false) box10544_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box10544_9_gram24_run (by decide +kernel)

def box10544_9_gram22 : Tree 12 := .split 0 0x0 7 8 (105100379088679) box10544_9_gram23 box10544_9_gram24
private theorem box10544_9_gram22_checked : box10544_9_gram22.checkToFrom row10544Orientation.signs (fun _ => false) box10544_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box10544_9_gram22_run box10544_9_gram22_left_eq box10544_9_gram22_right_eq box10544_9_gram23_checked box10544_9_gram24_checked

def box10544_9_gram20 : Tree 12 := .split 15 0x64988694649886946498869464988694b183b073ba87a6876487b3878174 4 7 (-80644609491849) box10544_9_gram21 box10544_9_gram22
private theorem box10544_9_gram20_checked : box10544_9_gram20.checkToFrom row10544Orientation.signs (fun _ => false) box10544_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box10544_9_gram20_run box10544_9_gram20_left_eq box10544_9_gram20_right_eq box10544_9_gram21_checked box10544_9_gram22_checked

def box10544_9_gram14 : Tree 12 := .split 0 0x0 7 8 (94025310069167) box10544_9_gram15 box10544_9_gram20
private theorem box10544_9_gram14_checked : box10544_9_gram14.checkToFrom row10544Orientation.signs (fun _ => false) box10544_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box10544_9_gram14_run box10544_9_gram14_left_eq box10544_9_gram14_right_eq box10544_9_gram15_checked box10544_9_gram20_checked

private def box10544_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_9_gram13_right.bind (run row10544Orientation.signs 32 0x70427291403142b04290927021709740973042a7b08772969076978490847084b074807474838073704392b14391b971403143109184b183b0738143439140314310918481434391403143b7978491848174))).map Grid.toRows)
private def box10544_9_gram25_run0 : Option (Grid 12) := box10544_9_gram25_run0Rows.map Grid.ofRows
private theorem box10544_9_gram25_run0_eq : (box10544_9_gram13_right.bind (run row10544Orientation.signs 32 0x70427291403142b04290927021709740973042a7b08772969076978490847084b074807474838073704392b14391b971403143109184b183b0738143439140314310918481434391403143b7978491848174)) = box10544_9_gram25_run0 := by decide +kernel

private def box10544_9_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_9_gram25_run0.bind (run row10544Orientation.signs 9 0x70427291403142b042909270217097409730))).map Grid.toRows)
private def box10544_9_gram25_run32 : Option (Grid 12) := box10544_9_gram25_run32Rows.map Grid.ofRows
private theorem box10544_9_gram25_run32_eq : (box10544_9_gram25_run0.bind (run row10544Orientation.signs 9 0x70427291403142b042909270217097409730)) = box10544_9_gram25_run32 := by decide +kernel

private theorem box10544_9_gram25_run : box10544_9_gram13_right.bind (run row10544Orientation.signs 41 0x70427291403142b04290927021709740973042a7b08772969076978490847084b074807474838073704392b14391b971403143109184b183b0738143439140314310918481434391403143b7978491848174) = box10544_9_gram25_run32 :=
  run_from_eq row10544Orientation.signs 32 9 0x70427291403142b04290927021709740973042a7b08772969076978490847084b074807474838073704392b14391b971403143109184b183b0738143439140314310918481434391403143b7978491848174 box10544_9_gram25_run0_eq (box10544_9_gram25_run32_eq)

def box10544_9_gram25 : Tree 12 := .close 41 0x70427291403142b04290927021709740973042a7b08772969076978490847084b074807474838073704392b14391b971403143109184b183b0738143439140314310918481434391403143b7978491848174
private theorem box10544_9_gram25_checked : box10544_9_gram25.checkToFrom row10544Orientation.signs (fun _ => false) box10544_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box10544_9_gram25_run (by decide +kernel)

def box10544_9_gram13 : Tree 12 := .split 1 0xb387 4 7 (-61535541948537) box10544_9_gram14 box10544_9_gram25
private theorem box10544_9_gram13_checked : box10544_9_gram13.checkToFrom row10544Orientation.signs (fun _ => false) box10544_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box10544_9_gram13_run box10544_9_gram13_left_eq box10544_9_gram13_right_eq box10544_9_gram14_checked box10544_9_gram25_checked

def box10544_9_gram11 : Tree 12 := .split 0 0x0 7 8 (71875172030143) box10544_9_gram12 box10544_9_gram13
private theorem box10544_9_gram11_checked : box10544_9_gram11.checkToFrom row10544Orientation.signs (fun _ => false) box10544_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box10544_9_gram11_run box10544_9_gram11_left_eq box10544_9_gram11_right_eq box10544_9_gram12_checked box10544_9_gram13_checked

def box10544_9_gram1 : Tree 12 := .split 13 0x814343104031431064984031431086b940314310708340314310 4 7 (-99753677035160) box10544_9_gram2 box10544_9_gram11
private theorem box10544_9_gram1_checked : box10544_9_gram1.checkToFrom row10544Orientation.signs (fun _ => false) box10544_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box10544_9_gram1_run box10544_9_gram1_left_eq box10544_9_gram1_right_eq box10544_9_gram2_checked box10544_9_gram11_checked

private def box10544_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_9_gram0_right.bind (run row10544Orientation.signs 14 0x43107183814340314310403143104031431064878794403174804310))).map Grid.toRows)
private def box10544_9_gram26_run0 : Option (Grid 12) := box10544_9_gram26_run0Rows.map Grid.ofRows
private theorem box10544_9_gram26_run0_eq : (box10544_9_gram0_right.bind (run row10544Orientation.signs 14 0x43107183814340314310403143104031431064878794403174804310)) = box10544_9_gram26_run0 := by decide +kernel

private theorem box10544_9_gram26_run : box10544_9_gram0_right.bind (run row10544Orientation.signs 14 0x43107183814340314310403143104031431064878794403174804310) = box10544_9_gram26_run0 :=
  box10544_9_gram26_run0_eq

private def box10544_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_9_gram26_run0 0 0 4 7 (-78438875039453) false).map Grid.toRows)
private def box10544_9_gram26_left : Option (Grid 12) := box10544_9_gram26_leftRows.map Grid.ofRows
private theorem box10544_9_gram26_left_eq : splitChild? row10544Orientation.signs box10544_9_gram26_run0 0 0 4 7 (-78438875039453) false = box10544_9_gram26_left := by decide +kernel

private def box10544_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_9_gram26_run0 0 0 4 7 (-78438875039453) true).map Grid.toRows)
private def box10544_9_gram26_right : Option (Grid 12) := box10544_9_gram26_rightRows.map Grid.ofRows
private theorem box10544_9_gram26_right_eq : splitChild? row10544Orientation.signs box10544_9_gram26_run0 0 0 4 7 (-78438875039453) true = box10544_9_gram26_right := by decide +kernel

private def box10544_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_9_gram26_left.bind (run row10544Orientation.signs 5 0x84968694649864878674))).map Grid.toRows)
private def box10544_9_gram27_run0 : Option (Grid 12) := box10544_9_gram27_run0Rows.map Grid.ofRows
private theorem box10544_9_gram27_run0_eq : (box10544_9_gram26_left.bind (run row10544Orientation.signs 5 0x84968694649864878674)) = box10544_9_gram27_run0 := by decide +kernel

private theorem box10544_9_gram27_run : box10544_9_gram26_left.bind (run row10544Orientation.signs 5 0x84968694649864878674) = box10544_9_gram27_run0 :=
  box10544_9_gram27_run0_eq

def box10544_9_gram27 : Tree 12 := .close 5 0x84968694649864878674
private theorem box10544_9_gram27_checked : box10544_9_gram27.checkToFrom row10544Orientation.signs (fun _ => false) box10544_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box10544_9_gram27_run (by decide +kernel)

private def box10544_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_9_gram26_right.bind (run row10544Orientation.signs 3 0x649886a79784))).map Grid.toRows)
private def box10544_9_gram28_run0 : Option (Grid 12) := box10544_9_gram28_run0Rows.map Grid.ofRows
private theorem box10544_9_gram28_run0_eq : (box10544_9_gram26_right.bind (run row10544Orientation.signs 3 0x649886a79784)) = box10544_9_gram28_run0 := by decide +kernel

private theorem box10544_9_gram28_run : box10544_9_gram26_right.bind (run row10544Orientation.signs 3 0x649886a79784) = box10544_9_gram28_run0 :=
  box10544_9_gram28_run0_eq

private def box10544_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_9_gram28_run0 0 0 4 7 (-50878140950684) false).map Grid.toRows)
private def box10544_9_gram28_left : Option (Grid 12) := box10544_9_gram28_leftRows.map Grid.ofRows
private theorem box10544_9_gram28_left_eq : splitChild? row10544Orientation.signs box10544_9_gram28_run0 0 0 4 7 (-50878140950684) false = box10544_9_gram28_left := by decide +kernel

private def box10544_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_9_gram28_run0 0 0 4 7 (-50878140950684) true).map Grid.toRows)
private def box10544_9_gram28_right : Option (Grid 12) := box10544_9_gram28_rightRows.map Grid.ofRows
private theorem box10544_9_gram28_right_eq : splitChild? row10544Orientation.signs box10544_9_gram28_run0 0 0 4 7 (-50878140950684) true = box10544_9_gram28_right := by decide +kernel

private def box10544_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_9_gram28_left.bind (run row10544Orientation.signs 32 0x90848073906270919271726140316130213043b963b872a8b98663b4869460846174827390624031324043b964984296b98686946184608492716498427661a4869471837083b94372a86498a6876487b3878794a1949784a9748674a1748174))).map Grid.toRows)
private def box10544_9_gram29_run0 : Option (Grid 12) := box10544_9_gram29_run0Rows.map Grid.ofRows
private theorem box10544_9_gram29_run0_eq : (box10544_9_gram28_left.bind (run row10544Orientation.signs 32 0x90848073906270919271726140316130213043b963b872a8b98663b4869460846174827390624031324043b964984296b98686946184608492716498427661a4869471837083b94372a86498a6876487b3878794a1949784a9748674a1748174)) = box10544_9_gram29_run0 := by decide +kernel

private def box10544_9_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_9_gram29_run0.bind (run row10544Orientation.signs 16 0x90848073906270919271726140316130213043b963b872a8b98663b486946084))).map Grid.toRows)
private def box10544_9_gram29_run32 : Option (Grid 12) := box10544_9_gram29_run32Rows.map Grid.ofRows
private theorem box10544_9_gram29_run32_eq : (box10544_9_gram29_run0.bind (run row10544Orientation.signs 16 0x90848073906270919271726140316130213043b963b872a8b98663b486946084)) = box10544_9_gram29_run32 := by decide +kernel

private theorem box10544_9_gram29_run : box10544_9_gram28_left.bind (run row10544Orientation.signs 48 0x90848073906270919271726140316130213043b963b872a8b98663b4869460846174827390624031324043b964984296b98686946184608492716498427661a4869471837083b94372a86498a6876487b3878794a1949784a9748674a1748174) = box10544_9_gram29_run32 :=
  run_from_eq row10544Orientation.signs 32 16 0x90848073906270919271726140316130213043b963b872a8b98663b4869460846174827390624031324043b964984296b98686946184608492716498427661a4869471837083b94372a86498a6876487b3878794a1949784a9748674a1748174 box10544_9_gram29_run0_eq (box10544_9_gram29_run32_eq)

def box10544_9_gram29 : Tree 12 := .close 48 0x90848073906270919271726140316130213043b963b872a8b98663b4869460846174827390624031324043b964984296b98686946184608492716498427661a4869471837083b94372a86498a6876487b3878794a1949784a9748674a1748174
private theorem box10544_9_gram29_checked : box10544_9_gram29.checkToFrom row10544Orientation.signs (fun _ => false) box10544_9_gram28_left = true :=
  Tree.checkToFrom_close_eq box10544_9_gram29_run (by decide +kernel)

private def box10544_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_9_gram28_right.bind (run row10544Orientation.signs 32 0x9720971072a870949084827370439062927170314031324021304310421072a8608491747183827381434391403132404310421081949174718381434391403143109174718381434391403142a78194917471838143439172a8649886a7879497849174))).map Grid.toRows)
private def box10544_9_gram30_run0 : Option (Grid 12) := box10544_9_gram30_run0Rows.map Grid.ofRows
private theorem box10544_9_gram30_run0_eq : (box10544_9_gram28_right.bind (run row10544Orientation.signs 32 0x9720971072a870949084827370439062927170314031324021304310421072a8608491747183827381434391403132404310421081949174718381434391403143109174718381434391403142a78194917471838143439172a8649886a7879497849174)) = box10544_9_gram30_run0 := by decide +kernel

private def box10544_9_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_9_gram30_run0.bind (run row10544Orientation.signs 18 0x9720971072a870949084827370439062927170314031324021304310421072a860849174))).map Grid.toRows)
private def box10544_9_gram30_run32 : Option (Grid 12) := box10544_9_gram30_run32Rows.map Grid.ofRows
private theorem box10544_9_gram30_run32_eq : (box10544_9_gram30_run0.bind (run row10544Orientation.signs 18 0x9720971072a870949084827370439062927170314031324021304310421072a860849174)) = box10544_9_gram30_run32 := by decide +kernel

private theorem box10544_9_gram30_run : box10544_9_gram28_right.bind (run row10544Orientation.signs 50 0x9720971072a870949084827370439062927170314031324021304310421072a8608491747183827381434391403132404310421081949174718381434391403143109174718381434391403142a78194917471838143439172a8649886a7879497849174) = box10544_9_gram30_run32 :=
  run_from_eq row10544Orientation.signs 32 18 0x9720971072a870949084827370439062927170314031324021304310421072a8608491747183827381434391403132404310421081949174718381434391403143109174718381434391403142a78194917471838143439172a8649886a7879497849174 box10544_9_gram30_run0_eq (box10544_9_gram30_run32_eq)

def box10544_9_gram30 : Tree 12 := .close 50 0x9720971072a870949084827370439062927170314031324021304310421072a8608491747183827381434391403132404310421081949174718381434391403143109174718381434391403142a78194917471838143439172a8649886a7879497849174
private theorem box10544_9_gram30_checked : box10544_9_gram30.checkToFrom row10544Orientation.signs (fun _ => false) box10544_9_gram28_right = true :=
  Tree.checkToFrom_close_eq box10544_9_gram30_run (by decide +kernel)

def box10544_9_gram28 : Tree 12 := .split 3 0x649886a79784 4 7 (-50878140950684) box10544_9_gram29 box10544_9_gram30
private theorem box10544_9_gram28_checked : box10544_9_gram28.checkToFrom row10544Orientation.signs (fun _ => false) box10544_9_gram26_right = true :=
  Tree.checkToFrom_split_eq box10544_9_gram28_run box10544_9_gram28_left_eq box10544_9_gram28_right_eq box10544_9_gram29_checked box10544_9_gram30_checked

def box10544_9_gram26 : Tree 12 := .split 14 0x43107183814340314310403143104031431064878794403174804310 4 7 (-78438875039453) box10544_9_gram27 box10544_9_gram28
private theorem box10544_9_gram26_checked : box10544_9_gram26.checkToFrom row10544Orientation.signs (fun _ => false) box10544_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box10544_9_gram26_run box10544_9_gram26_left_eq box10544_9_gram26_right_eq box10544_9_gram27_checked box10544_9_gram28_checked

def box10544_9_gram0 : Tree 12 := .split 15 0x4031213043103210903140312130321082b6b265908365b2439121303210 7 8 (116175448108191) box10544_9_gram1 box10544_9_gram26
private theorem box10544_9_gram0_checked : box10544_9_gram0.checkToFrom row10544Orientation.signs (fun _ => false) box10544_9_start = true :=
  Tree.checkToFrom_split_eq box10544_9_gram0_run box10544_9_gram0_left_eq box10544_9_gram0_right_eq box10544_9_gram1_checked box10544_9_gram26_checked

def box10544_9 : CoherenceTree 12 := .box box10544_9_gram0

theorem box10544_9_checked : box10544_9.withAngles row10544Pattern row10544Orientation.signs row10544Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10544Pattern) (s := row10544Orientation.signs) (cuts := row10544Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box10544_9_gram0)
    box10544_9_start_eq box10544_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
