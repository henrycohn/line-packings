module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10544 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10544_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10544Pattern row10544Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box10544_10_start : Option (Grid 12) := box10544_10_startRows.map Grid.ofRows
private theorem box10544_10_start_eq : (some (angleStart row10544Pattern row10544Cuts (207482242207841, 207851678114774))) = box10544_10_start := by decide +kernel

private def box10544_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_start.bind (run row10544Orientation.signs 18 0x213032102130321021303210b2652130321065b240312130321082b6b265908343912130))).map Grid.toRows)
private def box10544_10_gram0_run0 : Option (Grid 12) := box10544_10_gram0_run0Rows.map Grid.ofRows
private theorem box10544_10_gram0_run0_eq : (box10544_10_start.bind (run row10544Orientation.signs 18 0x213032102130321021303210b2652130321065b240312130321082b6b265908343912130)) = box10544_10_gram0_run0 := by decide +kernel

private theorem box10544_10_gram0_run : box10544_10_start.bind (run row10544Orientation.signs 18 0x213032102130321021303210b2652130321065b240312130321082b6b265908343912130) = box10544_10_gram0_run0 :=
  box10544_10_gram0_run0_eq

private def box10544_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_10_gram0_run0 0 0 7 8 (115739977487955) false).map Grid.toRows)
private def box10544_10_gram0_left : Option (Grid 12) := box10544_10_gram0_leftRows.map Grid.ofRows
private theorem box10544_10_gram0_left_eq : splitChild? row10544Orientation.signs box10544_10_gram0_run0 0 0 7 8 (115739977487955) false = box10544_10_gram0_left := by decide +kernel

private def box10544_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_10_gram0_run0 0 0 7 8 (115739977487955) true).map Grid.toRows)
private def box10544_10_gram0_right : Option (Grid 12) := box10544_10_gram0_rightRows.map Grid.ofRows
private theorem box10544_10_gram0_right_eq : splitChild? row10544Orientation.signs box10544_10_gram0_run0 0 0 7 8 (115739977487955) true = box10544_10_gram0_right := by decide +kernel

private def box10544_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram0_left.bind (run row10544Orientation.signs 17 0x64988143b043431086b9b9434031431040314310b07340314310b387708340314310))).map Grid.toRows)
private def box10544_10_gram1_run0 : Option (Grid 12) := box10544_10_gram1_run0Rows.map Grid.ofRows
private theorem box10544_10_gram1_run0_eq : (box10544_10_gram0_left.bind (run row10544Orientation.signs 17 0x64988143b043431086b9b9434031431040314310b07340314310b387708340314310)) = box10544_10_gram1_run0 := by decide +kernel

private theorem box10544_10_gram1_run : box10544_10_gram0_left.bind (run row10544Orientation.signs 17 0x64988143b043431086b9b9434031431040314310b07340314310b387708340314310) = box10544_10_gram1_run0 :=
  box10544_10_gram1_run0_eq

private def box10544_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_10_gram1_run0 0 0 4 7 (-99414132292514) false).map Grid.toRows)
private def box10544_10_gram1_left : Option (Grid 12) := box10544_10_gram1_leftRows.map Grid.ofRows
private theorem box10544_10_gram1_left_eq : splitChild? row10544Orientation.signs box10544_10_gram1_run0 0 0 4 7 (-99414132292514) false = box10544_10_gram1_left := by decide +kernel

private def box10544_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_10_gram1_run0 0 0 4 7 (-99414132292514) true).map Grid.toRows)
private def box10544_10_gram1_right : Option (Grid 12) := box10544_10_gram1_rightRows.map Grid.ofRows
private theorem box10544_10_gram1_right_eq : splitChild? row10544Orientation.signs box10544_10_gram1_run0 0 0 4 7 (-99414132292514) true = box10544_10_gram1_right := by decide +kernel

private def box10544_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram1_left.bind (run row10544Orientation.signs 2 0x74b1b183))).map Grid.toRows)
private def box10544_10_gram2_run0 : Option (Grid 12) := box10544_10_gram2_run0Rows.map Grid.ofRows
private theorem box10544_10_gram2_run0_eq : (box10544_10_gram1_left.bind (run row10544Orientation.signs 2 0x74b1b183)) = box10544_10_gram2_run0 := by decide +kernel

private theorem box10544_10_gram2_run : box10544_10_gram1_left.bind (run row10544Orientation.signs 2 0x74b1b183) = box10544_10_gram2_run0 :=
  box10544_10_gram2_run0_eq

private def box10544_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_10_gram2_run0 0 0 7 8 (72169078944148) false).map Grid.toRows)
private def box10544_10_gram2_left : Option (Grid 12) := box10544_10_gram2_leftRows.map Grid.ofRows
private theorem box10544_10_gram2_left_eq : splitChild? row10544Orientation.signs box10544_10_gram2_run0 0 0 7 8 (72169078944148) false = box10544_10_gram2_left := by decide +kernel

private def box10544_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_10_gram2_run0 0 0 7 8 (72169078944148) true).map Grid.toRows)
private def box10544_10_gram2_right : Option (Grid 12) := box10544_10_gram2_rightRows.map Grid.ofRows
private theorem box10544_10_gram2_right_eq : splitChild? row10544Orientation.signs box10544_10_gram2_run0 0 0 7 8 (72169078944148) true = box10544_10_gram2_right := by decide +kernel

private def box10544_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram2_left.bind (run row10544Orientation.signs 32 0x90629261923121303210219661b492b1b96161b06498b98661b460b486949084b183b07340b164b061b0b4806498b38760b4869487b3b183b07364b0b387b07470838173))).map Grid.toRows)
private def box10544_10_gram3_run0 : Option (Grid 12) := box10544_10_gram3_run0Rows.map Grid.ofRows
private theorem box10544_10_gram3_run0_eq : (box10544_10_gram2_left.bind (run row10544Orientation.signs 32 0x90629261923121303210219661b492b1b96161b06498b98661b460b486949084b183b07340b164b061b0b4806498b38760b4869487b3b183b07364b0b387b07470838173)) = box10544_10_gram3_run0 := by decide +kernel

private def box10544_10_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram3_run0.bind (run row10544Orientation.signs 2 0x90629261))).map Grid.toRows)
private def box10544_10_gram3_run32 : Option (Grid 12) := box10544_10_gram3_run32Rows.map Grid.ofRows
private theorem box10544_10_gram3_run32_eq : (box10544_10_gram3_run0.bind (run row10544Orientation.signs 2 0x90629261)) = box10544_10_gram3_run32 := by decide +kernel

private theorem box10544_10_gram3_run : box10544_10_gram2_left.bind (run row10544Orientation.signs 34 0x90629261923121303210219661b492b1b96161b06498b98661b460b486949084b183b07340b164b061b0b4806498b38760b4869487b3b183b07364b0b387b07470838173) = box10544_10_gram3_run32 :=
  run_from_eq row10544Orientation.signs 32 2 0x90629261923121303210219661b492b1b96161b06498b98661b460b486949084b183b07340b164b061b0b4806498b38760b4869487b3b183b07364b0b387b07470838173 box10544_10_gram3_run0_eq (box10544_10_gram3_run32_eq)

def box10544_10_gram3 : Tree 12 := .close 34 0x90629261923121303210219661b492b1b96161b06498b98661b460b486949084b183b07340b164b061b0b4806498b38760b4869487b3b183b07364b0b387b07470838173
private theorem box10544_10_gram3_checked : box10544_10_gram3.checkToFrom row10544Orientation.signs (fun _ => false) box10544_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box10544_10_gram3_run (by decide +kernel)

private def box10544_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram2_right.bind (run row10544Orientation.signs 2 0x42b66487))).map Grid.toRows)
private def box10544_10_gram4_run0 : Option (Grid 12) := box10544_10_gram4_run0Rows.map Grid.ofRows
private theorem box10544_10_gram4_run0_eq : (box10544_10_gram2_right.bind (run row10544Orientation.signs 2 0x42b66487)) = box10544_10_gram4_run0 := by decide +kernel

private theorem box10544_10_gram4_run : box10544_10_gram2_right.bind (run row10544Orientation.signs 2 0x42b66487) = box10544_10_gram4_run0 :=
  box10544_10_gram4_run0_eq

private def box10544_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_10_gram4_run0 0 0 4 7 (-128960912953184) false).map Grid.toRows)
private def box10544_10_gram4_left : Option (Grid 12) := box10544_10_gram4_leftRows.map Grid.ofRows
private theorem box10544_10_gram4_left_eq : splitChild? row10544Orientation.signs box10544_10_gram4_run0 0 0 4 7 (-128960912953184) false = box10544_10_gram4_left := by decide +kernel

private def box10544_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_10_gram4_run0 0 0 4 7 (-128960912953184) true).map Grid.toRows)
private def box10544_10_gram4_right : Option (Grid 12) := box10544_10_gram4_rightRows.map Grid.ofRows
private theorem box10544_10_gram4_right_eq : splitChild? row10544Orientation.signs box10544_10_gram4_run0 0 0 4 7 (-128960912953184) true = box10544_10_gram4_right := by decide +kernel

private def box10544_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram4_left.bind (run row10544Orientation.signs 1 0x8174))).map Grid.toRows)
private def box10544_10_gram5_run0 : Option (Grid 12) := box10544_10_gram5_run0Rows.map Grid.ofRows
private theorem box10544_10_gram5_run0_eq : (box10544_10_gram4_left.bind (run row10544Orientation.signs 1 0x8174)) = box10544_10_gram5_run0 := by decide +kernel

private theorem box10544_10_gram5_run : box10544_10_gram4_left.bind (run row10544Orientation.signs 1 0x8174) = box10544_10_gram5_run0 :=
  box10544_10_gram5_run0_eq

def box10544_10_gram5 : Tree 12 := .close 1 0x8174
private theorem box10544_10_gram5_checked : box10544_10_gram5.checkToFrom row10544Orientation.signs (fun _ => false) box10544_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box10544_10_gram5_run (by decide +kernel)

private def box10544_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram4_right.bind (run row10544Orientation.signs 13 0x6498869464988694649886947183439190316498869491848174))).map Grid.toRows)
private def box10544_10_gram6_run0 : Option (Grid 12) := box10544_10_gram6_run0Rows.map Grid.ofRows
private theorem box10544_10_gram6_run0_eq : (box10544_10_gram4_right.bind (run row10544Orientation.signs 13 0x6498869464988694649886947183439190316498869491848174)) = box10544_10_gram6_run0 := by decide +kernel

private theorem box10544_10_gram6_run : box10544_10_gram4_right.bind (run row10544Orientation.signs 13 0x6498869464988694649886947183439190316498869491848174) = box10544_10_gram6_run0 :=
  box10544_10_gram6_run0_eq

private def box10544_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_10_gram6_run0 0 0 7 8 (93954528216051) false).map Grid.toRows)
private def box10544_10_gram6_left : Option (Grid 12) := box10544_10_gram6_leftRows.map Grid.ofRows
private theorem box10544_10_gram6_left_eq : splitChild? row10544Orientation.signs box10544_10_gram6_run0 0 0 7 8 (93954528216051) false = box10544_10_gram6_left := by decide +kernel

private def box10544_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_10_gram6_run0 0 0 7 8 (93954528216051) true).map Grid.toRows)
private def box10544_10_gram6_right : Option (Grid 12) := box10544_10_gram6_rightRows.map Grid.ofRows
private theorem box10544_10_gram6_right_eq : splitChild? row10544Orientation.signs box10544_10_gram6_run0 0 0 7 8 (93954528216051) true = box10544_10_gram6_right := by decide +kernel

private def box10544_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram6_left.bind (run row10544Orientation.signs 32 0x42969231324021304296923132402130429692313240213042969231324042969231213032404296923132406130213063b84296869461843240613064984296869460846498869492b1326063b86498b98686946084b183b94340316498b3876387438786947083))).map Grid.toRows)
private def box10544_10_gram7_run0 : Option (Grid 12) := box10544_10_gram7_run0Rows.map Grid.ofRows
private theorem box10544_10_gram7_run0_eq : (box10544_10_gram6_left.bind (run row10544Orientation.signs 32 0x42969231324021304296923132402130429692313240213042969231324042969231213032404296923132406130213063b84296869461843240613064984296869460846498869492b1326063b86498b98686946084b183b94340316498b3876387438786947083)) = box10544_10_gram7_run0 := by decide +kernel

private def box10544_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram7_run0.bind (run row10544Orientation.signs 20 0x42969231324021304296923132402130429692313240213042969231324042969231213032404296))).map Grid.toRows)
private def box10544_10_gram7_run32 : Option (Grid 12) := box10544_10_gram7_run32Rows.map Grid.ofRows
private theorem box10544_10_gram7_run32_eq : (box10544_10_gram7_run0.bind (run row10544Orientation.signs 20 0x42969231324021304296923132402130429692313240213042969231324042969231213032404296)) = box10544_10_gram7_run32 := by decide +kernel

private theorem box10544_10_gram7_run : box10544_10_gram6_left.bind (run row10544Orientation.signs 52 0x42969231324021304296923132402130429692313240213042969231324042969231213032404296923132406130213063b84296869461843240613064984296869460846498869492b1326063b86498b98686946084b183b94340316498b3876387438786947083) = box10544_10_gram7_run32 :=
  run_from_eq row10544Orientation.signs 32 20 0x42969231324021304296923132402130429692313240213042969231324042969231213032404296923132406130213063b84296869461843240613064984296869460846498869492b1326063b86498b98686946084b183b94340316498b3876387438786947083 box10544_10_gram7_run0_eq (box10544_10_gram7_run32_eq)

private def box10544_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_10_gram7_run32 0 0 4 7 (-114187522622849) false).map Grid.toRows)
private def box10544_10_gram7_left : Option (Grid 12) := box10544_10_gram7_leftRows.map Grid.ofRows
private theorem box10544_10_gram7_left_eq : splitChild? row10544Orientation.signs box10544_10_gram7_run32 0 0 4 7 (-114187522622849) false = box10544_10_gram7_left := by decide +kernel

private def box10544_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_10_gram7_run32 0 0 4 7 (-114187522622849) true).map Grid.toRows)
private def box10544_10_gram7_right : Option (Grid 12) := box10544_10_gram7_rightRows.map Grid.ofRows
private theorem box10544_10_gram7_right_eq : splitChild? row10544Orientation.signs box10544_10_gram7_run32 0 0 4 7 (-114187522622849) true = box10544_10_gram7_right := by decide +kernel

private def box10544_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram7_left.bind (run row10544Orientation.signs 14 0x72917290217072607130971060877086978470848674906292313240))).map Grid.toRows)
private def box10544_10_gram8_run0 : Option (Grid 12) := box10544_10_gram8_run0Rows.map Grid.ofRows
private theorem box10544_10_gram8_run0_eq : (box10544_10_gram7_left.bind (run row10544Orientation.signs 14 0x72917290217072607130971060877086978470848674906292313240)) = box10544_10_gram8_run0 := by decide +kernel

private theorem box10544_10_gram8_run : box10544_10_gram7_left.bind (run row10544Orientation.signs 14 0x72917290217072607130971060877086978470848674906292313240) = box10544_10_gram8_run0 :=
  box10544_10_gram8_run0_eq

def box10544_10_gram8 : Tree 12 := .close 14 0x72917290217072607130971060877086978470848674906292313240
private theorem box10544_10_gram8_checked : box10544_10_gram8.checkToFrom row10544Orientation.signs (fun _ => false) box10544_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box10544_10_gram8_run (by decide +kernel)

private def box10544_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram7_right.bind (run row10544Orientation.signs 11 0x4310409880949062927197617261213072b497643240))).map Grid.toRows)
private def box10544_10_gram9_run0 : Option (Grid 12) := box10544_10_gram9_run0Rows.map Grid.ofRows
private theorem box10544_10_gram9_run0_eq : (box10544_10_gram7_right.bind (run row10544Orientation.signs 11 0x4310409880949062927197617261213072b497643240)) = box10544_10_gram9_run0 := by decide +kernel

private theorem box10544_10_gram9_run : box10544_10_gram7_right.bind (run row10544Orientation.signs 11 0x4310409880949062927197617261213072b497643240) = box10544_10_gram9_run0 :=
  box10544_10_gram9_run0_eq

def box10544_10_gram9 : Tree 12 := .close 11 0x4310409880949062927197617261213072b497643240
private theorem box10544_10_gram9_checked : box10544_10_gram9.checkToFrom row10544Orientation.signs (fun _ => false) box10544_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box10544_10_gram9_run (by decide +kernel)

def box10544_10_gram7 : Tree 12 := .split 52 0x42969231324021304296923132402130429692313240213042969231324042969231213032404296923132406130213063b84296869461843240613064984296869460846498869492b1326063b86498b98686946084b183b94340316498b3876387438786947083 4 7 (-114187522622849) box10544_10_gram8 box10544_10_gram9
private theorem box10544_10_gram7_checked : box10544_10_gram7.checkToFrom row10544Orientation.signs (fun _ => false) box10544_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box10544_10_gram7_run box10544_10_gram7_left_eq box10544_10_gram7_right_eq box10544_10_gram8_checked box10544_10_gram9_checked

private def box10544_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram6_right.bind (run row10544Orientation.signs 3 0x649864878674))).map Grid.toRows)
private def box10544_10_gram10_run0 : Option (Grid 12) := box10544_10_gram10_run0Rows.map Grid.ofRows
private theorem box10544_10_gram10_run0_eq : (box10544_10_gram6_right.bind (run row10544Orientation.signs 3 0x649864878674)) = box10544_10_gram10_run0 := by decide +kernel

private theorem box10544_10_gram10_run : box10544_10_gram6_right.bind (run row10544Orientation.signs 3 0x649864878674) = box10544_10_gram10_run0 :=
  box10544_10_gram10_run0_eq

def box10544_10_gram10 : Tree 12 := .close 3 0x649864878674
private theorem box10544_10_gram10_checked : box10544_10_gram10.checkToFrom row10544Orientation.signs (fun _ => false) box10544_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box10544_10_gram10_run (by decide +kernel)

def box10544_10_gram6 : Tree 12 := .split 13 0x6498869464988694649886947183439190316498869491848174 7 8 (93954528216051) box10544_10_gram7 box10544_10_gram10
private theorem box10544_10_gram6_checked : box10544_10_gram6.checkToFrom row10544Orientation.signs (fun _ => false) box10544_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box10544_10_gram6_run box10544_10_gram6_left_eq box10544_10_gram6_right_eq box10544_10_gram7_checked box10544_10_gram10_checked

def box10544_10_gram4 : Tree 12 := .split 2 0x42b66487 4 7 (-128960912953184) box10544_10_gram5 box10544_10_gram6
private theorem box10544_10_gram4_checked : box10544_10_gram4.checkToFrom row10544Orientation.signs (fun _ => false) box10544_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box10544_10_gram4_run box10544_10_gram4_left_eq box10544_10_gram4_right_eq box10544_10_gram5_checked box10544_10_gram6_checked

def box10544_10_gram2 : Tree 12 := .split 2 0x74b1b183 7 8 (72169078944148) box10544_10_gram3 box10544_10_gram4
private theorem box10544_10_gram2_checked : box10544_10_gram2.checkToFrom row10544Orientation.signs (fun _ => false) box10544_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box10544_10_gram2_run box10544_10_gram2_left_eq box10544_10_gram2_right_eq box10544_10_gram3_checked box10544_10_gram4_checked

private theorem box10544_10_gram11_run : box10544_10_gram1_right.bind (run row10544Orientation.signs 0 0x0) = box10544_10_gram1_right :=
  run_from_zero row10544Orientation.signs 0 box10544_10_gram1_right

private def box10544_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_10_gram1_right 0 0 7 8 (72169078944148) false).map Grid.toRows)
private def box10544_10_gram11_left : Option (Grid 12) := box10544_10_gram11_leftRows.map Grid.ofRows
private theorem box10544_10_gram11_left_eq : splitChild? row10544Orientation.signs box10544_10_gram1_right 0 0 7 8 (72169078944148) false = box10544_10_gram11_left := by decide +kernel

private def box10544_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_10_gram1_right 0 0 7 8 (72169078944148) true).map Grid.toRows)
private def box10544_10_gram11_right : Option (Grid 12) := box10544_10_gram11_rightRows.map Grid.ofRows
private theorem box10544_10_gram11_right_eq : splitChild? row10544Orientation.signs box10544_10_gram1_right 0 0 7 8 (72169078944148) true = box10544_10_gram11_right := by decide +kernel

private def box10544_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram11_left.bind (run row10544Orientation.signs 32 0x9062926192312130321061876087219661b486949271976164b061b06498729661b486949084b183b07392b140b1b97164b061b0b480b38760b497b387b3b183b073b943b387978470838173))).map Grid.toRows)
private def box10544_10_gram12_run0 : Option (Grid 12) := box10544_10_gram12_run0Rows.map Grid.ofRows
private theorem box10544_10_gram12_run0_eq : (box10544_10_gram11_left.bind (run row10544Orientation.signs 32 0x9062926192312130321061876087219661b486949271976164b061b06498729661b486949084b183b07392b140b1b97164b061b0b480b38760b497b387b3b183b073b943b387978470838173)) = box10544_10_gram12_run0 := by decide +kernel

private def box10544_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram12_run0.bind (run row10544Orientation.signs 6 0x906292619231213032106187))).map Grid.toRows)
private def box10544_10_gram12_run32 : Option (Grid 12) := box10544_10_gram12_run32Rows.map Grid.ofRows
private theorem box10544_10_gram12_run32_eq : (box10544_10_gram12_run0.bind (run row10544Orientation.signs 6 0x906292619231213032106187)) = box10544_10_gram12_run32 := by decide +kernel

private theorem box10544_10_gram12_run : box10544_10_gram11_left.bind (run row10544Orientation.signs 38 0x9062926192312130321061876087219661b486949271976164b061b06498729661b486949084b183b07392b140b1b97164b061b0b480b38760b497b387b3b183b073b943b387978470838173) = box10544_10_gram12_run32 :=
  run_from_eq row10544Orientation.signs 32 6 0x9062926192312130321061876087219661b486949271976164b061b06498729661b486949084b183b07392b140b1b97164b061b0b480b38760b497b387b3b183b073b943b387978470838173 box10544_10_gram12_run0_eq (box10544_10_gram12_run32_eq)

def box10544_10_gram12 : Tree 12 := .close 38 0x9062926192312130321061876087219661b486949271976164b061b06498729661b486949084b183b07392b140b1b97164b061b0b480b38760b497b387b3b183b073b943b387978470838173
private theorem box10544_10_gram12_checked : box10544_10_gram12.checkToFrom row10544Orientation.signs (fun _ => false) box10544_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box10544_10_gram12_run (by decide +kernel)

private def box10544_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram11_right.bind (run row10544Orientation.signs 1 0xb387))).map Grid.toRows)
private def box10544_10_gram13_run0 : Option (Grid 12) := box10544_10_gram13_run0Rows.map Grid.ofRows
private theorem box10544_10_gram13_run0_eq : (box10544_10_gram11_right.bind (run row10544Orientation.signs 1 0xb387)) = box10544_10_gram13_run0 := by decide +kernel

private theorem box10544_10_gram13_run : box10544_10_gram11_right.bind (run row10544Orientation.signs 1 0xb387) = box10544_10_gram13_run0 :=
  box10544_10_gram13_run0_eq

private def box10544_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_10_gram13_run0 0 0 4 7 (-61909925578382) false).map Grid.toRows)
private def box10544_10_gram13_left : Option (Grid 12) := box10544_10_gram13_leftRows.map Grid.ofRows
private theorem box10544_10_gram13_left_eq : splitChild? row10544Orientation.signs box10544_10_gram13_run0 0 0 4 7 (-61909925578382) false = box10544_10_gram13_left := by decide +kernel

private def box10544_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_10_gram13_run0 0 0 4 7 (-61909925578382) true).map Grid.toRows)
private def box10544_10_gram13_right : Option (Grid 12) := box10544_10_gram13_rightRows.map Grid.ofRows
private theorem box10544_10_gram13_right_eq : splitChild? row10544Orientation.signs box10544_10_gram13_run0 0 0 4 7 (-61909925578382) true = box10544_10_gram13_right := by decide +kernel

private theorem box10544_10_gram14_run : box10544_10_gram13_left.bind (run row10544Orientation.signs 0 0x0) = box10544_10_gram13_left :=
  run_from_zero row10544Orientation.signs 0 box10544_10_gram13_left

private def box10544_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_10_gram13_left 0 0 7 8 (93954528216051) false).map Grid.toRows)
private def box10544_10_gram14_left : Option (Grid 12) := box10544_10_gram14_leftRows.map Grid.ofRows
private theorem box10544_10_gram14_left_eq : splitChild? row10544Orientation.signs box10544_10_gram13_left 0 0 7 8 (93954528216051) false = box10544_10_gram14_left := by decide +kernel

private def box10544_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_10_gram13_left 0 0 7 8 (93954528216051) true).map Grid.toRows)
private def box10544_10_gram14_right : Option (Grid 12) := box10544_10_gram14_rightRows.map Grid.ofRows
private theorem box10544_10_gram14_right_eq : splitChild? row10544Orientation.signs box10544_10_gram13_left 0 0 7 8 (93954528216051) true = box10544_10_gram14_right := by decide +kernel

private def box10544_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram14_left.bind (run row10544Orientation.signs 4 0xb387b08770838173))).map Grid.toRows)
private def box10544_10_gram15_run0 : Option (Grid 12) := box10544_10_gram15_run0Rows.map Grid.ofRows
private theorem box10544_10_gram15_run0_eq : (box10544_10_gram14_left.bind (run row10544Orientation.signs 4 0xb387b08770838173)) = box10544_10_gram15_run0 := by decide +kernel

private theorem box10544_10_gram15_run : box10544_10_gram14_left.bind (run row10544Orientation.signs 4 0xb387b08770838173) = box10544_10_gram15_run0 :=
  box10544_10_gram15_run0_eq

private def box10544_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_10_gram15_run0 0 0 4 7 (-80662028935448) false).map Grid.toRows)
private def box10544_10_gram15_left : Option (Grid 12) := box10544_10_gram15_leftRows.map Grid.ofRows
private theorem box10544_10_gram15_left_eq : splitChild? row10544Orientation.signs box10544_10_gram15_run0 0 0 4 7 (-80662028935448) false = box10544_10_gram15_left := by decide +kernel

private def box10544_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_10_gram15_run0 0 0 4 7 (-80662028935448) true).map Grid.toRows)
private def box10544_10_gram15_right : Option (Grid 12) := box10544_10_gram15_rightRows.map Grid.ofRows
private theorem box10544_10_gram15_right_eq : splitChild? row10544Orientation.signs box10544_10_gram15_run0 0 0 4 7 (-80662028935448) true = box10544_10_gram15_right := by decide +kernel

private def box10544_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram15_left.bind (run row10544Orientation.signs 2 0xba83a874))).map Grid.toRows)
private def box10544_10_gram16_run0 : Option (Grid 12) := box10544_10_gram16_run0Rows.map Grid.ofRows
private theorem box10544_10_gram16_run0_eq : (box10544_10_gram15_left.bind (run row10544Orientation.signs 2 0xba83a874)) = box10544_10_gram16_run0 := by decide +kernel

private theorem box10544_10_gram16_run : box10544_10_gram15_left.bind (run row10544Orientation.signs 2 0xba83a874) = box10544_10_gram16_run0 :=
  box10544_10_gram16_run0_eq

private def box10544_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_10_gram16_run0 0 0 7 8 (83061803580099) false).map Grid.toRows)
private def box10544_10_gram16_left : Option (Grid 12) := box10544_10_gram16_leftRows.map Grid.ofRows
private theorem box10544_10_gram16_left_eq : splitChild? row10544Orientation.signs box10544_10_gram16_run0 0 0 7 8 (83061803580099) false = box10544_10_gram16_left := by decide +kernel

private def box10544_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_10_gram16_run0 0 0 7 8 (83061803580099) true).map Grid.toRows)
private def box10544_10_gram16_right : Option (Grid 12) := box10544_10_gram16_rightRows.map Grid.ofRows
private theorem box10544_10_gram16_right_eq : splitChild? row10544Orientation.signs box10544_10_gram16_run0 0 0 7 8 (83061803580099) true = box10544_10_gram16_right := by decide +kernel

private def box10544_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram16_left.bind (run row10544Orientation.signs 15 0x9062927072307096907660b49084b07340316497b487b387438797847083))).map Grid.toRows)
private def box10544_10_gram17_run0 : Option (Grid 12) := box10544_10_gram17_run0Rows.map Grid.ofRows
private theorem box10544_10_gram17_run0_eq : (box10544_10_gram16_left.bind (run row10544Orientation.signs 15 0x9062927072307096907660b49084b07340316497b487b387438797847083)) = box10544_10_gram17_run0 := by decide +kernel

private theorem box10544_10_gram17_run : box10544_10_gram16_left.bind (run row10544Orientation.signs 15 0x9062927072307096907660b49084b07340316497b487b387438797847083) = box10544_10_gram17_run0 :=
  box10544_10_gram17_run0_eq

def box10544_10_gram17 : Tree 12 := .close 15 0x9062927072307096907660b49084b07340316497b487b387438797847083
private theorem box10544_10_gram17_checked : box10544_10_gram17.checkToFrom row10544Orientation.signs (fun _ => false) box10544_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box10544_10_gram17_run (by decide +kernel)

private def box10544_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram16_right.bind (run row10544Orientation.signs 32 0x6498729686949271649872968694927164987296869492716498729686949271649872968694927164987296927172969271729686949271649872969271729686949271a04164b072a3b183b0734031a3b7b6a7ba87a687b487b3874387a1879784a874))).map Grid.toRows)
private def box10544_10_gram18_run0 : Option (Grid 12) := box10544_10_gram18_run0Rows.map Grid.ofRows
private theorem box10544_10_gram18_run0_eq : (box10544_10_gram16_right.bind (run row10544Orientation.signs 32 0x6498729686949271649872968694927164987296869492716498729686949271649872968694927164987296927172969271729686949271649872969271729686949271a04164b072a3b183b0734031a3b7b6a7ba87a687b487b3874387a1879784a874)) = box10544_10_gram18_run0 := by decide +kernel

private def box10544_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram18_run0.bind (run row10544Orientation.signs 18 0x649872968694927164987296869492716498729686949271649872968694927164987296))).map Grid.toRows)
private def box10544_10_gram18_run32 : Option (Grid 12) := box10544_10_gram18_run32Rows.map Grid.ofRows
private theorem box10544_10_gram18_run32_eq : (box10544_10_gram18_run0.bind (run row10544Orientation.signs 18 0x649872968694927164987296869492716498729686949271649872968694927164987296)) = box10544_10_gram18_run32 := by decide +kernel

private theorem box10544_10_gram18_run : box10544_10_gram16_right.bind (run row10544Orientation.signs 50 0x6498729686949271649872968694927164987296869492716498729686949271649872968694927164987296927172969271729686949271649872969271729686949271a04164b072a3b183b0734031a3b7b6a7ba87a687b487b3874387a1879784a874) = box10544_10_gram18_run32 :=
  run_from_eq row10544Orientation.signs 32 18 0x6498729686949271649872968694927164987296869492716498729686949271649872968694927164987296927172969271729686949271649872969271729686949271a04164b072a3b183b0734031a3b7b6a7ba87a687b487b3874387a1879784a874 box10544_10_gram18_run0_eq (box10544_10_gram18_run32_eq)

private def box10544_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_10_gram18_run32 0 0 4 7 (-90038080613981) false).map Grid.toRows)
private def box10544_10_gram18_left : Option (Grid 12) := box10544_10_gram18_leftRows.map Grid.ofRows
private theorem box10544_10_gram18_left_eq : splitChild? row10544Orientation.signs box10544_10_gram18_run32 0 0 4 7 (-90038080613981) false = box10544_10_gram18_left := by decide +kernel

private def box10544_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_10_gram18_run32 0 0 4 7 (-90038080613981) true).map Grid.toRows)
private def box10544_10_gram18_right : Option (Grid 12) := box10544_10_gram18_rightRows.map Grid.ofRows
private theorem box10544_10_gram18_right_eq : splitChild? row10544Orientation.signs box10544_10_gram18_run32 0 0 4 7 (-90038080613981) true = box10544_10_gram18_right := by decide +kernel

private def box10544_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram18_left.bind (run row10544Orientation.signs 26 0x908480a3a0939062927172619031403161b02130321093a8b6a72197ba874387729661b460b49784a974a874a674b17461749271))).map Grid.toRows)
private def box10544_10_gram19_run0 : Option (Grid 12) := box10544_10_gram19_run0Rows.map Grid.ofRows
private theorem box10544_10_gram19_run0_eq : (box10544_10_gram18_left.bind (run row10544Orientation.signs 26 0x908480a3a0939062927172619031403161b02130321093a8b6a72197ba874387729661b460b49784a974a874a674b17461749271)) = box10544_10_gram19_run0 := by decide +kernel

private theorem box10544_10_gram19_run : box10544_10_gram18_left.bind (run row10544Orientation.signs 26 0x908480a3a0939062927172619031403161b02130321093a8b6a72197ba874387729661b460b49784a974a874a674b17461749271) = box10544_10_gram19_run0 :=
  box10544_10_gram19_run0_eq

def box10544_10_gram19 : Tree 12 := .close 26 0x908480a3a0939062927172619031403161b02130321093a8b6a72197ba874387729661b460b49784a974a874a674b17461749271
private theorem box10544_10_gram19_checked : box10544_10_gram19.checkToFrom row10544Orientation.signs (fun _ => false) box10544_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box10544_10_gram19_run (by decide +kernel)

private def box10544_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram18_right.bind (run row10544Orientation.signs 11 0x9062923190312130321093a82197729660b49784a974))).map Grid.toRows)
private def box10544_10_gram20_run0 : Option (Grid 12) := box10544_10_gram20_run0Rows.map Grid.ofRows
private theorem box10544_10_gram20_run0_eq : (box10544_10_gram18_right.bind (run row10544Orientation.signs 11 0x9062923190312130321093a82197729660b49784a974)) = box10544_10_gram20_run0 := by decide +kernel

private theorem box10544_10_gram20_run : box10544_10_gram18_right.bind (run row10544Orientation.signs 11 0x9062923190312130321093a82197729660b49784a974) = box10544_10_gram20_run0 :=
  box10544_10_gram20_run0_eq

def box10544_10_gram20 : Tree 12 := .close 11 0x9062923190312130321093a82197729660b49784a974
private theorem box10544_10_gram20_checked : box10544_10_gram20.checkToFrom row10544Orientation.signs (fun _ => false) box10544_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box10544_10_gram20_run (by decide +kernel)

def box10544_10_gram18 : Tree 12 := .split 50 0x6498729686949271649872968694927164987296869492716498729686949271649872968694927164987296927172969271729686949271649872969271729686949271a04164b072a3b183b0734031a3b7b6a7ba87a687b487b3874387a1879784a874 4 7 (-90038080613981) box10544_10_gram19 box10544_10_gram20
private theorem box10544_10_gram18_checked : box10544_10_gram18.checkToFrom row10544Orientation.signs (fun _ => false) box10544_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box10544_10_gram18_run box10544_10_gram18_left_eq box10544_10_gram18_right_eq box10544_10_gram19_checked box10544_10_gram20_checked

def box10544_10_gram16 : Tree 12 := .split 2 0xba83a874 7 8 (83061803580099) box10544_10_gram17 box10544_10_gram18
private theorem box10544_10_gram16_checked : box10544_10_gram16.checkToFrom row10544Orientation.signs (fun _ => false) box10544_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box10544_10_gram16_run box10544_10_gram16_left_eq box10544_10_gram16_right_eq box10544_10_gram17_checked box10544_10_gram18_checked

private def box10544_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram15_right.bind (run row10544Orientation.signs 20 0x90767094908490629271403143104387729660b49271403172a843b76497b48797849184a8748174))).map Grid.toRows)
private def box10544_10_gram21_run0 : Option (Grid 12) := box10544_10_gram21_run0Rows.map Grid.ofRows
private theorem box10544_10_gram21_run0_eq : (box10544_10_gram15_right.bind (run row10544Orientation.signs 20 0x90767094908490629271403143104387729660b49271403172a843b76497b48797849184a8748174)) = box10544_10_gram21_run0 := by decide +kernel

private theorem box10544_10_gram21_run : box10544_10_gram15_right.bind (run row10544Orientation.signs 20 0x90767094908490629271403143104387729660b49271403172a843b76497b48797849184a8748174) = box10544_10_gram21_run0 :=
  box10544_10_gram21_run0_eq

def box10544_10_gram21 : Tree 12 := .close 20 0x90767094908490629271403143104387729660b49271403172a843b76497b48797849184a8748174
private theorem box10544_10_gram21_checked : box10544_10_gram21.checkToFrom row10544Orientation.signs (fun _ => false) box10544_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box10544_10_gram21_run (by decide +kernel)

def box10544_10_gram15 : Tree 12 := .split 4 0xb387b08770838173 4 7 (-80662028935448) box10544_10_gram16 box10544_10_gram21
private theorem box10544_10_gram15_checked : box10544_10_gram15.checkToFrom row10544Orientation.signs (fun _ => false) box10544_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box10544_10_gram15_run box10544_10_gram15_left_eq box10544_10_gram15_right_eq box10544_10_gram16_checked box10544_10_gram21_checked

private def box10544_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram14_right.bind (run row10544Orientation.signs 5 0x6498869472a86487b387))).map Grid.toRows)
private def box10544_10_gram22_run0 : Option (Grid 12) := box10544_10_gram22_run0Rows.map Grid.ofRows
private theorem box10544_10_gram22_run0_eq : (box10544_10_gram14_right.bind (run row10544Orientation.signs 5 0x6498869472a86487b387)) = box10544_10_gram22_run0 := by decide +kernel

private theorem box10544_10_gram22_run : box10544_10_gram14_right.bind (run row10544Orientation.signs 5 0x6498869472a86487b387) = box10544_10_gram22_run0 :=
  box10544_10_gram22_run0_eq

private def box10544_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_10_gram22_run0 0 0 4 7 (-80662028935448) false).map Grid.toRows)
private def box10544_10_gram22_left : Option (Grid 12) := box10544_10_gram22_leftRows.map Grid.ofRows
private theorem box10544_10_gram22_left_eq : splitChild? row10544Orientation.signs box10544_10_gram22_run0 0 0 4 7 (-80662028935448) false = box10544_10_gram22_left := by decide +kernel

private def box10544_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_10_gram22_run0 0 0 4 7 (-80662028935448) true).map Grid.toRows)
private def box10544_10_gram22_right : Option (Grid 12) := box10544_10_gram22_rightRows.map Grid.ofRows
private theorem box10544_10_gram22_right_eq : splitChild? row10544Orientation.signs box10544_10_gram22_run0 0 0 4 7 (-80662028935448) true = box10544_10_gram22_right := by decide +kernel

private def box10544_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram22_left.bind (run row10544Orientation.signs 32 0x4098809490629271726140316130213072a8638763b4618460848273324061304310649842968694608492714031649842b6869471834391649864879784918486748174))).map Grid.toRows)
private def box10544_10_gram23_run0 : Option (Grid 12) := box10544_10_gram23_run0Rows.map Grid.ofRows
private theorem box10544_10_gram23_run0_eq : (box10544_10_gram22_left.bind (run row10544Orientation.signs 32 0x4098809490629271726140316130213072a8638763b4618460848273324061304310649842968694608492714031649842b6869471834391649864879784918486748174)) = box10544_10_gram23_run0 := by decide +kernel

private def box10544_10_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram23_run0.bind (run row10544Orientation.signs 2 0x40988094))).map Grid.toRows)
private def box10544_10_gram23_run32 : Option (Grid 12) := box10544_10_gram23_run32Rows.map Grid.ofRows
private theorem box10544_10_gram23_run32_eq : (box10544_10_gram23_run0.bind (run row10544Orientation.signs 2 0x40988094)) = box10544_10_gram23_run32 := by decide +kernel

private theorem box10544_10_gram23_run : box10544_10_gram22_left.bind (run row10544Orientation.signs 34 0x4098809490629271726140316130213072a8638763b4618460848273324061304310649842968694608492714031649842b6869471834391649864879784918486748174) = box10544_10_gram23_run32 :=
  run_from_eq row10544Orientation.signs 32 2 0x4098809490629271726140316130213072a8638763b4618460848273324061304310649842968694608492714031649842b6869471834391649864879784918486748174 box10544_10_gram23_run0_eq (box10544_10_gram23_run32_eq)

def box10544_10_gram23 : Tree 12 := .close 34 0x4098809490629271726140316130213072a8638763b4618460848273324061304310649842968694608492714031649842b6869471834391649864879784918486748174
private theorem box10544_10_gram23_checked : box10544_10_gram23.checkToFrom row10544Orientation.signs (fun _ => false) box10544_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box10544_10_gram23_run (by decide +kernel)

private theorem box10544_10_gram24_run : box10544_10_gram22_right.bind (run row10544Orientation.signs 0 0x0) = box10544_10_gram22_right :=
  run_from_zero row10544Orientation.signs 0 box10544_10_gram22_right

private def box10544_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_10_gram22_right 0 0 7 8 (104847252852003) false).map Grid.toRows)
private def box10544_10_gram24_left : Option (Grid 12) := box10544_10_gram24_leftRows.map Grid.ofRows
private theorem box10544_10_gram24_left_eq : splitChild? row10544Orientation.signs box10544_10_gram22_right 0 0 7 8 (104847252852003) false = box10544_10_gram24_left := by decide +kernel

private def box10544_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_10_gram22_right 0 0 7 8 (104847252852003) true).map Grid.toRows)
private def box10544_10_gram24_right : Option (Grid 12) := box10544_10_gram24_rightRows.map Grid.ofRows
private theorem box10544_10_gram24_right_eq : splitChild? row10544Orientation.signs box10544_10_gram22_right 0 0 7 8 (104847252852003) true = box10544_10_gram24_right := by decide +kernel

private def box10544_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram24_left.bind (run row10544Orientation.signs 20 0x908490629271403143104387729660b47183b0739271403172a843b7b487b38797849184a8748174))).map Grid.toRows)
private def box10544_10_gram25_run0 : Option (Grid 12) := box10544_10_gram25_run0Rows.map Grid.ofRows
private theorem box10544_10_gram25_run0_eq : (box10544_10_gram24_left.bind (run row10544Orientation.signs 20 0x908490629271403143104387729660b47183b0739271403172a843b7b487b38797849184a8748174)) = box10544_10_gram25_run0 := by decide +kernel

private theorem box10544_10_gram25_run : box10544_10_gram24_left.bind (run row10544Orientation.signs 20 0x908490629271403143104387729660b47183b0739271403172a843b7b487b38797849184a8748174) = box10544_10_gram25_run0 :=
  box10544_10_gram25_run0_eq

def box10544_10_gram25 : Tree 12 := .close 20 0x908490629271403143104387729660b47183b0739271403172a843b7b487b38797849184a8748174
private theorem box10544_10_gram25_checked : box10544_10_gram25.checkToFrom row10544Orientation.signs (fun _ => false) box10544_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box10544_10_gram25_run (by decide +kernel)

private def box10544_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram24_right.bind (run row10544Orientation.signs 32 0x4310409880949062923132409130431093b842b64296b9866084b9439062927140314310649886949084608486747183403172a8649843b7b4876487b387978486748174))).map Grid.toRows)
private def box10544_10_gram26_run0 : Option (Grid 12) := box10544_10_gram26_run0Rows.map Grid.ofRows
private theorem box10544_10_gram26_run0_eq : (box10544_10_gram24_right.bind (run row10544Orientation.signs 32 0x4310409880949062923132409130431093b842b64296b9866084b9439062927140314310649886949084608486747183403172a8649843b7b4876487b387978486748174)) = box10544_10_gram26_run0 := by decide +kernel

private def box10544_10_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram26_run0.bind (run row10544Orientation.signs 2 0x43104098))).map Grid.toRows)
private def box10544_10_gram26_run32 : Option (Grid 12) := box10544_10_gram26_run32Rows.map Grid.ofRows
private theorem box10544_10_gram26_run32_eq : (box10544_10_gram26_run0.bind (run row10544Orientation.signs 2 0x43104098)) = box10544_10_gram26_run32 := by decide +kernel

private theorem box10544_10_gram26_run : box10544_10_gram24_right.bind (run row10544Orientation.signs 34 0x4310409880949062923132409130431093b842b64296b9866084b9439062927140314310649886949084608486747183403172a8649843b7b4876487b387978486748174) = box10544_10_gram26_run32 :=
  run_from_eq row10544Orientation.signs 32 2 0x4310409880949062923132409130431093b842b64296b9866084b9439062927140314310649886949084608486747183403172a8649843b7b4876487b387978486748174 box10544_10_gram26_run0_eq (box10544_10_gram26_run32_eq)

def box10544_10_gram26 : Tree 12 := .close 34 0x4310409880949062923132409130431093b842b64296b9866084b9439062927140314310649886949084608486747183403172a8649843b7b4876487b387978486748174
private theorem box10544_10_gram26_checked : box10544_10_gram26.checkToFrom row10544Orientation.signs (fun _ => false) box10544_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box10544_10_gram26_run (by decide +kernel)

def box10544_10_gram24 : Tree 12 := .split 0 0x0 7 8 (104847252852003) box10544_10_gram25 box10544_10_gram26
private theorem box10544_10_gram24_checked : box10544_10_gram24.checkToFrom row10544Orientation.signs (fun _ => false) box10544_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box10544_10_gram24_run box10544_10_gram24_left_eq box10544_10_gram24_right_eq box10544_10_gram25_checked box10544_10_gram26_checked

def box10544_10_gram22 : Tree 12 := .split 5 0x6498869472a86487b387 4 7 (-80662028935448) box10544_10_gram23 box10544_10_gram24
private theorem box10544_10_gram22_checked : box10544_10_gram22.checkToFrom row10544Orientation.signs (fun _ => false) box10544_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box10544_10_gram22_run box10544_10_gram22_left_eq box10544_10_gram22_right_eq box10544_10_gram23_checked box10544_10_gram24_checked

def box10544_10_gram14 : Tree 12 := .split 0 0x0 7 8 (93954528216051) box10544_10_gram15 box10544_10_gram22
private theorem box10544_10_gram14_checked : box10544_10_gram14.checkToFrom row10544Orientation.signs (fun _ => false) box10544_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box10544_10_gram14_run box10544_10_gram14_left_eq box10544_10_gram14_right_eq box10544_10_gram15_checked box10544_10_gram22_checked

private def box10544_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram13_right.bind (run row10544Orientation.signs 32 0x97209710729690769784918490847084817480747483718380738143704392b14391b971403143109184b183814343914031431091848143439140314310918481434391403143b7978491848174))).map Grid.toRows)
private def box10544_10_gram27_run0 : Option (Grid 12) := box10544_10_gram27_run0Rows.map Grid.ofRows
private theorem box10544_10_gram27_run0_eq : (box10544_10_gram13_right.bind (run row10544Orientation.signs 32 0x97209710729690769784918490847084817480747483718380738143704392b14391b971403143109184b183814343914031431091848143439140314310918481434391403143b7978491848174)) = box10544_10_gram27_run0 := by decide +kernel

private def box10544_10_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram27_run0.bind (run row10544Orientation.signs 7 0x9720971072969076978491849084))).map Grid.toRows)
private def box10544_10_gram27_run32 : Option (Grid 12) := box10544_10_gram27_run32Rows.map Grid.ofRows
private theorem box10544_10_gram27_run32_eq : (box10544_10_gram27_run0.bind (run row10544Orientation.signs 7 0x9720971072969076978491849084)) = box10544_10_gram27_run32 := by decide +kernel

private theorem box10544_10_gram27_run : box10544_10_gram13_right.bind (run row10544Orientation.signs 39 0x97209710729690769784918490847084817480747483718380738143704392b14391b971403143109184b183814343914031431091848143439140314310918481434391403143b7978491848174) = box10544_10_gram27_run32 :=
  run_from_eq row10544Orientation.signs 32 7 0x97209710729690769784918490847084817480747483718380738143704392b14391b971403143109184b183814343914031431091848143439140314310918481434391403143b7978491848174 box10544_10_gram27_run0_eq (box10544_10_gram27_run32_eq)

def box10544_10_gram27 : Tree 12 := .close 39 0x97209710729690769784918490847084817480747483718380738143704392b14391b971403143109184b183814343914031431091848143439140314310918481434391403143b7978491848174
private theorem box10544_10_gram27_checked : box10544_10_gram27.checkToFrom row10544Orientation.signs (fun _ => false) box10544_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box10544_10_gram27_run (by decide +kernel)

def box10544_10_gram13 : Tree 12 := .split 1 0xb387 4 7 (-61909925578382) box10544_10_gram14 box10544_10_gram27
private theorem box10544_10_gram13_checked : box10544_10_gram13.checkToFrom row10544Orientation.signs (fun _ => false) box10544_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box10544_10_gram13_run box10544_10_gram13_left_eq box10544_10_gram13_right_eq box10544_10_gram14_checked box10544_10_gram27_checked

def box10544_10_gram11 : Tree 12 := .split 0 0x0 7 8 (72169078944148) box10544_10_gram12 box10544_10_gram13
private theorem box10544_10_gram11_checked : box10544_10_gram11.checkToFrom row10544Orientation.signs (fun _ => false) box10544_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box10544_10_gram11_run box10544_10_gram11_left_eq box10544_10_gram11_right_eq box10544_10_gram12_checked box10544_10_gram13_checked

def box10544_10_gram1 : Tree 12 := .split 17 0x64988143b043431086b9b9434031431040314310b07340314310b387708340314310 4 7 (-99414132292514) box10544_10_gram2 box10544_10_gram11
private theorem box10544_10_gram1_checked : box10544_10_gram1.checkToFrom row10544Orientation.signs (fun _ => false) box10544_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box10544_10_gram1_run box10544_10_gram1_left_eq box10544_10_gram1_right_eq box10544_10_gram2_checked box10544_10_gram11_checked

private def box10544_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram0_right.bind (run row10544Orientation.signs 11 0x71838143431040314310879440314310403174804310))).map Grid.toRows)
private def box10544_10_gram28_run0 : Option (Grid 12) := box10544_10_gram28_run0Rows.map Grid.ofRows
private theorem box10544_10_gram28_run0_eq : (box10544_10_gram0_right.bind (run row10544Orientation.signs 11 0x71838143431040314310879440314310403174804310)) = box10544_10_gram28_run0 := by decide +kernel

private theorem box10544_10_gram28_run : box10544_10_gram0_right.bind (run row10544Orientation.signs 11 0x71838143431040314310879440314310403174804310) = box10544_10_gram28_run0 :=
  box10544_10_gram28_run0_eq

private def box10544_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_10_gram28_run0 0 0 4 7 (-79248567976573) false).map Grid.toRows)
private def box10544_10_gram28_left : Option (Grid 12) := box10544_10_gram28_leftRows.map Grid.ofRows
private theorem box10544_10_gram28_left_eq : splitChild? row10544Orientation.signs box10544_10_gram28_run0 0 0 4 7 (-79248567976573) false = box10544_10_gram28_left := by decide +kernel

private def box10544_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_10_gram28_run0 0 0 4 7 (-79248567976573) true).map Grid.toRows)
private def box10544_10_gram28_right : Option (Grid 12) := box10544_10_gram28_rightRows.map Grid.ofRows
private theorem box10544_10_gram28_right_eq : splitChild? row10544Orientation.signs box10544_10_gram28_run0 0 0 4 7 (-79248567976573) true = box10544_10_gram28_right := by decide +kernel

private def box10544_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram28_left.bind (run row10544Orientation.signs 5 0x84968694649864878674))).map Grid.toRows)
private def box10544_10_gram29_run0 : Option (Grid 12) := box10544_10_gram29_run0Rows.map Grid.ofRows
private theorem box10544_10_gram29_run0_eq : (box10544_10_gram28_left.bind (run row10544Orientation.signs 5 0x84968694649864878674)) = box10544_10_gram29_run0 := by decide +kernel

private theorem box10544_10_gram29_run : box10544_10_gram28_left.bind (run row10544Orientation.signs 5 0x84968694649864878674) = box10544_10_gram29_run0 :=
  box10544_10_gram29_run0_eq

def box10544_10_gram29 : Tree 12 := .close 5 0x84968694649864878674
private theorem box10544_10_gram29_checked : box10544_10_gram29.checkToFrom row10544Orientation.signs (fun _ => false) box10544_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box10544_10_gram29_run (by decide +kernel)

private def box10544_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram28_right.bind (run row10544Orientation.signs 2 0x649886a7))).map Grid.toRows)
private def box10544_10_gram30_run0 : Option (Grid 12) := box10544_10_gram30_run0Rows.map Grid.ofRows
private theorem box10544_10_gram30_run0_eq : (box10544_10_gram28_right.bind (run row10544Orientation.signs 2 0x649886a7)) = box10544_10_gram30_run0 := by decide +kernel

private theorem box10544_10_gram30_run : box10544_10_gram28_right.bind (run row10544Orientation.signs 2 0x649886a7) = box10544_10_gram30_run0 :=
  box10544_10_gram30_run0_eq

private def box10544_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_10_gram30_run0 0 0 4 7 (-51827143420412) false).map Grid.toRows)
private def box10544_10_gram30_left : Option (Grid 12) := box10544_10_gram30_leftRows.map Grid.ofRows
private theorem box10544_10_gram30_left_eq : splitChild? row10544Orientation.signs box10544_10_gram30_run0 0 0 4 7 (-51827143420412) false = box10544_10_gram30_left := by decide +kernel

private def box10544_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_10_gram30_run0 0 0 4 7 (-51827143420412) true).map Grid.toRows)
private def box10544_10_gram30_right : Option (Grid 12) := box10544_10_gram30_rightRows.map Grid.ofRows
private theorem box10544_10_gram30_right_eq : splitChild? row10544Orientation.signs box10544_10_gram30_run0 0 0 4 7 (-51827143420412) true = box10544_10_gram30_right := by decide +kernel

private def box10544_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram30_left.bind (run row10544Orientation.signs 32 0x90848073906270919271726140316130213043b963b872a8b98663b486949084608461748273b943906232406498429661b486946084b19392716498b98661a48694b1837183708372a86498a6876487b387879497848674b174a1748174))).map Grid.toRows)
private def box10544_10_gram31_run0 : Option (Grid 12) := box10544_10_gram31_run0Rows.map Grid.ofRows
private theorem box10544_10_gram31_run0_eq : (box10544_10_gram30_left.bind (run row10544Orientation.signs 32 0x90848073906270919271726140316130213043b963b872a8b98663b486949084608461748273b943906232406498429661b486946084b19392716498b98661a48694b1837183708372a86498a6876487b387879497848674b174a1748174)) = box10544_10_gram31_run0 := by decide +kernel

private def box10544_10_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram31_run0.bind (run row10544Orientation.signs 15 0x90848073906270919271726140316130213043b963b872a8b98663b48694))).map Grid.toRows)
private def box10544_10_gram31_run32 : Option (Grid 12) := box10544_10_gram31_run32Rows.map Grid.ofRows
private theorem box10544_10_gram31_run32_eq : (box10544_10_gram31_run0.bind (run row10544Orientation.signs 15 0x90848073906270919271726140316130213043b963b872a8b98663b48694)) = box10544_10_gram31_run32 := by decide +kernel

private theorem box10544_10_gram31_run : box10544_10_gram30_left.bind (run row10544Orientation.signs 47 0x90848073906270919271726140316130213043b963b872a8b98663b486949084608461748273b943906232406498429661b486946084b19392716498b98661a48694b1837183708372a86498a6876487b387879497848674b174a1748174) = box10544_10_gram31_run32 :=
  run_from_eq row10544Orientation.signs 32 15 0x90848073906270919271726140316130213043b963b872a8b98663b486949084608461748273b943906232406498429661b486946084b19392716498b98661a48694b1837183708372a86498a6876487b387879497848674b174a1748174 box10544_10_gram31_run0_eq (box10544_10_gram31_run32_eq)

def box10544_10_gram31 : Tree 12 := .close 47 0x90848073906270919271726140316130213043b963b872a8b98663b486949084608461748273b943906232406498429661b486946084b19392716498b98661a48694b1837183708372a86498a6876487b387879497848674b174a1748174
private theorem box10544_10_gram31_checked : box10544_10_gram31.checkToFrom row10544Orientation.signs (fun _ => false) box10544_10_gram30_left = true :=
  Tree.checkToFrom_close_eq box10544_10_gram31_run (by decide +kernel)

private def box10544_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram30_right.bind (run row10544Orientation.signs 32 0x7042729142919271217072a842a79174709371838273814370437031403132404310421072a871838273814340313240431042108194439140319174718381434391903142a7917472a887949784))).map Grid.toRows)
private def box10544_10_gram32_run0 : Option (Grid 12) := box10544_10_gram32_run0Rows.map Grid.ofRows
private theorem box10544_10_gram32_run0_eq : (box10544_10_gram30_right.bind (run row10544Orientation.signs 32 0x7042729142919271217072a842a79174709371838273814370437031403132404310421072a871838273814340313240431042108194439140319174718381434391903142a7917472a887949784)) = box10544_10_gram32_run0 := by decide +kernel

private def box10544_10_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_10_gram32_run0.bind (run row10544Orientation.signs 7 0x7042729142919271217072a842a7))).map Grid.toRows)
private def box10544_10_gram32_run32 : Option (Grid 12) := box10544_10_gram32_run32Rows.map Grid.ofRows
private theorem box10544_10_gram32_run32_eq : (box10544_10_gram32_run0.bind (run row10544Orientation.signs 7 0x7042729142919271217072a842a7)) = box10544_10_gram32_run32 := by decide +kernel

private theorem box10544_10_gram32_run : box10544_10_gram30_right.bind (run row10544Orientation.signs 39 0x7042729142919271217072a842a79174709371838273814370437031403132404310421072a871838273814340313240431042108194439140319174718381434391903142a7917472a887949784) = box10544_10_gram32_run32 :=
  run_from_eq row10544Orientation.signs 32 7 0x7042729142919271217072a842a79174709371838273814370437031403132404310421072a871838273814340313240431042108194439140319174718381434391903142a7917472a887949784 box10544_10_gram32_run0_eq (box10544_10_gram32_run32_eq)

def box10544_10_gram32 : Tree 12 := .close 39 0x7042729142919271217072a842a79174709371838273814370437031403132404310421072a871838273814340313240431042108194439140319174718381434391903142a7917472a887949784
private theorem box10544_10_gram32_checked : box10544_10_gram32.checkToFrom row10544Orientation.signs (fun _ => false) box10544_10_gram30_right = true :=
  Tree.checkToFrom_close_eq box10544_10_gram32_run (by decide +kernel)

def box10544_10_gram30 : Tree 12 := .split 2 0x649886a7 4 7 (-51827143420412) box10544_10_gram31 box10544_10_gram32
private theorem box10544_10_gram30_checked : box10544_10_gram30.checkToFrom row10544Orientation.signs (fun _ => false) box10544_10_gram28_right = true :=
  Tree.checkToFrom_split_eq box10544_10_gram30_run box10544_10_gram30_left_eq box10544_10_gram30_right_eq box10544_10_gram31_checked box10544_10_gram32_checked

def box10544_10_gram28 : Tree 12 := .split 11 0x71838143431040314310879440314310403174804310 4 7 (-79248567976573) box10544_10_gram29 box10544_10_gram30
private theorem box10544_10_gram28_checked : box10544_10_gram28.checkToFrom row10544Orientation.signs (fun _ => false) box10544_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box10544_10_gram28_run box10544_10_gram28_left_eq box10544_10_gram28_right_eq box10544_10_gram29_checked box10544_10_gram30_checked

def box10544_10_gram0 : Tree 12 := .split 18 0x213032102130321021303210b2652130321065b240312130321082b6b265908343912130 7 8 (115739977487955) box10544_10_gram1 box10544_10_gram28
private theorem box10544_10_gram0_checked : box10544_10_gram0.checkToFrom row10544Orientation.signs (fun _ => false) box10544_10_start = true :=
  Tree.checkToFrom_split_eq box10544_10_gram0_run box10544_10_gram0_left_eq box10544_10_gram0_right_eq box10544_10_gram1_checked box10544_10_gram28_checked

def box10544_10 : CoherenceTree 12 := .box box10544_10_gram0

theorem box10544_10_checked : box10544_10.withAngles row10544Pattern row10544Orientation.signs row10544Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10544Pattern) (s := row10544Orientation.signs) (cuts := row10544Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box10544_10_gram0)
    box10544_10_start_eq box10544_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
