module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11982 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11982_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11982Pattern row11982Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box11982_13_start : Option (Grid 12) := box11982_13_startRows.map Grid.ofRows
private theorem box11982_13_start_eq : (some (angleStart row11982Pattern row11982Cuts (208590549928640, 208959985835573))) = box11982_13_start := by decide +kernel

private def box11982_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_13_start.bind (run row11982Orientation.signs 32 0x76326132a6738763b263726381637063b3729372637260726132703261702130b276327692b5b26372637063b37263726172763270326032613021303276607276323270))).map Grid.toRows)
private def box11982_13_gram0_run0 : Option (Grid 12) := box11982_13_gram0_run0Rows.map Grid.ofRows
private theorem box11982_13_gram0_run0_eq : (box11982_13_start.bind (run row11982Orientation.signs 32 0x76326132a6738763b263726381637063b3729372637260726132703261702130b276327692b5b26372637063b37263726172763270326032613021303276607276323270)) = box11982_13_gram0_run0 := by decide +kernel

private def box11982_13_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_13_gram0_run0.bind (run row11982Orientation.signs 2 0x76326132))).map Grid.toRows)
private def box11982_13_gram0_run32 : Option (Grid 12) := box11982_13_gram0_run32Rows.map Grid.ofRows
private theorem box11982_13_gram0_run32_eq : (box11982_13_gram0_run0.bind (run row11982Orientation.signs 2 0x76326132)) = box11982_13_gram0_run32 := by decide +kernel

private theorem box11982_13_gram0_run : box11982_13_start.bind (run row11982Orientation.signs 34 0x76326132a6738763b263726381637063b3729372637260726132703261702130b276327692b5b26372637063b37263726172763270326032613021303276607276323270) = box11982_13_gram0_run32 :=
  run_from_eq row11982Orientation.signs 32 2 0x76326132a6738763b263726381637063b3729372637260726132703261702130b276327692b5b26372637063b37263726172763270326032613021303276607276323270 box11982_13_gram0_run0_eq (box11982_13_gram0_run32_eq)

private def box11982_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_13_gram0_run32 0 0 0 5 (96016424122196) false).map Grid.toRows)
private def box11982_13_gram0_left : Option (Grid 12) := box11982_13_gram0_leftRows.map Grid.ofRows
private theorem box11982_13_gram0_left_eq : splitChild? row11982Orientation.signs box11982_13_gram0_run32 0 0 0 5 (96016424122196) false = box11982_13_gram0_left := by decide +kernel

private def box11982_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_13_gram0_run32 0 0 0 5 (96016424122196) true).map Grid.toRows)
private def box11982_13_gram0_right : Option (Grid 12) := box11982_13_gram0_rightRows.map Grid.ofRows
private theorem box11982_13_gram0_right_eq : splitChild? row11982Orientation.signs box11982_13_gram0_run32 0 0 0 5 (96016424122196) true = box11982_13_gram0_right := by decide +kernel

private def box11982_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_13_gram0_left.bind (run row11982Orientation.signs 1 0x9085))).map Grid.toRows)
private def box11982_13_gram1_run0 : Option (Grid 12) := box11982_13_gram1_run0Rows.map Grid.ofRows
private theorem box11982_13_gram1_run0_eq : (box11982_13_gram0_left.bind (run row11982Orientation.signs 1 0x9085)) = box11982_13_gram1_run0 := by decide +kernel

private theorem box11982_13_gram1_run : box11982_13_gram0_left.bind (run row11982Orientation.signs 1 0x9085) = box11982_13_gram1_run0 :=
  box11982_13_gram1_run0_eq

private def box11982_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_13_gram1_run0 0 0 3 5 (-132026682434289) false).map Grid.toRows)
private def box11982_13_gram1_left : Option (Grid 12) := box11982_13_gram1_leftRows.map Grid.ofRows
private theorem box11982_13_gram1_left_eq : splitChild? row11982Orientation.signs box11982_13_gram1_run0 0 0 3 5 (-132026682434289) false = box11982_13_gram1_left := by decide +kernel

private def box11982_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_13_gram1_run0 0 0 3 5 (-132026682434289) true).map Grid.toRows)
private def box11982_13_gram1_right : Option (Grid 12) := box11982_13_gram1_rightRows.map Grid.ofRows
private theorem box11982_13_gram1_right_eq : splitChild? row11982Orientation.signs box11982_13_gram1_run0 0 0 3 5 (-132026682434289) true = box11982_13_gram1_right := by decide +kernel

private def box11982_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_13_gram1_left.bind (run row11982Orientation.signs 1 0x6532))).map Grid.toRows)
private def box11982_13_gram2_run0 : Option (Grid 12) := box11982_13_gram2_run0Rows.map Grid.ofRows
private theorem box11982_13_gram2_run0_eq : (box11982_13_gram1_left.bind (run row11982Orientation.signs 1 0x6532)) = box11982_13_gram2_run0 := by decide +kernel

private theorem box11982_13_gram2_run : box11982_13_gram1_left.bind (run row11982Orientation.signs 1 0x6532) = box11982_13_gram2_run0 :=
  box11982_13_gram2_run0_eq

private def box11982_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_13_gram2_run0 0 0 0 5 (61849358112262) false).map Grid.toRows)
private def box11982_13_gram2_left : Option (Grid 12) := box11982_13_gram2_leftRows.map Grid.ofRows
private theorem box11982_13_gram2_left_eq : splitChild? row11982Orientation.signs box11982_13_gram2_run0 0 0 0 5 (61849358112262) false = box11982_13_gram2_left := by decide +kernel

private def box11982_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_13_gram2_run0 0 0 0 5 (61849358112262) true).map Grid.toRows)
private def box11982_13_gram2_right : Option (Grid 12) := box11982_13_gram2_rightRows.map Grid.ofRows
private theorem box11982_13_gram2_right_eq : splitChild? row11982Orientation.signs box11982_13_gram2_run0 0 0 0 5 (61849358112262) true = box11982_13_gram2_right := by decide +kernel

private theorem box11982_13_gram3_run : box11982_13_gram2_left.bind (run row11982Orientation.signs 0 0x0) = box11982_13_gram2_left :=
  run_from_zero row11982Orientation.signs 0 box11982_13_gram2_left

private def box11982_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_13_gram2_left 0 0 3 5 (-164609751588148) false).map Grid.toRows)
private def box11982_13_gram3_left : Option (Grid 12) := box11982_13_gram3_leftRows.map Grid.ofRows
private theorem box11982_13_gram3_left_eq : splitChild? row11982Orientation.signs box11982_13_gram2_left 0 0 3 5 (-164609751588148) false = box11982_13_gram3_left := by decide +kernel

private def box11982_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_13_gram2_left 0 0 3 5 (-164609751588148) true).map Grid.toRows)
private def box11982_13_gram3_right : Option (Grid 12) := box11982_13_gram3_rightRows.map Grid.ofRows
private theorem box11982_13_gram3_right_eq : splitChild? row11982Orientation.signs box11982_13_gram2_left 0 0 3 5 (-164609751588148) true = box11982_13_gram3_right := by decide +kernel

private def box11982_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_13_gram3_left.bind (run row11982Orientation.signs 4 0x7065653253766532))).map Grid.toRows)
private def box11982_13_gram4_run0 : Option (Grid 12) := box11982_13_gram4_run0Rows.map Grid.ofRows
private theorem box11982_13_gram4_run0_eq : (box11982_13_gram3_left.bind (run row11982Orientation.signs 4 0x7065653253766532)) = box11982_13_gram4_run0 := by decide +kernel

private theorem box11982_13_gram4_run : box11982_13_gram3_left.bind (run row11982Orientation.signs 4 0x7065653253766532) = box11982_13_gram4_run0 :=
  box11982_13_gram4_run0_eq

def box11982_13_gram4 : Tree 12 := .close 4 0x7065653253766532
private theorem box11982_13_gram4_checked : box11982_13_gram4.checkToFrom row11982Orientation.signs (fun _ => false) box11982_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box11982_13_gram4_run (by decide +kernel)

private def box11982_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_13_gram3_right.bind (run row11982Orientation.signs 6 0x518381709687a37570838753))).map Grid.toRows)
private def box11982_13_gram5_run0 : Option (Grid 12) := box11982_13_gram5_run0Rows.map Grid.ofRows
private theorem box11982_13_gram5_run0_eq : (box11982_13_gram3_right.bind (run row11982Orientation.signs 6 0x518381709687a37570838753)) = box11982_13_gram5_run0 := by decide +kernel

private theorem box11982_13_gram5_run : box11982_13_gram3_right.bind (run row11982Orientation.signs 6 0x518381709687a37570838753) = box11982_13_gram5_run0 :=
  box11982_13_gram5_run0_eq

private def box11982_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_13_gram5_run0 0 0 0 5 (44765825107295) false).map Grid.toRows)
private def box11982_13_gram5_left : Option (Grid 12) := box11982_13_gram5_leftRows.map Grid.ofRows
private theorem box11982_13_gram5_left_eq : splitChild? row11982Orientation.signs box11982_13_gram5_run0 0 0 0 5 (44765825107295) false = box11982_13_gram5_left := by decide +kernel

private def box11982_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_13_gram5_run0 0 0 0 5 (44765825107295) true).map Grid.toRows)
private def box11982_13_gram5_right : Option (Grid 12) := box11982_13_gram5_rightRows.map Grid.ofRows
private theorem box11982_13_gram5_right_eq : splitChild? row11982Orientation.signs box11982_13_gram5_run0 0 0 0 5 (44765825107295) true = box11982_13_gram5_right := by decide +kernel

private def box11982_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_13_gram5_left.bind (run row11982Orientation.signs 3 0x518381505120))).map Grid.toRows)
private def box11982_13_gram6_run0 : Option (Grid 12) := box11982_13_gram6_run0Rows.map Grid.ofRows
private theorem box11982_13_gram6_run0_eq : (box11982_13_gram5_left.bind (run row11982Orientation.signs 3 0x518381505120)) = box11982_13_gram6_run0 := by decide +kernel

private theorem box11982_13_gram6_run : box11982_13_gram5_left.bind (run row11982Orientation.signs 3 0x518381505120) = box11982_13_gram6_run0 :=
  box11982_13_gram6_run0_eq

private def box11982_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_13_gram6_run0 0 0 3 5 (-148318217011219) false).map Grid.toRows)
private def box11982_13_gram6_left : Option (Grid 12) := box11982_13_gram6_leftRows.map Grid.ofRows
private theorem box11982_13_gram6_left_eq : splitChild? row11982Orientation.signs box11982_13_gram6_run0 0 0 3 5 (-148318217011219) false = box11982_13_gram6_left := by decide +kernel

private def box11982_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_13_gram6_run0 0 0 3 5 (-148318217011219) true).map Grid.toRows)
private def box11982_13_gram6_right : Option (Grid 12) := box11982_13_gram6_rightRows.map Grid.ofRows
private theorem box11982_13_gram6_right_eq : splitChild? row11982Orientation.signs box11982_13_gram6_run0 0 0 3 5 (-148318217011219) true = box11982_13_gram6_right := by decide +kernel

private def box11982_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_13_gram6_left.bind (run row11982Orientation.signs 32 0x91a4a9509150906565739051903163a8907691a451a4a183a673a05363729172a652653251326032815097869286327696b572859085a875a3758275a07551837083827380738753a25365325132))).map Grid.toRows)
private def box11982_13_gram7_run0 : Option (Grid 12) := box11982_13_gram7_run0Rows.map Grid.ofRows
private theorem box11982_13_gram7_run0_eq : (box11982_13_gram6_left.bind (run row11982Orientation.signs 32 0x91a4a9509150906565739051903163a8907691a451a4a183a673a05363729172a652653251326032815097869286327696b572859085a875a3758275a07551837083827380738753a25365325132)) = box11982_13_gram7_run0 := by decide +kernel

private def box11982_13_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_13_gram7_run0.bind (run row11982Orientation.signs 7 0x91a4a95091509065657390519031))).map Grid.toRows)
private def box11982_13_gram7_run32 : Option (Grid 12) := box11982_13_gram7_run32Rows.map Grid.ofRows
private theorem box11982_13_gram7_run32_eq : (box11982_13_gram7_run0.bind (run row11982Orientation.signs 7 0x91a4a95091509065657390519031)) = box11982_13_gram7_run32 := by decide +kernel

private theorem box11982_13_gram7_run : box11982_13_gram6_left.bind (run row11982Orientation.signs 39 0x91a4a9509150906565739051903163a8907691a451a4a183a673a05363729172a652653251326032815097869286327696b572859085a875a3758275a07551837083827380738753a25365325132) = box11982_13_gram7_run32 :=
  run_from_eq row11982Orientation.signs 32 7 0x91a4a9509150906565739051903163a8907691a451a4a183a673a05363729172a652653251326032815097869286327696b572859085a875a3758275a07551837083827380738753a25365325132 box11982_13_gram7_run0_eq (box11982_13_gram7_run32_eq)

def box11982_13_gram7 : Tree 12 := .close 39 0x91a4a9509150906565739051903163a8907691a451a4a183a673a05363729172a652653251326032815097869286327696b572859085a875a3758275a07551837083827380738753a25365325132
private theorem box11982_13_gram7_checked : box11982_13_gram7.checkToFrom row11982Orientation.signs (fun _ => false) box11982_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box11982_13_gram7_run (by decide +kernel)

private def box11982_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_13_gram6_right.bind (run row11982Orientation.signs 22 0xa194a95291529251923121303210928691a4a183a2539152968792868276a875a37582738753815021505130))).map Grid.toRows)
private def box11982_13_gram8_run0 : Option (Grid 12) := box11982_13_gram8_run0Rows.map Grid.ofRows
private theorem box11982_13_gram8_run0_eq : (box11982_13_gram6_right.bind (run row11982Orientation.signs 22 0xa194a95291529251923121303210928691a4a183a2539152968792868276a875a37582738753815021505130)) = box11982_13_gram8_run0 := by decide +kernel

private theorem box11982_13_gram8_run : box11982_13_gram6_right.bind (run row11982Orientation.signs 22 0xa194a95291529251923121303210928691a4a183a2539152968792868276a875a37582738753815021505130) = box11982_13_gram8_run0 :=
  box11982_13_gram8_run0_eq

def box11982_13_gram8 : Tree 12 := .close 22 0xa194a95291529251923121303210928691a4a183a2539152968792868276a875a37582738753815021505130
private theorem box11982_13_gram8_checked : box11982_13_gram8.checkToFrom row11982Orientation.signs (fun _ => false) box11982_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box11982_13_gram8_run (by decide +kernel)

def box11982_13_gram6 : Tree 12 := .split 3 0x518381505120 3 5 (-148318217011219) box11982_13_gram7 box11982_13_gram8
private theorem box11982_13_gram6_checked : box11982_13_gram6.checkToFrom row11982Orientation.signs (fun _ => false) box11982_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box11982_13_gram6_run box11982_13_gram6_left_eq box11982_13_gram6_right_eq box11982_13_gram7_checked box11982_13_gram8_checked

private def box11982_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_13_gram5_right.bind (run row11982Orientation.signs 2 0x90855130))).map Grid.toRows)
private def box11982_13_gram9_run0 : Option (Grid 12) := box11982_13_gram9_run0Rows.map Grid.ofRows
private theorem box11982_13_gram9_run0_eq : (box11982_13_gram5_right.bind (run row11982Orientation.signs 2 0x90855130)) = box11982_13_gram9_run0 := by decide +kernel

private theorem box11982_13_gram9_run : box11982_13_gram5_right.bind (run row11982Orientation.signs 2 0x90855130) = box11982_13_gram9_run0 :=
  box11982_13_gram9_run0_eq

private def box11982_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_13_gram9_run0 0 0 3 5 (-148318217011219) false).map Grid.toRows)
private def box11982_13_gram9_left : Option (Grid 12) := box11982_13_gram9_leftRows.map Grid.ofRows
private theorem box11982_13_gram9_left_eq : splitChild? row11982Orientation.signs box11982_13_gram9_run0 0 0 3 5 (-148318217011219) false = box11982_13_gram9_left := by decide +kernel

private def box11982_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_13_gram9_run0 0 0 3 5 (-148318217011219) true).map Grid.toRows)
private def box11982_13_gram9_right : Option (Grid 12) := box11982_13_gram9_rightRows.map Grid.ofRows
private theorem box11982_13_gram9_right_eq : splitChild? row11982Orientation.signs box11982_13_gram9_run0 0 0 3 5 (-148318217011219) true = box11982_13_gram9_right := by decide +kernel

private def box11982_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_13_gram9_left.bind (run row11982Orientation.signs 24 0xa194a95291529251923121502195a27591a451a4a183917297869286a875a3758275718382738753a253815381505130))).map Grid.toRows)
private def box11982_13_gram10_run0 : Option (Grid 12) := box11982_13_gram10_run0Rows.map Grid.ofRows
private theorem box11982_13_gram10_run0_eq : (box11982_13_gram9_left.bind (run row11982Orientation.signs 24 0xa194a95291529251923121502195a27591a451a4a183917297869286a875a3758275718382738753a253815381505130)) = box11982_13_gram10_run0 := by decide +kernel

private theorem box11982_13_gram10_run : box11982_13_gram9_left.bind (run row11982Orientation.signs 24 0xa194a95291529251923121502195a27591a451a4a183917297869286a875a3758275718382738753a253815381505130) = box11982_13_gram10_run0 :=
  box11982_13_gram10_run0_eq

def box11982_13_gram10 : Tree 12 := .close 24 0xa194a95291529251923121502195a27591a451a4a183917297869286a875a3758275718382738753a253815381505130
private theorem box11982_13_gram10_checked : box11982_13_gram10.checkToFrom row11982Orientation.signs (fun _ => false) box11982_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box11982_13_gram10_run (by decide +kernel)

private def box11982_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_13_gram9_right.bind (run row11982Orientation.signs 25 0x951091a4a9509051903191729286906591a451a4a183a083a05381709687978682769385a875a37570836573827380738753))).map Grid.toRows)
private def box11982_13_gram11_run0 : Option (Grid 12) := box11982_13_gram11_run0Rows.map Grid.ofRows
private theorem box11982_13_gram11_run0_eq : (box11982_13_gram9_right.bind (run row11982Orientation.signs 25 0x951091a4a9509051903191729286906591a451a4a183a083a05381709687978682769385a875a37570836573827380738753)) = box11982_13_gram11_run0 := by decide +kernel

private theorem box11982_13_gram11_run : box11982_13_gram9_right.bind (run row11982Orientation.signs 25 0x951091a4a9509051903191729286906591a451a4a183a083a05381709687978682769385a875a37570836573827380738753) = box11982_13_gram11_run0 :=
  box11982_13_gram11_run0_eq

def box11982_13_gram11 : Tree 12 := .close 25 0x951091a4a9509051903191729286906591a451a4a183a083a05381709687978682769385a875a37570836573827380738753
private theorem box11982_13_gram11_checked : box11982_13_gram11.checkToFrom row11982Orientation.signs (fun _ => false) box11982_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box11982_13_gram11_run (by decide +kernel)

def box11982_13_gram9 : Tree 12 := .split 2 0x90855130 3 5 (-148318217011219) box11982_13_gram10 box11982_13_gram11
private theorem box11982_13_gram9_checked : box11982_13_gram9.checkToFrom row11982Orientation.signs (fun _ => false) box11982_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box11982_13_gram9_run box11982_13_gram9_left_eq box11982_13_gram9_right_eq box11982_13_gram10_checked box11982_13_gram11_checked

def box11982_13_gram5 : Tree 12 := .split 6 0x518381709687a37570838753 0 5 (44765825107295) box11982_13_gram6 box11982_13_gram9
private theorem box11982_13_gram5_checked : box11982_13_gram5.checkToFrom row11982Orientation.signs (fun _ => false) box11982_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box11982_13_gram5_run box11982_13_gram5_left_eq box11982_13_gram5_right_eq box11982_13_gram6_checked box11982_13_gram9_checked

def box11982_13_gram3 : Tree 12 := .split 0 0x0 3 5 (-164609751588148) box11982_13_gram4 box11982_13_gram5
private theorem box11982_13_gram3_checked : box11982_13_gram3.checkToFrom row11982Orientation.signs (fun _ => false) box11982_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box11982_13_gram3_run box11982_13_gram3_left_eq box11982_13_gram3_right_eq box11982_13_gram4_checked box11982_13_gram5_checked

private theorem box11982_13_gram12_run : box11982_13_gram2_right.bind (run row11982Orientation.signs 0 0x0) = box11982_13_gram2_right :=
  run_from_zero row11982Orientation.signs 0 box11982_13_gram2_right

private def box11982_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_13_gram2_right 0 0 3 5 (-162767022038441) false).map Grid.toRows)
private def box11982_13_gram12_left : Option (Grid 12) := box11982_13_gram12_leftRows.map Grid.ofRows
private theorem box11982_13_gram12_left_eq : splitChild? row11982Orientation.signs box11982_13_gram2_right 0 0 3 5 (-162767022038441) false = box11982_13_gram12_left := by decide +kernel

private def box11982_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_13_gram2_right 0 0 3 5 (-162767022038441) true).map Grid.toRows)
private def box11982_13_gram12_right : Option (Grid 12) := box11982_13_gram12_rightRows.map Grid.ofRows
private theorem box11982_13_gram12_right_eq : splitChild? row11982Orientation.signs box11982_13_gram2_right 0 0 3 5 (-162767022038441) true = box11982_13_gram12_right := by decide +kernel

private def box11982_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_13_gram12_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_13_gram13_run0 : Option (Grid 12) := box11982_13_gram13_run0Rows.map Grid.ofRows
private theorem box11982_13_gram13_run0_eq : (box11982_13_gram12_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_13_gram13_run0 := by decide +kernel

private theorem box11982_13_gram13_run : box11982_13_gram12_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_13_gram13_run0 :=
  box11982_13_gram13_run0_eq

def box11982_13_gram13 : Tree 12 := .close 1 0x5130
private theorem box11982_13_gram13_checked : box11982_13_gram13.checkToFrom row11982Orientation.signs (fun _ => false) box11982_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box11982_13_gram13_run (by decide +kernel)

private def box11982_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_13_gram12_right.bind (run row11982Orientation.signs 4 0x8170968787537053))).map Grid.toRows)
private def box11982_13_gram14_run0 : Option (Grid 12) := box11982_13_gram14_run0Rows.map Grid.ofRows
private theorem box11982_13_gram14_run0_eq : (box11982_13_gram12_right.bind (run row11982Orientation.signs 4 0x8170968787537053)) = box11982_13_gram14_run0 := by decide +kernel

private theorem box11982_13_gram14_run : box11982_13_gram12_right.bind (run row11982Orientation.signs 4 0x8170968787537053) = box11982_13_gram14_run0 :=
  box11982_13_gram14_run0_eq

private def box11982_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_13_gram14_run0 0 0 0 5 (78932891117229) false).map Grid.toRows)
private def box11982_13_gram14_left : Option (Grid 12) := box11982_13_gram14_leftRows.map Grid.ofRows
private theorem box11982_13_gram14_left_eq : splitChild? row11982Orientation.signs box11982_13_gram14_run0 0 0 0 5 (78932891117229) false = box11982_13_gram14_left := by decide +kernel

private def box11982_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_13_gram14_run0 0 0 0 5 (78932891117229) true).map Grid.toRows)
private def box11982_13_gram14_right : Option (Grid 12) := box11982_13_gram14_rightRows.map Grid.ofRows
private theorem box11982_13_gram14_right_eq : splitChild? row11982Orientation.signs box11982_13_gram14_run0 0 0 0 5 (78932891117229) true = box11982_13_gram14_right := by decide +kernel

private theorem box11982_13_gram15_run : box11982_13_gram14_left.bind (run row11982Orientation.signs 0 0x0) = box11982_13_gram14_left :=
  run_from_zero row11982Orientation.signs 0 box11982_13_gram14_left

private def box11982_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_13_gram14_left 0 0 3 5 (-147396852236365) false).map Grid.toRows)
private def box11982_13_gram15_left : Option (Grid 12) := box11982_13_gram15_leftRows.map Grid.ofRows
private theorem box11982_13_gram15_left_eq : splitChild? row11982Orientation.signs box11982_13_gram14_left 0 0 3 5 (-147396852236365) false = box11982_13_gram15_left := by decide +kernel

private def box11982_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_13_gram14_left 0 0 3 5 (-147396852236365) true).map Grid.toRows)
private def box11982_13_gram15_right : Option (Grid 12) := box11982_13_gram15_rightRows.map Grid.ofRows
private theorem box11982_13_gram15_right_eq : splitChild? row11982Orientation.signs box11982_13_gram14_left 0 0 3 5 (-147396852236365) true = box11982_13_gram15_right := by decide +kernel

private def box11982_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_13_gram15_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_13_gram16_run0 : Option (Grid 12) := box11982_13_gram16_run0Rows.map Grid.ofRows
private theorem box11982_13_gram16_run0_eq : (box11982_13_gram15_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_13_gram16_run0 := by decide +kernel

private theorem box11982_13_gram16_run : box11982_13_gram15_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_13_gram16_run0 :=
  box11982_13_gram16_run0_eq

def box11982_13_gram16 : Tree 12 := .close 1 0x5130
private theorem box11982_13_gram16_checked : box11982_13_gram16.checkToFrom row11982Orientation.signs (fun _ => false) box11982_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box11982_13_gram16_run (by decide +kernel)

private def box11982_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_13_gram15_right.bind (run row11982Orientation.signs 24 0x90529051923190319286907691a451a4a18393829172825081309687978692868276a875a37551838273807387537053))).map Grid.toRows)
private def box11982_13_gram17_run0 : Option (Grid 12) := box11982_13_gram17_run0Rows.map Grid.ofRows
private theorem box11982_13_gram17_run0_eq : (box11982_13_gram15_right.bind (run row11982Orientation.signs 24 0x90529051923190319286907691a451a4a18393829172825081309687978692868276a875a37551838273807387537053)) = box11982_13_gram17_run0 := by decide +kernel

private theorem box11982_13_gram17_run : box11982_13_gram15_right.bind (run row11982Orientation.signs 24 0x90529051923190319286907691a451a4a18393829172825081309687978692868276a875a37551838273807387537053) = box11982_13_gram17_run0 :=
  box11982_13_gram17_run0_eq

def box11982_13_gram17 : Tree 12 := .close 24 0x90529051923190319286907691a451a4a18393829172825081309687978692868276a875a37551838273807387537053
private theorem box11982_13_gram17_checked : box11982_13_gram17.checkToFrom row11982Orientation.signs (fun _ => false) box11982_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box11982_13_gram17_run (by decide +kernel)

def box11982_13_gram15 : Tree 12 := .split 0 0x0 3 5 (-147396852236365) box11982_13_gram16 box11982_13_gram17
private theorem box11982_13_gram15_checked : box11982_13_gram15.checkToFrom row11982Orientation.signs (fun _ => false) box11982_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box11982_13_gram15_run box11982_13_gram15_left_eq box11982_13_gram15_right_eq box11982_13_gram16_checked box11982_13_gram17_checked

private def box11982_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_13_gram14_right.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_13_gram18_run0 : Option (Grid 12) := box11982_13_gram18_run0Rows.map Grid.ofRows
private theorem box11982_13_gram18_run0_eq : (box11982_13_gram14_right.bind (run row11982Orientation.signs 1 0x5130)) = box11982_13_gram18_run0 := by decide +kernel

private theorem box11982_13_gram18_run : box11982_13_gram14_right.bind (run row11982Orientation.signs 1 0x5130) = box11982_13_gram18_run0 :=
  box11982_13_gram18_run0_eq

def box11982_13_gram18 : Tree 12 := .close 1 0x5130
private theorem box11982_13_gram18_checked : box11982_13_gram18.checkToFrom row11982Orientation.signs (fun _ => false) box11982_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box11982_13_gram18_run (by decide +kernel)

def box11982_13_gram14 : Tree 12 := .split 4 0x8170968787537053 0 5 (78932891117229) box11982_13_gram15 box11982_13_gram18
private theorem box11982_13_gram14_checked : box11982_13_gram14.checkToFrom row11982Orientation.signs (fun _ => false) box11982_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box11982_13_gram14_run box11982_13_gram14_left_eq box11982_13_gram14_right_eq box11982_13_gram15_checked box11982_13_gram18_checked

def box11982_13_gram12 : Tree 12 := .split 0 0x0 3 5 (-162767022038441) box11982_13_gram13 box11982_13_gram14
private theorem box11982_13_gram12_checked : box11982_13_gram12.checkToFrom row11982Orientation.signs (fun _ => false) box11982_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box11982_13_gram12_run box11982_13_gram12_left_eq box11982_13_gram12_right_eq box11982_13_gram13_checked box11982_13_gram14_checked

def box11982_13_gram2 : Tree 12 := .split 1 0x6532 0 5 (61849358112262) box11982_13_gram3 box11982_13_gram12
private theorem box11982_13_gram2_checked : box11982_13_gram2.checkToFrom row11982Orientation.signs (fun _ => false) box11982_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box11982_13_gram2_run box11982_13_gram2_left_eq box11982_13_gram2_right_eq box11982_13_gram3_checked box11982_13_gram12_checked

private def box11982_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_13_gram1_right.bind (run row11982Orientation.signs 7 0x92b653a89687a875937565738753))).map Grid.toRows)
private def box11982_13_gram19_run0 : Option (Grid 12) := box11982_13_gram19_run0Rows.map Grid.ofRows
private theorem box11982_13_gram19_run0_eq : (box11982_13_gram1_right.bind (run row11982Orientation.signs 7 0x92b653a89687a875937565738753)) = box11982_13_gram19_run0 := by decide +kernel

private theorem box11982_13_gram19_run : box11982_13_gram1_right.bind (run row11982Orientation.signs 7 0x92b653a89687a875937565738753) = box11982_13_gram19_run0 :=
  box11982_13_gram19_run0_eq

private def box11982_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_13_gram19_run0 0 0 0 5 (61849358112262) false).map Grid.toRows)
private def box11982_13_gram19_left : Option (Grid 12) := box11982_13_gram19_leftRows.map Grid.ofRows
private theorem box11982_13_gram19_left_eq : splitChild? row11982Orientation.signs box11982_13_gram19_run0 0 0 0 5 (61849358112262) false = box11982_13_gram19_left := by decide +kernel

private def box11982_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_13_gram19_run0 0 0 0 5 (61849358112262) true).map Grid.toRows)
private def box11982_13_gram19_right : Option (Grid 12) := box11982_13_gram19_rightRows.map Grid.ofRows
private theorem box11982_13_gram19_right_eq : splitChild? row11982Orientation.signs box11982_13_gram19_run0 0 0 0 5 (61849358112262) true = box11982_13_gram19_right := by decide +kernel

private def box11982_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_13_gram19_left.bind (run row11982Orientation.signs 1 0x5120))).map Grid.toRows)
private def box11982_13_gram20_run0 : Option (Grid 12) := box11982_13_gram20_run0Rows.map Grid.ofRows
private theorem box11982_13_gram20_run0_eq : (box11982_13_gram19_left.bind (run row11982Orientation.signs 1 0x5120)) = box11982_13_gram20_run0 := by decide +kernel

private theorem box11982_13_gram20_run : box11982_13_gram19_left.bind (run row11982Orientation.signs 1 0x5120) = box11982_13_gram20_run0 :=
  box11982_13_gram20_run0_eq

private def box11982_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_13_gram20_run0 0 0 3 5 (-101680556841798) false).map Grid.toRows)
private def box11982_13_gram20_left : Option (Grid 12) := box11982_13_gram20_leftRows.map Grid.ofRows
private theorem box11982_13_gram20_left_eq : splitChild? row11982Orientation.signs box11982_13_gram20_run0 0 0 3 5 (-101680556841798) false = box11982_13_gram20_left := by decide +kernel

private def box11982_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_13_gram20_run0 0 0 3 5 (-101680556841798) true).map Grid.toRows)
private def box11982_13_gram20_right : Option (Grid 12) := box11982_13_gram20_rightRows.map Grid.ofRows
private theorem box11982_13_gram20_right_eq : splitChild? row11982Orientation.signs box11982_13_gram20_run0 0 0 3 5 (-101680556841798) true = box11982_13_gram20_right := by decide +kernel

private def box11982_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_13_gram20_left.bind (run row11982Orientation.signs 32 0xa194a183a9638163a653615365925192967293729231219791a4a1838163a9539372637291729231728591a4a183a953917297868276a875a3759365827387536532))).map Grid.toRows)
private def box11982_13_gram21_run0 : Option (Grid 12) := box11982_13_gram21_run0Rows.map Grid.ofRows
private theorem box11982_13_gram21_run0_eq : (box11982_13_gram20_left.bind (run row11982Orientation.signs 32 0xa194a183a9638163a653615365925192967293729231219791a4a1838163a9539372637291729231728591a4a183a953917297868276a875a3759365827387536532)) = box11982_13_gram21_run0 := by decide +kernel

private def box11982_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_13_gram21_run0.bind (run row11982Orientation.signs 1 0xa194))).map Grid.toRows)
private def box11982_13_gram21_run32 : Option (Grid 12) := box11982_13_gram21_run32Rows.map Grid.ofRows
private theorem box11982_13_gram21_run32_eq : (box11982_13_gram21_run0.bind (run row11982Orientation.signs 1 0xa194)) = box11982_13_gram21_run32 := by decide +kernel

private theorem box11982_13_gram21_run : box11982_13_gram20_left.bind (run row11982Orientation.signs 33 0xa194a183a9638163a653615365925192967293729231219791a4a1838163a9539372637291729231728591a4a183a953917297868276a875a3759365827387536532) = box11982_13_gram21_run32 :=
  run_from_eq row11982Orientation.signs 32 1 0xa194a183a9638163a653615365925192967293729231219791a4a1838163a9539372637291729231728591a4a183a953917297868276a875a3759365827387536532 box11982_13_gram21_run0_eq (box11982_13_gram21_run32_eq)

def box11982_13_gram21 : Tree 12 := .close 33 0xa194a183a9638163a653615365925192967293729231219791a4a1838163a9539372637291729231728591a4a183a953917297868276a875a3759365827387536532
private theorem box11982_13_gram21_checked : box11982_13_gram21.checkToFrom row11982Orientation.signs (fun _ => false) box11982_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box11982_13_gram21_run (by decide +kernel)

private def box11982_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_13_gram20_right.bind (run row11982Orientation.signs 8 0x98767685658365738753965393526532))).map Grid.toRows)
private def box11982_13_gram22_run0 : Option (Grid 12) := box11982_13_gram22_run0Rows.map Grid.ofRows
private theorem box11982_13_gram22_run0_eq : (box11982_13_gram20_right.bind (run row11982Orientation.signs 8 0x98767685658365738753965393526532)) = box11982_13_gram22_run0 := by decide +kernel

private theorem box11982_13_gram22_run : box11982_13_gram20_right.bind (run row11982Orientation.signs 8 0x98767685658365738753965393526532) = box11982_13_gram22_run0 :=
  box11982_13_gram22_run0_eq

def box11982_13_gram22 : Tree 12 := .close 8 0x98767685658365738753965393526532
private theorem box11982_13_gram22_checked : box11982_13_gram22.checkToFrom row11982Orientation.signs (fun _ => false) box11982_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box11982_13_gram22_run (by decide +kernel)

def box11982_13_gram20 : Tree 12 := .split 1 0x5120 3 5 (-101680556841798) box11982_13_gram21 box11982_13_gram22
private theorem box11982_13_gram20_checked : box11982_13_gram20.checkToFrom row11982Orientation.signs (fun _ => false) box11982_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box11982_13_gram20_run box11982_13_gram20_left_eq box11982_13_gram20_right_eq box11982_13_gram21_checked box11982_13_gram22_checked

private theorem box11982_13_gram23_run : box11982_13_gram19_right.bind (run row11982Orientation.signs 0 0x0) = box11982_13_gram19_right :=
  run_from_zero row11982Orientation.signs 0 box11982_13_gram19_right

private def box11982_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_13_gram19_right 0 0 3 5 (-101680556841798) false).map Grid.toRows)
private def box11982_13_gram23_left : Option (Grid 12) := box11982_13_gram23_leftRows.map Grid.ofRows
private theorem box11982_13_gram23_left_eq : splitChild? row11982Orientation.signs box11982_13_gram19_right 0 0 3 5 (-101680556841798) false = box11982_13_gram23_left := by decide +kernel

private def box11982_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_13_gram19_right 0 0 3 5 (-101680556841798) true).map Grid.toRows)
private def box11982_13_gram23_right : Option (Grid 12) := box11982_13_gram23_rightRows.map Grid.ofRows
private theorem box11982_13_gram23_right_eq : splitChild? row11982Orientation.signs box11982_13_gram19_right 0 0 3 5 (-101680556841798) true = box11982_13_gram23_right := by decide +kernel

private def box11982_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_13_gram23_left.bind (run row11982Orientation.signs 19 0x9130931091a4a9539372905292319031907691a4a183a95391729786a875a375936587536532))).map Grid.toRows)
private def box11982_13_gram24_run0 : Option (Grid 12) := box11982_13_gram24_run0Rows.map Grid.ofRows
private theorem box11982_13_gram24_run0_eq : (box11982_13_gram23_left.bind (run row11982Orientation.signs 19 0x9130931091a4a9539372905292319031907691a4a183a95391729786a875a375936587536532)) = box11982_13_gram24_run0 := by decide +kernel

private theorem box11982_13_gram24_run : box11982_13_gram23_left.bind (run row11982Orientation.signs 19 0x9130931091a4a9539372905292319031907691a4a183a95391729786a875a375936587536532) = box11982_13_gram24_run0 :=
  box11982_13_gram24_run0_eq

def box11982_13_gram24 : Tree 12 := .close 19 0x9130931091a4a9539372905292319031907691a4a183a95391729786a875a375936587536532
private theorem box11982_13_gram24_checked : box11982_13_gram24.checkToFrom row11982Orientation.signs (fun _ => false) box11982_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box11982_13_gram24_run (by decide +kernel)

private def box11982_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_13_gram23_right.bind (run row11982Orientation.signs 8 0x98767685658365738753965393526532))).map Grid.toRows)
private def box11982_13_gram25_run0 : Option (Grid 12) := box11982_13_gram25_run0Rows.map Grid.ofRows
private theorem box11982_13_gram25_run0_eq : (box11982_13_gram23_right.bind (run row11982Orientation.signs 8 0x98767685658365738753965393526532)) = box11982_13_gram25_run0 := by decide +kernel

private theorem box11982_13_gram25_run : box11982_13_gram23_right.bind (run row11982Orientation.signs 8 0x98767685658365738753965393526532) = box11982_13_gram25_run0 :=
  box11982_13_gram25_run0_eq

def box11982_13_gram25 : Tree 12 := .close 8 0x98767685658365738753965393526532
private theorem box11982_13_gram25_checked : box11982_13_gram25.checkToFrom row11982Orientation.signs (fun _ => false) box11982_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box11982_13_gram25_run (by decide +kernel)

def box11982_13_gram23 : Tree 12 := .split 0 0x0 3 5 (-101680556841798) box11982_13_gram24 box11982_13_gram25
private theorem box11982_13_gram23_checked : box11982_13_gram23.checkToFrom row11982Orientation.signs (fun _ => false) box11982_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box11982_13_gram23_run box11982_13_gram23_left_eq box11982_13_gram23_right_eq box11982_13_gram24_checked box11982_13_gram25_checked

def box11982_13_gram19 : Tree 12 := .split 7 0x92b653a89687a875937565738753 0 5 (61849358112262) box11982_13_gram20 box11982_13_gram23
private theorem box11982_13_gram19_checked : box11982_13_gram19.checkToFrom row11982Orientation.signs (fun _ => false) box11982_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box11982_13_gram19_run box11982_13_gram19_left_eq box11982_13_gram19_right_eq box11982_13_gram20_checked box11982_13_gram23_checked

def box11982_13_gram1 : Tree 12 := .split 1 0x9085 3 5 (-132026682434289) box11982_13_gram2 box11982_13_gram19
private theorem box11982_13_gram1_checked : box11982_13_gram1.checkToFrom row11982Orientation.signs (fun _ => false) box11982_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box11982_13_gram1_run box11982_13_gram1_left_eq box11982_13_gram1_right_eq box11982_13_gram2_checked box11982_13_gram19_checked

private def box11982_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_13_gram0_right.bind (run row11982Orientation.signs 24 0x93109372905292319031938091702170975092b670957183816390526130968792b696b5908590755062605265808750))).map Grid.toRows)
private def box11982_13_gram26_run0 : Option (Grid 12) := box11982_13_gram26_run0Rows.map Grid.ofRows
private theorem box11982_13_gram26_run0_eq : (box11982_13_gram0_right.bind (run row11982Orientation.signs 24 0x93109372905292319031938091702170975092b670957183816390526130968792b696b5908590755062605265808750)) = box11982_13_gram26_run0 := by decide +kernel

private theorem box11982_13_gram26_run : box11982_13_gram0_right.bind (run row11982Orientation.signs 24 0x93109372905292319031938091702170975092b670957183816390526130968792b696b5908590755062605265808750) = box11982_13_gram26_run0 :=
  box11982_13_gram26_run0_eq

def box11982_13_gram26 : Tree 12 := .close 24 0x93109372905292319031938091702170975092b670957183816390526130968792b696b5908590755062605265808750
private theorem box11982_13_gram26_checked : box11982_13_gram26.checkToFrom row11982Orientation.signs (fun _ => false) box11982_13_gram0_right = true :=
  Tree.checkToFrom_close_eq box11982_13_gram26_run (by decide +kernel)

def box11982_13_gram0 : Tree 12 := .split 34 0x76326132a6738763b263726381637063b3729372637260726132703261702130b276327692b5b26372637063b37263726172763270326032613021303276607276323270 0 5 (96016424122196) box11982_13_gram1 box11982_13_gram26
private theorem box11982_13_gram0_checked : box11982_13_gram0.checkToFrom row11982Orientation.signs (fun _ => false) box11982_13_start = true :=
  Tree.checkToFrom_split_eq box11982_13_gram0_run box11982_13_gram0_left_eq box11982_13_gram0_right_eq box11982_13_gram1_checked box11982_13_gram26_checked

def box11982_13 : CoherenceTree 12 := .box box11982_13_gram0

theorem box11982_13_checked : box11982_13.withAngles row11982Pattern row11982Orientation.signs row11982Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11982Pattern) (s := row11982Orientation.signs) (cuts := row11982Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box11982_13_gram0)
    box11982_13_start_eq box11982_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
