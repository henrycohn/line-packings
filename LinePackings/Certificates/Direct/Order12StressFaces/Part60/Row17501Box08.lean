module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17501 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17501_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17501Pattern row17501Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box17501_8_start : Option (Grid 12) := box17501_8_startRows.map Grid.ofRows
private theorem box17501_8_start_eq : (some (angleStart row17501Pattern row17501Cuts (206743370393976, 207112806300908))) = box17501_8_start := by decide +kernel

private def box17501_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_8_start.bind (run row17501Orientation.signs 6 0xb28797a5426584b273824031))).map Grid.toRows)
private def box17501_8_gram0_run0 : Option (Grid 12) := box17501_8_gram0_run0Rows.map Grid.ofRows
private theorem box17501_8_gram0_run0_eq : (box17501_8_start.bind (run row17501Orientation.signs 6 0xb28797a5426584b273824031)) = box17501_8_gram0_run0 := by decide +kernel

private theorem box17501_8_gram0_run : box17501_8_start.bind (run row17501Orientation.signs 6 0xb28797a5426584b273824031) = box17501_8_gram0_run0 :=
  box17501_8_gram0_run0_eq

private def box17501_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_8_gram0_run0 0 0 3 6 (-114671920349500) false).map Grid.toRows)
private def box17501_8_gram0_left : Option (Grid 12) := box17501_8_gram0_leftRows.map Grid.ofRows
private theorem box17501_8_gram0_left_eq : splitChild? row17501Orientation.signs box17501_8_gram0_run0 0 0 3 6 (-114671920349500) false = box17501_8_gram0_left := by decide +kernel

private def box17501_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_8_gram0_run0 0 0 3 6 (-114671920349500) true).map Grid.toRows)
private def box17501_8_gram0_right : Option (Grid 12) := box17501_8_gram0_rightRows.map Grid.ofRows
private theorem box17501_8_gram0_right_eq : splitChild? row17501Orientation.signs box17501_8_gram0_run0 0 0 3 6 (-114671920349500) true = box17501_8_gram0_right := by decide +kernel

private def box17501_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_8_gram0_left.bind (run row17501Orientation.signs 1 0x3260))).map Grid.toRows)
private def box17501_8_gram1_run0 : Option (Grid 12) := box17501_8_gram1_run0Rows.map Grid.ofRows
private theorem box17501_8_gram1_run0_eq : (box17501_8_gram0_left.bind (run row17501Orientation.signs 1 0x3260)) = box17501_8_gram1_run0 := by decide +kernel

private theorem box17501_8_gram1_run : box17501_8_gram0_left.bind (run row17501Orientation.signs 1 0x3260) = box17501_8_gram1_run0 :=
  box17501_8_gram1_run0_eq

private def box17501_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_8_gram1_run0 0 0 2 3 (78075184483161) false).map Grid.toRows)
private def box17501_8_gram1_left : Option (Grid 12) := box17501_8_gram1_leftRows.map Grid.ofRows
private theorem box17501_8_gram1_left_eq : splitChild? row17501Orientation.signs box17501_8_gram1_run0 0 0 2 3 (78075184483161) false = box17501_8_gram1_left := by decide +kernel

private def box17501_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_8_gram1_run0 0 0 2 3 (78075184483161) true).map Grid.toRows)
private def box17501_8_gram1_right : Option (Grid 12) := box17501_8_gram1_rightRows.map Grid.ofRows
private theorem box17501_8_gram1_right_eq : splitChild? row17501Orientation.signs box17501_8_gram1_run0 0 0 2 3 (78075184483161) true = box17501_8_gram1_right := by decide +kernel

private theorem box17501_8_gram2_run : box17501_8_gram1_left.bind (run row17501Orientation.signs 0 0x0) = box17501_8_gram1_left :=
  run_from_zero row17501Orientation.signs 0 box17501_8_gram1_left

private def box17501_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_8_gram1_left 0 0 3 6 (-160892363325204) false).map Grid.toRows)
private def box17501_8_gram2_left : Option (Grid 12) := box17501_8_gram2_leftRows.map Grid.ofRows
private theorem box17501_8_gram2_left_eq : splitChild? row17501Orientation.signs box17501_8_gram1_left 0 0 3 6 (-160892363325204) false = box17501_8_gram2_left := by decide +kernel

private def box17501_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_8_gram1_left 0 0 3 6 (-160892363325204) true).map Grid.toRows)
private def box17501_8_gram2_right : Option (Grid 12) := box17501_8_gram2_rightRows.map Grid.ofRows
private theorem box17501_8_gram2_right_eq : splitChild? row17501Orientation.signs box17501_8_gram1_left 0 0 3 6 (-160892363325204) true = box17501_8_gram2_right := by decide +kernel

private theorem box17501_8_gram3_run : box17501_8_gram2_left.bind (run row17501Orientation.signs 0 0x0) = box17501_8_gram2_left :=
  run_from_zero row17501Orientation.signs 0 box17501_8_gram2_left

private def box17501_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_8_gram2_left 0 0 2 3 (47107688760818) false).map Grid.toRows)
private def box17501_8_gram3_left : Option (Grid 12) := box17501_8_gram3_leftRows.map Grid.ofRows
private theorem box17501_8_gram3_left_eq : splitChild? row17501Orientation.signs box17501_8_gram2_left 0 0 2 3 (47107688760818) false = box17501_8_gram3_left := by decide +kernel

private def box17501_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_8_gram2_left 0 0 2 3 (47107688760818) true).map Grid.toRows)
private def box17501_8_gram3_right : Option (Grid 12) := box17501_8_gram3_rightRows.map Grid.ofRows
private theorem box17501_8_gram3_right_eq : splitChild? row17501Orientation.signs box17501_8_gram2_left 0 0 2 3 (47107688760818) true = box17501_8_gram3_right := by decide +kernel

private def box17501_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_8_gram3_left.bind (run row17501Orientation.signs 4 0x5362613280322130))).map Grid.toRows)
private def box17501_8_gram4_run0 : Option (Grid 12) := box17501_8_gram4_run0Rows.map Grid.ofRows
private theorem box17501_8_gram4_run0_eq : (box17501_8_gram3_left.bind (run row17501Orientation.signs 4 0x5362613280322130)) = box17501_8_gram4_run0 := by decide +kernel

private theorem box17501_8_gram4_run : box17501_8_gram3_left.bind (run row17501Orientation.signs 4 0x5362613280322130) = box17501_8_gram4_run0 :=
  box17501_8_gram4_run0_eq

private def box17501_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_8_gram4_run0 0 0 3 6 (-184002584813056) false).map Grid.toRows)
private def box17501_8_gram4_left : Option (Grid 12) := box17501_8_gram4_leftRows.map Grid.ofRows
private theorem box17501_8_gram4_left_eq : splitChild? row17501Orientation.signs box17501_8_gram4_run0 0 0 3 6 (-184002584813056) false = box17501_8_gram4_left := by decide +kernel

private def box17501_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_8_gram4_run0 0 0 3 6 (-184002584813056) true).map Grid.toRows)
private def box17501_8_gram4_right : Option (Grid 12) := box17501_8_gram4_rightRows.map Grid.ofRows
private theorem box17501_8_gram4_right_eq : splitChild? row17501Orientation.signs box17501_8_gram4_run0 0 0 3 6 (-184002584813056) true = box17501_8_gram4_right := by decide +kernel

private def box17501_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_8_gram4_left.bind (run row17501Orientation.signs 1 0x6130))).map Grid.toRows)
private def box17501_8_gram5_run0 : Option (Grid 12) := box17501_8_gram5_run0Rows.map Grid.ofRows
private theorem box17501_8_gram5_run0_eq : (box17501_8_gram4_left.bind (run row17501Orientation.signs 1 0x6130)) = box17501_8_gram5_run0 := by decide +kernel

private theorem box17501_8_gram5_run : box17501_8_gram4_left.bind (run row17501Orientation.signs 1 0x6130) = box17501_8_gram5_run0 :=
  box17501_8_gram5_run0_eq

def box17501_8_gram5 : Tree 12 := .close 1 0x6130
private theorem box17501_8_gram5_checked : box17501_8_gram5.checkToFrom row17501Orientation.signs (fun _ => false) box17501_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box17501_8_gram5_run (by decide +kernel)

private def box17501_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_8_gram4_right.bind (run row17501Orientation.signs 13 0x43b6b68153867395853253868532538661939180859690839863))).map Grid.toRows)
private def box17501_8_gram6_run0 : Option (Grid 12) := box17501_8_gram6_run0Rows.map Grid.ofRows
private theorem box17501_8_gram6_run0_eq : (box17501_8_gram4_right.bind (run row17501Orientation.signs 13 0x43b6b68153867395853253868532538661939180859690839863)) = box17501_8_gram6_run0 := by decide +kernel

private theorem box17501_8_gram6_run : box17501_8_gram4_right.bind (run row17501Orientation.signs 13 0x43b6b68153867395853253868532538661939180859690839863) = box17501_8_gram6_run0 :=
  box17501_8_gram6_run0_eq

private def box17501_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_8_gram6_run0 0 0 2 3 (34669361579455) false).map Grid.toRows)
private def box17501_8_gram6_left : Option (Grid 12) := box17501_8_gram6_leftRows.map Grid.ofRows
private theorem box17501_8_gram6_left_eq : splitChild? row17501Orientation.signs box17501_8_gram6_run0 0 0 2 3 (34669361579455) false = box17501_8_gram6_left := by decide +kernel

private def box17501_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_8_gram6_run0 0 0 2 3 (34669361579455) true).map Grid.toRows)
private def box17501_8_gram6_right : Option (Grid 12) := box17501_8_gram6_rightRows.map Grid.ofRows
private theorem box17501_8_gram6_right_eq : splitChild? row17501Orientation.signs box17501_8_gram6_run0 0 0 2 3 (34669361579455) true = box17501_8_gram6_right := by decide +kernel

private def box17501_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_8_gram6_left.bind (run row17501Orientation.signs 32 0x9872976287b176b182b192b882b7b9a797a5ba7474a3b983b2839283b27382739753b38273827182b37287327532743287b1b271719897a573959753738271827532713287b197a573a5738287327532713287b17382718287b143218765425376b1b681b2819231432191307120a39573959083425353628132713261328032703243212130))).map Grid.toRows)
private def box17501_8_gram7_run0 : Option (Grid 12) := box17501_8_gram7_run0Rows.map Grid.ofRows
private theorem box17501_8_gram7_run0_eq : (box17501_8_gram6_left.bind (run row17501Orientation.signs 32 0x9872976287b176b182b192b882b7b9a797a5ba7474a3b983b2839283b27382739753b38273827182b37287327532743287b1b271719897a573959753738271827532713287b197a573a5738287327532713287b17382718287b143218765425376b1b681b2819231432191307120a39573959083425353628132713261328032703243212130)) = box17501_8_gram7_run0 := by decide +kernel

private def box17501_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_8_gram7_run0.bind (run row17501Orientation.signs 32 0x9872976287b176b182b192b882b7b9a797a5ba7474a3b983b2839283b27382739753b38273827182b37287327532743287b1b271719897a573959753738271827532713287b1))).map Grid.toRows)
private def box17501_8_gram7_run32 : Option (Grid 12) := box17501_8_gram7_run32Rows.map Grid.ofRows
private theorem box17501_8_gram7_run32_eq : (box17501_8_gram7_run0.bind (run row17501Orientation.signs 32 0x9872976287b176b182b192b882b7b9a797a5ba7474a3b983b2839283b27382739753b38273827182b37287327532743287b1b271719897a573959753738271827532713287b1)) = box17501_8_gram7_run32 := by decide +kernel

private def box17501_8_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_8_gram7_run32.bind (run row17501Orientation.signs 3 0x9872976287b1))).map Grid.toRows)
private def box17501_8_gram7_run64 : Option (Grid 12) := box17501_8_gram7_run64Rows.map Grid.ofRows
private theorem box17501_8_gram7_run64_eq : (box17501_8_gram7_run32.bind (run row17501Orientation.signs 3 0x9872976287b1)) = box17501_8_gram7_run64 := by decide +kernel

private theorem box17501_8_gram7_run : box17501_8_gram6_left.bind (run row17501Orientation.signs 67 0x9872976287b176b182b192b882b7b9a797a5ba7474a3b983b2839283b27382739753b38273827182b37287327532743287b1b271719897a573959753738271827532713287b197a573a5738287327532713287b17382718287b143218765425376b1b681b2819231432191307120a39573959083425353628132713261328032703243212130) = box17501_8_gram7_run64 :=
  run_from_eq row17501Orientation.signs 32 35 0x9872976287b176b182b192b882b7b9a797a5ba7474a3b983b2839283b27382739753b38273827182b37287327532743287b1b271719897a573959753738271827532713287b197a573a5738287327532713287b17382718287b143218765425376b1b681b2819231432191307120a39573959083425353628132713261328032703243212130 box17501_8_gram7_run0_eq (run_from_eq row17501Orientation.signs 32 3 0x9872976287b176b182b192b882b7b9a797a5ba7474a3b983b2839283b27382739753b38273827182b37287327532743287b1b271719897a573959753738271827532713287b1 box17501_8_gram7_run32_eq (box17501_8_gram7_run64_eq))

def box17501_8_gram7 : Tree 12 := .close 67 0x9872976287b176b182b192b882b7b9a797a5ba7474a3b983b2839283b27382739753b38273827182b37287327532743287b1b271719897a573959753738271827532713287b197a573a5738287327532713287b17382718287b143218765425376b1b681b2819231432191307120a39573959083425353628132713261328032703243212130
private theorem box17501_8_gram7_checked : box17501_8_gram7.checkToFrom row17501Orientation.signs (fun _ => false) box17501_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box17501_8_gram7_run (by decide +kernel)

private def box17501_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_8_gram6_right.bind (run row17501Orientation.signs 2 0x61322130))).map Grid.toRows)
private def box17501_8_gram8_run0 : Option (Grid 12) := box17501_8_gram8_run0Rows.map Grid.ofRows
private theorem box17501_8_gram8_run0_eq : (box17501_8_gram6_right.bind (run row17501Orientation.signs 2 0x61322130)) = box17501_8_gram8_run0 := by decide +kernel

private theorem box17501_8_gram8_run : box17501_8_gram6_right.bind (run row17501Orientation.signs 2 0x61322130) = box17501_8_gram8_run0 :=
  box17501_8_gram8_run0_eq

def box17501_8_gram8 : Tree 12 := .close 2 0x61322130
private theorem box17501_8_gram8_checked : box17501_8_gram8.checkToFrom row17501Orientation.signs (fun _ => false) box17501_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box17501_8_gram8_run (by decide +kernel)

def box17501_8_gram6 : Tree 12 := .split 13 0x43b6b68153867395853253868532538661939180859690839863 2 3 (34669361579455) box17501_8_gram7 box17501_8_gram8
private theorem box17501_8_gram6_checked : box17501_8_gram6.checkToFrom row17501Orientation.signs (fun _ => false) box17501_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box17501_8_gram6_run box17501_8_gram6_left_eq box17501_8_gram6_right_eq box17501_8_gram7_checked box17501_8_gram8_checked

def box17501_8_gram4 : Tree 12 := .split 4 0x5362613280322130 3 6 (-184002584813056) box17501_8_gram5 box17501_8_gram6
private theorem box17501_8_gram4_checked : box17501_8_gram4.checkToFrom row17501Orientation.signs (fun _ => false) box17501_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box17501_8_gram4_run box17501_8_gram4_left_eq box17501_8_gram4_right_eq box17501_8_gram5_checked box17501_8_gram6_checked

private def box17501_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_8_gram3_right.bind (run row17501Orientation.signs 1 0x6032))).map Grid.toRows)
private def box17501_8_gram9_run0 : Option (Grid 12) := box17501_8_gram9_run0Rows.map Grid.ofRows
private theorem box17501_8_gram9_run0_eq : (box17501_8_gram3_right.bind (run row17501Orientation.signs 1 0x6032)) = box17501_8_gram9_run0 := by decide +kernel

private theorem box17501_8_gram9_run : box17501_8_gram3_right.bind (run row17501Orientation.signs 1 0x6032) = box17501_8_gram9_run0 :=
  box17501_8_gram9_run0_eq

def box17501_8_gram9 : Tree 12 := .close 1 0x6032
private theorem box17501_8_gram9_checked : box17501_8_gram9.checkToFrom row17501Orientation.signs (fun _ => false) box17501_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box17501_8_gram9_run (by decide +kernel)

def box17501_8_gram3 : Tree 12 := .split 0 0x0 2 3 (47107688760818) box17501_8_gram4 box17501_8_gram9
private theorem box17501_8_gram3_checked : box17501_8_gram3.checkToFrom row17501Orientation.signs (fun _ => false) box17501_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box17501_8_gram3_run box17501_8_gram3_left_eq box17501_8_gram3_right_eq box17501_8_gram4_checked box17501_8_gram9_checked

private theorem box17501_8_gram10_run : box17501_8_gram2_right.bind (run row17501Orientation.signs 0 0x0) = box17501_8_gram2_right :=
  run_from_zero row17501Orientation.signs 0 box17501_8_gram2_right

private def box17501_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_8_gram2_right 0 0 2 3 (50153109440626) false).map Grid.toRows)
private def box17501_8_gram10_left : Option (Grid 12) := box17501_8_gram10_leftRows.map Grid.ofRows
private theorem box17501_8_gram10_left_eq : splitChild? row17501Orientation.signs box17501_8_gram2_right 0 0 2 3 (50153109440626) false = box17501_8_gram10_left := by decide +kernel

private def box17501_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_8_gram2_right 0 0 2 3 (50153109440626) true).map Grid.toRows)
private def box17501_8_gram10_right : Option (Grid 12) := box17501_8_gram10_rightRows.map Grid.ofRows
private theorem box17501_8_gram10_right_eq : splitChild? row17501Orientation.signs box17501_8_gram2_right 0 0 2 3 (50153109440626) true = box17501_8_gram10_right := by decide +kernel

private def box17501_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_8_gram10_left.bind (run row17501Orientation.signs 1 0x8032))).map Grid.toRows)
private def box17501_8_gram11_run0 : Option (Grid 12) := box17501_8_gram11_run0Rows.map Grid.ofRows
private theorem box17501_8_gram11_run0_eq : (box17501_8_gram10_left.bind (run row17501Orientation.signs 1 0x8032)) = box17501_8_gram11_run0 := by decide +kernel

private theorem box17501_8_gram11_run : box17501_8_gram10_left.bind (run row17501Orientation.signs 1 0x8032) = box17501_8_gram11_run0 :=
  box17501_8_gram11_run0_eq

private def box17501_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_8_gram11_run0 0 0 3 6 (-137782141837352) false).map Grid.toRows)
private def box17501_8_gram11_left : Option (Grid 12) := box17501_8_gram11_leftRows.map Grid.ofRows
private theorem box17501_8_gram11_left_eq : splitChild? row17501Orientation.signs box17501_8_gram11_run0 0 0 3 6 (-137782141837352) false = box17501_8_gram11_left := by decide +kernel

private def box17501_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_8_gram11_run0 0 0 3 6 (-137782141837352) true).map Grid.toRows)
private def box17501_8_gram11_right : Option (Grid 12) := box17501_8_gram11_rightRows.map Grid.ofRows
private theorem box17501_8_gram11_right_eq : splitChild? row17501Orientation.signs box17501_8_gram11_run0 0 0 3 6 (-137782141837352) true = box17501_8_gram11_right := by decide +kernel

private def box17501_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_8_gram11_left.bind (run row17501Orientation.signs 4 0x6193918085969863))).map Grid.toRows)
private def box17501_8_gram12_run0 : Option (Grid 12) := box17501_8_gram12_run0Rows.map Grid.ofRows
private theorem box17501_8_gram12_run0_eq : (box17501_8_gram11_left.bind (run row17501Orientation.signs 4 0x6193918085969863)) = box17501_8_gram12_run0 := by decide +kernel

private theorem box17501_8_gram12_run : box17501_8_gram11_left.bind (run row17501Orientation.signs 4 0x6193918085969863) = box17501_8_gram12_run0 :=
  box17501_8_gram12_run0_eq

private def box17501_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_8_gram12_run0 0 0 2 3 (36192071919359) false).map Grid.toRows)
private def box17501_8_gram12_left : Option (Grid 12) := box17501_8_gram12_leftRows.map Grid.ofRows
private theorem box17501_8_gram12_left_eq : splitChild? row17501Orientation.signs box17501_8_gram12_run0 0 0 2 3 (36192071919359) false = box17501_8_gram12_left := by decide +kernel

private def box17501_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_8_gram12_run0 0 0 2 3 (36192071919359) true).map Grid.toRows)
private def box17501_8_gram12_right : Option (Grid 12) := box17501_8_gram12_rightRows.map Grid.ofRows
private theorem box17501_8_gram12_right_eq : splitChild? row17501Orientation.signs box17501_8_gram12_run0 0 0 2 3 (36192071919359) true = box17501_8_gram12_right := by decide +kernel

private def box17501_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_8_gram12_left.bind (run row17501Orientation.signs 17 0x42534321538642538532432142b1b6814381b2819180538653628132613280322130))).map Grid.toRows)
private def box17501_8_gram13_run0 : Option (Grid 12) := box17501_8_gram13_run0Rows.map Grid.ofRows
private theorem box17501_8_gram13_run0_eq : (box17501_8_gram12_left.bind (run row17501Orientation.signs 17 0x42534321538642538532432142b1b6814381b2819180538653628132613280322130)) = box17501_8_gram13_run0 := by decide +kernel

private theorem box17501_8_gram13_run : box17501_8_gram12_left.bind (run row17501Orientation.signs 17 0x42534321538642538532432142b1b6814381b2819180538653628132613280322130) = box17501_8_gram13_run0 :=
  box17501_8_gram13_run0_eq

private def box17501_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_8_gram13_run0 0 0 3 6 (-149337252581278) false).map Grid.toRows)
private def box17501_8_gram13_left : Option (Grid 12) := box17501_8_gram13_leftRows.map Grid.ofRows
private theorem box17501_8_gram13_left_eq : splitChild? row17501Orientation.signs box17501_8_gram13_run0 0 0 3 6 (-149337252581278) false = box17501_8_gram13_left := by decide +kernel

private def box17501_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_8_gram13_run0 0 0 3 6 (-149337252581278) true).map Grid.toRows)
private def box17501_8_gram13_right : Option (Grid 12) := box17501_8_gram13_rightRows.map Grid.ofRows
private theorem box17501_8_gram13_right_eq : splitChild? row17501Orientation.signs box17501_8_gram13_run0 0 0 3 6 (-149337252581278) true = box17501_8_gram13_right := by decide +kernel

private def box17501_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_8_gram13_left.bind (run row17501Orientation.signs 21 0xb38287b1b2a787b2ba42b2a7a243ba4271204253a243713270324321a395739580939283986342535362))).map Grid.toRows)
private def box17501_8_gram14_run0 : Option (Grid 12) := box17501_8_gram14_run0Rows.map Grid.ofRows
private theorem box17501_8_gram14_run0_eq : (box17501_8_gram13_left.bind (run row17501Orientation.signs 21 0xb38287b1b2a787b2ba42b2a7a243ba4271204253a243713270324321a395739580939283986342535362)) = box17501_8_gram14_run0 := by decide +kernel

private theorem box17501_8_gram14_run : box17501_8_gram13_left.bind (run row17501Orientation.signs 21 0xb38287b1b2a787b2ba42b2a7a243ba4271204253a243713270324321a395739580939283986342535362) = box17501_8_gram14_run0 :=
  box17501_8_gram14_run0_eq

private def box17501_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_8_gram14_run0 0 0 2 3 (29211553158725) false).map Grid.toRows)
private def box17501_8_gram14_left : Option (Grid 12) := box17501_8_gram14_leftRows.map Grid.ofRows
private theorem box17501_8_gram14_left_eq : splitChild? row17501Orientation.signs box17501_8_gram14_run0 0 0 2 3 (29211553158725) false = box17501_8_gram14_left := by decide +kernel

private def box17501_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_8_gram14_run0 0 0 2 3 (29211553158725) true).map Grid.toRows)
private def box17501_8_gram14_right : Option (Grid 12) := box17501_8_gram14_rightRows.map Grid.ofRows
private theorem box17501_8_gram14_right_eq : splitChild? row17501Orientation.signs box17501_8_gram14_run0 0 0 2 3 (29211553158725) true = box17501_8_gram14_right := by decide +kernel

private def box17501_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_8_gram14_left.bind (run row17501Orientation.signs 18 0xb283b273b3827382b37287b1b2817120829673a5a3959263a54373825362813243212130))).map Grid.toRows)
private def box17501_8_gram15_run0 : Option (Grid 12) := box17501_8_gram15_run0Rows.map Grid.ofRows
private theorem box17501_8_gram15_run0_eq : (box17501_8_gram14_left.bind (run row17501Orientation.signs 18 0xb283b273b3827382b37287b1b2817120829673a5a3959263a54373825362813243212130)) = box17501_8_gram15_run0 := by decide +kernel

private theorem box17501_8_gram15_run : box17501_8_gram14_left.bind (run row17501Orientation.signs 18 0xb283b273b3827382b37287b1b2817120829673a5a3959263a54373825362813243212130) = box17501_8_gram15_run0 :=
  box17501_8_gram15_run0_eq

def box17501_8_gram15 : Tree 12 := .close 18 0xb283b273b3827382b37287b1b2817120829673a5a3959263a54373825362813243212130
private theorem box17501_8_gram15_checked : box17501_8_gram15.checkToFrom row17501Orientation.signs (fun _ => false) box17501_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box17501_8_gram15_run (by decide +kernel)

private def box17501_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_8_gram14_right.bind (run row17501Orientation.signs 18 0xb2a7ba95b983b543a543a243b382ba72b97295625362b532b2819231b321432182302130))).map Grid.toRows)
private def box17501_8_gram16_run0 : Option (Grid 12) := box17501_8_gram16_run0Rows.map Grid.ofRows
private theorem box17501_8_gram16_run0_eq : (box17501_8_gram14_right.bind (run row17501Orientation.signs 18 0xb2a7ba95b983b543a543a243b382ba72b97295625362b532b2819231b321432182302130)) = box17501_8_gram16_run0 := by decide +kernel

private theorem box17501_8_gram16_run : box17501_8_gram14_right.bind (run row17501Orientation.signs 18 0xb2a7ba95b983b543a543a243b382ba72b97295625362b532b2819231b321432182302130) = box17501_8_gram16_run0 :=
  box17501_8_gram16_run0_eq

def box17501_8_gram16 : Tree 12 := .close 18 0xb2a7ba95b983b543a543a243b382ba72b97295625362b532b2819231b321432182302130
private theorem box17501_8_gram16_checked : box17501_8_gram16.checkToFrom row17501Orientation.signs (fun _ => false) box17501_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box17501_8_gram16_run (by decide +kernel)

def box17501_8_gram14 : Tree 12 := .split 21 0xb38287b1b2a787b2ba42b2a7a243ba4271204253a243713270324321a395739580939283986342535362 2 3 (29211553158725) box17501_8_gram15 box17501_8_gram16
private theorem box17501_8_gram14_checked : box17501_8_gram14.checkToFrom row17501Orientation.signs (fun _ => false) box17501_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box17501_8_gram14_run box17501_8_gram14_left_eq box17501_8_gram14_right_eq box17501_8_gram15_checked box17501_8_gram16_checked

private def box17501_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_8_gram13_right.bind (run row17501Orientation.signs 32 0xb382b342b281432142b821b8b2a7ba95b5844253a243b9729562ba4284328132b981b28143219180b2878296b9868795a3958593809392839083986392639253425353624321))).map Grid.toRows)
private def box17501_8_gram17_run0 : Option (Grid 12) := box17501_8_gram17_run0Rows.map Grid.ofRows
private theorem box17501_8_gram17_run0_eq : (box17501_8_gram13_right.bind (run row17501Orientation.signs 32 0xb382b342b281432142b821b8b2a7ba95b5844253a243b9729562ba4284328132b981b28143219180b2878296b9868795a3958593809392839083986392639253425353624321)) = box17501_8_gram17_run0 := by decide +kernel

private def box17501_8_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_8_gram17_run0.bind (run row17501Orientation.signs 3 0xb382b342b281))).map Grid.toRows)
private def box17501_8_gram17_run32 : Option (Grid 12) := box17501_8_gram17_run32Rows.map Grid.ofRows
private theorem box17501_8_gram17_run32_eq : (box17501_8_gram17_run0.bind (run row17501Orientation.signs 3 0xb382b342b281)) = box17501_8_gram17_run32 := by decide +kernel

private theorem box17501_8_gram17_run : box17501_8_gram13_right.bind (run row17501Orientation.signs 35 0xb382b342b281432142b821b8b2a7ba95b5844253a243b9729562ba4284328132b981b28143219180b2878296b9868795a3958593809392839083986392639253425353624321) = box17501_8_gram17_run32 :=
  run_from_eq row17501Orientation.signs 32 3 0xb382b342b281432142b821b8b2a7ba95b5844253a243b9729562ba4284328132b981b28143219180b2878296b9868795a3958593809392839083986392639253425353624321 box17501_8_gram17_run0_eq (box17501_8_gram17_run32_eq)

def box17501_8_gram17 : Tree 12 := .close 35 0xb382b342b281432142b821b8b2a7ba95b5844253a243b9729562ba4284328132b981b28143219180b2878296b9868795a3958593809392839083986392639253425353624321
private theorem box17501_8_gram17_checked : box17501_8_gram17.checkToFrom row17501Orientation.signs (fun _ => false) box17501_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box17501_8_gram17_run (by decide +kernel)

def box17501_8_gram13 : Tree 12 := .split 17 0x42534321538642538532432142b1b6814381b2819180538653628132613280322130 3 6 (-149337252581278) box17501_8_gram14 box17501_8_gram17
private theorem box17501_8_gram13_checked : box17501_8_gram13.checkToFrom row17501Orientation.signs (fun _ => false) box17501_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box17501_8_gram13_run box17501_8_gram13_left_eq box17501_8_gram13_right_eq box17501_8_gram14_checked box17501_8_gram17_checked

private def box17501_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_8_gram12_right.bind (run row17501Orientation.signs 19 0x21b882b7b29797a58792b9729562b981b2818261923181936193b983928391636132b3212130))).map Grid.toRows)
private def box17501_8_gram18_run0 : Option (Grid 12) := box17501_8_gram18_run0Rows.map Grid.ofRows
private theorem box17501_8_gram18_run0_eq : (box17501_8_gram12_right.bind (run row17501Orientation.signs 19 0x21b882b7b29797a58792b9729562b981b2818261923181936193b983928391636132b3212130)) = box17501_8_gram18_run0 := by decide +kernel

private theorem box17501_8_gram18_run : box17501_8_gram12_right.bind (run row17501Orientation.signs 19 0x21b882b7b29797a58792b9729562b981b2818261923181936193b983928391636132b3212130) = box17501_8_gram18_run0 :=
  box17501_8_gram18_run0_eq

def box17501_8_gram18 : Tree 12 := .close 19 0x21b882b7b29797a58792b9729562b981b2818261923181936193b983928391636132b3212130
private theorem box17501_8_gram18_checked : box17501_8_gram18.checkToFrom row17501Orientation.signs (fun _ => false) box17501_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box17501_8_gram18_run (by decide +kernel)

def box17501_8_gram12 : Tree 12 := .split 4 0x6193918085969863 2 3 (36192071919359) box17501_8_gram13 box17501_8_gram18
private theorem box17501_8_gram12_checked : box17501_8_gram12.checkToFrom row17501Orientation.signs (fun _ => false) box17501_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box17501_8_gram12_run box17501_8_gram12_left_eq box17501_8_gram12_right_eq box17501_8_gram13_checked box17501_8_gram18_checked

private def box17501_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_8_gram11_right.bind (run row17501Orientation.signs 6 0x538661939180859692839863))).map Grid.toRows)
private def box17501_8_gram19_run0 : Option (Grid 12) := box17501_8_gram19_run0Rows.map Grid.ofRows
private theorem box17501_8_gram19_run0_eq : (box17501_8_gram11_right.bind (run row17501Orientation.signs 6 0x538661939180859692839863)) = box17501_8_gram19_run0 := by decide +kernel

private theorem box17501_8_gram19_run : box17501_8_gram11_right.bind (run row17501Orientation.signs 6 0x538661939180859692839863) = box17501_8_gram19_run0 :=
  box17501_8_gram19_run0_eq

private def box17501_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_8_gram19_run0 0 0 2 3 (36192071919359) false).map Grid.toRows)
private def box17501_8_gram19_left : Option (Grid 12) := box17501_8_gram19_leftRows.map Grid.ofRows
private theorem box17501_8_gram19_left_eq : splitChild? row17501Orientation.signs box17501_8_gram19_run0 0 0 2 3 (36192071919359) false = box17501_8_gram19_left := by decide +kernel

private def box17501_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_8_gram19_run0 0 0 2 3 (36192071919359) true).map Grid.toRows)
private def box17501_8_gram19_right : Option (Grid 12) := box17501_8_gram19_rightRows.map Grid.ofRows
private theorem box17501_8_gram19_right_eq : splitChild? row17501Orientation.signs box17501_8_gram19_run0 0 0 2 3 (36192071919359) true = box17501_8_gram19_right := by decide +kernel

private def box17501_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_8_gram19_left.bind (run row17501Orientation.signs 32 0x96839873738287b1739571a474537382a1827182a872743287b143217120a2b7425387b2ba4271327032b2814321829673a5a8939283a2537382813242b14381b2818296a3959263536281322130))).map Grid.toRows)
private def box17501_8_gram20_run0 : Option (Grid 12) := box17501_8_gram20_run0Rows.map Grid.ofRows
private theorem box17501_8_gram20_run0_eq : (box17501_8_gram19_left.bind (run row17501Orientation.signs 32 0x96839873738287b1739571a474537382a1827182a872743287b143217120a2b7425387b2ba4271327032b2814321829673a5a8939283a2537382813242b14381b2818296a3959263536281322130)) = box17501_8_gram20_run0 := by decide +kernel

private def box17501_8_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_8_gram20_run0.bind (run row17501Orientation.signs 7 0x96839873738287b1739571a47453))).map Grid.toRows)
private def box17501_8_gram20_run32 : Option (Grid 12) := box17501_8_gram20_run32Rows.map Grid.ofRows
private theorem box17501_8_gram20_run32_eq : (box17501_8_gram20_run0.bind (run row17501Orientation.signs 7 0x96839873738287b1739571a47453)) = box17501_8_gram20_run32 := by decide +kernel

private theorem box17501_8_gram20_run : box17501_8_gram19_left.bind (run row17501Orientation.signs 39 0x96839873738287b1739571a474537382a1827182a872743287b143217120a2b7425387b2ba4271327032b2814321829673a5a8939283a2537382813242b14381b2818296a3959263536281322130) = box17501_8_gram20_run32 :=
  run_from_eq row17501Orientation.signs 32 7 0x96839873738287b1739571a474537382a1827182a872743287b143217120a2b7425387b2ba4271327032b2814321829673a5a8939283a2537382813242b14381b2818296a3959263536281322130 box17501_8_gram20_run0_eq (box17501_8_gram20_run32_eq)

def box17501_8_gram20 : Tree 12 := .close 39 0x96839873738287b1739571a474537382a1827182a872743287b143217120a2b7425387b2ba4271327032b2814321829673a5a8939283a2537382813242b14381b2818296a3959263536281322130
private theorem box17501_8_gram20_checked : box17501_8_gram20.checkToFrom row17501Orientation.signs (fun _ => false) box17501_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box17501_8_gram20_run (by decide +kernel)

private def box17501_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_8_gram19_right.bind (run row17501Orientation.signs 32 0x21a44253a13243215320a2b7ba95a395b9834253b382b972b5625362b681b28182619231b3215321432150216120b287819361939283916387b291825162613242b1b2812130))).map Grid.toRows)
private def box17501_8_gram21_run0 : Option (Grid 12) := box17501_8_gram21_run0Rows.map Grid.ofRows
private theorem box17501_8_gram21_run0_eq : (box17501_8_gram19_right.bind (run row17501Orientation.signs 32 0x21a44253a13243215320a2b7ba95a395b9834253b382b972b5625362b681b28182619231b3215321432150216120b287819361939283916387b291825162613242b1b2812130)) = box17501_8_gram21_run0 := by decide +kernel

private def box17501_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_8_gram21_run0.bind (run row17501Orientation.signs 3 0x21a44253a132))).map Grid.toRows)
private def box17501_8_gram21_run32 : Option (Grid 12) := box17501_8_gram21_run32Rows.map Grid.ofRows
private theorem box17501_8_gram21_run32_eq : (box17501_8_gram21_run0.bind (run row17501Orientation.signs 3 0x21a44253a132)) = box17501_8_gram21_run32 := by decide +kernel

private theorem box17501_8_gram21_run : box17501_8_gram19_right.bind (run row17501Orientation.signs 35 0x21a44253a13243215320a2b7ba95a395b9834253b382b972b5625362b681b28182619231b3215321432150216120b287819361939283916387b291825162613242b1b2812130) = box17501_8_gram21_run32 :=
  run_from_eq row17501Orientation.signs 32 3 0x21a44253a13243215320a2b7ba95a395b9834253b382b972b5625362b681b28182619231b3215321432150216120b287819361939283916387b291825162613242b1b2812130 box17501_8_gram21_run0_eq (box17501_8_gram21_run32_eq)

def box17501_8_gram21 : Tree 12 := .close 35 0x21a44253a13243215320a2b7ba95a395b9834253b382b972b5625362b681b28182619231b3215321432150216120b287819361939283916387b291825162613242b1b2812130
private theorem box17501_8_gram21_checked : box17501_8_gram21.checkToFrom row17501Orientation.signs (fun _ => false) box17501_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box17501_8_gram21_run (by decide +kernel)

def box17501_8_gram19 : Tree 12 := .split 6 0x538661939180859692839863 2 3 (36192071919359) box17501_8_gram20 box17501_8_gram21
private theorem box17501_8_gram19_checked : box17501_8_gram19.checkToFrom row17501Orientation.signs (fun _ => false) box17501_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box17501_8_gram19_run box17501_8_gram19_left_eq box17501_8_gram19_right_eq box17501_8_gram20_checked box17501_8_gram21_checked

def box17501_8_gram11 : Tree 12 := .split 1 0x8032 3 6 (-137782141837352) box17501_8_gram12 box17501_8_gram19
private theorem box17501_8_gram11_checked : box17501_8_gram11.checkToFrom row17501Orientation.signs (fun _ => false) box17501_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box17501_8_gram11_run box17501_8_gram11_left_eq box17501_8_gram11_right_eq box17501_8_gram12_checked box17501_8_gram19_checked

private def box17501_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_8_gram10_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130))).map Grid.toRows)
private def box17501_8_gram22_run0 : Option (Grid 12) := box17501_8_gram22_run0Rows.map Grid.ofRows
private theorem box17501_8_gram22_run0_eq : (box17501_8_gram10_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130)) = box17501_8_gram22_run0 := by decide +kernel

private theorem box17501_8_gram22_run : box17501_8_gram10_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130) = box17501_8_gram22_run0 :=
  box17501_8_gram22_run0_eq

def box17501_8_gram22 : Tree 12 := .close 6 0x304140212130324143212130
private theorem box17501_8_gram22_checked : box17501_8_gram22.checkToFrom row17501Orientation.signs (fun _ => false) box17501_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box17501_8_gram22_run (by decide +kernel)

def box17501_8_gram10 : Tree 12 := .split 0 0x0 2 3 (50153109440626) box17501_8_gram11 box17501_8_gram22
private theorem box17501_8_gram10_checked : box17501_8_gram10.checkToFrom row17501Orientation.signs (fun _ => false) box17501_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box17501_8_gram10_run box17501_8_gram10_left_eq box17501_8_gram10_right_eq box17501_8_gram11_checked box17501_8_gram22_checked

def box17501_8_gram2 : Tree 12 := .split 0 0x0 3 6 (-160892363325204) box17501_8_gram3 box17501_8_gram10
private theorem box17501_8_gram2_checked : box17501_8_gram2.checkToFrom row17501Orientation.signs (fun _ => false) box17501_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box17501_8_gram2_run box17501_8_gram2_left_eq box17501_8_gram2_right_eq box17501_8_gram3_checked box17501_8_gram10_checked

private def box17501_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_8_gram1_right.bind (run row17501Orientation.signs 4 0x3241432121304320))).map Grid.toRows)
private def box17501_8_gram23_run0 : Option (Grid 12) := box17501_8_gram23_run0Rows.map Grid.ofRows
private theorem box17501_8_gram23_run0_eq : (box17501_8_gram1_right.bind (run row17501Orientation.signs 4 0x3241432121304320)) = box17501_8_gram23_run0 := by decide +kernel

private theorem box17501_8_gram23_run : box17501_8_gram1_right.bind (run row17501Orientation.signs 4 0x3241432121304320) = box17501_8_gram23_run0 :=
  box17501_8_gram23_run0_eq

def box17501_8_gram23 : Tree 12 := .close 4 0x3241432121304320
private theorem box17501_8_gram23_checked : box17501_8_gram23.checkToFrom row17501Orientation.signs (fun _ => false) box17501_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box17501_8_gram23_run (by decide +kernel)

def box17501_8_gram1 : Tree 12 := .split 1 0x3260 2 3 (78075184483161) box17501_8_gram2 box17501_8_gram23
private theorem box17501_8_gram1_checked : box17501_8_gram1.checkToFrom row17501Orientation.signs (fun _ => false) box17501_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box17501_8_gram1_run box17501_8_gram1_left_eq box17501_8_gram1_right_eq box17501_8_gram2_checked box17501_8_gram23_checked

private def box17501_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_8_gram0_right.bind (run row17501Orientation.signs 3 0x539680969863))).map Grid.toRows)
private def box17501_8_gram24_run0 : Option (Grid 12) := box17501_8_gram24_run0Rows.map Grid.ofRows
private theorem box17501_8_gram24_run0_eq : (box17501_8_gram0_right.bind (run row17501Orientation.signs 3 0x539680969863)) = box17501_8_gram24_run0 := by decide +kernel

private theorem box17501_8_gram24_run : box17501_8_gram0_right.bind (run row17501Orientation.signs 3 0x539680969863) = box17501_8_gram24_run0 :=
  box17501_8_gram24_run0_eq

private def box17501_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_8_gram24_run0 0 0 2 3 (81095965986927) false).map Grid.toRows)
private def box17501_8_gram24_left : Option (Grid 12) := box17501_8_gram24_leftRows.map Grid.ofRows
private theorem box17501_8_gram24_left_eq : splitChild? row17501Orientation.signs box17501_8_gram24_run0 0 0 2 3 (81095965986927) false = box17501_8_gram24_left := by decide +kernel

private def box17501_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_8_gram24_run0 0 0 2 3 (81095965986927) true).map Grid.toRows)
private def box17501_8_gram24_right : Option (Grid 12) := box17501_8_gram24_rightRows.map Grid.ofRows
private theorem box17501_8_gram24_right_eq : splitChild? row17501Orientation.signs box17501_8_gram24_run0 0 0 2 3 (81095965986927) true = box17501_8_gram24_right := by decide +kernel

private def box17501_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_8_gram24_left.bind (run row17501Orientation.signs 2 0x61202130))).map Grid.toRows)
private def box17501_8_gram25_run0 : Option (Grid 12) := box17501_8_gram25_run0Rows.map Grid.ofRows
private theorem box17501_8_gram25_run0_eq : (box17501_8_gram24_left.bind (run row17501Orientation.signs 2 0x61202130)) = box17501_8_gram25_run0 := by decide +kernel

private theorem box17501_8_gram25_run : box17501_8_gram24_left.bind (run row17501Orientation.signs 2 0x61202130) = box17501_8_gram25_run0 :=
  box17501_8_gram25_run0_eq

private def box17501_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_8_gram25_run0 0 0 3 6 (-68451477373796) false).map Grid.toRows)
private def box17501_8_gram25_left : Option (Grid 12) := box17501_8_gram25_leftRows.map Grid.ofRows
private theorem box17501_8_gram25_left_eq : splitChild? row17501Orientation.signs box17501_8_gram25_run0 0 0 3 6 (-68451477373796) false = box17501_8_gram25_left := by decide +kernel

private def box17501_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_8_gram25_run0 0 0 3 6 (-68451477373796) true).map Grid.toRows)
private def box17501_8_gram25_right : Option (Grid 12) := box17501_8_gram25_rightRows.map Grid.ofRows
private theorem box17501_8_gram25_right_eq : splitChild? row17501Orientation.signs box17501_8_gram25_run0 0 0 3 6 (-68451477373796) true = box17501_8_gram25_right := by decide +kernel

private theorem box17501_8_gram26_run : box17501_8_gram25_left.bind (run row17501Orientation.signs 0 0x0) = box17501_8_gram25_left :=
  run_from_zero row17501Orientation.signs 0 box17501_8_gram25_left

private def box17501_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_8_gram25_left 0 0 2 3 (51663500192509) false).map Grid.toRows)
private def box17501_8_gram26_left : Option (Grid 12) := box17501_8_gram26_leftRows.map Grid.ofRows
private theorem box17501_8_gram26_left_eq : splitChild? row17501Orientation.signs box17501_8_gram25_left 0 0 2 3 (51663500192509) false = box17501_8_gram26_left := by decide +kernel

private def box17501_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_8_gram25_left 0 0 2 3 (51663500192509) true).map Grid.toRows)
private def box17501_8_gram26_right : Option (Grid 12) := box17501_8_gram26_rightRows.map Grid.ofRows
private theorem box17501_8_gram26_right_eq : splitChild? row17501Orientation.signs box17501_8_gram25_left 0 0 2 3 (51663500192509) true = box17501_8_gram26_right := by decide +kernel

private def box17501_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_8_gram26_left.bind (run row17501Orientation.signs 2 0x21305320))).map Grid.toRows)
private def box17501_8_gram27_run0 : Option (Grid 12) := box17501_8_gram27_run0Rows.map Grid.ofRows
private theorem box17501_8_gram27_run0_eq : (box17501_8_gram26_left.bind (run row17501Orientation.signs 2 0x21305320)) = box17501_8_gram27_run0 := by decide +kernel

private theorem box17501_8_gram27_run : box17501_8_gram26_left.bind (run row17501Orientation.signs 2 0x21305320) = box17501_8_gram27_run0 :=
  box17501_8_gram27_run0_eq

private def box17501_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_8_gram27_run0 0 0 3 6 (-91561698861648) false).map Grid.toRows)
private def box17501_8_gram27_left : Option (Grid 12) := box17501_8_gram27_leftRows.map Grid.ofRows
private theorem box17501_8_gram27_left_eq : splitChild? row17501Orientation.signs box17501_8_gram27_run0 0 0 3 6 (-91561698861648) false = box17501_8_gram27_left := by decide +kernel

private def box17501_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_8_gram27_run0 0 0 3 6 (-91561698861648) true).map Grid.toRows)
private def box17501_8_gram27_right : Option (Grid 12) := box17501_8_gram27_rightRows.map Grid.ofRows
private theorem box17501_8_gram27_right_eq : splitChild? row17501Orientation.signs box17501_8_gram27_run0 0 0 3 6 (-91561698861648) true = box17501_8_gram27_right := by decide +kernel

private def box17501_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_8_gram27_left.bind (run row17501Orientation.signs 32 0x603161306154608380636452605250426432406142656154645264325031432142535162432121606130619360838063803242b14381b281829680969283908384b28132b281918082968096928390838032503282968096928398635362))).map Grid.toRows)
private def box17501_8_gram28_run0 : Option (Grid 12) := box17501_8_gram28_run0Rows.map Grid.ofRows
private theorem box17501_8_gram28_run0_eq : (box17501_8_gram27_left.bind (run row17501Orientation.signs 32 0x603161306154608380636452605250426432406142656154645264325031432142535162432121606130619360838063803242b14381b281829680969283908384b28132b281918082968096928390838032503282968096928398635362)) = box17501_8_gram28_run0 := by decide +kernel

private def box17501_8_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_8_gram28_run0.bind (run row17501Orientation.signs 15 0x603161306154608380636452605250426432406142656154645264325031))).map Grid.toRows)
private def box17501_8_gram28_run32 : Option (Grid 12) := box17501_8_gram28_run32Rows.map Grid.ofRows
private theorem box17501_8_gram28_run32_eq : (box17501_8_gram28_run0.bind (run row17501Orientation.signs 15 0x603161306154608380636452605250426432406142656154645264325031)) = box17501_8_gram28_run32 := by decide +kernel

private theorem box17501_8_gram28_run : box17501_8_gram27_left.bind (run row17501Orientation.signs 47 0x603161306154608380636452605250426432406142656154645264325031432142535162432121606130619360838063803242b14381b281829680969283908384b28132b281918082968096928390838032503282968096928398635362) = box17501_8_gram28_run32 :=
  run_from_eq row17501Orientation.signs 32 15 0x603161306154608380636452605250426432406142656154645264325031432142535162432121606130619360838063803242b14381b281829680969283908384b28132b281918082968096928390838032503282968096928398635362 box17501_8_gram28_run0_eq (box17501_8_gram28_run32_eq)

def box17501_8_gram28 : Tree 12 := .close 47 0x603161306154608380636452605250426432406142656154645264325031432142535162432121606130619360838063803242b14381b281829680969283908384b28132b281918082968096928390838032503282968096928398635362
private theorem box17501_8_gram28_checked : box17501_8_gram28.checkToFrom row17501Orientation.signs (fun _ => false) box17501_8_gram27_left = true :=
  Tree.checkToFrom_close_eq box17501_8_gram28_run (by decide +kernel)

private def box17501_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_8_gram27_right.bind (run row17501Orientation.signs 9 0x105351625062503260212160613061835362))).map Grid.toRows)
private def box17501_8_gram29_run0 : Option (Grid 12) := box17501_8_gram29_run0Rows.map Grid.ofRows
private theorem box17501_8_gram29_run0_eq : (box17501_8_gram27_right.bind (run row17501Orientation.signs 9 0x105351625062503260212160613061835362)) = box17501_8_gram29_run0 := by decide +kernel

private theorem box17501_8_gram29_run : box17501_8_gram27_right.bind (run row17501Orientation.signs 9 0x105351625062503260212160613061835362) = box17501_8_gram29_run0 :=
  box17501_8_gram29_run0_eq

def box17501_8_gram29 : Tree 12 := .close 9 0x105351625062503260212160613061835362
private theorem box17501_8_gram29_checked : box17501_8_gram29.checkToFrom row17501Orientation.signs (fun _ => false) box17501_8_gram27_right = true :=
  Tree.checkToFrom_close_eq box17501_8_gram29_run (by decide +kernel)

def box17501_8_gram27 : Tree 12 := .split 2 0x21305320 3 6 (-91561698861648) box17501_8_gram28 box17501_8_gram29
private theorem box17501_8_gram27_checked : box17501_8_gram27.checkToFrom row17501Orientation.signs (fun _ => false) box17501_8_gram26_left = true :=
  Tree.checkToFrom_split_eq box17501_8_gram27_run box17501_8_gram27_left_eq box17501_8_gram27_right_eq box17501_8_gram28_checked box17501_8_gram29_checked

private def box17501_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_8_gram26_right.bind (run row17501Orientation.signs 3 0x324143212130))).map Grid.toRows)
private def box17501_8_gram30_run0 : Option (Grid 12) := box17501_8_gram30_run0Rows.map Grid.ofRows
private theorem box17501_8_gram30_run0_eq : (box17501_8_gram26_right.bind (run row17501Orientation.signs 3 0x324143212130)) = box17501_8_gram30_run0 := by decide +kernel

private theorem box17501_8_gram30_run : box17501_8_gram26_right.bind (run row17501Orientation.signs 3 0x324143212130) = box17501_8_gram30_run0 :=
  box17501_8_gram30_run0_eq

def box17501_8_gram30 : Tree 12 := .close 3 0x324143212130
private theorem box17501_8_gram30_checked : box17501_8_gram30.checkToFrom row17501Orientation.signs (fun _ => false) box17501_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box17501_8_gram30_run (by decide +kernel)

def box17501_8_gram26 : Tree 12 := .split 0 0x0 2 3 (51663500192509) box17501_8_gram27 box17501_8_gram30
private theorem box17501_8_gram26_checked : box17501_8_gram26.checkToFrom row17501Orientation.signs (fun _ => false) box17501_8_gram25_left = true :=
  Tree.checkToFrom_split_eq box17501_8_gram26_run box17501_8_gram26_left_eq box17501_8_gram26_right_eq box17501_8_gram27_checked box17501_8_gram30_checked

private def box17501_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_8_gram25_right.bind (run row17501Orientation.signs 3 0x603161306183))).map Grid.toRows)
private def box17501_8_gram31_run0 : Option (Grid 12) := box17501_8_gram31_run0Rows.map Grid.ofRows
private theorem box17501_8_gram31_run0_eq : (box17501_8_gram25_right.bind (run row17501Orientation.signs 3 0x603161306183)) = box17501_8_gram31_run0 := by decide +kernel

private theorem box17501_8_gram31_run : box17501_8_gram25_right.bind (run row17501Orientation.signs 3 0x603161306183) = box17501_8_gram31_run0 :=
  box17501_8_gram31_run0_eq

def box17501_8_gram31 : Tree 12 := .close 3 0x603161306183
private theorem box17501_8_gram31_checked : box17501_8_gram31.checkToFrom row17501Orientation.signs (fun _ => false) box17501_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box17501_8_gram31_run (by decide +kernel)

def box17501_8_gram25 : Tree 12 := .split 2 0x61202130 3 6 (-68451477373796) box17501_8_gram26 box17501_8_gram31
private theorem box17501_8_gram25_checked : box17501_8_gram25.checkToFrom row17501Orientation.signs (fun _ => false) box17501_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box17501_8_gram25_run box17501_8_gram25_left_eq box17501_8_gram25_right_eq box17501_8_gram26_checked box17501_8_gram31_checked

private def box17501_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_8_gram24_right.bind (run row17501Orientation.signs 1 0x8230))).map Grid.toRows)
private def box17501_8_gram32_run0 : Option (Grid 12) := box17501_8_gram32_run0Rows.map Grid.ofRows
private theorem box17501_8_gram32_run0_eq : (box17501_8_gram24_right.bind (run row17501Orientation.signs 1 0x8230)) = box17501_8_gram32_run0 := by decide +kernel

private theorem box17501_8_gram32_run : box17501_8_gram24_right.bind (run row17501Orientation.signs 1 0x8230) = box17501_8_gram32_run0 :=
  box17501_8_gram32_run0_eq

def box17501_8_gram32 : Tree 12 := .close 1 0x8230
private theorem box17501_8_gram32_checked : box17501_8_gram32.checkToFrom row17501Orientation.signs (fun _ => false) box17501_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box17501_8_gram32_run (by decide +kernel)

def box17501_8_gram24 : Tree 12 := .split 3 0x539680969863 2 3 (81095965986927) box17501_8_gram25 box17501_8_gram32
private theorem box17501_8_gram24_checked : box17501_8_gram24.checkToFrom row17501Orientation.signs (fun _ => false) box17501_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box17501_8_gram24_run box17501_8_gram24_left_eq box17501_8_gram24_right_eq box17501_8_gram25_checked box17501_8_gram32_checked

def box17501_8_gram0 : Tree 12 := .split 6 0xb28797a5426584b273824031 3 6 (-114671920349500) box17501_8_gram1 box17501_8_gram24
private theorem box17501_8_gram0_checked : box17501_8_gram0.checkToFrom row17501Orientation.signs (fun _ => false) box17501_8_start = true :=
  Tree.checkToFrom_split_eq box17501_8_gram0_run box17501_8_gram0_left_eq box17501_8_gram0_right_eq box17501_8_gram1_checked box17501_8_gram24_checked

def box17501_8 : CoherenceTree 12 := .box box17501_8_gram0

theorem box17501_8_checked : box17501_8.withAngles row17501Pattern row17501Orientation.signs row17501Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17501Pattern) (s := row17501Orientation.signs) (cuts := row17501Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box17501_8_gram0)
    box17501_8_start_eq box17501_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
