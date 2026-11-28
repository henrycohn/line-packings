module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27660 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27660_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27660Pattern row27660Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27660_15_start : Option (Grid 12) := box27660_15_startRows.map Grid.ofRows
private theorem box27660_15_start_eq : (some (angleStart row27660Pattern row27660Cuts (209329421742506, 209698857649439))) = box27660_15_start := by decide +kernel

private def box27660_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_start.bind (run row27660Orientation.signs 7 0x5021b3989184b5a2a15243818531))).map Grid.toRows)
private def box27660_15_gram0_run0 : Option (Grid 12) := box27660_15_gram0_run0Rows.map Grid.ofRows
private theorem box27660_15_gram0_run0_eq : (box27660_15_start.bind (run row27660Orientation.signs 7 0x5021b3989184b5a2a15243818531)) = box27660_15_gram0_run0 := by decide +kernel

private theorem box27660_15_gram0_run : box27660_15_start.bind (run row27660Orientation.signs 7 0x5021b3989184b5a2a15243818531) = box27660_15_gram0_run0 :=
  box27660_15_gram0_run0_eq

private def box27660_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram0_run0 0 0 1 7 (-119787614801521) false).map Grid.toRows)
private def box27660_15_gram0_left : Option (Grid 12) := box27660_15_gram0_leftRows.map Grid.ofRows
private theorem box27660_15_gram0_left_eq : splitChild? row27660Orientation.signs box27660_15_gram0_run0 0 0 1 7 (-119787614801521) false = box27660_15_gram0_left := by decide +kernel

private def box27660_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram0_run0 0 0 1 7 (-119787614801521) true).map Grid.toRows)
private def box27660_15_gram0_right : Option (Grid 12) := box27660_15_gram0_rightRows.map Grid.ofRows
private theorem box27660_15_gram0_right_eq : splitChild? row27660Orientation.signs box27660_15_gram0_run0 0 0 1 7 (-119787614801521) true = box27660_15_gram0_right := by decide +kernel

private def box27660_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram0_left.bind (run row27660Orientation.signs 2 0xa1759174))).map Grid.toRows)
private def box27660_15_gram1_run0 : Option (Grid 12) := box27660_15_gram1_run0Rows.map Grid.ofRows
private theorem box27660_15_gram1_run0_eq : (box27660_15_gram0_left.bind (run row27660Orientation.signs 2 0xa1759174)) = box27660_15_gram1_run0 := by decide +kernel

private theorem box27660_15_gram1_run : box27660_15_gram0_left.bind (run row27660Orientation.signs 2 0xa1759174) = box27660_15_gram1_run0 :=
  box27660_15_gram1_run0_eq

private def box27660_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram1_run0 0 0 3 4 (133844419259796) false).map Grid.toRows)
private def box27660_15_gram1_left : Option (Grid 12) := box27660_15_gram1_leftRows.map Grid.ofRows
private theorem box27660_15_gram1_left_eq : splitChild? row27660Orientation.signs box27660_15_gram1_run0 0 0 3 4 (133844419259796) false = box27660_15_gram1_left := by decide +kernel

private def box27660_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram1_run0 0 0 3 4 (133844419259796) true).map Grid.toRows)
private def box27660_15_gram1_right : Option (Grid 12) := box27660_15_gram1_rightRows.map Grid.ofRows
private theorem box27660_15_gram1_right_eq : splitChild? row27660Orientation.signs box27660_15_gram1_run0 0 0 3 4 (133844419259796) true = box27660_15_gram1_right := by decide +kernel

private def box27660_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram1_left.bind (run row27660Orientation.signs 19 0x4081502184902180408182718741849071948193914380434381408182902150819391438043))).map Grid.toRows)
private def box27660_15_gram2_run0 : Option (Grid 12) := box27660_15_gram2_run0Rows.map Grid.ofRows
private theorem box27660_15_gram2_run0_eq : (box27660_15_gram1_left.bind (run row27660Orientation.signs 19 0x4081502184902180408182718741849071948193914380434381408182902150819391438043)) = box27660_15_gram2_run0 := by decide +kernel

private theorem box27660_15_gram2_run : box27660_15_gram1_left.bind (run row27660Orientation.signs 19 0x4081502184902180408182718741849071948193914380434381408182902150819391438043) = box27660_15_gram2_run0 :=
  box27660_15_gram2_run0_eq

private def box27660_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram2_run0 0 0 1 7 (-158990301561217) false).map Grid.toRows)
private def box27660_15_gram2_left : Option (Grid 12) := box27660_15_gram2_leftRows.map Grid.ofRows
private theorem box27660_15_gram2_left_eq : splitChild? row27660Orientation.signs box27660_15_gram2_run0 0 0 1 7 (-158990301561217) false = box27660_15_gram2_left := by decide +kernel

private def box27660_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram2_run0 0 0 1 7 (-158990301561217) true).map Grid.toRows)
private def box27660_15_gram2_right : Option (Grid 12) := box27660_15_gram2_rightRows.map Grid.ofRows
private theorem box27660_15_gram2_right_eq : splitChild? row27660Orientation.signs box27660_15_gram2_run0 0 0 1 7 (-158990301561217) true = box27660_15_gram2_right := by decide +kernel

private def box27660_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram2_left.bind (run row27660Orientation.signs 10 0x9074405354719741704197212180543082303210))).map Grid.toRows)
private def box27660_15_gram3_run0 : Option (Grid 12) := box27660_15_gram3_run0Rows.map Grid.ofRows
private theorem box27660_15_gram3_run0_eq : (box27660_15_gram2_left.bind (run row27660Orientation.signs 10 0x9074405354719741704197212180543082303210)) = box27660_15_gram3_run0 := by decide +kernel

private theorem box27660_15_gram3_run : box27660_15_gram2_left.bind (run row27660Orientation.signs 10 0x9074405354719741704197212180543082303210) = box27660_15_gram3_run0 :=
  box27660_15_gram3_run0_eq

def box27660_15_gram3 : Tree 12 := .close 10 0x9074405354719741704197212180543082303210
private theorem box27660_15_gram3_checked : box27660_15_gram3.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box27660_15_gram3_run (by decide +kernel)

private def box27660_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram2_right.bind (run row27660Orientation.signs 14 0x50212180823032108043b0712180435082303210b175504354718271))).map Grid.toRows)
private def box27660_15_gram4_run0 : Option (Grid 12) := box27660_15_gram4_run0Rows.map Grid.ofRows
private theorem box27660_15_gram4_run0_eq : (box27660_15_gram2_right.bind (run row27660Orientation.signs 14 0x50212180823032108043b0712180435082303210b175504354718271)) = box27660_15_gram4_run0 := by decide +kernel

private theorem box27660_15_gram4_run : box27660_15_gram2_right.bind (run row27660Orientation.signs 14 0x50212180823032108043b0712180435082303210b175504354718271) = box27660_15_gram4_run0 :=
  box27660_15_gram4_run0_eq

private def box27660_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram4_run0 0 0 3 4 (109995869449730) false).map Grid.toRows)
private def box27660_15_gram4_left : Option (Grid 12) := box27660_15_gram4_leftRows.map Grid.ofRows
private theorem box27660_15_gram4_left_eq : splitChild? row27660Orientation.signs box27660_15_gram4_run0 0 0 3 4 (109995869449730) false = box27660_15_gram4_left := by decide +kernel

private def box27660_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram4_run0 0 0 3 4 (109995869449730) true).map Grid.toRows)
private def box27660_15_gram4_right : Option (Grid 12) := box27660_15_gram4_rightRows.map Grid.ofRows
private theorem box27660_15_gram4_right_eq : splitChild? row27660Orientation.signs box27660_15_gram4_run0 0 0 3 4 (109995869449730) true = box27660_15_gram4_right := by decide +kernel

private def box27660_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram4_left.bind (run row27660Orientation.signs 2 0x75415430))).map Grid.toRows)
private def box27660_15_gram5_run0 : Option (Grid 12) := box27660_15_gram5_run0Rows.map Grid.ofRows
private theorem box27660_15_gram5_run0_eq : (box27660_15_gram4_left.bind (run row27660Orientation.signs 2 0x75415430)) = box27660_15_gram5_run0 := by decide +kernel

private theorem box27660_15_gram5_run : box27660_15_gram4_left.bind (run row27660Orientation.signs 2 0x75415430) = box27660_15_gram5_run0 :=
  box27660_15_gram5_run0_eq

def box27660_15_gram5 : Tree 12 := .close 2 0x75415430
private theorem box27660_15_gram5_checked : box27660_15_gram5.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box27660_15_gram5_run (by decide +kernel)

private def box27660_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram4_right.bind (run row27660Orientation.signs 11 0x80b7b084b0548493b073b54387417341534170415430))).map Grid.toRows)
private def box27660_15_gram6_run0 : Option (Grid 12) := box27660_15_gram6_run0Rows.map Grid.ofRows
private theorem box27660_15_gram6_run0_eq : (box27660_15_gram4_right.bind (run row27660Orientation.signs 11 0x80b7b084b0548493b073b54387417341534170415430)) = box27660_15_gram6_run0 := by decide +kernel

private theorem box27660_15_gram6_run : box27660_15_gram4_right.bind (run row27660Orientation.signs 11 0x80b7b084b0548493b073b54387417341534170415430) = box27660_15_gram6_run0 :=
  box27660_15_gram6_run0_eq

def box27660_15_gram6 : Tree 12 := .close 11 0x80b7b084b0548493b073b54387417341534170415430
private theorem box27660_15_gram6_checked : box27660_15_gram6.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box27660_15_gram6_run (by decide +kernel)

def box27660_15_gram4 : Tree 12 := .split 14 0x50212180823032108043b0712180435082303210b175504354718271 3 4 (109995869449730) box27660_15_gram5 box27660_15_gram6
private theorem box27660_15_gram4_checked : box27660_15_gram4.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box27660_15_gram4_run box27660_15_gram4_left_eq box27660_15_gram4_right_eq box27660_15_gram5_checked box27660_15_gram6_checked

def box27660_15_gram2 : Tree 12 := .split 19 0x4081502184902180408182718741849071948193914380434381408182902150819391438043 1 7 (-158990301561217) box27660_15_gram3 box27660_15_gram4
private theorem box27660_15_gram2_checked : box27660_15_gram2.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box27660_15_gram2_run box27660_15_gram2_left_eq box27660_15_gram2_right_eq box27660_15_gram3_checked box27660_15_gram4_checked

private def box27660_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram1_right.bind (run row27660Orientation.signs 1 0x7041))).map Grid.toRows)
private def box27660_15_gram7_run0 : Option (Grid 12) := box27660_15_gram7_run0Rows.map Grid.ofRows
private theorem box27660_15_gram7_run0_eq : (box27660_15_gram1_right.bind (run row27660Orientation.signs 1 0x7041)) = box27660_15_gram7_run0 := by decide +kernel

private theorem box27660_15_gram7_run : box27660_15_gram1_right.bind (run row27660Orientation.signs 1 0x7041) = box27660_15_gram7_run0 :=
  box27660_15_gram7_run0_eq

private def box27660_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram7_run0 0 0 1 7 (-164743236225480) false).map Grid.toRows)
private def box27660_15_gram7_left : Option (Grid 12) := box27660_15_gram7_leftRows.map Grid.ofRows
private theorem box27660_15_gram7_left_eq : splitChild? row27660Orientation.signs box27660_15_gram7_run0 0 0 1 7 (-164743236225480) false = box27660_15_gram7_left := by decide +kernel

private def box27660_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram7_run0 0 0 1 7 (-164743236225480) true).map Grid.toRows)
private def box27660_15_gram7_right : Option (Grid 12) := box27660_15_gram7_rightRows.map Grid.ofRows
private theorem box27660_15_gram7_right_eq : splitChild? row27660Orientation.signs box27660_15_gram7_run0 0 0 1 7 (-164743236225480) true = box27660_15_gram7_right := by decide +kernel

private def box27660_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram7_left.bind (run row27660Orientation.signs 32 0x40b880b7b075879380939073b07150714071b5417341b0415041732170212170974054103210b1a5a17521757194b184b172a172547150717041a72197212170))).map Grid.toRows)
private def box27660_15_gram8_run0 : Option (Grid 12) := box27660_15_gram8_run0Rows.map Grid.ofRows
private theorem box27660_15_gram8_run0_eq : (box27660_15_gram7_left.bind (run row27660Orientation.signs 32 0x40b880b7b075879380939073b07150714071b5417341b0415041732170212170974054103210b1a5a17521757194b184b172a172547150717041a72197212170)) = box27660_15_gram8_run0 := by decide +kernel

private theorem box27660_15_gram8_run : box27660_15_gram7_left.bind (run row27660Orientation.signs 32 0x40b880b7b075879380939073b07150714071b5417341b0415041732170212170974054103210b1a5a17521757194b184b172a172547150717041a72197212170) = box27660_15_gram8_run0 :=
  box27660_15_gram8_run0_eq

def box27660_15_gram8 : Tree 12 := .close 32 0x40b880b7b075879380939073b07150714071b5417341b0415041732170212170974054103210b1a5a17521757194b184b172a172547150717041a72197212170
private theorem box27660_15_gram8_checked : box27660_15_gram8.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box27660_15_gram8_run (by decide +kernel)

private def box27660_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram7_right.bind (run row27660Orientation.signs 3 0x9541b1755471))).map Grid.toRows)
private def box27660_15_gram9_run0 : Option (Grid 12) := box27660_15_gram9_run0Rows.map Grid.ofRows
private theorem box27660_15_gram9_run0_eq : (box27660_15_gram7_right.bind (run row27660Orientation.signs 3 0x9541b1755471)) = box27660_15_gram9_run0 := by decide +kernel

private theorem box27660_15_gram9_run : box27660_15_gram7_right.bind (run row27660Orientation.signs 3 0x9541b1755471) = box27660_15_gram9_run0 :=
  box27660_15_gram9_run0_eq

private def box27660_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram9_run0 0 0 3 4 (171771638454617) false).map Grid.toRows)
private def box27660_15_gram9_left : Option (Grid 12) := box27660_15_gram9_leftRows.map Grid.ofRows
private theorem box27660_15_gram9_left_eq : splitChild? row27660Orientation.signs box27660_15_gram9_run0 0 0 3 4 (171771638454617) false = box27660_15_gram9_left := by decide +kernel

private def box27660_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram9_run0 0 0 3 4 (171771638454617) true).map Grid.toRows)
private def box27660_15_gram9_right : Option (Grid 12) := box27660_15_gram9_rightRows.map Grid.ofRows
private theorem box27660_15_gram9_right_eq : splitChild? row27660Orientation.signs box27660_15_gram9_run0 0 0 3 4 (171771638454617) true = box27660_15_gram9_right := by decide +kernel

private def box27660_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram9_left.bind (run row27660Orientation.signs 9 0x81939140b398b98484939143804370414031))).map Grid.toRows)
private def box27660_15_gram10_run0 : Option (Grid 12) := box27660_15_gram10_run0Rows.map Grid.ofRows
private theorem box27660_15_gram10_run0_eq : (box27660_15_gram9_left.bind (run row27660Orientation.signs 9 0x81939140b398b98484939143804370414031)) = box27660_15_gram10_run0 := by decide +kernel

private theorem box27660_15_gram10_run : box27660_15_gram9_left.bind (run row27660Orientation.signs 9 0x81939140b398b98484939143804370414031) = box27660_15_gram10_run0 :=
  box27660_15_gram10_run0_eq

private def box27660_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram10_run0 0 0 1 7 (-142265425513501) false).map Grid.toRows)
private def box27660_15_gram10_left : Option (Grid 12) := box27660_15_gram10_leftRows.map Grid.ofRows
private theorem box27660_15_gram10_left_eq : splitChild? row27660Orientation.signs box27660_15_gram10_run0 0 0 1 7 (-142265425513501) false = box27660_15_gram10_left := by decide +kernel

private def box27660_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram10_run0 0 0 1 7 (-142265425513501) true).map Grid.toRows)
private def box27660_15_gram10_right : Option (Grid 12) := box27660_15_gram10_rightRows.map Grid.ofRows
private theorem box27660_15_gram10_right_eq : splitChild? row27660Orientation.signs box27660_15_gram10_run0 0 0 1 7 (-142265425513501) true = box27660_15_gram10_right := by decide +kernel

private def box27660_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram10_left.bind (run row27660Orientation.signs 10 0x70b8b084b054b073547187417341704150212170))).map Grid.toRows)
private def box27660_15_gram11_run0 : Option (Grid 12) := box27660_15_gram11_run0Rows.map Grid.ofRows
private theorem box27660_15_gram11_run0_eq : (box27660_15_gram10_left.bind (run row27660Orientation.signs 10 0x70b8b084b054b073547187417341704150212170)) = box27660_15_gram11_run0 := by decide +kernel

private theorem box27660_15_gram11_run : box27660_15_gram10_left.bind (run row27660Orientation.signs 10 0x70b8b084b054b073547187417341704150212170) = box27660_15_gram11_run0 :=
  box27660_15_gram11_run0_eq

def box27660_15_gram11 : Tree 12 := .close 10 0x70b8b084b054b073547187417341704150212170
private theorem box27660_15_gram11_checked : box27660_15_gram11.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box27660_15_gram11_run (by decide +kernel)

private def box27660_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram10_right.bind (run row27660Orientation.signs 28 0x7154549395839573954373b885b7b375b540b054b07350212150b398b98350212150b398b983b3548541534150415471b071874173417041))).map Grid.toRows)
private def box27660_15_gram12_run0 : Option (Grid 12) := box27660_15_gram12_run0Rows.map Grid.ofRows
private theorem box27660_15_gram12_run0_eq : (box27660_15_gram10_right.bind (run row27660Orientation.signs 28 0x7154549395839573954373b885b7b375b540b054b07350212150b398b98350212150b398b983b3548541534150415471b071874173417041)) = box27660_15_gram12_run0 := by decide +kernel

private theorem box27660_15_gram12_run : box27660_15_gram10_right.bind (run row27660Orientation.signs 28 0x7154549395839573954373b885b7b375b540b054b07350212150b398b98350212150b398b983b3548541534150415471b071874173417041) = box27660_15_gram12_run0 :=
  box27660_15_gram12_run0_eq

def box27660_15_gram12 : Tree 12 := .close 28 0x7154549395839573954373b885b7b375b540b054b07350212150b398b98350212150b398b983b3548541534150415471b071874173417041
private theorem box27660_15_gram12_checked : box27660_15_gram12.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box27660_15_gram12_run (by decide +kernel)

def box27660_15_gram10 : Tree 12 := .split 9 0x81939140b398b98484939143804370414031 1 7 (-142265425513501) box27660_15_gram11 box27660_15_gram12
private theorem box27660_15_gram10_checked : box27660_15_gram10.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box27660_15_gram10_run box27660_15_gram10_left_eq box27660_15_gram10_right_eq box27660_15_gram11_checked box27660_15_gram12_checked

private def box27660_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram9_right.bind (run row27660Orientation.signs 4 0x9184849370414031))).map Grid.toRows)
private def box27660_15_gram13_run0 : Option (Grid 12) := box27660_15_gram13_run0Rows.map Grid.ofRows
private theorem box27660_15_gram13_run0_eq : (box27660_15_gram9_right.bind (run row27660Orientation.signs 4 0x9184849370414031)) = box27660_15_gram13_run0 := by decide +kernel

private theorem box27660_15_gram13_run : box27660_15_gram9_right.bind (run row27660Orientation.signs 4 0x9184849370414031) = box27660_15_gram13_run0 :=
  box27660_15_gram13_run0_eq

private def box27660_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram13_run0 0 0 1 7 (-142265425513501) false).map Grid.toRows)
private def box27660_15_gram13_left : Option (Grid 12) := box27660_15_gram13_leftRows.map Grid.ofRows
private theorem box27660_15_gram13_left_eq : splitChild? row27660Orientation.signs box27660_15_gram13_run0 0 0 1 7 (-142265425513501) false = box27660_15_gram13_left := by decide +kernel

private def box27660_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram13_run0 0 0 1 7 (-142265425513501) true).map Grid.toRows)
private def box27660_15_gram13_right : Option (Grid 12) := box27660_15_gram13_rightRows.map Grid.ofRows
private theorem box27660_15_gram13_right_eq : splitChild? row27660Orientation.signs box27660_15_gram13_run0 0 0 1 7 (-142265425513501) true = box27660_15_gram13_right := by decide +kernel

private def box27660_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram13_left.bind (run row27660Orientation.signs 31 0x539885b78795859395839573b5a2b27173b885b7b375b175b5a2b2719540b175b5a2b271854153415041b17521758793b5a25471b2718741734150212170))).map Grid.toRows)
private def box27660_15_gram14_run0 : Option (Grid 12) := box27660_15_gram14_run0Rows.map Grid.ofRows
private theorem box27660_15_gram14_run0_eq : (box27660_15_gram13_left.bind (run row27660Orientation.signs 31 0x539885b78795859395839573b5a2b27173b885b7b375b175b5a2b2719540b175b5a2b271854153415041b17521758793b5a25471b2718741734150212170)) = box27660_15_gram14_run0 := by decide +kernel

private theorem box27660_15_gram14_run : box27660_15_gram13_left.bind (run row27660Orientation.signs 31 0x539885b78795859395839573b5a2b27173b885b7b375b175b5a2b2719540b175b5a2b271854153415041b17521758793b5a25471b2718741734150212170) = box27660_15_gram14_run0 :=
  box27660_15_gram14_run0_eq

def box27660_15_gram14 : Tree 12 := .close 31 0x539885b78795859395839573b5a2b27173b885b7b375b175b5a2b2719540b175b5a2b271854153415041b17521758793b5a25471b2718741734150212170
private theorem box27660_15_gram14_checked : box27660_15_gram14.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box27660_15_gram14_run (by decide +kernel)

private def box27660_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram13_right.bind (run row27660Orientation.signs 2 0x5471a751))).map Grid.toRows)
private def box27660_15_gram15_run0 : Option (Grid 12) := box27660_15_gram15_run0Rows.map Grid.ofRows
private theorem box27660_15_gram15_run0_eq : (box27660_15_gram13_right.bind (run row27660Orientation.signs 2 0x5471a751)) = box27660_15_gram15_run0 := by decide +kernel

private theorem box27660_15_gram15_run : box27660_15_gram13_right.bind (run row27660Orientation.signs 2 0x5471a751) = box27660_15_gram15_run0 :=
  box27660_15_gram15_run0_eq

private def box27660_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram15_run0 0 0 3 4 (190735248052028) false).map Grid.toRows)
private def box27660_15_gram15_left : Option (Grid 12) := box27660_15_gram15_leftRows.map Grid.ofRows
private theorem box27660_15_gram15_left_eq : splitChild? row27660Orientation.signs box27660_15_gram15_run0 0 0 3 4 (190735248052028) false = box27660_15_gram15_left := by decide +kernel

private def box27660_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram15_run0 0 0 3 4 (190735248052028) true).map Grid.toRows)
private def box27660_15_gram15_right : Option (Grid 12) := box27660_15_gram15_rightRows.map Grid.ofRows
private theorem box27660_15_gram15_right_eq : splitChild? row27660Orientation.signs box27660_15_gram15_run0 0 0 3 4 (190735248052028) true = box27660_15_gram15_right := by decide +kernel

private def box27660_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram15_left.bind (run row27660Orientation.signs 8 0x73b8b375874184938193914373415341))).map Grid.toRows)
private def box27660_15_gram16_run0 : Option (Grid 12) := box27660_15_gram16_run0Rows.map Grid.ofRows
private theorem box27660_15_gram16_run0_eq : (box27660_15_gram15_left.bind (run row27660Orientation.signs 8 0x73b8b375874184938193914373415341)) = box27660_15_gram16_run0 := by decide +kernel

private theorem box27660_15_gram16_run : box27660_15_gram15_left.bind (run row27660Orientation.signs 8 0x73b8b375874184938193914373415341) = box27660_15_gram16_run0 :=
  box27660_15_gram16_run0_eq

def box27660_15_gram16 : Tree 12 := .close 8 0x73b8b375874184938193914373415341
private theorem box27660_15_gram16_checked : box27660_15_gram16.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box27660_15_gram16_run (by decide +kernel)

private def box27660_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram15_right.bind (run row27660Orientation.signs 12 0x85b7b5a7a7858741854185b7819387419184849381939143))).map Grid.toRows)
private def box27660_15_gram17_run0 : Option (Grid 12) := box27660_15_gram17_run0Rows.map Grid.ofRows
private theorem box27660_15_gram17_run0_eq : (box27660_15_gram15_right.bind (run row27660Orientation.signs 12 0x85b7b5a7a7858741854185b7819387419184849381939143)) = box27660_15_gram17_run0 := by decide +kernel

private theorem box27660_15_gram17_run : box27660_15_gram15_right.bind (run row27660Orientation.signs 12 0x85b7b5a7a7858741854185b7819387419184849381939143) = box27660_15_gram17_run0 :=
  box27660_15_gram17_run0_eq

def box27660_15_gram17 : Tree 12 := .close 12 0x85b7b5a7a7858741854185b7819387419184849381939143
private theorem box27660_15_gram17_checked : box27660_15_gram17.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box27660_15_gram17_run (by decide +kernel)

def box27660_15_gram15 : Tree 12 := .split 2 0x5471a751 3 4 (190735248052028) box27660_15_gram16 box27660_15_gram17
private theorem box27660_15_gram15_checked : box27660_15_gram15.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box27660_15_gram15_run box27660_15_gram15_left_eq box27660_15_gram15_right_eq box27660_15_gram16_checked box27660_15_gram17_checked

def box27660_15_gram13 : Tree 12 := .split 4 0x9184849370414031 1 7 (-142265425513501) box27660_15_gram14 box27660_15_gram15
private theorem box27660_15_gram13_checked : box27660_15_gram13.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box27660_15_gram13_run box27660_15_gram13_left_eq box27660_15_gram13_right_eq box27660_15_gram14_checked box27660_15_gram15_checked

def box27660_15_gram9 : Tree 12 := .split 3 0x9541b1755471 3 4 (171771638454617) box27660_15_gram10 box27660_15_gram13
private theorem box27660_15_gram9_checked : box27660_15_gram9.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box27660_15_gram9_run box27660_15_gram9_left_eq box27660_15_gram9_right_eq box27660_15_gram10_checked box27660_15_gram13_checked

def box27660_15_gram7 : Tree 12 := .split 1 0x7041 1 7 (-164743236225480) box27660_15_gram8 box27660_15_gram9
private theorem box27660_15_gram7_checked : box27660_15_gram7.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box27660_15_gram7_run box27660_15_gram7_left_eq box27660_15_gram7_right_eq box27660_15_gram8_checked box27660_15_gram9_checked

def box27660_15_gram1 : Tree 12 := .split 2 0xa1759174 3 4 (133844419259796) box27660_15_gram2 box27660_15_gram7
private theorem box27660_15_gram1_checked : box27660_15_gram1.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27660_15_gram1_run box27660_15_gram1_left_eq box27660_15_gram1_right_eq box27660_15_gram2_checked box27660_15_gram7_checked

private theorem box27660_15_gram18_run : box27660_15_gram0_right.bind (run row27660Orientation.signs 0 0x0) = box27660_15_gram0_right :=
  run_from_zero row27660Orientation.signs 0 box27660_15_gram0_right

private def box27660_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram0_right 0 0 3 4 (133844419259796) false).map Grid.toRows)
private def box27660_15_gram18_left : Option (Grid 12) := box27660_15_gram18_leftRows.map Grid.ofRows
private theorem box27660_15_gram18_left_eq : splitChild? row27660Orientation.signs box27660_15_gram0_right 0 0 3 4 (133844419259796) false = box27660_15_gram18_left := by decide +kernel

private def box27660_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram0_right 0 0 3 4 (133844419259796) true).map Grid.toRows)
private def box27660_15_gram18_right : Option (Grid 12) := box27660_15_gram18_rightRows.map Grid.ofRows
private theorem box27660_15_gram18_right_eq : splitChild? row27660Orientation.signs box27660_15_gram0_right 0 0 3 4 (133844419259796) true = box27660_15_gram18_right := by decide +kernel

private def box27660_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram18_left.bind (run row27660Orientation.signs 3 0x321050212150))).map Grid.toRows)
private def box27660_15_gram19_run0 : Option (Grid 12) := box27660_15_gram19_run0Rows.map Grid.ofRows
private theorem box27660_15_gram19_run0_eq : (box27660_15_gram18_left.bind (run row27660Orientation.signs 3 0x321050212150)) = box27660_15_gram19_run0 := by decide +kernel

private theorem box27660_15_gram19_run : box27660_15_gram18_left.bind (run row27660Orientation.signs 3 0x321050212150) = box27660_15_gram19_run0 :=
  box27660_15_gram19_run0_eq

private def box27660_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram19_run0 0 0 1 7 (-74831993377562) false).map Grid.toRows)
private def box27660_15_gram19_left : Option (Grid 12) := box27660_15_gram19_leftRows.map Grid.ofRows
private theorem box27660_15_gram19_left_eq : splitChild? row27660Orientation.signs box27660_15_gram19_run0 0 0 1 7 (-74831993377562) false = box27660_15_gram19_left := by decide +kernel

private def box27660_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram19_run0 0 0 1 7 (-74831993377562) true).map Grid.toRows)
private def box27660_15_gram19_right : Option (Grid 12) := box27660_15_gram19_rightRows.map Grid.ofRows
private theorem box27660_15_gram19_right_eq : splitChild? row27660Orientation.signs box27660_15_gram19_run0 0 0 1 7 (-74831993377562) true = box27660_15_gram19_right := by decide +kernel

private theorem box27660_15_gram20_run : box27660_15_gram19_left.bind (run row27660Orientation.signs 0 0x0) = box27660_15_gram19_left :=
  run_from_zero row27660Orientation.signs 0 box27660_15_gram19_left

private def box27660_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram19_left 0 0 3 4 (95917200064975) false).map Grid.toRows)
private def box27660_15_gram20_left : Option (Grid 12) := box27660_15_gram20_leftRows.map Grid.ofRows
private theorem box27660_15_gram20_left_eq : splitChild? row27660Orientation.signs box27660_15_gram19_left 0 0 3 4 (95917200064975) false = box27660_15_gram20_left := by decide +kernel

private def box27660_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram19_left 0 0 3 4 (95917200064975) true).map Grid.toRows)
private def box27660_15_gram20_right : Option (Grid 12) := box27660_15_gram20_rightRows.map Grid.ofRows
private theorem box27660_15_gram20_right_eq : splitChild? row27660Orientation.signs box27660_15_gram19_left 0 0 3 4 (95917200064975) true = box27660_15_gram20_right := by decide +kernel

private def box27660_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram20_left.bind (run row27660Orientation.signs 18 0x52b3b263b653b253b643b543652132502150531052106194b38464939143504384315430))).map Grid.toRows)
private def box27660_15_gram21_run0 : Option (Grid 12) := box27660_15_gram21_run0Rows.map Grid.ofRows
private theorem box27660_15_gram21_run0_eq : (box27660_15_gram20_left.bind (run row27660Orientation.signs 18 0x52b3b263b653b253b643b543652132502150531052106194b38464939143504384315430)) = box27660_15_gram21_run0 := by decide +kernel

private theorem box27660_15_gram21_run : box27660_15_gram20_left.bind (run row27660Orientation.signs 18 0x52b3b263b653b253b643b543652132502150531052106194b38464939143504384315430) = box27660_15_gram21_run0 :=
  box27660_15_gram21_run0_eq

def box27660_15_gram21 : Tree 12 := .close 18 0x52b3b263b653b253b643b543652132502150531052106194b38464939143504384315430
private theorem box27660_15_gram21_checked : box27660_15_gram21.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box27660_15_gram21_run (by decide +kernel)

private def box27660_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram20_right.bind (run row27660Orientation.signs 3 0xb398b9848493))).map Grid.toRows)
private def box27660_15_gram22_run0 : Option (Grid 12) := box27660_15_gram22_run0Rows.map Grid.ofRows
private theorem box27660_15_gram22_run0_eq : (box27660_15_gram20_right.bind (run row27660Orientation.signs 3 0xb398b9848493)) = box27660_15_gram22_run0 := by decide +kernel

private theorem box27660_15_gram22_run : box27660_15_gram20_right.bind (run row27660Orientation.signs 3 0xb398b9848493) = box27660_15_gram22_run0 :=
  box27660_15_gram22_run0_eq

private def box27660_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram22_run0 0 0 1 7 (-97309804089542) false).map Grid.toRows)
private def box27660_15_gram22_left : Option (Grid 12) := box27660_15_gram22_leftRows.map Grid.ofRows
private theorem box27660_15_gram22_left_eq : splitChild? row27660Orientation.signs box27660_15_gram22_run0 0 0 1 7 (-97309804089542) false = box27660_15_gram22_left := by decide +kernel

private def box27660_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram22_run0 0 0 1 7 (-97309804089542) true).map Grid.toRows)
private def box27660_15_gram22_right : Option (Grid 12) := box27660_15_gram22_rightRows.map Grid.ofRows
private theorem box27660_15_gram22_right_eq : splitChild? row27660Orientation.signs box27660_15_gram22_run0 0 0 1 7 (-97309804089542) true = box27660_15_gram22_right := by decide +kernel

private def box27660_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram22_left.bind (run row27660Orientation.signs 2 0xb071b175))).map Grid.toRows)
private def box27660_15_gram23_run0 : Option (Grid 12) := box27660_15_gram23_run0Rows.map Grid.ofRows
private theorem box27660_15_gram23_run0_eq : (box27660_15_gram22_left.bind (run row27660Orientation.signs 2 0xb071b175)) = box27660_15_gram23_run0 := by decide +kernel

private theorem box27660_15_gram23_run : box27660_15_gram22_left.bind (run row27660Orientation.signs 2 0xb071b175) = box27660_15_gram23_run0 :=
  box27660_15_gram23_run0_eq

private def box27660_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram23_run0 0 0 3 4 (114880809662385) false).map Grid.toRows)
private def box27660_15_gram23_left : Option (Grid 12) := box27660_15_gram23_leftRows.map Grid.ofRows
private theorem box27660_15_gram23_left_eq : splitChild? row27660Orientation.signs box27660_15_gram23_run0 0 0 3 4 (114880809662385) false = box27660_15_gram23_left := by decide +kernel

private def box27660_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram23_run0 0 0 3 4 (114880809662385) true).map Grid.toRows)
private def box27660_15_gram23_right : Option (Grid 12) := box27660_15_gram23_rightRows.map Grid.ofRows
private theorem box27660_15_gram23_right_eq : splitChild? row27660Orientation.signs box27660_15_gram23_run0 0 0 3 4 (114880809662385) true = box27660_15_gram23_right := by decide +kernel

private def box27660_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram23_left.bind (run row27660Orientation.signs 7 0xb0848493b0738043734170414031))).map Grid.toRows)
private def box27660_15_gram24_run0 : Option (Grid 12) := box27660_15_gram24_run0Rows.map Grid.ofRows
private theorem box27660_15_gram24_run0_eq : (box27660_15_gram23_left.bind (run row27660Orientation.signs 7 0xb0848493b0738043734170414031)) = box27660_15_gram24_run0 := by decide +kernel

private theorem box27660_15_gram24_run : box27660_15_gram23_left.bind (run row27660Orientation.signs 7 0xb0848493b0738043734170414031) = box27660_15_gram24_run0 :=
  box27660_15_gram24_run0_eq

def box27660_15_gram24 : Tree 12 := .close 7 0xb0848493b0738043734170414031
private theorem box27660_15_gram24_checked : box27660_15_gram24.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram23_left = true :=
  Tree.checkToFrom_close_eq box27660_15_gram24_run (by decide +kernel)

private def box27660_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram23_right.bind (run row27660Orientation.signs 11 0x10b4b184b08484938193b07391438043734170414031))).map Grid.toRows)
private def box27660_15_gram25_run0 : Option (Grid 12) := box27660_15_gram25_run0Rows.map Grid.ofRows
private theorem box27660_15_gram25_run0_eq : (box27660_15_gram23_right.bind (run row27660Orientation.signs 11 0x10b4b184b08484938193b07391438043734170414031)) = box27660_15_gram25_run0 := by decide +kernel

private theorem box27660_15_gram25_run : box27660_15_gram23_right.bind (run row27660Orientation.signs 11 0x10b4b184b08484938193b07391438043734170414031) = box27660_15_gram25_run0 :=
  box27660_15_gram25_run0_eq

def box27660_15_gram25 : Tree 12 := .close 11 0x10b4b184b08484938193b07391438043734170414031
private theorem box27660_15_gram25_checked : box27660_15_gram25.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box27660_15_gram25_run (by decide +kernel)

def box27660_15_gram23 : Tree 12 := .split 2 0xb071b175 3 4 (114880809662385) box27660_15_gram24 box27660_15_gram25
private theorem box27660_15_gram23_checked : box27660_15_gram23.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram22_left = true :=
  Tree.checkToFrom_split_eq box27660_15_gram23_run box27660_15_gram23_left_eq box27660_15_gram23_right_eq box27660_15_gram24_checked box27660_15_gram25_checked

private def box27660_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram22_right.bind (run row27660Orientation.signs 1 0xb174))).map Grid.toRows)
private def box27660_15_gram26_run0 : Option (Grid 12) := box27660_15_gram26_run0Rows.map Grid.ofRows
private theorem box27660_15_gram26_run0_eq : (box27660_15_gram22_right.bind (run row27660Orientation.signs 1 0xb174)) = box27660_15_gram26_run0 := by decide +kernel

private theorem box27660_15_gram26_run : box27660_15_gram22_right.bind (run row27660Orientation.signs 1 0xb174) = box27660_15_gram26_run0 :=
  box27660_15_gram26_run0_eq

private def box27660_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram26_run0 0 0 3 4 (114880809662385) false).map Grid.toRows)
private def box27660_15_gram26_left : Option (Grid 12) := box27660_15_gram26_leftRows.map Grid.ofRows
private theorem box27660_15_gram26_left_eq : splitChild? row27660Orientation.signs box27660_15_gram26_run0 0 0 3 4 (114880809662385) false = box27660_15_gram26_left := by decide +kernel

private def box27660_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram26_run0 0 0 3 4 (114880809662385) true).map Grid.toRows)
private def box27660_15_gram26_right : Option (Grid 12) := box27660_15_gram26_rightRows.map Grid.ofRows
private theorem box27660_15_gram26_right_eq : splitChild? row27660Orientation.signs box27660_15_gram26_run0 0 0 3 4 (114880809662385) true = box27660_15_gram26_right := by decide +kernel

private def box27660_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram26_left.bind (run row27660Orientation.signs 7 0x80b4b084b0748493b08380434031))).map Grid.toRows)
private def box27660_15_gram27_run0 : Option (Grid 12) := box27660_15_gram27_run0Rows.map Grid.ofRows
private theorem box27660_15_gram27_run0_eq : (box27660_15_gram26_left.bind (run row27660Orientation.signs 7 0x80b4b084b0748493b08380434031)) = box27660_15_gram27_run0 := by decide +kernel

private theorem box27660_15_gram27_run : box27660_15_gram26_left.bind (run row27660Orientation.signs 7 0x80b4b084b0748493b08380434031) = box27660_15_gram27_run0 :=
  box27660_15_gram27_run0_eq

def box27660_15_gram27 : Tree 12 := .close 7 0x80b4b084b0748493b08380434031
private theorem box27660_15_gram27_checked : box27660_15_gram27.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box27660_15_gram27_run (by decide +kernel)

private def box27660_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram26_right.bind (run row27660Orientation.signs 6 0x31b8b384b184849381939143))).map Grid.toRows)
private def box27660_15_gram28_run0 : Option (Grid 12) := box27660_15_gram28_run0Rows.map Grid.ofRows
private theorem box27660_15_gram28_run0_eq : (box27660_15_gram26_right.bind (run row27660Orientation.signs 6 0x31b8b384b184849381939143)) = box27660_15_gram28_run0 := by decide +kernel

private theorem box27660_15_gram28_run : box27660_15_gram26_right.bind (run row27660Orientation.signs 6 0x31b8b384b184849381939143) = box27660_15_gram28_run0 :=
  box27660_15_gram28_run0_eq

def box27660_15_gram28 : Tree 12 := .close 6 0x31b8b384b184849381939143
private theorem box27660_15_gram28_checked : box27660_15_gram28.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram26_right = true :=
  Tree.checkToFrom_close_eq box27660_15_gram28_run (by decide +kernel)

def box27660_15_gram26 : Tree 12 := .split 1 0xb174 3 4 (114880809662385) box27660_15_gram27 box27660_15_gram28
private theorem box27660_15_gram26_checked : box27660_15_gram26.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram22_right = true :=
  Tree.checkToFrom_split_eq box27660_15_gram26_run box27660_15_gram26_left_eq box27660_15_gram26_right_eq box27660_15_gram27_checked box27660_15_gram28_checked

def box27660_15_gram22 : Tree 12 := .split 3 0xb398b9848493 1 7 (-97309804089542) box27660_15_gram23 box27660_15_gram26
private theorem box27660_15_gram22_checked : box27660_15_gram22.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box27660_15_gram22_run box27660_15_gram22_left_eq box27660_15_gram22_right_eq box27660_15_gram23_checked box27660_15_gram26_checked

def box27660_15_gram20 : Tree 12 := .split 0 0x0 3 4 (95917200064975) box27660_15_gram21 box27660_15_gram22
private theorem box27660_15_gram20_checked : box27660_15_gram20.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box27660_15_gram20_run box27660_15_gram20_left_eq box27660_15_gram20_right_eq box27660_15_gram21_checked box27660_15_gram22_checked

private def box27660_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram19_right.bind (run row27660Orientation.signs 9 0x547171545471715454717154547171545471))).map Grid.toRows)
private def box27660_15_gram29_run0 : Option (Grid 12) := box27660_15_gram29_run0Rows.map Grid.ofRows
private theorem box27660_15_gram29_run0_eq : (box27660_15_gram19_right.bind (run row27660Orientation.signs 9 0x547171545471715454717154547171545471)) = box27660_15_gram29_run0 := by decide +kernel

private theorem box27660_15_gram29_run : box27660_15_gram19_right.bind (run row27660Orientation.signs 9 0x547171545471715454717154547171545471) = box27660_15_gram29_run0 :=
  box27660_15_gram29_run0_eq

def box27660_15_gram29 : Tree 12 := .close 9 0x547171545471715454717154547171545471
private theorem box27660_15_gram29_checked : box27660_15_gram29.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box27660_15_gram29_run (by decide +kernel)

def box27660_15_gram19 : Tree 12 := .split 3 0x321050212150 1 7 (-74831993377562) box27660_15_gram20 box27660_15_gram29
private theorem box27660_15_gram19_checked : box27660_15_gram19.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box27660_15_gram19_run box27660_15_gram19_left_eq box27660_15_gram19_right_eq box27660_15_gram20_checked box27660_15_gram29_checked

private theorem box27660_15_gram30_run : box27660_15_gram18_right.bind (run row27660Orientation.signs 0 0x0) = box27660_15_gram18_right :=
  run_from_zero row27660Orientation.signs 0 box27660_15_gram18_right

private def box27660_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram18_right 0 0 1 7 (-74831993377562) false).map Grid.toRows)
private def box27660_15_gram30_left : Option (Grid 12) := box27660_15_gram30_leftRows.map Grid.ofRows
private theorem box27660_15_gram30_left_eq : splitChild? row27660Orientation.signs box27660_15_gram18_right 0 0 1 7 (-74831993377562) false = box27660_15_gram30_left := by decide +kernel

private def box27660_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram18_right 0 0 1 7 (-74831993377562) true).map Grid.toRows)
private def box27660_15_gram30_right : Option (Grid 12) := box27660_15_gram30_rightRows.map Grid.ofRows
private theorem box27660_15_gram30_right_eq : splitChild? row27660Orientation.signs box27660_15_gram18_right 0 0 1 7 (-74831993377562) true = box27660_15_gram30_right := by decide +kernel

private theorem box27660_15_gram31_run : box27660_15_gram30_left.bind (run row27660Orientation.signs 0 0x0) = box27660_15_gram30_left :=
  run_from_zero row27660Orientation.signs 0 box27660_15_gram30_left

private def box27660_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram30_left 0 0 3 4 (171771638454617) false).map Grid.toRows)
private def box27660_15_gram31_left : Option (Grid 12) := box27660_15_gram31_leftRows.map Grid.ofRows
private theorem box27660_15_gram31_left_eq : splitChild? row27660Orientation.signs box27660_15_gram30_left 0 0 3 4 (171771638454617) false = box27660_15_gram31_left := by decide +kernel

private def box27660_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram30_left 0 0 3 4 (171771638454617) true).map Grid.toRows)
private def box27660_15_gram31_right : Option (Grid 12) := box27660_15_gram31_rightRows.map Grid.ofRows
private theorem box27660_15_gram31_right_eq : splitChild? row27660Orientation.signs box27660_15_gram30_left 0 0 3 4 (171771638454617) true = box27660_15_gram31_right := by decide +kernel

private def box27660_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram31_left.bind (run row27660Orientation.signs 5 0x81939140849391434031))).map Grid.toRows)
private def box27660_15_gram32_run0 : Option (Grid 12) := box27660_15_gram32_run0Rows.map Grid.ofRows
private theorem box27660_15_gram32_run0_eq : (box27660_15_gram31_left.bind (run row27660Orientation.signs 5 0x81939140849391434031)) = box27660_15_gram32_run0 := by decide +kernel

private theorem box27660_15_gram32_run : box27660_15_gram31_left.bind (run row27660Orientation.signs 5 0x81939140849391434031) = box27660_15_gram32_run0 :=
  box27660_15_gram32_run0_eq

private def box27660_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram32_run0 0 0 1 7 (-97309804089542) false).map Grid.toRows)
private def box27660_15_gram32_left : Option (Grid 12) := box27660_15_gram32_leftRows.map Grid.ofRows
private theorem box27660_15_gram32_left_eq : splitChild? row27660Orientation.signs box27660_15_gram32_run0 0 0 1 7 (-97309804089542) false = box27660_15_gram32_left := by decide +kernel

private def box27660_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram32_run0 0 0 1 7 (-97309804089542) true).map Grid.toRows)
private def box27660_15_gram32_right : Option (Grid 12) := box27660_15_gram32_rightRows.map Grid.ofRows
private theorem box27660_15_gram32_right_eq : splitChild? row27660Orientation.signs box27660_15_gram32_run0 0 0 1 7 (-97309804089542) true = box27660_15_gram32_right := by decide +kernel

private def box27660_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram32_left.bind (run row27660Orientation.signs 3 0xb17554718741))).map Grid.toRows)
private def box27660_15_gram33_run0 : Option (Grid 12) := box27660_15_gram33_run0Rows.map Grid.ofRows
private theorem box27660_15_gram33_run0_eq : (box27660_15_gram32_left.bind (run row27660Orientation.signs 3 0xb17554718741)) = box27660_15_gram33_run0 := by decide +kernel

private theorem box27660_15_gram33_run : box27660_15_gram32_left.bind (run row27660Orientation.signs 3 0xb17554718741) = box27660_15_gram33_run0 :=
  box27660_15_gram33_run0_eq

private def box27660_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram33_run0 0 0 3 4 (152808028857206) false).map Grid.toRows)
private def box27660_15_gram33_left : Option (Grid 12) := box27660_15_gram33_leftRows.map Grid.ofRows
private theorem box27660_15_gram33_left_eq : splitChild? row27660Orientation.signs box27660_15_gram33_run0 0 0 3 4 (152808028857206) false = box27660_15_gram33_left := by decide +kernel

private def box27660_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram33_run0 0 0 3 4 (152808028857206) true).map Grid.toRows)
private def box27660_15_gram33_right : Option (Grid 12) := box27660_15_gram33_rightRows.map Grid.ofRows
private theorem box27660_15_gram33_right_eq : splitChild? row27660Orientation.signs box27660_15_gram33_run0 0 0 3 4 (152808028857206) true = box27660_15_gram33_right := by decide +kernel

private def box27660_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram33_left.bind (run row27660Orientation.signs 18 0xb174b193b983b483b381b940b398b984b184b07484938193b07391439043734170414031))).map Grid.toRows)
private def box27660_15_gram34_run0 : Option (Grid 12) := box27660_15_gram34_run0Rows.map Grid.ofRows
private theorem box27660_15_gram34_run0_eq : (box27660_15_gram33_left.bind (run row27660Orientation.signs 18 0xb174b193b983b483b381b940b398b984b184b07484938193b07391439043734170414031)) = box27660_15_gram34_run0 := by decide +kernel

private theorem box27660_15_gram34_run : box27660_15_gram33_left.bind (run row27660Orientation.signs 18 0xb174b193b983b483b381b940b398b984b184b07484938193b07391439043734170414031) = box27660_15_gram34_run0 :=
  box27660_15_gram34_run0_eq

def box27660_15_gram34 : Tree 12 := .close 18 0xb174b193b983b483b381b940b398b984b184b07484938193b07391439043734170414031
private theorem box27660_15_gram34_checked : box27660_15_gram34.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram33_left = true :=
  Tree.checkToFrom_close_eq box27660_15_gram34_run (by decide +kernel)

private def box27660_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram33_right.bind (run row27660Orientation.signs 16 0x80b4b084b0738043b07173b8b398b375b984b184849381939143734153417041))).map Grid.toRows)
private def box27660_15_gram35_run0 : Option (Grid 12) := box27660_15_gram35_run0Rows.map Grid.ofRows
private theorem box27660_15_gram35_run0_eq : (box27660_15_gram33_right.bind (run row27660Orientation.signs 16 0x80b4b084b0738043b07173b8b398b375b984b184849381939143734153417041)) = box27660_15_gram35_run0 := by decide +kernel

private theorem box27660_15_gram35_run : box27660_15_gram33_right.bind (run row27660Orientation.signs 16 0x80b4b084b0738043b07173b8b398b375b984b184849381939143734153417041) = box27660_15_gram35_run0 :=
  box27660_15_gram35_run0_eq

def box27660_15_gram35 : Tree 12 := .close 16 0x80b4b084b0738043b07173b8b398b375b984b184849381939143734153417041
private theorem box27660_15_gram35_checked : box27660_15_gram35.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram33_right = true :=
  Tree.checkToFrom_close_eq box27660_15_gram35_run (by decide +kernel)

def box27660_15_gram33 : Tree 12 := .split 3 0xb17554718741 3 4 (152808028857206) box27660_15_gram34 box27660_15_gram35
private theorem box27660_15_gram33_checked : box27660_15_gram33.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram32_left = true :=
  Tree.checkToFrom_split_eq box27660_15_gram33_run box27660_15_gram33_left_eq box27660_15_gram33_right_eq box27660_15_gram34_checked box27660_15_gram35_checked

private def box27660_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram32_right.bind (run row27660Orientation.signs 1 0xb174))).map Grid.toRows)
private def box27660_15_gram36_run0 : Option (Grid 12) := box27660_15_gram36_run0Rows.map Grid.ofRows
private theorem box27660_15_gram36_run0_eq : (box27660_15_gram32_right.bind (run row27660Orientation.signs 1 0xb174)) = box27660_15_gram36_run0 := by decide +kernel

private theorem box27660_15_gram36_run : box27660_15_gram32_right.bind (run row27660Orientation.signs 1 0xb174) = box27660_15_gram36_run0 :=
  box27660_15_gram36_run0_eq

private def box27660_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram36_run0 0 0 3 4 (152808028857206) false).map Grid.toRows)
private def box27660_15_gram36_left : Option (Grid 12) := box27660_15_gram36_leftRows.map Grid.ofRows
private theorem box27660_15_gram36_left_eq : splitChild? row27660Orientation.signs box27660_15_gram36_run0 0 0 3 4 (152808028857206) false = box27660_15_gram36_left := by decide +kernel

private def box27660_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram36_run0 0 0 3 4 (152808028857206) true).map Grid.toRows)
private def box27660_15_gram36_right : Option (Grid 12) := box27660_15_gram36_rightRows.map Grid.ofRows
private theorem box27660_15_gram36_right_eq : splitChild? row27660Orientation.signs box27660_15_gram36_run0 0 0 3 4 (152808028857206) true = box27660_15_gram36_right := by decide +kernel

private def box27660_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram36_left.bind (run row27660Orientation.signs 11 0xb174b193b983b483b381b398b984b184849381939143))).map Grid.toRows)
private def box27660_15_gram37_run0 : Option (Grid 12) := box27660_15_gram37_run0Rows.map Grid.ofRows
private theorem box27660_15_gram37_run0_eq : (box27660_15_gram36_left.bind (run row27660Orientation.signs 11 0xb174b193b983b483b381b398b984b184849381939143)) = box27660_15_gram37_run0 := by decide +kernel

private theorem box27660_15_gram37_run : box27660_15_gram36_left.bind (run row27660Orientation.signs 11 0xb174b193b983b483b381b398b984b184849381939143) = box27660_15_gram37_run0 :=
  box27660_15_gram37_run0_eq

def box27660_15_gram37 : Tree 12 := .close 11 0xb174b193b983b483b381b398b984b184849381939143
private theorem box27660_15_gram37_checked : box27660_15_gram37.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram36_left = true :=
  Tree.checkToFrom_close_eq box27660_15_gram37_run (by decide +kernel)

private def box27660_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram36_right.bind (run row27660Orientation.signs 15 0x70b880b780b4b0848043b071874170417031b18484938193914373414031))).map Grid.toRows)
private def box27660_15_gram38_run0 : Option (Grid 12) := box27660_15_gram38_run0Rows.map Grid.ofRows
private theorem box27660_15_gram38_run0_eq : (box27660_15_gram36_right.bind (run row27660Orientation.signs 15 0x70b880b780b4b0848043b071874170417031b18484938193914373414031)) = box27660_15_gram38_run0 := by decide +kernel

private theorem box27660_15_gram38_run : box27660_15_gram36_right.bind (run row27660Orientation.signs 15 0x70b880b780b4b0848043b071874170417031b18484938193914373414031) = box27660_15_gram38_run0 :=
  box27660_15_gram38_run0_eq

def box27660_15_gram38 : Tree 12 := .close 15 0x70b880b780b4b0848043b071874170417031b18484938193914373414031
private theorem box27660_15_gram38_checked : box27660_15_gram38.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram36_right = true :=
  Tree.checkToFrom_close_eq box27660_15_gram38_run (by decide +kernel)

def box27660_15_gram36 : Tree 12 := .split 1 0xb174 3 4 (152808028857206) box27660_15_gram37 box27660_15_gram38
private theorem box27660_15_gram36_checked : box27660_15_gram36.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram32_right = true :=
  Tree.checkToFrom_split_eq box27660_15_gram36_run box27660_15_gram36_left_eq box27660_15_gram36_right_eq box27660_15_gram37_checked box27660_15_gram38_checked

def box27660_15_gram32 : Tree 12 := .split 5 0x81939140849391434031 1 7 (-97309804089542) box27660_15_gram33 box27660_15_gram36
private theorem box27660_15_gram32_checked : box27660_15_gram32.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram31_left = true :=
  Tree.checkToFrom_split_eq box27660_15_gram32_run box27660_15_gram32_left_eq box27660_15_gram32_right_eq box27660_15_gram33_checked box27660_15_gram36_checked

private theorem box27660_15_gram39_run : box27660_15_gram31_right.bind (run row27660Orientation.signs 0 0x0) = box27660_15_gram31_right :=
  run_from_zero row27660Orientation.signs 0 box27660_15_gram31_right

private def box27660_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram31_right 0 0 1 7 (-97309804089542) false).map Grid.toRows)
private def box27660_15_gram39_left : Option (Grid 12) := box27660_15_gram39_leftRows.map Grid.ofRows
private theorem box27660_15_gram39_left_eq : splitChild? row27660Orientation.signs box27660_15_gram31_right 0 0 1 7 (-97309804089542) false = box27660_15_gram39_left := by decide +kernel

private def box27660_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram31_right 0 0 1 7 (-97309804089542) true).map Grid.toRows)
private def box27660_15_gram39_right : Option (Grid 12) := box27660_15_gram39_rightRows.map Grid.ofRows
private theorem box27660_15_gram39_right_eq : splitChild? row27660Orientation.signs box27660_15_gram31_right 0 0 1 7 (-97309804089542) true = box27660_15_gram39_right := by decide +kernel

private def box27660_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram39_left.bind (run row27660Orientation.signs 3 0x5341b1755471))).map Grid.toRows)
private def box27660_15_gram40_run0 : Option (Grid 12) := box27660_15_gram40_run0Rows.map Grid.ofRows
private theorem box27660_15_gram40_run0_eq : (box27660_15_gram39_left.bind (run row27660Orientation.signs 3 0x5341b1755471)) = box27660_15_gram40_run0 := by decide +kernel

private theorem box27660_15_gram40_run : box27660_15_gram39_left.bind (run row27660Orientation.signs 3 0x5341b1755471) = box27660_15_gram40_run0 :=
  box27660_15_gram40_run0_eq

private def box27660_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram40_run0 0 0 3 4 (190735248052028) false).map Grid.toRows)
private def box27660_15_gram40_left : Option (Grid 12) := box27660_15_gram40_leftRows.map Grid.ofRows
private theorem box27660_15_gram40_left_eq : splitChild? row27660Orientation.signs box27660_15_gram40_run0 0 0 3 4 (190735248052028) false = box27660_15_gram40_left := by decide +kernel

private def box27660_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram40_run0 0 0 3 4 (190735248052028) true).map Grid.toRows)
private def box27660_15_gram40_right : Option (Grid 12) := box27660_15_gram40_rightRows.map Grid.ofRows
private theorem box27660_15_gram40_right_eq : splitChild? row27660Orientation.signs box27660_15_gram40_run0 0 0 3 4 (190735248052028) true = box27660_15_gram40_right := by decide +kernel

private def box27660_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram40_left.bind (run row27660Orientation.signs 20 0x80b780b4b084b073b0718741b398b1848193b983804380419140b375849391437341534170414031))).map Grid.toRows)
private def box27660_15_gram41_run0 : Option (Grid 12) := box27660_15_gram41_run0Rows.map Grid.ofRows
private theorem box27660_15_gram41_run0_eq : (box27660_15_gram40_left.bind (run row27660Orientation.signs 20 0x80b780b4b084b073b0718741b398b1848193b983804380419140b375849391437341534170414031)) = box27660_15_gram41_run0 := by decide +kernel

private theorem box27660_15_gram41_run : box27660_15_gram40_left.bind (run row27660Orientation.signs 20 0x80b780b4b084b073b0718741b398b1848193b983804380419140b375849391437341534170414031) = box27660_15_gram41_run0 :=
  box27660_15_gram41_run0_eq

def box27660_15_gram41 : Tree 12 := .close 20 0x80b780b4b084b073b0718741b398b1848193b983804380419140b375849391437341534170414031
private theorem box27660_15_gram41_checked : box27660_15_gram41.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram40_left = true :=
  Tree.checkToFrom_close_eq box27660_15_gram41_run (by decide +kernel)

private def box27660_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram40_right.bind (run row27660Orientation.signs 17 0x90549583908385b7b5a2b2718741854180419540b184819391848493914350414031))).map Grid.toRows)
private def box27660_15_gram42_run0 : Option (Grid 12) := box27660_15_gram42_run0Rows.map Grid.ofRows
private theorem box27660_15_gram42_run0_eq : (box27660_15_gram40_right.bind (run row27660Orientation.signs 17 0x90549583908385b7b5a2b2718741854180419540b184819391848493914350414031)) = box27660_15_gram42_run0 := by decide +kernel

private theorem box27660_15_gram42_run : box27660_15_gram40_right.bind (run row27660Orientation.signs 17 0x90549583908385b7b5a2b2718741854180419540b184819391848493914350414031) = box27660_15_gram42_run0 :=
  box27660_15_gram42_run0_eq

def box27660_15_gram42 : Tree 12 := .close 17 0x90549583908385b7b5a2b2718741854180419540b184819391848493914350414031
private theorem box27660_15_gram42_checked : box27660_15_gram42.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram40_right = true :=
  Tree.checkToFrom_close_eq box27660_15_gram42_run (by decide +kernel)

def box27660_15_gram40 : Tree 12 := .split 3 0x5341b1755471 3 4 (190735248052028) box27660_15_gram41 box27660_15_gram42
private theorem box27660_15_gram40_checked : box27660_15_gram40.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram39_left = true :=
  Tree.checkToFrom_split_eq box27660_15_gram40_run box27660_15_gram40_left_eq box27660_15_gram40_right_eq box27660_15_gram41_checked box27660_15_gram42_checked

private def box27660_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram39_right.bind (run row27660Orientation.signs 2 0xb1745471))).map Grid.toRows)
private def box27660_15_gram43_run0 : Option (Grid 12) := box27660_15_gram43_run0Rows.map Grid.ofRows
private theorem box27660_15_gram43_run0_eq : (box27660_15_gram39_right.bind (run row27660Orientation.signs 2 0xb1745471)) = box27660_15_gram43_run0 := by decide +kernel

private theorem box27660_15_gram43_run : box27660_15_gram39_right.bind (run row27660Orientation.signs 2 0xb1745471) = box27660_15_gram43_run0 :=
  box27660_15_gram43_run0_eq

private def box27660_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram43_run0 0 0 3 4 (190735248052028) false).map Grid.toRows)
private def box27660_15_gram43_left : Option (Grid 12) := box27660_15_gram43_leftRows.map Grid.ofRows
private theorem box27660_15_gram43_left_eq : splitChild? row27660Orientation.signs box27660_15_gram43_run0 0 0 3 4 (190735248052028) false = box27660_15_gram43_left := by decide +kernel

private def box27660_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_15_gram43_run0 0 0 3 4 (190735248052028) true).map Grid.toRows)
private def box27660_15_gram43_right : Option (Grid 12) := box27660_15_gram43_rightRows.map Grid.ofRows
private theorem box27660_15_gram43_right_eq : splitChild? row27660Orientation.signs box27660_15_gram43_run0 0 0 3 4 (190735248052028) true = box27660_15_gram43_right := by decide +kernel

private def box27660_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram43_left.bind (run row27660Orientation.signs 32 0x7431713073b870b880b7b375b084b5938741954073b870b8b39880b7b37580b4b084819390538043b5a2b981b271b0718741804195409140b984b184849381939143904373415341704150414031))).map Grid.toRows)
private def box27660_15_gram44_run0 : Option (Grid 12) := box27660_15_gram44_run0Rows.map Grid.ofRows
private theorem box27660_15_gram44_run0_eq : (box27660_15_gram43_left.bind (run row27660Orientation.signs 32 0x7431713073b870b880b7b375b084b5938741954073b870b8b39880b7b37580b4b084819390538043b5a2b981b271b0718741804195409140b984b184849381939143904373415341704150414031)) = box27660_15_gram44_run0 := by decide +kernel

private def box27660_15_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram44_run0.bind (run row27660Orientation.signs 7 0x7431713073b870b880b7b375b084))).map Grid.toRows)
private def box27660_15_gram44_run32 : Option (Grid 12) := box27660_15_gram44_run32Rows.map Grid.ofRows
private theorem box27660_15_gram44_run32_eq : (box27660_15_gram44_run0.bind (run row27660Orientation.signs 7 0x7431713073b870b880b7b375b084)) = box27660_15_gram44_run32 := by decide +kernel

private theorem box27660_15_gram44_run : box27660_15_gram43_left.bind (run row27660Orientation.signs 39 0x7431713073b870b880b7b375b084b5938741954073b870b8b39880b7b37580b4b084819390538043b5a2b981b271b0718741804195409140b984b184849381939143904373415341704150414031) = box27660_15_gram44_run32 :=
  run_from_eq row27660Orientation.signs 32 7 0x7431713073b870b880b7b375b084b5938741954073b870b8b39880b7b37580b4b084819390538043b5a2b981b271b0718741804195409140b984b184849381939143904373415341704150414031 box27660_15_gram44_run0_eq (box27660_15_gram44_run32_eq)

def box27660_15_gram44 : Tree 12 := .close 39 0x7431713073b870b880b7b375b084b5938741954073b870b8b39880b7b37580b4b084819390538043b5a2b981b271b0718741804195409140b984b184849381939143904373415341704150414031
private theorem box27660_15_gram44_checked : box27660_15_gram44.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram43_left = true :=
  Tree.checkToFrom_close_eq box27660_15_gram44_run (by decide +kernel)

private def box27660_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram43_right.bind (run row27660Orientation.signs 32 0x85b787b1b193b981b190b375b5939540b398b981b38187418541b190b084819390538043b091b9819540b984b1849184b074849381939143734153418041704150414031))).map Grid.toRows)
private def box27660_15_gram45_run0 : Option (Grid 12) := box27660_15_gram45_run0Rows.map Grid.ofRows
private theorem box27660_15_gram45_run0_eq : (box27660_15_gram43_right.bind (run row27660Orientation.signs 32 0x85b787b1b193b981b190b375b5939540b398b981b38187418541b190b084819390538043b091b9819540b984b1849184b074849381939143734153418041704150414031)) = box27660_15_gram45_run0 := by decide +kernel

private def box27660_15_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram45_run0.bind (run row27660Orientation.signs 2 0x85b787b1))).map Grid.toRows)
private def box27660_15_gram45_run32 : Option (Grid 12) := box27660_15_gram45_run32Rows.map Grid.ofRows
private theorem box27660_15_gram45_run32_eq : (box27660_15_gram45_run0.bind (run row27660Orientation.signs 2 0x85b787b1)) = box27660_15_gram45_run32 := by decide +kernel

private theorem box27660_15_gram45_run : box27660_15_gram43_right.bind (run row27660Orientation.signs 34 0x85b787b1b193b981b190b375b5939540b398b981b38187418541b190b084819390538043b091b9819540b984b1849184b074849381939143734153418041704150414031) = box27660_15_gram45_run32 :=
  run_from_eq row27660Orientation.signs 32 2 0x85b787b1b193b981b190b375b5939540b398b981b38187418541b190b084819390538043b091b9819540b984b1849184b074849381939143734153418041704150414031 box27660_15_gram45_run0_eq (box27660_15_gram45_run32_eq)

def box27660_15_gram45 : Tree 12 := .close 34 0x85b787b1b193b981b190b375b5939540b398b981b38187418541b190b084819390538043b091b9819540b984b1849184b074849381939143734153418041704150414031
private theorem box27660_15_gram45_checked : box27660_15_gram45.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram43_right = true :=
  Tree.checkToFrom_close_eq box27660_15_gram45_run (by decide +kernel)

def box27660_15_gram43 : Tree 12 := .split 2 0xb1745471 3 4 (190735248052028) box27660_15_gram44 box27660_15_gram45
private theorem box27660_15_gram43_checked : box27660_15_gram43.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram39_right = true :=
  Tree.checkToFrom_split_eq box27660_15_gram43_run box27660_15_gram43_left_eq box27660_15_gram43_right_eq box27660_15_gram44_checked box27660_15_gram45_checked

def box27660_15_gram39 : Tree 12 := .split 0 0x0 1 7 (-97309804089542) box27660_15_gram40 box27660_15_gram43
private theorem box27660_15_gram39_checked : box27660_15_gram39.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram31_right = true :=
  Tree.checkToFrom_split_eq box27660_15_gram39_run box27660_15_gram39_left_eq box27660_15_gram39_right_eq box27660_15_gram40_checked box27660_15_gram43_checked

def box27660_15_gram31 : Tree 12 := .split 0 0x0 3 4 (171771638454617) box27660_15_gram32 box27660_15_gram39
private theorem box27660_15_gram31_checked : box27660_15_gram31.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram30_left = true :=
  Tree.checkToFrom_split_eq box27660_15_gram31_run box27660_15_gram31_left_eq box27660_15_gram31_right_eq box27660_15_gram32_checked box27660_15_gram39_checked

private def box27660_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_15_gram30_right.bind (run row27660Orientation.signs 9 0x547171545471715454717154547171545471))).map Grid.toRows)
private def box27660_15_gram46_run0 : Option (Grid 12) := box27660_15_gram46_run0Rows.map Grid.ofRows
private theorem box27660_15_gram46_run0_eq : (box27660_15_gram30_right.bind (run row27660Orientation.signs 9 0x547171545471715454717154547171545471)) = box27660_15_gram46_run0 := by decide +kernel

private theorem box27660_15_gram46_run : box27660_15_gram30_right.bind (run row27660Orientation.signs 9 0x547171545471715454717154547171545471) = box27660_15_gram46_run0 :=
  box27660_15_gram46_run0_eq

def box27660_15_gram46 : Tree 12 := .close 9 0x547171545471715454717154547171545471
private theorem box27660_15_gram46_checked : box27660_15_gram46.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram30_right = true :=
  Tree.checkToFrom_close_eq box27660_15_gram46_run (by decide +kernel)

def box27660_15_gram30 : Tree 12 := .split 0 0x0 1 7 (-74831993377562) box27660_15_gram31 box27660_15_gram46
private theorem box27660_15_gram30_checked : box27660_15_gram30.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box27660_15_gram30_run box27660_15_gram30_left_eq box27660_15_gram30_right_eq box27660_15_gram31_checked box27660_15_gram46_checked

def box27660_15_gram18 : Tree 12 := .split 0 0x0 3 4 (133844419259796) box27660_15_gram19 box27660_15_gram30
private theorem box27660_15_gram18_checked : box27660_15_gram18.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27660_15_gram18_run box27660_15_gram18_left_eq box27660_15_gram18_right_eq box27660_15_gram19_checked box27660_15_gram30_checked

def box27660_15_gram0 : Tree 12 := .split 7 0x5021b3989184b5a2a15243818531 1 7 (-119787614801521) box27660_15_gram1 box27660_15_gram18
private theorem box27660_15_gram0_checked : box27660_15_gram0.checkToFrom row27660Orientation.signs (fun _ => false) box27660_15_start = true :=
  Tree.checkToFrom_split_eq box27660_15_gram0_run box27660_15_gram0_left_eq box27660_15_gram0_right_eq box27660_15_gram1_checked box27660_15_gram18_checked

def box27660_15 : CoherenceTree 12 := .box box27660_15_gram0

theorem box27660_15_checked : box27660_15.withAngles row27660Pattern row27660Orientation.signs row27660Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27660Pattern) (s := row27660Orientation.signs) (cuts := row27660Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27660_15_gram0)
    box27660_15_start_eq box27660_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
