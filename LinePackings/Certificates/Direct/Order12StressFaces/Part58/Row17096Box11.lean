module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17096 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17096_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17096Pattern row17096Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box17096_11_start : Option (Grid 12) := box17096_11_startRows.map Grid.ofRows
private theorem box17096_11_start_eq : (some (angleStart row17096Pattern row17096Cuts (208590549928640, 208959985835573))) = box17096_11_start := by decide +kernel

private def box17096_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_11_start.bind (run row17096Orientation.signs 10 0x63b9637273b951a8b796b7959275738265425142))).map Grid.toRows)
private def box17096_11_gram0_run0 : Option (Grid 12) := box17096_11_gram0_run0Rows.map Grid.ofRows
private theorem box17096_11_gram0_run0_eq : (box17096_11_start.bind (run row17096Orientation.signs 10 0x63b9637273b951a8b796b7959275738265425142)) = box17096_11_gram0_run0 := by decide +kernel

private theorem box17096_11_gram0_run : box17096_11_start.bind (run row17096Orientation.signs 10 0x63b9637273b951a8b796b7959275738265425142) = box17096_11_gram0_run0 :=
  box17096_11_gram0_run0_eq

private def box17096_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_11_gram0_run0 0 0 2 9 (-132560542895747) false).map Grid.toRows)
private def box17096_11_gram0_left : Option (Grid 12) := box17096_11_gram0_leftRows.map Grid.ofRows
private theorem box17096_11_gram0_left_eq : splitChild? row17096Orientation.signs box17096_11_gram0_run0 0 0 2 9 (-132560542895747) false = box17096_11_gram0_left := by decide +kernel

private def box17096_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_11_gram0_run0 0 0 2 9 (-132560542895747) true).map Grid.toRows)
private def box17096_11_gram0_right : Option (Grid 12) := box17096_11_gram0_rightRows.map Grid.ofRows
private theorem box17096_11_gram0_right_eq : splitChild? row17096Orientation.signs box17096_11_gram0_run0 0 0 2 9 (-132560542895747) true = box17096_11_gram0_right := by decide +kernel

private def box17096_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_11_gram0_left.bind (run row17096Orientation.signs 1 0x9832))).map Grid.toRows)
private def box17096_11_gram1_run0 : Option (Grid 12) := box17096_11_gram1_run0Rows.map Grid.ofRows
private theorem box17096_11_gram1_run0_eq : (box17096_11_gram0_left.bind (run row17096Orientation.signs 1 0x9832)) = box17096_11_gram1_run0 := by decide +kernel

private theorem box17096_11_gram1_run : box17096_11_gram0_left.bind (run row17096Orientation.signs 1 0x9832) = box17096_11_gram1_run0 :=
  box17096_11_gram1_run0_eq

private def box17096_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_11_gram1_run0 0 0 2 9 (-170760264365660) false).map Grid.toRows)
private def box17096_11_gram1_left : Option (Grid 12) := box17096_11_gram1_leftRows.map Grid.ofRows
private theorem box17096_11_gram1_left_eq : splitChild? row17096Orientation.signs box17096_11_gram1_run0 0 0 2 9 (-170760264365660) false = box17096_11_gram1_left := by decide +kernel

private def box17096_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_11_gram1_run0 0 0 2 9 (-170760264365660) true).map Grid.toRows)
private def box17096_11_gram1_right : Option (Grid 12) := box17096_11_gram1_rightRows.map Grid.ofRows
private theorem box17096_11_gram1_right_eq : splitChild? row17096Orientation.signs box17096_11_gram1_run0 0 0 2 9 (-170760264365660) true = box17096_11_gram1_right := by decide +kernel

private def box17096_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_11_gram1_left.bind (run row17096Orientation.signs 1 0x9120))).map Grid.toRows)
private def box17096_11_gram2_run0 : Option (Grid 12) := box17096_11_gram2_run0Rows.map Grid.ofRows
private theorem box17096_11_gram2_run0_eq : (box17096_11_gram1_left.bind (run row17096Orientation.signs 1 0x9120)) = box17096_11_gram2_run0 := by decide +kernel

private theorem box17096_11_gram2_run : box17096_11_gram1_left.bind (run row17096Orientation.signs 1 0x9120) = box17096_11_gram2_run0 :=
  box17096_11_gram2_run0_eq

def box17096_11_gram2 : Tree 12 := .close 1 0x9120
private theorem box17096_11_gram2_checked : box17096_11_gram2.checkToFrom row17096Orientation.signs (fun _ => false) box17096_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box17096_11_gram2_run (by decide +kernel)

private def box17096_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_11_gram1_right.bind (run row17096Orientation.signs 8 0xa28787a232b9a287b296879582959762))).map Grid.toRows)
private def box17096_11_gram3_run0 : Option (Grid 12) := box17096_11_gram3_run0Rows.map Grid.ofRows
private theorem box17096_11_gram3_run0_eq : (box17096_11_gram1_right.bind (run row17096Orientation.signs 8 0xa28787a232b9a287b296879582959762)) = box17096_11_gram3_run0 := by decide +kernel

private theorem box17096_11_gram3_run : box17096_11_gram1_right.bind (run row17096Orientation.signs 8 0xa28787a232b9a287b296879582959762) = box17096_11_gram3_run0 :=
  box17096_11_gram3_run0_eq

private def box17096_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_11_gram3_run0 0 0 2 3 (61881833953501) false).map Grid.toRows)
private def box17096_11_gram3_left : Option (Grid 12) := box17096_11_gram3_leftRows.map Grid.ofRows
private theorem box17096_11_gram3_left_eq : splitChild? row17096Orientation.signs box17096_11_gram3_run0 0 0 2 3 (61881833953501) false = box17096_11_gram3_left := by decide +kernel

private def box17096_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_11_gram3_run0 0 0 2 3 (61881833953501) true).map Grid.toRows)
private def box17096_11_gram3_right : Option (Grid 12) := box17096_11_gram3_rightRows.map Grid.ofRows
private theorem box17096_11_gram3_right_eq : splitChild? row17096Orientation.signs box17096_11_gram3_run0 0 0 2 3 (61881833953501) true = box17096_11_gram3_right := by decide +kernel

private theorem box17096_11_gram4_run : box17096_11_gram3_left.bind (run row17096Orientation.signs 0 0x0) = box17096_11_gram3_left :=
  run_from_zero row17096Orientation.signs 0 box17096_11_gram3_left

private def box17096_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_11_gram3_left 0 0 2 9 (-151660403630704) false).map Grid.toRows)
private def box17096_11_gram4_left : Option (Grid 12) := box17096_11_gram4_leftRows.map Grid.ofRows
private theorem box17096_11_gram4_left_eq : splitChild? row17096Orientation.signs box17096_11_gram3_left 0 0 2 9 (-151660403630704) false = box17096_11_gram4_left := by decide +kernel

private def box17096_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_11_gram3_left 0 0 2 9 (-151660403630704) true).map Grid.toRows)
private def box17096_11_gram4_right : Option (Grid 12) := box17096_11_gram4_rightRows.map Grid.ofRows
private theorem box17096_11_gram4_right_eq : splitChild? row17096Orientation.signs box17096_11_gram3_left 0 0 2 9 (-151660403630704) true = box17096_11_gram4_right := by decide +kernel

private def box17096_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_11_gram4_left.bind (run row17096Orientation.signs 9 0xa17671a561a5a675a6727562713065927092))).map Grid.toRows)
private def box17096_11_gram5_run0 : Option (Grid 12) := box17096_11_gram5_run0Rows.map Grid.ofRows
private theorem box17096_11_gram5_run0_eq : (box17096_11_gram4_left.bind (run row17096Orientation.signs 9 0xa17671a561a5a675a6727562713065927092)) = box17096_11_gram5_run0 := by decide +kernel

private theorem box17096_11_gram5_run : box17096_11_gram4_left.bind (run row17096Orientation.signs 9 0xa17671a561a5a675a6727562713065927092) = box17096_11_gram5_run0 :=
  box17096_11_gram5_run0_eq

def box17096_11_gram5 : Tree 12 := .close 9 0xa17671a561a5a675a6727562713065927092
private theorem box17096_11_gram5_checked : box17096_11_gram5.checkToFrom row17096Orientation.signs (fun _ => false) box17096_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box17096_11_gram5_run (by decide +kernel)

private def box17096_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_11_gram4_right.bind (run row17096Orientation.signs 11 0xa675a6b3ba63a382a67282a7a2878795756265929762))).map Grid.toRows)
private def box17096_11_gram6_run0 : Option (Grid 12) := box17096_11_gram6_run0Rows.map Grid.ofRows
private theorem box17096_11_gram6_run0_eq : (box17096_11_gram4_right.bind (run row17096Orientation.signs 11 0xa675a6b3ba63a382a67282a7a2878795756265929762)) = box17096_11_gram6_run0 := by decide +kernel

private theorem box17096_11_gram6_run : box17096_11_gram4_right.bind (run row17096Orientation.signs 11 0xa675a6b3ba63a382a67282a7a2878795756265929762) = box17096_11_gram6_run0 :=
  box17096_11_gram6_run0_eq

def box17096_11_gram6 : Tree 12 := .close 11 0xa675a6b3ba63a382a67282a7a2878795756265929762
private theorem box17096_11_gram6_checked : box17096_11_gram6.checkToFrom row17096Orientation.signs (fun _ => false) box17096_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box17096_11_gram6_run (by decide +kernel)

def box17096_11_gram4 : Tree 12 := .split 0 0x0 2 9 (-151660403630704) box17096_11_gram5 box17096_11_gram6
private theorem box17096_11_gram4_checked : box17096_11_gram4.checkToFrom row17096Orientation.signs (fun _ => false) box17096_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box17096_11_gram4_run box17096_11_gram4_left_eq box17096_11_gram4_right_eq box17096_11_gram5_checked box17096_11_gram6_checked

private def box17096_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_11_gram3_right.bind (run row17096Orientation.signs 16 0x42a774a642a5a295a985a26454b3a983a672534298325432a281a32143212130))).map Grid.toRows)
private def box17096_11_gram7_run0 : Option (Grid 12) := box17096_11_gram7_run0Rows.map Grid.ofRows
private theorem box17096_11_gram7_run0_eq : (box17096_11_gram3_right.bind (run row17096Orientation.signs 16 0x42a774a642a5a295a985a26454b3a983a672534298325432a281a32143212130)) = box17096_11_gram7_run0 := by decide +kernel

private theorem box17096_11_gram7_run : box17096_11_gram3_right.bind (run row17096Orientation.signs 16 0x42a774a642a5a295a985a26454b3a983a672534298325432a281a32143212130) = box17096_11_gram7_run0 :=
  box17096_11_gram7_run0_eq

def box17096_11_gram7 : Tree 12 := .close 16 0x42a774a642a5a295a985a26454b3a983a672534298325432a281a32143212130
private theorem box17096_11_gram7_checked : box17096_11_gram7.checkToFrom row17096Orientation.signs (fun _ => false) box17096_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box17096_11_gram7_run (by decide +kernel)

def box17096_11_gram3 : Tree 12 := .split 8 0xa28787a232b9a287b296879582959762 2 3 (61881833953501) box17096_11_gram4 box17096_11_gram7
private theorem box17096_11_gram3_checked : box17096_11_gram3.checkToFrom row17096Orientation.signs (fun _ => false) box17096_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box17096_11_gram3_run box17096_11_gram3_left_eq box17096_11_gram3_right_eq box17096_11_gram4_checked box17096_11_gram7_checked

def box17096_11_gram1 : Tree 12 := .split 1 0x9832 2 9 (-170760264365660) box17096_11_gram2 box17096_11_gram3
private theorem box17096_11_gram1_checked : box17096_11_gram1.checkToFrom row17096Orientation.signs (fun _ => false) box17096_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box17096_11_gram1_run box17096_11_gram1_left_eq box17096_11_gram1_right_eq box17096_11_gram2_checked box17096_11_gram3_checked

private def box17096_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_11_gram0_right.bind (run row17096Orientation.signs 7 0xa287328075628042b29565929452))).map Grid.toRows)
private def box17096_11_gram8_run0 : Option (Grid 12) := box17096_11_gram8_run0Rows.map Grid.ofRows
private theorem box17096_11_gram8_run0_eq : (box17096_11_gram0_right.bind (run row17096Orientation.signs 7 0xa287328075628042b29565929452)) = box17096_11_gram8_run0 := by decide +kernel

private theorem box17096_11_gram8_run : box17096_11_gram0_right.bind (run row17096Orientation.signs 7 0xa287328075628042b29565929452) = box17096_11_gram8_run0 :=
  box17096_11_gram8_run0_eq

private def box17096_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_11_gram8_run0 0 0 2 3 (83335723975527) false).map Grid.toRows)
private def box17096_11_gram8_left : Option (Grid 12) := box17096_11_gram8_leftRows.map Grid.ofRows
private theorem box17096_11_gram8_left_eq : splitChild? row17096Orientation.signs box17096_11_gram8_run0 0 0 2 3 (83335723975527) false = box17096_11_gram8_left := by decide +kernel

private def box17096_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_11_gram8_run0 0 0 2 3 (83335723975527) true).map Grid.toRows)
private def box17096_11_gram8_right : Option (Grid 12) := box17096_11_gram8_rightRows.map Grid.ofRows
private theorem box17096_11_gram8_right_eq : splitChild? row17096Orientation.signs box17096_11_gram8_run0 0 0 2 3 (83335723975527) true = box17096_11_gram8_right := by decide +kernel

private theorem box17096_11_gram9_run : box17096_11_gram8_left.bind (run row17096Orientation.signs 0 0x0) = box17096_11_gram8_left :=
  run_from_zero row17096Orientation.signs 0 box17096_11_gram8_left

private def box17096_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_11_gram8_left 0 0 2 9 (-97238698368362) false).map Grid.toRows)
private def box17096_11_gram9_left : Option (Grid 12) := box17096_11_gram9_leftRows.map Grid.ofRows
private theorem box17096_11_gram9_left_eq : splitChild? row17096Orientation.signs box17096_11_gram8_left 0 0 2 9 (-97238698368362) false = box17096_11_gram9_left := by decide +kernel

private def box17096_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_11_gram8_left 0 0 2 9 (-97238698368362) true).map Grid.toRows)
private def box17096_11_gram9_right : Option (Grid 12) := box17096_11_gram9_rightRows.map Grid.ofRows
private theorem box17096_11_gram9_right_eq : splitChild? row17096Orientation.signs box17096_11_gram8_left 0 0 2 9 (-97238698368362) true = box17096_11_gram9_right := by decide +kernel

private def box17096_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_11_gram9_left.bind (run row17096Orientation.signs 3 0x42b554a77492))).map Grid.toRows)
private def box17096_11_gram10_run0 : Option (Grid 12) := box17096_11_gram10_run0Rows.map Grid.ofRows
private theorem box17096_11_gram10_run0_eq : (box17096_11_gram9_left.bind (run row17096Orientation.signs 3 0x42b554a77492)) = box17096_11_gram10_run0 := by decide +kernel

private theorem box17096_11_gram10_run : box17096_11_gram9_left.bind (run row17096Orientation.signs 3 0x42b554a77492) = box17096_11_gram10_run0 :=
  box17096_11_gram10_run0_eq

def box17096_11_gram10 : Tree 12 := .close 3 0x42b554a77492
private theorem box17096_11_gram10_checked : box17096_11_gram10.checkToFrom row17096Orientation.signs (fun _ => false) box17096_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box17096_11_gram10_run (by decide +kernel)

private def box17096_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_11_gram9_right.bind (run row17096Orientation.signs 7 0x427642b574a5b295749254929462))).map Grid.toRows)
private def box17096_11_gram11_run0 : Option (Grid 12) := box17096_11_gram11_run0Rows.map Grid.ofRows
private theorem box17096_11_gram11_run0_eq : (box17096_11_gram9_right.bind (run row17096Orientation.signs 7 0x427642b574a5b295749254929462)) = box17096_11_gram11_run0 := by decide +kernel

private theorem box17096_11_gram11_run : box17096_11_gram9_right.bind (run row17096Orientation.signs 7 0x427642b574a5b295749254929462) = box17096_11_gram11_run0 :=
  box17096_11_gram11_run0_eq

def box17096_11_gram11 : Tree 12 := .close 7 0x427642b574a5b295749254929462
private theorem box17096_11_gram11_checked : box17096_11_gram11.checkToFrom row17096Orientation.signs (fun _ => false) box17096_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box17096_11_gram11_run (by decide +kernel)

def box17096_11_gram9 : Tree 12 := .split 0 0x0 2 9 (-97238698368362) box17096_11_gram10 box17096_11_gram11
private theorem box17096_11_gram9_checked : box17096_11_gram9.checkToFrom row17096Orientation.signs (fun _ => false) box17096_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box17096_11_gram9_run box17096_11_gram9_left_eq box17096_11_gram9_right_eq box17096_11_gram10_checked box17096_11_gram11_checked

private def box17096_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_11_gram8_right.bind (run row17096Orientation.signs 19 0xa762a652a6426542a2812130321054a782a774a6a27687959853a672a6425342a28182302130))).map Grid.toRows)
private def box17096_11_gram12_run0 : Option (Grid 12) := box17096_11_gram12_run0Rows.map Grid.ofRows
private theorem box17096_11_gram12_run0_eq : (box17096_11_gram8_right.bind (run row17096Orientation.signs 19 0xa762a652a6426542a2812130321054a782a774a6a27687959853a672a6425342a28182302130)) = box17096_11_gram12_run0 := by decide +kernel

private theorem box17096_11_gram12_run : box17096_11_gram8_right.bind (run row17096Orientation.signs 19 0xa762a652a6426542a2812130321054a782a774a6a27687959853a672a6425342a28182302130) = box17096_11_gram12_run0 :=
  box17096_11_gram12_run0_eq

def box17096_11_gram12 : Tree 12 := .close 19 0xa762a652a6426542a2812130321054a782a774a6a27687959853a672a6425342a28182302130
private theorem box17096_11_gram12_checked : box17096_11_gram12.checkToFrom row17096Orientation.signs (fun _ => false) box17096_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box17096_11_gram12_run (by decide +kernel)

def box17096_11_gram8 : Tree 12 := .split 7 0xa287328075628042b29565929452 2 3 (83335723975527) box17096_11_gram9 box17096_11_gram12
private theorem box17096_11_gram8_checked : box17096_11_gram8.checkToFrom row17096Orientation.signs (fun _ => false) box17096_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box17096_11_gram8_run box17096_11_gram8_left_eq box17096_11_gram8_right_eq box17096_11_gram9_checked box17096_11_gram12_checked

def box17096_11_gram0 : Tree 12 := .split 10 0x63b9637273b951a8b796b7959275738265425142 2 9 (-132560542895747) box17096_11_gram1 box17096_11_gram8
private theorem box17096_11_gram0_checked : box17096_11_gram0.checkToFrom row17096Orientation.signs (fun _ => false) box17096_11_start = true :=
  Tree.checkToFrom_split_eq box17096_11_gram0_run box17096_11_gram0_left_eq box17096_11_gram0_right_eq box17096_11_gram1_checked box17096_11_gram8_checked

def box17096_11 : CoherenceTree 12 := .box box17096_11_gram0

theorem box17096_11_checked : box17096_11.withAngles row17096Pattern row17096Orientation.signs row17096Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17096Pattern) (s := row17096Orientation.signs) (cuts := row17096Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box17096_11_gram0)
    box17096_11_start_eq box17096_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
