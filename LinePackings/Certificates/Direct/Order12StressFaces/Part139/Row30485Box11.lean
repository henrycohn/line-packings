module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30485 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30485_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30485Pattern row30485Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box30485_11_start : Option (Grid 12) := box30485_11_startRows.map Grid.ofRows
private theorem box30485_11_start_eq : (some (angleStart row30485Pattern row30485Cuts (207851678114774, 208221114021707))) = box30485_11_start := by decide +kernel

private def box30485_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_11_start.bind (run row30485Orientation.signs 2 0x54976082))).map Grid.toRows)
private def box30485_11_gram0_run0 : Option (Grid 12) := box30485_11_gram0_run0Rows.map Grid.ofRows
private theorem box30485_11_gram0_run0_eq : (box30485_11_start.bind (run row30485Orientation.signs 2 0x54976082)) = box30485_11_gram0_run0 := by decide +kernel

private theorem box30485_11_gram0_run : box30485_11_start.bind (run row30485Orientation.signs 2 0x54976082) = box30485_11_gram0_run0 :=
  box30485_11_gram0_run0_eq

private def box30485_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_11_gram0_run0 0 0 5 6 (113005128586745) false).map Grid.toRows)
private def box30485_11_gram0_left : Option (Grid 12) := box30485_11_gram0_leftRows.map Grid.ofRows
private theorem box30485_11_gram0_left_eq : splitChild? row30485Orientation.signs box30485_11_gram0_run0 0 0 5 6 (113005128586745) false = box30485_11_gram0_left := by decide +kernel

private def box30485_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_11_gram0_run0 0 0 5 6 (113005128586745) true).map Grid.toRows)
private def box30485_11_gram0_right : Option (Grid 12) := box30485_11_gram0_rightRows.map Grid.ofRows
private theorem box30485_11_gram0_right_eq : splitChild? row30485Orientation.signs box30485_11_gram0_run0 0 0 5 6 (113005128586745) true = box30485_11_gram0_right := by decide +kernel

private def box30485_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_11_gram0_left.bind (run row30485Orientation.signs 3 0x407270655062))).map Grid.toRows)
private def box30485_11_gram1_run0 : Option (Grid 12) := box30485_11_gram1_run0Rows.map Grid.ofRows
private theorem box30485_11_gram1_run0_eq : (box30485_11_gram0_left.bind (run row30485Orientation.signs 3 0x407270655062)) = box30485_11_gram1_run0 := by decide +kernel

private theorem box30485_11_gram1_run : box30485_11_gram0_left.bind (run row30485Orientation.signs 3 0x407270655062) = box30485_11_gram1_run0 :=
  box30485_11_gram1_run0_eq

private def box30485_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_11_gram1_run0 0 0 4 5 (97617380831736) false).map Grid.toRows)
private def box30485_11_gram1_left : Option (Grid 12) := box30485_11_gram1_leftRows.map Grid.ofRows
private theorem box30485_11_gram1_left_eq : splitChild? row30485Orientation.signs box30485_11_gram1_run0 0 0 4 5 (97617380831736) false = box30485_11_gram1_left := by decide +kernel

private def box30485_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_11_gram1_run0 0 0 4 5 (97617380831736) true).map Grid.toRows)
private def box30485_11_gram1_right : Option (Grid 12) := box30485_11_gram1_rightRows.map Grid.ofRows
private theorem box30485_11_gram1_right_eq : splitChild? row30485Orientation.signs box30485_11_gram1_run0 0 0 4 5 (97617380831736) true = box30485_11_gram1_right := by decide +kernel

private theorem box30485_11_gram2_run : box30485_11_gram1_left.bind (run row30485Orientation.signs 0 0x0) = box30485_11_gram1_left :=
  run_from_zero row30485Orientation.signs 0 box30485_11_gram1_left

private def box30485_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_11_gram1_left 0 0 5 6 (71314608754753) false).map Grid.toRows)
private def box30485_11_gram2_left : Option (Grid 12) := box30485_11_gram2_leftRows.map Grid.ofRows
private theorem box30485_11_gram2_left_eq : splitChild? row30485Orientation.signs box30485_11_gram1_left 0 0 5 6 (71314608754753) false = box30485_11_gram2_left := by decide +kernel

private def box30485_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_11_gram1_left 0 0 5 6 (71314608754753) true).map Grid.toRows)
private def box30485_11_gram2_right : Option (Grid 12) := box30485_11_gram2_rightRows.map Grid.ofRows
private theorem box30485_11_gram2_right_eq : splitChild? row30485Orientation.signs box30485_11_gram1_left 0 0 5 6 (71314608754753) true = box30485_11_gram2_right := by decide +kernel

private def box30485_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_11_gram2_left.bind (run row30485Orientation.signs 32 0x9073904397b140b14371b741b04131407120312043b991b7b3a7b49740b6a375b175b46574657165216561a49174a564a16465b2b762b052b47154713270ba6075207120a1b7a0b7b265716565b2b7627062b152b0522160615021507620712021b6b26570655062765260525061))).map Grid.toRows)
private def box30485_11_gram3_run0 : Option (Grid 12) := box30485_11_gram3_run0Rows.map Grid.ofRows
private theorem box30485_11_gram3_run0_eq : (box30485_11_gram2_left.bind (run row30485Orientation.signs 32 0x9073904397b140b14371b741b04131407120312043b991b7b3a7b49740b6a375b175b46574657165216561a49174a564a16465b2b762b052b47154713270ba6075207120a1b7a0b7b265716565b2b7627062b152b0522160615021507620712021b6b26570655062765260525061)) = box30485_11_gram3_run0 := by decide +kernel

private def box30485_11_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_11_gram3_run0.bind (run row30485Orientation.signs 23 0x9073904397b140b14371b741b04131407120312043b991b7b3a7b49740b6a375b175b46574657165216561a49174))).map Grid.toRows)
private def box30485_11_gram3_run32 : Option (Grid 12) := box30485_11_gram3_run32Rows.map Grid.ofRows
private theorem box30485_11_gram3_run32_eq : (box30485_11_gram3_run0.bind (run row30485Orientation.signs 23 0x9073904397b140b14371b741b04131407120312043b991b7b3a7b49740b6a375b175b46574657165216561a49174)) = box30485_11_gram3_run32 := by decide +kernel

private theorem box30485_11_gram3_run : box30485_11_gram2_left.bind (run row30485Orientation.signs 55 0x9073904397b140b14371b741b04131407120312043b991b7b3a7b49740b6a375b175b46574657165216561a49174a564a16465b2b762b052b47154713270ba6075207120a1b7a0b7b265716565b2b7627062b152b0522160615021507620712021b6b26570655062765260525061) = box30485_11_gram3_run32 :=
  run_from_eq row30485Orientation.signs 32 23 0x9073904397b140b14371b741b04131407120312043b991b7b3a7b49740b6a375b175b46574657165216561a49174a564a16465b2b762b052b47154713270ba6075207120a1b7a0b7b265716565b2b7627062b152b0522160615021507620712021b6b26570655062765260525061 box30485_11_gram3_run0_eq (box30485_11_gram3_run32_eq)

def box30485_11_gram3 : Tree 12 := .close 55 0x9073904397b140b14371b741b04131407120312043b991b7b3a7b49740b6a375b175b46574657165216561a49174a564a16465b2b762b052b47154713270ba6075207120a1b7a0b7b265716565b2b7627062b152b0522160615021507620712021b6b26570655062765260525061
private theorem box30485_11_gram3_checked : box30485_11_gram3.checkToFrom row30485Orientation.signs (fun _ => false) box30485_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box30485_11_gram3_run (by decide +kernel)

private def box30485_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_11_gram2_right.bind (run row30485Orientation.signs 1 0xb265))).map Grid.toRows)
private def box30485_11_gram4_run0 : Option (Grid 12) := box30485_11_gram4_run0Rows.map Grid.ofRows
private theorem box30485_11_gram4_run0_eq : (box30485_11_gram2_right.bind (run row30485Orientation.signs 1 0xb265)) = box30485_11_gram4_run0 := by decide +kernel

private theorem box30485_11_gram4_run : box30485_11_gram2_right.bind (run row30485Orientation.signs 1 0xb265) = box30485_11_gram4_run0 :=
  box30485_11_gram4_run0_eq

private def box30485_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_11_gram4_run0 0 0 4 5 (61556675618417) false).map Grid.toRows)
private def box30485_11_gram4_left : Option (Grid 12) := box30485_11_gram4_leftRows.map Grid.ofRows
private theorem box30485_11_gram4_left_eq : splitChild? row30485Orientation.signs box30485_11_gram4_run0 0 0 4 5 (61556675618417) false = box30485_11_gram4_left := by decide +kernel

private def box30485_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_11_gram4_run0 0 0 4 5 (61556675618417) true).map Grid.toRows)
private def box30485_11_gram4_right : Option (Grid 12) := box30485_11_gram4_rightRows.map Grid.ofRows
private theorem box30485_11_gram4_right_eq : splitChild? row30485Orientation.signs box30485_11_gram4_run0 0 0 4 5 (61556675618417) true = box30485_11_gram4_right := by decide +kernel

private def box30485_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_11_gram4_left.bind (run row30485Orientation.signs 6 0xb497b475b7a9b76296a77654))).map Grid.toRows)
private def box30485_11_gram5_run0 : Option (Grid 12) := box30485_11_gram5_run0Rows.map Grid.ofRows
private theorem box30485_11_gram5_run0_eq : (box30485_11_gram4_left.bind (run row30485Orientation.signs 6 0xb497b475b7a9b76296a77654)) = box30485_11_gram5_run0 := by decide +kernel

private theorem box30485_11_gram5_run : box30485_11_gram4_left.bind (run row30485Orientation.signs 6 0xb497b475b7a9b76296a77654) = box30485_11_gram5_run0 :=
  box30485_11_gram5_run0_eq

private def box30485_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_11_gram5_run0 0 0 5 6 (92159868670749) false).map Grid.toRows)
private def box30485_11_gram5_left : Option (Grid 12) := box30485_11_gram5_leftRows.map Grid.ofRows
private theorem box30485_11_gram5_left_eq : splitChild? row30485Orientation.signs box30485_11_gram5_run0 0 0 5 6 (92159868670749) false = box30485_11_gram5_left := by decide +kernel

private def box30485_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_11_gram5_run0 0 0 5 6 (92159868670749) true).map Grid.toRows)
private def box30485_11_gram5_right : Option (Grid 12) := box30485_11_gram5_rightRows.map Grid.ofRows
private theorem box30485_11_gram5_right_eq : splitChild? row30485Orientation.signs box30485_11_gram5_run0 0 0 5 6 (92159868670749) true = box30485_11_gram5_right := by decide +kernel

private def box30485_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_11_gram5_left.bind (run row30485Orientation.signs 16 0xb86095b7b4979574927476544072b762b05242b6b465b2658165706550625061))).map Grid.toRows)
private def box30485_11_gram6_run0 : Option (Grid 12) := box30485_11_gram6_run0Rows.map Grid.ofRows
private theorem box30485_11_gram6_run0_eq : (box30485_11_gram5_left.bind (run row30485Orientation.signs 16 0xb86095b7b4979574927476544072b762b05242b6b465b2658165706550625061)) = box30485_11_gram6_run0 := by decide +kernel

private theorem box30485_11_gram6_run : box30485_11_gram5_left.bind (run row30485Orientation.signs 16 0xb86095b7b4979574927476544072b762b05242b6b465b2658165706550625061) = box30485_11_gram6_run0 :=
  box30485_11_gram6_run0_eq

private def box30485_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_11_gram6_run0 0 0 4 5 (43526323011757) false).map Grid.toRows)
private def box30485_11_gram6_left : Option (Grid 12) := box30485_11_gram6_leftRows.map Grid.ofRows
private theorem box30485_11_gram6_left_eq : splitChild? row30485Orientation.signs box30485_11_gram6_run0 0 0 4 5 (43526323011757) false = box30485_11_gram6_left := by decide +kernel

private def box30485_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_11_gram6_run0 0 0 4 5 (43526323011757) true).map Grid.toRows)
private def box30485_11_gram6_right : Option (Grid 12) := box30485_11_gram6_rightRows.map Grid.ofRows
private theorem box30485_11_gram6_right_eq : splitChild? row30485Orientation.signs box30485_11_gram6_run0 0 0 4 5 (43526323011757) true = box30485_11_gram6_right := by decide +kernel

private def box30485_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_11_gram6_left.bind (run row30485Orientation.signs 28 0x8475879398428742754242b684a574a5b475b794a5749274975492548254754295b742b674a5b795b4658465a5749574a564975475428451))).map Grid.toRows)
private def box30485_11_gram7_run0 : Option (Grid 12) := box30485_11_gram7_run0Rows.map Grid.ofRows
private theorem box30485_11_gram7_run0_eq : (box30485_11_gram6_left.bind (run row30485Orientation.signs 28 0x8475879398428742754242b684a574a5b475b794a5749274975492548254754295b742b674a5b795b4658465a5749574a564975475428451)) = box30485_11_gram7_run0 := by decide +kernel

private theorem box30485_11_gram7_run : box30485_11_gram6_left.bind (run row30485Orientation.signs 28 0x8475879398428742754242b684a574a5b475b794a5749274975492548254754295b742b674a5b795b4658465a5749574a564975475428451) = box30485_11_gram7_run0 :=
  box30485_11_gram7_run0_eq

def box30485_11_gram7 : Tree 12 := .close 28 0x8475879398428742754242b684a574a5b475b794a5749274975492548254754295b742b674a5b795b4658465a5749574a564975475428451
private theorem box30485_11_gram7_checked : box30485_11_gram7.checkToFrom row30485Orientation.signs (fun _ => false) box30485_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box30485_11_gram7_run (by decide +kernel)

private def box30485_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_11_gram6_right.bind (run row30485Orientation.signs 32 0x43b9b371314043b9b371314043b9b371314043b9b371314043b9b371314043b9b371314043b9b371314043b9b1757120b3a7715470626052a0415041716561a4ba64a1542154407275422150712042b621b684a5a375b465a574a5647062605240515041))).map Grid.toRows)
private def box30485_11_gram8_run0 : Option (Grid 12) := box30485_11_gram8_run0Rows.map Grid.ofRows
private theorem box30485_11_gram8_run0_eq : (box30485_11_gram6_right.bind (run row30485Orientation.signs 32 0x43b9b371314043b9b371314043b9b371314043b9b371314043b9b371314043b9b371314043b9b371314043b9b1757120b3a7715470626052a0415041716561a4ba64a1542154407275422150712042b621b684a5a375b465a574a5647062605240515041)) = box30485_11_gram8_run0 := by decide +kernel

private def box30485_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_11_gram8_run0.bind (run row30485Orientation.signs 18 0x43b9b371314043b9b371314043b9b371314043b9b371314043b9b371314043b9b3713140))).map Grid.toRows)
private def box30485_11_gram8_run32 : Option (Grid 12) := box30485_11_gram8_run32Rows.map Grid.ofRows
private theorem box30485_11_gram8_run32_eq : (box30485_11_gram8_run0.bind (run row30485Orientation.signs 18 0x43b9b371314043b9b371314043b9b371314043b9b371314043b9b371314043b9b3713140)) = box30485_11_gram8_run32 := by decide +kernel

private theorem box30485_11_gram8_run : box30485_11_gram6_right.bind (run row30485Orientation.signs 50 0x43b9b371314043b9b371314043b9b371314043b9b371314043b9b371314043b9b371314043b9b371314043b9b1757120b3a7715470626052a0415041716561a4ba64a1542154407275422150712042b621b684a5a375b465a574a5647062605240515041) = box30485_11_gram8_run32 :=
  run_from_eq row30485Orientation.signs 32 18 0x43b9b371314043b9b371314043b9b371314043b9b371314043b9b371314043b9b371314043b9b371314043b9b1757120b3a7715470626052a0415041716561a4ba64a1542154407275422150712042b621b684a5a375b465a574a5647062605240515041 box30485_11_gram8_run0_eq (box30485_11_gram8_run32_eq)

private def box30485_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_11_gram8_run32 0 0 5 6 (81737238712751) false).map Grid.toRows)
private def box30485_11_gram8_left : Option (Grid 12) := box30485_11_gram8_leftRows.map Grid.ofRows
private theorem box30485_11_gram8_left_eq : splitChild? row30485Orientation.signs box30485_11_gram8_run32 0 0 5 6 (81737238712751) false = box30485_11_gram8_left := by decide +kernel

private def box30485_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_11_gram8_run32 0 0 5 6 (81737238712751) true).map Grid.toRows)
private def box30485_11_gram8_right : Option (Grid 12) := box30485_11_gram8_rightRows.map Grid.ofRows
private theorem box30485_11_gram8_right_eq : splitChild? row30485Orientation.signs box30485_11_gram8_run32 0 0 5 6 (81737238712751) true = box30485_11_gram8_right := by decide +kernel

private def box30485_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_11_gram8_left.bind (run row30485Orientation.signs 32 0x4385846586a4537484738743874275428432547132407430712043b953a842b682b5a375b865b4658465216561a453743274a564a15471547062605275425471b37143717451504186a03140712043b9a0b7b497b175b794a574ba64a064715480734072b762b052874275427042b371405121503140712043b942b687b582b574a5b865b4658465b2652165a564706250626052b3713140))).map Grid.toRows)
private def box30485_11_gram9_run0 : Option (Grid 12) := box30485_11_gram9_run0Rows.map Grid.ofRows
private theorem box30485_11_gram9_run0_eq : (box30485_11_gram8_left.bind (run row30485Orientation.signs 32 0x4385846586a4537484738743874275428432547132407430712043b953a842b682b5a375b865b4658465216561a453743274a564a15471547062605275425471b37143717451504186a03140712043b9a0b7b497b175b794a574ba64a064715480734072b762b052874275427042b371405121503140712043b942b687b582b574a5b865b4658465b2652165a564706250626052b3713140)) = box30485_11_gram9_run0 := by decide +kernel

private def box30485_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_11_gram9_run0.bind (run row30485Orientation.signs 32 0x4385846586a4537484738743874275428432547132407430712043b953a842b682b5a375b865b4658465216561a453743274a564a15471547062605275425471b37143717451504186a03140712043b9a0b7b497b175b794))).map Grid.toRows)
private def box30485_11_gram9_run32 : Option (Grid 12) := box30485_11_gram9_run32Rows.map Grid.ofRows
private theorem box30485_11_gram9_run32_eq : (box30485_11_gram9_run0.bind (run row30485Orientation.signs 32 0x4385846586a4537484738743874275428432547132407430712043b953a842b682b5a375b865b4658465216561a453743274a564a15471547062605275425471b37143717451504186a03140712043b9a0b7b497b175b794)) = box30485_11_gram9_run32 := by decide +kernel

private def box30485_11_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_11_gram9_run32.bind (run row30485Orientation.signs 12 0x4385846586a4537484738743874275428432547132407430))).map Grid.toRows)
private def box30485_11_gram9_run64 : Option (Grid 12) := box30485_11_gram9_run64Rows.map Grid.ofRows
private theorem box30485_11_gram9_run64_eq : (box30485_11_gram9_run32.bind (run row30485Orientation.signs 12 0x4385846586a4537484738743874275428432547132407430)) = box30485_11_gram9_run64 := by decide +kernel

private theorem box30485_11_gram9_run : box30485_11_gram8_left.bind (run row30485Orientation.signs 76 0x4385846586a4537484738743874275428432547132407430712043b953a842b682b5a375b865b4658465216561a453743274a564a15471547062605275425471b37143717451504186a03140712043b9a0b7b497b175b794a574ba64a064715480734072b762b052874275427042b371405121503140712043b942b687b582b574a5b865b4658465b2652165a564706250626052b3713140) = box30485_11_gram9_run64 :=
  run_from_eq row30485Orientation.signs 32 44 0x4385846586a4537484738743874275428432547132407430712043b953a842b682b5a375b865b4658465216561a453743274a564a15471547062605275425471b37143717451504186a03140712043b9a0b7b497b175b794a574ba64a064715480734072b762b052874275427042b371405121503140712043b942b687b582b574a5b865b4658465b2652165a564706250626052b3713140 box30485_11_gram9_run0_eq (run_from_eq row30485Orientation.signs 32 12 0x4385846586a4537484738743874275428432547132407430712043b953a842b682b5a375b865b4658465216561a453743274a564a15471547062605275425471b37143717451504186a03140712043b9a0b7b497b175b794 box30485_11_gram9_run32_eq (box30485_11_gram9_run64_eq))

def box30485_11_gram9 : Tree 12 := .close 76 0x4385846586a4537484738743874275428432547132407430712043b953a842b682b5a375b865b4658465216561a453743274a564a15471547062605275425471b37143717451504186a03140712043b9a0b7b497b175b794a574ba64a064715480734072b762b052874275427042b371405121503140712043b942b687b582b574a5b865b4658465b2652165a564706250626052b3713140
private theorem box30485_11_gram9_checked : box30485_11_gram9.checkToFrom row30485Orientation.signs (fun _ => false) box30485_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box30485_11_gram9_run (by decide +kernel)

private def box30485_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_11_gram8_right.bind (run row30485Orientation.signs 32 0x327432545473745343527542534243b953a8b3a73274a3b943b9b7a942b6ba64a96496549652b3713140712074b943b995b7b49792b5b175b79495749274715421544072b76275427042b37174513140712092ba43b942b6b465b26521656154b3713140))).map Grid.toRows)
private def box30485_11_gram10_run0 : Option (Grid 12) := box30485_11_gram10_run0Rows.map Grid.ofRows
private theorem box30485_11_gram10_run0_eq : (box30485_11_gram8_right.bind (run row30485Orientation.signs 32 0x327432545473745343527542534243b953a8b3a73274a3b943b9b7a942b6ba64a96496549652b3713140712074b943b995b7b49792b5b175b79495749274715421544072b76275427042b37174513140712092ba43b942b6b465b26521656154b3713140)) = box30485_11_gram10_run0 := by decide +kernel

private def box30485_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_11_gram10_run0.bind (run row30485Orientation.signs 18 0x327432545473745343527542534243b953a8b3a73274a3b943b9b7a942b6ba64a9649654))).map Grid.toRows)
private def box30485_11_gram10_run32 : Option (Grid 12) := box30485_11_gram10_run32Rows.map Grid.ofRows
private theorem box30485_11_gram10_run32_eq : (box30485_11_gram10_run0.bind (run row30485Orientation.signs 18 0x327432545473745343527542534243b953a8b3a73274a3b943b9b7a942b6ba64a9649654)) = box30485_11_gram10_run32 := by decide +kernel

private theorem box30485_11_gram10_run : box30485_11_gram8_right.bind (run row30485Orientation.signs 50 0x327432545473745343527542534243b953a8b3a73274a3b943b9b7a942b6ba64a96496549652b3713140712074b943b995b7b49792b5b175b79495749274715421544072b76275427042b37174513140712092ba43b942b6b465b26521656154b3713140) = box30485_11_gram10_run32 :=
  run_from_eq row30485Orientation.signs 32 18 0x327432545473745343527542534243b953a8b3a73274a3b943b9b7a942b6ba64a96496549652b3713140712074b943b995b7b49792b5b175b79495749274715421544072b76275427042b37174513140712092ba43b942b6b465b26521656154b3713140 box30485_11_gram10_run0_eq (box30485_11_gram10_run32_eq)

def box30485_11_gram10 : Tree 12 := .close 50 0x327432545473745343527542534243b953a8b3a73274a3b943b9b7a942b6ba64a96496549652b3713140712074b943b995b7b49792b5b175b79495749274715421544072b76275427042b37174513140712092ba43b942b6b465b26521656154b3713140
private theorem box30485_11_gram10_checked : box30485_11_gram10.checkToFrom row30485Orientation.signs (fun _ => false) box30485_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box30485_11_gram10_run (by decide +kernel)

def box30485_11_gram8 : Tree 12 := .split 50 0x43b9b371314043b9b371314043b9b371314043b9b371314043b9b371314043b9b371314043b9b371314043b9b1757120b3a7715470626052a0415041716561a4ba64a1542154407275422150712042b621b684a5a375b465a574a5647062605240515041 5 6 (81737238712751) box30485_11_gram9 box30485_11_gram10
private theorem box30485_11_gram8_checked : box30485_11_gram8.checkToFrom row30485Orientation.signs (fun _ => false) box30485_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box30485_11_gram8_run box30485_11_gram8_left_eq box30485_11_gram8_right_eq box30485_11_gram9_checked box30485_11_gram10_checked

def box30485_11_gram6 : Tree 12 := .split 16 0xb86095b7b4979574927476544072b762b05242b6b465b2658165706550625061 4 5 (43526323011757) box30485_11_gram7 box30485_11_gram8
private theorem box30485_11_gram6_checked : box30485_11_gram6.checkToFrom row30485Orientation.signs (fun _ => false) box30485_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box30485_11_gram6_run box30485_11_gram6_left_eq box30485_11_gram6_right_eq box30485_11_gram7_checked box30485_11_gram8_checked

private def box30485_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_11_gram5_right.bind (run row30485Orientation.signs 32 0x84758754879398a284a284929742a29792b642b696b58295a964987398a296529842974287429542754274b9b2a995b754b7b497a29792b642b696b5b475b294a2749274a96484a274929652b742974295427542842092bab7a9b2a995b7b497a29792b642b696b5b47595749274ba64a964749240729652b7429742754270bab7a9b2a995b7b497a29792b642b696b5b47595749274ba64a964a0829652b742754295b7b49792b642b696b5b4759574a2749274a0544072b762b052754295b792b642b6b465b26570659574a564))).map Grid.toRows)
private def box30485_11_gram11_run0 : Option (Grid 12) := box30485_11_gram11_run0Rows.map Grid.ofRows
private theorem box30485_11_gram11_run0_eq : (box30485_11_gram5_right.bind (run row30485Orientation.signs 32 0x84758754879398a284a284929742a29792b642b696b58295a964987398a296529842974287429542754274b9b2a995b754b7b497a29792b642b696b5b475b294a2749274a96484a274929652b742974295427542842092bab7a9b2a995b7b497a29792b642b696b5b47595749274ba64a964749240729652b7429742754270bab7a9b2a995b7b497a29792b642b696b5b47595749274ba64a964a0829652b742754295b7b49792b642b696b5b4759574a2749274a0544072b762b052754295b792b642b6b465b26570659574a564)) = box30485_11_gram11_run0 := by decide +kernel

private def box30485_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_11_gram11_run0.bind (run row30485Orientation.signs 32 0x84758754879398a284a284929742a29792b642b696b58295a964987398a296529842974287429542754274b9b2a995b754b7b497a29792b642b696b5b475b294a2749274a96484a274929652b742974295427542842092bab7a9b2a995b7b497a29792b642b696b5b47595749274ba64a964749240729652b7429742754270bab7a9b2a995b7b497a29792b642b6))).map Grid.toRows)
private def box30485_11_gram11_run32 : Option (Grid 12) := box30485_11_gram11_run32Rows.map Grid.ofRows
private theorem box30485_11_gram11_run32_eq : (box30485_11_gram11_run0.bind (run row30485Orientation.signs 32 0x84758754879398a284a284929742a29792b642b696b58295a964987398a296529842974287429542754274b9b2a995b754b7b497a29792b642b696b5b475b294a2749274a96484a274929652b742974295427542842092bab7a9b2a995b7b497a29792b642b696b5b47595749274ba64a964749240729652b7429742754270bab7a9b2a995b7b497a29792b642b6)) = box30485_11_gram11_run32 := by decide +kernel

private def box30485_11_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_11_gram11_run32.bind (run row30485Orientation.signs 32 0x84758754879398a284a284929742a29792b642b696b58295a964987398a296529842974287429542754274b9b2a995b754b7b497a29792b642b696b5b475b294a2749274a96484a274929652b742))).map Grid.toRows)
private def box30485_11_gram11_run64 : Option (Grid 12) := box30485_11_gram11_run64Rows.map Grid.ofRows
private theorem box30485_11_gram11_run64_eq : (box30485_11_gram11_run32.bind (run row30485Orientation.signs 32 0x84758754879398a284a284929742a29792b642b696b58295a964987398a296529842974287429542754274b9b2a995b754b7b497a29792b642b696b5b475b294a2749274a96484a274929652b742)) = box30485_11_gram11_run64 := by decide +kernel

private def box30485_11_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_11_gram11_run64.bind (run row30485Orientation.signs 7 0x84758754879398a284a284929742))).map Grid.toRows)
private def box30485_11_gram11_run96 : Option (Grid 12) := box30485_11_gram11_run96Rows.map Grid.ofRows
private theorem box30485_11_gram11_run96_eq : (box30485_11_gram11_run64.bind (run row30485Orientation.signs 7 0x84758754879398a284a284929742)) = box30485_11_gram11_run96 := by decide +kernel

private theorem box30485_11_gram11_run : box30485_11_gram5_right.bind (run row30485Orientation.signs 103 0x84758754879398a284a284929742a29792b642b696b58295a964987398a296529842974287429542754274b9b2a995b754b7b497a29792b642b696b5b475b294a2749274a96484a274929652b742974295427542842092bab7a9b2a995b7b497a29792b642b696b5b47595749274ba64a964749240729652b7429742754270bab7a9b2a995b7b497a29792b642b696b5b47595749274ba64a964a0829652b742754295b7b49792b642b696b5b4759574a2749274a0544072b762b052754295b792b642b6b465b26570659574a564) = box30485_11_gram11_run96 :=
  run_from_eq row30485Orientation.signs 32 71 0x84758754879398a284a284929742a29792b642b696b58295a964987398a296529842974287429542754274b9b2a995b754b7b497a29792b642b696b5b475b294a2749274a96484a274929652b742974295427542842092bab7a9b2a995b7b497a29792b642b696b5b47595749274ba64a964749240729652b7429742754270bab7a9b2a995b7b497a29792b642b696b5b47595749274ba64a964a0829652b742754295b7b49792b642b696b5b4759574a2749274a0544072b762b052754295b792b642b6b465b26570659574a564 box30485_11_gram11_run0_eq (run_from_eq row30485Orientation.signs 32 39 0x84758754879398a284a284929742a29792b642b696b58295a964987398a296529842974287429542754274b9b2a995b754b7b497a29792b642b696b5b475b294a2749274a96484a274929652b742974295427542842092bab7a9b2a995b7b497a29792b642b696b5b47595749274ba64a964749240729652b7429742754270bab7a9b2a995b7b497a29792b642b6 box30485_11_gram11_run32_eq (run_from_eq row30485Orientation.signs 32 7 0x84758754879398a284a284929742a29792b642b696b58295a964987398a296529842974287429542754274b9b2a995b754b7b497a29792b642b696b5b475b294a2749274a96484a274929652b742 box30485_11_gram11_run64_eq (box30485_11_gram11_run96_eq)))

def box30485_11_gram11 : Tree 12 := .close 103 0x84758754879398a284a284929742a29792b642b696b58295a964987398a296529842974287429542754274b9b2a995b754b7b497a29792b642b696b5b475b294a2749274a96484a274929652b742974295427542842092bab7a9b2a995b7b497a29792b642b696b5b47595749274ba64a964749240729652b7429742754270bab7a9b2a995b7b497a29792b642b696b5b47595749274ba64a964a0829652b742754295b7b49792b642b696b5b4759574a2749274a0544072b762b052754295b792b642b6b465b26570659574a564
private theorem box30485_11_gram11_checked : box30485_11_gram11.checkToFrom row30485Orientation.signs (fun _ => false) box30485_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box30485_11_gram11_run (by decide +kernel)

def box30485_11_gram5 : Tree 12 := .split 6 0xb497b475b7a9b76296a77654 5 6 (92159868670749) box30485_11_gram6 box30485_11_gram11
private theorem box30485_11_gram5_checked : box30485_11_gram5.checkToFrom row30485Orientation.signs (fun _ => false) box30485_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box30485_11_gram5_run box30485_11_gram5_left_eq box30485_11_gram5_right_eq box30485_11_gram6_checked box30485_11_gram11_checked

private def box30485_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_11_gram4_right.bind (run row30485Orientation.signs 10 0xb7a9b76276502150705450414072705440515041))).map Grid.toRows)
private def box30485_11_gram12_run0 : Option (Grid 12) := box30485_11_gram12_run0Rows.map Grid.ofRows
private theorem box30485_11_gram12_run0_eq : (box30485_11_gram4_right.bind (run row30485Orientation.signs 10 0xb7a9b76276502150705450414072705440515041)) = box30485_11_gram12_run0 := by decide +kernel

private theorem box30485_11_gram12_run : box30485_11_gram4_right.bind (run row30485Orientation.signs 10 0xb7a9b76276502150705450414072705440515041) = box30485_11_gram12_run0 :=
  box30485_11_gram12_run0_eq

private def box30485_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_11_gram12_run0 0 0 5 6 (92159868670749) false).map Grid.toRows)
private def box30485_11_gram12_left : Option (Grid 12) := box30485_11_gram12_leftRows.map Grid.ofRows
private theorem box30485_11_gram12_left_eq : splitChild? row30485Orientation.signs box30485_11_gram12_run0 0 0 5 6 (92159868670749) false = box30485_11_gram12_left := by decide +kernel

private def box30485_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_11_gram12_run0 0 0 5 6 (92159868670749) true).map Grid.toRows)
private def box30485_11_gram12_right : Option (Grid 12) := box30485_11_gram12_rightRows.map Grid.ofRows
private theorem box30485_11_gram12_right_eq : splitChild? row30485Orientation.signs box30485_11_gram12_run0 0 0 5 6 (92159868670749) true = box30485_11_gram12_right := by decide +kernel

private def box30485_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_11_gram12_left.bind (run row30485Orientation.signs 16 0x724042b6b47540757054b76254717451405175417120b2652165706250626052))).map Grid.toRows)
private def box30485_11_gram13_run0 : Option (Grid 12) := box30485_11_gram13_run0Rows.map Grid.ofRows
private theorem box30485_11_gram13_run0_eq : (box30485_11_gram12_left.bind (run row30485Orientation.signs 16 0x724042b6b47540757054b76254717451405175417120b2652165706250626052)) = box30485_11_gram13_run0 := by decide +kernel

private theorem box30485_11_gram13_run : box30485_11_gram12_left.bind (run row30485Orientation.signs 16 0x724042b6b47540757054b76254717451405175417120b2652165706250626052) = box30485_11_gram13_run0 :=
  box30485_11_gram13_run0_eq

def box30485_11_gram13 : Tree 12 := .close 16 0x724042b6b47540757054b76254717451405175417120b2652165706250626052
private theorem box30485_11_gram13_checked : box30485_11_gram13.checkToFrom row30485Orientation.signs (fun _ => false) box30485_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box30485_11_gram13_run (by decide +kernel)

private def box30485_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_11_gram12_right.bind (run row30485Orientation.signs 32 0x50425071407175417120216565a4a57471547054407240525471745175415041712042b6b475216561a4a17471547054407254717451754150417120a1b742b6b47571547054407254717451754171baa154b7627120b2652165a564))).map Grid.toRows)
private def box30485_11_gram14_run0 : Option (Grid 12) := box30485_11_gram14_run0Rows.map Grid.ofRows
private theorem box30485_11_gram14_run0_eq : (box30485_11_gram12_right.bind (run row30485Orientation.signs 32 0x50425071407175417120216565a4a57471547054407240525471745175415041712042b6b475216561a4a17471547054407254717451754150417120a1b742b6b47571547054407254717451754171baa154b7627120b2652165a564)) = box30485_11_gram14_run0 := by decide +kernel

private def box30485_11_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_11_gram14_run0.bind (run row30485Orientation.signs 14 0x50425071407175417120216565a4a574715470544072405254717451))).map Grid.toRows)
private def box30485_11_gram14_run32 : Option (Grid 12) := box30485_11_gram14_run32Rows.map Grid.ofRows
private theorem box30485_11_gram14_run32_eq : (box30485_11_gram14_run0.bind (run row30485Orientation.signs 14 0x50425071407175417120216565a4a574715470544072405254717451)) = box30485_11_gram14_run32 := by decide +kernel

private theorem box30485_11_gram14_run : box30485_11_gram12_right.bind (run row30485Orientation.signs 46 0x50425071407175417120216565a4a57471547054407240525471745175415041712042b6b475216561a4a17471547054407254717451754150417120a1b742b6b47571547054407254717451754171baa154b7627120b2652165a564) = box30485_11_gram14_run32 :=
  run_from_eq row30485Orientation.signs 32 14 0x50425071407175417120216565a4a57471547054407240525471745175415041712042b6b475216561a4a17471547054407254717451754150417120a1b742b6b47571547054407254717451754171baa154b7627120b2652165a564 box30485_11_gram14_run0_eq (box30485_11_gram14_run32_eq)

def box30485_11_gram14 : Tree 12 := .close 46 0x50425071407175417120216565a4a57471547054407240525471745175415041712042b6b475216561a4a17471547054407254717451754150417120a1b742b6b47571547054407254717451754171baa154b7627120b2652165a564
private theorem box30485_11_gram14_checked : box30485_11_gram14.checkToFrom row30485Orientation.signs (fun _ => false) box30485_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box30485_11_gram14_run (by decide +kernel)

def box30485_11_gram12 : Tree 12 := .split 10 0xb7a9b76276502150705450414072705440515041 5 6 (92159868670749) box30485_11_gram13 box30485_11_gram14
private theorem box30485_11_gram12_checked : box30485_11_gram12.checkToFrom row30485Orientation.signs (fun _ => false) box30485_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box30485_11_gram12_run box30485_11_gram12_left_eq box30485_11_gram12_right_eq box30485_11_gram13_checked box30485_11_gram14_checked

def box30485_11_gram4 : Tree 12 := .split 1 0xb265 4 5 (61556675618417) box30485_11_gram5 box30485_11_gram12
private theorem box30485_11_gram4_checked : box30485_11_gram4.checkToFrom row30485Orientation.signs (fun _ => false) box30485_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box30485_11_gram4_run box30485_11_gram4_left_eq box30485_11_gram4_right_eq box30485_11_gram5_checked box30485_11_gram12_checked

def box30485_11_gram2 : Tree 12 := .split 0 0x0 5 6 (71314608754753) box30485_11_gram3 box30485_11_gram4
private theorem box30485_11_gram2_checked : box30485_11_gram2.checkToFrom row30485Orientation.signs (fun _ => false) box30485_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box30485_11_gram2_run box30485_11_gram2_left_eq box30485_11_gram2_right_eq box30485_11_gram3_checked box30485_11_gram4_checked

private def box30485_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_11_gram1_right.bind (run row30485Orientation.signs 6 0x704240517065507440515041))).map Grid.toRows)
private def box30485_11_gram15_run0 : Option (Grid 12) := box30485_11_gram15_run0Rows.map Grid.ofRows
private theorem box30485_11_gram15_run0_eq : (box30485_11_gram1_right.bind (run row30485Orientation.signs 6 0x704240517065507440515041)) = box30485_11_gram15_run0 := by decide +kernel

private theorem box30485_11_gram15_run : box30485_11_gram1_right.bind (run row30485Orientation.signs 6 0x704240517065507440515041) = box30485_11_gram15_run0 :=
  box30485_11_gram15_run0_eq

def box30485_11_gram15 : Tree 12 := .close 6 0x704240517065507440515041
private theorem box30485_11_gram15_checked : box30485_11_gram15.checkToFrom row30485Orientation.signs (fun _ => false) box30485_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box30485_11_gram15_run (by decide +kernel)

def box30485_11_gram1 : Tree 12 := .split 3 0x407270655062 4 5 (97617380831736) box30485_11_gram2 box30485_11_gram15
private theorem box30485_11_gram1_checked : box30485_11_gram1.checkToFrom row30485Orientation.signs (fun _ => false) box30485_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box30485_11_gram1_run box30485_11_gram1_left_eq box30485_11_gram1_right_eq box30485_11_gram2_checked box30485_11_gram15_checked

private def box30485_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_11_gram0_right.bind (run row30485Orientation.signs 5 0xb061408276a554615061))).map Grid.toRows)
private def box30485_11_gram16_run0 : Option (Grid 12) := box30485_11_gram16_run0Rows.map Grid.ofRows
private theorem box30485_11_gram16_run0_eq : (box30485_11_gram0_right.bind (run row30485Orientation.signs 5 0xb061408276a554615061)) = box30485_11_gram16_run0 := by decide +kernel

private theorem box30485_11_gram16_run : box30485_11_gram0_right.bind (run row30485Orientation.signs 5 0xb061408276a554615061) = box30485_11_gram16_run0 :=
  box30485_11_gram16_run0_eq

private def box30485_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_11_gram16_run0 0 0 4 5 (79941670300319) false).map Grid.toRows)
private def box30485_11_gram16_left : Option (Grid 12) := box30485_11_gram16_leftRows.map Grid.ofRows
private theorem box30485_11_gram16_left_eq : splitChild? row30485Orientation.signs box30485_11_gram16_run0 0 0 4 5 (79941670300319) false = box30485_11_gram16_left := by decide +kernel

private def box30485_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_11_gram16_run0 0 0 4 5 (79941670300319) true).map Grid.toRows)
private def box30485_11_gram16_right : Option (Grid 12) := box30485_11_gram16_rightRows.map Grid.ofRows
private theorem box30485_11_gram16_right_eq : splitChild? row30485Orientation.signs box30485_11_gram16_run0 0 0 4 5 (79941670300319) true = box30485_11_gram16_right := by decide +kernel

private def box30485_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_11_gram16_left.bind (run row30485Orientation.signs 3 0x508665a49654))).map Grid.toRows)
private def box30485_11_gram17_run0 : Option (Grid 12) := box30485_11_gram17_run0Rows.map Grid.ofRows
private theorem box30485_11_gram17_run0_eq : (box30485_11_gram16_left.bind (run row30485Orientation.signs 3 0x508665a49654)) = box30485_11_gram17_run0 := by decide +kernel

private theorem box30485_11_gram17_run : box30485_11_gram16_left.bind (run row30485Orientation.signs 3 0x508665a49654) = box30485_11_gram17_run0 :=
  box30485_11_gram17_run0_eq

private def box30485_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_11_gram17_run0 0 0 5 6 (140430699534063) false).map Grid.toRows)
private def box30485_11_gram17_left : Option (Grid 12) := box30485_11_gram17_leftRows.map Grid.ofRows
private theorem box30485_11_gram17_left_eq : splitChild? row30485Orientation.signs box30485_11_gram17_run0 0 0 5 6 (140430699534063) false = box30485_11_gram17_left := by decide +kernel

private def box30485_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_11_gram17_run0 0 0 5 6 (140430699534063) true).map Grid.toRows)
private def box30485_11_gram17_right : Option (Grid 12) := box30485_11_gram17_rightRows.map Grid.ofRows
private theorem box30485_11_gram17_right_eq : splitChild? row30485Orientation.signs box30485_11_gram17_run0 0 0 5 6 (140430699534063) true = box30485_11_gram17_right := by decide +kernel

private def box30485_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_11_gram17_left.bind (run row30485Orientation.signs 9 0x4072b762218095b621b6b265816570545062))).map Grid.toRows)
private def box30485_11_gram18_run0 : Option (Grid 12) := box30485_11_gram18_run0Rows.map Grid.ofRows
private theorem box30485_11_gram18_run0_eq : (box30485_11_gram17_left.bind (run row30485Orientation.signs 9 0x4072b762218095b621b6b265816570545062)) = box30485_11_gram18_run0 := by decide +kernel

private theorem box30485_11_gram18_run : box30485_11_gram17_left.bind (run row30485Orientation.signs 9 0x4072b762218095b621b6b265816570545062) = box30485_11_gram18_run0 :=
  box30485_11_gram18_run0_eq

private def box30485_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_11_gram18_run0 0 0 4 5 (52718820352708) false).map Grid.toRows)
private def box30485_11_gram18_left : Option (Grid 12) := box30485_11_gram18_leftRows.map Grid.ofRows
private theorem box30485_11_gram18_left_eq : splitChild? row30485Orientation.signs box30485_11_gram18_run0 0 0 4 5 (52718820352708) false = box30485_11_gram18_left := by decide +kernel

private def box30485_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_11_gram18_run0 0 0 4 5 (52718820352708) true).map Grid.toRows)
private def box30485_11_gram18_right : Option (Grid 12) := box30485_11_gram18_rightRows.map Grid.ofRows
private theorem box30485_11_gram18_right_eq : splitChild? row30485Orientation.signs box30485_11_gram18_run0 0 0 4 5 (52718820352708) true = box30485_11_gram18_right := by decide +kernel

private def box30485_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_11_gram18_left.bind (run row30485Orientation.signs 25 0xb29696b596a49574a9b295b27492754292baa2b9b2a9a297429795b692b696b59274a9649654925495ba96b59574a5647542))).map Grid.toRows)
private def box30485_11_gram19_run0 : Option (Grid 12) := box30485_11_gram19_run0Rows.map Grid.ofRows
private theorem box30485_11_gram19_run0_eq : (box30485_11_gram18_left.bind (run row30485Orientation.signs 25 0xb29696b596a49574a9b295b27492754292baa2b9b2a9a297429795b692b696b59274a9649654925495ba96b59574a5647542)) = box30485_11_gram19_run0 := by decide +kernel

private theorem box30485_11_gram19_run : box30485_11_gram18_left.bind (run row30485Orientation.signs 25 0xb29696b596a49574a9b295b27492754292baa2b9b2a9a297429795b692b696b59274a9649654925495ba96b59574a5647542) = box30485_11_gram19_run0 :=
  box30485_11_gram19_run0_eq

def box30485_11_gram19 : Tree 12 := .close 25 0xb29696b596a49574a9b295b27492754292baa2b9b2a9a297429795b692b696b59274a9649654925495ba96b59574a5647542
private theorem box30485_11_gram19_checked : box30485_11_gram19.checkToFrom row30485Orientation.signs (fun _ => false) box30485_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box30485_11_gram19_run (by decide +kernel)

private def box30485_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_11_gram18_right.bind (run row30485Orientation.signs 32 0x975454717541712074ba21bab7a9b2a9a9b795b7a1b7ba97b497a29721b6b175715470937562b7429742712092ba71ba90bab7a9b2a9b497a29742a6b794a154a054705476a2b4a2a072b7429742712092baa2b9b2a9b497a29792b6b7a59274a56496549254b452b05240515041))).map Grid.toRows)
private def box30485_11_gram20_run0 : Option (Grid 12) := box30485_11_gram20_run0Rows.map Grid.ofRows
private theorem box30485_11_gram20_run0_eq : (box30485_11_gram18_right.bind (run row30485Orientation.signs 32 0x975454717541712074ba21bab7a9b2a9a9b795b7a1b7ba97b497a29721b6b175715470937562b7429742712092ba71ba90bab7a9b2a9b497a29742a6b794a154a054705476a2b4a2a072b7429742712092baa2b9b2a9b497a29792b6b7a59274a56496549254b452b05240515041)) = box30485_11_gram20_run0 := by decide +kernel

private def box30485_11_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_11_gram20_run0.bind (run row30485Orientation.signs 23 0x975454717541712074ba21bab7a9b2a9a9b795b7a1b7ba97b497a29721b6b175715470937562b7429742712092ba))).map Grid.toRows)
private def box30485_11_gram20_run32 : Option (Grid 12) := box30485_11_gram20_run32Rows.map Grid.ofRows
private theorem box30485_11_gram20_run32_eq : (box30485_11_gram20_run0.bind (run row30485Orientation.signs 23 0x975454717541712074ba21bab7a9b2a9a9b795b7a1b7ba97b497a29721b6b175715470937562b7429742712092ba)) = box30485_11_gram20_run32 := by decide +kernel

private theorem box30485_11_gram20_run : box30485_11_gram18_right.bind (run row30485Orientation.signs 55 0x975454717541712074ba21bab7a9b2a9a9b795b7a1b7ba97b497a29721b6b175715470937562b7429742712092ba71ba90bab7a9b2a9b497a29742a6b794a154a054705476a2b4a2a072b7429742712092baa2b9b2a9b497a29792b6b7a59274a56496549254b452b05240515041) = box30485_11_gram20_run32 :=
  run_from_eq row30485Orientation.signs 32 23 0x975454717541712074ba21bab7a9b2a9a9b795b7a1b7ba97b497a29721b6b175715470937562b7429742712092ba71ba90bab7a9b2a9b497a29742a6b794a154a054705476a2b4a2a072b7429742712092baa2b9b2a9b497a29792b6b7a59274a56496549254b452b05240515041 box30485_11_gram20_run0_eq (box30485_11_gram20_run32_eq)

def box30485_11_gram20 : Tree 12 := .close 55 0x975454717541712074ba21bab7a9b2a9a9b795b7a1b7ba97b497a29721b6b175715470937562b7429742712092ba71ba90bab7a9b2a9b497a29742a6b794a154a054705476a2b4a2a072b7429742712092baa2b9b2a9b497a29792b6b7a59274a56496549254b452b05240515041
private theorem box30485_11_gram20_checked : box30485_11_gram20.checkToFrom row30485Orientation.signs (fun _ => false) box30485_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box30485_11_gram20_run (by decide +kernel)

def box30485_11_gram18 : Tree 12 := .split 9 0x4072b762218095b621b6b265816570545062 4 5 (52718820352708) box30485_11_gram19 box30485_11_gram20
private theorem box30485_11_gram18_checked : box30485_11_gram18.checkToFrom row30485Orientation.signs (fun _ => false) box30485_11_gram17_left = true :=
  Tree.checkToFrom_split_eq box30485_11_gram18_run box30485_11_gram18_left_eq box30485_11_gram18_right_eq box30485_11_gram19_checked box30485_11_gram20_checked

private def box30485_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_11_gram17_right.bind (run row30485Orientation.signs 3 0x806260525061))).map Grid.toRows)
private def box30485_11_gram21_run0 : Option (Grid 12) := box30485_11_gram21_run0Rows.map Grid.ofRows
private theorem box30485_11_gram21_run0_eq : (box30485_11_gram17_right.bind (run row30485Orientation.signs 3 0x806260525061)) = box30485_11_gram21_run0 := by decide +kernel

private theorem box30485_11_gram21_run : box30485_11_gram17_right.bind (run row30485Orientation.signs 3 0x806260525061) = box30485_11_gram21_run0 :=
  box30485_11_gram21_run0_eq

def box30485_11_gram21 : Tree 12 := .close 3 0x806260525061
private theorem box30485_11_gram21_checked : box30485_11_gram21.checkToFrom row30485Orientation.signs (fun _ => false) box30485_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box30485_11_gram21_run (by decide +kernel)

def box30485_11_gram17 : Tree 12 := .split 3 0x508665a49654 5 6 (140430699534063) box30485_11_gram18 box30485_11_gram21
private theorem box30485_11_gram17_checked : box30485_11_gram17.checkToFrom row30485Orientation.signs (fun _ => false) box30485_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box30485_11_gram17_run box30485_11_gram17_left_eq box30485_11_gram17_right_eq box30485_11_gram18_checked box30485_11_gram21_checked

private def box30485_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_11_gram16_right.bind (run row30485Orientation.signs 7 0x3074407370434382846570544051))).map Grid.toRows)
private def box30485_11_gram22_run0 : Option (Grid 12) := box30485_11_gram22_run0Rows.map Grid.ofRows
private theorem box30485_11_gram22_run0_eq : (box30485_11_gram16_right.bind (run row30485Orientation.signs 7 0x3074407370434382846570544051)) = box30485_11_gram22_run0 := by decide +kernel

private theorem box30485_11_gram22_run : box30485_11_gram16_right.bind (run row30485Orientation.signs 7 0x3074407370434382846570544051) = box30485_11_gram22_run0 :=
  box30485_11_gram22_run0_eq

def box30485_11_gram22 : Tree 12 := .close 7 0x3074407370434382846570544051
private theorem box30485_11_gram22_checked : box30485_11_gram22.checkToFrom row30485Orientation.signs (fun _ => false) box30485_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box30485_11_gram22_run (by decide +kernel)

def box30485_11_gram16 : Tree 12 := .split 5 0xb061408276a554615061 4 5 (79941670300319) box30485_11_gram17 box30485_11_gram22
private theorem box30485_11_gram16_checked : box30485_11_gram16.checkToFrom row30485Orientation.signs (fun _ => false) box30485_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box30485_11_gram16_run box30485_11_gram16_left_eq box30485_11_gram16_right_eq box30485_11_gram17_checked box30485_11_gram22_checked

def box30485_11_gram0 : Tree 12 := .split 2 0x54976082 5 6 (113005128586745) box30485_11_gram1 box30485_11_gram16
private theorem box30485_11_gram0_checked : box30485_11_gram0.checkToFrom row30485Orientation.signs (fun _ => false) box30485_11_start = true :=
  Tree.checkToFrom_split_eq box30485_11_gram0_run box30485_11_gram0_left_eq box30485_11_gram0_right_eq box30485_11_gram1_checked box30485_11_gram16_checked

def box30485_11 : CoherenceTree 12 := .box box30485_11_gram0

theorem box30485_11_checked : box30485_11.withAngles row30485Pattern row30485Orientation.signs row30485Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30485Pattern) (s := row30485Orientation.signs) (cuts := row30485Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box30485_11_gram0)
    box30485_11_start_eq box30485_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
