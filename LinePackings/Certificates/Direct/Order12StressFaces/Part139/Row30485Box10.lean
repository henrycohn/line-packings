module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30485 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30485_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30485Pattern row30485Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box30485_10_start : Option (Grid 12) := box30485_10_startRows.map Grid.ofRows
private theorem box30485_10_start_eq : (some (angleStart row30485Pattern row30485Cuts (207482242207841, 207851678114774))) = box30485_10_start := by decide +kernel

private def box30485_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_10_start.bind (run row30485Orientation.signs 5 0x31808160549760825082))).map Grid.toRows)
private def box30485_10_gram0_run0 : Option (Grid 12) := box30485_10_gram0_run0Rows.map Grid.ofRows
private theorem box30485_10_gram0_run0_eq : (box30485_10_start.bind (run row30485Orientation.signs 5 0x31808160549760825082)) = box30485_10_gram0_run0 := by decide +kernel

private theorem box30485_10_gram0_run : box30485_10_start.bind (run row30485Orientation.signs 5 0x31808160549760825082) = box30485_10_gram0_run0 :=
  box30485_10_gram0_run0_eq

private def box30485_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_10_gram0_run0 0 0 5 6 (113643772317862) false).map Grid.toRows)
private def box30485_10_gram0_left : Option (Grid 12) := box30485_10_gram0_leftRows.map Grid.ofRows
private theorem box30485_10_gram0_left_eq : splitChild? row30485Orientation.signs box30485_10_gram0_run0 0 0 5 6 (113643772317862) false = box30485_10_gram0_left := by decide +kernel

private def box30485_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_10_gram0_run0 0 0 5 6 (113643772317862) true).map Grid.toRows)
private def box30485_10_gram0_right : Option (Grid 12) := box30485_10_gram0_rightRows.map Grid.ofRows
private theorem box30485_10_gram0_right_eq : splitChild? row30485Orientation.signs box30485_10_gram0_run0 0 0 5 6 (113643772317862) true = box30485_10_gram0_right := by decide +kernel

private def box30485_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_10_gram0_left.bind (run row30485Orientation.signs 5 0x4072b265706550627652))).map Grid.toRows)
private def box30485_10_gram1_run0 : Option (Grid 12) := box30485_10_gram1_run0Rows.map Grid.ofRows
private theorem box30485_10_gram1_run0_eq : (box30485_10_gram0_left.bind (run row30485Orientation.signs 5 0x4072b265706550627652)) = box30485_10_gram1_run0 := by decide +kernel

private theorem box30485_10_gram1_run : box30485_10_gram0_left.bind (run row30485Orientation.signs 5 0x4072b265706550627652) = box30485_10_gram1_run0 :=
  box30485_10_gram1_run0_eq

private def box30485_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_10_gram1_run0 0 0 4 5 (98148889505491) false).map Grid.toRows)
private def box30485_10_gram1_left : Option (Grid 12) := box30485_10_gram1_leftRows.map Grid.ofRows
private theorem box30485_10_gram1_left_eq : splitChild? row30485Orientation.signs box30485_10_gram1_run0 0 0 4 5 (98148889505491) false = box30485_10_gram1_left := by decide +kernel

private def box30485_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_10_gram1_run0 0 0 4 5 (98148889505491) true).map Grid.toRows)
private def box30485_10_gram1_right : Option (Grid 12) := box30485_10_gram1_rightRows.map Grid.ofRows
private theorem box30485_10_gram1_right_eq : splitChild? row30485Orientation.signs box30485_10_gram1_run0 0 0 4 5 (98148889505491) true = box30485_10_gram1_right := by decide +kernel

private theorem box30485_10_gram2_run : box30485_10_gram1_left.bind (run row30485Orientation.signs 0 0x0) = box30485_10_gram1_left :=
  run_from_zero row30485Orientation.signs 0 box30485_10_gram1_left

private def box30485_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_10_gram1_left 0 0 5 6 (71120976359102) false).map Grid.toRows)
private def box30485_10_gram2_left : Option (Grid 12) := box30485_10_gram2_leftRows.map Grid.ofRows
private theorem box30485_10_gram2_left_eq : splitChild? row30485Orientation.signs box30485_10_gram1_left 0 0 5 6 (71120976359102) false = box30485_10_gram2_left := by decide +kernel

private def box30485_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_10_gram1_left 0 0 5 6 (71120976359102) true).map Grid.toRows)
private def box30485_10_gram2_right : Option (Grid 12) := box30485_10_gram2_rightRows.map Grid.ofRows
private theorem box30485_10_gram2_right_eq : splitChild? row30485Orientation.signs box30485_10_gram1_left 0 0 5 6 (71120976359102) true = box30485_10_gram2_right := by decide +kernel

private def box30485_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_10_gram2_left.bind (run row30485Orientation.signs 32 0x319797a6318663959675917561758165716561a495749174a9649654865465b284a15471637053608160316076207520712095b7a1b763a774a6a375b175b2658165716571a4a16465b2b7627062a1b071b02160615021507620a0b796a7a0b5b765b265b0657065a564b76250627652b05260525061))).map Grid.toRows)
private def box30485_10_gram3_run0 : Option (Grid 12) := box30485_10_gram3_run0Rows.map Grid.ofRows
private theorem box30485_10_gram3_run0_eq : (box30485_10_gram2_left.bind (run row30485Orientation.signs 32 0x319797a6318663959675917561758165716561a495749174a9649654865465b284a15471637053608160316076207520712095b7a1b763a774a6a375b175b2658165716571a4a16465b2b7627062a1b071b02160615021507620a0b796a7a0b5b765b265b0657065a564b76250627652b05260525061)) = box30485_10_gram3_run0 := by decide +kernel

private def box30485_10_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_10_gram3_run0.bind (run row30485Orientation.signs 27 0x319797a6318663959675917561758165716561a495749174a9649654865465b284a15471637053608160316076207520712095b7a1b7))).map Grid.toRows)
private def box30485_10_gram3_run32 : Option (Grid 12) := box30485_10_gram3_run32Rows.map Grid.ofRows
private theorem box30485_10_gram3_run32_eq : (box30485_10_gram3_run0.bind (run row30485Orientation.signs 27 0x319797a6318663959675917561758165716561a495749174a9649654865465b284a15471637053608160316076207520712095b7a1b7)) = box30485_10_gram3_run32 := by decide +kernel

private theorem box30485_10_gram3_run : box30485_10_gram2_left.bind (run row30485Orientation.signs 59 0x319797a6318663959675917561758165716561a495749174a9649654865465b284a15471637053608160316076207520712095b7a1b763a774a6a375b175b2658165716571a4a16465b2b7627062a1b071b02160615021507620a0b796a7a0b5b765b265b0657065a564b76250627652b05260525061) = box30485_10_gram3_run32 :=
  run_from_eq row30485Orientation.signs 32 27 0x319797a6318663959675917561758165716561a495749174a9649654865465b284a15471637053608160316076207520712095b7a1b763a774a6a375b175b2658165716571a4a16465b2b7627062a1b071b02160615021507620a0b796a7a0b5b765b265b0657065a564b76250627652b05260525061 box30485_10_gram3_run0_eq (box30485_10_gram3_run32_eq)

def box30485_10_gram3 : Tree 12 := .close 59 0x319797a6318663959675917561758165716561a495749174a9649654865465b284a15471637053608160316076207520712095b7a1b763a774a6a375b175b2658165716571a4a16465b2b7627062a1b071b02160615021507620a0b796a7a0b5b765b265b0657065a564b76250627652b05260525061
private theorem box30485_10_gram3_checked : box30485_10_gram3.checkToFrom row30485Orientation.signs (fun _ => false) box30485_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box30485_10_gram3_run (by decide +kernel)

private def box30485_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_10_gram2_right.bind (run row30485Orientation.signs 1 0xb265))).map Grid.toRows)
private def box30485_10_gram4_run0 : Option (Grid 12) := box30485_10_gram4_run0Rows.map Grid.ofRows
private theorem box30485_10_gram4_run0_eq : (box30485_10_gram2_right.bind (run row30485Orientation.signs 1 0xb265)) = box30485_10_gram4_run0 := by decide +kernel

private theorem box30485_10_gram4_run : box30485_10_gram2_right.bind (run row30485Orientation.signs 1 0xb265) = box30485_10_gram4_run0 :=
  box30485_10_gram4_run0_eq

private def box30485_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_10_gram4_run0 0 0 4 5 (61277304184870) false).map Grid.toRows)
private def box30485_10_gram4_left : Option (Grid 12) := box30485_10_gram4_leftRows.map Grid.ofRows
private theorem box30485_10_gram4_left_eq : splitChild? row30485Orientation.signs box30485_10_gram4_run0 0 0 4 5 (61277304184870) false = box30485_10_gram4_left := by decide +kernel

private def box30485_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_10_gram4_run0 0 0 4 5 (61277304184870) true).map Grid.toRows)
private def box30485_10_gram4_right : Option (Grid 12) := box30485_10_gram4_rightRows.map Grid.ofRows
private theorem box30485_10_gram4_right_eq : splitChild? row30485Orientation.signs box30485_10_gram4_run0 0 0 4 5 (61277304184870) true = box30485_10_gram4_right := by decide +kernel

private theorem box30485_10_gram5_run : box30485_10_gram4_left.bind (run row30485Orientation.signs 0 0x0) = box30485_10_gram4_left :=
  run_from_zero row30485Orientation.signs 0 box30485_10_gram4_left

private def box30485_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_10_gram4_left 0 0 5 6 (92382374338482) false).map Grid.toRows)
private def box30485_10_gram5_left : Option (Grid 12) := box30485_10_gram5_leftRows.map Grid.ofRows
private theorem box30485_10_gram5_left_eq : splitChild? row30485Orientation.signs box30485_10_gram4_left 0 0 5 6 (92382374338482) false = box30485_10_gram5_left := by decide +kernel

private def box30485_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_10_gram4_left 0 0 5 6 (92382374338482) true).map Grid.toRows)
private def box30485_10_gram5_right : Option (Grid 12) := box30485_10_gram5_rightRows.map Grid.ofRows
private theorem box30485_10_gram5_right_eq : splitChild? row30485Orientation.signs box30485_10_gram4_left 0 0 5 6 (92382374338482) true = box30485_10_gram5_right := by decide +kernel

private def box30485_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_10_gram5_left.bind (run row30485Orientation.signs 17 0x95b795749274925440727542b7a942b6b465b497b475b762b2658165706576545062))).map Grid.toRows)
private def box30485_10_gram6_run0 : Option (Grid 12) := box30485_10_gram6_run0Rows.map Grid.ofRows
private theorem box30485_10_gram6_run0_eq : (box30485_10_gram5_left.bind (run row30485Orientation.signs 17 0x95b795749274925440727542b7a942b6b465b497b475b762b2658165706576545062)) = box30485_10_gram6_run0 := by decide +kernel

private theorem box30485_10_gram6_run : box30485_10_gram5_left.bind (run row30485Orientation.signs 17 0x95b795749274925440727542b7a942b6b465b497b475b762b2658165706576545062) = box30485_10_gram6_run0 :=
  box30485_10_gram6_run0_eq

private def box30485_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_10_gram6_run0 0 0 4 5 (42841511524560) false).map Grid.toRows)
private def box30485_10_gram6_left : Option (Grid 12) := box30485_10_gram6_leftRows.map Grid.ofRows
private theorem box30485_10_gram6_left_eq : splitChild? row30485Orientation.signs box30485_10_gram6_run0 0 0 4 5 (42841511524560) false = box30485_10_gram6_left := by decide +kernel

private def box30485_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_10_gram6_run0 0 0 4 5 (42841511524560) true).map Grid.toRows)
private def box30485_10_gram6_right : Option (Grid 12) := box30485_10_gram6_rightRows.map Grid.ofRows
private theorem box30485_10_gram6_right_eq : splitChild? row30485Orientation.signs box30485_10_gram6_run0 0 0 4 5 (42841511524560) true = box30485_10_gram6_right := by decide +kernel

private def box30485_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_10_gram6_left.bind (run row30485Orientation.signs 15 0x847587548793987398428742754242b67495b46584659754925475428451))).map Grid.toRows)
private def box30485_10_gram7_run0 : Option (Grid 12) := box30485_10_gram7_run0Rows.map Grid.ofRows
private theorem box30485_10_gram7_run0_eq : (box30485_10_gram6_left.bind (run row30485Orientation.signs 15 0x847587548793987398428742754242b67495b46584659754925475428451)) = box30485_10_gram7_run0 := by decide +kernel

private theorem box30485_10_gram7_run : box30485_10_gram6_left.bind (run row30485Orientation.signs 15 0x847587548793987398428742754242b67495b46584659754925475428451) = box30485_10_gram7_run0 :=
  box30485_10_gram7_run0_eq

def box30485_10_gram7 : Tree 12 := .close 15 0x847587548793987398428742754242b67495b46584659754925475428451
private theorem box30485_10_gram7_checked : box30485_10_gram7.checkToFrom row30485Orientation.signs (fun _ => false) box30485_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box30485_10_gram7_run (by decide +kernel)

private def box30485_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_10_gram6_right.bind (run row30485Orientation.signs 32 0xa3b943b953a895b74375b17561a492746354a15471547542b37131407430a3b943b9b7a953a84375a574a964965471547542b37131407430a3b943b995b796a74375b371314043b953a8a3b9b371314043b9b7a9a9649654925471547542b37163717451314043b995b796a7b175a9649654635471547542b37174513140712043b9b7a995b796a7b175a9649654b371215031407120b7a995b796a74395b175a964965471547062605250417120b7a995b796a7ba64a96421544072706260527542215043b9b7a953a896a7b3a742b6a375b465ba64a964a5649654765440515041))).map Grid.toRows)
private def box30485_10_gram8_run0 : Option (Grid 12) := box30485_10_gram8_run0Rows.map Grid.ofRows
private theorem box30485_10_gram8_run0_eq : (box30485_10_gram6_right.bind (run row30485Orientation.signs 32 0xa3b943b953a895b74375b17561a492746354a15471547542b37131407430a3b943b9b7a953a84375a574a964965471547542b37131407430a3b943b995b796a74375b371314043b953a8a3b9b371314043b9b7a9a9649654925471547542b37163717451314043b995b796a7b175a9649654635471547542b37174513140712043b9b7a995b796a7b175a9649654b371215031407120b7a995b796a74395b175a964965471547062605250417120b7a995b796a7ba64a96421544072706260527542215043b9b7a953a896a7b3a742b6a375b465ba64a964a5649654765440515041)) = box30485_10_gram8_run0 := by decide +kernel

private def box30485_10_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_10_gram8_run0.bind (run row30485Orientation.signs 32 0xa3b943b953a895b74375b17561a492746354a15471547542b37131407430a3b943b9b7a953a84375a574a964965471547542b37131407430a3b943b995b796a74375b371314043b953a8a3b9b371314043b9b7a9a9649654925471547542b37163717451314043b995b796a7b175a9649654635471547542b37174513140712043b9b7a995b796a7b175a9649654b371215031407120b7a995b796a74395b175a964))).map Grid.toRows)
private def box30485_10_gram8_run32 : Option (Grid 12) := box30485_10_gram8_run32Rows.map Grid.ofRows
private theorem box30485_10_gram8_run32_eq : (box30485_10_gram8_run0.bind (run row30485Orientation.signs 32 0xa3b943b953a895b74375b17561a492746354a15471547542b37131407430a3b943b9b7a953a84375a574a964965471547542b37131407430a3b943b995b796a74375b371314043b953a8a3b9b371314043b9b7a9a9649654925471547542b37163717451314043b995b796a7b175a9649654635471547542b37174513140712043b9b7a995b796a7b175a9649654b371215031407120b7a995b796a74395b175a964)) = box30485_10_gram8_run32 := by decide +kernel

private def box30485_10_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_10_gram8_run32.bind (run row30485Orientation.signs 32 0xa3b943b953a895b74375b17561a492746354a15471547542b37131407430a3b943b9b7a953a84375a574a964965471547542b37131407430a3b943b995b796a74375b371314043b953a8a3b9b371314043b9b7a9a9649654925471547542b3716371))).map Grid.toRows)
private def box30485_10_gram8_run64 : Option (Grid 12) := box30485_10_gram8_run64Rows.map Grid.ofRows
private theorem box30485_10_gram8_run64_eq : (box30485_10_gram8_run32.bind (run row30485Orientation.signs 32 0xa3b943b953a895b74375b17561a492746354a15471547542b37131407430a3b943b9b7a953a84375a574a964965471547542b37131407430a3b943b995b796a74375b371314043b953a8a3b9b371314043b9b7a9a9649654925471547542b3716371)) = box30485_10_gram8_run64 := by decide +kernel

private def box30485_10_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_10_gram8_run64.bind (run row30485Orientation.signs 17 0xa3b943b953a895b74375b17561a492746354a15471547542b37131407430a3b943b9))).map Grid.toRows)
private def box30485_10_gram8_run96 : Option (Grid 12) := box30485_10_gram8_run96Rows.map Grid.ofRows
private theorem box30485_10_gram8_run96_eq : (box30485_10_gram8_run64.bind (run row30485Orientation.signs 17 0xa3b943b953a895b74375b17561a492746354a15471547542b37131407430a3b943b9)) = box30485_10_gram8_run96 := by decide +kernel

private theorem box30485_10_gram8_run : box30485_10_gram6_right.bind (run row30485Orientation.signs 113 0xa3b943b953a895b74375b17561a492746354a15471547542b37131407430a3b943b9b7a953a84375a574a964965471547542b37131407430a3b943b995b796a74375b371314043b953a8a3b9b371314043b9b7a9a9649654925471547542b37163717451314043b995b796a7b175a9649654635471547542b37174513140712043b9b7a995b796a7b175a9649654b371215031407120b7a995b796a74395b175a964965471547062605250417120b7a995b796a7ba64a96421544072706260527542215043b9b7a953a896a7b3a742b6a375b465ba64a964a5649654765440515041) = box30485_10_gram8_run96 :=
  run_from_eq row30485Orientation.signs 32 81 0xa3b943b953a895b74375b17561a492746354a15471547542b37131407430a3b943b9b7a953a84375a574a964965471547542b37131407430a3b943b995b796a74375b371314043b953a8a3b9b371314043b9b7a9a9649654925471547542b37163717451314043b995b796a7b175a9649654635471547542b37174513140712043b9b7a995b796a7b175a9649654b371215031407120b7a995b796a74395b175a964965471547062605250417120b7a995b796a7ba64a96421544072706260527542215043b9b7a953a896a7b3a742b6a375b465ba64a964a5649654765440515041 box30485_10_gram8_run0_eq (run_from_eq row30485Orientation.signs 32 49 0xa3b943b953a895b74375b17561a492746354a15471547542b37131407430a3b943b9b7a953a84375a574a964965471547542b37131407430a3b943b995b796a74375b371314043b953a8a3b9b371314043b9b7a9a9649654925471547542b37163717451314043b995b796a7b175a9649654635471547542b37174513140712043b9b7a995b796a7b175a9649654b371215031407120b7a995b796a74395b175a964 box30485_10_gram8_run32_eq (run_from_eq row30485Orientation.signs 32 17 0xa3b943b953a895b74375b17561a492746354a15471547542b37131407430a3b943b9b7a953a84375a574a964965471547542b37131407430a3b943b995b796a74375b371314043b953a8a3b9b371314043b9b7a9a9649654925471547542b3716371 box30485_10_gram8_run64_eq (box30485_10_gram8_run96_eq)))

private def box30485_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_10_gram8_run96 0 0 5 6 (81751675348792) false).map Grid.toRows)
private def box30485_10_gram8_left : Option (Grid 12) := box30485_10_gram8_leftRows.map Grid.ofRows
private theorem box30485_10_gram8_left_eq : splitChild? row30485Orientation.signs box30485_10_gram8_run96 0 0 5 6 (81751675348792) false = box30485_10_gram8_left := by decide +kernel

private def box30485_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_10_gram8_run96 0 0 5 6 (81751675348792) true).map Grid.toRows)
private def box30485_10_gram8_right : Option (Grid 12) := box30485_10_gram8_rightRows.map Grid.ofRows
private theorem box30485_10_gram8_right_eq : splitChild? row30485Orientation.signs box30485_10_gram8_run96 0 0 5 6 (81751675348792) true = box30485_10_gram8_right := by decide +kernel

private def box30485_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_10_gram8_left.bind (run row30485Orientation.signs 30 0x7543754254717430712043b953a8b3754375537474534072b762754240512150a3b943b953a842b674a5b465b2652165a964a5649654706250626052))).map Grid.toRows)
private def box30485_10_gram9_run0 : Option (Grid 12) := box30485_10_gram9_run0Rows.map Grid.ofRows
private theorem box30485_10_gram9_run0_eq : (box30485_10_gram8_left.bind (run row30485Orientation.signs 30 0x7543754254717430712043b953a8b3754375537474534072b762754240512150a3b943b953a842b674a5b465b2652165a964a5649654706250626052)) = box30485_10_gram9_run0 := by decide +kernel

private theorem box30485_10_gram9_run : box30485_10_gram8_left.bind (run row30485Orientation.signs 30 0x7543754254717430712043b953a8b3754375537474534072b762754240512150a3b943b953a842b674a5b465b2652165a964a5649654706250626052) = box30485_10_gram9_run0 :=
  box30485_10_gram9_run0_eq

def box30485_10_gram9 : Tree 12 := .close 30 0x7543754254717430712043b953a8b3754375537474534072b762754240512150a3b943b953a842b674a5b465b2652165a964a5649654706250626052
private theorem box30485_10_gram9_checked : box30485_10_gram9.checkToFrom row30485Orientation.signs (fun _ => false) box30485_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box30485_10_gram9_run (by decide +kernel)

private def box30485_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_10_gram8_right.bind (run row30485Orientation.signs 32 0x32a8a397a29792b696b582b5b895a385b86595743274a96497549654b85398539753965275425342b391b37174b943b953a895b791b7b3a74375b175b79495749274327491743174ba64b7629742754274307120a3b943b953a892b642b696b54375b465b26521659574a964965496527542b37131607430))).map Grid.toRows)
private def box30485_10_gram10_run0 : Option (Grid 12) := box30485_10_gram10_run0Rows.map Grid.ofRows
private theorem box30485_10_gram10_run0_eq : (box30485_10_gram8_right.bind (run row30485Orientation.signs 32 0x32a8a397a29792b696b582b5b895a385b86595743274a96497549654b85398539753965275425342b391b37174b943b953a895b791b7b3a74375b175b79495749274327491743174ba64b7629742754274307120a3b943b953a892b642b696b54375b465b26521659574a964965496527542b37131607430)) = box30485_10_gram10_run0 := by decide +kernel

private def box30485_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_10_gram10_run0.bind (run row30485Orientation.signs 28 0x32a8a397a29792b696b582b5b895a385b86595743274a96497549654b85398539753965275425342b391b37174b943b953a895b791b7b3a7))).map Grid.toRows)
private def box30485_10_gram10_run32 : Option (Grid 12) := box30485_10_gram10_run32Rows.map Grid.ofRows
private theorem box30485_10_gram10_run32_eq : (box30485_10_gram10_run0.bind (run row30485Orientation.signs 28 0x32a8a397a29792b696b582b5b895a385b86595743274a96497549654b85398539753965275425342b391b37174b943b953a895b791b7b3a7)) = box30485_10_gram10_run32 := by decide +kernel

private theorem box30485_10_gram10_run : box30485_10_gram8_right.bind (run row30485Orientation.signs 60 0x32a8a397a29792b696b582b5b895a385b86595743274a96497549654b85398539753965275425342b391b37174b943b953a895b791b7b3a74375b175b79495749274327491743174ba64b7629742754274307120a3b943b953a892b642b696b54375b465b26521659574a964965496527542b37131607430) = box30485_10_gram10_run32 :=
  run_from_eq row30485Orientation.signs 32 28 0x32a8a397a29792b696b582b5b895a385b86595743274a96497549654b85398539753965275425342b391b37174b943b953a895b791b7b3a74375b175b79495749274327491743174ba64b7629742754274307120a3b943b953a892b642b696b54375b465b26521659574a964965496527542b37131607430 box30485_10_gram10_run0_eq (box30485_10_gram10_run32_eq)

def box30485_10_gram10 : Tree 12 := .close 60 0x32a8a397a29792b696b582b5b895a385b86595743274a96497549654b85398539753965275425342b391b37174b943b953a895b791b7b3a74375b175b79495749274327491743174ba64b7629742754274307120a3b943b953a892b642b696b54375b465b26521659574a964965496527542b37131607430
private theorem box30485_10_gram10_checked : box30485_10_gram10.checkToFrom row30485Orientation.signs (fun _ => false) box30485_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box30485_10_gram10_run (by decide +kernel)

def box30485_10_gram8 : Tree 12 := .split 113 0xa3b943b953a895b74375b17561a492746354a15471547542b37131407430a3b943b9b7a953a84375a574a964965471547542b37131407430a3b943b995b796a74375b371314043b953a8a3b9b371314043b9b7a9a9649654925471547542b37163717451314043b995b796a7b175a9649654635471547542b37174513140712043b9b7a995b796a7b175a9649654b371215031407120b7a995b796a74395b175a964965471547062605250417120b7a995b796a7ba64a96421544072706260527542215043b9b7a953a896a7b3a742b6a375b465ba64a964a5649654765440515041 5 6 (81751675348792) box30485_10_gram9 box30485_10_gram10
private theorem box30485_10_gram8_checked : box30485_10_gram8.checkToFrom row30485Orientation.signs (fun _ => false) box30485_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box30485_10_gram8_run box30485_10_gram8_left_eq box30485_10_gram8_right_eq box30485_10_gram9_checked box30485_10_gram10_checked

def box30485_10_gram6 : Tree 12 := .split 17 0x95b795749274925440727542b7a942b6b465b497b475b762b2658165706576545062 4 5 (42841511524560) box30485_10_gram7 box30485_10_gram8
private theorem box30485_10_gram6_checked : box30485_10_gram6.checkToFrom row30485Orientation.signs (fun _ => false) box30485_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box30485_10_gram6_run box30485_10_gram6_left_eq box30485_10_gram6_right_eq box30485_10_gram7_checked box30485_10_gram8_checked

private def box30485_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_10_gram5_right.bind (run row30485Orientation.signs 32 0x52b6b29696b5957492747592749296529742954295b792b642b696b5b795b2959574927497549652b742754274b995b7b49742b692b5b47592749254b742754295b7b49742b6b47595747562b7a9b762b2657654))).map Grid.toRows)
private def box30485_10_gram11_run0 : Option (Grid 12) := box30485_10_gram11_run0Rows.map Grid.ofRows
private theorem box30485_10_gram11_run0_eq : (box30485_10_gram5_right.bind (run row30485Orientation.signs 32 0x52b6b29696b5957492747592749296529742954295b792b642b696b5b795b2959574927497549652b742754274b995b7b49742b692b5b47592749254b742754295b7b49742b6b47595747562b7a9b762b2657654)) = box30485_10_gram11_run0 := by decide +kernel

private def box30485_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_10_gram11_run0.bind (run row30485Orientation.signs 10 0x52b6b29696b59574927475927492965297429542))).map Grid.toRows)
private def box30485_10_gram11_run32 : Option (Grid 12) := box30485_10_gram11_run32Rows.map Grid.ofRows
private theorem box30485_10_gram11_run32_eq : (box30485_10_gram11_run0.bind (run row30485Orientation.signs 10 0x52b6b29696b59574927475927492965297429542)) = box30485_10_gram11_run32 := by decide +kernel

private theorem box30485_10_gram11_run : box30485_10_gram5_right.bind (run row30485Orientation.signs 42 0x52b6b29696b5957492747592749296529742954295b792b642b696b5b795b2959574927497549652b742754274b995b7b49742b692b5b47592749254b742754295b7b49742b6b47595747562b7a9b762b2657654) = box30485_10_gram11_run32 :=
  run_from_eq row30485Orientation.signs 32 10 0x52b6b29696b5957492747592749296529742954295b792b642b696b5b795b2959574927497549652b742754274b995b7b49742b692b5b47592749254b742754295b7b49742b6b47595747562b7a9b762b2657654 box30485_10_gram11_run0_eq (box30485_10_gram11_run32_eq)

def box30485_10_gram11 : Tree 12 := .close 42 0x52b6b29696b5957492747592749296529742954295b792b642b696b5b795b2959574927497549652b742754274b995b7b49742b692b5b47592749254b742754295b7b49742b6b47595747562b7a9b762b2657654
private theorem box30485_10_gram11_checked : box30485_10_gram11.checkToFrom row30485Orientation.signs (fun _ => false) box30485_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box30485_10_gram11_run (by decide +kernel)

def box30485_10_gram5 : Tree 12 := .split 0 0x0 5 6 (92382374338482) box30485_10_gram6 box30485_10_gram11
private theorem box30485_10_gram5_checked : box30485_10_gram5.checkToFrom row30485Orientation.signs (fun _ => false) box30485_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box30485_10_gram5_run box30485_10_gram5_left_eq box30485_10_gram5_right_eq box30485_10_gram6_checked box30485_10_gram11_checked

private def box30485_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_10_gram4_right.bind (run row30485Orientation.signs 13 0xb7a9b76270622160765021507054605250414072705440515041))).map Grid.toRows)
private def box30485_10_gram12_run0 : Option (Grid 12) := box30485_10_gram12_run0Rows.map Grid.ofRows
private theorem box30485_10_gram12_run0_eq : (box30485_10_gram4_right.bind (run row30485Orientation.signs 13 0xb7a9b76270622160765021507054605250414072705440515041)) = box30485_10_gram12_run0 := by decide +kernel

private theorem box30485_10_gram12_run : box30485_10_gram4_right.bind (run row30485Orientation.signs 13 0xb7a9b76270622160765021507054605250414072705440515041) = box30485_10_gram12_run0 :=
  box30485_10_gram12_run0_eq

private def box30485_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_10_gram12_run0 0 0 5 6 (92382374338482) false).map Grid.toRows)
private def box30485_10_gram12_left : Option (Grid 12) := box30485_10_gram12_leftRows.map Grid.ofRows
private theorem box30485_10_gram12_left_eq : splitChild? row30485Orientation.signs box30485_10_gram12_run0 0 0 5 6 (92382374338482) false = box30485_10_gram12_left := by decide +kernel

private def box30485_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_10_gram12_run0 0 0 5 6 (92382374338482) true).map Grid.toRows)
private def box30485_10_gram12_right : Option (Grid 12) := box30485_10_gram12_rightRows.map Grid.ofRows
private theorem box30485_10_gram12_right_eq : splitChild? row30485Orientation.signs box30485_10_gram12_run0 0 0 5 6 (92382374338482) true = box30485_10_gram12_right := by decide +kernel

private def box30485_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_10_gram12_left.bind (run row30485Orientation.signs 16 0x5074705440725471745140517541504171202165407270625062605274517120))).map Grid.toRows)
private def box30485_10_gram13_run0 : Option (Grid 12) := box30485_10_gram13_run0Rows.map Grid.ofRows
private theorem box30485_10_gram13_run0_eq : (box30485_10_gram12_left.bind (run row30485Orientation.signs 16 0x5074705440725471745140517541504171202165407270625062605274517120)) = box30485_10_gram13_run0 := by decide +kernel

private theorem box30485_10_gram13_run : box30485_10_gram12_left.bind (run row30485Orientation.signs 16 0x5074705440725471745140517541504171202165407270625062605274517120) = box30485_10_gram13_run0 :=
  box30485_10_gram13_run0_eq

def box30485_10_gram13 : Tree 12 := .close 16 0x5074705440725471745140517541504171202165407270625062605274517120
private theorem box30485_10_gram13_checked : box30485_10_gram13.checkToFrom row30485Orientation.signs (fun _ => false) box30485_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box30485_10_gram13_run (by decide +kernel)

private def box30485_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_10_gram12_right.bind (run row30485Orientation.signs 32 0x52b995b692b6b29696b5b26565a4a574957496529571547174517541712095b7216561a49274a1749174715470544072b7425471745175415041712071baa1b7b49792b642b6b475b1759654a15470544072b76275625471745176507120b2652165a5647562))).map Grid.toRows)
private def box30485_10_gram14_run0 : Option (Grid 12) := box30485_10_gram14_run0Rows.map Grid.ofRows
private theorem box30485_10_gram14_run0_eq : (box30485_10_gram12_right.bind (run row30485Orientation.signs 32 0x52b995b692b6b29696b5b26565a4a574957496529571547174517541712095b7216561a49274a1749174715470544072b7425471745175415041712071baa1b7b49792b642b6b475b1759654a15470544072b76275625471745176507120b2652165a5647562)) = box30485_10_gram14_run0 := by decide +kernel

private def box30485_10_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_10_gram14_run0.bind (run row30485Orientation.signs 19 0x52b995b692b6b29696b5b26565a4a574957496529571547174517541712095b7216561a49274))).map Grid.toRows)
private def box30485_10_gram14_run32 : Option (Grid 12) := box30485_10_gram14_run32Rows.map Grid.ofRows
private theorem box30485_10_gram14_run32_eq : (box30485_10_gram14_run0.bind (run row30485Orientation.signs 19 0x52b995b692b6b29696b5b26565a4a574957496529571547174517541712095b7216561a49274)) = box30485_10_gram14_run32 := by decide +kernel

private theorem box30485_10_gram14_run : box30485_10_gram12_right.bind (run row30485Orientation.signs 51 0x52b995b692b6b29696b5b26565a4a574957496529571547174517541712095b7216561a49274a1749174715470544072b7425471745175415041712071baa1b7b49792b642b6b475b1759654a15470544072b76275625471745176507120b2652165a5647562) = box30485_10_gram14_run32 :=
  run_from_eq row30485Orientation.signs 32 19 0x52b995b692b6b29696b5b26565a4a574957496529571547174517541712095b7216561a49274a1749174715470544072b7425471745175415041712071baa1b7b49792b642b6b475b1759654a15470544072b76275625471745176507120b2652165a5647562 box30485_10_gram14_run0_eq (box30485_10_gram14_run32_eq)

def box30485_10_gram14 : Tree 12 := .close 51 0x52b995b692b6b29696b5b26565a4a574957496529571547174517541712095b7216561a49274a1749174715470544072b7425471745175415041712071baa1b7b49792b642b6b475b1759654a15470544072b76275625471745176507120b2652165a5647562
private theorem box30485_10_gram14_checked : box30485_10_gram14.checkToFrom row30485Orientation.signs (fun _ => false) box30485_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box30485_10_gram14_run (by decide +kernel)

def box30485_10_gram12 : Tree 12 := .split 13 0xb7a9b76270622160765021507054605250414072705440515041 5 6 (92382374338482) box30485_10_gram13 box30485_10_gram14
private theorem box30485_10_gram12_checked : box30485_10_gram12.checkToFrom row30485Orientation.signs (fun _ => false) box30485_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box30485_10_gram12_run box30485_10_gram12_left_eq box30485_10_gram12_right_eq box30485_10_gram13_checked box30485_10_gram14_checked

def box30485_10_gram4 : Tree 12 := .split 1 0xb265 4 5 (61277304184870) box30485_10_gram5 box30485_10_gram12
private theorem box30485_10_gram4_checked : box30485_10_gram4.checkToFrom row30485Orientation.signs (fun _ => false) box30485_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box30485_10_gram4_run box30485_10_gram4_left_eq box30485_10_gram4_right_eq box30485_10_gram5_checked box30485_10_gram12_checked

def box30485_10_gram2 : Tree 12 := .split 0 0x0 5 6 (71120976359102) box30485_10_gram3 box30485_10_gram4
private theorem box30485_10_gram2_checked : box30485_10_gram2.checkToFrom row30485Orientation.signs (fun _ => false) box30485_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box30485_10_gram2_run box30485_10_gram2_left_eq box30485_10_gram2_right_eq box30485_10_gram3_checked box30485_10_gram4_checked

private def box30485_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_10_gram1_right.bind (run row30485Orientation.signs 8 0x75405410507470544072705240515041))).map Grid.toRows)
private def box30485_10_gram15_run0 : Option (Grid 12) := box30485_10_gram15_run0Rows.map Grid.ofRows
private theorem box30485_10_gram15_run0_eq : (box30485_10_gram1_right.bind (run row30485Orientation.signs 8 0x75405410507470544072705240515041)) = box30485_10_gram15_run0 := by decide +kernel

private theorem box30485_10_gram15_run : box30485_10_gram1_right.bind (run row30485Orientation.signs 8 0x75405410507470544072705240515041) = box30485_10_gram15_run0 :=
  box30485_10_gram15_run0_eq

def box30485_10_gram15 : Tree 12 := .close 8 0x75405410507470544072705240515041
private theorem box30485_10_gram15_checked : box30485_10_gram15.checkToFrom row30485Orientation.signs (fun _ => false) box30485_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box30485_10_gram15_run (by decide +kernel)

def box30485_10_gram1 : Tree 12 := .split 5 0x4072b265706550627652 4 5 (98148889505491) box30485_10_gram2 box30485_10_gram15
private theorem box30485_10_gram1_checked : box30485_10_gram1.checkToFrom row30485Orientation.signs (fun _ => false) box30485_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box30485_10_gram1_run box30485_10_gram1_left_eq box30485_10_gram1_right_eq box30485_10_gram2_checked box30485_10_gram15_checked

private def box30485_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_10_gram0_right.bind (run row30485Orientation.signs 3 0x508654615061))).map Grid.toRows)
private def box30485_10_gram16_run0 : Option (Grid 12) := box30485_10_gram16_run0Rows.map Grid.ofRows
private theorem box30485_10_gram16_run0_eq : (box30485_10_gram0_right.bind (run row30485Orientation.signs 3 0x508654615061)) = box30485_10_gram16_run0 := by decide +kernel

private theorem box30485_10_gram16_run : box30485_10_gram0_right.bind (run row30485Orientation.signs 3 0x508654615061) = box30485_10_gram16_run0 :=
  box30485_10_gram16_run0_eq

private def box30485_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_10_gram16_run0 0 0 4 5 (79283117146746) false).map Grid.toRows)
private def box30485_10_gram16_left : Option (Grid 12) := box30485_10_gram16_leftRows.map Grid.ofRows
private theorem box30485_10_gram16_left_eq : splitChild? row30485Orientation.signs box30485_10_gram16_run0 0 0 4 5 (79283117146746) false = box30485_10_gram16_left := by decide +kernel

private def box30485_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_10_gram16_run0 0 0 4 5 (79283117146746) true).map Grid.toRows)
private def box30485_10_gram16_right : Option (Grid 12) := box30485_10_gram16_rightRows.map Grid.ofRows
private theorem box30485_10_gram16_right_eq : splitChild? row30485Orientation.signs box30485_10_gram16_run0 0 0 4 5 (79283117146746) true = box30485_10_gram16_right := by decide +kernel

private def box30485_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_10_gram16_left.bind (run row30485Orientation.signs 2 0x65a49654))).map Grid.toRows)
private def box30485_10_gram17_run0 : Option (Grid 12) := box30485_10_gram17_run0Rows.map Grid.ofRows
private theorem box30485_10_gram17_run0_eq : (box30485_10_gram16_left.bind (run row30485Orientation.signs 2 0x65a49654)) = box30485_10_gram17_run0 := by decide +kernel

private theorem box30485_10_gram17_run : box30485_10_gram16_left.bind (run row30485Orientation.signs 2 0x65a49654) = box30485_10_gram17_run0 :=
  box30485_10_gram17_run0_eq

private def box30485_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_10_gram17_run0 0 0 5 6 (141496765090655) false).map Grid.toRows)
private def box30485_10_gram17_left : Option (Grid 12) := box30485_10_gram17_leftRows.map Grid.ofRows
private theorem box30485_10_gram17_left_eq : splitChild? row30485Orientation.signs box30485_10_gram17_run0 0 0 5 6 (141496765090655) false = box30485_10_gram17_left := by decide +kernel

private def box30485_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_10_gram17_run0 0 0 5 6 (141496765090655) true).map Grid.toRows)
private def box30485_10_gram17_right : Option (Grid 12) := box30485_10_gram17_rightRows.map Grid.ofRows
private theorem box30485_10_gram17_right_eq : splitChild? row30485Orientation.signs box30485_10_gram17_run0 0 0 5 6 (141496765090655) true = box30485_10_gram17_right := by decide +kernel

private def box30485_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_10_gram17_left.bind (run row30485Orientation.signs 2 0x95b6b265))).map Grid.toRows)
private def box30485_10_gram18_run0 : Option (Grid 12) := box30485_10_gram18_run0Rows.map Grid.ofRows
private theorem box30485_10_gram18_run0_eq : (box30485_10_gram17_left.bind (run row30485Orientation.signs 2 0x95b6b265)) = box30485_10_gram18_run0 := by decide +kernel

private theorem box30485_10_gram18_run : box30485_10_gram17_left.bind (run row30485Orientation.signs 2 0x95b6b265) = box30485_10_gram18_run0 :=
  box30485_10_gram18_run0_eq

private def box30485_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_10_gram18_run0 0 0 4 5 (51844418005498) false).map Grid.toRows)
private def box30485_10_gram18_left : Option (Grid 12) := box30485_10_gram18_leftRows.map Grid.ofRows
private theorem box30485_10_gram18_left_eq : splitChild? row30485Orientation.signs box30485_10_gram18_run0 0 0 4 5 (51844418005498) false = box30485_10_gram18_left := by decide +kernel

private def box30485_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_10_gram18_run0 0 0 4 5 (51844418005498) true).map Grid.toRows)
private def box30485_10_gram18_right : Option (Grid 12) := box30485_10_gram18_rightRows.map Grid.ofRows
private theorem box30485_10_gram18_right_eq : splitChild? row30485Orientation.signs box30485_10_gram18_run0 0 0 4 5 (51844418005498) true = box30485_10_gram18_right := by decide +kernel

private def box30485_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_10_gram18_left.bind (run row30485Orientation.signs 13 0xa2b9a29792b696b59274a9649654925495ba96b59574a5647542))).map Grid.toRows)
private def box30485_10_gram19_run0 : Option (Grid 12) := box30485_10_gram19_run0Rows.map Grid.ofRows
private theorem box30485_10_gram19_run0_eq : (box30485_10_gram18_left.bind (run row30485Orientation.signs 13 0xa2b9a29792b696b59274a9649654925495ba96b59574a5647542)) = box30485_10_gram19_run0 := by decide +kernel

private theorem box30485_10_gram19_run : box30485_10_gram18_left.bind (run row30485Orientation.signs 13 0xa2b9a29792b696b59274a9649654925495ba96b59574a5647542) = box30485_10_gram19_run0 :=
  box30485_10_gram19_run0_eq

def box30485_10_gram19 : Tree 12 := .close 13 0xa2b9a29792b696b59274a9649654925495ba96b59574a5647542
private theorem box30485_10_gram19_checked : box30485_10_gram19.checkToFrom row30485Orientation.signs (fun _ => false) box30485_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box30485_10_gram19_run (by decide +kernel)

private def box30485_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_10_gram18_right.bind (run row30485Orientation.signs 20 0xa67476a2749292baa2b9a29742a69274a9b2ba927492974292baa2b9b2a9a29792b6927496549254))).map Grid.toRows)
private def box30485_10_gram20_run0 : Option (Grid 12) := box30485_10_gram20_run0Rows.map Grid.ofRows
private theorem box30485_10_gram20_run0_eq : (box30485_10_gram18_right.bind (run row30485Orientation.signs 20 0xa67476a2749292baa2b9a29742a69274a9b2ba927492974292baa2b9b2a9a29792b6927496549254)) = box30485_10_gram20_run0 := by decide +kernel

private theorem box30485_10_gram20_run : box30485_10_gram18_right.bind (run row30485Orientation.signs 20 0xa67476a2749292baa2b9a29742a69274a9b2ba927492974292baa2b9b2a9a29792b6927496549254) = box30485_10_gram20_run0 :=
  box30485_10_gram20_run0_eq

def box30485_10_gram20 : Tree 12 := .close 20 0xa67476a2749292baa2b9a29742a69274a9b2ba927492974292baa2b9b2a9a29792b6927496549254
private theorem box30485_10_gram20_checked : box30485_10_gram20.checkToFrom row30485Orientation.signs (fun _ => false) box30485_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box30485_10_gram20_run (by decide +kernel)

def box30485_10_gram18 : Tree 12 := .split 2 0x95b6b265 4 5 (51844418005498) box30485_10_gram19 box30485_10_gram20
private theorem box30485_10_gram18_checked : box30485_10_gram18.checkToFrom row30485Orientation.signs (fun _ => false) box30485_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box30485_10_gram18_run box30485_10_gram18_left_eq box30485_10_gram18_right_eq box30485_10_gram19_checked box30485_10_gram20_checked

private def box30485_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_10_gram17_right.bind (run row30485Orientation.signs 3 0x608560525061))).map Grid.toRows)
private def box30485_10_gram21_run0 : Option (Grid 12) := box30485_10_gram21_run0Rows.map Grid.ofRows
private theorem box30485_10_gram21_run0_eq : (box30485_10_gram17_right.bind (run row30485Orientation.signs 3 0x608560525061)) = box30485_10_gram21_run0 := by decide +kernel

private theorem box30485_10_gram21_run : box30485_10_gram17_right.bind (run row30485Orientation.signs 3 0x608560525061) = box30485_10_gram21_run0 :=
  box30485_10_gram21_run0_eq

def box30485_10_gram21 : Tree 12 := .close 3 0x608560525061
private theorem box30485_10_gram21_checked : box30485_10_gram21.checkToFrom row30485Orientation.signs (fun _ => false) box30485_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box30485_10_gram21_run (by decide +kernel)

def box30485_10_gram17 : Tree 12 := .split 2 0x65a49654 5 6 (141496765090655) box30485_10_gram18 box30485_10_gram21
private theorem box30485_10_gram17_checked : box30485_10_gram17.checkToFrom row30485Orientation.signs (fun _ => false) box30485_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box30485_10_gram17_run box30485_10_gram17_left_eq box30485_10_gram17_right_eq box30485_10_gram18_checked box30485_10_gram21_checked

private def box30485_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_10_gram16_right.bind (run row30485Orientation.signs 19 0xa064a0544073a5924382a0724051a2b9a29792b68465b26565a4927450749654925470544051))).map Grid.toRows)
private def box30485_10_gram22_run0 : Option (Grid 12) := box30485_10_gram22_run0Rows.map Grid.ofRows
private theorem box30485_10_gram22_run0_eq : (box30485_10_gram16_right.bind (run row30485Orientation.signs 19 0xa064a0544073a5924382a0724051a2b9a29792b68465b26565a4927450749654925470544051)) = box30485_10_gram22_run0 := by decide +kernel

private theorem box30485_10_gram22_run : box30485_10_gram16_right.bind (run row30485Orientation.signs 19 0xa064a0544073a5924382a0724051a2b9a29792b68465b26565a4927450749654925470544051) = box30485_10_gram22_run0 :=
  box30485_10_gram22_run0_eq

def box30485_10_gram22 : Tree 12 := .close 19 0xa064a0544073a5924382a0724051a2b9a29792b68465b26565a4927450749654925470544051
private theorem box30485_10_gram22_checked : box30485_10_gram22.checkToFrom row30485Orientation.signs (fun _ => false) box30485_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box30485_10_gram22_run (by decide +kernel)

def box30485_10_gram16 : Tree 12 := .split 3 0x508654615061 4 5 (79283117146746) box30485_10_gram17 box30485_10_gram22
private theorem box30485_10_gram16_checked : box30485_10_gram16.checkToFrom row30485Orientation.signs (fun _ => false) box30485_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box30485_10_gram16_run box30485_10_gram16_left_eq box30485_10_gram16_right_eq box30485_10_gram17_checked box30485_10_gram22_checked

def box30485_10_gram0 : Tree 12 := .split 5 0x31808160549760825082 5 6 (113643772317862) box30485_10_gram1 box30485_10_gram16
private theorem box30485_10_gram0_checked : box30485_10_gram0.checkToFrom row30485Orientation.signs (fun _ => false) box30485_10_start = true :=
  Tree.checkToFrom_split_eq box30485_10_gram0_run box30485_10_gram0_left_eq box30485_10_gram0_right_eq box30485_10_gram1_checked box30485_10_gram16_checked

def box30485_10 : CoherenceTree 12 := .box box30485_10_gram0

theorem box30485_10_checked : box30485_10.withAngles row30485Pattern row30485Orientation.signs row30485Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30485Pattern) (s := row30485Orientation.signs) (cuts := row30485Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box30485_10_gram0)
    box30485_10_start_eq box30485_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
