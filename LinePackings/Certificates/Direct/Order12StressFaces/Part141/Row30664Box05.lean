module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30664 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30664_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30664Pattern row30664Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box30664_5_start : Option (Grid 12) := box30664_5_startRows.map Grid.ofRows
private theorem box30664_5_start_eq : (some (angleStart row30664Pattern row30664Cuts (206743370393976, 207112806300908))) = box30664_5_start := by decide +kernel

private def box30664_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_5_start.bind (run row30664Orientation.signs 10 0xb9a69853a6b853b821947094a6b3409297424091))).map Grid.toRows)
private def box30664_5_gram0_run0 : Option (Grid 12) := box30664_5_gram0_run0Rows.map Grid.ofRows
private theorem box30664_5_gram0_run0_eq : (box30664_5_start.bind (run row30664Orientation.signs 10 0xb9a69853a6b853b821947094a6b3409297424091)) = box30664_5_gram0_run0 := by decide +kernel

private theorem box30664_5_gram0_run : box30664_5_start.bind (run row30664Orientation.signs 10 0xb9a69853a6b853b821947094a6b3409297424091) = box30664_5_gram0_run0 :=
  box30664_5_gram0_run0_eq

private def box30664_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_5_gram0_run0 0 0 6 7 (114671920349500) false).map Grid.toRows)
private def box30664_5_gram0_left : Option (Grid 12) := box30664_5_gram0_leftRows.map Grid.ofRows
private theorem box30664_5_gram0_left_eq : splitChild? row30664Orientation.signs box30664_5_gram0_run0 0 0 6 7 (114671920349500) false = box30664_5_gram0_left := by decide +kernel

private def box30664_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_5_gram0_run0 0 0 6 7 (114671920349500) true).map Grid.toRows)
private def box30664_5_gram0_right : Option (Grid 12) := box30664_5_gram0_rightRows.map Grid.ofRows
private theorem box30664_5_gram0_right_eq : splitChild? row30664Orientation.signs box30664_5_gram0_run0 0 0 6 7 (114671920349500) true = box30664_5_gram0_right := by decide +kernel

private def box30664_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_5_gram0_left.bind (run row30664Orientation.signs 1 0xb276))).map Grid.toRows)
private def box30664_5_gram1_run0 : Option (Grid 12) := box30664_5_gram1_run0Rows.map Grid.ofRows
private theorem box30664_5_gram1_run0_eq : (box30664_5_gram0_left.bind (run row30664Orientation.signs 1 0xb276)) = box30664_5_gram1_run0 := by decide +kernel

private theorem box30664_5_gram1_run : box30664_5_gram0_left.bind (run row30664Orientation.signs 1 0xb276) = box30664_5_gram1_run0 :=
  box30664_5_gram1_run0_eq

private def box30664_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_5_gram1_run0 0 0 9 11 (-151600400437163) false).map Grid.toRows)
private def box30664_5_gram1_left : Option (Grid 12) := box30664_5_gram1_leftRows.map Grid.ofRows
private theorem box30664_5_gram1_left_eq : splitChild? row30664Orientation.signs box30664_5_gram1_run0 0 0 9 11 (-151600400437163) false = box30664_5_gram1_left := by decide +kernel

private def box30664_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_5_gram1_run0 0 0 9 11 (-151600400437163) true).map Grid.toRows)
private def box30664_5_gram1_right : Option (Grid 12) := box30664_5_gram1_rightRows.map Grid.ofRows
private theorem box30664_5_gram1_right_eq : splitChild? row30664Orientation.signs box30664_5_gram1_run0 0 0 9 11 (-151600400437163) true = box30664_5_gram1_right := by decide +kernel

private theorem box30664_5_gram2_run : box30664_5_gram1_left.bind (run row30664Orientation.signs 0 0x0) = box30664_5_gram1_left :=
  run_from_zero row30664Orientation.signs 0 box30664_5_gram1_left

private def box30664_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_5_gram1_left 0 0 6 7 (68451477373796) false).map Grid.toRows)
private def box30664_5_gram2_left : Option (Grid 12) := box30664_5_gram2_leftRows.map Grid.ofRows
private theorem box30664_5_gram2_left_eq : splitChild? row30664Orientation.signs box30664_5_gram1_left 0 0 6 7 (68451477373796) false = box30664_5_gram2_left := by decide +kernel

private def box30664_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_5_gram1_left 0 0 6 7 (68451477373796) true).map Grid.toRows)
private def box30664_5_gram2_right : Option (Grid 12) := box30664_5_gram2_rightRows.map Grid.ofRows
private theorem box30664_5_gram2_right_eq : splitChild? row30664Orientation.signs box30664_5_gram1_left 0 0 6 7 (68451477373796) true = box30664_5_gram2_right := by decide +kernel

private def box30664_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_5_gram2_left.bind (run row30664Orientation.signs 28 0x73212130321032b7319773b6738671a4a793a1939731312063b732b7319773b67386b3767194219476b297b692b67386b27676b2b2769762))).map Grid.toRows)
private def box30664_5_gram3_run0 : Option (Grid 12) := box30664_5_gram3_run0Rows.map Grid.ofRows
private theorem box30664_5_gram3_run0_eq : (box30664_5_gram2_left.bind (run row30664Orientation.signs 28 0x73212130321032b7319773b6738671a4a793a1939731312063b732b7319773b67386b3767194219476b297b692b67386b27676b2b2769762)) = box30664_5_gram3_run0 := by decide +kernel

private theorem box30664_5_gram3_run : box30664_5_gram2_left.bind (run row30664Orientation.signs 28 0x73212130321032b7319773b6738671a4a793a1939731312063b732b7319773b67386b3767194219476b297b692b67386b27676b2b2769762) = box30664_5_gram3_run0 :=
  box30664_5_gram3_run0_eq

def box30664_5_gram3 : Tree 12 := .close 28 0x73212130321032b7319773b6738671a4a793a1939731312063b732b7319773b67386b3767194219476b297b692b67386b27676b2b2769762
private theorem box30664_5_gram3_checked : box30664_5_gram3.checkToFrom row30664Orientation.signs (fun _ => false) box30664_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box30664_5_gram3_run (by decide +kernel)

private theorem box30664_5_gram4_run : box30664_5_gram2_right.bind (run row30664Orientation.signs 0 0x0) = box30664_5_gram2_right :=
  run_from_zero row30664Orientation.signs 0 box30664_5_gram2_right

private def box30664_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_5_gram2_right 0 0 9 11 (-179356603369036) false).map Grid.toRows)
private def box30664_5_gram4_left : Option (Grid 12) := box30664_5_gram4_leftRows.map Grid.ofRows
private theorem box30664_5_gram4_left_eq : splitChild? row30664Orientation.signs box30664_5_gram2_right 0 0 9 11 (-179356603369036) false = box30664_5_gram4_left := by decide +kernel

private def box30664_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_5_gram2_right 0 0 9 11 (-179356603369036) true).map Grid.toRows)
private def box30664_5_gram4_right : Option (Grid 12) := box30664_5_gram4_rightRows.map Grid.ofRows
private theorem box30664_5_gram4_right_eq : splitChild? row30664Orientation.signs box30664_5_gram2_right 0 0 9 11 (-179356603369036) true = box30664_5_gram4_right := by decide +kernel

private def box30664_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_5_gram4_left.bind (run row30664Orientation.signs 15 0xa59363a953b6a6b5a59363a953b6a6b57194a6b9b3a997b675b6b596b195))).map Grid.toRows)
private def box30664_5_gram5_run0 : Option (Grid 12) := box30664_5_gram5_run0Rows.map Grid.ofRows
private theorem box30664_5_gram5_run0_eq : (box30664_5_gram4_left.bind (run row30664Orientation.signs 15 0xa59363a953b6a6b5a59363a953b6a6b57194a6b9b3a997b675b6b596b195)) = box30664_5_gram5_run0 := by decide +kernel

private theorem box30664_5_gram5_run : box30664_5_gram4_left.bind (run row30664Orientation.signs 15 0xa59363a953b6a6b5a59363a953b6a6b57194a6b9b3a997b675b6b596b195) = box30664_5_gram5_run0 :=
  box30664_5_gram5_run0_eq

private def box30664_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_5_gram5_run0 0 0 6 7 (91561698861648) false).map Grid.toRows)
private def box30664_5_gram5_left : Option (Grid 12) := box30664_5_gram5_leftRows.map Grid.ofRows
private theorem box30664_5_gram5_left_eq : splitChild? row30664Orientation.signs box30664_5_gram5_run0 0 0 6 7 (91561698861648) false = box30664_5_gram5_left := by decide +kernel

private def box30664_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_5_gram5_run0 0 0 6 7 (91561698861648) true).map Grid.toRows)
private def box30664_5_gram5_right : Option (Grid 12) := box30664_5_gram5_rightRows.map Grid.ofRows
private theorem box30664_5_gram5_right_eq : splitChild? row30664Orientation.signs box30664_5_gram5_run0 0 0 6 7 (91561698861648) true = box30664_5_gram5_right := by decide +kernel

private theorem box30664_5_gram6_run : box30664_5_gram5_left.bind (run row30664Orientation.signs 0 0x0) = box30664_5_gram5_left :=
  run_from_zero row30664Orientation.signs 0 box30664_5_gram5_left

private def box30664_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_5_gram5_left 0 0 9 11 (-193234704834972) false).map Grid.toRows)
private def box30664_5_gram6_left : Option (Grid 12) := box30664_5_gram6_leftRows.map Grid.ofRows
private theorem box30664_5_gram6_left_eq : splitChild? row30664Orientation.signs box30664_5_gram5_left 0 0 9 11 (-193234704834972) false = box30664_5_gram6_left := by decide +kernel

private def box30664_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_5_gram5_left 0 0 9 11 (-193234704834972) true).map Grid.toRows)
private def box30664_5_gram6_right : Option (Grid 12) := box30664_5_gram6_rightRows.map Grid.ofRows
private theorem box30664_5_gram6_right_eq : splitChild? row30664Orientation.signs box30664_5_gram5_left 0 0 9 11 (-193234704834972) true = box30664_5_gram6_right := by decide +kernel

private def box30664_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_5_gram6_left.bind (run row30664Orientation.signs 16 0x73b6738676b386b763b773b67386b8a586a56395a893a5939853a6b953b6b596))).map Grid.toRows)
private def box30664_5_gram7_run0 : Option (Grid 12) := box30664_5_gram7_run0Rows.map Grid.ofRows
private theorem box30664_5_gram7_run0_eq : (box30664_5_gram6_left.bind (run row30664Orientation.signs 16 0x73b6738676b386b763b773b67386b8a586a56395a893a5939853a6b953b6b596)) = box30664_5_gram7_run0 := by decide +kernel

private theorem box30664_5_gram7_run : box30664_5_gram6_left.bind (run row30664Orientation.signs 16 0x73b6738676b386b763b773b67386b8a586a56395a893a5939853a6b953b6b596) = box30664_5_gram7_run0 :=
  box30664_5_gram7_run0_eq

def box30664_5_gram7 : Tree 12 := .close 16 0x73b6738676b386b763b773b67386b8a586a56395a893a5939853a6b953b6b596
private theorem box30664_5_gram7_checked : box30664_5_gram7.checkToFrom row30664Orientation.signs (fun _ => false) box30664_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box30664_5_gram7_run (by decide +kernel)

private def box30664_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_5_gram6_right.bind (run row30664Orientation.signs 12 0x63b7b38773b67386b8a586a5a863a6b9a5b963b9b3a9b596))).map Grid.toRows)
private def box30664_5_gram8_run0 : Option (Grid 12) := box30664_5_gram8_run0Rows.map Grid.ofRows
private theorem box30664_5_gram8_run0_eq : (box30664_5_gram6_right.bind (run row30664Orientation.signs 12 0x63b7b38773b67386b8a586a5a863a6b9a5b963b9b3a9b596)) = box30664_5_gram8_run0 := by decide +kernel

private theorem box30664_5_gram8_run : box30664_5_gram6_right.bind (run row30664Orientation.signs 12 0x63b7b38773b67386b8a586a5a863a6b9a5b963b9b3a9b596) = box30664_5_gram8_run0 :=
  box30664_5_gram8_run0_eq

def box30664_5_gram8 : Tree 12 := .close 12 0x63b7b38773b67386b8a586a5a863a6b9a5b963b9b3a9b596
private theorem box30664_5_gram8_checked : box30664_5_gram8.checkToFrom row30664Orientation.signs (fun _ => false) box30664_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box30664_5_gram8_run (by decide +kernel)

def box30664_5_gram6 : Tree 12 := .split 0 0x0 9 11 (-193234704834972) box30664_5_gram7 box30664_5_gram8
private theorem box30664_5_gram6_checked : box30664_5_gram6.checkToFrom row30664Orientation.signs (fun _ => false) box30664_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box30664_5_gram6_run box30664_5_gram6_left_eq box30664_5_gram6_right_eq box30664_5_gram7_checked box30664_5_gram8_checked

private def box30664_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_5_gram5_right.bind (run row30664Orientation.signs 32 0x435131b0b19054ba43b7b487b387b08773b67386847680b5b8a5b4a586956395709480b3a893a59384639853b143b0437062b4529452b05243914091645150415421529021905320312043ba32b66395619560952194549250924092b4529452905291425041542152905320219461b3549240925041529054ba64b742b740925041b43042b754924092b05242915041b431312042b743762194b174b4735492719250924092b152219064b7b49797b673b692b652b632b6b2765276))).map Grid.toRows)
private def box30664_5_gram9_run0 : Option (Grid 12) := box30664_5_gram9_run0Rows.map Grid.ofRows
private theorem box30664_5_gram9_run0_eq : (box30664_5_gram5_right.bind (run row30664Orientation.signs 32 0x435131b0b19054ba43b7b487b387b08773b67386847680b5b8a5b4a586956395709480b3a893a59384639853b143b0437062b4529452b05243914091645150415421529021905320312043ba32b66395619560952194549250924092b4529452905291425041542152905320219461b3549240925041529054ba64b742b740925041b43042b754924092b05242915041b431312042b743762194b174b4735492719250924092b152219064b7b49797b673b692b652b632b6b2765276)) = box30664_5_gram9_run0 := by decide +kernel

private def box30664_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_5_gram9_run0.bind (run row30664Orientation.signs 32 0x435131b0b19054ba43b7b487b387b08773b67386847680b5b8a5b4a586956395709480b3a893a59384639853b143b0437062b4529452b05243914091645150415421529021905320312043ba32b66395619560952194549250924092b4529452905291425041542152905320219461b3549240925041529054ba64b7))).map Grid.toRows)
private def box30664_5_gram9_run32 : Option (Grid 12) := box30664_5_gram9_run32Rows.map Grid.ofRows
private theorem box30664_5_gram9_run32_eq : (box30664_5_gram9_run0.bind (run row30664Orientation.signs 32 0x435131b0b19054ba43b7b487b387b08773b67386847680b5b8a5b4a586956395709480b3a893a59384639853b143b0437062b4529452b05243914091645150415421529021905320312043ba32b66395619560952194549250924092b4529452905291425041542152905320219461b3549240925041529054ba64b7)) = box30664_5_gram9_run32 := by decide +kernel

private def box30664_5_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_5_gram9_run32.bind (run row30664Orientation.signs 30 0x435131b0b19054ba43b7b487b387b08773b67386847680b5b8a5b4a586956395709480b3a893a59384639853b143b0437062b4529452b05243914091))).map Grid.toRows)
private def box30664_5_gram9_run64 : Option (Grid 12) := box30664_5_gram9_run64Rows.map Grid.ofRows
private theorem box30664_5_gram9_run64_eq : (box30664_5_gram9_run32.bind (run row30664Orientation.signs 30 0x435131b0b19054ba43b7b487b387b08773b67386847680b5b8a5b4a586956395709480b3a893a59384639853b143b0437062b4529452b05243914091)) = box30664_5_gram9_run64 := by decide +kernel

private theorem box30664_5_gram9_run : box30664_5_gram5_right.bind (run row30664Orientation.signs 94 0x435131b0b19054ba43b7b487b387b08773b67386847680b5b8a5b4a586956395709480b3a893a59384639853b143b0437062b4529452b05243914091645150415421529021905320312043ba32b66395619560952194549250924092b4529452905291425041542152905320219461b3549240925041529054ba64b742b740925041b43042b754924092b05242915041b431312042b743762194b174b4735492719250924092b152219064b7b49797b673b692b652b632b6b2765276) = box30664_5_gram9_run64 :=
  run_from_eq row30664Orientation.signs 32 62 0x435131b0b19054ba43b7b487b387b08773b67386847680b5b8a5b4a586956395709480b3a893a59384639853b143b0437062b4529452b05243914091645150415421529021905320312043ba32b66395619560952194549250924092b4529452905291425041542152905320219461b3549240925041529054ba64b742b740925041b43042b754924092b05242915041b431312042b743762194b174b4735492719250924092b152219064b7b49797b673b692b652b632b6b2765276 box30664_5_gram9_run0_eq (run_from_eq row30664Orientation.signs 32 30 0x435131b0b19054ba43b7b487b387b08773b67386847680b5b8a5b4a586956395709480b3a893a59384639853b143b0437062b4529452b05243914091645150415421529021905320312043ba32b66395619560952194549250924092b4529452905291425041542152905320219461b3549240925041529054ba64b7 box30664_5_gram9_run32_eq (box30664_5_gram9_run64_eq))

def box30664_5_gram9 : Tree 12 := .close 94 0x435131b0b19054ba43b7b487b387b08773b67386847680b5b8a5b4a586956395709480b3a893a59384639853b143b0437062b4529452b05243914091645150415421529021905320312043ba32b66395619560952194549250924092b4529452905291425041542152905320219461b3549240925041529054ba64b742b740925041b43042b754924092b05242915041b431312042b743762194b174b4735492719250924092b152219064b7b49797b673b692b652b632b6b2765276
private theorem box30664_5_gram9_checked : box30664_5_gram9.checkToFrom row30664Orientation.signs (fun _ => false) box30664_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box30664_5_gram9_run (by decide +kernel)

def box30664_5_gram5 : Tree 12 := .split 15 0xa59363a953b6a6b5a59363a953b6a6b57194a6b9b3a997b675b6b596b195 6 7 (91561698861648) box30664_5_gram6 box30664_5_gram9
private theorem box30664_5_gram5_checked : box30664_5_gram5.checkToFrom row30664Orientation.signs (fun _ => false) box30664_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box30664_5_gram5_run box30664_5_gram5_left_eq box30664_5_gram5_right_eq box30664_5_gram6_checked box30664_5_gram9_checked

private def box30664_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_5_gram4_right.bind (run row30664Orientation.signs 31 0xb08580b3b0a3a093b053a092a05290415041521094ba54baa2b6a6b5a294b094b093b4924092429140915041219094ba54bab3a9a5b853b892b6b596b492))).map Grid.toRows)
private def box30664_5_gram10_run0 : Option (Grid 12) := box30664_5_gram10_run0Rows.map Grid.ofRows
private theorem box30664_5_gram10_run0_eq : (box30664_5_gram4_right.bind (run row30664Orientation.signs 31 0xb08580b3b0a3a093b053a092a05290415041521094ba54baa2b6a6b5a294b094b093b4924092429140915041219094ba54bab3a9a5b853b892b6b596b492)) = box30664_5_gram10_run0 := by decide +kernel

private theorem box30664_5_gram10_run : box30664_5_gram4_right.bind (run row30664Orientation.signs 31 0xb08580b3b0a3a093b053a092a05290415041521094ba54baa2b6a6b5a294b094b093b4924092429140915041219094ba54bab3a9a5b853b892b6b596b492) = box30664_5_gram10_run0 :=
  box30664_5_gram10_run0_eq

def box30664_5_gram10 : Tree 12 := .close 31 0xb08580b3b0a3a093b053a092a05290415041521094ba54baa2b6a6b5a294b094b093b4924092429140915041219094ba54bab3a9a5b853b892b6b596b492
private theorem box30664_5_gram10_checked : box30664_5_gram10.checkToFrom row30664Orientation.signs (fun _ => false) box30664_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box30664_5_gram10_run (by decide +kernel)

def box30664_5_gram4 : Tree 12 := .split 0 0x0 9 11 (-179356603369036) box30664_5_gram5 box30664_5_gram10
private theorem box30664_5_gram4_checked : box30664_5_gram4.checkToFrom row30664Orientation.signs (fun _ => false) box30664_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box30664_5_gram4_run box30664_5_gram4_left_eq box30664_5_gram4_right_eq box30664_5_gram5_checked box30664_5_gram10_checked

def box30664_5_gram2 : Tree 12 := .split 0 0x0 6 7 (68451477373796) box30664_5_gram3 box30664_5_gram4
private theorem box30664_5_gram2_checked : box30664_5_gram2.checkToFrom row30664Orientation.signs (fun _ => false) box30664_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box30664_5_gram2_run box30664_5_gram2_left_eq box30664_5_gram2_right_eq box30664_5_gram3_checked box30664_5_gram4_checked

private def box30664_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_5_gram1_right.bind (run row30664Orientation.signs 32 0x90a3a093a053a052904240914251504121909120521094ba54baa5b853b853a8a2b692b6b596b985a2942194b492409242915041219094ba54baa6b9b3a9a5b892b6b59698b3b492))).map Grid.toRows)
private def box30664_5_gram11_run0 : Option (Grid 12) := box30664_5_gram11_run0Rows.map Grid.ofRows
private theorem box30664_5_gram11_run0_eq : (box30664_5_gram1_right.bind (run row30664Orientation.signs 32 0x90a3a093a053a052904240914251504121909120521094ba54baa5b853b853a8a2b692b6b596b985a2942194b492409242915041219094ba54baa6b9b3a9a5b892b6b59698b3b492)) = box30664_5_gram11_run0 := by decide +kernel

private def box30664_5_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_5_gram11_run0.bind (run row30664Orientation.signs 4 0x90a3a093a053a052))).map Grid.toRows)
private def box30664_5_gram11_run32 : Option (Grid 12) := box30664_5_gram11_run32Rows.map Grid.ofRows
private theorem box30664_5_gram11_run32_eq : (box30664_5_gram11_run0.bind (run row30664Orientation.signs 4 0x90a3a093a053a052)) = box30664_5_gram11_run32 := by decide +kernel

private theorem box30664_5_gram11_run : box30664_5_gram1_right.bind (run row30664Orientation.signs 36 0x90a3a093a053a052904240914251504121909120521094ba54baa5b853b853a8a2b692b6b596b985a2942194b492409242915041219094ba54baa6b9b3a9a5b892b6b59698b3b492) = box30664_5_gram11_run32 :=
  run_from_eq row30664Orientation.signs 32 4 0x90a3a093a053a052904240914251504121909120521094ba54baa5b853b853a8a2b692b6b596b985a2942194b492409242915041219094ba54baa6b9b3a9a5b892b6b59698b3b492 box30664_5_gram11_run0_eq (box30664_5_gram11_run32_eq)

def box30664_5_gram11 : Tree 12 := .close 36 0x90a3a093a053a052904240914251504121909120521094ba54baa5b853b853a8a2b692b6b596b985a2942194b492409242915041219094ba54baa6b9b3a9a5b892b6b59698b3b492
private theorem box30664_5_gram11_checked : box30664_5_gram11.checkToFrom row30664Orientation.signs (fun _ => false) box30664_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box30664_5_gram11_run (by decide +kernel)

def box30664_5_gram1 : Tree 12 := .split 1 0xb276 9 11 (-151600400437163) box30664_5_gram2 box30664_5_gram11
private theorem box30664_5_gram1_checked : box30664_5_gram1.checkToFrom row30664Orientation.signs (fun _ => false) box30664_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box30664_5_gram1_run box30664_5_gram1_left_eq box30664_5_gram1_right_eq box30664_5_gram2_checked box30664_5_gram11_checked

private def box30664_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_5_gram0_right.bind (run row30664Orientation.signs 2 0xb47373b6))).map Grid.toRows)
private def box30664_5_gram12_run0 : Option (Grid 12) := box30664_5_gram12_run0Rows.map Grid.ofRows
private theorem box30664_5_gram12_run0_eq : (box30664_5_gram0_right.bind (run row30664Orientation.signs 2 0xb47373b6)) = box30664_5_gram12_run0 := by decide +kernel

private theorem box30664_5_gram12_run : box30664_5_gram0_right.bind (run row30664Orientation.signs 2 0xb47373b6) = box30664_5_gram12_run0 :=
  box30664_5_gram12_run0_eq

private def box30664_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_5_gram12_run0 0 0 9 11 (-151600400437163) false).map Grid.toRows)
private def box30664_5_gram12_left : Option (Grid 12) := box30664_5_gram12_leftRows.map Grid.ofRows
private theorem box30664_5_gram12_left_eq : splitChild? row30664Orientation.signs box30664_5_gram12_run0 0 0 9 11 (-151600400437163) false = box30664_5_gram12_left := by decide +kernel

private def box30664_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_5_gram12_run0 0 0 9 11 (-151600400437163) true).map Grid.toRows)
private def box30664_5_gram12_right : Option (Grid 12) := box30664_5_gram12_rightRows.map Grid.ofRows
private theorem box30664_5_gram12_right_eq : splitChild? row30664Orientation.signs box30664_5_gram12_run0 0 0 9 11 (-151600400437163) true = box30664_5_gram12_right := by decide +kernel

private def box30664_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_5_gram12_left.bind (run row30664Orientation.signs 9 0x64baa6b5739471947192709297b6b596b195))).map Grid.toRows)
private def box30664_5_gram13_run0 : Option (Grid 12) := box30664_5_gram13_run0Rows.map Grid.ofRows
private theorem box30664_5_gram13_run0_eq : (box30664_5_gram12_left.bind (run row30664Orientation.signs 9 0x64baa6b5739471947192709297b6b596b195)) = box30664_5_gram13_run0 := by decide +kernel

private theorem box30664_5_gram13_run : box30664_5_gram12_left.bind (run row30664Orientation.signs 9 0x64baa6b5739471947192709297b6b596b195) = box30664_5_gram13_run0 :=
  box30664_5_gram13_run0_eq

private def box30664_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_5_gram13_run0 0 0 6 7 (160892363325204) false).map Grid.toRows)
private def box30664_5_gram13_left : Option (Grid 12) := box30664_5_gram13_leftRows.map Grid.ofRows
private theorem box30664_5_gram13_left_eq : splitChild? row30664Orientation.signs box30664_5_gram13_run0 0 0 6 7 (160892363325204) false = box30664_5_gram13_left := by decide +kernel

private def box30664_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_5_gram13_run0 0 0 6 7 (160892363325204) true).map Grid.toRows)
private def box30664_5_gram13_right : Option (Grid 12) := box30664_5_gram13_rightRows.map Grid.ofRows
private theorem box30664_5_gram13_right_eq : splitChild? row30664Orientation.signs box30664_5_gram13_run0 0 0 6 7 (160892363325204) true = box30664_5_gram13_right := by decide +kernel

private def box30664_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_5_gram13_left.bind (run row30664Orientation.signs 2 0xa7b6b276))).map Grid.toRows)
private def box30664_5_gram14_run0 : Option (Grid 12) := box30664_5_gram14_run0Rows.map Grid.ofRows
private theorem box30664_5_gram14_run0_eq : (box30664_5_gram13_left.bind (run row30664Orientation.signs 2 0xa7b6b276)) = box30664_5_gram14_run0 := by decide +kernel

private theorem box30664_5_gram14_run : box30664_5_gram13_left.bind (run row30664Orientation.signs 2 0xa7b6b276) = box30664_5_gram14_run0 :=
  box30664_5_gram14_run0_eq

private def box30664_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_5_gram14_run0 0 0 9 11 (-179356603369036) false).map Grid.toRows)
private def box30664_5_gram14_left : Option (Grid 12) := box30664_5_gram14_leftRows.map Grid.ofRows
private theorem box30664_5_gram14_left_eq : splitChild? row30664Orientation.signs box30664_5_gram14_run0 0 0 9 11 (-179356603369036) false = box30664_5_gram14_left := by decide +kernel

private def box30664_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_5_gram14_run0 0 0 9 11 (-179356603369036) true).map Grid.toRows)
private def box30664_5_gram14_right : Option (Grid 12) := box30664_5_gram14_rightRows.map Grid.ofRows
private theorem box30664_5_gram14_right_eq : splitChild? row30664Orientation.signs box30664_5_gram14_run0 0 0 9 11 (-179356603369036) true = box30664_5_gram14_right := by decide +kernel

private def box30664_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_5_gram14_left.bind (run row30664Orientation.signs 8 0x54bab4a7a7b57194b3a997b675b6b596))).map Grid.toRows)
private def box30664_5_gram15_run0 : Option (Grid 12) := box30664_5_gram15_run0Rows.map Grid.ofRows
private theorem box30664_5_gram15_run0_eq : (box30664_5_gram14_left.bind (run row30664Orientation.signs 8 0x54bab4a7a7b57194b3a997b675b6b596)) = box30664_5_gram15_run0 := by decide +kernel

private theorem box30664_5_gram15_run : box30664_5_gram14_left.bind (run row30664Orientation.signs 8 0x54bab4a7a7b57194b3a997b675b6b596) = box30664_5_gram15_run0 :=
  box30664_5_gram15_run0_eq

private def box30664_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_5_gram15_run0 0 0 6 7 (137782141837352) false).map Grid.toRows)
private def box30664_5_gram15_left : Option (Grid 12) := box30664_5_gram15_leftRows.map Grid.ofRows
private theorem box30664_5_gram15_left_eq : splitChild? row30664Orientation.signs box30664_5_gram15_run0 0 0 6 7 (137782141837352) false = box30664_5_gram15_left := by decide +kernel

private def box30664_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_5_gram15_run0 0 0 6 7 (137782141837352) true).map Grid.toRows)
private def box30664_5_gram15_right : Option (Grid 12) := box30664_5_gram15_rightRows.map Grid.ofRows
private theorem box30664_5_gram15_right_eq : splitChild? row30664Orientation.signs box30664_5_gram15_run0 0 0 6 7 (137782141837352) true = box30664_5_gram15_right := by decide +kernel

private def box30664_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_5_gram15_left.bind (run row30664Orientation.signs 13 0x4021214042b7b4924092904242519421219042b792b652b6b276))).map Grid.toRows)
private def box30664_5_gram16_run0 : Option (Grid 12) := box30664_5_gram16_run0Rows.map Grid.ofRows
private theorem box30664_5_gram16_run0_eq : (box30664_5_gram15_left.bind (run row30664Orientation.signs 13 0x4021214042b7b4924092904242519421219042b792b652b6b276)) = box30664_5_gram16_run0 := by decide +kernel

private theorem box30664_5_gram16_run : box30664_5_gram15_left.bind (run row30664Orientation.signs 13 0x4021214042b7b4924092904242519421219042b792b652b6b276) = box30664_5_gram16_run0 :=
  box30664_5_gram16_run0_eq

def box30664_5_gram16 : Tree 12 := .close 13 0x4021214042b7b4924092904242519421219042b792b652b6b276
private theorem box30664_5_gram16_checked : box30664_5_gram16.checkToFrom row30664Orientation.signs (fun _ => false) box30664_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box30664_5_gram16_run (by decide +kernel)

private def box30664_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_5_gram15_right.bind (run row30664Orientation.signs 29 0x731031878176317681b571b561957094b1747364614371927092b152914242912190312064b764974397429797b675b673b692b652b632b6b276))).map Grid.toRows)
private def box30664_5_gram17_run0 : Option (Grid 12) := box30664_5_gram17_run0Rows.map Grid.ofRows
private theorem box30664_5_gram17_run0_eq : (box30664_5_gram15_right.bind (run row30664Orientation.signs 29 0x731031878176317681b571b561957094b1747364614371927092b152914242912190312064b764974397429797b675b673b692b652b632b6b276)) = box30664_5_gram17_run0 := by decide +kernel

private theorem box30664_5_gram17_run : box30664_5_gram15_right.bind (run row30664Orientation.signs 29 0x731031878176317681b571b561957094b1747364614371927092b152914242912190312064b764974397429797b675b673b692b652b632b6b276) = box30664_5_gram17_run0 :=
  box30664_5_gram17_run0_eq

def box30664_5_gram17 : Tree 12 := .close 29 0x731031878176317681b571b561957094b1747364614371927092b152914242912190312064b764974397429797b675b673b692b652b632b6b276
private theorem box30664_5_gram17_checked : box30664_5_gram17.checkToFrom row30664Orientation.signs (fun _ => false) box30664_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box30664_5_gram17_run (by decide +kernel)

def box30664_5_gram15 : Tree 12 := .split 8 0x54bab4a7a7b57194b3a997b675b6b596 6 7 (137782141837352) box30664_5_gram16 box30664_5_gram17
private theorem box30664_5_gram15_checked : box30664_5_gram15.checkToFrom row30664Orientation.signs (fun _ => false) box30664_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box30664_5_gram15_run box30664_5_gram15_left_eq box30664_5_gram15_right_eq box30664_5_gram16_checked box30664_5_gram17_checked

private def box30664_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_5_gram14_right.bind (run row30664Orientation.signs 20 0x71a8a1b781b7b187a7b581b5b8a57194b174b1927192219094baa5b897b675b692b6b596b294b492))).map Grid.toRows)
private def box30664_5_gram18_run0 : Option (Grid 12) := box30664_5_gram18_run0Rows.map Grid.ofRows
private theorem box30664_5_gram18_run0_eq : (box30664_5_gram14_right.bind (run row30664Orientation.signs 20 0x71a8a1b781b7b187a7b581b5b8a57194b174b1927192219094baa5b897b675b692b6b596b294b492)) = box30664_5_gram18_run0 := by decide +kernel

private theorem box30664_5_gram18_run : box30664_5_gram14_right.bind (run row30664Orientation.signs 20 0x71a8a1b781b7b187a7b581b5b8a57194b174b1927192219094baa5b897b675b692b6b596b294b492) = box30664_5_gram18_run0 :=
  box30664_5_gram18_run0_eq

def box30664_5_gram18 : Tree 12 := .close 20 0x71a8a1b781b7b187a7b581b5b8a57194b174b1927192219094baa5b897b675b692b6b596b294b492
private theorem box30664_5_gram18_checked : box30664_5_gram18.checkToFrom row30664Orientation.signs (fun _ => false) box30664_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box30664_5_gram18_run (by decide +kernel)

def box30664_5_gram14 : Tree 12 := .split 2 0xa7b6b276 9 11 (-179356603369036) box30664_5_gram15 box30664_5_gram18
private theorem box30664_5_gram14_checked : box30664_5_gram14.checkToFrom row30664Orientation.signs (fun _ => false) box30664_5_gram13_left = true :=
  Tree.checkToFrom_split_eq box30664_5_gram14_run box30664_5_gram14_left_eq box30664_5_gram14_right_eq box30664_5_gram15_checked box30664_5_gram18_checked

private def box30664_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_5_gram13_right.bind (run row30664Orientation.signs 23 0x541054baa59750974097a7b497a470625041975094ba54b7b4a7a7b560957092504154b797b675b6b49664736072))).map Grid.toRows)
private def box30664_5_gram19_run0 : Option (Grid 12) := box30664_5_gram19_run0Rows.map Grid.ofRows
private theorem box30664_5_gram19_run0_eq : (box30664_5_gram13_right.bind (run row30664Orientation.signs 23 0x541054baa59750974097a7b497a470625041975094ba54b7b4a7a7b560957092504154b797b675b6b49664736072)) = box30664_5_gram19_run0 := by decide +kernel

private theorem box30664_5_gram19_run : box30664_5_gram13_right.bind (run row30664Orientation.signs 23 0x541054baa59750974097a7b497a470625041975094ba54b7b4a7a7b560957092504154b797b675b6b49664736072) = box30664_5_gram19_run0 :=
  box30664_5_gram19_run0_eq

def box30664_5_gram19 : Tree 12 := .close 23 0x541054baa59750974097a7b497a470625041975094ba54b7b4a7a7b560957092504154b797b675b6b49664736072
private theorem box30664_5_gram19_checked : box30664_5_gram19.checkToFrom row30664Orientation.signs (fun _ => false) box30664_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box30664_5_gram19_run (by decide +kernel)

def box30664_5_gram13 : Tree 12 := .split 9 0x64baa6b5739471947192709297b6b596b195 6 7 (160892363325204) box30664_5_gram14 box30664_5_gram19
private theorem box30664_5_gram13_checked : box30664_5_gram13.checkToFrom row30664Orientation.signs (fun _ => false) box30664_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box30664_5_gram13_run box30664_5_gram13_left_eq box30664_5_gram13_right_eq box30664_5_gram14_checked box30664_5_gram19_checked

private def box30664_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_5_gram12_right.bind (run row30664Orientation.signs 32 0xa093a053a05290424291409150412190521094ba54baa5b853b853a8b4a7a2b692b6b596a7b5a6b5b985a785b294a294a89340925041219094ba54bab3a9a5b875b692b6b596b29498b3b492))).map Grid.toRows)
private def box30664_5_gram20_run0 : Option (Grid 12) := box30664_5_gram20_run0Rows.map Grid.ofRows
private theorem box30664_5_gram20_run0_eq : (box30664_5_gram12_right.bind (run row30664Orientation.signs 32 0xa093a053a05290424291409150412190521094ba54baa5b853b853a8b4a7a2b692b6b596a7b5a6b5b985a785b294a294a89340925041219094ba54bab3a9a5b875b692b6b596b29498b3b492)) = box30664_5_gram20_run0 := by decide +kernel

private def box30664_5_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_5_gram20_run0.bind (run row30664Orientation.signs 6 0xa093a053a052904242914091))).map Grid.toRows)
private def box30664_5_gram20_run32 : Option (Grid 12) := box30664_5_gram20_run32Rows.map Grid.ofRows
private theorem box30664_5_gram20_run32_eq : (box30664_5_gram20_run0.bind (run row30664Orientation.signs 6 0xa093a053a052904242914091)) = box30664_5_gram20_run32 := by decide +kernel

private theorem box30664_5_gram20_run : box30664_5_gram12_right.bind (run row30664Orientation.signs 38 0xa093a053a05290424291409150412190521094ba54baa5b853b853a8b4a7a2b692b6b596a7b5a6b5b985a785b294a294a89340925041219094ba54bab3a9a5b875b692b6b596b29498b3b492) = box30664_5_gram20_run32 :=
  run_from_eq row30664Orientation.signs 32 6 0xa093a053a05290424291409150412190521094ba54baa5b853b853a8b4a7a2b692b6b596a7b5a6b5b985a785b294a294a89340925041219094ba54bab3a9a5b875b692b6b596b29498b3b492 box30664_5_gram20_run0_eq (box30664_5_gram20_run32_eq)

def box30664_5_gram20 : Tree 12 := .close 38 0xa093a053a05290424291409150412190521094ba54baa5b853b853a8b4a7a2b692b6b596a7b5a6b5b985a785b294a294a89340925041219094ba54bab3a9a5b875b692b6b596b29498b3b492
private theorem box30664_5_gram20_checked : box30664_5_gram20.checkToFrom row30664Orientation.signs (fun _ => false) box30664_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box30664_5_gram20_run (by decide +kernel)

def box30664_5_gram12 : Tree 12 := .split 2 0xb47373b6 9 11 (-151600400437163) box30664_5_gram13 box30664_5_gram20
private theorem box30664_5_gram12_checked : box30664_5_gram12.checkToFrom row30664Orientation.signs (fun _ => false) box30664_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box30664_5_gram12_run box30664_5_gram12_left_eq box30664_5_gram12_right_eq box30664_5_gram13_checked box30664_5_gram20_checked

def box30664_5_gram0 : Tree 12 := .split 10 0xb9a69853a6b853b821947094a6b3409297424091 6 7 (114671920349500) box30664_5_gram1 box30664_5_gram12
private theorem box30664_5_gram0_checked : box30664_5_gram0.checkToFrom row30664Orientation.signs (fun _ => false) box30664_5_start = true :=
  Tree.checkToFrom_split_eq box30664_5_gram0_run box30664_5_gram0_left_eq box30664_5_gram0_right_eq box30664_5_gram1_checked box30664_5_gram12_checked

def box30664_5 : CoherenceTree 12 := .box box30664_5_gram0

theorem box30664_5_checked : box30664_5.withAngles row30664Pattern row30664Orientation.signs row30664Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30664Pattern) (s := row30664Orientation.signs) (cuts := row30664Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box30664_5_gram0)
    box30664_5_start_eq box30664_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
