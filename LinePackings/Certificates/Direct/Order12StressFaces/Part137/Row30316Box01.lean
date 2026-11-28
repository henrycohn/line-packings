module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30316Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30316Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30316 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30316_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30316Pattern row30316Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box30316_1_start : Option (Grid 12) := box30316_1_startRows.map Grid.ofRows
private theorem box30316_1_start_eq : (some (angleStart row30316Pattern row30316Cuts (204157319045446, 204526754952379))) = box30316_1_start := by decide +kernel

private def box30316_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_1_start.bind (run row30316Orientation.signs 5 0x65ba85a661a5ba6565a2))).map Grid.toRows)
private def box30316_1_gram0_run0 : Option (Grid 12) := box30316_1_gram0_run0Rows.map Grid.ofRows
private theorem box30316_1_gram0_run0_eq : (box30316_1_start.bind (run row30316Orientation.signs 5 0x65ba85a661a5ba6565a2)) = box30316_1_gram0_run0 := by decide +kernel

private theorem box30316_1_gram0_run : box30316_1_start.bind (run row30316Orientation.signs 5 0x65ba85a661a5ba6565a2) = box30316_1_gram0_run0 :=
  box30316_1_gram0_run0_eq

private def box30316_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_1_gram0_run0 0 0 8 9 (109603744591009) false).map Grid.toRows)
private def box30316_1_gram0_left : Option (Grid 12) := box30316_1_gram0_leftRows.map Grid.ofRows
private theorem box30316_1_gram0_left_eq : splitChild? row30316Orientation.signs box30316_1_gram0_run0 0 0 8 9 (109603744591009) false = box30316_1_gram0_left := by decide +kernel

private def box30316_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_1_gram0_run0 0 0 8 9 (109603744591009) true).map Grid.toRows)
private def box30316_1_gram0_right : Option (Grid 12) := box30316_1_gram0_rightRows.map Grid.ofRows
private theorem box30316_1_gram0_right_eq : splitChild? row30316Orientation.signs box30316_1_gram0_run0 0 0 8 9 (109603744591009) true = box30316_1_gram0_right := by decide +kernel

private def box30316_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_1_gram0_left.bind (run row30316Orientation.signs 3 0xa26565baba65))).map Grid.toRows)
private def box30316_1_gram1_run0 : Option (Grid 12) := box30316_1_gram1_run0Rows.map Grid.ofRows
private theorem box30316_1_gram1_run0_eq : (box30316_1_gram0_left.bind (run row30316Orientation.signs 3 0xa26565baba65)) = box30316_1_gram1_run0 := by decide +kernel

private theorem box30316_1_gram1_run : box30316_1_gram0_left.bind (run row30316Orientation.signs 3 0xa26565baba65) = box30316_1_gram1_run0 :=
  box30316_1_gram1_run0_eq

private def box30316_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_1_gram1_run0 0 0 9 10 (113066111068650) false).map Grid.toRows)
private def box30316_1_gram1_left : Option (Grid 12) := box30316_1_gram1_leftRows.map Grid.ofRows
private theorem box30316_1_gram1_left_eq : splitChild? row30316Orientation.signs box30316_1_gram1_run0 0 0 9 10 (113066111068650) false = box30316_1_gram1_left := by decide +kernel

private def box30316_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_1_gram1_run0 0 0 9 10 (113066111068650) true).map Grid.toRows)
private def box30316_1_gram1_right : Option (Grid 12) := box30316_1_gram1_rightRows.map Grid.ofRows
private theorem box30316_1_gram1_right_eq : splitChild? row30316Orientation.signs box30316_1_gram1_run0 0 0 9 10 (113066111068650) true = box30316_1_gram1_right := by decide +kernel

private def box30316_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_1_gram1_left.bind (run row30316Orientation.signs 32 0xa195a19393a2a3923192a9329132a291329192313120321032a921a992a5a26591a465a291a2a392a1923192a972a291a9213120321031a921a992a5a29591a491a2))).map Grid.toRows)
private def box30316_1_gram2_run0 : Option (Grid 12) := box30316_1_gram2_run0Rows.map Grid.ofRows
private theorem box30316_1_gram2_run0_eq : (box30316_1_gram1_left.bind (run row30316Orientation.signs 32 0xa195a19393a2a3923192a9329132a291329192313120321032a921a992a5a26591a465a291a2a392a1923192a972a291a9213120321031a921a992a5a29591a491a2)) = box30316_1_gram2_run0 := by decide +kernel

private def box30316_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_1_gram2_run0.bind (run row30316Orientation.signs 1 0xa195))).map Grid.toRows)
private def box30316_1_gram2_run32 : Option (Grid 12) := box30316_1_gram2_run32Rows.map Grid.ofRows
private theorem box30316_1_gram2_run32_eq : (box30316_1_gram2_run0.bind (run row30316Orientation.signs 1 0xa195)) = box30316_1_gram2_run32 := by decide +kernel

private theorem box30316_1_gram2_run : box30316_1_gram1_left.bind (run row30316Orientation.signs 33 0xa195a19393a2a3923192a9329132a291329192313120321032a921a992a5a26591a465a291a2a392a1923192a972a291a9213120321031a921a992a5a29591a491a2) = box30316_1_gram2_run32 :=
  run_from_eq row30316Orientation.signs 32 1 0xa195a19393a2a3923192a9329132a291329192313120321032a921a992a5a26591a465a291a2a392a1923192a972a291a9213120321031a921a992a5a29591a491a2 box30316_1_gram2_run0_eq (box30316_1_gram2_run32_eq)

def box30316_1_gram2 : Tree 12 := .close 33 0xa195a19393a2a3923192a9329132a291329192313120321032a921a992a5a26591a465a291a2a392a1923192a972a291a9213120321031a921a992a5a29591a491a2
private theorem box30316_1_gram2_checked : box30316_1_gram2.checkToFrom row30316Orientation.signs (fun _ => false) box30316_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box30316_1_gram2_run (by decide +kernel)

private def box30316_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_1_gram1_right.bind (run row30316Orientation.signs 2 0x96ba91a4))).map Grid.toRows)
private def box30316_1_gram3_run0 : Option (Grid 12) := box30316_1_gram3_run0Rows.map Grid.ofRows
private theorem box30316_1_gram3_run0_eq : (box30316_1_gram1_right.bind (run row30316Orientation.signs 2 0x96ba91a4)) = box30316_1_gram3_run0 := by decide +kernel

private theorem box30316_1_gram3_run : box30316_1_gram1_right.bind (run row30316Orientation.signs 2 0x96ba91a4) = box30316_1_gram3_run0 :=
  box30316_1_gram3_run0_eq

private def box30316_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_1_gram3_run0 0 0 8 9 (62142239410324) false).map Grid.toRows)
private def box30316_1_gram3_left : Option (Grid 12) := box30316_1_gram3_leftRows.map Grid.ofRows
private theorem box30316_1_gram3_left_eq : splitChild? row30316Orientation.signs box30316_1_gram3_run0 0 0 8 9 (62142239410324) false = box30316_1_gram3_left := by decide +kernel

private def box30316_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_1_gram3_run0 0 0 8 9 (62142239410324) true).map Grid.toRows)
private def box30316_1_gram3_right : Option (Grid 12) := box30316_1_gram3_rightRows.map Grid.ofRows
private theorem box30316_1_gram3_right_eq : splitChild? row30316Orientation.signs box30316_1_gram3_run0 0 0 8 9 (62142239410324) true = box30316_1_gram3_right := by decide +kernel

private def box30316_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_1_gram3_left.bind (run row30316Orientation.signs 32 0x65ba63ba31ba21baba98b498b39893a7a2b5b2a5a265a9b498b4b1a4b293a392321065ba31ba21baba98b498b39893a7b2a5a265a9b498b4b49898b4b1a4b19465bab498a39898b4ba98b49898b4b49898b4429364b943b9b498))).map Grid.toRows)
private def box30316_1_gram4_run0 : Option (Grid 12) := box30316_1_gram4_run0Rows.map Grid.ofRows
private theorem box30316_1_gram4_run0_eq : (box30316_1_gram3_left.bind (run row30316Orientation.signs 32 0x65ba63ba31ba21baba98b498b39893a7a2b5b2a5a265a9b498b4b1a4b293a392321065ba31ba21baba98b498b39893a7b2a5a265a9b498b4b49898b4b1a4b19465bab498a39898b4ba98b49898b4b49898b4429364b943b9b498)) = box30316_1_gram4_run0 := by decide +kernel

private def box30316_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_1_gram4_run0.bind (run row30316Orientation.signs 13 0x65ba63ba31ba21baba98b498b39893a7a2b5b2a5a265a9b498b4))).map Grid.toRows)
private def box30316_1_gram4_run32 : Option (Grid 12) := box30316_1_gram4_run32Rows.map Grid.ofRows
private theorem box30316_1_gram4_run32_eq : (box30316_1_gram4_run0.bind (run row30316Orientation.signs 13 0x65ba63ba31ba21baba98b498b39893a7a2b5b2a5a265a9b498b4)) = box30316_1_gram4_run32 := by decide +kernel

private theorem box30316_1_gram4_run : box30316_1_gram3_left.bind (run row30316Orientation.signs 45 0x65ba63ba31ba21baba98b498b39893a7a2b5b2a5a265a9b498b4b1a4b293a392321065ba31ba21baba98b498b39893a7b2a5a265a9b498b4b49898b4b1a4b19465bab498a39898b4ba98b49898b4b49898b4429364b943b9b498) = box30316_1_gram4_run32 :=
  run_from_eq row30316Orientation.signs 32 13 0x65ba63ba31ba21baba98b498b39893a7a2b5b2a5a265a9b498b4b1a4b293a392321065ba31ba21baba98b498b39893a7b2a5a265a9b498b4b49898b4b1a4b19465bab498a39898b4ba98b49898b4b49898b4429364b943b9b498 box30316_1_gram4_run0_eq (box30316_1_gram4_run32_eq)

private def box30316_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_1_gram4_run32 0 0 9 10 (147178652466745) false).map Grid.toRows)
private def box30316_1_gram4_left : Option (Grid 12) := box30316_1_gram4_leftRows.map Grid.ofRows
private theorem box30316_1_gram4_left_eq : splitChild? row30316Orientation.signs box30316_1_gram4_run32 0 0 9 10 (147178652466745) false = box30316_1_gram4_left := by decide +kernel

private def box30316_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_1_gram4_run32 0 0 9 10 (147178652466745) true).map Grid.toRows)
private def box30316_1_gram4_right : Option (Grid 12) := box30316_1_gram4_rightRows.map Grid.ofRows
private theorem box30316_1_gram4_right_eq : splitChild? row30316Orientation.signs box30316_1_gram4_run32 0 0 9 10 (147178652466745) true = box30316_1_gram4_right := by decide +kernel

private def box30316_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_1_gram4_left.bind (run row30316Orientation.signs 32 0x90b390a39053a392b0629052a0b150b160a1b051ba41b13031b592a5a195b265b194a0b350b3b593b293a293b083804365a291a25362b06260a12130321063ba53a9b398439893a731b592a5b265a26598b4b1a461a4b19421b3a0b3b593b293a293b083a083804365a291a2a392b062603253b1321064ba63ba31ba53a9ba98b498b398439893a7a26598b4b19421b3b293a293408391a2a3926152321053ba31ba21bab498b398439893a798b4b1a4b293a293a39253b13210))).map Grid.toRows)
private def box30316_1_gram5_run0 : Option (Grid 12) := box30316_1_gram5_run0Rows.map Grid.ofRows
private theorem box30316_1_gram5_run0_eq : (box30316_1_gram4_left.bind (run row30316Orientation.signs 32 0x90b390a39053a392b0629052a0b150b160a1b051ba41b13031b592a5a195b265b194a0b350b3b593b293a293b083804365a291a25362b06260a12130321063ba53a9b398439893a731b592a5b265a26598b4b1a461a4b19421b3a0b3b593b293a293b083a083804365a291a2a392b062603253b1321064ba63ba31ba53a9ba98b498b398439893a7a26598b4b19421b3b293a293408391a2a3926152321053ba31ba21bab498b398439893a798b4b1a4b293a293a39253b13210)) = box30316_1_gram5_run0 := by decide +kernel

private def box30316_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_1_gram5_run0.bind (run row30316Orientation.signs 32 0x90b390a39053a392b0629052a0b150b160a1b051ba41b13031b592a5a195b265b194a0b350b3b593b293a293b083804365a291a25362b06260a12130321063ba53a9b398439893a731b592a5b265a26598b4b1a461a4b19421b3a0b3b593b293a293b083a083804365a291a2a392b062603253b1321064ba63ba))).map Grid.toRows)
private def box30316_1_gram5_run32 : Option (Grid 12) := box30316_1_gram5_run32Rows.map Grid.ofRows
private theorem box30316_1_gram5_run32_eq : (box30316_1_gram5_run0.bind (run row30316Orientation.signs 32 0x90b390a39053a392b0629052a0b150b160a1b051ba41b13031b592a5a195b265b194a0b350b3b593b293a293b083804365a291a25362b06260a12130321063ba53a9b398439893a731b592a5b265a26598b4b1a461a4b19421b3a0b3b593b293a293b083a083804365a291a2a392b062603253b1321064ba63ba)) = box30316_1_gram5_run32 := by decide +kernel

private def box30316_1_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_1_gram5_run32.bind (run row30316Orientation.signs 29 0x90b390a39053a392b0629052a0b150b160a1b051ba41b13031b592a5a195b265b194a0b350b3b593b293a293b083804365a291a25362b06260a1))).map Grid.toRows)
private def box30316_1_gram5_run64 : Option (Grid 12) := box30316_1_gram5_run64Rows.map Grid.ofRows
private theorem box30316_1_gram5_run64_eq : (box30316_1_gram5_run32.bind (run row30316Orientation.signs 29 0x90b390a39053a392b0629052a0b150b160a1b051ba41b13031b592a5a195b265b194a0b350b3b593b293a293b083804365a291a25362b06260a1)) = box30316_1_gram5_run64 := by decide +kernel

private theorem box30316_1_gram5_run : box30316_1_gram4_left.bind (run row30316Orientation.signs 93 0x90b390a39053a392b0629052a0b150b160a1b051ba41b13031b592a5a195b265b194a0b350b3b593b293a293b083804365a291a25362b06260a12130321063ba53a9b398439893a731b592a5b265a26598b4b1a461a4b19421b3a0b3b593b293a293b083a083804365a291a2a392b062603253b1321064ba63ba31ba53a9ba98b498b398439893a7a26598b4b19421b3b293a293408391a2a3926152321053ba31ba21bab498b398439893a798b4b1a4b293a293a39253b13210) = box30316_1_gram5_run64 :=
  run_from_eq row30316Orientation.signs 32 61 0x90b390a39053a392b0629052a0b150b160a1b051ba41b13031b592a5a195b265b194a0b350b3b593b293a293b083804365a291a25362b06260a12130321063ba53a9b398439893a731b592a5b265a26598b4b1a461a4b19421b3a0b3b593b293a293b083a083804365a291a2a392b062603253b1321064ba63ba31ba53a9ba98b498b398439893a7a26598b4b19421b3b293a293408391a2a3926152321053ba31ba21bab498b398439893a798b4b1a4b293a293a39253b13210 box30316_1_gram5_run0_eq (run_from_eq row30316Orientation.signs 32 29 0x90b390a39053a392b0629052a0b150b160a1b051ba41b13031b592a5a195b265b194a0b350b3b593b293a293b083804365a291a25362b06260a12130321063ba53a9b398439893a731b592a5b265a26598b4b1a461a4b19421b3a0b3b593b293a293b083a083804365a291a2a392b062603253b1321064ba63ba box30316_1_gram5_run32_eq (box30316_1_gram5_run64_eq))

def box30316_1_gram5 : Tree 12 := .close 93 0x90b390a39053a392b0629052a0b150b160a1b051ba41b13031b592a5a195b265b194a0b350b3b593b293a293b083804365a291a25362b06260a12130321063ba53a9b398439893a731b592a5b265a26598b4b1a461a4b19421b3a0b3b593b293a293b083a083804365a291a2a392b062603253b1321064ba63ba31ba53a9ba98b498b398439893a7a26598b4b19421b3b293a293408391a2a3926152321053ba31ba21bab498b398439893a798b4b1a4b293a293a39253b13210
private theorem box30316_1_gram5_checked : box30316_1_gram5.checkToFrom row30316Orientation.signs (fun _ => false) box30316_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box30316_1_gram5_run (by decide +kernel)

private def box30316_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_1_gram4_right.bind (run row30316Orientation.signs 29 0x604242a1605140515021213064ba54ba42ba61ba31ba21baba98a498b398a39893a7a2b5a195a9b498b4b1a491a4ba94b194b293615260323210))).map Grid.toRows)
private def box30316_1_gram6_run0 : Option (Grid 12) := box30316_1_gram6_run0Rows.map Grid.ofRows
private theorem box30316_1_gram6_run0_eq : (box30316_1_gram4_right.bind (run row30316Orientation.signs 29 0x604242a1605140515021213064ba54ba42ba61ba31ba21baba98a498b398a39893a7a2b5a195a9b498b4b1a491a4ba94b194b293615260323210)) = box30316_1_gram6_run0 := by decide +kernel

private theorem box30316_1_gram6_run : box30316_1_gram4_right.bind (run row30316Orientation.signs 29 0x604242a1605140515021213064ba54ba42ba61ba31ba21baba98a498b398a39893a7a2b5a195a9b498b4b1a491a4ba94b194b293615260323210) = box30316_1_gram6_run0 :=
  box30316_1_gram6_run0_eq

def box30316_1_gram6 : Tree 12 := .close 29 0x604242a1605140515021213064ba54ba42ba61ba31ba21baba98a498b398a39893a7a2b5a195a9b498b4b1a491a4ba94b194b293615260323210
private theorem box30316_1_gram6_checked : box30316_1_gram6.checkToFrom row30316Orientation.signs (fun _ => false) box30316_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box30316_1_gram6_run (by decide +kernel)

def box30316_1_gram4 : Tree 12 := .split 45 0x65ba63ba31ba21baba98b498b39893a7a2b5b2a5a265a9b498b4b1a4b293a392321065ba31ba21baba98b498b39893a7b2a5a265a9b498b4b49898b4b1a4b19465bab498a39898b4ba98b49898b4b49898b4429364b943b9b498 9 10 (147178652466745) box30316_1_gram5 box30316_1_gram6
private theorem box30316_1_gram4_checked : box30316_1_gram4.checkToFrom row30316Orientation.signs (fun _ => false) box30316_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box30316_1_gram4_run box30316_1_gram4_left_eq box30316_1_gram4_right_eq box30316_1_gram5_checked box30316_1_gram6_checked

private def box30316_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_1_gram3_right.bind (run row30316Orientation.signs 1 0xa398))).map Grid.toRows)
private def box30316_1_gram7_run0 : Option (Grid 12) := box30316_1_gram7_run0Rows.map Grid.ofRows
private theorem box30316_1_gram7_run0_eq : (box30316_1_gram3_right.bind (run row30316Orientation.signs 1 0xa398)) = box30316_1_gram7_run0 := by decide +kernel

private theorem box30316_1_gram7_run : box30316_1_gram3_right.bind (run row30316Orientation.signs 1 0xa398) = box30316_1_gram7_run0 :=
  box30316_1_gram7_run0_eq

private def box30316_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_1_gram7_run0 0 0 9 10 (149354638340523) false).map Grid.toRows)
private def box30316_1_gram7_left : Option (Grid 12) := box30316_1_gram7_leftRows.map Grid.ofRows
private theorem box30316_1_gram7_left_eq : splitChild? row30316Orientation.signs box30316_1_gram7_run0 0 0 9 10 (149354638340523) false = box30316_1_gram7_left := by decide +kernel

private def box30316_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_1_gram7_run0 0 0 9 10 (149354638340523) true).map Grid.toRows)
private def box30316_1_gram7_right : Option (Grid 12) := box30316_1_gram7_rightRows.map Grid.ofRows
private theorem box30316_1_gram7_right_eq : splitChild? row30316Orientation.signs box30316_1_gram7_run0 0 0 9 10 (149354638340523) true = box30316_1_gram7_right := by decide +kernel

private def box30316_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_1_gram7_left.bind (run row30316Orientation.signs 7 0x91a221a953a7719575a972a9a295))).map Grid.toRows)
private def box30316_1_gram8_run0 : Option (Grid 12) := box30316_1_gram8_run0Rows.map Grid.ofRows
private theorem box30316_1_gram8_run0_eq : (box30316_1_gram7_left.bind (run row30316Orientation.signs 7 0x91a221a953a7719575a972a9a295)) = box30316_1_gram8_run0 := by decide +kernel

private theorem box30316_1_gram8_run : box30316_1_gram7_left.bind (run row30316Orientation.signs 7 0x91a221a953a7719575a972a9a295) = box30316_1_gram8_run0 :=
  box30316_1_gram8_run0_eq

private def box30316_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_1_gram8_run0 0 0 8 9 (85872992000666) false).map Grid.toRows)
private def box30316_1_gram8_left : Option (Grid 12) := box30316_1_gram8_leftRows.map Grid.ofRows
private theorem box30316_1_gram8_left_eq : splitChild? row30316Orientation.signs box30316_1_gram8_run0 0 0 8 9 (85872992000666) false = box30316_1_gram8_left := by decide +kernel

private def box30316_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_1_gram8_run0 0 0 8 9 (85872992000666) true).map Grid.toRows)
private def box30316_1_gram8_right : Option (Grid 12) := box30316_1_gram8_rightRows.map Grid.ofRows
private theorem box30316_1_gram8_right_eq : splitChild? row30316Orientation.signs box30316_1_gram8_run0 0 0 8 9 (85872992000666) true = box30316_1_gram8_right := by decide +kernel

private def box30316_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_1_gram8_left.bind (run row30316Orientation.signs 9 0xb2a1b2a5a265b1a4b19465baba98b4985398))).map Grid.toRows)
private def box30316_1_gram9_run0 : Option (Grid 12) := box30316_1_gram9_run0Rows.map Grid.ofRows
private theorem box30316_1_gram9_run0_eq : (box30316_1_gram8_left.bind (run row30316Orientation.signs 9 0xb2a1b2a5a265b1a4b19465baba98b4985398)) = box30316_1_gram9_run0 := by decide +kernel

private theorem box30316_1_gram9_run : box30316_1_gram8_left.bind (run row30316Orientation.signs 9 0xb2a1b2a5a265b1a4b19465baba98b4985398) = box30316_1_gram9_run0 :=
  box30316_1_gram9_run0_eq

private def box30316_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_1_gram9_run0 0 0 9 10 (131210374704586) false).map Grid.toRows)
private def box30316_1_gram9_left : Option (Grid 12) := box30316_1_gram9_leftRows.map Grid.ofRows
private theorem box30316_1_gram9_left_eq : splitChild? row30316Orientation.signs box30316_1_gram9_run0 0 0 9 10 (131210374704586) false = box30316_1_gram9_left := by decide +kernel

private def box30316_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_1_gram9_run0 0 0 9 10 (131210374704586) true).map Grid.toRows)
private def box30316_1_gram9_right : Option (Grid 12) := box30316_1_gram9_rightRows.map Grid.ofRows
private theorem box30316_1_gram9_right_eq : splitChild? row30316Orientation.signs box30316_1_gram9_run0 0 0 9 10 (131210374704586) true = box30316_1_gram9_right := by decide +kernel

private def box30316_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_1_gram9_left.bind (run row30316Orientation.signs 32 0xb32121303120321032a9b39893a731b592a5b265a265b1a4b593a29365a2b1a2a3925362b2a121303120321032a921a9b39893a731b592a5a195b265a265b1a4b194a29365a291a2a392321032a921a993a753a731b5a195b194a29391a2a392321031ba75a963a953a921a993a796a592a5))).map Grid.toRows)
private def box30316_1_gram10_run0 : Option (Grid 12) := box30316_1_gram10_run0Rows.map Grid.ofRows
private theorem box30316_1_gram10_run0_eq : (box30316_1_gram9_left.bind (run row30316Orientation.signs 32 0xb32121303120321032a9b39893a731b592a5b265a265b1a4b593a29365a2b1a2a3925362b2a121303120321032a921a9b39893a731b592a5a195b265a265b1a4b194a29365a291a2a392321032a921a993a753a731b5a195b194a29391a2a392321031ba75a963a953a921a993a796a592a5)) = box30316_1_gram10_run0 := by decide +kernel

private def box30316_1_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_1_gram10_run0.bind (run row30316Orientation.signs 25 0xb32121303120321032a9b39893a731b592a5b265a265b1a4b593a29365a2b1a2a3925362b2a121303120321032a921a9b398))).map Grid.toRows)
private def box30316_1_gram10_run32 : Option (Grid 12) := box30316_1_gram10_run32Rows.map Grid.ofRows
private theorem box30316_1_gram10_run32_eq : (box30316_1_gram10_run0.bind (run row30316Orientation.signs 25 0xb32121303120321032a9b39893a731b592a5b265a265b1a4b593a29365a2b1a2a3925362b2a121303120321032a921a9b398)) = box30316_1_gram10_run32 := by decide +kernel

private theorem box30316_1_gram10_run : box30316_1_gram9_left.bind (run row30316Orientation.signs 57 0xb32121303120321032a9b39893a731b592a5b265a265b1a4b593a29365a2b1a2a3925362b2a121303120321032a921a9b39893a731b592a5a195b265a265b1a4b194a29365a291a2a392321032a921a993a753a731b5a195b194a29391a2a392321031ba75a963a953a921a993a796a592a5) = box30316_1_gram10_run32 :=
  run_from_eq row30316Orientation.signs 32 25 0xb32121303120321032a9b39893a731b592a5b265a265b1a4b593a29365a2b1a2a3925362b2a121303120321032a921a9b39893a731b592a5a195b265a265b1a4b194a29365a291a2a392321032a921a993a753a731b5a195b194a29391a2a392321031ba75a963a953a921a993a796a592a5 box30316_1_gram10_run0_eq (box30316_1_gram10_run32_eq)

def box30316_1_gram10 : Tree 12 := .close 57 0xb32121303120321032a9b39893a731b592a5b265a265b1a4b593a29365a2b1a2a3925362b2a121303120321032a921a9b39893a731b592a5a195b265a265b1a4b194a29365a291a2a392321032a921a993a753a731b5a195b194a29391a2a392321031ba75a963a953a921a993a796a592a5
private theorem box30316_1_gram10_checked : box30316_1_gram10.checkToFrom row30316Orientation.signs (fun _ => false) box30316_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box30316_1_gram10_run (by decide +kernel)

private def box30316_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_1_gram9_right.bind (run row30316Orientation.signs 32 0xb310b1a631b5a195b165b1a4b59365a2b1a291a25362b062b0326032b2a1ba61213061203120321063ba61ba31ba21ba61a9b39893a753a7a69796a5a1956175b265a265b1a471a4b293a293b1a291a2a39260322130321096ba65ba63ba31ba21ba75a9ba98a39893a7a697a19591a4))).map Grid.toRows)
private def box30316_1_gram11_run0 : Option (Grid 12) := box30316_1_gram11_run0Rows.map Grid.ofRows
private theorem box30316_1_gram11_run0_eq : (box30316_1_gram9_right.bind (run row30316Orientation.signs 32 0xb310b1a631b5a195b165b1a4b59365a2b1a291a25362b062b0326032b2a1ba61213061203120321063ba61ba31ba21ba61a9b39893a753a7a69796a5a1956175b265a265b1a471a4b293a293b1a291a2a39260322130321096ba65ba63ba31ba21ba75a9ba98a39893a7a697a19591a4)) = box30316_1_gram11_run0 := by decide +kernel

private def box30316_1_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_1_gram11_run0.bind (run row30316Orientation.signs 24 0xb310b1a631b5a195b165b1a4b59365a2b1a291a25362b062b0326032b2a1ba61213061203120321063ba61ba31ba21ba))).map Grid.toRows)
private def box30316_1_gram11_run32 : Option (Grid 12) := box30316_1_gram11_run32Rows.map Grid.ofRows
private theorem box30316_1_gram11_run32_eq : (box30316_1_gram11_run0.bind (run row30316Orientation.signs 24 0xb310b1a631b5a195b165b1a4b59365a2b1a291a25362b062b0326032b2a1ba61213061203120321063ba61ba31ba21ba)) = box30316_1_gram11_run32 := by decide +kernel

private theorem box30316_1_gram11_run : box30316_1_gram9_right.bind (run row30316Orientation.signs 56 0xb310b1a631b5a195b165b1a4b59365a2b1a291a25362b062b0326032b2a1ba61213061203120321063ba61ba31ba21ba61a9b39893a753a7a69796a5a1956175b265a265b1a471a4b293a293b1a291a2a39260322130321096ba65ba63ba31ba21ba75a9ba98a39893a7a697a19591a4) = box30316_1_gram11_run32 :=
  run_from_eq row30316Orientation.signs 32 24 0xb310b1a631b5a195b165b1a4b59365a2b1a291a25362b062b0326032b2a1ba61213061203120321063ba61ba31ba21ba61a9b39893a753a7a69796a5a1956175b265a265b1a471a4b293a293b1a291a2a39260322130321096ba65ba63ba31ba21ba75a9ba98a39893a7a697a19591a4 box30316_1_gram11_run0_eq (box30316_1_gram11_run32_eq)

def box30316_1_gram11 : Tree 12 := .close 56 0xb310b1a631b5a195b165b1a4b59365a2b1a291a25362b062b0326032b2a1ba61213061203120321063ba61ba31ba21ba61a9b39893a753a7a69796a5a1956175b265a265b1a471a4b293a293b1a291a2a39260322130321096ba65ba63ba31ba21ba75a9ba98a39893a7a697a19591a4
private theorem box30316_1_gram11_checked : box30316_1_gram11.checkToFrom row30316Orientation.signs (fun _ => false) box30316_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box30316_1_gram11_run (by decide +kernel)

def box30316_1_gram9 : Tree 12 := .split 9 0xb2a1b2a5a265b1a4b19465baba98b4985398 9 10 (131210374704586) box30316_1_gram10 box30316_1_gram11
private theorem box30316_1_gram9_checked : box30316_1_gram9.checkToFrom row30316Orientation.signs (fun _ => false) box30316_1_gram8_left = true :=
  Tree.checkToFrom_split_eq box30316_1_gram9_run box30316_1_gram9_left_eq box30316_1_gram9_right_eq box30316_1_gram10_checked box30316_1_gram11_checked

private def box30316_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_1_gram8_right.bind (run row30316Orientation.signs 32 0xb53131b0b130b0a4a0b3b1a2b062b032603240a14051321054ba31ba21bab265a0b350b3b593b293a073b062b152b03270326032b2a13120321063ba31ba21ba53a9b39893a7b265a265b1a4b194b293321065ba31a8ba98b498a39853988194))).map Grid.toRows)
private def box30316_1_gram12_run0 : Option (Grid 12) := box30316_1_gram12_run0Rows.map Grid.ofRows
private theorem box30316_1_gram12_run0_eq : (box30316_1_gram8_right.bind (run row30316Orientation.signs 32 0xb53131b0b130b0a4a0b3b1a2b062b032603240a14051321054ba31ba21bab265a0b350b3b593b293a073b062b152b03270326032b2a13120321063ba31ba21ba53a9b39893a7b265a265b1a4b194b293321065ba31a8ba98b498a39853988194)) = box30316_1_gram12_run0 := by decide +kernel

private def box30316_1_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_1_gram12_run0.bind (run row30316Orientation.signs 16 0xb53131b0b130b0a4a0b3b1a2b062b032603240a14051321054ba31ba21bab265))).map Grid.toRows)
private def box30316_1_gram12_run32 : Option (Grid 12) := box30316_1_gram12_run32Rows.map Grid.ofRows
private theorem box30316_1_gram12_run32_eq : (box30316_1_gram12_run0.bind (run row30316Orientation.signs 16 0xb53131b0b130b0a4a0b3b1a2b062b032603240a14051321054ba31ba21bab265)) = box30316_1_gram12_run32 := by decide +kernel

private theorem box30316_1_gram12_run : box30316_1_gram8_right.bind (run row30316Orientation.signs 48 0xb53131b0b130b0a4a0b3b1a2b062b032603240a14051321054ba31ba21bab265a0b350b3b593b293a073b062b152b03270326032b2a13120321063ba31ba21ba53a9b39893a7b265a265b1a4b194b293321065ba31a8ba98b498a39853988194) = box30316_1_gram12_run32 :=
  run_from_eq row30316Orientation.signs 32 16 0xb53131b0b130b0a4a0b3b1a2b062b032603240a14051321054ba31ba21bab265a0b350b3b593b293a073b062b152b03270326032b2a13120321063ba31ba21ba53a9b39893a7b265a265b1a4b194b293321065ba31a8ba98b498a39853988194 box30316_1_gram12_run0_eq (box30316_1_gram12_run32_eq)

def box30316_1_gram12 : Tree 12 := .close 48 0xb53131b0b130b0a4a0b3b1a2b062b032603240a14051321054ba31ba21bab265a0b350b3b593b293a073b062b152b03270326032b2a13120321063ba31ba21ba53a9b39893a7b265a265b1a4b194b293321065ba31a8ba98b498a39853988194
private theorem box30316_1_gram12_checked : box30316_1_gram12.checkToFrom row30316Orientation.signs (fun _ => false) box30316_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box30316_1_gram12_run (by decide +kernel)

def box30316_1_gram8 : Tree 12 := .split 7 0x91a221a953a7719575a972a9a295 8 9 (85872992000666) box30316_1_gram9 box30316_1_gram12
private theorem box30316_1_gram8_checked : box30316_1_gram8.checkToFrom row30316Orientation.signs (fun _ => false) box30316_1_gram7_left = true :=
  Tree.checkToFrom_split_eq box30316_1_gram8_run box30316_1_gram8_left_eq box30316_1_gram8_right_eq box30316_1_gram9_checked box30316_1_gram12_checked

private def box30316_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_1_gram7_right.bind (run row30316Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30316_1_gram13_run0 : Option (Grid 12) := box30316_1_gram13_run0Rows.map Grid.ofRows
private theorem box30316_1_gram13_run0_eq : (box30316_1_gram7_right.bind (run row30316Orientation.signs 1 0xa098)) = box30316_1_gram13_run0 := by decide +kernel

private theorem box30316_1_gram13_run : box30316_1_gram7_right.bind (run row30316Orientation.signs 1 0xa098) = box30316_1_gram13_run0 :=
  box30316_1_gram13_run0_eq

def box30316_1_gram13 : Tree 12 := .close 1 0xa098
private theorem box30316_1_gram13_checked : box30316_1_gram13.checkToFrom row30316Orientation.signs (fun _ => false) box30316_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box30316_1_gram13_run (by decide +kernel)

def box30316_1_gram7 : Tree 12 := .split 1 0xa398 9 10 (149354638340523) box30316_1_gram8 box30316_1_gram13
private theorem box30316_1_gram7_checked : box30316_1_gram7.checkToFrom row30316Orientation.signs (fun _ => false) box30316_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box30316_1_gram7_run box30316_1_gram7_left_eq box30316_1_gram7_right_eq box30316_1_gram8_checked box30316_1_gram13_checked

def box30316_1_gram3 : Tree 12 := .split 2 0x96ba91a4 8 9 (62142239410324) box30316_1_gram4 box30316_1_gram7
private theorem box30316_1_gram3_checked : box30316_1_gram3.checkToFrom row30316Orientation.signs (fun _ => false) box30316_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box30316_1_gram3_run box30316_1_gram3_left_eq box30316_1_gram3_right_eq box30316_1_gram4_checked box30316_1_gram7_checked

def box30316_1_gram1 : Tree 12 := .split 3 0xa26565baba65 9 10 (113066111068650) box30316_1_gram2 box30316_1_gram3
private theorem box30316_1_gram1_checked : box30316_1_gram1.checkToFrom row30316Orientation.signs (fun _ => false) box30316_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box30316_1_gram1_run box30316_1_gram1_left_eq box30316_1_gram1_right_eq box30316_1_gram2_checked box30316_1_gram3_checked

private def box30316_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_1_gram0_right.bind (run row30316Orientation.signs 19 0x21a931a88194985391a221a953a7a387a2658792a97265ba75985398a2958295ba659184a983))).map Grid.toRows)
private def box30316_1_gram14_run0 : Option (Grid 12) := box30316_1_gram14_run0Rows.map Grid.ofRows
private theorem box30316_1_gram14_run0_eq : (box30316_1_gram0_right.bind (run row30316Orientation.signs 19 0x21a931a88194985391a221a953a7a387a2658792a97265ba75985398a2958295ba659184a983)) = box30316_1_gram14_run0 := by decide +kernel

private theorem box30316_1_gram14_run : box30316_1_gram0_right.bind (run row30316Orientation.signs 19 0x21a931a88194985391a221a953a7a387a2658792a97265ba75985398a2958295ba659184a983) = box30316_1_gram14_run0 :=
  box30316_1_gram14_run0_eq

private def box30316_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_1_gram14_run0 0 0 9 10 (87368229672916) false).map Grid.toRows)
private def box30316_1_gram14_left : Option (Grid 12) := box30316_1_gram14_leftRows.map Grid.ofRows
private theorem box30316_1_gram14_left_eq : splitChild? row30316Orientation.signs box30316_1_gram14_run0 0 0 9 10 (87368229672916) false = box30316_1_gram14_left := by decide +kernel

private def box30316_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_1_gram14_run0 0 0 9 10 (87368229672916) true).map Grid.toRows)
private def box30316_1_gram14_right : Option (Grid 12) := box30316_1_gram14_rightRows.map Grid.ofRows
private theorem box30316_1_gram14_right_eq : splitChild? row30316Orientation.signs box30316_1_gram14_run0 0 0 9 10 (87368229672916) true = box30316_1_gram14_right := by decide +kernel

private def box30316_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_1_gram14_left.bind (run row30316Orientation.signs 5 0x21a921a5a295a19591a4))).map Grid.toRows)
private def box30316_1_gram15_run0 : Option (Grid 12) := box30316_1_gram15_run0Rows.map Grid.ofRows
private theorem box30316_1_gram15_run0_eq : (box30316_1_gram14_left.bind (run row30316Orientation.signs 5 0x21a921a5a295a19591a4)) = box30316_1_gram15_run0 := by decide +kernel

private theorem box30316_1_gram15_run : box30316_1_gram14_left.bind (run row30316Orientation.signs 5 0x21a921a5a295a19591a4) = box30316_1_gram15_run0 :=
  box30316_1_gram15_run0_eq

def box30316_1_gram15 : Tree 12 := .close 5 0x21a921a5a295a19591a4
private theorem box30316_1_gram15_checked : box30316_1_gram15.checkToFrom row30316Orientation.signs (fun _ => false) box30316_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box30316_1_gram15_run (by decide +kernel)

private def box30316_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_1_gram14_right.bind (run row30316Orientation.signs 32 0xa93292a1a2818251823121303120321032a921a931a893a792a5a26591a4819485938293a98365a291a2312021a993a792a5a265a293a98365a2321021a9a39893a7a293a3923210))).map Grid.toRows)
private def box30316_1_gram16_run0 : Option (Grid 12) := box30316_1_gram16_run0Rows.map Grid.ofRows
private theorem box30316_1_gram16_run0_eq : (box30316_1_gram14_right.bind (run row30316Orientation.signs 32 0xa93292a1a2818251823121303120321032a921a931a893a792a5a26591a4819485938293a98365a291a2312021a993a792a5a265a293a98365a2321021a9a39893a7a293a3923210)) = box30316_1_gram16_run0 := by decide +kernel

private def box30316_1_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_1_gram16_run0.bind (run row30316Orientation.signs 4 0xa93292a1a2818251))).map Grid.toRows)
private def box30316_1_gram16_run32 : Option (Grid 12) := box30316_1_gram16_run32Rows.map Grid.ofRows
private theorem box30316_1_gram16_run32_eq : (box30316_1_gram16_run0.bind (run row30316Orientation.signs 4 0xa93292a1a2818251)) = box30316_1_gram16_run32 := by decide +kernel

private theorem box30316_1_gram16_run : box30316_1_gram14_right.bind (run row30316Orientation.signs 36 0xa93292a1a2818251823121303120321032a921a931a893a792a5a26591a4819485938293a98365a291a2312021a993a792a5a265a293a98365a2321021a9a39893a7a293a3923210) = box30316_1_gram16_run32 :=
  run_from_eq row30316Orientation.signs 32 4 0xa93292a1a2818251823121303120321032a921a931a893a792a5a26591a4819485938293a98365a291a2312021a993a792a5a265a293a98365a2321021a9a39893a7a293a3923210 box30316_1_gram16_run0_eq (box30316_1_gram16_run32_eq)

def box30316_1_gram16 : Tree 12 := .close 36 0xa93292a1a2818251823121303120321032a921a931a893a792a5a26591a4819485938293a98365a291a2312021a993a792a5a265a293a98365a2321021a9a39893a7a293a3923210
private theorem box30316_1_gram16_checked : box30316_1_gram16.checkToFrom row30316Orientation.signs (fun _ => false) box30316_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box30316_1_gram16_run (by decide +kernel)

def box30316_1_gram14 : Tree 12 := .split 19 0x21a931a88194985391a221a953a7a387a2658792a97265ba75985398a2958295ba659184a983 9 10 (87368229672916) box30316_1_gram15 box30316_1_gram16
private theorem box30316_1_gram14_checked : box30316_1_gram14.checkToFrom row30316Orientation.signs (fun _ => false) box30316_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box30316_1_gram14_run box30316_1_gram14_left_eq box30316_1_gram14_right_eq box30316_1_gram15_checked box30316_1_gram16_checked

def box30316_1_gram0 : Tree 12 := .split 5 0x65ba85a661a5ba6565a2 8 9 (109603744591009) box30316_1_gram1 box30316_1_gram14
private theorem box30316_1_gram0_checked : box30316_1_gram0.checkToFrom row30316Orientation.signs (fun _ => false) box30316_1_start = true :=
  Tree.checkToFrom_split_eq box30316_1_gram0_run box30316_1_gram0_left_eq box30316_1_gram0_right_eq box30316_1_gram1_checked box30316_1_gram14_checked

def box30316_1 : CoherenceTree 12 := .box box30316_1_gram0

theorem box30316_1_checked : box30316_1.withAngles row30316Pattern row30316Orientation.signs row30316Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30316Pattern) (s := row30316Orientation.signs) (cuts := row30316Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box30316_1_gram0)
    box30316_1_start_eq box30316_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
