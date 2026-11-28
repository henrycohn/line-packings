module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30373 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30373_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30373Pattern row30373Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box30373_3_start : Option (Grid 12) := box30373_3_startRows.map Grid.ofRows
private theorem box30373_3_start_eq : (some (angleStart row30373Pattern row30373Cuts (204896190859312, 205265626766245))) = box30373_3_start := by decide +kernel

private def box30373_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_start.bind (run row30373Orientation.signs 3 0x95739273a072))).map Grid.toRows)
private def box30373_3_gram0_run0 : Option (Grid 12) := box30373_3_gram0_run0Rows.map Grid.ofRows
private theorem box30373_3_gram0_run0_eq : (box30373_3_start.bind (run row30373Orientation.signs 3 0x95739273a072)) = box30373_3_gram0_run0 := by decide +kernel

private theorem box30373_3_gram0_run : box30373_3_start.bind (run row30373Orientation.signs 3 0x95739273a072) = box30373_3_gram0_run0 :=
  box30373_3_gram0_run0_eq

private def box30373_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_3_gram0_run0 0 0 0 5 (104679413060277) false).map Grid.toRows)
private def box30373_3_gram0_left : Option (Grid 12) := box30373_3_gram0_leftRows.map Grid.ofRows
private theorem box30373_3_gram0_left_eq : splitChild? row30373Orientation.signs box30373_3_gram0_run0 0 0 0 5 (104679413060277) false = box30373_3_gram0_left := by decide +kernel

private def box30373_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_3_gram0_run0 0 0 0 5 (104679413060277) true).map Grid.toRows)
private def box30373_3_gram0_right : Option (Grid 12) := box30373_3_gram0_rightRows.map Grid.ofRows
private theorem box30373_3_gram0_right_eq : splitChild? row30373Orientation.signs box30373_3_gram0_run0 0 0 0 5 (104679413060277) true = box30373_3_gram0_right := by decide +kernel

private theorem box30373_3_gram1_run : box30373_3_gram0_left.bind (run row30373Orientation.signs 0 0x0) = box30373_3_gram0_left :=
  run_from_zero row30373Orientation.signs 0 box30373_3_gram0_left

private def box30373_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_3_gram0_left 0 0 0 9 (117716203992462) false).map Grid.toRows)
private def box30373_3_gram1_left : Option (Grid 12) := box30373_3_gram1_leftRows.map Grid.ofRows
private theorem box30373_3_gram1_left_eq : splitChild? row30373Orientation.signs box30373_3_gram0_left 0 0 0 9 (117716203992462) false = box30373_3_gram1_left := by decide +kernel

private def box30373_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_3_gram0_left 0 0 0 9 (117716203992462) true).map Grid.toRows)
private def box30373_3_gram1_right : Option (Grid 12) := box30373_3_gram1_rightRows.map Grid.ofRows
private theorem box30373_3_gram1_right_eq : splitChild? row30373Orientation.signs box30373_3_gram0_left 0 0 0 9 (117716203992462) true = box30373_3_gram1_right := by decide +kernel

private def box30373_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram1_left.bind (run row30373Orientation.signs 2 0x32707093))).map Grid.toRows)
private def box30373_3_gram2_run0 : Option (Grid 12) := box30373_3_gram2_run0Rows.map Grid.ofRows
private theorem box30373_3_gram2_run0_eq : (box30373_3_gram1_left.bind (run row30373Orientation.signs 2 0x32707093)) = box30373_3_gram2_run0 := by decide +kernel

private theorem box30373_3_gram2_run : box30373_3_gram1_left.bind (run row30373Orientation.signs 2 0x32707093) = box30373_3_gram2_run0 :=
  box30373_3_gram2_run0_eq

private def box30373_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_3_gram2_run0 0 0 0 5 (60753839108459) false).map Grid.toRows)
private def box30373_3_gram2_left : Option (Grid 12) := box30373_3_gram2_leftRows.map Grid.ofRows
private theorem box30373_3_gram2_left_eq : splitChild? row30373Orientation.signs box30373_3_gram2_run0 0 0 0 5 (60753839108459) false = box30373_3_gram2_left := by decide +kernel

private def box30373_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_3_gram2_run0 0 0 0 5 (60753839108459) true).map Grid.toRows)
private def box30373_3_gram2_right : Option (Grid 12) := box30373_3_gram2_rightRows.map Grid.ofRows
private theorem box30373_3_gram2_right_eq : splitChild? row30373Orientation.signs box30373_3_gram2_run0 0 0 0 5 (60753839108459) true = box30373_3_gram2_right := by decide +kernel

private def box30373_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram2_left.bind (run row30373Orientation.signs 2 0x20512150))).map Grid.toRows)
private def box30373_3_gram3_run0 : Option (Grid 12) := box30373_3_gram3_run0Rows.map Grid.ofRows
private theorem box30373_3_gram3_run0_eq : (box30373_3_gram2_left.bind (run row30373Orientation.signs 2 0x20512150)) = box30373_3_gram3_run0 := by decide +kernel

private theorem box30373_3_gram3_run : box30373_3_gram2_left.bind (run row30373Orientation.signs 2 0x20512150) = box30373_3_gram3_run0 :=
  box30373_3_gram3_run0_eq

def box30373_3_gram3 : Tree 12 := .close 2 0x20512150
private theorem box30373_3_gram3_checked : box30373_3_gram3.checkToFrom row30373Orientation.signs (fun _ => false) box30373_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box30373_3_gram3_run (by decide +kernel)

private def box30373_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram2_right.bind (run row30373Orientation.signs 13 0x92b7b29772858253923032703120821080739053705321509530))).map Grid.toRows)
private def box30373_3_gram4_run0 : Option (Grid 12) := box30373_3_gram4_run0Rows.map Grid.ofRows
private theorem box30373_3_gram4_run0_eq : (box30373_3_gram2_right.bind (run row30373Orientation.signs 13 0x92b7b29772858253923032703120821080739053705321509530)) = box30373_3_gram4_run0 := by decide +kernel

private theorem box30373_3_gram4_run : box30373_3_gram2_right.bind (run row30373Orientation.signs 13 0x92b7b29772858253923032703120821080739053705321509530) = box30373_3_gram4_run0 :=
  box30373_3_gram4_run0_eq

private def box30373_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_3_gram4_run0 0 0 0 9 (83625553206984) false).map Grid.toRows)
private def box30373_3_gram4_left : Option (Grid 12) := box30373_3_gram4_leftRows.map Grid.ofRows
private theorem box30373_3_gram4_left_eq : splitChild? row30373Orientation.signs box30373_3_gram4_run0 0 0 0 9 (83625553206984) false = box30373_3_gram4_left := by decide +kernel

private def box30373_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_3_gram4_run0 0 0 0 9 (83625553206984) true).map Grid.toRows)
private def box30373_3_gram4_right : Option (Grid 12) := box30373_3_gram4_rightRows.map Grid.ofRows
private theorem box30373_3_gram4_right_eq : splitChild? row30373Orientation.signs box30373_3_gram4_run0 0 0 0 9 (83625553206984) true = box30373_3_gram4_right := by decide +kernel

private def box30373_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram4_left.bind (run row30373Orientation.signs 4 0x9230321031909120))).map Grid.toRows)
private def box30373_3_gram5_run0 : Option (Grid 12) := box30373_3_gram5_run0Rows.map Grid.ofRows
private theorem box30373_3_gram5_run0_eq : (box30373_3_gram4_left.bind (run row30373Orientation.signs 4 0x9230321031909120)) = box30373_3_gram5_run0 := by decide +kernel

private theorem box30373_3_gram5_run : box30373_3_gram4_left.bind (run row30373Orientation.signs 4 0x9230321031909120) = box30373_3_gram5_run0 :=
  box30373_3_gram5_run0_eq

def box30373_3_gram5 : Tree 12 := .close 4 0x9230321031909120
private theorem box30373_3_gram5_checked : box30373_3_gram5.checkToFrom row30373Orientation.signs (fun _ => false) box30373_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box30373_3_gram5_run (by decide +kernel)

private def box30373_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram4_right.bind (run row30373Orientation.signs 32 0x3120321032a721a7a2b6b2a671a57285a194a5738253a972a372ba62a932a532ba803150a2309230a320321031a8a2b6a194a983a972a372a072ba62b062a081ba80a320a2b660b5a194a972a072ba62b062a081ba80b580a2b660b5a19465b2a972a072b062a081ba80b580a2b660b5a19465b2ba72a972b062a081b580a2b660b5a19465b2a972b062ba80b5809120b297a2b660b5a08465b2b062405184905490ba80b58092b7b297b097a0849783807398536072b06295327032405184905490923092b7b29772859853845382534392a07260729532425140515490439032509230321095834091319098309120))).map Grid.toRows)
private def box30373_3_gram6_run0 : Option (Grid 12) := box30373_3_gram6_run0Rows.map Grid.ofRows
private theorem box30373_3_gram6_run0_eq : (box30373_3_gram4_right.bind (run row30373Orientation.signs 32 0x3120321032a721a7a2b6b2a671a57285a194a5738253a972a372ba62a932a532ba803150a2309230a320321031a8a2b6a194a983a972a372a072ba62b062a081ba80a320a2b660b5a194a972a072ba62b062a081ba80b580a2b660b5a19465b2a972a072b062a081ba80b580a2b660b5a19465b2ba72a972b062a081b580a2b660b5a19465b2a972b062ba80b5809120b297a2b660b5a08465b2b062405184905490ba80b58092b7b297b097a0849783807398536072b06295327032405184905490923092b7b29772859853845382534392a07260729532425140515490439032509230321095834091319098309120)) = box30373_3_gram6_run0 := by decide +kernel

private def box30373_3_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram6_run0.bind (run row30373Orientation.signs 32 0x3120321032a721a7a2b6b2a671a57285a194a5738253a972a372ba62a932a532ba803150a2309230a320321031a8a2b6a194a983a972a372a072ba62b062a081ba80a320a2b660b5a194a972a072ba62b062a081ba80b580a2b660b5a19465b2a972a072b062a081ba80b580a2b660b5a19465b2ba72a972b062a081b580a2b660b5a19465b2a972b062ba80b5809120b297a2b660b5a08465b2b062405184905490ba80b58092b7b297b097a0849783))).map Grid.toRows)
private def box30373_3_gram6_run32 : Option (Grid 12) := box30373_3_gram6_run32Rows.map Grid.ofRows
private theorem box30373_3_gram6_run32_eq : (box30373_3_gram6_run0.bind (run row30373Orientation.signs 32 0x3120321032a721a7a2b6b2a671a57285a194a5738253a972a372ba62a932a532ba803150a2309230a320321031a8a2b6a194a983a972a372a072ba62b062a081ba80a320a2b660b5a194a972a072ba62b062a081ba80b580a2b660b5a19465b2a972a072b062a081ba80b580a2b660b5a19465b2ba72a972b062a081b580a2b660b5a19465b2a972b062ba80b5809120b297a2b660b5a08465b2b062405184905490ba80b58092b7b297b097a0849783)) = box30373_3_gram6_run32 := by decide +kernel

private def box30373_3_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram6_run32.bind (run row30373Orientation.signs 32 0x3120321032a721a7a2b6b2a671a57285a194a5738253a972a372ba62a932a532ba803150a2309230a320321031a8a2b6a194a983a972a372a072ba62b062a081ba80a320a2b660b5a194a972a072ba62b062a081ba80b580a2b660b5a19465b2a972a072b062a081ba80b580a2b660b5))).map Grid.toRows)
private def box30373_3_gram6_run64 : Option (Grid 12) := box30373_3_gram6_run64Rows.map Grid.ofRows
private theorem box30373_3_gram6_run64_eq : (box30373_3_gram6_run32.bind (run row30373Orientation.signs 32 0x3120321032a721a7a2b6b2a671a57285a194a5738253a972a372ba62a932a532ba803150a2309230a320321031a8a2b6a194a983a972a372a072ba62b062a081ba80a320a2b660b5a194a972a072ba62b062a081ba80b580a2b660b5a19465b2a972a072b062a081ba80b580a2b660b5)) = box30373_3_gram6_run64 := by decide +kernel

private def box30373_3_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram6_run64.bind (run row30373Orientation.signs 24 0x3120321032a721a7a2b6b2a671a57285a194a5738253a972a372ba62a932a532ba803150a2309230a320321031a8a2b6))).map Grid.toRows)
private def box30373_3_gram6_run96 : Option (Grid 12) := box30373_3_gram6_run96Rows.map Grid.ofRows
private theorem box30373_3_gram6_run96_eq : (box30373_3_gram6_run64.bind (run row30373Orientation.signs 24 0x3120321032a721a7a2b6b2a671a57285a194a5738253a972a372ba62a932a532ba803150a2309230a320321031a8a2b6)) = box30373_3_gram6_run96 := by decide +kernel

private theorem box30373_3_gram6_run : box30373_3_gram4_right.bind (run row30373Orientation.signs 120 0x3120321032a721a7a2b6b2a671a57285a194a5738253a972a372ba62a932a532ba803150a2309230a320321031a8a2b6a194a983a972a372a072ba62b062a081ba80a320a2b660b5a194a972a072ba62b062a081ba80b580a2b660b5a19465b2a972a072b062a081ba80b580a2b660b5a19465b2ba72a972b062a081b580a2b660b5a19465b2a972b062ba80b5809120b297a2b660b5a08465b2b062405184905490ba80b58092b7b297b097a0849783807398536072b06295327032405184905490923092b7b29772859853845382534392a07260729532425140515490439032509230321095834091319098309120) = box30373_3_gram6_run96 :=
  run_from_eq row30373Orientation.signs 32 88 0x3120321032a721a7a2b6b2a671a57285a194a5738253a972a372ba62a932a532ba803150a2309230a320321031a8a2b6a194a983a972a372a072ba62b062a081ba80a320a2b660b5a194a972a072ba62b062a081ba80b580a2b660b5a19465b2a972a072b062a081ba80b580a2b660b5a19465b2ba72a972b062a081b580a2b660b5a19465b2a972b062ba80b5809120b297a2b660b5a08465b2b062405184905490ba80b58092b7b297b097a0849783807398536072b06295327032405184905490923092b7b29772859853845382534392a07260729532425140515490439032509230321095834091319098309120 box30373_3_gram6_run0_eq (run_from_eq row30373Orientation.signs 32 56 0x3120321032a721a7a2b6b2a671a57285a194a5738253a972a372ba62a932a532ba803150a2309230a320321031a8a2b6a194a983a972a372a072ba62b062a081ba80a320a2b660b5a194a972a072ba62b062a081ba80b580a2b660b5a19465b2a972a072b062a081ba80b580a2b660b5a19465b2ba72a972b062a081b580a2b660b5a19465b2a972b062ba80b5809120b297a2b660b5a08465b2b062405184905490ba80b58092b7b297b097a0849783 box30373_3_gram6_run32_eq (run_from_eq row30373Orientation.signs 32 24 0x3120321032a721a7a2b6b2a671a57285a194a5738253a972a372ba62a932a532ba803150a2309230a320321031a8a2b6a194a983a972a372a072ba62b062a081ba80a320a2b660b5a194a972a072ba62b062a081ba80b580a2b660b5a19465b2a972a072b062a081ba80b580a2b660b5 box30373_3_gram6_run64_eq (box30373_3_gram6_run96_eq)))

def box30373_3_gram6 : Tree 12 := .close 120 0x3120321032a721a7a2b6b2a671a57285a194a5738253a972a372ba62a932a532ba803150a2309230a320321031a8a2b6a194a983a972a372a072ba62b062a081ba80a320a2b660b5a194a972a072ba62b062a081ba80b580a2b660b5a19465b2a972a072b062a081ba80b580a2b660b5a19465b2ba72a972b062a081b580a2b660b5a19465b2a972b062ba80b5809120b297a2b660b5a08465b2b062405184905490ba80b58092b7b297b097a0849783807398536072b06295327032405184905490923092b7b29772859853845382534392a07260729532425140515490439032509230321095834091319098309120
private theorem box30373_3_gram6_checked : box30373_3_gram6.checkToFrom row30373Orientation.signs (fun _ => false) box30373_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box30373_3_gram6_run (by decide +kernel)

def box30373_3_gram4 : Tree 12 := .split 13 0x92b7b29772858253923032703120821080739053705321509530 0 9 (83625553206984) box30373_3_gram5 box30373_3_gram6
private theorem box30373_3_gram4_checked : box30373_3_gram4.checkToFrom row30373Orientation.signs (fun _ => false) box30373_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box30373_3_gram4_run box30373_3_gram4_left_eq box30373_3_gram4_right_eq box30373_3_gram5_checked box30373_3_gram6_checked

def box30373_3_gram2 : Tree 12 := .split 2 0x32707093 0 5 (60753839108459) box30373_3_gram3 box30373_3_gram4
private theorem box30373_3_gram2_checked : box30373_3_gram2.checkToFrom row30373Orientation.signs (fun _ => false) box30373_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box30373_3_gram2_run box30373_3_gram2_left_eq box30373_3_gram2_right_eq box30373_3_gram3_checked box30373_3_gram4_checked

private theorem box30373_3_gram7_run : box30373_3_gram1_right.bind (run row30373Orientation.signs 0 0x0) = box30373_3_gram1_right :=
  run_from_zero row30373Orientation.signs 0 box30373_3_gram1_right

private def box30373_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_3_gram1_right 0 0 0 5 (60753839108459) false).map Grid.toRows)
private def box30373_3_gram7_left : Option (Grid 12) := box30373_3_gram7_leftRows.map Grid.ofRows
private theorem box30373_3_gram7_left_eq : splitChild? row30373Orientation.signs box30373_3_gram1_right 0 0 0 5 (60753839108459) false = box30373_3_gram7_left := by decide +kernel

private def box30373_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_3_gram1_right 0 0 0 5 (60753839108459) true).map Grid.toRows)
private def box30373_3_gram7_right : Option (Grid 12) := box30373_3_gram7_rightRows.map Grid.ofRows
private theorem box30373_3_gram7_right_eq : splitChild? row30373Orientation.signs box30373_3_gram1_right 0 0 0 5 (60753839108459) true = box30373_3_gram7_right := by decide +kernel

private def box30373_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram7_left.bind (run row30373Orientation.signs 2 0x20512150))).map Grid.toRows)
private def box30373_3_gram8_run0 : Option (Grid 12) := box30373_3_gram8_run0Rows.map Grid.ofRows
private theorem box30373_3_gram8_run0_eq : (box30373_3_gram7_left.bind (run row30373Orientation.signs 2 0x20512150)) = box30373_3_gram8_run0 := by decide +kernel

private theorem box30373_3_gram8_run : box30373_3_gram7_left.bind (run row30373Orientation.signs 2 0x20512150) = box30373_3_gram8_run0 :=
  box30373_3_gram8_run0_eq

def box30373_3_gram8 : Tree 12 := .close 2 0x20512150
private theorem box30373_3_gram8_checked : box30373_3_gram8.checkToFrom row30373Orientation.signs (fun _ => false) box30373_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box30373_3_gram8_run (by decide +kernel)

private def box30373_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram7_right.bind (run row30373Orientation.signs 13 0x917292b7b2977180318092303285807370538210708580532150))).map Grid.toRows)
private def box30373_3_gram9_run0 : Option (Grid 12) := box30373_3_gram9_run0Rows.map Grid.ofRows
private theorem box30373_3_gram9_run0_eq : (box30373_3_gram7_right.bind (run row30373Orientation.signs 13 0x917292b7b2977180318092303285807370538210708580532150)) = box30373_3_gram9_run0 := by decide +kernel

private theorem box30373_3_gram9_run : box30373_3_gram7_right.bind (run row30373Orientation.signs 13 0x917292b7b2977180318092303285807370538210708580532150) = box30373_3_gram9_run0 :=
  box30373_3_gram9_run0_eq

private def box30373_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_3_gram9_run0 0 0 0 9 (161490915379353) false).map Grid.toRows)
private def box30373_3_gram9_left : Option (Grid 12) := box30373_3_gram9_leftRows.map Grid.ofRows
private theorem box30373_3_gram9_left_eq : splitChild? row30373Orientation.signs box30373_3_gram9_run0 0 0 0 9 (161490915379353) false = box30373_3_gram9_left := by decide +kernel

private def box30373_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_3_gram9_run0 0 0 0 9 (161490915379353) true).map Grid.toRows)
private def box30373_3_gram9_right : Option (Grid 12) := box30373_3_gram9_rightRows.map Grid.ofRows
private theorem box30373_3_gram9_right_eq : splitChild? row30373Orientation.signs box30373_3_gram9_run0 0 0 0 9 (161490915379353) true = box30373_3_gram9_right := by decide +kernel

private def box30373_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram9_left.bind (run row30373Orientation.signs 5 0xb1979180b09398539530))).map Grid.toRows)
private def box30373_3_gram10_run0 : Option (Grid 12) := box30373_3_gram10_run0Rows.map Grid.ofRows
private theorem box30373_3_gram10_run0_eq : (box30373_3_gram9_left.bind (run row30373Orientation.signs 5 0xb1979180b09398539530)) = box30373_3_gram10_run0 := by decide +kernel

private theorem box30373_3_gram10_run : box30373_3_gram9_left.bind (run row30373Orientation.signs 5 0xb1979180b09398539530) = box30373_3_gram10_run0 :=
  box30373_3_gram10_run0_eq

private def box30373_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_3_gram10_run0 0 0 0 5 (82716626084368) false).map Grid.toRows)
private def box30373_3_gram10_left : Option (Grid 12) := box30373_3_gram10_leftRows.map Grid.ofRows
private theorem box30373_3_gram10_left_eq : splitChild? row30373Orientation.signs box30373_3_gram10_run0 0 0 0 5 (82716626084368) false = box30373_3_gram10_left := by decide +kernel

private def box30373_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_3_gram10_run0 0 0 0 5 (82716626084368) true).map Grid.toRows)
private def box30373_3_gram10_right : Option (Grid 12) := box30373_3_gram10_rightRows.map Grid.ofRows
private theorem box30373_3_gram10_right_eq : splitChild? row30373Orientation.signs box30373_3_gram10_run0 0 0 0 5 (82716626084368) true = box30373_3_gram10_right := by decide +kernel

private def box30373_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram10_left.bind (run row30373Orientation.signs 5 0x72307285825370533250))).map Grid.toRows)
private def box30373_3_gram11_run0 : Option (Grid 12) := box30373_3_gram11_run0Rows.map Grid.ofRows
private theorem box30373_3_gram11_run0_eq : (box30373_3_gram10_left.bind (run row30373Orientation.signs 5 0x72307285825370533250)) = box30373_3_gram11_run0 := by decide +kernel

private theorem box30373_3_gram11_run : box30373_3_gram10_left.bind (run row30373Orientation.signs 5 0x72307285825370533250) = box30373_3_gram11_run0 :=
  box30373_3_gram11_run0_eq

def box30373_3_gram11 : Tree 12 := .close 5 0x72307285825370533250
private theorem box30373_3_gram11_checked : box30373_3_gram11.checkToFrom row30373Orientation.signs (fun _ => false) box30373_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box30373_3_gram11_run (by decide +kernel)

private def box30373_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram10_right.bind (run row30373Orientation.signs 32 0xa432a2714251432171305420312042a721a7a2b6b2a67285a194a98398538253a24374924392ba72a37295327432703242519541718054309210321092b742a7b297a2b6728582537492439270324091ba814251549092309130713021309510321092b7b297b1977285a194a9839783985382537153a372b172b180718081503150913031209810951092103210b297b097a27672858073825370537692315240919250325091503150215095309510))).map Grid.toRows)
private def box30373_3_gram12_run0 : Option (Grid 12) := box30373_3_gram12_run0Rows.map Grid.ofRows
private theorem box30373_3_gram12_run0_eq : (box30373_3_gram10_right.bind (run row30373Orientation.signs 32 0xa432a2714251432171305420312042a721a7a2b6b2a67285a194a98398538253a24374924392ba72a37295327432703242519541718054309210321092b742a7b297a2b6728582537492439270324091ba814251549092309130713021309510321092b7b297b1977285a194a9839783985382537153a372b172b180718081503150913031209810951092103210b297b097a27672858073825370537692315240919250325091503150215095309510)) = box30373_3_gram12_run0 := by decide +kernel

private def box30373_3_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram12_run0.bind (run row30373Orientation.signs 32 0xa432a2714251432171305420312042a721a7a2b6b2a67285a194a98398538253a24374924392ba72a37295327432703242519541718054309210321092b742a7b297a2b6728582537492439270324091ba814251549092309130713021309510321092b7b297b1977285a194a9839783))).map Grid.toRows)
private def box30373_3_gram12_run32 : Option (Grid 12) := box30373_3_gram12_run32Rows.map Grid.ofRows
private theorem box30373_3_gram12_run32_eq : (box30373_3_gram12_run0.bind (run row30373Orientation.signs 32 0xa432a2714251432171305420312042a721a7a2b6b2a67285a194a98398538253a24374924392ba72a37295327432703242519541718054309210321092b742a7b297a2b6728582537492439270324091ba814251549092309130713021309510321092b7b297b1977285a194a9839783)) = box30373_3_gram12_run32 := by decide +kernel

private def box30373_3_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram12_run32.bind (run row30373Orientation.signs 24 0xa432a2714251432171305420312042a721a7a2b6b2a67285a194a98398538253a24374924392ba72a372953274327032))).map Grid.toRows)
private def box30373_3_gram12_run64 : Option (Grid 12) := box30373_3_gram12_run64Rows.map Grid.ofRows
private theorem box30373_3_gram12_run64_eq : (box30373_3_gram12_run32.bind (run row30373Orientation.signs 24 0xa432a2714251432171305420312042a721a7a2b6b2a67285a194a98398538253a24374924392ba72a372953274327032)) = box30373_3_gram12_run64 := by decide +kernel

private theorem box30373_3_gram12_run : box30373_3_gram10_right.bind (run row30373Orientation.signs 88 0xa432a2714251432171305420312042a721a7a2b6b2a67285a194a98398538253a24374924392ba72a37295327432703242519541718054309210321092b742a7b297a2b6728582537492439270324091ba814251549092309130713021309510321092b7b297b1977285a194a9839783985382537153a372b172b180718081503150913031209810951092103210b297b097a27672858073825370537692315240919250325091503150215095309510) = box30373_3_gram12_run64 :=
  run_from_eq row30373Orientation.signs 32 56 0xa432a2714251432171305420312042a721a7a2b6b2a67285a194a98398538253a24374924392ba72a37295327432703242519541718054309210321092b742a7b297a2b6728582537492439270324091ba814251549092309130713021309510321092b7b297b1977285a194a9839783985382537153a372b172b180718081503150913031209810951092103210b297b097a27672858073825370537692315240919250325091503150215095309510 box30373_3_gram12_run0_eq (run_from_eq row30373Orientation.signs 32 24 0xa432a2714251432171305420312042a721a7a2b6b2a67285a194a98398538253a24374924392ba72a37295327432703242519541718054309210321092b742a7b297a2b6728582537492439270324091ba814251549092309130713021309510321092b7b297b1977285a194a9839783 box30373_3_gram12_run32_eq (box30373_3_gram12_run64_eq))

def box30373_3_gram12 : Tree 12 := .close 88 0xa432a2714251432171305420312042a721a7a2b6b2a67285a194a98398538253a24374924392ba72a37295327432703242519541718054309210321092b742a7b297a2b6728582537492439270324091ba814251549092309130713021309510321092b7b297b1977285a194a9839783985382537153a372b172b180718081503150913031209810951092103210b297b097a27672858073825370537692315240919250325091503150215095309510
private theorem box30373_3_gram12_checked : box30373_3_gram12.checkToFrom row30373Orientation.signs (fun _ => false) box30373_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box30373_3_gram12_run (by decide +kernel)

def box30373_3_gram10 : Tree 12 := .split 5 0xb1979180b09398539530 0 5 (82716626084368) box30373_3_gram11 box30373_3_gram12
private theorem box30373_3_gram10_checked : box30373_3_gram10.checkToFrom row30373Orientation.signs (fun _ => false) box30373_3_gram9_left = true :=
  Tree.checkToFrom_split_eq box30373_3_gram10_run box30373_3_gram10_left_eq box30373_3_gram10_right_eq box30373_3_gram11_checked box30373_3_gram12_checked

private def box30373_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram9_right.bind (run row30373Orientation.signs 13 0x9051915095309510509390539510905391809510985395309130))).map Grid.toRows)
private def box30373_3_gram13_run0 : Option (Grid 12) := box30373_3_gram13_run0Rows.map Grid.ofRows
private theorem box30373_3_gram13_run0_eq : (box30373_3_gram9_right.bind (run row30373Orientation.signs 13 0x9051915095309510509390539510905391809510985395309130)) = box30373_3_gram13_run0 := by decide +kernel

private theorem box30373_3_gram13_run : box30373_3_gram9_right.bind (run row30373Orientation.signs 13 0x9051915095309510509390539510905391809510985395309130) = box30373_3_gram13_run0 :=
  box30373_3_gram13_run0_eq

def box30373_3_gram13 : Tree 12 := .close 13 0x9051915095309510509390539510905391809510985395309130
private theorem box30373_3_gram13_checked : box30373_3_gram13.checkToFrom row30373Orientation.signs (fun _ => false) box30373_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box30373_3_gram13_run (by decide +kernel)

def box30373_3_gram9 : Tree 12 := .split 13 0x917292b7b2977180318092303285807370538210708580532150 0 9 (161490915379353) box30373_3_gram10 box30373_3_gram13
private theorem box30373_3_gram9_checked : box30373_3_gram9.checkToFrom row30373Orientation.signs (fun _ => false) box30373_3_gram7_right = true :=
  Tree.checkToFrom_split_eq box30373_3_gram9_run box30373_3_gram9_left_eq box30373_3_gram9_right_eq box30373_3_gram10_checked box30373_3_gram13_checked

def box30373_3_gram7 : Tree 12 := .split 0 0x0 0 5 (60753839108459) box30373_3_gram8 box30373_3_gram9
private theorem box30373_3_gram7_checked : box30373_3_gram7.checkToFrom row30373Orientation.signs (fun _ => false) box30373_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box30373_3_gram7_run box30373_3_gram7_left_eq box30373_3_gram7_right_eq box30373_3_gram8_checked box30373_3_gram9_checked

def box30373_3_gram1 : Tree 12 := .split 0 0x0 0 9 (117716203992462) box30373_3_gram2 box30373_3_gram7
private theorem box30373_3_gram1_checked : box30373_3_gram1.checkToFrom row30373Orientation.signs (fun _ => false) box30373_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box30373_3_gram1_run box30373_3_gram1_left_eq box30373_3_gram1_right_eq box30373_3_gram2_checked box30373_3_gram7_checked

private def box30373_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram0_right.bind (run row30373Orientation.signs 4 0x9230327090537053))).map Grid.toRows)
private def box30373_3_gram14_run0 : Option (Grid 12) := box30373_3_gram14_run0Rows.map Grid.ofRows
private theorem box30373_3_gram14_run0_eq : (box30373_3_gram0_right.bind (run row30373Orientation.signs 4 0x9230327090537053)) = box30373_3_gram14_run0 := by decide +kernel

private theorem box30373_3_gram14_run : box30373_3_gram0_right.bind (run row30373Orientation.signs 4 0x9230327090537053) = box30373_3_gram14_run0 :=
  box30373_3_gram14_run0_eq

private def box30373_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_3_gram14_run0 0 0 0 9 (144057098664773) false).map Grid.toRows)
private def box30373_3_gram14_left : Option (Grid 12) := box30373_3_gram14_leftRows.map Grid.ofRows
private theorem box30373_3_gram14_left_eq : splitChild? row30373Orientation.signs box30373_3_gram14_run0 0 0 0 9 (144057098664773) false = box30373_3_gram14_left := by decide +kernel

private def box30373_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_3_gram14_run0 0 0 0 9 (144057098664773) true).map Grid.toRows)
private def box30373_3_gram14_right : Option (Grid 12) := box30373_3_gram14_rightRows.map Grid.ofRows
private theorem box30373_3_gram14_right_eq : splitChild? row30373Orientation.signs box30373_3_gram14_run0 0 0 0 9 (144057098664773) true = box30373_3_gram14_right := by decide +kernel

private def box30373_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram14_left.bind (run row30373Orientation.signs 18 0x827097838273807398539152b05232702150953092b7b297709350939583987092709230))).map Grid.toRows)
private def box30373_3_gram15_run0 : Option (Grid 12) := box30373_3_gram15_run0Rows.map Grid.ofRows
private theorem box30373_3_gram15_run0_eq : (box30373_3_gram14_left.bind (run row30373Orientation.signs 18 0x827097838273807398539152b05232702150953092b7b297709350939583987092709230)) = box30373_3_gram15_run0 := by decide +kernel

private theorem box30373_3_gram15_run : box30373_3_gram14_left.bind (run row30373Orientation.signs 18 0x827097838273807398539152b05232702150953092b7b297709350939583987092709230) = box30373_3_gram15_run0 :=
  box30373_3_gram15_run0_eq

private def box30373_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_3_gram15_run0 0 0 0 9 (113672338145039) false).map Grid.toRows)
private def box30373_3_gram15_left : Option (Grid 12) := box30373_3_gram15_leftRows.map Grid.ofRows
private theorem box30373_3_gram15_left_eq : splitChild? row30373Orientation.signs box30373_3_gram15_run0 0 0 0 9 (113672338145039) false = box30373_3_gram15_left := by decide +kernel

private def box30373_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_3_gram15_run0 0 0 0 9 (113672338145039) true).map Grid.toRows)
private def box30373_3_gram15_right : Option (Grid 12) := box30373_3_gram15_rightRows.map Grid.ofRows
private theorem box30373_3_gram15_right_eq : splitChild? row30373Orientation.signs box30373_3_gram15_run0 0 0 0 9 (113672338145039) true = box30373_3_gram15_right := by decide +kernel

private def box30373_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram15_left.bind (run row30373Orientation.signs 11 0x952092b7728597839853825390533290925095309520))).map Grid.toRows)
private def box30373_3_gram16_run0 : Option (Grid 12) := box30373_3_gram16_run0Rows.map Grid.ofRows
private theorem box30373_3_gram16_run0_eq : (box30373_3_gram15_left.bind (run row30373Orientation.signs 11 0x952092b7728597839853825390533290925095309520)) = box30373_3_gram16_run0 := by decide +kernel

private theorem box30373_3_gram16_run : box30373_3_gram15_left.bind (run row30373Orientation.signs 11 0x952092b7728597839853825390533290925095309520) = box30373_3_gram16_run0 :=
  box30373_3_gram16_run0_eq

def box30373_3_gram16 : Tree 12 := .close 11 0x952092b7728597839853825390533290925095309520
private theorem box30373_3_gram16_checked : box30373_3_gram16.checkToFrom row30373Orientation.signs (fun _ => false) box30373_3_gram15_left = true :=
  Tree.checkToFrom_close_eq box30373_3_gram16_run (by decide +kernel)

private def box30373_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram15_right.bind (run row30373Orientation.signs 32 0xa941a9212190a180a2709120921021a892b7b297a2b6728591a4a194a972a07282a1a081a941ba80a180921021a8a2b6a194a972a072a081ba80a2b6a194a972a072a081ba80a2b6a194a972a072ba8092b7a2b672858253b072a072ba803270a2b672858253b072ba8032708250b29772858253b072a08192108210b097a19480939150))).map Grid.toRows)
private def box30373_3_gram17_run0 : Option (Grid 12) := box30373_3_gram17_run0Rows.map Grid.ofRows
private theorem box30373_3_gram17_run0_eq : (box30373_3_gram15_right.bind (run row30373Orientation.signs 32 0xa941a9212190a180a2709120921021a892b7b297a2b6728591a4a194a972a07282a1a081a941ba80a180921021a8a2b6a194a972a072a081ba80a2b6a194a972a072a081ba80a2b6a194a972a072ba8092b7a2b672858253b072a072ba803270a2b672858253b072ba8032708250b29772858253b072a08192108210b097a19480939150)) = box30373_3_gram17_run0 := by decide +kernel

private def box30373_3_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram17_run0.bind (run row30373Orientation.signs 32 0xa941a9212190a180a2709120921021a892b7b297a2b6728591a4a194a972a07282a1a081a941ba80a180921021a8a2b6a194a972a072a081ba80a2b6a194a972a072a081))).map Grid.toRows)
private def box30373_3_gram17_run32 : Option (Grid 12) := box30373_3_gram17_run32Rows.map Grid.ofRows
private theorem box30373_3_gram17_run32_eq : (box30373_3_gram17_run0.bind (run row30373Orientation.signs 32 0xa941a9212190a180a2709120921021a892b7b297a2b6728591a4a194a972a07282a1a081a941ba80a180921021a8a2b6a194a972a072a081ba80a2b6a194a972a072a081)) = box30373_3_gram17_run32 := by decide +kernel

private def box30373_3_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram17_run32.bind (run row30373Orientation.signs 2 0xa941a921))).map Grid.toRows)
private def box30373_3_gram17_run64 : Option (Grid 12) := box30373_3_gram17_run64Rows.map Grid.ofRows
private theorem box30373_3_gram17_run64_eq : (box30373_3_gram17_run32.bind (run row30373Orientation.signs 2 0xa941a921)) = box30373_3_gram17_run64 := by decide +kernel

private theorem box30373_3_gram17_run : box30373_3_gram15_right.bind (run row30373Orientation.signs 66 0xa941a9212190a180a2709120921021a892b7b297a2b6728591a4a194a972a07282a1a081a941ba80a180921021a8a2b6a194a972a072a081ba80a2b6a194a972a072a081ba80a2b6a194a972a072ba8092b7a2b672858253b072a072ba803270a2b672858253b072ba8032708250b29772858253b072a08192108210b097a19480939150) = box30373_3_gram17_run64 :=
  run_from_eq row30373Orientation.signs 32 34 0xa941a9212190a180a2709120921021a892b7b297a2b6728591a4a194a972a07282a1a081a941ba80a180921021a8a2b6a194a972a072a081ba80a2b6a194a972a072a081ba80a2b6a194a972a072ba8092b7a2b672858253b072a072ba803270a2b672858253b072ba8032708250b29772858253b072a08192108210b097a19480939150 box30373_3_gram17_run0_eq (run_from_eq row30373Orientation.signs 32 2 0xa941a9212190a180a2709120921021a892b7b297a2b6728591a4a194a972a07282a1a081a941ba80a180921021a8a2b6a194a972a072a081ba80a2b6a194a972a072a081 box30373_3_gram17_run32_eq (box30373_3_gram17_run64_eq))

def box30373_3_gram17 : Tree 12 := .close 66 0xa941a9212190a180a2709120921021a892b7b297a2b6728591a4a194a972a07282a1a081a941ba80a180921021a8a2b6a194a972a072a081ba80a2b6a194a972a072a081ba80a2b6a194a972a072ba8092b7a2b672858253b072a072ba803270a2b672858253b072ba8032708250b29772858253b072a08192108210b097a19480939150
private theorem box30373_3_gram17_checked : box30373_3_gram17.checkToFrom row30373Orientation.signs (fun _ => false) box30373_3_gram15_right = true :=
  Tree.checkToFrom_close_eq box30373_3_gram17_run (by decide +kernel)

def box30373_3_gram15 : Tree 12 := .split 18 0x827097838273807398539152b05232702150953092b7b297709350939583987092709230 0 9 (113672338145039) box30373_3_gram16 box30373_3_gram17
private theorem box30373_3_gram15_checked : box30373_3_gram15.checkToFrom row30373Orientation.signs (fun _ => false) box30373_3_gram14_left = true :=
  Tree.checkToFrom_split_eq box30373_3_gram15_run box30373_3_gram15_left_eq box30373_3_gram15_right_eq box30373_3_gram16_checked box30373_3_gram17_checked

private theorem box30373_3_gram18_run : box30373_3_gram14_right.bind (run row30373Orientation.signs 0 0x0) = box30373_3_gram14_right :=
  run_from_zero row30373Orientation.signs 0 box30373_3_gram14_right

private def box30373_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_3_gram14_right 0 0 0 5 (144773067751734) false).map Grid.toRows)
private def box30373_3_gram18_left : Option (Grid 12) := box30373_3_gram18_leftRows.map Grid.ofRows
private theorem box30373_3_gram18_left_eq : splitChild? row30373Orientation.signs box30373_3_gram14_right 0 0 0 5 (144773067751734) false = box30373_3_gram18_left := by decide +kernel

private def box30373_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_3_gram14_right 0 0 0 5 (144773067751734) true).map Grid.toRows)
private def box30373_3_gram18_right : Option (Grid 12) := box30373_3_gram18_rightRows.map Grid.ofRows
private theorem box30373_3_gram18_right_eq : splitChild? row30373Orientation.signs box30373_3_gram14_right 0 0 0 5 (144773067751734) true = box30373_3_gram18_right := by decide +kernel

private theorem box30373_3_gram19_run : box30373_3_gram18_left.bind (run row30373Orientation.signs 0 0x0) = box30373_3_gram18_left :=
  run_from_zero row30373Orientation.signs 0 box30373_3_gram18_left

private def box30373_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_3_gram18_left 0 0 0 9 (174661362715509) false).map Grid.toRows)
private def box30373_3_gram19_left : Option (Grid 12) := box30373_3_gram19_leftRows.map Grid.ofRows
private theorem box30373_3_gram19_left_eq : splitChild? row30373Orientation.signs box30373_3_gram18_left 0 0 0 9 (174661362715509) false = box30373_3_gram19_left := by decide +kernel

private def box30373_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_3_gram18_left 0 0 0 9 (174661362715509) true).map Grid.toRows)
private def box30373_3_gram19_right : Option (Grid 12) := box30373_3_gram19_rightRows.map Grid.ofRows
private theorem box30373_3_gram19_right_eq : splitChild? row30373Orientation.signs box30373_3_gram18_left 0 0 0 9 (174661362715509) true = box30373_3_gram19_right := by decide +kernel

private def box30373_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram19_left.bind (run row30373Orientation.signs 7 0x9130318092b78093958398709270))).map Grid.toRows)
private def box30373_3_gram20_run0 : Option (Grid 12) := box30373_3_gram20_run0Rows.map Grid.ofRows
private theorem box30373_3_gram20_run0_eq : (box30373_3_gram19_left.bind (run row30373Orientation.signs 7 0x9130318092b78093958398709270)) = box30373_3_gram20_run0 := by decide +kernel

private theorem box30373_3_gram20_run : box30373_3_gram19_left.bind (run row30373Orientation.signs 7 0x9130318092b78093958398709270) = box30373_3_gram20_run0 :=
  box30373_3_gram20_run0_eq

private def box30373_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_3_gram20_run0 0 0 0 5 (124726240406005) false).map Grid.toRows)
private def box30373_3_gram20_left : Option (Grid 12) := box30373_3_gram20_leftRows.map Grid.ofRows
private theorem box30373_3_gram20_left_eq : splitChild? row30373Orientation.signs box30373_3_gram20_run0 0 0 0 5 (124726240406005) false = box30373_3_gram20_left := by decide +kernel

private def box30373_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_3_gram20_run0 0 0 0 5 (124726240406005) true).map Grid.toRows)
private def box30373_3_gram20_right : Option (Grid 12) := box30373_3_gram20_rightRows.map Grid.ofRows
private theorem box30373_3_gram20_right_eq : splitChild? row30373Orientation.signs box30373_3_gram20_run0 0 0 0 5 (124726240406005) true = box30373_3_gram20_right := by decide +kernel

private def box30373_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram20_left.bind (run row30373Orientation.signs 26 0x91a4a972a1729130a2b67153ba8071803150b297b09772857053a081318082508150921082109783708398538053215095309510))).map Grid.toRows)
private def box30373_3_gram21_run0 : Option (Grid 12) := box30373_3_gram21_run0Rows.map Grid.ofRows
private theorem box30373_3_gram21_run0_eq : (box30373_3_gram20_left.bind (run row30373Orientation.signs 26 0x91a4a972a1729130a2b67153ba8071803150b297b09772857053a081318082508150921082109783708398538053215095309510)) = box30373_3_gram21_run0 := by decide +kernel

private theorem box30373_3_gram21_run : box30373_3_gram20_left.bind (run row30373Orientation.signs 26 0x91a4a972a1729130a2b67153ba8071803150b297b09772857053a081318082508150921082109783708398538053215095309510) = box30373_3_gram21_run0 :=
  box30373_3_gram21_run0_eq

def box30373_3_gram21 : Tree 12 := .close 26 0x91a4a972a1729130a2b67153ba8071803150b297b09772857053a081318082508150921082109783708398538053215095309510
private theorem box30373_3_gram21_checked : box30373_3_gram21.checkToFrom row30373Orientation.signs (fun _ => false) box30373_3_gram20_left = true :=
  Tree.checkToFrom_close_eq box30373_3_gram21_run (by decide +kernel)

private def box30373_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram20_right.bind (run row30373Orientation.signs 32 0x21a7a2b6219591a4a194a182ba72a972ba62b78092b7b297b097a2b6ba80b780b097b072a072a081b780921092b7b297a27676957285a194b072718092708250915071208210b297b09770939783985370539152925021509510))).map Grid.toRows)
private def box30373_3_gram22_run0 : Option (Grid 12) := box30373_3_gram22_run0Rows.map Grid.ofRows
private theorem box30373_3_gram22_run0_eq : (box30373_3_gram20_right.bind (run row30373Orientation.signs 32 0x21a7a2b6219591a4a194a182ba72a972ba62b78092b7b297b097a2b6ba80b780b097b072a072a081b780921092b7b297a27676957285a194b072718092708250915071208210b297b09770939783985370539152925021509510)) = box30373_3_gram22_run0 := by decide +kernel

private def box30373_3_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram22_run0.bind (run row30373Orientation.signs 13 0x21a7a2b6219591a4a194a182ba72a972ba62b78092b7b297b097))).map Grid.toRows)
private def box30373_3_gram22_run32 : Option (Grid 12) := box30373_3_gram22_run32Rows.map Grid.ofRows
private theorem box30373_3_gram22_run32_eq : (box30373_3_gram22_run0.bind (run row30373Orientation.signs 13 0x21a7a2b6219591a4a194a182ba72a972ba62b78092b7b297b097)) = box30373_3_gram22_run32 := by decide +kernel

private theorem box30373_3_gram22_run : box30373_3_gram20_right.bind (run row30373Orientation.signs 45 0x21a7a2b6219591a4a194a182ba72a972ba62b78092b7b297b097a2b6ba80b780b097b072a072a081b780921092b7b297a27676957285a194b072718092708250915071208210b297b09770939783985370539152925021509510) = box30373_3_gram22_run32 :=
  run_from_eq row30373Orientation.signs 32 13 0x21a7a2b6219591a4a194a182ba72a972ba62b78092b7b297b097a2b6ba80b780b097b072a072a081b780921092b7b297a27676957285a194b072718092708250915071208210b297b09770939783985370539152925021509510 box30373_3_gram22_run0_eq (box30373_3_gram22_run32_eq)

def box30373_3_gram22 : Tree 12 := .close 45 0x21a7a2b6219591a4a194a182ba72a972ba62b78092b7b297b097a2b6ba80b780b097b072a072a081b780921092b7b297a27676957285a194b072718092708250915071208210b297b09770939783985370539152925021509510
private theorem box30373_3_gram22_checked : box30373_3_gram22.checkToFrom row30373Orientation.signs (fun _ => false) box30373_3_gram20_right = true :=
  Tree.checkToFrom_close_eq box30373_3_gram22_run (by decide +kernel)

def box30373_3_gram20 : Tree 12 := .split 7 0x9130318092b78093958398709270 0 5 (124726240406005) box30373_3_gram21 box30373_3_gram22
private theorem box30373_3_gram20_checked : box30373_3_gram20.checkToFrom row30373Orientation.signs (fun _ => false) box30373_3_gram19_left = true :=
  Tree.checkToFrom_split_eq box30373_3_gram20_run box30373_3_gram20_left_eq box30373_3_gram20_right_eq box30373_3_gram21_checked box30373_3_gram22_checked

private def box30373_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram19_right.bind (run row30373Orientation.signs 1 0x9130))).map Grid.toRows)
private def box30373_3_gram23_run0 : Option (Grid 12) := box30373_3_gram23_run0Rows.map Grid.ofRows
private theorem box30373_3_gram23_run0_eq : (box30373_3_gram19_right.bind (run row30373Orientation.signs 1 0x9130)) = box30373_3_gram23_run0 := by decide +kernel

private theorem box30373_3_gram23_run : box30373_3_gram19_right.bind (run row30373Orientation.signs 1 0x9130) = box30373_3_gram23_run0 :=
  box30373_3_gram23_run0_eq

private def box30373_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_3_gram23_run0 0 0 0 5 (124726240406005) false).map Grid.toRows)
private def box30373_3_gram23_left : Option (Grid 12) := box30373_3_gram23_leftRows.map Grid.ofRows
private theorem box30373_3_gram23_left_eq : splitChild? row30373Orientation.signs box30373_3_gram23_run0 0 0 0 5 (124726240406005) false = box30373_3_gram23_left := by decide +kernel

private def box30373_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_3_gram23_run0 0 0 0 5 (124726240406005) true).map Grid.toRows)
private def box30373_3_gram23_right : Option (Grid 12) := box30373_3_gram23_rightRows.map Grid.ofRows
private theorem box30373_3_gram23_right_eq : splitChild? row30373Orientation.signs box30373_3_gram23_run0 0 0 0 5 (124726240406005) true = box30373_3_gram23_right := by decide +kernel

private def box30373_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram23_left.bind (run row30373Orientation.signs 7 0x9051915091529250215095309510))).map Grid.toRows)
private def box30373_3_gram24_run0 : Option (Grid 12) := box30373_3_gram24_run0Rows.map Grid.ofRows
private theorem box30373_3_gram24_run0_eq : (box30373_3_gram23_left.bind (run row30373Orientation.signs 7 0x9051915091529250215095309510)) = box30373_3_gram24_run0 := by decide +kernel

private theorem box30373_3_gram24_run : box30373_3_gram23_left.bind (run row30373Orientation.signs 7 0x9051915091529250215095309510) = box30373_3_gram24_run0 :=
  box30373_3_gram24_run0_eq

def box30373_3_gram24 : Tree 12 := .close 7 0x9051915091529250215095309510
private theorem box30373_3_gram24_checked : box30373_3_gram24.checkToFrom row30373Orientation.signs (fun _ => false) box30373_3_gram23_left = true :=
  Tree.checkToFrom_close_eq box30373_3_gram24_run (by decide +kernel)

private def box30373_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram23_right.bind (run row30373Orientation.signs 14 0x9172927092b7978398539510b2979583917298709270712070532150))).map Grid.toRows)
private def box30373_3_gram25_run0 : Option (Grid 12) := box30373_3_gram25_run0Rows.map Grid.ofRows
private theorem box30373_3_gram25_run0_eq : (box30373_3_gram23_right.bind (run row30373Orientation.signs 14 0x9172927092b7978398539510b2979583917298709270712070532150)) = box30373_3_gram25_run0 := by decide +kernel

private theorem box30373_3_gram25_run : box30373_3_gram23_right.bind (run row30373Orientation.signs 14 0x9172927092b7978398539510b2979583917298709270712070532150) = box30373_3_gram25_run0 :=
  box30373_3_gram25_run0_eq

private def box30373_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_3_gram25_run0 0 0 0 9 (189963494740877) false).map Grid.toRows)
private def box30373_3_gram25_left : Option (Grid 12) := box30373_3_gram25_leftRows.map Grid.ofRows
private theorem box30373_3_gram25_left_eq : splitChild? row30373Orientation.signs box30373_3_gram25_run0 0 0 0 9 (189963494740877) false = box30373_3_gram25_left := by decide +kernel

private def box30373_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_3_gram25_run0 0 0 0 9 (189963494740877) true).map Grid.toRows)
private def box30373_3_gram25_right : Option (Grid 12) := box30373_3_gram25_rightRows.map Grid.ofRows
private theorem box30373_3_gram25_right_eq : splitChild? row30373Orientation.signs box30373_3_gram25_run0 0 0 0 9 (189963494740877) true = box30373_3_gram25_right := by decide +kernel

private def box30373_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram25_left.bind (run row30373Orientation.signs 32 0x219591a4a972a172a281a180921021a8a2b67285a194a972a072ba80b097a2b6a072ba80b780a9708270b297b097a2b6a081ba80b780718092108210b297b097a097a194809397839853915095109210))).map Grid.toRows)
private def box30373_3_gram26_run0 : Option (Grid 12) := box30373_3_gram26_run0Rows.map Grid.ofRows
private theorem box30373_3_gram26_run0_eq : (box30373_3_gram25_left.bind (run row30373Orientation.signs 32 0x219591a4a972a172a281a180921021a8a2b67285a194a972a072ba80b097a2b6a072ba80b780a9708270b297b097a2b6a081ba80b780718092108210b297b097a097a194809397839853915095109210)) = box30373_3_gram26_run0 := by decide +kernel

private def box30373_3_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram26_run0.bind (run row30373Orientation.signs 8 0x219591a4a972a172a281a180921021a8))).map Grid.toRows)
private def box30373_3_gram26_run32 : Option (Grid 12) := box30373_3_gram26_run32Rows.map Grid.ofRows
private theorem box30373_3_gram26_run32_eq : (box30373_3_gram26_run0.bind (run row30373Orientation.signs 8 0x219591a4a972a172a281a180921021a8)) = box30373_3_gram26_run32 := by decide +kernel

private theorem box30373_3_gram26_run : box30373_3_gram25_left.bind (run row30373Orientation.signs 40 0x219591a4a972a172a281a180921021a8a2b67285a194a972a072ba80b097a2b6a072ba80b780a9708270b297b097a2b6a081ba80b780718092108210b297b097a097a194809397839853915095109210) = box30373_3_gram26_run32 :=
  run_from_eq row30373Orientation.signs 32 8 0x219591a4a972a172a281a180921021a8a2b67285a194a972a072ba80b097a2b6a072ba80b780a9708270b297b097a2b6a081ba80b780718092108210b297b097a097a194809397839853915095109210 box30373_3_gram26_run0_eq (box30373_3_gram26_run32_eq)

def box30373_3_gram26 : Tree 12 := .close 40 0x219591a4a972a172a281a180921021a8a2b67285a194a972a072ba80b097a2b6a072ba80b780a9708270b297b097a2b6a081ba80b780718092108210b297b097a097a194809397839853915095109210
private theorem box30373_3_gram26_checked : box30373_3_gram26.checkToFrom row30373Orientation.signs (fun _ => false) box30373_3_gram25_left = true :=
  Tree.checkToFrom_close_eq box30373_3_gram26_run (by decide +kernel)

private def box30373_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram25_right.bind (run row30373Orientation.signs 21 0xa972b7809210b097a27676958093709397839853b7809150951091729210b09797839853917292709510))).map Grid.toRows)
private def box30373_3_gram27_run0 : Option (Grid 12) := box30373_3_gram27_run0Rows.map Grid.ofRows
private theorem box30373_3_gram27_run0_eq : (box30373_3_gram25_right.bind (run row30373Orientation.signs 21 0xa972b7809210b097a27676958093709397839853b7809150951091729210b09797839853917292709510)) = box30373_3_gram27_run0 := by decide +kernel

private theorem box30373_3_gram27_run : box30373_3_gram25_right.bind (run row30373Orientation.signs 21 0xa972b7809210b097a27676958093709397839853b7809150951091729210b09797839853917292709510) = box30373_3_gram27_run0 :=
  box30373_3_gram27_run0_eq

private def box30373_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_3_gram27_run0 0 0 0 5 (134749654078869) false).map Grid.toRows)
private def box30373_3_gram27_left : Option (Grid 12) := box30373_3_gram27_leftRows.map Grid.ofRows
private theorem box30373_3_gram27_left_eq : splitChild? row30373Orientation.signs box30373_3_gram27_run0 0 0 0 5 (134749654078869) false = box30373_3_gram27_left := by decide +kernel

private def box30373_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_3_gram27_run0 0 0 0 5 (134749654078869) true).map Grid.toRows)
private def box30373_3_gram27_right : Option (Grid 12) := box30373_3_gram27_rightRows.map Grid.ofRows
private theorem box30373_3_gram27_right_eq : splitChild? row30373Orientation.signs box30373_3_gram27_run0 0 0 0 5 (134749654078869) true = box30373_3_gram27_right := by decide +kernel

private def box30373_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram27_left.bind (run row30373Orientation.signs 32 0xa941a921a120921021a8a2b691a4a1949053a182a972a072ba80a9708210b097a2b672958093709397839853a072a081ba80b78095109210b097a097a2b67295a19480937093978398539053a972a081ba80b780915095109210b297b097a097a19480937093978398539053915021509510))).map Grid.toRows)
private def box30373_3_gram28_run0 : Option (Grid 12) := box30373_3_gram28_run0Rows.map Grid.ofRows
private theorem box30373_3_gram28_run0_eq : (box30373_3_gram27_left.bind (run row30373Orientation.signs 32 0xa941a921a120921021a8a2b691a4a1949053a182a972a072ba80a9708210b097a2b672958093709397839853a072a081ba80b78095109210b097a097a2b67295a19480937093978398539053a972a081ba80b780915095109210b297b097a097a19480937093978398539053915021509510)) = box30373_3_gram28_run0 := by decide +kernel

private def box30373_3_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram28_run0.bind (run row30373Orientation.signs 25 0xa941a921a120921021a8a2b691a4a1949053a182a972a072ba80a9708210b097a2b672958093709397839853a072a081ba80))).map Grid.toRows)
private def box30373_3_gram28_run32 : Option (Grid 12) := box30373_3_gram28_run32Rows.map Grid.ofRows
private theorem box30373_3_gram28_run32_eq : (box30373_3_gram28_run0.bind (run row30373Orientation.signs 25 0xa941a921a120921021a8a2b691a4a1949053a182a972a072ba80a9708210b097a2b672958093709397839853a072a081ba80)) = box30373_3_gram28_run32 := by decide +kernel

private theorem box30373_3_gram28_run : box30373_3_gram27_left.bind (run row30373Orientation.signs 57 0xa941a921a120921021a8a2b691a4a1949053a182a972a072ba80a9708210b097a2b672958093709397839853a072a081ba80b78095109210b097a097a2b67295a19480937093978398539053a972a081ba80b780915095109210b297b097a097a19480937093978398539053915021509510) = box30373_3_gram28_run32 :=
  run_from_eq row30373Orientation.signs 32 25 0xa941a921a120921021a8a2b691a4a1949053a182a972a072ba80a9708210b097a2b672958093709397839853a072a081ba80b78095109210b097a097a2b67295a19480937093978398539053a972a081ba80b780915095109210b297b097a097a19480937093978398539053915021509510 box30373_3_gram28_run0_eq (box30373_3_gram28_run32_eq)

def box30373_3_gram28 : Tree 12 := .close 57 0xa941a921a120921021a8a2b691a4a1949053a182a972a072ba80a9708210b097a2b672958093709397839853a072a081ba80b78095109210b097a097a2b67295a19480937093978398539053a972a081ba80b780915095109210b297b097a097a19480937093978398539053915021509510
private theorem box30373_3_gram28_checked : box30373_3_gram28.checkToFrom row30373Orientation.signs (fun _ => false) box30373_3_gram27_left = true :=
  Tree.checkToFrom_close_eq box30373_3_gram28_run (by decide +kernel)

private def box30373_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram27_right.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a6a194a182ba72a972ba62a281b297a2b672858175a19482537153a972ba80b780718082707120921082103210b297b097a0978093978398538053705332509150315021509510))).map Grid.toRows)
private def box30373_3_gram29_run0 : Option (Grid 12) := box30373_3_gram29_run0Rows.map Grid.ofRows
private theorem box30373_3_gram29_run0_eq : (box30373_3_gram27_right.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a6a194a182ba72a972ba62a281b297a2b672858175a19482537153a972ba80b780718082707120921082103210b297b097a0978093978398538053705332509150315021509510)) = box30373_3_gram29_run0 := by decide +kernel

private def box30373_3_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram29_run0.bind (run row30373Orientation.signs 6 0x21a7a2b6b2a6a194a182ba72))).map Grid.toRows)
private def box30373_3_gram29_run32 : Option (Grid 12) := box30373_3_gram29_run32Rows.map Grid.ofRows
private theorem box30373_3_gram29_run32_eq : (box30373_3_gram29_run0.bind (run row30373Orientation.signs 6 0x21a7a2b6b2a6a194a182ba72)) = box30373_3_gram29_run32 := by decide +kernel

private theorem box30373_3_gram29_run : box30373_3_gram27_right.bind (run row30373Orientation.signs 38 0x21a7a2b6b2a6a194a182ba72a972ba62a281b297a2b672858175a19482537153a972ba80b780718082707120921082103210b297b097a0978093978398538053705332509150315021509510) = box30373_3_gram29_run32 :=
  run_from_eq row30373Orientation.signs 32 6 0x21a7a2b6b2a6a194a182ba72a972ba62a281b297a2b672858175a19482537153a972ba80b780718082707120921082103210b297b097a0978093978398538053705332509150315021509510 box30373_3_gram29_run0_eq (box30373_3_gram29_run32_eq)

def box30373_3_gram29 : Tree 12 := .close 38 0x21a7a2b6b2a6a194a182ba72a972ba62a281b297a2b672858175a19482537153a972ba80b780718082707120921082103210b297b097a0978093978398538053705332509150315021509510
private theorem box30373_3_gram29_checked : box30373_3_gram29.checkToFrom row30373Orientation.signs (fun _ => false) box30373_3_gram27_right = true :=
  Tree.checkToFrom_close_eq box30373_3_gram29_run (by decide +kernel)

def box30373_3_gram27 : Tree 12 := .split 21 0xa972b7809210b097a27676958093709397839853b7809150951091729210b09797839853917292709510 0 5 (134749654078869) box30373_3_gram28 box30373_3_gram29
private theorem box30373_3_gram27_checked : box30373_3_gram27.checkToFrom row30373Orientation.signs (fun _ => false) box30373_3_gram25_right = true :=
  Tree.checkToFrom_split_eq box30373_3_gram27_run box30373_3_gram27_left_eq box30373_3_gram27_right_eq box30373_3_gram28_checked box30373_3_gram29_checked

def box30373_3_gram25 : Tree 12 := .split 14 0x9172927092b7978398539510b2979583917298709270712070532150 0 9 (189963494740877) box30373_3_gram26 box30373_3_gram27
private theorem box30373_3_gram25_checked : box30373_3_gram25.checkToFrom row30373Orientation.signs (fun _ => false) box30373_3_gram23_right = true :=
  Tree.checkToFrom_split_eq box30373_3_gram25_run box30373_3_gram25_left_eq box30373_3_gram25_right_eq box30373_3_gram26_checked box30373_3_gram27_checked

def box30373_3_gram23 : Tree 12 := .split 1 0x9130 0 5 (124726240406005) box30373_3_gram24 box30373_3_gram25
private theorem box30373_3_gram23_checked : box30373_3_gram23.checkToFrom row30373Orientation.signs (fun _ => false) box30373_3_gram19_right = true :=
  Tree.checkToFrom_split_eq box30373_3_gram23_run box30373_3_gram23_left_eq box30373_3_gram23_right_eq box30373_3_gram24_checked box30373_3_gram25_checked

def box30373_3_gram19 : Tree 12 := .split 0 0x0 0 9 (174661362715509) box30373_3_gram20 box30373_3_gram23
private theorem box30373_3_gram19_checked : box30373_3_gram19.checkToFrom row30373Orientation.signs (fun _ => false) box30373_3_gram18_left = true :=
  Tree.checkToFrom_split_eq box30373_3_gram19_run box30373_3_gram19_left_eq box30373_3_gram19_right_eq box30373_3_gram20_checked box30373_3_gram23_checked

private def box30373_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_3_gram18_right.bind (run row30373Orientation.signs 1 0x5130))).map Grid.toRows)
private def box30373_3_gram30_run0 : Option (Grid 12) := box30373_3_gram30_run0Rows.map Grid.ofRows
private theorem box30373_3_gram30_run0_eq : (box30373_3_gram18_right.bind (run row30373Orientation.signs 1 0x5130)) = box30373_3_gram30_run0 := by decide +kernel

private theorem box30373_3_gram30_run : box30373_3_gram18_right.bind (run row30373Orientation.signs 1 0x5130) = box30373_3_gram30_run0 :=
  box30373_3_gram30_run0_eq

def box30373_3_gram30 : Tree 12 := .close 1 0x5130
private theorem box30373_3_gram30_checked : box30373_3_gram30.checkToFrom row30373Orientation.signs (fun _ => false) box30373_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box30373_3_gram30_run (by decide +kernel)

def box30373_3_gram18 : Tree 12 := .split 0 0x0 0 5 (144773067751734) box30373_3_gram19 box30373_3_gram30
private theorem box30373_3_gram18_checked : box30373_3_gram18.checkToFrom row30373Orientation.signs (fun _ => false) box30373_3_gram14_right = true :=
  Tree.checkToFrom_split_eq box30373_3_gram18_run box30373_3_gram18_left_eq box30373_3_gram18_right_eq box30373_3_gram19_checked box30373_3_gram30_checked

def box30373_3_gram14 : Tree 12 := .split 4 0x9230327090537053 0 9 (144057098664773) box30373_3_gram15 box30373_3_gram18
private theorem box30373_3_gram14_checked : box30373_3_gram14.checkToFrom row30373Orientation.signs (fun _ => false) box30373_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box30373_3_gram14_run box30373_3_gram14_left_eq box30373_3_gram14_right_eq box30373_3_gram15_checked box30373_3_gram18_checked

def box30373_3_gram0 : Tree 12 := .split 3 0x95739273a072 0 5 (104679413060277) box30373_3_gram1 box30373_3_gram14
private theorem box30373_3_gram0_checked : box30373_3_gram0.checkToFrom row30373Orientation.signs (fun _ => false) box30373_3_start = true :=
  Tree.checkToFrom_split_eq box30373_3_gram0_run box30373_3_gram0_left_eq box30373_3_gram0_right_eq box30373_3_gram1_checked box30373_3_gram14_checked

def box30373_3 : CoherenceTree 12 := .box box30373_3_gram0

theorem box30373_3_checked : box30373_3.withAngles row30373Pattern row30373Orientation.signs row30373Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30373Pattern) (s := row30373Orientation.signs) (cuts := row30373Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box30373_3_gram0)
    box30373_3_start_eq box30373_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
