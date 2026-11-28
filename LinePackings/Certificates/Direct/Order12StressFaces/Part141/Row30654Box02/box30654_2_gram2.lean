module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box02.Bounds

/-! # Gram checks for row 30654 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30654_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram1_left.bind (run row30654Orientation.signs 1 0x63b8))).map Grid.toRows)
private def box30654_2_gram2_run0 : Option (Grid 12) := box30654_2_gram2_run0Rows.map Grid.ofRows
private theorem box30654_2_gram2_run0_eq : (box30654_2_gram1_left.bind (run row30654Orientation.signs 1 0x63b8)) = box30654_2_gram2_run0 := by decide +kernel

private theorem box30654_2_gram2_run : box30654_2_gram1_left.bind (run row30654Orientation.signs 1 0x63b8) = box30654_2_gram2_run0 :=
  box30654_2_gram2_run0_eq

private def box30654_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_2_gram2_run0 0 0 6 7 (63039195157742) false).map Grid.toRows)
private def box30654_2_gram2_left : Option (Grid 12) := box30654_2_gram2_leftRows.map Grid.ofRows
private theorem box30654_2_gram2_left_eq : splitChild? row30654Orientation.signs box30654_2_gram2_run0 0 0 6 7 (63039195157742) false = box30654_2_gram2_left := by decide +kernel

private def box30654_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_2_gram2_run0 0 0 6 7 (63039195157742) true).map Grid.toRows)
private def box30654_2_gram2_right : Option (Grid 12) := box30654_2_gram2_rightRows.map Grid.ofRows
private theorem box30654_2_gram2_right_eq : splitChild? row30654Orientation.signs box30654_2_gram2_run0 0 0 6 7 (63039195157742) true = box30654_2_gram2_right := by decide +kernel

private def box30654_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram2_left.bind (run row30654Orientation.signs 32 0xa4b963b863a853a8a586738686b3a5b350b3b863b5636072b062703263a853a864a7a3b673b632b6a58686b376b260727032b3a963b863a873b632b6ba76b27686b3a5b3b863b56376b263a853a8b27686b3a5b376b2b3a963a8a586ba76b27686b376b263a8b27686b376b2b3a963a8a3b6ba76b27686b376b263a8b27686b376b2b46263a8b27686b376b2b3a963a886a764a7a3b6ba76b27676b263a886a7b276a38476b2ba728476b2766472))).map Grid.toRows)
private def box30654_2_gram3_run0 : Option (Grid 12) := box30654_2_gram3_run0Rows.map Grid.ofRows
private theorem box30654_2_gram3_run0_eq : (box30654_2_gram2_left.bind (run row30654Orientation.signs 32 0xa4b963b863a853a8a586738686b3a5b350b3b863b5636072b062703263a853a864a7a3b673b632b6a58686b376b260727032b3a963b863a873b632b6ba76b27686b3a5b3b863b56376b263a853a8b27686b3a5b376b2b3a963a8a586ba76b27686b376b263a8b27686b376b2b3a963a8a3b6ba76b27686b376b263a8b27686b376b2b46263a8b27686b376b2b3a963a886a764a7a3b6ba76b27676b263a886a7b276a38476b2ba728476b2766472)) = box30654_2_gram3_run0 := by decide +kernel

private def box30654_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram3_run0.bind (run row30654Orientation.signs 32 0xa4b963b863a853a8a586738686b3a5b350b3b863b5636072b062703263a853a864a7a3b673b632b6a58686b376b260727032b3a963b863a873b632b6ba76b27686b3a5b3b863b56376b263a853a8b27686b3a5b376b2b3a963a8a586ba76b27686b376b263a8b27686b376b2b3a9))).map Grid.toRows)
private def box30654_2_gram3_run32 : Option (Grid 12) := box30654_2_gram3_run32Rows.map Grid.ofRows
private theorem box30654_2_gram3_run32_eq : (box30654_2_gram3_run0.bind (run row30654Orientation.signs 32 0xa4b963b863a853a8a586738686b3a5b350b3b863b5636072b062703263a853a864a7a3b673b632b6a58686b376b260727032b3a963b863a873b632b6ba76b27686b3a5b3b863b56376b263a853a8b27686b3a5b376b2b3a963a8a586ba76b27686b376b263a8b27686b376b2b3a9)) = box30654_2_gram3_run32 := by decide +kernel

private def box30654_2_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram3_run32.bind (run row30654Orientation.signs 23 0xa4b963b863a853a8a586738686b3a5b350b3b863b5636072b062703263a853a864a7a3b673b632b6a58686b376b2))).map Grid.toRows)
private def box30654_2_gram3_run64 : Option (Grid 12) := box30654_2_gram3_run64Rows.map Grid.ofRows
private theorem box30654_2_gram3_run64_eq : (box30654_2_gram3_run32.bind (run row30654Orientation.signs 23 0xa4b963b863a853a8a586738686b3a5b350b3b863b5636072b062703263a853a864a7a3b673b632b6a58686b376b2)) = box30654_2_gram3_run64 := by decide +kernel

private theorem box30654_2_gram3_run : box30654_2_gram2_left.bind (run row30654Orientation.signs 87 0xa4b963b863a853a8a586738686b3a5b350b3b863b5636072b062703263a853a864a7a3b673b632b6a58686b376b260727032b3a963b863a873b632b6ba76b27686b3a5b3b863b56376b263a853a8b27686b3a5b376b2b3a963a8a586ba76b27686b376b263a8b27686b376b2b3a963a8a3b6ba76b27686b376b263a8b27686b376b2b46263a8b27686b376b2b3a963a886a764a7a3b6ba76b27676b263a886a7b276a38476b2ba728476b2766472) = box30654_2_gram3_run64 :=
  run_from_eq row30654Orientation.signs 32 55 0xa4b963b863a853a8a586738686b3a5b350b3b863b5636072b062703263a853a864a7a3b673b632b6a58686b376b260727032b3a963b863a873b632b6ba76b27686b3a5b3b863b56376b263a853a8b27686b3a5b376b2b3a963a8a586ba76b27686b376b263a8b27686b376b2b3a963a8a3b6ba76b27686b376b263a8b27686b376b2b46263a8b27686b376b2b3a963a886a764a7a3b6ba76b27676b263a886a7b276a38476b2ba728476b2766472 box30654_2_gram3_run0_eq (run_from_eq row30654Orientation.signs 32 23 0xa4b963b863a853a8a586738686b3a5b350b3b863b5636072b062703263a853a864a7a3b673b632b6a58686b376b260727032b3a963b863a873b632b6ba76b27686b3a5b3b863b56376b263a853a8b27686b3a5b376b2b3a963a8a586ba76b27686b376b263a8b27686b376b2b3a9 box30654_2_gram3_run32_eq (box30654_2_gram3_run64_eq))

private def box30654_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_2_gram3_run64 0 0 6 8 (-130914342897026) false).map Grid.toRows)
private def box30654_2_gram3_left : Option (Grid 12) := box30654_2_gram3_leftRows.map Grid.ofRows
private theorem box30654_2_gram3_left_eq : splitChild? row30654Orientation.signs box30654_2_gram3_run64 0 0 6 8 (-130914342897026) false = box30654_2_gram3_left := by decide +kernel

private def box30654_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_2_gram3_run64 0 0 6 8 (-130914342897026) true).map Grid.toRows)
private def box30654_2_gram3_right : Option (Grid 12) := box30654_2_gram3_rightRows.map Grid.ofRows
private theorem box30654_2_gram3_right_eq : splitChild? row30654Orientation.signs box30654_2_gram3_run64 0 0 6 8 (-130914342897026) true = box30654_2_gram3_right := by decide +kernel

private def box30654_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram3_left.bind (run row30654Orientation.signs 12 0xa043a04240515041438754a6a5867386847650b3a083b062))).map Grid.toRows)
private def box30654_2_gram4_run0 : Option (Grid 12) := box30654_2_gram4_run0Rows.map Grid.ofRows
private theorem box30654_2_gram4_run0_eq : (box30654_2_gram3_left.bind (run row30654Orientation.signs 12 0xa043a04240515041438754a6a5867386847650b3a083b062)) = box30654_2_gram4_run0 := by decide +kernel

private theorem box30654_2_gram4_run : box30654_2_gram3_left.bind (run row30654Orientation.signs 12 0xa043a04240515041438754a6a5867386847650b3a083b062) = box30654_2_gram4_run0 :=
  box30654_2_gram4_run0_eq

def box30654_2_gram4 : Tree 12 := .close 12 0xa043a04240515041438754a6a5867386847650b3a083b062
private theorem box30654_2_gram4_checked : box30654_2_gram4.checkToFrom row30654Orientation.signs (fun _ => false) box30654_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box30654_2_gram4_run (by decide +kernel)

private def box30654_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram3_right.bind (run row30654Orientation.signs 25 0x40b340a3b063a0436043b0727062a04260424051504163a864a742a7a3b6a2b654a6a786a586437650b3a083b5638053b062))).map Grid.toRows)
private def box30654_2_gram5_run0 : Option (Grid 12) := box30654_2_gram5_run0Rows.map Grid.ofRows
private theorem box30654_2_gram5_run0_eq : (box30654_2_gram3_right.bind (run row30654Orientation.signs 25 0x40b340a3b063a0436043b0727062a04260424051504163a864a742a7a3b6a2b654a6a786a586437650b3a083b5638053b062)) = box30654_2_gram5_run0 := by decide +kernel

private theorem box30654_2_gram5_run : box30654_2_gram3_right.bind (run row30654Orientation.signs 25 0x40b340a3b063a0436043b0727062a04260424051504163a864a742a7a3b6a2b654a6a786a586437650b3a083b5638053b062) = box30654_2_gram5_run0 :=
  box30654_2_gram5_run0_eq

def box30654_2_gram5 : Tree 12 := .close 25 0x40b340a3b063a0436043b0727062a04260424051504163a864a742a7a3b6a2b654a6a786a586437650b3a083b5638053b062
private theorem box30654_2_gram5_checked : box30654_2_gram5.checkToFrom row30654Orientation.signs (fun _ => false) box30654_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box30654_2_gram5_run (by decide +kernel)

def box30654_2_gram3 : Tree 12 := .split 87 0xa4b963b863a853a8a586738686b3a5b350b3b863b5636072b062703263a853a864a7a3b673b632b6a58686b376b260727032b3a963b863a873b632b6ba76b27686b3a5b3b863b56376b263a853a8b27686b3a5b376b2b3a963a8a586ba76b27686b376b263a8b27686b376b2b3a963a8a3b6ba76b27686b376b263a8b27686b376b2b46263a8b27686b376b2b3a963a886a764a7a3b6ba76b27676b263a886a7b276a38476b2ba728476b2766472 6 8 (-130914342897026) box30654_2_gram4 box30654_2_gram5
private theorem box30654_2_gram3_checked : box30654_2_gram3.checkToFrom row30654Orientation.signs (fun _ => false) box30654_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box30654_2_gram3_run box30654_2_gram3_left_eq box30654_2_gram3_right_eq box30654_2_gram4_checked box30654_2_gram5_checked

private def box30654_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram2_right.bind (run row30654Orientation.signs 1 0x64a7))).map Grid.toRows)
private def box30654_2_gram6_run0 : Option (Grid 12) := box30654_2_gram6_run0Rows.map Grid.ofRows
private theorem box30654_2_gram6_run0_eq : (box30654_2_gram2_right.bind (run row30654Orientation.signs 1 0x64a7)) = box30654_2_gram6_run0 := by decide +kernel

private theorem box30654_2_gram6_run : box30654_2_gram2_right.bind (run row30654Orientation.signs 1 0x64a7) = box30654_2_gram6_run0 :=
  box30654_2_gram6_run0_eq

private def box30654_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_2_gram6_run0 0 0 6 8 (-152515988288664) false).map Grid.toRows)
private def box30654_2_gram6_left : Option (Grid 12) := box30654_2_gram6_leftRows.map Grid.ofRows
private theorem box30654_2_gram6_left_eq : splitChild? row30654Orientation.signs box30654_2_gram6_run0 0 0 6 8 (-152515988288664) false = box30654_2_gram6_left := by decide +kernel

private def box30654_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_2_gram6_run0 0 0 6 8 (-152515988288664) true).map Grid.toRows)
private def box30654_2_gram6_right : Option (Grid 12) := box30654_2_gram6_rightRows.map Grid.ofRows
private theorem box30654_2_gram6_right_eq : splitChild? row30654Orientation.signs box30654_2_gram6_run0 0 0 6 8 (-152515988288664) true = box30654_2_gram6_right := by decide +kernel

private def box30654_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram6_left.bind (run row30654Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30654_2_gram7_run0 : Option (Grid 12) := box30654_2_gram7_run0Rows.map Grid.ofRows
private theorem box30654_2_gram7_run0_eq : (box30654_2_gram6_left.bind (run row30654Orientation.signs 1 0x8076)) = box30654_2_gram7_run0 := by decide +kernel

private theorem box30654_2_gram7_run : box30654_2_gram6_left.bind (run row30654Orientation.signs 1 0x8076) = box30654_2_gram7_run0 :=
  box30654_2_gram7_run0_eq

def box30654_2_gram7 : Tree 12 := .close 1 0x8076
private theorem box30654_2_gram7_checked : box30654_2_gram7.checkToFrom row30654Orientation.signs (fun _ => false) box30654_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box30654_2_gram7_run (by decide +kernel)

private def box30654_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram6_right.bind (run row30654Orientation.signs 11 0x96b8986396b8986396b863a8a3b6ba5363a8a3b5a586))).map Grid.toRows)
private def box30654_2_gram8_run0 : Option (Grid 12) := box30654_2_gram8_run0Rows.map Grid.ofRows
private theorem box30654_2_gram8_run0_eq : (box30654_2_gram6_right.bind (run row30654Orientation.signs 11 0x96b8986396b8986396b863a8a3b6ba5363a8a3b5a586)) = box30654_2_gram8_run0 := by decide +kernel

private theorem box30654_2_gram8_run : box30654_2_gram6_right.bind (run row30654Orientation.signs 11 0x96b8986396b8986396b863a8a3b6ba5363a8a3b5a586) = box30654_2_gram8_run0 :=
  box30654_2_gram8_run0_eq

private def box30654_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_2_gram8_run0 0 0 6 7 (86682027774670) false).map Grid.toRows)
private def box30654_2_gram8_left : Option (Grid 12) := box30654_2_gram8_leftRows.map Grid.ofRows
private theorem box30654_2_gram8_left_eq : splitChild? row30654Orientation.signs box30654_2_gram8_run0 0 0 6 7 (86682027774670) false = box30654_2_gram8_left := by decide +kernel

private def box30654_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_2_gram8_run0 0 0 6 7 (86682027774670) true).map Grid.toRows)
private def box30654_2_gram8_right : Option (Grid 12) := box30654_2_gram8_rightRows.map Grid.ofRows
private theorem box30654_2_gram8_right_eq : splitChild? row30654Orientation.signs box30654_2_gram8_run0 0 0 6 7 (86682027774670) true = box30654_2_gram8_right := by decide +kernel

private def box30654_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram8_left.bind (run row30654Orientation.signs 8 0x96a898a696a898a696a898a6ba769863))).map Grid.toRows)
private def box30654_2_gram9_run0 : Option (Grid 12) := box30654_2_gram9_run0Rows.map Grid.ofRows
private theorem box30654_2_gram9_run0_eq : (box30654_2_gram8_left.bind (run row30654Orientation.signs 8 0x96a898a696a898a696a898a6ba769863)) = box30654_2_gram9_run0 := by decide +kernel

private theorem box30654_2_gram9_run : box30654_2_gram8_left.bind (run row30654Orientation.signs 8 0x96a898a696a898a696a898a6ba769863) = box30654_2_gram9_run0 :=
  box30654_2_gram9_run0_eq

private def box30654_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_2_gram9_run0 0 0 6 8 (-131420424340132) false).map Grid.toRows)
private def box30654_2_gram9_left : Option (Grid 12) := box30654_2_gram9_leftRows.map Grid.ofRows
private theorem box30654_2_gram9_left_eq : splitChild? row30654Orientation.signs box30654_2_gram9_run0 0 0 6 8 (-131420424340132) false = box30654_2_gram9_left := by decide +kernel

private def box30654_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_2_gram9_run0 0 0 6 8 (-131420424340132) true).map Grid.toRows)
private def box30654_2_gram9_right : Option (Grid 12) := box30654_2_gram9_rightRows.map Grid.ofRows
private theorem box30654_2_gram9_right_eq : splitChild? row30654Orientation.signs box30654_2_gram9_run0 0 0 6 8 (-131420424340132) true = box30654_2_gram9_right := by decide +kernel

private def box30654_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram9_left.bind (run row30654Orientation.signs 21 0xb398b8a698a6b3a6ba8686b3ba639863ba5396b863b896a863a853a8a3b698a6ba86a586b386b8639863))).map Grid.toRows)
private def box30654_2_gram10_run0 : Option (Grid 12) := box30654_2_gram10_run0Rows.map Grid.ofRows
private theorem box30654_2_gram10_run0_eq : (box30654_2_gram9_left.bind (run row30654Orientation.signs 21 0xb398b8a698a6b3a6ba8686b3ba639863ba5396b863b896a863a853a8a3b698a6ba86a586b386b8639863)) = box30654_2_gram10_run0 := by decide +kernel

private theorem box30654_2_gram10_run : box30654_2_gram9_left.bind (run row30654Orientation.signs 21 0xb398b8a698a6b3a6ba8686b3ba639863ba5396b863b896a863a853a8a3b698a6ba86a586b386b8639863) = box30654_2_gram10_run0 :=
  box30654_2_gram10_run0_eq

def box30654_2_gram10 : Tree 12 := .close 21 0xb398b8a698a6b3a6ba8686b3ba639863ba5396b863b896a863a853a8a3b698a6ba86a586b386b8639863
private theorem box30654_2_gram10_checked : box30654_2_gram10.checkToFrom row30654Orientation.signs (fun _ => false) box30654_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box30654_2_gram10_run (by decide +kernel)

private def box30654_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram9_right.bind (run row30654Orientation.signs 32 0xb3a996b863b853b896a8b395ba85b8639863b3a9b5a695a6b395ba85ba53b3a996b853b896a8a3b698a6b5a695a6b395ba85b8639863ba53b3a996b863b853b896a8a3b698a6b5a695a6b395ba85b8639863ba53b3a996b853b896a898a6b5a695a696a864b7a3b698a6ba85b8639863b463ba53b3a996b896a864b798a6b5a64376ba85a3659863b463ba5396b863b853b896a864b798a6b5a673864376ba85b8639863b563ba53b3a996a863a853a8a3b698a6b5a6ba86a5867386))).map Grid.toRows)
private def box30654_2_gram11_run0 : Option (Grid 12) := box30654_2_gram11_run0Rows.map Grid.ofRows
private theorem box30654_2_gram11_run0_eq : (box30654_2_gram9_right.bind (run row30654Orientation.signs 32 0xb3a996b863b853b896a8b395ba85b8639863b3a9b5a695a6b395ba85ba53b3a996b853b896a8a3b698a6b5a695a6b395ba85b8639863ba53b3a996b863b853b896a8a3b698a6b5a695a6b395ba85b8639863ba53b3a996b853b896a898a6b5a695a696a864b7a3b698a6ba85b8639863b463ba53b3a996b896a864b798a6b5a64376ba85a3659863b463ba5396b863b853b896a864b798a6b5a673864376ba85b8639863b563ba53b3a996a863a853a8a3b698a6b5a6ba86a5867386)) = box30654_2_gram11_run0 := by decide +kernel

private def box30654_2_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram11_run0.bind (run row30654Orientation.signs 32 0xb3a996b863b853b896a8b395ba85b8639863b3a9b5a695a6b395ba85ba53b3a996b853b896a8a3b698a6b5a695a6b395ba85b8639863ba53b3a996b863b853b896a8a3b698a6b5a695a6b395ba85b8639863ba53b3a996b853b896a898a6b5a695a696a864b7a3b698a6ba85b8639863b463ba53b3a996b896a864b7))).map Grid.toRows)
private def box30654_2_gram11_run32 : Option (Grid 12) := box30654_2_gram11_run32Rows.map Grid.ofRows
private theorem box30654_2_gram11_run32_eq : (box30654_2_gram11_run0.bind (run row30654Orientation.signs 32 0xb3a996b863b853b896a8b395ba85b8639863b3a9b5a695a6b395ba85ba53b3a996b853b896a8a3b698a6b5a695a6b395ba85b8639863ba53b3a996b863b853b896a8a3b698a6b5a695a6b395ba85b8639863ba53b3a996b853b896a898a6b5a695a696a864b7a3b698a6ba85b8639863b463ba53b3a996b896a864b7)) = box30654_2_gram11_run32 := by decide +kernel

private def box30654_2_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram11_run32.bind (run row30654Orientation.signs 30 0xb3a996b863b853b896a8b395ba85b8639863b3a9b5a695a6b395ba85ba53b3a996b853b896a8a3b698a6b5a695a6b395ba85b8639863ba53b3a996b8))).map Grid.toRows)
private def box30654_2_gram11_run64 : Option (Grid 12) := box30654_2_gram11_run64Rows.map Grid.ofRows
private theorem box30654_2_gram11_run64_eq : (box30654_2_gram11_run32.bind (run row30654Orientation.signs 30 0xb3a996b863b853b896a8b395ba85b8639863b3a9b5a695a6b395ba85ba53b3a996b853b896a8a3b698a6b5a695a6b395ba85b8639863ba53b3a996b8)) = box30654_2_gram11_run64 := by decide +kernel

private theorem box30654_2_gram11_run : box30654_2_gram9_right.bind (run row30654Orientation.signs 94 0xb3a996b863b853b896a8b395ba85b8639863b3a9b5a695a6b395ba85ba53b3a996b853b896a8a3b698a6b5a695a6b395ba85b8639863ba53b3a996b863b853b896a8a3b698a6b5a695a6b395ba85b8639863ba53b3a996b853b896a898a6b5a695a696a864b7a3b698a6ba85b8639863b463ba53b3a996b896a864b798a6b5a64376ba85a3659863b463ba5396b863b853b896a864b798a6b5a673864376ba85b8639863b563ba53b3a996a863a853a8a3b698a6b5a6ba86a5867386) = box30654_2_gram11_run64 :=
  run_from_eq row30654Orientation.signs 32 62 0xb3a996b863b853b896a8b395ba85b8639863b3a9b5a695a6b395ba85ba53b3a996b853b896a8a3b698a6b5a695a6b395ba85b8639863ba53b3a996b863b853b896a8a3b698a6b5a695a6b395ba85b8639863ba53b3a996b853b896a898a6b5a695a696a864b7a3b698a6ba85b8639863b463ba53b3a996b896a864b798a6b5a64376ba85a3659863b463ba5396b863b853b896a864b798a6b5a673864376ba85b8639863b563ba53b3a996a863a853a8a3b698a6b5a6ba86a5867386 box30654_2_gram11_run0_eq (run_from_eq row30654Orientation.signs 32 30 0xb3a996b863b853b896a8b395ba85b8639863b3a9b5a695a6b395ba85ba53b3a996b853b896a8a3b698a6b5a695a6b395ba85b8639863ba53b3a996b863b853b896a8a3b698a6b5a695a6b395ba85b8639863ba53b3a996b853b896a898a6b5a695a696a864b7a3b698a6ba85b8639863b463ba53b3a996b896a864b7 box30654_2_gram11_run32_eq (box30654_2_gram11_run64_eq))

private def box30654_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_2_gram11_run64 0 0 6 7 (74860611466206) false).map Grid.toRows)
private def box30654_2_gram11_left : Option (Grid 12) := box30654_2_gram11_leftRows.map Grid.ofRows
private theorem box30654_2_gram11_left_eq : splitChild? row30654Orientation.signs box30654_2_gram11_run64 0 0 6 7 (74860611466206) false = box30654_2_gram11_left := by decide +kernel

private def box30654_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_2_gram11_run64 0 0 6 7 (74860611466206) true).map Grid.toRows)
private def box30654_2_gram11_right : Option (Grid 12) := box30654_2_gram11_rightRows.map Grid.ofRows
private theorem box30654_2_gram11_right_eq : splitChild? row30654Orientation.signs box30654_2_gram11_run64 0 0 6 7 (74860611466206) true = box30654_2_gram11_right := by decide +kernel

private def box30654_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram11_left.bind (run row30654Orientation.signs 24 0x432121303120321032b631b5b1942194b476917571547563b4635463b3a995b864b797b673b692b675a6ba764376b276))).map Grid.toRows)
private def box30654_2_gram12_run0 : Option (Grid 12) := box30654_2_gram12_run0Rows.map Grid.ofRows
private theorem box30654_2_gram12_run0_eq : (box30654_2_gram11_left.bind (run row30654Orientation.signs 24 0x432121303120321032b631b5b1942194b476917571547563b4635463b3a995b864b797b673b692b675a6ba764376b276)) = box30654_2_gram12_run0 := by decide +kernel

private theorem box30654_2_gram12_run : box30654_2_gram11_left.bind (run row30654Orientation.signs 24 0x432121303120321032b631b5b1942194b476917571547563b4635463b3a995b864b797b673b692b675a6ba764376b276) = box30654_2_gram12_run0 :=
  box30654_2_gram12_run0_eq

def box30654_2_gram12 : Tree 12 := .close 24 0x432121303120321032b631b5b1942194b476917571547563b4635463b3a995b864b797b673b692b675a6ba764376b276
private theorem box30654_2_gram12_checked : box30654_2_gram12.checkToFrom row30654Orientation.signs (fun _ => false) box30654_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box30654_2_gram12_run (by decide +kernel)

private def box30654_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram11_right.bind (run row30654Orientation.signs 31 0x9182914281428421213092b632b6b39581653165846361433120b3a963b853b864b742b764a7b497438797b632b695a67386ba768476b2768276b395b863))).map Grid.toRows)
private def box30654_2_gram13_run0 : Option (Grid 12) := box30654_2_gram13_run0Rows.map Grid.ofRows
private theorem box30654_2_gram13_run0_eq : (box30654_2_gram11_right.bind (run row30654Orientation.signs 31 0x9182914281428421213092b632b6b39581653165846361433120b3a963b853b864b742b764a7b497438797b632b695a67386ba768476b2768276b395b863)) = box30654_2_gram13_run0 := by decide +kernel

private theorem box30654_2_gram13_run : box30654_2_gram11_right.bind (run row30654Orientation.signs 31 0x9182914281428421213092b632b6b39581653165846361433120b3a963b853b864b742b764a7b497438797b632b695a67386ba768476b2768276b395b863) = box30654_2_gram13_run0 :=
  box30654_2_gram13_run0_eq

def box30654_2_gram13 : Tree 12 := .close 31 0x9182914281428421213092b632b6b39581653165846361433120b3a963b853b864b742b764a7b497438797b632b695a67386ba768476b2768276b395b863
private theorem box30654_2_gram13_checked : box30654_2_gram13.checkToFrom row30654Orientation.signs (fun _ => false) box30654_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box30654_2_gram13_run (by decide +kernel)

def box30654_2_gram11 : Tree 12 := .split 94 0xb3a996b863b853b896a8b395ba85b8639863b3a9b5a695a6b395ba85ba53b3a996b853b896a8a3b698a6b5a695a6b395ba85b8639863ba53b3a996b863b853b896a8a3b698a6b5a695a6b395ba85b8639863ba53b3a996b853b896a898a6b5a695a696a864b7a3b698a6ba85b8639863b463ba53b3a996b896a864b798a6b5a64376ba85a3659863b463ba5396b863b853b896a864b798a6b5a673864376ba85b8639863b563ba53b3a996a863a853a8a3b698a6b5a6ba86a5867386 6 7 (74860611466206) box30654_2_gram12 box30654_2_gram13
private theorem box30654_2_gram11_checked : box30654_2_gram11.checkToFrom row30654Orientation.signs (fun _ => false) box30654_2_gram9_right = true :=
  Tree.checkToFrom_split_eq box30654_2_gram11_run box30654_2_gram11_left_eq box30654_2_gram11_right_eq box30654_2_gram12_checked box30654_2_gram13_checked

def box30654_2_gram9 : Tree 12 := .split 8 0x96a898a696a898a696a898a6ba769863 6 8 (-131420424340132) box30654_2_gram10 box30654_2_gram11
private theorem box30654_2_gram9_checked : box30654_2_gram9.checkToFrom row30654Orientation.signs (fun _ => false) box30654_2_gram8_left = true :=
  Tree.checkToFrom_split_eq box30654_2_gram9_run box30654_2_gram9_left_eq box30654_2_gram9_right_eq box30654_2_gram10_checked box30654_2_gram11_checked

private def box30654_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram8_right.bind (run row30654Orientation.signs 7 0x64b742b7b46264b764a7ba76b276))).map Grid.toRows)
private def box30654_2_gram14_run0 : Option (Grid 12) := box30654_2_gram14_run0Rows.map Grid.ofRows
private theorem box30654_2_gram14_run0_eq : (box30654_2_gram8_right.bind (run row30654Orientation.signs 7 0x64b742b7b46264b764a7ba76b276)) = box30654_2_gram14_run0 := by decide +kernel

private theorem box30654_2_gram14_run : box30654_2_gram8_right.bind (run row30654Orientation.signs 7 0x64b742b7b46264b764a7ba76b276) = box30654_2_gram14_run0 :=
  box30654_2_gram14_run0_eq

private def box30654_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_2_gram14_run0 0 0 6 8 (-131420424340132) false).map Grid.toRows)
private def box30654_2_gram14_left : Option (Grid 12) := box30654_2_gram14_leftRows.map Grid.ofRows
private theorem box30654_2_gram14_left_eq : splitChild? row30654Orientation.signs box30654_2_gram14_run0 0 0 6 8 (-131420424340132) false = box30654_2_gram14_left := by decide +kernel

private def box30654_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_2_gram14_run0 0 0 6 8 (-131420424340132) true).map Grid.toRows)
private def box30654_2_gram14_right : Option (Grid 12) := box30654_2_gram14_rightRows.map Grid.ofRows
private theorem box30654_2_gram14_right_eq : splitChild? row30654Orientation.signs box30654_2_gram14_run0 0 0 6 8 (-131420424340132) true = box30654_2_gram14_right := by decide +kernel

private def box30654_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram14_left.bind (run row30654Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30654_2_gram15_run0 : Option (Grid 12) := box30654_2_gram15_run0Rows.map Grid.ofRows
private theorem box30654_2_gram15_run0_eq : (box30654_2_gram14_left.bind (run row30654Orientation.signs 1 0x8076)) = box30654_2_gram15_run0 := by decide +kernel

private theorem box30654_2_gram15_run : box30654_2_gram14_left.bind (run row30654Orientation.signs 1 0x8076) = box30654_2_gram15_run0 :=
  box30654_2_gram15_run0_eq

def box30654_2_gram15 : Tree 12 := .close 1 0x8076
private theorem box30654_2_gram15_checked : box30654_2_gram15.checkToFrom row30654Orientation.signs (fun _ => false) box30654_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box30654_2_gram15_run (by decide +kernel)

private def box30654_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram14_right.bind (run row30654Orientation.signs 22 0x10a5a1422130312032b6a175a165715431545463b3a975a863a853a84387a2b675a6ba86a586a38673868476))).map Grid.toRows)
private def box30654_2_gram16_run0 : Option (Grid 12) := box30654_2_gram16_run0Rows.map Grid.ofRows
private theorem box30654_2_gram16_run0_eq : (box30654_2_gram14_right.bind (run row30654Orientation.signs 22 0x10a5a1422130312032b6a175a165715431545463b3a975a863a853a84387a2b675a6ba86a586a38673868476)) = box30654_2_gram16_run0 := by decide +kernel

private theorem box30654_2_gram16_run : box30654_2_gram14_right.bind (run row30654Orientation.signs 22 0x10a5a1422130312032b6a175a165715431545463b3a975a863a853a84387a2b675a6ba86a586a38673868476) = box30654_2_gram16_run0 :=
  box30654_2_gram16_run0_eq

def box30654_2_gram16 : Tree 12 := .close 22 0x10a5a1422130312032b6a175a165715431545463b3a975a863a853a84387a2b675a6ba86a586a38673868476
private theorem box30654_2_gram16_checked : box30654_2_gram16.checkToFrom row30654Orientation.signs (fun _ => false) box30654_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box30654_2_gram16_run (by decide +kernel)

def box30654_2_gram14 : Tree 12 := .split 7 0x64b742b7b46264b764a7ba76b276 6 8 (-131420424340132) box30654_2_gram15 box30654_2_gram16
private theorem box30654_2_gram14_checked : box30654_2_gram14.checkToFrom row30654Orientation.signs (fun _ => false) box30654_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box30654_2_gram14_run box30654_2_gram14_left_eq box30654_2_gram14_right_eq box30654_2_gram15_checked box30654_2_gram16_checked

def box30654_2_gram8 : Tree 12 := .split 11 0x96b8986396b8986396b863a8a3b6ba5363a8a3b5a586 6 7 (86682027774670) box30654_2_gram9 box30654_2_gram14
private theorem box30654_2_gram8_checked : box30654_2_gram8.checkToFrom row30654Orientation.signs (fun _ => false) box30654_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box30654_2_gram8_run box30654_2_gram8_left_eq box30654_2_gram8_right_eq box30654_2_gram9_checked box30654_2_gram14_checked

def box30654_2_gram6 : Tree 12 := .split 1 0x64a7 6 8 (-152515988288664) box30654_2_gram7 box30654_2_gram8
private theorem box30654_2_gram6_checked : box30654_2_gram6.checkToFrom row30654Orientation.signs (fun _ => false) box30654_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box30654_2_gram6_run box30654_2_gram6_left_eq box30654_2_gram6_right_eq box30654_2_gram7_checked box30654_2_gram8_checked

def box30654_2_gram2 : Tree 12 := .split 1 0x63b8 6 7 (63039195157742) box30654_2_gram3 box30654_2_gram6
theorem box30654_2_gram2_checked : box30654_2_gram2.checkToFrom row30654Orientation.signs (fun _ => false) box30654_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box30654_2_gram2_run box30654_2_gram2_left_eq box30654_2_gram2_right_eq box30654_2_gram3_checked box30654_2_gram6_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
