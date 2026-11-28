module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.Bounds

/-! # Gram checks for row 12112 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_3_gram408_run : box12112_3_gram258_right.bind (run row12112Orientation.signs 0 0x0) = box12112_3_gram258_right :=
  run_from_zero row12112Orientation.signs 0 box12112_3_gram258_right

private def box12112_3_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram258_right 0 0 2 8 (-109871822293414) false).map Grid.toRows)
private def box12112_3_gram408_left : Option (Grid 12) := box12112_3_gram408_leftRows.map Grid.ofRows
private theorem box12112_3_gram408_left_eq : splitChild? row12112Orientation.signs box12112_3_gram258_right 0 0 2 8 (-109871822293414) false = box12112_3_gram408_left := by decide +kernel

private def box12112_3_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram258_right 0 0 2 8 (-109871822293414) true).map Grid.toRows)
private def box12112_3_gram408_right : Option (Grid 12) := box12112_3_gram408_rightRows.map Grid.ofRows
private theorem box12112_3_gram408_right_eq : splitChild? row12112Orientation.signs box12112_3_gram258_right 0 0 2 8 (-109871822293414) true = box12112_3_gram408_right := by decide +kernel

private theorem box12112_3_gram409_run : box12112_3_gram408_left.bind (run row12112Orientation.signs 0 0x0) = box12112_3_gram408_left :=
  run_from_zero row12112Orientation.signs 0 box12112_3_gram408_left

private def box12112_3_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram408_left 0 0 2 3 (77375014354418) false).map Grid.toRows)
private def box12112_3_gram409_left : Option (Grid 12) := box12112_3_gram409_leftRows.map Grid.ofRows
private theorem box12112_3_gram409_left_eq : splitChild? row12112Orientation.signs box12112_3_gram408_left 0 0 2 3 (77375014354418) false = box12112_3_gram409_left := by decide +kernel

private def box12112_3_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram408_left 0 0 2 3 (77375014354418) true).map Grid.toRows)
private def box12112_3_gram409_right : Option (Grid 12) := box12112_3_gram409_rightRows.map Grid.ofRows
private theorem box12112_3_gram409_right_eq : splitChild? row12112Orientation.signs box12112_3_gram408_left 0 0 2 3 (77375014354418) true = box12112_3_gram409_right := by decide +kernel

private def box12112_3_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram409_left.bind (run row12112Orientation.signs 7 0xb387b873b387b873b387b873b362))).map Grid.toRows)
private def box12112_3_gram410_run0 : Option (Grid 12) := box12112_3_gram410_run0Rows.map Grid.ofRows
private theorem box12112_3_gram410_run0_eq : (box12112_3_gram409_left.bind (run row12112Orientation.signs 7 0xb387b873b387b873b387b873b362)) = box12112_3_gram410_run0 := by decide +kernel

private theorem box12112_3_gram410_run : box12112_3_gram409_left.bind (run row12112Orientation.signs 7 0xb387b873b387b873b387b873b362) = box12112_3_gram410_run0 :=
  box12112_3_gram410_run0_eq

private def box12112_3_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram410_run0 0 0 3 6 (156059126821663) false).map Grid.toRows)
private def box12112_3_gram410_left : Option (Grid 12) := box12112_3_gram410_leftRows.map Grid.ofRows
private theorem box12112_3_gram410_left_eq : splitChild? row12112Orientation.signs box12112_3_gram410_run0 0 0 3 6 (156059126821663) false = box12112_3_gram410_left := by decide +kernel

private def box12112_3_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram410_run0 0 0 3 6 (156059126821663) true).map Grid.toRows)
private def box12112_3_gram410_right : Option (Grid 12) := box12112_3_gram410_rightRows.map Grid.ofRows
private theorem box12112_3_gram410_right_eq : splitChild? row12112Orientation.signs box12112_3_gram410_run0 0 0 3 6 (156059126821663) true = box12112_3_gram410_right := by decide +kernel

private def box12112_3_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram410_left.bind (run row12112Orientation.signs 32 0x65828231213032b68673b38776b3b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b36232b6b387b873b173b263b362b387b873b263b362b263))).map Grid.toRows)
private def box12112_3_gram411_run0 : Option (Grid 12) := box12112_3_gram411_run0Rows.map Grid.ofRows
private theorem box12112_3_gram411_run0_eq : (box12112_3_gram410_left.bind (run row12112Orientation.signs 32 0x65828231213032b68673b38776b3b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b36232b6b387b873b173b263b362b387b873b263b362b263)) = box12112_3_gram411_run0 := by decide +kernel

private def box12112_3_gram411_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram411_run0.bind (run row12112Orientation.signs 7 0x65828231213032b68673b38776b3))).map Grid.toRows)
private def box12112_3_gram411_run32 : Option (Grid 12) := box12112_3_gram411_run32Rows.map Grid.ofRows
private theorem box12112_3_gram411_run32_eq : (box12112_3_gram411_run0.bind (run row12112Orientation.signs 7 0x65828231213032b68673b38776b3)) = box12112_3_gram411_run32 := by decide +kernel

private theorem box12112_3_gram411_run : box12112_3_gram410_left.bind (run row12112Orientation.signs 39 0x65828231213032b68673b38776b3b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b36232b6b387b873b173b263b362b387b873b263b362b263) = box12112_3_gram411_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x65828231213032b68673b38776b3b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b36232b6b387b873b173b263b362b387b873b263b362b263 box12112_3_gram411_run0_eq (box12112_3_gram411_run32_eq)

private def box12112_3_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram411_run32 0 0 2 8 (-151101633900458) false).map Grid.toRows)
private def box12112_3_gram411_left : Option (Grid 12) := box12112_3_gram411_leftRows.map Grid.ofRows
private theorem box12112_3_gram411_left_eq : splitChild? row12112Orientation.signs box12112_3_gram411_run32 0 0 2 8 (-151101633900458) false = box12112_3_gram411_left := by decide +kernel

private def box12112_3_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram411_run32 0 0 2 8 (-151101633900458) true).map Grid.toRows)
private def box12112_3_gram411_right : Option (Grid 12) := box12112_3_gram411_rightRows.map Grid.ofRows
private theorem box12112_3_gram411_right_eq : splitChild? row12112Orientation.signs box12112_3_gram411_run32 0 0 2 8 (-151101633900458) true = box12112_3_gram411_right := by decide +kernel

private def box12112_3_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram411_left.bind (run row12112Orientation.signs 10 0xb387b873b263b36232b6b263b387b873b362b263))).map Grid.toRows)
private def box12112_3_gram412_run0 : Option (Grid 12) := box12112_3_gram412_run0Rows.map Grid.ofRows
private theorem box12112_3_gram412_run0_eq : (box12112_3_gram411_left.bind (run row12112Orientation.signs 10 0xb387b873b263b36232b6b263b387b873b362b263)) = box12112_3_gram412_run0 := by decide +kernel

private theorem box12112_3_gram412_run : box12112_3_gram411_left.bind (run row12112Orientation.signs 10 0xb387b873b263b36232b6b263b387b873b362b263) = box12112_3_gram412_run0 :=
  box12112_3_gram412_run0_eq

private def box12112_3_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram412_run0 0 0 3 6 (131825312756305) false).map Grid.toRows)
private def box12112_3_gram412_left : Option (Grid 12) := box12112_3_gram412_leftRows.map Grid.ofRows
private theorem box12112_3_gram412_left_eq : splitChild? row12112Orientation.signs box12112_3_gram412_run0 0 0 3 6 (131825312756305) false = box12112_3_gram412_left := by decide +kernel

private def box12112_3_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram412_run0 0 0 3 6 (131825312756305) true).map Grid.toRows)
private def box12112_3_gram412_right : Option (Grid 12) := box12112_3_gram412_rightRows.map Grid.ofRows
private theorem box12112_3_gram412_right_eq : splitChild? row12112Orientation.signs box12112_3_gram412_run0 0 0 3 6 (131825312756305) true = box12112_3_gram412_right := by decide +kernel

private def box12112_3_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram412_left.bind (run row12112Orientation.signs 32 0x8032325151bab1a5a194b5a3b583b873b5639172b3626532b132a1325132a321213053b8a2b8a3b7b38732b6a2857285a19472b3b873b5637563b2639172b3626532a1328231a7212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19472b3b583b873b5637563b2639172b36265328231a721213053b8b38732b6a8b5a285728576b372b37283b873b5637563b263b36265328132823121305120b38732b6a8b576b3b873b563b2635063b36265328132603282312130))).map Grid.toRows)
private def box12112_3_gram413_run0 : Option (Grid 12) := box12112_3_gram413_run0Rows.map Grid.ofRows
private theorem box12112_3_gram413_run0_eq : (box12112_3_gram412_left.bind (run row12112Orientation.signs 32 0x8032325151bab1a5a194b5a3b583b873b5639172b3626532b132a1325132a321213053b8a2b8a3b7b38732b6a2857285a19472b3b873b5637563b2639172b3626532a1328231a7212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19472b3b583b873b5637563b2639172b36265328231a721213053b8b38732b6a8b5a285728576b372b37283b873b5637563b263b36265328132823121305120b38732b6a8b576b3b873b563b2635063b36265328132603282312130)) = box12112_3_gram413_run0 := by decide +kernel

private def box12112_3_gram413_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram413_run0.bind (run row12112Orientation.signs 32 0x8032325151bab1a5a194b5a3b583b873b5639172b3626532b132a1325132a321213053b8a2b8a3b7b38732b6a2857285a19472b3b873b5637563b2639172b3626532a1328231a7212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19472b3b583b873b5637563b2639172b36265328231a721213053b8))).map Grid.toRows)
private def box12112_3_gram413_run32 : Option (Grid 12) := box12112_3_gram413_run32Rows.map Grid.ofRows
private theorem box12112_3_gram413_run32_eq : (box12112_3_gram413_run0.bind (run row12112Orientation.signs 32 0x8032325151bab1a5a194b5a3b583b873b5639172b3626532b132a1325132a321213053b8a2b8a3b7b38732b6a2857285a19472b3b873b5637563b2639172b3626532a1328231a7212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19472b3b583b873b5637563b2639172b36265328231a721213053b8)) = box12112_3_gram413_run32 := by decide +kernel

private def box12112_3_gram413_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram413_run32.bind (run row12112Orientation.signs 28 0x8032325151bab1a5a194b5a3b583b873b5639172b3626532b132a1325132a321213053b8a2b8a3b7b38732b6a2857285a19472b3b873b563))).map Grid.toRows)
private def box12112_3_gram413_run64 : Option (Grid 12) := box12112_3_gram413_run64Rows.map Grid.ofRows
private theorem box12112_3_gram413_run64_eq : (box12112_3_gram413_run32.bind (run row12112Orientation.signs 28 0x8032325151bab1a5a194b5a3b583b873b5639172b3626532b132a1325132a321213053b8a2b8a3b7b38732b6a2857285a19472b3b873b563)) = box12112_3_gram413_run64 := by decide +kernel

private theorem box12112_3_gram413_run : box12112_3_gram412_left.bind (run row12112Orientation.signs 92 0x8032325151bab1a5a194b5a3b583b873b5639172b3626532b132a1325132a321213053b8a2b8a3b7b38732b6a2857285a19472b3b873b5637563b2639172b3626532a1328231a7212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19472b3b583b873b5637563b2639172b36265328231a721213053b8b38732b6a8b5a285728576b372b37283b873b5637563b263b36265328132823121305120b38732b6a8b576b3b873b563b2635063b36265328132603282312130) = box12112_3_gram413_run64 :=
  run_from_eq row12112Orientation.signs 32 60 0x8032325151bab1a5a194b5a3b583b873b5639172b3626532b132a1325132a321213053b8a2b8a3b7b38732b6a2857285a19472b3b873b5637563b2639172b3626532a1328231a7212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19472b3b583b873b5637563b2639172b36265328231a721213053b8b38732b6a8b5a285728576b372b37283b873b5637563b263b36265328132823121305120b38732b6a8b576b3b873b563b2635063b36265328132603282312130 box12112_3_gram413_run0_eq (run_from_eq row12112Orientation.signs 32 28 0x8032325151bab1a5a194b5a3b583b873b5639172b3626532b132a1325132a321213053b8a2b8a3b7b38732b6a2857285a19472b3b873b5637563b2639172b3626532a1328231a7212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19472b3b583b873b5637563b2639172b36265328231a721213053b8 box12112_3_gram413_run32_eq (box12112_3_gram413_run64_eq))

def box12112_3_gram413 : Tree 12 := .close 92 0x8032325151bab1a5a194b5a3b583b873b5639172b3626532b132a1325132a321213053b8a2b8a3b7b38732b6a2857285a19472b3b873b5637563b2639172b3626532a1328231a7212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19472b3b583b873b5637563b2639172b36265328231a721213053b8b38732b6a8b5a285728576b372b37283b873b5637563b263b36265328132823121305120b38732b6a8b576b3b873b563b2635063b36265328132603282312130
private theorem box12112_3_gram413_checked : box12112_3_gram413.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram412_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram413_run (by decide +kernel)

private def box12112_3_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram412_right.bind (run row12112Orientation.signs 2 0x803232b6))).map Grid.toRows)
private def box12112_3_gram414_run0 : Option (Grid 12) := box12112_3_gram414_run0Rows.map Grid.ofRows
private theorem box12112_3_gram414_run0_eq : (box12112_3_gram412_right.bind (run row12112Orientation.signs 2 0x803232b6)) = box12112_3_gram414_run0 := by decide +kernel

private theorem box12112_3_gram414_run : box12112_3_gram412_right.bind (run row12112Orientation.signs 2 0x803232b6) = box12112_3_gram414_run0 :=
  box12112_3_gram414_run0_eq

def box12112_3_gram414 : Tree 12 := .close 2 0x803232b6
private theorem box12112_3_gram414_checked : box12112_3_gram414.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram412_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram414_run (by decide +kernel)

def box12112_3_gram412 : Tree 12 := .split 10 0xb387b873b263b36232b6b263b387b873b362b263 3 6 (131825312756305) box12112_3_gram413 box12112_3_gram414
private theorem box12112_3_gram412_checked : box12112_3_gram412.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram411_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram412_run box12112_3_gram412_left_eq box12112_3_gram412_right_eq box12112_3_gram413_checked box12112_3_gram414_checked

private def box12112_3_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram411_right.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b387b873b263b362b263))).map Grid.toRows)
private def box12112_3_gram415_run0 : Option (Grid 12) := box12112_3_gram415_run0Rows.map Grid.ofRows
private theorem box12112_3_gram415_run0_eq : (box12112_3_gram411_right.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b387b873b263b362b263)) = box12112_3_gram415_run0 := by decide +kernel

private def box12112_3_gram415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram415_run0.bind (run row12112Orientation.signs 1 0xb387))).map Grid.toRows)
private def box12112_3_gram415_run32 : Option (Grid 12) := box12112_3_gram415_run32Rows.map Grid.ofRows
private theorem box12112_3_gram415_run32_eq : (box12112_3_gram415_run0.bind (run row12112Orientation.signs 1 0xb387)) = box12112_3_gram415_run32 := by decide +kernel

private theorem box12112_3_gram415_run : box12112_3_gram411_right.bind (run row12112Orientation.signs 33 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b387b873b263b362b263) = box12112_3_gram415_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b387b873b263b362b263 box12112_3_gram415_run0_eq (box12112_3_gram415_run32_eq)

private def box12112_3_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram415_run32 0 0 3 6 (131825312756305) false).map Grid.toRows)
private def box12112_3_gram415_left : Option (Grid 12) := box12112_3_gram415_leftRows.map Grid.ofRows
private theorem box12112_3_gram415_left_eq : splitChild? row12112Orientation.signs box12112_3_gram415_run32 0 0 3 6 (131825312756305) false = box12112_3_gram415_left := by decide +kernel

private def box12112_3_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram415_run32 0 0 3 6 (131825312756305) true).map Grid.toRows)
private def box12112_3_gram415_right : Option (Grid 12) := box12112_3_gram415_rightRows.map Grid.ofRows
private theorem box12112_3_gram415_right_eq : splitChild? row12112Orientation.signs box12112_3_gram415_run32 0 0 3 6 (131825312756305) true = box12112_3_gram415_right := by decide +kernel

private def box12112_3_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram415_left.bind (run row12112Orientation.signs 19 0x32b6b273b372b36232b6728572b37563b263b372b36232b6728576b37563b2637263b3626532))).map Grid.toRows)
private def box12112_3_gram416_run0 : Option (Grid 12) := box12112_3_gram416_run0Rows.map Grid.ofRows
private theorem box12112_3_gram416_run0_eq : (box12112_3_gram415_left.bind (run row12112Orientation.signs 19 0x32b6b273b372b36232b6728572b37563b263b372b36232b6728576b37563b2637263b3626532)) = box12112_3_gram416_run0 := by decide +kernel

private theorem box12112_3_gram416_run : box12112_3_gram415_left.bind (run row12112Orientation.signs 19 0x32b6b273b372b36232b6728572b37563b263b372b36232b6728576b37563b2637263b3626532) = box12112_3_gram416_run0 :=
  box12112_3_gram416_run0_eq

def box12112_3_gram416 : Tree 12 := .close 19 0x32b6b273b372b36232b6728572b37563b263b372b36232b6728576b37563b2637263b3626532
private theorem box12112_3_gram416_checked : box12112_3_gram416.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram415_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram416_run (by decide +kernel)

private def box12112_3_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram415_right.bind (run row12112Orientation.signs 12 0xb273b263b372b36232b6728572b37563b2637263b3626532))).map Grid.toRows)
private def box12112_3_gram417_run0 : Option (Grid 12) := box12112_3_gram417_run0Rows.map Grid.ofRows
private theorem box12112_3_gram417_run0_eq : (box12112_3_gram415_right.bind (run row12112Orientation.signs 12 0xb273b263b372b36232b6728572b37563b2637263b3626532)) = box12112_3_gram417_run0 := by decide +kernel

private theorem box12112_3_gram417_run : box12112_3_gram415_right.bind (run row12112Orientation.signs 12 0xb273b263b372b36232b6728572b37563b2637263b3626532) = box12112_3_gram417_run0 :=
  box12112_3_gram417_run0_eq

def box12112_3_gram417 : Tree 12 := .close 12 0xb273b263b372b36232b6728572b37563b2637263b3626532
private theorem box12112_3_gram417_checked : box12112_3_gram417.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram415_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram417_run (by decide +kernel)

def box12112_3_gram415 : Tree 12 := .split 33 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b387b873b263b362b263 3 6 (131825312756305) box12112_3_gram416 box12112_3_gram417
private theorem box12112_3_gram415_checked : box12112_3_gram415.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram411_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram415_run box12112_3_gram415_left_eq box12112_3_gram415_right_eq box12112_3_gram416_checked box12112_3_gram417_checked

def box12112_3_gram411 : Tree 12 := .split 39 0x65828231213032b68673b38776b3b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b36232b6b387b873b173b263b362b387b873b263b362b263 2 8 (-151101633900458) box12112_3_gram412 box12112_3_gram415
private theorem box12112_3_gram411_checked : box12112_3_gram411.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram410_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram411_run box12112_3_gram411_left_eq box12112_3_gram411_right_eq box12112_3_gram412_checked box12112_3_gram415_checked

private def box12112_3_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram410_right.bind (run row12112Orientation.signs 23 0x8065658360838673506365825062865286327632603282317230213032b6b3867285759365838673658293628630))).map Grid.toRows)
private def box12112_3_gram418_run0 : Option (Grid 12) := box12112_3_gram418_run0Rows.map Grid.ofRows
private theorem box12112_3_gram418_run0_eq : (box12112_3_gram410_right.bind (run row12112Orientation.signs 23 0x8065658360838673506365825062865286327632603282317230213032b6b3867285759365838673658293628630)) = box12112_3_gram418_run0 := by decide +kernel

private theorem box12112_3_gram418_run : box12112_3_gram410_right.bind (run row12112Orientation.signs 23 0x8065658360838673506365825062865286327632603282317230213032b6b3867285759365838673658293628630) = box12112_3_gram418_run0 :=
  box12112_3_gram418_run0_eq

def box12112_3_gram418 : Tree 12 := .close 23 0x8065658360838673506365825062865286327632603282317230213032b6b3867285759365838673658293628630
private theorem box12112_3_gram418_checked : box12112_3_gram418.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram410_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram418_run (by decide +kernel)

def box12112_3_gram410 : Tree 12 := .split 7 0xb387b873b387b873b387b873b362 3 6 (156059126821663) box12112_3_gram411 box12112_3_gram418
private theorem box12112_3_gram410_checked : box12112_3_gram410.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram409_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram410_run box12112_3_gram410_left_eq box12112_3_gram410_right_eq box12112_3_gram411_checked box12112_3_gram418_checked

private def box12112_3_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram409_right.bind (run row12112Orientation.signs 32 0x3210b3877283b873b0626032823121303210b387b8736582b362813221303210b387b296b8738673b362927182317621213061203210728361322130321072302130))).map Grid.toRows)
private def box12112_3_gram419_run0 : Option (Grid 12) := box12112_3_gram419_run0Rows.map Grid.ofRows
private theorem box12112_3_gram419_run0_eq : (box12112_3_gram409_right.bind (run row12112Orientation.signs 32 0x3210b3877283b873b0626032823121303210b387b8736582b362813221303210b387b296b8738673b362927182317621213061203210728361322130321072302130)) = box12112_3_gram419_run0 := by decide +kernel

private def box12112_3_gram419_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram419_run0.bind (run row12112Orientation.signs 1 0x3210))).map Grid.toRows)
private def box12112_3_gram419_run32 : Option (Grid 12) := box12112_3_gram419_run32Rows.map Grid.ofRows
private theorem box12112_3_gram419_run32_eq : (box12112_3_gram419_run0.bind (run row12112Orientation.signs 1 0x3210)) = box12112_3_gram419_run32 := by decide +kernel

private theorem box12112_3_gram419_run : box12112_3_gram409_right.bind (run row12112Orientation.signs 33 0x3210b3877283b873b0626032823121303210b387b8736582b362813221303210b387b296b8738673b362927182317621213061203210728361322130321072302130) = box12112_3_gram419_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x3210b3877283b873b0626032823121303210b387b8736582b362813221303210b387b296b8738673b362927182317621213061203210728361322130321072302130 box12112_3_gram419_run0_eq (box12112_3_gram419_run32_eq)

private def box12112_3_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram419_run32 0 0 3 6 (156059126821663) false).map Grid.toRows)
private def box12112_3_gram419_left : Option (Grid 12) := box12112_3_gram419_leftRows.map Grid.ofRows
private theorem box12112_3_gram419_left_eq : splitChild? row12112Orientation.signs box12112_3_gram419_run32 0 0 3 6 (156059126821663) false = box12112_3_gram419_left := by decide +kernel

private def box12112_3_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram419_run32 0 0 3 6 (156059126821663) true).map Grid.toRows)
private def box12112_3_gram419_right : Option (Grid 12) := box12112_3_gram419_rightRows.map Grid.ofRows
private theorem box12112_3_gram419_right_eq : splitChild? row12112Orientation.signs box12112_3_gram419_run32 0 0 3 6 (156059126821663) true = box12112_3_gram419_right := by decide +kernel

private def box12112_3_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram419_left.bind (run row12112Orientation.signs 26 0xb387b873b263b362b387b873b263b387b873403172854391a2517521b362936251325186a1948673b173b2639162516265326132))).map Grid.toRows)
private def box12112_3_gram420_run0 : Option (Grid 12) := box12112_3_gram420_run0Rows.map Grid.ofRows
private theorem box12112_3_gram420_run0_eq : (box12112_3_gram419_left.bind (run row12112Orientation.signs 26 0xb387b873b263b362b387b873b263b387b873403172854391a2517521b362936251325186a1948673b173b2639162516265326132)) = box12112_3_gram420_run0 := by decide +kernel

private theorem box12112_3_gram420_run : box12112_3_gram419_left.bind (run row12112Orientation.signs 26 0xb387b873b263b362b387b873b263b387b873403172854391a2517521b362936251325186a1948673b173b2639162516265326132) = box12112_3_gram420_run0 :=
  box12112_3_gram420_run0_eq

private def box12112_3_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram420_run0 0 0 3 6 (131825312756305) false).map Grid.toRows)
private def box12112_3_gram420_left : Option (Grid 12) := box12112_3_gram420_leftRows.map Grid.ofRows
private theorem box12112_3_gram420_left_eq : splitChild? row12112Orientation.signs box12112_3_gram420_run0 0 0 3 6 (131825312756305) false = box12112_3_gram420_left := by decide +kernel

private def box12112_3_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram420_run0 0 0 3 6 (131825312756305) true).map Grid.toRows)
private def box12112_3_gram420_right : Option (Grid 12) := box12112_3_gram420_rightRows.map Grid.ofRows
private theorem box12112_3_gram420_right_eq : splitChild? row12112Orientation.signs box12112_3_gram420_run0 0 0 3 6 (131825312756305) true = box12112_3_gram420_right := by decide +kernel

private def box12112_3_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram420_left.bind (run row12112Orientation.signs 32 0xb1a4b172a152a2b1b4807285b1a472b3b873b263b063b372b172b362a1324031752184b0b480a2b8a3b7a8b5728572b3b873b563b263b063b372b3624391a3414031a7217521728572b3b263b372b3629362439192717521b2637263b372b362936292717683b263b3629162653261326032))).map Grid.toRows)
private def box12112_3_gram421_run0 : Option (Grid 12) := box12112_3_gram421_run0Rows.map Grid.ofRows
private theorem box12112_3_gram421_run0_eq : (box12112_3_gram420_left.bind (run row12112Orientation.signs 32 0xb1a4b172a152a2b1b4807285b1a472b3b873b263b063b372b172b362a1324031752184b0b480a2b8a3b7a8b5728572b3b873b563b263b063b372b3624391a3414031a7217521728572b3b263b372b3629362439192717521b2637263b372b362936292717683b263b3629162653261326032)) = box12112_3_gram421_run0 := by decide +kernel

private def box12112_3_gram421_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram421_run0.bind (run row12112Orientation.signs 25 0xb1a4b172a152a2b1b4807285b1a472b3b873b263b063b372b172b362a1324031752184b0b480a2b8a3b7a8b5728572b3b873))).map Grid.toRows)
private def box12112_3_gram421_run32 : Option (Grid 12) := box12112_3_gram421_run32Rows.map Grid.ofRows
private theorem box12112_3_gram421_run32_eq : (box12112_3_gram421_run0.bind (run row12112Orientation.signs 25 0xb1a4b172a152a2b1b4807285b1a472b3b873b263b063b372b172b362a1324031752184b0b480a2b8a3b7a8b5728572b3b873)) = box12112_3_gram421_run32 := by decide +kernel

private theorem box12112_3_gram421_run : box12112_3_gram420_left.bind (run row12112Orientation.signs 57 0xb1a4b172a152a2b1b4807285b1a472b3b873b263b063b372b172b362a1324031752184b0b480a2b8a3b7a8b5728572b3b873b563b263b063b372b3624391a3414031a7217521728572b3b263b372b3629362439192717521b2637263b372b362936292717683b263b3629162653261326032) = box12112_3_gram421_run32 :=
  run_from_eq row12112Orientation.signs 32 25 0xb1a4b172a152a2b1b4807285b1a472b3b873b263b063b372b172b362a1324031752184b0b480a2b8a3b7a8b5728572b3b873b563b263b063b372b3624391a3414031a7217521728572b3b263b372b3629362439192717521b2637263b372b362936292717683b263b3629162653261326032 box12112_3_gram421_run0_eq (box12112_3_gram421_run32_eq)

def box12112_3_gram421 : Tree 12 := .close 57 0xb1a4b172a152a2b1b4807285b1a472b3b873b263b063b372b172b362a1324031752184b0b480a2b8a3b7a8b5728572b3b873b563b263b063b372b3624391a3414031a7217521728572b3b263b372b3629362439192717521b2637263b372b362936292717683b263b3629162653261326032
private theorem box12112_3_gram421_checked : box12112_3_gram421.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram420_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram421_run (by decide +kernel)

private def box12112_3_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram420_right.bind (run row12112Orientation.signs 23 0xb1a4b172a1525132b48053b8a2b8a8b5728575b372b3b583b873b073b563b263b372b362b03272b3b263b063b362))).map Grid.toRows)
private def box12112_3_gram422_run0 : Option (Grid 12) := box12112_3_gram422_run0Rows.map Grid.ofRows
private theorem box12112_3_gram422_run0_eq : (box12112_3_gram420_right.bind (run row12112Orientation.signs 23 0xb1a4b172a1525132b48053b8a2b8a8b5728575b372b3b583b873b073b563b263b372b362b03272b3b263b063b362)) = box12112_3_gram422_run0 := by decide +kernel

private theorem box12112_3_gram422_run : box12112_3_gram420_right.bind (run row12112Orientation.signs 23 0xb1a4b172a1525132b48053b8a2b8a8b5728575b372b3b583b873b073b563b263b372b362b03272b3b263b063b362) = box12112_3_gram422_run0 :=
  box12112_3_gram422_run0_eq

def box12112_3_gram422 : Tree 12 := .close 23 0xb1a4b172a1525132b48053b8a2b8a8b5728575b372b3b583b873b073b563b263b372b362b03272b3b263b063b362
private theorem box12112_3_gram422_checked : box12112_3_gram422.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram420_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram422_run (by decide +kernel)

def box12112_3_gram420 : Tree 12 := .split 26 0xb387b873b263b362b387b873b263b387b873403172854391a2517521b362936251325186a1948673b173b2639162516265326132 3 6 (131825312756305) box12112_3_gram421 box12112_3_gram422
private theorem box12112_3_gram420_checked : box12112_3_gram420.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram419_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram420_run box12112_3_gram420_left_eq box12112_3_gram420_right_eq box12112_3_gram421_checked box12112_3_gram422_checked

private def box12112_3_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram419_right.bind (run row12112Orientation.signs 18 0x80638653605353625062865263526532603232b653866385658360838673653276216130))).map Grid.toRows)
private def box12112_3_gram423_run0 : Option (Grid 12) := box12112_3_gram423_run0Rows.map Grid.ofRows
private theorem box12112_3_gram423_run0_eq : (box12112_3_gram419_right.bind (run row12112Orientation.signs 18 0x80638653605353625062865263526532603232b653866385658360838673653276216130)) = box12112_3_gram423_run0 := by decide +kernel

private theorem box12112_3_gram423_run : box12112_3_gram419_right.bind (run row12112Orientation.signs 18 0x80638653605353625062865263526532603232b653866385658360838673653276216130) = box12112_3_gram423_run0 :=
  box12112_3_gram423_run0_eq

def box12112_3_gram423 : Tree 12 := .close 18 0x80638653605353625062865263526532603232b653866385658360838673653276216130
private theorem box12112_3_gram423_checked : box12112_3_gram423.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram419_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram423_run (by decide +kernel)

def box12112_3_gram419 : Tree 12 := .split 33 0x3210b3877283b873b0626032823121303210b387b8736582b362813221303210b387b296b8738673b362927182317621213061203210728361322130321072302130 3 6 (156059126821663) box12112_3_gram420 box12112_3_gram423
private theorem box12112_3_gram419_checked : box12112_3_gram419.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram409_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram419_run box12112_3_gram419_left_eq box12112_3_gram419_right_eq box12112_3_gram420_checked box12112_3_gram423_checked

def box12112_3_gram409 : Tree 12 := .split 0 0x0 2 3 (77375014354418) box12112_3_gram410 box12112_3_gram419
private theorem box12112_3_gram409_checked : box12112_3_gram409.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram408_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram409_run box12112_3_gram409_left_eq box12112_3_gram409_right_eq box12112_3_gram410_checked box12112_3_gram419_checked

private theorem box12112_3_gram424_run : box12112_3_gram408_right.bind (run row12112Orientation.signs 0 0x0) = box12112_3_gram408_right :=
  run_from_zero row12112Orientation.signs 0 box12112_3_gram408_right

private def box12112_3_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram408_right 0 0 2 3 (82013866506657) false).map Grid.toRows)
private def box12112_3_gram424_left : Option (Grid 12) := box12112_3_gram424_leftRows.map Grid.ofRows
private theorem box12112_3_gram424_left_eq : splitChild? row12112Orientation.signs box12112_3_gram408_right 0 0 2 3 (82013866506657) false = box12112_3_gram424_left := by decide +kernel

private def box12112_3_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram408_right 0 0 2 3 (82013866506657) true).map Grid.toRows)
private def box12112_3_gram424_right : Option (Grid 12) := box12112_3_gram424_rightRows.map Grid.ofRows
private theorem box12112_3_gram424_right_eq : splitChild? row12112Orientation.signs box12112_3_gram408_right 0 0 2 3 (82013866506657) true = box12112_3_gram424_right := by decide +kernel

private def box12112_3_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram424_left.bind (run row12112Orientation.signs 3 0xb387b873b362))).map Grid.toRows)
private def box12112_3_gram425_run0 : Option (Grid 12) := box12112_3_gram425_run0Rows.map Grid.ofRows
private theorem box12112_3_gram425_run0_eq : (box12112_3_gram424_left.bind (run row12112Orientation.signs 3 0xb387b873b362)) = box12112_3_gram425_run0 := by decide +kernel

private theorem box12112_3_gram425_run : box12112_3_gram424_left.bind (run row12112Orientation.signs 3 0xb387b873b362) = box12112_3_gram425_run0 :=
  box12112_3_gram425_run0_eq

private def box12112_3_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram425_run0 0 0 3 6 (156059126821663) false).map Grid.toRows)
private def box12112_3_gram425_left : Option (Grid 12) := box12112_3_gram425_leftRows.map Grid.ofRows
private theorem box12112_3_gram425_left_eq : splitChild? row12112Orientation.signs box12112_3_gram425_run0 0 0 3 6 (156059126821663) false = box12112_3_gram425_left := by decide +kernel

private def box12112_3_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram425_run0 0 0 3 6 (156059126821663) true).map Grid.toRows)
private def box12112_3_gram425_right : Option (Grid 12) := box12112_3_gram425_rightRows.map Grid.ofRows
private theorem box12112_3_gram425_right_eq : splitChild? row12112Orientation.signs box12112_3_gram425_run0 0 0 3 6 (156059126821663) true = box12112_3_gram425_right := by decide +kernel

private def box12112_3_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram425_left.bind (run row12112Orientation.signs 32 0xb38732b682b3b8738673b263b38732b6b873b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b36232b66130b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263))).map Grid.toRows)
private def box12112_3_gram426_run0 : Option (Grid 12) := box12112_3_gram426_run0Rows.map Grid.ofRows
private theorem box12112_3_gram426_run0_eq : (box12112_3_gram425_left.bind (run row12112Orientation.signs 32 0xb38732b682b3b8738673b263b38732b6b873b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b36232b66130b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263)) = box12112_3_gram426_run0 := by decide +kernel

private def box12112_3_gram426_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram426_run0.bind (run row12112Orientation.signs 18 0xb38732b682b3b8738673b263b38732b6b873b362b387b873b263b362b38732b6b873b263))).map Grid.toRows)
private def box12112_3_gram426_run32 : Option (Grid 12) := box12112_3_gram426_run32Rows.map Grid.ofRows
private theorem box12112_3_gram426_run32_eq : (box12112_3_gram426_run0.bind (run row12112Orientation.signs 18 0xb38732b682b3b8738673b263b38732b6b873b362b387b873b263b362b38732b6b873b263)) = box12112_3_gram426_run32 := by decide +kernel

private theorem box12112_3_gram426_run : box12112_3_gram425_left.bind (run row12112Orientation.signs 50 0xb38732b682b3b8738673b263b38732b6b873b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b36232b66130b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263) = box12112_3_gram426_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0xb38732b682b3b8738673b263b38732b6b873b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b36232b66130b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263 box12112_3_gram426_run0_eq (box12112_3_gram426_run32_eq)

private def box12112_3_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram426_run32 0 0 2 8 (-75165508808557) false).map Grid.toRows)
private def box12112_3_gram426_left : Option (Grid 12) := box12112_3_gram426_leftRows.map Grid.ofRows
private theorem box12112_3_gram426_left_eq : splitChild? row12112Orientation.signs box12112_3_gram426_run32 0 0 2 8 (-75165508808557) false = box12112_3_gram426_left := by decide +kernel

private def box12112_3_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram426_run32 0 0 2 8 (-75165508808557) true).map Grid.toRows)
private def box12112_3_gram426_right : Option (Grid 12) := box12112_3_gram426_rightRows.map Grid.ofRows
private theorem box12112_3_gram426_right_eq : splitChild? row12112Orientation.signs box12112_3_gram426_run32 0 0 2 8 (-75165508808557) true = box12112_3_gram426_right := by decide +kernel

private def box12112_3_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram426_left.bind (run row12112Orientation.signs 20 0x72837231728072307285718370837563708181328130816280628652653261326032213032b66582))).map Grid.toRows)
private def box12112_3_gram427_run0 : Option (Grid 12) := box12112_3_gram427_run0Rows.map Grid.ofRows
private theorem box12112_3_gram427_run0_eq : (box12112_3_gram426_left.bind (run row12112Orientation.signs 20 0x72837231728072307285718370837563708181328130816280628652653261326032213032b66582)) = box12112_3_gram427_run0 := by decide +kernel

private theorem box12112_3_gram427_run : box12112_3_gram426_left.bind (run row12112Orientation.signs 20 0x72837231728072307285718370837563708181328130816280628652653261326032213032b66582) = box12112_3_gram427_run0 :=
  box12112_3_gram427_run0_eq

def box12112_3_gram427 : Tree 12 := .close 20 0x72837231728072307285718370837563708181328130816280628652653261326032213032b66582
private theorem box12112_3_gram427_checked : box12112_3_gram427.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram426_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram427_run (by decide +kernel)

private def box12112_3_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram426_right.bind (run row12112Orientation.signs 4 0x8162813261322130))).map Grid.toRows)
private def box12112_3_gram428_run0 : Option (Grid 12) := box12112_3_gram428_run0Rows.map Grid.ofRows
private theorem box12112_3_gram428_run0_eq : (box12112_3_gram426_right.bind (run row12112Orientation.signs 4 0x8162813261322130)) = box12112_3_gram428_run0 := by decide +kernel

private theorem box12112_3_gram428_run : box12112_3_gram426_right.bind (run row12112Orientation.signs 4 0x8162813261322130) = box12112_3_gram428_run0 :=
  box12112_3_gram428_run0_eq

def box12112_3_gram428 : Tree 12 := .close 4 0x8162813261322130
private theorem box12112_3_gram428_checked : box12112_3_gram428.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram426_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram428_run (by decide +kernel)

def box12112_3_gram426 : Tree 12 := .split 50 0xb38732b682b3b8738673b263b38732b6b873b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b36232b66130b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263 2 8 (-75165508808557) box12112_3_gram427 box12112_3_gram428
private theorem box12112_3_gram426_checked : box12112_3_gram426.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram425_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram426_run box12112_3_gram426_left_eq box12112_3_gram426_right_eq box12112_3_gram427_checked box12112_3_gram428_checked

private def box12112_3_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram425_right.bind (run row12112Orientation.signs 8 0x2183816261326130213032b660838673))).map Grid.toRows)
private def box12112_3_gram429_run0 : Option (Grid 12) := box12112_3_gram429_run0Rows.map Grid.ofRows
private theorem box12112_3_gram429_run0_eq : (box12112_3_gram425_right.bind (run row12112Orientation.signs 8 0x2183816261326130213032b660838673)) = box12112_3_gram429_run0 := by decide +kernel

private theorem box12112_3_gram429_run : box12112_3_gram425_right.bind (run row12112Orientation.signs 8 0x2183816261326130213032b660838673) = box12112_3_gram429_run0 :=
  box12112_3_gram429_run0_eq

def box12112_3_gram429 : Tree 12 := .close 8 0x2183816261326130213032b660838673
private theorem box12112_3_gram429_checked : box12112_3_gram429.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram425_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram429_run (by decide +kernel)

def box12112_3_gram425 : Tree 12 := .split 3 0xb387b873b362 3 6 (156059126821663) box12112_3_gram426 box12112_3_gram429
private theorem box12112_3_gram425_checked : box12112_3_gram425.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram424_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram425_run box12112_3_gram425_left_eq box12112_3_gram425_right_eq box12112_3_gram426_checked box12112_3_gram429_checked

private def box12112_3_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram424_right.bind (run row12112Orientation.signs 32 0xb286b8735182b3624391a25182317231b387a1947183b873b173b2635182b362936291628162b06280626532613251329271823172318621632061203210b3875186b2767183b8736182608291725198b387b873867395826582b36281627621728021303210b387b276708380626132703260329271823172317621728371838162823121303210b8738673b3629162816261328231762121303210b387b29672837183b8738673b3628162613292718231762121303210b3877283b873867391628162763261329271823121303210b3877283b8738673b362816276326132213061203210728386732130321072302130))).map Grid.toRows)
private def box12112_3_gram430_run0 : Option (Grid 12) := box12112_3_gram430_run0Rows.map Grid.ofRows
private theorem box12112_3_gram430_run0_eq : (box12112_3_gram424_right.bind (run row12112Orientation.signs 32 0xb286b8735182b3624391a25182317231b387a1947183b873b173b2635182b362936291628162b06280626532613251329271823172318621632061203210b3875186b2767183b8736182608291725198b387b873867395826582b36281627621728021303210b387b276708380626132703260329271823172317621728371838162823121303210b8738673b3629162816261328231762121303210b387b29672837183b8738673b3628162613292718231762121303210b3877283b873867391628162763261329271823121303210b3877283b8738673b362816276326132213061203210728386732130321072302130)) = box12112_3_gram430_run0 := by decide +kernel

private def box12112_3_gram430_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram430_run0.bind (run row12112Orientation.signs 32 0xb286b8735182b3624391a25182317231b387a1947183b873b173b2635182b362936291628162b06280626532613251329271823172318621632061203210b3875186b2767183b8736182608291725198b387b873867395826582b36281627621728021303210b387b276708380626132703260329271823172317621728371838162823121303210b8738673b3629162816261328231762121303210b387b29672837183b8738673b3628162613292718231))).map Grid.toRows)
private def box12112_3_gram430_run32 : Option (Grid 12) := box12112_3_gram430_run32Rows.map Grid.ofRows
private theorem box12112_3_gram430_run32_eq : (box12112_3_gram430_run0.bind (run row12112Orientation.signs 32 0xb286b8735182b3624391a25182317231b387a1947183b873b173b2635182b362936291628162b06280626532613251329271823172318621632061203210b3875186b2767183b8736182608291725198b387b873867395826582b36281627621728021303210b387b276708380626132703260329271823172317621728371838162823121303210b8738673b3629162816261328231762121303210b387b29672837183b8738673b3628162613292718231)) = box12112_3_gram430_run32 := by decide +kernel

private def box12112_3_gram430_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram430_run32.bind (run row12112Orientation.signs 32 0xb286b8735182b3624391a25182317231b387a1947183b873b173b2635182b362936291628162b06280626532613251329271823172318621632061203210b3875186b2767183b8736182608291725198b387b873867395826582b36281627621728021303210b387b2767083806261327032))).map Grid.toRows)
private def box12112_3_gram430_run64 : Option (Grid 12) := box12112_3_gram430_run64Rows.map Grid.ofRows
private theorem box12112_3_gram430_run64_eq : (box12112_3_gram430_run32.bind (run row12112Orientation.signs 32 0xb286b8735182b3624391a25182317231b387a1947183b873b173b2635182b362936291628162b06280626532613251329271823172318621632061203210b3875186b2767183b8736182608291725198b387b873867395826582b36281627621728021303210b387b2767083806261327032)) = box12112_3_gram430_run64 := by decide +kernel

private def box12112_3_gram430_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram430_run64.bind (run row12112Orientation.signs 25 0xb286b8735182b3624391a25182317231b387a1947183b873b173b2635182b362936291628162b06280626532613251329271))).map Grid.toRows)
private def box12112_3_gram430_run96 : Option (Grid 12) := box12112_3_gram430_run96Rows.map Grid.ofRows
private theorem box12112_3_gram430_run96_eq : (box12112_3_gram430_run64.bind (run row12112Orientation.signs 25 0xb286b8735182b3624391a25182317231b387a1947183b873b173b2635182b362936291628162b06280626532613251329271)) = box12112_3_gram430_run96 := by decide +kernel

private theorem box12112_3_gram430_run : box12112_3_gram424_right.bind (run row12112Orientation.signs 121 0xb286b8735182b3624391a25182317231b387a1947183b873b173b2635182b362936291628162b06280626532613251329271823172318621632061203210b3875186b2767183b8736182608291725198b387b873867395826582b36281627621728021303210b387b276708380626132703260329271823172317621728371838162823121303210b8738673b3629162816261328231762121303210b387b29672837183b8738673b3628162613292718231762121303210b3877283b873867391628162763261329271823121303210b3877283b8738673b362816276326132213061203210728386732130321072302130) = box12112_3_gram430_run96 :=
  run_from_eq row12112Orientation.signs 32 89 0xb286b8735182b3624391a25182317231b387a1947183b873b173b2635182b362936291628162b06280626532613251329271823172318621632061203210b3875186b2767183b8736182608291725198b387b873867395826582b36281627621728021303210b387b276708380626132703260329271823172317621728371838162823121303210b8738673b3629162816261328231762121303210b387b29672837183b8738673b3628162613292718231762121303210b3877283b873867391628162763261329271823121303210b3877283b8738673b362816276326132213061203210728386732130321072302130 box12112_3_gram430_run0_eq (run_from_eq row12112Orientation.signs 32 57 0xb286b8735182b3624391a25182317231b387a1947183b873b173b2635182b362936291628162b06280626532613251329271823172318621632061203210b3875186b2767183b8736182608291725198b387b873867395826582b36281627621728021303210b387b276708380626132703260329271823172317621728371838162823121303210b8738673b3629162816261328231762121303210b387b29672837183b8738673b3628162613292718231 box12112_3_gram430_run32_eq (run_from_eq row12112Orientation.signs 32 25 0xb286b8735182b3624391a25182317231b387a1947183b873b173b2635182b362936291628162b06280626532613251329271823172318621632061203210b3875186b2767183b8736182608291725198b387b873867395826582b36281627621728021303210b387b2767083806261327032 box12112_3_gram430_run64_eq (box12112_3_gram430_run96_eq)))

private def box12112_3_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram430_run96 0 0 3 6 (132032702003661) false).map Grid.toRows)
private def box12112_3_gram430_left : Option (Grid 12) := box12112_3_gram430_leftRows.map Grid.ofRows
private theorem box12112_3_gram430_left_eq : splitChild? row12112Orientation.signs box12112_3_gram430_run96 0 0 3 6 (132032702003661) false = box12112_3_gram430_left := by decide +kernel

private def box12112_3_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram430_run96 0 0 3 6 (132032702003661) true).map Grid.toRows)
private def box12112_3_gram430_right : Option (Grid 12) := box12112_3_gram430_rightRows.map Grid.ofRows
private theorem box12112_3_gram430_right_eq : splitChild? row12112Orientation.signs box12112_3_gram430_run96 0 0 3 6 (132032702003661) true = box12112_3_gram430_right := by decide +kernel

private def box12112_3_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram430_left.bind (run row12112Orientation.signs 32 0xb1a2b172a152b142a2b142b1a251b421b48051ba4296b1a472b3b873b563b263b372b172b362a1328491b48064804210a3b7b387b873b263b063b372b362916261328491a251a3414031a721))).map Grid.toRows)
private def box12112_3_gram431_run0 : Option (Grid 12) := box12112_3_gram431_run0Rows.map Grid.ofRows
private theorem box12112_3_gram431_run0_eq : (box12112_3_gram430_left.bind (run row12112Orientation.signs 32 0xb1a2b172a152b142a2b142b1a251b421b48051ba4296b1a472b3b873b563b263b372b172b362a1328491b48064804210a3b7b387b873b263b063b372b362916261328491a251a3414031a721)) = box12112_3_gram431_run0 := by decide +kernel

private def box12112_3_gram431_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram431_run0.bind (run row12112Orientation.signs 6 0xb1a2b172a152b142a2b142b1))).map Grid.toRows)
private def box12112_3_gram431_run32 : Option (Grid 12) := box12112_3_gram431_run32Rows.map Grid.ofRows
private theorem box12112_3_gram431_run32_eq : (box12112_3_gram431_run0.bind (run row12112Orientation.signs 6 0xb1a2b172a152b142a2b142b1)) = box12112_3_gram431_run32 := by decide +kernel

private theorem box12112_3_gram431_run : box12112_3_gram430_left.bind (run row12112Orientation.signs 38 0xb1a2b172a152b142a2b142b1a251b421b48051ba4296b1a472b3b873b563b263b372b172b362a1328491b48064804210a3b7b387b873b263b063b372b362916261328491a251a3414031a721) = box12112_3_gram431_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb1a2b172a152b142a2b142b1a251b421b48051ba4296b1a472b3b873b563b263b372b172b362a1328491b48064804210a3b7b387b873b263b063b372b362916261328491a251a3414031a721 box12112_3_gram431_run0_eq (box12112_3_gram431_run32_eq)

def box12112_3_gram431 : Tree 12 := .close 38 0xb1a2b172a152b142a2b142b1a251b421b48051ba4296b1a472b3b873b563b263b372b172b362a1328491b48064804210a3b7b387b873b263b063b372b362916261328491a251a3414031a721
private theorem box12112_3_gram431_checked : box12112_3_gram431.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram430_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram431_run (by decide +kernel)

private def box12112_3_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram430_right.bind (run row12112Orientation.signs 4 0x32b6b273b372b362))).map Grid.toRows)
private def box12112_3_gram432_run0 : Option (Grid 12) := box12112_3_gram432_run0Rows.map Grid.ofRows
private theorem box12112_3_gram432_run0_eq : (box12112_3_gram430_right.bind (run row12112Orientation.signs 4 0x32b6b273b372b362)) = box12112_3_gram432_run0 := by decide +kernel

private theorem box12112_3_gram432_run : box12112_3_gram430_right.bind (run row12112Orientation.signs 4 0x32b6b273b372b362) = box12112_3_gram432_run0 :=
  box12112_3_gram432_run0_eq

def box12112_3_gram432 : Tree 12 := .close 4 0x32b6b273b372b362
private theorem box12112_3_gram432_checked : box12112_3_gram432.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram430_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram432_run (by decide +kernel)

def box12112_3_gram430 : Tree 12 := .split 121 0xb286b8735182b3624391a25182317231b387a1947183b873b173b2635182b362936291628162b06280626532613251329271823172318621632061203210b3875186b2767183b8736182608291725198b387b873867395826582b36281627621728021303210b387b276708380626132703260329271823172317621728371838162823121303210b8738673b3629162816261328231762121303210b387b29672837183b8738673b3628162613292718231762121303210b3877283b873867391628162763261329271823121303210b3877283b8738673b362816276326132213061203210728386732130321072302130 3 6 (132032702003661) box12112_3_gram431 box12112_3_gram432
private theorem box12112_3_gram430_checked : box12112_3_gram430.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram424_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram430_run box12112_3_gram430_left_eq box12112_3_gram430_right_eq box12112_3_gram431_checked box12112_3_gram432_checked

def box12112_3_gram424 : Tree 12 := .split 0 0x0 2 3 (82013866506657) box12112_3_gram425 box12112_3_gram430
private theorem box12112_3_gram424_checked : box12112_3_gram424.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram408_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram424_run box12112_3_gram424_left_eq box12112_3_gram424_right_eq box12112_3_gram425_checked box12112_3_gram430_checked

def box12112_3_gram408 : Tree 12 := .split 0 0x0 2 8 (-109871822293414) box12112_3_gram409 box12112_3_gram424
theorem box12112_3_gram408_checked : box12112_3_gram408.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram258_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram408_run box12112_3_gram408_left_eq box12112_3_gram408_right_eq box12112_3_gram409_checked box12112_3_gram424_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
