module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.Bounds

/-! # Gram checks for row 12112 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_0_gram368_run : box12112_0_gram236_right.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram236_right :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram236_right

private def box12112_0_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram236_right 0 0 2 8 (-108791239582945) false).map Grid.toRows)
private def box12112_0_gram368_left : Option (Grid 12) := box12112_0_gram368_leftRows.map Grid.ofRows
private theorem box12112_0_gram368_left_eq : splitChild? row12112Orientation.signs box12112_0_gram236_right 0 0 2 8 (-108791239582945) false = box12112_0_gram368_left := by decide +kernel

private def box12112_0_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram236_right 0 0 2 8 (-108791239582945) true).map Grid.toRows)
private def box12112_0_gram368_right : Option (Grid 12) := box12112_0_gram368_rightRows.map Grid.ofRows
private theorem box12112_0_gram368_right_eq : splitChild? row12112Orientation.signs box12112_0_gram236_right 0 0 2 8 (-108791239582945) true = box12112_0_gram368_right := by decide +kernel

private def box12112_0_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram368_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
private def box12112_0_gram369_run0 : Option (Grid 12) := box12112_0_gram369_run0Rows.map Grid.ofRows
private theorem box12112_0_gram369_run0_eq : (box12112_0_gram368_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_0_gram369_run0 := by decide +kernel

private theorem box12112_0_gram369_run : box12112_0_gram368_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_0_gram369_run0 :=
  box12112_0_gram369_run0_eq

private def box12112_0_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram369_run0 0 0 2 3 (77247755488717) false).map Grid.toRows)
private def box12112_0_gram369_left : Option (Grid 12) := box12112_0_gram369_leftRows.map Grid.ofRows
private theorem box12112_0_gram369_left_eq : splitChild? row12112Orientation.signs box12112_0_gram369_run0 0 0 2 3 (77247755488717) false = box12112_0_gram369_left := by decide +kernel

private def box12112_0_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram369_run0 0 0 2 3 (77247755488717) true).map Grid.toRows)
private def box12112_0_gram369_right : Option (Grid 12) := box12112_0_gram369_rightRows.map Grid.ofRows
private theorem box12112_0_gram369_right_eq : splitChild? row12112Orientation.signs box12112_0_gram369_run0 0 0 2 3 (77247755488717) true = box12112_0_gram369_right := by decide +kernel

private theorem box12112_0_gram370_run : box12112_0_gram369_left.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram369_left :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram369_left

private def box12112_0_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram369_left 0 0 3 6 (155345683772789) false).map Grid.toRows)
private def box12112_0_gram370_left : Option (Grid 12) := box12112_0_gram370_leftRows.map Grid.ofRows
private theorem box12112_0_gram370_left_eq : splitChild? row12112Orientation.signs box12112_0_gram369_left 0 0 3 6 (155345683772789) false = box12112_0_gram370_left := by decide +kernel

private def box12112_0_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram369_left 0 0 3 6 (155345683772789) true).map Grid.toRows)
private def box12112_0_gram370_right : Option (Grid 12) := box12112_0_gram370_rightRows.map Grid.ofRows
private theorem box12112_0_gram370_right_eq : splitChild? row12112Orientation.signs box12112_0_gram369_left 0 0 3 6 (155345683772789) true = box12112_0_gram370_right := by decide +kernel

private def box12112_0_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram370_left.bind (run row12112Orientation.signs 30 0x65828231213032b6b387b873b362b387b8738673b263b362b38732b6b873b263b362b38732b6b873b173b263b362b387b873b263b387b873b362b263))).map Grid.toRows)
private def box12112_0_gram371_run0 : Option (Grid 12) := box12112_0_gram371_run0Rows.map Grid.ofRows
private theorem box12112_0_gram371_run0_eq : (box12112_0_gram370_left.bind (run row12112Orientation.signs 30 0x65828231213032b6b387b873b362b387b8738673b263b362b38732b6b873b263b362b38732b6b873b173b263b362b387b873b263b387b873b362b263)) = box12112_0_gram371_run0 := by decide +kernel

private theorem box12112_0_gram371_run : box12112_0_gram370_left.bind (run row12112Orientation.signs 30 0x65828231213032b6b387b873b362b387b8738673b263b362b38732b6b873b263b362b38732b6b873b173b263b362b387b873b263b387b873b362b263) = box12112_0_gram371_run0 :=
  box12112_0_gram371_run0_eq

private def box12112_0_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram371_run0 0 0 2 8 (-149801074236839) false).map Grid.toRows)
private def box12112_0_gram371_left : Option (Grid 12) := box12112_0_gram371_leftRows.map Grid.ofRows
private theorem box12112_0_gram371_left_eq : splitChild? row12112Orientation.signs box12112_0_gram371_run0 0 0 2 8 (-149801074236839) false = box12112_0_gram371_left := by decide +kernel

private def box12112_0_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram371_run0 0 0 2 8 (-149801074236839) true).map Grid.toRows)
private def box12112_0_gram371_right : Option (Grid 12) := box12112_0_gram371_rightRows.map Grid.ofRows
private theorem box12112_0_gram371_right_eq : splitChild? row12112Orientation.signs box12112_0_gram371_run0 0 0 2 8 (-149801074236839) true = box12112_0_gram371_right := by decide +kernel

private def box12112_0_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram371_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6a8b5b873b263b362b532b38732b6b873b263b38732b6b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b387b873b362b263b362))).map Grid.toRows)
private def box12112_0_gram372_run0 : Option (Grid 12) := box12112_0_gram372_run0Rows.map Grid.ofRows
private theorem box12112_0_gram372_run0_eq : (box12112_0_gram371_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6a8b5b873b263b362b532b38732b6b873b263b38732b6b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b387b873b362b263b362)) = box12112_0_gram372_run0 := by decide +kernel

private def box12112_0_gram372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram372_run0.bind (run row12112Orientation.signs 7 0xb38732b6b873b263b362b38732b6))).map Grid.toRows)
private def box12112_0_gram372_run32 : Option (Grid 12) := box12112_0_gram372_run32Rows.map Grid.ofRows
private theorem box12112_0_gram372_run32_eq : (box12112_0_gram372_run0.bind (run row12112Orientation.signs 7 0xb38732b6b873b263b362b38732b6)) = box12112_0_gram372_run32 := by decide +kernel

private theorem box12112_0_gram372_run : box12112_0_gram371_left.bind (run row12112Orientation.signs 39 0xb38732b6b873b263b362b38732b6a8b5b873b263b362b532b38732b6b873b263b38732b6b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b387b873b362b263b362) = box12112_0_gram372_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb38732b6b873b263b362b38732b6a8b5b873b263b362b532b38732b6b873b263b38732b6b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b387b873b362b263b362 box12112_0_gram372_run0_eq (box12112_0_gram372_run32_eq)

private def box12112_0_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram372_run32 0 0 3 6 (131032225113194) false).map Grid.toRows)
private def box12112_0_gram372_left : Option (Grid 12) := box12112_0_gram372_leftRows.map Grid.ofRows
private theorem box12112_0_gram372_left_eq : splitChild? row12112Orientation.signs box12112_0_gram372_run32 0 0 3 6 (131032225113194) false = box12112_0_gram372_left := by decide +kernel

private def box12112_0_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram372_run32 0 0 3 6 (131032225113194) true).map Grid.toRows)
private def box12112_0_gram372_right : Option (Grid 12) := box12112_0_gram372_rightRows.map Grid.ofRows
private theorem box12112_0_gram372_right_eq : splitChild? row12112Orientation.signs box12112_0_gram372_run32 0 0 3 6 (131032225113194) true = box12112_0_gram372_right := by decide +kernel

private def box12112_0_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram372_left.bind (run row12112Orientation.signs 32 0x8032325151bab1a5a194b583b873b5639172b3626532b132a1325132a3212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19472b3b583b873b5637563b2639172b3626532a1328231a7212130a3b853b8a3b7b38732b6a8b5a285728576b372b3b583b873b5637563b263b36281526532813251328231a72121305120b38732b6a8b5a285728576b372b37283b873b5637563b2635063b36265328132603282312130))).map Grid.toRows)
private def box12112_0_gram373_run0 : Option (Grid 12) := box12112_0_gram373_run0Rows.map Grid.ofRows
private theorem box12112_0_gram373_run0_eq : (box12112_0_gram372_left.bind (run row12112Orientation.signs 32 0x8032325151bab1a5a194b583b873b5639172b3626532b132a1325132a3212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19472b3b583b873b5637563b2639172b3626532a1328231a7212130a3b853b8a3b7b38732b6a8b5a285728576b372b3b583b873b5637563b263b36281526532813251328231a72121305120b38732b6a8b5a285728576b372b37283b873b5637563b2635063b36265328132603282312130)) = box12112_0_gram373_run0 := by decide +kernel

private def box12112_0_gram373_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram373_run0.bind (run row12112Orientation.signs 32 0x8032325151bab1a5a194b583b873b5639172b3626532b132a1325132a3212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19472b3b583b873b5637563b2639172b3626532a1328231a7212130a3b853b8a3b7b38732b6a8b5a285728576b372b3b583))).map Grid.toRows)
private def box12112_0_gram373_run32 : Option (Grid 12) := box12112_0_gram373_run32Rows.map Grid.ofRows
private theorem box12112_0_gram373_run32_eq : (box12112_0_gram373_run0.bind (run row12112Orientation.signs 32 0x8032325151bab1a5a194b583b873b5639172b3626532b132a1325132a3212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19472b3b583b873b5637563b2639172b3626532a1328231a7212130a3b853b8a3b7b38732b6a8b5a285728576b372b3b583)) = box12112_0_gram373_run32 := by decide +kernel

private def box12112_0_gram373_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram373_run32.bind (run row12112Orientation.signs 18 0x8032325151bab1a5a194b583b873b5639172b3626532b132a1325132a3212130a3b853b8))).map Grid.toRows)
private def box12112_0_gram373_run64 : Option (Grid 12) := box12112_0_gram373_run64Rows.map Grid.ofRows
private theorem box12112_0_gram373_run64_eq : (box12112_0_gram373_run32.bind (run row12112Orientation.signs 18 0x8032325151bab1a5a194b583b873b5639172b3626532b132a1325132a3212130a3b853b8)) = box12112_0_gram373_run64 := by decide +kernel

private theorem box12112_0_gram373_run : box12112_0_gram372_left.bind (run row12112Orientation.signs 82 0x8032325151bab1a5a194b583b873b5639172b3626532b132a1325132a3212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19472b3b583b873b5637563b2639172b3626532a1328231a7212130a3b853b8a3b7b38732b6a8b5a285728576b372b3b583b873b5637563b263b36281526532813251328231a72121305120b38732b6a8b5a285728576b372b37283b873b5637563b2635063b36265328132603282312130) = box12112_0_gram373_run64 :=
  run_from_eq row12112Orientation.signs 32 50 0x8032325151bab1a5a194b583b873b5639172b3626532b132a1325132a3212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19472b3b583b873b5637563b2639172b3626532a1328231a7212130a3b853b8a3b7b38732b6a8b5a285728576b372b3b583b873b5637563b263b36281526532813251328231a72121305120b38732b6a8b5a285728576b372b37283b873b5637563b2635063b36265328132603282312130 box12112_0_gram373_run0_eq (run_from_eq row12112Orientation.signs 32 18 0x8032325151bab1a5a194b583b873b5639172b3626532b132a1325132a3212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19472b3b583b873b5637563b2639172b3626532a1328231a7212130a3b853b8a3b7b38732b6a8b5a285728576b372b3b583 box12112_0_gram373_run32_eq (box12112_0_gram373_run64_eq))

def box12112_0_gram373 : Tree 12 := .close 82 0x8032325151bab1a5a194b583b873b5639172b3626532b132a1325132a3212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19472b3b583b873b5637563b2639172b3626532a1328231a7212130a3b853b8a3b7b38732b6a8b5a285728576b372b3b583b873b5637563b263b36281526532813251328231a72121305120b38732b6a8b5a285728576b372b37283b873b5637563b2635063b36265328132603282312130
private theorem box12112_0_gram373_checked : box12112_0_gram373.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram372_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram373_run (by decide +kernel)

private def box12112_0_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram372_right.bind (run row12112Orientation.signs 2 0x803232b6))).map Grid.toRows)
private def box12112_0_gram374_run0 : Option (Grid 12) := box12112_0_gram374_run0Rows.map Grid.ofRows
private theorem box12112_0_gram374_run0_eq : (box12112_0_gram372_right.bind (run row12112Orientation.signs 2 0x803232b6)) = box12112_0_gram374_run0 := by decide +kernel

private theorem box12112_0_gram374_run : box12112_0_gram372_right.bind (run row12112Orientation.signs 2 0x803232b6) = box12112_0_gram374_run0 :=
  box12112_0_gram374_run0_eq

def box12112_0_gram374 : Tree 12 := .close 2 0x803232b6
private theorem box12112_0_gram374_checked : box12112_0_gram374.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram372_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram374_run (by decide +kernel)

def box12112_0_gram372 : Tree 12 := .split 39 0xb38732b6b873b263b362b38732b6a8b5b873b263b362b532b38732b6b873b263b38732b6b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b387b873b362b263b362 3 6 (131032225113194) box12112_0_gram373 box12112_0_gram374
private theorem box12112_0_gram372_checked : box12112_0_gram372.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram371_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram372_run box12112_0_gram372_left_eq box12112_0_gram372_right_eq box12112_0_gram373_checked box12112_0_gram374_checked

private def box12112_0_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram371_right.bind (run row12112Orientation.signs 32 0x32b67285b26375b8b38732b6b873b362b532b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b36232b6b387b873b263b362b387b873b263))).map Grid.toRows)
private def box12112_0_gram375_run0 : Option (Grid 12) := box12112_0_gram375_run0Rows.map Grid.ofRows
private theorem box12112_0_gram375_run0_eq : (box12112_0_gram371_right.bind (run row12112Orientation.signs 32 0x32b67285b26375b8b38732b6b873b362b532b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b36232b6b387b873b263b362b387b873b263)) = box12112_0_gram375_run0 := by decide +kernel

private def box12112_0_gram375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram375_run0.bind (run row12112Orientation.signs 14 0x32b67285b26375b8b38732b6b873b362b532b38732b6b873b263b362))).map Grid.toRows)
private def box12112_0_gram375_run32 : Option (Grid 12) := box12112_0_gram375_run32Rows.map Grid.ofRows
private theorem box12112_0_gram375_run32_eq : (box12112_0_gram375_run0.bind (run row12112Orientation.signs 14 0x32b67285b26375b8b38732b6b873b362b532b38732b6b873b263b362)) = box12112_0_gram375_run32 := by decide +kernel

private theorem box12112_0_gram375_run : box12112_0_gram371_right.bind (run row12112Orientation.signs 46 0x32b67285b26375b8b38732b6b873b362b532b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b36232b6b387b873b263b362b387b873b263) = box12112_0_gram375_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x32b67285b26375b8b38732b6b873b362b532b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b36232b6b387b873b263b362b387b873b263 box12112_0_gram375_run0_eq (box12112_0_gram375_run32_eq)

private def box12112_0_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram375_run32 0 0 3 6 (131032225113194) false).map Grid.toRows)
private def box12112_0_gram375_left : Option (Grid 12) := box12112_0_gram375_leftRows.map Grid.ofRows
private theorem box12112_0_gram375_left_eq : splitChild? row12112Orientation.signs box12112_0_gram375_run32 0 0 3 6 (131032225113194) false = box12112_0_gram375_left := by decide +kernel

private def box12112_0_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram375_run32 0 0 3 6 (131032225113194) true).map Grid.toRows)
private def box12112_0_gram375_right : Option (Grid 12) := box12112_0_gram375_rightRows.map Grid.ofRows
private theorem box12112_0_gram375_right_eq : splitChild? row12112Orientation.signs box12112_0_gram375_run32 0 0 3 6 (131032225113194) true = box12112_0_gram375_right := by decide +kernel

private def box12112_0_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram375_left.bind (run row12112Orientation.signs 32 0xb1a5a194b583b873b563b372b1729172b362a1526532713251322130a2b832b6a8b5728572b3b5637563b263b372b3625120728576b37563b2637263506365326032))).map Grid.toRows)
private def box12112_0_gram376_run0 : Option (Grid 12) := box12112_0_gram376_run0Rows.map Grid.ofRows
private theorem box12112_0_gram376_run0_eq : (box12112_0_gram375_left.bind (run row12112Orientation.signs 32 0xb1a5a194b583b873b563b372b1729172b362a1526532713251322130a2b832b6a8b5728572b3b5637563b263b372b3625120728576b37563b2637263506365326032)) = box12112_0_gram376_run0 := by decide +kernel

private def box12112_0_gram376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram376_run0.bind (run row12112Orientation.signs 1 0xb1a5))).map Grid.toRows)
private def box12112_0_gram376_run32 : Option (Grid 12) := box12112_0_gram376_run32Rows.map Grid.ofRows
private theorem box12112_0_gram376_run32_eq : (box12112_0_gram376_run0.bind (run row12112Orientation.signs 1 0xb1a5)) = box12112_0_gram376_run32 := by decide +kernel

private theorem box12112_0_gram376_run : box12112_0_gram375_left.bind (run row12112Orientation.signs 33 0xb1a5a194b583b873b563b372b1729172b362a1526532713251322130a2b832b6a8b5728572b3b5637563b263b372b3625120728576b37563b2637263506365326032) = box12112_0_gram376_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb1a5a194b583b873b563b372b1729172b362a1526532713251322130a2b832b6a8b5728572b3b5637563b263b372b3625120728576b37563b2637263506365326032 box12112_0_gram376_run0_eq (box12112_0_gram376_run32_eq)

def box12112_0_gram376 : Tree 12 := .close 33 0xb1a5a194b583b873b563b372b1729172b362a1526532713251322130a2b832b6a8b5728572b3b5637563b263b372b3625120728576b37563b2637263506365326032
private theorem box12112_0_gram376_checked : box12112_0_gram376.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram375_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram376_run (by decide +kernel)

private def box12112_0_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram375_right.bind (run row12112Orientation.signs 3 0x32b6b273b362))).map Grid.toRows)
private def box12112_0_gram377_run0 : Option (Grid 12) := box12112_0_gram377_run0Rows.map Grid.ofRows
private theorem box12112_0_gram377_run0_eq : (box12112_0_gram375_right.bind (run row12112Orientation.signs 3 0x32b6b273b362)) = box12112_0_gram377_run0 := by decide +kernel

private theorem box12112_0_gram377_run : box12112_0_gram375_right.bind (run row12112Orientation.signs 3 0x32b6b273b362) = box12112_0_gram377_run0 :=
  box12112_0_gram377_run0_eq

def box12112_0_gram377 : Tree 12 := .close 3 0x32b6b273b362
private theorem box12112_0_gram377_checked : box12112_0_gram377.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram375_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram377_run (by decide +kernel)

def box12112_0_gram375 : Tree 12 := .split 46 0x32b67285b26375b8b38732b6b873b362b532b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b36232b6b387b873b263b362b387b873b263 3 6 (131032225113194) box12112_0_gram376 box12112_0_gram377
private theorem box12112_0_gram375_checked : box12112_0_gram375.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram371_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram375_run box12112_0_gram375_left_eq box12112_0_gram375_right_eq box12112_0_gram376_checked box12112_0_gram377_checked

def box12112_0_gram371 : Tree 12 := .split 30 0x65828231213032b6b387b873b362b387b8738673b263b362b38732b6b873b263b362b38732b6b873b173b263b362b387b873b263b387b873b362b263 2 8 (-149801074236839) box12112_0_gram372 box12112_0_gram375
private theorem box12112_0_gram371_checked : box12112_0_gram371.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram370_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram371_run box12112_0_gram371_left_eq box12112_0_gram371_right_eq box12112_0_gram372_checked box12112_0_gram375_checked

private def box12112_0_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram370_right.bind (run row12112Orientation.signs 8 0x32b6b263b38732b6b386b8738673b362))).map Grid.toRows)
private def box12112_0_gram378_run0 : Option (Grid 12) := box12112_0_gram378_run0Rows.map Grid.ofRows
private theorem box12112_0_gram378_run0_eq : (box12112_0_gram370_right.bind (run row12112Orientation.signs 8 0x32b6b263b38732b6b386b8738673b362)) = box12112_0_gram378_run0 := by decide +kernel

private theorem box12112_0_gram378_run : box12112_0_gram370_right.bind (run row12112Orientation.signs 8 0x32b6b263b38732b6b386b8738673b362) = box12112_0_gram378_run0 :=
  box12112_0_gram378_run0_eq

def box12112_0_gram378 : Tree 12 := .close 8 0x32b6b263b38732b6b386b8738673b362
private theorem box12112_0_gram378_checked : box12112_0_gram378.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram370_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram378_run (by decide +kernel)

def box12112_0_gram370 : Tree 12 := .split 0 0x0 3 6 (155345683772789) box12112_0_gram371 box12112_0_gram378
private theorem box12112_0_gram370_checked : box12112_0_gram370.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram369_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram370_run box12112_0_gram370_left_eq box12112_0_gram370_right_eq box12112_0_gram371_checked box12112_0_gram378_checked

private def box12112_0_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram369_right.bind (run row12112Orientation.signs 32 0x3210b3877283b873b06281326032823121303210b387b873b36221303210b387b296b8736582b3629271823121303210b29672838673763281329271213061203210728372302130))).map Grid.toRows)
private def box12112_0_gram379_run0 : Option (Grid 12) := box12112_0_gram379_run0Rows.map Grid.ofRows
private theorem box12112_0_gram379_run0_eq : (box12112_0_gram369_right.bind (run row12112Orientation.signs 32 0x3210b3877283b873b06281326032823121303210b387b873b36221303210b387b296b8736582b3629271823121303210b29672838673763281329271213061203210728372302130)) = box12112_0_gram379_run0 := by decide +kernel

private def box12112_0_gram379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram379_run0.bind (run row12112Orientation.signs 4 0x3210b3877283b873))).map Grid.toRows)
private def box12112_0_gram379_run32 : Option (Grid 12) := box12112_0_gram379_run32Rows.map Grid.ofRows
private theorem box12112_0_gram379_run32_eq : (box12112_0_gram379_run0.bind (run row12112Orientation.signs 4 0x3210b3877283b873)) = box12112_0_gram379_run32 := by decide +kernel

private theorem box12112_0_gram379_run : box12112_0_gram369_right.bind (run row12112Orientation.signs 36 0x3210b3877283b873b06281326032823121303210b387b873b36221303210b387b296b8736582b3629271823121303210b29672838673763281329271213061203210728372302130) = box12112_0_gram379_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x3210b3877283b873b06281326032823121303210b387b873b36221303210b387b296b8736582b3629271823121303210b29672838673763281329271213061203210728372302130 box12112_0_gram379_run0_eq (box12112_0_gram379_run32_eq)

private def box12112_0_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram379_run32 0 0 3 6 (155345683772789) false).map Grid.toRows)
private def box12112_0_gram379_left : Option (Grid 12) := box12112_0_gram379_leftRows.map Grid.ofRows
private theorem box12112_0_gram379_left_eq : splitChild? row12112Orientation.signs box12112_0_gram379_run32 0 0 3 6 (155345683772789) false = box12112_0_gram379_left := by decide +kernel

private def box12112_0_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram379_run32 0 0 3 6 (155345683772789) true).map Grid.toRows)
private def box12112_0_gram379_right : Option (Grid 12) := box12112_0_gram379_rightRows.map Grid.ofRows
private theorem box12112_0_gram379_right_eq : splitChild? row12112Orientation.signs box12112_0_gram379_run32 0 0 3 6 (155345683772789) true = box12112_0_gram379_right := by decide +kernel

private def box12112_0_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram379_left.bind (run row12112Orientation.signs 32 0xa3b7b387b873a721b387b873b263b362a132a341a3b7b387b873b263b362a132a3b7b387b873b263b362b387b873b263b362b387b873b263b362a3414031a721b3877285b873b263b3624391a2517521b387b873b263b3629362513292715186a194b173b26386539162516265326132))).map Grid.toRows)
private def box12112_0_gram380_run0 : Option (Grid 12) := box12112_0_gram380_run0Rows.map Grid.ofRows
private theorem box12112_0_gram380_run0_eq : (box12112_0_gram379_left.bind (run row12112Orientation.signs 32 0xa3b7b387b873a721b387b873b263b362a132a341a3b7b387b873b263b362a132a3b7b387b873b263b362b387b873b263b362b387b873b263b362a3414031a721b3877285b873b263b3624391a2517521b387b873b263b3629362513292715186a194b173b26386539162516265326132)) = box12112_0_gram380_run0 := by decide +kernel

private def box12112_0_gram380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram380_run0.bind (run row12112Orientation.signs 24 0xa3b7b387b873a721b387b873b263b362a132a341a3b7b387b873b263b362a132a3b7b387b873b263b362b387b873b263))).map Grid.toRows)
private def box12112_0_gram380_run32 : Option (Grid 12) := box12112_0_gram380_run32Rows.map Grid.ofRows
private theorem box12112_0_gram380_run32_eq : (box12112_0_gram380_run0.bind (run row12112Orientation.signs 24 0xa3b7b387b873a721b387b873b263b362a132a341a3b7b387b873b263b362a132a3b7b387b873b263b362b387b873b263)) = box12112_0_gram380_run32 := by decide +kernel

private theorem box12112_0_gram380_run : box12112_0_gram379_left.bind (run row12112Orientation.signs 56 0xa3b7b387b873a721b387b873b263b362a132a341a3b7b387b873b263b362a132a3b7b387b873b263b362b387b873b263b362b387b873b263b362a3414031a721b3877285b873b263b3624391a2517521b387b873b263b3629362513292715186a194b173b26386539162516265326132) = box12112_0_gram380_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0xa3b7b387b873a721b387b873b263b362a132a341a3b7b387b873b263b362a132a3b7b387b873b263b362b387b873b263b362b387b873b263b362a3414031a721b3877285b873b263b3624391a2517521b387b873b263b3629362513292715186a194b173b26386539162516265326132 box12112_0_gram380_run0_eq (box12112_0_gram380_run32_eq)

private def box12112_0_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram380_run32 0 0 3 6 (131032225113194) false).map Grid.toRows)
private def box12112_0_gram380_left : Option (Grid 12) := box12112_0_gram380_leftRows.map Grid.ofRows
private theorem box12112_0_gram380_left_eq : splitChild? row12112Orientation.signs box12112_0_gram380_run32 0 0 3 6 (131032225113194) false = box12112_0_gram380_left := by decide +kernel

private def box12112_0_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram380_run32 0 0 3 6 (131032225113194) true).map Grid.toRows)
private def box12112_0_gram380_right : Option (Grid 12) := box12112_0_gram380_rightRows.map Grid.ofRows
private theorem box12112_0_gram380_right_eq : splitChild? row12112Orientation.signs box12112_0_gram380_run32 0 0 3 6 (131032225113194) true = box12112_0_gram380_right := by decide +kernel

private def box12112_0_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram380_left.bind (run row12112Orientation.signs 32 0xb14242b1b2a1a2514251b421b480421051ba42a5b1a4a194b873b263b063b372b172b362a152a2b1a9414031b480b1a57285a19472b3b873b563b2637263b063b372b172b362a13284914391a941a34175baa3b7b3877683b873b563b2637263b362936291626532a13261326032a341))).map Grid.toRows)
private def box12112_0_gram381_run0 : Option (Grid 12) := box12112_0_gram381_run0Rows.map Grid.ofRows
private theorem box12112_0_gram381_run0_eq : (box12112_0_gram380_left.bind (run row12112Orientation.signs 32 0xb14242b1b2a1a2514251b421b480421051ba42a5b1a4a194b873b263b063b372b172b362a152a2b1a9414031b480b1a57285a19472b3b873b563b2637263b063b372b172b362a13284914391a941a34175baa3b7b3877683b873b563b2637263b362936291626532a13261326032a341)) = box12112_0_gram381_run0 := by decide +kernel

private def box12112_0_gram381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram381_run0.bind (run row12112Orientation.signs 24 0xb14242b1b2a1a2514251b421b480421051ba42a5b1a4a194b873b263b063b372b172b362a152a2b1a9414031b480b1a5))).map Grid.toRows)
private def box12112_0_gram381_run32 : Option (Grid 12) := box12112_0_gram381_run32Rows.map Grid.ofRows
private theorem box12112_0_gram381_run32_eq : (box12112_0_gram381_run0.bind (run row12112Orientation.signs 24 0xb14242b1b2a1a2514251b421b480421051ba42a5b1a4a194b873b263b063b372b172b362a152a2b1a9414031b480b1a5)) = box12112_0_gram381_run32 := by decide +kernel

private theorem box12112_0_gram381_run : box12112_0_gram380_left.bind (run row12112Orientation.signs 56 0xb14242b1b2a1a2514251b421b480421051ba42a5b1a4a194b873b263b063b372b172b362a152a2b1a9414031b480b1a57285a19472b3b873b563b2637263b063b372b172b362a13284914391a941a34175baa3b7b3877683b873b563b2637263b362936291626532a13261326032a341) = box12112_0_gram381_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0xb14242b1b2a1a2514251b421b480421051ba42a5b1a4a194b873b263b063b372b172b362a152a2b1a9414031b480b1a57285a19472b3b873b563b2637263b063b372b172b362a13284914391a941a34175baa3b7b3877683b873b563b2637263b362936291626532a13261326032a341 box12112_0_gram381_run0_eq (box12112_0_gram381_run32_eq)

def box12112_0_gram381 : Tree 12 := .close 56 0xb14242b1b2a1a2514251b421b480421051ba42a5b1a4a194b873b263b063b372b172b362a152a2b1a9414031b480b1a57285a19472b3b873b563b2637263b063b372b172b362a13284914391a941a34175baa3b7b3877683b873b563b2637263b362936291626532a13261326032a341
private theorem box12112_0_gram381_checked : box12112_0_gram381.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram380_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram381_run (by decide +kernel)

private def box12112_0_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram380_right.bind (run row12112Orientation.signs 5 0x32b6b273b362b263b362))).map Grid.toRows)
private def box12112_0_gram382_run0 : Option (Grid 12) := box12112_0_gram382_run0Rows.map Grid.ofRows
private theorem box12112_0_gram382_run0_eq : (box12112_0_gram380_right.bind (run row12112Orientation.signs 5 0x32b6b273b362b263b362)) = box12112_0_gram382_run0 := by decide +kernel

private theorem box12112_0_gram382_run : box12112_0_gram380_right.bind (run row12112Orientation.signs 5 0x32b6b273b362b263b362) = box12112_0_gram382_run0 :=
  box12112_0_gram382_run0_eq

def box12112_0_gram382 : Tree 12 := .close 5 0x32b6b273b362b263b362
private theorem box12112_0_gram382_checked : box12112_0_gram382.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram380_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram382_run (by decide +kernel)

def box12112_0_gram380 : Tree 12 := .split 56 0xa3b7b387b873a721b387b873b263b362a132a341a3b7b387b873b263b362a132a3b7b387b873b263b362b387b873b263b362b387b873b263b362a3414031a721b3877285b873b263b3624391a2517521b387b873b263b3629362513292715186a194b173b26386539162516265326132 3 6 (131032225113194) box12112_0_gram381 box12112_0_gram382
private theorem box12112_0_gram380_checked : box12112_0_gram380.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram379_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram380_run box12112_0_gram380_left_eq box12112_0_gram380_right_eq box12112_0_gram381_checked box12112_0_gram382_checked

private def box12112_0_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram379_right.bind (run row12112Orientation.signs 11 0x658386526352653232b6538665838673653276216130))).map Grid.toRows)
private def box12112_0_gram383_run0 : Option (Grid 12) := box12112_0_gram383_run0Rows.map Grid.ofRows
private theorem box12112_0_gram383_run0_eq : (box12112_0_gram379_right.bind (run row12112Orientation.signs 11 0x658386526352653232b6538665838673653276216130)) = box12112_0_gram383_run0 := by decide +kernel

private theorem box12112_0_gram383_run : box12112_0_gram379_right.bind (run row12112Orientation.signs 11 0x658386526352653232b6538665838673653276216130) = box12112_0_gram383_run0 :=
  box12112_0_gram383_run0_eq

def box12112_0_gram383 : Tree 12 := .close 11 0x658386526352653232b6538665838673653276216130
private theorem box12112_0_gram383_checked : box12112_0_gram383.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram379_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram383_run (by decide +kernel)

def box12112_0_gram379 : Tree 12 := .split 36 0x3210b3877283b873b06281326032823121303210b387b873b36221303210b387b296b8736582b3629271823121303210b29672838673763281329271213061203210728372302130 3 6 (155345683772789) box12112_0_gram380 box12112_0_gram383
private theorem box12112_0_gram379_checked : box12112_0_gram379.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram369_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram379_run box12112_0_gram379_left_eq box12112_0_gram379_right_eq box12112_0_gram380_checked box12112_0_gram383_checked

def box12112_0_gram369 : Tree 12 := .split 1 0x3280 2 3 (77247755488717) box12112_0_gram370 box12112_0_gram379
private theorem box12112_0_gram369_checked : box12112_0_gram369.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram368_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram369_run box12112_0_gram369_left_eq box12112_0_gram369_right_eq box12112_0_gram370_checked box12112_0_gram379_checked

private theorem box12112_0_gram384_run : box12112_0_gram368_right.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram368_right :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram368_right

private def box12112_0_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram368_right 0 0 2 3 (80807705409799) false).map Grid.toRows)
private def box12112_0_gram384_left : Option (Grid 12) := box12112_0_gram384_leftRows.map Grid.ofRows
private theorem box12112_0_gram384_left_eq : splitChild? row12112Orientation.signs box12112_0_gram368_right 0 0 2 3 (80807705409799) false = box12112_0_gram384_left := by decide +kernel

private def box12112_0_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram368_right 0 0 2 3 (80807705409799) true).map Grid.toRows)
private def box12112_0_gram384_right : Option (Grid 12) := box12112_0_gram384_rightRows.map Grid.ofRows
private theorem box12112_0_gram384_right_eq : splitChild? row12112Orientation.signs box12112_0_gram368_right 0 0 2 3 (80807705409799) true = box12112_0_gram384_right := by decide +kernel

private def box12112_0_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram384_left.bind (run row12112Orientation.signs 5 0xb387b873b387b873b362))).map Grid.toRows)
private def box12112_0_gram385_run0 : Option (Grid 12) := box12112_0_gram385_run0Rows.map Grid.ofRows
private theorem box12112_0_gram385_run0_eq : (box12112_0_gram384_left.bind (run row12112Orientation.signs 5 0xb387b873b387b873b362)) = box12112_0_gram385_run0 := by decide +kernel

private theorem box12112_0_gram385_run : box12112_0_gram384_left.bind (run row12112Orientation.signs 5 0xb387b873b387b873b362) = box12112_0_gram385_run0 :=
  box12112_0_gram385_run0_eq

private def box12112_0_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram385_run0 0 0 3 6 (155345683772789) false).map Grid.toRows)
private def box12112_0_gram385_left : Option (Grid 12) := box12112_0_gram385_leftRows.map Grid.ofRows
private theorem box12112_0_gram385_left_eq : splitChild? row12112Orientation.signs box12112_0_gram385_run0 0 0 3 6 (155345683772789) false = box12112_0_gram385_left := by decide +kernel

private def box12112_0_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram385_run0 0 0 3 6 (155345683772789) true).map Grid.toRows)
private def box12112_0_gram385_right : Option (Grid 12) := box12112_0_gram385_rightRows.map Grid.ofRows
private theorem box12112_0_gram385_right_eq : splitChild? row12112Orientation.signs box12112_0_gram385_run0 0 0 3 6 (155345683772789) true = box12112_0_gram385_right := by decide +kernel

private def box12112_0_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram385_left.bind (run row12112Orientation.signs 32 0x32b68673b38776b382b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b3626130b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b263))).map Grid.toRows)
private def box12112_0_gram386_run0 : Option (Grid 12) := box12112_0_gram386_run0Rows.map Grid.ofRows
private theorem box12112_0_gram386_run0_eq : (box12112_0_gram385_left.bind (run row12112Orientation.signs 32 0x32b68673b38776b382b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b3626130b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b263)) = box12112_0_gram386_run0 := by decide +kernel

private def box12112_0_gram386_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram386_run0.bind (run row12112Orientation.signs 7 0x32b68673b38776b382b3b873b263))).map Grid.toRows)
private def box12112_0_gram386_run32 : Option (Grid 12) := box12112_0_gram386_run32Rows.map Grid.ofRows
private theorem box12112_0_gram386_run32_eq : (box12112_0_gram386_run0.bind (run row12112Orientation.signs 7 0x32b68673b38776b382b3b873b263)) = box12112_0_gram386_run32 := by decide +kernel

private theorem box12112_0_gram386_run : box12112_0_gram385_left.bind (run row12112Orientation.signs 39 0x32b68673b38776b382b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b3626130b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b263) = box12112_0_gram386_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x32b68673b38776b382b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b3626130b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b263 box12112_0_gram386_run0_eq (box12112_0_gram386_run32_eq)

private def box12112_0_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram386_run32 0 0 2 8 (-80260537954784) false).map Grid.toRows)
private def box12112_0_gram386_left : Option (Grid 12) := box12112_0_gram386_leftRows.map Grid.ofRows
private theorem box12112_0_gram386_left_eq : splitChild? row12112Orientation.signs box12112_0_gram386_run32 0 0 2 8 (-80260537954784) false = box12112_0_gram386_left := by decide +kernel

private def box12112_0_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram386_run32 0 0 2 8 (-80260537954784) true).map Grid.toRows)
private def box12112_0_gram386_right : Option (Grid 12) := box12112_0_gram386_rightRows.map Grid.ofRows
private theorem box12112_0_gram386_right_eq : splitChild? row12112Orientation.signs box12112_0_gram386_run32 0 0 2 8 (-80260537954784) true = box12112_0_gram386_right := by decide +kernel

private def box12112_0_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram386_left.bind (run row12112Orientation.signs 21 0x702172807230213032107285718321837083806286526532813270818130658281628062613260322130))).map Grid.toRows)
private def box12112_0_gram387_run0 : Option (Grid 12) := box12112_0_gram387_run0Rows.map Grid.ofRows
private theorem box12112_0_gram387_run0_eq : (box12112_0_gram386_left.bind (run row12112Orientation.signs 21 0x702172807230213032107285718321837083806286526532813270818130658281628062613260322130)) = box12112_0_gram387_run0 := by decide +kernel

private theorem box12112_0_gram387_run : box12112_0_gram386_left.bind (run row12112Orientation.signs 21 0x702172807230213032107285718321837083806286526532813270818130658281628062613260322130) = box12112_0_gram387_run0 :=
  box12112_0_gram387_run0_eq

def box12112_0_gram387 : Tree 12 := .close 21 0x702172807230213032107285718321837083806286526532813270818130658281628062613260322130
private theorem box12112_0_gram387_checked : box12112_0_gram387.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram386_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram387_run (by decide +kernel)

private def box12112_0_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram386_right.bind (run row12112Orientation.signs 4 0x8162813261322130))).map Grid.toRows)
private def box12112_0_gram388_run0 : Option (Grid 12) := box12112_0_gram388_run0Rows.map Grid.ofRows
private theorem box12112_0_gram388_run0_eq : (box12112_0_gram386_right.bind (run row12112Orientation.signs 4 0x8162813261322130)) = box12112_0_gram388_run0 := by decide +kernel

private theorem box12112_0_gram388_run : box12112_0_gram386_right.bind (run row12112Orientation.signs 4 0x8162813261322130) = box12112_0_gram388_run0 :=
  box12112_0_gram388_run0_eq

def box12112_0_gram388 : Tree 12 := .close 4 0x8162813261322130
private theorem box12112_0_gram388_checked : box12112_0_gram388.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram386_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram388_run (by decide +kernel)

def box12112_0_gram386 : Tree 12 := .split 39 0x32b68673b38776b382b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b3626130b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b263 2 8 (-80260537954784) box12112_0_gram387 box12112_0_gram388
private theorem box12112_0_gram386_checked : box12112_0_gram386.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram385_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram386_run box12112_0_gram386_left_eq box12112_0_gram386_right_eq box12112_0_gram387_checked box12112_0_gram388_checked

private def box12112_0_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram385_right.bind (run row12112Orientation.signs 8 0x816281326130213032b6b38686736032))).map Grid.toRows)
private def box12112_0_gram389_run0 : Option (Grid 12) := box12112_0_gram389_run0Rows.map Grid.ofRows
private theorem box12112_0_gram389_run0_eq : (box12112_0_gram385_right.bind (run row12112Orientation.signs 8 0x816281326130213032b6b38686736032)) = box12112_0_gram389_run0 := by decide +kernel

private theorem box12112_0_gram389_run : box12112_0_gram385_right.bind (run row12112Orientation.signs 8 0x816281326130213032b6b38686736032) = box12112_0_gram389_run0 :=
  box12112_0_gram389_run0_eq

def box12112_0_gram389 : Tree 12 := .close 8 0x816281326130213032b6b38686736032
private theorem box12112_0_gram389_checked : box12112_0_gram389.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram385_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram389_run (by decide +kernel)

def box12112_0_gram385 : Tree 12 := .split 5 0xb387b873b387b873b362 3 6 (155345683772789) box12112_0_gram386 box12112_0_gram389
private theorem box12112_0_gram385_checked : box12112_0_gram385.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram384_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram385_run box12112_0_gram385_left_eq box12112_0_gram385_right_eq box12112_0_gram386_checked box12112_0_gram389_checked

private def box12112_0_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram384_right.bind (run row12112Orientation.signs 32 0xb172b142b132b241b421b4804270421074ba4296b286b086b1a4b873b372b172b36272314031a721b48064803210b28674837183b873b0636082b372b362816284914391a25172314031b286a194b26393629162613251324391927182317280b8702130862063206120519871837083b173b063958260829172b36293628162b0628062703260329271823172313210b387b29672837183b8738673b36291628162613292718231762121303210b387b29672837183b87386738162613292718231762121303210b3877283b8738673b36291628162927182317621213032107283867381627632613282312130321072838162613221303210867321306120321072302130))).map Grid.toRows)
private def box12112_0_gram390_run0 : Option (Grid 12) := box12112_0_gram390_run0Rows.map Grid.ofRows
private theorem box12112_0_gram390_run0_eq : (box12112_0_gram384_right.bind (run row12112Orientation.signs 32 0xb172b142b132b241b421b4804270421074ba4296b286b086b1a4b873b372b172b36272314031a721b48064803210b28674837183b873b0636082b372b362816284914391a25172314031b286a194b26393629162613251324391927182317280b8702130862063206120519871837083b173b063958260829172b36293628162b0628062703260329271823172313210b387b29672837183b8738673b36291628162613292718231762121303210b387b29672837183b87386738162613292718231762121303210b3877283b8738673b36291628162927182317621213032107283867381627632613282312130321072838162613221303210867321306120321072302130)) = box12112_0_gram390_run0 := by decide +kernel

private def box12112_0_gram390_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram390_run0.bind (run row12112Orientation.signs 32 0xb172b142b132b241b421b4804270421074ba4296b286b086b1a4b873b372b172b36272314031a721b48064803210b28674837183b873b0636082b372b362816284914391a25172314031b286a194b26393629162613251324391927182317280b8702130862063206120519871837083b173b063958260829172b36293628162b0628062703260329271823172313210b387b29672837183b8738673b36291628162613292718231762121303210b387b29672837183b8738673816261329271823176212130))).map Grid.toRows)
private def box12112_0_gram390_run32 : Option (Grid 12) := box12112_0_gram390_run32Rows.map Grid.ofRows
private theorem box12112_0_gram390_run32_eq : (box12112_0_gram390_run0.bind (run row12112Orientation.signs 32 0xb172b142b132b241b421b4804270421074ba4296b286b086b1a4b873b372b172b36272314031a721b48064803210b28674837183b873b0636082b372b362816284914391a25172314031b286a194b26393629162613251324391927182317280b8702130862063206120519871837083b173b063958260829172b36293628162b0628062703260329271823172313210b387b29672837183b8738673b36291628162613292718231762121303210b387b29672837183b8738673816261329271823176212130)) = box12112_0_gram390_run32 := by decide +kernel

private def box12112_0_gram390_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram390_run32.bind (run row12112Orientation.signs 32 0xb172b142b132b241b421b4804270421074ba4296b286b086b1a4b873b372b172b36272314031a721b48064803210b28674837183b873b0636082b372b362816284914391a25172314031b286a194b26393629162613251324391927182317280b8702130862063206120519871837083b173b063958260829172b36293628162b06280627032))).map Grid.toRows)
private def box12112_0_gram390_run64 : Option (Grid 12) := box12112_0_gram390_run64Rows.map Grid.ofRows
private theorem box12112_0_gram390_run64_eq : (box12112_0_gram390_run32.bind (run row12112Orientation.signs 32 0xb172b142b132b241b421b4804270421074ba4296b286b086b1a4b873b372b172b36272314031a721b48064803210b28674837183b873b0636082b372b362816284914391a25172314031b286a194b26393629162613251324391927182317280b8702130862063206120519871837083b173b063958260829172b36293628162b06280627032)) = box12112_0_gram390_run64 := by decide +kernel

private def box12112_0_gram390_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram390_run64.bind (run row12112Orientation.signs 32 0xb172b142b132b241b421b4804270421074ba4296b286b086b1a4b873b372b172b36272314031a721b48064803210b28674837183b873b0636082b372b362816284914391a251))).map Grid.toRows)
private def box12112_0_gram390_run96 : Option (Grid 12) := box12112_0_gram390_run96Rows.map Grid.ofRows
private theorem box12112_0_gram390_run96_eq : (box12112_0_gram390_run64.bind (run row12112Orientation.signs 32 0xb172b142b132b241b421b4804270421074ba4296b286b086b1a4b873b372b172b36272314031a721b48064803210b28674837183b873b0636082b372b362816284914391a251)) = box12112_0_gram390_run96 := by decide +kernel

private def box12112_0_gram390_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram390_run96.bind (run row12112Orientation.signs 3 0xb172b142b132))).map Grid.toRows)
private def box12112_0_gram390_run128 : Option (Grid 12) := box12112_0_gram390_run128Rows.map Grid.ofRows
private theorem box12112_0_gram390_run128_eq : (box12112_0_gram390_run96.bind (run row12112Orientation.signs 3 0xb172b142b132)) = box12112_0_gram390_run128 := by decide +kernel

private theorem box12112_0_gram390_run : box12112_0_gram384_right.bind (run row12112Orientation.signs 131 0xb172b142b132b241b421b4804270421074ba4296b286b086b1a4b873b372b172b36272314031a721b48064803210b28674837183b873b0636082b372b362816284914391a25172314031b286a194b26393629162613251324391927182317280b8702130862063206120519871837083b173b063958260829172b36293628162b0628062703260329271823172313210b387b29672837183b8738673b36291628162613292718231762121303210b387b29672837183b87386738162613292718231762121303210b3877283b8738673b36291628162927182317621213032107283867381627632613282312130321072838162613221303210867321306120321072302130) = box12112_0_gram390_run128 :=
  run_from_eq row12112Orientation.signs 32 99 0xb172b142b132b241b421b4804270421074ba4296b286b086b1a4b873b372b172b36272314031a721b48064803210b28674837183b873b0636082b372b362816284914391a25172314031b286a194b26393629162613251324391927182317280b8702130862063206120519871837083b173b063958260829172b36293628162b0628062703260329271823172313210b387b29672837183b8738673b36291628162613292718231762121303210b387b29672837183b87386738162613292718231762121303210b3877283b8738673b36291628162927182317621213032107283867381627632613282312130321072838162613221303210867321306120321072302130 box12112_0_gram390_run0_eq (run_from_eq row12112Orientation.signs 32 67 0xb172b142b132b241b421b4804270421074ba4296b286b086b1a4b873b372b172b36272314031a721b48064803210b28674837183b873b0636082b372b362816284914391a25172314031b286a194b26393629162613251324391927182317280b8702130862063206120519871837083b173b063958260829172b36293628162b0628062703260329271823172313210b387b29672837183b8738673b36291628162613292718231762121303210b387b29672837183b8738673816261329271823176212130 box12112_0_gram390_run32_eq (run_from_eq row12112Orientation.signs 32 35 0xb172b142b132b241b421b4804270421074ba4296b286b086b1a4b873b372b172b36272314031a721b48064803210b28674837183b873b0636082b372b362816284914391a25172314031b286a194b26393629162613251324391927182317280b8702130862063206120519871837083b173b063958260829172b36293628162b06280627032 box12112_0_gram390_run64_eq (run_from_eq row12112Orientation.signs 32 3 0xb172b142b132b241b421b4804270421074ba4296b286b086b1a4b873b372b172b36272314031a721b48064803210b28674837183b873b0636082b372b362816284914391a251 box12112_0_gram390_run96_eq (box12112_0_gram390_run128_eq))))

def box12112_0_gram390 : Tree 12 := .close 131 0xb172b142b132b241b421b4804270421074ba4296b286b086b1a4b873b372b172b36272314031a721b48064803210b28674837183b873b0636082b372b362816284914391a25172314031b286a194b26393629162613251324391927182317280b8702130862063206120519871837083b173b063958260829172b36293628162b0628062703260329271823172313210b387b29672837183b8738673b36291628162613292718231762121303210b387b29672837183b87386738162613292718231762121303210b3877283b8738673b36291628162927182317621213032107283867381627632613282312130321072838162613221303210867321306120321072302130
private theorem box12112_0_gram390_checked : box12112_0_gram390.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram384_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram390_run (by decide +kernel)

def box12112_0_gram384 : Tree 12 := .split 0 0x0 2 3 (80807705409799) box12112_0_gram385 box12112_0_gram390
private theorem box12112_0_gram384_checked : box12112_0_gram384.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram368_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram384_run box12112_0_gram384_left_eq box12112_0_gram384_right_eq box12112_0_gram385_checked box12112_0_gram390_checked

def box12112_0_gram368 : Tree 12 := .split 0 0x0 2 8 (-108791239582945) box12112_0_gram369 box12112_0_gram384
theorem box12112_0_gram368_checked : box12112_0_gram368.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram236_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram368_run box12112_0_gram368_left_eq box12112_0_gram368_right_eq box12112_0_gram369_checked box12112_0_gram384_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
