module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box12.Bounds

/-! # Gram checks for row 27136 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27136_12_gram1_run : box27136_12_gram0_left.bind (run row27136Orientation.signs 0 0x0) = box27136_12_gram0_left :=
  run_from_zero row27136Orientation.signs 0 box27136_12_gram0_left

private def box27136_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram0_left 0 0 4 7 (-114188807670773) false).map Grid.toRows)
private def box27136_12_gram1_left : Option (Grid 12) := box27136_12_gram1_leftRows.map Grid.ofRows
private theorem box27136_12_gram1_left_eq : splitChild? row27136Orientation.signs box27136_12_gram0_left 0 0 4 7 (-114188807670773) false = box27136_12_gram1_left := by decide +kernel

private def box27136_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram0_left 0 0 4 7 (-114188807670773) true).map Grid.toRows)
private def box27136_12_gram1_right : Option (Grid 12) := box27136_12_gram1_rightRows.map Grid.ofRows
private theorem box27136_12_gram1_right_eq : splitChild? row27136Orientation.signs box27136_12_gram0_left 0 0 4 7 (-114188807670773) true = box27136_12_gram1_right := by decide +kernel

private def box27136_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram1_left.bind (run row27136Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box27136_12_gram2_run0 : Option (Grid 12) := box27136_12_gram2_run0Rows.map Grid.ofRows
private theorem box27136_12_gram2_run0_eq : (box27136_12_gram1_left.bind (run row27136Orientation.signs 1 0x97a4)) = box27136_12_gram2_run0 := by decide +kernel

private theorem box27136_12_gram2_run : box27136_12_gram1_left.bind (run row27136Orientation.signs 1 0x97a4) = box27136_12_gram2_run0 :=
  box27136_12_gram2_run0_eq

def box27136_12_gram2 : Tree 12 := .close 1 0x97a4
private theorem box27136_12_gram2_checked : box27136_12_gram2.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box27136_12_gram2_run (by decide +kernel)

private theorem box27136_12_gram3_run : box27136_12_gram1_right.bind (run row27136Orientation.signs 0 0x0) = box27136_12_gram1_right :=
  run_from_zero row27136Orientation.signs 0 box27136_12_gram1_right

private def box27136_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram1_right 0 0 3 7 (75137100611486) false).map Grid.toRows)
private def box27136_12_gram3_left : Option (Grid 12) := box27136_12_gram3_leftRows.map Grid.ofRows
private theorem box27136_12_gram3_left_eq : splitChild? row27136Orientation.signs box27136_12_gram1_right 0 0 3 7 (75137100611486) false = box27136_12_gram3_left := by decide +kernel

private def box27136_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram1_right 0 0 3 7 (75137100611486) true).map Grid.toRows)
private def box27136_12_gram3_right : Option (Grid 12) := box27136_12_gram3_rightRows.map Grid.ofRows
private theorem box27136_12_gram3_right_eq : splitChild? row27136Orientation.signs box27136_12_gram1_right 0 0 3 7 (75137100611486) true = box27136_12_gram3_right := by decide +kernel

private def box27136_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram3_left.bind (run row27136Orientation.signs 3 0xa97393877183))).map Grid.toRows)
private def box27136_12_gram4_run0 : Option (Grid 12) := box27136_12_gram4_run0Rows.map Grid.ofRows
private theorem box27136_12_gram4_run0_eq : (box27136_12_gram3_left.bind (run row27136Orientation.signs 3 0xa97393877183)) = box27136_12_gram4_run0 := by decide +kernel

private theorem box27136_12_gram4_run : box27136_12_gram3_left.bind (run row27136Orientation.signs 3 0xa97393877183) = box27136_12_gram4_run0 :=
  box27136_12_gram4_run0_eq

private def box27136_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram4_run0 0 0 4 7 (-70388484577616) false).map Grid.toRows)
private def box27136_12_gram4_left : Option (Grid 12) := box27136_12_gram4_leftRows.map Grid.ofRows
private theorem box27136_12_gram4_left_eq : splitChild? row27136Orientation.signs box27136_12_gram4_run0 0 0 4 7 (-70388484577616) false = box27136_12_gram4_left := by decide +kernel

private def box27136_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram4_run0 0 0 4 7 (-70388484577616) true).map Grid.toRows)
private def box27136_12_gram4_right : Option (Grid 12) := box27136_12_gram4_rightRows.map Grid.ofRows
private theorem box27136_12_gram4_right_eq : splitChild? row27136Orientation.signs box27136_12_gram4_run0 0 0 4 7 (-70388484577616) true = box27136_12_gram4_right := by decide +kernel

private def box27136_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram4_left.bind (run row27136Orientation.signs 8 0xa97497a3a97373a993a7a39797a4a974))).map Grid.toRows)
private def box27136_12_gram5_run0 : Option (Grid 12) := box27136_12_gram5_run0Rows.map Grid.ofRows
private theorem box27136_12_gram5_run0_eq : (box27136_12_gram4_left.bind (run row27136Orientation.signs 8 0xa97497a3a97373a993a7a39797a4a974)) = box27136_12_gram5_run0 := by decide +kernel

private theorem box27136_12_gram5_run : box27136_12_gram4_left.bind (run row27136Orientation.signs 8 0xa97497a3a97373a993a7a39797a4a974) = box27136_12_gram5_run0 :=
  box27136_12_gram5_run0_eq

def box27136_12_gram5 : Tree 12 := .close 8 0xa97497a3a97373a993a7a39797a4a974
private theorem box27136_12_gram5_checked : box27136_12_gram5.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box27136_12_gram5_run (by decide +kernel)

private def box27136_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram4_right.bind (run row27136Orientation.signs 8 0x73207043704132107398219793747143))).map Grid.toRows)
private def box27136_12_gram6_run0 : Option (Grid 12) := box27136_12_gram6_run0Rows.map Grid.ofRows
private theorem box27136_12_gram6_run0_eq : (box27136_12_gram4_right.bind (run row27136Orientation.signs 8 0x73207043704132107398219793747143)) = box27136_12_gram6_run0 := by decide +kernel

private theorem box27136_12_gram6_run : box27136_12_gram4_right.bind (run row27136Orientation.signs 8 0x73207043704132107398219793747143) = box27136_12_gram6_run0 :=
  box27136_12_gram6_run0_eq

def box27136_12_gram6 : Tree 12 := .close 8 0x73207043704132107398219793747143
private theorem box27136_12_gram6_checked : box27136_12_gram6.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box27136_12_gram6_run (by decide +kernel)

def box27136_12_gram4 : Tree 12 := .split 3 0xa97393877183 4 7 (-70388484577616) box27136_12_gram5 box27136_12_gram6
private theorem box27136_12_gram4_checked : box27136_12_gram4.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box27136_12_gram4_run box27136_12_gram4_left_eq box27136_12_gram4_right_eq box27136_12_gram5_checked box27136_12_gram6_checked

private theorem box27136_12_gram7_run : box27136_12_gram3_right.bind (run row27136Orientation.signs 0 0x0) = box27136_12_gram3_right :=
  run_from_zero row27136Orientation.signs 0 box27136_12_gram3_right

private def box27136_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram3_right 0 0 4 7 (-70388484577616) false).map Grid.toRows)
private def box27136_12_gram7_left : Option (Grid 12) := box27136_12_gram7_leftRows.map Grid.ofRows
private theorem box27136_12_gram7_left_eq : splitChild? row27136Orientation.signs box27136_12_gram3_right 0 0 4 7 (-70388484577616) false = box27136_12_gram7_left := by decide +kernel

private def box27136_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram3_right 0 0 4 7 (-70388484577616) true).map Grid.toRows)
private def box27136_12_gram7_right : Option (Grid 12) := box27136_12_gram7_rightRows.map Grid.ofRows
private theorem box27136_12_gram7_right_eq : splitChild? row27136Orientation.signs box27136_12_gram3_right 0 0 4 7 (-70388484577616) true = box27136_12_gram7_right := by decide +kernel

private def box27136_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram7_left.bind (run row27136Orientation.signs 6 0x649771a4a19471947094a974))).map Grid.toRows)
private def box27136_12_gram8_run0 : Option (Grid 12) := box27136_12_gram8_run0Rows.map Grid.ofRows
private theorem box27136_12_gram8_run0_eq : (box27136_12_gram7_left.bind (run row27136Orientation.signs 6 0x649771a4a19471947094a974)) = box27136_12_gram8_run0 := by decide +kernel

private theorem box27136_12_gram8_run : box27136_12_gram7_left.bind (run row27136Orientation.signs 6 0x649771a4a19471947094a974) = box27136_12_gram8_run0 :=
  box27136_12_gram8_run0_eq

private def box27136_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram8_run0 0 0 3 7 (97379342164345) false).map Grid.toRows)
private def box27136_12_gram8_left : Option (Grid 12) := box27136_12_gram8_leftRows.map Grid.ofRows
private theorem box27136_12_gram8_left_eq : splitChild? row27136Orientation.signs box27136_12_gram8_run0 0 0 3 7 (97379342164345) false = box27136_12_gram8_left := by decide +kernel

private def box27136_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram8_run0 0 0 3 7 (97379342164345) true).map Grid.toRows)
private def box27136_12_gram8_right : Option (Grid 12) := box27136_12_gram8_rightRows.map Grid.ofRows
private theorem box27136_12_gram8_right_eq : splitChild? row27136Orientation.signs box27136_12_gram8_run0 0 0 3 7 (97379342164345) true = box27136_12_gram8_right := by decide +kernel

private def box27136_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram8_left.bind (run row27136Orientation.signs 5 0x97a4a97397a4a9739371))).map Grid.toRows)
private def box27136_12_gram9_run0 : Option (Grid 12) := box27136_12_gram9_run0Rows.map Grid.ofRows
private theorem box27136_12_gram9_run0_eq : (box27136_12_gram8_left.bind (run row27136Orientation.signs 5 0x97a4a97397a4a9739371)) = box27136_12_gram9_run0 := by decide +kernel

private theorem box27136_12_gram9_run : box27136_12_gram8_left.bind (run row27136Orientation.signs 5 0x97a4a97397a4a9739371) = box27136_12_gram9_run0 :=
  box27136_12_gram9_run0_eq

def box27136_12_gram9 : Tree 12 := .close 5 0x97a4a97397a4a9739371
private theorem box27136_12_gram9_checked : box27136_12_gram9.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box27136_12_gram9_run (by decide +kernel)

private def box27136_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram8_right.bind (run row27136Orientation.signs 2 0x90439374))).map Grid.toRows)
private def box27136_12_gram10_run0 : Option (Grid 12) := box27136_12_gram10_run0Rows.map Grid.ofRows
private theorem box27136_12_gram10_run0_eq : (box27136_12_gram8_right.bind (run row27136Orientation.signs 2 0x90439374)) = box27136_12_gram10_run0 := by decide +kernel

private theorem box27136_12_gram10_run : box27136_12_gram8_right.bind (run row27136Orientation.signs 2 0x90439374) = box27136_12_gram10_run0 :=
  box27136_12_gram10_run0_eq

private def box27136_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram10_run0 0 0 4 7 (-92288646124195) false).map Grid.toRows)
private def box27136_12_gram10_left : Option (Grid 12) := box27136_12_gram10_leftRows.map Grid.ofRows
private theorem box27136_12_gram10_left_eq : splitChild? row27136Orientation.signs box27136_12_gram10_run0 0 0 4 7 (-92288646124195) false = box27136_12_gram10_left := by decide +kernel

private def box27136_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram10_run0 0 0 4 7 (-92288646124195) true).map Grid.toRows)
private def box27136_12_gram10_right : Option (Grid 12) := box27136_12_gram10_rightRows.map Grid.ofRows
private theorem box27136_12_gram10_right_eq : splitChild? row27136Orientation.signs box27136_12_gram10_run0 0 0 4 7 (-92288646124195) true = box27136_12_gram10_right := by decide +kernel

private def box27136_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram10_left.bind (run row27136Orientation.signs 32 0xb2a992a7a29792b6b296a296a6b3b9a3b2a3ba539271ba5121903270a34063a9b198a697a2979276b1a570a4a9749174a074b973904376929271a0412190a19797a471a46394a19471947094a9749374917490747043))).map Grid.toRows)
private def box27136_12_gram11_run0 : Option (Grid 12) := box27136_12_gram11_run0Rows.map Grid.ofRows
private theorem box27136_12_gram11_run0_eq : (box27136_12_gram10_left.bind (run row27136Orientation.signs 32 0xb2a992a7a29792b6b296a296a6b3b9a3b2a3ba539271ba5121903270a34063a9b198a697a2979276b1a570a4a9749174a074b973904376929271a0412190a19797a471a46394a19471947094a9749374917490747043)) = box27136_12_gram11_run0 := by decide +kernel

private def box27136_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram11_run0.bind (run row27136Orientation.signs 11 0xb2a992a7a29792b6b296a296a6b3b9a3b2a3ba539271))).map Grid.toRows)
private def box27136_12_gram11_run32 : Option (Grid 12) := box27136_12_gram11_run32Rows.map Grid.ofRows
private theorem box27136_12_gram11_run32_eq : (box27136_12_gram11_run0.bind (run row27136Orientation.signs 11 0xb2a992a7a29792b6b296a296a6b3b9a3b2a3ba539271)) = box27136_12_gram11_run32 := by decide +kernel

private theorem box27136_12_gram11_run : box27136_12_gram10_left.bind (run row27136Orientation.signs 43 0xb2a992a7a29792b6b296a296a6b3b9a3b2a3ba539271ba5121903270a34063a9b198a697a2979276b1a570a4a9749174a074b973904376929271a0412190a19797a471a46394a19471947094a9749374917490747043) = box27136_12_gram11_run32 :=
  run_from_eq row27136Orientation.signs 32 11 0xb2a992a7a29792b6b296a296a6b3b9a3b2a3ba539271ba5121903270a34063a9b198a697a2979276b1a570a4a9749174a074b973904376929271a0412190a19797a471a46394a19471947094a9749374917490747043 box27136_12_gram11_run0_eq (box27136_12_gram11_run32_eq)

def box27136_12_gram11 : Tree 12 := .close 43 0xb2a992a7a29792b6b296a296a6b3b9a3b2a3ba539271ba5121903270a34063a9b198a697a2979276b1a570a4a9749174a074b973904376929271a0412190a19797a471a46394a19471947094a9749374917490747043
private theorem box27136_12_gram11_checked : box27136_12_gram11.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box27136_12_gram11_run (by decide +kernel)

private def box27136_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram10_right.bind (run row27136Orientation.signs 5 0x70a4a041a174a194a974))).map Grid.toRows)
private def box27136_12_gram12_run0 : Option (Grid 12) := box27136_12_gram12_run0Rows.map Grid.ofRows
private theorem box27136_12_gram12_run0_eq : (box27136_12_gram10_right.bind (run row27136Orientation.signs 5 0x70a4a041a174a194a974)) = box27136_12_gram12_run0 := by decide +kernel

private theorem box27136_12_gram12_run : box27136_12_gram10_right.bind (run row27136Orientation.signs 5 0x70a4a041a174a194a974) = box27136_12_gram12_run0 :=
  box27136_12_gram12_run0_eq

private def box27136_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram12_run0 0 0 3 7 (108500462940774) false).map Grid.toRows)
private def box27136_12_gram12_left : Option (Grid 12) := box27136_12_gram12_leftRows.map Grid.ofRows
private theorem box27136_12_gram12_left_eq : splitChild? row27136Orientation.signs box27136_12_gram12_run0 0 0 3 7 (108500462940774) false = box27136_12_gram12_left := by decide +kernel

private def box27136_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram12_run0 0 0 3 7 (108500462940774) true).map Grid.toRows)
private def box27136_12_gram12_right : Option (Grid 12) := box27136_12_gram12_rightRows.map Grid.ofRows
private theorem box27136_12_gram12_right_eq : splitChild? row27136Orientation.signs box27136_12_gram12_run0 0 0 3 7 (108500462940774) true = box27136_12_gram12_right := by decide +kernel

private def box27136_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram12_left.bind (run row27136Orientation.signs 13 0xb4a0b07375bab4a7b9a3b7a3b0a3ba53ba51b051b198b783b973))).map Grid.toRows)
private def box27136_12_gram13_run0 : Option (Grid 12) := box27136_12_gram13_run0Rows.map Grid.ofRows
private theorem box27136_12_gram13_run0_eq : (box27136_12_gram12_left.bind (run row27136Orientation.signs 13 0xb4a0b07375bab4a7b9a3b7a3b0a3ba53ba51b051b198b783b973)) = box27136_12_gram13_run0 := by decide +kernel

private theorem box27136_12_gram13_run : box27136_12_gram12_left.bind (run row27136Orientation.signs 13 0xb4a0b07375bab4a7b9a3b7a3b0a3ba53ba51b051b198b783b973) = box27136_12_gram13_run0 :=
  box27136_12_gram13_run0_eq

private def box27136_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram13_run0 0 0 4 7 (-81338565350906) false).map Grid.toRows)
private def box27136_12_gram13_left : Option (Grid 12) := box27136_12_gram13_leftRows.map Grid.ofRows
private theorem box27136_12_gram13_left_eq : splitChild? row27136Orientation.signs box27136_12_gram13_run0 0 0 4 7 (-81338565350906) false = box27136_12_gram13_left := by decide +kernel

private def box27136_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram13_run0 0 0 4 7 (-81338565350906) true).map Grid.toRows)
private def box27136_12_gram13_right : Option (Grid 12) := box27136_12_gram13_rightRows.map Grid.ofRows
private theorem box27136_12_gram13_right_eq : splitChild? row27136Orientation.signs box27136_12_gram13_run0 0 0 4 7 (-81338565350906) true = box27136_12_gram13_right := by decide +kernel

private def box27136_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram13_left.bind (run row27136Orientation.signs 32 0xb18771b5b175b7a475a475b354b3ba73b471b4a0b740b7a9b0a9b19854a7b1a575a470a4a974a1749174a074907475b38173b0737143b9a0b4a0b740b7a9b0a954a797a471a470a471947094a974a0749074))).map Grid.toRows)
private def box27136_12_gram14_run0 : Option (Grid 12) := box27136_12_gram14_run0Rows.map Grid.ofRows
private theorem box27136_12_gram14_run0_eq : (box27136_12_gram13_left.bind (run row27136Orientation.signs 32 0xb18771b5b175b7a475a475b354b3ba73b471b4a0b740b7a9b0a9b19854a7b1a575a470a4a974a1749174a074907475b38173b0737143b9a0b4a0b740b7a9b0a954a797a471a470a471947094a974a0749074)) = box27136_12_gram14_run0 := by decide +kernel

private def box27136_12_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram14_run0.bind (run row27136Orientation.signs 9 0xb18771b5b175b7a475a475b354b3ba73b471))).map Grid.toRows)
private def box27136_12_gram14_run32 : Option (Grid 12) := box27136_12_gram14_run32Rows.map Grid.ofRows
private theorem box27136_12_gram14_run32_eq : (box27136_12_gram14_run0.bind (run row27136Orientation.signs 9 0xb18771b5b175b7a475a475b354b3ba73b471)) = box27136_12_gram14_run32 := by decide +kernel

private theorem box27136_12_gram14_run : box27136_12_gram13_left.bind (run row27136Orientation.signs 41 0xb18771b5b175b7a475a475b354b3ba73b471b4a0b740b7a9b0a9b19854a7b1a575a470a4a974a1749174a074907475b38173b0737143b9a0b4a0b740b7a9b0a954a797a471a470a471947094a974a0749074) = box27136_12_gram14_run32 :=
  run_from_eq row27136Orientation.signs 32 9 0xb18771b5b175b7a475a475b354b3ba73b471b4a0b740b7a9b0a9b19854a7b1a575a470a4a974a1749174a074907475b38173b0737143b9a0b4a0b740b7a9b0a954a797a471a470a471947094a974a0749074 box27136_12_gram14_run0_eq (box27136_12_gram14_run32_eq)

def box27136_12_gram14 : Tree 12 := .close 41 0xb18771b5b175b7a475a475b354b3ba73b471b4a0b740b7a9b0a9b19854a7b1a575a470a4a974a1749174a074907475b38173b0737143b9a0b4a0b740b7a9b0a954a797a471a470a471947094a974a0749074
private theorem box27136_12_gram14_checked : box27136_12_gram14.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box27136_12_gram14_run (by decide +kernel)

private def box27136_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram13_right.bind (run row27136Orientation.signs 4 0x30a4a374a0747043))).map Grid.toRows)
private def box27136_12_gram15_run0 : Option (Grid 12) := box27136_12_gram15_run0Rows.map Grid.ofRows
private theorem box27136_12_gram15_run0_eq : (box27136_12_gram13_right.bind (run row27136Orientation.signs 4 0x30a4a374a0747043)) = box27136_12_gram15_run0 := by decide +kernel

private theorem box27136_12_gram15_run : box27136_12_gram13_right.bind (run row27136Orientation.signs 4 0x30a4a374a0747043) = box27136_12_gram15_run0 :=
  box27136_12_gram15_run0_eq

def box27136_12_gram15 : Tree 12 := .close 4 0x30a4a374a0747043
private theorem box27136_12_gram15_checked : box27136_12_gram15.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box27136_12_gram15_run (by decide +kernel)

def box27136_12_gram13 : Tree 12 := .split 13 0xb4a0b07375bab4a7b9a3b7a3b0a3ba53ba51b051b198b783b973 4 7 (-81338565350906) box27136_12_gram14 box27136_12_gram15
private theorem box27136_12_gram13_checked : box27136_12_gram13.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box27136_12_gram13_run box27136_12_gram13_left_eq box27136_12_gram13_right_eq box27136_12_gram14_checked box27136_12_gram15_checked

private def box27136_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram12_right.bind (run row27136Orientation.signs 11 0xb0a38273ba53ba51b051b198b1a5b973639493748473))).map Grid.toRows)
private def box27136_12_gram16_run0 : Option (Grid 12) := box27136_12_gram16_run0Rows.map Grid.ofRows
private theorem box27136_12_gram16_run0_eq : (box27136_12_gram12_right.bind (run row27136Orientation.signs 11 0xb0a38273ba53ba51b051b198b1a5b973639493748473)) = box27136_12_gram16_run0 := by decide +kernel

private theorem box27136_12_gram16_run : box27136_12_gram12_right.bind (run row27136Orientation.signs 11 0xb0a38273ba53ba51b051b198b1a5b973639493748473) = box27136_12_gram16_run0 :=
  box27136_12_gram16_run0_eq

private def box27136_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram16_run0 0 0 4 7 (-81338565350906) false).map Grid.toRows)
private def box27136_12_gram16_left : Option (Grid 12) := box27136_12_gram16_leftRows.map Grid.ofRows
private theorem box27136_12_gram16_left_eq : splitChild? row27136Orientation.signs box27136_12_gram16_run0 0 0 4 7 (-81338565350906) false = box27136_12_gram16_left := by decide +kernel

private def box27136_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram16_run0 0 0 4 7 (-81338565350906) true).map Grid.toRows)
private def box27136_12_gram16_right : Option (Grid 12) := box27136_12_gram16_rightRows.map Grid.ofRows
private theorem box27136_12_gram16_right_eq : splitChild? row27136Orientation.signs box27136_12_gram16_run0 0 0 4 7 (-81338565350906) true = box27136_12_gram16_right := by decide +kernel

private def box27136_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram16_left.bind (run row27136Orientation.signs 32 0xb1a5ba74ba32b732b740324032ba42a7b296a2b3ba53b4a03240b0a9b39892a742a7a274a2b3b9a03240b39842a7b296b084a274a2b392714231b9a0b4a02190b498b2969276b084a974b9a3ba537692849197819271a3419041b4a021903270b498b198927670a4a974a1749174a074b9a38173904380437692849192712190218097a471a471947094937490748473b07380737043))).map Grid.toRows)
private def box27136_12_gram17_run0 : Option (Grid 12) := box27136_12_gram17_run0Rows.map Grid.ofRows
private theorem box27136_12_gram17_run0_eq : (box27136_12_gram16_left.bind (run row27136Orientation.signs 32 0xb1a5ba74ba32b732b740324032ba42a7b296a2b3ba53b4a03240b0a9b39892a742a7a274a2b3b9a03240b39842a7b296b084a274a2b392714231b9a0b4a02190b498b2969276b084a974b9a3ba537692849197819271a3419041b4a021903270b498b198927670a4a974a1749174a074b9a38173904380437692849192712190218097a471a471947094937490748473b07380737043)) = box27136_12_gram17_run0 := by decide +kernel

private def box27136_12_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram17_run0.bind (run row27136Orientation.signs 32 0xb1a5ba74ba32b732b740324032ba42a7b296a2b3ba53b4a03240b0a9b39892a742a7a274a2b3b9a03240b39842a7b296b084a274a2b392714231b9a0b4a02190b498b2969276b084a974b9a3ba537692849197819271))).map Grid.toRows)
private def box27136_12_gram17_run32 : Option (Grid 12) := box27136_12_gram17_run32Rows.map Grid.ofRows
private theorem box27136_12_gram17_run32_eq : (box27136_12_gram17_run0.bind (run row27136Orientation.signs 32 0xb1a5ba74ba32b732b740324032ba42a7b296a2b3ba53b4a03240b0a9b39892a742a7a274a2b3b9a03240b39842a7b296b084a274a2b392714231b9a0b4a02190b498b2969276b084a974b9a3ba537692849197819271)) = box27136_12_gram17_run32 := by decide +kernel

private def box27136_12_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram17_run32.bind (run row27136Orientation.signs 11 0xb1a5ba74ba32b732b740324032ba42a7b296a2b3ba53))).map Grid.toRows)
private def box27136_12_gram17_run64 : Option (Grid 12) := box27136_12_gram17_run64Rows.map Grid.ofRows
private theorem box27136_12_gram17_run64_eq : (box27136_12_gram17_run32.bind (run row27136Orientation.signs 11 0xb1a5ba74ba32b732b740324032ba42a7b296a2b3ba53)) = box27136_12_gram17_run64 := by decide +kernel

private theorem box27136_12_gram17_run : box27136_12_gram16_left.bind (run row27136Orientation.signs 75 0xb1a5ba74ba32b732b740324032ba42a7b296a2b3ba53b4a03240b0a9b39892a742a7a274a2b3b9a03240b39842a7b296b084a274a2b392714231b9a0b4a02190b498b2969276b084a974b9a3ba537692849197819271a3419041b4a021903270b498b198927670a4a974a1749174a074b9a38173904380437692849192712190218097a471a471947094937490748473b07380737043) = box27136_12_gram17_run64 :=
  run_from_eq row27136Orientation.signs 32 43 0xb1a5ba74ba32b732b740324032ba42a7b296a2b3ba53b4a03240b0a9b39892a742a7a274a2b3b9a03240b39842a7b296b084a274a2b392714231b9a0b4a02190b498b2969276b084a974b9a3ba537692849197819271a3419041b4a021903270b498b198927670a4a974a1749174a074b9a38173904380437692849192712190218097a471a471947094937490748473b07380737043 box27136_12_gram17_run0_eq (run_from_eq row27136Orientation.signs 32 11 0xb1a5ba74ba32b732b740324032ba42a7b296a2b3ba53b4a03240b0a9b39892a742a7a274a2b3b9a03240b39842a7b296b084a274a2b392714231b9a0b4a02190b498b2969276b084a974b9a3ba537692849197819271 box27136_12_gram17_run32_eq (box27136_12_gram17_run64_eq))

def box27136_12_gram17 : Tree 12 := .close 75 0xb1a5ba74ba32b732b740324032ba42a7b296a2b3ba53b4a03240b0a9b39892a742a7a274a2b3b9a03240b39842a7b296b084a274a2b392714231b9a0b4a02190b498b2969276b084a974b9a3ba537692849197819271a3419041b4a021903270b498b198927670a4a974a1749174a074b9a38173904380437692849192712190218097a471a471947094937490748473b07380737043
private theorem box27136_12_gram17_checked : box27136_12_gram17.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box27136_12_gram17_run (by decide +kernel)

private def box27136_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram16_right.bind (run row27136Orientation.signs 6 0x21809174b9a38043849171a4))).map Grid.toRows)
private def box27136_12_gram18_run0 : Option (Grid 12) := box27136_12_gram18_run0Rows.map Grid.ofRows
private theorem box27136_12_gram18_run0_eq : (box27136_12_gram16_right.bind (run row27136Orientation.signs 6 0x21809174b9a38043849171a4)) = box27136_12_gram18_run0 := by decide +kernel

private theorem box27136_12_gram18_run : box27136_12_gram16_right.bind (run row27136Orientation.signs 6 0x21809174b9a38043849171a4) = box27136_12_gram18_run0 :=
  box27136_12_gram18_run0_eq

private def box27136_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram18_run0 0 0 3 7 (114061023328989) false).map Grid.toRows)
private def box27136_12_gram18_left : Option (Grid 12) := box27136_12_gram18_leftRows.map Grid.ofRows
private theorem box27136_12_gram18_left_eq : splitChild? row27136Orientation.signs box27136_12_gram18_run0 0 0 3 7 (114061023328989) false = box27136_12_gram18_left := by decide +kernel

private def box27136_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram18_run0 0 0 3 7 (114061023328989) true).map Grid.toRows)
private def box27136_12_gram18_right : Option (Grid 12) := box27136_12_gram18_rightRows.map Grid.ofRows
private theorem box27136_12_gram18_right_eq : splitChild? row27136Orientation.signs box27136_12_gram18_run0 0 0 3 7 (114061023328989) true = box27136_12_gram18_right := by decide +kernel

private def box27136_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram18_left.bind (run row27136Orientation.signs 13 0xa873a8b1ba51a841a340b198b1a5a174a0748473817371437043))).map Grid.toRows)
private def box27136_12_gram19_run0 : Option (Grid 12) := box27136_12_gram19_run0Rows.map Grid.ofRows
private theorem box27136_12_gram19_run0_eq : (box27136_12_gram18_left.bind (run row27136Orientation.signs 13 0xa873a8b1ba51a841a340b198b1a5a174a0748473817371437043)) = box27136_12_gram19_run0 := by decide +kernel

private theorem box27136_12_gram19_run : box27136_12_gram18_left.bind (run row27136Orientation.signs 13 0xa873a8b1ba51a841a340b198b1a5a174a0748473817371437043) = box27136_12_gram19_run0 :=
  box27136_12_gram19_run0_eq

def box27136_12_gram19 : Tree 12 := .close 13 0xa873a8b1ba51a841a340b198b1a5a174a0748473817371437043
private theorem box27136_12_gram19_checked : box27136_12_gram19.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box27136_12_gram19_run (by decide +kernel)

private def box27136_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram18_right.bind (run row27136Orientation.signs 29 0x9276a6b376929271b4a0219063a99074a6b39271219063a9b498a69761b570a4a974ba53904384919781a341a041b1989374a174b78381737143))).map Grid.toRows)
private def box27136_12_gram20_run0 : Option (Grid 12) := box27136_12_gram20_run0Rows.map Grid.ofRows
private theorem box27136_12_gram20_run0_eq : (box27136_12_gram18_right.bind (run row27136Orientation.signs 29 0x9276a6b376929271b4a0219063a99074a6b39271219063a9b498a69761b570a4a974ba53904384919781a341a041b1989374a174b78381737143)) = box27136_12_gram20_run0 := by decide +kernel

private theorem box27136_12_gram20_run : box27136_12_gram18_right.bind (run row27136Orientation.signs 29 0x9276a6b376929271b4a0219063a99074a6b39271219063a9b498a69761b570a4a974ba53904384919781a341a041b1989374a174b78381737143) = box27136_12_gram20_run0 :=
  box27136_12_gram20_run0_eq

private def box27136_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram20_run0 0 0 4 7 (-75863524964261) false).map Grid.toRows)
private def box27136_12_gram20_left : Option (Grid 12) := box27136_12_gram20_leftRows.map Grid.ofRows
private theorem box27136_12_gram20_left_eq : splitChild? row27136Orientation.signs box27136_12_gram20_run0 0 0 4 7 (-75863524964261) false = box27136_12_gram20_left := by decide +kernel

private def box27136_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram20_run0 0 0 4 7 (-75863524964261) true).map Grid.toRows)
private def box27136_12_gram20_right : Option (Grid 12) := box27136_12_gram20_rightRows.map Grid.ofRows
private theorem box27136_12_gram20_right_eq : splitChild? row27136Orientation.signs box27136_12_gram20_run0 0 0 4 7 (-75863524964261) true = box27136_12_gram20_right := by decide +kernel

private def box27136_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram20_left.bind (run row27136Orientation.signs 32 0x6094907464b363726072976270629271762161b021b0b4a0327090ba76a9b3a963a9b0a960a9b498b398b198a69764976197b296b1a570a4b084a974a074a6b381738043704376926072849197819271ba51a3417041b9a0b4a0219063a9b498b198a697b1a571a4a9749374a1749174907484738173b07371437043))).map Grid.toRows)
private def box27136_12_gram21_run0 : Option (Grid 12) := box27136_12_gram21_run0Rows.map Grid.ofRows
private theorem box27136_12_gram21_run0_eq : (box27136_12_gram20_left.bind (run row27136Orientation.signs 32 0x6094907464b363726072976270629271762161b021b0b4a0327090ba76a9b3a963a9b0a960a9b498b398b198a69764976197b296b1a570a4b084a974a074a6b381738043704376926072849197819271ba51a3417041b9a0b4a0219063a9b498b198a697b1a571a4a9749374a1749174907484738173b07371437043)) = box27136_12_gram21_run0 := by decide +kernel

private def box27136_12_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram21_run0.bind (run row27136Orientation.signs 30 0x6094907464b363726072976270629271762161b021b0b4a0327090ba76a9b3a963a9b0a960a9b498b398b198a69764976197b296b1a570a4b084a974))).map Grid.toRows)
private def box27136_12_gram21_run32 : Option (Grid 12) := box27136_12_gram21_run32Rows.map Grid.ofRows
private theorem box27136_12_gram21_run32_eq : (box27136_12_gram21_run0.bind (run row27136Orientation.signs 30 0x6094907464b363726072976270629271762161b021b0b4a0327090ba76a9b3a963a9b0a960a9b498b398b198a69764976197b296b1a570a4b084a974)) = box27136_12_gram21_run32 := by decide +kernel

private theorem box27136_12_gram21_run : box27136_12_gram20_left.bind (run row27136Orientation.signs 62 0x6094907464b363726072976270629271762161b021b0b4a0327090ba76a9b3a963a9b0a960a9b498b398b198a69764976197b296b1a570a4b084a974a074a6b381738043704376926072849197819271ba51a3417041b9a0b4a0219063a9b498b198a697b1a571a4a9749374a1749174907484738173b07371437043) = box27136_12_gram21_run32 :=
  run_from_eq row27136Orientation.signs 32 30 0x6094907464b363726072976270629271762161b021b0b4a0327090ba76a9b3a963a9b0a960a9b498b398b198a69764976197b296b1a570a4b084a974a074a6b381738043704376926072849197819271ba51a3417041b9a0b4a0219063a9b498b198a697b1a571a4a9749374a1749174907484738173b07371437043 box27136_12_gram21_run0_eq (box27136_12_gram21_run32_eq)

def box27136_12_gram21 : Tree 12 := .close 62 0x6094907464b363726072976270629271762161b021b0b4a0327090ba76a9b3a963a9b0a960a9b498b398b198a69764976197b296b1a570a4b084a974a074a6b381738043704376926072849197819271ba51a3417041b9a0b4a0219063a9b498b198a697b1a571a4a9749374a1749174907484738173b07371437043
private theorem box27136_12_gram21_checked : box27136_12_gram21.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box27136_12_gram21_run (by decide +kernel)

private def box27136_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram20_right.bind (run row27136Orientation.signs 13 0xba51ba40b498b198b1a5b084a174a07484738173807371437043))).map Grid.toRows)
private def box27136_12_gram22_run0 : Option (Grid 12) := box27136_12_gram22_run0Rows.map Grid.ofRows
private theorem box27136_12_gram22_run0_eq : (box27136_12_gram20_right.bind (run row27136Orientation.signs 13 0xba51ba40b498b198b1a5b084a174a07484738173807371437043)) = box27136_12_gram22_run0 := by decide +kernel

private theorem box27136_12_gram22_run : box27136_12_gram20_right.bind (run row27136Orientation.signs 13 0xba51ba40b498b198b1a5b084a174a07484738173807371437043) = box27136_12_gram22_run0 :=
  box27136_12_gram22_run0_eq

def box27136_12_gram22 : Tree 12 := .close 13 0xba51ba40b498b198b1a5b084a174a07484738173807371437043
private theorem box27136_12_gram22_checked : box27136_12_gram22.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box27136_12_gram22_run (by decide +kernel)

def box27136_12_gram20 : Tree 12 := .split 29 0x9276a6b376929271b4a0219063a99074a6b39271219063a9b498a69761b570a4a974ba53904384919781a341a041b1989374a174b78381737143 4 7 (-75863524964261) box27136_12_gram21 box27136_12_gram22
private theorem box27136_12_gram20_checked : box27136_12_gram20.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box27136_12_gram20_run box27136_12_gram20_left_eq box27136_12_gram20_right_eq box27136_12_gram21_checked box27136_12_gram22_checked

def box27136_12_gram18 : Tree 12 := .split 6 0x21809174b9a38043849171a4 3 7 (114061023328989) box27136_12_gram19 box27136_12_gram20
private theorem box27136_12_gram18_checked : box27136_12_gram18.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box27136_12_gram18_run box27136_12_gram18_left_eq box27136_12_gram18_right_eq box27136_12_gram19_checked box27136_12_gram20_checked

def box27136_12_gram16 : Tree 12 := .split 11 0xb0a38273ba53ba51b051b198b1a5b973639493748473 4 7 (-81338565350906) box27136_12_gram17 box27136_12_gram18
private theorem box27136_12_gram16_checked : box27136_12_gram16.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box27136_12_gram16_run box27136_12_gram16_left_eq box27136_12_gram16_right_eq box27136_12_gram17_checked box27136_12_gram18_checked

def box27136_12_gram12 : Tree 12 := .split 5 0x70a4a041a174a194a974 3 7 (108500462940774) box27136_12_gram13 box27136_12_gram16
private theorem box27136_12_gram12_checked : box27136_12_gram12.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box27136_12_gram12_run box27136_12_gram12_left_eq box27136_12_gram12_right_eq box27136_12_gram13_checked box27136_12_gram16_checked

def box27136_12_gram10 : Tree 12 := .split 2 0x90439374 4 7 (-92288646124195) box27136_12_gram11 box27136_12_gram12
private theorem box27136_12_gram10_checked : box27136_12_gram10.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box27136_12_gram10_run box27136_12_gram10_left_eq box27136_12_gram10_right_eq box27136_12_gram11_checked box27136_12_gram12_checked

def box27136_12_gram8 : Tree 12 := .split 6 0x649771a4a19471947094a974 3 7 (97379342164345) box27136_12_gram9 box27136_12_gram10
private theorem box27136_12_gram8_checked : box27136_12_gram8.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box27136_12_gram8_run box27136_12_gram8_left_eq box27136_12_gram8_right_eq box27136_12_gram9_checked box27136_12_gram10_checked

private theorem box27136_12_gram23_run : box27136_12_gram7_right.bind (run row27136Orientation.signs 0 0x0) = box27136_12_gram7_right :=
  run_from_zero row27136Orientation.signs 0 box27136_12_gram7_right

private def box27136_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram7_right 0 0 3 7 (97379342164345) false).map Grid.toRows)
private def box27136_12_gram23_left : Option (Grid 12) := box27136_12_gram23_leftRows.map Grid.ofRows
private theorem box27136_12_gram23_left_eq : splitChild? row27136Orientation.signs box27136_12_gram7_right 0 0 3 7 (97379342164345) false = box27136_12_gram23_left := by decide +kernel

private def box27136_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram7_right 0 0 3 7 (97379342164345) true).map Grid.toRows)
private def box27136_12_gram23_right : Option (Grid 12) := box27136_12_gram23_rightRows.map Grid.ofRows
private theorem box27136_12_gram23_right_eq : splitChild? row27136Orientation.signs box27136_12_gram7_right 0 0 3 7 (97379342164345) true = box27136_12_gram23_right := by decide +kernel

private def box27136_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram23_left.bind (run row27136Orientation.signs 32 0x70a4a043a372743032a7a273a0727032a280a87082303210a073807370322130321080432130321084738271218084703270a08782738073704370313210219771437183))).map Grid.toRows)
private def box27136_12_gram24_run0 : Option (Grid 12) := box27136_12_gram24_run0Rows.map Grid.ofRows
private theorem box27136_12_gram24_run0_eq : (box27136_12_gram23_left.bind (run row27136Orientation.signs 32 0x70a4a043a372743032a7a273a0727032a280a87082303210a073807370322130321080432130321084738271218084703270a08782738073704370313210219771437183)) = box27136_12_gram24_run0 := by decide +kernel

private def box27136_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram24_run0.bind (run row27136Orientation.signs 2 0x70a4a043))).map Grid.toRows)
private def box27136_12_gram24_run32 : Option (Grid 12) := box27136_12_gram24_run32Rows.map Grid.ofRows
private theorem box27136_12_gram24_run32_eq : (box27136_12_gram24_run0.bind (run row27136Orientation.signs 2 0x70a4a043)) = box27136_12_gram24_run32 := by decide +kernel

private theorem box27136_12_gram24_run : box27136_12_gram23_left.bind (run row27136Orientation.signs 34 0x70a4a043a372743032a7a273a0727032a280a87082303210a073807370322130321080432130321084738271218084703270a08782738073704370313210219771437183) = box27136_12_gram24_run32 :=
  run_from_eq row27136Orientation.signs 32 2 0x70a4a043a372743032a7a273a0727032a280a87082303210a073807370322130321080432130321084738271218084703270a08782738073704370313210219771437183 box27136_12_gram24_run0_eq (box27136_12_gram24_run32_eq)

def box27136_12_gram24 : Tree 12 := .close 34 0x70a4a043a372743032a7a273a0727032a280a87082303210a073807370322130321080432130321084738271218084703270a08782738073704370313210219771437183
private theorem box27136_12_gram24_checked : box27136_12_gram24.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram23_left = true :=
  Tree.checkToFrom_close_eq box27136_12_gram24_run (by decide +kernel)

private def box27136_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram23_right.bind (run row27136Orientation.signs 1 0x8273))).map Grid.toRows)
private def box27136_12_gram25_run0 : Option (Grid 12) := box27136_12_gram25_run0Rows.map Grid.ofRows
private theorem box27136_12_gram25_run0_eq : (box27136_12_gram23_right.bind (run row27136Orientation.signs 1 0x8273)) = box27136_12_gram25_run0 := by decide +kernel

private theorem box27136_12_gram25_run : box27136_12_gram23_right.bind (run row27136Orientation.signs 1 0x8273) = box27136_12_gram25_run0 :=
  box27136_12_gram25_run0_eq

private def box27136_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram25_run0 0 0 4 7 (-48488323031037) false).map Grid.toRows)
private def box27136_12_gram25_left : Option (Grid 12) := box27136_12_gram25_leftRows.map Grid.ofRows
private theorem box27136_12_gram25_left_eq : splitChild? row27136Orientation.signs box27136_12_gram25_run0 0 0 4 7 (-48488323031037) false = box27136_12_gram25_left := by decide +kernel

private def box27136_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram25_run0 0 0 4 7 (-48488323031037) true).map Grid.toRows)
private def box27136_12_gram25_right : Option (Grid 12) := box27136_12_gram25_rightRows.map Grid.ofRows
private theorem box27136_12_gram25_right_eq : splitChild? row27136Orientation.signs box27136_12_gram25_run0 0 0 4 7 (-48488323031037) true = box27136_12_gram25_right := by decide +kernel

private def box27136_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram25_left.bind (run row27136Orientation.signs 4 0x71a4a1947194a974))).map Grid.toRows)
private def box27136_12_gram26_run0 : Option (Grid 12) := box27136_12_gram26_run0Rows.map Grid.ofRows
private theorem box27136_12_gram26_run0_eq : (box27136_12_gram25_left.bind (run row27136Orientation.signs 4 0x71a4a1947194a974)) = box27136_12_gram26_run0 := by decide +kernel

private theorem box27136_12_gram26_run : box27136_12_gram25_left.bind (run row27136Orientation.signs 4 0x71a4a1947194a974) = box27136_12_gram26_run0 :=
  box27136_12_gram26_run0_eq

private def box27136_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram26_run0 0 0 3 7 (108500462940774) false).map Grid.toRows)
private def box27136_12_gram26_left : Option (Grid 12) := box27136_12_gram26_leftRows.map Grid.ofRows
private theorem box27136_12_gram26_left_eq : splitChild? row27136Orientation.signs box27136_12_gram26_run0 0 0 3 7 (108500462940774) false = box27136_12_gram26_left := by decide +kernel

private def box27136_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram26_run0 0 0 3 7 (108500462940774) true).map Grid.toRows)
private def box27136_12_gram26_right : Option (Grid 12) := box27136_12_gram26_rightRows.map Grid.ofRows
private theorem box27136_12_gram26_right_eq : splitChild? row27136Orientation.signs box27136_12_gram26_run0 0 0 3 7 (108500462940774) true = box27136_12_gram26_right := by decide +kernel

private def box27136_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram26_left.bind (run row27136Orientation.signs 6 0xa09790a4a074a07370437031))).map Grid.toRows)
private def box27136_12_gram27_run0 : Option (Grid 12) := box27136_12_gram27_run0Rows.map Grid.ofRows
private theorem box27136_12_gram27_run0_eq : (box27136_12_gram26_left.bind (run row27136Orientation.signs 6 0xa09790a4a074a07370437031)) = box27136_12_gram27_run0 := by decide +kernel

private theorem box27136_12_gram27_run : box27136_12_gram26_left.bind (run row27136Orientation.signs 6 0xa09790a4a074a07370437031) = box27136_12_gram27_run0 :=
  box27136_12_gram27_run0_eq

def box27136_12_gram27 : Tree 12 := .close 6 0xa09790a4a074a07370437031
private theorem box27136_12_gram27_checked : box27136_12_gram27.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box27136_12_gram27_run (by decide +kernel)

private def box27136_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram26_right.bind (run row27136Orientation.signs 27 0xa1b5ba40b0a4a074a041a174b043b498b198a197b9a3ba539781ba51b1988143b1a5b97384738430a197b0879374b783807371437043))).map Grid.toRows)
private def box27136_12_gram28_run0 : Option (Grid 12) := box27136_12_gram28_run0Rows.map Grid.ofRows
private theorem box27136_12_gram28_run0_eq : (box27136_12_gram26_right.bind (run row27136Orientation.signs 27 0xa1b5ba40b0a4a074a041a174b043b498b198a197b9a3ba539781ba51b1988143b1a5b97384738430a197b0879374b783807371437043)) = box27136_12_gram28_run0 := by decide +kernel

private theorem box27136_12_gram28_run : box27136_12_gram26_right.bind (run row27136Orientation.signs 27 0xa1b5ba40b0a4a074a041a174b043b498b198a197b9a3ba539781ba51b1988143b1a5b97384738430a197b0879374b783807371437043) = box27136_12_gram28_run0 :=
  box27136_12_gram28_run0_eq

def box27136_12_gram28 : Tree 12 := .close 27 0xa1b5ba40b0a4a074a041a174b043b498b198a197b9a3ba539781ba51b1988143b1a5b97384738430a197b0879374b783807371437043
private theorem box27136_12_gram28_checked : box27136_12_gram28.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box27136_12_gram28_run (by decide +kernel)

def box27136_12_gram26 : Tree 12 := .split 4 0x71a4a1947194a974 3 7 (108500462940774) box27136_12_gram27 box27136_12_gram28
private theorem box27136_12_gram26_checked : box27136_12_gram26.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box27136_12_gram26_run box27136_12_gram26_left_eq box27136_12_gram26_right_eq box27136_12_gram27_checked box27136_12_gram28_checked

private def box27136_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram25_right.bind (run row27136Orientation.signs 32 0x97b8b7a8b39852a76497b4969076639493749074607465b352b3b9a3b783b4737563ba537642703242714231a870647032709340713021306320321097b8b7a8b3986497b296907671a56394607465b3b9a3b7838073ba53a07276427032928142717541423154219321a87064703270714082307130213063203210b39854a752a76497927663949174607454b352b3b9a38073ba53764270324271754142319321647032707140713021303210b39854a752a76497b29692769174607454b3b9a3ba53a072764270324271754142319321647032707140713021303210b398649792769174607454b3b9a3b473ba5376427032b781427142319321647032707140713021303210b7a8b398b1986497927691746074b9a3ba5376927032928182719321a8706470327071408230713021303210b3989276917490746074b9a3ba537692a072703292819321647032707140823021303210b3989276a27491746074b9a3ba537692b48270329281423193213270714082302130321070322130321081438043ba5121303210b498b198b97384738271a041218084703270a974a8749374a1749174807371437043))).map Grid.toRows)
private def box27136_12_gram29_run0 : Option (Grid 12) := box27136_12_gram29_run0Rows.map Grid.ofRows
private theorem box27136_12_gram29_run0_eq : (box27136_12_gram25_right.bind (run row27136Orientation.signs 32 0x97b8b7a8b39852a76497b4969076639493749074607465b352b3b9a3b783b4737563ba537642703242714231a870647032709340713021306320321097b8b7a8b3986497b296907671a56394607465b3b9a3b7838073ba53a07276427032928142717541423154219321a87064703270714082307130213063203210b39854a752a76497927663949174607454b352b3b9a38073ba53764270324271754142319321647032707140713021303210b39854a752a76497b29692769174607454b3b9a3ba53a072764270324271754142319321647032707140713021303210b398649792769174607454b3b9a3b473ba5376427032b781427142319321647032707140713021303210b7a8b398b1986497927691746074b9a3ba5376927032928182719321a8706470327071408230713021303210b3989276917490746074b9a3ba537692a072703292819321647032707140823021303210b3989276a27491746074b9a3ba537692b48270329281423193213270714082302130321070322130321081438043ba5121303210b498b198b97384738271a041218084703270a974a8749374a1749174807371437043)) = box27136_12_gram29_run0 := by decide +kernel

private def box27136_12_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram29_run0.bind (run row27136Orientation.signs 32 0x97b8b7a8b39852a76497b4969076639493749074607465b352b3b9a3b783b4737563ba537642703242714231a870647032709340713021306320321097b8b7a8b3986497b296907671a56394607465b3b9a3b7838073ba53a07276427032928142717541423154219321a87064703270714082307130213063203210b39854a752a76497927663949174607454b352b3b9a38073ba53764270324271754142319321647032707140713021303210b39854a752a76497b29692769174607454b3b9a3ba53a072764270324271754142319321647032707140713021303210b398649792769174607454b3b9a3b473ba5376427032b781427142319321647032707140713021303210b7a8b398b1986497927691746074b9a3ba5376927032928182719321a8706470327071408230713021303210b3989276917490746074b9a3ba537692a072703292819321647032707140823021303210b3989276a27491746074b9a3ba537692b48270329281))).map Grid.toRows)
private def box27136_12_gram29_run32 : Option (Grid 12) := box27136_12_gram29_run32Rows.map Grid.ofRows
private theorem box27136_12_gram29_run32_eq : (box27136_12_gram29_run0.bind (run row27136Orientation.signs 32 0x97b8b7a8b39852a76497b4969076639493749074607465b352b3b9a3b783b4737563ba537642703242714231a870647032709340713021306320321097b8b7a8b3986497b296907671a56394607465b3b9a3b7838073ba53a07276427032928142717541423154219321a87064703270714082307130213063203210b39854a752a76497927663949174607454b352b3b9a38073ba53764270324271754142319321647032707140713021303210b39854a752a76497b29692769174607454b3b9a3ba53a072764270324271754142319321647032707140713021303210b398649792769174607454b3b9a3b473ba5376427032b781427142319321647032707140713021303210b7a8b398b1986497927691746074b9a3ba5376927032928182719321a8706470327071408230713021303210b3989276917490746074b9a3ba537692a072703292819321647032707140823021303210b3989276a27491746074b9a3ba537692b48270329281)) = box27136_12_gram29_run32 := by decide +kernel

private def box27136_12_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram29_run32.bind (run row27136Orientation.signs 32 0x97b8b7a8b39852a76497b4969076639493749074607465b352b3b9a3b783b4737563ba537642703242714231a870647032709340713021306320321097b8b7a8b3986497b296907671a56394607465b3b9a3b7838073ba53a07276427032928142717541423154219321a87064703270714082307130213063203210b39854a752a76497927663949174607454b352b3b9a38073ba53764270324271754142319321647032707140713021303210b39854a752a76497b29692769174607454b3b9a3ba53a072764270324271754142319321647032707140713021303210b398649792769174607454b3b9a3b473ba5376427032b781427142319321647032707140713021303210b7a8b398b1986497927691746074b9a3ba5376927032928182719321a8706470327071408230))).map Grid.toRows)
private def box27136_12_gram29_run64 : Option (Grid 12) := box27136_12_gram29_run64Rows.map Grid.ofRows
private theorem box27136_12_gram29_run64_eq : (box27136_12_gram29_run32.bind (run row27136Orientation.signs 32 0x97b8b7a8b39852a76497b4969076639493749074607465b352b3b9a3b783b4737563ba537642703242714231a870647032709340713021306320321097b8b7a8b3986497b296907671a56394607465b3b9a3b7838073ba53a07276427032928142717541423154219321a87064703270714082307130213063203210b39854a752a76497927663949174607454b352b3b9a38073ba53764270324271754142319321647032707140713021303210b39854a752a76497b29692769174607454b3b9a3ba53a072764270324271754142319321647032707140713021303210b398649792769174607454b3b9a3b473ba5376427032b781427142319321647032707140713021303210b7a8b398b1986497927691746074b9a3ba5376927032928182719321a8706470327071408230)) = box27136_12_gram29_run64 := by decide +kernel

private def box27136_12_gram29_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram29_run64.bind (run row27136Orientation.signs 32 0x97b8b7a8b39852a76497b4969076639493749074607465b352b3b9a3b783b4737563ba537642703242714231a870647032709340713021306320321097b8b7a8b3986497b296907671a56394607465b3b9a3b7838073ba53a07276427032928142717541423154219321a87064703270714082307130213063203210b39854a752a76497927663949174607454b352b3b9a38073ba53764270324271754142319321647032707140713021303210b39854a752a76497b29692769174607454b3b9a3ba53a072764270324271754142319321647032707140713021303210b398649792769174607454b3b9a3b473))).map Grid.toRows)
private def box27136_12_gram29_run96 : Option (Grid 12) := box27136_12_gram29_run96Rows.map Grid.ofRows
private theorem box27136_12_gram29_run96_eq : (box27136_12_gram29_run64.bind (run row27136Orientation.signs 32 0x97b8b7a8b39852a76497b4969076639493749074607465b352b3b9a3b783b4737563ba537642703242714231a870647032709340713021306320321097b8b7a8b3986497b296907671a56394607465b3b9a3b7838073ba53a07276427032928142717541423154219321a87064703270714082307130213063203210b39854a752a76497927663949174607454b352b3b9a38073ba53764270324271754142319321647032707140713021303210b39854a752a76497b29692769174607454b3b9a3ba53a072764270324271754142319321647032707140713021303210b398649792769174607454b3b9a3b473)) = box27136_12_gram29_run96 := by decide +kernel

private def box27136_12_gram29_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram29_run96.bind (run row27136Orientation.signs 32 0x97b8b7a8b39852a76497b4969076639493749074607465b352b3b9a3b783b4737563ba537642703242714231a870647032709340713021306320321097b8b7a8b3986497b296907671a56394607465b3b9a3b7838073ba53a07276427032928142717541423154219321a87064703270714082307130213063203210b39854a752a76497927663949174607454b352b3b9a38073ba53764270324271754142319321647032707140713021303210))).map Grid.toRows)
private def box27136_12_gram29_run128 : Option (Grid 12) := box27136_12_gram29_run128Rows.map Grid.ofRows
private theorem box27136_12_gram29_run128_eq : (box27136_12_gram29_run96.bind (run row27136Orientation.signs 32 0x97b8b7a8b39852a76497b4969076639493749074607465b352b3b9a3b783b4737563ba537642703242714231a870647032709340713021306320321097b8b7a8b3986497b296907671a56394607465b3b9a3b7838073ba53a07276427032928142717541423154219321a87064703270714082307130213063203210b39854a752a76497927663949174607454b352b3b9a38073ba53764270324271754142319321647032707140713021303210)) = box27136_12_gram29_run128 := by decide +kernel

private def box27136_12_gram29_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram29_run128.bind (run row27136Orientation.signs 32 0x97b8b7a8b39852a76497b4969076639493749074607465b352b3b9a3b783b4737563ba537642703242714231a870647032709340713021306320321097b8b7a8b3986497b296907671a56394607465b3b9a3b7838073ba53a07276427032928142717541423154219321a8706470))).map Grid.toRows)
private def box27136_12_gram29_run160 : Option (Grid 12) := box27136_12_gram29_run160Rows.map Grid.ofRows
private theorem box27136_12_gram29_run160_eq : (box27136_12_gram29_run128.bind (run row27136Orientation.signs 32 0x97b8b7a8b39852a76497b4969076639493749074607465b352b3b9a3b783b4737563ba537642703242714231a870647032709340713021306320321097b8b7a8b3986497b296907671a56394607465b3b9a3b7838073ba53a07276427032928142717541423154219321a8706470)) = box27136_12_gram29_run160 := by decide +kernel

private def box27136_12_gram29_run192Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram29_run160.bind (run row27136Orientation.signs 23 0x97b8b7a8b39852a76497b4969076639493749074607465b352b3b9a3b783b4737563ba537642703242714231a870))).map Grid.toRows)
private def box27136_12_gram29_run192 : Option (Grid 12) := box27136_12_gram29_run192Rows.map Grid.ofRows
private theorem box27136_12_gram29_run192_eq : (box27136_12_gram29_run160.bind (run row27136Orientation.signs 23 0x97b8b7a8b39852a76497b4969076639493749074607465b352b3b9a3b783b4737563ba537642703242714231a870)) = box27136_12_gram29_run192 := by decide +kernel

private theorem box27136_12_gram29_run : box27136_12_gram25_right.bind (run row27136Orientation.signs 215 0x97b8b7a8b39852a76497b4969076639493749074607465b352b3b9a3b783b4737563ba537642703242714231a870647032709340713021306320321097b8b7a8b3986497b296907671a56394607465b3b9a3b7838073ba53a07276427032928142717541423154219321a87064703270714082307130213063203210b39854a752a76497927663949174607454b352b3b9a38073ba53764270324271754142319321647032707140713021303210b39854a752a76497b29692769174607454b3b9a3ba53a072764270324271754142319321647032707140713021303210b398649792769174607454b3b9a3b473ba5376427032b781427142319321647032707140713021303210b7a8b398b1986497927691746074b9a3ba5376927032928182719321a8706470327071408230713021303210b3989276917490746074b9a3ba537692a072703292819321647032707140823021303210b3989276a27491746074b9a3ba537692b48270329281423193213270714082302130321070322130321081438043ba5121303210b498b198b97384738271a041218084703270a974a8749374a1749174807371437043) = box27136_12_gram29_run192 :=
  run_from_eq row27136Orientation.signs 32 183 0x97b8b7a8b39852a76497b4969076639493749074607465b352b3b9a3b783b4737563ba537642703242714231a870647032709340713021306320321097b8b7a8b3986497b296907671a56394607465b3b9a3b7838073ba53a07276427032928142717541423154219321a87064703270714082307130213063203210b39854a752a76497927663949174607454b352b3b9a38073ba53764270324271754142319321647032707140713021303210b39854a752a76497b29692769174607454b3b9a3ba53a072764270324271754142319321647032707140713021303210b398649792769174607454b3b9a3b473ba5376427032b781427142319321647032707140713021303210b7a8b398b1986497927691746074b9a3ba5376927032928182719321a8706470327071408230713021303210b3989276917490746074b9a3ba537692a072703292819321647032707140823021303210b3989276a27491746074b9a3ba537692b48270329281423193213270714082302130321070322130321081438043ba5121303210b498b198b97384738271a041218084703270a974a8749374a1749174807371437043 box27136_12_gram29_run0_eq (run_from_eq row27136Orientation.signs 32 151 0x97b8b7a8b39852a76497b4969076639493749074607465b352b3b9a3b783b4737563ba537642703242714231a870647032709340713021306320321097b8b7a8b3986497b296907671a56394607465b3b9a3b7838073ba53a07276427032928142717541423154219321a87064703270714082307130213063203210b39854a752a76497927663949174607454b352b3b9a38073ba53764270324271754142319321647032707140713021303210b39854a752a76497b29692769174607454b3b9a3ba53a072764270324271754142319321647032707140713021303210b398649792769174607454b3b9a3b473ba5376427032b781427142319321647032707140713021303210b7a8b398b1986497927691746074b9a3ba5376927032928182719321a8706470327071408230713021303210b3989276917490746074b9a3ba537692a072703292819321647032707140823021303210b3989276a27491746074b9a3ba537692b48270329281 box27136_12_gram29_run32_eq (run_from_eq row27136Orientation.signs 32 119 0x97b8b7a8b39852a76497b4969076639493749074607465b352b3b9a3b783b4737563ba537642703242714231a870647032709340713021306320321097b8b7a8b3986497b296907671a56394607465b3b9a3b7838073ba53a07276427032928142717541423154219321a87064703270714082307130213063203210b39854a752a76497927663949174607454b352b3b9a38073ba53764270324271754142319321647032707140713021303210b39854a752a76497b29692769174607454b3b9a3ba53a072764270324271754142319321647032707140713021303210b398649792769174607454b3b9a3b473ba5376427032b781427142319321647032707140713021303210b7a8b398b1986497927691746074b9a3ba5376927032928182719321a8706470327071408230 box27136_12_gram29_run64_eq (run_from_eq row27136Orientation.signs 32 87 0x97b8b7a8b39852a76497b4969076639493749074607465b352b3b9a3b783b4737563ba537642703242714231a870647032709340713021306320321097b8b7a8b3986497b296907671a56394607465b3b9a3b7838073ba53a07276427032928142717541423154219321a87064703270714082307130213063203210b39854a752a76497927663949174607454b352b3b9a38073ba53764270324271754142319321647032707140713021303210b39854a752a76497b29692769174607454b3b9a3ba53a072764270324271754142319321647032707140713021303210b398649792769174607454b3b9a3b473 box27136_12_gram29_run96_eq (run_from_eq row27136Orientation.signs 32 55 0x97b8b7a8b39852a76497b4969076639493749074607465b352b3b9a3b783b4737563ba537642703242714231a870647032709340713021306320321097b8b7a8b3986497b296907671a56394607465b3b9a3b7838073ba53a07276427032928142717541423154219321a87064703270714082307130213063203210b39854a752a76497927663949174607454b352b3b9a38073ba53764270324271754142319321647032707140713021303210 box27136_12_gram29_run128_eq (run_from_eq row27136Orientation.signs 32 23 0x97b8b7a8b39852a76497b4969076639493749074607465b352b3b9a3b783b4737563ba537642703242714231a870647032709340713021306320321097b8b7a8b3986497b296907671a56394607465b3b9a3b7838073ba53a07276427032928142717541423154219321a8706470 box27136_12_gram29_run160_eq (box27136_12_gram29_run192_eq))))))

private def box27136_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram29_run192 0 0 3 7 (108500462940774) false).map Grid.toRows)
private def box27136_12_gram29_left : Option (Grid 12) := box27136_12_gram29_leftRows.map Grid.ofRows
private theorem box27136_12_gram29_left_eq : splitChild? row27136Orientation.signs box27136_12_gram29_run192 0 0 3 7 (108500462940774) false = box27136_12_gram29_left := by decide +kernel

private def box27136_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram29_run192 0 0 3 7 (108500462940774) true).map Grid.toRows)
private def box27136_12_gram29_right : Option (Grid 12) := box27136_12_gram29_rightRows.map Grid.ofRows
private theorem box27136_12_gram29_right_eq : splitChild? row27136Orientation.signs box27136_12_gram29_run192 0 0 3 7 (108500462940774) true = box27136_12_gram29_right := by decide +kernel

private def box27136_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram29_left.bind (run row27136Orientation.signs 10 0x2096927690769074607497437043763293407430))).map Grid.toRows)
private def box27136_12_gram30_run0 : Option (Grid 12) := box27136_12_gram30_run0Rows.map Grid.ofRows
private theorem box27136_12_gram30_run0_eq : (box27136_12_gram29_left.bind (run row27136Orientation.signs 10 0x2096927690769074607497437043763293407430)) = box27136_12_gram30_run0 := by decide +kernel

private theorem box27136_12_gram30_run : box27136_12_gram29_left.bind (run row27136Orientation.signs 10 0x2096927690769074607497437043763293407430) = box27136_12_gram30_run0 :=
  box27136_12_gram30_run0_eq

def box27136_12_gram30 : Tree 12 := .close 10 0x2096927690769074607497437043763293407430
private theorem box27136_12_gram30_checked : box27136_12_gram30.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram29_left = true :=
  Tree.checkToFrom_close_eq box27136_12_gram30_run (by decide +kernel)

private def box27136_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram29_right.bind (run row27136Orientation.signs 32 0x217671a5a19576a4a97491746174a9b3a6b395b3b9a3978374837563ba53a692a372a642763265329281957195215321849064703270a94097409340a14091407130213063203210a9b895b8b39852a7649792769076a1b571b5639493749074607465b3a2b352b3b9a342838473827380737563b263ba53b743b1438143a0727632703282718521532184906470327097409340213063203210))).map Grid.toRows)
private def box27136_12_gram31_run0 : Option (Grid 12) := box27136_12_gram31_run0Rows.map Grid.ofRows
private theorem box27136_12_gram31_run0_eq : (box27136_12_gram29_right.bind (run row27136Orientation.signs 32 0x217671a5a19576a4a97491746174a9b3a6b395b3b9a3978374837563ba53a692a372a642763265329281957195215321849064703270a94097409340a14091407130213063203210a9b895b8b39852a7649792769076a1b571b5639493749074607465b3a2b352b3b9a342838473827380737563b263ba53b743b1438143a0727632703282718521532184906470327097409340213063203210)) = box27136_12_gram31_run0 := by decide +kernel

private def box27136_12_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram31_run0.bind (run row27136Orientation.signs 32 0x217671a5a19576a4a97491746174a9b3a6b395b3b9a3978374837563ba53a692a372a642763265329281957195215321849064703270a94097409340a14091407130213063203210a9b895b8b39852a7649792769076a1b571b5))).map Grid.toRows)
private def box27136_12_gram31_run32 : Option (Grid 12) := box27136_12_gram31_run32Rows.map Grid.ofRows
private theorem box27136_12_gram31_run32_eq : (box27136_12_gram31_run0.bind (run row27136Orientation.signs 32 0x217671a5a19576a4a97491746174a9b3a6b395b3b9a3978374837563ba53a692a372a642763265329281957195215321849064703270a94097409340a14091407130213063203210a9b895b8b39852a7649792769076a1b571b5)) = box27136_12_gram31_run32 := by decide +kernel

private def box27136_12_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram31_run32.bind (run row27136Orientation.signs 13 0x217671a5a19576a4a97491746174a9b3a6b395b3b9a397837483))).map Grid.toRows)
private def box27136_12_gram31_run64 : Option (Grid 12) := box27136_12_gram31_run64Rows.map Grid.ofRows
private theorem box27136_12_gram31_run64_eq : (box27136_12_gram31_run32.bind (run row27136Orientation.signs 13 0x217671a5a19576a4a97491746174a9b3a6b395b3b9a397837483)) = box27136_12_gram31_run64 := by decide +kernel

private theorem box27136_12_gram31_run : box27136_12_gram29_right.bind (run row27136Orientation.signs 77 0x217671a5a19576a4a97491746174a9b3a6b395b3b9a3978374837563ba53a692a372a642763265329281957195215321849064703270a94097409340a14091407130213063203210a9b895b8b39852a7649792769076a1b571b5639493749074607465b3a2b352b3b9a342838473827380737563b263ba53b743b1438143a0727632703282718521532184906470327097409340213063203210) = box27136_12_gram31_run64 :=
  run_from_eq row27136Orientation.signs 32 45 0x217671a5a19576a4a97491746174a9b3a6b395b3b9a3978374837563ba53a692a372a642763265329281957195215321849064703270a94097409340a14091407130213063203210a9b895b8b39852a7649792769076a1b571b5639493749074607465b3a2b352b3b9a342838473827380737563b263ba53b743b1438143a0727632703282718521532184906470327097409340213063203210 box27136_12_gram31_run0_eq (run_from_eq row27136Orientation.signs 32 13 0x217671a5a19576a4a97491746174a9b3a6b395b3b9a3978374837563ba53a692a372a642763265329281957195215321849064703270a94097409340a14091407130213063203210a9b895b8b39852a7649792769076a1b571b5 box27136_12_gram31_run32_eq (box27136_12_gram31_run64_eq))

def box27136_12_gram31 : Tree 12 := .close 77 0x217671a5a19576a4a97491746174a9b3a6b395b3b9a3978374837563ba53a692a372a642763265329281957195215321849064703270a94097409340a14091407130213063203210a9b895b8b39852a7649792769076a1b571b5639493749074607465b3a2b352b3b9a342838473827380737563b263ba53b743b1438143a0727632703282718521532184906470327097409340213063203210
private theorem box27136_12_gram31_checked : box27136_12_gram31.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box27136_12_gram31_run (by decide +kernel)

def box27136_12_gram29 : Tree 12 := .split 215 0x97b8b7a8b39852a76497b4969076639493749074607465b352b3b9a3b783b4737563ba537642703242714231a870647032709340713021306320321097b8b7a8b3986497b296907671a56394607465b3b9a3b7838073ba53a07276427032928142717541423154219321a87064703270714082307130213063203210b39854a752a76497927663949174607454b352b3b9a38073ba53764270324271754142319321647032707140713021303210b39854a752a76497b29692769174607454b3b9a3ba53a072764270324271754142319321647032707140713021303210b398649792769174607454b3b9a3b473ba5376427032b781427142319321647032707140713021303210b7a8b398b1986497927691746074b9a3ba5376927032928182719321a8706470327071408230713021303210b3989276917490746074b9a3ba537692a072703292819321647032707140823021303210b3989276a27491746074b9a3ba537692b48270329281423193213270714082302130321070322130321081438043ba5121303210b498b198b97384738271a041218084703270a974a8749374a1749174807371437043 3 7 (108500462940774) box27136_12_gram30 box27136_12_gram31
private theorem box27136_12_gram29_checked : box27136_12_gram29.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram25_right = true :=
  Tree.checkToFrom_split_eq box27136_12_gram29_run box27136_12_gram29_left_eq box27136_12_gram29_right_eq box27136_12_gram30_checked box27136_12_gram31_checked

def box27136_12_gram25 : Tree 12 := .split 1 0x8273 4 7 (-48488323031037) box27136_12_gram26 box27136_12_gram29
private theorem box27136_12_gram25_checked : box27136_12_gram25.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram23_right = true :=
  Tree.checkToFrom_split_eq box27136_12_gram25_run box27136_12_gram25_left_eq box27136_12_gram25_right_eq box27136_12_gram26_checked box27136_12_gram29_checked

def box27136_12_gram23 : Tree 12 := .split 0 0x0 3 7 (97379342164345) box27136_12_gram24 box27136_12_gram25
private theorem box27136_12_gram23_checked : box27136_12_gram23.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box27136_12_gram23_run box27136_12_gram23_left_eq box27136_12_gram23_right_eq box27136_12_gram24_checked box27136_12_gram25_checked

def box27136_12_gram7 : Tree 12 := .split 0 0x0 4 7 (-70388484577616) box27136_12_gram8 box27136_12_gram23
private theorem box27136_12_gram7_checked : box27136_12_gram7.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box27136_12_gram7_run box27136_12_gram7_left_eq box27136_12_gram7_right_eq box27136_12_gram8_checked box27136_12_gram23_checked

def box27136_12_gram3 : Tree 12 := .split 0 0x0 3 7 (75137100611486) box27136_12_gram4 box27136_12_gram7
private theorem box27136_12_gram3_checked : box27136_12_gram3.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box27136_12_gram3_run box27136_12_gram3_left_eq box27136_12_gram3_right_eq box27136_12_gram4_checked box27136_12_gram7_checked

def box27136_12_gram1 : Tree 12 := .split 0 0x0 4 7 (-114188807670773) box27136_12_gram2 box27136_12_gram3
theorem box27136_12_gram1_checked : box27136_12_gram1.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27136_12_gram1_run box27136_12_gram1_left_eq box27136_12_gram1_right_eq box27136_12_gram2_checked box27136_12_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
