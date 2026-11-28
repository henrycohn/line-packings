module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.Bounds

/-! # Gram checks for row 18909 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram50_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
private def box18909_9_gram51_run0 : Option (Grid 12) := box18909_9_gram51_run0Rows.map Grid.ofRows
private theorem box18909_9_gram51_run0_eq : (box18909_9_gram50_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_9_gram51_run0 := by decide +kernel

private theorem box18909_9_gram51_run : box18909_9_gram50_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_9_gram51_run0 :=
  box18909_9_gram51_run0_eq

private def box18909_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram51_run0 0 0 5 9 (29479273548005) false).map Grid.toRows)
private def box18909_9_gram51_left : Option (Grid 12) := box18909_9_gram51_leftRows.map Grid.ofRows
private theorem box18909_9_gram51_left_eq : splitChild? row18909Orientation.signs box18909_9_gram51_run0 0 0 5 9 (29479273548005) false = box18909_9_gram51_left := by decide +kernel

private def box18909_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram51_run0 0 0 5 9 (29479273548005) true).map Grid.toRows)
private def box18909_9_gram51_right : Option (Grid 12) := box18909_9_gram51_rightRows.map Grid.ofRows
private theorem box18909_9_gram51_right_eq : splitChild? row18909Orientation.signs box18909_9_gram51_run0 0 0 5 9 (29479273548005) true = box18909_9_gram51_right := by decide +kernel

private theorem box18909_9_gram52_run : box18909_9_gram51_left.bind (run row18909Orientation.signs 0 0x0) = box18909_9_gram51_left :=
  run_from_zero row18909Orientation.signs 0 box18909_9_gram51_left

private def box18909_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram51_left 0 0 1 9 (53376985817371) false).map Grid.toRows)
private def box18909_9_gram52_left : Option (Grid 12) := box18909_9_gram52_leftRows.map Grid.ofRows
private theorem box18909_9_gram52_left_eq : splitChild? row18909Orientation.signs box18909_9_gram51_left 0 0 1 9 (53376985817371) false = box18909_9_gram52_left := by decide +kernel

private def box18909_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram51_left 0 0 1 9 (53376985817371) true).map Grid.toRows)
private def box18909_9_gram52_right : Option (Grid 12) := box18909_9_gram52_rightRows.map Grid.ofRows
private theorem box18909_9_gram52_right_eq : splitChild? row18909Orientation.signs box18909_9_gram51_left 0 0 1 9 (53376985817371) true = box18909_9_gram52_right := by decide +kernel

private def box18909_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram52_left.bind (run row18909Orientation.signs 1 0x6194))).map Grid.toRows)
private def box18909_9_gram53_run0 : Option (Grid 12) := box18909_9_gram53_run0Rows.map Grid.ofRows
private theorem box18909_9_gram53_run0_eq : (box18909_9_gram52_left.bind (run row18909Orientation.signs 1 0x6194)) = box18909_9_gram53_run0 := by decide +kernel

private theorem box18909_9_gram53_run : box18909_9_gram52_left.bind (run row18909Orientation.signs 1 0x6194) = box18909_9_gram53_run0 :=
  box18909_9_gram53_run0_eq

private def box18909_9_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram53_run0 0 0 3 9 (-80877950296742) false).map Grid.toRows)
private def box18909_9_gram53_left : Option (Grid 12) := box18909_9_gram53_leftRows.map Grid.ofRows
private theorem box18909_9_gram53_left_eq : splitChild? row18909Orientation.signs box18909_9_gram53_run0 0 0 3 9 (-80877950296742) false = box18909_9_gram53_left := by decide +kernel

private def box18909_9_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram53_run0 0 0 3 9 (-80877950296742) true).map Grid.toRows)
private def box18909_9_gram53_right : Option (Grid 12) := box18909_9_gram53_rightRows.map Grid.ofRows
private theorem box18909_9_gram53_right_eq : splitChild? row18909Orientation.signs box18909_9_gram53_run0 0 0 3 9 (-80877950296742) true = box18909_9_gram53_right := by decide +kernel

private def box18909_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram53_left.bind (run row18909Orientation.signs 11 0x72537591503163977593719321538143539143919031))).map Grid.toRows)
private def box18909_9_gram54_run0 : Option (Grid 12) := box18909_9_gram54_run0Rows.map Grid.ofRows
private theorem box18909_9_gram54_run0_eq : (box18909_9_gram53_left.bind (run row18909Orientation.signs 11 0x72537591503163977593719321538143539143919031)) = box18909_9_gram54_run0 := by decide +kernel

private theorem box18909_9_gram54_run : box18909_9_gram53_left.bind (run row18909Orientation.signs 11 0x72537591503163977593719321538143539143919031) = box18909_9_gram54_run0 :=
  box18909_9_gram54_run0_eq

private def box18909_9_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram54_run0 0 0 5 9 (12691167059760) false).map Grid.toRows)
private def box18909_9_gram54_left : Option (Grid 12) := box18909_9_gram54_leftRows.map Grid.ofRows
private theorem box18909_9_gram54_left_eq : splitChild? row18909Orientation.signs box18909_9_gram54_run0 0 0 5 9 (12691167059760) false = box18909_9_gram54_left := by decide +kernel

private def box18909_9_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram54_run0 0 0 5 9 (12691167059760) true).map Grid.toRows)
private def box18909_9_gram54_right : Option (Grid 12) := box18909_9_gram54_rightRows.map Grid.ofRows
private theorem box18909_9_gram54_right_eq : splitChild? row18909Orientation.signs box18909_9_gram54_run0 0 0 5 9 (12691167059760) true = box18909_9_gram54_right := by decide +kernel

private def box18909_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram54_left.bind (run row18909Orientation.signs 32 0x856365328541321085b963b8549621968695b395639581956195b965986585946184926398539253b5626532659185418631213032105496b2962196b9a564956395619564536392b5626152653221303210b29665932153639263902130321021536092905150319253549153913210))).map Grid.toRows)
private def box18909_9_gram55_run0 : Option (Grid 12) := box18909_9_gram55_run0Rows.map Grid.ofRows
private theorem box18909_9_gram55_run0_eq : (box18909_9_gram54_left.bind (run row18909Orientation.signs 32 0x856365328541321085b963b8549621968695b395639581956195b965986585946184926398539253b5626532659185418631213032105496b2962196b9a564956395619564536392b5626152653221303210b29665932153639263902130321021536092905150319253549153913210)) = box18909_9_gram55_run0 := by decide +kernel

private def box18909_9_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram55_run0.bind (run row18909Orientation.signs 24 0x856365328541321085b963b8549621968695b395639581956195b965986585946184926398539253b562653265918541))).map Grid.toRows)
private def box18909_9_gram55_run32 : Option (Grid 12) := box18909_9_gram55_run32Rows.map Grid.ofRows
private theorem box18909_9_gram55_run32_eq : (box18909_9_gram55_run0.bind (run row18909Orientation.signs 24 0x856365328541321085b963b8549621968695b395639581956195b965986585946184926398539253b562653265918541)) = box18909_9_gram55_run32 := by decide +kernel

private theorem box18909_9_gram55_run : box18909_9_gram54_left.bind (run row18909Orientation.signs 56 0x856365328541321085b963b8549621968695b395639581956195b965986585946184926398539253b5626532659185418631213032105496b2962196b9a564956395619564536392b5626152653221303210b29665932153639263902130321021536092905150319253549153913210) = box18909_9_gram55_run32 :=
  run_from_eq row18909Orientation.signs 32 24 0x856365328541321085b963b8549621968695b395639581956195b965986585946184926398539253b5626532659185418631213032105496b2962196b9a564956395619564536392b5626152653221303210b29665932153639263902130321021536092905150319253549153913210 box18909_9_gram55_run0_eq (box18909_9_gram55_run32_eq)

def box18909_9_gram55 : Tree 12 := .close 56 0x856365328541321085b963b8549621968695b395639581956195b965986585946184926398539253b5626532659185418631213032105496b2962196b9a564956395619564536392b5626152653221303210b29665932153639263902130321021536092905150319253549153913210
private theorem box18909_9_gram55_checked : box18909_9_gram55.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram54_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram55_run (by decide +kernel)

private def box18909_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram54_right.bind (run row18909Orientation.signs 15 0xa195a971a1957693a9716390a1956052a971a17575939253905121303210))).map Grid.toRows)
private def box18909_9_gram56_run0 : Option (Grid 12) := box18909_9_gram56_run0Rows.map Grid.ofRows
private theorem box18909_9_gram56_run0_eq : (box18909_9_gram54_right.bind (run row18909Orientation.signs 15 0xa195a971a1957693a9716390a1956052a971a17575939253905121303210)) = box18909_9_gram56_run0 := by decide +kernel

private theorem box18909_9_gram56_run : box18909_9_gram54_right.bind (run row18909Orientation.signs 15 0xa195a971a1957693a9716390a1956052a971a17575939253905121303210) = box18909_9_gram56_run0 :=
  box18909_9_gram56_run0_eq

private def box18909_9_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram56_run0 0 0 1 9 (38347196339642) false).map Grid.toRows)
private def box18909_9_gram56_left : Option (Grid 12) := box18909_9_gram56_leftRows.map Grid.ofRows
private theorem box18909_9_gram56_left_eq : splitChild? row18909Orientation.signs box18909_9_gram56_run0 0 0 1 9 (38347196339642) false = box18909_9_gram56_left := by decide +kernel

private def box18909_9_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram56_run0 0 0 1 9 (38347196339642) true).map Grid.toRows)
private def box18909_9_gram56_right : Option (Grid 12) := box18909_9_gram56_rightRows.map Grid.ofRows
private theorem box18909_9_gram56_right_eq : splitChild? row18909Orientation.signs box18909_9_gram56_run0 0 0 1 9 (38347196339642) true = box18909_9_gram56_right := by decide +kernel

private def box18909_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram56_left.bind (run row18909Orientation.signs 32 0x63baa6b8b3a8a398a8b6a8958695a395639598656532a691a971a67186319840321021966395a195619585949853925361526532a97190514051854121303210a19561946593719321538143549153914391a971))).map Grid.toRows)
private def box18909_9_gram57_run0 : Option (Grid 12) := box18909_9_gram57_run0Rows.map Grid.ofRows
private theorem box18909_9_gram57_run0_eq : (box18909_9_gram56_left.bind (run row18909Orientation.signs 32 0x63baa6b8b3a8a398a8b6a8958695a395639598656532a691a971a67186319840321021966395a195619585949853925361526532a97190514051854121303210a19561946593719321538143549153914391a971)) = box18909_9_gram57_run0 := by decide +kernel

private def box18909_9_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram57_run0.bind (run row18909Orientation.signs 10 0x63baa6b8b3a8a398a8b6a8958695a39563959865))).map Grid.toRows)
private def box18909_9_gram57_run32 : Option (Grid 12) := box18909_9_gram57_run32Rows.map Grid.ofRows
private theorem box18909_9_gram57_run32_eq : (box18909_9_gram57_run0.bind (run row18909Orientation.signs 10 0x63baa6b8b3a8a398a8b6a8958695a39563959865)) = box18909_9_gram57_run32 := by decide +kernel

private theorem box18909_9_gram57_run : box18909_9_gram56_left.bind (run row18909Orientation.signs 42 0x63baa6b8b3a8a398a8b6a8958695a395639598656532a691a971a67186319840321021966395a195619585949853925361526532a97190514051854121303210a19561946593719321538143549153914391a971) = box18909_9_gram57_run32 :=
  run_from_eq row18909Orientation.signs 32 10 0x63baa6b8b3a8a398a8b6a8958695a395639598656532a691a971a67186319840321021966395a195619585949853925361526532a97190514051854121303210a19561946593719321538143549153914391a971 box18909_9_gram57_run0_eq (box18909_9_gram57_run32_eq)

def box18909_9_gram57 : Tree 12 := .close 42 0x63baa6b8b3a8a398a8b6a8958695a395639598656532a691a971a67186319840321021966395a195619585949853925361526532a97190514051854121303210a19561946593719321538143549153914391a971
private theorem box18909_9_gram57_checked : box18909_9_gram57.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram56_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram57_run (by decide +kernel)

private def box18909_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram56_right.bind (run row18909Orientation.signs 23 0x21767695216565946194729364536152653263902130321072966593719392532153609275915491539190519031))).map Grid.toRows)
private def box18909_9_gram58_run0 : Option (Grid 12) := box18909_9_gram58_run0Rows.map Grid.ofRows
private theorem box18909_9_gram58_run0_eq : (box18909_9_gram56_right.bind (run row18909Orientation.signs 23 0x21767695216565946194729364536152653263902130321072966593719392532153609275915491539190519031)) = box18909_9_gram58_run0 := by decide +kernel

private theorem box18909_9_gram58_run : box18909_9_gram56_right.bind (run row18909Orientation.signs 23 0x21767695216565946194729364536152653263902130321072966593719392532153609275915491539190519031) = box18909_9_gram58_run0 :=
  box18909_9_gram58_run0_eq

def box18909_9_gram58 : Tree 12 := .close 23 0x21767695216565946194729364536152653263902130321072966593719392532153609275915491539190519031
private theorem box18909_9_gram58_checked : box18909_9_gram58.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram56_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram58_run (by decide +kernel)

def box18909_9_gram56 : Tree 12 := .split 15 0xa195a971a1957693a9716390a1956052a971a17575939253905121303210 1 9 (38347196339642) box18909_9_gram57 box18909_9_gram58
private theorem box18909_9_gram56_checked : box18909_9_gram56.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram54_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram56_run box18909_9_gram56_left_eq box18909_9_gram56_right_eq box18909_9_gram57_checked box18909_9_gram58_checked

def box18909_9_gram54 : Tree 12 := .split 11 0x72537591503163977593719321538143539143919031 5 9 (12691167059760) box18909_9_gram55 box18909_9_gram56
private theorem box18909_9_gram54_checked : box18909_9_gram54.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram53_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram54_run box18909_9_gram54_left_eq box18909_9_gram54_right_eq box18909_9_gram55_checked box18909_9_gram56_checked

private def box18909_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram53_right.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_9_gram59_run0 : Option (Grid 12) := box18909_9_gram59_run0Rows.map Grid.ofRows
private theorem box18909_9_gram59_run0_eq : (box18909_9_gram53_right.bind (run row18909Orientation.signs 1 0x9031)) = box18909_9_gram59_run0 := by decide +kernel

private theorem box18909_9_gram59_run : box18909_9_gram53_right.bind (run row18909Orientation.signs 1 0x9031) = box18909_9_gram59_run0 :=
  box18909_9_gram59_run0_eq

private def box18909_9_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram59_run0 0 0 5 9 (12691167059760) false).map Grid.toRows)
private def box18909_9_gram59_left : Option (Grid 12) := box18909_9_gram59_leftRows.map Grid.ofRows
private theorem box18909_9_gram59_left_eq : splitChild? row18909Orientation.signs box18909_9_gram59_run0 0 0 5 9 (12691167059760) false = box18909_9_gram59_left := by decide +kernel

private def box18909_9_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram59_run0 0 0 5 9 (12691167059760) true).map Grid.toRows)
private def box18909_9_gram59_right : Option (Grid 12) := box18909_9_gram59_rightRows.map Grid.ofRows
private theorem box18909_9_gram59_right_eq : splitChild? row18909Orientation.signs box18909_9_gram59_run0 0 0 5 9 (12691167059760) true = box18909_9_gram59_right := by decide +kernel

private def box18909_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram59_left.bind (run row18909Orientation.signs 21 0x215361727691725361727691213032107296769361936392639021536092435185419253725354915391))).map Grid.toRows)
private def box18909_9_gram60_run0 : Option (Grid 12) := box18909_9_gram60_run0Rows.map Grid.ofRows
private theorem box18909_9_gram60_run0_eq : (box18909_9_gram59_left.bind (run row18909Orientation.signs 21 0x215361727691725361727691213032107296769361936392639021536092435185419253725354915391)) = box18909_9_gram60_run0 := by decide +kernel

private theorem box18909_9_gram60_run : box18909_9_gram59_left.bind (run row18909Orientation.signs 21 0x215361727691725361727691213032107296769361936392639021536092435185419253725354915391) = box18909_9_gram60_run0 :=
  box18909_9_gram60_run0_eq

private def box18909_9_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram60_run0 0 0 1 9 (38347196339642) false).map Grid.toRows)
private def box18909_9_gram60_left : Option (Grid 12) := box18909_9_gram60_leftRows.map Grid.ofRows
private theorem box18909_9_gram60_left_eq : splitChild? row18909Orientation.signs box18909_9_gram60_run0 0 0 1 9 (38347196339642) false = box18909_9_gram60_left := by decide +kernel

private def box18909_9_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram60_run0 0 0 1 9 (38347196339642) true).map Grid.toRows)
private def box18909_9_gram60_right : Option (Grid 12) := box18909_9_gram60_rightRows.map Grid.ofRows
private theorem box18909_9_gram60_right_eq : splitChild? row18909Orientation.signs box18909_9_gram60_run0 0 0 1 9 (38347196339642) true = box18909_9_gram60_right := by decide +kernel

private def box18909_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram60_left.bind (run row18909Orientation.signs 32 0x6382863282312130321063b8b396829681962196b986869563956195986592536532854186319840213032102196639561958675859481948793985365327691905140518541503198402130321021966195819461947593719398536532759165915491539190313210))).map Grid.toRows)
private def box18909_9_gram61_run0 : Option (Grid 12) := box18909_9_gram61_run0Rows.map Grid.ofRows
private theorem box18909_9_gram61_run0_eq : (box18909_9_gram60_left.bind (run row18909Orientation.signs 32 0x6382863282312130321063b8b396829681962196b986869563956195986592536532854186319840213032102196639561958675859481948793985365327691905140518541503198402130321021966195819461947593719398536532759165915491539190313210)) = box18909_9_gram61_run0 := by decide +kernel

private def box18909_9_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram61_run0.bind (run row18909Orientation.signs 21 0x6382863282312130321063b8b396829681962196b9868695639561959865925365328541863198402130))).map Grid.toRows)
private def box18909_9_gram61_run32 : Option (Grid 12) := box18909_9_gram61_run32Rows.map Grid.ofRows
private theorem box18909_9_gram61_run32_eq : (box18909_9_gram61_run0.bind (run row18909Orientation.signs 21 0x6382863282312130321063b8b396829681962196b9868695639561959865925365328541863198402130)) = box18909_9_gram61_run32 := by decide +kernel

private theorem box18909_9_gram61_run : box18909_9_gram60_left.bind (run row18909Orientation.signs 53 0x6382863282312130321063b8b396829681962196b986869563956195986592536532854186319840213032102196639561958675859481948793985365327691905140518541503198402130321021966195819461947593719398536532759165915491539190313210) = box18909_9_gram61_run32 :=
  run_from_eq row18909Orientation.signs 32 21 0x6382863282312130321063b8b396829681962196b986869563956195986592536532854186319840213032102196639561958675859481948793985365327691905140518541503198402130321021966195819461947593719398536532759165915491539190313210 box18909_9_gram61_run0_eq (box18909_9_gram61_run32_eq)

def box18909_9_gram61 : Tree 12 := .close 53 0x6382863282312130321063b8b396829681962196b986869563956195986592536532854186319840213032102196639561958675859481948793985365327691905140518541503198402130321021966195819461947593719398536532759165915491539190313210
private theorem box18909_9_gram61_checked : box18909_9_gram61.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram60_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram61_run (by decide +kernel)

private def box18909_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram60_right.bind (run row18909Orientation.signs 18 0x726176212130321072962196619464937293719392537253617263527691659153913210))).map Grid.toRows)
private def box18909_9_gram62_run0 : Option (Grid 12) := box18909_9_gram62_run0Rows.map Grid.ofRows
private theorem box18909_9_gram62_run0_eq : (box18909_9_gram60_right.bind (run row18909Orientation.signs 18 0x726176212130321072962196619464937293719392537253617263527691659153913210)) = box18909_9_gram62_run0 := by decide +kernel

private theorem box18909_9_gram62_run : box18909_9_gram60_right.bind (run row18909Orientation.signs 18 0x726176212130321072962196619464937293719392537253617263527691659153913210) = box18909_9_gram62_run0 :=
  box18909_9_gram62_run0_eq

def box18909_9_gram62 : Tree 12 := .close 18 0x726176212130321072962196619464937293719392537253617263527691659153913210
private theorem box18909_9_gram62_checked : box18909_9_gram62.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram60_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram62_run (by decide +kernel)

def box18909_9_gram60 : Tree 12 := .split 21 0x215361727691725361727691213032107296769361936392639021536092435185419253725354915391 1 9 (38347196339642) box18909_9_gram61 box18909_9_gram62
private theorem box18909_9_gram60_checked : box18909_9_gram60.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram59_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram60_run box18909_9_gram60_left_eq box18909_9_gram60_right_eq box18909_9_gram61_checked box18909_9_gram62_checked

private def box18909_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram59_right.bind (run row18909Orientation.signs 8 0x92532153609232109253215353919051))).map Grid.toRows)
private def box18909_9_gram63_run0 : Option (Grid 12) := box18909_9_gram63_run0Rows.map Grid.ofRows
private theorem box18909_9_gram63_run0_eq : (box18909_9_gram59_right.bind (run row18909Orientation.signs 8 0x92532153609232109253215353919051)) = box18909_9_gram63_run0 := by decide +kernel

private theorem box18909_9_gram63_run : box18909_9_gram59_right.bind (run row18909Orientation.signs 8 0x92532153609232109253215353919051) = box18909_9_gram63_run0 :=
  box18909_9_gram63_run0_eq

private def box18909_9_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram63_run0 0 0 1 9 (38347196339642) false).map Grid.toRows)
private def box18909_9_gram63_left : Option (Grid 12) := box18909_9_gram63_leftRows.map Grid.ofRows
private theorem box18909_9_gram63_left_eq : splitChild? row18909Orientation.signs box18909_9_gram63_run0 0 0 1 9 (38347196339642) false = box18909_9_gram63_left := by decide +kernel

private def box18909_9_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram63_run0 0 0 1 9 (38347196339642) true).map Grid.toRows)
private def box18909_9_gram63_right : Option (Grid 12) := box18909_9_gram63_rightRows.map Grid.ofRows
private theorem box18909_9_gram63_right_eq : splitChild? row18909Orientation.signs box18909_9_gram63_run0 0 0 1 9 (38347196339642) true = box18909_9_gram63_right := by decide +kernel

private def box18909_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram63_left.bind (run row18909Orientation.signs 32 0x638286328231864021308120321063b88296219686956395b36586948594985392536472b5626532603276916591425185418231984021303210b296729642962196b9a56395619581947293985364539253639265329251905140518541503150212130321061946593719361939253215381436392749154915391439172919251639021303210))).map Grid.toRows)
private def box18909_9_gram64_run0 : Option (Grid 12) := box18909_9_gram64_run0Rows.map Grid.ofRows
private theorem box18909_9_gram64_run0_eq : (box18909_9_gram63_left.bind (run row18909Orientation.signs 32 0x638286328231864021308120321063b88296219686956395b36586948594985392536472b5626532603276916591425185418231984021303210b296729642962196b9a56395619581947293985364539253639265329251905140518541503150212130321061946593719361939253215381436392749154915391439172919251639021303210)) = box18909_9_gram64_run0 := by decide +kernel

private def box18909_9_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram64_run0.bind (run row18909Orientation.signs 32 0x638286328231864021308120321063b88296219686956395b36586948594985392536472b5626532603276916591425185418231984021303210b296729642962196b9a563956195))).map Grid.toRows)
private def box18909_9_gram64_run32 : Option (Grid 12) := box18909_9_gram64_run32Rows.map Grid.ofRows
private theorem box18909_9_gram64_run32_eq : (box18909_9_gram64_run0.bind (run row18909Orientation.signs 32 0x638286328231864021308120321063b88296219686956395b36586948594985392536472b5626532603276916591425185418231984021303210b296729642962196b9a563956195)) = box18909_9_gram64_run32 := by decide +kernel

private def box18909_9_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram64_run32.bind (run row18909Orientation.signs 4 0x6382863282318640))).map Grid.toRows)
private def box18909_9_gram64_run64 : Option (Grid 12) := box18909_9_gram64_run64Rows.map Grid.ofRows
private theorem box18909_9_gram64_run64_eq : (box18909_9_gram64_run32.bind (run row18909Orientation.signs 4 0x6382863282318640)) = box18909_9_gram64_run64 := by decide +kernel

private theorem box18909_9_gram64_run : box18909_9_gram63_left.bind (run row18909Orientation.signs 68 0x638286328231864021308120321063b88296219686956395b36586948594985392536472b5626532603276916591425185418231984021303210b296729642962196b9a56395619581947293985364539253639265329251905140518541503150212130321061946593719361939253215381436392749154915391439172919251639021303210) = box18909_9_gram64_run64 :=
  run_from_eq row18909Orientation.signs 32 36 0x638286328231864021308120321063b88296219686956395b36586948594985392536472b5626532603276916591425185418231984021303210b296729642962196b9a56395619581947293985364539253639265329251905140518541503150212130321061946593719361939253215381436392749154915391439172919251639021303210 box18909_9_gram64_run0_eq (run_from_eq row18909Orientation.signs 32 4 0x638286328231864021308120321063b88296219686956395b36586948594985392536472b5626532603276916591425185418231984021303210b296729642962196b9a563956195 box18909_9_gram64_run32_eq (box18909_9_gram64_run64_eq))

def box18909_9_gram64 : Tree 12 := .close 68 0x638286328231864021308120321063b88296219686956395b36586948594985392536472b5626532603276916591425185418231984021303210b296729642962196b9a56395619581947293985364539253639265329251905140518541503150212130321061946593719361939253215381436392749154915391439172919251639021303210
private theorem box18909_9_gram64_checked : box18909_9_gram64.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram63_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram64_run (by decide +kernel)

private def box18909_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram63_right.bind (run row18909Orientation.signs 24 0x916261526532659163912130321021966194649361939253639243916390213032104395925321535491539121303210))).map Grid.toRows)
private def box18909_9_gram65_run0 : Option (Grid 12) := box18909_9_gram65_run0Rows.map Grid.ofRows
private theorem box18909_9_gram65_run0_eq : (box18909_9_gram63_right.bind (run row18909Orientation.signs 24 0x916261526532659163912130321021966194649361939253639243916390213032104395925321535491539121303210)) = box18909_9_gram65_run0 := by decide +kernel

private theorem box18909_9_gram65_run : box18909_9_gram63_right.bind (run row18909Orientation.signs 24 0x916261526532659163912130321021966194649361939253639243916390213032104395925321535491539121303210) = box18909_9_gram65_run0 :=
  box18909_9_gram65_run0_eq

def box18909_9_gram65 : Tree 12 := .close 24 0x916261526532659163912130321021966194649361939253639243916390213032104395925321535491539121303210
private theorem box18909_9_gram65_checked : box18909_9_gram65.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram63_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram65_run (by decide +kernel)

def box18909_9_gram63 : Tree 12 := .split 8 0x92532153609232109253215353919051 1 9 (38347196339642) box18909_9_gram64 box18909_9_gram65
private theorem box18909_9_gram63_checked : box18909_9_gram63.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram59_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram63_run box18909_9_gram63_left_eq box18909_9_gram63_right_eq box18909_9_gram64_checked box18909_9_gram65_checked

def box18909_9_gram59 : Tree 12 := .split 1 0x9031 5 9 (12691167059760) box18909_9_gram60 box18909_9_gram63
private theorem box18909_9_gram59_checked : box18909_9_gram59.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram53_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram59_run box18909_9_gram59_left_eq box18909_9_gram59_right_eq box18909_9_gram60_checked box18909_9_gram63_checked

def box18909_9_gram53 : Tree 12 := .split 1 0x6194 3 9 (-80877950296742) box18909_9_gram54 box18909_9_gram59
private theorem box18909_9_gram53_checked : box18909_9_gram53.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram52_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram53_run box18909_9_gram53_left_eq box18909_9_gram53_right_eq box18909_9_gram54_checked box18909_9_gram59_checked

private def box18909_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram52_right.bind (run row18909Orientation.signs 6 0x925343519051503154915391))).map Grid.toRows)
private def box18909_9_gram66_run0 : Option (Grid 12) := box18909_9_gram66_run0Rows.map Grid.ofRows
private theorem box18909_9_gram66_run0_eq : (box18909_9_gram52_right.bind (run row18909Orientation.signs 6 0x925343519051503154915391)) = box18909_9_gram66_run0 := by decide +kernel

private theorem box18909_9_gram66_run : box18909_9_gram52_right.bind (run row18909Orientation.signs 6 0x925343519051503154915391) = box18909_9_gram66_run0 :=
  box18909_9_gram66_run0_eq

private def box18909_9_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram66_run0 0 0 3 9 (-80746138425999) false).map Grid.toRows)
private def box18909_9_gram66_left : Option (Grid 12) := box18909_9_gram66_leftRows.map Grid.ofRows
private theorem box18909_9_gram66_left_eq : splitChild? row18909Orientation.signs box18909_9_gram66_run0 0 0 3 9 (-80746138425999) false = box18909_9_gram66_left := by decide +kernel

private def box18909_9_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram66_run0 0 0 3 9 (-80746138425999) true).map Grid.toRows)
private def box18909_9_gram66_right : Option (Grid 12) := box18909_9_gram66_rightRows.map Grid.ofRows
private theorem box18909_9_gram66_right_eq : splitChild? row18909Orientation.signs box18909_9_gram66_run0 0 0 3 9 (-80746138425999) true = box18909_9_gram66_right := by decide +kernel

private def box18909_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram66_left.bind (run row18909Orientation.signs 23 0x65326391321021966594619464936193925363925491539143515431639092539153609254915391439195319031))).map Grid.toRows)
private def box18909_9_gram67_run0 : Option (Grid 12) := box18909_9_gram67_run0Rows.map Grid.ofRows
private theorem box18909_9_gram67_run0_eq : (box18909_9_gram66_left.bind (run row18909Orientation.signs 23 0x65326391321021966594619464936193925363925491539143515431639092539153609254915391439195319031)) = box18909_9_gram67_run0 := by decide +kernel

private theorem box18909_9_gram67_run : box18909_9_gram66_left.bind (run row18909Orientation.signs 23 0x65326391321021966594619464936193925363925491539143515431639092539153609254915391439195319031) = box18909_9_gram67_run0 :=
  box18909_9_gram67_run0_eq

def box18909_9_gram67 : Tree 12 := .close 23 0x65326391321021966594619464936193925363925491539143515431639092539153609254915391439195319031
private theorem box18909_9_gram67_checked : box18909_9_gram67.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram66_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram67_run (by decide +kernel)

private def box18909_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram66_right.bind (run row18909Orientation.signs 17 0x91656152653265916391619465936493619363926390321092532153609243919031))).map Grid.toRows)
private def box18909_9_gram68_run0 : Option (Grid 12) := box18909_9_gram68_run0Rows.map Grid.ofRows
private theorem box18909_9_gram68_run0_eq : (box18909_9_gram66_right.bind (run row18909Orientation.signs 17 0x91656152653265916391619465936493619363926390321092532153609243919031)) = box18909_9_gram68_run0 := by decide +kernel

private theorem box18909_9_gram68_run : box18909_9_gram66_right.bind (run row18909Orientation.signs 17 0x91656152653265916391619465936493619363926390321092532153609243919031) = box18909_9_gram68_run0 :=
  box18909_9_gram68_run0_eq

def box18909_9_gram68 : Tree 12 := .close 17 0x91656152653265916391619465936493619363926390321092532153609243919031
private theorem box18909_9_gram68_checked : box18909_9_gram68.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram66_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram68_run (by decide +kernel)

def box18909_9_gram66 : Tree 12 := .split 6 0x925343519051503154915391 3 9 (-80746138425999) box18909_9_gram67 box18909_9_gram68
private theorem box18909_9_gram66_checked : box18909_9_gram66.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram52_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram66_run box18909_9_gram66_left_eq box18909_9_gram66_right_eq box18909_9_gram67_checked box18909_9_gram68_checked

def box18909_9_gram52 : Tree 12 := .split 0 0x0 1 9 (53376985817371) box18909_9_gram53 box18909_9_gram66
private theorem box18909_9_gram52_checked : box18909_9_gram52.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram51_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram52_run box18909_9_gram52_left_eq box18909_9_gram52_right_eq box18909_9_gram53_checked box18909_9_gram66_checked

private theorem box18909_9_gram69_run : box18909_9_gram51_right.bind (run row18909Orientation.signs 0 0x0) = box18909_9_gram51_right :=
  run_from_zero row18909Orientation.signs 0 box18909_9_gram51_right

private def box18909_9_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram51_right 0 0 1 9 (53376985817371) false).map Grid.toRows)
private def box18909_9_gram69_left : Option (Grid 12) := box18909_9_gram69_leftRows.map Grid.ofRows
private theorem box18909_9_gram69_left_eq : splitChild? row18909Orientation.signs box18909_9_gram51_right 0 0 1 9 (53376985817371) false = box18909_9_gram69_left := by decide +kernel

private def box18909_9_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram51_right 0 0 1 9 (53376985817371) true).map Grid.toRows)
private def box18909_9_gram69_right : Option (Grid 12) := box18909_9_gram69_rightRows.map Grid.ofRows
private theorem box18909_9_gram69_right_eq : splitChild? row18909Orientation.signs box18909_9_gram51_right 0 0 1 9 (53376985817371) true = box18909_9_gram69_right := by decide +kernel

private def box18909_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram69_left.bind (run row18909Orientation.signs 1 0x6194))).map Grid.toRows)
private def box18909_9_gram70_run0 : Option (Grid 12) := box18909_9_gram70_run0Rows.map Grid.ofRows
private theorem box18909_9_gram70_run0_eq : (box18909_9_gram69_left.bind (run row18909Orientation.signs 1 0x6194)) = box18909_9_gram70_run0 := by decide +kernel

private theorem box18909_9_gram70_run : box18909_9_gram69_left.bind (run row18909Orientation.signs 1 0x6194) = box18909_9_gram70_run0 :=
  box18909_9_gram70_run0_eq

private def box18909_9_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram70_run0 0 0 3 9 (-80877950296742) false).map Grid.toRows)
private def box18909_9_gram70_left : Option (Grid 12) := box18909_9_gram70_leftRows.map Grid.ofRows
private theorem box18909_9_gram70_left_eq : splitChild? row18909Orientation.signs box18909_9_gram70_run0 0 0 3 9 (-80877950296742) false = box18909_9_gram70_left := by decide +kernel

private def box18909_9_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram70_run0 0 0 3 9 (-80877950296742) true).map Grid.toRows)
private def box18909_9_gram70_right : Option (Grid 12) := box18909_9_gram70_rightRows.map Grid.ofRows
private theorem box18909_9_gram70_right_eq : splitChild? row18909Orientation.signs box18909_9_gram70_run0 0 0 3 9 (-80877950296742) true = box18909_9_gram70_right := by decide +kernel

private def box18909_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram70_left.bind (run row18909Orientation.signs 6 0x63906397a175759371939031))).map Grid.toRows)
private def box18909_9_gram71_run0 : Option (Grid 12) := box18909_9_gram71_run0Rows.map Grid.ofRows
private theorem box18909_9_gram71_run0_eq : (box18909_9_gram70_left.bind (run row18909Orientation.signs 6 0x63906397a175759371939031)) = box18909_9_gram71_run0 := by decide +kernel

private theorem box18909_9_gram71_run : box18909_9_gram70_left.bind (run row18909Orientation.signs 6 0x63906397a175759371939031) = box18909_9_gram71_run0 :=
  box18909_9_gram71_run0_eq

private def box18909_9_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram71_run0 0 0 5 9 (46267380036250) false).map Grid.toRows)
private def box18909_9_gram71_left : Option (Grid 12) := box18909_9_gram71_leftRows.map Grid.ofRows
private theorem box18909_9_gram71_left_eq : splitChild? row18909Orientation.signs box18909_9_gram71_run0 0 0 5 9 (46267380036250) false = box18909_9_gram71_left := by decide +kernel

private def box18909_9_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram71_run0 0 0 5 9 (46267380036250) true).map Grid.toRows)
private def box18909_9_gram71_right : Option (Grid 12) := box18909_9_gram71_rightRows.map Grid.ofRows
private theorem box18909_9_gram71_right_eq : splitChild? row18909Orientation.signs box18909_9_gram71_run0 0 0 5 9 (46267380036250) true = box18909_9_gram71_right := by decide +kernel

private def box18909_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram71_left.bind (run row18909Orientation.signs 22 0x21966395a1959253a97132102196a1956195a971a195925361526532a971a1956593a9716390a195a9719051))).map Grid.toRows)
private def box18909_9_gram72_run0 : Option (Grid 12) := box18909_9_gram72_run0Rows.map Grid.ofRows
private theorem box18909_9_gram72_run0_eq : (box18909_9_gram71_left.bind (run row18909Orientation.signs 22 0x21966395a1959253a97132102196a1956195a971a195925361526532a971a1956593a9716390a195a9719051)) = box18909_9_gram72_run0 := by decide +kernel

private theorem box18909_9_gram72_run : box18909_9_gram71_left.bind (run row18909Orientation.signs 22 0x21966395a1959253a97132102196a1956195a971a195925361526532a971a1956593a9716390a195a9719051) = box18909_9_gram72_run0 :=
  box18909_9_gram72_run0_eq

private def box18909_9_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram72_run0 0 0 1 9 (38347196339642) false).map Grid.toRows)
private def box18909_9_gram72_left : Option (Grid 12) := box18909_9_gram72_leftRows.map Grid.ofRows
private theorem box18909_9_gram72_left_eq : splitChild? row18909Orientation.signs box18909_9_gram72_run0 0 0 1 9 (38347196339642) false = box18909_9_gram72_left := by decide +kernel

private def box18909_9_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram72_run0 0 0 1 9 (38347196339642) true).map Grid.toRows)
private def box18909_9_gram72_right : Option (Grid 12) := box18909_9_gram72_rightRows.map Grid.ofRows
private theorem box18909_9_gram72_right_eq : splitChild? row18909Orientation.signs box18909_9_gram72_run0 0 0 1 9 (38347196339642) true = box18909_9_gram72_right := by decide +kernel

private def box18909_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram72_left.bind (run row18909Orientation.signs 32 0x6583856386536532321086ba85a9a8b6a89586956395859498536532a691a97185419840213032102196a195619561947193925381436532549153914391a97190519031502121303210))).map Grid.toRows)
private def box18909_9_gram73_run0 : Option (Grid 12) := box18909_9_gram73_run0Rows.map Grid.ofRows
private theorem box18909_9_gram73_run0_eq : (box18909_9_gram72_left.bind (run row18909Orientation.signs 32 0x6583856386536532321086ba85a9a8b6a89586956395859498536532a691a97185419840213032102196a195619561947193925381436532549153914391a97190519031502121303210)) = box18909_9_gram73_run0 := by decide +kernel

private def box18909_9_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram73_run0.bind (run row18909Orientation.signs 5 0x65838563865365323210))).map Grid.toRows)
private def box18909_9_gram73_run32 : Option (Grid 12) := box18909_9_gram73_run32Rows.map Grid.ofRows
private theorem box18909_9_gram73_run32_eq : (box18909_9_gram73_run0.bind (run row18909Orientation.signs 5 0x65838563865365323210)) = box18909_9_gram73_run32 := by decide +kernel

private theorem box18909_9_gram73_run : box18909_9_gram72_left.bind (run row18909Orientation.signs 37 0x6583856386536532321086ba85a9a8b6a89586956395859498536532a691a97185419840213032102196a195619561947193925381436532549153914391a97190519031502121303210) = box18909_9_gram73_run32 :=
  run_from_eq row18909Orientation.signs 32 5 0x6583856386536532321086ba85a9a8b6a89586956395859498536532a691a97185419840213032102196a195619561947193925381436532549153914391a97190519031502121303210 box18909_9_gram73_run0_eq (box18909_9_gram73_run32_eq)

def box18909_9_gram73 : Tree 12 := .close 37 0x6583856386536532321086ba85a9a8b6a89586956395859498536532a691a97185419840213032102196a195619561947193925381436532549153914391a97190519031502121303210
private theorem box18909_9_gram73_checked : box18909_9_gram73.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram72_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram73_run (by decide +kernel)

private def box18909_9_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram72_right.bind (run row18909Orientation.signs 8 0x21966195619464539253549153914391))).map Grid.toRows)
private def box18909_9_gram74_run0 : Option (Grid 12) := box18909_9_gram74_run0Rows.map Grid.ofRows
private theorem box18909_9_gram74_run0_eq : (box18909_9_gram72_right.bind (run row18909Orientation.signs 8 0x21966195619464539253549153914391)) = box18909_9_gram74_run0 := by decide +kernel

private theorem box18909_9_gram74_run : box18909_9_gram72_right.bind (run row18909Orientation.signs 8 0x21966195619464539253549153914391) = box18909_9_gram74_run0 :=
  box18909_9_gram74_run0_eq

def box18909_9_gram74 : Tree 12 := .close 8 0x21966195619464539253549153914391
private theorem box18909_9_gram74_checked : box18909_9_gram74.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram72_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram74_run (by decide +kernel)

def box18909_9_gram72 : Tree 12 := .split 22 0x21966395a1959253a97132102196a1956195a971a195925361526532a971a1956593a9716390a195a9719051 1 9 (38347196339642) box18909_9_gram73 box18909_9_gram74
private theorem box18909_9_gram72_checked : box18909_9_gram72.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram71_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram72_run box18909_9_gram72_left_eq box18909_9_gram72_right_eq box18909_9_gram73_checked box18909_9_gram74_checked

private def box18909_9_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram71_right.bind (run row18909Orientation.signs 11 0xa19561952153a971a19561526532a971a19565935391))).map Grid.toRows)
private def box18909_9_gram75_run0 : Option (Grid 12) := box18909_9_gram75_run0Rows.map Grid.ofRows
private theorem box18909_9_gram75_run0_eq : (box18909_9_gram71_right.bind (run row18909Orientation.signs 11 0xa19561952153a971a19561526532a971a19565935391)) = box18909_9_gram75_run0 := by decide +kernel

private theorem box18909_9_gram75_run : box18909_9_gram71_right.bind (run row18909Orientation.signs 11 0xa19561952153a971a19561526532a971a19565935391) = box18909_9_gram75_run0 :=
  box18909_9_gram75_run0_eq

private def box18909_9_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram75_run0 0 0 1 9 (38347196339642) false).map Grid.toRows)
private def box18909_9_gram75_left : Option (Grid 12) := box18909_9_gram75_leftRows.map Grid.ofRows
private theorem box18909_9_gram75_left_eq : splitChild? row18909Orientation.signs box18909_9_gram75_run0 0 0 1 9 (38347196339642) false = box18909_9_gram75_left := by decide +kernel

private def box18909_9_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram75_run0 0 0 1 9 (38347196339642) true).map Grid.toRows)
private def box18909_9_gram75_right : Option (Grid 12) := box18909_9_gram75_rightRows.map Grid.ofRows
private theorem box18909_9_gram75_right_eq : splitChild? row18909Orientation.signs box18909_9_gram75_run0 0 0 1 9 (38347196339642) true = box18909_9_gram75_right := by decide +kernel

private def box18909_9_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram75_left.bind (run row18909Orientation.signs 32 0xa198a8b6a1959865985386536532a691a971321086ba85a9a8b6a8956395a19585949853865321536172653272a1a69176917291a971a25185419231213032106395a19561947193215381436532549153914391a971925121303210))).map Grid.toRows)
private def box18909_9_gram76_run0 : Option (Grid 12) := box18909_9_gram76_run0Rows.map Grid.ofRows
private theorem box18909_9_gram76_run0_eq : (box18909_9_gram75_left.bind (run row18909Orientation.signs 32 0xa198a8b6a1959865985386536532a691a971321086ba85a9a8b6a8956395a19585949853865321536172653272a1a69176917291a971a25185419231213032106395a19561947193215381436532549153914391a971925121303210)) = box18909_9_gram76_run0 := by decide +kernel

private def box18909_9_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram76_run0.bind (run row18909Orientation.signs 14 0xa198a8b6a1959865985386536532a691a971321086ba85a9a8b6a895))).map Grid.toRows)
private def box18909_9_gram76_run32 : Option (Grid 12) := box18909_9_gram76_run32Rows.map Grid.ofRows
private theorem box18909_9_gram76_run32_eq : (box18909_9_gram76_run0.bind (run row18909Orientation.signs 14 0xa198a8b6a1959865985386536532a691a971321086ba85a9a8b6a895)) = box18909_9_gram76_run32 := by decide +kernel

private theorem box18909_9_gram76_run : box18909_9_gram75_left.bind (run row18909Orientation.signs 46 0xa198a8b6a1959865985386536532a691a971321086ba85a9a8b6a8956395a19585949853865321536172653272a1a69176917291a971a25185419231213032106395a19561947193215381436532549153914391a971925121303210) = box18909_9_gram76_run32 :=
  run_from_eq row18909Orientation.signs 32 14 0xa198a8b6a1959865985386536532a691a971321086ba85a9a8b6a8956395a19585949853865321536172653272a1a69176917291a971a25185419231213032106395a19561947193215381436532549153914391a971925121303210 box18909_9_gram76_run0_eq (box18909_9_gram76_run32_eq)

def box18909_9_gram76 : Tree 12 := .close 46 0xa198a8b6a1959865985386536532a691a971321086ba85a9a8b6a8956395a19585949853865321536172653272a1a69176917291a971a25185419231213032106395a19561947193215381436532549153914391a971925121303210
private theorem box18909_9_gram76_checked : box18909_9_gram76.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram75_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram76_run (by decide +kernel)

private def box18909_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram75_right.bind (run row18909Orientation.signs 12 0x312021966195619464539253653254915391439192513210))).map Grid.toRows)
private def box18909_9_gram77_run0 : Option (Grid 12) := box18909_9_gram77_run0Rows.map Grid.ofRows
private theorem box18909_9_gram77_run0_eq : (box18909_9_gram75_right.bind (run row18909Orientation.signs 12 0x312021966195619464539253653254915391439192513210)) = box18909_9_gram77_run0 := by decide +kernel

private theorem box18909_9_gram77_run : box18909_9_gram75_right.bind (run row18909Orientation.signs 12 0x312021966195619464539253653254915391439192513210) = box18909_9_gram77_run0 :=
  box18909_9_gram77_run0_eq

def box18909_9_gram77 : Tree 12 := .close 12 0x312021966195619464539253653254915391439192513210
private theorem box18909_9_gram77_checked : box18909_9_gram77.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram75_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram77_run (by decide +kernel)

def box18909_9_gram75 : Tree 12 := .split 11 0xa19561952153a971a19561526532a971a19565935391 1 9 (38347196339642) box18909_9_gram76 box18909_9_gram77
private theorem box18909_9_gram75_checked : box18909_9_gram75.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram71_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram75_run box18909_9_gram75_left_eq box18909_9_gram75_right_eq box18909_9_gram76_checked box18909_9_gram77_checked

def box18909_9_gram71 : Tree 12 := .split 6 0x63906397a175759371939031 5 9 (46267380036250) box18909_9_gram72 box18909_9_gram75
private theorem box18909_9_gram71_checked : box18909_9_gram71.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram70_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram71_run box18909_9_gram71_left_eq box18909_9_gram71_right_eq box18909_9_gram72_checked box18909_9_gram75_checked

private def box18909_9_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram70_right.bind (run row18909Orientation.signs 20 0x76936593619363926390925360529051502121303210215372515031213032107593215353919031))).map Grid.toRows)
private def box18909_9_gram78_run0 : Option (Grid 12) := box18909_9_gram78_run0Rows.map Grid.ofRows
private theorem box18909_9_gram78_run0_eq : (box18909_9_gram70_right.bind (run row18909Orientation.signs 20 0x76936593619363926390925360529051502121303210215372515031213032107593215353919031)) = box18909_9_gram78_run0 := by decide +kernel

private theorem box18909_9_gram78_run : box18909_9_gram70_right.bind (run row18909Orientation.signs 20 0x76936593619363926390925360529051502121303210215372515031213032107593215353919031) = box18909_9_gram78_run0 :=
  box18909_9_gram78_run0_eq

private def box18909_9_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram78_run0 0 0 5 9 (46267380036250) false).map Grid.toRows)
private def box18909_9_gram78_left : Option (Grid 12) := box18909_9_gram78_leftRows.map Grid.ofRows
private theorem box18909_9_gram78_left_eq : splitChild? row18909Orientation.signs box18909_9_gram78_run0 0 0 5 9 (46267380036250) false = box18909_9_gram78_left := by decide +kernel

private def box18909_9_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram78_run0 0 0 5 9 (46267380036250) true).map Grid.toRows)
private def box18909_9_gram78_right : Option (Grid 12) := box18909_9_gram78_rightRows.map Grid.ofRows
private theorem box18909_9_gram78_right_eq : splitChild? row18909Orientation.signs box18909_9_gram78_run0 0 0 5 9 (46267380036250) true = box18909_9_gram78_right := by decide +kernel

private def box18909_9_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram78_left.bind (run row18909Orientation.signs 32 0x21969253617276912130321072962196729392536172769121303210729621967293925361727691213032106172769121306172729392533210215376915391))).map Grid.toRows)
private def box18909_9_gram79_run0 : Option (Grid 12) := box18909_9_gram79_run0Rows.map Grid.ofRows
private theorem box18909_9_gram79_run0_eq : (box18909_9_gram78_left.bind (run row18909Orientation.signs 32 0x21969253617276912130321072962196729392536172769121303210729621967293925361727691213032106172769121306172729392533210215376915391)) = box18909_9_gram79_run0 := by decide +kernel

private theorem box18909_9_gram79_run : box18909_9_gram78_left.bind (run row18909Orientation.signs 32 0x21969253617276912130321072962196729392536172769121303210729621967293925361727691213032106172769121306172729392533210215376915391) = box18909_9_gram79_run0 :=
  box18909_9_gram79_run0_eq

private def box18909_9_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram79_run0 0 0 1 9 (38347196339642) false).map Grid.toRows)
private def box18909_9_gram79_left : Option (Grid 12) := box18909_9_gram79_leftRows.map Grid.ofRows
private theorem box18909_9_gram79_left_eq : splitChild? row18909Orientation.signs box18909_9_gram79_run0 0 0 1 9 (38347196339642) false = box18909_9_gram79_left := by decide +kernel

private def box18909_9_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram79_run0 0 0 1 9 (38347196339642) true).map Grid.toRows)
private def box18909_9_gram79_right : Option (Grid 12) := box18909_9_gram79_rightRows.map Grid.ofRows
private theorem box18909_9_gram79_right_eq : splitChild? row18909Orientation.signs box18909_9_gram79_run0 0 0 1 9 (38347196339642) true = box18909_9_gram79_right := by decide +kernel

private def box18909_9_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram79_left.bind (run row18909Orientation.signs 32 0x98629832923182318640213032108296649598538653215385438143639260926532435192519051405185419231432121303210429621536491549153919251923121303210))).map Grid.toRows)
private def box18909_9_gram80_run0 : Option (Grid 12) := box18909_9_gram80_run0Rows.map Grid.ofRows
private theorem box18909_9_gram80_run0_eq : (box18909_9_gram79_left.bind (run row18909Orientation.signs 32 0x98629832923182318640213032108296649598538653215385438143639260926532435192519051405185419231432121303210429621536491549153919251923121303210)) = box18909_9_gram80_run0 := by decide +kernel

private def box18909_9_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram80_run0.bind (run row18909Orientation.signs 3 0x986298329231))).map Grid.toRows)
private def box18909_9_gram80_run32 : Option (Grid 12) := box18909_9_gram80_run32Rows.map Grid.ofRows
private theorem box18909_9_gram80_run32_eq : (box18909_9_gram80_run0.bind (run row18909Orientation.signs 3 0x986298329231)) = box18909_9_gram80_run32 := by decide +kernel

private theorem box18909_9_gram80_run : box18909_9_gram79_left.bind (run row18909Orientation.signs 35 0x98629832923182318640213032108296649598538653215385438143639260926532435192519051405185419231432121303210429621536491549153919251923121303210) = box18909_9_gram80_run32 :=
  run_from_eq row18909Orientation.signs 32 3 0x98629832923182318640213032108296649598538653215385438143639260926532435192519051405185419231432121303210429621536491549153919251923121303210 box18909_9_gram80_run0_eq (box18909_9_gram80_run32_eq)

def box18909_9_gram80 : Tree 12 := .close 35 0x98629832923182318640213032108296649598538653215385438143639260926532435192519051405185419231432121303210429621536491549153919251923121303210
private theorem box18909_9_gram80_checked : box18909_9_gram80.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram79_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram80_run (by decide +kernel)

private def box18909_9_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram79_right.bind (run row18909Orientation.signs 6 0x219661946453653254914391))).map Grid.toRows)
private def box18909_9_gram81_run0 : Option (Grid 12) := box18909_9_gram81_run0Rows.map Grid.ofRows
private theorem box18909_9_gram81_run0_eq : (box18909_9_gram79_right.bind (run row18909Orientation.signs 6 0x219661946453653254914391)) = box18909_9_gram81_run0 := by decide +kernel

private theorem box18909_9_gram81_run : box18909_9_gram79_right.bind (run row18909Orientation.signs 6 0x219661946453653254914391) = box18909_9_gram81_run0 :=
  box18909_9_gram81_run0_eq

def box18909_9_gram81 : Tree 12 := .close 6 0x219661946453653254914391
private theorem box18909_9_gram81_checked : box18909_9_gram81.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram79_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram81_run (by decide +kernel)

def box18909_9_gram79 : Tree 12 := .split 32 0x21969253617276912130321072962196729392536172769121303210729621967293925361727691213032106172769121306172729392533210215376915391 1 9 (38347196339642) box18909_9_gram80 box18909_9_gram81
private theorem box18909_9_gram79_checked : box18909_9_gram79.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram78_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram79_run box18909_9_gram79_left_eq box18909_9_gram79_right_eq box18909_9_gram80_checked box18909_9_gram81_checked

private def box18909_9_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram78_right.bind (run row18909Orientation.signs 19 0x2130321063952153617265327691617221303210729392532153769153917291925121303210))).map Grid.toRows)
private def box18909_9_gram82_run0 : Option (Grid 12) := box18909_9_gram82_run0Rows.map Grid.ofRows
private theorem box18909_9_gram82_run0_eq : (box18909_9_gram78_right.bind (run row18909Orientation.signs 19 0x2130321063952153617265327691617221303210729392532153769153917291925121303210)) = box18909_9_gram82_run0 := by decide +kernel

private theorem box18909_9_gram82_run : box18909_9_gram78_right.bind (run row18909Orientation.signs 19 0x2130321063952153617265327691617221303210729392532153769153917291925121303210) = box18909_9_gram82_run0 :=
  box18909_9_gram82_run0_eq

private def box18909_9_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram82_run0 0 0 1 9 (38347196339642) false).map Grid.toRows)
private def box18909_9_gram82_left : Option (Grid 12) := box18909_9_gram82_leftRows.map Grid.ofRows
private theorem box18909_9_gram82_left_eq : splitChild? row18909Orientation.signs box18909_9_gram82_run0 0 0 1 9 (38347196339642) false = box18909_9_gram82_left := by decide +kernel

private def box18909_9_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram82_run0 0 0 1 9 (38347196339642) true).map Grid.toRows)
private def box18909_9_gram82_right : Option (Grid 12) := box18909_9_gram82_rightRows.map Grid.ofRows
private theorem box18909_9_gram82_right_eq : splitChild? row18909Orientation.signs box18909_9_gram82_run0 0 0 1 9 (38347196339642) true = box18909_9_gram82_right := by decide +kernel

private def box18909_9_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram82_left.bind (run row18909Orientation.signs 7 0x9152925192312130321021939251))).map Grid.toRows)
private def box18909_9_gram83_run0 : Option (Grid 12) := box18909_9_gram83_run0Rows.map Grid.ofRows
private theorem box18909_9_gram83_run0_eq : (box18909_9_gram82_left.bind (run row18909Orientation.signs 7 0x9152925192312130321021939251)) = box18909_9_gram83_run0 := by decide +kernel

private theorem box18909_9_gram83_run : box18909_9_gram82_left.bind (run row18909Orientation.signs 7 0x9152925192312130321021939251) = box18909_9_gram83_run0 :=
  box18909_9_gram83_run0_eq

def box18909_9_gram83 : Tree 12 := .close 7 0x9152925192312130321021939251
private theorem box18909_9_gram83_checked : box18909_9_gram83.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram82_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram83_run (by decide +kernel)

private def box18909_9_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram82_right.bind (run row18909Orientation.signs 11 0x21966194645392536172653276915491539121303210))).map Grid.toRows)
private def box18909_9_gram84_run0 : Option (Grid 12) := box18909_9_gram84_run0Rows.map Grid.ofRows
private theorem box18909_9_gram84_run0_eq : (box18909_9_gram82_right.bind (run row18909Orientation.signs 11 0x21966194645392536172653276915491539121303210)) = box18909_9_gram84_run0 := by decide +kernel

private theorem box18909_9_gram84_run : box18909_9_gram82_right.bind (run row18909Orientation.signs 11 0x21966194645392536172653276915491539121303210) = box18909_9_gram84_run0 :=
  box18909_9_gram84_run0_eq

def box18909_9_gram84 : Tree 12 := .close 11 0x21966194645392536172653276915491539121303210
private theorem box18909_9_gram84_checked : box18909_9_gram84.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram82_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram84_run (by decide +kernel)

def box18909_9_gram82 : Tree 12 := .split 19 0x2130321063952153617265327691617221303210729392532153769153917291925121303210 1 9 (38347196339642) box18909_9_gram83 box18909_9_gram84
private theorem box18909_9_gram82_checked : box18909_9_gram82.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram78_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram82_run box18909_9_gram82_left_eq box18909_9_gram82_right_eq box18909_9_gram83_checked box18909_9_gram84_checked

def box18909_9_gram78 : Tree 12 := .split 20 0x76936593619363926390925360529051502121303210215372515031213032107593215353919031 5 9 (46267380036250) box18909_9_gram79 box18909_9_gram82
private theorem box18909_9_gram78_checked : box18909_9_gram78.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram70_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram78_run box18909_9_gram78_left_eq box18909_9_gram78_right_eq box18909_9_gram79_checked box18909_9_gram82_checked

def box18909_9_gram70 : Tree 12 := .split 1 0x6194 3 9 (-80877950296742) box18909_9_gram71 box18909_9_gram78
private theorem box18909_9_gram70_checked : box18909_9_gram70.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram69_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram70_run box18909_9_gram70_left_eq box18909_9_gram70_right_eq box18909_9_gram71_checked box18909_9_gram78_checked

private def box18909_9_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram69_right.bind (run row18909Orientation.signs 3 0x435154919051))).map Grid.toRows)
private def box18909_9_gram85_run0 : Option (Grid 12) := box18909_9_gram85_run0Rows.map Grid.ofRows
private theorem box18909_9_gram85_run0_eq : (box18909_9_gram69_right.bind (run row18909Orientation.signs 3 0x435154919051)) = box18909_9_gram85_run0 := by decide +kernel

private theorem box18909_9_gram85_run : box18909_9_gram69_right.bind (run row18909Orientation.signs 3 0x435154919051) = box18909_9_gram85_run0 :=
  box18909_9_gram85_run0_eq

private def box18909_9_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram85_run0 0 0 3 9 (-80877950296742) false).map Grid.toRows)
private def box18909_9_gram85_left : Option (Grid 12) := box18909_9_gram85_leftRows.map Grid.ofRows
private theorem box18909_9_gram85_left_eq : splitChild? row18909Orientation.signs box18909_9_gram85_run0 0 0 3 9 (-80877950296742) false = box18909_9_gram85_left := by decide +kernel

private def box18909_9_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram85_run0 0 0 3 9 (-80877950296742) true).map Grid.toRows)
private def box18909_9_gram85_right : Option (Grid 12) := box18909_9_gram85_rightRows.map Grid.ofRows
private theorem box18909_9_gram85_right_eq : splitChild? row18909Orientation.signs box18909_9_gram85_run0 0 0 3 9 (-80877950296742) true = box18909_9_gram85_right := by decide +kernel

private def box18909_9_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram85_left.bind (run row18909Orientation.signs 18 0x615265326591213032102196639561956194645392536152653263976593539143916390))).map Grid.toRows)
private def box18909_9_gram86_run0 : Option (Grid 12) := box18909_9_gram86_run0Rows.map Grid.ofRows
private theorem box18909_9_gram86_run0_eq : (box18909_9_gram85_left.bind (run row18909Orientation.signs 18 0x615265326591213032102196639561956194645392536152653263976593539143916390)) = box18909_9_gram86_run0 := by decide +kernel

private theorem box18909_9_gram86_run : box18909_9_gram85_left.bind (run row18909Orientation.signs 18 0x615265326591213032102196639561956194645392536152653263976593539143916390) = box18909_9_gram86_run0 :=
  box18909_9_gram86_run0_eq

def box18909_9_gram86 : Tree 12 := .close 18 0x615265326591213032102196639561956194645392536152653263976593539143916390
private theorem box18909_9_gram86_checked : box18909_9_gram86.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram85_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram86_run (by decide +kernel)

private def box18909_9_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram85_right.bind (run row18909Orientation.signs 3 0x215353914391))).map Grid.toRows)
private def box18909_9_gram87_run0 : Option (Grid 12) := box18909_9_gram87_run0Rows.map Grid.ofRows
private theorem box18909_9_gram87_run0_eq : (box18909_9_gram85_right.bind (run row18909Orientation.signs 3 0x215353914391)) = box18909_9_gram87_run0 := by decide +kernel

private theorem box18909_9_gram87_run : box18909_9_gram85_right.bind (run row18909Orientation.signs 3 0x215353914391) = box18909_9_gram87_run0 :=
  box18909_9_gram87_run0_eq

private def box18909_9_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram87_run0 0 0 5 9 (46267380036250) false).map Grid.toRows)
private def box18909_9_gram87_left : Option (Grid 12) := box18909_9_gram87_leftRows.map Grid.ofRows
private theorem box18909_9_gram87_left_eq : splitChild? row18909Orientation.signs box18909_9_gram87_run0 0 0 5 9 (46267380036250) false = box18909_9_gram87_left := by decide +kernel

private def box18909_9_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram87_run0 0 0 5 9 (46267380036250) true).map Grid.toRows)
private def box18909_9_gram87_right : Option (Grid 12) := box18909_9_gram87_rightRows.map Grid.ofRows
private theorem box18909_9_gram87_right_eq : splitChild? row18909Orientation.signs box18909_9_gram87_run0 0 0 5 9 (46267380036250) true = box18909_9_gram87_right := by decide +kernel

private def box18909_9_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram87_left.bind (run row18909Orientation.signs 19 0x2196619591656594619464536152653263916194659364936392639092536052503154915391))).map Grid.toRows)
private def box18909_9_gram88_run0 : Option (Grid 12) := box18909_9_gram88_run0Rows.map Grid.ofRows
private theorem box18909_9_gram88_run0_eq : (box18909_9_gram87_left.bind (run row18909Orientation.signs 19 0x2196619591656594619464536152653263916194659364936392639092536052503154915391)) = box18909_9_gram88_run0 := by decide +kernel

private theorem box18909_9_gram88_run : box18909_9_gram87_left.bind (run row18909Orientation.signs 19 0x2196619591656594619464536152653263916194659364936392639092536052503154915391) = box18909_9_gram88_run0 :=
  box18909_9_gram88_run0_eq

def box18909_9_gram88 : Tree 12 := .close 19 0x2196619591656594619464536152653263916194659364936392639092536052503154915391
private theorem box18909_9_gram88_checked : box18909_9_gram88.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram87_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram88_run (by decide +kernel)

private def box18909_9_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram87_right.bind (run row18909Orientation.signs 20 0x95329261213032102196619561946453615265326391619465936493639263906092925390513210))).map Grid.toRows)
private def box18909_9_gram89_run0 : Option (Grid 12) := box18909_9_gram89_run0Rows.map Grid.ofRows
private theorem box18909_9_gram89_run0_eq : (box18909_9_gram87_right.bind (run row18909Orientation.signs 20 0x95329261213032102196619561946453615265326391619465936493639263906092925390513210)) = box18909_9_gram89_run0 := by decide +kernel

private theorem box18909_9_gram89_run : box18909_9_gram87_right.bind (run row18909Orientation.signs 20 0x95329261213032102196619561946453615265326391619465936493639263906092925390513210) = box18909_9_gram89_run0 :=
  box18909_9_gram89_run0_eq

def box18909_9_gram89 : Tree 12 := .close 20 0x95329261213032102196619561946453615265326391619465936493639263906092925390513210
private theorem box18909_9_gram89_checked : box18909_9_gram89.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram87_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram89_run (by decide +kernel)

def box18909_9_gram87 : Tree 12 := .split 3 0x215353914391 5 9 (46267380036250) box18909_9_gram88 box18909_9_gram89
private theorem box18909_9_gram87_checked : box18909_9_gram87.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram85_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram87_run box18909_9_gram87_left_eq box18909_9_gram87_right_eq box18909_9_gram88_checked box18909_9_gram89_checked

def box18909_9_gram85 : Tree 12 := .split 3 0x435154919051 3 9 (-80877950296742) box18909_9_gram86 box18909_9_gram87
private theorem box18909_9_gram85_checked : box18909_9_gram85.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram69_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram85_run box18909_9_gram85_left_eq box18909_9_gram85_right_eq box18909_9_gram86_checked box18909_9_gram87_checked

def box18909_9_gram69 : Tree 12 := .split 0 0x0 1 9 (53376985817371) box18909_9_gram70 box18909_9_gram85
private theorem box18909_9_gram69_checked : box18909_9_gram69.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram51_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram69_run box18909_9_gram69_left_eq box18909_9_gram69_right_eq box18909_9_gram70_checked box18909_9_gram85_checked

def box18909_9_gram51 : Tree 12 := .split 1 0x6397 5 9 (29479273548005) box18909_9_gram52 box18909_9_gram69
theorem box18909_9_gram51_checked : box18909_9_gram51.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram50_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram51_run box18909_9_gram51_left_eq box18909_9_gram51_right_eq box18909_9_gram52_checked box18909_9_gram69_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
