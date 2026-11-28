module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box02.Bounds

/-! # Gram checks for row 27919 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram0_left.bind (run row27919Orientation.signs 3 0xb286b7818271))).map Grid.toRows)
private def box27919_2_gram1_run0 : Option (Grid 12) := box27919_2_gram1_run0Rows.map Grid.ofRows
private theorem box27919_2_gram1_run0_eq : (box27919_2_gram0_left.bind (run row27919Orientation.signs 3 0xb286b7818271)) = box27919_2_gram1_run0 := by decide +kernel

private theorem box27919_2_gram1_run : box27919_2_gram0_left.bind (run row27919Orientation.signs 3 0xb286b7818271) = box27919_2_gram1_run0 :=
  box27919_2_gram1_run0_eq

private def box27919_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram1_run0 0 0 3 7 (82005977891477) false).map Grid.toRows)
private def box27919_2_gram1_left : Option (Grid 12) := box27919_2_gram1_leftRows.map Grid.ofRows
private theorem box27919_2_gram1_left_eq : splitChild? row27919Orientation.signs box27919_2_gram1_run0 0 0 3 7 (82005977891477) false = box27919_2_gram1_left := by decide +kernel

private def box27919_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram1_run0 0 0 3 7 (82005977891477) true).map Grid.toRows)
private def box27919_2_gram1_right : Option (Grid 12) := box27919_2_gram1_rightRows.map Grid.ofRows
private theorem box27919_2_gram1_right_eq : splitChild? row27919Orientation.signs box27919_2_gram1_run0 0 0 3 7 (82005977891477) true = box27919_2_gram1_right := by decide +kernel

private theorem box27919_2_gram2_run : box27919_2_gram1_left.bind (run row27919Orientation.signs 0 0x0) = box27919_2_gram1_left :=
  run_from_zero row27919Orientation.signs 0 box27919_2_gram1_left

private def box27919_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram1_left 0 0 1 7 (-157151860105217) false).map Grid.toRows)
private def box27919_2_gram2_left : Option (Grid 12) := box27919_2_gram2_leftRows.map Grid.ofRows
private theorem box27919_2_gram2_left_eq : splitChild? row27919Orientation.signs box27919_2_gram1_left 0 0 1 7 (-157151860105217) false = box27919_2_gram2_left := by decide +kernel

private def box27919_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram1_left 0 0 1 7 (-157151860105217) true).map Grid.toRows)
private def box27919_2_gram2_right : Option (Grid 12) := box27919_2_gram2_rightRows.map Grid.ofRows
private theorem box27919_2_gram2_right_eq : splitChild? row27919Orientation.signs box27919_2_gram1_left 0 0 1 7 (-157151860105217) true = box27919_2_gram2_right := by decide +kernel

private def box27919_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram2_left.bind (run row27919Orientation.signs 2 0x80628271))).map Grid.toRows)
private def box27919_2_gram3_run0 : Option (Grid 12) := box27919_2_gram3_run0Rows.map Grid.ofRows
private theorem box27919_2_gram3_run0_eq : (box27919_2_gram2_left.bind (run row27919Orientation.signs 2 0x80628271)) = box27919_2_gram3_run0 := by decide +kernel

private theorem box27919_2_gram3_run : box27919_2_gram2_left.bind (run row27919Orientation.signs 2 0x80628271) = box27919_2_gram3_run0 :=
  box27919_2_gram3_run0_eq

def box27919_2_gram3 : Tree 12 := .close 2 0x80628271
private theorem box27919_2_gram3_checked : box27919_2_gram3.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box27919_2_gram3_run (by decide +kernel)

private def box27919_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram2_right.bind (run row27919Orientation.signs 1 0xb175))).map Grid.toRows)
private def box27919_2_gram4_run0 : Option (Grid 12) := box27919_2_gram4_run0Rows.map Grid.ofRows
private theorem box27919_2_gram4_run0_eq : (box27919_2_gram2_right.bind (run row27919Orientation.signs 1 0xb175)) = box27919_2_gram4_run0 := by decide +kernel

private theorem box27919_2_gram4_run : box27919_2_gram2_right.bind (run row27919Orientation.signs 1 0xb175) = box27919_2_gram4_run0 :=
  box27919_2_gram4_run0_eq

private def box27919_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram4_run0 0 0 3 7 (48879753907681) false).map Grid.toRows)
private def box27919_2_gram4_left : Option (Grid 12) := box27919_2_gram4_leftRows.map Grid.ofRows
private theorem box27919_2_gram4_left_eq : splitChild? row27919Orientation.signs box27919_2_gram4_run0 0 0 3 7 (48879753907681) false = box27919_2_gram4_left := by decide +kernel

private def box27919_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram4_run0 0 0 3 7 (48879753907681) true).map Grid.toRows)
private def box27919_2_gram4_right : Option (Grid 12) := box27919_2_gram4_rightRows.map Grid.ofRows
private theorem box27919_2_gram4_right_eq : splitChild? row27919Orientation.signs box27919_2_gram4_run0 0 0 3 7 (48879753907681) true = box27919_2_gram4_right := by decide +kernel

private theorem box27919_2_gram5_run : box27919_2_gram4_left.bind (run row27919Orientation.signs 0 0x0) = box27919_2_gram4_left :=
  run_from_zero row27919Orientation.signs 0 box27919_2_gram4_left

private def box27919_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram4_left 0 0 1 7 (-133738360248408) false).map Grid.toRows)
private def box27919_2_gram5_left : Option (Grid 12) := box27919_2_gram5_leftRows.map Grid.ofRows
private theorem box27919_2_gram5_left_eq : splitChild? row27919Orientation.signs box27919_2_gram4_left 0 0 1 7 (-133738360248408) false = box27919_2_gram5_left := by decide +kernel

private def box27919_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram4_left 0 0 1 7 (-133738360248408) true).map Grid.toRows)
private def box27919_2_gram5_right : Option (Grid 12) := box27919_2_gram5_rightRows.map Grid.ofRows
private theorem box27919_2_gram5_right_eq : splitChild? row27919Orientation.signs box27919_2_gram4_left 0 0 1 7 (-133738360248408) true = box27919_2_gram5_right := by decide +kernel

private def box27919_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram5_left.bind (run row27919Orientation.signs 32 0x502197402130321052739753b281b0514051403153215021945043502130321050212130321040518541504150212130b175b781547143718271327170313210))).map Grid.toRows)
private def box27919_2_gram6_run0 : Option (Grid 12) := box27919_2_gram6_run0Rows.map Grid.ofRows
private theorem box27919_2_gram6_run0_eq : (box27919_2_gram5_left.bind (run row27919Orientation.signs 32 0x502197402130321052739753b281b0514051403153215021945043502130321050212130321040518541504150212130b175b781547143718271327170313210)) = box27919_2_gram6_run0 := by decide +kernel

private theorem box27919_2_gram6_run : box27919_2_gram5_left.bind (run row27919Orientation.signs 32 0x502197402130321052739753b281b0514051403153215021945043502130321050212130321040518541504150212130b175b781547143718271327170313210) = box27919_2_gram6_run0 :=
  box27919_2_gram6_run0_eq

private def box27919_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram6_run0 0 0 3 7 (32316641915783) false).map Grid.toRows)
private def box27919_2_gram6_left : Option (Grid 12) := box27919_2_gram6_leftRows.map Grid.ofRows
private theorem box27919_2_gram6_left_eq : splitChild? row27919Orientation.signs box27919_2_gram6_run0 0 0 3 7 (32316641915783) false = box27919_2_gram6_left := by decide +kernel

private def box27919_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram6_run0 0 0 3 7 (32316641915783) true).map Grid.toRows)
private def box27919_2_gram6_right : Option (Grid 12) := box27919_2_gram6_rightRows.map Grid.ofRows
private theorem box27919_2_gram6_right_eq : splitChild? row27919Orientation.signs box27919_2_gram6_run0 0 0 3 7 (32316641915783) true = box27919_2_gram6_right := by decide +kernel

private def box27919_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram6_left.bind (run row27919Orientation.signs 22 0xa2b15341b49054909740a1945273917390739753b45153415490945097409175403190735073975343717031))).map Grid.toRows)
private def box27919_2_gram7_run0 : Option (Grid 12) := box27919_2_gram7_run0Rows.map Grid.ofRows
private theorem box27919_2_gram7_run0_eq : (box27919_2_gram6_left.bind (run row27919Orientation.signs 22 0xa2b15341b49054909740a1945273917390739753b45153415490945097409175403190735073975343717031)) = box27919_2_gram7_run0 := by decide +kernel

private theorem box27919_2_gram7_run : box27919_2_gram6_left.bind (run row27919Orientation.signs 22 0xa2b15341b49054909740a1945273917390739753b45153415490945097409175403190735073975343717031) = box27919_2_gram7_run0 :=
  box27919_2_gram7_run0_eq

private def box27919_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram7_run0 0 0 1 7 (-145445110176813) false).map Grid.toRows)
private def box27919_2_gram7_left : Option (Grid 12) := box27919_2_gram7_leftRows.map Grid.ofRows
private theorem box27919_2_gram7_left_eq : splitChild? row27919Orientation.signs box27919_2_gram7_run0 0 0 1 7 (-145445110176813) false = box27919_2_gram7_left := by decide +kernel

private def box27919_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram7_run0 0 0 1 7 (-145445110176813) true).map Grid.toRows)
private def box27919_2_gram7_right : Option (Grid 12) := box27919_2_gram7_rightRows.map Grid.ofRows
private theorem box27919_2_gram7_right_eq : splitChild? row27919Orientation.signs box27919_2_gram7_run0 0 0 1 7 (-145445110176813) true = box27919_2_gram7_right := by decide +kernel

private def box27919_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram7_left.bind (run row27919Orientation.signs 29 0x95b2b271b7419231b49095402130321092b64095b1759175b09452732173b073907350739453b352b781b281b4715471437182713271b7517031))).map Grid.toRows)
private def box27919_2_gram8_run0 : Option (Grid 12) := box27919_2_gram8_run0Rows.map Grid.ofRows
private theorem box27919_2_gram8_run0_eq : (box27919_2_gram7_left.bind (run row27919Orientation.signs 29 0x95b2b271b7419231b49095402130321092b64095b1759175b09452732173b073907350739453b352b781b281b4715471437182713271b7517031)) = box27919_2_gram8_run0 := by decide +kernel

private theorem box27919_2_gram8_run : box27919_2_gram7_left.bind (run row27919Orientation.signs 29 0x95b2b271b7419231b49095402130321092b64095b1759175b09452732173b073907350739453b352b781b281b4715471437182713271b7517031) = box27919_2_gram8_run0 :=
  box27919_2_gram8_run0_eq

def box27919_2_gram8 : Tree 12 := .close 29 0x95b2b271b7419231b49095402130321092b64095b1759175b09452732173b073907350739453b352b781b281b4715471437182713271b7517031
private theorem box27919_2_gram8_checked : box27919_2_gram8.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box27919_2_gram8_run (by decide +kernel)

private def box27919_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram7_right.bind (run row27919Orientation.signs 28 0x321021a992b6b2a6a2959175a574a1749174a5739173975394539253a7915341ba219740a194527391739073975394535471537143717031))).map Grid.toRows)
private def box27919_2_gram9_run0 : Option (Grid 12) := box27919_2_gram9_run0Rows.map Grid.ofRows
private theorem box27919_2_gram9_run0_eq : (box27919_2_gram7_right.bind (run row27919Orientation.signs 28 0x321021a992b6b2a6a2959175a574a1749174a5739173975394539253a7915341ba219740a194527391739073975394535471537143717031)) = box27919_2_gram9_run0 := by decide +kernel

private theorem box27919_2_gram9_run : box27919_2_gram7_right.bind (run row27919Orientation.signs 28 0x321021a992b6b2a6a2959175a574a1749174a5739173975394539253a7915341ba219740a194527391739073975394535471537143717031) = box27919_2_gram9_run0 :=
  box27919_2_gram9_run0_eq

def box27919_2_gram9 : Tree 12 := .close 28 0x321021a992b6b2a6a2959175a574a1749174a5739173975394539253a7915341ba219740a194527391739073975394535471537143717031
private theorem box27919_2_gram9_checked : box27919_2_gram9.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box27919_2_gram9_run (by decide +kernel)

def box27919_2_gram7 : Tree 12 := .split 22 0xa2b15341b49054909740a1945273917390739753b45153415490945097409175403190735073975343717031 1 7 (-145445110176813) box27919_2_gram8 box27919_2_gram9
private theorem box27919_2_gram7_checked : box27919_2_gram7.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box27919_2_gram7_run box27919_2_gram7_left_eq box27919_2_gram7_right_eq box27919_2_gram8_checked box27919_2_gram9_checked

private def box27919_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram6_right.bind (run row27919Orientation.signs 32 0xa563a54365b24372a562a36263526532b2814251a2315321549021303210a3b963b9528743758175a19485738273965365b2b35263529152b281ba21b3215321954021306320321063b996b752878175a19485738273907397539253705376b265b291b2b35291526052b2814031b7218521b32153215021945097402130321082735273217390735073975392534371327170315321))).map Grid.toRows)
private def box27919_2_gram10_run0 : Option (Grid 12) := box27919_2_gram10_run0Rows.map Grid.ofRows
private theorem box27919_2_gram10_run0_eq : (box27919_2_gram6_right.bind (run row27919Orientation.signs 32 0xa563a54365b24372a562a36263526532b2814251a2315321549021303210a3b963b9528743758175a19485738273965365b2b35263529152b281ba21b3215321954021306320321063b996b752878175a19485738273907397539253705376b265b291b2b35291526052b2814031b7218521b32153215021945097402130321082735273217390735073975392534371327170315321)) = box27919_2_gram10_run0 := by decide +kernel

private def box27919_2_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram10_run0.bind (run row27919Orientation.signs 32 0xa563a54365b24372a562a36263526532b2814251a2315321549021303210a3b963b9528743758175a19485738273965365b2b35263529152b281ba21b3215321954021306320321063b996b752878175a19485738273))).map Grid.toRows)
private def box27919_2_gram10_run32 : Option (Grid 12) := box27919_2_gram10_run32Rows.map Grid.ofRows
private theorem box27919_2_gram10_run32_eq : (box27919_2_gram10_run0.bind (run row27919Orientation.signs 32 0xa563a54365b24372a562a36263526532b2814251a2315321549021303210a3b963b9528743758175a19485738273965365b2b35263529152b281ba21b3215321954021306320321063b996b752878175a19485738273)) = box27919_2_gram10_run32 := by decide +kernel

private def box27919_2_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram10_run32.bind (run row27919Orientation.signs 11 0xa563a54365b24372a562a36263526532b2814251a231))).map Grid.toRows)
private def box27919_2_gram10_run64 : Option (Grid 12) := box27919_2_gram10_run64Rows.map Grid.ofRows
private theorem box27919_2_gram10_run64_eq : (box27919_2_gram10_run32.bind (run row27919Orientation.signs 11 0xa563a54365b24372a562a36263526532b2814251a231)) = box27919_2_gram10_run64 := by decide +kernel

private theorem box27919_2_gram10_run : box27919_2_gram6_right.bind (run row27919Orientation.signs 75 0xa563a54365b24372a562a36263526532b2814251a2315321549021303210a3b963b9528743758175a19485738273965365b2b35263529152b281ba21b3215321954021306320321063b996b752878175a19485738273907397539253705376b265b291b2b35291526052b2814031b7218521b32153215021945097402130321082735273217390735073975392534371327170315321) = box27919_2_gram10_run64 :=
  run_from_eq row27919Orientation.signs 32 43 0xa563a54365b24372a562a36263526532b2814251a2315321549021303210a3b963b9528743758175a19485738273965365b2b35263529152b281ba21b3215321954021306320321063b996b752878175a19485738273907397539253705376b265b291b2b35291526052b2814031b7218521b32153215021945097402130321082735273217390735073975392534371327170315321 box27919_2_gram10_run0_eq (run_from_eq row27919Orientation.signs 32 11 0xa563a54365b24372a562a36263526532b2814251a2315321549021303210a3b963b9528743758175a19485738273965365b2b35263529152b281ba21b3215321954021306320321063b996b752878175a19485738273 box27919_2_gram10_run32_eq (box27919_2_gram10_run64_eq))

def box27919_2_gram10 : Tree 12 := .close 75 0xa563a54365b24372a562a36263526532b2814251a2315321549021303210a3b963b9528743758175a19485738273965365b2b35263529152b281ba21b3215321954021306320321063b996b752878175a19485738273907397539253705376b265b291b2b35291526052b2814031b7218521b32153215021945097402130321082735273217390735073975392534371327170315321
private theorem box27919_2_gram10_checked : box27919_2_gram10.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box27919_2_gram10_run (by decide +kernel)

def box27919_2_gram6 : Tree 12 := .split 32 0x502197402130321052739753b281b0514051403153215021945043502130321050212130321040518541504150212130b175b781547143718271327170313210 3 7 (32316641915783) box27919_2_gram7 box27919_2_gram10
private theorem box27919_2_gram6_checked : box27919_2_gram6.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box27919_2_gram6_run box27919_2_gram6_left_eq box27919_2_gram6_right_eq box27919_2_gram7_checked box27919_2_gram10_checked

private def box27919_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram5_right.bind (run row27919Orientation.signs 3 0x945043755471))).map Grid.toRows)
private def box27919_2_gram11_run0 : Option (Grid 12) := box27919_2_gram11_run0Rows.map Grid.ofRows
private theorem box27919_2_gram11_run0_eq : (box27919_2_gram5_right.bind (run row27919Orientation.signs 3 0x945043755471)) = box27919_2_gram11_run0 := by decide +kernel

private theorem box27919_2_gram11_run : box27919_2_gram5_right.bind (run row27919Orientation.signs 3 0x945043755471) = box27919_2_gram11_run0 :=
  box27919_2_gram11_run0_eq

private def box27919_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram11_run0 0 0 3 7 (32316641915783) false).map Grid.toRows)
private def box27919_2_gram11_left : Option (Grid 12) := box27919_2_gram11_leftRows.map Grid.ofRows
private theorem box27919_2_gram11_left_eq : splitChild? row27919Orientation.signs box27919_2_gram11_run0 0 0 3 7 (32316641915783) false = box27919_2_gram11_left := by decide +kernel

private def box27919_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram11_run0 0 0 3 7 (32316641915783) true).map Grid.toRows)
private def box27919_2_gram11_right : Option (Grid 12) := box27919_2_gram11_rightRows.map Grid.ofRows
private theorem box27919_2_gram11_right_eq : splitChild? row27919Orientation.signs box27919_2_gram11_run0 0 0 3 7 (32316641915783) true = box27919_2_gram11_right := by decide +kernel

private def box27919_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram11_left.bind (run row27919Orientation.signs 16 0x917397535341403192b643755341437553414375534132709740945343717031))).map Grid.toRows)
private def box27919_2_gram12_run0 : Option (Grid 12) := box27919_2_gram12_run0Rows.map Grid.ofRows
private theorem box27919_2_gram12_run0_eq : (box27919_2_gram11_left.bind (run row27919Orientation.signs 16 0x917397535341403192b643755341437553414375534132709740945343717031)) = box27919_2_gram12_run0 := by decide +kernel

private theorem box27919_2_gram12_run : box27919_2_gram11_left.bind (run row27919Orientation.signs 16 0x917397535341403192b643755341437553414375534132709740945343717031) = box27919_2_gram12_run0 :=
  box27919_2_gram12_run0_eq

private def box27919_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram12_run0 0 0 1 7 (-122031610320004) false).map Grid.toRows)
private def box27919_2_gram12_left : Option (Grid 12) := box27919_2_gram12_leftRows.map Grid.ofRows
private theorem box27919_2_gram12_left_eq : splitChild? row27919Orientation.signs box27919_2_gram12_run0 0 0 1 7 (-122031610320004) false = box27919_2_gram12_left := by decide +kernel

private def box27919_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram12_run0 0 0 1 7 (-122031610320004) true).map Grid.toRows)
private def box27919_2_gram12_right : Option (Grid 12) := box27919_2_gram12_rightRows.map Grid.ofRows
private theorem box27919_2_gram12_right_eq : splitChild? row27919Orientation.signs box27919_2_gram12_run0 0 0 1 7 (-122031610320004) true = box27919_2_gram12_right := by decide +kernel

private def box27919_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram12_left.bind (run row27919Orientation.signs 32 0xa231a3212130321021a992b6a395a295a574a274a174917491732173975392534253a791534132709740b287a1945273917394539143b78154714371827132717031))).map Grid.toRows)
private def box27919_2_gram13_run0 : Option (Grid 12) := box27919_2_gram13_run0Rows.map Grid.ofRows
private theorem box27919_2_gram13_run0_eq : (box27919_2_gram12_left.bind (run row27919Orientation.signs 32 0xa231a3212130321021a992b6a395a295a574a274a174917491732173975392534253a791534132709740b287a1945273917394539143b78154714371827132717031)) = box27919_2_gram13_run0 := by decide +kernel

private def box27919_2_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram13_run0.bind (run row27919Orientation.signs 1 0xa231))).map Grid.toRows)
private def box27919_2_gram13_run32 : Option (Grid 12) := box27919_2_gram13_run32Rows.map Grid.ofRows
private theorem box27919_2_gram13_run32_eq : (box27919_2_gram13_run0.bind (run row27919Orientation.signs 1 0xa231)) = box27919_2_gram13_run32 := by decide +kernel

private theorem box27919_2_gram13_run : box27919_2_gram12_left.bind (run row27919Orientation.signs 33 0xa231a3212130321021a992b6a395a295a574a274a174917491732173975392534253a791534132709740b287a1945273917394539143b78154714371827132717031) = box27919_2_gram13_run32 :=
  run_from_eq row27919Orientation.signs 32 1 0xa231a3212130321021a992b6a395a295a574a274a174917491732173975392534253a791534132709740b287a1945273917394539143b78154714371827132717031 box27919_2_gram13_run0_eq (box27919_2_gram13_run32_eq)

def box27919_2_gram13 : Tree 12 := .close 33 0xa231a3212130321021a992b6a395a295a574a274a174917491732173975392534253a791534132709740b287a1945273917394539143b78154714371827132717031
private theorem box27919_2_gram13_checked : box27919_2_gram13.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box27919_2_gram13_run (by decide +kernel)

private def box27919_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram12_right.bind (run row27919Orientation.signs 20 0x321021a992a532a5a395a295a574a174527392532153a79153413270a19494539143547143717031))).map Grid.toRows)
private def box27919_2_gram14_run0 : Option (Grid 12) := box27919_2_gram14_run0Rows.map Grid.ofRows
private theorem box27919_2_gram14_run0_eq : (box27919_2_gram12_right.bind (run row27919Orientation.signs 20 0x321021a992a532a5a395a295a574a174527392532153a79153413270a19494539143547143717031)) = box27919_2_gram14_run0 := by decide +kernel

private theorem box27919_2_gram14_run : box27919_2_gram12_right.bind (run row27919Orientation.signs 20 0x321021a992a532a5a395a295a574a174527392532153a79153413270a19494539143547143717031) = box27919_2_gram14_run0 :=
  box27919_2_gram14_run0_eq

def box27919_2_gram14 : Tree 12 := .close 20 0x321021a992a532a5a395a295a574a174527392532153a79153413270a19494539143547143717031
private theorem box27919_2_gram14_checked : box27919_2_gram14.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box27919_2_gram14_run (by decide +kernel)

def box27919_2_gram12 : Tree 12 := .split 16 0x917397535341403192b643755341437553414375534132709740945343717031 1 7 (-122031610320004) box27919_2_gram13 box27919_2_gram14
private theorem box27919_2_gram12_checked : box27919_2_gram12.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram11_left = true :=
  Tree.checkToFrom_split_eq box27919_2_gram12_run box27919_2_gram12_left_eq box27919_2_gram12_right_eq box27919_2_gram13_checked box27919_2_gram14_checked

private def box27919_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram11_right.bind (run row27919Orientation.signs 16 0x90539740321092b6403150212130321043755341507397539453437132717031))).map Grid.toRows)
private def box27919_2_gram15_run0 : Option (Grid 12) := box27919_2_gram15_run0Rows.map Grid.ofRows
private theorem box27919_2_gram15_run0_eq : (box27919_2_gram11_right.bind (run row27919Orientation.signs 16 0x90539740321092b6403150212130321043755341507397539453437132717031)) = box27919_2_gram15_run0 := by decide +kernel

private theorem box27919_2_gram15_run : box27919_2_gram11_right.bind (run row27919Orientation.signs 16 0x90539740321092b6403150212130321043755341507397539453437132717031) = box27919_2_gram15_run0 :=
  box27919_2_gram15_run0_eq

private def box27919_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram15_run0 0 0 1 7 (-122031610320004) false).map Grid.toRows)
private def box27919_2_gram15_left : Option (Grid 12) := box27919_2_gram15_leftRows.map Grid.ofRows
private theorem box27919_2_gram15_left_eq : splitChild? row27919Orientation.signs box27919_2_gram15_run0 0 0 1 7 (-122031610320004) false = box27919_2_gram15_left := by decide +kernel

private def box27919_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram15_run0 0 0 1 7 (-122031610320004) true).map Grid.toRows)
private def box27919_2_gram15_right : Option (Grid 12) := box27919_2_gram15_rightRows.map Grid.ofRows
private theorem box27919_2_gram15_right_eq : splitChild? row27919Orientation.signs box27919_2_gram15_run0 0 0 1 7 (-122031610320004) true = box27919_2_gram15_right := by decide +kernel

private def box27919_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram15_left.bind (run row27919Orientation.signs 32 0xa593a592a372a53292a1a571a790a740a2b992b6b2a6a395a574a17491739253a543a062a791ba21974021303210a2959175a094a574a174527391739073a25392536052a791b281a03197402130321092b6a394a194527391739073507397539453b2814051a541534140315021974021303210b17521739453b78154714371827132717031))).map Grid.toRows)
private def box27919_2_gram16_run0 : Option (Grid 12) := box27919_2_gram16_run0Rows.map Grid.ofRows
private theorem box27919_2_gram16_run0_eq : (box27919_2_gram15_left.bind (run row27919Orientation.signs 32 0xa593a592a372a53292a1a571a790a740a2b992b6b2a6a395a574a17491739253a543a062a791ba21974021303210a2959175a094a574a174527391739073a25392536052a791b281a03197402130321092b6a394a194527391739073507397539453b2814051a541534140315021974021303210b17521739453b78154714371827132717031)) = box27919_2_gram16_run0 := by decide +kernel

private def box27919_2_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram16_run0.bind (run row27919Orientation.signs 32 0xa593a592a372a53292a1a571a790a740a2b992b6b2a6a395a574a17491739253a543a062a791ba21974021303210a2959175a094a574a174527391739073a25392536052a791))).map Grid.toRows)
private def box27919_2_gram16_run32 : Option (Grid 12) := box27919_2_gram16_run32Rows.map Grid.ofRows
private theorem box27919_2_gram16_run32_eq : (box27919_2_gram16_run0.bind (run row27919Orientation.signs 32 0xa593a592a372a53292a1a571a790a740a2b992b6b2a6a395a574a17491739253a543a062a791ba21974021303210a2959175a094a574a174527391739073a25392536052a791)) = box27919_2_gram16_run32 := by decide +kernel

private def box27919_2_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram16_run32.bind (run row27919Orientation.signs 3 0xa593a592a372))).map Grid.toRows)
private def box27919_2_gram16_run64 : Option (Grid 12) := box27919_2_gram16_run64Rows.map Grid.ofRows
private theorem box27919_2_gram16_run64_eq : (box27919_2_gram16_run32.bind (run row27919Orientation.signs 3 0xa593a592a372)) = box27919_2_gram16_run64 := by decide +kernel

private theorem box27919_2_gram16_run : box27919_2_gram15_left.bind (run row27919Orientation.signs 67 0xa593a592a372a53292a1a571a790a740a2b992b6b2a6a395a574a17491739253a543a062a791ba21974021303210a2959175a094a574a174527391739073a25392536052a791b281a03197402130321092b6a394a194527391739073507397539453b2814051a541534140315021974021303210b17521739453b78154714371827132717031) = box27919_2_gram16_run64 :=
  run_from_eq row27919Orientation.signs 32 35 0xa593a592a372a53292a1a571a790a740a2b992b6b2a6a395a574a17491739253a543a062a791ba21974021303210a2959175a094a574a174527391739073a25392536052a791b281a03197402130321092b6a394a194527391739073507397539453b2814051a541534140315021974021303210b17521739453b78154714371827132717031 box27919_2_gram16_run0_eq (run_from_eq row27919Orientation.signs 32 3 0xa593a592a372a53292a1a571a790a740a2b992b6b2a6a395a574a17491739253a543a062a791ba21974021303210a2959175a094a574a174527391739073a25392536052a791 box27919_2_gram16_run32_eq (box27919_2_gram16_run64_eq))

def box27919_2_gram16 : Tree 12 := .close 67 0xa593a592a372a53292a1a571a790a740a2b992b6b2a6a395a574a17491739253a543a062a791ba21974021303210a2959175a094a574a174527391739073a25392536052a791b281a03197402130321092b6a394a194527391739073507397539453b2814051a541534140315021974021303210b17521739453b78154714371827132717031
private theorem box27919_2_gram16_checked : box27919_2_gram16.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram15_left = true :=
  Tree.checkToFrom_close_eq box27919_2_gram16_run (by decide +kernel)

private def box27919_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram15_right.bind (run row27919Orientation.signs 32 0xa593a372a532a790a740a395a29592a4a094a574907397539453a25392534253a543a0626052a791425153415041a03140319740a395a2954375a57452739173217390739753a2539253a543a791a5415341403132709740a394a194527391739073975394535471537143717031))).map Grid.toRows)
private def box27919_2_gram17_run0 : Option (Grid 12) := box27919_2_gram17_run0Rows.map Grid.ofRows
private theorem box27919_2_gram17_run0_eq : (box27919_2_gram15_right.bind (run row27919Orientation.signs 32 0xa593a372a532a790a740a395a29592a4a094a574907397539453a25392534253a543a0626052a791425153415041a03140319740a395a2954375a57452739173217390739753a2539253a543a791a5415341403132709740a394a194527391739073975394535471537143717031)) = box27919_2_gram17_run0 := by decide +kernel

private def box27919_2_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram17_run0.bind (run row27919Orientation.signs 23 0xa593a372a532a790a740a395a29592a4a094a574907397539453a25392534253a543a0626052a791425153415041))).map Grid.toRows)
private def box27919_2_gram17_run32 : Option (Grid 12) := box27919_2_gram17_run32Rows.map Grid.ofRows
private theorem box27919_2_gram17_run32_eq : (box27919_2_gram17_run0.bind (run row27919Orientation.signs 23 0xa593a372a532a790a740a395a29592a4a094a574907397539453a25392534253a543a0626052a791425153415041)) = box27919_2_gram17_run32 := by decide +kernel

private theorem box27919_2_gram17_run : box27919_2_gram15_right.bind (run row27919Orientation.signs 55 0xa593a372a532a790a740a395a29592a4a094a574907397539453a25392534253a543a0626052a791425153415041a03140319740a395a2954375a57452739173217390739753a2539253a543a791a5415341403132709740a394a194527391739073975394535471537143717031) = box27919_2_gram17_run32 :=
  run_from_eq row27919Orientation.signs 32 23 0xa593a372a532a790a740a395a29592a4a094a574907397539453a25392534253a543a0626052a791425153415041a03140319740a395a2954375a57452739173217390739753a2539253a543a791a5415341403132709740a394a194527391739073975394535471537143717031 box27919_2_gram17_run0_eq (box27919_2_gram17_run32_eq)

def box27919_2_gram17 : Tree 12 := .close 55 0xa593a372a532a790a740a395a29592a4a094a574907397539453a25392534253a543a0626052a791425153415041a03140319740a395a2954375a57452739173217390739753a2539253a543a791a5415341403132709740a394a194527391739073975394535471537143717031
private theorem box27919_2_gram17_checked : box27919_2_gram17.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram15_right = true :=
  Tree.checkToFrom_close_eq box27919_2_gram17_run (by decide +kernel)

def box27919_2_gram15 : Tree 12 := .split 16 0x90539740321092b6403150212130321043755341507397539453437132717031 1 7 (-122031610320004) box27919_2_gram16 box27919_2_gram17
private theorem box27919_2_gram15_checked : box27919_2_gram15.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box27919_2_gram15_run box27919_2_gram15_left_eq box27919_2_gram15_right_eq box27919_2_gram16_checked box27919_2_gram17_checked

def box27919_2_gram11 : Tree 12 := .split 3 0x945043755471 3 7 (32316641915783) box27919_2_gram12 box27919_2_gram15
private theorem box27919_2_gram11_checked : box27919_2_gram11.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box27919_2_gram11_run box27919_2_gram11_left_eq box27919_2_gram11_right_eq box27919_2_gram12_checked box27919_2_gram15_checked

def box27919_2_gram5 : Tree 12 := .split 0 0x0 1 7 (-133738360248408) box27919_2_gram6 box27919_2_gram11
private theorem box27919_2_gram5_checked : box27919_2_gram5.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box27919_2_gram5_run box27919_2_gram5_left_eq box27919_2_gram5_right_eq box27919_2_gram6_checked box27919_2_gram11_checked

private def box27919_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram4_right.bind (run row27919Orientation.signs 11 0x85215021213032108273213032102130321021733271))).map Grid.toRows)
private def box27919_2_gram18_run0 : Option (Grid 12) := box27919_2_gram18_run0Rows.map Grid.ofRows
private theorem box27919_2_gram18_run0_eq : (box27919_2_gram4_right.bind (run row27919Orientation.signs 11 0x85215021213032108273213032102130321021733271)) = box27919_2_gram18_run0 := by decide +kernel

private theorem box27919_2_gram18_run : box27919_2_gram4_right.bind (run row27919Orientation.signs 11 0x85215021213032108273213032102130321021733271) = box27919_2_gram18_run0 :=
  box27919_2_gram18_run0_eq

private def box27919_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram18_run0 0 0 1 7 (-133738360248408) false).map Grid.toRows)
private def box27919_2_gram18_left : Option (Grid 12) := box27919_2_gram18_leftRows.map Grid.ofRows
private theorem box27919_2_gram18_left_eq : splitChild? row27919Orientation.signs box27919_2_gram18_run0 0 0 1 7 (-133738360248408) false = box27919_2_gram18_left := by decide +kernel

private def box27919_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram18_run0 0 0 1 7 (-133738360248408) true).map Grid.toRows)
private def box27919_2_gram18_right : Option (Grid 12) := box27919_2_gram18_rightRows.map Grid.ofRows
private theorem box27919_2_gram18_right_eq : splitChild? row27919Orientation.signs box27919_2_gram18_run0 0 0 1 7 (-133738360248408) true = box27919_2_gram18_right := by decide +kernel

private def box27919_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram18_left.bind (run row27919Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27919_2_gram19_run0 : Option (Grid 12) := box27919_2_gram19_run0Rows.map Grid.ofRows
private theorem box27919_2_gram19_run0_eq : (box27919_2_gram18_left.bind (run row27919Orientation.signs 3 0x321021733271)) = box27919_2_gram19_run0 := by decide +kernel

private theorem box27919_2_gram19_run : box27919_2_gram18_left.bind (run row27919Orientation.signs 3 0x321021733271) = box27919_2_gram19_run0 :=
  box27919_2_gram19_run0_eq

def box27919_2_gram19 : Tree 12 := .close 3 0x321021733271
private theorem box27919_2_gram19_checked : box27919_2_gram19.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram18_left = true :=
  Tree.checkToFrom_close_eq box27919_2_gram19_run (by decide +kernel)

private def box27919_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram18_right.bind (run row27919Orientation.signs 3 0x854143505471))).map Grid.toRows)
private def box27919_2_gram20_run0 : Option (Grid 12) := box27919_2_gram20_run0Rows.map Grid.ofRows
private theorem box27919_2_gram20_run0_eq : (box27919_2_gram18_right.bind (run row27919Orientation.signs 3 0x854143505471)) = box27919_2_gram20_run0 := by decide +kernel

private theorem box27919_2_gram20_run : box27919_2_gram18_right.bind (run row27919Orientation.signs 3 0x854143505471) = box27919_2_gram20_run0 :=
  box27919_2_gram20_run0_eq

private def box27919_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram20_run0 0 0 3 7 (65442865899579) false).map Grid.toRows)
private def box27919_2_gram20_left : Option (Grid 12) := box27919_2_gram20_leftRows.map Grid.ofRows
private theorem box27919_2_gram20_left_eq : splitChild? row27919Orientation.signs box27919_2_gram20_run0 0 0 3 7 (65442865899579) false = box27919_2_gram20_left := by decide +kernel

private def box27919_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram20_run0 0 0 3 7 (65442865899579) true).map Grid.toRows)
private def box27919_2_gram20_right : Option (Grid 12) := box27919_2_gram20_rightRows.map Grid.ofRows
private theorem box27919_2_gram20_right_eq : splitChild? row27919Orientation.signs box27919_2_gram20_run0 0 0 3 7 (65442865899579) true = box27919_2_gram20_right := by decide +kernel

private def box27919_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram20_left.bind (run row27919Orientation.signs 7 0x9152925353215287857353218273))).map Grid.toRows)
private def box27919_2_gram21_run0 : Option (Grid 12) := box27919_2_gram21_run0Rows.map Grid.ofRows
private theorem box27919_2_gram21_run0_eq : (box27919_2_gram20_left.bind (run row27919Orientation.signs 7 0x9152925353215287857353218273)) = box27919_2_gram21_run0 := by decide +kernel

private theorem box27919_2_gram21_run : box27919_2_gram20_left.bind (run row27919Orientation.signs 7 0x9152925353215287857353218273) = box27919_2_gram21_run0 :=
  box27919_2_gram21_run0_eq

private def box27919_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram21_run0 0 0 1 7 (-122031610320004) false).map Grid.toRows)
private def box27919_2_gram21_left : Option (Grid 12) := box27919_2_gram21_leftRows.map Grid.ofRows
private theorem box27919_2_gram21_left_eq : splitChild? row27919Orientation.signs box27919_2_gram21_run0 0 0 1 7 (-122031610320004) false = box27919_2_gram21_left := by decide +kernel

private def box27919_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram21_run0 0 0 1 7 (-122031610320004) true).map Grid.toRows)
private def box27919_2_gram21_right : Option (Grid 12) := box27919_2_gram21_rightRows.map Grid.ofRows
private theorem box27919_2_gram21_right_eq : splitChild? row27919Orientation.signs box27919_2_gram21_run0 0 0 1 7 (-122031610320004) true = box27919_2_gram21_right := by decide +kernel

private def box27919_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram21_left.bind (run row27919Orientation.signs 32 0xa592a562528792b6b2a6a29592a4857396539453a2539253a54365b243726352b2814251ba2153219670974021306320321052878175a394a19485738273917397539453905370534372915260527642b2814251a54185414031532150219740213032105287b175217350739453b78154714371827132717031))).map Grid.toRows)
private def box27919_2_gram22_run0 : Option (Grid 12) := box27919_2_gram22_run0Rows.map Grid.ofRows
private theorem box27919_2_gram22_run0_eq : (box27919_2_gram21_left.bind (run row27919Orientation.signs 32 0xa592a562528792b6b2a6a29592a4857396539453a2539253a54365b243726352b2814251ba2153219670974021306320321052878175a394a19485738273917397539453905370534372915260527642b2814251a54185414031532150219740213032105287b175217350739453b78154714371827132717031)) = box27919_2_gram22_run0 := by decide +kernel

private def box27919_2_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram22_run0.bind (run row27919Orientation.signs 29 0xa592a562528792b6b2a6a29592a4857396539453a2539253a54365b243726352b2814251ba2153219670974021306320321052878175a394a194))).map Grid.toRows)
private def box27919_2_gram22_run32 : Option (Grid 12) := box27919_2_gram22_run32Rows.map Grid.ofRows
private theorem box27919_2_gram22_run32_eq : (box27919_2_gram22_run0.bind (run row27919Orientation.signs 29 0xa592a562528792b6b2a6a29592a4857396539453a2539253a54365b243726352b2814251ba2153219670974021306320321052878175a394a194)) = box27919_2_gram22_run32 := by decide +kernel

private theorem box27919_2_gram22_run : box27919_2_gram21_left.bind (run row27919Orientation.signs 61 0xa592a562528792b6b2a6a29592a4857396539453a2539253a54365b243726352b2814251ba2153219670974021306320321052878175a394a19485738273917397539453905370534372915260527642b2814251a54185414031532150219740213032105287b175217350739453b78154714371827132717031) = box27919_2_gram22_run32 :=
  run_from_eq row27919Orientation.signs 32 29 0xa592a562528792b6b2a6a29592a4857396539453a2539253a54365b243726352b2814251ba2153219670974021306320321052878175a394a19485738273917397539453905370534372915260527642b2814251a54185414031532150219740213032105287b175217350739453b78154714371827132717031 box27919_2_gram22_run0_eq (box27919_2_gram22_run32_eq)

def box27919_2_gram22 : Tree 12 := .close 61 0xa592a562528792b6b2a6a29592a4857396539453a2539253a54365b243726352b2814251ba2153219670974021306320321052878175a394a19485738273917397539453905370534372915260527642b2814251a54185414031532150219740213032105287b175217350739453b78154714371827132717031
private theorem box27919_2_gram22_checked : box27919_2_gram22.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram21_left = true :=
  Tree.checkToFrom_close_eq box27919_2_gram22_run (by decide +kernel)

private def box27919_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram21_right.bind (run row27919Orientation.signs 32 0xa53050a9a395a053a543a592a062a532a395a29592a4a2539253a5434251a0315287a395a194608485739453a5438471a541854153414031a394a1948173807394535471537143717031))).map Grid.toRows)
private def box27919_2_gram23_run0 : Option (Grid 12) := box27919_2_gram23_run0Rows.map Grid.ofRows
private theorem box27919_2_gram23_run0_eq : (box27919_2_gram21_right.bind (run row27919Orientation.signs 32 0xa53050a9a395a053a543a592a062a532a395a29592a4a2539253a5434251a0315287a395a194608485739453a5438471a541854153414031a394a1948173807394535471537143717031)) = box27919_2_gram23_run0 := by decide +kernel

private def box27919_2_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram23_run0.bind (run row27919Orientation.signs 5 0xa53050a9a395a053a543))).map Grid.toRows)
private def box27919_2_gram23_run32 : Option (Grid 12) := box27919_2_gram23_run32Rows.map Grid.ofRows
private theorem box27919_2_gram23_run32_eq : (box27919_2_gram23_run0.bind (run row27919Orientation.signs 5 0xa53050a9a395a053a543)) = box27919_2_gram23_run32 := by decide +kernel

private theorem box27919_2_gram23_run : box27919_2_gram21_right.bind (run row27919Orientation.signs 37 0xa53050a9a395a053a543a592a062a532a395a29592a4a2539253a5434251a0315287a395a194608485739453a5438471a541854153414031a394a1948173807394535471537143717031) = box27919_2_gram23_run32 :=
  run_from_eq row27919Orientation.signs 32 5 0xa53050a9a395a053a543a592a062a532a395a29592a4a2539253a5434251a0315287a395a194608485739453a5438471a541854153414031a394a1948173807394535471537143717031 box27919_2_gram23_run0_eq (box27919_2_gram23_run32_eq)

def box27919_2_gram23 : Tree 12 := .close 37 0xa53050a9a395a053a543a592a062a532a395a29592a4a2539253a5434251a0315287a395a194608485739453a5438471a541854153414031a394a1948173807394535471537143717031
private theorem box27919_2_gram23_checked : box27919_2_gram23.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram21_right = true :=
  Tree.checkToFrom_close_eq box27919_2_gram23_run (by decide +kernel)

def box27919_2_gram21 : Tree 12 := .split 7 0x9152925353215287857353218273 1 7 (-122031610320004) box27919_2_gram22 box27919_2_gram23
private theorem box27919_2_gram21_checked : box27919_2_gram21.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram20_left = true :=
  Tree.checkToFrom_split_eq box27919_2_gram21_run box27919_2_gram21_left_eq box27919_2_gram21_right_eq box27919_2_gram22_checked box27919_2_gram23_checked

private def box27919_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram20_right.bind (run row27919Orientation.signs 32 0x105353923210528792b685739653925365b26592b28185415321502121306320321063b9b387528792b6b785608496838573827392536352b1528132b28185414031b3215321435021306320321052876084857382738073507381327032b28140315321502143509840213032108273217380735073437132717031))).map Grid.toRows)
private def box27919_2_gram24_run0 : Option (Grid 12) := box27919_2_gram24_run0Rows.map Grid.ofRows
private theorem box27919_2_gram24_run0_eq : (box27919_2_gram20_right.bind (run row27919Orientation.signs 32 0x105353923210528792b685739653925365b26592b28185415321502121306320321063b9b387528792b6b785608496838573827392536352b1528132b28185414031b3215321435021306320321052876084857382738073507381327032b28140315321502143509840213032108273217380735073437132717031)) = box27919_2_gram24_run0 := by decide +kernel

private def box27919_2_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram24_run0.bind (run row27919Orientation.signs 30 0x105353923210528792b685739653925365b26592b28185415321502121306320321063b9b387528792b6b785608496838573827392536352b1528132))).map Grid.toRows)
private def box27919_2_gram24_run32 : Option (Grid 12) := box27919_2_gram24_run32Rows.map Grid.ofRows
private theorem box27919_2_gram24_run32_eq : (box27919_2_gram24_run0.bind (run row27919Orientation.signs 30 0x105353923210528792b685739653925365b26592b28185415321502121306320321063b9b387528792b6b785608496838573827392536352b1528132)) = box27919_2_gram24_run32 := by decide +kernel

private theorem box27919_2_gram24_run : box27919_2_gram20_right.bind (run row27919Orientation.signs 62 0x105353923210528792b685739653925365b26592b28185415321502121306320321063b9b387528792b6b785608496838573827392536352b1528132b28185414031b3215321435021306320321052876084857382738073507381327032b28140315321502143509840213032108273217380735073437132717031) = box27919_2_gram24_run32 :=
  run_from_eq row27919Orientation.signs 32 30 0x105353923210528792b685739653925365b26592b28185415321502121306320321063b9b387528792b6b785608496838573827392536352b1528132b28185414031b3215321435021306320321052876084857382738073507381327032b28140315321502143509840213032108273217380735073437132717031 box27919_2_gram24_run0_eq (box27919_2_gram24_run32_eq)

def box27919_2_gram24 : Tree 12 := .close 62 0x105353923210528792b685739653925365b26592b28185415321502121306320321063b9b387528792b6b785608496838573827392536352b1528132b28185414031b3215321435021306320321052876084857382738073507381327032b28140315321502143509840213032108273217380735073437132717031
private theorem box27919_2_gram24_checked : box27919_2_gram24.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box27919_2_gram24_run (by decide +kernel)

def box27919_2_gram20 : Tree 12 := .split 3 0x854143505471 3 7 (65442865899579) box27919_2_gram21 box27919_2_gram24
private theorem box27919_2_gram20_checked : box27919_2_gram20.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram18_right = true :=
  Tree.checkToFrom_split_eq box27919_2_gram20_run box27919_2_gram20_left_eq box27919_2_gram20_right_eq box27919_2_gram21_checked box27919_2_gram24_checked

def box27919_2_gram18 : Tree 12 := .split 11 0x85215021213032108273213032102130321021733271 1 7 (-133738360248408) box27919_2_gram19 box27919_2_gram20
private theorem box27919_2_gram18_checked : box27919_2_gram18.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box27919_2_gram18_run box27919_2_gram18_left_eq box27919_2_gram18_right_eq box27919_2_gram19_checked box27919_2_gram20_checked

def box27919_2_gram4 : Tree 12 := .split 1 0xb175 3 7 (48879753907681) box27919_2_gram5 box27919_2_gram18
private theorem box27919_2_gram4_checked : box27919_2_gram4.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box27919_2_gram4_run box27919_2_gram4_left_eq box27919_2_gram4_right_eq box27919_2_gram5_checked box27919_2_gram18_checked

def box27919_2_gram2 : Tree 12 := .split 0 0x0 1 7 (-157151860105217) box27919_2_gram3 box27919_2_gram4
private theorem box27919_2_gram2_checked : box27919_2_gram2.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box27919_2_gram2_run box27919_2_gram2_left_eq box27919_2_gram2_right_eq box27919_2_gram3_checked box27919_2_gram4_checked

private def box27919_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram1_right.bind (run row27919Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27919_2_gram25_run0 : Option (Grid 12) := box27919_2_gram25_run0Rows.map Grid.ofRows
private theorem box27919_2_gram25_run0_eq : (box27919_2_gram1_right.bind (run row27919Orientation.signs 2 0x31203271)) = box27919_2_gram25_run0 := by decide +kernel

private theorem box27919_2_gram25_run : box27919_2_gram1_right.bind (run row27919Orientation.signs 2 0x31203271) = box27919_2_gram25_run0 :=
  box27919_2_gram25_run0_eq

def box27919_2_gram25 : Tree 12 := .close 2 0x31203271
private theorem box27919_2_gram25_checked : box27919_2_gram25.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box27919_2_gram25_run (by decide +kernel)

def box27919_2_gram1 : Tree 12 := .split 3 0xb286b7818271 3 7 (82005977891477) box27919_2_gram2 box27919_2_gram25
theorem box27919_2_gram1_checked : box27919_2_gram1.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27919_2_gram1_run box27919_2_gram1_left_eq box27919_2_gram1_right_eq box27919_2_gram2_checked box27919_2_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
