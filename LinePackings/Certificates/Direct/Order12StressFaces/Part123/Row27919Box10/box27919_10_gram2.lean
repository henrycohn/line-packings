module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box10.Bounds

/-! # Gram checks for row 27919 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram1_left.bind (run row27919Orientation.signs 14 0x321050212130321021303210b17571b521b5b17585b2b78182713271))).map Grid.toRows)
private def box27919_10_gram2_run0 : Option (Grid 12) := box27919_10_gram2_run0Rows.map Grid.ofRows
private theorem box27919_10_gram2_run0_eq : (box27919_10_gram1_left.bind (run row27919Orientation.signs 14 0x321050212130321021303210b17571b521b5b17585b2b78182713271)) = box27919_10_gram2_run0 := by decide +kernel

private theorem box27919_10_gram2_run : box27919_10_gram1_left.bind (run row27919Orientation.signs 14 0x321050212130321021303210b17571b521b5b17585b2b78182713271) = box27919_10_gram2_run0 :=
  box27919_10_gram2_run0_eq

private def box27919_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram2_run0 0 0 3 7 (70267208676881) false).map Grid.toRows)
private def box27919_10_gram2_left : Option (Grid 12) := box27919_10_gram2_leftRows.map Grid.ofRows
private theorem box27919_10_gram2_left_eq : splitChild? row27919Orientation.signs box27919_10_gram2_run0 0 0 3 7 (70267208676881) false = box27919_10_gram2_left := by decide +kernel

private def box27919_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram2_run0 0 0 3 7 (70267208676881) true).map Grid.toRows)
private def box27919_10_gram2_right : Option (Grid 12) := box27919_10_gram2_rightRows.map Grid.ofRows
private theorem box27919_10_gram2_right_eq : splitChild? row27919Orientation.signs box27919_10_gram2_run0 0 0 3 7 (70267208676881) true = box27919_10_gram2_right := by decide +kernel

private theorem box27919_10_gram3_run : box27919_10_gram2_left.bind (run row27919Orientation.signs 0 0x0) = box27919_10_gram2_left :=
  run_from_zero row27919Orientation.signs 0 box27919_10_gram2_left

private def box27919_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram2_left 0 0 1 7 (-138826778090587) false).map Grid.toRows)
private def box27919_10_gram3_left : Option (Grid 12) := box27919_10_gram3_leftRows.map Grid.ofRows
private theorem box27919_10_gram3_left_eq : splitChild? row27919Orientation.signs box27919_10_gram2_left 0 0 1 7 (-138826778090587) false = box27919_10_gram3_left := by decide +kernel

private def box27919_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram2_left 0 0 1 7 (-138826778090587) true).map Grid.toRows)
private def box27919_10_gram3_right : Option (Grid 12) := box27919_10_gram3_rightRows.map Grid.ofRows
private theorem box27919_10_gram3_right_eq : splitChild? row27919Orientation.signs box27919_10_gram2_left 0 0 1 7 (-138826778090587) true = box27919_10_gram3_right := by decide +kernel

private def box27919_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram3_left.bind (run row27919Orientation.signs 2 0x80628271))).map Grid.toRows)
private def box27919_10_gram4_run0 : Option (Grid 12) := box27919_10_gram4_run0Rows.map Grid.ofRows
private theorem box27919_10_gram4_run0_eq : (box27919_10_gram3_left.bind (run row27919Orientation.signs 2 0x80628271)) = box27919_10_gram4_run0 := by decide +kernel

private theorem box27919_10_gram4_run : box27919_10_gram3_left.bind (run row27919Orientation.signs 2 0x80628271) = box27919_10_gram4_run0 :=
  box27919_10_gram4_run0_eq

def box27919_10_gram4 : Tree 12 := .close 2 0x80628271
private theorem box27919_10_gram4_checked : box27919_10_gram4.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram4_run (by decide +kernel)

private def box27919_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram3_right.bind (run row27919Orientation.signs 5 0x8541435097b85471b751))).map Grid.toRows)
private def box27919_10_gram5_run0 : Option (Grid 12) := box27919_10_gram5_run0Rows.map Grid.ofRows
private theorem box27919_10_gram5_run0_eq : (box27919_10_gram3_right.bind (run row27919Orientation.signs 5 0x8541435097b85471b751)) = box27919_10_gram5_run0 := by decide +kernel

private theorem box27919_10_gram5_run : box27919_10_gram3_right.bind (run row27919Orientation.signs 5 0x8541435097b85471b751) = box27919_10_gram5_run0 :=
  box27919_10_gram5_run0_eq

private def box27919_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram5_run0 0 0 3 7 (47336463770565) false).map Grid.toRows)
private def box27919_10_gram5_left : Option (Grid 12) := box27919_10_gram5_leftRows.map Grid.ofRows
private theorem box27919_10_gram5_left_eq : splitChild? row27919Orientation.signs box27919_10_gram5_run0 0 0 3 7 (47336463770565) false = box27919_10_gram5_left := by decide +kernel

private def box27919_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram5_run0 0 0 3 7 (47336463770565) true).map Grid.toRows)
private def box27919_10_gram5_right : Option (Grid 12) := box27919_10_gram5_rightRows.map Grid.ofRows
private theorem box27919_10_gram5_right_eq : splitChild? row27919Orientation.signs box27919_10_gram5_run0 0 0 3 7 (47336463770565) true = box27919_10_gram5_right := by decide +kernel

private def box27919_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram5_left.bind (run row27919Orientation.signs 3 0x975353414371))).map Grid.toRows)
private def box27919_10_gram6_run0 : Option (Grid 12) := box27919_10_gram6_run0Rows.map Grid.ofRows
private theorem box27919_10_gram6_run0_eq : (box27919_10_gram5_left.bind (run row27919Orientation.signs 3 0x975353414371)) = box27919_10_gram6_run0 := by decide +kernel

private theorem box27919_10_gram6_run : box27919_10_gram5_left.bind (run row27919Orientation.signs 3 0x975353414371) = box27919_10_gram6_run0 :=
  box27919_10_gram6_run0_eq

private def box27919_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram6_run0 0 0 1 7 (-126895980516300) false).map Grid.toRows)
private def box27919_10_gram6_left : Option (Grid 12) := box27919_10_gram6_leftRows.map Grid.ofRows
private theorem box27919_10_gram6_left_eq : splitChild? row27919Orientation.signs box27919_10_gram6_run0 0 0 1 7 (-126895980516300) false = box27919_10_gram6_left := by decide +kernel

private def box27919_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram6_run0 0 0 1 7 (-126895980516300) true).map Grid.toRows)
private def box27919_10_gram6_right : Option (Grid 12) := box27919_10_gram6_rightRows.map Grid.ofRows
private theorem box27919_10_gram6_right_eq : splitChild? row27919Orientation.signs box27919_10_gram6_run0 0 0 1 7 (-126895980516300) true = box27919_10_gram6_right := by decide +kernel

private def box27919_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram6_left.bind (run row27919Orientation.signs 32 0x71a4a754a763a563a753a54365b2a562a162635221303210a3b963b9a2b9b287528792b661b59653925365b261b26382b352ba4282b142b1b481b751b4514251a54185415341b3212130321063b996b7b287528721b5b375b1758175a17476b285b2b781b2815471437182713271b751))).map Grid.toRows)
private def box27919_10_gram7_run0 : Option (Grid 12) := box27919_10_gram7_run0Rows.map Grid.ofRows
private theorem box27919_10_gram7_run0_eq : (box27919_10_gram6_left.bind (run row27919Orientation.signs 32 0x71a4a754a763a563a753a54365b2a562a162635221303210a3b963b9a2b9b287528792b661b59653925365b261b26382b352ba4282b142b1b481b751b4514251a54185415341b3212130321063b996b7b287528721b5b375b1758175a17476b285b2b781b2815471437182713271b751)) = box27919_10_gram7_run0 := by decide +kernel

private def box27919_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram7_run0.bind (run row27919Orientation.signs 24 0x71a4a754a763a563a753a54365b2a562a162635221303210a3b963b9a2b9b287528792b661b59653925365b261b26382))).map Grid.toRows)
private def box27919_10_gram7_run32 : Option (Grid 12) := box27919_10_gram7_run32Rows.map Grid.ofRows
private theorem box27919_10_gram7_run32_eq : (box27919_10_gram7_run0.bind (run row27919Orientation.signs 24 0x71a4a754a763a563a753a54365b2a562a162635221303210a3b963b9a2b9b287528792b661b59653925365b261b26382)) = box27919_10_gram7_run32 := by decide +kernel

private theorem box27919_10_gram7_run : box27919_10_gram6_left.bind (run row27919Orientation.signs 56 0x71a4a754a763a563a753a54365b2a562a162635221303210a3b963b9a2b9b287528792b661b59653925365b261b26382b352ba4282b142b1b481b751b4514251a54185415341b3212130321063b996b7b287528721b5b375b1758175a17476b285b2b781b2815471437182713271b751) = box27919_10_gram7_run32 :=
  run_from_eq row27919Orientation.signs 32 24 0x71a4a754a763a563a753a54365b2a562a162635221303210a3b963b9a2b9b287528792b661b59653925365b261b26382b352ba4282b142b1b481b751b4514251a54185415341b3212130321063b996b7b287528721b5b375b1758175a17476b285b2b781b2815471437182713271b751 box27919_10_gram7_run0_eq (box27919_10_gram7_run32_eq)

def box27919_10_gram7 : Tree 12 := .close 56 0x71a4a754a763a563a753a54365b2a562a162635221303210a3b963b9a2b9b287528792b661b59653925365b261b26382b352ba4282b142b1b481b751b4514251a54185415341b3212130321063b996b7b287528721b5b375b1758175a17476b285b2b781b2815471437182713271b751
private theorem box27919_10_gram7_checked : box27919_10_gram7.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram7_run (by decide +kernel)

private def box27919_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram6_right.bind (run row27919Orientation.signs 21 0x63b9965363b9965363b9638776b161b565b2b352615296b792b6b37552739753b4515341b28754714371))).map Grid.toRows)
private def box27919_10_gram8_run0 : Option (Grid 12) := box27919_10_gram8_run0Rows.map Grid.ofRows
private theorem box27919_10_gram8_run0_eq : (box27919_10_gram6_right.bind (run row27919Orientation.signs 21 0x63b9965363b9965363b9638776b161b565b2b352615296b792b6b37552739753b4515341b28754714371)) = box27919_10_gram8_run0 := by decide +kernel

private theorem box27919_10_gram8_run : box27919_10_gram6_right.bind (run row27919Orientation.signs 21 0x63b9965363b9965363b9638776b161b565b2b352615296b792b6b37552739753b4515341b28754714371) = box27919_10_gram8_run0 :=
  box27919_10_gram8_run0_eq

private def box27919_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram8_run0 0 0 3 7 (35871091317407) false).map Grid.toRows)
private def box27919_10_gram8_left : Option (Grid 12) := box27919_10_gram8_leftRows.map Grid.ofRows
private theorem box27919_10_gram8_left_eq : splitChild? row27919Orientation.signs box27919_10_gram8_run0 0 0 3 7 (35871091317407) false = box27919_10_gram8_left := by decide +kernel

private def box27919_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram8_run0 0 0 3 7 (35871091317407) true).map Grid.toRows)
private def box27919_10_gram8_right : Option (Grid 12) := box27919_10_gram8_rightRows.map Grid.ofRows
private theorem box27919_10_gram8_right_eq : splitChild? row27919Orientation.signs box27919_10_gram8_run0 0 0 3 7 (35871091317407) true = box27919_10_gram8_right := by decide +kernel

private def box27919_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram8_left.bind (run row27919Orientation.signs 32 0x31a0a130a310a3b9a174a763a062a031ba21213063b932b960b9638792a6a395a295b375b084a574a17476839653925360b2b052a79153414031327063b996b76387b375a394a194b084768391739073807350739753945343717031))).map Grid.toRows)
private def box27919_10_gram9_run0 : Option (Grid 12) := box27919_10_gram9_run0Rows.map Grid.ofRows
private theorem box27919_10_gram9_run0_eq : (box27919_10_gram8_left.bind (run row27919Orientation.signs 32 0x31a0a130a310a3b9a174a763a062a031ba21213063b932b960b9638792a6a395a295b375b084a574a17476839653925360b2b052a79153414031327063b996b76387b375a394a194b084768391739073807350739753945343717031)) = box27919_10_gram9_run0 := by decide +kernel

private def box27919_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram9_run0.bind (run row27919Orientation.signs 14 0x31a0a130a310a3b9a174a763a062a031ba21213063b932b960b96387))).map Grid.toRows)
private def box27919_10_gram9_run32 : Option (Grid 12) := box27919_10_gram9_run32Rows.map Grid.ofRows
private theorem box27919_10_gram9_run32_eq : (box27919_10_gram9_run0.bind (run row27919Orientation.signs 14 0x31a0a130a310a3b9a174a763a062a031ba21213063b932b960b96387)) = box27919_10_gram9_run32 := by decide +kernel

private theorem box27919_10_gram9_run : box27919_10_gram8_left.bind (run row27919Orientation.signs 46 0x31a0a130a310a3b9a174a763a062a031ba21213063b932b960b9638792a6a395a295b375b084a574a17476839653925360b2b052a79153414031327063b996b76387b375a394a194b084768391739073807350739753945343717031) = box27919_10_gram9_run32 :=
  run_from_eq row27919Orientation.signs 32 14 0x31a0a130a310a3b9a174a763a062a031ba21213063b932b960b9638792a6a395a295b375b084a574a17476839653925360b2b052a79153414031327063b996b76387b375a394a194b084768391739073807350739753945343717031 box27919_10_gram9_run0_eq (box27919_10_gram9_run32_eq)

def box27919_10_gram9 : Tree 12 := .close 46 0x31a0a130a310a3b9a174a763a062a031ba21213063b932b960b9638792a6a395a295b375b084a574a17476839653925360b2b052a79153414031327063b996b76387b375a394a194b084768391739073807350739753945343717031
private theorem box27919_10_gram9_checked : box27919_10_gram9.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram9_run (by decide +kernel)

private def box27919_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram8_right.bind (run row27919Orientation.signs 32 0x907597a450a4a794a57470a3a5939073a062a3529741a231a03194a0a790a590a370a7403210a395a574a1745273a0736073a06276325021a790a74021306320321063b9a395a295a0955273607396539253a54365b2a062b3527632a031502121306320321063b9a395a295a5745273607396539253a54365b2b352a791a54140312130321063b94375a394a1945273917321739073975396539453b352437132717031))).map Grid.toRows)
private def box27919_10_gram10_run0 : Option (Grid 12) := box27919_10_gram10_run0Rows.map Grid.ofRows
private theorem box27919_10_gram10_run0_eq : (box27919_10_gram8_right.bind (run row27919Orientation.signs 32 0x907597a450a4a794a57470a3a5939073a062a3529741a231a03194a0a790a590a370a7403210a395a574a1745273a0736073a06276325021a790a74021306320321063b9a395a295a0955273607396539253a54365b2a062b3527632a031502121306320321063b9a395a295a5745273607396539253a54365b2b352a791a54140312130321063b94375a394a1945273917321739073975396539453b352437132717031)) = box27919_10_gram10_run0 := by decide +kernel

private def box27919_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram10_run0.bind (run row27919Orientation.signs 32 0x907597a450a4a794a57470a3a5939073a062a3529741a231a03194a0a790a590a370a7403210a395a574a1745273a0736073a06276325021a790a74021306320321063b9a395a295a0955273607396539253a54365b2a062b3527632a031502121306320))).map Grid.toRows)
private def box27919_10_gram10_run32 : Option (Grid 12) := box27919_10_gram10_run32Rows.map Grid.ofRows
private theorem box27919_10_gram10_run32_eq : (box27919_10_gram10_run0.bind (run row27919Orientation.signs 32 0x907597a450a4a794a57470a3a5939073a062a3529741a231a03194a0a790a590a370a7403210a395a574a1745273a0736073a06276325021a790a74021306320321063b9a395a295a0955273607396539253a54365b2a062b3527632a031502121306320)) = box27919_10_gram10_run32 := by decide +kernel

private def box27919_10_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram10_run32.bind (run row27919Orientation.signs 18 0x907597a450a4a794a57470a3a5939073a062a3529741a231a03194a0a790a590a370a740))).map Grid.toRows)
private def box27919_10_gram10_run64 : Option (Grid 12) := box27919_10_gram10_run64Rows.map Grid.ofRows
private theorem box27919_10_gram10_run64_eq : (box27919_10_gram10_run32.bind (run row27919Orientation.signs 18 0x907597a450a4a794a57470a3a5939073a062a3529741a231a03194a0a790a590a370a740)) = box27919_10_gram10_run64 := by decide +kernel

private theorem box27919_10_gram10_run : box27919_10_gram8_right.bind (run row27919Orientation.signs 82 0x907597a450a4a794a57470a3a5939073a062a3529741a231a03194a0a790a590a370a7403210a395a574a1745273a0736073a06276325021a790a74021306320321063b9a395a295a0955273607396539253a54365b2a062b3527632a031502121306320321063b9a395a295a5745273607396539253a54365b2b352a791a54140312130321063b94375a394a1945273917321739073975396539453b352437132717031) = box27919_10_gram10_run64 :=
  run_from_eq row27919Orientation.signs 32 50 0x907597a450a4a794a57470a3a5939073a062a3529741a231a03194a0a790a590a370a7403210a395a574a1745273a0736073a06276325021a790a74021306320321063b9a395a295a0955273607396539253a54365b2a062b3527632a031502121306320321063b9a395a295a5745273607396539253a54365b2b352a791a54140312130321063b94375a394a1945273917321739073975396539453b352437132717031 box27919_10_gram10_run0_eq (run_from_eq row27919Orientation.signs 32 18 0x907597a450a4a794a57470a3a5939073a062a3529741a231a03194a0a790a590a370a7403210a395a574a1745273a0736073a06276325021a790a74021306320321063b9a395a295a0955273607396539253a54365b2a062b3527632a031502121306320 box27919_10_gram10_run32_eq (box27919_10_gram10_run64_eq))

def box27919_10_gram10 : Tree 12 := .close 82 0x907597a450a4a794a57470a3a5939073a062a3529741a231a03194a0a790a590a370a7403210a395a574a1745273a0736073a06276325021a790a74021306320321063b9a395a295a0955273607396539253a54365b2a062b3527632a031502121306320321063b9a395a295a5745273607396539253a54365b2b352a791a54140312130321063b94375a394a1945273917321739073975396539453b352437132717031
private theorem box27919_10_gram10_checked : box27919_10_gram10.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box27919_10_gram10_run (by decide +kernel)

def box27919_10_gram8 : Tree 12 := .split 21 0x63b9965363b9965363b9638776b161b565b2b352615296b792b6b37552739753b4515341b28754714371 3 7 (35871091317407) box27919_10_gram9 box27919_10_gram10
private theorem box27919_10_gram8_checked : box27919_10_gram8.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram8_run box27919_10_gram8_left_eq box27919_10_gram8_right_eq box27919_10_gram9_checked box27919_10_gram10_checked

def box27919_10_gram6 : Tree 12 := .split 3 0x975353414371 1 7 (-126895980516300) box27919_10_gram7 box27919_10_gram8
private theorem box27919_10_gram6_checked : box27919_10_gram6.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram6_run box27919_10_gram6_left_eq box27919_10_gram6_right_eq box27919_10_gram7_checked box27919_10_gram8_checked

private def box27919_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram5_right.bind (run row27919Orientation.signs 29 0x91525321502121303210528785739253b35253212130321052878573532121306320321052878573827360525321213032105287827321303271))).map Grid.toRows)
private def box27919_10_gram11_run0 : Option (Grid 12) := box27919_10_gram11_run0Rows.map Grid.ofRows
private theorem box27919_10_gram11_run0_eq : (box27919_10_gram5_right.bind (run row27919Orientation.signs 29 0x91525321502121303210528785739253b35253212130321052878573532121306320321052878573827360525321213032105287827321303271)) = box27919_10_gram11_run0 := by decide +kernel

private theorem box27919_10_gram11_run : box27919_10_gram5_right.bind (run row27919Orientation.signs 29 0x91525321502121303210528785739253b35253212130321052878573532121306320321052878573827360525321213032105287827321303271) = box27919_10_gram11_run0 :=
  box27919_10_gram11_run0_eq

private def box27919_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram11_run0 0 0 1 7 (-126895980516300) false).map Grid.toRows)
private def box27919_10_gram11_left : Option (Grid 12) := box27919_10_gram11_leftRows.map Grid.ofRows
private theorem box27919_10_gram11_left_eq : splitChild? row27919Orientation.signs box27919_10_gram11_run0 0 0 1 7 (-126895980516300) false = box27919_10_gram11_left := by decide +kernel

private def box27919_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram11_run0 0 0 1 7 (-126895980516300) true).map Grid.toRows)
private def box27919_10_gram11_right : Option (Grid 12) := box27919_10_gram11_rightRows.map Grid.ofRows
private theorem box27919_10_gram11_right_eq : splitChild? row27919Orientation.signs box27919_10_gram11_run0 0 0 1 7 (-126895980516300) true = box27919_10_gram11_right := by decide +kernel

private def box27919_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram11_left.bind (run row27919Orientation.signs 4 0x3210217332717321))).map Grid.toRows)
private def box27919_10_gram12_run0 : Option (Grid 12) := box27919_10_gram12_run0Rows.map Grid.ofRows
private theorem box27919_10_gram12_run0_eq : (box27919_10_gram11_left.bind (run row27919Orientation.signs 4 0x3210217332717321)) = box27919_10_gram12_run0 := by decide +kernel

private theorem box27919_10_gram12_run : box27919_10_gram11_left.bind (run row27919Orientation.signs 4 0x3210217332717321) = box27919_10_gram12_run0 :=
  box27919_10_gram12_run0_eq

def box27919_10_gram12 : Tree 12 := .close 4 0x3210217332717321
private theorem box27919_10_gram12_checked : box27919_10_gram12.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram12_run (by decide +kernel)

private def box27919_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram11_right.bind (run row27919Orientation.signs 14 0x76b16152b32165b26052b281b45142518541817550735471b7517031))).map Grid.toRows)
private def box27919_10_gram13_run0 : Option (Grid 12) := box27919_10_gram13_run0Rows.map Grid.ofRows
private theorem box27919_10_gram13_run0_eq : (box27919_10_gram11_right.bind (run row27919Orientation.signs 14 0x76b16152b32165b26052b281b45142518541817550735471b7517031)) = box27919_10_gram13_run0 := by decide +kernel

private theorem box27919_10_gram13_run : box27919_10_gram11_right.bind (run row27919Orientation.signs 14 0x76b16152b32165b26052b281b45142518541817550735471b7517031) = box27919_10_gram13_run0 :=
  box27919_10_gram13_run0_eq

private def box27919_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram13_run0 0 0 3 7 (58801836223723) false).map Grid.toRows)
private def box27919_10_gram13_left : Option (Grid 12) := box27919_10_gram13_leftRows.map Grid.ofRows
private theorem box27919_10_gram13_left_eq : splitChild? row27919Orientation.signs box27919_10_gram13_run0 0 0 3 7 (58801836223723) false = box27919_10_gram13_left := by decide +kernel

private def box27919_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram13_run0 0 0 3 7 (58801836223723) true).map Grid.toRows)
private def box27919_10_gram13_right : Option (Grid 12) := box27919_10_gram13_rightRows.map Grid.ofRows
private theorem box27919_10_gram13_right_eq : splitChild? row27919Orientation.signs box27919_10_gram13_run0 0 0 3 7 (58801836223723) true = box27919_10_gram13_right := by decide +kernel

private def box27919_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram13_left.bind (run row27919Orientation.signs 32 0x312032a521a5a395a574a174a763a56365b2a5626352a7427632425163b95287a395a295a54365b29652b352b281a5418541b321a3b95287857381739653925365b26352ba42b481b281425185415341965063b996b7528784758175a19485739073507397539453705343717031))).map Grid.toRows)
private def box27919_10_gram14_run0 : Option (Grid 12) := box27919_10_gram14_run0Rows.map Grid.ofRows
private theorem box27919_10_gram14_run0_eq : (box27919_10_gram13_left.bind (run row27919Orientation.signs 32 0x312032a521a5a395a574a174a763a56365b2a5626352a7427632425163b95287a395a295a54365b29652b352b281a5418541b321a3b95287857381739653925365b26352ba42b481b281425185415341965063b996b7528784758175a19485739073507397539453705343717031)) = box27919_10_gram14_run0 := by decide +kernel

private def box27919_10_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram14_run0.bind (run row27919Orientation.signs 23 0x312032a521a5a395a574a174a763a56365b2a5626352a7427632425163b95287a395a295a54365b29652b352b281))).map Grid.toRows)
private def box27919_10_gram14_run32 : Option (Grid 12) := box27919_10_gram14_run32Rows.map Grid.ofRows
private theorem box27919_10_gram14_run32_eq : (box27919_10_gram14_run0.bind (run row27919Orientation.signs 23 0x312032a521a5a395a574a174a763a56365b2a5626352a7427632425163b95287a395a295a54365b29652b352b281)) = box27919_10_gram14_run32 := by decide +kernel

private theorem box27919_10_gram14_run : box27919_10_gram13_left.bind (run row27919Orientation.signs 55 0x312032a521a5a395a574a174a763a56365b2a5626352a7427632425163b95287a395a295a54365b29652b352b281a5418541b321a3b95287857381739653925365b26352ba42b481b281425185415341965063b996b7528784758175a19485739073507397539453705343717031) = box27919_10_gram14_run32 :=
  run_from_eq row27919Orientation.signs 32 23 0x312032a521a5a395a574a174a763a56365b2a5626352a7427632425163b95287a395a295a54365b29652b352b281a5418541b321a3b95287857381739653925365b26352ba42b481b281425185415341965063b996b7528784758175a19485739073507397539453705343717031 box27919_10_gram14_run0_eq (box27919_10_gram14_run32_eq)

def box27919_10_gram14 : Tree 12 := .close 55 0x312032a521a5a395a574a174a763a56365b2a5626352a7427632425163b95287a395a295a54365b29652b352b281a5418541b321a3b95287857381739653925365b26352ba42b481b281425185415341965063b996b7528784758175a19485739073507397539453705343717031
private theorem box27919_10_gram14_checked : box27919_10_gram14.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram14_run (by decide +kernel)

private def box27919_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram13_right.bind (run row27919Orientation.signs 32 0xa543a5924372a562a3626352321063b95287a395a295857382739653925365b26352a542a291b2814251a541b32153212130321052878175a394a194857391732173975394539253437243713271))).map Grid.toRows)
private def box27919_10_gram15_run0 : Option (Grid 12) := box27919_10_gram15_run0Rows.map Grid.ofRows
private theorem box27919_10_gram15_run0_eq : (box27919_10_gram13_right.bind (run row27919Orientation.signs 32 0xa543a5924372a562a3626352321063b95287a395a295857382739653925365b26352a542a291b2814251a541b32153212130321052878175a394a194857391732173975394539253437243713271)) = box27919_10_gram15_run0 := by decide +kernel

private def box27919_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram15_run0.bind (run row27919Orientation.signs 7 0xa543a5924372a562a36263523210))).map Grid.toRows)
private def box27919_10_gram15_run32 : Option (Grid 12) := box27919_10_gram15_run32Rows.map Grid.ofRows
private theorem box27919_10_gram15_run32_eq : (box27919_10_gram15_run0.bind (run row27919Orientation.signs 7 0xa543a5924372a562a36263523210)) = box27919_10_gram15_run32 := by decide +kernel

private theorem box27919_10_gram15_run : box27919_10_gram13_right.bind (run row27919Orientation.signs 39 0xa543a5924372a562a3626352321063b95287a395a295857382739653925365b26352a542a291b2814251a541b32153212130321052878175a394a194857391732173975394539253437243713271) = box27919_10_gram15_run32 :=
  run_from_eq row27919Orientation.signs 32 7 0xa543a5924372a562a3626352321063b95287a395a295857382739653925365b26352a542a291b2814251a541b32153212130321052878175a394a194857391732173975394539253437243713271 box27919_10_gram15_run0_eq (box27919_10_gram15_run32_eq)

def box27919_10_gram15 : Tree 12 := .close 39 0xa543a5924372a562a3626352321063b95287a395a295857382739653925365b26352a542a291b2814251a541b32153212130321052878175a394a194857391732173975394539253437243713271
private theorem box27919_10_gram15_checked : box27919_10_gram15.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box27919_10_gram15_run (by decide +kernel)

def box27919_10_gram13 : Tree 12 := .split 14 0x76b16152b32165b26052b281b45142518541817550735471b7517031 3 7 (58801836223723) box27919_10_gram14 box27919_10_gram15
private theorem box27919_10_gram13_checked : box27919_10_gram13.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram13_run box27919_10_gram13_left_eq box27919_10_gram13_right_eq box27919_10_gram14_checked box27919_10_gram15_checked

def box27919_10_gram11 : Tree 12 := .split 29 0x91525321502121303210528785739253b35253212130321052878573532121306320321052878573827360525321213032105287827321303271 1 7 (-126895980516300) box27919_10_gram12 box27919_10_gram13
private theorem box27919_10_gram11_checked : box27919_10_gram11.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram11_run box27919_10_gram11_left_eq box27919_10_gram11_right_eq box27919_10_gram12_checked box27919_10_gram13_checked

def box27919_10_gram5 : Tree 12 := .split 5 0x8541435097b85471b751 3 7 (47336463770565) box27919_10_gram6 box27919_10_gram11
private theorem box27919_10_gram5_checked : box27919_10_gram5.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram5_run box27919_10_gram5_left_eq box27919_10_gram5_right_eq box27919_10_gram6_checked box27919_10_gram11_checked

def box27919_10_gram3 : Tree 12 := .split 0 0x0 1 7 (-138826778090587) box27919_10_gram4 box27919_10_gram5
private theorem box27919_10_gram3_checked : box27919_10_gram3.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram3_run box27919_10_gram3_left_eq box27919_10_gram3_right_eq box27919_10_gram4_checked box27919_10_gram5_checked

private def box27919_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram2_right.bind (run row27919Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27919_10_gram16_run0 : Option (Grid 12) := box27919_10_gram16_run0Rows.map Grid.ofRows
private theorem box27919_10_gram16_run0_eq : (box27919_10_gram2_right.bind (run row27919Orientation.signs 3 0x321021733271)) = box27919_10_gram16_run0 := by decide +kernel

private theorem box27919_10_gram16_run : box27919_10_gram2_right.bind (run row27919Orientation.signs 3 0x321021733271) = box27919_10_gram16_run0 :=
  box27919_10_gram16_run0_eq

def box27919_10_gram16 : Tree 12 := .close 3 0x321021733271
private theorem box27919_10_gram16_checked : box27919_10_gram16.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box27919_10_gram16_run (by decide +kernel)

def box27919_10_gram2 : Tree 12 := .split 14 0x321050212130321021303210b17571b521b5b17585b2b78182713271 3 7 (70267208676881) box27919_10_gram3 box27919_10_gram16
theorem box27919_10_gram2_checked : box27919_10_gram2.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram2_run box27919_10_gram2_left_eq box27919_10_gram2_right_eq box27919_10_gram3_checked box27919_10_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
