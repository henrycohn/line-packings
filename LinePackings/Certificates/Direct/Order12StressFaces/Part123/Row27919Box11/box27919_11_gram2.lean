module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box11.Bounds

/-! # Gram checks for row 27919 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram1_left.bind (run row27919Orientation.signs 16 0x5021213032102130321097b821b5b175547171b5a174985385b2b78182713271))).map Grid.toRows)
private def box27919_11_gram2_run0 : Option (Grid 12) := box27919_11_gram2_run0Rows.map Grid.ofRows
private theorem box27919_11_gram2_run0_eq : (box27919_11_gram1_left.bind (run row27919Orientation.signs 16 0x5021213032102130321097b821b5b175547171b5a174985385b2b78182713271)) = box27919_11_gram2_run0 := by decide +kernel

private theorem box27919_11_gram2_run : box27919_11_gram1_left.bind (run row27919Orientation.signs 16 0x5021213032102130321097b821b5b175547171b5a174985385b2b78182713271) = box27919_11_gram2_run0 :=
  box27919_11_gram2_run0_eq

private def box27919_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram2_run0 0 0 3 7 (70544646832061) false).map Grid.toRows)
private def box27919_11_gram2_left : Option (Grid 12) := box27919_11_gram2_leftRows.map Grid.ofRows
private theorem box27919_11_gram2_left_eq : splitChild? row27919Orientation.signs box27919_11_gram2_run0 0 0 3 7 (70544646832061) false = box27919_11_gram2_left := by decide +kernel

private def box27919_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram2_run0 0 0 3 7 (70544646832061) true).map Grid.toRows)
private def box27919_11_gram2_right : Option (Grid 12) := box27919_11_gram2_rightRows.map Grid.ofRows
private theorem box27919_11_gram2_right_eq : splitChild? row27919Orientation.signs box27919_11_gram2_run0 0 0 3 7 (70544646832061) true = box27919_11_gram2_right := by decide +kernel

private theorem box27919_11_gram3_run : box27919_11_gram2_left.bind (run row27919Orientation.signs 0 0x0) = box27919_11_gram2_left :=
  run_from_zero row27919Orientation.signs 0 box27919_11_gram2_left

private def box27919_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram2_left 0 0 3 7 (48020308618579) false).map Grid.toRows)
private def box27919_11_gram3_left : Option (Grid 12) := box27919_11_gram3_leftRows.map Grid.ofRows
private theorem box27919_11_gram3_left_eq : splitChild? row27919Orientation.signs box27919_11_gram2_left 0 0 3 7 (48020308618579) false = box27919_11_gram3_left := by decide +kernel

private def box27919_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram2_left 0 0 3 7 (48020308618579) true).map Grid.toRows)
private def box27919_11_gram3_right : Option (Grid 12) := box27919_11_gram3_rightRows.map Grid.ofRows
private theorem box27919_11_gram3_right_eq : splitChild? row27919Orientation.signs box27919_11_gram2_left 0 0 3 7 (48020308618579) true = box27919_11_gram3_right := by decide +kernel

private def box27919_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram3_left.bind (run row27919Orientation.signs 1 0x4350))).map Grid.toRows)
private def box27919_11_gram4_run0 : Option (Grid 12) := box27919_11_gram4_run0Rows.map Grid.ofRows
private theorem box27919_11_gram4_run0_eq : (box27919_11_gram3_left.bind (run row27919Orientation.signs 1 0x4350)) = box27919_11_gram4_run0 := by decide +kernel

private theorem box27919_11_gram4_run : box27919_11_gram3_left.bind (run row27919Orientation.signs 1 0x4350) = box27919_11_gram4_run0 :=
  box27919_11_gram4_run0_eq

private def box27919_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram4_run0 0 0 1 7 (-135904298938078) false).map Grid.toRows)
private def box27919_11_gram4_left : Option (Grid 12) := box27919_11_gram4_leftRows.map Grid.ofRows
private theorem box27919_11_gram4_left_eq : splitChild? row27919Orientation.signs box27919_11_gram4_run0 0 0 1 7 (-135904298938078) false = box27919_11_gram4_left := by decide +kernel

private def box27919_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram4_run0 0 0 1 7 (-135904298938078) true).map Grid.toRows)
private def box27919_11_gram4_right : Option (Grid 12) := box27919_11_gram4_rightRows.map Grid.ofRows
private theorem box27919_11_gram4_right_eq : splitChild? row27919Orientation.signs box27919_11_gram4_run0 0 0 1 7 (-135904298938078) true = box27919_11_gram4_right := by decide +kernel

private def box27919_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram4_left.bind (run row27919Orientation.signs 2 0x80628271))).map Grid.toRows)
private def box27919_11_gram5_run0 : Option (Grid 12) := box27919_11_gram5_run0Rows.map Grid.ofRows
private theorem box27919_11_gram5_run0_eq : (box27919_11_gram4_left.bind (run row27919Orientation.signs 2 0x80628271)) = box27919_11_gram5_run0 := by decide +kernel

private theorem box27919_11_gram5_run : box27919_11_gram4_left.bind (run row27919Orientation.signs 2 0x80628271) = box27919_11_gram5_run0 :=
  box27919_11_gram5_run0_eq

def box27919_11_gram5 : Tree 12 := .close 2 0x80628271
private theorem box27919_11_gram5_checked : box27919_11_gram5.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box27919_11_gram5_run (by decide +kernel)

private def box27919_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram4_right.bind (run row27919Orientation.signs 11 0x945096b76387975376b25341b287b47554714371b751))).map Grid.toRows)
private def box27919_11_gram6_run0 : Option (Grid 12) := box27919_11_gram6_run0Rows.map Grid.ofRows
private theorem box27919_11_gram6_run0_eq : (box27919_11_gram4_right.bind (run row27919Orientation.signs 11 0x945096b76387975376b25341b287b47554714371b751)) = box27919_11_gram6_run0 := by decide +kernel

private theorem box27919_11_gram6_run : box27919_11_gram4_right.bind (run row27919Orientation.signs 11 0x945096b76387975376b25341b287b47554714371b751) = box27919_11_gram6_run0 :=
  box27919_11_gram6_run0_eq

private def box27919_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram6_run0 0 0 3 7 (36758139511838) false).map Grid.toRows)
private def box27919_11_gram6_left : Option (Grid 12) := box27919_11_gram6_leftRows.map Grid.ofRows
private theorem box27919_11_gram6_left_eq : splitChild? row27919Orientation.signs box27919_11_gram6_run0 0 0 3 7 (36758139511838) false = box27919_11_gram6_left := by decide +kernel

private def box27919_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram6_run0 0 0 3 7 (36758139511838) true).map Grid.toRows)
private def box27919_11_gram6_right : Option (Grid 12) := box27919_11_gram6_rightRows.map Grid.ofRows
private theorem box27919_11_gram6_right_eq : splitChild? row27919Orientation.signs box27919_11_gram6_run0 0 0 3 7 (36758139511838) true = box27919_11_gram6_right := by decide +kernel

private def box27919_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram6_left.bind (run row27919Orientation.signs 32 0x64a996736573768363b9638776839673945363b943b86387528782b576839673b35263b96387528782b5768396736387528782b57683b35263b9528782b5967363b96387528782b585739753b3525341b387528782b585734371))).map Grid.toRows)
private def box27919_11_gram7_run0 : Option (Grid 12) := box27919_11_gram7_run0Rows.map Grid.ofRows
private theorem box27919_11_gram7_run0_eq : (box27919_11_gram6_left.bind (run row27919Orientation.signs 32 0x64a996736573768363b9638776839673945363b943b86387528782b576839673b35263b96387528782b5768396736387528782b57683b35263b9528782b5967363b96387528782b585739753b3525341b387528782b585734371)) = box27919_11_gram7_run0 := by decide +kernel

private def box27919_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram7_run0.bind (run row27919Orientation.signs 13 0x64a996736573768363b9638776839673945363b943b863875287))).map Grid.toRows)
private def box27919_11_gram7_run32 : Option (Grid 12) := box27919_11_gram7_run32Rows.map Grid.ofRows
private theorem box27919_11_gram7_run32_eq : (box27919_11_gram7_run0.bind (run row27919Orientation.signs 13 0x64a996736573768363b9638776839673945363b943b863875287)) = box27919_11_gram7_run32 := by decide +kernel

private theorem box27919_11_gram7_run : box27919_11_gram6_left.bind (run row27919Orientation.signs 45 0x64a996736573768363b9638776839673945363b943b86387528782b576839673b35263b96387528782b5768396736387528782b57683b35263b9528782b5967363b96387528782b585739753b3525341b387528782b585734371) = box27919_11_gram7_run32 :=
  run_from_eq row27919Orientation.signs 32 13 0x64a996736573768363b9638776839673945363b943b86387528782b576839673b35263b96387528782b5768396736387528782b57683b35263b9528782b5967363b96387528782b585739753b3525341b387528782b585734371 box27919_11_gram7_run0_eq (box27919_11_gram7_run32_eq)

private def box27919_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram7_run32 0 0 1 7 (-125478411235862) false).map Grid.toRows)
private def box27919_11_gram7_left : Option (Grid 12) := box27919_11_gram7_leftRows.map Grid.ofRows
private theorem box27919_11_gram7_left_eq : splitChild? row27919Orientation.signs box27919_11_gram7_run32 0 0 1 7 (-125478411235862) false = box27919_11_gram7_left := by decide +kernel

private def box27919_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram7_run32 0 0 1 7 (-125478411235862) true).map Grid.toRows)
private def box27919_11_gram7_right : Option (Grid 12) := box27919_11_gram7_rightRows.map Grid.ofRows
private theorem box27919_11_gram7_right_eq : splitChild? row27919Orientation.signs box27919_11_gram7_run32 0 0 1 7 (-125478411235862) true = box27919_11_gram7_right := by decide +kernel

private def box27919_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram7_left.bind (run row27919Orientation.signs 22 0x7143734143b973b843b8b38794a66485b47596a49453645385b265b2b352b781b2815471437182713271b751))).map Grid.toRows)
private def box27919_11_gram8_run0 : Option (Grid 12) := box27919_11_gram8_run0Rows.map Grid.ofRows
private theorem box27919_11_gram8_run0_eq : (box27919_11_gram7_left.bind (run row27919Orientation.signs 22 0x7143734143b973b843b8b38794a66485b47596a49453645385b265b2b352b781b2815471437182713271b751)) = box27919_11_gram8_run0 := by decide +kernel

private theorem box27919_11_gram8_run : box27919_11_gram7_left.bind (run row27919Orientation.signs 22 0x7143734143b973b843b8b38794a66485b47596a49453645385b265b2b352b781b2815471437182713271b751) = box27919_11_gram8_run0 :=
  box27919_11_gram8_run0_eq

def box27919_11_gram8 : Tree 12 := .close 22 0x7143734143b973b843b8b38794a66485b47596a49453645385b265b2b352b781b2815471437182713271b751
private theorem box27919_11_gram8_checked : box27919_11_gram8.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box27919_11_gram8_run (by decide +kernel)

private def box27919_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram7_right.bind (run row27919Orientation.signs 32 0xba21ba90b290213032b992a5b375b084a574a174a07452739073a763a5639753a253a54365b2a062b052a2915341a231a0314031213063b992b6a395b3754375a394a174917360735073975394539253a54360b2a791b451a54153413270a394a194b084917380739453547143717031))).map Grid.toRows)
private def box27919_11_gram9_run0 : Option (Grid 12) := box27919_11_gram9_run0Rows.map Grid.ofRows
private theorem box27919_11_gram9_run0_eq : (box27919_11_gram7_right.bind (run row27919Orientation.signs 32 0xba21ba90b290213032b992a5b375b084a574a174a07452739073a763a5639753a253a54365b2a062b052a2915341a231a0314031213063b992b6a395b3754375a394a174917360735073975394539253a54360b2a791b451a54153413270a394a194b084917380739453547143717031)) = box27919_11_gram9_run0 := by decide +kernel

private def box27919_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram9_run0.bind (run row27919Orientation.signs 24 0xba21ba90b290213032b992a5b375b084a574a174a07452739073a763a5639753a253a54365b2a062b052a2915341a231))).map Grid.toRows)
private def box27919_11_gram9_run32 : Option (Grid 12) := box27919_11_gram9_run32Rows.map Grid.ofRows
private theorem box27919_11_gram9_run32_eq : (box27919_11_gram9_run0.bind (run row27919Orientation.signs 24 0xba21ba90b290213032b992a5b375b084a574a174a07452739073a763a5639753a253a54365b2a062b052a2915341a231)) = box27919_11_gram9_run32 := by decide +kernel

private theorem box27919_11_gram9_run : box27919_11_gram7_right.bind (run row27919Orientation.signs 56 0xba21ba90b290213032b992a5b375b084a574a174a07452739073a763a5639753a253a54365b2a062b052a2915341a231a0314031213063b992b6a395b3754375a394a174917360735073975394539253a54360b2a791b451a54153413270a394a194b084917380739453547143717031) = box27919_11_gram9_run32 :=
  run_from_eq row27919Orientation.signs 32 24 0xba21ba90b290213032b992a5b375b084a574a174a07452739073a763a5639753a253a54365b2a062b052a2915341a231a0314031213063b992b6a395b3754375a394a174917360735073975394539253a54360b2a791b451a54153413270a394a194b084917380739453547143717031 box27919_11_gram9_run0_eq (box27919_11_gram9_run32_eq)

def box27919_11_gram9 : Tree 12 := .close 56 0xba21ba90b290213032b992a5b375b084a574a174a07452739073a763a5639753a253a54365b2a062b052a2915341a231a0314031213063b992b6a395b3754375a394a174917360735073975394539253a54360b2a791b451a54153413270a394a194b084917380739453547143717031
private theorem box27919_11_gram9_checked : box27919_11_gram9.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box27919_11_gram9_run (by decide +kernel)

def box27919_11_gram7 : Tree 12 := .split 45 0x64a996736573768363b9638776839673945363b943b86387528782b576839673b35263b96387528782b5768396736387528782b57683b35263b9528782b5967363b96387528782b585739753b3525341b387528782b585734371 1 7 (-125478411235862) box27919_11_gram8 box27919_11_gram9
private theorem box27919_11_gram7_checked : box27919_11_gram7.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box27919_11_gram7_run box27919_11_gram7_left_eq box27919_11_gram7_right_eq box27919_11_gram8_checked box27919_11_gram9_checked

private def box27919_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram6_right.bind (run row27919Orientation.signs 10 0x321065b2b35221303210528782b5857321733271))).map Grid.toRows)
private def box27919_11_gram10_run0 : Option (Grid 12) := box27919_11_gram10_run0Rows.map Grid.ofRows
private theorem box27919_11_gram10_run0_eq : (box27919_11_gram6_right.bind (run row27919Orientation.signs 10 0x321065b2b35221303210528782b5857321733271)) = box27919_11_gram10_run0 := by decide +kernel

private theorem box27919_11_gram10_run : box27919_11_gram6_right.bind (run row27919Orientation.signs 10 0x321065b2b35221303210528782b5857321733271) = box27919_11_gram10_run0 :=
  box27919_11_gram10_run0_eq

private def box27919_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram10_run0 0 0 1 7 (-125478411235862) false).map Grid.toRows)
private def box27919_11_gram10_left : Option (Grid 12) := box27919_11_gram10_leftRows.map Grid.ofRows
private theorem box27919_11_gram10_left_eq : splitChild? row27919Orientation.signs box27919_11_gram10_run0 0 0 1 7 (-125478411235862) false = box27919_11_gram10_left := by decide +kernel

private def box27919_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram10_run0 0 0 1 7 (-125478411235862) true).map Grid.toRows)
private def box27919_11_gram10_right : Option (Grid 12) := box27919_11_gram10_rightRows.map Grid.ofRows
private theorem box27919_11_gram10_right_eq : splitChild? row27919Orientation.signs box27919_11_gram10_run0 0 0 1 7 (-125478411235862) true = box27919_11_gram10_right := by decide +kernel

private def box27919_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram10_left.bind (run row27919Orientation.signs 32 0xa562a532a541532121303210a3b9a2b95287a1b661b58573925395b265b261b2ba4282b142b1b481b45142518541b321532121303210b2875287b17581752173925385b2b781547182713271b751))).map Grid.toRows)
private def box27919_11_gram11_run0 : Option (Grid 12) := box27919_11_gram11_run0Rows.map Grid.ofRows
private theorem box27919_11_gram11_run0_eq : (box27919_11_gram10_left.bind (run row27919Orientation.signs 32 0xa562a532a541532121303210a3b9a2b95287a1b661b58573925395b265b261b2ba4282b142b1b481b45142518541b321532121303210b2875287b17581752173925385b2b781547182713271b751)) = box27919_11_gram11_run0 := by decide +kernel

private def box27919_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram11_run0.bind (run row27919Orientation.signs 7 0xa562a532a541532121303210a3b9))).map Grid.toRows)
private def box27919_11_gram11_run32 : Option (Grid 12) := box27919_11_gram11_run32Rows.map Grid.ofRows
private theorem box27919_11_gram11_run32_eq : (box27919_11_gram11_run0.bind (run row27919Orientation.signs 7 0xa562a532a541532121303210a3b9)) = box27919_11_gram11_run32 := by decide +kernel

private theorem box27919_11_gram11_run : box27919_11_gram10_left.bind (run row27919Orientation.signs 39 0xa562a532a541532121303210a3b9a2b95287a1b661b58573925395b265b261b2ba4282b142b1b481b45142518541b321532121303210b2875287b17581752173925385b2b781547182713271b751) = box27919_11_gram11_run32 :=
  run_from_eq row27919Orientation.signs 32 7 0xa562a532a541532121303210a3b9a2b95287a1b661b58573925395b265b261b2ba4282b142b1b481b45142518541b321532121303210b2875287b17581752173925385b2b781547182713271b751 box27919_11_gram11_run0_eq (box27919_11_gram11_run32_eq)

def box27919_11_gram11 : Tree 12 := .close 39 0xa562a532a541532121303210a3b9a2b95287a1b661b58573925395b265b261b2ba4282b142b1b481b45142518541b321532121303210b2875287b17581752173925385b2b781547182713271b751
private theorem box27919_11_gram11_checked : box27919_11_gram11.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box27919_11_gram11_run (by decide +kernel)

private def box27919_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram10_right.bind (run row27919Orientation.signs 32 0x321032a521a5a395a574a174a754a763a563a54365b263527632653263b9528782b5a3959673a54365b2b35263527632a541854163b9528782b58475b3758175a394a1948573917397539653945365b2b3526352534163b9b287528782b585735471b37153714371b751))).map Grid.toRows)
private def box27919_11_gram12_run0 : Option (Grid 12) := box27919_11_gram12_run0Rows.map Grid.ofRows
private theorem box27919_11_gram12_run0_eq : (box27919_11_gram10_right.bind (run row27919Orientation.signs 32 0x321032a521a5a395a574a174a754a763a563a54365b263527632653263b9528782b5a3959673a54365b2b35263527632a541854163b9528782b58475b3758175a394a1948573917397539653945365b2b3526352534163b9b287528782b585735471b37153714371b751)) = box27919_11_gram12_run0 := by decide +kernel

private def box27919_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram12_run0.bind (run row27919Orientation.signs 21 0x321032a521a5a395a574a174a754a763a563a54365b263527632653263b9528782b5a3959673a54365b2))).map Grid.toRows)
private def box27919_11_gram12_run32 : Option (Grid 12) := box27919_11_gram12_run32Rows.map Grid.ofRows
private theorem box27919_11_gram12_run32_eq : (box27919_11_gram12_run0.bind (run row27919Orientation.signs 21 0x321032a521a5a395a574a174a754a763a563a54365b263527632653263b9528782b5a3959673a54365b2)) = box27919_11_gram12_run32 := by decide +kernel

private theorem box27919_11_gram12_run : box27919_11_gram10_right.bind (run row27919Orientation.signs 53 0x321032a521a5a395a574a174a754a763a563a54365b263527632653263b9528782b5a3959673a54365b2b35263527632a541854163b9528782b58475b3758175a394a1948573917397539653945365b2b3526352534163b9b287528782b585735471b37153714371b751) = box27919_11_gram12_run32 :=
  run_from_eq row27919Orientation.signs 32 21 0x321032a521a5a395a574a174a754a763a563a54365b263527632653263b9528782b5a3959673a54365b2b35263527632a541854163b9528782b58475b3758175a394a1948573917397539653945365b2b3526352534163b9b287528782b585735471b37153714371b751 box27919_11_gram12_run0_eq (box27919_11_gram12_run32_eq)

def box27919_11_gram12 : Tree 12 := .close 53 0x321032a521a5a395a574a174a754a763a563a54365b263527632653263b9528782b5a3959673a54365b2b35263527632a541854163b9528782b58475b3758175a394a1948573917397539653945365b2b3526352534163b9b287528782b585735471b37153714371b751
private theorem box27919_11_gram12_checked : box27919_11_gram12.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box27919_11_gram12_run (by decide +kernel)

def box27919_11_gram10 : Tree 12 := .split 10 0x321065b2b35221303210528782b5857321733271 1 7 (-125478411235862) box27919_11_gram11 box27919_11_gram12
private theorem box27919_11_gram10_checked : box27919_11_gram10.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram10_run box27919_11_gram10_left_eq box27919_11_gram10_right_eq box27919_11_gram11_checked box27919_11_gram12_checked

def box27919_11_gram6 : Tree 12 := .split 11 0x945096b76387975376b25341b287b47554714371b751 3 7 (36758139511838) box27919_11_gram7 box27919_11_gram10
private theorem box27919_11_gram6_checked : box27919_11_gram6.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram6_run box27919_11_gram6_left_eq box27919_11_gram6_right_eq box27919_11_gram7_checked box27919_11_gram10_checked

def box27919_11_gram4 : Tree 12 := .split 1 0x4350 1 7 (-135904298938078) box27919_11_gram5 box27919_11_gram6
private theorem box27919_11_gram4_checked : box27919_11_gram4.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box27919_11_gram4_run box27919_11_gram4_left_eq box27919_11_gram4_right_eq box27919_11_gram5_checked box27919_11_gram6_checked

private def box27919_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram3_right.bind (run row27919Orientation.signs 32 0x63b99653705396b276b265b26352b321532150212130321052878573925365b2b28185215321213063203210528785738273532121303210528785738273213060523271))).map Grid.toRows)
private def box27919_11_gram13_run0 : Option (Grid 12) := box27919_11_gram13_run0Rows.map Grid.ofRows
private theorem box27919_11_gram13_run0_eq : (box27919_11_gram3_right.bind (run row27919Orientation.signs 32 0x63b99653705396b276b265b26352b321532150212130321052878573925365b2b28185215321213063203210528785738273532121303210528785738273213060523271)) = box27919_11_gram13_run0 := by decide +kernel

private def box27919_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram13_run0.bind (run row27919Orientation.signs 2 0x63b99653))).map Grid.toRows)
private def box27919_11_gram13_run32 : Option (Grid 12) := box27919_11_gram13_run32Rows.map Grid.ofRows
private theorem box27919_11_gram13_run32_eq : (box27919_11_gram13_run0.bind (run row27919Orientation.signs 2 0x63b99653)) = box27919_11_gram13_run32 := by decide +kernel

private theorem box27919_11_gram13_run : box27919_11_gram3_right.bind (run row27919Orientation.signs 34 0x63b99653705396b276b265b26352b321532150212130321052878573925365b2b28185215321213063203210528785738273532121303210528785738273213060523271) = box27919_11_gram13_run32 :=
  run_from_eq row27919Orientation.signs 32 2 0x63b99653705396b276b265b26352b321532150212130321052878573925365b2b28185215321213063203210528785738273532121303210528785738273213060523271 box27919_11_gram13_run0_eq (box27919_11_gram13_run32_eq)

private def box27919_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram13_run32 0 0 1 7 (-129624149007859) false).map Grid.toRows)
private def box27919_11_gram13_left : Option (Grid 12) := box27919_11_gram13_leftRows.map Grid.ofRows
private theorem box27919_11_gram13_left_eq : splitChild? row27919Orientation.signs box27919_11_gram13_run32 0 0 1 7 (-129624149007859) false = box27919_11_gram13_left := by decide +kernel

private def box27919_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram13_run32 0 0 1 7 (-129624149007859) true).map Grid.toRows)
private def box27919_11_gram13_right : Option (Grid 12) := box27919_11_gram13_rightRows.map Grid.ofRows
private theorem box27919_11_gram13_right_eq : splitChild? row27919Orientation.signs box27919_11_gram13_run32 0 0 1 7 (-129624149007859) true = box27919_11_gram13_right := by decide +kernel

private def box27919_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram13_left.bind (run row27919Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27919_11_gram14_run0 : Option (Grid 12) := box27919_11_gram14_run0Rows.map Grid.ofRows
private theorem box27919_11_gram14_run0_eq : (box27919_11_gram13_left.bind (run row27919Orientation.signs 1 0x3271)) = box27919_11_gram14_run0 := by decide +kernel

private theorem box27919_11_gram14_run : box27919_11_gram13_left.bind (run row27919Orientation.signs 1 0x3271) = box27919_11_gram14_run0 :=
  box27919_11_gram14_run0_eq

def box27919_11_gram14 : Tree 12 := .close 1 0x3271
private theorem box27919_11_gram14_checked : box27919_11_gram14.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box27919_11_gram14_run (by decide +kernel)

private def box27919_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram13_right.bind (run row27919Orientation.signs 28 0xa3b9ba42a253a3b9ba42b321b28142518541532163b9528781758573925365b2b352532152879653b451a541854185736073763254717031))).map Grid.toRows)
private def box27919_11_gram15_run0 : Option (Grid 12) := box27919_11_gram15_run0Rows.map Grid.ofRows
private theorem box27919_11_gram15_run0_eq : (box27919_11_gram13_right.bind (run row27919Orientation.signs 28 0xa3b9ba42a253a3b9ba42b321b28142518541532163b9528781758573925365b2b352532152879653b451a541854185736073763254717031)) = box27919_11_gram15_run0 := by decide +kernel

private theorem box27919_11_gram15_run : box27919_11_gram13_right.bind (run row27919Orientation.signs 28 0xa3b9ba42a253a3b9ba42b321b28142518541532163b9528781758573925365b2b352532152879653b451a541854185736073763254717031) = box27919_11_gram15_run0 :=
  box27919_11_gram15_run0_eq

private def box27919_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram15_run0 0 0 3 7 (59282477725320) false).map Grid.toRows)
private def box27919_11_gram15_left : Option (Grid 12) := box27919_11_gram15_leftRows.map Grid.ofRows
private theorem box27919_11_gram15_left_eq : splitChild? row27919Orientation.signs box27919_11_gram15_run0 0 0 3 7 (59282477725320) false = box27919_11_gram15_left := by decide +kernel

private def box27919_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram15_run0 0 0 3 7 (59282477725320) true).map Grid.toRows)
private def box27919_11_gram15_right : Option (Grid 12) := box27919_11_gram15_rightRows.map Grid.ofRows
private theorem box27919_11_gram15_right_eq : splitChild? row27919Orientation.signs box27919_11_gram15_run0 0 0 3 7 (59282477725320) true = box27919_11_gram15_right := by decide +kernel

private def box27919_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram15_left.bind (run row27919Orientation.signs 32 0x50a4a574a074a7545073a763a563a54365b2a562a362a0626352a742763263b95287a395a2959673a543a562a291a54185414031b321a3b9a194a2539253a54365b291b24372b35263529152ba42b2814251532194505287817585739073607350739753a253705343717031))).map Grid.toRows)
private def box27919_11_gram16_run0 : Option (Grid 12) := box27919_11_gram16_run0Rows.map Grid.ofRows
private theorem box27919_11_gram16_run0_eq : (box27919_11_gram15_left.bind (run row27919Orientation.signs 32 0x50a4a574a074a7545073a763a563a54365b2a562a362a0626352a742763263b95287a395a2959673a543a562a291a54185414031b321a3b9a194a2539253a54365b291b24372b35263529152ba42b2814251532194505287817585739073607350739753a253705343717031)) = box27919_11_gram16_run0 := by decide +kernel

private def box27919_11_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram16_run0.bind (run row27919Orientation.signs 22 0x50a4a574a074a7545073a763a563a54365b2a562a362a0626352a742763263b95287a395a2959673a543a562))).map Grid.toRows)
private def box27919_11_gram16_run32 : Option (Grid 12) := box27919_11_gram16_run32Rows.map Grid.ofRows
private theorem box27919_11_gram16_run32_eq : (box27919_11_gram16_run0.bind (run row27919Orientation.signs 22 0x50a4a574a074a7545073a763a563a54365b2a562a362a0626352a742763263b95287a395a2959673a543a562)) = box27919_11_gram16_run32 := by decide +kernel

private theorem box27919_11_gram16_run : box27919_11_gram15_left.bind (run row27919Orientation.signs 54 0x50a4a574a074a7545073a763a563a54365b2a562a362a0626352a742763263b95287a395a2959673a543a562a291a54185414031b321a3b9a194a2539253a54365b291b24372b35263529152ba42b2814251532194505287817585739073607350739753a253705343717031) = box27919_11_gram16_run32 :=
  run_from_eq row27919Orientation.signs 32 22 0x50a4a574a074a7545073a763a563a54365b2a562a362a0626352a742763263b95287a395a2959673a543a562a291a54185414031b321a3b9a194a2539253a54365b291b24372b35263529152ba42b2814251532194505287817585739073607350739753a253705343717031 box27919_11_gram16_run0_eq (box27919_11_gram16_run32_eq)

def box27919_11_gram16 : Tree 12 := .close 54 0x50a4a574a074a7545073a763a563a54365b2a562a362a0626352a742763263b95287a395a2959673a543a562a291a54185414031b321a3b9a194a2539253a54365b291b24372b35263529152ba42b2814251532194505287817585739073607350739753a253705343717031
private theorem box27919_11_gram16_checked : box27919_11_gram16.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box27919_11_gram16_run (by decide +kernel)

private def box27919_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram15_right.bind (run row27919Orientation.signs 32 0xa05454a3a563a053a54365b24372a362a06263525032b281547143714251403173215321502121308120321063b95287a395a2959673857382732173807397539253a5434372b35276327132437132717031))).map Grid.toRows)
private def box27919_11_gram17_run0 : Option (Grid 12) := box27919_11_gram17_run0Rows.map Grid.ofRows
private theorem box27919_11_gram17_run0_eq : (box27919_11_gram15_right.bind (run row27919Orientation.signs 32 0xa05454a3a563a053a54365b24372a362a06263525032b281547143714251403173215321502121308120321063b95287a395a2959673857382732173807397539253a5434372b35276327132437132717031)) = box27919_11_gram17_run0 := by decide +kernel

private def box27919_11_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram17_run0.bind (run row27919Orientation.signs 9 0xa05454a3a563a053a54365b24372a362a062))).map Grid.toRows)
private def box27919_11_gram17_run32 : Option (Grid 12) := box27919_11_gram17_run32Rows.map Grid.ofRows
private theorem box27919_11_gram17_run32_eq : (box27919_11_gram17_run0.bind (run row27919Orientation.signs 9 0xa05454a3a563a053a54365b24372a362a062)) = box27919_11_gram17_run32 := by decide +kernel

private theorem box27919_11_gram17_run : box27919_11_gram15_right.bind (run row27919Orientation.signs 41 0xa05454a3a563a053a54365b24372a362a06263525032b281547143714251403173215321502121308120321063b95287a395a2959673857382732173807397539253a5434372b35276327132437132717031) = box27919_11_gram17_run32 :=
  run_from_eq row27919Orientation.signs 32 9 0xa05454a3a563a053a54365b24372a362a06263525032b281547143714251403173215321502121308120321063b95287a395a2959673857382732173807397539253a5434372b35276327132437132717031 box27919_11_gram17_run0_eq (box27919_11_gram17_run32_eq)

def box27919_11_gram17 : Tree 12 := .close 41 0xa05454a3a563a053a54365b24372a362a06263525032b281547143714251403173215321502121308120321063b95287a395a2959673857382732173807397539253a5434372b35276327132437132717031
private theorem box27919_11_gram17_checked : box27919_11_gram17.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box27919_11_gram17_run (by decide +kernel)

def box27919_11_gram15 : Tree 12 := .split 28 0xa3b9ba42a253a3b9ba42b321b28142518541532163b9528781758573925365b2b352532152879653b451a541854185736073763254717031 3 7 (59282477725320) box27919_11_gram16 box27919_11_gram17
private theorem box27919_11_gram15_checked : box27919_11_gram15.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram15_run box27919_11_gram15_left_eq box27919_11_gram15_right_eq box27919_11_gram16_checked box27919_11_gram17_checked

def box27919_11_gram13 : Tree 12 := .split 34 0x63b99653705396b276b265b26352b321532150212130321052878573925365b2b28185215321213063203210528785738273532121303210528785738273213060523271 1 7 (-129624149007859) box27919_11_gram14 box27919_11_gram15
private theorem box27919_11_gram13_checked : box27919_11_gram13.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram13_run box27919_11_gram13_left_eq box27919_11_gram13_right_eq box27919_11_gram14_checked box27919_11_gram15_checked

def box27919_11_gram3 : Tree 12 := .split 0 0x0 3 7 (48020308618579) box27919_11_gram4 box27919_11_gram13
private theorem box27919_11_gram3_checked : box27919_11_gram3.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box27919_11_gram3_run box27919_11_gram3_left_eq box27919_11_gram3_right_eq box27919_11_gram4_checked box27919_11_gram13_checked

private def box27919_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram2_right.bind (run row27919Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27919_11_gram18_run0 : Option (Grid 12) := box27919_11_gram18_run0Rows.map Grid.ofRows
private theorem box27919_11_gram18_run0_eq : (box27919_11_gram2_right.bind (run row27919Orientation.signs 3 0x321021733271)) = box27919_11_gram18_run0 := by decide +kernel

private theorem box27919_11_gram18_run : box27919_11_gram2_right.bind (run row27919Orientation.signs 3 0x321021733271) = box27919_11_gram18_run0 :=
  box27919_11_gram18_run0_eq

def box27919_11_gram18 : Tree 12 := .close 3 0x321021733271
private theorem box27919_11_gram18_checked : box27919_11_gram18.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box27919_11_gram18_run (by decide +kernel)

def box27919_11_gram2 : Tree 12 := .split 16 0x5021213032102130321097b821b5b175547171b5a174985385b2b78182713271 3 7 (70544646832061) box27919_11_gram3 box27919_11_gram18
theorem box27919_11_gram2_checked : box27919_11_gram2.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box27919_11_gram2_run box27919_11_gram2_left_eq box27919_11_gram2_right_eq box27919_11_gram3_checked box27919_11_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
