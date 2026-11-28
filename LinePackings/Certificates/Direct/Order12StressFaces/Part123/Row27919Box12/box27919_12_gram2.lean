module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box12.Bounds

/-! # Gram checks for row 27919 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram1_left.bind (run row27919Orientation.signs 14 0xb17554715021321097b8b28771b521b5b175985385b2b78182713271))).map Grid.toRows)
private def box27919_12_gram2_run0 : Option (Grid 12) := box27919_12_gram2_run0Rows.map Grid.ofRows
private theorem box27919_12_gram2_run0_eq : (box27919_12_gram1_left.bind (run row27919Orientation.signs 14 0xb17554715021321097b8b28771b521b5b175985385b2b78182713271)) = box27919_12_gram2_run0 := by decide +kernel

private theorem box27919_12_gram2_run : box27919_12_gram1_left.bind (run row27919Orientation.signs 14 0xb17554715021321097b8b28771b521b5b175985385b2b78182713271) = box27919_12_gram2_run0 :=
  box27919_12_gram2_run0_eq

private def box27919_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram2_run0 0 0 3 7 (67248743729010) false).map Grid.toRows)
private def box27919_12_gram2_left : Option (Grid 12) := box27919_12_gram2_leftRows.map Grid.ofRows
private theorem box27919_12_gram2_left_eq : splitChild? row27919Orientation.signs box27919_12_gram2_run0 0 0 3 7 (67248743729010) false = box27919_12_gram2_left := by decide +kernel

private def box27919_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram2_run0 0 0 3 7 (67248743729010) true).map Grid.toRows)
private def box27919_12_gram2_right : Option (Grid 12) := box27919_12_gram2_rightRows.map Grid.ofRows
private theorem box27919_12_gram2_right_eq : splitChild? row27919Orientation.signs box27919_12_gram2_run0 0 0 3 7 (67248743729010) true = box27919_12_gram2_right := by decide +kernel

private theorem box27919_12_gram3_run : box27919_12_gram2_left.bind (run row27919Orientation.signs 0 0x0) = box27919_12_gram2_left :=
  run_from_zero row27919Orientation.signs 0 box27919_12_gram2_left

private def box27919_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram2_left 0 0 3 7 (46918452606734) false).map Grid.toRows)
private def box27919_12_gram3_left : Option (Grid 12) := box27919_12_gram3_leftRows.map Grid.ofRows
private theorem box27919_12_gram3_left_eq : splitChild? row27919Orientation.signs box27919_12_gram2_left 0 0 3 7 (46918452606734) false = box27919_12_gram3_left := by decide +kernel

private def box27919_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram2_left 0 0 3 7 (46918452606734) true).map Grid.toRows)
private def box27919_12_gram3_right : Option (Grid 12) := box27919_12_gram3_rightRows.map Grid.ofRows
private theorem box27919_12_gram3_right_eq : splitChild? row27919Orientation.signs box27919_12_gram2_left 0 0 3 7 (46918452606734) true = box27919_12_gram3_right := by decide +kernel

private def box27919_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram3_left.bind (run row27919Orientation.signs 1 0x4350))).map Grid.toRows)
private def box27919_12_gram4_run0 : Option (Grid 12) := box27919_12_gram4_run0Rows.map Grid.ofRows
private theorem box27919_12_gram4_run0_eq : (box27919_12_gram3_left.bind (run row27919Orientation.signs 1 0x4350)) = box27919_12_gram4_run0 := by decide +kernel

private theorem box27919_12_gram4_run : box27919_12_gram3_left.bind (run row27919Orientation.signs 1 0x4350) = box27919_12_gram4_run0 :=
  box27919_12_gram4_run0_eq

private def box27919_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram4_run0 0 0 1 7 (-132954633798995) false).map Grid.toRows)
private def box27919_12_gram4_left : Option (Grid 12) := box27919_12_gram4_leftRows.map Grid.ofRows
private theorem box27919_12_gram4_left_eq : splitChild? row27919Orientation.signs box27919_12_gram4_run0 0 0 1 7 (-132954633798995) false = box27919_12_gram4_left := by decide +kernel

private def box27919_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram4_run0 0 0 1 7 (-132954633798995) true).map Grid.toRows)
private def box27919_12_gram4_right : Option (Grid 12) := box27919_12_gram4_rightRows.map Grid.ofRows
private theorem box27919_12_gram4_right_eq : splitChild? row27919Orientation.signs box27919_12_gram4_run0 0 0 1 7 (-132954633798995) true = box27919_12_gram4_right := by decide +kernel

private def box27919_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram4_left.bind (run row27919Orientation.signs 2 0x80628271))).map Grid.toRows)
private def box27919_12_gram5_run0 : Option (Grid 12) := box27919_12_gram5_run0Rows.map Grid.ofRows
private theorem box27919_12_gram5_run0_eq : (box27919_12_gram4_left.bind (run row27919Orientation.signs 2 0x80628271)) = box27919_12_gram5_run0 := by decide +kernel

private theorem box27919_12_gram5_run : box27919_12_gram4_left.bind (run row27919Orientation.signs 2 0x80628271) = box27919_12_gram5_run0 :=
  box27919_12_gram5_run0_eq

def box27919_12_gram5 : Tree 12 := .close 2 0x80628271
private theorem box27919_12_gram5_checked : box27919_12_gram5.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box27919_12_gram5_run (by decide +kernel)

private def box27919_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram4_right.bind (run row27919Orientation.signs 10 0x96b7638792b6b37597535341b47554714371b751))).map Grid.toRows)
private def box27919_12_gram6_run0 : Option (Grid 12) := box27919_12_gram6_run0Rows.map Grid.ofRows
private theorem box27919_12_gram6_run0_eq : (box27919_12_gram4_right.bind (run row27919Orientation.signs 10 0x96b7638792b6b37597535341b47554714371b751)) = box27919_12_gram6_run0 := by decide +kernel

private theorem box27919_12_gram6_run : box27919_12_gram4_right.bind (run row27919Orientation.signs 10 0x96b7638792b6b37597535341b47554714371b751) = box27919_12_gram6_run0 :=
  box27919_12_gram6_run0_eq

private def box27919_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram6_run0 0 0 3 7 (36753307045596) false).map Grid.toRows)
private def box27919_12_gram6_left : Option (Grid 12) := box27919_12_gram6_leftRows.map Grid.ofRows
private theorem box27919_12_gram6_left_eq : splitChild? row27919Orientation.signs box27919_12_gram6_run0 0 0 3 7 (36753307045596) false = box27919_12_gram6_left := by decide +kernel

private def box27919_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram6_run0 0 0 3 7 (36753307045596) true).map Grid.toRows)
private def box27919_12_gram6_right : Option (Grid 12) := box27919_12_gram6_rightRows.map Grid.ofRows
private theorem box27919_12_gram6_right_eq : splitChild? row27919Orientation.signs box27919_12_gram6_run0 0 0 3 7 (36753307045596) true = box27919_12_gram6_right := by decide +kernel

private def box27919_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram6_left.bind (run row27919Orientation.signs 24 0x64a99673945363b943b863877683967363b9638776839753965365b2b3525341403163b9b3876387528782b585734371))).map Grid.toRows)
private def box27919_12_gram7_run0 : Option (Grid 12) := box27919_12_gram7_run0Rows.map Grid.ofRows
private theorem box27919_12_gram7_run0_eq : (box27919_12_gram6_left.bind (run row27919Orientation.signs 24 0x64a99673945363b943b863877683967363b9638776839753965365b2b3525341403163b9b3876387528782b585734371)) = box27919_12_gram7_run0 := by decide +kernel

private theorem box27919_12_gram7_run : box27919_12_gram6_left.bind (run row27919Orientation.signs 24 0x64a99673945363b943b863877683967363b9638776839753965365b2b3525341403163b9b3876387528782b585734371) = box27919_12_gram7_run0 :=
  box27919_12_gram7_run0_eq

private def box27919_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram7_run0 0 0 1 7 (-124044436475836) false).map Grid.toRows)
private def box27919_12_gram7_left : Option (Grid 12) := box27919_12_gram7_leftRows.map Grid.ofRows
private theorem box27919_12_gram7_left_eq : splitChild? row27919Orientation.signs box27919_12_gram7_run0 0 0 1 7 (-124044436475836) false = box27919_12_gram7_left := by decide +kernel

private def box27919_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram7_run0 0 0 1 7 (-124044436475836) true).map Grid.toRows)
private def box27919_12_gram7_right : Option (Grid 12) := box27919_12_gram7_rightRows.map Grid.ofRows
private theorem box27919_12_gram7_right_eq : splitChild? row27919Orientation.signs box27919_12_gram7_run0 0 0 1 7 (-124044436475836) true = box27919_12_gram7_right := by decide +kernel

private def box27919_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram7_left.bind (run row27919Orientation.signs 9 0x94a6648596a49453645385b2547143718271))).map Grid.toRows)
private def box27919_12_gram8_run0 : Option (Grid 12) := box27919_12_gram8_run0Rows.map Grid.ofRows
private theorem box27919_12_gram8_run0_eq : (box27919_12_gram7_left.bind (run row27919Orientation.signs 9 0x94a6648596a49453645385b2547143718271)) = box27919_12_gram8_run0 := by decide +kernel

private theorem box27919_12_gram8_run : box27919_12_gram7_left.bind (run row27919Orientation.signs 9 0x94a6648596a49453645385b2547143718271) = box27919_12_gram8_run0 :=
  box27919_12_gram8_run0_eq

def box27919_12_gram8 : Tree 12 := .close 9 0x94a6648596a49453645385b2547143718271
private theorem box27919_12_gram8_checked : box27919_12_gram8.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box27919_12_gram8_run (by decide +kernel)

private def box27919_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram7_right.bind (run row27919Orientation.signs 23 0x96a49673975376539453645365b25341974063b964a943b8b28794a6b47596a490739453645354714371b7517031))).map Grid.toRows)
private def box27919_12_gram9_run0 : Option (Grid 12) := box27919_12_gram9_run0Rows.map Grid.ofRows
private theorem box27919_12_gram9_run0_eq : (box27919_12_gram7_right.bind (run row27919Orientation.signs 23 0x96a49673975376539453645365b25341974063b964a943b8b28794a6b47596a490739453645354714371b7517031)) = box27919_12_gram9_run0 := by decide +kernel

private theorem box27919_12_gram9_run : box27919_12_gram7_right.bind (run row27919Orientation.signs 23 0x96a49673975376539453645365b25341974063b964a943b8b28794a6b47596a490739453645354714371b7517031) = box27919_12_gram9_run0 :=
  box27919_12_gram9_run0_eq

def box27919_12_gram9 : Tree 12 := .close 23 0x96a49673975376539453645365b25341974063b964a943b8b28794a6b47596a490739453645354714371b7517031
private theorem box27919_12_gram9_checked : box27919_12_gram9.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box27919_12_gram9_run (by decide +kernel)

def box27919_12_gram7 : Tree 12 := .split 24 0x64a99673945363b943b863877683967363b9638776839753965365b2b3525341403163b9b3876387528782b585734371 1 7 (-124044436475836) box27919_12_gram8 box27919_12_gram9
private theorem box27919_12_gram7_checked : box27919_12_gram7.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box27919_12_gram7_run box27919_12_gram7_left_eq box27919_12_gram7_right_eq box27919_12_gram8_checked box27919_12_gram9_checked

private def box27919_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram6_right.bind (run row27919Orientation.signs 32 0x321063b9528782b59673635276322130321063b9528782b565b2b352635221303210528782b5965365b2768340312130321063b9528782b58175857321739753b35243713271))).map Grid.toRows)
private def box27919_12_gram10_run0 : Option (Grid 12) := box27919_12_gram10_run0Rows.map Grid.ofRows
private theorem box27919_12_gram10_run0_eq : (box27919_12_gram6_right.bind (run row27919Orientation.signs 32 0x321063b9528782b59673635276322130321063b9528782b565b2b352635221303210528782b5965365b2768340312130321063b9528782b58175857321739753b35243713271)) = box27919_12_gram10_run0 := by decide +kernel

private def box27919_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram10_run0.bind (run row27919Orientation.signs 3 0x321063b95287))).map Grid.toRows)
private def box27919_12_gram10_run32 : Option (Grid 12) := box27919_12_gram10_run32Rows.map Grid.ofRows
private theorem box27919_12_gram10_run32_eq : (box27919_12_gram10_run0.bind (run row27919Orientation.signs 3 0x321063b95287)) = box27919_12_gram10_run32 := by decide +kernel

private theorem box27919_12_gram10_run : box27919_12_gram6_right.bind (run row27919Orientation.signs 35 0x321063b9528782b59673635276322130321063b9528782b565b2b352635221303210528782b5965365b2768340312130321063b9528782b58175857321739753b35243713271) = box27919_12_gram10_run32 :=
  run_from_eq row27919Orientation.signs 32 3 0x321063b9528782b59673635276322130321063b9528782b565b2b352635221303210528782b5965365b2768340312130321063b9528782b58175857321739753b35243713271 box27919_12_gram10_run0_eq (box27919_12_gram10_run32_eq)

private def box27919_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram10_run32 0 0 1 7 (-124044436475836) false).map Grid.toRows)
private def box27919_12_gram10_left : Option (Grid 12) := box27919_12_gram10_leftRows.map Grid.ofRows
private theorem box27919_12_gram10_left_eq : splitChild? row27919Orientation.signs box27919_12_gram10_run32 0 0 1 7 (-124044436475836) false = box27919_12_gram10_left := by decide +kernel

private def box27919_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram10_run32 0 0 1 7 (-124044436475836) true).map Grid.toRows)
private def box27919_12_gram10_right : Option (Grid 12) := box27919_12_gram10_rightRows.map Grid.ofRows
private theorem box27919_12_gram10_right_eq : splitChild? row27919Orientation.signs box27919_12_gram10_run32 0 0 1 7 (-124044436475836) true = box27919_12_gram10_right := by decide +kernel

private def box27919_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram10_left.bind (run row27919Orientation.signs 32 0x926596a465739453925395b265b26452763242b1b481b451425153412130321063b964a9b387b287528721b56485b175817596739453925385b265b2b3527632b781b2815471437182713271b751))).map Grid.toRows)
private def box27919_12_gram11_run0 : Option (Grid 12) := box27919_12_gram11_run0Rows.map Grid.ofRows
private theorem box27919_12_gram11_run0_eq : (box27919_12_gram10_left.bind (run row27919Orientation.signs 32 0x926596a465739453925395b265b26452763242b1b481b451425153412130321063b964a9b387b287528721b56485b175817596739453925385b265b2b3527632b781b2815471437182713271b751)) = box27919_12_gram11_run0 := by decide +kernel

private def box27919_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram11_run0.bind (run row27919Orientation.signs 7 0x926596a465739453925395b265b2))).map Grid.toRows)
private def box27919_12_gram11_run32 : Option (Grid 12) := box27919_12_gram11_run32Rows.map Grid.ofRows
private theorem box27919_12_gram11_run32_eq : (box27919_12_gram11_run0.bind (run row27919Orientation.signs 7 0x926596a465739453925395b265b2)) = box27919_12_gram11_run32 := by decide +kernel

private theorem box27919_12_gram11_run : box27919_12_gram10_left.bind (run row27919Orientation.signs 39 0x926596a465739453925395b265b26452763242b1b481b451425153412130321063b964a9b387b287528721b56485b175817596739453925385b265b2b3527632b781b2815471437182713271b751) = box27919_12_gram11_run32 :=
  run_from_eq row27919Orientation.signs 32 7 0x926596a465739453925395b265b26452763242b1b481b451425153412130321063b964a9b387b287528721b56485b175817596739453925385b265b2b3527632b781b2815471437182713271b751 box27919_12_gram11_run0_eq (box27919_12_gram11_run32_eq)

def box27919_12_gram11 : Tree 12 := .close 39 0x926596a465739453925395b265b26452763242b1b481b451425153412130321063b964a9b387b287528721b56485b175817596739453925385b265b2b3527632b781b2815471437182713271b751
private theorem box27919_12_gram11_checked : box27919_12_gram11.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box27919_12_gram11_run (by decide +kernel)

private def box27919_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram10_right.bind (run row27919Orientation.signs 32 0x20b992a5b07550a4b084a574a074a7549073a763a56397539253a54395b265b2a0626352b05263b9528792a682b5a395a295b375a394a574967385736073975394539253a54365b260b2b35263527632a791a5415341403163b9b287528782b5b375a394a194b084967385739173807397539453b471547153714371b7517031))).map Grid.toRows)
private def box27919_12_gram12_run0 : Option (Grid 12) := box27919_12_gram12_run0Rows.map Grid.ofRows
private theorem box27919_12_gram12_run0_eq : (box27919_12_gram10_right.bind (run row27919Orientation.signs 32 0x20b992a5b07550a4b084a574a074a7549073a763a56397539253a54395b265b2a0626352b05263b9528792a682b5a395a295b375a394a574967385736073975394539253a54365b260b2b35263527632a791a5415341403163b9b287528782b5b375a394a194b084967385739173807397539453b471547153714371b7517031)) = box27919_12_gram12_run0 := by decide +kernel

private def box27919_12_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram12_run0.bind (run row27919Orientation.signs 32 0x20b992a5b07550a4b084a574a074a7549073a763a56397539253a54395b265b2a0626352b05263b9528792a682b5a395a295b375a394a5749673857360739753))).map Grid.toRows)
private def box27919_12_gram12_run32 : Option (Grid 12) := box27919_12_gram12_run32Rows.map Grid.ofRows
private theorem box27919_12_gram12_run32_eq : (box27919_12_gram12_run0.bind (run row27919Orientation.signs 32 0x20b992a5b07550a4b084a574a074a7549073a763a56397539253a54395b265b2a0626352b05263b9528792a682b5a395a295b375a394a5749673857360739753)) = box27919_12_gram12_run32 := by decide +kernel

private theorem box27919_12_gram12_run : box27919_12_gram10_right.bind (run row27919Orientation.signs 64 0x20b992a5b07550a4b084a574a074a7549073a763a56397539253a54395b265b2a0626352b05263b9528792a682b5a395a295b375a394a574967385736073975394539253a54365b260b2b35263527632a791a5415341403163b9b287528782b5b375a394a194b084967385739173807397539453b471547153714371b7517031) = box27919_12_gram12_run32 :=
  run_from_eq row27919Orientation.signs 32 32 0x20b992a5b07550a4b084a574a074a7549073a763a56397539253a54395b265b2a0626352b05263b9528792a682b5a395a295b375a394a574967385736073975394539253a54365b260b2b35263527632a791a5415341403163b9b287528782b5b375a394a194b084967385739173807397539453b471547153714371b7517031 box27919_12_gram12_run0_eq (box27919_12_gram12_run32_eq)

def box27919_12_gram12 : Tree 12 := .close 64 0x20b992a5b07550a4b084a574a074a7549073a763a56397539253a54395b265b2a0626352b05263b9528792a682b5a395a295b375a394a574967385736073975394539253a54365b260b2b35263527632a791a5415341403163b9b287528782b5b375a394a194b084967385739173807397539453b471547153714371b7517031
private theorem box27919_12_gram12_checked : box27919_12_gram12.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box27919_12_gram12_run (by decide +kernel)

def box27919_12_gram10 : Tree 12 := .split 35 0x321063b9528782b59673635276322130321063b9528782b565b2b352635221303210528782b5965365b2768340312130321063b9528782b58175857321739753b35243713271 1 7 (-124044436475836) box27919_12_gram11 box27919_12_gram12
private theorem box27919_12_gram10_checked : box27919_12_gram10.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box27919_12_gram10_run box27919_12_gram10_left_eq box27919_12_gram10_right_eq box27919_12_gram11_checked box27919_12_gram12_checked

def box27919_12_gram6 : Tree 12 := .split 10 0x96b7638792b6b37597535341b47554714371b751 3 7 (36753307045596) box27919_12_gram7 box27919_12_gram10
private theorem box27919_12_gram6_checked : box27919_12_gram6.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box27919_12_gram6_run box27919_12_gram6_left_eq box27919_12_gram6_right_eq box27919_12_gram7_checked box27919_12_gram10_checked

def box27919_12_gram4 : Tree 12 := .split 1 0x4350 1 7 (-132954633798995) box27919_12_gram5 box27919_12_gram6
private theorem box27919_12_gram4_checked : box27919_12_gram4.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box27919_12_gram4_run box27919_12_gram4_left_eq box27919_12_gram4_right_eq box27919_12_gram5_checked box27919_12_gram6_checked

private def box27919_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram3_right.bind (run row27919Orientation.signs 32 0x21303210528785736073975392539652b352763265328541532150212130321063b9528781729652547185417031857382739653925396b265b2635271325471b321532121303210528785738273925365b27132532121306320321052878573213032108273217360523271))).map Grid.toRows)
private def box27919_12_gram13_run0 : Option (Grid 12) := box27919_12_gram13_run0Rows.map Grid.ofRows
private theorem box27919_12_gram13_run0_eq : (box27919_12_gram3_right.bind (run row27919Orientation.signs 32 0x21303210528785736073975392539652b352763265328541532150212130321063b9528781729652547185417031857382739653925396b265b2635271325471b321532121303210528785738273925365b27132532121306320321052878573213032108273217360523271)) = box27919_12_gram13_run0 := by decide +kernel

private def box27919_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram13_run0.bind (run row27919Orientation.signs 22 0x21303210528785736073975392539652b352763265328541532150212130321063b952878172965254718541))).map Grid.toRows)
private def box27919_12_gram13_run32 : Option (Grid 12) := box27919_12_gram13_run32Rows.map Grid.ofRows
private theorem box27919_12_gram13_run32_eq : (box27919_12_gram13_run0.bind (run row27919Orientation.signs 22 0x21303210528785736073975392539652b352763265328541532150212130321063b952878172965254718541)) = box27919_12_gram13_run32 := by decide +kernel

private theorem box27919_12_gram13_run : box27919_12_gram3_right.bind (run row27919Orientation.signs 54 0x21303210528785736073975392539652b352763265328541532150212130321063b9528781729652547185417031857382739653925396b265b2635271325471b321532121303210528785738273925365b27132532121306320321052878573213032108273217360523271) = box27919_12_gram13_run32 :=
  run_from_eq row27919Orientation.signs 32 22 0x21303210528785736073975392539652b352763265328541532150212130321063b9528781729652547185417031857382739653925396b265b2635271325471b321532121303210528785738273925365b27132532121306320321052878573213032108273217360523271 box27919_12_gram13_run0_eq (box27919_12_gram13_run32_eq)

private def box27919_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram13_run32 0 0 1 7 (-129690281936383) false).map Grid.toRows)
private def box27919_12_gram13_left : Option (Grid 12) := box27919_12_gram13_leftRows.map Grid.ofRows
private theorem box27919_12_gram13_left_eq : splitChild? row27919Orientation.signs box27919_12_gram13_run32 0 0 1 7 (-129690281936383) false = box27919_12_gram13_left := by decide +kernel

private def box27919_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram13_run32 0 0 1 7 (-129690281936383) true).map Grid.toRows)
private def box27919_12_gram13_right : Option (Grid 12) := box27919_12_gram13_rightRows.map Grid.ofRows
private theorem box27919_12_gram13_right_eq : splitChild? row27919Orientation.signs box27919_12_gram13_run32 0 0 1 7 (-129690281936383) true = box27919_12_gram13_right := by decide +kernel

private def box27919_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram13_left.bind (run row27919Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27919_12_gram14_run0 : Option (Grid 12) := box27919_12_gram14_run0Rows.map Grid.ofRows
private theorem box27919_12_gram14_run0_eq : (box27919_12_gram13_left.bind (run row27919Orientation.signs 1 0x3271)) = box27919_12_gram14_run0 := by decide +kernel

private theorem box27919_12_gram14_run : box27919_12_gram13_left.bind (run row27919Orientation.signs 1 0x3271) = box27919_12_gram14_run0 :=
  box27919_12_gram14_run0_eq

def box27919_12_gram14 : Tree 12 := .close 1 0x3271
private theorem box27919_12_gram14_checked : box27919_12_gram14.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box27919_12_gram14_run (by decide +kernel)

private def box27919_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram13_right.bind (run row27919Orientation.signs 32 0x32b992b6b2a6ba9696a5a295a57465a3ba93a763a563a543a352a590a740a395a053a543a562a362a062a031a3b9a2b992a6a574a174a763ba42a3b9a2b9ba42a2b9a253965263527632a3b963b965b2ba42b4814251a5414031b3214350b287b4759073507354714371b7517031))).map Grid.toRows)
private def box27919_12_gram15_run0 : Option (Grid 12) := box27919_12_gram15_run0Rows.map Grid.ofRows
private theorem box27919_12_gram15_run0_eq : (box27919_12_gram13_right.bind (run row27919Orientation.signs 32 0x32b992b6b2a6ba9696a5a295a57465a3ba93a763a563a543a352a590a740a395a053a543a562a362a062a031a3b9a2b992a6a574a174a763ba42a3b9a2b9ba42a2b9a253965263527632a3b963b965b2ba42b4814251a5414031b3214350b287b4759073507354714371b7517031)) = box27919_12_gram15_run0 := by decide +kernel

private def box27919_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram15_run0.bind (run row27919Orientation.signs 23 0x32b992b6b2a6ba9696a5a295a57465a3ba93a763a563a543a352a590a740a395a053a543a562a362a062a031a3b9))).map Grid.toRows)
private def box27919_12_gram15_run32 : Option (Grid 12) := box27919_12_gram15_run32Rows.map Grid.ofRows
private theorem box27919_12_gram15_run32_eq : (box27919_12_gram15_run0.bind (run row27919Orientation.signs 23 0x32b992b6b2a6ba9696a5a295a57465a3ba93a763a563a543a352a590a740a395a053a543a562a362a062a031a3b9)) = box27919_12_gram15_run32 := by decide +kernel

private theorem box27919_12_gram15_run : box27919_12_gram13_right.bind (run row27919Orientation.signs 55 0x32b992b6b2a6ba9696a5a295a57465a3ba93a763a563a543a352a590a740a395a053a543a562a362a062a031a3b9a2b992a6a574a174a763ba42a3b9a2b9ba42a2b9a253965263527632a3b963b965b2ba42b4814251a5414031b3214350b287b4759073507354714371b7517031) = box27919_12_gram15_run32 :=
  run_from_eq row27919Orientation.signs 32 23 0x32b992b6b2a6ba9696a5a295a57465a3ba93a763a563a543a352a590a740a395a053a543a562a362a062a031a3b9a2b992a6a574a174a763ba42a3b9a2b9ba42a2b9a253965263527632a3b963b965b2ba42b4814251a5414031b3214350b287b4759073507354714371b7517031 box27919_12_gram15_run0_eq (box27919_12_gram15_run32_eq)

def box27919_12_gram15 : Tree 12 := .close 55 0x32b992b6b2a6ba9696a5a295a57465a3ba93a763a563a543a352a590a740a395a053a543a562a362a062a031a3b9a2b992a6a574a174a763ba42a3b9a2b9ba42a2b9a253965263527632a3b963b965b2ba42b4814251a5414031b3214350b287b4759073507354714371b7517031
private theorem box27919_12_gram15_checked : box27919_12_gram15.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box27919_12_gram15_run (by decide +kernel)

def box27919_12_gram13 : Tree 12 := .split 54 0x21303210528785736073975392539652b352763265328541532150212130321063b9528781729652547185417031857382739653925396b265b2635271325471b321532121303210528785738273925365b27132532121306320321052878573213032108273217360523271 1 7 (-129690281936383) box27919_12_gram14 box27919_12_gram15
private theorem box27919_12_gram13_checked : box27919_12_gram13.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box27919_12_gram13_run box27919_12_gram13_left_eq box27919_12_gram13_right_eq box27919_12_gram14_checked box27919_12_gram15_checked

def box27919_12_gram3 : Tree 12 := .split 0 0x0 3 7 (46918452606734) box27919_12_gram4 box27919_12_gram13
private theorem box27919_12_gram3_checked : box27919_12_gram3.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box27919_12_gram3_run box27919_12_gram3_left_eq box27919_12_gram3_right_eq box27919_12_gram4_checked box27919_12_gram13_checked

private def box27919_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram2_right.bind (run row27919Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27919_12_gram16_run0 : Option (Grid 12) := box27919_12_gram16_run0Rows.map Grid.ofRows
private theorem box27919_12_gram16_run0_eq : (box27919_12_gram2_right.bind (run row27919Orientation.signs 3 0x321021733271)) = box27919_12_gram16_run0 := by decide +kernel

private theorem box27919_12_gram16_run : box27919_12_gram2_right.bind (run row27919Orientation.signs 3 0x321021733271) = box27919_12_gram16_run0 :=
  box27919_12_gram16_run0_eq

def box27919_12_gram16 : Tree 12 := .close 3 0x321021733271
private theorem box27919_12_gram16_checked : box27919_12_gram16.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram2_right = true :=
  Tree.checkToFrom_close_eq box27919_12_gram16_run (by decide +kernel)

def box27919_12_gram2 : Tree 12 := .split 14 0xb17554715021321097b8b28771b521b5b175985385b2b78182713271 3 7 (67248743729010) box27919_12_gram3 box27919_12_gram16
theorem box27919_12_gram2_checked : box27919_12_gram2.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27919_12_gram2_run box27919_12_gram2_left_eq box27919_12_gram2_right_eq box27919_12_gram3_checked box27919_12_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
