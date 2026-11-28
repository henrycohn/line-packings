module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box06.Bounds

/-! # Gram checks for row 23068 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram3_left.bind (run row23068Orientation.signs 4 0x54b1b941b460b051))).map Grid.toRows)
private def box23068_6_gram4_run0 : Option (Grid 12) := box23068_6_gram4_run0Rows.map Grid.ofRows
private theorem box23068_6_gram4_run0_eq : (box23068_6_gram3_left.bind (run row23068Orientation.signs 4 0x54b1b941b460b051)) = box23068_6_gram4_run0 := by decide +kernel

private theorem box23068_6_gram4_run : box23068_6_gram3_left.bind (run row23068Orientation.signs 4 0x54b1b941b460b051) = box23068_6_gram4_run0 :=
  box23068_6_gram4_run0_eq

private def box23068_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram4_run0 0 0 0 5 (184853645898218) false).map Grid.toRows)
private def box23068_6_gram4_left : Option (Grid 12) := box23068_6_gram4_leftRows.map Grid.ofRows
private theorem box23068_6_gram4_left_eq : splitChild? row23068Orientation.signs box23068_6_gram4_run0 0 0 0 5 (184853645898218) false = box23068_6_gram4_left := by decide +kernel

private def box23068_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram4_run0 0 0 0 5 (184853645898218) true).map Grid.toRows)
private def box23068_6_gram4_right : Option (Grid 12) := box23068_6_gram4_rightRows.map Grid.ofRows
private theorem box23068_6_gram4_right_eq : splitChild? row23068Orientation.signs box23068_6_gram4_run0 0 0 0 5 (184853645898218) true = box23068_6_gram4_right := by decide +kernel

private def box23068_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram4_left.bind (run row23068Orientation.signs 15 0x709421303210719491b04390b9607460213032104251b051405121505310))).map Grid.toRows)
private def box23068_6_gram5_run0 : Option (Grid 12) := box23068_6_gram5_run0Rows.map Grid.ofRows
private theorem box23068_6_gram5_run0_eq : (box23068_6_gram4_left.bind (run row23068Orientation.signs 15 0x709421303210719491b04390b9607460213032104251b051405121505310)) = box23068_6_gram5_run0 := by decide +kernel

private theorem box23068_6_gram5_run : box23068_6_gram4_left.bind (run row23068Orientation.signs 15 0x709421303210719491b04390b9607460213032104251b051405121505310) = box23068_6_gram5_run0 :=
  box23068_6_gram5_run0_eq

private def box23068_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram5_run0 0 0 1 11 (35328531680769) false).map Grid.toRows)
private def box23068_6_gram5_left : Option (Grid 12) := box23068_6_gram5_leftRows.map Grid.ofRows
private theorem box23068_6_gram5_left_eq : splitChild? row23068Orientation.signs box23068_6_gram5_run0 0 0 1 11 (35328531680769) false = box23068_6_gram5_left := by decide +kernel

private def box23068_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram5_run0 0 0 1 11 (35328531680769) true).map Grid.toRows)
private def box23068_6_gram5_right : Option (Grid 12) := box23068_6_gram5_rightRows.map Grid.ofRows
private theorem box23068_6_gram5_right_eq : splitChild? row23068Orientation.signs box23068_6_gram5_run0 0 0 1 11 (35328531680769) true = box23068_6_gram5_right := by decide +kernel

private def box23068_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram5_left.bind (run row23068Orientation.signs 32 0x21a8a1b781a7b79687968296a186a264a16487a3a273a6b186b176b1ba81b981ba71a671a3b891b86198a697b796a194a9839183769298b186b182b1b981ba71b37161b0b960a3b892b6b796b296719498b3b05260427432b981ba71b371429792b6b796b296a18498b376b1b981b371b7618461b751923191b061b0843098b6b0757194743286b176b180b1b76161b0b075719461934273b7627432b751764063404351432142534321435042b554b191b0b960b460b352753271327032b251b051423121303210))).map Grid.toRows)
private def box23068_6_gram6_run0 : Option (Grid 12) := box23068_6_gram6_run0Rows.map Grid.ofRows
private theorem box23068_6_gram6_run0_eq : (box23068_6_gram5_left.bind (run row23068Orientation.signs 32 0x21a8a1b781a7b79687968296a186a264a16487a3a273a6b186b176b1ba81b981ba71a671a3b891b86198a697b796a194a9839183769298b186b182b1b981ba71b37161b0b960a3b892b6b796b296719498b3b05260427432b981ba71b371429792b6b796b296a18498b376b1b981b371b7618461b751923191b061b0843098b6b0757194743286b176b180b1b76161b0b075719461934273b7627432b751764063404351432142534321435042b554b191b0b960b460b352753271327032b251b051423121303210)) = box23068_6_gram6_run0 := by decide +kernel

private def box23068_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram6_run0.bind (run row23068Orientation.signs 32 0x21a8a1b781a7b79687968296a186a264a16487a3a273a6b186b176b1ba81b981ba71a671a3b891b86198a697b796a194a9839183769298b186b182b1b981ba71b37161b0b960a3b892b6b796b296719498b3b05260427432b981ba71b371429792b6b796b296a18498b376b1b981b371b7618461b751923191b061b0843098b6b0757194743286b1))).map Grid.toRows)
private def box23068_6_gram6_run32 : Option (Grid 12) := box23068_6_gram6_run32Rows.map Grid.ofRows
private theorem box23068_6_gram6_run32_eq : (box23068_6_gram6_run0.bind (run row23068Orientation.signs 32 0x21a8a1b781a7b79687968296a186a264a16487a3a273a6b186b176b1ba81b981ba71a671a3b891b86198a697b796a194a9839183769298b186b182b1b981ba71b37161b0b960a3b892b6b796b296719498b3b05260427432b981ba71b371429792b6b796b296a18498b376b1b981b371b7618461b751923191b061b0843098b6b0757194743286b1)) = box23068_6_gram6_run32 := by decide +kernel

private def box23068_6_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram6_run32.bind (run row23068Orientation.signs 32 0x21a8a1b781a7b79687968296a186a264a16487a3a273a6b186b176b1ba81b981ba71a671a3b891b86198a697b796a194a9839183769298b186b182b1b981ba71b37161b0b960a3b8))).map Grid.toRows)
private def box23068_6_gram6_run64 : Option (Grid 12) := box23068_6_gram6_run64Rows.map Grid.ofRows
private theorem box23068_6_gram6_run64_eq : (box23068_6_gram6_run32.bind (run row23068Orientation.signs 32 0x21a8a1b781a7b79687968296a186a264a16487a3a273a6b186b176b1ba81b981ba71a671a3b891b86198a697b796a194a9839183769298b186b182b1b981ba71b37161b0b960a3b8)) = box23068_6_gram6_run64 := by decide +kernel

private def box23068_6_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram6_run64.bind (run row23068Orientation.signs 4 0x21a8a1b781a7b796))).map Grid.toRows)
private def box23068_6_gram6_run96 : Option (Grid 12) := box23068_6_gram6_run96Rows.map Grid.ofRows
private theorem box23068_6_gram6_run96_eq : (box23068_6_gram6_run64.bind (run row23068Orientation.signs 4 0x21a8a1b781a7b796)) = box23068_6_gram6_run96 := by decide +kernel

private theorem box23068_6_gram6_run : box23068_6_gram5_left.bind (run row23068Orientation.signs 100 0x21a8a1b781a7b79687968296a186a264a16487a3a273a6b186b176b1ba81b981ba71a671a3b891b86198a697b796a194a9839183769298b186b182b1b981ba71b37161b0b960a3b892b6b796b296719498b3b05260427432b981ba71b371429792b6b796b296a18498b376b1b981b371b7618461b751923191b061b0843098b6b0757194743286b176b180b1b76161b0b075719461934273b7627432b751764063404351432142534321435042b554b191b0b960b460b352753271327032b251b051423121303210) = box23068_6_gram6_run96 :=
  run_from_eq row23068Orientation.signs 32 68 0x21a8a1b781a7b79687968296a186a264a16487a3a273a6b186b176b1ba81b981ba71a671a3b891b86198a697b796a194a9839183769298b186b182b1b981ba71b37161b0b960a3b892b6b796b296719498b3b05260427432b981ba71b371429792b6b796b296a18498b376b1b981b371b7618461b751923191b061b0843098b6b0757194743286b176b180b1b76161b0b075719461934273b7627432b751764063404351432142534321435042b554b191b0b960b460b352753271327032b251b051423121303210 box23068_6_gram6_run0_eq (run_from_eq row23068Orientation.signs 32 36 0x21a8a1b781a7b79687968296a186a264a16487a3a273a6b186b176b1ba81b981ba71a671a3b891b86198a697b796a194a9839183769298b186b182b1b981ba71b37161b0b960a3b892b6b796b296719498b3b05260427432b981ba71b371429792b6b796b296a18498b376b1b981b371b7618461b751923191b061b0843098b6b0757194743286b1 box23068_6_gram6_run32_eq (run_from_eq row23068Orientation.signs 32 4 0x21a8a1b781a7b79687968296a186a264a16487a3a273a6b186b176b1ba81b981ba71a671a3b891b86198a697b796a194a9839183769298b186b182b1b981ba71b37161b0b960a3b8 box23068_6_gram6_run64_eq (box23068_6_gram6_run96_eq)))

def box23068_6_gram6 : Tree 12 := .close 100 0x21a8a1b781a7b79687968296a186a264a16487a3a273a6b186b176b1ba81b981ba71a671a3b891b86198a697b796a194a9839183769298b186b182b1b981ba71b37161b0b960a3b892b6b796b296719498b3b05260427432b981ba71b371429792b6b796b296a18498b376b1b981b371b7618461b751923191b061b0843098b6b0757194743286b176b180b1b76161b0b075719461934273b7627432b751764063404351432142534321435042b554b191b0b960b460b352753271327032b251b051423121303210
private theorem box23068_6_gram6_checked : box23068_6_gram6.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box23068_6_gram6_run (by decide +kernel)

private def box23068_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram5_right.bind (run row23068Orientation.signs 15 0xa18484b154b191b0b960b460746076408430b310703285b1b05121303210))).map Grid.toRows)
private def box23068_6_gram7_run0 : Option (Grid 12) := box23068_6_gram7_run0Rows.map Grid.ofRows
private theorem box23068_6_gram7_run0_eq : (box23068_6_gram5_right.bind (run row23068Orientation.signs 15 0xa18484b154b191b0b960b460746076408430b310703285b1b05121303210)) = box23068_6_gram7_run0 := by decide +kernel

private theorem box23068_6_gram7_run : box23068_6_gram5_right.bind (run row23068Orientation.signs 15 0xa18484b154b191b0b960b460746076408430b310703285b1b05121303210) = box23068_6_gram7_run0 :=
  box23068_6_gram7_run0_eq

private def box23068_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram7_run0 0 0 0 5 (174093501603806) false).map Grid.toRows)
private def box23068_6_gram7_left : Option (Grid 12) := box23068_6_gram7_leftRows.map Grid.ofRows
private theorem box23068_6_gram7_left_eq : splitChild? row23068Orientation.signs box23068_6_gram7_run0 0 0 0 5 (174093501603806) false = box23068_6_gram7_left := by decide +kernel

private def box23068_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram7_run0 0 0 0 5 (174093501603806) true).map Grid.toRows)
private def box23068_6_gram7_right : Option (Grid 12) := box23068_6_gram7_rightRows.map Grid.ofRows
private theorem box23068_6_gram7_right_eq : splitChild? row23068Orientation.signs box23068_6_gram7_run0 0 0 0 5 (174093501603806) true = box23068_6_gram7_right := by decide +kernel

private def box23068_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram7_left.bind (run row23068Orientation.signs 32 0x21a4a194a97442a3a273a243a3427432a1324231432121303210a9b8a3b8429792b6a273743298b1b981ba71b351b25192314231432191b0b96021303210a3b842977194a1849853b762b35260527132ba71b751b2519541923165b091b04390b960b7607460435076408430213032107094b76260527132703280b1b251b051405165703250215095305310))).map Grid.toRows)
private def box23068_6_gram8_run0 : Option (Grid 12) := box23068_6_gram8_run0Rows.map Grid.ofRows
private theorem box23068_6_gram8_run0_eq : (box23068_6_gram7_left.bind (run row23068Orientation.signs 32 0x21a4a194a97442a3a273a243a3427432a1324231432121303210a9b8a3b8429792b6a273743298b1b981ba71b351b25192314231432191b0b96021303210a3b842977194a1849853b762b35260527132ba71b751b2519541923165b091b04390b960b7607460435076408430213032107094b76260527132703280b1b251b051405165703250215095305310)) = box23068_6_gram8_run0 := by decide +kernel

private def box23068_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram8_run0.bind (run row23068Orientation.signs 32 0x21a4a194a97442a3a273a243a3427432a1324231432121303210a9b8a3b8429792b6a273743298b1b981ba71b351b25192314231432191b0b96021303210a3b842977194a1849853b762b352))).map Grid.toRows)
private def box23068_6_gram8_run32 : Option (Grid 12) := box23068_6_gram8_run32Rows.map Grid.ofRows
private theorem box23068_6_gram8_run32_eq : (box23068_6_gram8_run0.bind (run row23068Orientation.signs 32 0x21a4a194a97442a3a273a243a3427432a1324231432121303210a9b8a3b8429792b6a273743298b1b981ba71b351b25192314231432191b0b96021303210a3b842977194a1849853b762b352)) = box23068_6_gram8_run32 := by decide +kernel

private def box23068_6_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram8_run32.bind (run row23068Orientation.signs 6 0x21a4a194a97442a3a273a243))).map Grid.toRows)
private def box23068_6_gram8_run64 : Option (Grid 12) := box23068_6_gram8_run64Rows.map Grid.ofRows
private theorem box23068_6_gram8_run64_eq : (box23068_6_gram8_run32.bind (run row23068Orientation.signs 6 0x21a4a194a97442a3a273a243)) = box23068_6_gram8_run64 := by decide +kernel

private theorem box23068_6_gram8_run : box23068_6_gram7_left.bind (run row23068Orientation.signs 70 0x21a4a194a97442a3a273a243a3427432a1324231432121303210a9b8a3b8429792b6a273743298b1b981ba71b351b25192314231432191b0b96021303210a3b842977194a1849853b762b35260527132ba71b751b2519541923165b091b04390b960b7607460435076408430213032107094b76260527132703280b1b251b051405165703250215095305310) = box23068_6_gram8_run64 :=
  run_from_eq row23068Orientation.signs 32 38 0x21a4a194a97442a3a273a243a3427432a1324231432121303210a9b8a3b8429792b6a273743298b1b981ba71b351b25192314231432191b0b96021303210a3b842977194a1849853b762b35260527132ba71b751b2519541923165b091b04390b960b7607460435076408430213032107094b76260527132703280b1b251b051405165703250215095305310 box23068_6_gram8_run0_eq (run_from_eq row23068Orientation.signs 32 6 0x21a4a194a97442a3a273a243a3427432a1324231432121303210a9b8a3b8429792b6a273743298b1b981ba71b351b25192314231432191b0b96021303210a3b842977194a1849853b762b352 box23068_6_gram8_run32_eq (box23068_6_gram8_run64_eq))

def box23068_6_gram8 : Tree 12 := .close 70 0x21a4a194a97442a3a273a243a3427432a1324231432121303210a9b8a3b8429792b6a273743298b1b981ba71b351b25192314231432191b0b96021303210a3b842977194a1849853b762b35260527132ba71b751b2519541923165b091b04390b960b7607460435076408430213032107094b76260527132703280b1b251b051405165703250215095305310
private theorem box23068_6_gram8_checked : box23068_6_gram8.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box23068_6_gram8_run (by decide +kernel)

private def box23068_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram7_right.bind (run row23068Orientation.signs 32 0x42a3a2734321a3b87395427375327432ba71b751435195414321429792b6b7957395719492537532713254b14391b981954191b0b960b760b460321098b3b762b3527032b351b251b051953142313250215095305310))).map Grid.toRows)
private def box23068_6_gram9_run0 : Option (Grid 12) := box23068_6_gram9_run0Rows.map Grid.ofRows
private theorem box23068_6_gram9_run0_eq : (box23068_6_gram7_right.bind (run row23068Orientation.signs 32 0x42a3a2734321a3b87395427375327432ba71b751435195414321429792b6b7957395719492537532713254b14391b981954191b0b960b760b460321098b3b762b3527032b351b251b051953142313250215095305310)) = box23068_6_gram9_run0 := by decide +kernel

private def box23068_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram9_run0.bind (run row23068Orientation.signs 11 0x42a3a2734321a3b87395427375327432ba71b7514351))).map Grid.toRows)
private def box23068_6_gram9_run32 : Option (Grid 12) := box23068_6_gram9_run32Rows.map Grid.ofRows
private theorem box23068_6_gram9_run32_eq : (box23068_6_gram9_run0.bind (run row23068Orientation.signs 11 0x42a3a2734321a3b87395427375327432ba71b7514351)) = box23068_6_gram9_run32 := by decide +kernel

private theorem box23068_6_gram9_run : box23068_6_gram7_right.bind (run row23068Orientation.signs 43 0x42a3a2734321a3b87395427375327432ba71b751435195414321429792b6b7957395719492537532713254b14391b981954191b0b960b760b460321098b3b762b3527032b351b251b051953142313250215095305310) = box23068_6_gram9_run32 :=
  run_from_eq row23068Orientation.signs 32 11 0x42a3a2734321a3b87395427375327432ba71b751435195414321429792b6b7957395719492537532713254b14391b981954191b0b960b760b460321098b3b762b3527032b351b251b051953142313250215095305310 box23068_6_gram9_run0_eq (box23068_6_gram9_run32_eq)

def box23068_6_gram9 : Tree 12 := .close 43 0x42a3a2734321a3b87395427375327432ba71b751435195414321429792b6b7957395719492537532713254b14391b981954191b0b960b760b460321098b3b762b3527032b351b251b051953142313250215095305310
private theorem box23068_6_gram9_checked : box23068_6_gram9.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box23068_6_gram9_run (by decide +kernel)

def box23068_6_gram7 : Tree 12 := .split 15 0xa18484b154b191b0b960b460746076408430b310703285b1b05121303210 0 5 (174093501603806) box23068_6_gram8 box23068_6_gram9
private theorem box23068_6_gram7_checked : box23068_6_gram7.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box23068_6_gram7_run box23068_6_gram7_left_eq box23068_6_gram7_right_eq box23068_6_gram8_checked box23068_6_gram9_checked

def box23068_6_gram5 : Tree 12 := .split 15 0x709421303210719491b04390b9607460213032104251b051405121505310 1 11 (35328531680769) box23068_6_gram6 box23068_6_gram7
private theorem box23068_6_gram5_checked : box23068_6_gram5.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box23068_6_gram5_run box23068_6_gram5_left_eq box23068_6_gram5_right_eq box23068_6_gram6_checked box23068_6_gram7_checked

private def box23068_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram4_right.bind (run row23068Orientation.signs 3 0x215095305310))).map Grid.toRows)
private def box23068_6_gram10_run0 : Option (Grid 12) := box23068_6_gram10_run0Rows.map Grid.ofRows
private theorem box23068_6_gram10_run0_eq : (box23068_6_gram4_right.bind (run row23068Orientation.signs 3 0x215095305310)) = box23068_6_gram10_run0 := by decide +kernel

private theorem box23068_6_gram10_run : box23068_6_gram4_right.bind (run row23068Orientation.signs 3 0x215095305310) = box23068_6_gram10_run0 :=
  box23068_6_gram10_run0_eq

private def box23068_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram10_run0 0 0 1 11 (35328531680769) false).map Grid.toRows)
private def box23068_6_gram10_left : Option (Grid 12) := box23068_6_gram10_leftRows.map Grid.ofRows
private theorem box23068_6_gram10_left_eq : splitChild? row23068Orientation.signs box23068_6_gram10_run0 0 0 1 11 (35328531680769) false = box23068_6_gram10_left := by decide +kernel

private def box23068_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram10_run0 0 0 1 11 (35328531680769) true).map Grid.toRows)
private def box23068_6_gram10_right : Option (Grid 12) := box23068_6_gram10_rightRows.map Grid.ofRows
private theorem box23068_6_gram10_right_eq : splitChild? row23068Orientation.signs box23068_6_gram10_run0 0 0 1 11 (35328531680769) true = box23068_6_gram10_right := by decide +kernel

private def box23068_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram10_left.bind (run row23068Orientation.signs 31 0xb541b4315431b3904390b960b460b410b310b0934093904390b1435140514321b9604350b31042b5b09595b154b190b1953191b0b960b460b052b251b051))).map Grid.toRows)
private def box23068_6_gram11_run0 : Option (Grid 12) := box23068_6_gram11_run0Rows.map Grid.ofRows
private theorem box23068_6_gram11_run0_eq : (box23068_6_gram10_left.bind (run row23068Orientation.signs 31 0xb541b4315431b3904390b960b460b410b310b0934093904390b1435140514321b9604350b31042b5b09595b154b190b1953191b0b960b460b052b251b051)) = box23068_6_gram11_run0 := by decide +kernel

private theorem box23068_6_gram11_run : box23068_6_gram10_left.bind (run row23068Orientation.signs 31 0xb541b4315431b3904390b960b460b410b310b0934093904390b1435140514321b9604350b31042b5b09595b154b190b1953191b0b960b460b052b251b051) = box23068_6_gram11_run0 :=
  box23068_6_gram11_run0_eq

def box23068_6_gram11 : Tree 12 := .close 31 0xb541b4315431b3904390b960b460b410b310b0934093904390b1435140514321b9604350b31042b5b09595b154b190b1953191b0b960b460b052b251b051
private theorem box23068_6_gram11_checked : box23068_6_gram11.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box23068_6_gram11_run (by decide +kernel)

private def box23068_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram10_right.bind (run row23068Orientation.signs 32 0xb796a18486b154b184614390b4606193635286b1634084306593619343514051954154314390634054b14351405154314390b46040515431435154b14391953191b061b0b960b460b31061b585b180b1b051))).map Grid.toRows)
private def box23068_6_gram12_run0 : Option (Grid 12) := box23068_6_gram12_run0Rows.map Grid.ofRows
private theorem box23068_6_gram12_run0_eq : (box23068_6_gram10_right.bind (run row23068Orientation.signs 32 0xb796a18486b154b184614390b4606193635286b1634084306593619343514051954154314390634054b14351405154314390b46040515431435154b14391953191b061b0b960b460b31061b585b180b1b051)) = box23068_6_gram12_run0 := by decide +kernel

private def box23068_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram12_run0.bind (run row23068Orientation.signs 9 0xb796a18486b154b184614390b46061936352))).map Grid.toRows)
private def box23068_6_gram12_run32 : Option (Grid 12) := box23068_6_gram12_run32Rows.map Grid.ofRows
private theorem box23068_6_gram12_run32_eq : (box23068_6_gram12_run0.bind (run row23068Orientation.signs 9 0xb796a18486b154b184614390b46061936352)) = box23068_6_gram12_run32 := by decide +kernel

private theorem box23068_6_gram12_run : box23068_6_gram10_right.bind (run row23068Orientation.signs 41 0xb796a18486b154b184614390b4606193635286b1634084306593619343514051954154314390634054b14351405154314390b46040515431435154b14391953191b061b0b960b460b31061b585b180b1b051) = box23068_6_gram12_run32 :=
  run_from_eq row23068Orientation.signs 32 9 0xb796a18486b154b184614390b4606193635286b1634084306593619343514051954154314390634054b14351405154314390b46040515431435154b14391953191b061b0b960b460b31061b585b180b1b051 box23068_6_gram12_run0_eq (box23068_6_gram12_run32_eq)

private def box23068_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram12_run32 0 0 0 5 (195613790192630) false).map Grid.toRows)
private def box23068_6_gram12_left : Option (Grid 12) := box23068_6_gram12_leftRows.map Grid.ofRows
private theorem box23068_6_gram12_left_eq : splitChild? row23068Orientation.signs box23068_6_gram12_run32 0 0 0 5 (195613790192630) false = box23068_6_gram12_left := by decide +kernel

private def box23068_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram12_run32 0 0 0 5 (195613790192630) true).map Grid.toRows)
private def box23068_6_gram12_right : Option (Grid 12) := box23068_6_gram12_rightRows.map Grid.ofRows
private theorem box23068_6_gram12_right_eq : splitChild? row23068Orientation.signs box23068_6_gram12_run32 0 0 0 5 (195613790192630) true = box23068_6_gram12_right := by decide +kernel

private def box23068_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram12_left.bind (run row23068Orientation.signs 32 0xa583a573a543a3427532a58154714371a2714231732185b9a3b874a884a7879587a47194a174a273427374537532713298b184b154b1b981ba71b751b4514351954154314231732191b04390b760b460764084303210a3b871947094a18498b374537532713270328461b3514351b0514051ba4195315431325021505310))).map Grid.toRows)
private def box23068_6_gram13_run0 : Option (Grid 12) := box23068_6_gram13_run0Rows.map Grid.ofRows
private theorem box23068_6_gram13_run0_eq : (box23068_6_gram12_left.bind (run row23068Orientation.signs 32 0xa583a573a543a3427532a58154714371a2714231732185b9a3b874a884a7879587a47194a174a273427374537532713298b184b154b1b981ba71b751b4514351954154314231732191b04390b760b460764084303210a3b871947094a18498b374537532713270328461b3514351b0514051ba4195315431325021505310)) = box23068_6_gram13_run0 := by decide +kernel

private def box23068_6_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram13_run0.bind (run row23068Orientation.signs 31 0xa583a573a543a3427532a58154714371a2714231732185b9a3b874a884a7879587a47194a174a273427374537532713298b184b154b1b981ba71b751b451))).map Grid.toRows)
private def box23068_6_gram13_run32 : Option (Grid 12) := box23068_6_gram13_run32Rows.map Grid.ofRows
private theorem box23068_6_gram13_run32_eq : (box23068_6_gram13_run0.bind (run row23068Orientation.signs 31 0xa583a573a543a3427532a58154714371a2714231732185b9a3b874a884a7879587a47194a174a273427374537532713298b184b154b1b981ba71b751b451)) = box23068_6_gram13_run32 := by decide +kernel

private theorem box23068_6_gram13_run : box23068_6_gram12_left.bind (run row23068Orientation.signs 63 0xa583a573a543a3427532a58154714371a2714231732185b9a3b874a884a7879587a47194a174a273427374537532713298b184b154b1b981ba71b751b4514351954154314231732191b04390b760b460764084303210a3b871947094a18498b374537532713270328461b3514351b0514051ba4195315431325021505310) = box23068_6_gram13_run32 :=
  run_from_eq row23068Orientation.signs 32 31 0xa583a573a543a3427532a58154714371a2714231732185b9a3b874a884a7879587a47194a174a273427374537532713298b184b154b1b981ba71b751b4514351954154314231732191b04390b760b460764084303210a3b871947094a18498b374537532713270328461b3514351b0514051ba4195315431325021505310 box23068_6_gram13_run0_eq (box23068_6_gram13_run32_eq)

def box23068_6_gram13 : Tree 12 := .close 63 0xa583a573a543a3427532a58154714371a2714231732185b9a3b874a884a7879587a47194a174a273427374537532713298b184b154b1b981ba71b751b4514351954154314231732191b04390b760b460764084303210a3b871947094a18498b374537532713270328461b3514351b0514051ba4195315431325021505310
private theorem box23068_6_gram13_checked : box23068_6_gram13.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box23068_6_gram13_run (by decide +kernel)

private def box23068_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram12_right.bind (run row23068Orientation.signs 28 0x21a4a17442a3a273a17374537153a243735275323271753142317321a3b871944273745375327132b3514351ba4154314231325021505310))).map Grid.toRows)
private def box23068_6_gram14_run0 : Option (Grid 12) := box23068_6_gram14_run0Rows.map Grid.ofRows
private theorem box23068_6_gram14_run0_eq : (box23068_6_gram12_right.bind (run row23068Orientation.signs 28 0x21a4a17442a3a273a17374537153a243735275323271753142317321a3b871944273745375327132b3514351ba4154314231325021505310)) = box23068_6_gram14_run0 := by decide +kernel

private theorem box23068_6_gram14_run : box23068_6_gram12_right.bind (run row23068Orientation.signs 28 0x21a4a17442a3a273a17374537153a243735275323271753142317321a3b871944273745375327132b3514351ba4154314231325021505310) = box23068_6_gram14_run0 :=
  box23068_6_gram14_run0_eq

def box23068_6_gram14 : Tree 12 := .close 28 0x21a4a17442a3a273a17374537153a243735275323271753142317321a3b871944273745375327132b3514351ba4154314231325021505310
private theorem box23068_6_gram14_checked : box23068_6_gram14.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box23068_6_gram14_run (by decide +kernel)

def box23068_6_gram12 : Tree 12 := .split 41 0xb796a18486b154b184614390b4606193635286b1634084306593619343514051954154314390634054b14351405154314390b46040515431435154b14391953191b061b0b960b460b31061b585b180b1b051 0 5 (195613790192630) box23068_6_gram13 box23068_6_gram14
private theorem box23068_6_gram12_checked : box23068_6_gram12.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box23068_6_gram12_run box23068_6_gram12_left_eq box23068_6_gram12_right_eq box23068_6_gram13_checked box23068_6_gram14_checked

def box23068_6_gram10 : Tree 12 := .split 3 0x215095305310 1 11 (35328531680769) box23068_6_gram11 box23068_6_gram12
private theorem box23068_6_gram10_checked : box23068_6_gram10.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box23068_6_gram10_run box23068_6_gram10_left_eq box23068_6_gram10_right_eq box23068_6_gram11_checked box23068_6_gram12_checked

def box23068_6_gram4 : Tree 12 := .split 4 0x54b1b941b460b051 0 5 (184853645898218) box23068_6_gram5 box23068_6_gram10
theorem box23068_6_gram4_checked : box23068_6_gram4.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box23068_6_gram4_run box23068_6_gram4_left_eq box23068_6_gram4_right_eq box23068_6_gram5_checked box23068_6_gram10_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
