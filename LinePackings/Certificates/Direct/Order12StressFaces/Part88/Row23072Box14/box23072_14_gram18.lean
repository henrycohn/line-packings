module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box14.Bounds

/-! # Gram checks for row 23072 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23072_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram17_left.bind (run row23072Orientation.signs 1 0x61b5))).map Grid.toRows)
private def box23072_14_gram18_run0 : Option (Grid 12) := box23072_14_gram18_run0Rows.map Grid.ofRows
private theorem box23072_14_gram18_run0_eq : (box23072_14_gram17_left.bind (run row23072Orientation.signs 1 0x61b5)) = box23072_14_gram18_run0 := by decide +kernel

private theorem box23072_14_gram18_run : box23072_14_gram17_left.bind (run row23072Orientation.signs 1 0x61b5) = box23072_14_gram18_run0 :=
  box23072_14_gram18_run0_eq

private def box23072_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram18_run0 0 0 0 5 (187845852848703) false).map Grid.toRows)
private def box23072_14_gram18_left : Option (Grid 12) := box23072_14_gram18_leftRows.map Grid.ofRows
private theorem box23072_14_gram18_left_eq : splitChild? row23072Orientation.signs box23072_14_gram18_run0 0 0 0 5 (187845852848703) false = box23072_14_gram18_left := by decide +kernel

private def box23072_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram18_run0 0 0 0 5 (187845852848703) true).map Grid.toRows)
private def box23072_14_gram18_right : Option (Grid 12) := box23072_14_gram18_rightRows.map Grid.ofRows
private theorem box23072_14_gram18_right_eq : splitChild? row23072Orientation.signs box23072_14_gram18_run0 0 0 0 5 (187845852848703) true = box23072_14_gram18_right := by decide +kernel

private theorem box23072_14_gram19_run : box23072_14_gram18_left.bind (run row23072Orientation.signs 0 0x0) = box23072_14_gram18_left :=
  run_from_zero row23072Orientation.signs 0 box23072_14_gram18_left

private def box23072_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram18_left 0 0 1 11 (82842013571264) false).map Grid.toRows)
private def box23072_14_gram19_left : Option (Grid 12) := box23072_14_gram19_leftRows.map Grid.ofRows
private theorem box23072_14_gram19_left_eq : splitChild? row23072Orientation.signs box23072_14_gram18_left 0 0 1 11 (82842013571264) false = box23072_14_gram19_left := by decide +kernel

private def box23072_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram18_left 0 0 1 11 (82842013571264) true).map Grid.toRows)
private def box23072_14_gram19_right : Option (Grid 12) := box23072_14_gram19_rightRows.map Grid.ofRows
private theorem box23072_14_gram19_right_eq : splitChild? row23072Orientation.signs box23072_14_gram18_left 0 0 1 11 (82842013571264) true = box23072_14_gram19_right := by decide +kernel

private def box23072_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram19_left.bind (run row23072Orientation.signs 32 0xb094b064906440b1b48164b06490b46084ba40b1b4816490b46084bab48140516490b46084ba54b1b4814051649084bab460605284b154b1b4a14051b4906490b960651061a4a164605254b140b1b4a18461b4906490b960651084baa1b861b5a1646052a8b1a861405161b06490651061b5a164605286b154b1405161b0b490b960b4606510a1b4605254b1b4906490b960b4606510605265b061b0b051))).map Grid.toRows)
private def box23072_14_gram20_run0 : Option (Grid 12) := box23072_14_gram20_run0Rows.map Grid.ofRows
private theorem box23072_14_gram20_run0_eq : (box23072_14_gram19_left.bind (run row23072Orientation.signs 32 0xb094b064906440b1b48164b06490b46084ba40b1b4816490b46084bab48140516490b46084ba54b1b4814051649084bab460605284b154b1b4a14051b4906490b960651061a4a164605254b140b1b4a18461b4906490b960651084baa1b861b5a1646052a8b1a861405161b06490651061b5a164605286b154b1405161b0b490b960b4606510a1b4605254b1b4906490b960b4606510605265b061b0b051)) = box23072_14_gram20_run0 := by decide +kernel

private def box23072_14_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram20_run0.bind (run row23072Orientation.signs 32 0xb094b064906440b1b48164b06490b46084ba40b1b4816490b46084bab48140516490b46084ba54b1b4814051649084bab460605284b154b1b4a14051b4906490b960651061a4a164605254b140b1b4a18461b4906490b960651084baa1b8))).map Grid.toRows)
private def box23072_14_gram20_run32 : Option (Grid 12) := box23072_14_gram20_run32Rows.map Grid.ofRows
private theorem box23072_14_gram20_run32_eq : (box23072_14_gram20_run0.bind (run row23072Orientation.signs 32 0xb094b064906440b1b48164b06490b46084ba40b1b4816490b46084bab48140516490b46084ba54b1b4814051649084bab460605284b154b1b4a14051b4906490b960651061a4a164605254b140b1b4a18461b4906490b960651084baa1b8)) = box23072_14_gram20_run32 := by decide +kernel

private def box23072_14_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram20_run32.bind (run row23072Orientation.signs 15 0xb094b064906440b1b48164b06490b46084ba40b1b4816490b46084bab481))).map Grid.toRows)
private def box23072_14_gram20_run64 : Option (Grid 12) := box23072_14_gram20_run64Rows.map Grid.ofRows
private theorem box23072_14_gram20_run64_eq : (box23072_14_gram20_run32.bind (run row23072Orientation.signs 15 0xb094b064906440b1b48164b06490b46084ba40b1b4816490b46084bab481)) = box23072_14_gram20_run64 := by decide +kernel

private theorem box23072_14_gram20_run : box23072_14_gram19_left.bind (run row23072Orientation.signs 79 0xb094b064906440b1b48164b06490b46084ba40b1b4816490b46084bab48140516490b46084ba54b1b4814051649084bab460605284b154b1b4a14051b4906490b960651061a4a164605254b140b1b4a18461b4906490b960651084baa1b861b5a1646052a8b1a861405161b06490651061b5a164605286b154b1405161b0b490b960b4606510a1b4605254b1b4906490b960b4606510605265b061b0b051) = box23072_14_gram20_run64 :=
  run_from_eq row23072Orientation.signs 32 47 0xb094b064906440b1b48164b06490b46084ba40b1b4816490b46084bab48140516490b46084ba54b1b4814051649084bab460605284b154b1b4a14051b4906490b960651061a4a164605254b140b1b4a18461b4906490b960651084baa1b861b5a1646052a8b1a861405161b06490651061b5a164605286b154b1405161b0b490b960b4606510a1b4605254b1b4906490b960b4606510605265b061b0b051 box23072_14_gram20_run0_eq (run_from_eq row23072Orientation.signs 32 15 0xb094b064906440b1b48164b06490b46084ba40b1b4816490b46084bab48140516490b46084ba54b1b4814051649084bab460605284b154b1b4a14051b4906490b960651061a4a164605254b140b1b4a18461b4906490b960651084baa1b8 box23072_14_gram20_run32_eq (box23072_14_gram20_run64_eq))

def box23072_14_gram20 : Tree 12 := .close 79 0xb094b064906440b1b48164b06490b46084ba40b1b4816490b46084bab48140516490b46084ba54b1b4814051649084bab460605284b154b1b4a14051b4906490b960651061a4a164605254b140b1b4a18461b4906490b960651084baa1b861b5a1646052a8b1a861405161b06490651061b5a164605286b154b1405161b0b490b960b4606510a1b4605254b1b4906490b960b4606510605265b061b0b051
private theorem box23072_14_gram20_checked : box23072_14_gram20.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box23072_14_gram20_run (by decide +kernel)

private def box23072_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram19_right.bind (run row23072Orientation.signs 17 0xa1b8a8b1a861a16461b5a1b4605286b1b4906490b960651061b5605265b061b0b051))).map Grid.toRows)
private def box23072_14_gram21_run0 : Option (Grid 12) := box23072_14_gram21_run0Rows.map Grid.ofRows
private theorem box23072_14_gram21_run0_eq : (box23072_14_gram19_right.bind (run row23072Orientation.signs 17 0xa1b8a8b1a861a16461b5a1b4605286b1b4906490b960651061b5605265b061b0b051)) = box23072_14_gram21_run0 := by decide +kernel

private theorem box23072_14_gram21_run : box23072_14_gram19_right.bind (run row23072Orientation.signs 17 0xa1b8a8b1a861a16461b5a1b4605286b1b4906490b960651061b5605265b061b0b051) = box23072_14_gram21_run0 :=
  box23072_14_gram21_run0_eq

private def box23072_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram21_run0 0 0 0 5 (177104068401801) false).map Grid.toRows)
private def box23072_14_gram21_left : Option (Grid 12) := box23072_14_gram21_leftRows.map Grid.ofRows
private theorem box23072_14_gram21_left_eq : splitChild? row23072Orientation.signs box23072_14_gram21_run0 0 0 0 5 (177104068401801) false = box23072_14_gram21_left := by decide +kernel

private def box23072_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram21_run0 0 0 0 5 (177104068401801) true).map Grid.toRows)
private def box23072_14_gram21_right : Option (Grid 12) := box23072_14_gram21_rightRows.map Grid.ofRows
private theorem box23072_14_gram21_right_eq : splitChild? row23072Orientation.signs box23072_14_gram21_run0 0 0 0 5 (177104068401801) true = box23072_14_gram21_right := by decide +kernel

private def box23072_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram21_left.bind (run row23072Orientation.signs 32 0x84baa16484b1b4a14051a6b0b4906490a164a06454b1b4a1a0614051a6b0b49064907120a164a06454b1b4a14051a6b0b490649021303210a164a064703254b1b4a14051a6b0b490649021303210a164a06454b1b4a14051a6b0b490649021303210a164a06454b1b4a1a0614051b490649021303210a16454b18461405161b0b4906490b9602130321084bab7a8605254b1b4a1b05121505310))).map Grid.toRows)
private def box23072_14_gram22_run0 : Option (Grid 12) := box23072_14_gram22_run0Rows.map Grid.ofRows
private theorem box23072_14_gram22_run0_eq : (box23072_14_gram21_left.bind (run row23072Orientation.signs 32 0x84baa16484b1b4a14051a6b0b4906490a164a06454b1b4a1a0614051a6b0b49064907120a164a06454b1b4a14051a6b0b490649021303210a164a064703254b1b4a14051a6b0b490649021303210a164a06454b1b4a14051a6b0b490649021303210a164a06454b1b4a1a0614051b490649021303210a16454b18461405161b0b4906490b9602130321084bab7a8605254b1b4a1b05121505310)) = box23072_14_gram22_run0 := by decide +kernel

private def box23072_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram22_run0.bind (run row23072Orientation.signs 32 0x84baa16484b1b4a14051a6b0b4906490a164a06454b1b4a1a0614051a6b0b49064907120a164a06454b1b4a14051a6b0b490649021303210a164a064703254b1b4a14051a6b0b490649021303210a164a06454b1b4a14051a6b0))).map Grid.toRows)
private def box23072_14_gram22_run32 : Option (Grid 12) := box23072_14_gram22_run32Rows.map Grid.ofRows
private theorem box23072_14_gram22_run32_eq : (box23072_14_gram22_run0.bind (run row23072Orientation.signs 32 0x84baa16484b1b4a14051a6b0b4906490a164a06454b1b4a1a0614051a6b0b49064907120a164a06454b1b4a14051a6b0b490649021303210a164a064703254b1b4a14051a6b0b490649021303210a164a06454b1b4a14051a6b0)) = box23072_14_gram22_run32 := by decide +kernel

private def box23072_14_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram22_run32.bind (run row23072Orientation.signs 13 0x84baa16484b1b4a14051a6b0b4906490a164a06454b1b4a1a061))).map Grid.toRows)
private def box23072_14_gram22_run64 : Option (Grid 12) := box23072_14_gram22_run64Rows.map Grid.ofRows
private theorem box23072_14_gram22_run64_eq : (box23072_14_gram22_run32.bind (run row23072Orientation.signs 13 0x84baa16484b1b4a14051a6b0b4906490a164a06454b1b4a1a061)) = box23072_14_gram22_run64 := by decide +kernel

private theorem box23072_14_gram22_run : box23072_14_gram21_left.bind (run row23072Orientation.signs 77 0x84baa16484b1b4a14051a6b0b4906490a164a06454b1b4a1a0614051a6b0b49064907120a164a06454b1b4a14051a6b0b490649021303210a164a064703254b1b4a14051a6b0b490649021303210a164a06454b1b4a14051a6b0b490649021303210a164a06454b1b4a1a0614051b490649021303210a16454b18461405161b0b4906490b9602130321084bab7a8605254b1b4a1b05121505310) = box23072_14_gram22_run64 :=
  run_from_eq row23072Orientation.signs 32 45 0x84baa16484b1b4a14051a6b0b4906490a164a06454b1b4a1a0614051a6b0b49064907120a164a06454b1b4a14051a6b0b490649021303210a164a064703254b1b4a14051a6b0b490649021303210a164a06454b1b4a14051a6b0b490649021303210a164a06454b1b4a1a0614051b490649021303210a16454b18461405161b0b4906490b9602130321084bab7a8605254b1b4a1b05121505310 box23072_14_gram22_run0_eq (run_from_eq row23072Orientation.signs 32 13 0x84baa16484b1b4a14051a6b0b4906490a164a06454b1b4a1a0614051a6b0b49064907120a164a06454b1b4a14051a6b0b490649021303210a164a064703254b1b4a14051a6b0b490649021303210a164a06454b1b4a14051a6b0 box23072_14_gram22_run32_eq (box23072_14_gram22_run64_eq))

private def box23072_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram22_run64 0 0 1 11 (88248378702519) false).map Grid.toRows)
private def box23072_14_gram22_left : Option (Grid 12) := box23072_14_gram22_leftRows.map Grid.ofRows
private theorem box23072_14_gram22_left_eq : splitChild? row23072Orientation.signs box23072_14_gram22_run64 0 0 1 11 (88248378702519) false = box23072_14_gram22_left := by decide +kernel

private def box23072_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram22_run64 0 0 1 11 (88248378702519) true).map Grid.toRows)
private def box23072_14_gram22_right : Option (Grid 12) := box23072_14_gram22_rightRows.map Grid.ofRows
private theorem box23072_14_gram22_right_eq : splitChild? row23072Orientation.signs box23072_14_gram22_run64 0 0 1 11 (88248378702519) true = box23072_14_gram22_right := by decide +kernel

private def box23072_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram22_left.bind (run row23072Orientation.signs 6 0xb094b48184ba40b1b481b051))).map Grid.toRows)
private def box23072_14_gram23_run0 : Option (Grid 12) := box23072_14_gram23_run0Rows.map Grid.ofRows
private theorem box23072_14_gram23_run0_eq : (box23072_14_gram22_left.bind (run row23072Orientation.signs 6 0xb094b48184ba40b1b481b051)) = box23072_14_gram23_run0 := by decide +kernel

private theorem box23072_14_gram23_run : box23072_14_gram22_left.bind (run row23072Orientation.signs 6 0xb094b48184ba40b1b481b051) = box23072_14_gram23_run0 :=
  box23072_14_gram23_run0_eq

def box23072_14_gram23 : Tree 12 := .close 6 0xb094b48184ba40b1b481b051
private theorem box23072_14_gram23_checked : box23072_14_gram23.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box23072_14_gram23_run (by decide +kernel)

private def box23072_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram22_right.bind (run row23072Orientation.signs 32 0x87a1a871712081ba71ba21a7a287a18771a6a1b461b4b7a4b78482537642a8b185b184b174b164b1a2b142b1b7a1b781b481a6b061b0b4906490b960b940b21084ba74ba81ba71baa1b882a7a28761b5a1b48253a072a8b185b1a2b1a0b140b1b781b481b251b051b490))).map Grid.toRows)
private def box23072_14_gram24_run0 : Option (Grid 12) := box23072_14_gram24_run0Rows.map Grid.ofRows
private theorem box23072_14_gram24_run0_eq : (box23072_14_gram22_right.bind (run row23072Orientation.signs 32 0x87a1a871712081ba71ba21a7a287a18771a6a1b461b4b7a4b78482537642a8b185b184b174b164b1a2b142b1b7a1b781b481a6b061b0b4906490b960b940b21084ba74ba81ba71baa1b882a7a28761b5a1b48253a072a8b185b1a2b1a0b140b1b781b481b251b051b490)) = box23072_14_gram24_run0 := by decide +kernel

private def box23072_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram24_run0.bind (run row23072Orientation.signs 21 0x87a1a871712081ba71ba21a7a287a18771a6a1b461b4b7a4b78482537642a8b185b184b174b164b1a2b1))).map Grid.toRows)
private def box23072_14_gram24_run32 : Option (Grid 12) := box23072_14_gram24_run32Rows.map Grid.ofRows
private theorem box23072_14_gram24_run32_eq : (box23072_14_gram24_run0.bind (run row23072Orientation.signs 21 0x87a1a871712081ba71ba21a7a287a18771a6a1b461b4b7a4b78482537642a8b185b184b174b164b1a2b1)) = box23072_14_gram24_run32 := by decide +kernel

private theorem box23072_14_gram24_run : box23072_14_gram22_right.bind (run row23072Orientation.signs 53 0x87a1a871712081ba71ba21a7a287a18771a6a1b461b4b7a4b78482537642a8b185b184b174b164b1a2b142b1b7a1b781b481a6b061b0b4906490b960b940b21084ba74ba81ba71baa1b882a7a28761b5a1b48253a072a8b185b1a2b1a0b140b1b781b481b251b051b490) = box23072_14_gram24_run32 :=
  run_from_eq row23072Orientation.signs 32 21 0x87a1a871712081ba71ba21a7a287a18771a6a1b461b4b7a4b78482537642a8b185b184b174b164b1a2b142b1b7a1b781b481a6b061b0b4906490b960b940b21084ba74ba81ba71baa1b882a7a28761b5a1b48253a072a8b185b1a2b1a0b140b1b781b481b251b051b490 box23072_14_gram24_run0_eq (box23072_14_gram24_run32_eq)

def box23072_14_gram24 : Tree 12 := .close 53 0x87a1a871712081ba71ba21a7a287a18771a6a1b461b4b7a4b78482537642a8b185b184b174b164b1a2b142b1b7a1b781b481a6b061b0b4906490b960b940b21084ba74ba81ba71baa1b882a7a28761b5a1b48253a072a8b185b1a2b1a0b140b1b781b481b251b051b490
private theorem box23072_14_gram24_checked : box23072_14_gram24.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box23072_14_gram24_run (by decide +kernel)

def box23072_14_gram22 : Tree 12 := .split 77 0x84baa16484b1b4a14051a6b0b4906490a164a06454b1b4a1a0614051a6b0b49064907120a164a06454b1b4a14051a6b0b490649021303210a164a064703254b1b4a14051a6b0b490649021303210a164a06454b1b4a14051a6b0b490649021303210a164a06454b1b4a1a0614051b490649021303210a16454b18461405161b0b4906490b9602130321084bab7a8605254b1b4a1b05121505310 1 11 (88248378702519) box23072_14_gram23 box23072_14_gram24
private theorem box23072_14_gram22_checked : box23072_14_gram22.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box23072_14_gram22_run box23072_14_gram22_left_eq box23072_14_gram22_right_eq box23072_14_gram23_checked box23072_14_gram24_checked

private def box23072_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram21_right.bind (run row23072Orientation.signs 32 0x84baa1644051649054b1b4a14051b490a16454b14051b4906490712054b1b4a14051a164703254b1b4a1b490649021303210a1644051649054b140b1b4a1b490b960a164b051649021505310))).map Grid.toRows)
private def box23072_14_gram25_run0 : Option (Grid 12) := box23072_14_gram25_run0Rows.map Grid.ofRows
private theorem box23072_14_gram25_run0_eq : (box23072_14_gram21_right.bind (run row23072Orientation.signs 32 0x84baa1644051649054b1b4a14051b490a16454b14051b4906490712054b1b4a14051a164703254b1b4a1b490649021303210a1644051649054b140b1b4a1b490b960a164b051649021505310)) = box23072_14_gram25_run0 := by decide +kernel

private def box23072_14_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram25_run0.bind (run row23072Orientation.signs 6 0x84baa1644051649054b1b4a1))).map Grid.toRows)
private def box23072_14_gram25_run32 : Option (Grid 12) := box23072_14_gram25_run32Rows.map Grid.ofRows
private theorem box23072_14_gram25_run32_eq : (box23072_14_gram25_run0.bind (run row23072Orientation.signs 6 0x84baa1644051649054b1b4a1)) = box23072_14_gram25_run32 := by decide +kernel

private theorem box23072_14_gram25_run : box23072_14_gram21_right.bind (run row23072Orientation.signs 38 0x84baa1644051649054b1b4a14051b490a16454b14051b4906490712054b1b4a14051a164703254b1b4a1b490649021303210a1644051649054b140b1b4a1b490b960a164b051649021505310) = box23072_14_gram25_run32 :=
  run_from_eq row23072Orientation.signs 32 6 0x84baa1644051649054b1b4a14051b490a16454b14051b4906490712054b1b4a14051a164703254b1b4a1b490649021303210a1644051649054b140b1b4a1b490b960a164b051649021505310 box23072_14_gram25_run0_eq (box23072_14_gram25_run32_eq)

private def box23072_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram25_run32 0 0 1 11 (88248378702519) false).map Grid.toRows)
private def box23072_14_gram25_left : Option (Grid 12) := box23072_14_gram25_leftRows.map Grid.ofRows
private theorem box23072_14_gram25_left_eq : splitChild? row23072Orientation.signs box23072_14_gram25_run32 0 0 1 11 (88248378702519) false = box23072_14_gram25_left := by decide +kernel

private def box23072_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram25_run32 0 0 1 11 (88248378702519) true).map Grid.toRows)
private def box23072_14_gram25_right : Option (Grid 12) := box23072_14_gram25_rightRows.map Grid.ofRows
private theorem box23072_14_gram25_right_eq : splitChild? row23072Orientation.signs box23072_14_gram25_run32 0 0 1 11 (88248378702519) true = box23072_14_gram25_right := by decide +kernel

private def box23072_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram25_left.bind (run row23072Orientation.signs 19 0xb094b06440b1b48184bab481b49084ba81baa1b8a164a8b184b1b4a18461b05161b0b4906490))).map Grid.toRows)
private def box23072_14_gram26_run0 : Option (Grid 12) := box23072_14_gram26_run0Rows.map Grid.ofRows
private theorem box23072_14_gram26_run0_eq : (box23072_14_gram25_left.bind (run row23072Orientation.signs 19 0xb094b06440b1b48184bab481b49084ba81baa1b8a164a8b184b1b4a18461b05161b0b4906490)) = box23072_14_gram26_run0 := by decide +kernel

private theorem box23072_14_gram26_run : box23072_14_gram25_left.bind (run row23072Orientation.signs 19 0xb094b06440b1b48184bab481b49084ba81baa1b8a164a8b184b1b4a18461b05161b0b4906490) = box23072_14_gram26_run0 :=
  box23072_14_gram26_run0_eq

def box23072_14_gram26 : Tree 12 := .close 19 0xb094b06440b1b48184bab481b49084ba81baa1b8a164a8b184b1b4a18461b05161b0b4906490
private theorem box23072_14_gram26_checked : box23072_14_gram26.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box23072_14_gram26_run (by decide +kernel)

private def box23072_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram25_right.bind (run row23072Orientation.signs 32 0x82a1a271823121307120321081ba71baa1b821a7a287a1b481b471a4b784a2538253a8b1a5b185b184b174b1b7a1b781b481a341b49084ba74ba81ba71ba43b8a1b8b7a8a1b481b4a8b184b140b1b4814351b49084baa3b884b154b1b4a18461405161b0b490b960b310a1b854b1b4a1b781b051))).map Grid.toRows)
private def box23072_14_gram27_run0 : Option (Grid 12) := box23072_14_gram27_run0Rows.map Grid.ofRows
private theorem box23072_14_gram27_run0_eq : (box23072_14_gram25_right.bind (run row23072Orientation.signs 32 0x82a1a271823121307120321081ba71baa1b821a7a287a1b481b471a4b784a2538253a8b1a5b185b184b174b1b7a1b781b481a341b49084ba74ba81ba71ba43b8a1b8b7a8a1b481b4a8b184b140b1b4814351b49084baa3b884b154b1b4a18461405161b0b490b960b310a1b854b1b4a1b781b051)) = box23072_14_gram27_run0 := by decide +kernel

private def box23072_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram27_run0.bind (run row23072Orientation.signs 26 0x82a1a271823121307120321081ba71baa1b821a7a287a1b481b471a4b784a2538253a8b1a5b185b184b174b1b7a1b781b481a341))).map Grid.toRows)
private def box23072_14_gram27_run32 : Option (Grid 12) := box23072_14_gram27_run32Rows.map Grid.ofRows
private theorem box23072_14_gram27_run32_eq : (box23072_14_gram27_run0.bind (run row23072Orientation.signs 26 0x82a1a271823121307120321081ba71baa1b821a7a287a1b481b471a4b784a2538253a8b1a5b185b184b174b1b7a1b781b481a341)) = box23072_14_gram27_run32 := by decide +kernel

private theorem box23072_14_gram27_run : box23072_14_gram25_right.bind (run row23072Orientation.signs 58 0x82a1a271823121307120321081ba71baa1b821a7a287a1b481b471a4b784a2538253a8b1a5b185b184b174b1b7a1b781b481a341b49084ba74ba81ba71ba43b8a1b8b7a8a1b481b4a8b184b140b1b4814351b49084baa3b884b154b1b4a18461405161b0b490b960b310a1b854b1b4a1b781b051) = box23072_14_gram27_run32 :=
  run_from_eq row23072Orientation.signs 32 26 0x82a1a271823121307120321081ba71baa1b821a7a287a1b481b471a4b784a2538253a8b1a5b185b184b174b1b7a1b781b481a341b49084ba74ba81ba71ba43b8a1b8b7a8a1b481b4a8b184b140b1b4814351b49084baa3b884b154b1b4a18461405161b0b490b960b310a1b854b1b4a1b781b051 box23072_14_gram27_run0_eq (box23072_14_gram27_run32_eq)

def box23072_14_gram27 : Tree 12 := .close 58 0x82a1a271823121307120321081ba71baa1b821a7a287a1b481b471a4b784a2538253a8b1a5b185b184b174b1b7a1b781b481a341b49084ba74ba81ba71ba43b8a1b8b7a8a1b481b4a8b184b140b1b4814351b49084baa3b884b154b1b4a18461405161b0b490b960b310a1b854b1b4a1b781b051
private theorem box23072_14_gram27_checked : box23072_14_gram27.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box23072_14_gram27_run (by decide +kernel)

def box23072_14_gram25 : Tree 12 := .split 38 0x84baa1644051649054b1b4a14051b490a16454b14051b4906490712054b1b4a14051a164703254b1b4a1b490649021303210a1644051649054b140b1b4a1b490b960a164b051649021505310 1 11 (88248378702519) box23072_14_gram26 box23072_14_gram27
private theorem box23072_14_gram25_checked : box23072_14_gram25.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box23072_14_gram25_run box23072_14_gram25_left_eq box23072_14_gram25_right_eq box23072_14_gram26_checked box23072_14_gram27_checked

def box23072_14_gram21 : Tree 12 := .split 17 0xa1b8a8b1a861a16461b5a1b4605286b1b4906490b960651061b5605265b061b0b051 0 5 (177104068401801) box23072_14_gram22 box23072_14_gram25
private theorem box23072_14_gram21_checked : box23072_14_gram21.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box23072_14_gram21_run box23072_14_gram21_left_eq box23072_14_gram21_right_eq box23072_14_gram22_checked box23072_14_gram25_checked

def box23072_14_gram19 : Tree 12 := .split 0 0x0 1 11 (82842013571264) box23072_14_gram20 box23072_14_gram21
private theorem box23072_14_gram19_checked : box23072_14_gram19.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box23072_14_gram19_run box23072_14_gram19_left_eq box23072_14_gram19_right_eq box23072_14_gram20_checked box23072_14_gram21_checked

private def box23072_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram18_right.bind (run row23072Orientation.signs 1 0x7385))).map Grid.toRows)
private def box23072_14_gram28_run0 : Option (Grid 12) := box23072_14_gram28_run0Rows.map Grid.ofRows
private theorem box23072_14_gram28_run0_eq : (box23072_14_gram18_right.bind (run row23072Orientation.signs 1 0x7385)) = box23072_14_gram28_run0 := by decide +kernel

private theorem box23072_14_gram28_run : box23072_14_gram18_right.bind (run row23072Orientation.signs 1 0x7385) = box23072_14_gram28_run0 :=
  box23072_14_gram28_run0_eq

private def box23072_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram28_run0 0 0 1 11 (82842013571264) false).map Grid.toRows)
private def box23072_14_gram28_left : Option (Grid 12) := box23072_14_gram28_leftRows.map Grid.ofRows
private theorem box23072_14_gram28_left_eq : splitChild? row23072Orientation.signs box23072_14_gram28_run0 0 0 1 11 (82842013571264) false = box23072_14_gram28_left := by decide +kernel

private def box23072_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram28_run0 0 0 1 11 (82842013571264) true).map Grid.toRows)
private def box23072_14_gram28_right : Option (Grid 12) := box23072_14_gram28_rightRows.map Grid.ofRows
private theorem box23072_14_gram28_right_eq : splitChild? row23072Orientation.signs box23072_14_gram28_run0 0 0 1 11 (82842013571264) true = box23072_14_gram28_right := by decide +kernel

private def box23072_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram28_left.bind (run row23072Orientation.signs 2 0xb960b051))).map Grid.toRows)
private def box23072_14_gram29_run0 : Option (Grid 12) := box23072_14_gram29_run0Rows.map Grid.ofRows
private theorem box23072_14_gram29_run0_eq : (box23072_14_gram28_left.bind (run row23072Orientation.signs 2 0xb960b051)) = box23072_14_gram29_run0 := by decide +kernel

private theorem box23072_14_gram29_run : box23072_14_gram28_left.bind (run row23072Orientation.signs 2 0xb960b051) = box23072_14_gram29_run0 :=
  box23072_14_gram29_run0_eq

private def box23072_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram29_run0 0 0 0 5 (198587637295604) false).map Grid.toRows)
private def box23072_14_gram29_left : Option (Grid 12) := box23072_14_gram29_leftRows.map Grid.ofRows
private theorem box23072_14_gram29_left_eq : splitChild? row23072Orientation.signs box23072_14_gram29_run0 0 0 0 5 (198587637295604) false = box23072_14_gram29_left := by decide +kernel

private def box23072_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram29_run0 0 0 0 5 (198587637295604) true).map Grid.toRows)
private def box23072_14_gram29_right : Option (Grid 12) := box23072_14_gram29_rightRows.map Grid.ofRows
private theorem box23072_14_gram29_right_eq : splitChild? row23072Orientation.signs box23072_14_gram29_run0 0 0 0 5 (198587637295604) true = box23072_14_gram29_right := by decide +kernel

private def box23072_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram29_left.bind (run row23072Orientation.signs 27 0xb094b064b48184bab481b49084ba84b140b1b4a1846184baa1b8a8b1a861a16461b0b4906490b960a194605286b165b091b061b0b051))).map Grid.toRows)
private def box23072_14_gram30_run0 : Option (Grid 12) := box23072_14_gram30_run0Rows.map Grid.ofRows
private theorem box23072_14_gram30_run0_eq : (box23072_14_gram29_left.bind (run row23072Orientation.signs 27 0xb094b064b48184bab481b49084ba84b140b1b4a1846184baa1b8a8b1a861a16461b0b4906490b960a194605286b165b091b061b0b051)) = box23072_14_gram30_run0 := by decide +kernel

private theorem box23072_14_gram30_run : box23072_14_gram29_left.bind (run row23072Orientation.signs 27 0xb094b064b48184bab481b49084ba84b140b1b4a1846184baa1b8a8b1a861a16461b0b4906490b960a194605286b165b091b061b0b051) = box23072_14_gram30_run0 :=
  box23072_14_gram30_run0_eq

def box23072_14_gram30 : Tree 12 := .close 27 0xb094b064b48184bab481b49084ba84b140b1b4a1846184baa1b8a8b1a861a16461b0b4906490b960a194605286b165b091b061b0b051
private theorem box23072_14_gram30_checked : box23072_14_gram30.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram29_left = true :=
  Tree.checkToFrom_close_eq box23072_14_gram30_run (by decide +kernel)

private def box23072_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram29_right.bind (run row23072Orientation.signs 32 0x8043803184ba81ba43b8a1b4b481435184ba84b154b1b490849084baa8b140b1b4a1a1b8a132a2b1a861a3b8a164a19498b386b1a3b091b061b0b490b96032108053a8b280b1b351b251b05121505310))).map Grid.toRows)
private def box23072_14_gram31_run0 : Option (Grid 12) := box23072_14_gram31_run0Rows.map Grid.ofRows
private theorem box23072_14_gram31_run0_eq : (box23072_14_gram29_right.bind (run row23072Orientation.signs 32 0x8043803184ba81ba43b8a1b4b481435184ba84b154b1b490849084baa8b140b1b4a1a1b8a132a2b1a861a3b8a164a19498b386b1a3b091b061b0b490b96032108053a8b280b1b351b251b05121505310)) = box23072_14_gram31_run0 := by decide +kernel

private def box23072_14_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram31_run0.bind (run row23072Orientation.signs 8 0x8043803184ba81ba43b8a1b4b4814351))).map Grid.toRows)
private def box23072_14_gram31_run32 : Option (Grid 12) := box23072_14_gram31_run32Rows.map Grid.ofRows
private theorem box23072_14_gram31_run32_eq : (box23072_14_gram31_run0.bind (run row23072Orientation.signs 8 0x8043803184ba81ba43b8a1b4b4814351)) = box23072_14_gram31_run32 := by decide +kernel

private theorem box23072_14_gram31_run : box23072_14_gram29_right.bind (run row23072Orientation.signs 40 0x8043803184ba81ba43b8a1b4b481435184ba84b154b1b490849084baa8b140b1b4a1a1b8a132a2b1a861a3b8a164a19498b386b1a3b091b061b0b490b96032108053a8b280b1b351b251b05121505310) = box23072_14_gram31_run32 :=
  run_from_eq row23072Orientation.signs 32 8 0x8043803184ba81ba43b8a1b4b481435184ba84b154b1b490849084baa8b140b1b4a1a1b8a132a2b1a861a3b8a164a19498b386b1a3b091b061b0b490b96032108053a8b280b1b351b251b05121505310 box23072_14_gram31_run0_eq (box23072_14_gram31_run32_eq)

def box23072_14_gram31 : Tree 12 := .close 40 0x8043803184ba81ba43b8a1b4b481435184ba84b154b1b490849084baa8b140b1b4a1a1b8a132a2b1a861a3b8a164a19498b386b1a3b091b061b0b490b96032108053a8b280b1b351b251b05121505310
private theorem box23072_14_gram31_checked : box23072_14_gram31.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram29_right = true :=
  Tree.checkToFrom_close_eq box23072_14_gram31_run (by decide +kernel)

def box23072_14_gram29 : Tree 12 := .split 2 0xb960b051 0 5 (198587637295604) box23072_14_gram30 box23072_14_gram31
private theorem box23072_14_gram29_checked : box23072_14_gram29.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram28_left = true :=
  Tree.checkToFrom_split_eq box23072_14_gram29_run box23072_14_gram29_left_eq box23072_14_gram29_right_eq box23072_14_gram30_checked box23072_14_gram31_checked

private def box23072_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram28_right.bind (run row23072Orientation.signs 2 0xb960b051))).map Grid.toRows)
private def box23072_14_gram32_run0 : Option (Grid 12) := box23072_14_gram32_run0Rows.map Grid.ofRows
private theorem box23072_14_gram32_run0_eq : (box23072_14_gram28_right.bind (run row23072Orientation.signs 2 0xb960b051)) = box23072_14_gram32_run0 := by decide +kernel

private theorem box23072_14_gram32_run : box23072_14_gram28_right.bind (run row23072Orientation.signs 2 0xb960b051) = box23072_14_gram32_run0 :=
  box23072_14_gram32_run0_eq

private def box23072_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram32_run0 0 0 0 5 (198587637295604) false).map Grid.toRows)
private def box23072_14_gram32_left : Option (Grid 12) := box23072_14_gram32_leftRows.map Grid.ofRows
private theorem box23072_14_gram32_left_eq : splitChild? row23072Orientation.signs box23072_14_gram32_run0 0 0 0 5 (198587637295604) false = box23072_14_gram32_left := by decide +kernel

private def box23072_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram32_run0 0 0 0 5 (198587637295604) true).map Grid.toRows)
private def box23072_14_gram32_right : Option (Grid 12) := box23072_14_gram32_rightRows.map Grid.ofRows
private theorem box23072_14_gram32_right_eq : splitChild? row23072Orientation.signs box23072_14_gram32_run0 0 0 0 5 (198587637295604) true = box23072_14_gram32_right := by decide +kernel

private def box23072_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram32_left.bind (run row23072Orientation.signs 30 0xa164a0b36490a3b8a187a0b1a8614051a16486b154b161b0b4906490b960b460a194605265b091b07120b310321070537032b351b051325021505310))).map Grid.toRows)
private def box23072_14_gram33_run0 : Option (Grid 12) := box23072_14_gram33_run0Rows.map Grid.ofRows
private theorem box23072_14_gram33_run0_eq : (box23072_14_gram32_left.bind (run row23072Orientation.signs 30 0xa164a0b36490a3b8a187a0b1a8614051a16486b154b161b0b4906490b960b460a194605265b091b07120b310321070537032b351b051325021505310)) = box23072_14_gram33_run0 := by decide +kernel

private theorem box23072_14_gram33_run : box23072_14_gram32_left.bind (run row23072Orientation.signs 30 0xa164a0b36490a3b8a187a0b1a8614051a16486b154b161b0b4906490b960b460a194605265b091b07120b310321070537032b351b051325021505310) = box23072_14_gram33_run0 :=
  box23072_14_gram33_run0_eq

private def box23072_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram33_run0 0 0 1 11 (88248378702519) false).map Grid.toRows)
private def box23072_14_gram33_left : Option (Grid 12) := box23072_14_gram33_leftRows.map Grid.ofRows
private theorem box23072_14_gram33_left_eq : splitChild? row23072Orientation.signs box23072_14_gram33_run0 0 0 1 11 (88248378702519) false = box23072_14_gram33_left := by decide +kernel

private def box23072_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram33_run0 0 0 1 11 (88248378702519) true).map Grid.toRows)
private def box23072_14_gram33_right : Option (Grid 12) := box23072_14_gram33_rightRows.map Grid.ofRows
private theorem box23072_14_gram33_right_eq : splitChild? row23072Orientation.signs box23072_14_gram33_run0 0 0 1 11 (88248378702519) true = box23072_14_gram33_right := by decide +kernel

private def box23072_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram33_left.bind (run row23072Orientation.signs 32 0xa872a8b1a2718251a231823181baa1b8718585b4a1b481b4a8b154b1a2b1b481b49084ba81baa3b8a1b4a8b184b140b1b4a18461b490b960b31084baa1b8a164a13286b1a2b140b1a861b251b051a3b061b0b310))).map Grid.toRows)
private def box23072_14_gram34_run0 : Option (Grid 12) := box23072_14_gram34_run0Rows.map Grid.ofRows
private theorem box23072_14_gram34_run0_eq : (box23072_14_gram33_left.bind (run row23072Orientation.signs 32 0xa872a8b1a2718251a231823181baa1b8718585b4a1b481b4a8b154b1a2b1b481b49084ba81baa3b8a1b4a8b184b140b1b4a18461b490b960b31084baa1b8a164a13286b1a2b140b1a861b251b051a3b061b0b310)) = box23072_14_gram34_run0 := by decide +kernel

private def box23072_14_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram34_run0.bind (run row23072Orientation.signs 10 0xa872a8b1a2718251a231823181baa1b8718585b4))).map Grid.toRows)
private def box23072_14_gram34_run32 : Option (Grid 12) := box23072_14_gram34_run32Rows.map Grid.ofRows
private theorem box23072_14_gram34_run32_eq : (box23072_14_gram34_run0.bind (run row23072Orientation.signs 10 0xa872a8b1a2718251a231823181baa1b8718585b4)) = box23072_14_gram34_run32 := by decide +kernel

private theorem box23072_14_gram34_run : box23072_14_gram33_left.bind (run row23072Orientation.signs 42 0xa872a8b1a2718251a231823181baa1b8718585b4a1b481b4a8b154b1a2b1b481b49084ba81baa3b8a1b4a8b184b140b1b4a18461b490b960b31084baa1b8a164a13286b1a2b140b1a861b251b051a3b061b0b310) = box23072_14_gram34_run32 :=
  run_from_eq row23072Orientation.signs 32 10 0xa872a8b1a2718251a231823181baa1b8718585b4a1b481b4a8b154b1a2b1b481b49084ba81baa3b8a1b4a8b184b140b1b4a18461b490b960b31084baa1b8a164a13286b1a2b140b1a861b251b051a3b061b0b310 box23072_14_gram34_run0_eq (box23072_14_gram34_run32_eq)

def box23072_14_gram34 : Tree 12 := .close 42 0xa872a8b1a2718251a231823181baa1b8718585b4a1b481b4a8b154b1a2b1b481b49084ba81baa3b8a1b4a8b184b140b1b4a18461b490b960b31084baa1b8a164a13286b1a2b140b1a861b251b051a3b061b0b310
private theorem box23072_14_gram34_checked : box23072_14_gram34.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram33_left = true :=
  Tree.checkToFrom_close_eq box23072_14_gram34_run (by decide +kernel)

private def box23072_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram33_right.bind (run row23072Orientation.signs 32 0x90649083985340b1b48198418531803164b0b490649084ba81baa1b895b690b6a1b481b49184a8b184b140b1b48191b0b490b94084ba81baa1b8a1b481b440b1b481b49084baa8b184b140b1b4a18461b490a1b440b1b4a1b490a16440b1b4a16490a1b8a16498b3a8b186b140b1a86161b0b4906490b960b460b31084baa1877185805386b185b140b1b05161b0))).map Grid.toRows)
private def box23072_14_gram35_run0 : Option (Grid 12) := box23072_14_gram35_run0Rows.map Grid.ofRows
private theorem box23072_14_gram35_run0_eq : (box23072_14_gram33_right.bind (run row23072Orientation.signs 32 0x90649083985340b1b48198418531803164b0b490649084ba81baa1b895b690b6a1b481b49184a8b184b140b1b48191b0b490b94084ba81baa1b8a1b481b440b1b481b49084baa8b184b140b1b4a18461b490a1b440b1b4a1b490a16440b1b4a16490a1b8a16498b3a8b186b140b1a86161b0b4906490b960b460b31084baa1877185805386b185b140b1b05161b0)) = box23072_14_gram35_run0 := by decide +kernel

private def box23072_14_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram35_run0.bind (run row23072Orientation.signs 32 0x90649083985340b1b48198418531803164b0b490649084ba81baa1b895b690b6a1b481b49184a8b184b140b1b48191b0b490b94084ba81baa1b8a1b481b440b1b481b49084baa8b184b140b1b4a1))).map Grid.toRows)
private def box23072_14_gram35_run32 : Option (Grid 12) := box23072_14_gram35_run32Rows.map Grid.ofRows
private theorem box23072_14_gram35_run32_eq : (box23072_14_gram35_run0.bind (run row23072Orientation.signs 32 0x90649083985340b1b48198418531803164b0b490649084ba81baa1b895b690b6a1b481b49184a8b184b140b1b48191b0b490b94084ba81baa1b8a1b481b440b1b481b49084baa8b184b140b1b4a1)) = box23072_14_gram35_run32 := by decide +kernel

private def box23072_14_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram35_run32.bind (run row23072Orientation.signs 7 0x90649083985340b1b48198418531))).map Grid.toRows)
private def box23072_14_gram35_run64 : Option (Grid 12) := box23072_14_gram35_run64Rows.map Grid.ofRows
private theorem box23072_14_gram35_run64_eq : (box23072_14_gram35_run32.bind (run row23072Orientation.signs 7 0x90649083985340b1b48198418531)) = box23072_14_gram35_run64 := by decide +kernel

private theorem box23072_14_gram35_run : box23072_14_gram33_right.bind (run row23072Orientation.signs 71 0x90649083985340b1b48198418531803164b0b490649084ba81baa1b895b690b6a1b481b49184a8b184b140b1b48191b0b490b94084ba81baa1b8a1b481b440b1b481b49084baa8b184b140b1b4a18461b490a1b440b1b4a1b490a16440b1b4a16490a1b8a16498b3a8b186b140b1a86161b0b4906490b960b460b31084baa1877185805386b185b140b1b05161b0) = box23072_14_gram35_run64 :=
  run_from_eq row23072Orientation.signs 32 39 0x90649083985340b1b48198418531803164b0b490649084ba81baa1b895b690b6a1b481b49184a8b184b140b1b48191b0b490b94084ba81baa1b8a1b481b440b1b481b49084baa8b184b140b1b4a18461b490a1b440b1b4a1b490a16440b1b4a16490a1b8a16498b3a8b186b140b1a86161b0b4906490b960b460b31084baa1877185805386b185b140b1b05161b0 box23072_14_gram35_run0_eq (run_from_eq row23072Orientation.signs 32 7 0x90649083985340b1b48198418531803164b0b490649084ba81baa1b895b690b6a1b481b49184a8b184b140b1b48191b0b490b94084ba81baa1b8a1b481b440b1b481b49084baa8b184b140b1b4a1 box23072_14_gram35_run32_eq (box23072_14_gram35_run64_eq))

def box23072_14_gram35 : Tree 12 := .close 71 0x90649083985340b1b48198418531803164b0b490649084ba81baa1b895b690b6a1b481b49184a8b184b140b1b48191b0b490b94084ba81baa1b8a1b481b440b1b481b49084baa8b184b140b1b4a18461b490a1b440b1b4a1b490a16440b1b4a16490a1b8a16498b3a8b186b140b1a86161b0b4906490b960b460b31084baa1877185805386b185b140b1b05161b0
private theorem box23072_14_gram35_checked : box23072_14_gram35.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram33_right = true :=
  Tree.checkToFrom_close_eq box23072_14_gram35_run (by decide +kernel)

def box23072_14_gram33 : Tree 12 := .split 30 0xa164a0b36490a3b8a187a0b1a8614051a16486b154b161b0b4906490b960b460a194605265b091b07120b310321070537032b351b051325021505310 1 11 (88248378702519) box23072_14_gram34 box23072_14_gram35
private theorem box23072_14_gram33_checked : box23072_14_gram33.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram32_left = true :=
  Tree.checkToFrom_split_eq box23072_14_gram33_run box23072_14_gram33_left_eq box23072_14_gram33_right_eq box23072_14_gram34_checked box23072_14_gram35_checked

private def box23072_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram32_right.bind (run row23072Orientation.signs 20 0x76a2a16464907120a19421537032a2b140b191b061b0b490b960b46032107385b251b05121505310))).map Grid.toRows)
private def box23072_14_gram36_run0 : Option (Grid 12) := box23072_14_gram36_run0Rows.map Grid.ofRows
private theorem box23072_14_gram36_run0_eq : (box23072_14_gram32_right.bind (run row23072Orientation.signs 20 0x76a2a16464907120a19421537032a2b140b191b061b0b490b960b46032107385b251b05121505310)) = box23072_14_gram36_run0 := by decide +kernel

private theorem box23072_14_gram36_run : box23072_14_gram32_right.bind (run row23072Orientation.signs 20 0x76a2a16464907120a19421537032a2b140b191b061b0b490b960b46032107385b251b05121505310) = box23072_14_gram36_run0 :=
  box23072_14_gram36_run0_eq

private def box23072_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram36_run0 0 0 1 11 (88248378702519) false).map Grid.toRows)
private def box23072_14_gram36_left : Option (Grid 12) := box23072_14_gram36_leftRows.map Grid.ofRows
private theorem box23072_14_gram36_left_eq : splitChild? row23072Orientation.signs box23072_14_gram36_run0 0 0 1 11 (88248378702519) false = box23072_14_gram36_left := by decide +kernel

private def box23072_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram36_run0 0 0 1 11 (88248378702519) true).map Grid.toRows)
private def box23072_14_gram36_right : Option (Grid 12) := box23072_14_gram36_rightRows.map Grid.ofRows
private theorem box23072_14_gram36_right_eq : splitChild? row23072Orientation.signs box23072_14_gram36_run0 0 0 1 11 (88248378702519) true = box23072_14_gram36_right := by decide +kernel

private def box23072_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram36_left.bind (run row23072Orientation.signs 32 0xb194918498b3b481b94084bab481b49084ba84b140b1b4a1a1b8a1648153a13285b1a8618461a3b091b061b0b4906490b960a3b88475a164815386b185b154b1a2b1a0b140b1a8617461b351b251b05161b0))).map Grid.toRows)
private def box23072_14_gram37_run0 : Option (Grid 12) := box23072_14_gram37_run0Rows.map Grid.ofRows
private theorem box23072_14_gram37_run0_eq : (box23072_14_gram36_left.bind (run row23072Orientation.signs 32 0xb194918498b3b481b94084bab481b49084ba84b140b1b4a1a1b8a1648153a13285b1a8618461a3b091b061b0b4906490b960a3b88475a164815386b185b154b1a2b1a0b140b1a8617461b351b251b05161b0)) = box23072_14_gram37_run0 := by decide +kernel

private def box23072_14_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram37_run0.bind (run row23072Orientation.signs 9 0xb194918498b3b481b94084bab481b49084ba))).map Grid.toRows)
private def box23072_14_gram37_run32 : Option (Grid 12) := box23072_14_gram37_run32Rows.map Grid.ofRows
private theorem box23072_14_gram37_run32_eq : (box23072_14_gram37_run0.bind (run row23072Orientation.signs 9 0xb194918498b3b481b94084bab481b49084ba)) = box23072_14_gram37_run32 := by decide +kernel

private theorem box23072_14_gram37_run : box23072_14_gram36_left.bind (run row23072Orientation.signs 41 0xb194918498b3b481b94084bab481b49084ba84b140b1b4a1a1b8a1648153a13285b1a8618461a3b091b061b0b4906490b960a3b88475a164815386b185b154b1a2b1a0b140b1a8617461b351b251b05161b0) = box23072_14_gram37_run32 :=
  run_from_eq row23072Orientation.signs 32 9 0xb194918498b3b481b94084bab481b49084ba84b140b1b4a1a1b8a1648153a13285b1a8618461a3b091b061b0b4906490b960a3b88475a164815386b185b154b1a2b1a0b140b1a8617461b351b251b05161b0 box23072_14_gram37_run0_eq (box23072_14_gram37_run32_eq)

def box23072_14_gram37 : Tree 12 := .close 41 0xb194918498b3b481b94084bab481b49084ba84b140b1b4a1a1b8a1648153a13285b1a8618461a3b091b061b0b4906490b960a3b88475a164815386b185b154b1a2b1a0b140b1a8617461b351b251b05161b0
private theorem box23072_14_gram37_checked : box23072_14_gram37.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram36_left = true :=
  Tree.checkToFrom_close_eq box23072_14_gram37_run (by decide +kernel)

private def box23072_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram36_right.bind (run row23072Orientation.signs 32 0x40b1b4a0b49040b1b4a040b1b4a040b1b4a0a0b3a132a861843084baa3b8a164805365b140b1a861435165b0a3b043b061b0b49064904390b960b46086b185b154b1a2b1a0b180b140b1b351b251b05161b0))).map Grid.toRows)
private def box23072_14_gram38_run0 : Option (Grid 12) := box23072_14_gram38_run0Rows.map Grid.ofRows
private theorem box23072_14_gram38_run0_eq : (box23072_14_gram36_right.bind (run row23072Orientation.signs 32 0x40b1b4a0b49040b1b4a040b1b4a040b1b4a0a0b3a132a861843084baa3b8a164805365b140b1a861435165b0a3b043b061b0b49064904390b960b46086b185b154b1a2b1a0b180b140b1b351b251b05161b0)) = box23072_14_gram38_run0 := by decide +kernel

private def box23072_14_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram38_run0.bind (run row23072Orientation.signs 9 0x40b1b4a0b49040b1b4a040b1b4a040b1b4a0))).map Grid.toRows)
private def box23072_14_gram38_run32 : Option (Grid 12) := box23072_14_gram38_run32Rows.map Grid.ofRows
private theorem box23072_14_gram38_run32_eq : (box23072_14_gram38_run0.bind (run row23072Orientation.signs 9 0x40b1b4a0b49040b1b4a040b1b4a040b1b4a0)) = box23072_14_gram38_run32 := by decide +kernel

private theorem box23072_14_gram38_run : box23072_14_gram36_right.bind (run row23072Orientation.signs 41 0x40b1b4a0b49040b1b4a040b1b4a040b1b4a0a0b3a132a861843084baa3b8a164805365b140b1a861435165b0a3b043b061b0b49064904390b960b46086b185b154b1a2b1a0b180b140b1b351b251b05161b0) = box23072_14_gram38_run32 :=
  run_from_eq row23072Orientation.signs 32 9 0x40b1b4a0b49040b1b4a040b1b4a040b1b4a0a0b3a132a861843084baa3b8a164805365b140b1a861435165b0a3b043b061b0b49064904390b960b46086b185b154b1a2b1a0b180b140b1b351b251b05161b0 box23072_14_gram38_run0_eq (box23072_14_gram38_run32_eq)

private def box23072_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram38_run32 0 0 0 5 (203958529519055) false).map Grid.toRows)
private def box23072_14_gram38_left : Option (Grid 12) := box23072_14_gram38_leftRows.map Grid.ofRows
private theorem box23072_14_gram38_left_eq : splitChild? row23072Orientation.signs box23072_14_gram38_run32 0 0 0 5 (203958529519055) false = box23072_14_gram38_left := by decide +kernel

private def box23072_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram38_run32 0 0 0 5 (203958529519055) true).map Grid.toRows)
private def box23072_14_gram38_right : Option (Grid 12) := box23072_14_gram38_rightRows.map Grid.ofRows
private theorem box23072_14_gram38_right_eq : splitChild? row23072Orientation.signs box23072_14_gram38_run32 0 0 0 5 (203958529519055) true = box23072_14_gram38_right := by decide +kernel

private def box23072_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram38_left.bind (run row23072Orientation.signs 32 0x53a773a57385a5b485b4a35454a3a5b184b154b1b481435184baa3b8a1b8a1b4815385b184b154b1b4a0b490b960b310a0b384538153605254b140b1b351b0515310))).map Grid.toRows)
private def box23072_14_gram39_run0 : Option (Grid 12) := box23072_14_gram39_run0Rows.map Grid.ofRows
private theorem box23072_14_gram39_run0_eq : (box23072_14_gram38_left.bind (run row23072Orientation.signs 32 0x53a773a57385a5b485b4a35454a3a5b184b154b1b481435184baa3b8a1b8a1b4815385b184b154b1b4a0b490b960b310a0b384538153605254b140b1b351b0515310)) = box23072_14_gram39_run0 := by decide +kernel

private def box23072_14_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram39_run0.bind (run row23072Orientation.signs 1 0x53a7))).map Grid.toRows)
private def box23072_14_gram39_run32 : Option (Grid 12) := box23072_14_gram39_run32Rows.map Grid.ofRows
private theorem box23072_14_gram39_run32_eq : (box23072_14_gram39_run0.bind (run row23072Orientation.signs 1 0x53a7)) = box23072_14_gram39_run32 := by decide +kernel

private theorem box23072_14_gram39_run : box23072_14_gram38_left.bind (run row23072Orientation.signs 33 0x53a773a57385a5b485b4a35454a3a5b184b154b1b481435184baa3b8a1b8a1b4815385b184b154b1b4a0b490b960b310a0b384538153605254b140b1b351b0515310) = box23072_14_gram39_run32 :=
  run_from_eq row23072Orientation.signs 32 1 0x53a773a57385a5b485b4a35454a3a5b184b154b1b481435184baa3b8a1b8a1b4815385b184b154b1b4a0b490b960b310a0b384538153605254b140b1b351b0515310 box23072_14_gram39_run0_eq (box23072_14_gram39_run32_eq)

def box23072_14_gram39 : Tree 12 := .close 33 0x53a773a57385a5b485b4a35454a3a5b184b154b1b481435184baa3b8a1b8a1b4815385b184b154b1b4a0b490b960b310a0b384538153605254b140b1b351b0515310
private theorem box23072_14_gram39_checked : box23072_14_gram39.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram38_left = true :=
  Tree.checkToFrom_close_eq box23072_14_gram39_run (by decide +kernel)

private def box23072_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram38_right.bind (run row23072Orientation.signs 26 0x853181baa1b8a1b481b48153a8b185b184b1b481b4a0b4908490b96084baa16498b3a0b38153805340b1b051b4a0b49064905310))).map Grid.toRows)
private def box23072_14_gram40_run0 : Option (Grid 12) := box23072_14_gram40_run0Rows.map Grid.ofRows
private theorem box23072_14_gram40_run0_eq : (box23072_14_gram38_right.bind (run row23072Orientation.signs 26 0x853181baa1b8a1b481b48153a8b185b184b1b481b4a0b4908490b96084baa16498b3a0b38153805340b1b051b4a0b49064905310)) = box23072_14_gram40_run0 := by decide +kernel

private theorem box23072_14_gram40_run : box23072_14_gram38_right.bind (run row23072Orientation.signs 26 0x853181baa1b8a1b481b48153a8b185b184b1b481b4a0b4908490b96084baa16498b3a0b38153805340b1b051b4a0b49064905310) = box23072_14_gram40_run0 :=
  box23072_14_gram40_run0_eq

def box23072_14_gram40 : Tree 12 := .close 26 0x853181baa1b8a1b481b48153a8b185b184b1b481b4a0b4908490b96084baa16498b3a0b38153805340b1b051b4a0b49064905310
private theorem box23072_14_gram40_checked : box23072_14_gram40.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram38_right = true :=
  Tree.checkToFrom_close_eq box23072_14_gram40_run (by decide +kernel)

def box23072_14_gram38 : Tree 12 := .split 41 0x40b1b4a0b49040b1b4a040b1b4a040b1b4a0a0b3a132a861843084baa3b8a164805365b140b1a861435165b0a3b043b061b0b49064904390b960b46086b185b154b1a2b1a0b180b140b1b351b251b05161b0 0 5 (203958529519055) box23072_14_gram39 box23072_14_gram40
private theorem box23072_14_gram38_checked : box23072_14_gram38.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram36_right = true :=
  Tree.checkToFrom_split_eq box23072_14_gram38_run box23072_14_gram38_left_eq box23072_14_gram38_right_eq box23072_14_gram39_checked box23072_14_gram40_checked

def box23072_14_gram36 : Tree 12 := .split 20 0x76a2a16464907120a19421537032a2b140b191b061b0b490b960b46032107385b251b05121505310 1 11 (88248378702519) box23072_14_gram37 box23072_14_gram38
private theorem box23072_14_gram36_checked : box23072_14_gram36.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram32_right = true :=
  Tree.checkToFrom_split_eq box23072_14_gram36_run box23072_14_gram36_left_eq box23072_14_gram36_right_eq box23072_14_gram37_checked box23072_14_gram38_checked

def box23072_14_gram32 : Tree 12 := .split 2 0xb960b051 0 5 (198587637295604) box23072_14_gram33 box23072_14_gram36
private theorem box23072_14_gram32_checked : box23072_14_gram32.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram28_right = true :=
  Tree.checkToFrom_split_eq box23072_14_gram32_run box23072_14_gram32_left_eq box23072_14_gram32_right_eq box23072_14_gram33_checked box23072_14_gram36_checked

def box23072_14_gram28 : Tree 12 := .split 1 0x7385 1 11 (82842013571264) box23072_14_gram29 box23072_14_gram32
private theorem box23072_14_gram28_checked : box23072_14_gram28.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box23072_14_gram28_run box23072_14_gram28_left_eq box23072_14_gram28_right_eq box23072_14_gram29_checked box23072_14_gram32_checked

def box23072_14_gram18 : Tree 12 := .split 1 0x61b5 0 5 (187845852848703) box23072_14_gram19 box23072_14_gram28
theorem box23072_14_gram18_checked : box23072_14_gram18.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box23072_14_gram18_run box23072_14_gram18_left_eq box23072_14_gram18_right_eq box23072_14_gram19_checked box23072_14_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
