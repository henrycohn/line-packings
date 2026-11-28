module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box06.Bounds

/-! # Gram checks for row 30493 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30493_6_gram80_run : box30493_6_gram66_right.bind (run row30493Orientation.signs 0 0x0) = box30493_6_gram66_right :=
  run_from_zero row30493Orientation.signs 0 box30493_6_gram66_right

private def box30493_6_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram66_right 0 0 2 3 (101574657136443) false).map Grid.toRows)
private def box30493_6_gram80_left : Option (Grid 12) := box30493_6_gram80_leftRows.map Grid.ofRows
private theorem box30493_6_gram80_left_eq : splitChild? row30493Orientation.signs box30493_6_gram66_right 0 0 2 3 (101574657136443) false = box30493_6_gram80_left := by decide +kernel

private def box30493_6_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram66_right 0 0 2 3 (101574657136443) true).map Grid.toRows)
private def box30493_6_gram80_right : Option (Grid 12) := box30493_6_gram80_rightRows.map Grid.ofRows
private theorem box30493_6_gram80_right_eq : splitChild? row30493Orientation.signs box30493_6_gram66_right 0 0 2 3 (101574657136443) true = box30493_6_gram80_right := by decide +kernel

private def box30493_6_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram80_left.bind (run row30493Orientation.signs 3 0x879298327032))).map Grid.toRows)
private def box30493_6_gram81_run0 : Option (Grid 12) := box30493_6_gram81_run0Rows.map Grid.ofRows
private theorem box30493_6_gram81_run0_eq : (box30493_6_gram80_left.bind (run row30493Orientation.signs 3 0x879298327032)) = box30493_6_gram81_run0 := by decide +kernel

private theorem box30493_6_gram81_run : box30493_6_gram80_left.bind (run row30493Orientation.signs 3 0x879298327032) = box30493_6_gram81_run0 :=
  box30493_6_gram81_run0_eq

private def box30493_6_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram81_run0 0 0 3 5 (-78285928836312) false).map Grid.toRows)
private def box30493_6_gram81_left : Option (Grid 12) := box30493_6_gram81_leftRows.map Grid.ofRows
private theorem box30493_6_gram81_left_eq : splitChild? row30493Orientation.signs box30493_6_gram81_run0 0 0 3 5 (-78285928836312) false = box30493_6_gram81_left := by decide +kernel

private def box30493_6_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram81_run0 0 0 3 5 (-78285928836312) true).map Grid.toRows)
private def box30493_6_gram81_right : Option (Grid 12) := box30493_6_gram81_rightRows.map Grid.ofRows
private theorem box30493_6_gram81_right_eq : splitChild? row30493Orientation.signs box30493_6_gram81_run0 0 0 3 5 (-78285928836312) true = box30493_6_gram81_right := by decide +kernel

private def box30493_6_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram81_left.bind (run row30493Orientation.signs 14 0xa5b32153a3b8b85381603120b37580738753b1532153605275325032))).map Grid.toRows)
private def box30493_6_gram82_run0 : Option (Grid 12) := box30493_6_gram82_run0Rows.map Grid.ofRows
private theorem box30493_6_gram82_run0_eq : (box30493_6_gram81_left.bind (run row30493Orientation.signs 14 0xa5b32153a3b8b85381603120b37580738753b1532153605275325032)) = box30493_6_gram82_run0 := by decide +kernel

private theorem box30493_6_gram82_run : box30493_6_gram81_left.bind (run row30493Orientation.signs 14 0xa5b32153a3b8b85381603120b37580738753b1532153605275325032) = box30493_6_gram82_run0 :=
  box30493_6_gram82_run0_eq

private def box30493_6_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram82_run0 0 0 2 3 (95752475061410) false).map Grid.toRows)
private def box30493_6_gram82_left : Option (Grid 12) := box30493_6_gram82_leftRows.map Grid.ofRows
private theorem box30493_6_gram82_left_eq : splitChild? row30493Orientation.signs box30493_6_gram82_run0 0 0 2 3 (95752475061410) false = box30493_6_gram82_left := by decide +kernel

private def box30493_6_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram82_run0 0 0 2 3 (95752475061410) true).map Grid.toRows)
private def box30493_6_gram82_right : Option (Grid 12) := box30493_6_gram82_rightRows.map Grid.ofRows
private theorem box30493_6_gram82_right_eq : splitChild? row30493Orientation.signs box30493_6_gram82_run0 0 0 2 3 (95752475061410) true = box30493_6_gram82_right := by decide +kernel

private def box30493_6_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram82_left.bind (run row30493Orientation.signs 32 0xb0a880a6b075b583a061a6b0b8a0b860b560a0b8b0a8a061a6b0b8a0a076a761a061a6b07120a083a0414031a1b33120a3b876324051a680b860b16076502150b375b0758073865363526052753270325032))).map Grid.toRows)
private def box30493_6_gram83_run0 : Option (Grid 12) := box30493_6_gram83_run0Rows.map Grid.ofRows
private theorem box30493_6_gram83_run0_eq : (box30493_6_gram82_left.bind (run row30493Orientation.signs 32 0xb0a880a6b075b583a061a6b0b8a0b860b560a0b8b0a8a061a6b0b8a0a076a761a061a6b07120a083a0414031a1b33120a3b876324051a680b860b16076502150b375b0758073865363526052753270325032)) = box30493_6_gram83_run0 := by decide +kernel

private def box30493_6_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram83_run0.bind (run row30493Orientation.signs 9 0xb0a880a6b075b583a061a6b0b8a0b860b560))).map Grid.toRows)
private def box30493_6_gram83_run32 : Option (Grid 12) := box30493_6_gram83_run32Rows.map Grid.ofRows
private theorem box30493_6_gram83_run32_eq : (box30493_6_gram83_run0.bind (run row30493Orientation.signs 9 0xb0a880a6b075b583a061a6b0b8a0b860b560)) = box30493_6_gram83_run32 := by decide +kernel

private theorem box30493_6_gram83_run : box30493_6_gram82_left.bind (run row30493Orientation.signs 41 0xb0a880a6b075b583a061a6b0b8a0b860b560a0b8b0a8a061a6b0b8a0a076a761a061a6b07120a083a0414031a1b33120a3b876324051a680b860b16076502150b375b0758073865363526052753270325032) = box30493_6_gram83_run32 :=
  run_from_eq row30493Orientation.signs 32 9 0xb0a880a6b075b583a061a6b0b8a0b860b560a0b8b0a8a061a6b0b8a0a076a761a061a6b07120a083a0414031a1b33120a3b876324051a680b860b16076502150b375b0758073865363526052753270325032 box30493_6_gram83_run0_eq (box30493_6_gram83_run32_eq)

def box30493_6_gram83 : Tree 12 := .close 41 0xb0a880a6b075b583a061a6b0b8a0b860b560a0b8b0a8a061a6b0b8a0a076a761a061a6b07120a083a0414031a1b33120a3b876324051a680b860b16076502150b375b0758073865363526052753270325032
private theorem box30493_6_gram83_checked : box30493_6_gram83.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram82_left = true :=
  Tree.checkToFrom_close_eq box30493_6_gram83_run (by decide +kernel)

private def box30493_6_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram82_right.bind (run row30493Orientation.signs 32 0xb8a0b860b0a8a086a061a6b0a076a0636153a761a061a6b071203120a3b8a7b3a083b85361532153a0414031a6803120a3b8a1b37632b860b160765021503120a3b8a185b375b0758073865381532153635260527532703250323120))).map Grid.toRows)
private def box30493_6_gram84_run0 : Option (Grid 12) := box30493_6_gram84_run0Rows.map Grid.ofRows
private theorem box30493_6_gram84_run0_eq : (box30493_6_gram82_right.bind (run row30493Orientation.signs 32 0xb8a0b860b0a8a086a061a6b0a076a0636153a761a061a6b071203120a3b8a7b3a083b85361532153a0414031a6803120a3b8a1b37632b860b160765021503120a3b8a185b375b0758073865381532153635260527532703250323120)) = box30493_6_gram84_run0 := by decide +kernel

private def box30493_6_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram84_run0.bind (run row30493Orientation.signs 14 0xb8a0b860b0a8a086a061a6b0a076a0636153a761a061a6b071203120))).map Grid.toRows)
private def box30493_6_gram84_run32 : Option (Grid 12) := box30493_6_gram84_run32Rows.map Grid.ofRows
private theorem box30493_6_gram84_run32_eq : (box30493_6_gram84_run0.bind (run row30493Orientation.signs 14 0xb8a0b860b0a8a086a061a6b0a076a0636153a761a061a6b071203120)) = box30493_6_gram84_run32 := by decide +kernel

private theorem box30493_6_gram84_run : box30493_6_gram82_right.bind (run row30493Orientation.signs 46 0xb8a0b860b0a8a086a061a6b0a076a0636153a761a061a6b071203120a3b8a7b3a083b85361532153a0414031a6803120a3b8a1b37632b860b160765021503120a3b8a185b375b0758073865381532153635260527532703250323120) = box30493_6_gram84_run32 :=
  run_from_eq row30493Orientation.signs 32 14 0xb8a0b860b0a8a086a061a6b0a076a0636153a761a061a6b071203120a3b8a7b3a083b85361532153a0414031a6803120a3b8a1b37632b860b160765021503120a3b8a185b375b0758073865381532153635260527532703250323120 box30493_6_gram84_run0_eq (box30493_6_gram84_run32_eq)

def box30493_6_gram84 : Tree 12 := .close 46 0xb8a0b860b0a8a086a061a6b0a076a0636153a761a061a6b071203120a3b8a7b3a083b85361532153a0414031a6803120a3b8a1b37632b860b160765021503120a3b8a185b375b0758073865381532153635260527532703250323120
private theorem box30493_6_gram84_checked : box30493_6_gram84.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram82_right = true :=
  Tree.checkToFrom_close_eq box30493_6_gram84_run (by decide +kernel)

def box30493_6_gram82 : Tree 12 := .split 14 0xa5b32153a3b8b85381603120b37580738753b1532153605275325032 2 3 (95752475061410) box30493_6_gram83 box30493_6_gram84
private theorem box30493_6_gram82_checked : box30493_6_gram82.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram81_left = true :=
  Tree.checkToFrom_split_eq box30493_6_gram82_run box30493_6_gram82_left_eq box30493_6_gram82_right_eq box30493_6_gram83_checked box30493_6_gram84_checked

private def box30493_6_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram81_right.bind (run row30493Orientation.signs 8 0xa3b8b85340513120b375215375325032))).map Grid.toRows)
private def box30493_6_gram85_run0 : Option (Grid 12) := box30493_6_gram85_run0Rows.map Grid.ofRows
private theorem box30493_6_gram85_run0_eq : (box30493_6_gram81_right.bind (run row30493Orientation.signs 8 0xa3b8b85340513120b375215375325032)) = box30493_6_gram85_run0 := by decide +kernel

private theorem box30493_6_gram85_run : box30493_6_gram81_right.bind (run row30493Orientation.signs 8 0xa3b8b85340513120b375215375325032) = box30493_6_gram85_run0 :=
  box30493_6_gram85_run0_eq

private def box30493_6_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram85_run0 0 0 3 5 (-72463746761279) false).map Grid.toRows)
private def box30493_6_gram85_left : Option (Grid 12) := box30493_6_gram85_leftRows.map Grid.ofRows
private theorem box30493_6_gram85_left_eq : splitChild? row30493Orientation.signs box30493_6_gram85_run0 0 0 3 5 (-72463746761279) false = box30493_6_gram85_left := by decide +kernel

private def box30493_6_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram85_run0 0 0 3 5 (-72463746761279) true).map Grid.toRows)
private def box30493_6_gram85_right : Option (Grid 12) := box30493_6_gram85_rightRows.map Grid.ofRows
private theorem box30493_6_gram85_right_eq : splitChild? row30493Orientation.signs box30493_6_gram85_run0 0 0 3 5 (-72463746761279) true = box30493_6_gram85_right := by decide +kernel

private def box30493_6_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram85_left.bind (run row30493Orientation.signs 32 0xb961b941b1809180b8608160b81081bab0a891b690b6b0a66185b175b1a491a4b4534392a9824382a9425471a061a941a6b086b0b8a0a680a280b860a16074505410421074ba40baa0b8b0a8a2b7b496a761a061a6b0b8a0641040b8a061a6b0b8a0b48084bab496a083a051a6808160812071206410a3b8a5b79286a1859175a7b3a5b3b953b8539853815361532153b0724031812071203120a3b8b375b07580739563b853875386537653b253825342537153215363526052953275325032))).map Grid.toRows)
private def box30493_6_gram86_run0 : Option (Grid 12) := box30493_6_gram86_run0Rows.map Grid.ofRows
private theorem box30493_6_gram86_run0_eq : (box30493_6_gram85_left.bind (run row30493Orientation.signs 32 0xb961b941b1809180b8608160b81081bab0a891b690b6b0a66185b175b1a491a4b4534392a9824382a9425471a061a941a6b086b0b8a0a680a280b860a16074505410421074ba40baa0b8b0a8a2b7b496a761a061a6b0b8a0641040b8a061a6b0b8a0b48084bab496a083a051a6808160812071206410a3b8a5b79286a1859175a7b3a5b3b953b8539853815361532153b0724031812071203120a3b8b375b07580739563b853875386537653b253825342537153215363526052953275325032)) = box30493_6_gram86_run0 := by decide +kernel

private def box30493_6_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram86_run0.bind (run row30493Orientation.signs 32 0xb961b941b1809180b8608160b81081bab0a891b690b6b0a66185b175b1a491a4b4534392a9824382a9425471a061a941a6b086b0b8a0a680a280b860a16074505410421074ba40baa0b8b0a8a2b7b496a761a061a6b0b8a0641040b8a061a6b0b8a0b48084bab496a083a051a6808160812071206410a3b8a5b79286a1859175))).map Grid.toRows)
private def box30493_6_gram86_run32 : Option (Grid 12) := box30493_6_gram86_run32Rows.map Grid.ofRows
private theorem box30493_6_gram86_run32_eq : (box30493_6_gram86_run0.bind (run row30493Orientation.signs 32 0xb961b941b1809180b8608160b81081bab0a891b690b6b0a66185b175b1a491a4b4534392a9824382a9425471a061a941a6b086b0b8a0a680a280b860a16074505410421074ba40baa0b8b0a8a2b7b496a761a061a6b0b8a0641040b8a061a6b0b8a0b48084bab496a083a051a6808160812071206410a3b8a5b79286a1859175)) = box30493_6_gram86_run32 := by decide +kernel

private def box30493_6_gram86_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram86_run32.bind (run row30493Orientation.signs 32 0xb961b941b1809180b8608160b81081bab0a891b690b6b0a66185b175b1a491a4b4534392a9824382a9425471a061a941a6b086b0b8a0a680a280b860a1607450))).map Grid.toRows)
private def box30493_6_gram86_run64 : Option (Grid 12) := box30493_6_gram86_run64Rows.map Grid.ofRows
private theorem box30493_6_gram86_run64_eq : (box30493_6_gram86_run32.bind (run row30493Orientation.signs 32 0xb961b941b1809180b8608160b81081bab0a891b690b6b0a66185b175b1a491a4b4534392a9824382a9425471a061a941a6b086b0b8a0a680a280b860a1607450)) = box30493_6_gram86_run64 := by decide +kernel

private theorem box30493_6_gram86_run : box30493_6_gram85_left.bind (run row30493Orientation.signs 96 0xb961b941b1809180b8608160b81081bab0a891b690b6b0a66185b175b1a491a4b4534392a9824382a9425471a061a941a6b086b0b8a0a680a280b860a16074505410421074ba40baa0b8b0a8a2b7b496a761a061a6b0b8a0641040b8a061a6b0b8a0b48084bab496a083a051a6808160812071206410a3b8a5b79286a1859175a7b3a5b3b953b8539853815361532153b0724031812071203120a3b8b375b07580739563b853875386537653b253825342537153215363526052953275325032) = box30493_6_gram86_run64 :=
  run_from_eq row30493Orientation.signs 32 64 0xb961b941b1809180b8608160b81081bab0a891b690b6b0a66185b175b1a491a4b4534392a9824382a9425471a061a941a6b086b0b8a0a680a280b860a16074505410421074ba40baa0b8b0a8a2b7b496a761a061a6b0b8a0641040b8a061a6b0b8a0b48084bab496a083a051a6808160812071206410a3b8a5b79286a1859175a7b3a5b3b953b8539853815361532153b0724031812071203120a3b8b375b07580739563b853875386537653b253825342537153215363526052953275325032 box30493_6_gram86_run0_eq (run_from_eq row30493Orientation.signs 32 32 0xb961b941b1809180b8608160b81081bab0a891b690b6b0a66185b175b1a491a4b4534392a9824382a9425471a061a941a6b086b0b8a0a680a280b860a16074505410421074ba40baa0b8b0a8a2b7b496a761a061a6b0b8a0641040b8a061a6b0b8a0b48084bab496a083a051a6808160812071206410a3b8a5b79286a1859175 box30493_6_gram86_run32_eq (box30493_6_gram86_run64_eq))

def box30493_6_gram86 : Tree 12 := .close 96 0xb961b941b1809180b8608160b81081bab0a891b690b6b0a66185b175b1a491a4b4534392a9824382a9425471a061a941a6b086b0b8a0a680a280b860a16074505410421074ba40baa0b8b0a8a2b7b496a761a061a6b0b8a0641040b8a061a6b0b8a0b48084bab496a083a051a6808160812071206410a3b8a5b79286a1859175a7b3a5b3b953b8539853815361532153b0724031812071203120a3b8b375b07580739563b853875386537653b253825342537153215363526052953275325032
private theorem box30493_6_gram86_checked : box30493_6_gram86.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram85_left = true :=
  Tree.checkToFrom_close_eq box30493_6_gram86_run (by decide +kernel)

private def box30493_6_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram85_right.bind (run row30493Orientation.signs 32 0xa184a16464938492439298424281a6b0a68042802180a1608160641084ba43ba81ba40baa3b8a0b8b0a8b4969286a1856185b375b075b1a4a5b3b583b1538492a382a061a6b086b0b8a0a280b86031206410421040baa3b8a0b8b0a8618542532153b481a061a6b0b8a0816081203120b0a8b496a0766185b194a6b3a2b3b15321538492a761a061a051816031206410a3b892b6a18561859175a6b3a5b39783b953b8539853b2537153215340514031a6808160812071203120a3b8b375b0757683a08380739563b063b8538753865376538253615321536352605275325032))).map Grid.toRows)
private def box30493_6_gram87_run0 : Option (Grid 12) := box30493_6_gram87_run0Rows.map Grid.ofRows
private theorem box30493_6_gram87_run0_eq : (box30493_6_gram85_right.bind (run row30493Orientation.signs 32 0xa184a16464938492439298424281a6b0a68042802180a1608160641084ba43ba81ba40baa3b8a0b8b0a8b4969286a1856185b375b075b1a4a5b3b583b1538492a382a061a6b086b0b8a0a280b86031206410421040baa3b8a0b8b0a8618542532153b481a061a6b0b8a0816081203120b0a8b496a0766185b194a6b3a2b3b15321538492a761a061a051816031206410a3b892b6a18561859175a6b3a5b39783b953b8539853b2537153215340514031a6808160812071203120a3b8b375b0757683a08380739563b063b8538753865376538253615321536352605275325032)) = box30493_6_gram87_run0 := by decide +kernel

private def box30493_6_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram87_run0.bind (run row30493Orientation.signs 32 0xa184a16464938492439298424281a6b0a68042802180a1608160641084ba43ba81ba40baa3b8a0b8b0a8b4969286a1856185b375b075b1a4a5b3b583b1538492a382a061a6b086b0b8a0a280b86031206410421040baa3b8a0b8b0a8618542532153b481a061a6b0b8a0816081203120b0a8b496a0766185b194a6b3a2b3b15321538492a761a061a051816031206410a3b892b6a18561859175a6b3a5b39783))).map Grid.toRows)
private def box30493_6_gram87_run32 : Option (Grid 12) := box30493_6_gram87_run32Rows.map Grid.ofRows
private theorem box30493_6_gram87_run32_eq : (box30493_6_gram87_run0.bind (run row30493Orientation.signs 32 0xa184a16464938492439298424281a6b0a68042802180a1608160641084ba43ba81ba40baa3b8a0b8b0a8b4969286a1856185b375b075b1a4a5b3b583b1538492a382a061a6b086b0b8a0a280b86031206410421040baa3b8a0b8b0a8618542532153b481a061a6b0b8a0816081203120b0a8b496a0766185b194a6b3a2b3b15321538492a761a061a051816031206410a3b892b6a18561859175a6b3a5b39783)) = box30493_6_gram87_run32 := by decide +kernel

private def box30493_6_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram87_run32.bind (run row30493Orientation.signs 32 0xa184a16464938492439298424281a6b0a68042802180a1608160641084ba43ba81ba40baa3b8a0b8b0a8b4969286a1856185b375b075b1a4a5b3b583b1538492a382a061a6b086b0b8a0a280b86031206410421040baa3b8a0b8b0a861854253))).map Grid.toRows)
private def box30493_6_gram87_run64 : Option (Grid 12) := box30493_6_gram87_run64Rows.map Grid.ofRows
private theorem box30493_6_gram87_run64_eq : (box30493_6_gram87_run32.bind (run row30493Orientation.signs 32 0xa184a16464938492439298424281a6b0a68042802180a1608160641084ba43ba81ba40baa3b8a0b8b0a8b4969286a1856185b375b075b1a4a5b3b583b1538492a382a061a6b086b0b8a0a280b86031206410421040baa3b8a0b8b0a861854253)) = box30493_6_gram87_run64 := by decide +kernel

private def box30493_6_gram87_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram87_run64.bind (run row30493Orientation.signs 16 0xa184a16464938492439298424281a6b0a68042802180a1608160641084ba43ba))).map Grid.toRows)
private def box30493_6_gram87_run96 : Option (Grid 12) := box30493_6_gram87_run96Rows.map Grid.ofRows
private theorem box30493_6_gram87_run96_eq : (box30493_6_gram87_run64.bind (run row30493Orientation.signs 16 0xa184a16464938492439298424281a6b0a68042802180a1608160641084ba43ba)) = box30493_6_gram87_run96 := by decide +kernel

private theorem box30493_6_gram87_run : box30493_6_gram85_right.bind (run row30493Orientation.signs 112 0xa184a16464938492439298424281a6b0a68042802180a1608160641084ba43ba81ba40baa3b8a0b8b0a8b4969286a1856185b375b075b1a4a5b3b583b1538492a382a061a6b086b0b8a0a280b86031206410421040baa3b8a0b8b0a8618542532153b481a061a6b0b8a0816081203120b0a8b496a0766185b194a6b3a2b3b15321538492a761a061a051816031206410a3b892b6a18561859175a6b3a5b39783b953b8539853b2537153215340514031a6808160812071203120a3b8b375b0757683a08380739563b063b8538753865376538253615321536352605275325032) = box30493_6_gram87_run96 :=
  run_from_eq row30493Orientation.signs 32 80 0xa184a16464938492439298424281a6b0a68042802180a1608160641084ba43ba81ba40baa3b8a0b8b0a8b4969286a1856185b375b075b1a4a5b3b583b1538492a382a061a6b086b0b8a0a280b86031206410421040baa3b8a0b8b0a8618542532153b481a061a6b0b8a0816081203120b0a8b496a0766185b194a6b3a2b3b15321538492a761a061a051816031206410a3b892b6a18561859175a6b3a5b39783b953b8539853b2537153215340514031a6808160812071203120a3b8b375b0757683a08380739563b063b8538753865376538253615321536352605275325032 box30493_6_gram87_run0_eq (run_from_eq row30493Orientation.signs 32 48 0xa184a16464938492439298424281a6b0a68042802180a1608160641084ba43ba81ba40baa3b8a0b8b0a8b4969286a1856185b375b075b1a4a5b3b583b1538492a382a061a6b086b0b8a0a280b86031206410421040baa3b8a0b8b0a8618542532153b481a061a6b0b8a0816081203120b0a8b496a0766185b194a6b3a2b3b15321538492a761a061a051816031206410a3b892b6a18561859175a6b3a5b39783 box30493_6_gram87_run32_eq (run_from_eq row30493Orientation.signs 32 16 0xa184a16464938492439298424281a6b0a68042802180a1608160641084ba43ba81ba40baa3b8a0b8b0a8b4969286a1856185b375b075b1a4a5b3b583b1538492a382a061a6b086b0b8a0a280b86031206410421040baa3b8a0b8b0a861854253 box30493_6_gram87_run64_eq (box30493_6_gram87_run96_eq)))

def box30493_6_gram87 : Tree 12 := .close 112 0xa184a16464938492439298424281a6b0a68042802180a1608160641084ba43ba81ba40baa3b8a0b8b0a8b4969286a1856185b375b075b1a4a5b3b583b1538492a382a061a6b086b0b8a0a280b86031206410421040baa3b8a0b8b0a8618542532153b481a061a6b0b8a0816081203120b0a8b496a0766185b194a6b3a2b3b15321538492a761a061a051816031206410a3b892b6a18561859175a6b3a5b39783b953b8539853b2537153215340514031a6808160812071203120a3b8b375b0757683a08380739563b063b8538753865376538253615321536352605275325032
private theorem box30493_6_gram87_checked : box30493_6_gram87.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram85_right = true :=
  Tree.checkToFrom_close_eq box30493_6_gram87_run (by decide +kernel)

def box30493_6_gram85 : Tree 12 := .split 8 0xa3b8b85340513120b375215375325032 3 5 (-72463746761279) box30493_6_gram86 box30493_6_gram87
private theorem box30493_6_gram85_checked : box30493_6_gram85.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram81_right = true :=
  Tree.checkToFrom_split_eq box30493_6_gram85_run box30493_6_gram85_left_eq box30493_6_gram85_right_eq box30493_6_gram86_checked box30493_6_gram87_checked

def box30493_6_gram81 : Tree 12 := .split 3 0x879298327032 3 5 (-78285928836312) box30493_6_gram82 box30493_6_gram85
private theorem box30493_6_gram81_checked : box30493_6_gram81.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram80_left = true :=
  Tree.checkToFrom_split_eq box30493_6_gram81_run box30493_6_gram81_left_eq box30493_6_gram81_right_eq box30493_6_gram82_checked box30493_6_gram85_checked

private def box30493_6_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram80_right.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_6_gram88_run0 : Option (Grid 12) := box30493_6_gram88_run0Rows.map Grid.ofRows
private theorem box30493_6_gram88_run0_eq : (box30493_6_gram80_right.bind (run row30493Orientation.signs 1 0x7032)) = box30493_6_gram88_run0 := by decide +kernel

private theorem box30493_6_gram88_run : box30493_6_gram80_right.bind (run row30493Orientation.signs 1 0x7032) = box30493_6_gram88_run0 :=
  box30493_6_gram88_run0_eq

private def box30493_6_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram88_run0 0 0 3 5 (-78285928836312) false).map Grid.toRows)
private def box30493_6_gram88_left : Option (Grid 12) := box30493_6_gram88_leftRows.map Grid.ofRows
private theorem box30493_6_gram88_left_eq : splitChild? row30493Orientation.signs box30493_6_gram88_run0 0 0 3 5 (-78285928836312) false = box30493_6_gram88_left := by decide +kernel

private def box30493_6_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram88_run0 0 0 3 5 (-78285928836312) true).map Grid.toRows)
private def box30493_6_gram88_right : Option (Grid 12) := box30493_6_gram88_rightRows.map Grid.ofRows
private theorem box30493_6_gram88_right_eq : splitChild? row30493Orientation.signs box30493_6_gram88_run0 0 0 3 5 (-78285928836312) true = box30493_6_gram88_right := by decide +kernel

private def box30493_6_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram88_left.bind (run row30493Orientation.signs 2 0x8720b153))).map Grid.toRows)
private def box30493_6_gram89_run0 : Option (Grid 12) := box30493_6_gram89_run0Rows.map Grid.ofRows
private theorem box30493_6_gram89_run0_eq : (box30493_6_gram88_left.bind (run row30493Orientation.signs 2 0x8720b153)) = box30493_6_gram89_run0 := by decide +kernel

private theorem box30493_6_gram89_run : box30493_6_gram88_left.bind (run row30493Orientation.signs 2 0x8720b153) = box30493_6_gram89_run0 :=
  box30493_6_gram89_run0_eq

private def box30493_6_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram89_run0 0 0 2 3 (107396839211476) false).map Grid.toRows)
private def box30493_6_gram89_left : Option (Grid 12) := box30493_6_gram89_leftRows.map Grid.ofRows
private theorem box30493_6_gram89_left_eq : splitChild? row30493Orientation.signs box30493_6_gram89_run0 0 0 2 3 (107396839211476) false = box30493_6_gram89_left := by decide +kernel

private def box30493_6_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram89_run0 0 0 2 3 (107396839211476) true).map Grid.toRows)
private def box30493_6_gram89_right : Option (Grid 12) := box30493_6_gram89_rightRows.map Grid.ofRows
private theorem box30493_6_gram89_right_eq : splitChild? row30493Orientation.signs box30493_6_gram89_run0 0 0 2 3 (107396839211476) true = box30493_6_gram89_right := by decide +kernel

private def box30493_6_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram89_left.bind (run row30493Orientation.signs 32 0xb8a0b8608650b0a8a086a061a6b0b860a063a0414031a6b0a6803120a3b8b075a1b3a08380732153b8a0b860b560b1608650a0414031b075a1b3a08387203120a3b8a185b375a5b380732153b860b560b1608160865087203120a3b88073b853215360727632b375b0757683875386536352753270325032))).map Grid.toRows)
private def box30493_6_gram90_run0 : Option (Grid 12) := box30493_6_gram90_run0Rows.map Grid.ofRows
private theorem box30493_6_gram90_run0_eq : (box30493_6_gram89_left.bind (run row30493Orientation.signs 32 0xb8a0b8608650b0a8a086a061a6b0b860a063a0414031a6b0a6803120a3b8b075a1b3a08380732153b8a0b860b560b1608650a0414031b075a1b3a08387203120a3b8a185b375a5b380732153b860b560b1608160865087203120a3b88073b853215360727632b375b0757683875386536352753270325032)) = box30493_6_gram90_run0 := by decide +kernel

private def box30493_6_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram90_run0.bind (run row30493Orientation.signs 28 0xb8a0b8608650b0a8a086a061a6b0b860a063a0414031a6b0a6803120a3b8b075a1b3a08380732153b8a0b860b560b1608650a0414031b075))).map Grid.toRows)
private def box30493_6_gram90_run32 : Option (Grid 12) := box30493_6_gram90_run32Rows.map Grid.ofRows
private theorem box30493_6_gram90_run32_eq : (box30493_6_gram90_run0.bind (run row30493Orientation.signs 28 0xb8a0b8608650b0a8a086a061a6b0b860a063a0414031a6b0a6803120a3b8b075a1b3a08380732153b8a0b860b560b1608650a0414031b075)) = box30493_6_gram90_run32 := by decide +kernel

private theorem box30493_6_gram90_run : box30493_6_gram89_left.bind (run row30493Orientation.signs 60 0xb8a0b8608650b0a8a086a061a6b0b860a063a0414031a6b0a6803120a3b8b075a1b3a08380732153b8a0b860b560b1608650a0414031b075a1b3a08387203120a3b8a185b375a5b380732153b860b560b1608160865087203120a3b88073b853215360727632b375b0757683875386536352753270325032) = box30493_6_gram90_run32 :=
  run_from_eq row30493Orientation.signs 32 28 0xb8a0b8608650b0a8a086a061a6b0b860a063a0414031a6b0a6803120a3b8b075a1b3a08380732153b8a0b860b560b1608650a0414031b075a1b3a08387203120a3b8a185b375a5b380732153b860b560b1608160865087203120a3b88073b853215360727632b375b0757683875386536352753270325032 box30493_6_gram90_run0_eq (box30493_6_gram90_run32_eq)

def box30493_6_gram90 : Tree 12 := .close 60 0xb8a0b8608650b0a8a086a061a6b0b860a063a0414031a6b0a6803120a3b8b075a1b3a08380732153b8a0b860b560b1608650a0414031b075a1b3a08387203120a3b8a185b375a5b380732153b860b560b1608160865087203120a3b88073b853215360727632b375b0757683875386536352753270325032
private theorem box30493_6_gram90_checked : box30493_6_gram90.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram89_left = true :=
  Tree.checkToFrom_close_eq box30493_6_gram90_run (by decide +kernel)

private def box30493_6_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram89_right.bind (run row30493Orientation.signs 32 0x81baa185a5b3b563b163b8536153637276b1a3b1b371b361b53161b0b1a4a1b38173b480b860872084baa3b8b496b975b375b075a1849783b8539853849295714231b860b560b1608160865064104210b3759175b0758273807387536072756276325032403176508720712031208073507387532153635298329532753270322130))).map Grid.toRows)
private def box30493_6_gram91_run0 : Option (Grid 12) := box30493_6_gram91_run0Rows.map Grid.ofRows
private theorem box30493_6_gram91_run0_eq : (box30493_6_gram89_right.bind (run row30493Orientation.signs 32 0x81baa185a5b3b563b163b8536153637276b1a3b1b371b361b53161b0b1a4a1b38173b480b860872084baa3b8b496b975b375b075a1849783b8539853849295714231b860b560b1608160865064104210b3759175b0758273807387536072756276325032403176508720712031208073507387532153635298329532753270322130)) = box30493_6_gram91_run0 := by decide +kernel

private def box30493_6_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram91_run0.bind (run row30493Orientation.signs 32 0x81baa185a5b3b563b163b8536153637276b1a3b1b371b361b53161b0b1a4a1b38173b480b860872084baa3b8b496b975b375b075a1849783b8539853849295714231))).map Grid.toRows)
private def box30493_6_gram91_run32 : Option (Grid 12) := box30493_6_gram91_run32Rows.map Grid.ofRows
private theorem box30493_6_gram91_run32_eq : (box30493_6_gram91_run0.bind (run row30493Orientation.signs 32 0x81baa185a5b3b563b163b8536153637276b1a3b1b371b361b53161b0b1a4a1b38173b480b860872084baa3b8b496b975b375b075a1849783b8539853849295714231)) = box30493_6_gram91_run32 := by decide +kernel

private def box30493_6_gram91_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram91_run32.bind (run row30493Orientation.signs 1 0x81ba))).map Grid.toRows)
private def box30493_6_gram91_run64 : Option (Grid 12) := box30493_6_gram91_run64Rows.map Grid.ofRows
private theorem box30493_6_gram91_run64_eq : (box30493_6_gram91_run32.bind (run row30493Orientation.signs 1 0x81ba)) = box30493_6_gram91_run64 := by decide +kernel

private theorem box30493_6_gram91_run : box30493_6_gram89_right.bind (run row30493Orientation.signs 65 0x81baa185a5b3b563b163b8536153637276b1a3b1b371b361b53161b0b1a4a1b38173b480b860872084baa3b8b496b975b375b075a1849783b8539853849295714231b860b560b1608160865064104210b3759175b0758273807387536072756276325032403176508720712031208073507387532153635298329532753270322130) = box30493_6_gram91_run64 :=
  run_from_eq row30493Orientation.signs 32 33 0x81baa185a5b3b563b163b8536153637276b1a3b1b371b361b53161b0b1a4a1b38173b480b860872084baa3b8b496b975b375b075a1849783b8539853849295714231b860b560b1608160865064104210b3759175b0758273807387536072756276325032403176508720712031208073507387532153635298329532753270322130 box30493_6_gram91_run0_eq (run_from_eq row30493Orientation.signs 32 1 0x81baa185a5b3b563b163b8536153637276b1a3b1b371b361b53161b0b1a4a1b38173b480b860872084baa3b8b496b975b375b075a1849783b8539853849295714231 box30493_6_gram91_run32_eq (box30493_6_gram91_run64_eq))

def box30493_6_gram91 : Tree 12 := .close 65 0x81baa185a5b3b563b163b8536153637276b1a3b1b371b361b53161b0b1a4a1b38173b480b860872084baa3b8b496b975b375b075a1849783b8539853849295714231b860b560b1608160865064104210b3759175b0758273807387536072756276325032403176508720712031208073507387532153635298329532753270322130
private theorem box30493_6_gram91_checked : box30493_6_gram91.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram89_right = true :=
  Tree.checkToFrom_close_eq box30493_6_gram91_run (by decide +kernel)

def box30493_6_gram89 : Tree 12 := .split 2 0x8720b153 2 3 (107396839211476) box30493_6_gram90 box30493_6_gram91
private theorem box30493_6_gram89_checked : box30493_6_gram89.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram88_left = true :=
  Tree.checkToFrom_split_eq box30493_6_gram89_run box30493_6_gram89_left_eq box30493_6_gram89_right_eq box30493_6_gram90_checked box30493_6_gram91_checked

private def box30493_6_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram88_right.bind (run row30493Orientation.signs 19 0xa041a1b3a185a7b3a5b3b153815321534031872081203120a3b8b85321533120b37582537532))).map Grid.toRows)
private def box30493_6_gram92_run0 : Option (Grid 12) := box30493_6_gram92_run0Rows.map Grid.ofRows
private theorem box30493_6_gram92_run0_eq : (box30493_6_gram88_right.bind (run row30493Orientation.signs 19 0xa041a1b3a185a7b3a5b3b153815321534031872081203120a3b8b85321533120b37582537532)) = box30493_6_gram92_run0 := by decide +kernel

private theorem box30493_6_gram92_run : box30493_6_gram88_right.bind (run row30493Orientation.signs 19 0xa041a1b3a185a7b3a5b3b153815321534031872081203120a3b8b85321533120b37582537532) = box30493_6_gram92_run0 :=
  box30493_6_gram92_run0_eq

private def box30493_6_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram92_run0 0 0 2 3 (107396839211476) false).map Grid.toRows)
private def box30493_6_gram92_left : Option (Grid 12) := box30493_6_gram92_leftRows.map Grid.ofRows
private theorem box30493_6_gram92_left_eq : splitChild? row30493Orientation.signs box30493_6_gram92_run0 0 0 2 3 (107396839211476) false = box30493_6_gram92_left := by decide +kernel

private def box30493_6_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram92_run0 0 0 2 3 (107396839211476) true).map Grid.toRows)
private def box30493_6_gram92_right : Option (Grid 12) := box30493_6_gram92_rightRows.map Grid.ofRows
private theorem box30493_6_gram92_right_eq : splitChild? row30493Orientation.signs box30493_6_gram92_run0 0 0 2 3 (107396839211476) true = box30493_6_gram92_right := by decide +kernel

private def box30493_6_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram92_left.bind (run row30493Orientation.signs 31 0xb0a8a061a6b0b860b0a8a087a0768073b8537632a761a061a6b0a68087207120b375b0757683a08380738753865376536153215363526052753270325032))).map Grid.toRows)
private def box30493_6_gram93_run0 : Option (Grid 12) := box30493_6_gram93_run0Rows.map Grid.ofRows
private theorem box30493_6_gram93_run0_eq : (box30493_6_gram92_left.bind (run row30493Orientation.signs 31 0xb0a8a061a6b0b860b0a8a087a0768073b8537632a761a061a6b0a68087207120b375b0757683a08380738753865376536153215363526052753270325032)) = box30493_6_gram93_run0 := by decide +kernel

private theorem box30493_6_gram93_run : box30493_6_gram92_left.bind (run row30493Orientation.signs 31 0xb0a8a061a6b0b860b0a8a087a0768073b8537632a761a061a6b0a68087207120b375b0757683a08380738753865376536153215363526052753270325032) = box30493_6_gram93_run0 :=
  box30493_6_gram93_run0_eq

def box30493_6_gram93 : Tree 12 := .close 31 0xb0a8a061a6b0b860b0a8a087a0768073b8537632a761a061a6b0a68087207120b375b0757683a08380738753865376536153215363526052753270325032
private theorem box30493_6_gram93_checked : box30493_6_gram93.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram92_left = true :=
  Tree.checkToFrom_close_eq box30493_6_gram93_run (by decide +kernel)

private def box30493_6_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram92_right.bind (run row30493Orientation.signs 32 0x81baa1b771b5b1a4b8a0a76081207120b496b975a6b3a1b39783a0838073b8539853b15321537632a061a041a6b0a680872031206410a3b8b375b075a083807395638753765382536153215363526052983275327032503240313120))).map Grid.toRows)
private def box30493_6_gram94_run0 : Option (Grid 12) := box30493_6_gram94_run0Rows.map Grid.ofRows
private theorem box30493_6_gram94_run0_eq : (box30493_6_gram92_right.bind (run row30493Orientation.signs 32 0x81baa1b771b5b1a4b8a0a76081207120b496b975a6b3a1b39783a0838073b8539853b15321537632a061a041a6b0a680872031206410a3b8b375b075a083807395638753765382536153215363526052983275327032503240313120)) = box30493_6_gram94_run0 := by decide +kernel

private def box30493_6_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram94_run0.bind (run row30493Orientation.signs 14 0x81baa1b771b5b1a4b8a0a76081207120b496b975a6b3a1b39783a083))).map Grid.toRows)
private def box30493_6_gram94_run32 : Option (Grid 12) := box30493_6_gram94_run32Rows.map Grid.ofRows
private theorem box30493_6_gram94_run32_eq : (box30493_6_gram94_run0.bind (run row30493Orientation.signs 14 0x81baa1b771b5b1a4b8a0a76081207120b496b975a6b3a1b39783a083)) = box30493_6_gram94_run32 := by decide +kernel

private theorem box30493_6_gram94_run : box30493_6_gram92_right.bind (run row30493Orientation.signs 46 0x81baa1b771b5b1a4b8a0a76081207120b496b975a6b3a1b39783a0838073b8539853b15321537632a061a041a6b0a680872031206410a3b8b375b075a083807395638753765382536153215363526052983275327032503240313120) = box30493_6_gram94_run32 :=
  run_from_eq row30493Orientation.signs 32 14 0x81baa1b771b5b1a4b8a0a76081207120b496b975a6b3a1b39783a0838073b8539853b15321537632a061a041a6b0a680872031206410a3b8b375b075a083807395638753765382536153215363526052983275327032503240313120 box30493_6_gram94_run0_eq (box30493_6_gram94_run32_eq)

def box30493_6_gram94 : Tree 12 := .close 46 0x81baa1b771b5b1a4b8a0a76081207120b496b975a6b3a1b39783a0838073b8539853b15321537632a061a041a6b0a680872031206410a3b8b375b075a083807395638753765382536153215363526052983275327032503240313120
private theorem box30493_6_gram94_checked : box30493_6_gram94.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram92_right = true :=
  Tree.checkToFrom_close_eq box30493_6_gram94_run (by decide +kernel)

def box30493_6_gram92 : Tree 12 := .split 19 0xa041a1b3a185a7b3a5b3b153815321534031872081203120a3b8b85321533120b37582537532 2 3 (107396839211476) box30493_6_gram93 box30493_6_gram94
private theorem box30493_6_gram92_checked : box30493_6_gram92.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram88_right = true :=
  Tree.checkToFrom_split_eq box30493_6_gram92_run box30493_6_gram92_left_eq box30493_6_gram92_right_eq box30493_6_gram93_checked box30493_6_gram94_checked

def box30493_6_gram88 : Tree 12 := .split 1 0x7032 3 5 (-78285928836312) box30493_6_gram89 box30493_6_gram92
private theorem box30493_6_gram88_checked : box30493_6_gram88.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram80_right = true :=
  Tree.checkToFrom_split_eq box30493_6_gram88_run box30493_6_gram88_left_eq box30493_6_gram88_right_eq box30493_6_gram89_checked box30493_6_gram92_checked

def box30493_6_gram80 : Tree 12 := .split 0 0x0 2 3 (101574657136443) box30493_6_gram81 box30493_6_gram88
theorem box30493_6_gram80_checked : box30493_6_gram80.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram66_right = true :=
  Tree.checkToFrom_split_eq box30493_6_gram80_run box30493_6_gram80_left_eq box30493_6_gram80_right_eq box30493_6_gram81_checked box30493_6_gram88_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
