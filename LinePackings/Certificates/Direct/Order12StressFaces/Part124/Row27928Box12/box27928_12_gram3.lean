module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box12.Bounds

/-! # Gram checks for row 27928 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27928_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram2_left.bind (run row27928Orientation.signs 3 0x862182912190))).map Grid.toRows)
private def box27928_12_gram3_run0 : Option (Grid 12) := box27928_12_gram3_run0Rows.map Grid.ofRows
private theorem box27928_12_gram3_run0_eq : (box27928_12_gram2_left.bind (run row27928Orientation.signs 3 0x862182912190)) = box27928_12_gram3_run0 := by decide +kernel

private theorem box27928_12_gram3_run : box27928_12_gram2_left.bind (run row27928Orientation.signs 3 0x862182912190) = box27928_12_gram3_run0 :=
  box27928_12_gram3_run0_eq

private def box27928_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram3_run0 0 0 1 6 (61272434490606) false).map Grid.toRows)
private def box27928_12_gram3_left : Option (Grid 12) := box27928_12_gram3_leftRows.map Grid.ofRows
private theorem box27928_12_gram3_left_eq : splitChild? row27928Orientation.signs box27928_12_gram3_run0 0 0 1 6 (61272434490606) false = box27928_12_gram3_left := by decide +kernel

private def box27928_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram3_run0 0 0 1 6 (61272434490606) true).map Grid.toRows)
private def box27928_12_gram3_right : Option (Grid 12) := box27928_12_gram3_rightRows.map Grid.ofRows
private theorem box27928_12_gram3_right_eq : splitChild? row27928Orientation.signs box27928_12_gram3_run0 0 0 1 6 (61272434490606) true = box27928_12_gram3_right := by decide +kernel

private theorem box27928_12_gram4_run : box27928_12_gram3_left.bind (run row27928Orientation.signs 0 0x0) = box27928_12_gram3_left :=
  run_from_zero row27928Orientation.signs 0 box27928_12_gram3_left

private def box27928_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram3_left 0 0 1 9 (51927266275102) false).map Grid.toRows)
private def box27928_12_gram4_left : Option (Grid 12) := box27928_12_gram4_leftRows.map Grid.ofRows
private theorem box27928_12_gram4_left_eq : splitChild? row27928Orientation.signs box27928_12_gram3_left 0 0 1 9 (51927266275102) false = box27928_12_gram4_left := by decide +kernel

private def box27928_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram3_left 0 0 1 9 (51927266275102) true).map Grid.toRows)
private def box27928_12_gram4_right : Option (Grid 12) := box27928_12_gram4_rightRows.map Grid.ofRows
private theorem box27928_12_gram4_right_eq : splitChild? row27928Orientation.signs box27928_12_gram3_left 0 0 1 9 (51927266275102) true = box27928_12_gram4_right := by decide +kernel

private def box27928_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram4_left.bind (run row27928Orientation.signs 7 0x619363b8b398b986b65386916391))).map Grid.toRows)
private def box27928_12_gram5_run0 : Option (Grid 12) := box27928_12_gram5_run0Rows.map Grid.ofRows
private theorem box27928_12_gram5_run0_eq : (box27928_12_gram4_left.bind (run row27928Orientation.signs 7 0x619363b8b398b986b65386916391)) = box27928_12_gram5_run0 := by decide +kernel

private theorem box27928_12_gram5_run : box27928_12_gram4_left.bind (run row27928Orientation.signs 7 0x619363b8b398b986b65386916391) = box27928_12_gram5_run0 :=
  box27928_12_gram5_run0_eq

def box27928_12_gram5 : Tree 12 := .close 7 0x619363b8b398b986b65386916391
private theorem box27928_12_gram5_checked : box27928_12_gram5.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box27928_12_gram5_run (by decide +kernel)

private def box27928_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram4_right.bind (run row27928Orientation.signs 32 0xb698b398ba96b986b9839083b698b398b986b9832190b698b398b986b9838091b698b398b9839083b398b986b698b983b08394a18691a091809163b8b398a196ba86b986819386919031))).map Grid.toRows)
private def box27928_12_gram6_run0 : Option (Grid 12) := box27928_12_gram6_run0Rows.map Grid.ofRows
private theorem box27928_12_gram6_run0_eq : (box27928_12_gram4_right.bind (run row27928Orientation.signs 32 0xb698b398ba96b986b9839083b698b398b986b9832190b698b398b986b9838091b698b398b9839083b398b986b698b983b08394a18691a091809163b8b398a196ba86b986819386919031)) = box27928_12_gram6_run0 := by decide +kernel

private def box27928_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram6_run0.bind (run row27928Orientation.signs 5 0xb698b398ba96b986b983))).map Grid.toRows)
private def box27928_12_gram6_run32 : Option (Grid 12) := box27928_12_gram6_run32Rows.map Grid.ofRows
private theorem box27928_12_gram6_run32_eq : (box27928_12_gram6_run0.bind (run row27928Orientation.signs 5 0xb698b398ba96b986b983)) = box27928_12_gram6_run32 := by decide +kernel

private theorem box27928_12_gram6_run : box27928_12_gram4_right.bind (run row27928Orientation.signs 37 0xb698b398ba96b986b9839083b698b398b986b9832190b698b398b986b9838091b698b398b9839083b398b986b698b983b08394a18691a091809163b8b398a196ba86b986819386919031) = box27928_12_gram6_run32 :=
  run_from_eq row27928Orientation.signs 32 5 0xb698b398ba96b986b9839083b698b398b986b9832190b698b398b986b9838091b698b398b9839083b398b986b698b983b08394a18691a091809163b8b398a196ba86b986819386919031 box27928_12_gram6_run0_eq (box27928_12_gram6_run32_eq)

private def box27928_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram6_run32 0 0 1 6 (43930297987532) false).map Grid.toRows)
private def box27928_12_gram6_left : Option (Grid 12) := box27928_12_gram6_leftRows.map Grid.ofRows
private theorem box27928_12_gram6_left_eq : splitChild? row27928Orientation.signs box27928_12_gram6_run32 0 0 1 6 (43930297987532) false = box27928_12_gram6_left := by decide +kernel

private def box27928_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram6_run32 0 0 1 6 (43930297987532) true).map Grid.toRows)
private def box27928_12_gram6_right : Option (Grid 12) := box27928_12_gram6_rightRows.map Grid.ofRows
private theorem box27928_12_gram6_right_eq : splitChild? row27928Orientation.signs box27928_12_gram6_run32 0 0 1 6 (43930297987532) true = box27928_12_gram6_right := by decide +kernel

private def box27928_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram6_left.bind (run row27928Orientation.signs 32 0xb47242919261b25194b0b4a094a0ba90ba40b23021303210b39842b7b196a096b986b186b0a586936193b983b28390839163ba53b653a391a09140915361826152613261806150616031602194a0ba90b490219063b8b398a196b986a586a086b0a5b983b653a0628691a2918561536192615061635160313210))).map Grid.toRows)
private def box27928_12_gram7_run0 : Option (Grid 12) := box27928_12_gram7_run0Rows.map Grid.ofRows
private theorem box27928_12_gram7_run0_eq : (box27928_12_gram6_left.bind (run row27928Orientation.signs 32 0xb47242919261b25194b0b4a094a0ba90ba40b23021303210b39842b7b196a096b986b186b0a586936193b983b28390839163ba53b653a391a09140915361826152613261806150616031602194a0ba90b490219063b8b398a196b986a586a086b0a5b983b653a0628691a2918561536192615061635160313210)) = box27928_12_gram7_run0 := by decide +kernel

private def box27928_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram7_run0.bind (run row27928Orientation.signs 29 0xb47242919261b25194b0b4a094a0ba90ba40b23021303210b39842b7b196a096b986b186b0a586936193b983b28390839163ba53b653a391a091))).map Grid.toRows)
private def box27928_12_gram7_run32 : Option (Grid 12) := box27928_12_gram7_run32Rows.map Grid.ofRows
private theorem box27928_12_gram7_run32_eq : (box27928_12_gram7_run0.bind (run row27928Orientation.signs 29 0xb47242919261b25194b0b4a094a0ba90ba40b23021303210b39842b7b196a096b986b186b0a586936193b983b28390839163ba53b653a391a091)) = box27928_12_gram7_run32 := by decide +kernel

private theorem box27928_12_gram7_run : box27928_12_gram6_left.bind (run row27928Orientation.signs 61 0xb47242919261b25194b0b4a094a0ba90ba40b23021303210b39842b7b196a096b986b186b0a586936193b983b28390839163ba53b653a391a09140915361826152613261806150616031602194a0ba90b490219063b8b398a196b986a586a086b0a5b983b653a0628691a2918561536192615061635160313210) = box27928_12_gram7_run32 :=
  run_from_eq row27928Orientation.signs 32 29 0xb47242919261b25194b0b4a094a0ba90ba40b23021303210b39842b7b196a096b986b186b0a586936193b983b28390839163ba53b653a391a09140915361826152613261806150616031602194a0ba90b490219063b8b398a196b986a586a086b0a5b983b653a0628691a2918561536192615061635160313210 box27928_12_gram7_run0_eq (box27928_12_gram7_run32_eq)

def box27928_12_gram7 : Tree 12 := .close 61 0xb47242919261b25194b0b4a094a0ba90ba40b23021303210b39842b7b196a096b986b186b0a586936193b983b28390839163ba53b653a391a09140915361826152613261806150616031602194a0ba90b490219063b8b398a196b986a586a086b0a5b983b653a0628691a2918561536192615061635160313210
private theorem box27928_12_gram7_checked : box27928_12_gram7.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box27928_12_gram7_run (by decide +kernel)

private def box27928_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram6_right.bind (run row27928Orientation.signs 32 0x432032b842b7b274b472439142914091b490b290b940942042b7b274b983b283b0924291409194a0b490321032b8b39842b7b986b274b98342914091b05194a0b4902190b698b39842b7b986b186b983b2834091926182613261b05194a0b4903210b698b398b986b186b9834091b05194a02190b698b398b986b186b983a09192615061a031603163b8b698b398a196b986b9838691))).map Grid.toRows)
private def box27928_12_gram8_run0 : Option (Grid 12) := box27928_12_gram8_run0Rows.map Grid.ofRows
private theorem box27928_12_gram8_run0_eq : (box27928_12_gram6_right.bind (run row27928Orientation.signs 32 0x432032b842b7b274b472439142914091b490b290b940942042b7b274b983b283b0924291409194a0b490321032b8b39842b7b986b274b98342914091b05194a0b4902190b698b39842b7b986b186b983b2834091926182613261b05194a0b4903210b698b398b986b186b9834091b05194a02190b698b398b986b186b983a09192615061a031603163b8b698b398a196b986b9838691)) = box27928_12_gram8_run0 := by decide +kernel

private def box27928_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram8_run0.bind (run row27928Orientation.signs 32 0x432032b842b7b274b472439142914091b490b290b940942042b7b274b983b283b0924291409194a0b490321032b8b39842b7b986b274b98342914091b05194a0b4902190b698b39842b7b986b186b983b28340919261))).map Grid.toRows)
private def box27928_12_gram8_run32 : Option (Grid 12) := box27928_12_gram8_run32Rows.map Grid.ofRows
private theorem box27928_12_gram8_run32_eq : (box27928_12_gram8_run0.bind (run row27928Orientation.signs 32 0x432032b842b7b274b472439142914091b490b290b940942042b7b274b983b283b0924291409194a0b490321032b8b39842b7b986b274b98342914091b05194a0b4902190b698b39842b7b986b186b983b28340919261)) = box27928_12_gram8_run32 := by decide +kernel

private def box27928_12_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram8_run32.bind (run row27928Orientation.signs 11 0x432032b842b7b274b472439142914091b490b290b940))).map Grid.toRows)
private def box27928_12_gram8_run64 : Option (Grid 12) := box27928_12_gram8_run64Rows.map Grid.ofRows
private theorem box27928_12_gram8_run64_eq : (box27928_12_gram8_run32.bind (run row27928Orientation.signs 11 0x432032b842b7b274b472439142914091b490b290b940)) = box27928_12_gram8_run64 := by decide +kernel

private theorem box27928_12_gram8_run : box27928_12_gram6_right.bind (run row27928Orientation.signs 75 0x432032b842b7b274b472439142914091b490b290b940942042b7b274b983b283b0924291409194a0b490321032b8b39842b7b986b274b98342914091b05194a0b4902190b698b39842b7b986b186b983b2834091926182613261b05194a0b4903210b698b398b986b186b9834091b05194a02190b698b398b986b186b983a09192615061a031603163b8b698b398a196b986b9838691) = box27928_12_gram8_run64 :=
  run_from_eq row27928Orientation.signs 32 43 0x432032b842b7b274b472439142914091b490b290b940942042b7b274b983b283b0924291409194a0b490321032b8b39842b7b986b274b98342914091b05194a0b4902190b698b39842b7b986b186b983b2834091926182613261b05194a0b4903210b698b398b986b186b9834091b05194a02190b698b398b986b186b983a09192615061a031603163b8b698b398a196b986b9838691 box27928_12_gram8_run0_eq (run_from_eq row27928Orientation.signs 32 11 0x432032b842b7b274b472439142914091b490b290b940942042b7b274b983b283b0924291409194a0b490321032b8b39842b7b986b274b98342914091b05194a0b4902190b698b39842b7b986b186b983b28340919261 box27928_12_gram8_run32_eq (box27928_12_gram8_run64_eq))

def box27928_12_gram8 : Tree 12 := .close 75 0x432032b842b7b274b472439142914091b490b290b940942042b7b274b983b283b0924291409194a0b490321032b8b39842b7b986b274b98342914091b05194a0b4902190b698b39842b7b986b186b983b2834091926182613261b05194a0b4903210b698b398b986b186b9834091b05194a02190b698b398b986b186b983a09192615061a031603163b8b698b398a196b986b9838691
private theorem box27928_12_gram8_checked : box27928_12_gram8.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box27928_12_gram8_run (by decide +kernel)

def box27928_12_gram6 : Tree 12 := .split 37 0xb698b398ba96b986b9839083b698b398b986b9832190b698b398b986b9838091b698b398b9839083b398b986b698b983b08394a18691a091809163b8b398a196ba86b986819386919031 1 6 (43930297987532) box27928_12_gram7 box27928_12_gram8
private theorem box27928_12_gram6_checked : box27928_12_gram6.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box27928_12_gram6_run box27928_12_gram6_left_eq box27928_12_gram6_right_eq box27928_12_gram7_checked box27928_12_gram8_checked

def box27928_12_gram4 : Tree 12 := .split 0 0x0 1 9 (51927266275102) box27928_12_gram5 box27928_12_gram6
private theorem box27928_12_gram4_checked : box27928_12_gram4.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box27928_12_gram4_run box27928_12_gram4_left_eq box27928_12_gram4_right_eq box27928_12_gram5_checked box27928_12_gram6_checked

private theorem box27928_12_gram9_run : box27928_12_gram3_right.bind (run row27928Orientation.signs 0 0x0) = box27928_12_gram3_right :=
  run_from_zero row27928Orientation.signs 0 box27928_12_gram3_right

private def box27928_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram3_right 0 0 1 9 (51927266275102) false).map Grid.toRows)
private def box27928_12_gram9_left : Option (Grid 12) := box27928_12_gram9_leftRows.map Grid.ofRows
private theorem box27928_12_gram9_left_eq : splitChild? row27928Orientation.signs box27928_12_gram3_right 0 0 1 9 (51927266275102) false = box27928_12_gram9_left := by decide +kernel

private def box27928_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram3_right 0 0 1 9 (51927266275102) true).map Grid.toRows)
private def box27928_12_gram9_right : Option (Grid 12) := box27928_12_gram9_rightRows.map Grid.ofRows
private theorem box27928_12_gram9_right_eq : splitChild? row27928Orientation.signs box27928_12_gram3_right 0 0 1 9 (51927266275102) true = box27928_12_gram9_right := by decide +kernel

private def box27928_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram9_left.bind (run row27928Orientation.signs 23 0xb698b398b986b9839521b698b398b9835261b398b986b698b983b398b983b398b986b9838691b398b98681938691))).map Grid.toRows)
private def box27928_12_gram10_run0 : Option (Grid 12) := box27928_12_gram10_run0Rows.map Grid.ofRows
private theorem box27928_12_gram10_run0_eq : (box27928_12_gram9_left.bind (run row27928Orientation.signs 23 0xb698b398b986b9839521b698b398b9835261b398b986b698b983b398b983b398b986b9838691b398b98681938691)) = box27928_12_gram10_run0 := by decide +kernel

private theorem box27928_12_gram10_run : box27928_12_gram9_left.bind (run row27928Orientation.signs 23 0xb698b398b986b9839521b698b398b9835261b398b986b698b983b398b983b398b986b9838691b398b98681938691) = box27928_12_gram10_run0 :=
  box27928_12_gram10_run0_eq

private def box27928_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram10_run0 0 0 1 6 (78614570993680) false).map Grid.toRows)
private def box27928_12_gram10_left : Option (Grid 12) := box27928_12_gram10_leftRows.map Grid.ofRows
private theorem box27928_12_gram10_left_eq : splitChild? row27928Orientation.signs box27928_12_gram10_run0 0 0 1 6 (78614570993680) false = box27928_12_gram10_left := by decide +kernel

private def box27928_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram10_run0 0 0 1 6 (78614570993680) true).map Grid.toRows)
private def box27928_12_gram10_right : Option (Grid 12) := box27928_12_gram10_rightRows.map Grid.ofRows
private theorem box27928_12_gram10_right_eq : splitChild? row27928Orientation.signs box27928_12_gram10_run0 0 0 1 6 (78614570993680) true = box27928_12_gram10_right := by decide +kernel

private def box27928_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram10_left.bind (run row27928Orientation.signs 32 0x106360426491429140912190942042b7b274908360834291809140919261b490b2902190b98680b3b983b083908380919261b0512190b698b398b196b98680b3b98390838163869180915061b051603163b8b698b398b196b986b9839083816386918091926150616031219063b8b698b398b986b983908381638691809163b8b698b398b986b98390838163b6538691809140915361926163a9b398b986b695b983816394a1a391956163b8b398a196b9869586b98386918561))).map Grid.toRows)
private def box27928_12_gram11_run0 : Option (Grid 12) := box27928_12_gram11_run0Rows.map Grid.ofRows
private theorem box27928_12_gram11_run0_eq : (box27928_12_gram10_left.bind (run row27928Orientation.signs 32 0x106360426491429140912190942042b7b274908360834291809140919261b490b2902190b98680b3b983b083908380919261b0512190b698b398b196b98680b3b98390838163869180915061b051603163b8b698b398b196b986b9839083816386918091926150616031219063b8b698b398b986b983908381638691809163b8b698b398b986b98390838163b6538691809140915361926163a9b398b986b695b983816394a1a391956163b8b398a196b9869586b98386918561)) = box27928_12_gram11_run0 := by decide +kernel

private def box27928_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram11_run0.bind (run row27928Orientation.signs 32 0x106360426491429140912190942042b7b274908360834291809140919261b490b2902190b98680b3b983b083908380919261b0512190b698b398b196b98680b3b98390838163869180915061b051603163b8b698b398b196b986b9839083816386918091926150616031219063b8b698b398b986b98390838163))).map Grid.toRows)
private def box27928_12_gram11_run32 : Option (Grid 12) := box27928_12_gram11_run32Rows.map Grid.ofRows
private theorem box27928_12_gram11_run32_eq : (box27928_12_gram11_run0.bind (run row27928Orientation.signs 32 0x106360426491429140912190942042b7b274908360834291809140919261b490b2902190b98680b3b983b083908380919261b0512190b698b398b196b98680b3b98390838163869180915061b051603163b8b698b398b196b986b9839083816386918091926150616031219063b8b698b398b986b98390838163)) = box27928_12_gram11_run32 := by decide +kernel

private def box27928_12_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram11_run32.bind (run row27928Orientation.signs 29 0x106360426491429140912190942042b7b274908360834291809140919261b490b2902190b98680b3b983b083908380919261b0512190b698b398))).map Grid.toRows)
private def box27928_12_gram11_run64 : Option (Grid 12) := box27928_12_gram11_run64Rows.map Grid.ofRows
private theorem box27928_12_gram11_run64_eq : (box27928_12_gram11_run32.bind (run row27928Orientation.signs 29 0x106360426491429140912190942042b7b274908360834291809140919261b490b2902190b98680b3b983b083908380919261b0512190b698b398)) = box27928_12_gram11_run64 := by decide +kernel

private theorem box27928_12_gram11_run : box27928_12_gram10_left.bind (run row27928Orientation.signs 93 0x106360426491429140912190942042b7b274908360834291809140919261b490b2902190b98680b3b983b083908380919261b0512190b698b398b196b98680b3b98390838163869180915061b051603163b8b698b398b196b986b9839083816386918091926150616031219063b8b698b398b986b983908381638691809163b8b698b398b986b98390838163b6538691809140915361926163a9b398b986b695b983816394a1a391956163b8b398a196b9869586b98386918561) = box27928_12_gram11_run64 :=
  run_from_eq row27928Orientation.signs 32 61 0x106360426491429140912190942042b7b274908360834291809140919261b490b2902190b98680b3b983b083908380919261b0512190b698b398b196b98680b3b98390838163869180915061b051603163b8b698b398b196b986b9839083816386918091926150616031219063b8b698b398b986b983908381638691809163b8b698b398b986b98390838163b6538691809140915361926163a9b398b986b695b983816394a1a391956163b8b398a196b9869586b98386918561 box27928_12_gram11_run0_eq (run_from_eq row27928Orientation.signs 32 29 0x106360426491429140912190942042b7b274908360834291809140919261b490b2902190b98680b3b983b083908380919261b0512190b698b398b196b98680b3b98390838163869180915061b051603163b8b698b398b196b986b9839083816386918091926150616031219063b8b698b398b986b98390838163 box27928_12_gram11_run32_eq (box27928_12_gram11_run64_eq))

def box27928_12_gram11 : Tree 12 := .close 93 0x106360426491429140912190942042b7b274908360834291809140919261b490b2902190b98680b3b983b083908380919261b0512190b698b398b196b98680b3b98390838163869180915061b051603163b8b698b398b196b986b9839083816386918091926150616031219063b8b698b398b986b983908381638691809163b8b698b398b986b98390838163b6538691809140915361926163a9b398b986b695b983816394a1a391956163b8b398a196b9869586b98386918561
private theorem box27928_12_gram11_checked : box27928_12_gram11.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box27928_12_gram11_run (by decide +kernel)

private def box27928_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram10_right.bind (run row27928Orientation.signs 6 0xb398b983b398b165b9539561))).map Grid.toRows)
private def box27928_12_gram12_run0 : Option (Grid 12) := box27928_12_gram12_run0Rows.map Grid.ofRows
private theorem box27928_12_gram12_run0_eq : (box27928_12_gram10_right.bind (run row27928Orientation.signs 6 0xb398b983b398b165b9539561)) = box27928_12_gram12_run0 := by decide +kernel

private theorem box27928_12_gram12_run : box27928_12_gram10_right.bind (run row27928Orientation.signs 6 0xb398b983b398b165b9539561) = box27928_12_gram12_run0 :=
  box27928_12_gram12_run0_eq

private def box27928_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram12_run0 0 0 1 9 (41289941890435) false).map Grid.toRows)
private def box27928_12_gram12_left : Option (Grid 12) := box27928_12_gram12_leftRows.map Grid.ofRows
private theorem box27928_12_gram12_left_eq : splitChild? row27928Orientation.signs box27928_12_gram12_run0 0 0 1 9 (41289941890435) false = box27928_12_gram12_left := by decide +kernel

private def box27928_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram12_run0 0 0 1 9 (41289941890435) true).map Grid.toRows)
private def box27928_12_gram12_right : Option (Grid 12) := box27928_12_gram12_rightRows.map Grid.ofRows
private theorem box27928_12_gram12_right_eq : splitChild? row27928Orientation.signs box27928_12_gram12_run0 0 0 1 9 (41289941890435) true = box27928_12_gram12_right := by decide +kernel

private def box27928_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram12_left.bind (run row27928Orientation.signs 25 0x642042b7b4916491b29142914091603163b8b198b196b986b98394a1b69186912190b398b198a196b6958193b983b9539561))).map Grid.toRows)
private def box27928_12_gram13_run0 : Option (Grid 12) := box27928_12_gram13_run0Rows.map Grid.ofRows
private theorem box27928_12_gram13_run0_eq : (box27928_12_gram12_left.bind (run row27928Orientation.signs 25 0x642042b7b4916491b29142914091603163b8b198b196b986b98394a1b69186912190b398b198a196b6958193b983b9539561)) = box27928_12_gram13_run0 := by decide +kernel

private theorem box27928_12_gram13_run : box27928_12_gram12_left.bind (run row27928Orientation.signs 25 0x642042b7b4916491b29142914091603163b8b198b196b986b98394a1b69186912190b398b198a196b6958193b983b9539561) = box27928_12_gram13_run0 :=
  box27928_12_gram13_run0_eq

def box27928_12_gram13 : Tree 12 := .close 25 0x642042b7b4916491b29142914091603163b8b198b196b986b98394a1b69186912190b398b198a196b6958193b983b9539561
private theorem box27928_12_gram13_checked : box27928_12_gram13.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box27928_12_gram13_run (by decide +kernel)

private def box27928_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram12_right.bind (run row27928Orientation.signs 32 0xb274b4724291926194b0b490b2902190b94042b7b274b983b092b47294a0b490b290b39842b7b986b695b274b983b0839083b472429180914091b06194a0b490b2902190b39842b7b986b186b695b274b983b0839083b472429180914091b06194a0b490b290b39842b7b986b186b695b274b983b0839083a062429180914091b06194a0b490b290b39842b7a296b986b186b695b983b0839083a062809140919261b06194a0b490b2902190b398a296b986b186b695b983b0839083a062809140919261b0612190b398b986b186b695b983b398a296b986b695b9839083608394a18691a291809192612190b398a196b986b69581938093b983b95386916391609195619031))).map Grid.toRows)
private def box27928_12_gram14_run0 : Option (Grid 12) := box27928_12_gram14_run0Rows.map Grid.ofRows
private theorem box27928_12_gram14_run0_eq : (box27928_12_gram12_right.bind (run row27928Orientation.signs 32 0xb274b4724291926194b0b490b2902190b94042b7b274b983b092b47294a0b490b290b39842b7b986b695b274b983b0839083b472429180914091b06194a0b490b2902190b39842b7b986b186b695b274b983b0839083b472429180914091b06194a0b490b290b39842b7b986b186b695b274b983b0839083a062429180914091b06194a0b490b290b39842b7a296b986b186b695b983b0839083a062809140919261b06194a0b490b2902190b398a296b986b186b695b983b0839083a062809140919261b0612190b398b986b186b695b983b398a296b986b695b9839083608394a18691a291809192612190b398a196b986b69581938093b983b95386916391609195619031)) = box27928_12_gram14_run0 := by decide +kernel

private def box27928_12_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram14_run0.bind (run row27928Orientation.signs 32 0xb274b4724291926194b0b490b2902190b94042b7b274b983b092b47294a0b490b290b39842b7b986b695b274b983b0839083b472429180914091b06194a0b490b2902190b39842b7b986b186b695b274b983b0839083b472429180914091b06194a0b490b290b39842b7b986b186b695b274b983b0839083a062429180914091b06194a0b490b290b39842b7a296b986b186b695b983b0839083a062809140919261b06194a0b490b2902190b398a296b986b186b695b983b0839083a062809140919261b061))).map Grid.toRows)
private def box27928_12_gram14_run32 : Option (Grid 12) := box27928_12_gram14_run32Rows.map Grid.ofRows
private theorem box27928_12_gram14_run32_eq : (box27928_12_gram14_run0.bind (run row27928Orientation.signs 32 0xb274b4724291926194b0b490b2902190b94042b7b274b983b092b47294a0b490b290b39842b7b986b695b274b983b0839083b472429180914091b06194a0b490b2902190b39842b7b986b186b695b274b983b0839083b472429180914091b06194a0b490b290b39842b7b986b186b695b274b983b0839083a062429180914091b06194a0b490b290b39842b7a296b986b186b695b983b0839083a062809140919261b06194a0b490b2902190b398a296b986b186b695b983b0839083a062809140919261b061)) = box27928_12_gram14_run32 := by decide +kernel

private def box27928_12_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram14_run32.bind (run row27928Orientation.signs 32 0xb274b4724291926194b0b490b2902190b94042b7b274b983b092b47294a0b490b290b39842b7b986b695b274b983b0839083b472429180914091b06194a0b490b2902190b39842b7b986b186b695b274b983b0839083b472429180914091b06194a0b490b290b39842b7b986b186b695b274b983b0839083a062429180914091b06194a0b490))).map Grid.toRows)
private def box27928_12_gram14_run64 : Option (Grid 12) := box27928_12_gram14_run64Rows.map Grid.ofRows
private theorem box27928_12_gram14_run64_eq : (box27928_12_gram14_run32.bind (run row27928Orientation.signs 32 0xb274b4724291926194b0b490b2902190b94042b7b274b983b092b47294a0b490b290b39842b7b986b695b274b983b0839083b472429180914091b06194a0b490b2902190b39842b7b986b186b695b274b983b0839083b472429180914091b06194a0b490b290b39842b7b986b186b695b274b983b0839083a062429180914091b06194a0b490)) = box27928_12_gram14_run64 := by decide +kernel

private def box27928_12_gram14_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram14_run64.bind (run row27928Orientation.signs 32 0xb274b4724291926194b0b490b2902190b94042b7b274b983b092b47294a0b490b290b39842b7b986b695b274b983b0839083b472429180914091b06194a0b490b2902190b398))).map Grid.toRows)
private def box27928_12_gram14_run96 : Option (Grid 12) := box27928_12_gram14_run96Rows.map Grid.ofRows
private theorem box27928_12_gram14_run96_eq : (box27928_12_gram14_run64.bind (run row27928Orientation.signs 32 0xb274b4724291926194b0b490b2902190b94042b7b274b983b092b47294a0b490b290b39842b7b986b695b274b983b0839083b472429180914091b06194a0b490b2902190b398)) = box27928_12_gram14_run96 := by decide +kernel

private def box27928_12_gram14_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram14_run96.bind (run row27928Orientation.signs 3 0xb274b4724291))).map Grid.toRows)
private def box27928_12_gram14_run128 : Option (Grid 12) := box27928_12_gram14_run128Rows.map Grid.ofRows
private theorem box27928_12_gram14_run128_eq : (box27928_12_gram14_run96.bind (run row27928Orientation.signs 3 0xb274b4724291)) = box27928_12_gram14_run128 := by decide +kernel

private theorem box27928_12_gram14_run : box27928_12_gram12_right.bind (run row27928Orientation.signs 131 0xb274b4724291926194b0b490b2902190b94042b7b274b983b092b47294a0b490b290b39842b7b986b695b274b983b0839083b472429180914091b06194a0b490b2902190b39842b7b986b186b695b274b983b0839083b472429180914091b06194a0b490b290b39842b7b986b186b695b274b983b0839083a062429180914091b06194a0b490b290b39842b7a296b986b186b695b983b0839083a062809140919261b06194a0b490b2902190b398a296b986b186b695b983b0839083a062809140919261b0612190b398b986b186b695b983b398a296b986b695b9839083608394a18691a291809192612190b398a196b986b69581938093b983b95386916391609195619031) = box27928_12_gram14_run128 :=
  run_from_eq row27928Orientation.signs 32 99 0xb274b4724291926194b0b490b2902190b94042b7b274b983b092b47294a0b490b290b39842b7b986b695b274b983b0839083b472429180914091b06194a0b490b2902190b39842b7b986b186b695b274b983b0839083b472429180914091b06194a0b490b290b39842b7b986b186b695b274b983b0839083a062429180914091b06194a0b490b290b39842b7a296b986b186b695b983b0839083a062809140919261b06194a0b490b2902190b398a296b986b186b695b983b0839083a062809140919261b0612190b398b986b186b695b983b398a296b986b695b9839083608394a18691a291809192612190b398a196b986b69581938093b983b95386916391609195619031 box27928_12_gram14_run0_eq (run_from_eq row27928Orientation.signs 32 67 0xb274b4724291926194b0b490b2902190b94042b7b274b983b092b47294a0b490b290b39842b7b986b695b274b983b0839083b472429180914091b06194a0b490b2902190b39842b7b986b186b695b274b983b0839083b472429180914091b06194a0b490b290b39842b7b986b186b695b274b983b0839083a062429180914091b06194a0b490b290b39842b7a296b986b186b695b983b0839083a062809140919261b06194a0b490b2902190b398a296b986b186b695b983b0839083a062809140919261b061 box27928_12_gram14_run32_eq (run_from_eq row27928Orientation.signs 32 35 0xb274b4724291926194b0b490b2902190b94042b7b274b983b092b47294a0b490b290b39842b7b986b695b274b983b0839083b472429180914091b06194a0b490b2902190b39842b7b986b186b695b274b983b0839083b472429180914091b06194a0b490b290b39842b7b986b186b695b274b983b0839083a062429180914091b06194a0b490 box27928_12_gram14_run64_eq (run_from_eq row27928Orientation.signs 32 3 0xb274b4724291926194b0b490b2902190b94042b7b274b983b092b47294a0b490b290b39842b7b986b695b274b983b0839083b472429180914091b06194a0b490b2902190b398 box27928_12_gram14_run96_eq (box27928_12_gram14_run128_eq))))

def box27928_12_gram14 : Tree 12 := .close 131 0xb274b4724291926194b0b490b2902190b94042b7b274b983b092b47294a0b490b290b39842b7b986b695b274b983b0839083b472429180914091b06194a0b490b2902190b39842b7b986b186b695b274b983b0839083b472429180914091b06194a0b490b290b39842b7b986b186b695b274b983b0839083a062429180914091b06194a0b490b290b39842b7a296b986b186b695b983b0839083a062809140919261b06194a0b490b2902190b398a296b986b186b695b983b0839083a062809140919261b0612190b398b986b186b695b983b398a296b986b695b9839083608394a18691a291809192612190b398a196b986b69581938093b983b95386916391609195619031
private theorem box27928_12_gram14_checked : box27928_12_gram14.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box27928_12_gram14_run (by decide +kernel)

def box27928_12_gram12 : Tree 12 := .split 6 0xb398b983b398b165b9539561 1 9 (41289941890435) box27928_12_gram13 box27928_12_gram14
private theorem box27928_12_gram12_checked : box27928_12_gram12.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box27928_12_gram12_run box27928_12_gram12_left_eq box27928_12_gram12_right_eq box27928_12_gram13_checked box27928_12_gram14_checked

def box27928_12_gram10 : Tree 12 := .split 23 0xb698b398b986b9839521b698b398b9835261b398b986b698b983b398b983b398b986b9838691b398b98681938691 1 6 (78614570993680) box27928_12_gram11 box27928_12_gram12
private theorem box27928_12_gram10_checked : box27928_12_gram10.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box27928_12_gram10_run box27928_12_gram10_left_eq box27928_12_gram10_right_eq box27928_12_gram11_checked box27928_12_gram12_checked

private def box27928_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram9_right.bind (run row27928Orientation.signs 11 0x21908410a09180915261a031a196a386819386919031))).map Grid.toRows)
private def box27928_12_gram15_run0 : Option (Grid 12) := box27928_12_gram15_run0Rows.map Grid.ofRows
private theorem box27928_12_gram15_run0_eq : (box27928_12_gram9_right.bind (run row27928Orientation.signs 11 0x21908410a09180915261a031a196a386819386919031)) = box27928_12_gram15_run0 := by decide +kernel

private theorem box27928_12_gram15_run : box27928_12_gram9_right.bind (run row27928Orientation.signs 11 0x21908410a09180915261a031a196a386819386919031) = box27928_12_gram15_run0 :=
  box27928_12_gram15_run0_eq

private def box27928_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram15_run0 0 0 1 6 (78614570993680) false).map Grid.toRows)
private def box27928_12_gram15_left : Option (Grid 12) := box27928_12_gram15_leftRows.map Grid.ofRows
private theorem box27928_12_gram15_left_eq : splitChild? row27928Orientation.signs box27928_12_gram15_run0 0 0 1 6 (78614570993680) false = box27928_12_gram15_left := by decide +kernel

private def box27928_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram15_run0 0 0 1 6 (78614570993680) true).map Grid.toRows)
private def box27928_12_gram15_right : Option (Grid 12) := box27928_12_gram15_rightRows.map Grid.ofRows
private theorem box27928_12_gram15_right_eq : splitChild? row27928Orientation.signs box27928_12_gram15_run0 0 0 1 6 (78614570993680) true = box27928_12_gram15_right := by decide +kernel

private def box27928_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram15_left.bind (run row27928Orientation.signs 5 0x94a18561a19660319521))).map Grid.toRows)
private def box27928_12_gram16_run0 : Option (Grid 12) := box27928_12_gram16_run0Rows.map Grid.ofRows
private theorem box27928_12_gram16_run0_eq : (box27928_12_gram15_left.bind (run row27928Orientation.signs 5 0x94a18561a19660319521)) = box27928_12_gram16_run0 := by decide +kernel

private theorem box27928_12_gram16_run : box27928_12_gram15_left.bind (run row27928Orientation.signs 5 0x94a18561a19660319521) = box27928_12_gram16_run0 :=
  box27928_12_gram16_run0_eq

private def box27928_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram16_run0 0 0 1 9 (62564590659769) false).map Grid.toRows)
private def box27928_12_gram16_left : Option (Grid 12) := box27928_12_gram16_leftRows.map Grid.ofRows
private theorem box27928_12_gram16_left_eq : splitChild? row27928Orientation.signs box27928_12_gram16_run0 0 0 1 9 (62564590659769) false = box27928_12_gram16_left := by decide +kernel

private def box27928_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram16_run0 0 0 1 9 (62564590659769) true).map Grid.toRows)
private def box27928_12_gram16_right : Option (Grid 12) := box27928_12_gram16_rightRows.map Grid.ofRows
private theorem box27928_12_gram16_right_eq : splitChild? row27928Orientation.signs box27928_12_gram16_run0 0 0 1 9 (62564590659769) true = box27928_12_gram16_right := by decide +kernel

private def box27928_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram16_left.bind (run row27928Orientation.signs 32 0x642042b7b27464914291b490b290b983b08380914091b05194a0b398b986b186b695b98390838691a09180914091506194a0b398a196b986b68581938691a0916091409195619031))).map Grid.toRows)
private def box27928_12_gram17_run0 : Option (Grid 12) := box27928_12_gram17_run0Rows.map Grid.ofRows
private theorem box27928_12_gram17_run0_eq : (box27928_12_gram16_left.bind (run row27928Orientation.signs 32 0x642042b7b27464914291b490b290b983b08380914091b05194a0b398b986b186b695b98390838691a09180914091506194a0b398a196b986b68581938691a0916091409195619031)) = box27928_12_gram17_run0 := by decide +kernel

private def box27928_12_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram17_run0.bind (run row27928Orientation.signs 4 0x642042b7b2746491))).map Grid.toRows)
private def box27928_12_gram17_run32 : Option (Grid 12) := box27928_12_gram17_run32Rows.map Grid.ofRows
private theorem box27928_12_gram17_run32_eq : (box27928_12_gram17_run0.bind (run row27928Orientation.signs 4 0x642042b7b2746491)) = box27928_12_gram17_run32 := by decide +kernel

private theorem box27928_12_gram17_run : box27928_12_gram16_left.bind (run row27928Orientation.signs 36 0x642042b7b27464914291b490b290b983b08380914091b05194a0b398b986b186b695b98390838691a09180914091506194a0b398a196b986b68581938691a0916091409195619031) = box27928_12_gram17_run32 :=
  run_from_eq row27928Orientation.signs 32 4 0x642042b7b27464914291b490b290b983b08380914091b05194a0b398b986b186b695b98390838691a09180914091506194a0b398a196b986b68581938691a0916091409195619031 box27928_12_gram17_run0_eq (box27928_12_gram17_run32_eq)

def box27928_12_gram17 : Tree 12 := .close 36 0x642042b7b27464914291b490b290b983b08380914091b05194a0b398b986b186b695b98390838691a09180914091506194a0b398a196b986b68581938691a0916091409195619031
private theorem box27928_12_gram17_checked : box27928_12_gram17.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box27928_12_gram17_run (by decide +kernel)

private def box27928_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram16_right.bind (run row27928Orientation.signs 32 0x8472874287328491829142918421219092403240942042b77364b283829142914091326194a0b4902190b940b386b695b983a06240919261b05194a02190a296b986b386b186b6857362a062764286916491439142913291a091409185619261506194a02190b398a296a1968193b083a06286916391a2918091609140919561926190312190))).map Grid.toRows)
private def box27928_12_gram18_run0 : Option (Grid 12) := box27928_12_gram18_run0Rows.map Grid.ofRows
private theorem box27928_12_gram18_run0_eq : (box27928_12_gram16_right.bind (run row27928Orientation.signs 32 0x8472874287328491829142918421219092403240942042b77364b283829142914091326194a0b4902190b940b386b695b983a06240919261b05194a02190a296b986b386b186b6857362a062764286916491439142913291a091409185619261506194a02190b398a296a1968193b083a06286916391a2918091609140919561926190312190)) = box27928_12_gram18_run0 := by decide +kernel

private def box27928_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram18_run0.bind (run row27928Orientation.signs 32 0x8472874287328491829142918421219092403240942042b77364b283829142914091326194a0b4902190b940b386b695b983a06240919261b05194a02190a296b986b386b186))).map Grid.toRows)
private def box27928_12_gram18_run32 : Option (Grid 12) := box27928_12_gram18_run32Rows.map Grid.ofRows
private theorem box27928_12_gram18_run32_eq : (box27928_12_gram18_run0.bind (run row27928Orientation.signs 32 0x8472874287328491829142918421219092403240942042b77364b283829142914091326194a0b4902190b940b386b695b983a06240919261b05194a02190a296b986b386b186)) = box27928_12_gram18_run32 := by decide +kernel

private def box27928_12_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram18_run32.bind (run row27928Orientation.signs 3 0x847287428732))).map Grid.toRows)
private def box27928_12_gram18_run64 : Option (Grid 12) := box27928_12_gram18_run64Rows.map Grid.ofRows
private theorem box27928_12_gram18_run64_eq : (box27928_12_gram18_run32.bind (run row27928Orientation.signs 3 0x847287428732)) = box27928_12_gram18_run64 := by decide +kernel

private theorem box27928_12_gram18_run : box27928_12_gram16_right.bind (run row27928Orientation.signs 67 0x8472874287328491829142918421219092403240942042b77364b283829142914091326194a0b4902190b940b386b695b983a06240919261b05194a02190a296b986b386b186b6857362a062764286916491439142913291a091409185619261506194a02190b398a296a1968193b083a06286916391a2918091609140919561926190312190) = box27928_12_gram18_run64 :=
  run_from_eq row27928Orientation.signs 32 35 0x8472874287328491829142918421219092403240942042b77364b283829142914091326194a0b4902190b940b386b695b983a06240919261b05194a02190a296b986b386b186b6857362a062764286916491439142913291a091409185619261506194a02190b398a296a1968193b083a06286916391a2918091609140919561926190312190 box27928_12_gram18_run0_eq (run_from_eq row27928Orientation.signs 32 3 0x8472874287328491829142918421219092403240942042b77364b283829142914091326194a0b4902190b940b386b695b983a06240919261b05194a02190a296b986b386b186 box27928_12_gram18_run32_eq (box27928_12_gram18_run64_eq))

def box27928_12_gram18 : Tree 12 := .close 67 0x8472874287328491829142918421219092403240942042b77364b283829142914091326194a0b4902190b940b386b695b983a06240919261b05194a02190a296b986b386b186b6857362a062764286916491439142913291a091409185619261506194a02190b398a296a1968193b083a06286916391a2918091609140919561926190312190
private theorem box27928_12_gram18_checked : box27928_12_gram18.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box27928_12_gram18_run (by decide +kernel)

def box27928_12_gram16 : Tree 12 := .split 5 0x94a18561a19660319521 1 9 (62564590659769) box27928_12_gram17 box27928_12_gram18
private theorem box27928_12_gram16_checked : box27928_12_gram16.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box27928_12_gram16_run box27928_12_gram16_left_eq box27928_12_gram16_right_eq box27928_12_gram17_checked box27928_12_gram18_checked

private def box27928_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram15_right.bind (run row27928Orientation.signs 24 0x409194a0409194a0409194a0a2968463a06264914391926194a0219094a6a296b165a062a29160914361926164316031))).map Grid.toRows)
private def box27928_12_gram19_run0 : Option (Grid 12) := box27928_12_gram19_run0Rows.map Grid.ofRows
private theorem box27928_12_gram19_run0_eq : (box27928_12_gram15_right.bind (run row27928Orientation.signs 24 0x409194a0409194a0409194a0a2968463a06264914391926194a0219094a6a296b165a062a29160914361926164316031)) = box27928_12_gram19_run0 := by decide +kernel

private theorem box27928_12_gram19_run : box27928_12_gram15_right.bind (run row27928Orientation.signs 24 0x409194a0409194a0409194a0a2968463a06264914391926194a0219094a6a296b165a062a29160914361926164316031) = box27928_12_gram19_run0 :=
  box27928_12_gram19_run0_eq

private def box27928_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram19_run0 0 0 1 9 (62564590659769) false).map Grid.toRows)
private def box27928_12_gram19_left : Option (Grid 12) := box27928_12_gram19_leftRows.map Grid.ofRows
private theorem box27928_12_gram19_left_eq : splitChild? row27928Orientation.signs box27928_12_gram19_run0 0 0 1 9 (62564590659769) false = box27928_12_gram19_left := by decide +kernel

private def box27928_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram19_run0 0 0 1 9 (62564590659769) true).map Grid.toRows)
private def box27928_12_gram19_right : Option (Grid 12) := box27928_12_gram19_rightRows.map Grid.ofRows
private theorem box27928_12_gram19_right_eq : splitChild? row27928Orientation.signs box27928_12_gram19_run0 0 0 1 9 (62564590659769) true = box27928_12_gram19_right := by decide +kernel

private def box27928_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram19_left.bind (run row27928Orientation.signs 32 0x942042b7b283b472b49042b7b986b486b386b685b983b283b0839083b27373828091409185613261b061852194a02190b386b186b6857364908360835263a06276428691849164914391829142913291a09180914091856192617341852194a02190b398a296a1968193a0628691639143918291609140919261903194a02190))).map Grid.toRows)
private def box27928_12_gram20_run0 : Option (Grid 12) := box27928_12_gram20_run0Rows.map Grid.ofRows
private theorem box27928_12_gram20_run0_eq : (box27928_12_gram19_left.bind (run row27928Orientation.signs 32 0x942042b7b283b472b49042b7b986b486b386b685b983b283b0839083b27373828091409185613261b061852194a02190b386b186b6857364908360835263a06276428691849164914391829142913291a09180914091856192617341852194a02190b398a296a1968193a0628691639143918291609140919261903194a02190)) = box27928_12_gram20_run0 := by decide +kernel

private def box27928_12_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram20_run0.bind (run row27928Orientation.signs 32 0x942042b7b283b472b49042b7b986b486b386b685b983b283b0839083b27373828091409185613261b061852194a02190b386b186b6857364908360835263a062))).map Grid.toRows)
private def box27928_12_gram20_run32 : Option (Grid 12) := box27928_12_gram20_run32Rows.map Grid.ofRows
private theorem box27928_12_gram20_run32_eq : (box27928_12_gram20_run0.bind (run row27928Orientation.signs 32 0x942042b7b283b472b49042b7b986b486b386b685b983b283b0839083b27373828091409185613261b061852194a02190b386b186b6857364908360835263a062)) = box27928_12_gram20_run32 := by decide +kernel

private theorem box27928_12_gram20_run : box27928_12_gram19_left.bind (run row27928Orientation.signs 64 0x942042b7b283b472b49042b7b986b486b386b685b983b283b0839083b27373828091409185613261b061852194a02190b386b186b6857364908360835263a06276428691849164914391829142913291a09180914091856192617341852194a02190b398a296a1968193a0628691639143918291609140919261903194a02190) = box27928_12_gram20_run32 :=
  run_from_eq row27928Orientation.signs 32 32 0x942042b7b283b472b49042b7b986b486b386b685b983b283b0839083b27373828091409185613261b061852194a02190b386b186b6857364908360835263a06276428691849164914391829142913291a09180914091856192617341852194a02190b398a296a1968193a0628691639143918291609140919261903194a02190 box27928_12_gram20_run0_eq (box27928_12_gram20_run32_eq)

def box27928_12_gram20 : Tree 12 := .close 64 0x942042b7b283b472b49042b7b986b486b386b685b983b283b0839083b27373828091409185613261b061852194a02190b386b186b6857364908360835263a06276428691849164914391829142913291a09180914091856192617341852194a02190b398a296a1968193a0628691639143918291609140919261903194a02190
private theorem box27928_12_gram20_checked : box27928_12_gram20.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box27928_12_gram20_run (by decide +kernel)

private def box27928_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram19_right.bind (run row27928Orientation.signs 32 0x87428491829142919481824121909240942042b7b486b685b283b3828472874287328691849164918291429132914091856192613261b2518621852194a0219052962196736481937362a0627642869164916391439182914291329160914091956194619261903194a02190))).map Grid.toRows)
private def box27928_12_gram21_run0 : Option (Grid 12) := box27928_12_gram21_run0Rows.map Grid.ofRows
private theorem box27928_12_gram21_run0_eq : (box27928_12_gram19_right.bind (run row27928Orientation.signs 32 0x87428491829142919481824121909240942042b7b486b685b283b3828472874287328691849164918291429132914091856192613261b2518621852194a0219052962196736481937362a0627642869164916391439182914291329160914091956194619261903194a02190)) = box27928_12_gram21_run0 := by decide +kernel

private def box27928_12_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram21_run0.bind (run row27928Orientation.signs 22 0x87428491829142919481824121909240942042b7b486b685b283b38284728742873286918491649182914291))).map Grid.toRows)
private def box27928_12_gram21_run32 : Option (Grid 12) := box27928_12_gram21_run32Rows.map Grid.ofRows
private theorem box27928_12_gram21_run32_eq : (box27928_12_gram21_run0.bind (run row27928Orientation.signs 22 0x87428491829142919481824121909240942042b7b486b685b283b38284728742873286918491649182914291)) = box27928_12_gram21_run32 := by decide +kernel

private theorem box27928_12_gram21_run : box27928_12_gram19_right.bind (run row27928Orientation.signs 54 0x87428491829142919481824121909240942042b7b486b685b283b3828472874287328691849164918291429132914091856192613261b2518621852194a0219052962196736481937362a0627642869164916391439182914291329160914091956194619261903194a02190) = box27928_12_gram21_run32 :=
  run_from_eq row27928Orientation.signs 32 22 0x87428491829142919481824121909240942042b7b486b685b283b3828472874287328691849164918291429132914091856192613261b2518621852194a0219052962196736481937362a0627642869164916391439182914291329160914091956194619261903194a02190 box27928_12_gram21_run0_eq (box27928_12_gram21_run32_eq)

def box27928_12_gram21 : Tree 12 := .close 54 0x87428491829142919481824121909240942042b7b486b685b283b3828472874287328691849164918291429132914091856192613261b2518621852194a0219052962196736481937362a0627642869164916391439182914291329160914091956194619261903194a02190
private theorem box27928_12_gram21_checked : box27928_12_gram21.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box27928_12_gram21_run (by decide +kernel)

def box27928_12_gram19 : Tree 12 := .split 24 0x409194a0409194a0409194a0a2968463a06264914391926194a0219094a6a296b165a062a29160914361926164316031 1 9 (62564590659769) box27928_12_gram20 box27928_12_gram21
private theorem box27928_12_gram19_checked : box27928_12_gram19.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram15_right = true :=
  Tree.checkToFrom_split_eq box27928_12_gram19_run box27928_12_gram19_left_eq box27928_12_gram19_right_eq box27928_12_gram20_checked box27928_12_gram21_checked

def box27928_12_gram15 : Tree 12 := .split 11 0x21908410a09180915261a031a196a386819386919031 1 6 (78614570993680) box27928_12_gram16 box27928_12_gram19
private theorem box27928_12_gram15_checked : box27928_12_gram15.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box27928_12_gram15_run box27928_12_gram15_left_eq box27928_12_gram15_right_eq box27928_12_gram16_checked box27928_12_gram19_checked

def box27928_12_gram9 : Tree 12 := .split 0 0x0 1 9 (51927266275102) box27928_12_gram10 box27928_12_gram15
private theorem box27928_12_gram9_checked : box27928_12_gram9.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box27928_12_gram9_run box27928_12_gram9_left_eq box27928_12_gram9_right_eq box27928_12_gram10_checked box27928_12_gram15_checked

def box27928_12_gram3 : Tree 12 := .split 3 0x862182912190 1 6 (61272434490606) box27928_12_gram4 box27928_12_gram9
theorem box27928_12_gram3_checked : box27928_12_gram3.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box27928_12_gram3_run box27928_12_gram3_left_eq box27928_12_gram3_right_eq box27928_12_gram4_checked box27928_12_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
