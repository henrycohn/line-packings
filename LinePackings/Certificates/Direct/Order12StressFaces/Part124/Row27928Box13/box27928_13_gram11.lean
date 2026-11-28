module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box13.Bounds

/-! # Gram checks for row 27928 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27928_13_gram11_run : box27928_13_gram3_right.bind (run row27928Orientation.signs 0 0x0) = box27928_13_gram3_right :=
  run_from_zero row27928Orientation.signs 0 box27928_13_gram3_right

private def box27928_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram3_right 0 0 1 9 (52714992238780) false).map Grid.toRows)
private def box27928_13_gram11_left : Option (Grid 12) := box27928_13_gram11_leftRows.map Grid.ofRows
private theorem box27928_13_gram11_left_eq : splitChild? row27928Orientation.signs box27928_13_gram3_right 0 0 1 9 (52714992238780) false = box27928_13_gram11_left := by decide +kernel

private def box27928_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram3_right 0 0 1 9 (52714992238780) true).map Grid.toRows)
private def box27928_13_gram11_right : Option (Grid 12) := box27928_13_gram11_rightRows.map Grid.ofRows
private theorem box27928_13_gram11_right_eq : splitChild? row27928Orientation.signs box27928_13_gram3_right 0 0 1 9 (52714992238780) true = box27928_13_gram11_right := by decide +kernel

private def box27928_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram11_left.bind (run row27928Orientation.signs 4 0x9521819352612190))).map Grid.toRows)
private def box27928_13_gram12_run0 : Option (Grid 12) := box27928_13_gram12_run0Rows.map Grid.ofRows
private theorem box27928_13_gram12_run0_eq : (box27928_13_gram11_left.bind (run row27928Orientation.signs 4 0x9521819352612190)) = box27928_13_gram12_run0 := by decide +kernel

private theorem box27928_13_gram12_run : box27928_13_gram11_left.bind (run row27928Orientation.signs 4 0x9521819352612190) = box27928_13_gram12_run0 :=
  box27928_13_gram12_run0_eq

private def box27928_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram12_run0 0 0 1 6 (79632486283686) false).map Grid.toRows)
private def box27928_13_gram12_left : Option (Grid 12) := box27928_13_gram12_leftRows.map Grid.ofRows
private theorem box27928_13_gram12_left_eq : splitChild? row27928Orientation.signs box27928_13_gram12_run0 0 0 1 6 (79632486283686) false = box27928_13_gram12_left := by decide +kernel

private def box27928_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram12_run0 0 0 1 6 (79632486283686) true).map Grid.toRows)
private def box27928_13_gram12_right : Option (Grid 12) := box27928_13_gram12_rightRows.map Grid.ofRows
private theorem box27928_13_gram12_right_eq : splitChild? row27928Orientation.signs box27928_13_gram12_run0 0 0 1 6 (79632486283686) true = box27928_13_gram12_right := by decide +kernel

private def box27928_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram12_left.bind (run row27928Orientation.signs 32 0xb39842b7b196b986b983b0839083a091809140919261b051a031b490b2902190b698b398a396b196b98680b3b983b08390838091409192615061b0516031219063b8b698b398b196b98680b3b983908386918091b051b698b398b196b98680b3b98390838163869180915061b051603163b8b698b398b196b98680b3b9839083816386915061b051603163b8b698b398b196b986b98381638691b698b398b986b98363b8b698b398b986b9838163869180915061603163b8b698b398b986b983908381638691809163b8b698b398b986b98390838163b65386918091536163a9b398b986b9838163b65394a1a391536163b8b398a196b986b68585638691))).map Grid.toRows)
private def box27928_13_gram13_run0 : Option (Grid 12) := box27928_13_gram13_run0Rows.map Grid.ofRows
private theorem box27928_13_gram13_run0_eq : (box27928_13_gram12_left.bind (run row27928Orientation.signs 32 0xb39842b7b196b986b983b0839083a091809140919261b051a031b490b2902190b698b398a396b196b98680b3b983b08390838091409192615061b0516031219063b8b698b398b196b98680b3b983908386918091b051b698b398b196b98680b3b98390838163869180915061b051603163b8b698b398b196b98680b3b9839083816386915061b051603163b8b698b398b196b986b98381638691b698b398b986b98363b8b698b398b986b9838163869180915061603163b8b698b398b986b983908381638691809163b8b698b398b986b98390838163b65386918091536163a9b398b986b9838163b65394a1a391536163b8b398a196b986b68585638691)) = box27928_13_gram13_run0 := by decide +kernel

private def box27928_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram13_run0.bind (run row27928Orientation.signs 32 0xb39842b7b196b986b983b0839083a091809140919261b051a031b490b2902190b698b398a396b196b98680b3b983b08390838091409192615061b0516031219063b8b698b398b196b98680b3b983908386918091b051b698b398b196b98680b3b98390838163869180915061b051603163b8b698b398b196b98680b3b9839083816386915061b051603163b8b698b398b196b986b98381638691b698b398b986b98363b8b698b398b986b9838163869180915061603163b8b698b398b986))).map Grid.toRows)
private def box27928_13_gram13_run32 : Option (Grid 12) := box27928_13_gram13_run32Rows.map Grid.ofRows
private theorem box27928_13_gram13_run32_eq : (box27928_13_gram13_run0.bind (run row27928Orientation.signs 32 0xb39842b7b196b986b983b0839083a091809140919261b051a031b490b2902190b698b398a396b196b98680b3b983b08390838091409192615061b0516031219063b8b698b398b196b98680b3b983908386918091b051b698b398b196b98680b3b98390838163869180915061b051603163b8b698b398b196b98680b3b9839083816386915061b051603163b8b698b398b196b986b98381638691b698b398b986b98363b8b698b398b986b9838163869180915061603163b8b698b398b986)) = box27928_13_gram13_run32 := by decide +kernel

private def box27928_13_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram13_run32.bind (run row27928Orientation.signs 32 0xb39842b7b196b986b983b0839083a091809140919261b051a031b490b2902190b698b398a396b196b98680b3b983b08390838091409192615061b0516031219063b8b698b398b196b98680b3b983908386918091b051b698b398b196b98680b3b98390838163869180915061b051603163b8b698b398b196b98680b3b983))).map Grid.toRows)
private def box27928_13_gram13_run64 : Option (Grid 12) := box27928_13_gram13_run64Rows.map Grid.ofRows
private theorem box27928_13_gram13_run64_eq : (box27928_13_gram13_run32.bind (run row27928Orientation.signs 32 0xb39842b7b196b986b983b0839083a091809140919261b051a031b490b2902190b698b398a396b196b98680b3b983b08390838091409192615061b0516031219063b8b698b398b196b98680b3b983908386918091b051b698b398b196b98680b3b98390838163869180915061b051603163b8b698b398b196b98680b3b983)) = box27928_13_gram13_run64 := by decide +kernel

private def box27928_13_gram13_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram13_run64.bind (run row27928Orientation.signs 31 0xb39842b7b196b986b983b0839083a091809140919261b051a031b490b2902190b698b398a396b196b98680b3b983b08390838091409192615061b0516031))).map Grid.toRows)
private def box27928_13_gram13_run96 : Option (Grid 12) := box27928_13_gram13_run96Rows.map Grid.ofRows
private theorem box27928_13_gram13_run96_eq : (box27928_13_gram13_run64.bind (run row27928Orientation.signs 31 0xb39842b7b196b986b983b0839083a091809140919261b051a031b490b2902190b698b398a396b196b98680b3b983b08390838091409192615061b0516031)) = box27928_13_gram13_run96 := by decide +kernel

private theorem box27928_13_gram13_run : box27928_13_gram12_left.bind (run row27928Orientation.signs 127 0xb39842b7b196b986b983b0839083a091809140919261b051a031b490b2902190b698b398a396b196b98680b3b983b08390838091409192615061b0516031219063b8b698b398b196b98680b3b983908386918091b051b698b398b196b98680b3b98390838163869180915061b051603163b8b698b398b196b98680b3b9839083816386915061b051603163b8b698b398b196b986b98381638691b698b398b986b98363b8b698b398b986b9838163869180915061603163b8b698b398b986b983908381638691809163b8b698b398b986b98390838163b65386918091536163a9b398b986b9838163b65394a1a391536163b8b398a196b986b68585638691) = box27928_13_gram13_run96 :=
  run_from_eq row27928Orientation.signs 32 95 0xb39842b7b196b986b983b0839083a091809140919261b051a031b490b2902190b698b398a396b196b98680b3b983b08390838091409192615061b0516031219063b8b698b398b196b98680b3b983908386918091b051b698b398b196b98680b3b98390838163869180915061b051603163b8b698b398b196b98680b3b9839083816386915061b051603163b8b698b398b196b986b98381638691b698b398b986b98363b8b698b398b986b9838163869180915061603163b8b698b398b986b983908381638691809163b8b698b398b986b98390838163b65386918091536163a9b398b986b9838163b65394a1a391536163b8b398a196b986b68585638691 box27928_13_gram13_run0_eq (run_from_eq row27928Orientation.signs 32 63 0xb39842b7b196b986b983b0839083a091809140919261b051a031b490b2902190b698b398a396b196b98680b3b983b08390838091409192615061b0516031219063b8b698b398b196b98680b3b983908386918091b051b698b398b196b98680b3b98390838163869180915061b051603163b8b698b398b196b98680b3b9839083816386915061b051603163b8b698b398b196b986b98381638691b698b398b986b98363b8b698b398b986b9838163869180915061603163b8b698b398b986 box27928_13_gram13_run32_eq (run_from_eq row27928Orientation.signs 32 31 0xb39842b7b196b986b983b0839083a091809140919261b051a031b490b2902190b698b398a396b196b98680b3b983b08390838091409192615061b0516031219063b8b698b398b196b98680b3b983908386918091b051b698b398b196b98680b3b98390838163869180915061b051603163b8b698b398b196b98680b3b983 box27928_13_gram13_run64_eq (box27928_13_gram13_run96_eq)))

private def box27928_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram13_run96 0 0 1 9 (42199377190424) false).map Grid.toRows)
private def box27928_13_gram13_left : Option (Grid 12) := box27928_13_gram13_leftRows.map Grid.ofRows
private theorem box27928_13_gram13_left_eq : splitChild? row27928Orientation.signs box27928_13_gram13_run96 0 0 1 9 (42199377190424) false = box27928_13_gram13_left := by decide +kernel

private def box27928_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram13_run96 0 0 1 9 (42199377190424) true).map Grid.toRows)
private def box27928_13_gram13_right : Option (Grid 12) := box27928_13_gram13_rightRows.map Grid.ofRows
private theorem box27928_13_gram13_right_eq : splitChild? row27928Orientation.signs box27928_13_gram13_run96 0 0 1 9 (42199377190424) true = box27928_13_gram13_right := by decide +kernel

private def box27928_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram13_left.bind (run row27928Orientation.signs 4 0x63b8b65386916391))).map Grid.toRows)
private def box27928_13_gram14_run0 : Option (Grid 12) := box27928_13_gram14_run0Rows.map Grid.ofRows
private theorem box27928_13_gram14_run0_eq : (box27928_13_gram13_left.bind (run row27928Orientation.signs 4 0x63b8b65386916391)) = box27928_13_gram14_run0 := by decide +kernel

private theorem box27928_13_gram14_run : box27928_13_gram13_left.bind (run row27928Orientation.signs 4 0x63b8b65386916391) = box27928_13_gram14_run0 :=
  box27928_13_gram14_run0_eq

def box27928_13_gram14 : Tree 12 := .close 4 0x63b8b65386916391
private theorem box27928_13_gram14_checked : box27928_13_gram14.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box27928_13_gram14_run (by decide +kernel)

private def box27928_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram13_right.bind (run row27928Orientation.signs 25 0xb274b472429194a0b490b2902190942042b7b986b274b983b08386914291a091809140919261b051903194a0b490b2902190))).map Grid.toRows)
private def box27928_13_gram15_run0 : Option (Grid 12) := box27928_13_gram15_run0Rows.map Grid.ofRows
private theorem box27928_13_gram15_run0_eq : (box27928_13_gram13_right.bind (run row27928Orientation.signs 25 0xb274b472429194a0b490b2902190942042b7b986b274b983b08386914291a091809140919261b051903194a0b490b2902190)) = box27928_13_gram15_run0 := by decide +kernel

private theorem box27928_13_gram15_run : box27928_13_gram13_right.bind (run row27928Orientation.signs 25 0xb274b472429194a0b490b2902190942042b7b986b274b983b08386914291a091809140919261b051903194a0b490b2902190) = box27928_13_gram15_run0 :=
  box27928_13_gram15_run0_eq

def box27928_13_gram15 : Tree 12 := .close 25 0xb274b472429194a0b490b2902190942042b7b986b274b983b08386914291a091809140919261b051903194a0b490b2902190
private theorem box27928_13_gram15_checked : box27928_13_gram15.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box27928_13_gram15_run (by decide +kernel)

def box27928_13_gram13 : Tree 12 := .split 127 0xb39842b7b196b986b983b0839083a091809140919261b051a031b490b2902190b698b398a396b196b98680b3b983b08390838091409192615061b0516031219063b8b698b398b196b98680b3b983908386918091b051b698b398b196b98680b3b98390838163869180915061b051603163b8b698b398b196b98680b3b9839083816386915061b051603163b8b698b398b196b986b98381638691b698b398b986b98363b8b698b398b986b9838163869180915061603163b8b698b398b986b983908381638691809163b8b698b398b986b98390838163b65386918091536163a9b398b986b9838163b65394a1a391536163b8b398a196b986b68585638691 1 9 (42199377190424) box27928_13_gram14 box27928_13_gram15
private theorem box27928_13_gram13_checked : box27928_13_gram13.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box27928_13_gram13_run box27928_13_gram13_left_eq box27928_13_gram13_right_eq box27928_13_gram14_checked box27928_13_gram15_checked

private def box27928_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram12_right.bind (run row27928Orientation.signs 10 0xb398b983b398b983b398b983b398b165b9539561))).map Grid.toRows)
private def box27928_13_gram16_run0 : Option (Grid 12) := box27928_13_gram16_run0Rows.map Grid.ofRows
private theorem box27928_13_gram16_run0_eq : (box27928_13_gram12_right.bind (run row27928Orientation.signs 10 0xb398b983b398b983b398b983b398b165b9539561)) = box27928_13_gram16_run0 := by decide +kernel

private theorem box27928_13_gram16_run : box27928_13_gram12_right.bind (run row27928Orientation.signs 10 0xb398b983b398b983b398b983b398b165b9539561) = box27928_13_gram16_run0 :=
  box27928_13_gram16_run0_eq

private def box27928_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram16_run0 0 0 1 9 (42199377190424) false).map Grid.toRows)
private def box27928_13_gram16_left : Option (Grid 12) := box27928_13_gram16_leftRows.map Grid.ofRows
private theorem box27928_13_gram16_left_eq : splitChild? row27928Orientation.signs box27928_13_gram16_run0 0 0 1 9 (42199377190424) false = box27928_13_gram16_left := by decide +kernel

private def box27928_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram16_run0 0 0 1 9 (42199377190424) true).map Grid.toRows)
private def box27928_13_gram16_right : Option (Grid 12) := box27928_13_gram16_rightRows.map Grid.ofRows
private theorem box27928_13_gram16_right_eq : splitChild? row27928Orientation.signs box27928_13_gram16_run0 0 0 1 9 (42199377190424) true = box27928_13_gram16_right := by decide +kernel

private def box27928_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram16_left.bind (run row27928Orientation.signs 32 0xb9419421b49092409420b19842b7b196b983b083b653b691b491b29142914091b06163a9b398b198b196b986b98394a1b6918691a3912190b398b198a196b69581938093b983b953609195619031))).map Grid.toRows)
private def box27928_13_gram17_run0 : Option (Grid 12) := box27928_13_gram17_run0Rows.map Grid.ofRows
private theorem box27928_13_gram17_run0_eq : (box27928_13_gram16_left.bind (run row27928Orientation.signs 32 0xb9419421b49092409420b19842b7b196b983b083b653b691b491b29142914091b06163a9b398b198b196b986b98394a1b6918691a3912190b398b198a196b69581938093b983b953609195619031)) = box27928_13_gram17_run0 := by decide +kernel

private def box27928_13_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram17_run0.bind (run row27928Orientation.signs 7 0xb9419421b49092409420b19842b7))).map Grid.toRows)
private def box27928_13_gram17_run32 : Option (Grid 12) := box27928_13_gram17_run32Rows.map Grid.ofRows
private theorem box27928_13_gram17_run32_eq : (box27928_13_gram17_run0.bind (run row27928Orientation.signs 7 0xb9419421b49092409420b19842b7)) = box27928_13_gram17_run32 := by decide +kernel

private theorem box27928_13_gram17_run : box27928_13_gram16_left.bind (run row27928Orientation.signs 39 0xb9419421b49092409420b19842b7b196b983b083b653b691b491b29142914091b06163a9b398b198b196b986b98394a1b6918691a3912190b398b198a196b69581938093b983b953609195619031) = box27928_13_gram17_run32 :=
  run_from_eq row27928Orientation.signs 32 7 0xb9419421b49092409420b19842b7b196b983b083b653b691b491b29142914091b06163a9b398b198b196b986b98394a1b6918691a3912190b398b198a196b69581938093b983b953609195619031 box27928_13_gram17_run0_eq (box27928_13_gram17_run32_eq)

def box27928_13_gram17 : Tree 12 := .close 39 0xb9419421b49092409420b19842b7b196b983b083b653b691b491b29142914091b06163a9b398b198b196b986b98394a1b6918691a3912190b398b198a196b69581938093b983b953609195619031
private theorem box27928_13_gram17_checked : box27928_13_gram17.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box27928_13_gram17_run (by decide +kernel)

private def box27928_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram16_right.bind (run row27928Orientation.signs 32 0xb983b083908380914091b06194a02190b398b986b186b695b9839083a0628091b398a296b986b695b98390838091409192612190b398b986b6959083b986b695b983608394a18691a2918091b398a19681938093b983b9536391609195619031))).map Grid.toRows)
private def box27928_13_gram18_run0 : Option (Grid 12) := box27928_13_gram18_run0Rows.map Grid.ofRows
private theorem box27928_13_gram18_run0_eq : (box27928_13_gram16_right.bind (run row27928Orientation.signs 32 0xb983b083908380914091b06194a02190b398b986b186b695b9839083a0628091b398a296b986b695b98390838091409192612190b398b986b6959083b986b695b983608394a18691a2918091b398a19681938093b983b9536391609195619031)) = box27928_13_gram18_run0 := by decide +kernel

private def box27928_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram18_run0.bind (run row27928Orientation.signs 16 0xb983b083908380914091b06194a02190b398b986b186b695b9839083a0628091))).map Grid.toRows)
private def box27928_13_gram18_run32 : Option (Grid 12) := box27928_13_gram18_run32Rows.map Grid.ofRows
private theorem box27928_13_gram18_run32_eq : (box27928_13_gram18_run0.bind (run row27928Orientation.signs 16 0xb983b083908380914091b06194a02190b398b986b186b695b9839083a0628091)) = box27928_13_gram18_run32 := by decide +kernel

private theorem box27928_13_gram18_run : box27928_13_gram16_right.bind (run row27928Orientation.signs 48 0xb983b083908380914091b06194a02190b398b986b186b695b9839083a0628091b398a296b986b695b98390838091409192612190b398b986b6959083b986b695b983608394a18691a2918091b398a19681938093b983b9536391609195619031) = box27928_13_gram18_run32 :=
  run_from_eq row27928Orientation.signs 32 16 0xb983b083908380914091b06194a02190b398b986b186b695b9839083a0628091b398a296b986b695b98390838091409192612190b398b986b6959083b986b695b983608394a18691a2918091b398a19681938093b983b9536391609195619031 box27928_13_gram18_run0_eq (box27928_13_gram18_run32_eq)

private def box27928_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram18_run32 0 0 1 6 (88290851980579) false).map Grid.toRows)
private def box27928_13_gram18_left : Option (Grid 12) := box27928_13_gram18_leftRows.map Grid.ofRows
private theorem box27928_13_gram18_left_eq : splitChild? row27928Orientation.signs box27928_13_gram18_run32 0 0 1 6 (88290851980579) false = box27928_13_gram18_left := by decide +kernel

private def box27928_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram18_run32 0 0 1 6 (88290851980579) true).map Grid.toRows)
private def box27928_13_gram18_right : Option (Grid 12) := box27928_13_gram18_rightRows.map Grid.ofRows
private theorem box27928_13_gram18_right_eq : splitChild? row27928Orientation.signs box27928_13_gram18_run32 0 0 1 6 (88290851980579) true = box27928_13_gram18_right := by decide +kernel

private def box27928_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram18_left.bind (run row27928Orientation.signs 32 0xba74ba5454b3b472a742439142915461536194a0b490b290642063a9b39842b7ba96b496b986b695b274b983b25394a1b4916491a3914291a09140915361b061603194a054a063b8b39842b7a596a296a196b986b186b695b295b0836083b953a062869163918091609140919561926152613261506194a0b490))).map Grid.toRows)
private def box27928_13_gram19_run0 : Option (Grid 12) := box27928_13_gram19_run0Rows.map Grid.ofRows
private theorem box27928_13_gram19_run0_eq : (box27928_13_gram18_left.bind (run row27928Orientation.signs 32 0xba74ba5454b3b472a742439142915461536194a0b490b290642063a9b39842b7ba96b496b986b695b274b983b25394a1b4916491a3914291a09140915361b061603194a054a063b8b39842b7a596a296a196b986b186b695b295b0836083b953a062869163918091609140919561926152613261506194a0b490)) = box27928_13_gram19_run0 := by decide +kernel

private def box27928_13_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram19_run0.bind (run row27928Orientation.signs 29 0xba74ba5454b3b472a742439142915461536194a0b490b290642063a9b39842b7ba96b496b986b695b274b983b25394a1b4916491a3914291a091))).map Grid.toRows)
private def box27928_13_gram19_run32 : Option (Grid 12) := box27928_13_gram19_run32Rows.map Grid.ofRows
private theorem box27928_13_gram19_run32_eq : (box27928_13_gram19_run0.bind (run row27928Orientation.signs 29 0xba74ba5454b3b472a742439142915461536194a0b490b290642063a9b39842b7ba96b496b986b695b274b983b25394a1b4916491a3914291a091)) = box27928_13_gram19_run32 := by decide +kernel

private theorem box27928_13_gram19_run : box27928_13_gram18_left.bind (run row27928Orientation.signs 61 0xba74ba5454b3b472a742439142915461536194a0b490b290642063a9b39842b7ba96b496b986b695b274b983b25394a1b4916491a3914291a09140915361b061603194a054a063b8b39842b7a596a296a196b986b186b695b295b0836083b953a062869163918091609140919561926152613261506194a0b490) = box27928_13_gram19_run32 :=
  run_from_eq row27928Orientation.signs 32 29 0xba74ba5454b3b472a742439142915461536194a0b490b290642063a9b39842b7ba96b496b986b695b274b983b25394a1b4916491a3914291a09140915361b061603194a054a063b8b39842b7a596a296a196b986b186b695b295b0836083b953a062869163918091609140919561926152613261506194a0b490 box27928_13_gram19_run0_eq (box27928_13_gram19_run32_eq)

def box27928_13_gram19 : Tree 12 := .close 61 0xba74ba5454b3b472a742439142915461536194a0b490b290642063a9b39842b7ba96b496b986b695b274b983b25394a1b4916491a3914291a09140915361b061603194a054a063b8b39842b7a596a296a196b986b186b695b295b0836083b953a062869163918091609140919561926152613261506194a0b490
private theorem box27928_13_gram19_checked : box27928_13_gram19.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box27928_13_gram19_run (by decide +kernel)

private def box27928_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram18_right.bind (run row27928Orientation.signs 22 0x6421642042b7b253b491649142914091536194a0b490b386b186b695b165a062869163916091956152613261))).map Grid.toRows)
private def box27928_13_gram20_run0 : Option (Grid 12) := box27928_13_gram20_run0Rows.map Grid.ofRows
private theorem box27928_13_gram20_run0_eq : (box27928_13_gram18_right.bind (run row27928Orientation.signs 22 0x6421642042b7b253b491649142914091536194a0b490b386b186b695b165a062869163916091956152613261)) = box27928_13_gram20_run0 := by decide +kernel

private theorem box27928_13_gram20_run : box27928_13_gram18_right.bind (run row27928Orientation.signs 22 0x6421642042b7b253b491649142914091536194a0b490b386b186b695b165a062869163916091956152613261) = box27928_13_gram20_run0 :=
  box27928_13_gram20_run0_eq

def box27928_13_gram20 : Tree 12 := .close 22 0x6421642042b7b253b491649142914091536194a0b490b386b186b695b165a062869163916091956152613261
private theorem box27928_13_gram20_checked : box27928_13_gram20.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box27928_13_gram20_run (by decide +kernel)

def box27928_13_gram18 : Tree 12 := .split 48 0xb983b083908380914091b06194a02190b398b986b186b695b9839083a0628091b398a296b986b695b98390838091409192612190b398b986b6959083b986b695b983608394a18691a2918091b398a19681938093b983b9536391609195619031 1 6 (88290851980579) box27928_13_gram19 box27928_13_gram20
private theorem box27928_13_gram18_checked : box27928_13_gram18.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box27928_13_gram18_run box27928_13_gram18_left_eq box27928_13_gram18_right_eq box27928_13_gram19_checked box27928_13_gram20_checked

def box27928_13_gram16 : Tree 12 := .split 10 0xb398b983b398b983b398b983b398b165b9539561 1 9 (42199377190424) box27928_13_gram17 box27928_13_gram18
private theorem box27928_13_gram16_checked : box27928_13_gram16.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box27928_13_gram16_run box27928_13_gram16_left_eq box27928_13_gram16_right_eq box27928_13_gram17_checked box27928_13_gram18_checked

def box27928_13_gram12 : Tree 12 := .split 4 0x9521819352612190 1 6 (79632486283686) box27928_13_gram13 box27928_13_gram16
private theorem box27928_13_gram12_checked : box27928_13_gram12.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box27928_13_gram12_run box27928_13_gram12_left_eq box27928_13_gram12_right_eq box27928_13_gram13_checked box27928_13_gram16_checked

private def box27928_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram11_right.bind (run row27928Orientation.signs 14 0xa09195218410a062a2918091609152612190a1968193608386919031))).map Grid.toRows)
private def box27928_13_gram21_run0 : Option (Grid 12) := box27928_13_gram21_run0Rows.map Grid.ofRows
private theorem box27928_13_gram21_run0_eq : (box27928_13_gram11_right.bind (run row27928Orientation.signs 14 0xa09195218410a062a2918091609152612190a1968193608386919031)) = box27928_13_gram21_run0 := by decide +kernel

private theorem box27928_13_gram21_run : box27928_13_gram11_right.bind (run row27928Orientation.signs 14 0xa09195218410a062a2918091609152612190a1968193608386919031) = box27928_13_gram21_run0 :=
  box27928_13_gram21_run0_eq

private def box27928_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram21_run0 0 0 1 6 (79632486283686) false).map Grid.toRows)
private def box27928_13_gram21_left : Option (Grid 12) := box27928_13_gram21_leftRows.map Grid.ofRows
private theorem box27928_13_gram21_left_eq : splitChild? row27928Orientation.signs box27928_13_gram21_run0 0 0 1 6 (79632486283686) false = box27928_13_gram21_left := by decide +kernel

private def box27928_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram21_run0 0 0 1 6 (79632486283686) true).map Grid.toRows)
private def box27928_13_gram21_right : Option (Grid 12) := box27928_13_gram21_rightRows.map Grid.ofRows
private theorem box27928_13_gram21_right_eq : splitChild? row27928Orientation.signs box27928_13_gram21_run0 0 0 1 6 (79632486283686) true = box27928_13_gram21_right := by decide +kernel

private def box27928_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram21_left.bind (run row27928Orientation.signs 1 0x6031))).map Grid.toRows)
private def box27928_13_gram22_run0 : Option (Grid 12) := box27928_13_gram22_run0Rows.map Grid.ofRows
private theorem box27928_13_gram22_run0_eq : (box27928_13_gram21_left.bind (run row27928Orientation.signs 1 0x6031)) = box27928_13_gram22_run0 := by decide +kernel

private theorem box27928_13_gram22_run : box27928_13_gram21_left.bind (run row27928Orientation.signs 1 0x6031) = box27928_13_gram22_run0 :=
  box27928_13_gram22_run0_eq

private def box27928_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram22_run0 0 0 1 9 (63230607287136) false).map Grid.toRows)
private def box27928_13_gram22_left : Option (Grid 12) := box27928_13_gram22_leftRows.map Grid.ofRows
private theorem box27928_13_gram22_left_eq : splitChild? row27928Orientation.signs box27928_13_gram22_run0 0 0 1 9 (63230607287136) false = box27928_13_gram22_left := by decide +kernel

private def box27928_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram22_run0 0 0 1 9 (63230607287136) true).map Grid.toRows)
private def box27928_13_gram22_right : Option (Grid 12) := box27928_13_gram22_rightRows.map Grid.ofRows
private theorem box27928_13_gram22_right_eq : splitChild? row27928Orientation.signs box27928_13_gram22_run0 0 0 1 9 (63230607287136) true = box27928_13_gram22_right := by decide +kernel

private def box27928_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram22_left.bind (run row27928Orientation.signs 32 0x42b7b472429194a0b490b290219042b7b986b695b274b983b283b0839083829142913291a091809140913261b05194a0b4902190b398b986b186b695b983b0839083a091809140919261b0512190b398b986b186b695b983908394a1869180915061b398a196b98681938691609195619031))).map Grid.toRows)
private def box27928_13_gram23_run0 : Option (Grid 12) := box27928_13_gram23_run0Rows.map Grid.ofRows
private theorem box27928_13_gram23_run0_eq : (box27928_13_gram22_left.bind (run row27928Orientation.signs 32 0x42b7b472429194a0b490b290219042b7b986b695b274b983b283b0839083829142913291a091809140913261b05194a0b4902190b398b986b186b695b983b0839083a091809140919261b0512190b398b986b186b695b983908394a1869180915061b398a196b98681938691609195619031)) = box27928_13_gram23_run0 := by decide +kernel

private def box27928_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram23_run0.bind (run row27928Orientation.signs 25 0x42b7b472429194a0b490b290219042b7b986b695b274b983b283b0839083829142913291a091809140913261b05194a0b490))).map Grid.toRows)
private def box27928_13_gram23_run32 : Option (Grid 12) := box27928_13_gram23_run32Rows.map Grid.ofRows
private theorem box27928_13_gram23_run32_eq : (box27928_13_gram23_run0.bind (run row27928Orientation.signs 25 0x42b7b472429194a0b490b290219042b7b986b695b274b983b283b0839083829142913291a091809140913261b05194a0b490)) = box27928_13_gram23_run32 := by decide +kernel

private theorem box27928_13_gram23_run : box27928_13_gram22_left.bind (run row27928Orientation.signs 57 0x42b7b472429194a0b490b290219042b7b986b695b274b983b283b0839083829142913291a091809140913261b05194a0b4902190b398b986b186b695b983b0839083a091809140919261b0512190b398b986b186b695b983908394a1869180915061b398a196b98681938691609195619031) = box27928_13_gram23_run32 :=
  run_from_eq row27928Orientation.signs 32 25 0x42b7b472429194a0b490b290219042b7b986b695b274b983b283b0839083829142913291a091809140913261b05194a0b4902190b398b986b186b695b983b0839083a091809140919261b0512190b398b986b186b695b983908394a1869180915061b398a196b98681938691609195619031 box27928_13_gram23_run0_eq (box27928_13_gram23_run32_eq)

def box27928_13_gram23 : Tree 12 := .close 57 0x42b7b472429194a0b490b290219042b7b986b695b274b983b283b0839083829142913291a091809140913261b05194a0b4902190b398b986b186b695b983b0839083a091809140919261b0512190b398b986b186b695b983908394a1869180915061b398a196b98681938691609195619031
private theorem box27928_13_gram23_checked : box27928_13_gram23.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box27928_13_gram23_run (by decide +kernel)

private def box27928_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram22_right.bind (run row27928Orientation.signs 32 0x82748472874284914291942084b742b7b2833261b4902190b386b695b98387324091926182613261b05194a0b986b386b186b6857364a06276426491439182914291329140918561852194a02190a296a06286918291a091409192615261506194a021907320b398a296a1968193b083a0626391a291329180916091956192619031))).map Grid.toRows)
private def box27928_13_gram24_run0 : Option (Grid 12) := box27928_13_gram24_run0Rows.map Grid.ofRows
private theorem box27928_13_gram24_run0_eq : (box27928_13_gram22_right.bind (run row27928Orientation.signs 32 0x82748472874284914291942084b742b7b2833261b4902190b386b695b98387324091926182613261b05194a0b986b386b186b6857364a06276426491439182914291329140918561852194a02190a296a06286918291a091409192615261506194a021907320b398a296a1968193b083a0626391a291329180916091956192619031)) = box27928_13_gram24_run0 := by decide +kernel

private def box27928_13_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram24_run0.bind (run row27928Orientation.signs 32 0x82748472874284914291942084b742b7b2833261b4902190b386b695b98387324091926182613261b05194a0b986b386b186b6857364a06276426491439182914291))).map Grid.toRows)
private def box27928_13_gram24_run32 : Option (Grid 12) := box27928_13_gram24_run32Rows.map Grid.ofRows
private theorem box27928_13_gram24_run32_eq : (box27928_13_gram24_run0.bind (run row27928Orientation.signs 32 0x82748472874284914291942084b742b7b2833261b4902190b386b695b98387324091926182613261b05194a0b986b386b186b6857364a06276426491439182914291)) = box27928_13_gram24_run32 := by decide +kernel

private def box27928_13_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram24_run32.bind (run row27928Orientation.signs 1 0x8274))).map Grid.toRows)
private def box27928_13_gram24_run64 : Option (Grid 12) := box27928_13_gram24_run64Rows.map Grid.ofRows
private theorem box27928_13_gram24_run64_eq : (box27928_13_gram24_run32.bind (run row27928Orientation.signs 1 0x8274)) = box27928_13_gram24_run64 := by decide +kernel

private theorem box27928_13_gram24_run : box27928_13_gram22_right.bind (run row27928Orientation.signs 65 0x82748472874284914291942084b742b7b2833261b4902190b386b695b98387324091926182613261b05194a0b986b386b186b6857364a06276426491439182914291329140918561852194a02190a296a06286918291a091409192615261506194a021907320b398a296a1968193b083a0626391a291329180916091956192619031) = box27928_13_gram24_run64 :=
  run_from_eq row27928Orientation.signs 32 33 0x82748472874284914291942084b742b7b2833261b4902190b386b695b98387324091926182613261b05194a0b986b386b186b6857364a06276426491439182914291329140918561852194a02190a296a06286918291a091409192615261506194a021907320b398a296a1968193b083a0626391a291329180916091956192619031 box27928_13_gram24_run0_eq (run_from_eq row27928Orientation.signs 32 1 0x82748472874284914291942084b742b7b2833261b4902190b386b695b98387324091926182613261b05194a0b986b386b186b6857364a06276426491439182914291 box27928_13_gram24_run32_eq (box27928_13_gram24_run64_eq))

def box27928_13_gram24 : Tree 12 := .close 65 0x82748472874284914291942084b742b7b2833261b4902190b386b695b98387324091926182613261b05194a0b986b386b186b6857364a06276426491439182914291329140918561852194a02190a296a06286918291a091409192615261506194a021907320b398a296a1968193b083a0626391a291329180916091956192619031
private theorem box27928_13_gram24_checked : box27928_13_gram24.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box27928_13_gram24_run (by decide +kernel)

def box27928_13_gram22 : Tree 12 := .split 1 0x6031 1 9 (63230607287136) box27928_13_gram23 box27928_13_gram24
private theorem box27928_13_gram22_checked : box27928_13_gram22.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram21_left = true :=
  Tree.checkToFrom_split_eq box27928_13_gram22_run box27928_13_gram22_left_eq box27928_13_gram22_right_eq box27928_13_gram23_checked box27928_13_gram24_checked

private def box27928_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram21_right.bind (run row27928Orientation.signs 25 0x409194a0409194a04091926194a08463a06264914391409194a0219094a6a296b165a0628691a29160914361926164316031))).map Grid.toRows)
private def box27928_13_gram25_run0 : Option (Grid 12) := box27928_13_gram25_run0Rows.map Grid.ofRows
private theorem box27928_13_gram25_run0_eq : (box27928_13_gram21_right.bind (run row27928Orientation.signs 25 0x409194a0409194a04091926194a08463a06264914391409194a0219094a6a296b165a0628691a29160914361926164316031)) = box27928_13_gram25_run0 := by decide +kernel

private theorem box27928_13_gram25_run : box27928_13_gram21_right.bind (run row27928Orientation.signs 25 0x409194a0409194a04091926194a08463a06264914391409194a0219094a6a296b165a0628691a29160914361926164316031) = box27928_13_gram25_run0 :=
  box27928_13_gram25_run0_eq

private def box27928_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram25_run0 0 0 1 9 (63230607287136) false).map Grid.toRows)
private def box27928_13_gram25_left : Option (Grid 12) := box27928_13_gram25_leftRows.map Grid.ofRows
private theorem box27928_13_gram25_left_eq : splitChild? row27928Orientation.signs box27928_13_gram25_run0 0 0 1 9 (63230607287136) false = box27928_13_gram25_left := by decide +kernel

private def box27928_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram25_run0 0 0 1 9 (63230607287136) true).map Grid.toRows)
private def box27928_13_gram25_right : Option (Grid 12) := box27928_13_gram25_rightRows.map Grid.ofRows
private theorem box27928_13_gram25_right_eq : splitChild? row27928Orientation.signs box27928_13_gram25_run0 0 0 1 9 (63230607287136) true = box27928_13_gram25_right := by decide +kernel

private def box27928_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram25_left.bind (run row27928Orientation.signs 32 0x8241219092408240942084b742b7b2839083b47287428491829142913291809140919261326194a0b4902190942084b742b7b986b386b695b274b983b283b0839083a0628742829142913291a09180916091409192613261b06194a0b4902190951042b7a296b986b486b386b186b6858764b983b283b08390836083a06276428491649182914291809160914091856192613261b0615061852194a02190a296b386b186b685908360835263a062869182913291a09180916091409185619261852194a02190b398a296a196819390835263a062869163918291329180916091409195619261903194a02190))).map Grid.toRows)
private def box27928_13_gram26_run0 : Option (Grid 12) := box27928_13_gram26_run0Rows.map Grid.ofRows
private theorem box27928_13_gram26_run0_eq : (box27928_13_gram25_left.bind (run row27928Orientation.signs 32 0x8241219092408240942084b742b7b2839083b47287428491829142913291809140919261326194a0b4902190942084b742b7b986b386b695b274b983b283b0839083a0628742829142913291a09180916091409192613261b06194a0b4902190951042b7a296b986b486b386b186b6858764b983b283b08390836083a06276428491649182914291809160914091856192613261b0615061852194a02190a296b386b186b685908360835263a062869182913291a09180916091409185619261852194a02190b398a296a196819390835263a062869163918291329180916091409195619261903194a02190)) = box27928_13_gram26_run0 := by decide +kernel

private def box27928_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram26_run0.bind (run row27928Orientation.signs 32 0x8241219092408240942084b742b7b2839083b47287428491829142913291809140919261326194a0b4902190942084b742b7b986b386b695b274b983b283b0839083a0628742829142913291a09180916091409192613261b06194a0b4902190951042b7a296b986b486b386b186b6858764b983b283b08390836083a06276428491649182914291809160914091856192613261b0615061852194a02190a296b386b186b685908360835263))).map Grid.toRows)
private def box27928_13_gram26_run32 : Option (Grid 12) := box27928_13_gram26_run32Rows.map Grid.ofRows
private theorem box27928_13_gram26_run32_eq : (box27928_13_gram26_run0.bind (run row27928Orientation.signs 32 0x8241219092408240942084b742b7b2839083b47287428491829142913291809140919261326194a0b4902190942084b742b7b986b386b695b274b983b283b0839083a0628742829142913291a09180916091409192613261b06194a0b4902190951042b7a296b986b486b386b186b6858764b983b283b08390836083a06276428491649182914291809160914091856192613261b0615061852194a02190a296b386b186b685908360835263)) = box27928_13_gram26_run32 := by decide +kernel

private def box27928_13_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram26_run32.bind (run row27928Orientation.signs 32 0x8241219092408240942084b742b7b2839083b47287428491829142913291809140919261326194a0b4902190942084b742b7b986b386b695b274b983b283b0839083a0628742829142913291a09180916091409192613261b06194a0b4902190951042b7a296b986b486b386))).map Grid.toRows)
private def box27928_13_gram26_run64 : Option (Grid 12) := box27928_13_gram26_run64Rows.map Grid.ofRows
private theorem box27928_13_gram26_run64_eq : (box27928_13_gram26_run32.bind (run row27928Orientation.signs 32 0x8241219092408240942084b742b7b2839083b47287428491829142913291809140919261326194a0b4902190942084b742b7b986b386b695b274b983b283b0839083a0628742829142913291a09180916091409192613261b06194a0b4902190951042b7a296b986b486b386)) = box27928_13_gram26_run64 := by decide +kernel

private def box27928_13_gram26_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram26_run64.bind (run row27928Orientation.signs 22 0x8241219092408240942084b742b7b2839083b47287428491829142913291809140919261326194a0b4902190))).map Grid.toRows)
private def box27928_13_gram26_run96 : Option (Grid 12) := box27928_13_gram26_run96Rows.map Grid.ofRows
private theorem box27928_13_gram26_run96_eq : (box27928_13_gram26_run64.bind (run row27928Orientation.signs 22 0x8241219092408240942084b742b7b2839083b47287428491829142913291809140919261326194a0b4902190)) = box27928_13_gram26_run96 := by decide +kernel

private theorem box27928_13_gram26_run : box27928_13_gram25_left.bind (run row27928Orientation.signs 118 0x8241219092408240942084b742b7b2839083b47287428491829142913291809140919261326194a0b4902190942084b742b7b986b386b695b274b983b283b0839083a0628742829142913291a09180916091409192613261b06194a0b4902190951042b7a296b986b486b386b186b6858764b983b283b08390836083a06276428491649182914291809160914091856192613261b0615061852194a02190a296b386b186b685908360835263a062869182913291a09180916091409185619261852194a02190b398a296a196819390835263a062869163918291329180916091409195619261903194a02190) = box27928_13_gram26_run96 :=
  run_from_eq row27928Orientation.signs 32 86 0x8241219092408240942084b742b7b2839083b47287428491829142913291809140919261326194a0b4902190942084b742b7b986b386b695b274b983b283b0839083a0628742829142913291a09180916091409192613261b06194a0b4902190951042b7a296b986b486b386b186b6858764b983b283b08390836083a06276428491649182914291809160914091856192613261b0615061852194a02190a296b386b186b685908360835263a062869182913291a09180916091409185619261852194a02190b398a296a196819390835263a062869163918291329180916091409195619261903194a02190 box27928_13_gram26_run0_eq (run_from_eq row27928Orientation.signs 32 54 0x8241219092408240942084b742b7b2839083b47287428491829142913291809140919261326194a0b4902190942084b742b7b986b386b695b274b983b283b0839083a0628742829142913291a09180916091409192613261b06194a0b4902190951042b7a296b986b486b386b186b6858764b983b283b08390836083a06276428491649182914291809160914091856192613261b0615061852194a02190a296b386b186b685908360835263 box27928_13_gram26_run32_eq (run_from_eq row27928Orientation.signs 32 22 0x8241219092408240942084b742b7b2839083b47287428491829142913291809140919261326194a0b4902190942084b742b7b986b386b695b274b983b283b0839083a0628742829142913291a09180916091409192613261b06194a0b4902190951042b7a296b986b486b386 box27928_13_gram26_run64_eq (box27928_13_gram26_run96_eq)))

def box27928_13_gram26 : Tree 12 := .close 118 0x8241219092408240942084b742b7b2839083b47287428491829142913291809140919261326194a0b4902190942084b742b7b986b386b695b274b983b283b0839083a0628742829142913291a09180916091409192613261b06194a0b4902190951042b7a296b986b486b386b186b6858764b983b283b08390836083a06276428491649182914291809160914091856192613261b0615061852194a02190a296b386b186b685908360835263a062869182913291a09180916091409185619261852194a02190b398a296a196819390835263a062869163918291329180916091409195619261903194a02190
private theorem box27928_13_gram26_checked : box27928_13_gram26.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box27928_13_gram26_run (by decide +kernel)

private def box27928_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram25_right.bind (run row27928Orientation.signs 32 0x827484728491942042b7b486b685b283b3828472874287328691849164918291429132914091856192613261b2518621852194a0219052962196736481937362a0627642869164916391439182914291329160914091956194619261903194a02190))).map Grid.toRows)
private def box27928_13_gram27_run0 : Option (Grid 12) := box27928_13_gram27_run0Rows.map Grid.ofRows
private theorem box27928_13_gram27_run0_eq : (box27928_13_gram25_right.bind (run row27928Orientation.signs 32 0x827484728491942042b7b486b685b283b3828472874287328691849164918291429132914091856192613261b2518621852194a0219052962196736481937362a0627642869164916391439182914291329160914091956194619261903194a02190)) = box27928_13_gram27_run0 := by decide +kernel

private def box27928_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram27_run0.bind (run row27928Orientation.signs 17 0x827484728491942042b7b486b685b283b38284728742873286918491649182914291))).map Grid.toRows)
private def box27928_13_gram27_run32 : Option (Grid 12) := box27928_13_gram27_run32Rows.map Grid.ofRows
private theorem box27928_13_gram27_run32_eq : (box27928_13_gram27_run0.bind (run row27928Orientation.signs 17 0x827484728491942042b7b486b685b283b38284728742873286918491649182914291)) = box27928_13_gram27_run32 := by decide +kernel

private theorem box27928_13_gram27_run : box27928_13_gram25_right.bind (run row27928Orientation.signs 49 0x827484728491942042b7b486b685b283b3828472874287328691849164918291429132914091856192613261b2518621852194a0219052962196736481937362a0627642869164916391439182914291329160914091956194619261903194a02190) = box27928_13_gram27_run32 :=
  run_from_eq row27928Orientation.signs 32 17 0x827484728491942042b7b486b685b283b3828472874287328691849164918291429132914091856192613261b2518621852194a0219052962196736481937362a0627642869164916391439182914291329160914091956194619261903194a02190 box27928_13_gram27_run0_eq (box27928_13_gram27_run32_eq)

def box27928_13_gram27 : Tree 12 := .close 49 0x827484728491942042b7b486b685b283b3828472874287328691849164918291429132914091856192613261b2518621852194a0219052962196736481937362a0627642869164916391439182914291329160914091956194619261903194a02190
private theorem box27928_13_gram27_checked : box27928_13_gram27.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box27928_13_gram27_run (by decide +kernel)

def box27928_13_gram25 : Tree 12 := .split 25 0x409194a0409194a04091926194a08463a06264914391409194a0219094a6a296b165a0628691a29160914361926164316031 1 9 (63230607287136) box27928_13_gram26 box27928_13_gram27
private theorem box27928_13_gram25_checked : box27928_13_gram25.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box27928_13_gram25_run box27928_13_gram25_left_eq box27928_13_gram25_right_eq box27928_13_gram26_checked box27928_13_gram27_checked

def box27928_13_gram21 : Tree 12 := .split 14 0xa09195218410a062a2918091609152612190a1968193608386919031 1 6 (79632486283686) box27928_13_gram22 box27928_13_gram25
private theorem box27928_13_gram21_checked : box27928_13_gram21.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box27928_13_gram21_run box27928_13_gram21_left_eq box27928_13_gram21_right_eq box27928_13_gram22_checked box27928_13_gram25_checked

def box27928_13_gram11 : Tree 12 := .split 0 0x0 1 9 (52714992238780) box27928_13_gram12 box27928_13_gram21
theorem box27928_13_gram11_checked : box27928_13_gram11.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box27928_13_gram11_run box27928_13_gram11_left_eq box27928_13_gram11_right_eq box27928_13_gram12_checked box27928_13_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
