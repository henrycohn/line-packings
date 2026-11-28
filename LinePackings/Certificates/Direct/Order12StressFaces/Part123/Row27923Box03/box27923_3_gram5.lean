module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box03.Bounds

/-! # Gram checks for row 27923 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27923_3_gram5_run : box27923_3_gram4_left.bind (run row27923Orientation.signs 0 0x0) = box27923_3_gram4_left :=
  run_from_zero row27923Orientation.signs 0 box27923_3_gram4_left

private def box27923_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_3_gram4_left 0 0 1 7 (-63937605559043) false).map Grid.toRows)
private def box27923_3_gram5_left : Option (Grid 12) := box27923_3_gram5_leftRows.map Grid.ofRows
private theorem box27923_3_gram5_left_eq : splitChild? row27923Orientation.signs box27923_3_gram4_left 0 0 1 7 (-63937605559043) false = box27923_3_gram5_left := by decide +kernel

private def box27923_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_3_gram4_left 0 0 1 7 (-63937605559043) true).map Grid.toRows)
private def box27923_3_gram5_right : Option (Grid 12) := box27923_3_gram5_rightRows.map Grid.ofRows
private theorem box27923_3_gram5_right_eq : splitChild? row27923Orientation.signs box27923_3_gram4_left 0 0 1 7 (-63937605559043) true = box27923_3_gram5_right := by decide +kernel

private theorem box27923_3_gram6_run : box27923_3_gram5_left.bind (run row27923Orientation.signs 0 0x0) = box27923_3_gram5_left :=
  run_from_zero row27923Orientation.signs 0 box27923_3_gram5_left

private def box27923_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_3_gram5_left 0 0 3 7 (67434296973385) false).map Grid.toRows)
private def box27923_3_gram6_left : Option (Grid 12) := box27923_3_gram6_leftRows.map Grid.ofRows
private theorem box27923_3_gram6_left_eq : splitChild? row27923Orientation.signs box27923_3_gram5_left 0 0 3 7 (67434296973385) false = box27923_3_gram6_left := by decide +kernel

private def box27923_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_3_gram5_left 0 0 3 7 (67434296973385) true).map Grid.toRows)
private def box27923_3_gram6_right : Option (Grid 12) := box27923_3_gram6_rightRows.map Grid.ofRows
private theorem box27923_3_gram6_right_eq : splitChild? row27923Orientation.signs box27923_3_gram5_left 0 0 3 7 (67434296973385) true = box27923_3_gram6_right := by decide +kernel

private def box27923_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram6_left.bind (run row27923Orientation.signs 2 0x73b8b753))).map Grid.toRows)
private def box27923_3_gram7_run0 : Option (Grid 12) := box27923_3_gram7_run0Rows.map Grid.ofRows
private theorem box27923_3_gram7_run0_eq : (box27923_3_gram6_left.bind (run row27923Orientation.signs 2 0x73b8b753)) = box27923_3_gram7_run0 := by decide +kernel

private theorem box27923_3_gram7_run : box27923_3_gram6_left.bind (run row27923Orientation.signs 2 0x73b8b753) = box27923_3_gram7_run0 :=
  box27923_3_gram7_run0_eq

def box27923_3_gram7 : Tree 12 := .close 2 0x73b8b753
private theorem box27923_3_gram7_checked : box27923_3_gram7.checkToFrom row27923Orientation.signs (fun _ => false) box27923_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box27923_3_gram7_run (by decide +kernel)

private def box27923_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram6_right.bind (run row27923Orientation.signs 2 0xb783b753))).map Grid.toRows)
private def box27923_3_gram8_run0 : Option (Grid 12) := box27923_3_gram8_run0Rows.map Grid.ofRows
private theorem box27923_3_gram8_run0_eq : (box27923_3_gram6_right.bind (run row27923Orientation.signs 2 0xb783b753)) = box27923_3_gram8_run0 := by decide +kernel

private theorem box27923_3_gram8_run : box27923_3_gram6_right.bind (run row27923Orientation.signs 2 0xb783b753) = box27923_3_gram8_run0 :=
  box27923_3_gram8_run0_eq

private def box27923_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_3_gram8_run0 0 0 1 7 (-87492275760244) false).map Grid.toRows)
private def box27923_3_gram8_left : Option (Grid 12) := box27923_3_gram8_leftRows.map Grid.ofRows
private theorem box27923_3_gram8_left_eq : splitChild? row27923Orientation.signs box27923_3_gram8_run0 0 0 1 7 (-87492275760244) false = box27923_3_gram8_left := by decide +kernel

private def box27923_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_3_gram8_run0 0 0 1 7 (-87492275760244) true).map Grid.toRows)
private def box27923_3_gram8_right : Option (Grid 12) := box27923_3_gram8_rightRows.map Grid.ofRows
private theorem box27923_3_gram8_right_eq : splitChild? row27923Orientation.signs box27923_3_gram8_run0 0 0 1 7 (-87492275760244) true = box27923_3_gram8_right := by decide +kernel

private def box27923_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram8_left.bind (run row27923Orientation.signs 9 0x321092838273857185412130547182713271))).map Grid.toRows)
private def box27923_3_gram9_run0 : Option (Grid 12) := box27923_3_gram9_run0Rows.map Grid.ofRows
private theorem box27923_3_gram9_run0_eq : (box27923_3_gram8_left.bind (run row27923Orientation.signs 9 0x321092838273857185412130547182713271)) = box27923_3_gram9_run0 := by decide +kernel

private theorem box27923_3_gram9_run : box27923_3_gram8_left.bind (run row27923Orientation.signs 9 0x321092838273857185412130547182713271) = box27923_3_gram9_run0 :=
  box27923_3_gram9_run0_eq

private def box27923_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_3_gram9_run0 0 0 3 7 (90406185272195) false).map Grid.toRows)
private def box27923_3_gram9_left : Option (Grid 12) := box27923_3_gram9_leftRows.map Grid.ofRows
private theorem box27923_3_gram9_left_eq : splitChild? row27923Orientation.signs box27923_3_gram9_run0 0 0 3 7 (90406185272195) false = box27923_3_gram9_left := by decide +kernel

private def box27923_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_3_gram9_run0 0 0 3 7 (90406185272195) true).map Grid.toRows)
private def box27923_3_gram9_right : Option (Grid 12) := box27923_3_gram9_rightRows.map Grid.ofRows
private theorem box27923_3_gram9_right_eq : splitChild? row27923Orientation.signs box27923_3_gram9_run0 0 0 3 7 (90406185272195) true = box27923_3_gram9_right := by decide +kernel

private def box27923_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram9_left.bind (run row27923Orientation.signs 32 0x926596a465b364b395739273527363b2659294724372965263529532b4814271b2514251b23153212130321043b8b39895b75297329792b6b475b17565b3b783b9739573b2739273b7536352b152b231532196502130321095b8b398b17565b3b783b97385739073b75365b260b26352b152605232b170b150b1b231b0315321213063203210b398b175b783b973b273b75360b2b152605232b1b0517051b2315321502121303210b398b175b783b973b27332b150b121303210b398b175b783b973b273b15232b1b231b0312130b398b175b783b973b273b398b7839783b973b073b7537031))).map Grid.toRows)
private def box27923_3_gram10_run0 : Option (Grid 12) := box27923_3_gram10_run0Rows.map Grid.ofRows
private theorem box27923_3_gram10_run0_eq : (box27923_3_gram9_left.bind (run row27923Orientation.signs 32 0x926596a465b364b395739273527363b2659294724372965263529532b4814271b2514251b23153212130321043b8b39895b75297329792b6b475b17565b3b783b9739573b2739273b7536352b152b231532196502130321095b8b398b17565b3b783b97385739073b75365b260b26352b152605232b170b150b1b231b0315321213063203210b398b175b783b973b273b75360b2b152605232b1b0517051b2315321502121303210b398b175b783b973b27332b150b121303210b398b175b783b973b273b15232b1b231b0312130b398b175b783b973b273b398b7839783b973b073b7537031)) = box27923_3_gram10_run0 := by decide +kernel

private def box27923_3_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram10_run0.bind (run row27923Orientation.signs 32 0x926596a465b364b395739273527363b2659294724372965263529532b4814271b2514251b23153212130321043b8b39895b75297329792b6b475b17565b3b783b9739573b2739273b7536352b152b231532196502130321095b8b398b17565b3b783b97385739073b75365b260b26352b152605232b170b150b1b231b0315321213063203210b398b175b783b973b273b75360b2b152605232b1b0517051b231532150212130))).map Grid.toRows)
private def box27923_3_gram10_run32 : Option (Grid 12) := box27923_3_gram10_run32Rows.map Grid.ofRows
private theorem box27923_3_gram10_run32_eq : (box27923_3_gram10_run0.bind (run row27923Orientation.signs 32 0x926596a465b364b395739273527363b2659294724372965263529532b4814271b2514251b23153212130321043b8b39895b75297329792b6b475b17565b3b783b9739573b2739273b7536352b152b231532196502130321095b8b398b17565b3b783b97385739073b75365b260b26352b152605232b170b150b1b231b0315321213063203210b398b175b783b973b273b75360b2b152605232b1b0517051b231532150212130)) = box27923_3_gram10_run32 := by decide +kernel

private def box27923_3_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram10_run32.bind (run row27923Orientation.signs 32 0x926596a465b364b395739273527363b2659294724372965263529532b4814271b2514251b23153212130321043b8b39895b75297329792b6b475b17565b3b783b9739573b2739273b7536352b152b231532196502130321095b8b398b17565b3b783b9738573))).map Grid.toRows)
private def box27923_3_gram10_run64 : Option (Grid 12) := box27923_3_gram10_run64Rows.map Grid.ofRows
private theorem box27923_3_gram10_run64_eq : (box27923_3_gram10_run32.bind (run row27923Orientation.signs 32 0x926596a465b364b395739273527363b2659294724372965263529532b4814271b2514251b23153212130321043b8b39895b75297329792b6b475b17565b3b783b9739573b2739273b7536352b152b231532196502130321095b8b398b17565b3b783b9738573)) = box27923_3_gram10_run64 := by decide +kernel

private def box27923_3_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram10_run64.bind (run row27923Orientation.signs 19 0x926596a465b364b395739273527363b2659294724372965263529532b4814271b2514251b231))).map Grid.toRows)
private def box27923_3_gram10_run96 : Option (Grid 12) := box27923_3_gram10_run96Rows.map Grid.ofRows
private theorem box27923_3_gram10_run96_eq : (box27923_3_gram10_run64.bind (run row27923Orientation.signs 19 0x926596a465b364b395739273527363b2659294724372965263529532b4814271b2514251b231)) = box27923_3_gram10_run96 := by decide +kernel

private theorem box27923_3_gram10_run : box27923_3_gram9_left.bind (run row27923Orientation.signs 115 0x926596a465b364b395739273527363b2659294724372965263529532b4814271b2514251b23153212130321043b8b39895b75297329792b6b475b17565b3b783b9739573b2739273b7536352b152b231532196502130321095b8b398b17565b3b783b97385739073b75365b260b26352b152605232b170b150b1b231b0315321213063203210b398b175b783b973b273b75360b2b152605232b1b0517051b2315321502121303210b398b175b783b973b27332b150b121303210b398b175b783b973b273b15232b1b231b0312130b398b175b783b973b273b398b7839783b973b073b7537031) = box27923_3_gram10_run96 :=
  run_from_eq row27923Orientation.signs 32 83 0x926596a465b364b395739273527363b2659294724372965263529532b4814271b2514251b23153212130321043b8b39895b75297329792b6b475b17565b3b783b9739573b2739273b7536352b152b231532196502130321095b8b398b17565b3b783b97385739073b75365b260b26352b152605232b170b150b1b231b0315321213063203210b398b175b783b973b273b75360b2b152605232b1b0517051b2315321502121303210b398b175b783b973b27332b150b121303210b398b175b783b973b273b15232b1b231b0312130b398b175b783b973b273b398b7839783b973b073b7537031 box27923_3_gram10_run0_eq (run_from_eq row27923Orientation.signs 32 51 0x926596a465b364b395739273527363b2659294724372965263529532b4814271b2514251b23153212130321043b8b39895b75297329792b6b475b17565b3b783b9739573b2739273b7536352b152b231532196502130321095b8b398b17565b3b783b97385739073b75365b260b26352b152605232b170b150b1b231b0315321213063203210b398b175b783b973b273b75360b2b152605232b1b0517051b231532150212130 box27923_3_gram10_run32_eq (run_from_eq row27923Orientation.signs 32 19 0x926596a465b364b395739273527363b2659294724372965263529532b4814271b2514251b23153212130321043b8b39895b75297329792b6b475b17565b3b783b9739573b2739273b7536352b152b231532196502130321095b8b398b17565b3b783b9738573 box27923_3_gram10_run64_eq (box27923_3_gram10_run96_eq)))

def box27923_3_gram10 : Tree 12 := .close 115 0x926596a465b364b395739273527363b2659294724372965263529532b4814271b2514251b23153212130321043b8b39895b75297329792b6b475b17565b3b783b9739573b2739273b7536352b152b231532196502130321095b8b398b17565b3b783b97385739073b75365b260b26352b152605232b170b150b1b231b0315321213063203210b398b175b783b973b273b75360b2b152605232b1b0517051b2315321502121303210b398b175b783b973b27332b150b121303210b398b175b783b973b273b15232b1b231b0312130b398b175b783b973b273b398b7839783b973b073b7537031
private theorem box27923_3_gram10_checked : box27923_3_gram10.checkToFrom row27923Orientation.signs (fun _ => false) box27923_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box27923_3_gram10_run (by decide +kernel)

private def box27923_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram9_right.bind (run row27923Orientation.signs 32 0x916296526152953265329132527153212130321032976395926565b39283957365929652635252715321965021303210b39865b39283b97395738273b75365b2635252715321213063203210b2836052527121303210509795739073b2537032532150212130321095b89783b973217332717031))).map Grid.toRows)
private def box27923_3_gram11_run0 : Option (Grid 12) := box27923_3_gram11_run0Rows.map Grid.ofRows
private theorem box27923_3_gram11_run0_eq : (box27923_3_gram9_right.bind (run row27923Orientation.signs 32 0x916296526152953265329132527153212130321032976395926565b39283957365929652635252715321965021303210b39865b39283b97395738273b75365b2635252715321213063203210b2836052527121303210509795739073b2537032532150212130321095b89783b973217332717031)) = box27923_3_gram11_run0 := by decide +kernel

private def box27923_3_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram11_run0.bind (run row27923Orientation.signs 26 0x916296526152953265329132527153212130321032976395926565b39283957365929652635252715321965021303210b39865b3))).map Grid.toRows)
private def box27923_3_gram11_run32 : Option (Grid 12) := box27923_3_gram11_run32Rows.map Grid.ofRows
private theorem box27923_3_gram11_run32_eq : (box27923_3_gram11_run0.bind (run row27923Orientation.signs 26 0x916296526152953265329132527153212130321032976395926565b39283957365929652635252715321965021303210b39865b3)) = box27923_3_gram11_run32 := by decide +kernel

private theorem box27923_3_gram11_run : box27923_3_gram9_right.bind (run row27923Orientation.signs 58 0x916296526152953265329132527153212130321032976395926565b39283957365929652635252715321965021303210b39865b39283b97395738273b75365b2635252715321213063203210b2836052527121303210509795739073b2537032532150212130321095b89783b973217332717031) = box27923_3_gram11_run32 :=
  run_from_eq row27923Orientation.signs 32 26 0x916296526152953265329132527153212130321032976395926565b39283957365929652635252715321965021303210b39865b39283b97395738273b75365b2635252715321213063203210b2836052527121303210509795739073b2537032532150212130321095b89783b973217332717031 box27923_3_gram11_run0_eq (box27923_3_gram11_run32_eq)

def box27923_3_gram11 : Tree 12 := .close 58 0x916296526152953265329132527153212130321032976395926565b39283957365929652635252715321965021303210b39865b39283b97395738273b75365b2635252715321213063203210b2836052527121303210509795739073b2537032532150212130321095b89783b973217332717031
private theorem box27923_3_gram11_checked : box27923_3_gram11.checkToFrom row27923Orientation.signs (fun _ => false) box27923_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box27923_3_gram11_run (by decide +kernel)

def box27923_3_gram9 : Tree 12 := .split 9 0x321092838273857185412130547182713271 3 7 (90406185272195) box27923_3_gram10 box27923_3_gram11
private theorem box27923_3_gram9_checked : box27923_3_gram9.checkToFrom row27923Orientation.signs (fun _ => false) box27923_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box27923_3_gram9_run box27923_3_gram9_left_eq box27923_3_gram9_right_eq box27923_3_gram10_checked box27923_3_gram11_checked

private def box27923_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram8_right.bind (run row27923Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box27923_3_gram12_run0 : Option (Grid 12) := box27923_3_gram12_run0Rows.map Grid.ofRows
private theorem box27923_3_gram12_run0_eq : (box27923_3_gram8_right.bind (run row27923Orientation.signs 2 0x85415471)) = box27923_3_gram12_run0 := by decide +kernel

private theorem box27923_3_gram12_run : box27923_3_gram8_right.bind (run row27923Orientation.signs 2 0x85415471) = box27923_3_gram12_run0 :=
  box27923_3_gram12_run0_eq

private def box27923_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_3_gram12_run0 0 0 3 7 (90406185272195) false).map Grid.toRows)
private def box27923_3_gram12_left : Option (Grid 12) := box27923_3_gram12_leftRows.map Grid.ofRows
private theorem box27923_3_gram12_left_eq : splitChild? row27923Orientation.signs box27923_3_gram12_run0 0 0 3 7 (90406185272195) false = box27923_3_gram12_left := by decide +kernel

private def box27923_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_3_gram12_run0 0 0 3 7 (90406185272195) true).map Grid.toRows)
private def box27923_3_gram12_right : Option (Grid 12) := box27923_3_gram12_rightRows.map Grid.ofRows
private theorem box27923_3_gram12_right_eq : splitChild? row27923Orientation.signs box27923_3_gram12_run0 0 0 3 7 (90406185272195) true = box27923_3_gram12_right := by decide +kernel

private def box27923_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram12_left.bind (run row27923Orientation.signs 32 0x21a8a2b6ba84a1748193b27332b1a891a791ba81b4818271b73121b0321073b891b8b398b198b475b175b084a1748193b783b273a891a7918091b9814081b731b03121b0a8b991b8ba98b398b198b475b17580b4b084a1748193b783b273a7918091b981b4814081b731b031321091b8b398b198b175a1748193b783a791b98121b091b8b398b198b17580b4a194b0848193b783b273b9819471b03194b891b8b398b475b1758193b7838091b98191b8b398b198b1758193b783b981b39891b7b175b783b981b398b198b175b7839783b97391738173b073b75353717031))).map Grid.toRows)
private def box27923_3_gram13_run0 : Option (Grid 12) := box27923_3_gram13_run0Rows.map Grid.ofRows
private theorem box27923_3_gram13_run0_eq : (box27923_3_gram12_left.bind (run row27923Orientation.signs 32 0x21a8a2b6ba84a1748193b27332b1a891a791ba81b4818271b73121b0321073b891b8b398b198b475b175b084a1748193b783b273a891a7918091b9814081b731b03121b0a8b991b8ba98b398b198b475b17580b4b084a1748193b783b273a7918091b981b4814081b731b031321091b8b398b198b175a1748193b783a791b98121b091b8b398b198b17580b4a194b0848193b783b273b9819471b03194b891b8b398b475b1758193b7838091b98191b8b398b198b1758193b783b981b39891b7b175b783b981b398b198b175b7839783b97391738173b073b75353717031)) = box27923_3_gram13_run0 := by decide +kernel

private def box27923_3_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram13_run0.bind (run row27923Orientation.signs 32 0x21a8a2b6ba84a1748193b27332b1a891a791ba81b4818271b73121b0321073b891b8b398b198b475b175b084a1748193b783b273a891a7918091b9814081b731b03121b0a8b991b8ba98b398b198b475b17580b4b084a1748193b783b273a7918091b981b4814081b731b031321091b8b398b198b175a1748193b783a791b98121b091b8b398b198b17580b4a194b0848193b783b273b9819471b03194b8))).map Grid.toRows)
private def box27923_3_gram13_run32 : Option (Grid 12) := box27923_3_gram13_run32Rows.map Grid.ofRows
private theorem box27923_3_gram13_run32_eq : (box27923_3_gram13_run0.bind (run row27923Orientation.signs 32 0x21a8a2b6ba84a1748193b27332b1a891a791ba81b4818271b73121b0321073b891b8b398b198b475b175b084a1748193b783b273a891a7918091b9814081b731b03121b0a8b991b8ba98b398b198b475b17580b4b084a1748193b783b273a7918091b981b4814081b731b031321091b8b398b198b175a1748193b783a791b98121b091b8b398b198b17580b4a194b0848193b783b273b9819471b03194b8)) = box27923_3_gram13_run32 := by decide +kernel

private def box27923_3_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram13_run32.bind (run row27923Orientation.signs 32 0x21a8a2b6ba84a1748193b27332b1a891a791ba81b4818271b73121b0321073b891b8b398b198b475b175b084a1748193b783b273a891a7918091b9814081b731b03121b0a8b991b8ba98b398b198b475b17580b4b084a1748193b783b273))).map Grid.toRows)
private def box27923_3_gram13_run64 : Option (Grid 12) := box27923_3_gram13_run64Rows.map Grid.ofRows
private theorem box27923_3_gram13_run64_eq : (box27923_3_gram13_run32.bind (run row27923Orientation.signs 32 0x21a8a2b6ba84a1748193b27332b1a891a791ba81b4818271b73121b0321073b891b8b398b198b475b175b084a1748193b783b273a891a7918091b9814081b731b03121b0a8b991b8ba98b398b198b475b17580b4b084a1748193b783b273)) = box27923_3_gram13_run64 := by decide +kernel

private def box27923_3_gram13_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram13_run64.bind (run row27923Orientation.signs 15 0x21a8a2b6ba84a1748193b27332b1a891a791ba81b4818271b73121b03210))).map Grid.toRows)
private def box27923_3_gram13_run96 : Option (Grid 12) := box27923_3_gram13_run96Rows.map Grid.ofRows
private theorem box27923_3_gram13_run96_eq : (box27923_3_gram13_run64.bind (run row27923Orientation.signs 15 0x21a8a2b6ba84a1748193b27332b1a891a791ba81b4818271b73121b03210)) = box27923_3_gram13_run96 := by decide +kernel

private theorem box27923_3_gram13_run : box27923_3_gram12_left.bind (run row27923Orientation.signs 111 0x21a8a2b6ba84a1748193b27332b1a891a791ba81b4818271b73121b0321073b891b8b398b198b475b175b084a1748193b783b273a891a7918091b9814081b731b03121b0a8b991b8ba98b398b198b475b17580b4b084a1748193b783b273a7918091b981b4814081b731b031321091b8b398b198b175a1748193b783a791b98121b091b8b398b198b17580b4a194b0848193b783b273b9819471b03194b891b8b398b475b1758193b7838091b98191b8b398b198b1758193b783b981b39891b7b175b783b981b398b198b175b7839783b97391738173b073b75353717031) = box27923_3_gram13_run96 :=
  run_from_eq row27923Orientation.signs 32 79 0x21a8a2b6ba84a1748193b27332b1a891a791ba81b4818271b73121b0321073b891b8b398b198b475b175b084a1748193b783b273a891a7918091b9814081b731b03121b0a8b991b8ba98b398b198b475b17580b4b084a1748193b783b273a7918091b981b4814081b731b031321091b8b398b198b175a1748193b783a791b98121b091b8b398b198b17580b4a194b0848193b783b273b9819471b03194b891b8b398b475b1758193b7838091b98191b8b398b198b1758193b783b981b39891b7b175b783b981b398b198b175b7839783b97391738173b073b75353717031 box27923_3_gram13_run0_eq (run_from_eq row27923Orientation.signs 32 47 0x21a8a2b6ba84a1748193b27332b1a891a791ba81b4818271b73121b0321073b891b8b398b198b475b175b084a1748193b783b273a891a7918091b9814081b731b03121b0a8b991b8ba98b398b198b475b17580b4b084a1748193b783b273a7918091b981b4814081b731b031321091b8b398b198b175a1748193b783a791b98121b091b8b398b198b17580b4a194b0848193b783b273b9819471b03194b8 box27923_3_gram13_run32_eq (run_from_eq row27923Orientation.signs 32 15 0x21a8a2b6ba84a1748193b27332b1a891a791ba81b4818271b73121b0321073b891b8b398b198b475b175b084a1748193b783b273a891a7918091b9814081b731b03121b0a8b991b8ba98b398b198b475b17580b4b084a1748193b783b273 box27923_3_gram13_run64_eq (box27923_3_gram13_run96_eq)))

def box27923_3_gram13 : Tree 12 := .close 111 0x21a8a2b6ba84a1748193b27332b1a891a791ba81b4818271b73121b0321073b891b8b398b198b475b175b084a1748193b783b273a891a7918091b9814081b731b03121b0a8b991b8ba98b398b198b475b17580b4b084a1748193b783b273a7918091b981b4814081b731b031321091b8b398b198b175a1748193b783a791b98121b091b8b398b198b17580b4a194b0848193b783b273b9819471b03194b891b8b398b475b1758193b7838091b98191b8b398b198b1758193b783b981b39891b7b175b783b981b398b198b175b7839783b97391738173b073b75353717031
private theorem box27923_3_gram13_checked : box27923_3_gram13.checkToFrom row27923Orientation.signs (fun _ => false) box27923_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box27923_3_gram13_run (by decide +kernel)

private def box27923_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram12_right.bind (run row27923Orientation.signs 8 0x321095b897839283b973827321733271))).map Grid.toRows)
private def box27923_3_gram14_run0 : Option (Grid 12) := box27923_3_gram14_run0Rows.map Grid.ofRows
private theorem box27923_3_gram14_run0_eq : (box27923_3_gram12_right.bind (run row27923Orientation.signs 8 0x321095b897839283b973827321733271)) = box27923_3_gram14_run0 := by decide +kernel

private theorem box27923_3_gram14_run : box27923_3_gram12_right.bind (run row27923Orientation.signs 8 0x321095b897839283b973827321733271) = box27923_3_gram14_run0 :=
  box27923_3_gram14_run0_eq

private def box27923_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_3_gram14_run0 0 0 1 7 (-75714940659644) false).map Grid.toRows)
private def box27923_3_gram14_left : Option (Grid 12) := box27923_3_gram14_leftRows.map Grid.ofRows
private theorem box27923_3_gram14_left_eq : splitChild? row27923Orientation.signs box27923_3_gram14_run0 0 0 1 7 (-75714940659644) false = box27923_3_gram14_left := by decide +kernel

private def box27923_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_3_gram14_run0 0 0 1 7 (-75714940659644) true).map Grid.toRows)
private def box27923_3_gram14_right : Option (Grid 12) := box27923_3_gram14_rightRows.map Grid.ofRows
private theorem box27923_3_gram14_right_eq : splitChild? row27923Orientation.signs box27923_3_gram14_run0 0 0 1 7 (-75714940659644) true = box27923_3_gram14_right := by decide +kernel

private def box27923_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram14_left.bind (run row27923Orientation.signs 9 0x321043502130321050212130547182713271))).map Grid.toRows)
private def box27923_3_gram15_run0 : Option (Grid 12) := box27923_3_gram15_run0Rows.map Grid.ofRows
private theorem box27923_3_gram15_run0_eq : (box27923_3_gram14_left.bind (run row27923Orientation.signs 9 0x321043502130321050212130547182713271)) = box27923_3_gram15_run0 := by decide +kernel

private theorem box27923_3_gram15_run : box27923_3_gram14_left.bind (run row27923Orientation.signs 9 0x321043502130321050212130547182713271) = box27923_3_gram15_run0 :=
  box27923_3_gram15_run0_eq

private def box27923_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_3_gram15_run0 0 0 3 7 (101892129421600) false).map Grid.toRows)
private def box27923_3_gram15_left : Option (Grid 12) := box27923_3_gram15_leftRows.map Grid.ofRows
private theorem box27923_3_gram15_left_eq : splitChild? row27923Orientation.signs box27923_3_gram15_run0 0 0 3 7 (101892129421600) false = box27923_3_gram15_left := by decide +kernel

private def box27923_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_3_gram15_run0 0 0 3 7 (101892129421600) true).map Grid.toRows)
private def box27923_3_gram15_right : Option (Grid 12) := box27923_3_gram15_rightRows.map Grid.ofRows
private theorem box27923_3_gram15_right_eq : splitChild? row27923Orientation.signs box27923_3_gram15_run0 0 0 3 7 (101892129421600) true = box27923_3_gram15_right := by decide +kernel

private def box27923_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram15_left.bind (run row27923Orientation.signs 32 0xa154a592a192a582a182a891a291a28185719271a821a2b6a194a184a5748193957392739173b253ba43a7919471847152712180a897b387b475b78397838273917381738073b753537143717031))).map Grid.toRows)
private def box27923_3_gram16_run0 : Option (Grid 12) := box27923_3_gram16_run0Rows.map Grid.ofRows
private theorem box27923_3_gram16_run0_eq : (box27923_3_gram15_left.bind (run row27923Orientation.signs 32 0xa154a592a192a582a182a891a291a28185719271a821a2b6a194a184a5748193957392739173b253ba43a7919471847152712180a897b387b475b78397838273917381738073b753537143717031)) = box27923_3_gram16_run0 := by decide +kernel

private def box27923_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram16_run0.bind (run row27923Orientation.signs 7 0xa154a592a192a582a182a891a291))).map Grid.toRows)
private def box27923_3_gram16_run32 : Option (Grid 12) := box27923_3_gram16_run32Rows.map Grid.ofRows
private theorem box27923_3_gram16_run32_eq : (box27923_3_gram16_run0.bind (run row27923Orientation.signs 7 0xa154a592a192a582a182a891a291)) = box27923_3_gram16_run32 := by decide +kernel

private theorem box27923_3_gram16_run : box27923_3_gram15_left.bind (run row27923Orientation.signs 39 0xa154a592a192a582a182a891a291a28185719271a821a2b6a194a184a5748193957392739173b253ba43a7919471847152712180a897b387b475b78397838273917381738073b753537143717031) = box27923_3_gram16_run32 :=
  run_from_eq row27923Orientation.signs 32 7 0xa154a592a192a582a182a891a291a28185719271a821a2b6a194a184a5748193957392739173b253ba43a7919471847152712180a897b387b475b78397838273917381738073b753537143717031 box27923_3_gram16_run0_eq (box27923_3_gram16_run32_eq)

def box27923_3_gram16 : Tree 12 := .close 39 0xa154a592a192a582a182a891a291a28185719271a821a2b6a194a184a5748193957392739173b253ba43a7919471847152712180a897b387b475b78397838273917381738073b753537143717031
private theorem box27923_3_gram16_checked : box27923_3_gram16.checkToFrom row27923Orientation.signs (fun _ => false) box27923_3_gram15_left = true :=
  Tree.checkToFrom_close_eq box27923_3_gram16_run (by decide +kernel)

private def box27923_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram15_right.bind (run row27923Orientation.signs 32 0x926596a465b364b396526352527194809650b47565b3957392738073b75365b2b2815321213063203210b175b753b25363526052527140515321213081735043437132717031))).map Grid.toRows)
private def box27923_3_gram17_run0 : Option (Grid 12) := box27923_3_gram17_run0Rows.map Grid.ofRows
private theorem box27923_3_gram17_run0_eq : (box27923_3_gram15_right.bind (run row27923Orientation.signs 32 0x926596a465b364b396526352527194809650b47565b3957392738073b75365b2b2815321213063203210b175b753b25363526052527140515321213081735043437132717031)) = box27923_3_gram17_run0 := by decide +kernel

private def box27923_3_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram17_run0.bind (run row27923Orientation.signs 3 0x926596a465b3))).map Grid.toRows)
private def box27923_3_gram17_run32 : Option (Grid 12) := box27923_3_gram17_run32Rows.map Grid.ofRows
private theorem box27923_3_gram17_run32_eq : (box27923_3_gram17_run0.bind (run row27923Orientation.signs 3 0x926596a465b3)) = box27923_3_gram17_run32 := by decide +kernel

private theorem box27923_3_gram17_run : box27923_3_gram15_right.bind (run row27923Orientation.signs 35 0x926596a465b364b396526352527194809650b47565b3957392738073b75365b2b2815321213063203210b175b753b25363526052527140515321213081735043437132717031) = box27923_3_gram17_run32 :=
  run_from_eq row27923Orientation.signs 32 3 0x926596a465b364b396526352527194809650b47565b3957392738073b75365b2b2815321213063203210b175b753b25363526052527140515321213081735043437132717031 box27923_3_gram17_run0_eq (box27923_3_gram17_run32_eq)

def box27923_3_gram17 : Tree 12 := .close 35 0x926596a465b364b396526352527194809650b47565b3957392738073b75365b2b2815321213063203210b175b753b25363526052527140515321213081735043437132717031
private theorem box27923_3_gram17_checked : box27923_3_gram17.checkToFrom row27923Orientation.signs (fun _ => false) box27923_3_gram15_right = true :=
  Tree.checkToFrom_close_eq box27923_3_gram17_run (by decide +kernel)

def box27923_3_gram15 : Tree 12 := .split 9 0x321043502130321050212130547182713271 3 7 (101892129421600) box27923_3_gram16 box27923_3_gram17
private theorem box27923_3_gram15_checked : box27923_3_gram15.checkToFrom row27923Orientation.signs (fun _ => false) box27923_3_gram14_left = true :=
  Tree.checkToFrom_split_eq box27923_3_gram15_run box27923_3_gram15_left_eq box27923_3_gram15_right_eq box27923_3_gram16_checked box27923_3_gram17_checked

private def box27923_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram14_right.bind (run row27923Orientation.signs 6 0xb3984375b973b75354715371))).map Grid.toRows)
private def box27923_3_gram18_run0 : Option (Grid 12) := box27923_3_gram18_run0Rows.map Grid.ofRows
private theorem box27923_3_gram18_run0_eq : (box27923_3_gram14_right.bind (run row27923Orientation.signs 6 0xb3984375b973b75354715371)) = box27923_3_gram18_run0 := by decide +kernel

private theorem box27923_3_gram18_run : box27923_3_gram14_right.bind (run row27923Orientation.signs 6 0xb3984375b973b75354715371) = box27923_3_gram18_run0 :=
  box27923_3_gram18_run0_eq

private def box27923_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_3_gram18_run0 0 0 3 7 (101892129421600) false).map Grid.toRows)
private def box27923_3_gram18_left : Option (Grid 12) := box27923_3_gram18_leftRows.map Grid.ofRows
private theorem box27923_3_gram18_left_eq : splitChild? row27923Orientation.signs box27923_3_gram18_run0 0 0 3 7 (101892129421600) false = box27923_3_gram18_left := by decide +kernel

private def box27923_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_3_gram18_run0 0 0 3 7 (101892129421600) true).map Grid.toRows)
private def box27923_3_gram18_right : Option (Grid 12) := box27923_3_gram18_rightRows.map Grid.ofRows
private theorem box27923_3_gram18_right_eq : splitChild? row27923Orientation.signs box27923_3_gram18_run0 0 0 3 7 (101892129421600) true = box27923_3_gram18_right := by decide +kernel

private def box27923_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram18_left.bind (run row27923Orientation.signs 32 0xa07470a2a072a791a291a091a781a281a0819271a041a8212180a8b9a2b6a194b973b27392739173ba4394718271403121803270b398b475b7839783b97382739173817390738073b753537143717031))).map Grid.toRows)
private def box27923_3_gram19_run0 : Option (Grid 12) := box27923_3_gram19_run0Rows.map Grid.ofRows
private theorem box27923_3_gram19_run0_eq : (box27923_3_gram18_left.bind (run row27923Orientation.signs 32 0xa07470a2a072a791a291a091a781a281a0819271a041a8212180a8b9a2b6a194b973b27392739173ba4394718271403121803270b398b475b7839783b97382739173817390738073b753537143717031)) = box27923_3_gram19_run0 := by decide +kernel

private def box27923_3_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram19_run0.bind (run row27923Orientation.signs 8 0xa07470a2a072a791a291a091a781a281))).map Grid.toRows)
private def box27923_3_gram19_run32 : Option (Grid 12) := box27923_3_gram19_run32Rows.map Grid.ofRows
private theorem box27923_3_gram19_run32_eq : (box27923_3_gram19_run0.bind (run row27923Orientation.signs 8 0xa07470a2a072a791a291a091a781a281)) = box27923_3_gram19_run32 := by decide +kernel

private theorem box27923_3_gram19_run : box27923_3_gram18_left.bind (run row27923Orientation.signs 40 0xa07470a2a072a791a291a091a781a281a0819271a041a8212180a8b9a2b6a194b973b27392739173ba4394718271403121803270b398b475b7839783b97382739173817390738073b753537143717031) = box27923_3_gram19_run32 :=
  run_from_eq row27923Orientation.signs 32 8 0xa07470a2a072a791a291a091a781a281a0819271a041a8212180a8b9a2b6a194b973b27392739173ba4394718271403121803270b398b475b7839783b97382739173817390738073b753537143717031 box27923_3_gram19_run0_eq (box27923_3_gram19_run32_eq)

def box27923_3_gram19 : Tree 12 := .close 40 0xa07470a2a072a791a291a091a781a281a0819271a041a8212180a8b9a2b6a194b973b27392739173ba4394718271403121803270b398b475b7839783b97382739173817390738073b753537143717031
private theorem box27923_3_gram19_checked : box27923_3_gram19.checkToFrom row27923Orientation.signs (fun _ => false) box27923_3_gram18_left = true :=
  Tree.checkToFrom_close_eq box27923_3_gram19_run (by decide +kernel)

private def box27923_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram18_right.bind (run row27923Orientation.signs 32 0x21a9a2b692a5a295a184a574a1749273b253ba43a791a391a281957184719271827121803210a194a184819395739173b4539471847182712180b398a897b47581939783b973827391738073b7535371437132717031))).map Grid.toRows)
private def box27923_3_gram20_run0 : Option (Grid 12) := box27923_3_gram20_run0Rows.map Grid.ofRows
private theorem box27923_3_gram20_run0_eq : (box27923_3_gram18_right.bind (run row27923Orientation.signs 32 0x21a9a2b692a5a295a184a574a1749273b253ba43a791a391a281957184719271827121803210a194a184819395739173b4539471847182712180b398a897b47581939783b973827391738073b7535371437132717031)) = box27923_3_gram20_run0 := by decide +kernel

private def box27923_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram20_run0.bind (run row27923Orientation.signs 11 0x21a9a2b692a5a295a184a574a1749273b253ba43a791))).map Grid.toRows)
private def box27923_3_gram20_run32 : Option (Grid 12) := box27923_3_gram20_run32Rows.map Grid.ofRows
private theorem box27923_3_gram20_run32_eq : (box27923_3_gram20_run0.bind (run row27923Orientation.signs 11 0x21a9a2b692a5a295a184a574a1749273b253ba43a791)) = box27923_3_gram20_run32 := by decide +kernel

private theorem box27923_3_gram20_run : box27923_3_gram18_right.bind (run row27923Orientation.signs 43 0x21a9a2b692a5a295a184a574a1749273b253ba43a791a391a281957184719271827121803210a194a184819395739173b4539471847182712180b398a897b47581939783b973827391738073b7535371437132717031) = box27923_3_gram20_run32 :=
  run_from_eq row27923Orientation.signs 32 11 0x21a9a2b692a5a295a184a574a1749273b253ba43a791a391a281957184719271827121803210a194a184819395739173b4539471847182712180b398a897b47581939783b973827391738073b7535371437132717031 box27923_3_gram20_run0_eq (box27923_3_gram20_run32_eq)

def box27923_3_gram20 : Tree 12 := .close 43 0x21a9a2b692a5a295a184a574a1749273b253ba43a791a391a281957184719271827121803210a194a184819395739173b4539471847182712180b398a897b47581939783b973827391738073b7535371437132717031
private theorem box27923_3_gram20_checked : box27923_3_gram20.checkToFrom row27923Orientation.signs (fun _ => false) box27923_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box27923_3_gram20_run (by decide +kernel)

def box27923_3_gram18 : Tree 12 := .split 6 0xb3984375b973b75354715371 3 7 (101892129421600) box27923_3_gram19 box27923_3_gram20
private theorem box27923_3_gram18_checked : box27923_3_gram18.checkToFrom row27923Orientation.signs (fun _ => false) box27923_3_gram14_right = true :=
  Tree.checkToFrom_split_eq box27923_3_gram18_run box27923_3_gram18_left_eq box27923_3_gram18_right_eq box27923_3_gram19_checked box27923_3_gram20_checked

def box27923_3_gram14 : Tree 12 := .split 8 0x321095b897839283b973827321733271 1 7 (-75714940659644) box27923_3_gram15 box27923_3_gram18
private theorem box27923_3_gram14_checked : box27923_3_gram14.checkToFrom row27923Orientation.signs (fun _ => false) box27923_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box27923_3_gram14_run box27923_3_gram14_left_eq box27923_3_gram14_right_eq box27923_3_gram15_checked box27923_3_gram18_checked

def box27923_3_gram12 : Tree 12 := .split 2 0x85415471 3 7 (90406185272195) box27923_3_gram13 box27923_3_gram14
private theorem box27923_3_gram12_checked : box27923_3_gram12.checkToFrom row27923Orientation.signs (fun _ => false) box27923_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box27923_3_gram12_run box27923_3_gram12_left_eq box27923_3_gram12_right_eq box27923_3_gram13_checked box27923_3_gram14_checked

def box27923_3_gram8 : Tree 12 := .split 2 0xb783b753 1 7 (-87492275760244) box27923_3_gram9 box27923_3_gram12
private theorem box27923_3_gram8_checked : box27923_3_gram8.checkToFrom row27923Orientation.signs (fun _ => false) box27923_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box27923_3_gram8_run box27923_3_gram8_left_eq box27923_3_gram8_right_eq box27923_3_gram9_checked box27923_3_gram12_checked

def box27923_3_gram6 : Tree 12 := .split 0 0x0 3 7 (67434296973385) box27923_3_gram7 box27923_3_gram8
private theorem box27923_3_gram6_checked : box27923_3_gram6.checkToFrom row27923Orientation.signs (fun _ => false) box27923_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box27923_3_gram6_run box27923_3_gram6_left_eq box27923_3_gram6_right_eq box27923_3_gram7_checked box27923_3_gram8_checked

private def box27923_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram5_right.bind (run row27923Orientation.signs 15 0x7154547173b87154b7535471b78571548571547171545471854171545471))).map Grid.toRows)
private def box27923_3_gram21_run0 : Option (Grid 12) := box27923_3_gram21_run0Rows.map Grid.ofRows
private theorem box27923_3_gram21_run0_eq : (box27923_3_gram5_right.bind (run row27923Orientation.signs 15 0x7154547173b87154b7535471b78571548571547171545471854171545471)) = box27923_3_gram21_run0 := by decide +kernel

private theorem box27923_3_gram21_run : box27923_3_gram5_right.bind (run row27923Orientation.signs 15 0x7154547173b87154b7535471b78571548571547171545471854171545471) = box27923_3_gram21_run0 :=
  box27923_3_gram21_run0_eq

private def box27923_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_3_gram21_run0 0 0 3 7 (73243738820527) false).map Grid.toRows)
private def box27923_3_gram21_left : Option (Grid 12) := box27923_3_gram21_leftRows.map Grid.ofRows
private theorem box27923_3_gram21_left_eq : splitChild? row27923Orientation.signs box27923_3_gram21_run0 0 0 3 7 (73243738820527) false = box27923_3_gram21_left := by decide +kernel

private def box27923_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_3_gram21_run0 0 0 3 7 (73243738820527) true).map Grid.toRows)
private def box27923_3_gram21_right : Option (Grid 12) := box27923_3_gram21_rightRows.map Grid.ofRows
private theorem box27923_3_gram21_right_eq : splitChild? row27923Orientation.signs box27923_3_gram21_run0 0 0 3 7 (73243738820527) true = box27923_3_gram21_right := by decide +kernel

private def box27923_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram21_left.bind (run row27923Orientation.signs 5 0xb38773b5b783b7535371))).map Grid.toRows)
private def box27923_3_gram22_run0 : Option (Grid 12) := box27923_3_gram22_run0Rows.map Grid.ofRows
private theorem box27923_3_gram22_run0_eq : (box27923_3_gram21_left.bind (run row27923Orientation.signs 5 0xb38773b5b783b7535371)) = box27923_3_gram22_run0 := by decide +kernel

private theorem box27923_3_gram22_run : box27923_3_gram21_left.bind (run row27923Orientation.signs 5 0xb38773b5b783b7535371) = box27923_3_gram22_run0 :=
  box27923_3_gram22_run0_eq

def box27923_3_gram22 : Tree 12 := .close 5 0xb38773b5b783b7535371
private theorem box27923_3_gram22_checked : box27923_3_gram22.checkToFrom row27923Orientation.signs (fun _ => false) box27923_3_gram21_left = true :=
  Tree.checkToFrom_close_eq box27923_3_gram22_run (by decide +kernel)

private def box27923_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram21_right.bind (run row27923Orientation.signs 32 0x52a995b8a2b6a574ba53b253a253a352a791957185719271213032a5a395a574a1748193a791534132709175a194947154714371703195b894b8b475917595739173b781857195b84375b175715497839283b97382738173b753857154715371))).map Grid.toRows)
private def box27923_3_gram23_run0 : Option (Grid 12) := box27923_3_gram23_run0Rows.map Grid.ofRows
private theorem box27923_3_gram23_run0_eq : (box27923_3_gram21_right.bind (run row27923Orientation.signs 32 0x52a995b8a2b6a574ba53b253a253a352a791957185719271213032a5a395a574a1748193a791534132709175a194947154714371703195b894b8b475917595739173b781857195b84375b175715497839283b97382738173b753857154715371)) = box27923_3_gram23_run0 := by decide +kernel

private def box27923_3_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_3_gram23_run0.bind (run row27923Orientation.signs 16 0x52a995b8a2b6a574ba53b253a253a352a791957185719271213032a5a395a574))).map Grid.toRows)
private def box27923_3_gram23_run32 : Option (Grid 12) := box27923_3_gram23_run32Rows.map Grid.ofRows
private theorem box27923_3_gram23_run32_eq : (box27923_3_gram23_run0.bind (run row27923Orientation.signs 16 0x52a995b8a2b6a574ba53b253a253a352a791957185719271213032a5a395a574)) = box27923_3_gram23_run32 := by decide +kernel

private theorem box27923_3_gram23_run : box27923_3_gram21_right.bind (run row27923Orientation.signs 48 0x52a995b8a2b6a574ba53b253a253a352a791957185719271213032a5a395a574a1748193a791534132709175a194947154714371703195b894b8b475917595739173b781857195b84375b175715497839283b97382738173b753857154715371) = box27923_3_gram23_run32 :=
  run_from_eq row27923Orientation.signs 32 16 0x52a995b8a2b6a574ba53b253a253a352a791957185719271213032a5a395a574a1748193a791534132709175a194947154714371703195b894b8b475917595739173b781857195b84375b175715497839283b97382738173b753857154715371 box27923_3_gram23_run0_eq (box27923_3_gram23_run32_eq)

def box27923_3_gram23 : Tree 12 := .close 48 0x52a995b8a2b6a574ba53b253a253a352a791957185719271213032a5a395a574a1748193a791534132709175a194947154714371703195b894b8b475917595739173b781857195b84375b175715497839283b97382738173b753857154715371
private theorem box27923_3_gram23_checked : box27923_3_gram23.checkToFrom row27923Orientation.signs (fun _ => false) box27923_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box27923_3_gram23_run (by decide +kernel)

def box27923_3_gram21 : Tree 12 := .split 15 0x7154547173b87154b7535471b78571548571547171545471854171545471 3 7 (73243738820527) box27923_3_gram22 box27923_3_gram23
private theorem box27923_3_gram21_checked : box27923_3_gram21.checkToFrom row27923Orientation.signs (fun _ => false) box27923_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box27923_3_gram21_run box27923_3_gram21_left_eq box27923_3_gram21_right_eq box27923_3_gram22_checked box27923_3_gram23_checked

def box27923_3_gram5 : Tree 12 := .split 0 0x0 1 7 (-63937605559043) box27923_3_gram6 box27923_3_gram21
theorem box27923_3_gram5_checked : box27923_3_gram5.checkToFrom row27923Orientation.signs (fun _ => false) box27923_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box27923_3_gram5_run box27923_3_gram5_left_eq box27923_3_gram5_right_eq box27923_3_gram6_checked box27923_3_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
