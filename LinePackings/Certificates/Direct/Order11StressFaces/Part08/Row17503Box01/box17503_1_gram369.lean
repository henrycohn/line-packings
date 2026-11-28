module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

/-! # Gram checks for row 17503 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_1_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram368_left.bind (run row17503Orientation.signs 6 0x82a5a28582a5a28582a5a385))).map Grid.toRows)
private def box17503_1_gram369_run0 : Option (Grid 11) := box17503_1_gram369_run0Rows.map Grid.ofRows
private theorem box17503_1_gram369_run0_eq : (box17503_1_gram368_left.bind (run row17503Orientation.signs 6 0x82a5a28582a5a28582a5a385)) = box17503_1_gram369_run0 := by decide +kernel

private theorem box17503_1_gram369_run : box17503_1_gram368_left.bind (run row17503Orientation.signs 6 0x82a5a28582a5a28582a5a385) = box17503_1_gram369_run0 :=
  box17503_1_gram369_run0_eq

private def box17503_1_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram369_run0 0 0 1 8 (144961716234878) false).map Grid.toRows)
private def box17503_1_gram369_left : Option (Grid 11) := box17503_1_gram369_leftRows.map Grid.ofRows
private theorem box17503_1_gram369_left_eq : splitChild? row17503Orientation.signs box17503_1_gram369_run0 0 0 1 8 (144961716234878) false = box17503_1_gram369_left := by decide +kernel

private def box17503_1_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram369_run0 0 0 1 8 (144961716234878) true).map Grid.toRows)
private def box17503_1_gram369_right : Option (Grid 11) := box17503_1_gram369_rightRows.map Grid.ofRows
private theorem box17503_1_gram369_right_eq : splitChild? row17503Orientation.signs box17503_1_gram369_run0 0 0 1 8 (144961716234878) true = box17503_1_gram369_right := by decide +kernel

private def box17503_1_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram369_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_1_gram370_run0 : Option (Grid 11) := box17503_1_gram370_run0Rows.map Grid.ofRows
private theorem box17503_1_gram370_run0_eq : (box17503_1_gram369_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_1_gram370_run0 := by decide +kernel

private theorem box17503_1_gram370_run : box17503_1_gram369_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_1_gram370_run0 :=
  box17503_1_gram370_run0_eq

private def box17503_1_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram370_run0 0 0 1 10 (117323378788146) false).map Grid.toRows)
private def box17503_1_gram370_left : Option (Grid 11) := box17503_1_gram370_leftRows.map Grid.ofRows
private theorem box17503_1_gram370_left_eq : splitChild? row17503Orientation.signs box17503_1_gram370_run0 0 0 1 10 (117323378788146) false = box17503_1_gram370_left := by decide +kernel

private def box17503_1_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram370_run0 0 0 1 10 (117323378788146) true).map Grid.toRows)
private def box17503_1_gram370_right : Option (Grid 11) := box17503_1_gram370_rightRows.map Grid.ofRows
private theorem box17503_1_gram370_right_eq : splitChild? row17503Orientation.signs box17503_1_gram370_run0 0 0 1 10 (117323378788146) true = box17503_1_gram370_right := by decide +kernel

private def box17503_1_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram370_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_1_gram371_run0 : Option (Grid 11) := box17503_1_gram371_run0Rows.map Grid.ofRows
private theorem box17503_1_gram371_run0_eq : (box17503_1_gram370_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_1_gram371_run0 := by decide +kernel

private theorem box17503_1_gram371_run : box17503_1_gram370_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_1_gram371_run0 :=
  box17503_1_gram371_run0_eq

private def box17503_1_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram371_run0 0 0 8 10 (-169159435637610) false).map Grid.toRows)
private def box17503_1_gram371_left : Option (Grid 11) := box17503_1_gram371_leftRows.map Grid.ofRows
private theorem box17503_1_gram371_left_eq : splitChild? row17503Orientation.signs box17503_1_gram371_run0 0 0 8 10 (-169159435637610) false = box17503_1_gram371_left := by decide +kernel

private def box17503_1_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram371_run0 0 0 8 10 (-169159435637610) true).map Grid.toRows)
private def box17503_1_gram371_right : Option (Grid 11) := box17503_1_gram371_rightRows.map Grid.ofRows
private theorem box17503_1_gram371_right_eq : splitChild? row17503Orientation.signs box17503_1_gram371_run0 0 0 8 10 (-169159435637610) true = box17503_1_gram371_right := by decide +kernel

private def box17503_1_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram371_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_1_gram372_run0 : Option (Grid 11) := box17503_1_gram372_run0Rows.map Grid.ofRows
private theorem box17503_1_gram372_run0_eq : (box17503_1_gram371_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_1_gram372_run0 := by decide +kernel

private theorem box17503_1_gram372_run : box17503_1_gram371_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_1_gram372_run0 :=
  box17503_1_gram372_run0_eq

private def box17503_1_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram372_run0 0 0 1 8 (119903842321146) false).map Grid.toRows)
private def box17503_1_gram372_left : Option (Grid 11) := box17503_1_gram372_leftRows.map Grid.ofRows
private theorem box17503_1_gram372_left_eq : splitChild? row17503Orientation.signs box17503_1_gram372_run0 0 0 1 8 (119903842321146) false = box17503_1_gram372_left := by decide +kernel

private def box17503_1_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram372_run0 0 0 1 8 (119903842321146) true).map Grid.toRows)
private def box17503_1_gram372_right : Option (Grid 11) := box17503_1_gram372_rightRows.map Grid.ofRows
private theorem box17503_1_gram372_right_eq : splitChild? row17503Orientation.signs box17503_1_gram372_run0 0 0 1 8 (119903842321146) true = box17503_1_gram372_right := by decide +kernel

private def box17503_1_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram372_left.bind (run row17503Orientation.signs 8 0xa852a271823121803210729682a5a285928182312180321097a192a1a98180312180))).map Grid.toRows)
private def box17503_1_gram373_run0 : Option (Grid 11) := box17503_1_gram373_run0Rows.map Grid.ofRows
private theorem box17503_1_gram373_run0_eq : (box17503_1_gram372_left.bind (run row17503Orientation.signs 8 0xa852a271823121803210729682a5a285928182312180321097a192a1a98180312180)) = box17503_1_gram373_run0 := by decide +kernel

private def box17503_1_gram373_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram373_run0.bind (run row17503Orientation.signs 8 0xa852a271823121803210729682a5a2859281))).map Grid.toRows)
private def box17503_1_gram373_run8 : Option (Grid 11) := box17503_1_gram373_run8Rows.map Grid.ofRows
private theorem box17503_1_gram373_run8_eq : (box17503_1_gram373_run0.bind (run row17503Orientation.signs 8 0xa852a271823121803210729682a5a2859281)) = box17503_1_gram373_run8 := by decide +kernel

private def box17503_1_gram373_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram373_run8.bind (run row17503Orientation.signs 1 0xa852))).map Grid.toRows)
private def box17503_1_gram373_run16 : Option (Grid 11) := box17503_1_gram373_run16Rows.map Grid.ofRows
private theorem box17503_1_gram373_run16_eq : (box17503_1_gram373_run8.bind (run row17503Orientation.signs 1 0xa852)) = box17503_1_gram373_run16 := by decide +kernel

private theorem box17503_1_gram373_run : box17503_1_gram372_left.bind (run row17503Orientation.signs 17 0xa852a271823121803210729682a5a285928182312180321097a192a1a98180312180) = box17503_1_gram373_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa852a271823121803210729682a5a285928182312180321097a192a1a98180312180 box17503_1_gram373_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa852a271823121803210729682a5a2859281 box17503_1_gram373_run8_eq (box17503_1_gram373_run16_eq))

def box17503_1_gram373 : Tree 11 := .close 17 0xa852a271823121803210729682a5a285928182312180321097a192a1a98180312180
private theorem box17503_1_gram373_checked : box17503_1_gram373.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram372_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram373_run (by decide +kernel)

private def box17503_1_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram372_right.bind (run row17503Orientation.signs 8 0xa852a271827172612180729682a5a296a671612061a96052a671657161a9504375a154a1a67161a953a85198a385a67153a8a3856194a67495a364a774a1a37175a8718397a187a1403153a8a38571a474a192a193814381a371a94153a891a851a87483718387a184a143818031))).map Grid.toRows)
private def box17503_1_gram374_run0 : Option (Grid 11) := box17503_1_gram374_run0Rows.map Grid.ofRows
private theorem box17503_1_gram374_run0_eq : (box17503_1_gram372_right.bind (run row17503Orientation.signs 8 0xa852a271827172612180729682a5a296a671612061a96052a671657161a9504375a154a1a67161a953a85198a385a67153a8a3856194a67495a364a774a1a37175a8718397a187a1403153a8a38571a474a192a193814381a371a94153a891a851a87483718387a184a143818031)) = box17503_1_gram374_run0 := by decide +kernel

private def box17503_1_gram374_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram374_run0.bind (run row17503Orientation.signs 8 0xa852a271827172612180729682a5a296a671612061a96052a671657161a9504375a154a1a67161a953a85198a385a67153a8a3856194a67495a364a774a1a37175a8718397a187a1403153a8a38571a474a192a193814381a371a94153a8))).map Grid.toRows)
private def box17503_1_gram374_run8 : Option (Grid 11) := box17503_1_gram374_run8Rows.map Grid.ofRows
private theorem box17503_1_gram374_run8_eq : (box17503_1_gram374_run0.bind (run row17503Orientation.signs 8 0xa852a271827172612180729682a5a296a671612061a96052a671657161a9504375a154a1a67161a953a85198a385a67153a8a3856194a67495a364a774a1a37175a8718397a187a1403153a8a38571a474a192a193814381a371a94153a8)) = box17503_1_gram374_run8 := by decide +kernel

private def box17503_1_gram374_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram374_run8.bind (run row17503Orientation.signs 8 0xa852a271827172612180729682a5a296a671612061a96052a671657161a9504375a154a1a67161a953a85198a385a67153a8a3856194a67495a364a774a1a37175a8718397a187a1403153a8a385))).map Grid.toRows)
private def box17503_1_gram374_run16 : Option (Grid 11) := box17503_1_gram374_run16Rows.map Grid.ofRows
private theorem box17503_1_gram374_run16_eq : (box17503_1_gram374_run8.bind (run row17503Orientation.signs 8 0xa852a271827172612180729682a5a296a671612061a96052a671657161a9504375a154a1a67161a953a85198a385a67153a8a3856194a67495a364a774a1a37175a8718397a187a1403153a8a385)) = box17503_1_gram374_run16 := by decide +kernel

private def box17503_1_gram374_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram374_run16.bind (run row17503Orientation.signs 8 0xa852a271827172612180729682a5a296a671612061a96052a671657161a9504375a154a1a67161a953a85198a385a67153a8a3856194a67495a364a774a1))).map Grid.toRows)
private def box17503_1_gram374_run24 : Option (Grid 11) := box17503_1_gram374_run24Rows.map Grid.ofRows
private theorem box17503_1_gram374_run24_eq : (box17503_1_gram374_run16.bind (run row17503Orientation.signs 8 0xa852a271827172612180729682a5a296a671612061a96052a671657161a9504375a154a1a67161a953a85198a385a67153a8a3856194a67495a364a774a1)) = box17503_1_gram374_run24 := by decide +kernel

private def box17503_1_gram374_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram374_run24.bind (run row17503Orientation.signs 8 0xa852a271827172612180729682a5a296a671612061a96052a671657161a9504375a154a1a67161a953a85198a385))).map Grid.toRows)
private def box17503_1_gram374_run32 : Option (Grid 11) := box17503_1_gram374_run32Rows.map Grid.ofRows
private theorem box17503_1_gram374_run32_eq : (box17503_1_gram374_run24.bind (run row17503Orientation.signs 8 0xa852a271827172612180729682a5a296a671612061a96052a671657161a9504375a154a1a67161a953a85198a385)) = box17503_1_gram374_run32 := by decide +kernel

private def box17503_1_gram374_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram374_run32.bind (run row17503Orientation.signs 8 0xa852a271827172612180729682a5a296a671612061a96052a671657161a9))).map Grid.toRows)
private def box17503_1_gram374_run40 : Option (Grid 11) := box17503_1_gram374_run40Rows.map Grid.ofRows
private theorem box17503_1_gram374_run40_eq : (box17503_1_gram374_run32.bind (run row17503Orientation.signs 8 0xa852a271827172612180729682a5a296a671612061a96052a671657161a9)) = box17503_1_gram374_run40 := by decide +kernel

private def box17503_1_gram374_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram374_run40.bind (run row17503Orientation.signs 7 0xa852a271827172612180729682a5))).map Grid.toRows)
private def box17503_1_gram374_run48 : Option (Grid 11) := box17503_1_gram374_run48Rows.map Grid.ofRows
private theorem box17503_1_gram374_run48_eq : (box17503_1_gram374_run40.bind (run row17503Orientation.signs 7 0xa852a271827172612180729682a5)) = box17503_1_gram374_run48 := by decide +kernel

private theorem box17503_1_gram374_run : box17503_1_gram372_right.bind (run row17503Orientation.signs 55 0xa852a271827172612180729682a5a296a671612061a96052a671657161a9504375a154a1a67161a953a85198a385a67153a8a3856194a67495a364a774a1a37175a8718397a187a1403153a8a38571a474a192a193814381a371a94153a891a851a87483718387a184a143818031) = box17503_1_gram374_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0xa852a271827172612180729682a5a296a671612061a96052a671657161a9504375a154a1a67161a953a85198a385a67153a8a3856194a67495a364a774a1a37175a8718397a187a1403153a8a38571a474a192a193814381a371a94153a891a851a87483718387a184a143818031 box17503_1_gram374_run0_eq (run_from_eq row17503Orientation.signs 8 39 0xa852a271827172612180729682a5a296a671612061a96052a671657161a9504375a154a1a67161a953a85198a385a67153a8a3856194a67495a364a774a1a37175a8718397a187a1403153a8a38571a474a192a193814381a371a94153a8 box17503_1_gram374_run8_eq (run_from_eq row17503Orientation.signs 8 31 0xa852a271827172612180729682a5a296a671612061a96052a671657161a9504375a154a1a67161a953a85198a385a67153a8a3856194a67495a364a774a1a37175a8718397a187a1403153a8a385 box17503_1_gram374_run16_eq (run_from_eq row17503Orientation.signs 8 23 0xa852a271827172612180729682a5a296a671612061a96052a671657161a9504375a154a1a67161a953a85198a385a67153a8a3856194a67495a364a774a1 box17503_1_gram374_run24_eq (run_from_eq row17503Orientation.signs 8 15 0xa852a271827172612180729682a5a296a671612061a96052a671657161a9504375a154a1a67161a953a85198a385 box17503_1_gram374_run32_eq (run_from_eq row17503Orientation.signs 8 7 0xa852a271827172612180729682a5a296a671612061a96052a671657161a9 box17503_1_gram374_run40_eq (box17503_1_gram374_run48_eq))))))

def box17503_1_gram374 : Tree 11 := .close 55 0xa852a271827172612180729682a5a296a671612061a96052a671657161a9504375a154a1a67161a953a85198a385a67153a8a3856194a67495a364a774a1a37175a8718397a187a1403153a8a38571a474a192a193814381a371a94153a891a851a87483718387a184a143818031
private theorem box17503_1_gram374_checked : box17503_1_gram374.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram372_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram374_run (by decide +kernel)

def box17503_1_gram372 : Tree 11 := .split 1 0x91a8 1 8 (119903842321146) box17503_1_gram373 box17503_1_gram374
private theorem box17503_1_gram372_checked : box17503_1_gram372.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram371_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram372_run box17503_1_gram372_left_eq box17503_1_gram372_right_eq box17503_1_gram373_checked box17503_1_gram374_checked

private theorem box17503_1_gram375_run : box17503_1_gram371_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram371_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram371_right

private def box17503_1_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram371_right 0 0 1 8 (119903842321146) false).map Grid.toRows)
private def box17503_1_gram375_left : Option (Grid 11) := box17503_1_gram375_leftRows.map Grid.ofRows
private theorem box17503_1_gram375_left_eq : splitChild? row17503Orientation.signs box17503_1_gram371_right 0 0 1 8 (119903842321146) false = box17503_1_gram375_left := by decide +kernel

private def box17503_1_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram371_right 0 0 1 8 (119903842321146) true).map Grid.toRows)
private def box17503_1_gram375_right : Option (Grid 11) := box17503_1_gram375_rightRows.map Grid.ofRows
private theorem box17503_1_gram375_right_eq : splitChild? row17503Orientation.signs box17503_1_gram371_right 0 0 1 8 (119903842321146) true = box17503_1_gram375_right := by decide +kernel

private def box17503_1_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram375_left.bind (run row17503Orientation.signs 8 0x21766194645354a291a265929582637292a172a142a13281a94121306120321053a87296927682a5a28591a292a172a132818231a32121804210321082a5a285823121803210a9814381408180312180))).map Grid.toRows)
private def box17503_1_gram376_run0 : Option (Grid 11) := box17503_1_gram376_run0Rows.map Grid.ofRows
private theorem box17503_1_gram376_run0_eq : (box17503_1_gram375_left.bind (run row17503Orientation.signs 8 0x21766194645354a291a265929582637292a172a142a13281a94121306120321053a87296927682a5a28591a292a172a132818231a32121804210321082a5a285823121803210a9814381408180312180)) = box17503_1_gram376_run0 := by decide +kernel

private def box17503_1_gram376_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram376_run0.bind (run row17503Orientation.signs 8 0x21766194645354a291a265929582637292a172a142a13281a94121306120321053a87296927682a5a28591a292a172a132818231a32121804210321082a5a285))).map Grid.toRows)
private def box17503_1_gram376_run8 : Option (Grid 11) := box17503_1_gram376_run8Rows.map Grid.ofRows
private theorem box17503_1_gram376_run8_eq : (box17503_1_gram376_run0.bind (run row17503Orientation.signs 8 0x21766194645354a291a265929582637292a172a142a13281a94121306120321053a87296927682a5a28591a292a172a132818231a32121804210321082a5a285)) = box17503_1_gram376_run8 := by decide +kernel

private def box17503_1_gram376_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram376_run8.bind (run row17503Orientation.signs 8 0x21766194645354a291a265929582637292a172a142a13281a94121306120321053a87296927682a5a28591a292a172a1))).map Grid.toRows)
private def box17503_1_gram376_run16 : Option (Grid 11) := box17503_1_gram376_run16Rows.map Grid.ofRows
private theorem box17503_1_gram376_run16_eq : (box17503_1_gram376_run8.bind (run row17503Orientation.signs 8 0x21766194645354a291a265929582637292a172a142a13281a94121306120321053a87296927682a5a28591a292a172a1)) = box17503_1_gram376_run16 := by decide +kernel

private def box17503_1_gram376_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram376_run16.bind (run row17503Orientation.signs 8 0x21766194645354a291a265929582637292a172a142a13281a941213061203210))).map Grid.toRows)
private def box17503_1_gram376_run24 : Option (Grid 11) := box17503_1_gram376_run24Rows.map Grid.ofRows
private theorem box17503_1_gram376_run24_eq : (box17503_1_gram376_run16.bind (run row17503Orientation.signs 8 0x21766194645354a291a265929582637292a172a142a13281a941213061203210)) = box17503_1_gram376_run24 := by decide +kernel

private def box17503_1_gram376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram376_run24.bind (run row17503Orientation.signs 8 0x21766194645354a291a2659295826372))).map Grid.toRows)
private def box17503_1_gram376_run32 : Option (Grid 11) := box17503_1_gram376_run32Rows.map Grid.ofRows
private theorem box17503_1_gram376_run32_eq : (box17503_1_gram376_run24.bind (run row17503Orientation.signs 8 0x21766194645354a291a2659295826372)) = box17503_1_gram376_run32 := by decide +kernel

private theorem box17503_1_gram376_run : box17503_1_gram375_left.bind (run row17503Orientation.signs 40 0x21766194645354a291a265929582637292a172a142a13281a94121306120321053a87296927682a5a28591a292a172a132818231a32121804210321082a5a285823121803210a9814381408180312180) = box17503_1_gram376_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x21766194645354a291a265929582637292a172a142a13281a94121306120321053a87296927682a5a28591a292a172a132818231a32121804210321082a5a285823121803210a9814381408180312180 box17503_1_gram376_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x21766194645354a291a265929582637292a172a142a13281a94121306120321053a87296927682a5a28591a292a172a132818231a32121804210321082a5a285 box17503_1_gram376_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x21766194645354a291a265929582637292a172a142a13281a94121306120321053a87296927682a5a28591a292a172a1 box17503_1_gram376_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x21766194645354a291a265929582637292a172a142a13281a941213061203210 box17503_1_gram376_run24_eq (box17503_1_gram376_run32_eq))))

def box17503_1_gram376 : Tree 11 := .close 40 0x21766194645354a291a265929582637292a172a142a13281a94121306120321053a87296927682a5a28591a292a172a132818231a32121804210321082a5a285823121803210a9814381408180312180
private theorem box17503_1_gram376_checked : box17503_1_gram376.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram375_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram376_run (by decide +kernel)

private def box17503_1_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram375_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_1_gram377_run0 : Option (Grid 11) := box17503_1_gram377_run0Rows.map Grid.ofRows
private theorem box17503_1_gram377_run0_eq : (box17503_1_gram375_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_1_gram377_run0 := by decide +kernel

private theorem box17503_1_gram377_run : box17503_1_gram375_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_1_gram377_run0 :=
  box17503_1_gram377_run0_eq

private def box17503_1_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram377_run0 0 0 1 10 (104364364575780) false).map Grid.toRows)
private def box17503_1_gram377_left : Option (Grid 11) := box17503_1_gram377_leftRows.map Grid.ofRows
private theorem box17503_1_gram377_left_eq : splitChild? row17503Orientation.signs box17503_1_gram377_run0 0 0 1 10 (104364364575780) false = box17503_1_gram377_left := by decide +kernel

private def box17503_1_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram377_run0 0 0 1 10 (104364364575780) true).map Grid.toRows)
private def box17503_1_gram377_right : Option (Grid 11) := box17503_1_gram377_rightRows.map Grid.ofRows
private theorem box17503_1_gram377_right_eq : splitChild? row17503Orientation.signs box17503_1_gram377_run0 0 0 1 10 (104364364575780) true = box17503_1_gram377_right := by decide +kernel

private def box17503_1_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram377_left.bind (run row17503Orientation.signs 7 0x4031908393814381918487a184a1))).map Grid.toRows)
private def box17503_1_gram378_run0 : Option (Grid 11) := box17503_1_gram378_run0Rows.map Grid.ofRows
private theorem box17503_1_gram378_run0_eq : (box17503_1_gram377_left.bind (run row17503Orientation.signs 7 0x4031908393814381918487a184a1)) = box17503_1_gram378_run0 := by decide +kernel

private theorem box17503_1_gram378_run : box17503_1_gram377_left.bind (run row17503Orientation.signs 7 0x4031908393814381918487a184a1) = box17503_1_gram378_run0 :=
  box17503_1_gram378_run0_eq

private def box17503_1_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram378_run0 0 0 8 10 (-156200421425244) false).map Grid.toRows)
private def box17503_1_gram378_left : Option (Grid 11) := box17503_1_gram378_leftRows.map Grid.ofRows
private theorem box17503_1_gram378_left_eq : splitChild? row17503Orientation.signs box17503_1_gram378_run0 0 0 8 10 (-156200421425244) false = box17503_1_gram378_left := by decide +kernel

private def box17503_1_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram378_run0 0 0 8 10 (-156200421425244) true).map Grid.toRows)
private def box17503_1_gram378_right : Option (Grid 11) := box17503_1_gram378_rightRows.map Grid.ofRows
private theorem box17503_1_gram378_right_eq : splitChild? row17503Orientation.signs box17503_1_gram378_run0 0 0 8 10 (-156200421425244) true = box17503_1_gram378_right := by decide +kernel

private def box17503_1_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram378_left.bind (run row17503Orientation.signs 8 0x6094405390625062605260a140a1a6716571a0616480612061a950a8a09690626052a6716571612061a9605275a1a67165716194a674518375a153a864a79276518397a174a172a1a37175a853a850a8a385718387a190a1a371a041403171a4504374a154a192a14381a94153a891a851a8748387a184a1a381a081))).map Grid.toRows)
private def box17503_1_gram379_run0 : Option (Grid 11) := box17503_1_gram379_run0Rows.map Grid.ofRows
private theorem box17503_1_gram379_run0_eq : (box17503_1_gram378_left.bind (run row17503Orientation.signs 8 0x6094405390625062605260a140a1a6716571a0616480612061a950a8a09690626052a6716571612061a9605275a1a67165716194a674518375a153a864a79276518397a174a172a1a37175a853a850a8a385718387a190a1a371a041403171a4504374a154a192a14381a94153a891a851a8748387a184a1a381a081)) = box17503_1_gram379_run0 := by decide +kernel

private def box17503_1_gram379_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram379_run0.bind (run row17503Orientation.signs 8 0x6094405390625062605260a140a1a6716571a0616480612061a950a8a09690626052a6716571612061a9605275a1a67165716194a674518375a153a864a79276518397a174a172a1a37175a853a850a8a385718387a190a1a371a041403171a4504374a154a192a14381a941))).map Grid.toRows)
private def box17503_1_gram379_run8 : Option (Grid 11) := box17503_1_gram379_run8Rows.map Grid.ofRows
private theorem box17503_1_gram379_run8_eq : (box17503_1_gram379_run0.bind (run row17503Orientation.signs 8 0x6094405390625062605260a140a1a6716571a0616480612061a950a8a09690626052a6716571612061a9605275a1a67165716194a674518375a153a864a79276518397a174a172a1a37175a853a850a8a385718387a190a1a371a041403171a4504374a154a192a14381a941)) = box17503_1_gram379_run8 := by decide +kernel

private def box17503_1_gram379_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram379_run8.bind (run row17503Orientation.signs 8 0x6094405390625062605260a140a1a6716571a0616480612061a950a8a09690626052a6716571612061a9605275a1a67165716194a674518375a153a864a79276518397a174a172a1a37175a853a850a8a385718387a190a1a371a041))).map Grid.toRows)
private def box17503_1_gram379_run16 : Option (Grid 11) := box17503_1_gram379_run16Rows.map Grid.ofRows
private theorem box17503_1_gram379_run16_eq : (box17503_1_gram379_run8.bind (run row17503Orientation.signs 8 0x6094405390625062605260a140a1a6716571a0616480612061a950a8a09690626052a6716571612061a9605275a1a67165716194a674518375a153a864a79276518397a174a172a1a37175a853a850a8a385718387a190a1a371a041)) = box17503_1_gram379_run16 := by decide +kernel

private def box17503_1_gram379_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram379_run16.bind (run row17503Orientation.signs 8 0x6094405390625062605260a140a1a6716571a0616480612061a950a8a09690626052a6716571612061a9605275a1a67165716194a674518375a153a864a79276518397a174a172a1a37175a8))).map Grid.toRows)
private def box17503_1_gram379_run24 : Option (Grid 11) := box17503_1_gram379_run24Rows.map Grid.ofRows
private theorem box17503_1_gram379_run24_eq : (box17503_1_gram379_run16.bind (run row17503Orientation.signs 8 0x6094405390625062605260a140a1a6716571a0616480612061a950a8a09690626052a6716571612061a9605275a1a67165716194a674518375a153a864a79276518397a174a172a1a37175a8)) = box17503_1_gram379_run24 := by decide +kernel

private def box17503_1_gram379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram379_run24.bind (run row17503Orientation.signs 8 0x6094405390625062605260a140a1a6716571a0616480612061a950a8a09690626052a6716571612061a9605275a1a67165716194a674518375a153a8))).map Grid.toRows)
private def box17503_1_gram379_run32 : Option (Grid 11) := box17503_1_gram379_run32Rows.map Grid.ofRows
private theorem box17503_1_gram379_run32_eq : (box17503_1_gram379_run24.bind (run row17503Orientation.signs 8 0x6094405390625062605260a140a1a6716571a0616480612061a950a8a09690626052a6716571612061a9605275a1a67165716194a674518375a153a8)) = box17503_1_gram379_run32 := by decide +kernel

private def box17503_1_gram379_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram379_run32.bind (run row17503Orientation.signs 8 0x6094405390625062605260a140a1a6716571a0616480612061a950a8a09690626052a6716571612061a96052))).map Grid.toRows)
private def box17503_1_gram379_run40 : Option (Grid 11) := box17503_1_gram379_run40Rows.map Grid.ofRows
private theorem box17503_1_gram379_run40_eq : (box17503_1_gram379_run32.bind (run row17503Orientation.signs 8 0x6094405390625062605260a140a1a6716571a0616480612061a950a8a09690626052a6716571612061a96052)) = box17503_1_gram379_run40 := by decide +kernel

private def box17503_1_gram379_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram379_run40.bind (run row17503Orientation.signs 8 0x6094405390625062605260a140a1a6716571a0616480612061a950a8))).map Grid.toRows)
private def box17503_1_gram379_run48 : Option (Grid 11) := box17503_1_gram379_run48Rows.map Grid.ofRows
private theorem box17503_1_gram379_run48_eq : (box17503_1_gram379_run40.bind (run row17503Orientation.signs 8 0x6094405390625062605260a140a1a6716571a0616480612061a950a8)) = box17503_1_gram379_run48 := by decide +kernel

private def box17503_1_gram379_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram379_run48.bind (run row17503Orientation.signs 6 0x6094405390625062605260a1))).map Grid.toRows)
private def box17503_1_gram379_run56 : Option (Grid 11) := box17503_1_gram379_run56Rows.map Grid.ofRows
private theorem box17503_1_gram379_run56_eq : (box17503_1_gram379_run48.bind (run row17503Orientation.signs 6 0x6094405390625062605260a1)) = box17503_1_gram379_run56 := by decide +kernel

private theorem box17503_1_gram379_run : box17503_1_gram378_left.bind (run row17503Orientation.signs 62 0x6094405390625062605260a140a1a6716571a0616480612061a950a8a09690626052a6716571612061a9605275a1a67165716194a674518375a153a864a79276518397a174a172a1a37175a853a850a8a385718387a190a1a371a041403171a4504374a154a192a14381a94153a891a851a8748387a184a1a381a081) = box17503_1_gram379_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0x6094405390625062605260a140a1a6716571a0616480612061a950a8a09690626052a6716571612061a9605275a1a67165716194a674518375a153a864a79276518397a174a172a1a37175a853a850a8a385718387a190a1a371a041403171a4504374a154a192a14381a94153a891a851a8748387a184a1a381a081 box17503_1_gram379_run0_eq (run_from_eq row17503Orientation.signs 8 46 0x6094405390625062605260a140a1a6716571a0616480612061a950a8a09690626052a6716571612061a9605275a1a67165716194a674518375a153a864a79276518397a174a172a1a37175a853a850a8a385718387a190a1a371a041403171a4504374a154a192a14381a941 box17503_1_gram379_run8_eq (run_from_eq row17503Orientation.signs 8 38 0x6094405390625062605260a140a1a6716571a0616480612061a950a8a09690626052a6716571612061a9605275a1a67165716194a674518375a153a864a79276518397a174a172a1a37175a853a850a8a385718387a190a1a371a041 box17503_1_gram379_run16_eq (run_from_eq row17503Orientation.signs 8 30 0x6094405390625062605260a140a1a6716571a0616480612061a950a8a09690626052a6716571612061a9605275a1a67165716194a674518375a153a864a79276518397a174a172a1a37175a8 box17503_1_gram379_run24_eq (run_from_eq row17503Orientation.signs 8 22 0x6094405390625062605260a140a1a6716571a0616480612061a950a8a09690626052a6716571612061a9605275a1a67165716194a674518375a153a8 box17503_1_gram379_run32_eq (run_from_eq row17503Orientation.signs 8 14 0x6094405390625062605260a140a1a6716571a0616480612061a950a8a09690626052a6716571612061a96052 box17503_1_gram379_run40_eq (run_from_eq row17503Orientation.signs 8 6 0x6094405390625062605260a140a1a6716571a0616480612061a950a8 box17503_1_gram379_run48_eq (box17503_1_gram379_run56_eq)))))))

def box17503_1_gram379 : Tree 11 := .close 62 0x6094405390625062605260a140a1a6716571a0616480612061a950a8a09690626052a6716571612061a9605275a1a67165716194a674518375a153a864a79276518397a174a172a1a37175a853a850a8a385718387a190a1a371a041403171a4504374a154a192a14381a94153a891a851a8748387a184a1a381a081
private theorem box17503_1_gram379_checked : box17503_1_gram379.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram378_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram379_run (by decide +kernel)

private def box17503_1_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram378_right.bind (run row17503Orientation.signs 8 0x64a782a574a1a04171a474a174814081748384a1))).map Grid.toRows)
private def box17503_1_gram380_run0 : Option (Grid 11) := box17503_1_gram380_run0Rows.map Grid.ofRows
private theorem box17503_1_gram380_run0_eq : (box17503_1_gram378_right.bind (run row17503Orientation.signs 8 0x64a782a574a1a04171a474a174814081748384a1)) = box17503_1_gram380_run0 := by decide +kernel

private def box17503_1_gram380_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram380_run0.bind (run row17503Orientation.signs 2 0x64a782a5))).map Grid.toRows)
private def box17503_1_gram380_run8 : Option (Grid 11) := box17503_1_gram380_run8Rows.map Grid.ofRows
private theorem box17503_1_gram380_run8_eq : (box17503_1_gram380_run0.bind (run row17503Orientation.signs 2 0x64a782a5)) = box17503_1_gram380_run8 := by decide +kernel

private theorem box17503_1_gram380_run : box17503_1_gram378_right.bind (run row17503Orientation.signs 10 0x64a782a574a1a04171a474a174814081748384a1) = box17503_1_gram380_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x64a782a574a1a04171a474a174814081748384a1 box17503_1_gram380_run0_eq (box17503_1_gram380_run8_eq)

private def box17503_1_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram380_run8 0 0 1 8 (132432779278012) false).map Grid.toRows)
private def box17503_1_gram380_left : Option (Grid 11) := box17503_1_gram380_leftRows.map Grid.ofRows
private theorem box17503_1_gram380_left_eq : splitChild? row17503Orientation.signs box17503_1_gram380_run8 0 0 1 8 (132432779278012) false = box17503_1_gram380_left := by decide +kernel

private def box17503_1_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram380_run8 0 0 1 8 (132432779278012) true).map Grid.toRows)
private def box17503_1_gram380_right : Option (Grid 11) := box17503_1_gram380_rightRows.map Grid.ofRows
private theorem box17503_1_gram380_right_eq : splitChild? row17503Orientation.signs box17503_1_gram380_run8 0 0 1 8 (132432779278012) true = box17503_1_gram380_right := by decide +kernel

private def box17503_1_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram380_left.bind (run row17503Orientation.signs 8 0x8064869260929052605292a1908140816571a25182a0a9809580218075a851a850a861949184908487a184a190a140a1a981a0818031))).map Grid.toRows)
private def box17503_1_gram381_run0 : Option (Grid 11) := box17503_1_gram381_run0Rows.map Grid.ofRows
private theorem box17503_1_gram381_run0_eq : (box17503_1_gram380_left.bind (run row17503Orientation.signs 8 0x8064869260929052605292a1908140816571a25182a0a9809580218075a851a850a861949184908487a184a190a140a1a981a0818031)) = box17503_1_gram381_run0 := by decide +kernel

private def box17503_1_gram381_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram381_run0.bind (run row17503Orientation.signs 8 0x8064869260929052605292a1908140816571a25182a0a9809580218075a851a850a861949184))).map Grid.toRows)
private def box17503_1_gram381_run8 : Option (Grid 11) := box17503_1_gram381_run8Rows.map Grid.ofRows
private theorem box17503_1_gram381_run8_eq : (box17503_1_gram381_run0.bind (run row17503Orientation.signs 8 0x8064869260929052605292a1908140816571a25182a0a9809580218075a851a850a861949184)) = box17503_1_gram381_run8 := by decide +kernel

private def box17503_1_gram381_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram381_run8.bind (run row17503Orientation.signs 8 0x8064869260929052605292a1908140816571a25182a0))).map Grid.toRows)
private def box17503_1_gram381_run16 : Option (Grid 11) := box17503_1_gram381_run16Rows.map Grid.ofRows
private theorem box17503_1_gram381_run16_eq : (box17503_1_gram381_run8.bind (run row17503Orientation.signs 8 0x8064869260929052605292a1908140816571a25182a0)) = box17503_1_gram381_run16 := by decide +kernel

private def box17503_1_gram381_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram381_run16.bind (run row17503Orientation.signs 3 0x806486926092))).map Grid.toRows)
private def box17503_1_gram381_run24 : Option (Grid 11) := box17503_1_gram381_run24Rows.map Grid.ofRows
private theorem box17503_1_gram381_run24_eq : (box17503_1_gram381_run16.bind (run row17503Orientation.signs 3 0x806486926092)) = box17503_1_gram381_run24 := by decide +kernel

private theorem box17503_1_gram381_run : box17503_1_gram380_left.bind (run row17503Orientation.signs 27 0x8064869260929052605292a1908140816571a25182a0a9809580218075a851a850a861949184908487a184a190a140a1a981a0818031) = box17503_1_gram381_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x8064869260929052605292a1908140816571a25182a0a9809580218075a851a850a861949184908487a184a190a140a1a981a0818031 box17503_1_gram381_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x8064869260929052605292a1908140816571a25182a0a9809580218075a851a850a861949184 box17503_1_gram381_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x8064869260929052605292a1908140816571a25182a0 box17503_1_gram381_run16_eq (box17503_1_gram381_run24_eq)))

def box17503_1_gram381 : Tree 11 := .close 27 0x8064869260929052605292a1908140816571a25182a0a9809580218075a851a850a861949184908487a184a190a140a1a981a0818031
private theorem box17503_1_gram381_checked : box17503_1_gram381.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram380_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram381_run (by decide +kernel)

private def box17503_1_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram380_right.bind (run row17503Orientation.signs 8 0x927692a197817281873121a0a980918487a3718387a184a190a1a981a381a0818031))).map Grid.toRows)
private def box17503_1_gram382_run0 : Option (Grid 11) := box17503_1_gram382_run0Rows.map Grid.ofRows
private theorem box17503_1_gram382_run0_eq : (box17503_1_gram380_right.bind (run row17503Orientation.signs 8 0x927692a197817281873121a0a980918487a3718387a184a190a1a981a381a0818031)) = box17503_1_gram382_run0 := by decide +kernel

private def box17503_1_gram382_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram382_run0.bind (run row17503Orientation.signs 8 0x927692a197817281873121a0a980918487a3))).map Grid.toRows)
private def box17503_1_gram382_run8 : Option (Grid 11) := box17503_1_gram382_run8Rows.map Grid.ofRows
private theorem box17503_1_gram382_run8_eq : (box17503_1_gram382_run0.bind (run row17503Orientation.signs 8 0x927692a197817281873121a0a980918487a3)) = box17503_1_gram382_run8 := by decide +kernel

private def box17503_1_gram382_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram382_run8.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_1_gram382_run16 : Option (Grid 11) := box17503_1_gram382_run16Rows.map Grid.ofRows
private theorem box17503_1_gram382_run16_eq : (box17503_1_gram382_run8.bind (run row17503Orientation.signs 1 0x9276)) = box17503_1_gram382_run16 := by decide +kernel

private theorem box17503_1_gram382_run : box17503_1_gram380_right.bind (run row17503Orientation.signs 17 0x927692a197817281873121a0a980918487a3718387a184a190a1a981a381a0818031) = box17503_1_gram382_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x927692a197817281873121a0a980918487a3718387a184a190a1a981a381a0818031 box17503_1_gram382_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x927692a197817281873121a0a980918487a3 box17503_1_gram382_run8_eq (box17503_1_gram382_run16_eq))

def box17503_1_gram382 : Tree 11 := .close 17 0x927692a197817281873121a0a980918487a3718387a184a190a1a981a381a0818031
private theorem box17503_1_gram382_checked : box17503_1_gram382.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram380_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram382_run (by decide +kernel)

def box17503_1_gram380 : Tree 11 := .split 10 0x64a782a574a1a04171a474a174814081748384a1 1 8 (132432779278012) box17503_1_gram381 box17503_1_gram382
private theorem box17503_1_gram380_checked : box17503_1_gram380.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram378_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram380_run box17503_1_gram380_left_eq box17503_1_gram380_right_eq box17503_1_gram381_checked box17503_1_gram382_checked

def box17503_1_gram378 : Tree 11 := .split 7 0x4031908393814381918487a184a1 8 10 (-156200421425244) box17503_1_gram379 box17503_1_gram380
private theorem box17503_1_gram378_checked : box17503_1_gram378.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram377_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram378_run box17503_1_gram378_left_eq box17503_1_gram378_right_eq box17503_1_gram379_checked box17503_1_gram380_checked

private def box17503_1_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram377_right.bind (run row17503Orientation.signs 4 0x438191a451a484a1))).map Grid.toRows)
private def box17503_1_gram383_run0 : Option (Grid 11) := box17503_1_gram383_run0Rows.map Grid.ofRows
private theorem box17503_1_gram383_run0_eq : (box17503_1_gram377_right.bind (run row17503Orientation.signs 4 0x438191a451a484a1)) = box17503_1_gram383_run0 := by decide +kernel

private theorem box17503_1_gram383_run : box17503_1_gram377_right.bind (run row17503Orientation.signs 4 0x438191a451a484a1) = box17503_1_gram383_run0 :=
  box17503_1_gram383_run0_eq

private def box17503_1_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram383_run0 0 0 8 10 (-156200421425244) false).map Grid.toRows)
private def box17503_1_gram383_left : Option (Grid 11) := box17503_1_gram383_leftRows.map Grid.ofRows
private theorem box17503_1_gram383_left_eq : splitChild? row17503Orientation.signs box17503_1_gram383_run0 0 0 8 10 (-156200421425244) false = box17503_1_gram383_left := by decide +kernel

private def box17503_1_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram383_run0 0 0 8 10 (-156200421425244) true).map Grid.toRows)
private def box17503_1_gram383_right : Option (Grid 11) := box17503_1_gram383_rightRows.map Grid.ofRows
private theorem box17503_1_gram383_right_eq : splitChild? row17503Orientation.signs box17503_1_gram383_run0 0 0 8 10 (-156200421425244) true = box17503_1_gram383_right := by decide +kernel

private def box17503_1_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram383_left.bind (run row17503Orientation.signs 8 0x321032a82187729682a5a38592a172a1a371a27153a8729671a497a174a192a1a371a94191a87483718387a1))).map Grid.toRows)
private def box17503_1_gram384_run0 : Option (Grid 11) := box17503_1_gram384_run0Rows.map Grid.ofRows
private theorem box17503_1_gram384_run0_eq : (box17503_1_gram383_left.bind (run row17503Orientation.signs 8 0x321032a82187729682a5a38592a172a1a371a27153a8729671a497a174a192a1a371a94191a87483718387a1)) = box17503_1_gram384_run0 := by decide +kernel

private def box17503_1_gram384_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram384_run0.bind (run row17503Orientation.signs 8 0x321032a82187729682a5a38592a172a1a371a27153a8729671a497a1))).map Grid.toRows)
private def box17503_1_gram384_run8 : Option (Grid 11) := box17503_1_gram384_run8Rows.map Grid.ofRows
private theorem box17503_1_gram384_run8_eq : (box17503_1_gram384_run0.bind (run row17503Orientation.signs 8 0x321032a82187729682a5a38592a172a1a371a27153a8729671a497a1)) = box17503_1_gram384_run8 := by decide +kernel

private def box17503_1_gram384_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram384_run8.bind (run row17503Orientation.signs 6 0x321032a82187729682a5a385))).map Grid.toRows)
private def box17503_1_gram384_run16 : Option (Grid 11) := box17503_1_gram384_run16Rows.map Grid.ofRows
private theorem box17503_1_gram384_run16_eq : (box17503_1_gram384_run8.bind (run row17503Orientation.signs 6 0x321032a82187729682a5a385)) = box17503_1_gram384_run16 := by decide +kernel

private theorem box17503_1_gram384_run : box17503_1_gram383_left.bind (run row17503Orientation.signs 22 0x321032a82187729682a5a38592a172a1a371a27153a8729671a497a174a192a1a371a94191a87483718387a1) = box17503_1_gram384_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321032a82187729682a5a38592a172a1a371a27153a8729671a497a174a192a1a371a94191a87483718387a1 box17503_1_gram384_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a82187729682a5a38592a172a1a371a27153a8729671a497a1 box17503_1_gram384_run8_eq (box17503_1_gram384_run16_eq))

def box17503_1_gram384 : Tree 11 := .close 22 0x321032a82187729682a5a38592a172a1a371a27153a8729671a497a174a192a1a371a94191a87483718387a1
private theorem box17503_1_gram384_checked : box17503_1_gram384.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram383_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram384_run (by decide +kernel)

private def box17503_1_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram383_right.bind (run row17503Orientation.signs 7 0x53a897a154a1a94191a851a8a381))).map Grid.toRows)
private def box17503_1_gram385_run0 : Option (Grid 11) := box17503_1_gram385_run0Rows.map Grid.ofRows
private theorem box17503_1_gram385_run0_eq : (box17503_1_gram383_right.bind (run row17503Orientation.signs 7 0x53a897a154a1a94191a851a8a381)) = box17503_1_gram385_run0 := by decide +kernel

private theorem box17503_1_gram385_run : box17503_1_gram383_right.bind (run row17503Orientation.signs 7 0x53a897a154a1a94191a851a8a381) = box17503_1_gram385_run0 :=
  box17503_1_gram385_run0_eq

private def box17503_1_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram385_run0 0 0 1 8 (132432779278012) false).map Grid.toRows)
private def box17503_1_gram385_left : Option (Grid 11) := box17503_1_gram385_leftRows.map Grid.ofRows
private theorem box17503_1_gram385_left_eq : splitChild? row17503Orientation.signs box17503_1_gram385_run0 0 0 1 8 (132432779278012) false = box17503_1_gram385_left := by decide +kernel

private def box17503_1_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram385_run0 0 0 1 8 (132432779278012) true).map Grid.toRows)
private def box17503_1_gram385_right : Option (Grid 11) := box17503_1_gram385_rightRows.map Grid.ofRows
private theorem box17503_1_gram385_right_eq : splitChild? row17503Orientation.signs box17503_1_gram385_run0 0 0 1 8 (132432779278012) true = box17503_1_gram385_right := by decide +kernel

private def box17503_1_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram385_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a172a1a251218051a85198954393818031))).map Grid.toRows)
private def box17503_1_gram386_run0 : Option (Grid 11) := box17503_1_gram386_run0Rows.map Grid.ofRows
private theorem box17503_1_gram386_run0_eq : (box17503_1_gram385_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a172a1a251218051a85198954393818031)) = box17503_1_gram386_run0 := by decide +kernel

private def box17503_1_gram386_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram386_run0.bind (run row17503Orientation.signs 6 0x21a7219772969276976292a1))).map Grid.toRows)
private def box17503_1_gram386_run8 : Option (Grid 11) := box17503_1_gram386_run8Rows.map Grid.ofRows
private theorem box17503_1_gram386_run8_eq : (box17503_1_gram386_run0.bind (run row17503Orientation.signs 6 0x21a7219772969276976292a1)) = box17503_1_gram386_run8 := by decide +kernel

private theorem box17503_1_gram386_run : box17503_1_gram385_left.bind (run row17503Orientation.signs 14 0x21a7219772969276976292a172a1a251218051a85198954393818031) = box17503_1_gram386_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x21a7219772969276976292a172a1a251218051a85198954393818031 box17503_1_gram386_run0_eq (box17503_1_gram386_run8_eq)

def box17503_1_gram386 : Tree 11 := .close 14 0x21a7219772969276976292a172a1a251218051a85198954393818031
private theorem box17503_1_gram386_checked : box17503_1_gram386.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram385_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram386_run (by decide +kernel)

private def box17503_1_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram385_right.bind (run row17503Orientation.signs 8 0x21a77296a285217571838273875397a187a175a192a1a271a25172515198729671a47183954397a187a175a174a154a192a1a94153a891a851a8519871a4918474837183954387a184a1a38193814381))).map Grid.toRows)
private def box17503_1_gram387_run0 : Option (Grid 11) := box17503_1_gram387_run0Rows.map Grid.ofRows
private theorem box17503_1_gram387_run0_eq : (box17503_1_gram385_right.bind (run row17503Orientation.signs 8 0x21a77296a285217571838273875397a187a175a192a1a271a25172515198729671a47183954397a187a175a174a154a192a1a94153a891a851a8519871a4918474837183954387a184a1a38193814381)) = box17503_1_gram387_run0 := by decide +kernel

private def box17503_1_gram387_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram387_run0.bind (run row17503Orientation.signs 8 0x21a77296a285217571838273875397a187a175a192a1a271a25172515198729671a47183954397a187a175a174a154a192a1a94153a891a851a8519871a49184))).map Grid.toRows)
private def box17503_1_gram387_run8 : Option (Grid 11) := box17503_1_gram387_run8Rows.map Grid.ofRows
private theorem box17503_1_gram387_run8_eq : (box17503_1_gram387_run0.bind (run row17503Orientation.signs 8 0x21a77296a285217571838273875397a187a175a192a1a271a25172515198729671a47183954397a187a175a174a154a192a1a94153a891a851a8519871a49184)) = box17503_1_gram387_run8 := by decide +kernel

private def box17503_1_gram387_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram387_run8.bind (run row17503Orientation.signs 8 0x21a77296a285217571838273875397a187a175a192a1a271a25172515198729671a47183954397a187a175a174a154a1))).map Grid.toRows)
private def box17503_1_gram387_run16 : Option (Grid 11) := box17503_1_gram387_run16Rows.map Grid.ofRows
private theorem box17503_1_gram387_run16_eq : (box17503_1_gram387_run8.bind (run row17503Orientation.signs 8 0x21a77296a285217571838273875397a187a175a192a1a271a25172515198729671a47183954397a187a175a174a154a1)) = box17503_1_gram387_run16 := by decide +kernel

private def box17503_1_gram387_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram387_run16.bind (run row17503Orientation.signs 8 0x21a77296a285217571838273875397a187a175a192a1a271a251725151987296))).map Grid.toRows)
private def box17503_1_gram387_run24 : Option (Grid 11) := box17503_1_gram387_run24Rows.map Grid.ofRows
private theorem box17503_1_gram387_run24_eq : (box17503_1_gram387_run16.bind (run row17503Orientation.signs 8 0x21a77296a285217571838273875397a187a175a192a1a271a251725151987296)) = box17503_1_gram387_run24 := by decide +kernel

private def box17503_1_gram387_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram387_run24.bind (run row17503Orientation.signs 8 0x21a77296a285217571838273875397a1))).map Grid.toRows)
private def box17503_1_gram387_run32 : Option (Grid 11) := box17503_1_gram387_run32Rows.map Grid.ofRows
private theorem box17503_1_gram387_run32_eq : (box17503_1_gram387_run24.bind (run row17503Orientation.signs 8 0x21a77296a285217571838273875397a1)) = box17503_1_gram387_run32 := by decide +kernel

private theorem box17503_1_gram387_run : box17503_1_gram385_right.bind (run row17503Orientation.signs 40 0x21a77296a285217571838273875397a187a175a192a1a271a25172515198729671a47183954397a187a175a174a154a192a1a94153a891a851a8519871a4918474837183954387a184a1a38193814381) = box17503_1_gram387_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x21a77296a285217571838273875397a187a175a192a1a271a25172515198729671a47183954397a187a175a174a154a192a1a94153a891a851a8519871a4918474837183954387a184a1a38193814381 box17503_1_gram387_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x21a77296a285217571838273875397a187a175a192a1a271a25172515198729671a47183954397a187a175a174a154a192a1a94153a891a851a8519871a49184 box17503_1_gram387_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x21a77296a285217571838273875397a187a175a192a1a271a25172515198729671a47183954397a187a175a174a154a1 box17503_1_gram387_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x21a77296a285217571838273875397a187a175a192a1a271a251725151987296 box17503_1_gram387_run24_eq (box17503_1_gram387_run32_eq))))

def box17503_1_gram387 : Tree 11 := .close 40 0x21a77296a285217571838273875397a187a175a192a1a271a25172515198729671a47183954397a187a175a174a154a192a1a94153a891a851a8519871a4918474837183954387a184a1a38193814381
private theorem box17503_1_gram387_checked : box17503_1_gram387.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram385_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram387_run (by decide +kernel)

def box17503_1_gram385 : Tree 11 := .split 7 0x53a897a154a1a94191a851a8a381 1 8 (132432779278012) box17503_1_gram386 box17503_1_gram387
private theorem box17503_1_gram385_checked : box17503_1_gram385.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram383_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram385_run box17503_1_gram385_left_eq box17503_1_gram385_right_eq box17503_1_gram386_checked box17503_1_gram387_checked

def box17503_1_gram383 : Tree 11 := .split 4 0x438191a451a484a1 8 10 (-156200421425244) box17503_1_gram384 box17503_1_gram385
private theorem box17503_1_gram383_checked : box17503_1_gram383.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram377_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram383_run box17503_1_gram383_left_eq box17503_1_gram383_right_eq box17503_1_gram384_checked box17503_1_gram385_checked

def box17503_1_gram377 : Tree 11 := .split 1 0x8031 1 10 (104364364575780) box17503_1_gram378 box17503_1_gram383
private theorem box17503_1_gram377_checked : box17503_1_gram377.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram375_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram377_run box17503_1_gram377_left_eq box17503_1_gram377_right_eq box17503_1_gram378_checked box17503_1_gram383_checked

def box17503_1_gram375 : Tree 11 := .split 0 0x0 1 8 (119903842321146) box17503_1_gram376 box17503_1_gram377
private theorem box17503_1_gram375_checked : box17503_1_gram375.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram371_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram375_run box17503_1_gram375_left_eq box17503_1_gram375_right_eq box17503_1_gram376_checked box17503_1_gram377_checked

def box17503_1_gram371 : Tree 11 := .split 1 0x84a1 8 10 (-169159435637610) box17503_1_gram372 box17503_1_gram375
private theorem box17503_1_gram371_checked : box17503_1_gram371.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram370_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram371_run box17503_1_gram371_left_eq box17503_1_gram371_right_eq box17503_1_gram372_checked box17503_1_gram375_checked

private def box17503_1_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram370_right.bind (run row17503Orientation.signs 2 0x91a484a1))).map Grid.toRows)
private def box17503_1_gram388_run0 : Option (Grid 11) := box17503_1_gram388_run0Rows.map Grid.ofRows
private theorem box17503_1_gram388_run0_eq : (box17503_1_gram370_right.bind (run row17503Orientation.signs 2 0x91a484a1)) = box17503_1_gram388_run0 := by decide +kernel

private theorem box17503_1_gram388_run : box17503_1_gram370_right.bind (run row17503Orientation.signs 2 0x91a484a1) = box17503_1_gram388_run0 :=
  box17503_1_gram388_run0_eq

private def box17503_1_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram388_run0 0 0 8 10 (-169159435637610) false).map Grid.toRows)
private def box17503_1_gram388_left : Option (Grid 11) := box17503_1_gram388_leftRows.map Grid.ofRows
private theorem box17503_1_gram388_left_eq : splitChild? row17503Orientation.signs box17503_1_gram388_run0 0 0 8 10 (-169159435637610) false = box17503_1_gram388_left := by decide +kernel

private def box17503_1_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram388_run0 0 0 8 10 (-169159435637610) true).map Grid.toRows)
private def box17503_1_gram388_right : Option (Grid 11) := box17503_1_gram388_rightRows.map Grid.ofRows
private theorem box17503_1_gram388_right_eq : splitChild? row17503Orientation.signs box17503_1_gram388_run0 0 0 8 10 (-169159435637610) true = box17503_1_gram388_right := by decide +kernel

private def box17503_1_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram388_left.bind (run row17503Orientation.signs 6 0x53a8a385619464a9a94191a8))).map Grid.toRows)
private def box17503_1_gram389_run0 : Option (Grid 11) := box17503_1_gram389_run0Rows.map Grid.ofRows
private theorem box17503_1_gram389_run0_eq : (box17503_1_gram388_left.bind (run row17503Orientation.signs 6 0x53a8a385619464a9a94191a8)) = box17503_1_gram389_run0 := by decide +kernel

private theorem box17503_1_gram389_run : box17503_1_gram388_left.bind (run row17503Orientation.signs 6 0x53a8a385619464a9a94191a8) = box17503_1_gram389_run0 :=
  box17503_1_gram389_run0_eq

private def box17503_1_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram389_run0 0 0 1 8 (119903842321146) false).map Grid.toRows)
private def box17503_1_gram389_left : Option (Grid 11) := box17503_1_gram389_leftRows.map Grid.ofRows
private theorem box17503_1_gram389_left_eq : splitChild? row17503Orientation.signs box17503_1_gram389_run0 0 0 1 8 (119903842321146) false = box17503_1_gram389_left := by decide +kernel

private def box17503_1_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram389_run0 0 0 1 8 (119903842321146) true).map Grid.toRows)
private def box17503_1_gram389_right : Option (Grid 11) := box17503_1_gram389_rightRows.map Grid.ofRows
private theorem box17503_1_gram389_right_eq : splitChild? row17503Orientation.signs box17503_1_gram389_run0 0 0 1 8 (119903842321146) true = box17503_1_gram389_right := by decide +kernel

private def box17503_1_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram389_left.bind (run row17503Orientation.signs 8 0xa285a852a27182717261218061207296718387a192a180312180))).map Grid.toRows)
private def box17503_1_gram390_run0 : Option (Grid 11) := box17503_1_gram390_run0Rows.map Grid.ofRows
private theorem box17503_1_gram390_run0_eq : (box17503_1_gram389_left.bind (run row17503Orientation.signs 8 0xa285a852a27182717261218061207296718387a192a180312180)) = box17503_1_gram390_run0 := by decide +kernel

private def box17503_1_gram390_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram390_run0.bind (run row17503Orientation.signs 5 0xa285a852a27182717261))).map Grid.toRows)
private def box17503_1_gram390_run8 : Option (Grid 11) := box17503_1_gram390_run8Rows.map Grid.ofRows
private theorem box17503_1_gram390_run8_eq : (box17503_1_gram390_run0.bind (run row17503Orientation.signs 5 0xa285a852a27182717261)) = box17503_1_gram390_run8 := by decide +kernel

private theorem box17503_1_gram390_run : box17503_1_gram389_left.bind (run row17503Orientation.signs 13 0xa285a852a27182717261218061207296718387a192a180312180) = box17503_1_gram390_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa285a852a27182717261218061207296718387a192a180312180 box17503_1_gram390_run0_eq (box17503_1_gram390_run8_eq)

def box17503_1_gram390 : Tree 11 := .close 13 0xa285a852a27182717261218061207296718387a192a180312180
private theorem box17503_1_gram390_checked : box17503_1_gram390.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram389_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram390_run (by decide +kernel)

private def box17503_1_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram389_right.bind (run row17503Orientation.signs 8 0x90766084605297a150a14081867165719031703161a975a891a851a8519895a3718387a184a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_1_gram391_run0 : Option (Grid 11) := box17503_1_gram391_run0Rows.map Grid.ofRows
private theorem box17503_1_gram391_run0_eq : (box17503_1_gram389_right.bind (run row17503Orientation.signs 8 0x90766084605297a150a14081867165719031703161a975a891a851a8519895a3718387a184a1a981a3819381a0818031)) = box17503_1_gram391_run0 := by decide +kernel

private def box17503_1_gram391_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram391_run0.bind (run row17503Orientation.signs 8 0x90766084605297a150a14081867165719031703161a975a891a851a8519895a3))).map Grid.toRows)
private def box17503_1_gram391_run8 : Option (Grid 11) := box17503_1_gram391_run8Rows.map Grid.ofRows
private theorem box17503_1_gram391_run8_eq : (box17503_1_gram391_run0.bind (run row17503Orientation.signs 8 0x90766084605297a150a14081867165719031703161a975a891a851a8519895a3)) = box17503_1_gram391_run8 := by decide +kernel

private def box17503_1_gram391_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram391_run8.bind (run row17503Orientation.signs 8 0x90766084605297a150a1408186716571))).map Grid.toRows)
private def box17503_1_gram391_run16 : Option (Grid 11) := box17503_1_gram391_run16Rows.map Grid.ofRows
private theorem box17503_1_gram391_run16_eq : (box17503_1_gram391_run8.bind (run row17503Orientation.signs 8 0x90766084605297a150a1408186716571)) = box17503_1_gram391_run16 := by decide +kernel

private theorem box17503_1_gram391_run : box17503_1_gram389_right.bind (run row17503Orientation.signs 24 0x90766084605297a150a14081867165719031703161a975a891a851a8519895a3718387a184a1a981a3819381a0818031) = box17503_1_gram391_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x90766084605297a150a14081867165719031703161a975a891a851a8519895a3718387a184a1a981a3819381a0818031 box17503_1_gram391_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x90766084605297a150a14081867165719031703161a975a891a851a8519895a3 box17503_1_gram391_run8_eq (box17503_1_gram391_run16_eq))

def box17503_1_gram391 : Tree 11 := .close 24 0x90766084605297a150a14081867165719031703161a975a891a851a8519895a3718387a184a1a981a3819381a0818031
private theorem box17503_1_gram391_checked : box17503_1_gram391.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram389_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram391_run (by decide +kernel)

def box17503_1_gram389 : Tree 11 := .split 6 0x53a8a385619464a9a94191a8 1 8 (119903842321146) box17503_1_gram390 box17503_1_gram391
private theorem box17503_1_gram389_checked : box17503_1_gram389.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram388_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram389_run box17503_1_gram389_left_eq box17503_1_gram389_right_eq box17503_1_gram390_checked box17503_1_gram391_checked

private def box17503_1_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram388_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_1_gram392_run0 : Option (Grid 11) := box17503_1_gram392_run0Rows.map Grid.ofRows
private theorem box17503_1_gram392_run0_eq : (box17503_1_gram388_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_1_gram392_run0 := by decide +kernel

private theorem box17503_1_gram392_run : box17503_1_gram388_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_1_gram392_run0 :=
  box17503_1_gram392_run0_eq

private def box17503_1_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram392_run0 0 0 1 8 (119903842321146) false).map Grid.toRows)
private def box17503_1_gram392_left : Option (Grid 11) := box17503_1_gram392_leftRows.map Grid.ofRows
private theorem box17503_1_gram392_left_eq : splitChild? row17503Orientation.signs box17503_1_gram392_run0 0 0 1 8 (119903842321146) false = box17503_1_gram392_left := by decide +kernel

private def box17503_1_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram392_run0 0 0 1 8 (119903842321146) true).map Grid.toRows)
private def box17503_1_gram392_right : Option (Grid 11) := box17503_1_gram392_rightRows.map Grid.ofRows
private theorem box17503_1_gram392_right_eq : splitChild? row17503Orientation.signs box17503_1_gram392_run0 0 0 1 8 (119903842321146) true = box17503_1_gram392_right := by decide +kernel

private def box17503_1_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram392_left.bind (run row17503Orientation.signs 8 0x8064849393a2869260926082a3726072906292a172a193819081a94182319031a32121303210729682a5a285608491a28692976292a172a1328182312180321082a5a285438182312180321084a1a981408180312180))).map Grid.toRows)
private def box17503_1_gram393_run0 : Option (Grid 11) := box17503_1_gram393_run0Rows.map Grid.ofRows
private theorem box17503_1_gram393_run0_eq : (box17503_1_gram392_left.bind (run row17503Orientation.signs 8 0x8064849393a2869260926082a3726072906292a172a193819081a94182319031a32121303210729682a5a285608491a28692976292a172a1328182312180321082a5a285438182312180321084a1a981408180312180)) = box17503_1_gram393_run0 := by decide +kernel

private def box17503_1_gram393_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram393_run0.bind (run row17503Orientation.signs 8 0x8064849393a2869260926082a3726072906292a172a193819081a94182319031a32121303210729682a5a285608491a28692976292a172a1328182312180321082a5a2854381))).map Grid.toRows)
private def box17503_1_gram393_run8 : Option (Grid 11) := box17503_1_gram393_run8Rows.map Grid.ofRows
private theorem box17503_1_gram393_run8_eq : (box17503_1_gram393_run0.bind (run row17503Orientation.signs 8 0x8064849393a2869260926082a3726072906292a172a193819081a94182319031a32121303210729682a5a285608491a28692976292a172a1328182312180321082a5a2854381)) = box17503_1_gram393_run8 := by decide +kernel

private def box17503_1_gram393_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram393_run8.bind (run row17503Orientation.signs 8 0x8064849393a2869260926082a3726072906292a172a193819081a94182319031a32121303210729682a5a285608491a28692976292a1))).map Grid.toRows)
private def box17503_1_gram393_run16 : Option (Grid 11) := box17503_1_gram393_run16Rows.map Grid.ofRows
private theorem box17503_1_gram393_run16_eq : (box17503_1_gram393_run8.bind (run row17503Orientation.signs 8 0x8064849393a2869260926082a3726072906292a172a193819081a94182319031a32121303210729682a5a285608491a28692976292a1)) = box17503_1_gram393_run16 := by decide +kernel

private def box17503_1_gram393_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram393_run16.bind (run row17503Orientation.signs 8 0x8064849393a2869260926082a3726072906292a172a193819081a94182319031a32121303210))).map Grid.toRows)
private def box17503_1_gram393_run24 : Option (Grid 11) := box17503_1_gram393_run24Rows.map Grid.ofRows
private theorem box17503_1_gram393_run24_eq : (box17503_1_gram393_run16.bind (run row17503Orientation.signs 8 0x8064849393a2869260926082a3726072906292a172a193819081a94182319031a32121303210)) = box17503_1_gram393_run24 := by decide +kernel

private def box17503_1_gram393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram393_run24.bind (run row17503Orientation.signs 8 0x8064849393a2869260926082a3726072906292a172a1))).map Grid.toRows)
private def box17503_1_gram393_run32 : Option (Grid 11) := box17503_1_gram393_run32Rows.map Grid.ofRows
private theorem box17503_1_gram393_run32_eq : (box17503_1_gram393_run24.bind (run row17503Orientation.signs 8 0x8064849393a2869260926082a3726072906292a172a1)) = box17503_1_gram393_run32 := by decide +kernel

private def box17503_1_gram393_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram393_run32.bind (run row17503Orientation.signs 3 0x8064849393a2))).map Grid.toRows)
private def box17503_1_gram393_run40 : Option (Grid 11) := box17503_1_gram393_run40Rows.map Grid.ofRows
private theorem box17503_1_gram393_run40_eq : (box17503_1_gram393_run32.bind (run row17503Orientation.signs 3 0x8064849393a2)) = box17503_1_gram393_run40 := by decide +kernel

private theorem box17503_1_gram393_run : box17503_1_gram392_left.bind (run row17503Orientation.signs 43 0x8064849393a2869260926082a3726072906292a172a193819081a94182319031a32121303210729682a5a285608491a28692976292a172a1328182312180321082a5a285438182312180321084a1a981408180312180) = box17503_1_gram393_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x8064849393a2869260926082a3726072906292a172a193819081a94182319031a32121303210729682a5a285608491a28692976292a172a1328182312180321082a5a285438182312180321084a1a981408180312180 box17503_1_gram393_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x8064849393a2869260926082a3726072906292a172a193819081a94182319031a32121303210729682a5a285608491a28692976292a172a1328182312180321082a5a2854381 box17503_1_gram393_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x8064849393a2869260926082a3726072906292a172a193819081a94182319031a32121303210729682a5a285608491a28692976292a1 box17503_1_gram393_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x8064849393a2869260926082a3726072906292a172a193819081a94182319031a32121303210 box17503_1_gram393_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x8064849393a2869260926082a3726072906292a172a1 box17503_1_gram393_run32_eq (box17503_1_gram393_run40_eq)))))

def box17503_1_gram393 : Tree 11 := .close 43 0x8064849393a2869260926082a3726072906292a172a193819081a94182319031a32121303210729682a5a285608491a28692976292a172a1328182312180321082a5a285438182312180321084a1a981408180312180
private theorem box17503_1_gram393_checked : box17503_1_gram393.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram392_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram393_run (by decide +kernel)

private def box17503_1_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram392_right.bind (run row17503Orientation.signs 6 0x91a87483718387a184a14381))).map Grid.toRows)
private def box17503_1_gram394_run0 : Option (Grid 11) := box17503_1_gram394_run0Rows.map Grid.ofRows
private theorem box17503_1_gram394_run0_eq : (box17503_1_gram392_right.bind (run row17503Orientation.signs 6 0x91a87483718387a184a14381)) = box17503_1_gram394_run0 := by decide +kernel

private theorem box17503_1_gram394_run : box17503_1_gram392_right.bind (run row17503Orientation.signs 6 0x91a87483718387a184a14381) = box17503_1_gram394_run0 :=
  box17503_1_gram394_run0_eq

private def box17503_1_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram394_run0 0 0 1 10 (130282393000512) false).map Grid.toRows)
private def box17503_1_gram394_left : Option (Grid 11) := box17503_1_gram394_leftRows.map Grid.ofRows
private theorem box17503_1_gram394_left_eq : splitChild? row17503Orientation.signs box17503_1_gram394_run0 0 0 1 10 (130282393000512) false = box17503_1_gram394_left := by decide +kernel

private def box17503_1_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram394_run0 0 0 1 10 (130282393000512) true).map Grid.toRows)
private def box17503_1_gram394_right : Option (Grid 11) := box17503_1_gram394_rightRows.map Grid.ofRows
private theorem box17503_1_gram394_right_eq : splitChild? row17503Orientation.signs box17503_1_gram394_run0 0 0 1 10 (130282393000512) true = box17503_1_gram394_right := by decide +kernel

private def box17503_1_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram394_left.bind (run row17503Orientation.signs 8 0x806460828671873140318721218082a56194718387a1a27164a7729671a497a184a174a192a1a941))).map Grid.toRows)
private def box17503_1_gram395_run0 : Option (Grid 11) := box17503_1_gram395_run0Rows.map Grid.ofRows
private theorem box17503_1_gram395_run0_eq : (box17503_1_gram394_left.bind (run row17503Orientation.signs 8 0x806460828671873140318721218082a56194718387a1a27164a7729671a497a184a174a192a1a941)) = box17503_1_gram395_run0 := by decide +kernel

private def box17503_1_gram395_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram395_run0.bind (run row17503Orientation.signs 8 0x806460828671873140318721218082a56194718387a1a271))).map Grid.toRows)
private def box17503_1_gram395_run8 : Option (Grid 11) := box17503_1_gram395_run8Rows.map Grid.ofRows
private theorem box17503_1_gram395_run8_eq : (box17503_1_gram395_run0.bind (run row17503Orientation.signs 8 0x806460828671873140318721218082a56194718387a1a271)) = box17503_1_gram395_run8 := by decide +kernel

private def box17503_1_gram395_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram395_run8.bind (run row17503Orientation.signs 4 0x8064608286718731))).map Grid.toRows)
private def box17503_1_gram395_run16 : Option (Grid 11) := box17503_1_gram395_run16Rows.map Grid.ofRows
private theorem box17503_1_gram395_run16_eq : (box17503_1_gram395_run8.bind (run row17503Orientation.signs 4 0x8064608286718731)) = box17503_1_gram395_run16 := by decide +kernel

private theorem box17503_1_gram395_run : box17503_1_gram394_left.bind (run row17503Orientation.signs 20 0x806460828671873140318721218082a56194718387a1a27164a7729671a497a184a174a192a1a941) = box17503_1_gram395_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x806460828671873140318721218082a56194718387a1a27164a7729671a497a184a174a192a1a941 box17503_1_gram395_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x806460828671873140318721218082a56194718387a1a271 box17503_1_gram395_run8_eq (box17503_1_gram395_run16_eq))

def box17503_1_gram395 : Tree 11 := .close 20 0x806460828671873140318721218082a56194718387a1a27164a7729671a497a184a174a192a1a941
private theorem box17503_1_gram395_checked : box17503_1_gram395.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram394_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram395_run (by decide +kernel)

private def box17503_1_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram394_right.bind (run row17503Orientation.signs 8 0x715275a1213032a95198729671a495a392a3718397a187a174a19381a371a94153a891a891a471a4718387a174a1a371))).map Grid.toRows)
private def box17503_1_gram396_run0 : Option (Grid 11) := box17503_1_gram396_run0Rows.map Grid.ofRows
private theorem box17503_1_gram396_run0_eq : (box17503_1_gram394_right.bind (run row17503Orientation.signs 8 0x715275a1213032a95198729671a495a392a3718397a187a174a19381a371a94153a891a891a471a4718387a174a1a371)) = box17503_1_gram396_run0 := by decide +kernel

private def box17503_1_gram396_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram396_run0.bind (run row17503Orientation.signs 8 0x715275a1213032a95198729671a495a392a3718397a187a174a19381a371a941))).map Grid.toRows)
private def box17503_1_gram396_run8 : Option (Grid 11) := box17503_1_gram396_run8Rows.map Grid.ofRows
private theorem box17503_1_gram396_run8_eq : (box17503_1_gram396_run0.bind (run row17503Orientation.signs 8 0x715275a1213032a95198729671a495a392a3718397a187a174a19381a371a941)) = box17503_1_gram396_run8 := by decide +kernel

private def box17503_1_gram396_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram396_run8.bind (run row17503Orientation.signs 8 0x715275a1213032a95198729671a495a3))).map Grid.toRows)
private def box17503_1_gram396_run16 : Option (Grid 11) := box17503_1_gram396_run16Rows.map Grid.ofRows
private theorem box17503_1_gram396_run16_eq : (box17503_1_gram396_run8.bind (run row17503Orientation.signs 8 0x715275a1213032a95198729671a495a3)) = box17503_1_gram396_run16 := by decide +kernel

private theorem box17503_1_gram396_run : box17503_1_gram394_right.bind (run row17503Orientation.signs 24 0x715275a1213032a95198729671a495a392a3718397a187a174a19381a371a94153a891a891a471a4718387a174a1a371) = box17503_1_gram396_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x715275a1213032a95198729671a495a392a3718397a187a174a19381a371a94153a891a891a471a4718387a174a1a371 box17503_1_gram396_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x715275a1213032a95198729671a495a392a3718397a187a174a19381a371a941 box17503_1_gram396_run8_eq (box17503_1_gram396_run16_eq))

def box17503_1_gram396 : Tree 11 := .close 24 0x715275a1213032a95198729671a495a392a3718397a187a174a19381a371a94153a891a891a471a4718387a174a1a371
private theorem box17503_1_gram396_checked : box17503_1_gram396.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram394_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram396_run (by decide +kernel)

def box17503_1_gram394 : Tree 11 := .split 6 0x91a87483718387a184a14381 1 10 (130282393000512) box17503_1_gram395 box17503_1_gram396
private theorem box17503_1_gram394_checked : box17503_1_gram394.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram392_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram394_run box17503_1_gram394_left_eq box17503_1_gram394_right_eq box17503_1_gram395_checked box17503_1_gram396_checked

def box17503_1_gram392 : Tree 11 := .split 1 0x91a8 1 8 (119903842321146) box17503_1_gram393 box17503_1_gram394
private theorem box17503_1_gram392_checked : box17503_1_gram392.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram388_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram392_run box17503_1_gram392_left_eq box17503_1_gram392_right_eq box17503_1_gram393_checked box17503_1_gram394_checked

def box17503_1_gram388 : Tree 11 := .split 2 0x91a484a1 8 10 (-169159435637610) box17503_1_gram389 box17503_1_gram392
private theorem box17503_1_gram388_checked : box17503_1_gram388.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram370_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram388_run box17503_1_gram388_left_eq box17503_1_gram388_right_eq box17503_1_gram389_checked box17503_1_gram392_checked

def box17503_1_gram370 : Tree 11 := .split 1 0x8031 1 10 (117323378788146) box17503_1_gram371 box17503_1_gram388
private theorem box17503_1_gram370_checked : box17503_1_gram370.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram369_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram370_run box17503_1_gram370_left_eq box17503_1_gram370_right_eq box17503_1_gram371_checked box17503_1_gram388_checked

private def box17503_1_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram369_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_1_gram397_run0 : Option (Grid 11) := box17503_1_gram397_run0Rows.map Grid.ofRows
private theorem box17503_1_gram397_run0_eq : (box17503_1_gram369_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_1_gram397_run0 := by decide +kernel

private theorem box17503_1_gram397_run : box17503_1_gram369_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_1_gram397_run0 :=
  box17503_1_gram397_run0_eq

private def box17503_1_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram397_run0 0 0 1 10 (117323378788146) false).map Grid.toRows)
private def box17503_1_gram397_left : Option (Grid 11) := box17503_1_gram397_leftRows.map Grid.ofRows
private theorem box17503_1_gram397_left_eq : splitChild? row17503Orientation.signs box17503_1_gram397_run0 0 0 1 10 (117323378788146) false = box17503_1_gram397_left := by decide +kernel

private def box17503_1_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram397_run0 0 0 1 10 (117323378788146) true).map Grid.toRows)
private def box17503_1_gram397_right : Option (Grid 11) := box17503_1_gram397_rightRows.map Grid.ofRows
private theorem box17503_1_gram397_right_eq : splitChild? row17503Orientation.signs box17503_1_gram397_run0 0 0 1 10 (117323378788146) true = box17503_1_gram397_right := by decide +kernel

private theorem box17503_1_gram398_run : box17503_1_gram397_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram397_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram397_left

private def box17503_1_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram397_left 0 0 8 10 (-169159435637610) false).map Grid.toRows)
private def box17503_1_gram398_left : Option (Grid 11) := box17503_1_gram398_leftRows.map Grid.ofRows
private theorem box17503_1_gram398_left_eq : splitChild? row17503Orientation.signs box17503_1_gram397_left 0 0 8 10 (-169159435637610) false = box17503_1_gram398_left := by decide +kernel

private def box17503_1_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram397_left 0 0 8 10 (-169159435637610) true).map Grid.toRows)
private def box17503_1_gram398_right : Option (Grid 11) := box17503_1_gram398_rightRows.map Grid.ofRows
private theorem box17503_1_gram398_right_eq : splitChild? row17503Orientation.signs box17503_1_gram397_left 0 0 8 10 (-169159435637610) true = box17503_1_gram398_right := by decide +kernel

private def box17503_1_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram398_left.bind (run row17503Orientation.signs 8 0x806440535062605265718690648061a975a853a8a38760845043605254a1a6718671657187319031403175a853a851a8a3985198619495a37183504340a143919381a0818031403184a964a981a961a953a8a38571a4748354a143919381a9419341a31053a891a851a887a184a1a081))).map Grid.toRows)
private def box17503_1_gram399_run0 : Option (Grid 11) := box17503_1_gram399_run0Rows.map Grid.ofRows
private theorem box17503_1_gram399_run0_eq : (box17503_1_gram398_left.bind (run row17503Orientation.signs 8 0x806440535062605265718690648061a975a853a8a38760845043605254a1a6718671657187319031403175a853a851a8a3985198619495a37183504340a143919381a0818031403184a964a981a961a953a8a38571a4748354a143919381a9419341a31053a891a851a887a184a1a081)) = box17503_1_gram399_run0 := by decide +kernel

private def box17503_1_gram399_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram399_run0.bind (run row17503Orientation.signs 8 0x806440535062605265718690648061a975a853a8a38760845043605254a1a6718671657187319031403175a853a851a8a3985198619495a37183504340a143919381a0818031403184a964a981a961a953a8a38571a4748354a143919381a941))).map Grid.toRows)
private def box17503_1_gram399_run8 : Option (Grid 11) := box17503_1_gram399_run8Rows.map Grid.ofRows
private theorem box17503_1_gram399_run8_eq : (box17503_1_gram399_run0.bind (run row17503Orientation.signs 8 0x806440535062605265718690648061a975a853a8a38760845043605254a1a6718671657187319031403175a853a851a8a3985198619495a37183504340a143919381a0818031403184a964a981a961a953a8a38571a4748354a143919381a941)) = box17503_1_gram399_run8 := by decide +kernel

private def box17503_1_gram399_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram399_run8.bind (run row17503Orientation.signs 8 0x806440535062605265718690648061a975a853a8a38760845043605254a1a6718671657187319031403175a853a851a8a3985198619495a37183504340a143919381a0818031403184a964a981a961a9))).map Grid.toRows)
private def box17503_1_gram399_run16 : Option (Grid 11) := box17503_1_gram399_run16Rows.map Grid.ofRows
private theorem box17503_1_gram399_run16_eq : (box17503_1_gram399_run8.bind (run row17503Orientation.signs 8 0x806440535062605265718690648061a975a853a8a38760845043605254a1a6718671657187319031403175a853a851a8a3985198619495a37183504340a143919381a0818031403184a964a981a961a9)) = box17503_1_gram399_run16 := by decide +kernel

private def box17503_1_gram399_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram399_run16.bind (run row17503Orientation.signs 8 0x806440535062605265718690648061a975a853a8a38760845043605254a1a6718671657187319031403175a853a851a8a3985198619495a37183504340a14391))).map Grid.toRows)
private def box17503_1_gram399_run24 : Option (Grid 11) := box17503_1_gram399_run24Rows.map Grid.ofRows
private theorem box17503_1_gram399_run24_eq : (box17503_1_gram399_run16.bind (run row17503Orientation.signs 8 0x806440535062605265718690648061a975a853a8a38760845043605254a1a6718671657187319031403175a853a851a8a3985198619495a37183504340a14391)) = box17503_1_gram399_run24 := by decide +kernel

private def box17503_1_gram399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram399_run24.bind (run row17503Orientation.signs 8 0x806440535062605265718690648061a975a853a8a38760845043605254a1a6718671657187319031403175a853a851a8))).map Grid.toRows)
private def box17503_1_gram399_run32 : Option (Grid 11) := box17503_1_gram399_run32Rows.map Grid.ofRows
private theorem box17503_1_gram399_run32_eq : (box17503_1_gram399_run24.bind (run row17503Orientation.signs 8 0x806440535062605265718690648061a975a853a8a38760845043605254a1a6718671657187319031403175a853a851a8)) = box17503_1_gram399_run32 := by decide +kernel

private def box17503_1_gram399_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram399_run32.bind (run row17503Orientation.signs 8 0x806440535062605265718690648061a975a853a8a38760845043605254a1a671))).map Grid.toRows)
private def box17503_1_gram399_run40 : Option (Grid 11) := box17503_1_gram399_run40Rows.map Grid.ofRows
private theorem box17503_1_gram399_run40_eq : (box17503_1_gram399_run32.bind (run row17503Orientation.signs 8 0x806440535062605265718690648061a975a853a8a38760845043605254a1a671)) = box17503_1_gram399_run40 := by decide +kernel

private def box17503_1_gram399_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram399_run40.bind (run row17503Orientation.signs 8 0x806440535062605265718690648061a9))).map Grid.toRows)
private def box17503_1_gram399_run48 : Option (Grid 11) := box17503_1_gram399_run48Rows.map Grid.ofRows
private theorem box17503_1_gram399_run48_eq : (box17503_1_gram399_run40.bind (run row17503Orientation.signs 8 0x806440535062605265718690648061a9)) = box17503_1_gram399_run48 := by decide +kernel

private theorem box17503_1_gram399_run : box17503_1_gram398_left.bind (run row17503Orientation.signs 56 0x806440535062605265718690648061a975a853a8a38760845043605254a1a6718671657187319031403175a853a851a8a3985198619495a37183504340a143919381a0818031403184a964a981a961a953a8a38571a4748354a143919381a9419341a31053a891a851a887a184a1a081) = box17503_1_gram399_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x806440535062605265718690648061a975a853a8a38760845043605254a1a6718671657187319031403175a853a851a8a3985198619495a37183504340a143919381a0818031403184a964a981a961a953a8a38571a4748354a143919381a9419341a31053a891a851a887a184a1a081 box17503_1_gram399_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x806440535062605265718690648061a975a853a8a38760845043605254a1a6718671657187319031403175a853a851a8a3985198619495a37183504340a143919381a0818031403184a964a981a961a953a8a38571a4748354a143919381a941 box17503_1_gram399_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x806440535062605265718690648061a975a853a8a38760845043605254a1a6718671657187319031403175a853a851a8a3985198619495a37183504340a143919381a0818031403184a964a981a961a9 box17503_1_gram399_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x806440535062605265718690648061a975a853a8a38760845043605254a1a6718671657187319031403175a853a851a8a3985198619495a37183504340a14391 box17503_1_gram399_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x806440535062605265718690648061a975a853a8a38760845043605254a1a6718671657187319031403175a853a851a8 box17503_1_gram399_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x806440535062605265718690648061a975a853a8a38760845043605254a1a671 box17503_1_gram399_run40_eq (box17503_1_gram399_run48_eq))))))

def box17503_1_gram399 : Tree 11 := .close 56 0x806440535062605265718690648061a975a853a8a38760845043605254a1a6718671657187319031403175a853a851a8a3985198619495a37183504340a143919381a0818031403184a964a981a961a953a8a38571a4748354a143919381a9419341a31053a891a851a887a184a1a081
private theorem box17503_1_gram399_checked : box17503_1_gram399.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram398_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram399_run (by decide +kernel)

private def box17503_1_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram398_right.bind (run row17503Orientation.signs 2 0x91a8a285))).map Grid.toRows)
private def box17503_1_gram400_run0 : Option (Grid 11) := box17503_1_gram400_run0Rows.map Grid.ofRows
private theorem box17503_1_gram400_run0_eq : (box17503_1_gram398_right.bind (run row17503Orientation.signs 2 0x91a8a285)) = box17503_1_gram400_run0 := by decide +kernel

private theorem box17503_1_gram400_run : box17503_1_gram398_right.bind (run row17503Orientation.signs 2 0x91a8a285) = box17503_1_gram400_run0 :=
  box17503_1_gram400_run0_eq

private def box17503_1_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram400_run0 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram400_left : Option (Grid 11) := box17503_1_gram400_leftRows.map Grid.ofRows
private theorem box17503_1_gram400_left_eq : splitChild? row17503Orientation.signs box17503_1_gram400_run0 0 0 1 8 (170019590148610) false = box17503_1_gram400_left := by decide +kernel

private def box17503_1_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram400_run0 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram400_right : Option (Grid 11) := box17503_1_gram400_rightRows.map Grid.ofRows
private theorem box17503_1_gram400_right_eq : splitChild? row17503Orientation.signs box17503_1_gram400_run0 0 0 1 8 (170019590148610) true = box17503_1_gram400_right := by decide +kernel

private def box17503_1_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram400_left.bind (run row17503Orientation.signs 3 0x438184a18031))).map Grid.toRows)
private def box17503_1_gram401_run0 : Option (Grid 11) := box17503_1_gram401_run0Rows.map Grid.ofRows
private theorem box17503_1_gram401_run0_eq : (box17503_1_gram400_left.bind (run row17503Orientation.signs 3 0x438184a18031)) = box17503_1_gram401_run0 := by decide +kernel

private theorem box17503_1_gram401_run : box17503_1_gram400_left.bind (run row17503Orientation.signs 3 0x438184a18031) = box17503_1_gram401_run0 :=
  box17503_1_gram401_run0_eq

private def box17503_1_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram401_run0 0 0 1 10 (104364364575780) false).map Grid.toRows)
private def box17503_1_gram401_left : Option (Grid 11) := box17503_1_gram401_leftRows.map Grid.ofRows
private theorem box17503_1_gram401_left_eq : splitChild? row17503Orientation.signs box17503_1_gram401_run0 0 0 1 10 (104364364575780) false = box17503_1_gram401_left := by decide +kernel

private def box17503_1_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram401_run0 0 0 1 10 (104364364575780) true).map Grid.toRows)
private def box17503_1_gram401_right : Option (Grid 11) := box17503_1_gram401_rightRows.map Grid.ofRows
private theorem box17503_1_gram401_right_eq : splitChild? row17503Orientation.signs box17503_1_gram401_run0 0 0 1 10 (104364364575780) true = box17503_1_gram401_right := by decide +kernel

private def box17503_1_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram401_left.bind (run row17503Orientation.signs 8 0x80646082867187318721218061a982a5a671a27172966194a67492a1a27164a7729697a174a1718387a1403171a474a1748387a184a192a1a941))).map Grid.toRows)
private def box17503_1_gram402_run0 : Option (Grid 11) := box17503_1_gram402_run0Rows.map Grid.ofRows
private theorem box17503_1_gram402_run0_eq : (box17503_1_gram401_left.bind (run row17503Orientation.signs 8 0x80646082867187318721218061a982a5a671a27172966194a67492a1a27164a7729697a174a1718387a1403171a474a1748387a184a192a1a941)) = box17503_1_gram402_run0 := by decide +kernel

private def box17503_1_gram402_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram402_run0.bind (run row17503Orientation.signs 8 0x80646082867187318721218061a982a5a671a27172966194a67492a1a27164a7729697a174a1718387a1))).map Grid.toRows)
private def box17503_1_gram402_run8 : Option (Grid 11) := box17503_1_gram402_run8Rows.map Grid.ofRows
private theorem box17503_1_gram402_run8_eq : (box17503_1_gram402_run0.bind (run row17503Orientation.signs 8 0x80646082867187318721218061a982a5a671a27172966194a67492a1a27164a7729697a174a1718387a1)) = box17503_1_gram402_run8 := by decide +kernel

private def box17503_1_gram402_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram402_run8.bind (run row17503Orientation.signs 8 0x80646082867187318721218061a982a5a671a27172966194a674))).map Grid.toRows)
private def box17503_1_gram402_run16 : Option (Grid 11) := box17503_1_gram402_run16Rows.map Grid.ofRows
private theorem box17503_1_gram402_run16_eq : (box17503_1_gram402_run8.bind (run row17503Orientation.signs 8 0x80646082867187318721218061a982a5a671a27172966194a674)) = box17503_1_gram402_run16 := by decide +kernel

private def box17503_1_gram402_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram402_run16.bind (run row17503Orientation.signs 5 0x80646082867187318721))).map Grid.toRows)
private def box17503_1_gram402_run24 : Option (Grid 11) := box17503_1_gram402_run24Rows.map Grid.ofRows
private theorem box17503_1_gram402_run24_eq : (box17503_1_gram402_run16.bind (run row17503Orientation.signs 5 0x80646082867187318721)) = box17503_1_gram402_run24 := by decide +kernel

private theorem box17503_1_gram402_run : box17503_1_gram401_left.bind (run row17503Orientation.signs 29 0x80646082867187318721218061a982a5a671a27172966194a67492a1a27164a7729697a174a1718387a1403171a474a1748387a184a192a1a941) = box17503_1_gram402_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x80646082867187318721218061a982a5a671a27172966194a67492a1a27164a7729697a174a1718387a1403171a474a1748387a184a192a1a941 box17503_1_gram402_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x80646082867187318721218061a982a5a671a27172966194a67492a1a27164a7729697a174a1718387a1 box17503_1_gram402_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x80646082867187318721218061a982a5a671a27172966194a674 box17503_1_gram402_run16_eq (box17503_1_gram402_run24_eq)))

def box17503_1_gram402 : Tree 11 := .close 29 0x80646082867187318721218061a982a5a671a27172966194a67492a1a27164a7729697a174a1718387a1403171a474a1748387a184a192a1a941
private theorem box17503_1_gram402_checked : box17503_1_gram402.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram401_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram402_run (by decide +kernel)

private def box17503_1_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram401_right.bind (run row17503Orientation.signs 8 0x5182517275a1725121805198729682a5954397a175a154a192a1a27153a85198729695a3718397a187a192a193814381a371a94153a891a891a471a47483718387a184a1a381))).map Grid.toRows)
private def box17503_1_gram403_run0 : Option (Grid 11) := box17503_1_gram403_run0Rows.map Grid.ofRows
private theorem box17503_1_gram403_run0_eq : (box17503_1_gram401_right.bind (run row17503Orientation.signs 8 0x5182517275a1725121805198729682a5954397a175a154a192a1a27153a85198729695a3718397a187a192a193814381a371a94153a891a891a471a47483718387a184a1a381)) = box17503_1_gram403_run0 := by decide +kernel

private def box17503_1_gram403_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram403_run0.bind (run row17503Orientation.signs 8 0x5182517275a1725121805198729682a5954397a175a154a192a1a27153a85198729695a3718397a187a192a193814381a371a94153a8))).map Grid.toRows)
private def box17503_1_gram403_run8 : Option (Grid 11) := box17503_1_gram403_run8Rows.map Grid.ofRows
private theorem box17503_1_gram403_run8_eq : (box17503_1_gram403_run0.bind (run row17503Orientation.signs 8 0x5182517275a1725121805198729682a5954397a175a154a192a1a27153a85198729695a3718397a187a192a193814381a371a94153a8)) = box17503_1_gram403_run8 := by decide +kernel

private def box17503_1_gram403_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram403_run8.bind (run row17503Orientation.signs 8 0x5182517275a1725121805198729682a5954397a175a154a192a1a27153a85198729695a37183))).map Grid.toRows)
private def box17503_1_gram403_run16 : Option (Grid 11) := box17503_1_gram403_run16Rows.map Grid.ofRows
private theorem box17503_1_gram403_run16_eq : (box17503_1_gram403_run8.bind (run row17503Orientation.signs 8 0x5182517275a1725121805198729682a5954397a175a154a192a1a27153a85198729695a37183)) = box17503_1_gram403_run16 := by decide +kernel

private def box17503_1_gram403_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram403_run16.bind (run row17503Orientation.signs 8 0x5182517275a1725121805198729682a5954397a175a1))).map Grid.toRows)
private def box17503_1_gram403_run24 : Option (Grid 11) := box17503_1_gram403_run24Rows.map Grid.ofRows
private theorem box17503_1_gram403_run24_eq : (box17503_1_gram403_run16.bind (run row17503Orientation.signs 8 0x5182517275a1725121805198729682a5954397a175a1)) = box17503_1_gram403_run24 := by decide +kernel

private def box17503_1_gram403_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram403_run24.bind (run row17503Orientation.signs 3 0x5182517275a1))).map Grid.toRows)
private def box17503_1_gram403_run32 : Option (Grid 11) := box17503_1_gram403_run32Rows.map Grid.ofRows
private theorem box17503_1_gram403_run32_eq : (box17503_1_gram403_run24.bind (run row17503Orientation.signs 3 0x5182517275a1)) = box17503_1_gram403_run32 := by decide +kernel

private theorem box17503_1_gram403_run : box17503_1_gram401_right.bind (run row17503Orientation.signs 35 0x5182517275a1725121805198729682a5954397a175a154a192a1a27153a85198729695a3718397a187a192a193814381a371a94153a891a891a471a47483718387a184a1a381) = box17503_1_gram403_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x5182517275a1725121805198729682a5954397a175a154a192a1a27153a85198729695a3718397a187a192a193814381a371a94153a891a891a471a47483718387a184a1a381 box17503_1_gram403_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x5182517275a1725121805198729682a5954397a175a154a192a1a27153a85198729695a3718397a187a192a193814381a371a94153a8 box17503_1_gram403_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x5182517275a1725121805198729682a5954397a175a154a192a1a27153a85198729695a37183 box17503_1_gram403_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x5182517275a1725121805198729682a5954397a175a1 box17503_1_gram403_run24_eq (box17503_1_gram403_run32_eq))))

def box17503_1_gram403 : Tree 11 := .close 35 0x5182517275a1725121805198729682a5954397a175a154a192a1a27153a85198729695a3718397a187a192a193814381a371a94153a891a891a471a47483718387a184a1a381
private theorem box17503_1_gram403_checked : box17503_1_gram403.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram401_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram403_run (by decide +kernel)

def box17503_1_gram401 : Tree 11 := .split 3 0x438184a18031 1 10 (104364364575780) box17503_1_gram402 box17503_1_gram403
private theorem box17503_1_gram401_checked : box17503_1_gram401.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram400_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram401_run box17503_1_gram401_left_eq box17503_1_gram401_right_eq box17503_1_gram402_checked box17503_1_gram403_checked

private def box17503_1_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram400_right.bind (run row17503Orientation.signs 8 0x321021a99276a285728332817251873182312180321075a8519882a571a495a397a174a19381a94121a0a310a21053a891a8748387a184a14381a08184318031))).map Grid.toRows)
private def box17503_1_gram404_run0 : Option (Grid 11) := box17503_1_gram404_run0Rows.map Grid.ofRows
private theorem box17503_1_gram404_run0_eq : (box17503_1_gram400_right.bind (run row17503Orientation.signs 8 0x321021a99276a285728332817251873182312180321075a8519882a571a495a397a174a19381a94121a0a310a21053a891a8748387a184a14381a08184318031)) = box17503_1_gram404_run0 := by decide +kernel

private def box17503_1_gram404_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram404_run0.bind (run row17503Orientation.signs 8 0x321021a99276a285728332817251873182312180321075a8519882a571a495a397a174a19381a94121a0a310a21053a8))).map Grid.toRows)
private def box17503_1_gram404_run8 : Option (Grid 11) := box17503_1_gram404_run8Rows.map Grid.ofRows
private theorem box17503_1_gram404_run8_eq : (box17503_1_gram404_run0.bind (run row17503Orientation.signs 8 0x321021a99276a285728332817251873182312180321075a8519882a571a495a397a174a19381a94121a0a310a21053a8)) = box17503_1_gram404_run8 := by decide +kernel

private def box17503_1_gram404_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram404_run8.bind (run row17503Orientation.signs 8 0x321021a99276a285728332817251873182312180321075a8519882a571a495a3))).map Grid.toRows)
private def box17503_1_gram404_run16 : Option (Grid 11) := box17503_1_gram404_run16Rows.map Grid.ofRows
private theorem box17503_1_gram404_run16_eq : (box17503_1_gram404_run8.bind (run row17503Orientation.signs 8 0x321021a99276a285728332817251873182312180321075a8519882a571a495a3)) = box17503_1_gram404_run16 := by decide +kernel

private def box17503_1_gram404_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram404_run16.bind (run row17503Orientation.signs 8 0x321021a99276a2857283328172518731))).map Grid.toRows)
private def box17503_1_gram404_run24 : Option (Grid 11) := box17503_1_gram404_run24Rows.map Grid.ofRows
private theorem box17503_1_gram404_run24_eq : (box17503_1_gram404_run16.bind (run row17503Orientation.signs 8 0x321021a99276a2857283328172518731)) = box17503_1_gram404_run24 := by decide +kernel

private theorem box17503_1_gram404_run : box17503_1_gram400_right.bind (run row17503Orientation.signs 32 0x321021a99276a285728332817251873182312180321075a8519882a571a495a397a174a19381a94121a0a310a21053a891a8748387a184a14381a08184318031) = box17503_1_gram404_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x321021a99276a285728332817251873182312180321075a8519882a571a495a397a174a19381a94121a0a310a21053a891a8748387a184a14381a08184318031 box17503_1_gram404_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x321021a99276a285728332817251873182312180321075a8519882a571a495a397a174a19381a94121a0a310a21053a8 box17503_1_gram404_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x321021a99276a285728332817251873182312180321075a8519882a571a495a3 box17503_1_gram404_run16_eq (box17503_1_gram404_run24_eq)))

def box17503_1_gram404 : Tree 11 := .close 32 0x321021a99276a285728332817251873182312180321075a8519882a571a495a397a174a19381a94121a0a310a21053a891a8748387a184a14381a08184318031
private theorem box17503_1_gram404_checked : box17503_1_gram404.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram400_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram404_run (by decide +kernel)

def box17503_1_gram400 : Tree 11 := .split 2 0x91a8a285 1 8 (170019590148610) box17503_1_gram401 box17503_1_gram404
private theorem box17503_1_gram400_checked : box17503_1_gram400.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram398_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram400_run box17503_1_gram400_left_eq box17503_1_gram400_right_eq box17503_1_gram401_checked box17503_1_gram404_checked

def box17503_1_gram398 : Tree 11 := .split 0 0x0 8 10 (-169159435637610) box17503_1_gram399 box17503_1_gram400
private theorem box17503_1_gram398_checked : box17503_1_gram398.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram397_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram398_run box17503_1_gram398_left_eq box17503_1_gram398_right_eq box17503_1_gram399_checked box17503_1_gram400_checked

private def box17503_1_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram397_right.bind (run row17503Orientation.signs 8 0x605260a1a671657150616130652063105098619460846082906260526571869064809062605275a150a165715198a69771a4608495a375a174a1867190314031a31075a853a85198a385619495a37483718387a184a143919381a08164a981a961a953a8a38592a1a941a31053a891a891a4a081a371))).map Grid.toRows)
private def box17503_1_gram405_run0 : Option (Grid 11) := box17503_1_gram405_run0Rows.map Grid.ofRows
private theorem box17503_1_gram405_run0_eq : (box17503_1_gram397_right.bind (run row17503Orientation.signs 8 0x605260a1a671657150616130652063105098619460846082906260526571869064809062605275a150a165715198a69771a4608495a375a174a1867190314031a31075a853a85198a385619495a37483718387a184a143919381a08164a981a961a953a8a38592a1a941a31053a891a891a4a081a371)) = box17503_1_gram405_run0 := by decide +kernel

private def box17503_1_gram405_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram405_run0.bind (run row17503Orientation.signs 8 0x605260a1a671657150616130652063105098619460846082906260526571869064809062605275a150a165715198a69771a4608495a375a174a1867190314031a31075a853a85198a385619495a37483718387a184a143919381a08164a981a961a953a8a385))).map Grid.toRows)
private def box17503_1_gram405_run8 : Option (Grid 11) := box17503_1_gram405_run8Rows.map Grid.ofRows
private theorem box17503_1_gram405_run8_eq : (box17503_1_gram405_run0.bind (run row17503Orientation.signs 8 0x605260a1a671657150616130652063105098619460846082906260526571869064809062605275a150a165715198a69771a4608495a375a174a1867190314031a31075a853a85198a385619495a37483718387a184a143919381a08164a981a961a953a8a385)) = box17503_1_gram405_run8 := by decide +kernel

private def box17503_1_gram405_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram405_run8.bind (run row17503Orientation.signs 8 0x605260a1a671657150616130652063105098619460846082906260526571869064809062605275a150a165715198a69771a4608495a375a174a1867190314031a31075a853a85198a385619495a37483718387a184a1))).map Grid.toRows)
private def box17503_1_gram405_run16 : Option (Grid 11) := box17503_1_gram405_run16Rows.map Grid.ofRows
private theorem box17503_1_gram405_run16_eq : (box17503_1_gram405_run8.bind (run row17503Orientation.signs 8 0x605260a1a671657150616130652063105098619460846082906260526571869064809062605275a150a165715198a69771a4608495a375a174a1867190314031a31075a853a85198a385619495a37483718387a184a1)) = box17503_1_gram405_run16 := by decide +kernel

private def box17503_1_gram405_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram405_run16.bind (run row17503Orientation.signs 8 0x605260a1a671657150616130652063105098619460846082906260526571869064809062605275a150a165715198a69771a4608495a375a174a1867190314031a31075a853a8))).map Grid.toRows)
private def box17503_1_gram405_run24 : Option (Grid 11) := box17503_1_gram405_run24Rows.map Grid.ofRows
private theorem box17503_1_gram405_run24_eq : (box17503_1_gram405_run16.bind (run row17503Orientation.signs 8 0x605260a1a671657150616130652063105098619460846082906260526571869064809062605275a150a165715198a69771a4608495a375a174a1867190314031a31075a853a8)) = box17503_1_gram405_run24 := by decide +kernel

private def box17503_1_gram405_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram405_run24.bind (run row17503Orientation.signs 8 0x605260a1a671657150616130652063105098619460846082906260526571869064809062605275a150a165715198a69771a4608495a3))).map Grid.toRows)
private def box17503_1_gram405_run32 : Option (Grid 11) := box17503_1_gram405_run32Rows.map Grid.ofRows
private theorem box17503_1_gram405_run32_eq : (box17503_1_gram405_run24.bind (run row17503Orientation.signs 8 0x605260a1a671657150616130652063105098619460846082906260526571869064809062605275a150a165715198a69771a4608495a3)) = box17503_1_gram405_run32 := by decide +kernel

private def box17503_1_gram405_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram405_run32.bind (run row17503Orientation.signs 8 0x605260a1a6716571506161306520631050986194608460829062605265718690648090626052))).map Grid.toRows)
private def box17503_1_gram405_run40 : Option (Grid 11) := box17503_1_gram405_run40Rows.map Grid.ofRows
private theorem box17503_1_gram405_run40_eq : (box17503_1_gram405_run32.bind (run row17503Orientation.signs 8 0x605260a1a6716571506161306520631050986194608460829062605265718690648090626052)) = box17503_1_gram405_run40 := by decide +kernel

private def box17503_1_gram405_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram405_run40.bind (run row17503Orientation.signs 8 0x605260a1a67165715061613065206310509861946084))).map Grid.toRows)
private def box17503_1_gram405_run48 : Option (Grid 11) := box17503_1_gram405_run48Rows.map Grid.ofRows
private theorem box17503_1_gram405_run48_eq : (box17503_1_gram405_run40.bind (run row17503Orientation.signs 8 0x605260a1a67165715061613065206310509861946084)) = box17503_1_gram405_run48 := by decide +kernel

private def box17503_1_gram405_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram405_run48.bind (run row17503Orientation.signs 3 0x605260a1a671))).map Grid.toRows)
private def box17503_1_gram405_run56 : Option (Grid 11) := box17503_1_gram405_run56Rows.map Grid.ofRows
private theorem box17503_1_gram405_run56_eq : (box17503_1_gram405_run48.bind (run row17503Orientation.signs 3 0x605260a1a671)) = box17503_1_gram405_run56 := by decide +kernel

private theorem box17503_1_gram405_run : box17503_1_gram397_right.bind (run row17503Orientation.signs 59 0x605260a1a671657150616130652063105098619460846082906260526571869064809062605275a150a165715198a69771a4608495a375a174a1867190314031a31075a853a85198a385619495a37483718387a184a143919381a08164a981a961a953a8a38592a1a941a31053a891a891a4a081a371) = box17503_1_gram405_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x605260a1a671657150616130652063105098619460846082906260526571869064809062605275a150a165715198a69771a4608495a375a174a1867190314031a31075a853a85198a385619495a37483718387a184a143919381a08164a981a961a953a8a38592a1a941a31053a891a891a4a081a371 box17503_1_gram405_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x605260a1a671657150616130652063105098619460846082906260526571869064809062605275a150a165715198a69771a4608495a375a174a1867190314031a31075a853a85198a385619495a37483718387a184a143919381a08164a981a961a953a8a385 box17503_1_gram405_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x605260a1a671657150616130652063105098619460846082906260526571869064809062605275a150a165715198a69771a4608495a375a174a1867190314031a31075a853a85198a385619495a37483718387a184a1 box17503_1_gram405_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x605260a1a671657150616130652063105098619460846082906260526571869064809062605275a150a165715198a69771a4608495a375a174a1867190314031a31075a853a8 box17503_1_gram405_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x605260a1a671657150616130652063105098619460846082906260526571869064809062605275a150a165715198a69771a4608495a3 box17503_1_gram405_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x605260a1a6716571506161306520631050986194608460829062605265718690648090626052 box17503_1_gram405_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x605260a1a67165715061613065206310509861946084 box17503_1_gram405_run48_eq (box17503_1_gram405_run56_eq)))))))

def box17503_1_gram405 : Tree 11 := .close 59 0x605260a1a671657150616130652063105098619460846082906260526571869064809062605275a150a165715198a69771a4608495a375a174a1867190314031a31075a853a85198a385619495a37483718387a184a143919381a08164a981a961a953a8a38592a1a941a31053a891a891a4a081a371
private theorem box17503_1_gram405_checked : box17503_1_gram405.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram397_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram405_run (by decide +kernel)

def box17503_1_gram397 : Tree 11 := .split 1 0x8431 1 10 (117323378788146) box17503_1_gram398 box17503_1_gram405
private theorem box17503_1_gram397_checked : box17503_1_gram397.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram369_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram397_run box17503_1_gram397_left_eq box17503_1_gram397_right_eq box17503_1_gram398_checked box17503_1_gram405_checked

def box17503_1_gram369 : Tree 11 := .split 6 0x82a5a28582a5a28582a5a385 1 8 (144961716234878) box17503_1_gram370 box17503_1_gram397
theorem box17503_1_gram369_checked : box17503_1_gram369.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram368_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram369_run box17503_1_gram369_left_eq box17503_1_gram369_right_eq box17503_1_gram370_checked box17503_1_gram397_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
