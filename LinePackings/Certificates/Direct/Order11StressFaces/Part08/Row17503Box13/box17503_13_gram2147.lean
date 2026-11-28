module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram2147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2146_left.bind (run row17503Orientation.signs 1 0xa083))).map Grid.toRows)
private def box17503_13_gram2147_run0 : Option (Grid 11) := box17503_13_gram2147_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2147_run0_eq : (box17503_13_gram2146_left.bind (run row17503Orientation.signs 1 0xa083)) = box17503_13_gram2147_run0 := by decide +kernel

private theorem box17503_13_gram2147_run : box17503_13_gram2146_left.bind (run row17503Orientation.signs 1 0xa083) = box17503_13_gram2147_run0 :=
  box17503_13_gram2147_run0_eq

private def box17503_13_gram2147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2147_run0 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram2147_left : Option (Grid 11) := box17503_13_gram2147_leftRows.map Grid.ofRows
private theorem box17503_13_gram2147_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2147_run0 0 0 1 8 (128102879811978) false = box17503_13_gram2147_left := by decide +kernel

private def box17503_13_gram2147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2147_run0 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram2147_right : Option (Grid 11) := box17503_13_gram2147_rightRows.map Grid.ofRows
private theorem box17503_13_gram2147_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2147_run0 0 0 1 8 (128102879811978) true = box17503_13_gram2147_right := by decide +kernel

private def box17503_13_gram2148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2147_left.bind (run row17503Orientation.signs 8 0x90844081904184a0918484a140a1a0818031))).map Grid.toRows)
private def box17503_13_gram2148_run0 : Option (Grid 11) := box17503_13_gram2148_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2148_run0_eq : (box17503_13_gram2147_left.bind (run row17503Orientation.signs 8 0x90844081904184a0918484a140a1a0818031)) = box17503_13_gram2148_run0 := by decide +kernel

private def box17503_13_gram2148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2148_run0.bind (run row17503Orientation.signs 1 0x9084))).map Grid.toRows)
private def box17503_13_gram2148_run8 : Option (Grid 11) := box17503_13_gram2148_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2148_run8_eq : (box17503_13_gram2148_run0.bind (run row17503Orientation.signs 1 0x9084)) = box17503_13_gram2148_run8 := by decide +kernel

private theorem box17503_13_gram2148_run : box17503_13_gram2147_left.bind (run row17503Orientation.signs 9 0x90844081904184a0918484a140a1a0818031) = box17503_13_gram2148_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x90844081904184a0918484a140a1a0818031 box17503_13_gram2148_run0_eq (box17503_13_gram2148_run8_eq)

private def box17503_13_gram2148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2148_run8 0 0 1 10 (163102426405524) false).map Grid.toRows)
private def box17503_13_gram2148_left : Option (Grid 11) := box17503_13_gram2148_leftRows.map Grid.ofRows
private theorem box17503_13_gram2148_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2148_run8 0 0 1 10 (163102426405524) false = box17503_13_gram2148_left := by decide +kernel

private def box17503_13_gram2148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2148_run8 0 0 1 10 (163102426405524) true).map Grid.toRows)
private def box17503_13_gram2148_right : Option (Grid 11) := box17503_13_gram2148_rightRows.map Grid.ofRows
private theorem box17503_13_gram2148_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2148_run8 0 0 1 10 (163102426405524) true = box17503_13_gram2148_right := by decide +kernel

private def box17503_13_gram2149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2148_left.bind (run row17503Orientation.signs 8 0xa09292a1a2919081a9419180a28591a4905282a021a0a920a28595829052923182a032a021a09580a285a9819381908182a0a285918484a082a0a250a31050a840a1a081))).map Grid.toRows)
private def box17503_13_gram2149_run0 : Option (Grid 11) := box17503_13_gram2149_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2149_run0_eq : (box17503_13_gram2148_left.bind (run row17503Orientation.signs 8 0xa09292a1a2919081a9419180a28591a4905282a021a0a920a28595829052923182a032a021a09580a285a9819381908182a0a285918484a082a0a250a31050a840a1a081)) = box17503_13_gram2149_run0 := by decide +kernel

private def box17503_13_gram2149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2149_run0.bind (run row17503Orientation.signs 8 0xa09292a1a2919081a9419180a28591a4905282a021a0a920a28595829052923182a032a021a09580a285a9819381908182a0a285))).map Grid.toRows)
private def box17503_13_gram2149_run8 : Option (Grid 11) := box17503_13_gram2149_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2149_run8_eq : (box17503_13_gram2149_run0.bind (run row17503Orientation.signs 8 0xa09292a1a2919081a9419180a28591a4905282a021a0a920a28595829052923182a032a021a09580a285a9819381908182a0a285)) = box17503_13_gram2149_run8 := by decide +kernel

private def box17503_13_gram2149_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2149_run8.bind (run row17503Orientation.signs 8 0xa09292a1a2919081a9419180a28591a4905282a021a0a920a28595829052923182a032a0))).map Grid.toRows)
private def box17503_13_gram2149_run16 : Option (Grid 11) := box17503_13_gram2149_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2149_run16_eq : (box17503_13_gram2149_run8.bind (run row17503Orientation.signs 8 0xa09292a1a2919081a9419180a28591a4905282a021a0a920a28595829052923182a032a0)) = box17503_13_gram2149_run16 := by decide +kernel

private def box17503_13_gram2149_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2149_run16.bind (run row17503Orientation.signs 8 0xa09292a1a2919081a9419180a28591a4905282a0))).map Grid.toRows)
private def box17503_13_gram2149_run24 : Option (Grid 11) := box17503_13_gram2149_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2149_run24_eq : (box17503_13_gram2149_run16.bind (run row17503Orientation.signs 8 0xa09292a1a2919081a9419180a28591a4905282a0)) = box17503_13_gram2149_run24 := by decide +kernel

private def box17503_13_gram2149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2149_run24.bind (run row17503Orientation.signs 2 0xa09292a1))).map Grid.toRows)
private def box17503_13_gram2149_run32 : Option (Grid 11) := box17503_13_gram2149_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2149_run32_eq : (box17503_13_gram2149_run24.bind (run row17503Orientation.signs 2 0xa09292a1)) = box17503_13_gram2149_run32 := by decide +kernel

private theorem box17503_13_gram2149_run : box17503_13_gram2148_left.bind (run row17503Orientation.signs 34 0xa09292a1a2919081a9419180a28591a4905282a021a0a920a28595829052923182a032a021a09580a285a9819381908182a0a285918484a082a0a250a31050a840a1a081) = box17503_13_gram2149_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa09292a1a2919081a9419180a28591a4905282a021a0a920a28595829052923182a032a021a09580a285a9819381908182a0a285918484a082a0a250a31050a840a1a081 box17503_13_gram2149_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa09292a1a2919081a9419180a28591a4905282a021a0a920a28595829052923182a032a021a09580a285a9819381908182a0a285 box17503_13_gram2149_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa09292a1a2919081a9419180a28591a4905282a021a0a920a28595829052923182a032a0 box17503_13_gram2149_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa09292a1a2919081a9419180a28591a4905282a0 box17503_13_gram2149_run24_eq (box17503_13_gram2149_run32_eq))))

def box17503_13_gram2149 : Tree 11 := .close 34 0xa09292a1a2919081a9419180a28591a4905282a021a0a920a28595829052923182a032a021a09580a285a9819381908182a0a285918484a082a0a250a31050a840a1a081
private theorem box17503_13_gram2149_checked : box17503_13_gram2149.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2148_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2149_run (by decide +kernel)

private def box17503_13_gram2150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2148_right.bind (run row17503Orientation.signs 8 0xa092905295a192a19081a941918091a4905221a0a920a28592439582905282a042a0324032a84298a2859285958282a042a0a285928582a0a9809580a2859381908182a051a8a28551a49184438184a054a082a0a250431050a840a1a041))).map Grid.toRows)
private def box17503_13_gram2150_run0 : Option (Grid 11) := box17503_13_gram2150_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2150_run0_eq : (box17503_13_gram2148_right.bind (run row17503Orientation.signs 8 0xa092905295a192a19081a941918091a4905221a0a920a28592439582905282a042a0324032a84298a2859285958282a042a0a285928582a0a9809580a2859381908182a051a8a28551a49184438184a054a082a0a250431050a840a1a041)) = box17503_13_gram2150_run0 := by decide +kernel

private def box17503_13_gram2150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2150_run0.bind (run row17503Orientation.signs 8 0xa092905295a192a19081a941918091a4905221a0a920a28592439582905282a042a0324032a84298a2859285958282a042a0a285928582a0a9809580a2859381908182a051a8a28551a491844381))).map Grid.toRows)
private def box17503_13_gram2150_run8 : Option (Grid 11) := box17503_13_gram2150_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2150_run8_eq : (box17503_13_gram2150_run0.bind (run row17503Orientation.signs 8 0xa092905295a192a19081a941918091a4905221a0a920a28592439582905282a042a0324032a84298a2859285958282a042a0a285928582a0a9809580a2859381908182a051a8a28551a491844381)) = box17503_13_gram2150_run8 := by decide +kernel

private def box17503_13_gram2150_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2150_run8.bind (run row17503Orientation.signs 8 0xa092905295a192a19081a941918091a4905221a0a920a28592439582905282a042a0324032a84298a2859285958282a042a0a285928582a0a9809580a285))).map Grid.toRows)
private def box17503_13_gram2150_run16 : Option (Grid 11) := box17503_13_gram2150_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2150_run16_eq : (box17503_13_gram2150_run8.bind (run row17503Orientation.signs 8 0xa092905295a192a19081a941918091a4905221a0a920a28592439582905282a042a0324032a84298a2859285958282a042a0a285928582a0a9809580a285)) = box17503_13_gram2150_run16 := by decide +kernel

private def box17503_13_gram2150_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2150_run16.bind (run row17503Orientation.signs 8 0xa092905295a192a19081a941918091a4905221a0a920a28592439582905282a042a0324032a84298a28592859582))).map Grid.toRows)
private def box17503_13_gram2150_run24 : Option (Grid 11) := box17503_13_gram2150_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2150_run24_eq : (box17503_13_gram2150_run16.bind (run row17503Orientation.signs 8 0xa092905295a192a19081a941918091a4905221a0a920a28592439582905282a042a0324032a84298a28592859582)) = box17503_13_gram2150_run24 := by decide +kernel

private def box17503_13_gram2150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2150_run24.bind (run row17503Orientation.signs 8 0xa092905295a192a19081a941918091a4905221a0a920a285924395829052))).map Grid.toRows)
private def box17503_13_gram2150_run32 : Option (Grid 11) := box17503_13_gram2150_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2150_run32_eq : (box17503_13_gram2150_run24.bind (run row17503Orientation.signs 8 0xa092905295a192a19081a941918091a4905221a0a920a285924395829052)) = box17503_13_gram2150_run32 := by decide +kernel

private def box17503_13_gram2150_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2150_run32.bind (run row17503Orientation.signs 7 0xa092905295a192a19081a9419180))).map Grid.toRows)
private def box17503_13_gram2150_run40 : Option (Grid 11) := box17503_13_gram2150_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2150_run40_eq : (box17503_13_gram2150_run32.bind (run row17503Orientation.signs 7 0xa092905295a192a19081a9419180)) = box17503_13_gram2150_run40 := by decide +kernel

private theorem box17503_13_gram2150_run : box17503_13_gram2148_right.bind (run row17503Orientation.signs 47 0xa092905295a192a19081a941918091a4905221a0a920a28592439582905282a042a0324032a84298a2859285958282a042a0a285928582a0a9809580a2859381908182a051a8a28551a49184438184a054a082a0a250431050a840a1a041) = box17503_13_gram2150_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0xa092905295a192a19081a941918091a4905221a0a920a28592439582905282a042a0324032a84298a2859285958282a042a0a285928582a0a9809580a2859381908182a051a8a28551a49184438184a054a082a0a250431050a840a1a041 box17503_13_gram2150_run0_eq (run_from_eq row17503Orientation.signs 8 31 0xa092905295a192a19081a941918091a4905221a0a920a28592439582905282a042a0324032a84298a2859285958282a042a0a285928582a0a9809580a2859381908182a051a8a28551a491844381 box17503_13_gram2150_run8_eq (run_from_eq row17503Orientation.signs 8 23 0xa092905295a192a19081a941918091a4905221a0a920a28592439582905282a042a0324032a84298a2859285958282a042a0a285928582a0a9809580a285 box17503_13_gram2150_run16_eq (run_from_eq row17503Orientation.signs 8 15 0xa092905295a192a19081a941918091a4905221a0a920a28592439582905282a042a0324032a84298a28592859582 box17503_13_gram2150_run24_eq (run_from_eq row17503Orientation.signs 8 7 0xa092905295a192a19081a941918091a4905221a0a920a285924395829052 box17503_13_gram2150_run32_eq (box17503_13_gram2150_run40_eq)))))

def box17503_13_gram2150 : Tree 11 := .close 47 0xa092905295a192a19081a941918091a4905221a0a920a28592439582905282a042a0324032a84298a2859285958282a042a0a285928582a0a9809580a2859381908182a051a8a28551a49184438184a054a082a0a250431050a840a1a041
private theorem box17503_13_gram2150_checked : box17503_13_gram2150.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2148_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2150_run (by decide +kernel)

def box17503_13_gram2148 : Tree 11 := .split 9 0x90844081904184a0918484a140a1a0818031 1 10 (163102426405524) box17503_13_gram2149 box17503_13_gram2150
private theorem box17503_13_gram2148_checked : box17503_13_gram2148.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2147_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2148_run box17503_13_gram2148_left_eq box17503_13_gram2148_right_eq box17503_13_gram2149_checked box17503_13_gram2150_checked

private def box17503_13_gram2151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2147_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_13_gram2151_run0 : Option (Grid 11) := box17503_13_gram2151_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2151_run0_eq : (box17503_13_gram2147_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_13_gram2151_run0 := by decide +kernel

private theorem box17503_13_gram2151_run : box17503_13_gram2147_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_13_gram2151_run0 :=
  box17503_13_gram2151_run0_eq

private def box17503_13_gram2151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2151_run0 0 0 1 10 (163102426405524) false).map Grid.toRows)
private def box17503_13_gram2151_left : Option (Grid 11) := box17503_13_gram2151_leftRows.map Grid.ofRows
private theorem box17503_13_gram2151_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2151_run0 0 0 1 10 (163102426405524) false = box17503_13_gram2151_left := by decide +kernel

private def box17503_13_gram2151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2151_run0 0 0 1 10 (163102426405524) true).map Grid.toRows)
private def box17503_13_gram2151_right : Option (Grid 11) := box17503_13_gram2151_rightRows.map Grid.ofRows
private theorem box17503_13_gram2151_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2151_run0 0 0 1 10 (163102426405524) true = box17503_13_gram2151_right := by decide +kernel

private def box17503_13_gram2152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2151_left.bind (run row17503Orientation.signs 6 0x904151a4918484a140a1a081))).map Grid.toRows)
private def box17503_13_gram2152_run0 : Option (Grid 11) := box17503_13_gram2152_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2152_run0_eq : (box17503_13_gram2151_left.bind (run row17503Orientation.signs 6 0x904151a4918484a140a1a081)) = box17503_13_gram2152_run0 := by decide +kernel

private theorem box17503_13_gram2152_run : box17503_13_gram2151_left.bind (run row17503Orientation.signs 6 0x904151a4918484a140a1a081) = box17503_13_gram2152_run0 :=
  box17503_13_gram2152_run0_eq

private def box17503_13_gram2152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2152_run0 0 0 8 10 (-39324364909653) false).map Grid.toRows)
private def box17503_13_gram2152_left : Option (Grid 11) := box17503_13_gram2152_leftRows.map Grid.ofRows
private theorem box17503_13_gram2152_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2152_run0 0 0 8 10 (-39324364909653) false = box17503_13_gram2152_left := by decide +kernel

private def box17503_13_gram2152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2152_run0 0 0 8 10 (-39324364909653) true).map Grid.toRows)
private def box17503_13_gram2152_right : Option (Grid 11) := box17503_13_gram2152_rightRows.map Grid.ofRows
private theorem box17503_13_gram2152_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2152_run0 0 0 8 10 (-39324364909653) true = box17503_13_gram2152_right := by decide +kernel

private def box17503_13_gram2153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2152_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25151a8))).map Grid.toRows)
private def box17503_13_gram2153_run0 : Option (Grid 11) := box17503_13_gram2153_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2153_run0_eq : (box17503_13_gram2152_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25151a8)) = box17503_13_gram2153_run0 := by decide +kernel

private theorem box17503_13_gram2153_run : box17503_13_gram2152_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25151a8) = box17503_13_gram2153_run0 :=
  box17503_13_gram2153_run0_eq

private def box17503_13_gram2153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2153_run0 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram2153_left : Option (Grid 11) := box17503_13_gram2153_leftRows.map Grid.ofRows
private theorem box17503_13_gram2153_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2153_run0 0 0 1 8 (140125040652363) false = box17503_13_gram2153_left := by decide +kernel

private def box17503_13_gram2153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2153_run0 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram2153_right : Option (Grid 11) := box17503_13_gram2153_rightRows.map Grid.ofRows
private theorem box17503_13_gram2153_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2153_run0 0 0 1 8 (140125040652363) true = box17503_13_gram2153_right := by decide +kernel

private def box17503_13_gram2154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2153_left.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408184a082a053a851a850a89184a381a08140818031))).map Grid.toRows)
private def box17503_13_gram2154_run0 : Option (Grid 11) := box17503_13_gram2154_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2154_run0_eq : (box17503_13_gram2153_left.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408184a082a053a851a850a89184a381a08140818031)) = box17503_13_gram2154_run0 := by decide +kernel

private def box17503_13_gram2154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2154_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408184a082a0))).map Grid.toRows)
private def box17503_13_gram2154_run8 : Option (Grid 11) := box17503_13_gram2154_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2154_run8_eq : (box17503_13_gram2154_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408184a082a0)) = box17503_13_gram2154_run8 := by decide +kernel

private def box17503_13_gram2154_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2154_run8.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_13_gram2154_run16 : Option (Grid 11) := box17503_13_gram2154_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2154_run16_eq : (box17503_13_gram2154_run8.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_13_gram2154_run16 := by decide +kernel

private theorem box17503_13_gram2154_run : box17503_13_gram2153_left.bind (run row17503Orientation.signs 18 0x809490529285954354a193814381408184a082a053a851a850a89184a381a08140818031) = box17503_13_gram2154_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x809490529285954354a193814381408184a082a053a851a850a89184a381a08140818031 box17503_13_gram2154_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x809490529285954354a193814381408184a082a0 box17503_13_gram2154_run8_eq (box17503_13_gram2154_run16_eq))

def box17503_13_gram2154 : Tree 11 := .close 18 0x809490529285954354a193814381408184a082a053a851a850a89184a381a08140818031
private theorem box17503_13_gram2154_checked : box17503_13_gram2154.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2153_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2154_run (by decide +kernel)

private def box17503_13_gram2155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2153_right.bind (run row17503Orientation.signs 8 0x8410409890529285954354a193814381408182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram2155_run0 : Option (Grid 11) := box17503_13_gram2155_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2155_run0_eq : (box17503_13_gram2153_right.bind (run row17503Orientation.signs 8 0x8410409890529285954354a193814381408182a053a851a850a8918484a1a381a0818031)) = box17503_13_gram2155_run0 := by decide +kernel

private def box17503_13_gram2155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2155_run0.bind (run row17503Orientation.signs 8 0x8410409890529285954354a193814381408182a0))).map Grid.toRows)
private def box17503_13_gram2155_run8 : Option (Grid 11) := box17503_13_gram2155_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2155_run8_eq : (box17503_13_gram2155_run0.bind (run row17503Orientation.signs 8 0x8410409890529285954354a193814381408182a0)) = box17503_13_gram2155_run8 := by decide +kernel

private def box17503_13_gram2155_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2155_run8.bind (run row17503Orientation.signs 2 0x84104098))).map Grid.toRows)
private def box17503_13_gram2155_run16 : Option (Grid 11) := box17503_13_gram2155_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2155_run16_eq : (box17503_13_gram2155_run8.bind (run row17503Orientation.signs 2 0x84104098)) = box17503_13_gram2155_run16 := by decide +kernel

private theorem box17503_13_gram2155_run : box17503_13_gram2153_right.bind (run row17503Orientation.signs 18 0x8410409890529285954354a193814381408182a053a851a850a8918484a1a381a0818031) = box17503_13_gram2155_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x8410409890529285954354a193814381408182a053a851a850a8918484a1a381a0818031 box17503_13_gram2155_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x8410409890529285954354a193814381408182a0 box17503_13_gram2155_run8_eq (box17503_13_gram2155_run16_eq))

def box17503_13_gram2155 : Tree 11 := .close 18 0x8410409890529285954354a193814381408182a053a851a850a8918484a1a381a0818031
private theorem box17503_13_gram2155_checked : box17503_13_gram2155.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2153_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2155_run (by decide +kernel)

def box17503_13_gram2153 : Tree 11 := .split 8 0xa28582a0a28582a0a28582a0a25151a8 1 8 (140125040652363) box17503_13_gram2154 box17503_13_gram2155
private theorem box17503_13_gram2153_checked : box17503_13_gram2153.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2152_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2153_run box17503_13_gram2153_left_eq box17503_13_gram2153_right_eq box17503_13_gram2154_checked box17503_13_gram2155_checked

private def box17503_13_gram2156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2152_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25195a851a8908484a1a081))).map Grid.toRows)
private def box17503_13_gram2156_run0 : Option (Grid 11) := box17503_13_gram2156_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2156_run0_eq : (box17503_13_gram2152_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25195a851a8908484a1a081)) = box17503_13_gram2156_run0 := by decide +kernel

private def box17503_13_gram2156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2156_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_13_gram2156_run8 : Option (Grid 11) := box17503_13_gram2156_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2156_run8_eq : (box17503_13_gram2156_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_13_gram2156_run8 := by decide +kernel

private def box17503_13_gram2156_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2156_run8.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_13_gram2156_run16 : Option (Grid 11) := box17503_13_gram2156_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2156_run16_eq : (box17503_13_gram2156_run8.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_13_gram2156_run16 := by decide +kernel

private theorem box17503_13_gram2156_run : box17503_13_gram2152_right.bind (run row17503Orientation.signs 18 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25195a851a8908484a1a081) = box17503_13_gram2156_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25195a851a8908484a1a081 box17503_13_gram2156_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a0a28582a0a28582a0a28582a0 box17503_13_gram2156_run8_eq (box17503_13_gram2156_run16_eq))

private def box17503_13_gram2156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2156_run16 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram2156_left : Option (Grid 11) := box17503_13_gram2156_leftRows.map Grid.ofRows
private theorem box17503_13_gram2156_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2156_run16 0 0 1 8 (140125040652363) false = box17503_13_gram2156_left := by decide +kernel

private def box17503_13_gram2156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2156_run16 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram2156_right : Option (Grid 11) := box17503_13_gram2156_rightRows.map Grid.ofRows
private theorem box17503_13_gram2156_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2156_run16 0 0 1 8 (140125040652363) true = box17503_13_gram2156_right := by decide +kernel

private def box17503_13_gram2157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2156_left.bind (run row17503Orientation.signs 8 0x8094905292859543958254a1938143814081923184a082a032a021a053a851a850a8918484a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_13_gram2157_run0 : Option (Grid 11) := box17503_13_gram2157_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2157_run0_eq : (box17503_13_gram2156_left.bind (run row17503Orientation.signs 8 0x8094905292859543958254a1938143814081923184a082a032a021a053a851a850a8918484a140a1a3819381a0818031)) = box17503_13_gram2157_run0 := by decide +kernel

private def box17503_13_gram2157_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2157_run0.bind (run row17503Orientation.signs 8 0x8094905292859543958254a1938143814081923184a082a032a021a053a851a8))).map Grid.toRows)
private def box17503_13_gram2157_run8 : Option (Grid 11) := box17503_13_gram2157_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2157_run8_eq : (box17503_13_gram2157_run0.bind (run row17503Orientation.signs 8 0x8094905292859543958254a1938143814081923184a082a032a021a053a851a8)) = box17503_13_gram2157_run8 := by decide +kernel

private def box17503_13_gram2157_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2157_run8.bind (run row17503Orientation.signs 8 0x8094905292859543958254a193814381))).map Grid.toRows)
private def box17503_13_gram2157_run16 : Option (Grid 11) := box17503_13_gram2157_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2157_run16_eq : (box17503_13_gram2157_run8.bind (run row17503Orientation.signs 8 0x8094905292859543958254a193814381)) = box17503_13_gram2157_run16 := by decide +kernel

private theorem box17503_13_gram2157_run : box17503_13_gram2156_left.bind (run row17503Orientation.signs 24 0x8094905292859543958254a1938143814081923184a082a032a021a053a851a850a8918484a140a1a3819381a0818031) = box17503_13_gram2157_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x8094905292859543958254a1938143814081923184a082a032a021a053a851a850a8918484a140a1a3819381a0818031 box17503_13_gram2157_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x8094905292859543958254a1938143814081923184a082a032a021a053a851a8 box17503_13_gram2157_run8_eq (box17503_13_gram2157_run16_eq))

def box17503_13_gram2157 : Tree 11 := .close 24 0x8094905292859543958254a1938143814081923184a082a032a021a053a851a850a8918484a140a1a3819381a0818031
private theorem box17503_13_gram2157_checked : box17503_13_gram2157.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2156_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2157_run (by decide +kernel)

private def box17503_13_gram2158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2156_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a980a94095404098a28591a4905282a021a0a980a2859285954395829052908182a093a8a2859285954354a1a98193814381408184a082a053a851a850a8a285918484a1a381a081803182a0))).map Grid.toRows)
private def box17503_13_gram2158_run0 : Option (Grid 11) := box17503_13_gram2158_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2158_run0_eq : (box17503_13_gram2156_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a980a94095404098a28591a4905282a021a0a980a2859285954395829052908182a093a8a2859285954354a1a98193814381408184a082a053a851a850a8a285918484a1a381a081803182a0)) = box17503_13_gram2158_run0 := by decide +kernel

private def box17503_13_gram2158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2158_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a980a94095404098a28591a4905282a021a0a980a2859285954395829052908182a093a8a2859285954354a1a98193814381408184a082a053a851a8))).map Grid.toRows)
private def box17503_13_gram2158_run8 : Option (Grid 11) := box17503_13_gram2158_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2158_run8_eq : (box17503_13_gram2158_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a980a94095404098a28591a4905282a021a0a980a2859285954395829052908182a093a8a2859285954354a1a98193814381408184a082a053a851a8)) = box17503_13_gram2158_run8 := by decide +kernel

private def box17503_13_gram2158_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2158_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a980a94095404098a28591a4905282a021a0a980a2859285954395829052908182a093a8a2859285954354a1))).map Grid.toRows)
private def box17503_13_gram2158_run16 : Option (Grid 11) := box17503_13_gram2158_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2158_run16_eq : (box17503_13_gram2158_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a980a94095404098a28591a4905282a021a0a980a2859285954395829052908182a093a8a2859285954354a1)) = box17503_13_gram2158_run16 := by decide +kernel

private def box17503_13_gram2158_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2158_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a1a980a94095404098a28591a4905282a021a0a980a285928595439582))).map Grid.toRows)
private def box17503_13_gram2158_run24 : Option (Grid 11) := box17503_13_gram2158_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2158_run24_eq : (box17503_13_gram2158_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a1a980a94095404098a28591a4905282a021a0a980a285928595439582)) = box17503_13_gram2158_run24 := by decide +kernel

private def box17503_13_gram2158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2158_run24.bind (run row17503Orientation.signs 8 0x809490a2905292a1a980a94095404098a28591a4))).map Grid.toRows)
private def box17503_13_gram2158_run32 : Option (Grid 11) := box17503_13_gram2158_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2158_run32_eq : (box17503_13_gram2158_run24.bind (run row17503Orientation.signs 8 0x809490a2905292a1a980a94095404098a28591a4)) = box17503_13_gram2158_run32 := by decide +kernel

private def box17503_13_gram2158_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2158_run32.bind (run row17503Orientation.signs 2 0x809490a2))).map Grid.toRows)
private def box17503_13_gram2158_run40 : Option (Grid 11) := box17503_13_gram2158_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2158_run40_eq : (box17503_13_gram2158_run32.bind (run row17503Orientation.signs 2 0x809490a2)) = box17503_13_gram2158_run40 := by decide +kernel

private theorem box17503_13_gram2158_run : box17503_13_gram2156_right.bind (run row17503Orientation.signs 42 0x809490a2905292a1a980a94095404098a28591a4905282a021a0a980a2859285954395829052908182a093a8a2859285954354a1a98193814381408184a082a053a851a850a8a285918484a1a381a081803182a0) = box17503_13_gram2158_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x809490a2905292a1a980a94095404098a28591a4905282a021a0a980a2859285954395829052908182a093a8a2859285954354a1a98193814381408184a082a053a851a850a8a285918484a1a381a081803182a0 box17503_13_gram2158_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x809490a2905292a1a980a94095404098a28591a4905282a021a0a980a2859285954395829052908182a093a8a2859285954354a1a98193814381408184a082a053a851a8 box17503_13_gram2158_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x809490a2905292a1a980a94095404098a28591a4905282a021a0a980a2859285954395829052908182a093a8a2859285954354a1 box17503_13_gram2158_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x809490a2905292a1a980a94095404098a28591a4905282a021a0a980a285928595439582 box17503_13_gram2158_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x809490a2905292a1a980a94095404098a28591a4 box17503_13_gram2158_run32_eq (box17503_13_gram2158_run40_eq)))))

def box17503_13_gram2158 : Tree 11 := .close 42 0x809490a2905292a1a980a94095404098a28591a4905282a021a0a980a2859285954395829052908182a093a8a2859285954354a1a98193814381408184a082a053a851a850a8a285918484a1a381a081803182a0
private theorem box17503_13_gram2158_checked : box17503_13_gram2158.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2156_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2158_run (by decide +kernel)

def box17503_13_gram2156 : Tree 11 := .split 18 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25195a851a8908484a1a081 1 8 (140125040652363) box17503_13_gram2157 box17503_13_gram2158
private theorem box17503_13_gram2156_checked : box17503_13_gram2156.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2152_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2156_run box17503_13_gram2156_left_eq box17503_13_gram2156_right_eq box17503_13_gram2157_checked box17503_13_gram2158_checked

def box17503_13_gram2152 : Tree 11 := .split 6 0x904151a4918484a140a1a081 8 10 (-39324364909653) box17503_13_gram2153 box17503_13_gram2156
private theorem box17503_13_gram2152_checked : box17503_13_gram2152.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2151_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2152_run box17503_13_gram2152_left_eq box17503_13_gram2152_right_eq box17503_13_gram2153_checked box17503_13_gram2156_checked

private def box17503_13_gram2159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2151_right.bind (run row17503Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box17503_13_gram2159_run0 : Option (Grid 11) := box17503_13_gram2159_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2159_run0_eq : (box17503_13_gram2151_right.bind (run row17503Orientation.signs 2 0x51a4a041)) = box17503_13_gram2159_run0 := by decide +kernel

private theorem box17503_13_gram2159_run : box17503_13_gram2151_right.bind (run row17503Orientation.signs 2 0x51a4a041) = box17503_13_gram2159_run0 :=
  box17503_13_gram2159_run0_eq

private def box17503_13_gram2159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2159_run0 0 0 8 10 (-39324364909653) false).map Grid.toRows)
private def box17503_13_gram2159_left : Option (Grid 11) := box17503_13_gram2159_leftRows.map Grid.ofRows
private theorem box17503_13_gram2159_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2159_run0 0 0 8 10 (-39324364909653) false = box17503_13_gram2159_left := by decide +kernel

private def box17503_13_gram2159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2159_run0 0 0 8 10 (-39324364909653) true).map Grid.toRows)
private def box17503_13_gram2159_right : Option (Grid 11) := box17503_13_gram2159_rightRows.map Grid.ofRows
private theorem box17503_13_gram2159_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2159_run0 0 0 8 10 (-39324364909653) true = box17503_13_gram2159_right := by decide +kernel

private def box17503_13_gram2160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2159_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25151a8))).map Grid.toRows)
private def box17503_13_gram2160_run0 : Option (Grid 11) := box17503_13_gram2160_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2160_run0_eq : (box17503_13_gram2159_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25151a8)) = box17503_13_gram2160_run0 := by decide +kernel

private def box17503_13_gram2160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2160_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_13_gram2160_run8 : Option (Grid 11) := box17503_13_gram2160_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2160_run8_eq : (box17503_13_gram2160_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_13_gram2160_run8 := by decide +kernel

private theorem box17503_13_gram2160_run : box17503_13_gram2159_left.bind (run row17503Orientation.signs 12 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25151a8) = box17503_13_gram2160_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25151a8 box17503_13_gram2160_run0_eq (box17503_13_gram2160_run8_eq)

private def box17503_13_gram2160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2160_run8 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram2160_left : Option (Grid 11) := box17503_13_gram2160_leftRows.map Grid.ofRows
private theorem box17503_13_gram2160_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2160_run8 0 0 1 8 (140125040652363) false = box17503_13_gram2160_left := by decide +kernel

private def box17503_13_gram2160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2160_run8 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram2160_right : Option (Grid 11) := box17503_13_gram2160_rightRows.map Grid.ofRows
private theorem box17503_13_gram2160_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2160_run8 0 0 1 8 (140125040652363) true = box17503_13_gram2160_right := by decide +kernel

private def box17503_13_gram2161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2160_left.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram2161_run0 : Option (Grid 11) := box17503_13_gram2161_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2161_run0_eq : (box17503_13_gram2160_left.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031)) = box17503_13_gram2161_run0 := by decide +kernel

private def box17503_13_gram2161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2161_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a981938143814081))).map Grid.toRows)
private def box17503_13_gram2161_run8 : Option (Grid 11) := box17503_13_gram2161_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2161_run8_eq : (box17503_13_gram2161_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a981938143814081)) = box17503_13_gram2161_run8 := by decide +kernel

private def box17503_13_gram2161_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2161_run8.bind (run row17503Orientation.signs 4 0x8094905292a8a285))).map Grid.toRows)
private def box17503_13_gram2161_run16 : Option (Grid 11) := box17503_13_gram2161_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2161_run16_eq : (box17503_13_gram2161_run8.bind (run row17503Orientation.signs 4 0x8094905292a8a285)) = box17503_13_gram2161_run16 := by decide +kernel

private theorem box17503_13_gram2161_run : box17503_13_gram2160_left.bind (run row17503Orientation.signs 20 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031) = box17503_13_gram2161_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031 box17503_13_gram2161_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x8094905292a8a2859285a943954354a1a981938143814081 box17503_13_gram2161_run8_eq (box17503_13_gram2161_run16_eq))

def box17503_13_gram2161 : Tree 11 := .close 20 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031
private theorem box17503_13_gram2161_checked : box17503_13_gram2161.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2160_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2161_run (by decide +kernel)

private def box17503_13_gram2162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2160_right.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a943954354a1a98193814381408182a053a891a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram2162_run0 : Option (Grid 11) := box17503_13_gram2162_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2162_run0_eq : (box17503_13_gram2160_right.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a943954354a1a98193814381408182a053a891a850a8918484a1a381a0818031)) = box17503_13_gram2162_run0 := by decide +kernel

private def box17503_13_gram2162_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2162_run0.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a943954354a1a98193814381408182a0))).map Grid.toRows)
private def box17503_13_gram2162_run8 : Option (Grid 11) := box17503_13_gram2162_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2162_run8_eq : (box17503_13_gram2162_run0.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a943954354a1a98193814381408182a0)) = box17503_13_gram2162_run8 := by decide +kernel

private def box17503_13_gram2162_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2162_run8.bind (run row17503Orientation.signs 6 0x84104098905292a8a2859285))).map Grid.toRows)
private def box17503_13_gram2162_run16 : Option (Grid 11) := box17503_13_gram2162_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2162_run16_eq : (box17503_13_gram2162_run8.bind (run row17503Orientation.signs 6 0x84104098905292a8a2859285)) = box17503_13_gram2162_run16 := by decide +kernel

private theorem box17503_13_gram2162_run : box17503_13_gram2160_right.bind (run row17503Orientation.signs 22 0x84104098905292a8a2859285a943954354a1a98193814381408182a053a891a850a8918484a1a381a0818031) = box17503_13_gram2162_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x84104098905292a8a2859285a943954354a1a98193814381408182a053a891a850a8918484a1a381a0818031 box17503_13_gram2162_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x84104098905292a8a2859285a943954354a1a98193814381408182a0 box17503_13_gram2162_run8_eq (box17503_13_gram2162_run16_eq))

def box17503_13_gram2162 : Tree 11 := .close 22 0x84104098905292a8a2859285a943954354a1a98193814381408182a053a891a850a8918484a1a381a0818031
private theorem box17503_13_gram2162_checked : box17503_13_gram2162.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2160_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2162_run (by decide +kernel)

def box17503_13_gram2160 : Tree 11 := .split 12 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25151a8 1 8 (140125040652363) box17503_13_gram2161 box17503_13_gram2162
private theorem box17503_13_gram2160_checked : box17503_13_gram2160.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2159_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2160_run box17503_13_gram2160_left_eq box17503_13_gram2160_right_eq box17503_13_gram2161_checked box17503_13_gram2162_checked

private def box17503_13_gram2163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2159_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a251904195a851a840a1a081))).map Grid.toRows)
private def box17503_13_gram2163_run0 : Option (Grid 11) := box17503_13_gram2163_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2163_run0_eq : (box17503_13_gram2159_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a251904195a851a840a1a081)) = box17503_13_gram2163_run0 := by decide +kernel

private def box17503_13_gram2163_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2163_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_13_gram2163_run8 : Option (Grid 11) := box17503_13_gram2163_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2163_run8_eq : (box17503_13_gram2163_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0)) = box17503_13_gram2163_run8 := by decide +kernel

private theorem box17503_13_gram2163_run : box17503_13_gram2159_right.bind (run row17503Orientation.signs 16 0xa28582a0a28582a0a28582a0a28582a0a28582a0a251904195a851a840a1a081) = box17503_13_gram2163_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a251904195a851a840a1a081 box17503_13_gram2163_run0_eq (box17503_13_gram2163_run8_eq)

private def box17503_13_gram2163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2163_run8 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram2163_left : Option (Grid 11) := box17503_13_gram2163_leftRows.map Grid.ofRows
private theorem box17503_13_gram2163_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2163_run8 0 0 1 8 (140125040652363) false = box17503_13_gram2163_left := by decide +kernel

private def box17503_13_gram2163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2163_run8 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram2163_right : Option (Grid 11) := box17503_13_gram2163_rightRows.map Grid.ofRows
private theorem box17503_13_gram2163_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2163_run8 0 0 1 8 (140125040652363) true = box17503_13_gram2163_right := by decide +kernel

private def box17503_13_gram2164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2163_left.bind (run row17503Orientation.signs 8 0x84104098905284a092a8a2859285954354a1a9819381438182a053a851a850a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram2164_run0 : Option (Grid 11) := box17503_13_gram2164_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2164_run0_eq : (box17503_13_gram2163_left.bind (run row17503Orientation.signs 8 0x84104098905284a092a8a2859285954354a1a9819381438182a053a851a850a8918484a140a1a381a0818031)) = box17503_13_gram2164_run0 := by decide +kernel

private def box17503_13_gram2164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2164_run0.bind (run row17503Orientation.signs 8 0x84104098905284a092a8a2859285954354a1a9819381438182a053a8))).map Grid.toRows)
private def box17503_13_gram2164_run8 : Option (Grid 11) := box17503_13_gram2164_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2164_run8_eq : (box17503_13_gram2164_run0.bind (run row17503Orientation.signs 8 0x84104098905284a092a8a2859285954354a1a9819381438182a053a8)) = box17503_13_gram2164_run8 := by decide +kernel

private def box17503_13_gram2164_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2164_run8.bind (run row17503Orientation.signs 6 0x84104098905284a092a8a285))).map Grid.toRows)
private def box17503_13_gram2164_run16 : Option (Grid 11) := box17503_13_gram2164_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2164_run16_eq : (box17503_13_gram2164_run8.bind (run row17503Orientation.signs 6 0x84104098905284a092a8a285)) = box17503_13_gram2164_run16 := by decide +kernel

private theorem box17503_13_gram2164_run : box17503_13_gram2163_left.bind (run row17503Orientation.signs 22 0x84104098905284a092a8a2859285954354a1a9819381438182a053a851a850a8918484a140a1a381a0818031) = box17503_13_gram2164_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x84104098905284a092a8a2859285954354a1a9819381438182a053a851a850a8918484a140a1a381a0818031 box17503_13_gram2164_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x84104098905284a092a8a2859285954354a1a9819381438182a053a8 box17503_13_gram2164_run8_eq (box17503_13_gram2164_run16_eq))

def box17503_13_gram2164 : Tree 11 := .close 22 0x84104098905284a092a8a2859285954354a1a9819381438182a053a851a850a8918484a140a1a381a0818031
private theorem box17503_13_gram2164_checked : box17503_13_gram2164.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2163_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2164_run (by decide +kernel)

private def box17503_13_gram2165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2163_right.bind (run row17503Orientation.signs 8 0xa28582a0a2859381438182a053a851a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram2165_run0 : Option (Grid 11) := box17503_13_gram2165_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2165_run0_eq : (box17503_13_gram2163_right.bind (run row17503Orientation.signs 8 0xa28582a0a2859381438182a053a851a8918484a1a381a0818031)) = box17503_13_gram2165_run0 := by decide +kernel

private def box17503_13_gram2165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2165_run0.bind (run row17503Orientation.signs 5 0xa28582a0a28593814381))).map Grid.toRows)
private def box17503_13_gram2165_run8 : Option (Grid 11) := box17503_13_gram2165_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2165_run8_eq : (box17503_13_gram2165_run0.bind (run row17503Orientation.signs 5 0xa28582a0a28593814381)) = box17503_13_gram2165_run8 := by decide +kernel

private theorem box17503_13_gram2165_run : box17503_13_gram2163_right.bind (run row17503Orientation.signs 13 0xa28582a0a2859381438182a053a851a8918484a1a381a0818031) = box17503_13_gram2165_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa28582a0a2859381438182a053a851a8918484a1a381a0818031 box17503_13_gram2165_run0_eq (box17503_13_gram2165_run8_eq)

private def box17503_13_gram2165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2165_run8 0 0 1 10 (169291329480318) false).map Grid.toRows)
private def box17503_13_gram2165_left : Option (Grid 11) := box17503_13_gram2165_leftRows.map Grid.ofRows
private theorem box17503_13_gram2165_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2165_run8 0 0 1 10 (169291329480318) false = box17503_13_gram2165_left := by decide +kernel

private def box17503_13_gram2165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2165_run8 0 0 1 10 (169291329480318) true).map Grid.toRows)
private def box17503_13_gram2165_right : Option (Grid 11) := box17503_13_gram2165_rightRows.map Grid.ofRows
private theorem box17503_13_gram2165_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2165_run8 0 0 1 10 (169291329480318) true = box17503_13_gram2165_right := by decide +kernel

private def box17503_13_gram2166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2165_left.bind (run row17503Orientation.signs 8 0x8094905292a850a89285a943954384a154a140a1a981a381a081))).map Grid.toRows)
private def box17503_13_gram2166_run0 : Option (Grid 11) := box17503_13_gram2166_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2166_run0_eq : (box17503_13_gram2165_left.bind (run row17503Orientation.signs 8 0x8094905292a850a89285a943954384a154a140a1a981a381a081)) = box17503_13_gram2166_run0 := by decide +kernel

private def box17503_13_gram2166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2166_run0.bind (run row17503Orientation.signs 5 0x8094905292a850a89285))).map Grid.toRows)
private def box17503_13_gram2166_run8 : Option (Grid 11) := box17503_13_gram2166_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2166_run8_eq : (box17503_13_gram2166_run0.bind (run row17503Orientation.signs 5 0x8094905292a850a89285)) = box17503_13_gram2166_run8 := by decide +kernel

private theorem box17503_13_gram2166_run : box17503_13_gram2165_left.bind (run row17503Orientation.signs 13 0x8094905292a850a89285a943954384a154a140a1a981a381a081) = box17503_13_gram2166_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x8094905292a850a89285a943954384a154a140a1a981a381a081 box17503_13_gram2166_run0_eq (box17503_13_gram2166_run8_eq)

def box17503_13_gram2166 : Tree 11 := .close 13 0x8094905292a850a89285a943954384a154a140a1a981a381a081
private theorem box17503_13_gram2166_checked : box17503_13_gram2166.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2165_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2166_run (by decide +kernel)

private def box17503_13_gram2167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2165_right.bind (run row17503Orientation.signs 8 0x8094905292a850a89285a943954354a140a1a981a381a041))).map Grid.toRows)
private def box17503_13_gram2167_run0 : Option (Grid 11) := box17503_13_gram2167_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2167_run0_eq : (box17503_13_gram2165_right.bind (run row17503Orientation.signs 8 0x8094905292a850a89285a943954354a140a1a981a381a041)) = box17503_13_gram2167_run0 := by decide +kernel

private def box17503_13_gram2167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2167_run0.bind (run row17503Orientation.signs 4 0x8094905292a850a8))).map Grid.toRows)
private def box17503_13_gram2167_run8 : Option (Grid 11) := box17503_13_gram2167_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2167_run8_eq : (box17503_13_gram2167_run0.bind (run row17503Orientation.signs 4 0x8094905292a850a8)) = box17503_13_gram2167_run8 := by decide +kernel

private theorem box17503_13_gram2167_run : box17503_13_gram2165_right.bind (run row17503Orientation.signs 12 0x8094905292a850a89285a943954354a140a1a981a381a041) = box17503_13_gram2167_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x8094905292a850a89285a943954354a140a1a981a381a041 box17503_13_gram2167_run0_eq (box17503_13_gram2167_run8_eq)

def box17503_13_gram2167 : Tree 11 := .close 12 0x8094905292a850a89285a943954354a140a1a981a381a041
private theorem box17503_13_gram2167_checked : box17503_13_gram2167.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2165_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2167_run (by decide +kernel)

def box17503_13_gram2165 : Tree 11 := .split 13 0xa28582a0a2859381438182a053a851a8918484a1a381a0818031 1 10 (169291329480318) box17503_13_gram2166 box17503_13_gram2167
private theorem box17503_13_gram2165_checked : box17503_13_gram2165.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2163_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2165_run box17503_13_gram2165_left_eq box17503_13_gram2165_right_eq box17503_13_gram2166_checked box17503_13_gram2167_checked

def box17503_13_gram2163 : Tree 11 := .split 16 0xa28582a0a28582a0a28582a0a28582a0a28582a0a251904195a851a840a1a081 1 8 (140125040652363) box17503_13_gram2164 box17503_13_gram2165
private theorem box17503_13_gram2163_checked : box17503_13_gram2163.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2159_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2163_run box17503_13_gram2163_left_eq box17503_13_gram2163_right_eq box17503_13_gram2164_checked box17503_13_gram2165_checked

def box17503_13_gram2159 : Tree 11 := .split 2 0x51a4a041 8 10 (-39324364909653) box17503_13_gram2160 box17503_13_gram2163
private theorem box17503_13_gram2159_checked : box17503_13_gram2159.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2151_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2159_run box17503_13_gram2159_left_eq box17503_13_gram2159_right_eq box17503_13_gram2160_checked box17503_13_gram2163_checked

def box17503_13_gram2151 : Tree 11 := .split 2 0xa0818031 1 10 (163102426405524) box17503_13_gram2152 box17503_13_gram2159
private theorem box17503_13_gram2151_checked : box17503_13_gram2151.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2147_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2151_run box17503_13_gram2151_left_eq box17503_13_gram2151_right_eq box17503_13_gram2152_checked box17503_13_gram2159_checked

def box17503_13_gram2147 : Tree 11 := .split 1 0xa083 1 8 (128102879811978) box17503_13_gram2148 box17503_13_gram2151
theorem box17503_13_gram2147_checked : box17503_13_gram2147.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2146_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2147_run box17503_13_gram2147_left_eq box17503_13_gram2147_right_eq box17503_13_gram2148_checked box17503_13_gram2151_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
