module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram1681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1680_left.bind (run row17503Orientation.signs 2 0xa0838031))).map Grid.toRows)
private def box17503_12_gram1681_run0 : Option (Grid 11) := box17503_12_gram1681_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1681_run0_eq : (box17503_12_gram1680_left.bind (run row17503Orientation.signs 2 0xa0838031)) = box17503_12_gram1681_run0 := by decide +kernel

private theorem box17503_12_gram1681_run : box17503_12_gram1680_left.bind (run row17503Orientation.signs 2 0xa0838031) = box17503_12_gram1681_run0 :=
  box17503_12_gram1681_run0_eq

private def box17503_12_gram1681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1681_run0 0 0 1 10 (137670265682877) false).map Grid.toRows)
private def box17503_12_gram1681_left : Option (Grid 11) := box17503_12_gram1681_leftRows.map Grid.ofRows
private theorem box17503_12_gram1681_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1681_run0 0 0 1 10 (137670265682877) false = box17503_12_gram1681_left := by decide +kernel

private def box17503_12_gram1681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1681_run0 0 0 1 10 (137670265682877) true).map Grid.toRows)
private def box17503_12_gram1681_right : Option (Grid 11) := box17503_12_gram1681_rightRows.map Grid.ofRows
private theorem box17503_12_gram1681_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1681_run0 0 0 1 10 (137670265682877) true = box17503_12_gram1681_right := by decide +kernel

private def box17503_12_gram1682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1681_left.bind (run row17503Orientation.signs 3 0x904140a1a081))).map Grid.toRows)
private def box17503_12_gram1682_run0 : Option (Grid 11) := box17503_12_gram1682_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1682_run0_eq : (box17503_12_gram1681_left.bind (run row17503Orientation.signs 3 0x904140a1a081)) = box17503_12_gram1682_run0 := by decide +kernel

private theorem box17503_12_gram1682_run : box17503_12_gram1681_left.bind (run row17503Orientation.signs 3 0x904140a1a081) = box17503_12_gram1682_run0 :=
  box17503_12_gram1682_run0_eq

private def box17503_12_gram1682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1682_run0 0 0 8 10 (-38253123114219) false).map Grid.toRows)
private def box17503_12_gram1682_left : Option (Grid 11) := box17503_12_gram1682_leftRows.map Grid.ofRows
private theorem box17503_12_gram1682_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1682_run0 0 0 8 10 (-38253123114219) false = box17503_12_gram1682_left := by decide +kernel

private def box17503_12_gram1682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1682_run0 0 0 8 10 (-38253123114219) true).map Grid.toRows)
private def box17503_12_gram1682_right : Option (Grid 11) := box17503_12_gram1682_rightRows.map Grid.ofRows
private theorem box17503_12_gram1682_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1682_run0 0 0 8 10 (-38253123114219) true = box17503_12_gram1682_right := by decide +kernel

private def box17503_12_gram1683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1682_left.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_12_gram1683_run0 : Option (Grid 11) := box17503_12_gram1683_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1683_run0_eq : (box17503_12_gram1682_left.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_12_gram1683_run0 := by decide +kernel

private theorem box17503_12_gram1683_run : box17503_12_gram1682_left.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_12_gram1683_run0 :=
  box17503_12_gram1683_run0_eq

private def box17503_12_gram1683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1683_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1683_left : Option (Grid 11) := box17503_12_gram1683_leftRows.map Grid.ofRows
private theorem box17503_12_gram1683_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1683_run0 0 0 1 8 (163608991697155) false = box17503_12_gram1683_left := by decide +kernel

private def box17503_12_gram1683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1683_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1683_right : Option (Grid 11) := box17503_12_gram1683_rightRows.map Grid.ofRows
private theorem box17503_12_gram1683_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1683_run0 0 0 1 8 (163608991697155) true = box17503_12_gram1683_right := by decide +kernel

private def box17503_12_gram1684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1683_left.bind (run row17503Orientation.signs 8 0x809490a290524081a940a285928590849582905282a0a285928595439381438184a082a0a28591849183408184a082a0a28554a1a9819381408182a053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram1684_run0 : Option (Grid 11) := box17503_12_gram1684_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1684_run0_eq : (box17503_12_gram1683_left.bind (run row17503Orientation.signs 8 0x809490a290524081a940a285928590849582905282a0a285928595439381438184a082a0a28591849183408184a082a0a28554a1a9819381408182a053a851a850a89184918384a1a3819381a0818031)) = box17503_12_gram1684_run0 := by decide +kernel

private def box17503_12_gram1684_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1684_run0.bind (run row17503Orientation.signs 8 0x809490a290524081a940a285928590849582905282a0a285928595439381438184a082a0a28591849183408184a082a0a28554a1a9819381408182a053a851a8))).map Grid.toRows)
private def box17503_12_gram1684_run8 : Option (Grid 11) := box17503_12_gram1684_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1684_run8_eq : (box17503_12_gram1684_run0.bind (run row17503Orientation.signs 8 0x809490a290524081a940a285928590849582905282a0a285928595439381438184a082a0a28591849183408184a082a0a28554a1a9819381408182a053a851a8)) = box17503_12_gram1684_run8 := by decide +kernel

private def box17503_12_gram1684_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1684_run8.bind (run row17503Orientation.signs 8 0x809490a290524081a940a285928590849582905282a0a285928595439381438184a082a0a28591849183408184a082a0))).map Grid.toRows)
private def box17503_12_gram1684_run16 : Option (Grid 11) := box17503_12_gram1684_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1684_run16_eq : (box17503_12_gram1684_run8.bind (run row17503Orientation.signs 8 0x809490a290524081a940a285928590849582905282a0a285928595439381438184a082a0a28591849183408184a082a0)) = box17503_12_gram1684_run16 := by decide +kernel

private def box17503_12_gram1684_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1684_run16.bind (run row17503Orientation.signs 8 0x809490a290524081a940a285928590849582905282a0a2859285954393814381))).map Grid.toRows)
private def box17503_12_gram1684_run24 : Option (Grid 11) := box17503_12_gram1684_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1684_run24_eq : (box17503_12_gram1684_run16.bind (run row17503Orientation.signs 8 0x809490a290524081a940a285928590849582905282a0a2859285954393814381)) = box17503_12_gram1684_run24 := by decide +kernel

private def box17503_12_gram1684_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1684_run24.bind (run row17503Orientation.signs 8 0x809490a290524081a940a28592859084))).map Grid.toRows)
private def box17503_12_gram1684_run32 : Option (Grid 11) := box17503_12_gram1684_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1684_run32_eq : (box17503_12_gram1684_run24.bind (run row17503Orientation.signs 8 0x809490a290524081a940a28592859084)) = box17503_12_gram1684_run32 := by decide +kernel

private theorem box17503_12_gram1684_run : box17503_12_gram1683_left.bind (run row17503Orientation.signs 40 0x809490a290524081a940a285928590849582905282a0a285928595439381438184a082a0a28591849183408184a082a0a28554a1a9819381408182a053a851a850a89184918384a1a3819381a0818031) = box17503_12_gram1684_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x809490a290524081a940a285928590849582905282a0a285928595439381438184a082a0a28591849183408184a082a0a28554a1a9819381408182a053a851a850a89184918384a1a3819381a0818031 box17503_12_gram1684_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x809490a290524081a940a285928590849582905282a0a285928595439381438184a082a0a28591849183408184a082a0a28554a1a9819381408182a053a851a8 box17503_12_gram1684_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x809490a290524081a940a285928590849582905282a0a285928595439381438184a082a0a28591849183408184a082a0 box17503_12_gram1684_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x809490a290524081a940a285928590849582905282a0a2859285954393814381 box17503_12_gram1684_run24_eq (box17503_12_gram1684_run32_eq))))

def box17503_12_gram1684 : Tree 11 := .close 40 0x809490a290524081a940a285928590849582905282a0a285928595439381438184a082a0a28591849183408184a082a0a28554a1a9819381408182a053a851a850a89184918384a1a3819381a0818031
private theorem box17503_12_gram1684_checked : box17503_12_gram1684.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1683_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1684_run (by decide +kernel)

private def box17503_12_gram1685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1683_right.bind (run row17503Orientation.signs 8 0x95a891a4918395439052a98093a8928595439052a94195a893a8928591a4a94182a0a98091a4918395439052a98093a8a285928595439052a94182a0a98093a8a2859285918395439052a94182a093a8a285928591839543a94182a093a8a2859183a94182a093a8a2859183a94182a093a8a28591839381a94182a0a2859084918354a193814381408182a053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram1685_run0 : Option (Grid 11) := box17503_12_gram1685_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1685_run0_eq : (box17503_12_gram1683_right.bind (run row17503Orientation.signs 8 0x95a891a4918395439052a98093a8928595439052a94195a893a8928591a4a94182a0a98091a4918395439052a98093a8a285928595439052a94182a0a98093a8a2859285918395439052a94182a093a8a285928591839543a94182a093a8a2859183a94182a093a8a2859183a94182a093a8a28591839381a94182a0a2859084918354a193814381408182a053a851a850a89184918384a1a3819381a0818031)) = box17503_12_gram1685_run0 := by decide +kernel

private def box17503_12_gram1685_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1685_run0.bind (run row17503Orientation.signs 8 0x95a891a4918395439052a98093a8928595439052a94195a893a8928591a4a94182a0a98091a4918395439052a98093a8a285928595439052a94182a0a98093a8a2859285918395439052a94182a093a8a285928591839543a94182a093a8a2859183a94182a093a8a2859183a94182a093a8a28591839381a94182a0a2859084918354a193814381408182a053a851a8))).map Grid.toRows)
private def box17503_12_gram1685_run8 : Option (Grid 11) := box17503_12_gram1685_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1685_run8_eq : (box17503_12_gram1685_run0.bind (run row17503Orientation.signs 8 0x95a891a4918395439052a98093a8928595439052a94195a893a8928591a4a94182a0a98091a4918395439052a98093a8a285928595439052a94182a0a98093a8a2859285918395439052a94182a093a8a285928591839543a94182a093a8a2859183a94182a093a8a2859183a94182a093a8a28591839381a94182a0a2859084918354a193814381408182a053a851a8)) = box17503_12_gram1685_run8 := by decide +kernel

private def box17503_12_gram1685_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1685_run8.bind (run row17503Orientation.signs 8 0x95a891a4918395439052a98093a8928595439052a94195a893a8928591a4a94182a0a98091a4918395439052a98093a8a285928595439052a94182a0a98093a8a2859285918395439052a94182a093a8a285928591839543a94182a093a8a2859183a94182a093a8a2859183a94182a093a8a28591839381a94182a0a2859084))).map Grid.toRows)
private def box17503_12_gram1685_run16 : Option (Grid 11) := box17503_12_gram1685_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1685_run16_eq : (box17503_12_gram1685_run8.bind (run row17503Orientation.signs 8 0x95a891a4918395439052a98093a8928595439052a94195a893a8928591a4a94182a0a98091a4918395439052a98093a8a285928595439052a94182a0a98093a8a2859285918395439052a94182a093a8a285928591839543a94182a093a8a2859183a94182a093a8a2859183a94182a093a8a28591839381a94182a0a2859084)) = box17503_12_gram1685_run16 := by decide +kernel

private def box17503_12_gram1685_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1685_run16.bind (run row17503Orientation.signs 8 0x95a891a4918395439052a98093a8928595439052a94195a893a8928591a4a94182a0a98091a4918395439052a98093a8a285928595439052a94182a0a98093a8a2859285918395439052a94182a093a8a285928591839543a94182a093a8a2859183a94182a093a8a2859183a94182a0))).map Grid.toRows)
private def box17503_12_gram1685_run24 : Option (Grid 11) := box17503_12_gram1685_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1685_run24_eq : (box17503_12_gram1685_run16.bind (run row17503Orientation.signs 8 0x95a891a4918395439052a98093a8928595439052a94195a893a8928591a4a94182a0a98091a4918395439052a98093a8a285928595439052a94182a0a98093a8a2859285918395439052a94182a093a8a285928591839543a94182a093a8a2859183a94182a093a8a2859183a94182a0)) = box17503_12_gram1685_run24 := by decide +kernel

private def box17503_12_gram1685_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1685_run24.bind (run row17503Orientation.signs 8 0x95a891a4918395439052a98093a8928595439052a94195a893a8928591a4a94182a0a98091a4918395439052a98093a8a285928595439052a94182a0a98093a8a2859285918395439052a94182a093a8a285928591839543a94182a093a8a285))).map Grid.toRows)
private def box17503_12_gram1685_run32 : Option (Grid 11) := box17503_12_gram1685_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1685_run32_eq : (box17503_12_gram1685_run24.bind (run row17503Orientation.signs 8 0x95a891a4918395439052a98093a8928595439052a94195a893a8928591a4a94182a0a98091a4918395439052a98093a8a285928595439052a94182a0a98093a8a2859285918395439052a94182a093a8a285928591839543a94182a093a8a285)) = box17503_12_gram1685_run32 := by decide +kernel

private def box17503_12_gram1685_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1685_run32.bind (run row17503Orientation.signs 8 0x95a891a4918395439052a98093a8928595439052a94195a893a8928591a4a94182a0a98091a4918395439052a98093a8a285928595439052a94182a0a98093a8a2859285918395439052a94182a093a8))).map Grid.toRows)
private def box17503_12_gram1685_run40 : Option (Grid 11) := box17503_12_gram1685_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1685_run40_eq : (box17503_12_gram1685_run32.bind (run row17503Orientation.signs 8 0x95a891a4918395439052a98093a8928595439052a94195a893a8928591a4a94182a0a98091a4918395439052a98093a8a285928595439052a94182a0a98093a8a2859285918395439052a94182a093a8)) = box17503_12_gram1685_run40 := by decide +kernel

private def box17503_12_gram1685_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1685_run40.bind (run row17503Orientation.signs 8 0x95a891a4918395439052a98093a8928595439052a94195a893a8928591a4a94182a0a98091a4918395439052a98093a8a285928595439052a94182a0a98093a8))).map Grid.toRows)
private def box17503_12_gram1685_run48 : Option (Grid 11) := box17503_12_gram1685_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1685_run48_eq : (box17503_12_gram1685_run40.bind (run row17503Orientation.signs 8 0x95a891a4918395439052a98093a8928595439052a94195a893a8928591a4a94182a0a98091a4918395439052a98093a8a285928595439052a94182a0a98093a8)) = box17503_12_gram1685_run48 := by decide +kernel

private def box17503_12_gram1685_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1685_run48.bind (run row17503Orientation.signs 8 0x95a891a4918395439052a98093a8928595439052a94195a893a8928591a4a94182a0a98091a4918395439052a98093a8))).map Grid.toRows)
private def box17503_12_gram1685_run56 : Option (Grid 11) := box17503_12_gram1685_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1685_run56_eq : (box17503_12_gram1685_run48.bind (run row17503Orientation.signs 8 0x95a891a4918395439052a98093a8928595439052a94195a893a8928591a4a94182a0a98091a4918395439052a98093a8)) = box17503_12_gram1685_run56 := by decide +kernel

private def box17503_12_gram1685_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1685_run56.bind (run row17503Orientation.signs 8 0x95a891a4918395439052a98093a8928595439052a94195a893a8928591a4a941))).map Grid.toRows)
private def box17503_12_gram1685_run64 : Option (Grid 11) := box17503_12_gram1685_run64Rows.map Grid.ofRows
private theorem box17503_12_gram1685_run64_eq : (box17503_12_gram1685_run56.bind (run row17503Orientation.signs 8 0x95a891a4918395439052a98093a8928595439052a94195a893a8928591a4a941)) = box17503_12_gram1685_run64 := by decide +kernel

private def box17503_12_gram1685_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1685_run64.bind (run row17503Orientation.signs 8 0x95a891a4918395439052a98093a89285))).map Grid.toRows)
private def box17503_12_gram1685_run72 : Option (Grid 11) := box17503_12_gram1685_run72Rows.map Grid.ofRows
private theorem box17503_12_gram1685_run72_eq : (box17503_12_gram1685_run64.bind (run row17503Orientation.signs 8 0x95a891a4918395439052a98093a89285)) = box17503_12_gram1685_run72 := by decide +kernel

private theorem box17503_12_gram1685_run : box17503_12_gram1683_right.bind (run row17503Orientation.signs 80 0x95a891a4918395439052a98093a8928595439052a94195a893a8928591a4a94182a0a98091a4918395439052a98093a8a285928595439052a94182a0a98093a8a2859285918395439052a94182a093a8a285928591839543a94182a093a8a2859183a94182a093a8a2859183a94182a093a8a28591839381a94182a0a2859084918354a193814381408182a053a851a850a89184918384a1a3819381a0818031) = box17503_12_gram1685_run72 :=
  run_from_eq row17503Orientation.signs 8 72 0x95a891a4918395439052a98093a8928595439052a94195a893a8928591a4a94182a0a98091a4918395439052a98093a8a285928595439052a94182a0a98093a8a2859285918395439052a94182a093a8a285928591839543a94182a093a8a2859183a94182a093a8a2859183a94182a093a8a28591839381a94182a0a2859084918354a193814381408182a053a851a850a89184918384a1a3819381a0818031 box17503_12_gram1685_run0_eq (run_from_eq row17503Orientation.signs 8 64 0x95a891a4918395439052a98093a8928595439052a94195a893a8928591a4a94182a0a98091a4918395439052a98093a8a285928595439052a94182a0a98093a8a2859285918395439052a94182a093a8a285928591839543a94182a093a8a2859183a94182a093a8a2859183a94182a093a8a28591839381a94182a0a2859084918354a193814381408182a053a851a8 box17503_12_gram1685_run8_eq (run_from_eq row17503Orientation.signs 8 56 0x95a891a4918395439052a98093a8928595439052a94195a893a8928591a4a94182a0a98091a4918395439052a98093a8a285928595439052a94182a0a98093a8a2859285918395439052a94182a093a8a285928591839543a94182a093a8a2859183a94182a093a8a2859183a94182a093a8a28591839381a94182a0a2859084 box17503_12_gram1685_run16_eq (run_from_eq row17503Orientation.signs 8 48 0x95a891a4918395439052a98093a8928595439052a94195a893a8928591a4a94182a0a98091a4918395439052a98093a8a285928595439052a94182a0a98093a8a2859285918395439052a94182a093a8a285928591839543a94182a093a8a2859183a94182a093a8a2859183a94182a0 box17503_12_gram1685_run24_eq (run_from_eq row17503Orientation.signs 8 40 0x95a891a4918395439052a98093a8928595439052a94195a893a8928591a4a94182a0a98091a4918395439052a98093a8a285928595439052a94182a0a98093a8a2859285918395439052a94182a093a8a285928591839543a94182a093a8a285 box17503_12_gram1685_run32_eq (run_from_eq row17503Orientation.signs 8 32 0x95a891a4918395439052a98093a8928595439052a94195a893a8928591a4a94182a0a98091a4918395439052a98093a8a285928595439052a94182a0a98093a8a2859285918395439052a94182a093a8 box17503_12_gram1685_run40_eq (run_from_eq row17503Orientation.signs 8 24 0x95a891a4918395439052a98093a8928595439052a94195a893a8928591a4a94182a0a98091a4918395439052a98093a8a285928595439052a94182a0a98093a8 box17503_12_gram1685_run48_eq (run_from_eq row17503Orientation.signs 8 16 0x95a891a4918395439052a98093a8928595439052a94195a893a8928591a4a94182a0a98091a4918395439052a98093a8 box17503_12_gram1685_run56_eq (run_from_eq row17503Orientation.signs 8 8 0x95a891a4918395439052a98093a8928595439052a94195a893a8928591a4a941 box17503_12_gram1685_run64_eq (box17503_12_gram1685_run72_eq)))))))))

private def box17503_12_gram1685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1685_run72 0 0 1 10 (131456694272336) false).map Grid.toRows)
private def box17503_12_gram1685_left : Option (Grid 11) := box17503_12_gram1685_leftRows.map Grid.ofRows
private theorem box17503_12_gram1685_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1685_run72 0 0 1 10 (131456694272336) false = box17503_12_gram1685_left := by decide +kernel

private def box17503_12_gram1685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1685_run72 0 0 1 10 (131456694272336) true).map Grid.toRows)
private def box17503_12_gram1685_right : Option (Grid 11) := box17503_12_gram1685_rightRows.map Grid.ofRows
private theorem box17503_12_gram1685_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1685_run72 0 0 1 10 (131456694272336) true = box17503_12_gram1685_right := by decide +kernel

private def box17503_12_gram1686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1685_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a04121a0a980a94095a851a8409891a49543905284a154a192a140a1a08121a0a980a940))).map Grid.toRows)
private def box17503_12_gram1686_run0 : Option (Grid 11) := box17503_12_gram1686_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1686_run0_eq : (box17503_12_gram1685_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a04121a0a980a94095a851a8409891a49543905284a154a192a140a1a08121a0a980a940)) = box17503_12_gram1686_run0 := by decide +kernel

private def box17503_12_gram1686_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1686_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a04121a0a980a94095a851a8409891a495439052))).map Grid.toRows)
private def box17503_12_gram1686_run8 : Option (Grid 11) := box17503_12_gram1686_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1686_run8_eq : (box17503_12_gram1686_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a04121a0a980a94095a851a8409891a495439052)) = box17503_12_gram1686_run8 := by decide +kernel

private def box17503_12_gram1686_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1686_run8.bind (run row17503Orientation.signs 6 0x905292a190a150a1a04121a0))).map Grid.toRows)
private def box17503_12_gram1686_run16 : Option (Grid 11) := box17503_12_gram1686_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1686_run16_eq : (box17503_12_gram1686_run8.bind (run row17503Orientation.signs 6 0x905292a190a150a1a04121a0)) = box17503_12_gram1686_run16 := by decide +kernel

private theorem box17503_12_gram1686_run : box17503_12_gram1685_left.bind (run row17503Orientation.signs 22 0x905292a190a150a1a04121a0a980a94095a851a8409891a49543905284a154a192a140a1a08121a0a980a940) = box17503_12_gram1686_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x905292a190a150a1a04121a0a980a94095a851a8409891a49543905284a154a192a140a1a08121a0a980a940 box17503_12_gram1686_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x905292a190a150a1a04121a0a980a94095a851a8409891a495439052 box17503_12_gram1686_run8_eq (box17503_12_gram1686_run16_eq))

def box17503_12_gram1686 : Tree 11 := .close 22 0x905292a190a150a1a04121a0a980a94095a851a8409891a49543905284a154a192a140a1a08121a0a980a940
private theorem box17503_12_gram1686_checked : box17503_12_gram1686.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1685_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1686_run (by decide +kernel)

private def box17503_12_gram1687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1685_right.bind (run row17503Orientation.signs 8 0x8094905292a18490a94095a850a8409891a490849543905284a154a140a1a08121a0a980))).map Grid.toRows)
private def box17503_12_gram1687_run0 : Option (Grid 11) := box17503_12_gram1687_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1687_run0_eq : (box17503_12_gram1685_right.bind (run row17503Orientation.signs 8 0x8094905292a18490a94095a850a8409891a490849543905284a154a140a1a08121a0a980)) = box17503_12_gram1687_run0 := by decide +kernel

private def box17503_12_gram1687_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1687_run0.bind (run row17503Orientation.signs 8 0x8094905292a18490a94095a850a8409891a49084))).map Grid.toRows)
private def box17503_12_gram1687_run8 : Option (Grid 11) := box17503_12_gram1687_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1687_run8_eq : (box17503_12_gram1687_run0.bind (run row17503Orientation.signs 8 0x8094905292a18490a94095a850a8409891a49084)) = box17503_12_gram1687_run8 := by decide +kernel

private def box17503_12_gram1687_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1687_run8.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_12_gram1687_run16 : Option (Grid 11) := box17503_12_gram1687_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1687_run16_eq : (box17503_12_gram1687_run8.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_12_gram1687_run16 := by decide +kernel

private theorem box17503_12_gram1687_run : box17503_12_gram1685_right.bind (run row17503Orientation.signs 18 0x8094905292a18490a94095a850a8409891a490849543905284a154a140a1a08121a0a980) = box17503_12_gram1687_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x8094905292a18490a94095a850a8409891a490849543905284a154a140a1a08121a0a980 box17503_12_gram1687_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x8094905292a18490a94095a850a8409891a49084 box17503_12_gram1687_run8_eq (box17503_12_gram1687_run16_eq))

def box17503_12_gram1687 : Tree 11 := .close 18 0x8094905292a18490a94095a850a8409891a490849543905284a154a140a1a08121a0a980
private theorem box17503_12_gram1687_checked : box17503_12_gram1687.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1685_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1687_run (by decide +kernel)

def box17503_12_gram1685 : Tree 11 := .split 80 0x95a891a4918395439052a98093a8928595439052a94195a893a8928591a4a94182a0a98091a4918395439052a98093a8a285928595439052a94182a0a98093a8a2859285918395439052a94182a093a8a285928591839543a94182a093a8a2859183a94182a093a8a2859183a94182a093a8a28591839381a94182a0a2859084918354a193814381408182a053a851a850a89184918384a1a3819381a0818031 1 10 (131456694272336) box17503_12_gram1686 box17503_12_gram1687
private theorem box17503_12_gram1685_checked : box17503_12_gram1685.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1683_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1685_run box17503_12_gram1685_left_eq box17503_12_gram1685_right_eq box17503_12_gram1686_checked box17503_12_gram1687_checked

def box17503_12_gram1683 : Tree 11 := .split 2 0xa25151a8 1 8 (163608991697155) box17503_12_gram1684 box17503_12_gram1685
private theorem box17503_12_gram1683_checked : box17503_12_gram1683.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1682_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1683_run box17503_12_gram1683_left_eq box17503_12_gram1683_right_eq box17503_12_gram1684_checked box17503_12_gram1685_checked

private theorem box17503_12_gram1688_run : box17503_12_gram1682_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1682_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1682_right

private def box17503_12_gram1688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1682_right 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1688_left : Option (Grid 11) := box17503_12_gram1688_leftRows.map Grid.ofRows
private theorem box17503_12_gram1688_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1682_right 0 0 1 8 (163608991697155) false = box17503_12_gram1688_left := by decide +kernel

private def box17503_12_gram1688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1682_right 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1688_right : Option (Grid 11) := box17503_12_gram1688_rightRows.map Grid.ofRows
private theorem box17503_12_gram1688_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1682_right 0 0 1 8 (163608991697155) true = box17503_12_gram1688_right := by decide +kernel

private def box17503_12_gram1689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1688_left.bind (run row17503Orientation.signs 8 0x409880949062408192856072725182a021307296a28592853285954397819381438182a0a28591849183938184a082a0a28591849183408184a082a087a175a154a14081a25175a853a851a870a887a384a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram1689_run0 : Option (Grid 11) := box17503_12_gram1689_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1689_run0_eq : (box17503_12_gram1688_left.bind (run row17503Orientation.signs 8 0x409880949062408192856072725182a021307296a28592853285954397819381438182a0a28591849183938184a082a0a28591849183408184a082a087a175a154a14081a25175a853a851a870a887a384a1a3819381a0818031)) = box17503_12_gram1689_run0 := by decide +kernel

private def box17503_12_gram1689_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1689_run0.bind (run row17503Orientation.signs 8 0x409880949062408192856072725182a021307296a28592853285954397819381438182a0a28591849183938184a082a0a28591849183408184a082a087a175a154a14081a25175a853a8))).map Grid.toRows)
private def box17503_12_gram1689_run8 : Option (Grid 11) := box17503_12_gram1689_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1689_run8_eq : (box17503_12_gram1689_run0.bind (run row17503Orientation.signs 8 0x409880949062408192856072725182a021307296a28592853285954397819381438182a0a28591849183938184a082a0a28591849183408184a082a087a175a154a14081a25175a853a8)) = box17503_12_gram1689_run8 := by decide +kernel

private def box17503_12_gram1689_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1689_run8.bind (run row17503Orientation.signs 8 0x409880949062408192856072725182a021307296a28592853285954397819381438182a0a28591849183938184a082a0a28591849183408184a0))).map Grid.toRows)
private def box17503_12_gram1689_run16 : Option (Grid 11) := box17503_12_gram1689_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1689_run16_eq : (box17503_12_gram1689_run8.bind (run row17503Orientation.signs 8 0x409880949062408192856072725182a021307296a28592853285954397819381438182a0a28591849183938184a082a0a28591849183408184a0)) = box17503_12_gram1689_run16 := by decide +kernel

private def box17503_12_gram1689_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1689_run16.bind (run row17503Orientation.signs 8 0x409880949062408192856072725182a021307296a28592853285954397819381438182a0a28591849183))).map Grid.toRows)
private def box17503_12_gram1689_run24 : Option (Grid 11) := box17503_12_gram1689_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1689_run24_eq : (box17503_12_gram1689_run16.bind (run row17503Orientation.signs 8 0x409880949062408192856072725182a021307296a28592853285954397819381438182a0a28591849183)) = box17503_12_gram1689_run24 := by decide +kernel

private def box17503_12_gram1689_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1689_run24.bind (run row17503Orientation.signs 8 0x409880949062408192856072725182a021307296a28592853285))).map Grid.toRows)
private def box17503_12_gram1689_run32 : Option (Grid 11) := box17503_12_gram1689_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1689_run32_eq : (box17503_12_gram1689_run24.bind (run row17503Orientation.signs 8 0x409880949062408192856072725182a021307296a28592853285)) = box17503_12_gram1689_run32 := by decide +kernel

private def box17503_12_gram1689_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1689_run32.bind (run row17503Orientation.signs 5 0x40988094906240819285))).map Grid.toRows)
private def box17503_12_gram1689_run40 : Option (Grid 11) := box17503_12_gram1689_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1689_run40_eq : (box17503_12_gram1689_run32.bind (run row17503Orientation.signs 5 0x40988094906240819285)) = box17503_12_gram1689_run40 := by decide +kernel

private theorem box17503_12_gram1689_run : box17503_12_gram1688_left.bind (run row17503Orientation.signs 45 0x409880949062408192856072725182a021307296a28592853285954397819381438182a0a28591849183938184a082a0a28591849183408184a082a087a175a154a14081a25175a853a851a870a887a384a1a3819381a0818031) = box17503_12_gram1689_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x409880949062408192856072725182a021307296a28592853285954397819381438182a0a28591849183938184a082a0a28591849183408184a082a087a175a154a14081a25175a853a851a870a887a384a1a3819381a0818031 box17503_12_gram1689_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x409880949062408192856072725182a021307296a28592853285954397819381438182a0a28591849183938184a082a0a28591849183408184a082a087a175a154a14081a25175a853a8 box17503_12_gram1689_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x409880949062408192856072725182a021307296a28592853285954397819381438182a0a28591849183938184a082a0a28591849183408184a0 box17503_12_gram1689_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x409880949062408192856072725182a021307296a28592853285954397819381438182a0a28591849183 box17503_12_gram1689_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x409880949062408192856072725182a021307296a28592853285 box17503_12_gram1689_run32_eq (box17503_12_gram1689_run40_eq)))))

def box17503_12_gram1689 : Tree 11 := .close 45 0x409880949062408192856072725182a021307296a28592853285954397819381438182a0a28591849183938184a082a0a28591849183408184a082a087a175a154a14081a25175a853a851a870a887a384a1a3819381a0818031
private theorem box17503_12_gram1689_checked : box17503_12_gram1689.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1688_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1689_run (by decide +kernel)

private def box17503_12_gram1690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1688_right.bind (run row17503Orientation.signs 8 0xa285918382a093a8a28582a0a285a94182a0a28582a0a285918382a0a28582a093a8a285a94182a09381a25151a8918487a3918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram1690_run0 : Option (Grid 11) := box17503_12_gram1690_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1690_run0_eq : (box17503_12_gram1688_right.bind (run row17503Orientation.signs 8 0xa285918382a093a8a28582a0a285a94182a0a28582a0a285918382a0a28582a093a8a285a94182a09381a25151a8918487a3918384a1a3819381a0818031)) = box17503_12_gram1690_run0 := by decide +kernel

private def box17503_12_gram1690_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1690_run0.bind (run row17503Orientation.signs 8 0xa285918382a093a8a28582a0a285a94182a0a28582a0a285918382a0a28582a093a8a285a94182a09381a25151a8))).map Grid.toRows)
private def box17503_12_gram1690_run8 : Option (Grid 11) := box17503_12_gram1690_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1690_run8_eq : (box17503_12_gram1690_run0.bind (run row17503Orientation.signs 8 0xa285918382a093a8a28582a0a285a94182a0a28582a0a285918382a0a28582a093a8a285a94182a09381a25151a8)) = box17503_12_gram1690_run8 := by decide +kernel

private def box17503_12_gram1690_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1690_run8.bind (run row17503Orientation.signs 8 0xa285918382a093a8a28582a0a285a94182a0a28582a0a285918382a0a285))).map Grid.toRows)
private def box17503_12_gram1690_run16 : Option (Grid 11) := box17503_12_gram1690_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1690_run16_eq : (box17503_12_gram1690_run8.bind (run row17503Orientation.signs 8 0xa285918382a093a8a28582a0a285a94182a0a28582a0a285918382a0a285)) = box17503_12_gram1690_run16 := by decide +kernel

private def box17503_12_gram1690_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1690_run16.bind (run row17503Orientation.signs 7 0xa285918382a093a8a28582a0a285))).map Grid.toRows)
private def box17503_12_gram1690_run24 : Option (Grid 11) := box17503_12_gram1690_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1690_run24_eq : (box17503_12_gram1690_run16.bind (run row17503Orientation.signs 7 0xa285918382a093a8a28582a0a285)) = box17503_12_gram1690_run24 := by decide +kernel

private theorem box17503_12_gram1690_run : box17503_12_gram1688_right.bind (run row17503Orientation.signs 31 0xa285918382a093a8a28582a0a285a94182a0a28582a0a285918382a0a28582a093a8a285a94182a09381a25151a8918487a3918384a1a3819381a0818031) = box17503_12_gram1690_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa285918382a093a8a28582a0a285a94182a0a28582a0a285918382a0a28582a093a8a285a94182a09381a25151a8918487a3918384a1a3819381a0818031 box17503_12_gram1690_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa285918382a093a8a28582a0a285a94182a0a28582a0a285918382a0a28582a093a8a285a94182a09381a25151a8 box17503_12_gram1690_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa285918382a093a8a28582a0a285a94182a0a28582a0a285918382a0a285 box17503_12_gram1690_run16_eq (box17503_12_gram1690_run24_eq)))

private def box17503_12_gram1690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1690_run24 0 0 8 10 (-32039551703678) false).map Grid.toRows)
private def box17503_12_gram1690_left : Option (Grid 11) := box17503_12_gram1690_leftRows.map Grid.ofRows
private theorem box17503_12_gram1690_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1690_run24 0 0 8 10 (-32039551703678) false = box17503_12_gram1690_left := by decide +kernel

private def box17503_12_gram1690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1690_run24 0 0 8 10 (-32039551703678) true).map Grid.toRows)
private def box17503_12_gram1690_right : Option (Grid 11) := box17503_12_gram1690_rightRows.map Grid.ofRows
private theorem box17503_12_gram1690_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1690_run24 0 0 8 10 (-32039551703678) true = box17503_12_gram1690_right := by decide +kernel

private def box17503_12_gram1691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1690_left.bind (run row17503Orientation.signs 8 0xa8408410409890529285954354a14381408182a095a893a853a851a850a8a28584a1a381a081a94182a0))).map Grid.toRows)
private def box17503_12_gram1691_run0 : Option (Grid 11) := box17503_12_gram1691_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1691_run0_eq : (box17503_12_gram1690_left.bind (run row17503Orientation.signs 8 0xa8408410409890529285954354a14381408182a095a893a853a851a850a8a28584a1a381a081a94182a0)) = box17503_12_gram1691_run0 := by decide +kernel

private def box17503_12_gram1691_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1691_run0.bind (run row17503Orientation.signs 8 0xa8408410409890529285954354a14381408182a095a893a853a8))).map Grid.toRows)
private def box17503_12_gram1691_run8 : Option (Grid 11) := box17503_12_gram1691_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1691_run8_eq : (box17503_12_gram1691_run0.bind (run row17503Orientation.signs 8 0xa8408410409890529285954354a14381408182a095a893a853a8)) = box17503_12_gram1691_run8 := by decide +kernel

private def box17503_12_gram1691_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1691_run8.bind (run row17503Orientation.signs 5 0xa8408410409890529285))).map Grid.toRows)
private def box17503_12_gram1691_run16 : Option (Grid 11) := box17503_12_gram1691_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1691_run16_eq : (box17503_12_gram1691_run8.bind (run row17503Orientation.signs 5 0xa8408410409890529285)) = box17503_12_gram1691_run16 := by decide +kernel

private theorem box17503_12_gram1691_run : box17503_12_gram1690_left.bind (run row17503Orientation.signs 21 0xa8408410409890529285954354a14381408182a095a893a853a851a850a8a28584a1a381a081a94182a0) = box17503_12_gram1691_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa8408410409890529285954354a14381408182a095a893a853a851a850a8a28584a1a381a081a94182a0 box17503_12_gram1691_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa8408410409890529285954354a14381408182a095a893a853a8 box17503_12_gram1691_run8_eq (box17503_12_gram1691_run16_eq))

def box17503_12_gram1691 : Tree 11 := .close 21 0xa8408410409890529285954354a14381408182a095a893a853a851a850a8a28584a1a381a081a94182a0
private theorem box17503_12_gram1691_checked : box17503_12_gram1691.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1690_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1691_run (by decide +kernel)

private def box17503_12_gram1692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1690_right.bind (run row17503Orientation.signs 8 0x84104098906292a8a2856072a941729692859183954354a197814381408182a093a853a851a870a8a285918487a184a1a381a081a94182a0))).map Grid.toRows)
private def box17503_12_gram1692_run0 : Option (Grid 11) := box17503_12_gram1692_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1692_run0_eq : (box17503_12_gram1690_right.bind (run row17503Orientation.signs 8 0x84104098906292a8a2856072a941729692859183954354a197814381408182a093a853a851a870a8a285918487a184a1a381a081a94182a0)) = box17503_12_gram1692_run0 := by decide +kernel

private def box17503_12_gram1692_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1692_run0.bind (run row17503Orientation.signs 8 0x84104098906292a8a2856072a941729692859183954354a197814381408182a093a853a851a870a8))).map Grid.toRows)
private def box17503_12_gram1692_run8 : Option (Grid 11) := box17503_12_gram1692_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1692_run8_eq : (box17503_12_gram1692_run0.bind (run row17503Orientation.signs 8 0x84104098906292a8a2856072a941729692859183954354a197814381408182a093a853a851a870a8)) = box17503_12_gram1692_run8 := by decide +kernel

private def box17503_12_gram1692_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1692_run8.bind (run row17503Orientation.signs 8 0x84104098906292a8a2856072a941729692859183954354a1))).map Grid.toRows)
private def box17503_12_gram1692_run16 : Option (Grid 11) := box17503_12_gram1692_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1692_run16_eq : (box17503_12_gram1692_run8.bind (run row17503Orientation.signs 8 0x84104098906292a8a2856072a941729692859183954354a1)) = box17503_12_gram1692_run16 := by decide +kernel

private def box17503_12_gram1692_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1692_run16.bind (run row17503Orientation.signs 4 0x84104098906292a8))).map Grid.toRows)
private def box17503_12_gram1692_run24 : Option (Grid 11) := box17503_12_gram1692_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1692_run24_eq : (box17503_12_gram1692_run16.bind (run row17503Orientation.signs 4 0x84104098906292a8)) = box17503_12_gram1692_run24 := by decide +kernel

private theorem box17503_12_gram1692_run : box17503_12_gram1690_right.bind (run row17503Orientation.signs 28 0x84104098906292a8a2856072a941729692859183954354a197814381408182a093a853a851a870a8a285918487a184a1a381a081a94182a0) = box17503_12_gram1692_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x84104098906292a8a2856072a941729692859183954354a197814381408182a093a853a851a870a8a285918487a184a1a381a081a94182a0 box17503_12_gram1692_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x84104098906292a8a2856072a941729692859183954354a197814381408182a093a853a851a870a8 box17503_12_gram1692_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x84104098906292a8a2856072a941729692859183954354a1 box17503_12_gram1692_run16_eq (box17503_12_gram1692_run24_eq)))

def box17503_12_gram1692 : Tree 11 := .close 28 0x84104098906292a8a2856072a941729692859183954354a197814381408182a093a853a851a870a8a285918487a184a1a381a081a94182a0
private theorem box17503_12_gram1692_checked : box17503_12_gram1692.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1690_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1692_run (by decide +kernel)

def box17503_12_gram1690 : Tree 11 := .split 31 0xa285918382a093a8a28582a0a285a94182a0a28582a0a285918382a0a28582a093a8a285a94182a09381a25151a8918487a3918384a1a3819381a0818031 8 10 (-32039551703678) box17503_12_gram1691 box17503_12_gram1692
private theorem box17503_12_gram1690_checked : box17503_12_gram1690.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1688_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1690_run box17503_12_gram1690_left_eq box17503_12_gram1690_right_eq box17503_12_gram1691_checked box17503_12_gram1692_checked

def box17503_12_gram1688 : Tree 11 := .split 0 0x0 1 8 (163608991697155) box17503_12_gram1689 box17503_12_gram1690
private theorem box17503_12_gram1688_checked : box17503_12_gram1688.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1682_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1688_run box17503_12_gram1688_left_eq box17503_12_gram1688_right_eq box17503_12_gram1689_checked box17503_12_gram1690_checked

def box17503_12_gram1682 : Tree 11 := .split 3 0x904140a1a081 8 10 (-38253123114219) box17503_12_gram1683 box17503_12_gram1688
private theorem box17503_12_gram1682_checked : box17503_12_gram1682.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1681_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1682_run box17503_12_gram1682_left_eq box17503_12_gram1682_right_eq box17503_12_gram1683_checked box17503_12_gram1688_checked

private def box17503_12_gram1693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1681_right.bind (run row17503Orientation.signs 4 0x90319183938191a4))).map Grid.toRows)
private def box17503_12_gram1693_run0 : Option (Grid 11) := box17503_12_gram1693_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1693_run0_eq : (box17503_12_gram1681_right.bind (run row17503Orientation.signs 4 0x90319183938191a4)) = box17503_12_gram1693_run0 := by decide +kernel

private theorem box17503_12_gram1693_run : box17503_12_gram1681_right.bind (run row17503Orientation.signs 4 0x90319183938191a4) = box17503_12_gram1693_run0 :=
  box17503_12_gram1693_run0_eq

private def box17503_12_gram1693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1693_run0 0 0 8 10 (-38253123114219) false).map Grid.toRows)
private def box17503_12_gram1693_left : Option (Grid 11) := box17503_12_gram1693_leftRows.map Grid.ofRows
private theorem box17503_12_gram1693_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1693_run0 0 0 8 10 (-38253123114219) false = box17503_12_gram1693_left := by decide +kernel

private def box17503_12_gram1693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1693_run0 0 0 8 10 (-38253123114219) true).map Grid.toRows)
private def box17503_12_gram1693_right : Option (Grid 11) := box17503_12_gram1693_rightRows.map Grid.ofRows
private theorem box17503_12_gram1693_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1693_run0 0 0 8 10 (-38253123114219) true = box17503_12_gram1693_right := by decide +kernel

private def box17503_12_gram1694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1693_left.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_12_gram1694_run0 : Option (Grid 11) := box17503_12_gram1694_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1694_run0_eq : (box17503_12_gram1693_left.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_12_gram1694_run0 := by decide +kernel

private theorem box17503_12_gram1694_run : box17503_12_gram1693_left.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_12_gram1694_run0 :=
  box17503_12_gram1694_run0_eq

private def box17503_12_gram1694_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1694_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1694_left : Option (Grid 11) := box17503_12_gram1694_leftRows.map Grid.ofRows
private theorem box17503_12_gram1694_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1694_run0 0 0 1 8 (163608991697155) false = box17503_12_gram1694_left := by decide +kernel

private def box17503_12_gram1694_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1694_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1694_right : Option (Grid 11) := box17503_12_gram1694_rightRows.map Grid.ofRows
private theorem box17503_12_gram1694_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1694_run0 0 0 1 8 (163608991697155) true = box17503_12_gram1694_right := by decide +kernel

private def box17503_12_gram1695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1694_left.bind (run row17503Orientation.signs 8 0x421021a9a2984098928591a4a94395439052438182a042a08490a9804098a2859285905282a0a28592859543908182a0a28582a0a28554a1a98193814381408182a053a851a850a891849084918384a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram1695_run0 : Option (Grid 11) := box17503_12_gram1695_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1695_run0_eq : (box17503_12_gram1694_left.bind (run row17503Orientation.signs 8 0x421021a9a2984098928591a4a94395439052438182a042a08490a9804098a2859285905282a0a28592859543908182a0a28582a0a28554a1a98193814381408182a053a851a850a891849084918384a140a1a3819381a0818031)) = box17503_12_gram1695_run0 := by decide +kernel

private def box17503_12_gram1695_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1695_run0.bind (run row17503Orientation.signs 8 0x421021a9a2984098928591a4a94395439052438182a042a08490a9804098a2859285905282a0a28592859543908182a0a28582a0a28554a1a98193814381408182a053a851a850a89184))).map Grid.toRows)
private def box17503_12_gram1695_run8 : Option (Grid 11) := box17503_12_gram1695_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1695_run8_eq : (box17503_12_gram1695_run0.bind (run row17503Orientation.signs 8 0x421021a9a2984098928591a4a94395439052438182a042a08490a9804098a2859285905282a0a28592859543908182a0a28582a0a28554a1a98193814381408182a053a851a850a89184)) = box17503_12_gram1695_run8 := by decide +kernel

private def box17503_12_gram1695_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1695_run8.bind (run row17503Orientation.signs 8 0x421021a9a2984098928591a4a94395439052438182a042a08490a9804098a2859285905282a0a28592859543908182a0a28582a0a28554a1a981))).map Grid.toRows)
private def box17503_12_gram1695_run16 : Option (Grid 11) := box17503_12_gram1695_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1695_run16_eq : (box17503_12_gram1695_run8.bind (run row17503Orientation.signs 8 0x421021a9a2984098928591a4a94395439052438182a042a08490a9804098a2859285905282a0a28592859543908182a0a28582a0a28554a1a981)) = box17503_12_gram1695_run16 := by decide +kernel

private def box17503_12_gram1695_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1695_run16.bind (run row17503Orientation.signs 8 0x421021a9a2984098928591a4a94395439052438182a042a08490a9804098a2859285905282a0a2859285))).map Grid.toRows)
private def box17503_12_gram1695_run24 : Option (Grid 11) := box17503_12_gram1695_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1695_run24_eq : (box17503_12_gram1695_run16.bind (run row17503Orientation.signs 8 0x421021a9a2984098928591a4a94395439052438182a042a08490a9804098a2859285905282a0a2859285)) = box17503_12_gram1695_run24 := by decide +kernel

private def box17503_12_gram1695_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1695_run24.bind (run row17503Orientation.signs 8 0x421021a9a2984098928591a4a94395439052438182a042a08490))).map Grid.toRows)
private def box17503_12_gram1695_run32 : Option (Grid 11) := box17503_12_gram1695_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1695_run32_eq : (box17503_12_gram1695_run24.bind (run row17503Orientation.signs 8 0x421021a9a2984098928591a4a94395439052438182a042a08490)) = box17503_12_gram1695_run32 := by decide +kernel

private def box17503_12_gram1695_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1695_run32.bind (run row17503Orientation.signs 5 0x421021a9a29840989285))).map Grid.toRows)
private def box17503_12_gram1695_run40 : Option (Grid 11) := box17503_12_gram1695_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1695_run40_eq : (box17503_12_gram1695_run32.bind (run row17503Orientation.signs 5 0x421021a9a29840989285)) = box17503_12_gram1695_run40 := by decide +kernel

private theorem box17503_12_gram1695_run : box17503_12_gram1694_left.bind (run row17503Orientation.signs 45 0x421021a9a2984098928591a4a94395439052438182a042a08490a9804098a2859285905282a0a28592859543908182a0a28582a0a28554a1a98193814381408182a053a851a850a891849084918384a140a1a3819381a0818031) = box17503_12_gram1695_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x421021a9a2984098928591a4a94395439052438182a042a08490a9804098a2859285905282a0a28592859543908182a0a28582a0a28554a1a98193814381408182a053a851a850a891849084918384a140a1a3819381a0818031 box17503_12_gram1695_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x421021a9a2984098928591a4a94395439052438182a042a08490a9804098a2859285905282a0a28592859543908182a0a28582a0a28554a1a98193814381408182a053a851a850a89184 box17503_12_gram1695_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x421021a9a2984098928591a4a94395439052438182a042a08490a9804098a2859285905282a0a28592859543908182a0a28582a0a28554a1a981 box17503_12_gram1695_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x421021a9a2984098928591a4a94395439052438182a042a08490a9804098a2859285905282a0a2859285 box17503_12_gram1695_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x421021a9a2984098928591a4a94395439052438182a042a08490 box17503_12_gram1695_run32_eq (box17503_12_gram1695_run40_eq)))))

def box17503_12_gram1695 : Tree 11 := .close 45 0x421021a9a2984098928591a4a94395439052438182a042a08490a9804098a2859285905282a0a28592859543908182a0a28582a0a28554a1a98193814381408182a053a851a850a891849084918384a140a1a3819381a0818031
private theorem box17503_12_gram1695_checked : box17503_12_gram1695.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1694_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1695_run (by decide +kernel)

private def box17503_12_gram1696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1694_right.bind (run row17503Orientation.signs 8 0x5420421021a950a8a2984098928591a4a9439543905240a14381a04121a08490a9804098a285928595439043905282a093a8a2859285a943954382a093a8a285a943a94182a093a8a2859183a94182a093a8a28591839381a94182a0a285918354a193814381408182a053a851a850a89184918384a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram1696_run0 : Option (Grid 11) := box17503_12_gram1696_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1696_run0_eq : (box17503_12_gram1694_right.bind (run row17503Orientation.signs 8 0x5420421021a950a8a2984098928591a4a9439543905240a14381a04121a08490a9804098a285928595439043905282a093a8a2859285a943954382a093a8a285a943a94182a093a8a2859183a94182a093a8a28591839381a94182a0a285918354a193814381408182a053a851a850a89184918384a1a381a0818031)) = box17503_12_gram1696_run0 := by decide +kernel

private def box17503_12_gram1696_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1696_run0.bind (run row17503Orientation.signs 8 0x5420421021a950a8a2984098928591a4a9439543905240a14381a04121a08490a9804098a285928595439043905282a093a8a2859285a943954382a093a8a285a943a94182a093a8a2859183a94182a093a8a28591839381a94182a0a285918354a193814381408182a053a8))).map Grid.toRows)
private def box17503_12_gram1696_run8 : Option (Grid 11) := box17503_12_gram1696_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1696_run8_eq : (box17503_12_gram1696_run0.bind (run row17503Orientation.signs 8 0x5420421021a950a8a2984098928591a4a9439543905240a14381a04121a08490a9804098a285928595439043905282a093a8a2859285a943954382a093a8a285a943a94182a093a8a2859183a94182a093a8a28591839381a94182a0a285918354a193814381408182a053a8)) = box17503_12_gram1696_run8 := by decide +kernel

private def box17503_12_gram1696_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1696_run8.bind (run row17503Orientation.signs 8 0x5420421021a950a8a2984098928591a4a9439543905240a14381a04121a08490a9804098a285928595439043905282a093a8a2859285a943954382a093a8a285a943a94182a093a8a2859183a94182a093a8a28591839381a94182a0))).map Grid.toRows)
private def box17503_12_gram1696_run16 : Option (Grid 11) := box17503_12_gram1696_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1696_run16_eq : (box17503_12_gram1696_run8.bind (run row17503Orientation.signs 8 0x5420421021a950a8a2984098928591a4a9439543905240a14381a04121a08490a9804098a285928595439043905282a093a8a2859285a943954382a093a8a285a943a94182a093a8a2859183a94182a093a8a28591839381a94182a0)) = box17503_12_gram1696_run16 := by decide +kernel

private def box17503_12_gram1696_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1696_run16.bind (run row17503Orientation.signs 8 0x5420421021a950a8a2984098928591a4a9439543905240a14381a04121a08490a9804098a285928595439043905282a093a8a2859285a943954382a093a8a285a943a94182a093a8a2859183))).map Grid.toRows)
private def box17503_12_gram1696_run24 : Option (Grid 11) := box17503_12_gram1696_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1696_run24_eq : (box17503_12_gram1696_run16.bind (run row17503Orientation.signs 8 0x5420421021a950a8a2984098928591a4a9439543905240a14381a04121a08490a9804098a285928595439043905282a093a8a2859285a943954382a093a8a285a943a94182a093a8a2859183)) = box17503_12_gram1696_run24 := by decide +kernel

private def box17503_12_gram1696_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1696_run24.bind (run row17503Orientation.signs 8 0x5420421021a950a8a2984098928591a4a9439543905240a14381a04121a08490a9804098a285928595439043905282a093a8a2859285a943954382a0))).map Grid.toRows)
private def box17503_12_gram1696_run32 : Option (Grid 11) := box17503_12_gram1696_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1696_run32_eq : (box17503_12_gram1696_run24.bind (run row17503Orientation.signs 8 0x5420421021a950a8a2984098928591a4a9439543905240a14381a04121a08490a9804098a285928595439043905282a093a8a2859285a943954382a0)) = box17503_12_gram1696_run32 := by decide +kernel

private def box17503_12_gram1696_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1696_run32.bind (run row17503Orientation.signs 8 0x5420421021a950a8a2984098928591a4a9439543905240a14381a04121a08490a9804098a285928595439043))).map Grid.toRows)
private def box17503_12_gram1696_run40 : Option (Grid 11) := box17503_12_gram1696_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1696_run40_eq : (box17503_12_gram1696_run32.bind (run row17503Orientation.signs 8 0x5420421021a950a8a2984098928591a4a9439543905240a14381a04121a08490a9804098a285928595439043)) = box17503_12_gram1696_run40 := by decide +kernel

private def box17503_12_gram1696_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1696_run40.bind (run row17503Orientation.signs 8 0x5420421021a950a8a2984098928591a4a9439543905240a14381a041))).map Grid.toRows)
private def box17503_12_gram1696_run48 : Option (Grid 11) := box17503_12_gram1696_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1696_run48_eq : (box17503_12_gram1696_run40.bind (run row17503Orientation.signs 8 0x5420421021a950a8a2984098928591a4a9439543905240a14381a041)) = box17503_12_gram1696_run48 := by decide +kernel

private def box17503_12_gram1696_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1696_run48.bind (run row17503Orientation.signs 6 0x5420421021a950a8a2984098))).map Grid.toRows)
private def box17503_12_gram1696_run56 : Option (Grid 11) := box17503_12_gram1696_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1696_run56_eq : (box17503_12_gram1696_run48.bind (run row17503Orientation.signs 6 0x5420421021a950a8a2984098)) = box17503_12_gram1696_run56 := by decide +kernel

private theorem box17503_12_gram1696_run : box17503_12_gram1694_right.bind (run row17503Orientation.signs 62 0x5420421021a950a8a2984098928591a4a9439543905240a14381a04121a08490a9804098a285928595439043905282a093a8a2859285a943954382a093a8a285a943a94182a093a8a2859183a94182a093a8a28591839381a94182a0a285918354a193814381408182a053a851a850a89184918384a1a381a0818031) = box17503_12_gram1696_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0x5420421021a950a8a2984098928591a4a9439543905240a14381a04121a08490a9804098a285928595439043905282a093a8a2859285a943954382a093a8a285a943a94182a093a8a2859183a94182a093a8a28591839381a94182a0a285918354a193814381408182a053a851a850a89184918384a1a381a0818031 box17503_12_gram1696_run0_eq (run_from_eq row17503Orientation.signs 8 46 0x5420421021a950a8a2984098928591a4a9439543905240a14381a04121a08490a9804098a285928595439043905282a093a8a2859285a943954382a093a8a285a943a94182a093a8a2859183a94182a093a8a28591839381a94182a0a285918354a193814381408182a053a8 box17503_12_gram1696_run8_eq (run_from_eq row17503Orientation.signs 8 38 0x5420421021a950a8a2984098928591a4a9439543905240a14381a04121a08490a9804098a285928595439043905282a093a8a2859285a943954382a093a8a285a943a94182a093a8a2859183a94182a093a8a28591839381a94182a0 box17503_12_gram1696_run16_eq (run_from_eq row17503Orientation.signs 8 30 0x5420421021a950a8a2984098928591a4a9439543905240a14381a04121a08490a9804098a285928595439043905282a093a8a2859285a943954382a093a8a285a943a94182a093a8a2859183 box17503_12_gram1696_run24_eq (run_from_eq row17503Orientation.signs 8 22 0x5420421021a950a8a2984098928591a4a9439543905240a14381a04121a08490a9804098a285928595439043905282a093a8a2859285a943954382a0 box17503_12_gram1696_run32_eq (run_from_eq row17503Orientation.signs 8 14 0x5420421021a950a8a2984098928591a4a9439543905240a14381a04121a08490a9804098a285928595439043 box17503_12_gram1696_run40_eq (run_from_eq row17503Orientation.signs 8 6 0x5420421021a950a8a2984098928591a4a9439543905240a14381a041 box17503_12_gram1696_run48_eq (box17503_12_gram1696_run56_eq)))))))

def box17503_12_gram1696 : Tree 11 := .close 62 0x5420421021a950a8a2984098928591a4a9439543905240a14381a04121a08490a9804098a285928595439043905282a093a8a2859285a943954382a093a8a285a943a94182a093a8a2859183a94182a093a8a28591839381a94182a0a285918354a193814381408182a053a851a850a89184918384a1a381a0818031
private theorem box17503_12_gram1696_checked : box17503_12_gram1696.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1694_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1696_run (by decide +kernel)

def box17503_12_gram1694 : Tree 11 := .split 2 0xa25151a8 1 8 (163608991697155) box17503_12_gram1695 box17503_12_gram1696
private theorem box17503_12_gram1694_checked : box17503_12_gram1694.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1693_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1694_run box17503_12_gram1694_left_eq box17503_12_gram1694_right_eq box17503_12_gram1695_checked box17503_12_gram1696_checked

private theorem box17503_12_gram1697_run : box17503_12_gram1693_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1693_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1693_right

private def box17503_12_gram1697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1693_right 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1697_left : Option (Grid 11) := box17503_12_gram1697_leftRows.map Grid.ofRows
private theorem box17503_12_gram1697_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1693_right 0 0 1 8 (163608991697155) false = box17503_12_gram1697_left := by decide +kernel

private def box17503_12_gram1697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1693_right 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1697_right : Option (Grid 11) := box17503_12_gram1697_rightRows.map Grid.ofRows
private theorem box17503_12_gram1697_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1693_right 0 0 1 8 (163608991697155) true = box17503_12_gram1697_right := by decide +kernel

private def box17503_12_gram1698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1697_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285938182a04381a25153a851a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram1698_run0 : Option (Grid 11) := box17503_12_gram1698_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1698_run0_eq : (box17503_12_gram1697_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285938182a04381a25153a851a8918484a1a381a0818031)) = box17503_12_gram1698_run0 := by decide +kernel

private def box17503_12_gram1698_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1698_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285938182a04381))).map Grid.toRows)
private def box17503_12_gram1698_run8 : Option (Grid 11) := box17503_12_gram1698_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1698_run8_eq : (box17503_12_gram1698_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285938182a04381)) = box17503_12_gram1698_run8 := by decide +kernel

private def box17503_12_gram1698_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1698_run8.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_12_gram1698_run16 : Option (Grid 11) := box17503_12_gram1698_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1698_run16_eq : (box17503_12_gram1698_run8.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_12_gram1698_run16 := by decide +kernel

private theorem box17503_12_gram1698_run : box17503_12_gram1697_left.bind (run row17503Orientation.signs 22 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285938182a04381a25153a851a8918484a1a381a0818031) = box17503_12_gram1698_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285938182a04381a25153a851a8918484a1a381a0818031 box17503_12_gram1698_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285938182a04381 box17503_12_gram1698_run8_eq (box17503_12_gram1698_run16_eq))

private def box17503_12_gram1698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1698_run16 0 0 1 10 (143883837093418) false).map Grid.toRows)
private def box17503_12_gram1698_left : Option (Grid 11) := box17503_12_gram1698_leftRows.map Grid.ofRows
private theorem box17503_12_gram1698_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1698_run16 0 0 1 10 (143883837093418) false = box17503_12_gram1698_left := by decide +kernel

private def box17503_12_gram1698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1698_run16 0 0 1 10 (143883837093418) true).map Grid.toRows)
private def box17503_12_gram1698_right : Option (Grid 11) := box17503_12_gram1698_rightRows.map Grid.ofRows
private theorem box17503_12_gram1698_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1698_run16 0 0 1 10 (143883837093418) true = box17503_12_gram1698_right := by decide +kernel

private def box17503_12_gram1699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1698_left.bind (run row17503Orientation.signs 8 0x40988094905292859543958254a19381438182a053a851a850a8a28592859184954384a154a140a1a381a08182a0))).map Grid.toRows)
private def box17503_12_gram1699_run0 : Option (Grid 11) := box17503_12_gram1699_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1699_run0_eq : (box17503_12_gram1698_left.bind (run row17503Orientation.signs 8 0x40988094905292859543958254a19381438182a053a851a850a8a28592859184954384a154a140a1a381a08182a0)) = box17503_12_gram1699_run0 := by decide +kernel

private def box17503_12_gram1699_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1699_run0.bind (run row17503Orientation.signs 8 0x40988094905292859543958254a19381438182a053a851a850a8a2859285))).map Grid.toRows)
private def box17503_12_gram1699_run8 : Option (Grid 11) := box17503_12_gram1699_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1699_run8_eq : (box17503_12_gram1699_run0.bind (run row17503Orientation.signs 8 0x40988094905292859543958254a19381438182a053a851a850a8a2859285)) = box17503_12_gram1699_run8 := by decide +kernel

private def box17503_12_gram1699_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1699_run8.bind (run row17503Orientation.signs 7 0x40988094905292859543958254a1))).map Grid.toRows)
private def box17503_12_gram1699_run16 : Option (Grid 11) := box17503_12_gram1699_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1699_run16_eq : (box17503_12_gram1699_run8.bind (run row17503Orientation.signs 7 0x40988094905292859543958254a1)) = box17503_12_gram1699_run16 := by decide +kernel

private theorem box17503_12_gram1699_run : box17503_12_gram1698_left.bind (run row17503Orientation.signs 23 0x40988094905292859543958254a19381438182a053a851a850a8a28592859184954384a154a140a1a381a08182a0) = box17503_12_gram1699_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x40988094905292859543958254a19381438182a053a851a850a8a28592859184954384a154a140a1a381a08182a0 box17503_12_gram1699_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x40988094905292859543958254a19381438182a053a851a850a8a2859285 box17503_12_gram1699_run8_eq (box17503_12_gram1699_run16_eq))

def box17503_12_gram1699 : Tree 11 := .close 23 0x40988094905292859543958254a19381438182a053a851a850a8a28592859184954384a154a140a1a381a08182a0
private theorem box17503_12_gram1699_checked : box17503_12_gram1699.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1698_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1699_run (by decide +kernel)

private def box17503_12_gram1700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1698_right.bind (run row17503Orientation.signs 8 0x8094905292859543958254a1438182a093a853a851a850a8a2859285954384a154a140a1a981a381a08182a0))).map Grid.toRows)
private def box17503_12_gram1700_run0 : Option (Grid 11) := box17503_12_gram1700_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1700_run0_eq : (box17503_12_gram1698_right.bind (run row17503Orientation.signs 8 0x8094905292859543958254a1438182a093a853a851a850a8a2859285954384a154a140a1a981a381a08182a0)) = box17503_12_gram1700_run0 := by decide +kernel

private def box17503_12_gram1700_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1700_run0.bind (run row17503Orientation.signs 8 0x8094905292859543958254a1438182a093a853a851a850a8a2859285))).map Grid.toRows)
private def box17503_12_gram1700_run8 : Option (Grid 11) := box17503_12_gram1700_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1700_run8_eq : (box17503_12_gram1700_run0.bind (run row17503Orientation.signs 8 0x8094905292859543958254a1438182a093a853a851a850a8a2859285)) = box17503_12_gram1700_run8 := by decide +kernel

private def box17503_12_gram1700_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1700_run8.bind (run row17503Orientation.signs 6 0x8094905292859543958254a1))).map Grid.toRows)
private def box17503_12_gram1700_run16 : Option (Grid 11) := box17503_12_gram1700_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1700_run16_eq : (box17503_12_gram1700_run8.bind (run row17503Orientation.signs 6 0x8094905292859543958254a1)) = box17503_12_gram1700_run16 := by decide +kernel

private theorem box17503_12_gram1700_run : box17503_12_gram1698_right.bind (run row17503Orientation.signs 22 0x8094905292859543958254a1438182a093a853a851a850a8a2859285954384a154a140a1a981a381a08182a0) = box17503_12_gram1700_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x8094905292859543958254a1438182a093a853a851a850a8a2859285954384a154a140a1a981a381a08182a0 box17503_12_gram1700_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x8094905292859543958254a1438182a093a853a851a850a8a2859285 box17503_12_gram1700_run8_eq (box17503_12_gram1700_run16_eq))

def box17503_12_gram1700 : Tree 11 := .close 22 0x8094905292859543958254a1438182a093a853a851a850a8a2859285954384a154a140a1a981a381a08182a0
private theorem box17503_12_gram1700_checked : box17503_12_gram1700.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1698_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1700_run (by decide +kernel)

def box17503_12_gram1698 : Tree 11 := .split 22 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285938182a04381a25153a851a8918484a1a381a0818031 1 10 (143883837093418) box17503_12_gram1699 box17503_12_gram1700
private theorem box17503_12_gram1698_checked : box17503_12_gram1698.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1697_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1698_run box17503_12_gram1698_left_eq box17503_12_gram1698_right_eq box17503_12_gram1699_checked box17503_12_gram1700_checked

private def box17503_12_gram1701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1697_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285918382a093a8a251a94151a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram1701_run0 : Option (Grid 11) := box17503_12_gram1701_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1701_run0_eq : (box17503_12_gram1697_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285918382a093a8a251a94151a89184918384a1a3819381a0818031)) = box17503_12_gram1701_run0 := by decide +kernel

private def box17503_12_gram1701_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1701_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285918382a093a8a251a941))).map Grid.toRows)
private def box17503_12_gram1701_run8 : Option (Grid 11) := box17503_12_gram1701_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1701_run8_eq : (box17503_12_gram1701_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285918382a093a8a251a941)) = box17503_12_gram1701_run8 := by decide +kernel

private def box17503_12_gram1701_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1701_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_12_gram1701_run16 : Option (Grid 11) := box17503_12_gram1701_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1701_run16_eq : (box17503_12_gram1701_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0)) = box17503_12_gram1701_run16 := by decide +kernel

private theorem box17503_12_gram1701_run : box17503_12_gram1697_right.bind (run row17503Orientation.signs 24 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285918382a093a8a251a94151a89184918384a1a3819381a0818031) = box17503_12_gram1701_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285918382a093a8a251a94151a89184918384a1a3819381a0818031 box17503_12_gram1701_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285918382a093a8a251a941 box17503_12_gram1701_run8_eq (box17503_12_gram1701_run16_eq))

private def box17503_12_gram1701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1701_run16 0 0 1 10 (143883837093418) false).map Grid.toRows)
private def box17503_12_gram1701_left : Option (Grid 11) := box17503_12_gram1701_leftRows.map Grid.ofRows
private theorem box17503_12_gram1701_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1701_run16 0 0 1 10 (143883837093418) false = box17503_12_gram1701_left := by decide +kernel

private def box17503_12_gram1701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1701_run16 0 0 1 10 (143883837093418) true).map Grid.toRows)
private def box17503_12_gram1701_right : Option (Grid 11) := box17503_12_gram1701_rightRows.map Grid.ofRows
private theorem box17503_12_gram1701_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1701_run16 0 0 1 10 (143883837093418) true = box17503_12_gram1701_right := by decide +kernel

private def box17503_12_gram1702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1701_left.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a94040989285905282a090a8a2859285954354a1438182a093a853a851a850a8a285918484a140a1a381a081a94182a0))).map Grid.toRows)
private def box17503_12_gram1702_run0 : Option (Grid 11) := box17503_12_gram1702_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1702_run0_eq : (box17503_12_gram1701_left.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a94040989285905282a090a8a2859285954354a1438182a093a853a851a850a8a285918484a140a1a381a081a94182a0)) = box17503_12_gram1702_run0 := by decide +kernel

private def box17503_12_gram1702_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1702_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a94040989285905282a090a8a2859285954354a1438182a093a853a851a850a8))).map Grid.toRows)
private def box17503_12_gram1702_run8 : Option (Grid 11) := box17503_12_gram1702_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1702_run8_eq : (box17503_12_gram1702_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a94040989285905282a090a8a2859285954354a1438182a093a853a851a850a8)) = box17503_12_gram1702_run8 := by decide +kernel

private def box17503_12_gram1702_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1702_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a94040989285905282a090a8a2859285))).map Grid.toRows)
private def box17503_12_gram1702_run16 : Option (Grid 11) := box17503_12_gram1702_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1702_run16_eq : (box17503_12_gram1702_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a94040989285905282a090a8a2859285)) = box17503_12_gram1702_run16 := by decide +kernel

private def box17503_12_gram1702_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1702_run16.bind (run row17503Orientation.signs 5 0x905290a150a1a041a980))).map Grid.toRows)
private def box17503_12_gram1702_run24 : Option (Grid 11) := box17503_12_gram1702_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1702_run24_eq : (box17503_12_gram1702_run16.bind (run row17503Orientation.signs 5 0x905290a150a1a041a980)) = box17503_12_gram1702_run24 := by decide +kernel

private theorem box17503_12_gram1702_run : box17503_12_gram1701_left.bind (run row17503Orientation.signs 29 0x905290a150a1a041a980a94040989285905282a090a8a2859285954354a1438182a093a853a851a850a8a285918484a140a1a381a081a94182a0) = box17503_12_gram1702_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x905290a150a1a041a980a94040989285905282a090a8a2859285954354a1438182a093a853a851a850a8a285918484a140a1a381a081a94182a0 box17503_12_gram1702_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x905290a150a1a041a980a94040989285905282a090a8a2859285954354a1438182a093a853a851a850a8 box17503_12_gram1702_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x905290a150a1a041a980a94040989285905282a090a8a2859285 box17503_12_gram1702_run16_eq (box17503_12_gram1702_run24_eq)))

def box17503_12_gram1702 : Tree 11 := .close 29 0x905290a150a1a041a980a94040989285905282a090a8a2859285954354a1438182a093a853a851a850a8a285918484a140a1a381a081a94182a0
private theorem box17503_12_gram1702_checked : box17503_12_gram1702.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1701_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1702_run (by decide +kernel)

private def box17503_12_gram1703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1701_right.bind (run row17503Orientation.signs 8 0x4210409821a442939052324093a832a842989285a943954354a1438182a042a093a853a851a850a8a28584a140a1a381a081a94182a0))).map Grid.toRows)
private def box17503_12_gram1703_run0 : Option (Grid 11) := box17503_12_gram1703_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1703_run0_eq : (box17503_12_gram1701_right.bind (run row17503Orientation.signs 8 0x4210409821a442939052324093a832a842989285a943954354a1438182a042a093a853a851a850a8a28584a140a1a381a081a94182a0)) = box17503_12_gram1703_run0 := by decide +kernel

private def box17503_12_gram1703_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1703_run0.bind (run row17503Orientation.signs 8 0x4210409821a442939052324093a832a842989285a943954354a1438182a042a093a853a851a8))).map Grid.toRows)
private def box17503_12_gram1703_run8 : Option (Grid 11) := box17503_12_gram1703_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1703_run8_eq : (box17503_12_gram1703_run0.bind (run row17503Orientation.signs 8 0x4210409821a442939052324093a832a842989285a943954354a1438182a042a093a853a851a8)) = box17503_12_gram1703_run8 := by decide +kernel

private def box17503_12_gram1703_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1703_run8.bind (run row17503Orientation.signs 8 0x4210409821a442939052324093a832a842989285a943))).map Grid.toRows)
private def box17503_12_gram1703_run16 : Option (Grid 11) := box17503_12_gram1703_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1703_run16_eq : (box17503_12_gram1703_run8.bind (run row17503Orientation.signs 8 0x4210409821a442939052324093a832a842989285a943)) = box17503_12_gram1703_run16 := by decide +kernel

private def box17503_12_gram1703_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1703_run16.bind (run row17503Orientation.signs 3 0x4210409821a4))).map Grid.toRows)
private def box17503_12_gram1703_run24 : Option (Grid 11) := box17503_12_gram1703_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1703_run24_eq : (box17503_12_gram1703_run16.bind (run row17503Orientation.signs 3 0x4210409821a4)) = box17503_12_gram1703_run24 := by decide +kernel

private theorem box17503_12_gram1703_run : box17503_12_gram1701_right.bind (run row17503Orientation.signs 27 0x4210409821a442939052324093a832a842989285a943954354a1438182a042a093a853a851a850a8a28584a140a1a381a081a94182a0) = box17503_12_gram1703_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x4210409821a442939052324093a832a842989285a943954354a1438182a042a093a853a851a850a8a28584a140a1a381a081a94182a0 box17503_12_gram1703_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x4210409821a442939052324093a832a842989285a943954354a1438182a042a093a853a851a8 box17503_12_gram1703_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x4210409821a442939052324093a832a842989285a943 box17503_12_gram1703_run16_eq (box17503_12_gram1703_run24_eq)))

def box17503_12_gram1703 : Tree 11 := .close 27 0x4210409821a442939052324093a832a842989285a943954354a1438182a042a093a853a851a850a8a28584a140a1a381a081a94182a0
private theorem box17503_12_gram1703_checked : box17503_12_gram1703.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1701_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1703_run (by decide +kernel)

def box17503_12_gram1701 : Tree 11 := .split 24 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285918382a093a8a251a94151a89184918384a1a3819381a0818031 1 10 (143883837093418) box17503_12_gram1702 box17503_12_gram1703
private theorem box17503_12_gram1701_checked : box17503_12_gram1701.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1697_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1701_run box17503_12_gram1701_left_eq box17503_12_gram1701_right_eq box17503_12_gram1702_checked box17503_12_gram1703_checked

def box17503_12_gram1697 : Tree 11 := .split 0 0x0 1 8 (163608991697155) box17503_12_gram1698 box17503_12_gram1701
private theorem box17503_12_gram1697_checked : box17503_12_gram1697.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1693_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1697_run box17503_12_gram1697_left_eq box17503_12_gram1697_right_eq box17503_12_gram1698_checked box17503_12_gram1701_checked

def box17503_12_gram1693 : Tree 11 := .split 4 0x90319183938191a4 8 10 (-38253123114219) box17503_12_gram1694 box17503_12_gram1697
private theorem box17503_12_gram1693_checked : box17503_12_gram1693.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1681_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1693_run box17503_12_gram1693_left_eq box17503_12_gram1693_right_eq box17503_12_gram1694_checked box17503_12_gram1697_checked

def box17503_12_gram1681 : Tree 11 := .split 2 0xa0838031 1 10 (137670265682877) box17503_12_gram1682 box17503_12_gram1693
theorem box17503_12_gram1681_checked : box17503_12_gram1681.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1680_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1681_run box17503_12_gram1681_left_eq box17503_12_gram1681_right_eq box17503_12_gram1682_checked box17503_12_gram1693_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
