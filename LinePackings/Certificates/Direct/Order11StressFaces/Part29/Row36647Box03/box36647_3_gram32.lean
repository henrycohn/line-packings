module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.Bounds

/-! # Gram checks for row 36647 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram4_right.bind (run row36647Orientation.signs 8 0x21a6615265a161526194915442a698649564))).map Grid.toRows)
private def box36647_3_gram32_run0 : Option (Grid 11) := box36647_3_gram32_run0Rows.map Grid.ofRows
private theorem box36647_3_gram32_run0_eq : (box36647_3_gram4_right.bind (run row36647Orientation.signs 8 0x21a6615265a161526194915442a698649564)) = box36647_3_gram32_run0 := by decide +kernel

private def box36647_3_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram32_run0.bind (run row36647Orientation.signs 1 0x21a6))).map Grid.toRows)
private def box36647_3_gram32_run8 : Option (Grid 11) := box36647_3_gram32_run8Rows.map Grid.ofRows
private theorem box36647_3_gram32_run8_eq : (box36647_3_gram32_run0.bind (run row36647Orientation.signs 1 0x21a6)) = box36647_3_gram32_run8 := by decide +kernel

private theorem box36647_3_gram32_run : box36647_3_gram4_right.bind (run row36647Orientation.signs 9 0x21a6615265a161526194915442a698649564) = box36647_3_gram32_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x21a6615265a161526194915442a698649564 box36647_3_gram32_run0_eq (box36647_3_gram32_run8_eq)

private def box36647_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram32_run8 0 0 5 6 (45062964378808) false).map Grid.toRows)
private def box36647_3_gram32_left : Option (Grid 11) := box36647_3_gram32_leftRows.map Grid.ofRows
private theorem box36647_3_gram32_left_eq : splitChild? row36647Orientation.signs box36647_3_gram32_run8 0 0 5 6 (45062964378808) false = box36647_3_gram32_left := by decide +kernel

private def box36647_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram32_run8 0 0 5 6 (45062964378808) true).map Grid.toRows)
private def box36647_3_gram32_right : Option (Grid 11) := box36647_3_gram32_rightRows.map Grid.ofRows
private theorem box36647_3_gram32_right_eq : splitChild? row36647Orientation.signs box36647_3_gram32_run8 0 0 5 6 (45062964378808) true = box36647_3_gram32_right := by decide +kernel

private def box36647_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram32_left.bind (run row36647Orientation.signs 8 0x521050977083807387928092709290729041928682a5407570838273879274928092856190413210928682a5a2654265986486a18561405150213120816486a121a6a165819461949164915465a261a5a2659564))).map Grid.toRows)
private def box36647_3_gram33_run0 : Option (Grid 11) := box36647_3_gram33_run0Rows.map Grid.ofRows
private theorem box36647_3_gram33_run0_eq : (box36647_3_gram32_left.bind (run row36647Orientation.signs 8 0x521050977083807387928092709290729041928682a5407570838273879274928092856190413210928682a5a2654265986486a18561405150213120816486a121a6a165819461949164915465a261a5a2659564)) = box36647_3_gram33_run0 := by decide +kernel

private def box36647_3_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram33_run0.bind (run row36647Orientation.signs 8 0x521050977083807387928092709290729041928682a5407570838273879274928092856190413210928682a5a2654265986486a18561405150213120816486a121a6a165))).map Grid.toRows)
private def box36647_3_gram33_run8 : Option (Grid 11) := box36647_3_gram33_run8Rows.map Grid.ofRows
private theorem box36647_3_gram33_run8_eq : (box36647_3_gram33_run0.bind (run row36647Orientation.signs 8 0x521050977083807387928092709290729041928682a5407570838273879274928092856190413210928682a5a2654265986486a18561405150213120816486a121a6a165)) = box36647_3_gram33_run8 := by decide +kernel

private def box36647_3_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram33_run8.bind (run row36647Orientation.signs 8 0x521050977083807387928092709290729041928682a5407570838273879274928092856190413210928682a5a2654265986486a1))).map Grid.toRows)
private def box36647_3_gram33_run16 : Option (Grid 11) := box36647_3_gram33_run16Rows.map Grid.ofRows
private theorem box36647_3_gram33_run16_eq : (box36647_3_gram33_run8.bind (run row36647Orientation.signs 8 0x521050977083807387928092709290729041928682a5407570838273879274928092856190413210928682a5a2654265986486a1)) = box36647_3_gram33_run16 := by decide +kernel

private def box36647_3_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram33_run16.bind (run row36647Orientation.signs 8 0x521050977083807387928092709290729041928682a54075708382738792749280928561))).map Grid.toRows)
private def box36647_3_gram33_run24 : Option (Grid 11) := box36647_3_gram33_run24Rows.map Grid.ofRows
private theorem box36647_3_gram33_run24_eq : (box36647_3_gram33_run16.bind (run row36647Orientation.signs 8 0x521050977083807387928092709290729041928682a54075708382738792749280928561)) = box36647_3_gram33_run24 := by decide +kernel

private def box36647_3_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram33_run24.bind (run row36647Orientation.signs 8 0x5210509770838073879280927092907290419286))).map Grid.toRows)
private def box36647_3_gram33_run32 : Option (Grid 11) := box36647_3_gram33_run32Rows.map Grid.ofRows
private theorem box36647_3_gram33_run32_eq : (box36647_3_gram33_run24.bind (run row36647Orientation.signs 8 0x5210509770838073879280927092907290419286)) = box36647_3_gram33_run32 := by decide +kernel

private def box36647_3_gram33_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram33_run32.bind (run row36647Orientation.signs 2 0x52105097))).map Grid.toRows)
private def box36647_3_gram33_run40 : Option (Grid 11) := box36647_3_gram33_run40Rows.map Grid.ofRows
private theorem box36647_3_gram33_run40_eq : (box36647_3_gram33_run32.bind (run row36647Orientation.signs 2 0x52105097)) = box36647_3_gram33_run40 := by decide +kernel

private theorem box36647_3_gram33_run : box36647_3_gram32_left.bind (run row36647Orientation.signs 42 0x521050977083807387928092709290729041928682a5407570838273879274928092856190413210928682a5a2654265986486a18561405150213120816486a121a6a165819461949164915465a261a5a2659564) = box36647_3_gram33_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x521050977083807387928092709290729041928682a5407570838273879274928092856190413210928682a5a2654265986486a18561405150213120816486a121a6a165819461949164915465a261a5a2659564 box36647_3_gram33_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x521050977083807387928092709290729041928682a5407570838273879274928092856190413210928682a5a2654265986486a18561405150213120816486a121a6a165 box36647_3_gram33_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x521050977083807387928092709290729041928682a5407570838273879274928092856190413210928682a5a2654265986486a1 box36647_3_gram33_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x521050977083807387928092709290729041928682a54075708382738792749280928561 box36647_3_gram33_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x5210509770838073879280927092907290419286 box36647_3_gram33_run32_eq (box36647_3_gram33_run40_eq)))))

def box36647_3_gram33 : Tree 11 := .close 42 0x521050977083807387928092709290729041928682a5407570838273879274928092856190413210928682a5a2654265986486a18561405150213120816486a121a6a165819461949164915465a261a5a2659564
private theorem box36647_3_gram33_checked : box36647_3_gram33.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram32_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram33_run (by decide +kernel)

private def box36647_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram32_right.bind (run row36647Orientation.signs 4 0xa452a26542656152))).map Grid.toRows)
private def box36647_3_gram34_run0 : Option (Grid 11) := box36647_3_gram34_run0Rows.map Grid.ofRows
private theorem box36647_3_gram34_run0_eq : (box36647_3_gram32_right.bind (run row36647Orientation.signs 4 0xa452a26542656152)) = box36647_3_gram34_run0 := by decide +kernel

private theorem box36647_3_gram34_run : box36647_3_gram32_right.bind (run row36647Orientation.signs 4 0xa452a26542656152) = box36647_3_gram34_run0 :=
  box36647_3_gram34_run0_eq

private def box36647_3_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram34_run0 0 0 4 5 (15844170408247) false).map Grid.toRows)
private def box36647_3_gram34_left : Option (Grid 11) := box36647_3_gram34_leftRows.map Grid.ofRows
private theorem box36647_3_gram34_left_eq : splitChild? row36647Orientation.signs box36647_3_gram34_run0 0 0 4 5 (15844170408247) false = box36647_3_gram34_left := by decide +kernel

private def box36647_3_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram34_run0 0 0 4 5 (15844170408247) true).map Grid.toRows)
private def box36647_3_gram34_right : Option (Grid 11) := box36647_3_gram34_rightRows.map Grid.ofRows
private theorem box36647_3_gram34_right_eq : splitChild? row36647Orientation.signs box36647_3_gram34_run0 0 0 4 5 (15844170408247) true = box36647_3_gram34_right := by decide +kernel

private def box36647_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram34_left.bind (run row36647Orientation.signs 8 0x32103120321086a1816440515021312021a686a581946194856491649154))).map Grid.toRows)
private def box36647_3_gram35_run0 : Option (Grid 11) := box36647_3_gram35_run0Rows.map Grid.ofRows
private theorem box36647_3_gram35_run0_eq : (box36647_3_gram34_left.bind (run row36647Orientation.signs 8 0x32103120321086a1816440515021312021a686a581946194856491649154)) = box36647_3_gram35_run0 := by decide +kernel

private def box36647_3_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram35_run0.bind (run row36647Orientation.signs 7 0x32103120321086a1816440515021))).map Grid.toRows)
private def box36647_3_gram35_run8 : Option (Grid 11) := box36647_3_gram35_run8Rows.map Grid.ofRows
private theorem box36647_3_gram35_run8_eq : (box36647_3_gram35_run0.bind (run row36647Orientation.signs 7 0x32103120321086a1816440515021)) = box36647_3_gram35_run8 := by decide +kernel

private theorem box36647_3_gram35_run : box36647_3_gram34_left.bind (run row36647Orientation.signs 15 0x32103120321086a1816440515021312021a686a581946194856491649154) = box36647_3_gram35_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x32103120321086a1816440515021312021a686a581946194856491649154 box36647_3_gram35_run0_eq (box36647_3_gram35_run8_eq)

private def box36647_3_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram35_run8 0 0 4 6 (-118754469714583) false).map Grid.toRows)
private def box36647_3_gram35_left : Option (Grid 11) := box36647_3_gram35_leftRows.map Grid.ofRows
private theorem box36647_3_gram35_left_eq : splitChild? row36647Orientation.signs box36647_3_gram35_run8 0 0 4 6 (-118754469714583) false = box36647_3_gram35_left := by decide +kernel

private def box36647_3_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram35_run8 0 0 4 6 (-118754469714583) true).map Grid.toRows)
private def box36647_3_gram35_right : Option (Grid 11) := box36647_3_gram35_rightRows.map Grid.ofRows
private theorem box36647_3_gram35_right_eq : splitChild? row36647Orientation.signs box36647_3_gram35_run8 0 0 4 6 (-118754469714583) true = box36647_3_gram35_right := by decide +kernel

private def box36647_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram35_left.bind (run row36647Orientation.signs 8 0x80738792809270929286827387929286827387967654749676547692749290414210928674959864925486a14051502121a682a561949564856491648164))).map Grid.toRows)
private def box36647_3_gram36_run0 : Option (Grid 11) := box36647_3_gram36_run0Rows.map Grid.ofRows
private theorem box36647_3_gram36_run0_eq : (box36647_3_gram35_left.bind (run row36647Orientation.signs 8 0x80738792809270929286827387929286827387967654749676547692749290414210928674959864925486a14051502121a682a561949564856491648164)) = box36647_3_gram36_run0 := by decide +kernel

private def box36647_3_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram36_run0.bind (run row36647Orientation.signs 8 0x80738792809270929286827387929286827387967654749676547692749290414210928674959864925486a14051))).map Grid.toRows)
private def box36647_3_gram36_run8 : Option (Grid 11) := box36647_3_gram36_run8Rows.map Grid.ofRows
private theorem box36647_3_gram36_run8_eq : (box36647_3_gram36_run0.bind (run row36647Orientation.signs 8 0x80738792809270929286827387929286827387967654749676547692749290414210928674959864925486a14051)) = box36647_3_gram36_run8 := by decide +kernel

private def box36647_3_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram36_run8.bind (run row36647Orientation.signs 8 0x807387928092709292868273879292868273879676547496765476927492))).map Grid.toRows)
private def box36647_3_gram36_run16 : Option (Grid 11) := box36647_3_gram36_run16Rows.map Grid.ofRows
private theorem box36647_3_gram36_run16_eq : (box36647_3_gram36_run8.bind (run row36647Orientation.signs 8 0x807387928092709292868273879292868273879676547496765476927492)) = box36647_3_gram36_run16 := by decide +kernel

private def box36647_3_gram36_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram36_run16.bind (run row36647Orientation.signs 7 0x8073879280927092928682738792))).map Grid.toRows)
private def box36647_3_gram36_run24 : Option (Grid 11) := box36647_3_gram36_run24Rows.map Grid.ofRows
private theorem box36647_3_gram36_run24_eq : (box36647_3_gram36_run16.bind (run row36647Orientation.signs 7 0x8073879280927092928682738792)) = box36647_3_gram36_run24 := by decide +kernel

private theorem box36647_3_gram36_run : box36647_3_gram35_left.bind (run row36647Orientation.signs 31 0x80738792809270929286827387929286827387967654749676547692749290414210928674959864925486a14051502121a682a561949564856491648164) = box36647_3_gram36_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x80738792809270929286827387929286827387967654749676547692749290414210928674959864925486a14051502121a682a561949564856491648164 box36647_3_gram36_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x80738792809270929286827387929286827387967654749676547692749290414210928674959864925486a14051 box36647_3_gram36_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x807387928092709292868273879292868273879676547496765476927492 box36647_3_gram36_run16_eq (box36647_3_gram36_run24_eq)))

def box36647_3_gram36 : Tree 11 := .close 31 0x80738792809270929286827387929286827387967654749676547692749290414210928674959864925486a14051502121a682a561949564856491648164
private theorem box36647_3_gram36_checked : box36647_3_gram36.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram35_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram36_run (by decide +kernel)

private def box36647_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram35_right.bind (run row36647Orientation.signs 8 0x97509520951050979286907570838273879280625062605286a150619041604192a682a540656194a96498649564856491648164605450626052a46150616041))).map Grid.toRows)
private def box36647_3_gram37_run0 : Option (Grid 11) := box36647_3_gram37_run0Rows.map Grid.ofRows
private theorem box36647_3_gram37_run0_eq : (box36647_3_gram35_right.bind (run row36647Orientation.signs 8 0x97509520951050979286907570838273879280625062605286a150619041604192a682a540656194a96498649564856491648164605450626052a46150616041)) = box36647_3_gram37_run0 := by decide +kernel

private def box36647_3_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram37_run0.bind (run row36647Orientation.signs 8 0x97509520951050979286907570838273879280625062605286a150619041604192a682a540656194a964986495648564))).map Grid.toRows)
private def box36647_3_gram37_run8 : Option (Grid 11) := box36647_3_gram37_run8Rows.map Grid.ofRows
private theorem box36647_3_gram37_run8_eq : (box36647_3_gram37_run0.bind (run row36647Orientation.signs 8 0x97509520951050979286907570838273879280625062605286a150619041604192a682a540656194a964986495648564)) = box36647_3_gram37_run8 := by decide +kernel

private def box36647_3_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram37_run8.bind (run row36647Orientation.signs 8 0x97509520951050979286907570838273879280625062605286a1506190416041))).map Grid.toRows)
private def box36647_3_gram37_run16 : Option (Grid 11) := box36647_3_gram37_run16Rows.map Grid.ofRows
private theorem box36647_3_gram37_run16_eq : (box36647_3_gram37_run8.bind (run row36647Orientation.signs 8 0x97509520951050979286907570838273879280625062605286a1506190416041)) = box36647_3_gram37_run16 := by decide +kernel

private def box36647_3_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram37_run16.bind (run row36647Orientation.signs 8 0x97509520951050979286907570838273))).map Grid.toRows)
private def box36647_3_gram37_run24 : Option (Grid 11) := box36647_3_gram37_run24Rows.map Grid.ofRows
private theorem box36647_3_gram37_run24_eq : (box36647_3_gram37_run16.bind (run row36647Orientation.signs 8 0x97509520951050979286907570838273)) = box36647_3_gram37_run24 := by decide +kernel

private theorem box36647_3_gram37_run : box36647_3_gram35_right.bind (run row36647Orientation.signs 32 0x97509520951050979286907570838273879280625062605286a150619041604192a682a540656194a96498649564856491648164605450626052a46150616041) = box36647_3_gram37_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x97509520951050979286907570838273879280625062605286a150619041604192a682a540656194a96498649564856491648164605450626052a46150616041 box36647_3_gram37_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x97509520951050979286907570838273879280625062605286a150619041604192a682a540656194a964986495648564 box36647_3_gram37_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x97509520951050979286907570838273879280625062605286a1506190416041 box36647_3_gram37_run16_eq (box36647_3_gram37_run24_eq)))

def box36647_3_gram37 : Tree 11 := .close 32 0x97509520951050979286907570838273879280625062605286a150619041604192a682a540656194a96498649564856491648164605450626052a46150616041
private theorem box36647_3_gram37_checked : box36647_3_gram37.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram35_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram37_run (by decide +kernel)

def box36647_3_gram35 : Tree 11 := .split 15 0x32103120321086a1816440515021312021a686a581946194856491649154 4 6 (-118754469714583) box36647_3_gram36 box36647_3_gram37
private theorem box36647_3_gram35_checked : box36647_3_gram35.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram34_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram35_run box36647_3_gram35_left_eq box36647_3_gram35_right_eq box36647_3_gram36_checked box36647_3_gram37_checked

private def box36647_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram34_right.bind (run row36647Orientation.signs 4 0x6541615265424251))).map Grid.toRows)
private def box36647_3_gram38_run0 : Option (Grid 11) := box36647_3_gram38_run0Rows.map Grid.ofRows
private theorem box36647_3_gram38_run0_eq : (box36647_3_gram34_right.bind (run row36647Orientation.signs 4 0x6541615265424251)) = box36647_3_gram38_run0 := by decide +kernel

private theorem box36647_3_gram38_run : box36647_3_gram34_right.bind (run row36647Orientation.signs 4 0x6541615265424251) = box36647_3_gram38_run0 :=
  box36647_3_gram38_run0_eq

def box36647_3_gram38 : Tree 11 := .close 4 0x6541615265424251
private theorem box36647_3_gram38_checked : box36647_3_gram38.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram34_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram38_run (by decide +kernel)

def box36647_3_gram34 : Tree 11 := .split 4 0xa452a26542656152 4 5 (15844170408247) box36647_3_gram35 box36647_3_gram38
private theorem box36647_3_gram34_checked : box36647_3_gram34.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram32_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram34_run box36647_3_gram34_left_eq box36647_3_gram34_right_eq box36647_3_gram35_checked box36647_3_gram38_checked

def box36647_3_gram32 : Tree 11 := .split 9 0x21a6615265a161526194915442a698649564 5 6 (45062964378808) box36647_3_gram33 box36647_3_gram34
theorem box36647_3_gram32_checked : box36647_3_gram32.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram32_run box36647_3_gram32_left_eq box36647_3_gram32_right_eq box36647_3_gram33_checked box36647_3_gram34_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
