module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

/-! # Gram checks for row 36647 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_7_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram252_right.bind (run row36647Orientation.signs 5 0x927676a5a75221a5a265))).map Grid.toRows)
private def box36647_7_gram298_run0 : Option (Grid 11) := box36647_7_gram298_run0Rows.map Grid.ofRows
private theorem box36647_7_gram298_run0_eq : (box36647_7_gram252_right.bind (run row36647Orientation.signs 5 0x927676a5a75221a5a265)) = box36647_7_gram298_run0 := by decide +kernel

private theorem box36647_7_gram298_run : box36647_7_gram252_right.bind (run row36647Orientation.signs 5 0x927676a5a75221a5a265) = box36647_7_gram298_run0 :=
  box36647_7_gram298_run0_eq

private def box36647_7_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram298_run0 0 0 4 5 (20257553397646) false).map Grid.toRows)
private def box36647_7_gram298_left : Option (Grid 11) := box36647_7_gram298_leftRows.map Grid.ofRows
private theorem box36647_7_gram298_left_eq : splitChild? row36647Orientation.signs box36647_7_gram298_run0 0 0 4 5 (20257553397646) false = box36647_7_gram298_left := by decide +kernel

private def box36647_7_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram298_run0 0 0 4 5 (20257553397646) true).map Grid.toRows)
private def box36647_7_gram298_right : Option (Grid 11) := box36647_7_gram298_rightRows.map Grid.ofRows
private theorem box36647_7_gram298_right_eq : splitChild? row36647Orientation.signs box36647_7_gram298_run0 0 0 4 5 (20257553397646) true = box36647_7_gram298_right := by decide +kernel

private def box36647_7_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram298_left.bind (run row36647Orientation.signs 4 0x90419154a4514051))).map Grid.toRows)
private def box36647_7_gram299_run0 : Option (Grid 11) := box36647_7_gram299_run0Rows.map Grid.ofRows
private theorem box36647_7_gram299_run0_eq : (box36647_7_gram298_left.bind (run row36647Orientation.signs 4 0x90419154a4514051)) = box36647_7_gram299_run0 := by decide +kernel

private theorem box36647_7_gram299_run : box36647_7_gram298_left.bind (run row36647Orientation.signs 4 0x90419154a4514051) = box36647_7_gram299_run0 :=
  box36647_7_gram299_run0_eq

private def box36647_7_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram299_run0 0 0 4 6 (-172313925735363) false).map Grid.toRows)
private def box36647_7_gram299_left : Option (Grid 11) := box36647_7_gram299_leftRows.map Grid.ofRows
private theorem box36647_7_gram299_left_eq : splitChild? row36647Orientation.signs box36647_7_gram299_run0 0 0 4 6 (-172313925735363) false = box36647_7_gram299_left := by decide +kernel

private def box36647_7_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram299_run0 0 0 4 6 (-172313925735363) true).map Grid.toRows)
private def box36647_7_gram299_right : Option (Grid 11) := box36647_7_gram299_rightRows.map Grid.ofRows
private theorem box36647_7_gram299_right_eq : splitChild? row36647Orientation.signs box36647_7_gram299_run0 0 0 4 6 (-172313925735363) true = box36647_7_gram299_right := by decide +kernel

private def box36647_7_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram299_left.bind (run row36647Orientation.signs 3 0x429686946194))).map Grid.toRows)
private def box36647_7_gram300_run0 : Option (Grid 11) := box36647_7_gram300_run0Rows.map Grid.ofRows
private theorem box36647_7_gram300_run0_eq : (box36647_7_gram299_left.bind (run row36647Orientation.signs 3 0x429686946194)) = box36647_7_gram300_run0 := by decide +kernel

private theorem box36647_7_gram300_run : box36647_7_gram299_left.bind (run row36647Orientation.signs 3 0x429686946194) = box36647_7_gram300_run0 :=
  box36647_7_gram300_run0_eq

private def box36647_7_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram300_run0 0 0 5 6 (184985290096838) false).map Grid.toRows)
private def box36647_7_gram300_left : Option (Grid 11) := box36647_7_gram300_leftRows.map Grid.ofRows
private theorem box36647_7_gram300_left_eq : splitChild? row36647Orientation.signs box36647_7_gram300_run0 0 0 5 6 (184985290096838) false = box36647_7_gram300_left := by decide +kernel

private def box36647_7_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram300_run0 0 0 5 6 (184985290096838) true).map Grid.toRows)
private def box36647_7_gram300_right : Option (Grid 11) := box36647_7_gram300_rightRows.map Grid.ofRows
private theorem box36647_7_gram300_right_eq : splitChild? row36647Orientation.signs box36647_7_gram300_run0 0 0 5 6 (184985290096838) true = box36647_7_gram300_right := by decide +kernel

private def box36647_7_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram300_left.bind (run row36647Orientation.signs 8 0x427685a6749676a5a75282a521a5a265))).map Grid.toRows)
private def box36647_7_gram301_run0 : Option (Grid 11) := box36647_7_gram301_run0Rows.map Grid.ofRows
private theorem box36647_7_gram301_run0_eq : (box36647_7_gram300_left.bind (run row36647Orientation.signs 8 0x427685a6749676a5a75282a521a5a265)) = box36647_7_gram301_run0 := by decide +kernel

private theorem box36647_7_gram301_run : box36647_7_gram300_left.bind (run row36647Orientation.signs 8 0x427685a6749676a5a75282a521a5a265) = box36647_7_gram301_run0 :=
  box36647_7_gram301_run0_eq

private def box36647_7_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram301_run0 0 0 4 5 (7586189036170) false).map Grid.toRows)
private def box36647_7_gram301_left : Option (Grid 11) := box36647_7_gram301_leftRows.map Grid.ofRows
private theorem box36647_7_gram301_left_eq : splitChild? row36647Orientation.signs box36647_7_gram301_run0 0 0 4 5 (7586189036170) false = box36647_7_gram301_left := by decide +kernel

private def box36647_7_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram301_run0 0 0 4 5 (7586189036170) true).map Grid.toRows)
private def box36647_7_gram301_right : Option (Grid 11) := box36647_7_gram301_rightRows.map Grid.ofRows
private theorem box36647_7_gram301_right_eq : splitChild? row36647Orientation.signs box36647_7_gram301_run0 0 0 4 5 (7586189036170) true = box36647_7_gram301_right := by decide +kernel

private def box36647_7_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram301_left.bind (run row36647Orientation.signs 8 0x86a58154805485a686a585a686a580959854905450626052405185a686a5a4659564915450626052a4515041))).map Grid.toRows)
private def box36647_7_gram302_run0 : Option (Grid 11) := box36647_7_gram302_run0Rows.map Grid.ofRows
private theorem box36647_7_gram302_run0_eq : (box36647_7_gram301_left.bind (run row36647Orientation.signs 8 0x86a58154805485a686a585a686a580959854905450626052405185a686a5a4659564915450626052a4515041)) = box36647_7_gram302_run0 := by decide +kernel

private def box36647_7_gram302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram302_run0.bind (run row36647Orientation.signs 8 0x86a58154805485a686a585a686a580959854905450626052405185a6))).map Grid.toRows)
private def box36647_7_gram302_run8 : Option (Grid 11) := box36647_7_gram302_run8Rows.map Grid.ofRows
private theorem box36647_7_gram302_run8_eq : (box36647_7_gram302_run0.bind (run row36647Orientation.signs 8 0x86a58154805485a686a585a686a580959854905450626052405185a6)) = box36647_7_gram302_run8 := by decide +kernel

private def box36647_7_gram302_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram302_run8.bind (run row36647Orientation.signs 6 0x86a58154805485a686a585a6))).map Grid.toRows)
private def box36647_7_gram302_run16 : Option (Grid 11) := box36647_7_gram302_run16Rows.map Grid.ofRows
private theorem box36647_7_gram302_run16_eq : (box36647_7_gram302_run8.bind (run row36647Orientation.signs 6 0x86a58154805485a686a585a6)) = box36647_7_gram302_run16 := by decide +kernel

private theorem box36647_7_gram302_run : box36647_7_gram301_left.bind (run row36647Orientation.signs 22 0x86a58154805485a686a585a686a580959854905450626052405185a686a5a4659564915450626052a4515041) = box36647_7_gram302_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x86a58154805485a686a585a686a580959854905450626052405185a686a5a4659564915450626052a4515041 box36647_7_gram302_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x86a58154805485a686a585a686a580959854905450626052405185a6 box36647_7_gram302_run8_eq (box36647_7_gram302_run16_eq))

private def box36647_7_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram302_run16 0 0 4 6 (-184985290096839) false).map Grid.toRows)
private def box36647_7_gram302_left : Option (Grid 11) := box36647_7_gram302_leftRows.map Grid.ofRows
private theorem box36647_7_gram302_left_eq : splitChild? row36647Orientation.signs box36647_7_gram302_run16 0 0 4 6 (-184985290096839) false = box36647_7_gram302_left := by decide +kernel

private def box36647_7_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram302_run16 0 0 4 6 (-184985290096839) true).map Grid.toRows)
private def box36647_7_gram302_right : Option (Grid 11) := box36647_7_gram302_rightRows.map Grid.ofRows
private theorem box36647_7_gram302_right_eq : splitChild? row36647Orientation.signs box36647_7_gram302_run16 0 0 4 6 (-184985290096839) true = box36647_7_gram302_right := by decide +kernel

private def box36647_7_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram302_left.bind (run row36647Orientation.signs 8 0x9820821092a881a690858694985490548054821085a982a981a66194a9649564))).map Grid.toRows)
private def box36647_7_gram303_run0 : Option (Grid 11) := box36647_7_gram303_run0Rows.map Grid.ofRows
private theorem box36647_7_gram303_run0_eq : (box36647_7_gram302_left.bind (run row36647Orientation.signs 8 0x9820821092a881a690858694985490548054821085a982a981a66194a9649564)) = box36647_7_gram303_run0 := by decide +kernel

private def box36647_7_gram303_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram303_run0.bind (run row36647Orientation.signs 8 0x9820821092a881a69085869498549054))).map Grid.toRows)
private def box36647_7_gram303_run8 : Option (Grid 11) := box36647_7_gram303_run8Rows.map Grid.ofRows
private theorem box36647_7_gram303_run8_eq : (box36647_7_gram303_run0.bind (run row36647Orientation.signs 8 0x9820821092a881a69085869498549054)) = box36647_7_gram303_run8 := by decide +kernel

private theorem box36647_7_gram303_run : box36647_7_gram302_left.bind (run row36647Orientation.signs 16 0x9820821092a881a690858694985490548054821085a982a981a66194a9649564) = box36647_7_gram303_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x9820821092a881a690858694985490548054821085a982a981a66194a9649564 box36647_7_gram303_run0_eq (box36647_7_gram303_run8_eq)

def box36647_7_gram303 : Tree 11 := .close 16 0x9820821092a881a690858694985490548054821085a982a981a66194a9649564
private theorem box36647_7_gram303_checked : box36647_7_gram303.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram302_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram303_run (by decide +kernel)

private def box36647_7_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram302_right.bind (run row36647Orientation.signs 8 0x856286528542821082a985a681a6a98686a5619498549154815480548542821085a982a981a642656194a96495646154))).map Grid.toRows)
private def box36647_7_gram304_run0 : Option (Grid 11) := box36647_7_gram304_run0Rows.map Grid.ofRows
private theorem box36647_7_gram304_run0_eq : (box36647_7_gram302_right.bind (run row36647Orientation.signs 8 0x856286528542821082a985a681a6a98686a5619498549154815480548542821085a982a981a642656194a96495646154)) = box36647_7_gram304_run0 := by decide +kernel

private def box36647_7_gram304_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram304_run0.bind (run row36647Orientation.signs 8 0x856286528542821082a985a681a6a98686a56194985491548154805485428210))).map Grid.toRows)
private def box36647_7_gram304_run8 : Option (Grid 11) := box36647_7_gram304_run8Rows.map Grid.ofRows
private theorem box36647_7_gram304_run8_eq : (box36647_7_gram304_run0.bind (run row36647Orientation.signs 8 0x856286528542821082a985a681a6a98686a56194985491548154805485428210)) = box36647_7_gram304_run8 := by decide +kernel

private def box36647_7_gram304_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram304_run8.bind (run row36647Orientation.signs 8 0x856286528542821082a985a681a6a986))).map Grid.toRows)
private def box36647_7_gram304_run16 : Option (Grid 11) := box36647_7_gram304_run16Rows.map Grid.ofRows
private theorem box36647_7_gram304_run16_eq : (box36647_7_gram304_run8.bind (run row36647Orientation.signs 8 0x856286528542821082a985a681a6a986)) = box36647_7_gram304_run16 := by decide +kernel

private theorem box36647_7_gram304_run : box36647_7_gram302_right.bind (run row36647Orientation.signs 24 0x856286528542821082a985a681a6a98686a5619498549154815480548542821085a982a981a642656194a96495646154) = box36647_7_gram304_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x856286528542821082a985a681a6a98686a5619498549154815480548542821085a982a981a642656194a96495646154 box36647_7_gram304_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x856286528542821082a985a681a6a98686a56194985491548154805485428210 box36647_7_gram304_run8_eq (box36647_7_gram304_run16_eq))

def box36647_7_gram304 : Tree 11 := .close 24 0x856286528542821082a985a681a6a98686a5619498549154815480548542821085a982a981a642656194a96495646154
private theorem box36647_7_gram304_checked : box36647_7_gram304.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram302_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram304_run (by decide +kernel)

def box36647_7_gram302 : Tree 11 := .split 22 0x86a58154805485a686a585a686a580959854905450626052405185a686a5a4659564915450626052a4515041 4 6 (-184985290096839) box36647_7_gram303 box36647_7_gram304
private theorem box36647_7_gram302_checked : box36647_7_gram302.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram301_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram302_run box36647_7_gram302_left_eq box36647_7_gram302_right_eq box36647_7_gram303_checked box36647_7_gram304_checked

private def box36647_7_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram301_right.bind (run row36647Orientation.signs 7 0x86a5915440519564506260525041))).map Grid.toRows)
private def box36647_7_gram305_run0 : Option (Grid 11) := box36647_7_gram305_run0Rows.map Grid.ofRows
private theorem box36647_7_gram305_run0_eq : (box36647_7_gram301_right.bind (run row36647Orientation.signs 7 0x86a5915440519564506260525041)) = box36647_7_gram305_run0 := by decide +kernel

private theorem box36647_7_gram305_run : box36647_7_gram301_right.bind (run row36647Orientation.signs 7 0x86a5915440519564506260525041) = box36647_7_gram305_run0 :=
  box36647_7_gram305_run0_eq

private def box36647_7_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram305_run0 0 0 4 6 (-184985290096839) false).map Grid.toRows)
private def box36647_7_gram305_left : Option (Grid 11) := box36647_7_gram305_leftRows.map Grid.ofRows
private theorem box36647_7_gram305_left_eq : splitChild? row36647Orientation.signs box36647_7_gram305_run0 0 0 4 6 (-184985290096839) false = box36647_7_gram305_left := by decide +kernel

private def box36647_7_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram305_run0 0 0 4 6 (-184985290096839) true).map Grid.toRows)
private def box36647_7_gram305_right : Option (Grid 11) := box36647_7_gram305_rightRows.map Grid.ofRows
private theorem box36647_7_gram305_right_eq : splitChild? row36647Orientation.signs box36647_7_gram305_run0 0 0 4 6 (-184985290096839) true = box36647_7_gram305_right := by decide +kernel

private def box36647_7_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram305_left.bind (run row36647Orientation.signs 8 0x80545042408185418120821082a942968195985492548054a961405185a6429686a56194a96492549154506260525061804185a681a64265869461949564))).map Grid.toRows)
private def box36647_7_gram306_run0 : Option (Grid 11) := box36647_7_gram306_run0Rows.map Grid.ofRows
private theorem box36647_7_gram306_run0_eq : (box36647_7_gram305_left.bind (run row36647Orientation.signs 8 0x80545042408185418120821082a942968195985492548054a961405185a6429686a56194a96492549154506260525061804185a681a64265869461949564)) = box36647_7_gram306_run0 := by decide +kernel

private def box36647_7_gram306_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram306_run0.bind (run row36647Orientation.signs 8 0x80545042408185418120821082a942968195985492548054a961405185a6429686a56194a9649254915450626052))).map Grid.toRows)
private def box36647_7_gram306_run8 : Option (Grid 11) := box36647_7_gram306_run8Rows.map Grid.ofRows
private theorem box36647_7_gram306_run8_eq : (box36647_7_gram306_run0.bind (run row36647Orientation.signs 8 0x80545042408185418120821082a942968195985492548054a961405185a6429686a56194a9649254915450626052)) = box36647_7_gram306_run8 := by decide +kernel

private def box36647_7_gram306_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram306_run8.bind (run row36647Orientation.signs 8 0x80545042408185418120821082a942968195985492548054a961405185a6))).map Grid.toRows)
private def box36647_7_gram306_run16 : Option (Grid 11) := box36647_7_gram306_run16Rows.map Grid.ofRows
private theorem box36647_7_gram306_run16_eq : (box36647_7_gram306_run8.bind (run row36647Orientation.signs 8 0x80545042408185418120821082a942968195985492548054a961405185a6)) = box36647_7_gram306_run16 := by decide +kernel

private def box36647_7_gram306_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram306_run16.bind (run row36647Orientation.signs 7 0x80545042408185418120821082a9))).map Grid.toRows)
private def box36647_7_gram306_run24 : Option (Grid 11) := box36647_7_gram306_run24Rows.map Grid.ofRows
private theorem box36647_7_gram306_run24_eq : (box36647_7_gram306_run16.bind (run row36647Orientation.signs 7 0x80545042408185418120821082a9)) = box36647_7_gram306_run24 := by decide +kernel

private theorem box36647_7_gram306_run : box36647_7_gram305_left.bind (run row36647Orientation.signs 31 0x80545042408185418120821082a942968195985492548054a961405185a6429686a56194a96492549154506260525061804185a681a64265869461949564) = box36647_7_gram306_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x80545042408185418120821082a942968195985492548054a961405185a6429686a56194a96492549154506260525061804185a681a64265869461949564 box36647_7_gram306_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x80545042408185418120821082a942968195985492548054a961405185a6429686a56194a9649254915450626052 box36647_7_gram306_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x80545042408185418120821082a942968195985492548054a961405185a6 box36647_7_gram306_run16_eq (box36647_7_gram306_run24_eq)))

def box36647_7_gram306 : Tree 11 := .close 31 0x80545042408185418120821082a942968195985492548054a961405185a6429686a56194a96492549154506260525061804185a681a64265869461949564
private theorem box36647_7_gram306_checked : box36647_7_gram306.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram305_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram306_run (by decide +kernel)

private def box36647_7_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram305_right.bind (run row36647Orientation.signs 8 0x804185a981a9a96498549154a4659564))).map Grid.toRows)
private def box36647_7_gram307_run0 : Option (Grid 11) := box36647_7_gram307_run0Rows.map Grid.ofRows
private theorem box36647_7_gram307_run0_eq : (box36647_7_gram305_right.bind (run row36647Orientation.signs 8 0x804185a981a9a96498549154a4659564)) = box36647_7_gram307_run0 := by decide +kernel

private theorem box36647_7_gram307_run : box36647_7_gram305_right.bind (run row36647Orientation.signs 8 0x804185a981a9a96498549154a4659564) = box36647_7_gram307_run0 :=
  box36647_7_gram307_run0_eq

private def box36647_7_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram307_run0 0 0 4 5 (13921871216908) false).map Grid.toRows)
private def box36647_7_gram307_left : Option (Grid 11) := box36647_7_gram307_leftRows.map Grid.ofRows
private theorem box36647_7_gram307_left_eq : splitChild? row36647Orientation.signs box36647_7_gram307_run0 0 0 4 5 (13921871216908) false = box36647_7_gram307_left := by decide +kernel

private def box36647_7_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram307_run0 0 0 4 5 (13921871216908) true).map Grid.toRows)
private def box36647_7_gram307_right : Option (Grid 11) := box36647_7_gram307_rightRows.map Grid.ofRows
private theorem box36647_7_gram307_right_eq : splitChild? row36647Orientation.signs box36647_7_gram307_run0 0 0 4 5 (13921871216908) true = box36647_7_gram307_right := by decide +kernel

private def box36647_7_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram307_left.bind (run row36647Orientation.signs 8 0x10545042408140518120821082a942962165619498549254915481548054506260524251))).map Grid.toRows)
private def box36647_7_gram308_run0 : Option (Grid 11) := box36647_7_gram308_run0Rows.map Grid.ofRows
private theorem box36647_7_gram308_run0_eq : (box36647_7_gram307_left.bind (run row36647Orientation.signs 8 0x10545042408140518120821082a942962165619498549254915481548054506260524251)) = box36647_7_gram308_run0 := by decide +kernel

private def box36647_7_gram308_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram308_run0.bind (run row36647Orientation.signs 8 0x10545042408140518120821082a9429621656194))).map Grid.toRows)
private def box36647_7_gram308_run8 : Option (Grid 11) := box36647_7_gram308_run8Rows.map Grid.ofRows
private theorem box36647_7_gram308_run8_eq : (box36647_7_gram308_run0.bind (run row36647Orientation.signs 8 0x10545042408140518120821082a9429621656194)) = box36647_7_gram308_run8 := by decide +kernel

private def box36647_7_gram308_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram308_run8.bind (run row36647Orientation.signs 2 0x10545042))).map Grid.toRows)
private def box36647_7_gram308_run16 : Option (Grid 11) := box36647_7_gram308_run16Rows.map Grid.ofRows
private theorem box36647_7_gram308_run16_eq : (box36647_7_gram308_run8.bind (run row36647Orientation.signs 2 0x10545042)) = box36647_7_gram308_run16 := by decide +kernel

private theorem box36647_7_gram308_run : box36647_7_gram307_left.bind (run row36647Orientation.signs 18 0x10545042408140518120821082a942962165619498549254915481548054506260524251) = box36647_7_gram308_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x10545042408140518120821082a942962165619498549254915481548054506260524251 box36647_7_gram308_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x10545042408140518120821082a9429621656194 box36647_7_gram308_run8_eq (box36647_7_gram308_run16_eq))

def box36647_7_gram308 : Tree 11 := .close 18 0x10545042408140518120821082a942962165619498549254915481548054506260524251
private theorem box36647_7_gram308_checked : box36647_7_gram308.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram307_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram308_run (by decide +kernel)

private def box36647_7_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram307_right.bind (run row36647Orientation.signs 8 0x508450424081405185418120821082a94296819598549254915480545062605242515041))).map Grid.toRows)
private def box36647_7_gram309_run0 : Option (Grid 11) := box36647_7_gram309_run0Rows.map Grid.ofRows
private theorem box36647_7_gram309_run0_eq : (box36647_7_gram307_right.bind (run row36647Orientation.signs 8 0x508450424081405185418120821082a94296819598549254915480545062605242515041)) = box36647_7_gram309_run0 := by decide +kernel

private def box36647_7_gram309_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram309_run0.bind (run row36647Orientation.signs 8 0x508450424081405185418120821082a942968195))).map Grid.toRows)
private def box36647_7_gram309_run8 : Option (Grid 11) := box36647_7_gram309_run8Rows.map Grid.ofRows
private theorem box36647_7_gram309_run8_eq : (box36647_7_gram309_run0.bind (run row36647Orientation.signs 8 0x508450424081405185418120821082a942968195)) = box36647_7_gram309_run8 := by decide +kernel

private def box36647_7_gram309_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram309_run8.bind (run row36647Orientation.signs 2 0x50845042))).map Grid.toRows)
private def box36647_7_gram309_run16 : Option (Grid 11) := box36647_7_gram309_run16Rows.map Grid.ofRows
private theorem box36647_7_gram309_run16_eq : (box36647_7_gram309_run8.bind (run row36647Orientation.signs 2 0x50845042)) = box36647_7_gram309_run16 := by decide +kernel

private theorem box36647_7_gram309_run : box36647_7_gram307_right.bind (run row36647Orientation.signs 18 0x508450424081405185418120821082a94296819598549254915480545062605242515041) = box36647_7_gram309_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x508450424081405185418120821082a94296819598549254915480545062605242515041 box36647_7_gram309_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x508450424081405185418120821082a942968195 box36647_7_gram309_run8_eq (box36647_7_gram309_run16_eq))

def box36647_7_gram309 : Tree 11 := .close 18 0x508450424081405185418120821082a94296819598549254915480545062605242515041
private theorem box36647_7_gram309_checked : box36647_7_gram309.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram307_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram309_run (by decide +kernel)

def box36647_7_gram307 : Tree 11 := .split 8 0x804185a981a9a96498549154a4659564 4 5 (13921871216908) box36647_7_gram308 box36647_7_gram309
private theorem box36647_7_gram307_checked : box36647_7_gram307.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram305_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram307_run box36647_7_gram307_left_eq box36647_7_gram307_right_eq box36647_7_gram308_checked box36647_7_gram309_checked

def box36647_7_gram305 : Tree 11 := .split 7 0x86a5915440519564506260525041 4 6 (-184985290096839) box36647_7_gram306 box36647_7_gram307
private theorem box36647_7_gram305_checked : box36647_7_gram305.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram301_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram305_run box36647_7_gram305_left_eq box36647_7_gram305_right_eq box36647_7_gram306_checked box36647_7_gram307_checked

def box36647_7_gram301 : Tree 11 := .split 8 0x427685a6749676a5a75282a521a5a265 4 5 (7586189036170) box36647_7_gram302 box36647_7_gram305
private theorem box36647_7_gram301_checked : box36647_7_gram301.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram300_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram301_run box36647_7_gram301_left_eq box36647_7_gram301_right_eq box36647_7_gram302_checked box36647_7_gram305_checked

private def box36647_7_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram300_right.bind (run row36647Orientation.signs 8 0x43a88095a34243a885a686a59854a34243a885a686a5a34243a885a686a59054a361405163a863725062a321327085a64276317686a5a475617563726072704185a67496957686a576a521a5a175a752405185a6a7657465a2654265716550626052))).map Grid.toRows)
private def box36647_7_gram310_run0 : Option (Grid 11) := box36647_7_gram310_run0Rows.map Grid.ofRows
private theorem box36647_7_gram310_run0_eq : (box36647_7_gram300_right.bind (run row36647Orientation.signs 8 0x43a88095a34243a885a686a59854a34243a885a686a5a34243a885a686a59054a361405163a863725062a321327085a64276317686a5a475617563726072704185a67496957686a576a521a5a175a752405185a6a7657465a2654265716550626052)) = box36647_7_gram310_run0 := by decide +kernel

private def box36647_7_gram310_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram310_run0.bind (run row36647Orientation.signs 8 0x43a88095a34243a885a686a59854a34243a885a686a5a34243a885a686a59054a361405163a863725062a321327085a64276317686a5a475617563726072704185a67496957686a576a521a5a175a7524051))).map Grid.toRows)
private def box36647_7_gram310_run8 : Option (Grid 11) := box36647_7_gram310_run8Rows.map Grid.ofRows
private theorem box36647_7_gram310_run8_eq : (box36647_7_gram310_run0.bind (run row36647Orientation.signs 8 0x43a88095a34243a885a686a59854a34243a885a686a5a34243a885a686a59054a361405163a863725062a321327085a64276317686a5a475617563726072704185a67496957686a576a521a5a175a7524051)) = box36647_7_gram310_run8 := by decide +kernel

private def box36647_7_gram310_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram310_run8.bind (run row36647Orientation.signs 8 0x43a88095a34243a885a686a59854a34243a885a686a5a34243a885a686a59054a361405163a863725062a321327085a64276317686a5a475617563726072704185a6))).map Grid.toRows)
private def box36647_7_gram310_run16 : Option (Grid 11) := box36647_7_gram310_run16Rows.map Grid.ofRows
private theorem box36647_7_gram310_run16_eq : (box36647_7_gram310_run8.bind (run row36647Orientation.signs 8 0x43a88095a34243a885a686a59854a34243a885a686a5a34243a885a686a59054a361405163a863725062a321327085a64276317686a5a475617563726072704185a6)) = box36647_7_gram310_run16 := by decide +kernel

private def box36647_7_gram310_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram310_run16.bind (run row36647Orientation.signs 8 0x43a88095a34243a885a686a59854a34243a885a686a5a34243a885a686a59054a361405163a863725062a321327085a64276))).map Grid.toRows)
private def box36647_7_gram310_run24 : Option (Grid 11) := box36647_7_gram310_run24Rows.map Grid.ofRows
private theorem box36647_7_gram310_run24_eq : (box36647_7_gram310_run16.bind (run row36647Orientation.signs 8 0x43a88095a34243a885a686a59854a34243a885a686a5a34243a885a686a59054a361405163a863725062a321327085a64276)) = box36647_7_gram310_run24 := by decide +kernel

private def box36647_7_gram310_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram310_run24.bind (run row36647Orientation.signs 8 0x43a88095a34243a885a686a59854a34243a885a686a5a34243a885a686a59054a361))).map Grid.toRows)
private def box36647_7_gram310_run32 : Option (Grid 11) := box36647_7_gram310_run32Rows.map Grid.ofRows
private theorem box36647_7_gram310_run32_eq : (box36647_7_gram310_run24.bind (run row36647Orientation.signs 8 0x43a88095a34243a885a686a59854a34243a885a686a5a34243a885a686a59054a361)) = box36647_7_gram310_run32 := by decide +kernel

private def box36647_7_gram310_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram310_run32.bind (run row36647Orientation.signs 8 0x43a88095a34243a885a686a59854a34243a8))).map Grid.toRows)
private def box36647_7_gram310_run40 : Option (Grid 11) := box36647_7_gram310_run40Rows.map Grid.ofRows
private theorem box36647_7_gram310_run40_eq : (box36647_7_gram310_run32.bind (run row36647Orientation.signs 8 0x43a88095a34243a885a686a59854a34243a8)) = box36647_7_gram310_run40 := by decide +kernel

private def box36647_7_gram310_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram310_run40.bind (run row36647Orientation.signs 1 0x43a8))).map Grid.toRows)
private def box36647_7_gram310_run48 : Option (Grid 11) := box36647_7_gram310_run48Rows.map Grid.ofRows
private theorem box36647_7_gram310_run48_eq : (box36647_7_gram310_run40.bind (run row36647Orientation.signs 1 0x43a8)) = box36647_7_gram310_run48 := by decide +kernel

private theorem box36647_7_gram310_run : box36647_7_gram300_right.bind (run row36647Orientation.signs 49 0x43a88095a34243a885a686a59854a34243a885a686a5a34243a885a686a59054a361405163a863725062a321327085a64276317686a5a475617563726072704185a67496957686a576a521a5a175a752405185a6a7657465a2654265716550626052) = box36647_7_gram310_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x43a88095a34243a885a686a59854a34243a885a686a5a34243a885a686a59054a361405163a863725062a321327085a64276317686a5a475617563726072704185a67496957686a576a521a5a175a752405185a6a7657465a2654265716550626052 box36647_7_gram310_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x43a88095a34243a885a686a59854a34243a885a686a5a34243a885a686a59054a361405163a863725062a321327085a64276317686a5a475617563726072704185a67496957686a576a521a5a175a7524051 box36647_7_gram310_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x43a88095a34243a885a686a59854a34243a885a686a5a34243a885a686a59054a361405163a863725062a321327085a64276317686a5a475617563726072704185a6 box36647_7_gram310_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x43a88095a34243a885a686a59854a34243a885a686a5a34243a885a686a59054a361405163a863725062a321327085a64276 box36647_7_gram310_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x43a88095a34243a885a686a59854a34243a885a686a5a34243a885a686a59054a361 box36647_7_gram310_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x43a88095a34243a885a686a59854a34243a8 box36647_7_gram310_run40_eq (box36647_7_gram310_run48_eq))))))

private def box36647_7_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram310_run48 0 0 4 5 (7586189036170) false).map Grid.toRows)
private def box36647_7_gram310_left : Option (Grid 11) := box36647_7_gram310_leftRows.map Grid.ofRows
private theorem box36647_7_gram310_left_eq : splitChild? row36647Orientation.signs box36647_7_gram310_run48 0 0 4 5 (7586189036170) false = box36647_7_gram310_left := by decide +kernel

private def box36647_7_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram310_run48 0 0 4 5 (7586189036170) true).map Grid.toRows)
private def box36647_7_gram310_right : Option (Grid 11) := box36647_7_gram310_rightRows.map Grid.ofRows
private theorem box36647_7_gram310_right_eq : splitChild? row36647Orientation.signs box36647_7_gram310_run48 0 0 4 5 (7586189036170) true = box36647_7_gram310_right := by decide +kernel

private def box36647_7_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram310_left.bind (run row36647Orientation.signs 8 0x652050a660a5a083a07250626052a3613160639761949354915480545062a052605253415041))).map Grid.toRows)
private def box36647_7_gram311_run0 : Option (Grid 11) := box36647_7_gram311_run0Rows.map Grid.ofRows
private theorem box36647_7_gram311_run0_eq : (box36647_7_gram310_left.bind (run row36647Orientation.signs 8 0x652050a660a5a083a07250626052a3613160639761949354915480545062a052605253415041)) = box36647_7_gram311_run0 := by decide +kernel

private def box36647_7_gram311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram311_run0.bind (run row36647Orientation.signs 8 0x652050a660a5a083a07250626052a361316063976194))).map Grid.toRows)
private def box36647_7_gram311_run8 : Option (Grid 11) := box36647_7_gram311_run8Rows.map Grid.ofRows
private theorem box36647_7_gram311_run8_eq : (box36647_7_gram311_run0.bind (run row36647Orientation.signs 8 0x652050a660a5a083a07250626052a361316063976194)) = box36647_7_gram311_run8 := by decide +kernel

private def box36647_7_gram311_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram311_run8.bind (run row36647Orientation.signs 3 0x652050a660a5))).map Grid.toRows)
private def box36647_7_gram311_run16 : Option (Grid 11) := box36647_7_gram311_run16Rows.map Grid.ofRows
private theorem box36647_7_gram311_run16_eq : (box36647_7_gram311_run8.bind (run row36647Orientation.signs 3 0x652050a660a5)) = box36647_7_gram311_run16 := by decide +kernel

private theorem box36647_7_gram311_run : box36647_7_gram310_left.bind (run row36647Orientation.signs 19 0x652050a660a5a083a07250626052a3613160639761949354915480545062a052605253415041) = box36647_7_gram311_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x652050a660a5a083a07250626052a3613160639761949354915480545062a052605253415041 box36647_7_gram311_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x652050a660a5a083a07250626052a361316063976194 box36647_7_gram311_run8_eq (box36647_7_gram311_run16_eq))

def box36647_7_gram311 : Tree 11 := .close 19 0x652050a660a5a083a07250626052a3613160639761949354915480545062a052605253415041
private theorem box36647_7_gram311_checked : box36647_7_gram311.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram310_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram311_run (by decide +kernel)

private def box36647_7_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram310_right.bind (run row36647Orientation.signs 8 0x20515041402121a042969254a083a0626052a34242515041))).map Grid.toRows)
private def box36647_7_gram312_run0 : Option (Grid 11) := box36647_7_gram312_run0Rows.map Grid.ofRows
private theorem box36647_7_gram312_run0_eq : (box36647_7_gram310_right.bind (run row36647Orientation.signs 8 0x20515041402121a042969254a083a0626052a34242515041)) = box36647_7_gram312_run0 := by decide +kernel

private def box36647_7_gram312_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram312_run0.bind (run row36647Orientation.signs 4 0x20515041402121a0))).map Grid.toRows)
private def box36647_7_gram312_run8 : Option (Grid 11) := box36647_7_gram312_run8Rows.map Grid.ofRows
private theorem box36647_7_gram312_run8_eq : (box36647_7_gram312_run0.bind (run row36647Orientation.signs 4 0x20515041402121a0)) = box36647_7_gram312_run8 := by decide +kernel

private theorem box36647_7_gram312_run : box36647_7_gram310_right.bind (run row36647Orientation.signs 12 0x20515041402121a042969254a083a0626052a34242515041) = box36647_7_gram312_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x20515041402121a042969254a083a0626052a34242515041 box36647_7_gram312_run0_eq (box36647_7_gram312_run8_eq)

def box36647_7_gram312 : Tree 11 := .close 12 0x20515041402121a042969254a083a0626052a34242515041
private theorem box36647_7_gram312_checked : box36647_7_gram312.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram310_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram312_run (by decide +kernel)

def box36647_7_gram310 : Tree 11 := .split 49 0x43a88095a34243a885a686a59854a34243a885a686a5a34243a885a686a59054a361405163a863725062a321327085a64276317686a5a475617563726072704185a67496957686a576a521a5a175a752405185a6a7657465a2654265716550626052 4 5 (7586189036170) box36647_7_gram311 box36647_7_gram312
private theorem box36647_7_gram310_checked : box36647_7_gram310.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram300_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram310_run box36647_7_gram310_left_eq box36647_7_gram310_right_eq box36647_7_gram311_checked box36647_7_gram312_checked

def box36647_7_gram300 : Tree 11 := .split 3 0x429686946194 5 6 (184985290096838) box36647_7_gram301 box36647_7_gram310
private theorem box36647_7_gram300_checked : box36647_7_gram300.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram299_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram300_run box36647_7_gram300_left_eq box36647_7_gram300_right_eq box36647_7_gram301_checked box36647_7_gram310_checked

private def box36647_7_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram299_right.bind (run row36647Orientation.signs 3 0x429692a6a964))).map Grid.toRows)
private def box36647_7_gram313_run0 : Option (Grid 11) := box36647_7_gram313_run0Rows.map Grid.ofRows
private theorem box36647_7_gram313_run0_eq : (box36647_7_gram299_right.bind (run row36647Orientation.signs 3 0x429692a6a964)) = box36647_7_gram313_run0 := by decide +kernel

private theorem box36647_7_gram313_run : box36647_7_gram299_right.bind (run row36647Orientation.signs 3 0x429692a6a964) = box36647_7_gram313_run0 :=
  box36647_7_gram313_run0_eq

private def box36647_7_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram313_run0 0 0 4 6 (-159642561373887) false).map Grid.toRows)
private def box36647_7_gram313_left : Option (Grid 11) := box36647_7_gram313_leftRows.map Grid.ofRows
private theorem box36647_7_gram313_left_eq : splitChild? row36647Orientation.signs box36647_7_gram313_run0 0 0 4 6 (-159642561373887) false = box36647_7_gram313_left := by decide +kernel

private def box36647_7_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram313_run0 0 0 4 6 (-159642561373887) true).map Grid.toRows)
private def box36647_7_gram313_right : Option (Grid 11) := box36647_7_gram313_rightRows.map Grid.ofRows
private theorem box36647_7_gram313_right_eq : splitChild? row36647Orientation.signs box36647_7_gram313_run0 0 0 4 6 (-159642561373887) true = box36647_7_gram313_right := by decide +kernel

private def box36647_7_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram313_left.bind (run row36647Orientation.signs 5 0x985485a68694a9649864))).map Grid.toRows)
private def box36647_7_gram314_run0 : Option (Grid 11) := box36647_7_gram314_run0Rows.map Grid.ofRows
private theorem box36647_7_gram314_run0_eq : (box36647_7_gram313_left.bind (run row36647Orientation.signs 5 0x985485a68694a9649864)) = box36647_7_gram314_run0 := by decide +kernel

private theorem box36647_7_gram314_run : box36647_7_gram313_left.bind (run row36647Orientation.signs 5 0x985485a68694a9649864) = box36647_7_gram314_run0 :=
  box36647_7_gram314_run0_eq

private def box36647_7_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram314_run0 0 0 5 6 (184985290096838) false).map Grid.toRows)
private def box36647_7_gram314_left : Option (Grid 11) := box36647_7_gram314_leftRows.map Grid.ofRows
private theorem box36647_7_gram314_left_eq : splitChild? row36647Orientation.signs box36647_7_gram314_run0 0 0 5 6 (184985290096838) false = box36647_7_gram314_left := by decide +kernel

private def box36647_7_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram314_run0 0 0 5 6 (184985290096838) true).map Grid.toRows)
private def box36647_7_gram314_right : Option (Grid 11) := box36647_7_gram314_rightRows.map Grid.ofRows
private theorem box36647_7_gram314_right_eq : splitChild? row36647Orientation.signs box36647_7_gram314_run0 0 0 5 6 (184985290096838) true = box36647_7_gram314_right := by decide +kernel

private def box36647_7_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram314_left.bind (run row36647Orientation.signs 7 0x85a686a4a96482a621a5a465a265))).map Grid.toRows)
private def box36647_7_gram315_run0 : Option (Grid 11) := box36647_7_gram315_run0Rows.map Grid.ofRows
private theorem box36647_7_gram315_run0_eq : (box36647_7_gram314_left.bind (run row36647Orientation.signs 7 0x85a686a4a96482a621a5a465a265)) = box36647_7_gram315_run0 := by decide +kernel

private theorem box36647_7_gram315_run : box36647_7_gram314_left.bind (run row36647Orientation.signs 7 0x85a686a4a96482a621a5a465a265) = box36647_7_gram315_run0 :=
  box36647_7_gram315_run0_eq

private def box36647_7_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram315_run0 0 0 4 5 (7586189036170) false).map Grid.toRows)
private def box36647_7_gram315_left : Option (Grid 11) := box36647_7_gram315_leftRows.map Grid.ofRows
private theorem box36647_7_gram315_left_eq : splitChild? row36647Orientation.signs box36647_7_gram315_run0 0 0 4 5 (7586189036170) false = box36647_7_gram315_left := by decide +kernel

private def box36647_7_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram315_run0 0 0 4 5 (7586189036170) true).map Grid.toRows)
private def box36647_7_gram315_right : Option (Grid 11) := box36647_7_gram315_rightRows.map Grid.ofRows
private theorem box36647_7_gram315_right_eq : splitChild? row36647Orientation.signs box36647_7_gram315_run0 0 0 4 5 (7586189036170) true = box36647_7_gram315_right := by decide +kernel

private def box36647_7_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram315_left.bind (run row36647Orientation.signs 8 0xa28686a4a284a482865285428210421085a982a9a964985481542154805450626052405285a9a46542658065956498548654506260525041))).map Grid.toRows)
private def box36647_7_gram316_run0 : Option (Grid 11) := box36647_7_gram316_run0Rows.map Grid.ofRows
private theorem box36647_7_gram316_run0_eq : (box36647_7_gram315_left.bind (run row36647Orientation.signs 8 0xa28686a4a284a482865285428210421085a982a9a964985481542154805450626052405285a9a46542658065956498548654506260525041)) = box36647_7_gram316_run0 := by decide +kernel

private def box36647_7_gram316_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram316_run0.bind (run row36647Orientation.signs 8 0xa28686a4a284a482865285428210421085a982a9a964985481542154805450626052405285a9a465))).map Grid.toRows)
private def box36647_7_gram316_run8 : Option (Grid 11) := box36647_7_gram316_run8Rows.map Grid.ofRows
private theorem box36647_7_gram316_run8_eq : (box36647_7_gram316_run0.bind (run row36647Orientation.signs 8 0xa28686a4a284a482865285428210421085a982a9a964985481542154805450626052405285a9a465)) = box36647_7_gram316_run8 := by decide +kernel

private def box36647_7_gram316_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram316_run8.bind (run row36647Orientation.signs 8 0xa28686a4a284a482865285428210421085a982a9a9649854))).map Grid.toRows)
private def box36647_7_gram316_run16 : Option (Grid 11) := box36647_7_gram316_run16Rows.map Grid.ofRows
private theorem box36647_7_gram316_run16_eq : (box36647_7_gram316_run8.bind (run row36647Orientation.signs 8 0xa28686a4a284a482865285428210421085a982a9a9649854)) = box36647_7_gram316_run16 := by decide +kernel

private def box36647_7_gram316_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram316_run16.bind (run row36647Orientation.signs 4 0xa28686a4a284a482))).map Grid.toRows)
private def box36647_7_gram316_run24 : Option (Grid 11) := box36647_7_gram316_run24Rows.map Grid.ofRows
private theorem box36647_7_gram316_run24_eq : (box36647_7_gram316_run16.bind (run row36647Orientation.signs 4 0xa28686a4a284a482)) = box36647_7_gram316_run24 := by decide +kernel

private theorem box36647_7_gram316_run : box36647_7_gram315_left.bind (run row36647Orientation.signs 28 0xa28686a4a284a482865285428210421085a982a9a964985481542154805450626052405285a9a46542658065956498548654506260525041) = box36647_7_gram316_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0xa28686a4a284a482865285428210421085a982a9a964985481542154805450626052405285a9a46542658065956498548654506260525041 box36647_7_gram316_run0_eq (run_from_eq row36647Orientation.signs 8 12 0xa28686a4a284a482865285428210421085a982a9a964985481542154805450626052405285a9a465 box36647_7_gram316_run8_eq (run_from_eq row36647Orientation.signs 8 4 0xa28686a4a284a482865285428210421085a982a9a9649854 box36647_7_gram316_run16_eq (box36647_7_gram316_run24_eq)))

def box36647_7_gram316 : Tree 11 := .close 28 0xa28686a4a284a482865285428210421085a982a9a964985481542154805450626052405285a9a46542658065956498548654506260525041
private theorem box36647_7_gram316_checked : box36647_7_gram316.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram315_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram316_run (by decide +kernel)

private def box36647_7_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram315_right.bind (run row36647Orientation.signs 8 0x81408120821040a88054a0614051a021502182a92154615281a98095216561949854915490a185a9426595649854a0625062605242515041))).map Grid.toRows)
private def box36647_7_gram317_run0 : Option (Grid 11) := box36647_7_gram317_run0Rows.map Grid.ofRows
private theorem box36647_7_gram317_run0_eq : (box36647_7_gram315_right.bind (run row36647Orientation.signs 8 0x81408120821040a88054a0614051a021502182a92154615281a98095216561949854915490a185a9426595649854a0625062605242515041)) = box36647_7_gram317_run0 := by decide +kernel

private def box36647_7_gram317_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram317_run0.bind (run row36647Orientation.signs 8 0x81408120821040a88054a0614051a021502182a92154615281a98095216561949854915490a185a9))).map Grid.toRows)
private def box36647_7_gram317_run8 : Option (Grid 11) := box36647_7_gram317_run8Rows.map Grid.ofRows
private theorem box36647_7_gram317_run8_eq : (box36647_7_gram317_run0.bind (run row36647Orientation.signs 8 0x81408120821040a88054a0614051a021502182a92154615281a98095216561949854915490a185a9)) = box36647_7_gram317_run8 := by decide +kernel

private def box36647_7_gram317_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram317_run8.bind (run row36647Orientation.signs 8 0x81408120821040a88054a0614051a021502182a921546152))).map Grid.toRows)
private def box36647_7_gram317_run16 : Option (Grid 11) := box36647_7_gram317_run16Rows.map Grid.ofRows
private theorem box36647_7_gram317_run16_eq : (box36647_7_gram317_run8.bind (run row36647Orientation.signs 8 0x81408120821040a88054a0614051a021502182a921546152)) = box36647_7_gram317_run16 := by decide +kernel

private def box36647_7_gram317_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram317_run16.bind (run row36647Orientation.signs 4 0x81408120821040a8))).map Grid.toRows)
private def box36647_7_gram317_run24 : Option (Grid 11) := box36647_7_gram317_run24Rows.map Grid.ofRows
private theorem box36647_7_gram317_run24_eq : (box36647_7_gram317_run16.bind (run row36647Orientation.signs 4 0x81408120821040a8)) = box36647_7_gram317_run24 := by decide +kernel

private theorem box36647_7_gram317_run : box36647_7_gram315_right.bind (run row36647Orientation.signs 28 0x81408120821040a88054a0614051a021502182a92154615281a98095216561949854915490a185a9426595649854a0625062605242515041) = box36647_7_gram317_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x81408120821040a88054a0614051a021502182a92154615281a98095216561949854915490a185a9426595649854a0625062605242515041 box36647_7_gram317_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x81408120821040a88054a0614051a021502182a92154615281a98095216561949854915490a185a9 box36647_7_gram317_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x81408120821040a88054a0614051a021502182a921546152 box36647_7_gram317_run16_eq (box36647_7_gram317_run24_eq)))

def box36647_7_gram317 : Tree 11 := .close 28 0x81408120821040a88054a0614051a021502182a92154615281a98095216561949854915490a185a9426595649854a0625062605242515041
private theorem box36647_7_gram317_checked : box36647_7_gram317.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram315_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram317_run (by decide +kernel)

def box36647_7_gram315 : Tree 11 := .split 7 0x85a686a4a96482a621a5a465a265 4 5 (7586189036170) box36647_7_gram316 box36647_7_gram317
private theorem box36647_7_gram315_checked : box36647_7_gram315.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram314_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram315_run box36647_7_gram315_left_eq box36647_7_gram315_right_eq box36647_7_gram316_checked box36647_7_gram317_checked

private def box36647_7_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram314_right.bind (run row36647Orientation.signs 8 0x5062605285a992a6927676a521a5a96498545062605285a985a682a6a465a265956450626052))).map Grid.toRows)
private def box36647_7_gram318_run0 : Option (Grid 11) := box36647_7_gram318_run0Rows.map Grid.ofRows
private theorem box36647_7_gram318_run0_eq : (box36647_7_gram314_right.bind (run row36647Orientation.signs 8 0x5062605285a992a6927676a521a5a96498545062605285a985a682a6a465a265956450626052)) = box36647_7_gram318_run0 := by decide +kernel

private def box36647_7_gram318_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram318_run0.bind (run row36647Orientation.signs 8 0x5062605285a992a6927676a521a5a964985450626052))).map Grid.toRows)
private def box36647_7_gram318_run8 : Option (Grid 11) := box36647_7_gram318_run8Rows.map Grid.ofRows
private theorem box36647_7_gram318_run8_eq : (box36647_7_gram318_run0.bind (run row36647Orientation.signs 8 0x5062605285a992a6927676a521a5a964985450626052)) = box36647_7_gram318_run8 := by decide +kernel

private def box36647_7_gram318_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram318_run8.bind (run row36647Orientation.signs 3 0x5062605285a9))).map Grid.toRows)
private def box36647_7_gram318_run16 : Option (Grid 11) := box36647_7_gram318_run16Rows.map Grid.ofRows
private theorem box36647_7_gram318_run16_eq : (box36647_7_gram318_run8.bind (run row36647Orientation.signs 3 0x5062605285a9)) = box36647_7_gram318_run16 := by decide +kernel

private theorem box36647_7_gram318_run : box36647_7_gram314_right.bind (run row36647Orientation.signs 19 0x5062605285a992a6927676a521a5a96498545062605285a985a682a6a465a265956450626052) = box36647_7_gram318_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x5062605285a992a6927676a521a5a96498545062605285a985a682a6a465a265956450626052 box36647_7_gram318_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x5062605285a992a6927676a521a5a964985450626052 box36647_7_gram318_run8_eq (box36647_7_gram318_run16_eq))

private def box36647_7_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram318_run16 0 0 4 5 (7586189036170) false).map Grid.toRows)
private def box36647_7_gram318_left : Option (Grid 11) := box36647_7_gram318_leftRows.map Grid.ofRows
private theorem box36647_7_gram318_left_eq : splitChild? row36647Orientation.signs box36647_7_gram318_run16 0 0 4 5 (7586189036170) false = box36647_7_gram318_left := by decide +kernel

private def box36647_7_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram318_run16 0 0 4 5 (7586189036170) true).map Grid.toRows)
private def box36647_7_gram318_right : Option (Grid 11) := box36647_7_gram318_rightRows.map Grid.ofRows
private theorem box36647_7_gram318_right_eq : splitChild? row36647Orientation.signs box36647_7_gram318_run16 0 0 4 5 (7586189036170) true = box36647_7_gram318_right := by decide +kernel

private def box36647_7_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram318_left.bind (run row36647Orientation.signs 8 0xa984a96498a2a4828210421082a98095a465426595649854815490545062605240515041))).map Grid.toRows)
private def box36647_7_gram319_run0 : Option (Grid 11) := box36647_7_gram319_run0Rows.map Grid.ofRows
private theorem box36647_7_gram319_run0_eq : (box36647_7_gram318_left.bind (run row36647Orientation.signs 8 0xa984a96498a2a4828210421082a98095a465426595649854815490545062605240515041)) = box36647_7_gram319_run0 := by decide +kernel

private def box36647_7_gram319_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram319_run0.bind (run row36647Orientation.signs 8 0xa984a96498a2a4828210421082a98095a4654265))).map Grid.toRows)
private def box36647_7_gram319_run8 : Option (Grid 11) := box36647_7_gram319_run8Rows.map Grid.ofRows
private theorem box36647_7_gram319_run8_eq : (box36647_7_gram319_run0.bind (run row36647Orientation.signs 8 0xa984a96498a2a4828210421082a98095a4654265)) = box36647_7_gram319_run8 := by decide +kernel

private def box36647_7_gram319_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram319_run8.bind (run row36647Orientation.signs 2 0xa984a964))).map Grid.toRows)
private def box36647_7_gram319_run16 : Option (Grid 11) := box36647_7_gram319_run16Rows.map Grid.ofRows
private theorem box36647_7_gram319_run16_eq : (box36647_7_gram319_run8.bind (run row36647Orientation.signs 2 0xa984a964)) = box36647_7_gram319_run16 := by decide +kernel

private theorem box36647_7_gram319_run : box36647_7_gram318_left.bind (run row36647Orientation.signs 18 0xa984a96498a2a4828210421082a98095a465426595649854815490545062605240515041) = box36647_7_gram319_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0xa984a96498a2a4828210421082a98095a465426595649854815490545062605240515041 box36647_7_gram319_run0_eq (run_from_eq row36647Orientation.signs 8 2 0xa984a96498a2a4828210421082a98095a4654265 box36647_7_gram319_run8_eq (box36647_7_gram319_run16_eq))

def box36647_7_gram319 : Tree 11 := .close 18 0xa984a96498a2a4828210421082a98095a465426595649854815490545062605240515041
private theorem box36647_7_gram319_checked : box36647_7_gram319.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram318_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram319_run (by decide +kernel)

private def box36647_7_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram318_right.bind (run row36647Orientation.signs 8 0x1052504240818120821082a942968195809598549254915450626052905185a94296956492545062605242515041))).map Grid.toRows)
private def box36647_7_gram320_run0 : Option (Grid 11) := box36647_7_gram320_run0Rows.map Grid.ofRows
private theorem box36647_7_gram320_run0_eq : (box36647_7_gram318_right.bind (run row36647Orientation.signs 8 0x1052504240818120821082a942968195809598549254915450626052905185a94296956492545062605242515041)) = box36647_7_gram320_run0 := by decide +kernel

private def box36647_7_gram320_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram320_run0.bind (run row36647Orientation.signs 8 0x1052504240818120821082a9429681958095985492549154506260529051))).map Grid.toRows)
private def box36647_7_gram320_run8 : Option (Grid 11) := box36647_7_gram320_run8Rows.map Grid.ofRows
private theorem box36647_7_gram320_run8_eq : (box36647_7_gram320_run0.bind (run row36647Orientation.signs 8 0x1052504240818120821082a9429681958095985492549154506260529051)) = box36647_7_gram320_run8 := by decide +kernel

private def box36647_7_gram320_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram320_run8.bind (run row36647Orientation.signs 7 0x1052504240818120821082a94296))).map Grid.toRows)
private def box36647_7_gram320_run16 : Option (Grid 11) := box36647_7_gram320_run16Rows.map Grid.ofRows
private theorem box36647_7_gram320_run16_eq : (box36647_7_gram320_run8.bind (run row36647Orientation.signs 7 0x1052504240818120821082a94296)) = box36647_7_gram320_run16 := by decide +kernel

private theorem box36647_7_gram320_run : box36647_7_gram318_right.bind (run row36647Orientation.signs 23 0x1052504240818120821082a942968195809598549254915450626052905185a94296956492545062605242515041) = box36647_7_gram320_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x1052504240818120821082a942968195809598549254915450626052905185a94296956492545062605242515041 box36647_7_gram320_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x1052504240818120821082a9429681958095985492549154506260529051 box36647_7_gram320_run8_eq (box36647_7_gram320_run16_eq))

def box36647_7_gram320 : Tree 11 := .close 23 0x1052504240818120821082a942968195809598549254915450626052905185a94296956492545062605242515041
private theorem box36647_7_gram320_checked : box36647_7_gram320.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram318_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram320_run (by decide +kernel)

def box36647_7_gram318 : Tree 11 := .split 19 0x5062605285a992a6927676a521a5a96498545062605285a985a682a6a465a265956450626052 4 5 (7586189036170) box36647_7_gram319 box36647_7_gram320
private theorem box36647_7_gram318_checked : box36647_7_gram318.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram314_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram318_run box36647_7_gram318_left_eq box36647_7_gram318_right_eq box36647_7_gram319_checked box36647_7_gram320_checked

def box36647_7_gram314 : Tree 11 := .split 5 0x985485a68694a9649864 5 6 (184985290096838) box36647_7_gram315 box36647_7_gram318
private theorem box36647_7_gram314_checked : box36647_7_gram314.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram313_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram314_run box36647_7_gram314_left_eq box36647_7_gram314_right_eq box36647_7_gram315_checked box36647_7_gram318_checked

private def box36647_7_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram313_right.bind (run row36647Orientation.signs 1 0x9864))).map Grid.toRows)
private def box36647_7_gram321_run0 : Option (Grid 11) := box36647_7_gram321_run0Rows.map Grid.ofRows
private theorem box36647_7_gram321_run0_eq : (box36647_7_gram313_right.bind (run row36647Orientation.signs 1 0x9864)) = box36647_7_gram321_run0 := by decide +kernel

private theorem box36647_7_gram321_run : box36647_7_gram313_right.bind (run row36647Orientation.signs 1 0x9864) = box36647_7_gram321_run0 :=
  box36647_7_gram321_run0_eq

private def box36647_7_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram321_run0 0 0 5 6 (184985290096838) false).map Grid.toRows)
private def box36647_7_gram321_left : Option (Grid 11) := box36647_7_gram321_leftRows.map Grid.ofRows
private theorem box36647_7_gram321_left_eq : splitChild? row36647Orientation.signs box36647_7_gram321_run0 0 0 5 6 (184985290096838) false = box36647_7_gram321_left := by decide +kernel

private def box36647_7_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram321_run0 0 0 5 6 (184985290096838) true).map Grid.toRows)
private def box36647_7_gram321_right : Option (Grid 11) := box36647_7_gram321_rightRows.map Grid.ofRows
private theorem box36647_7_gram321_right_eq : splitChild? row36647Orientation.signs box36647_7_gram321_run0 0 0 5 6 (184985290096838) true = box36647_7_gram321_right := by decide +kernel

private def box36647_7_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram321_left.bind (run row36647Orientation.signs 5 0x85a686a4a964a4654265))).map Grid.toRows)
private def box36647_7_gram322_run0 : Option (Grid 11) := box36647_7_gram322_run0Rows.map Grid.ofRows
private theorem box36647_7_gram322_run0_eq : (box36647_7_gram321_left.bind (run row36647Orientation.signs 5 0x85a686a4a964a4654265)) = box36647_7_gram322_run0 := by decide +kernel

private theorem box36647_7_gram322_run : box36647_7_gram321_left.bind (run row36647Orientation.signs 5 0x85a686a4a964a4654265) = box36647_7_gram322_run0 :=
  box36647_7_gram322_run0_eq

private def box36647_7_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram322_run0 0 0 4 5 (7586189036170) false).map Grid.toRows)
private def box36647_7_gram322_left : Option (Grid 11) := box36647_7_gram322_leftRows.map Grid.ofRows
private theorem box36647_7_gram322_left_eq : splitChild? row36647Orientation.signs box36647_7_gram322_run0 0 0 4 5 (7586189036170) false = box36647_7_gram322_left := by decide +kernel

private def box36647_7_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram322_run0 0 0 4 5 (7586189036170) true).map Grid.toRows)
private def box36647_7_gram322_right : Option (Grid 11) := box36647_7_gram322_rightRows.map Grid.ofRows
private theorem box36647_7_gram322_right_eq : splitChild? row36647Orientation.signs box36647_7_gram322_run0 0 0 4 5 (7586189036170) true = box36647_7_gram322_right := by decide +kernel

private def box36647_7_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram322_left.bind (run row36647Orientation.signs 8 0x60989086908586a498549054605240525042421085a9a465426595649854215450626052405242515041))).map Grid.toRows)
private def box36647_7_gram323_run0 : Option (Grid 11) := box36647_7_gram323_run0Rows.map Grid.ofRows
private theorem box36647_7_gram323_run0_eq : (box36647_7_gram322_left.bind (run row36647Orientation.signs 8 0x60989086908586a498549054605240525042421085a9a465426595649854215450626052405242515041)) = box36647_7_gram323_run0 := by decide +kernel

private def box36647_7_gram323_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram323_run0.bind (run row36647Orientation.signs 8 0x60989086908586a498549054605240525042421085a9a4654265))).map Grid.toRows)
private def box36647_7_gram323_run8 : Option (Grid 11) := box36647_7_gram323_run8Rows.map Grid.ofRows
private theorem box36647_7_gram323_run8_eq : (box36647_7_gram323_run0.bind (run row36647Orientation.signs 8 0x60989086908586a498549054605240525042421085a9a4654265)) = box36647_7_gram323_run8 := by decide +kernel

private def box36647_7_gram323_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram323_run8.bind (run row36647Orientation.signs 5 0x60989086908586a49854))).map Grid.toRows)
private def box36647_7_gram323_run16 : Option (Grid 11) := box36647_7_gram323_run16Rows.map Grid.ofRows
private theorem box36647_7_gram323_run16_eq : (box36647_7_gram323_run8.bind (run row36647Orientation.signs 5 0x60989086908586a49854)) = box36647_7_gram323_run16 := by decide +kernel

private theorem box36647_7_gram323_run : box36647_7_gram322_left.bind (run row36647Orientation.signs 21 0x60989086908586a498549054605240525042421085a9a465426595649854215450626052405242515041) = box36647_7_gram323_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x60989086908586a498549054605240525042421085a9a465426595649854215450626052405242515041 box36647_7_gram323_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x60989086908586a498549054605240525042421085a9a4654265 box36647_7_gram323_run8_eq (box36647_7_gram323_run16_eq))

def box36647_7_gram323 : Tree 11 := .close 21 0x60989086908586a498549054605240525042421085a9a465426595649854215450626052405242515041
private theorem box36647_7_gram323_checked : box36647_7_gram323.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram322_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram323_run (by decide +kernel)

private def box36647_7_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram322_right.bind (run row36647Orientation.signs 2 0x52644251))).map Grid.toRows)
private def box36647_7_gram324_run0 : Option (Grid 11) := box36647_7_gram324_run0Rows.map Grid.ofRows
private theorem box36647_7_gram324_run0_eq : (box36647_7_gram322_right.bind (run row36647Orientation.signs 2 0x52644251)) = box36647_7_gram324_run0 := by decide +kernel

private theorem box36647_7_gram324_run : box36647_7_gram322_right.bind (run row36647Orientation.signs 2 0x52644251) = box36647_7_gram324_run0 :=
  box36647_7_gram324_run0_eq

def box36647_7_gram324 : Tree 11 := .close 2 0x52644251
private theorem box36647_7_gram324_checked : box36647_7_gram324.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram322_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram324_run (by decide +kernel)

def box36647_7_gram322 : Tree 11 := .split 5 0x85a686a4a964a4654265 4 5 (7586189036170) box36647_7_gram323 box36647_7_gram324
private theorem box36647_7_gram322_checked : box36647_7_gram322.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram321_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram322_run box36647_7_gram322_left_eq box36647_7_gram322_right_eq box36647_7_gram323_checked box36647_7_gram324_checked

private def box36647_7_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram321_right.bind (run row36647Orientation.signs 8 0x85a9985485a621a586a4a96482a6a465a26542659564))).map Grid.toRows)
private def box36647_7_gram325_run0 : Option (Grid 11) := box36647_7_gram325_run0Rows.map Grid.ofRows
private theorem box36647_7_gram325_run0_eq : (box36647_7_gram321_right.bind (run row36647Orientation.signs 8 0x85a9985485a621a586a4a96482a6a465a26542659564)) = box36647_7_gram325_run0 := by decide +kernel

private def box36647_7_gram325_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram325_run0.bind (run row36647Orientation.signs 3 0x85a9985485a6))).map Grid.toRows)
private def box36647_7_gram325_run8 : Option (Grid 11) := box36647_7_gram325_run8Rows.map Grid.ofRows
private theorem box36647_7_gram325_run8_eq : (box36647_7_gram325_run0.bind (run row36647Orientation.signs 3 0x85a9985485a6)) = box36647_7_gram325_run8 := by decide +kernel

private theorem box36647_7_gram325_run : box36647_7_gram321_right.bind (run row36647Orientation.signs 11 0x85a9985485a621a586a4a96482a6a465a26542659564) = box36647_7_gram325_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x85a9985485a621a586a4a96482a6a465a26542659564 box36647_7_gram325_run0_eq (box36647_7_gram325_run8_eq)

private def box36647_7_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram325_run8 0 0 4 5 (7586189036170) false).map Grid.toRows)
private def box36647_7_gram325_left : Option (Grid 11) := box36647_7_gram325_leftRows.map Grid.ofRows
private theorem box36647_7_gram325_left_eq : splitChild? row36647Orientation.signs box36647_7_gram325_run8 0 0 4 5 (7586189036170) false = box36647_7_gram325_left := by decide +kernel

private def box36647_7_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram325_run8 0 0 4 5 (7586189036170) true).map Grid.toRows)
private def box36647_7_gram325_right : Option (Grid 11) := box36647_7_gram325_rightRows.map Grid.ofRows
private theorem box36647_7_gram325_right_eq : splitChild? row36647Orientation.signs box36647_7_gram325_run8 0 0 4 5 (7586189036170) true = box36647_7_gram325_right := by decide +kernel

private def box36647_7_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram325_left.bind (run row36647Orientation.signs 8 0x209692869086908586a49854a482605250428210421085a982a980954265956498548154905450626052405242515041))).map Grid.toRows)
private def box36647_7_gram326_run0 : Option (Grid 11) := box36647_7_gram326_run0Rows.map Grid.ofRows
private theorem box36647_7_gram326_run0_eq : (box36647_7_gram325_left.bind (run row36647Orientation.signs 8 0x209692869086908586a49854a482605250428210421085a982a980954265956498548154905450626052405242515041)) = box36647_7_gram326_run0 := by decide +kernel

private def box36647_7_gram326_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram326_run0.bind (run row36647Orientation.signs 8 0x209692869086908586a49854a482605250428210421085a982a9809542659564))).map Grid.toRows)
private def box36647_7_gram326_run8 : Option (Grid 11) := box36647_7_gram326_run8Rows.map Grid.ofRows
private theorem box36647_7_gram326_run8_eq : (box36647_7_gram326_run0.bind (run row36647Orientation.signs 8 0x209692869086908586a49854a482605250428210421085a982a9809542659564)) = box36647_7_gram326_run8 := by decide +kernel

private def box36647_7_gram326_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram326_run8.bind (run row36647Orientation.signs 8 0x209692869086908586a49854a4826052))).map Grid.toRows)
private def box36647_7_gram326_run16 : Option (Grid 11) := box36647_7_gram326_run16Rows.map Grid.ofRows
private theorem box36647_7_gram326_run16_eq : (box36647_7_gram326_run8.bind (run row36647Orientation.signs 8 0x209692869086908586a49854a4826052)) = box36647_7_gram326_run16 := by decide +kernel

private theorem box36647_7_gram326_run : box36647_7_gram325_left.bind (run row36647Orientation.signs 24 0x209692869086908586a49854a482605250428210421085a982a980954265956498548154905450626052405242515041) = box36647_7_gram326_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x209692869086908586a49854a482605250428210421085a982a980954265956498548154905450626052405242515041 box36647_7_gram326_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x209692869086908586a49854a482605250428210421085a982a9809542659564 box36647_7_gram326_run8_eq (box36647_7_gram326_run16_eq))

def box36647_7_gram326 : Tree 11 := .close 24 0x209692869086908586a49854a482605250428210421085a982a980954265956498548154905450626052405242515041
private theorem box36647_7_gram326_checked : box36647_7_gram326.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram325_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram326_run (by decide +kernel)

private def box36647_7_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram325_right.bind (run row36647Orientation.signs 8 0x80414021812082104296819580958254915421549562504290514051426521656194956492649854925491545062605242515041))).map Grid.toRows)
private def box36647_7_gram327_run0 : Option (Grid 11) := box36647_7_gram327_run0Rows.map Grid.ofRows
private theorem box36647_7_gram327_run0_eq : (box36647_7_gram325_right.bind (run row36647Orientation.signs 8 0x80414021812082104296819580958254915421549562504290514051426521656194956492649854925491545062605242515041)) = box36647_7_gram327_run0 := by decide +kernel

private def box36647_7_gram327_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram327_run0.bind (run row36647Orientation.signs 8 0x804140218120821042968195809582549154215495625042905140514265216561949564))).map Grid.toRows)
private def box36647_7_gram327_run8 : Option (Grid 11) := box36647_7_gram327_run8Rows.map Grid.ofRows
private theorem box36647_7_gram327_run8_eq : (box36647_7_gram327_run0.bind (run row36647Orientation.signs 8 0x804140218120821042968195809582549154215495625042905140514265216561949564)) = box36647_7_gram327_run8 := by decide +kernel

private def box36647_7_gram327_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram327_run8.bind (run row36647Orientation.signs 8 0x8041402181208210429681958095825491542154))).map Grid.toRows)
private def box36647_7_gram327_run16 : Option (Grid 11) := box36647_7_gram327_run16Rows.map Grid.ofRows
private theorem box36647_7_gram327_run16_eq : (box36647_7_gram327_run8.bind (run row36647Orientation.signs 8 0x8041402181208210429681958095825491542154)) = box36647_7_gram327_run16 := by decide +kernel

private def box36647_7_gram327_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram327_run16.bind (run row36647Orientation.signs 2 0x80414021))).map Grid.toRows)
private def box36647_7_gram327_run24 : Option (Grid 11) := box36647_7_gram327_run24Rows.map Grid.ofRows
private theorem box36647_7_gram327_run24_eq : (box36647_7_gram327_run16.bind (run row36647Orientation.signs 2 0x80414021)) = box36647_7_gram327_run24 := by decide +kernel

private theorem box36647_7_gram327_run : box36647_7_gram325_right.bind (run row36647Orientation.signs 26 0x80414021812082104296819580958254915421549562504290514051426521656194956492649854925491545062605242515041) = box36647_7_gram327_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x80414021812082104296819580958254915421549562504290514051426521656194956492649854925491545062605242515041 box36647_7_gram327_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x804140218120821042968195809582549154215495625042905140514265216561949564 box36647_7_gram327_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x8041402181208210429681958095825491542154 box36647_7_gram327_run16_eq (box36647_7_gram327_run24_eq)))

def box36647_7_gram327 : Tree 11 := .close 26 0x80414021812082104296819580958254915421549562504290514051426521656194956492649854925491545062605242515041
private theorem box36647_7_gram327_checked : box36647_7_gram327.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram325_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram327_run (by decide +kernel)

def box36647_7_gram325 : Tree 11 := .split 11 0x85a9985485a621a586a4a96482a6a465a26542659564 4 5 (7586189036170) box36647_7_gram326 box36647_7_gram327
private theorem box36647_7_gram325_checked : box36647_7_gram325.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram321_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram325_run box36647_7_gram325_left_eq box36647_7_gram325_right_eq box36647_7_gram326_checked box36647_7_gram327_checked

def box36647_7_gram321 : Tree 11 := .split 1 0x9864 5 6 (184985290096838) box36647_7_gram322 box36647_7_gram325
private theorem box36647_7_gram321_checked : box36647_7_gram321.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram313_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram321_run box36647_7_gram321_left_eq box36647_7_gram321_right_eq box36647_7_gram322_checked box36647_7_gram325_checked

def box36647_7_gram313 : Tree 11 := .split 3 0x429692a6a964 4 6 (-159642561373887) box36647_7_gram314 box36647_7_gram321
private theorem box36647_7_gram313_checked : box36647_7_gram313.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram299_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram313_run box36647_7_gram313_left_eq box36647_7_gram313_right_eq box36647_7_gram314_checked box36647_7_gram321_checked

def box36647_7_gram299 : Tree 11 := .split 4 0x90419154a4514051 4 6 (-172313925735363) box36647_7_gram300 box36647_7_gram313
private theorem box36647_7_gram299_checked : box36647_7_gram299.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram298_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram299_run box36647_7_gram299_left_eq box36647_7_gram299_right_eq box36647_7_gram300_checked box36647_7_gram313_checked

private def box36647_7_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram298_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_7_gram328_run0 : Option (Grid 11) := box36647_7_gram328_run0Rows.map Grid.ofRows
private theorem box36647_7_gram328_run0_eq : (box36647_7_gram298_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_7_gram328_run0 := by decide +kernel

private theorem box36647_7_gram328_run : box36647_7_gram298_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_7_gram328_run0 :=
  box36647_7_gram328_run0_eq

private def box36647_7_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram328_run0 0 0 4 6 (-172313925735363) false).map Grid.toRows)
private def box36647_7_gram328_left : Option (Grid 11) := box36647_7_gram328_leftRows.map Grid.ofRows
private theorem box36647_7_gram328_left_eq : splitChild? row36647Orientation.signs box36647_7_gram328_run0 0 0 4 6 (-172313925735363) false = box36647_7_gram328_left := by decide +kernel

private def box36647_7_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram328_run0 0 0 4 6 (-172313925735363) true).map Grid.toRows)
private def box36647_7_gram328_right : Option (Grid 11) := box36647_7_gram328_rightRows.map Grid.ofRows
private theorem box36647_7_gram328_right_eq : splitChild? row36647Orientation.signs box36647_7_gram328_run0 0 0 4 6 (-172313925735363) true = box36647_7_gram328_right := by decide +kernel

private def box36647_7_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram328_left.bind (run row36647Orientation.signs 8 0x429692544296925442969254429692a1a964915485a682a6a4967496746586949564))).map Grid.toRows)
private def box36647_7_gram329_run0 : Option (Grid 11) := box36647_7_gram329_run0Rows.map Grid.ofRows
private theorem box36647_7_gram329_run0_eq : (box36647_7_gram328_left.bind (run row36647Orientation.signs 8 0x429692544296925442969254429692a1a964915485a682a6a4967496746586949564)) = box36647_7_gram329_run0 := by decide +kernel

private def box36647_7_gram329_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram329_run0.bind (run row36647Orientation.signs 8 0x429692544296925442969254429692a1a964))).map Grid.toRows)
private def box36647_7_gram329_run8 : Option (Grid 11) := box36647_7_gram329_run8Rows.map Grid.ofRows
private theorem box36647_7_gram329_run8_eq : (box36647_7_gram329_run0.bind (run row36647Orientation.signs 8 0x429692544296925442969254429692a1a964)) = box36647_7_gram329_run8 := by decide +kernel

private def box36647_7_gram329_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram329_run8.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_7_gram329_run16 : Option (Grid 11) := box36647_7_gram329_run16Rows.map Grid.ofRows
private theorem box36647_7_gram329_run16_eq : (box36647_7_gram329_run8.bind (run row36647Orientation.signs 1 0x4296)) = box36647_7_gram329_run16 := by decide +kernel

private theorem box36647_7_gram329_run : box36647_7_gram328_left.bind (run row36647Orientation.signs 17 0x429692544296925442969254429692a1a964915485a682a6a4967496746586949564) = box36647_7_gram329_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x429692544296925442969254429692a1a964915485a682a6a4967496746586949564 box36647_7_gram329_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x429692544296925442969254429692a1a964 box36647_7_gram329_run8_eq (box36647_7_gram329_run16_eq))

private def box36647_7_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram329_run16 0 0 4 5 (32928917759122) false).map Grid.toRows)
private def box36647_7_gram329_left : Option (Grid 11) := box36647_7_gram329_leftRows.map Grid.ofRows
private theorem box36647_7_gram329_left_eq : splitChild? row36647Orientation.signs box36647_7_gram329_run16 0 0 4 5 (32928917759122) false = box36647_7_gram329_left := by decide +kernel

private def box36647_7_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram329_run16 0 0 4 5 (32928917759122) true).map Grid.toRows)
private def box36647_7_gram329_right : Option (Grid 11) := box36647_7_gram329_rightRows.map Grid.ofRows
private theorem box36647_7_gram329_right_eq : splitChild? row36647Orientation.signs box36647_7_gram329_run16 0 0 4 5 (32928917759122) true = box36647_7_gram329_right := by decide +kernel

private def box36647_7_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram329_left.bind (run row36647Orientation.signs 8 0x85a99154815421549562a96185a921a94296819561949854925491549562a96185a961949854925491549562a96142966194925491549562429692549562429692549562425121a9429692549562a961425121a94296925491549562a961425121a942966194925491549562a96142514296619421949254915495624296925442969564925442514051))).map Grid.toRows)
private def box36647_7_gram330_run0 : Option (Grid 11) := box36647_7_gram330_run0Rows.map Grid.ofRows
private theorem box36647_7_gram330_run0_eq : (box36647_7_gram329_left.bind (run row36647Orientation.signs 8 0x85a99154815421549562a96185a921a94296819561949854925491549562a96185a961949854925491549562a96142966194925491549562429692549562429692549562425121a9429692549562a961425121a94296925491549562a961425121a942966194925491549562a96142514296619421949254915495624296925442969564925442514051)) = box36647_7_gram330_run0 := by decide +kernel

private def box36647_7_gram330_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram330_run0.bind (run row36647Orientation.signs 8 0x85a99154815421549562a96185a921a94296819561949854925491549562a96185a961949854925491549562a96142966194925491549562429692549562429692549562425121a9429692549562a961425121a94296925491549562a961425121a942966194925491549562a961425142966194219492549154))).map Grid.toRows)
private def box36647_7_gram330_run8 : Option (Grid 11) := box36647_7_gram330_run8Rows.map Grid.ofRows
private theorem box36647_7_gram330_run8_eq : (box36647_7_gram330_run0.bind (run row36647Orientation.signs 8 0x85a99154815421549562a96185a921a94296819561949854925491549562a96185a961949854925491549562a96142966194925491549562429692549562429692549562425121a9429692549562a961425121a94296925491549562a961425121a942966194925491549562a961425142966194219492549154)) = box36647_7_gram330_run8 := by decide +kernel

private def box36647_7_gram330_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram330_run8.bind (run row36647Orientation.signs 8 0x85a99154815421549562a96185a921a94296819561949854925491549562a96185a961949854925491549562a96142966194925491549562429692549562429692549562425121a9429692549562a961425121a94296925491549562a961425121a94296619492549154))).map Grid.toRows)
private def box36647_7_gram330_run16 : Option (Grid 11) := box36647_7_gram330_run16Rows.map Grid.ofRows
private theorem box36647_7_gram330_run16_eq : (box36647_7_gram330_run8.bind (run row36647Orientation.signs 8 0x85a99154815421549562a96185a921a94296819561949854925491549562a96185a961949854925491549562a96142966194925491549562429692549562429692549562425121a9429692549562a961425121a94296925491549562a961425121a94296619492549154)) = box36647_7_gram330_run16 := by decide +kernel

private def box36647_7_gram330_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram330_run16.bind (run row36647Orientation.signs 8 0x85a99154815421549562a96185a921a94296819561949854925491549562a96185a961949854925491549562a96142966194925491549562429692549562429692549562425121a9429692549562a961425121a9429692549154))).map Grid.toRows)
private def box36647_7_gram330_run24 : Option (Grid 11) := box36647_7_gram330_run24Rows.map Grid.ofRows
private theorem box36647_7_gram330_run24_eq : (box36647_7_gram330_run16.bind (run row36647Orientation.signs 8 0x85a99154815421549562a96185a921a94296819561949854925491549562a96185a961949854925491549562a96142966194925491549562429692549562429692549562425121a9429692549562a961425121a9429692549154)) = box36647_7_gram330_run24 := by decide +kernel

private def box36647_7_gram330_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram330_run24.bind (run row36647Orientation.signs 8 0x85a99154815421549562a96185a921a94296819561949854925491549562a96185a961949854925491549562a96142966194925491549562429692549562429692549562425121a94296))).map Grid.toRows)
private def box36647_7_gram330_run32 : Option (Grid 11) := box36647_7_gram330_run32Rows.map Grid.ofRows
private theorem box36647_7_gram330_run32_eq : (box36647_7_gram330_run24.bind (run row36647Orientation.signs 8 0x85a99154815421549562a96185a921a94296819561949854925491549562a96185a961949854925491549562a96142966194925491549562429692549562429692549562425121a94296)) = box36647_7_gram330_run32 := by decide +kernel

private def box36647_7_gram330_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram330_run32.bind (run row36647Orientation.signs 8 0x85a99154815421549562a96185a921a94296819561949854925491549562a96185a961949854925491549562a961429661949254915495624296))).map Grid.toRows)
private def box36647_7_gram330_run40 : Option (Grid 11) := box36647_7_gram330_run40Rows.map Grid.ofRows
private theorem box36647_7_gram330_run40_eq : (box36647_7_gram330_run32.bind (run row36647Orientation.signs 8 0x85a99154815421549562a96185a921a94296819561949854925491549562a96185a961949854925491549562a961429661949254915495624296)) = box36647_7_gram330_run40 := by decide +kernel

private def box36647_7_gram330_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram330_run40.bind (run row36647Orientation.signs 8 0x85a99154815421549562a96185a921a94296819561949854925491549562a96185a96194985492549154))).map Grid.toRows)
private def box36647_7_gram330_run48 : Option (Grid 11) := box36647_7_gram330_run48Rows.map Grid.ofRows
private theorem box36647_7_gram330_run48_eq : (box36647_7_gram330_run40.bind (run row36647Orientation.signs 8 0x85a99154815421549562a96185a921a94296819561949854925491549562a96185a96194985492549154)) = box36647_7_gram330_run48 := by decide +kernel

private def box36647_7_gram330_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram330_run48.bind (run row36647Orientation.signs 8 0x85a99154815421549562a96185a921a942968195619498549254))).map Grid.toRows)
private def box36647_7_gram330_run56 : Option (Grid 11) := box36647_7_gram330_run56Rows.map Grid.ofRows
private theorem box36647_7_gram330_run56_eq : (box36647_7_gram330_run48.bind (run row36647Orientation.signs 8 0x85a99154815421549562a96185a921a942968195619498549254)) = box36647_7_gram330_run56 := by decide +kernel

private def box36647_7_gram330_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram330_run56.bind (run row36647Orientation.signs 5 0x85a99154815421549562))).map Grid.toRows)
private def box36647_7_gram330_run64 : Option (Grid 11) := box36647_7_gram330_run64Rows.map Grid.ofRows
private theorem box36647_7_gram330_run64_eq : (box36647_7_gram330_run56.bind (run row36647Orientation.signs 5 0x85a99154815421549562)) = box36647_7_gram330_run64 := by decide +kernel

private theorem box36647_7_gram330_run : box36647_7_gram329_left.bind (run row36647Orientation.signs 69 0x85a99154815421549562a96185a921a94296819561949854925491549562a96185a961949854925491549562a96142966194925491549562429692549562429692549562425121a9429692549562a961425121a94296925491549562a961425121a942966194925491549562a96142514296619421949254915495624296925442969564925442514051) = box36647_7_gram330_run64 :=
  run_from_eq row36647Orientation.signs 8 61 0x85a99154815421549562a96185a921a94296819561949854925491549562a96185a961949854925491549562a96142966194925491549562429692549562429692549562425121a9429692549562a961425121a94296925491549562a961425121a942966194925491549562a96142514296619421949254915495624296925442969564925442514051 box36647_7_gram330_run0_eq (run_from_eq row36647Orientation.signs 8 53 0x85a99154815421549562a96185a921a94296819561949854925491549562a96185a961949854925491549562a96142966194925491549562429692549562429692549562425121a9429692549562a961425121a94296925491549562a961425121a942966194925491549562a961425142966194219492549154 box36647_7_gram330_run8_eq (run_from_eq row36647Orientation.signs 8 45 0x85a99154815421549562a96185a921a94296819561949854925491549562a96185a961949854925491549562a96142966194925491549562429692549562429692549562425121a9429692549562a961425121a94296925491549562a961425121a94296619492549154 box36647_7_gram330_run16_eq (run_from_eq row36647Orientation.signs 8 37 0x85a99154815421549562a96185a921a94296819561949854925491549562a96185a961949854925491549562a96142966194925491549562429692549562429692549562425121a9429692549562a961425121a9429692549154 box36647_7_gram330_run24_eq (run_from_eq row36647Orientation.signs 8 29 0x85a99154815421549562a96185a921a94296819561949854925491549562a96185a961949854925491549562a96142966194925491549562429692549562429692549562425121a94296 box36647_7_gram330_run32_eq (run_from_eq row36647Orientation.signs 8 21 0x85a99154815421549562a96185a921a94296819561949854925491549562a96185a961949854925491549562a961429661949254915495624296 box36647_7_gram330_run40_eq (run_from_eq row36647Orientation.signs 8 13 0x85a99154815421549562a96185a921a94296819561949854925491549562a96185a96194985492549154 box36647_7_gram330_run48_eq (run_from_eq row36647Orientation.signs 8 5 0x85a99154815421549562a96185a921a942968195619498549254 box36647_7_gram330_run56_eq (box36647_7_gram330_run64_eq))))))))

private def box36647_7_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram330_run64 0 0 5 6 (184985290096838) false).map Grid.toRows)
private def box36647_7_gram330_left : Option (Grid 11) := box36647_7_gram330_leftRows.map Grid.ofRows
private theorem box36647_7_gram330_left_eq : splitChild? row36647Orientation.signs box36647_7_gram330_run64 0 0 5 6 (184985290096838) false = box36647_7_gram330_left := by decide +kernel

private def box36647_7_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram330_run64 0 0 5 6 (184985290096838) true).map Grid.toRows)
private def box36647_7_gram330_right : Option (Grid 11) := box36647_7_gram330_rightRows.map Grid.ofRows
private theorem box36647_7_gram330_right_eq : splitChild? row36647Orientation.signs box36647_7_gram330_run64 0 0 5 6 (184985290096838) true = box36647_7_gram330_right := by decide +kernel

private def box36647_7_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram330_left.bind (run row36647Orientation.signs 8 0x40824052408180418120821082a94296a26550849854925480544081a961405180415021))).map Grid.toRows)
private def box36647_7_gram331_run0 : Option (Grid 11) := box36647_7_gram331_run0Rows.map Grid.ofRows
private theorem box36647_7_gram331_run0_eq : (box36647_7_gram330_left.bind (run row36647Orientation.signs 8 0x40824052408180418120821082a94296a26550849854925480544081a961405180415021)) = box36647_7_gram331_run0 := by decide +kernel

private def box36647_7_gram331_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram331_run0.bind (run row36647Orientation.signs 8 0x40824052408180418120821082a94296a2655084))).map Grid.toRows)
private def box36647_7_gram331_run8 : Option (Grid 11) := box36647_7_gram331_run8Rows.map Grid.ofRows
private theorem box36647_7_gram331_run8_eq : (box36647_7_gram331_run0.bind (run row36647Orientation.signs 8 0x40824052408180418120821082a94296a2655084)) = box36647_7_gram331_run8 := by decide +kernel

private def box36647_7_gram331_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram331_run8.bind (run row36647Orientation.signs 2 0x40824052))).map Grid.toRows)
private def box36647_7_gram331_run16 : Option (Grid 11) := box36647_7_gram331_run16Rows.map Grid.ofRows
private theorem box36647_7_gram331_run16_eq : (box36647_7_gram331_run8.bind (run row36647Orientation.signs 2 0x40824052)) = box36647_7_gram331_run16 := by decide +kernel

private theorem box36647_7_gram331_run : box36647_7_gram330_left.bind (run row36647Orientation.signs 18 0x40824052408180418120821082a94296a26550849854925480544081a961405180415021) = box36647_7_gram331_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x40824052408180418120821082a94296a26550849854925480544081a961405180415021 box36647_7_gram331_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x40824052408180418120821082a94296a2655084 box36647_7_gram331_run8_eq (box36647_7_gram331_run16_eq))

def box36647_7_gram331 : Tree 11 := .close 18 0x40824052408180418120821082a94296a26550849854925480544081a961405180415021
private theorem box36647_7_gram331_checked : box36647_7_gram331.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram330_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram331_run (by decide +kernel)

private def box36647_7_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram330_right.bind (run row36647Orientation.signs 8 0x40824052408180418120821082a9a265508480544081405180415021))).map Grid.toRows)
private def box36647_7_gram332_run0 : Option (Grid 11) := box36647_7_gram332_run0Rows.map Grid.ofRows
private theorem box36647_7_gram332_run0_eq : (box36647_7_gram330_right.bind (run row36647Orientation.signs 8 0x40824052408180418120821082a9a265508480544081405180415021)) = box36647_7_gram332_run0 := by decide +kernel

private def box36647_7_gram332_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram332_run0.bind (run row36647Orientation.signs 6 0x408240524081804181208210))).map Grid.toRows)
private def box36647_7_gram332_run8 : Option (Grid 11) := box36647_7_gram332_run8Rows.map Grid.ofRows
private theorem box36647_7_gram332_run8_eq : (box36647_7_gram332_run0.bind (run row36647Orientation.signs 6 0x408240524081804181208210)) = box36647_7_gram332_run8 := by decide +kernel

private theorem box36647_7_gram332_run : box36647_7_gram330_right.bind (run row36647Orientation.signs 14 0x40824052408180418120821082a9a265508480544081405180415021) = box36647_7_gram332_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x40824052408180418120821082a9a265508480544081405180415021 box36647_7_gram332_run0_eq (box36647_7_gram332_run8_eq)

def box36647_7_gram332 : Tree 11 := .close 14 0x40824052408180418120821082a9a265508480544081405180415021
private theorem box36647_7_gram332_checked : box36647_7_gram332.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram330_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram332_run (by decide +kernel)

def box36647_7_gram330 : Tree 11 := .split 69 0x85a99154815421549562a96185a921a94296819561949854925491549562a96185a961949854925491549562a96142966194925491549562429692549562429692549562425121a9429692549562a961425121a94296925491549562a961425121a942966194925491549562a96142514296619421949254915495624296925442969564925442514051 5 6 (184985290096838) box36647_7_gram331 box36647_7_gram332
private theorem box36647_7_gram330_checked : box36647_7_gram330.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram329_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram330_run box36647_7_gram330_left_eq box36647_7_gram330_right_eq box36647_7_gram331_checked box36647_7_gram332_checked

private def box36647_7_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram329_right.bind (run row36647Orientation.signs 8 0xa210a195a265659491542154a08395629542a342a9618041a02143a8429661949254915481542154a4929562a062a3424251405185a981a921a998549254915443725062a4526052a942a961425185a6429621767465a26565946194956486549254915471546154a4524251))).map Grid.toRows)
private def box36647_7_gram333_run0 : Option (Grid 11) := box36647_7_gram333_run0Rows.map Grid.ofRows
private theorem box36647_7_gram333_run0_eq : (box36647_7_gram329_right.bind (run row36647Orientation.signs 8 0xa210a195a265659491542154a08395629542a342a9618041a02143a8429661949254915481542154a4929562a062a3424251405185a981a921a998549254915443725062a4526052a942a961425185a6429621767465a26565946194956486549254915471546154a4524251)) = box36647_7_gram333_run0 := by decide +kernel

private def box36647_7_gram333_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram333_run0.bind (run row36647Orientation.signs 8 0xa210a195a265659491542154a08395629542a342a9618041a02143a8429661949254915481542154a4929562a062a3424251405185a981a921a998549254915443725062a4526052a942a961425185a6429621767465a26565946194))).map Grid.toRows)
private def box36647_7_gram333_run8 : Option (Grid 11) := box36647_7_gram333_run8Rows.map Grid.ofRows
private theorem box36647_7_gram333_run8_eq : (box36647_7_gram333_run0.bind (run row36647Orientation.signs 8 0xa210a195a265659491542154a08395629542a342a9618041a02143a8429661949254915481542154a4929562a062a3424251405185a981a921a998549254915443725062a4526052a942a961425185a6429621767465a26565946194)) = box36647_7_gram333_run8 := by decide +kernel

private def box36647_7_gram333_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram333_run8.bind (run row36647Orientation.signs 8 0xa210a195a265659491542154a08395629542a342a9618041a02143a8429661949254915481542154a4929562a062a3424251405185a981a921a998549254915443725062a4526052a942a961))).map Grid.toRows)
private def box36647_7_gram333_run16 : Option (Grid 11) := box36647_7_gram333_run16Rows.map Grid.ofRows
private theorem box36647_7_gram333_run16_eq : (box36647_7_gram333_run8.bind (run row36647Orientation.signs 8 0xa210a195a265659491542154a08395629542a342a9618041a02143a8429661949254915481542154a4929562a062a3424251405185a981a921a998549254915443725062a4526052a942a961)) = box36647_7_gram333_run16 := by decide +kernel

private def box36647_7_gram333_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram333_run16.bind (run row36647Orientation.signs 8 0xa210a195a265659491542154a08395629542a342a9618041a02143a8429661949254915481542154a4929562a062a3424251405185a981a921a99854))).map Grid.toRows)
private def box36647_7_gram333_run24 : Option (Grid 11) := box36647_7_gram333_run24Rows.map Grid.ofRows
private theorem box36647_7_gram333_run24_eq : (box36647_7_gram333_run16.bind (run row36647Orientation.signs 8 0xa210a195a265659491542154a08395629542a342a9618041a02143a8429661949254915481542154a4929562a062a3424251405185a981a921a99854)) = box36647_7_gram333_run24 := by decide +kernel

private def box36647_7_gram333_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram333_run24.bind (run row36647Orientation.signs 8 0xa210a195a265659491542154a08395629542a342a9618041a02143a8429661949254915481542154a4929562))).map Grid.toRows)
private def box36647_7_gram333_run32 : Option (Grid 11) := box36647_7_gram333_run32Rows.map Grid.ofRows
private theorem box36647_7_gram333_run32_eq : (box36647_7_gram333_run24.bind (run row36647Orientation.signs 8 0xa210a195a265659491542154a08395629542a342a9618041a02143a8429661949254915481542154a4929562)) = box36647_7_gram333_run32 := by decide +kernel

private def box36647_7_gram333_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram333_run32.bind (run row36647Orientation.signs 8 0xa210a195a265659491542154a08395629542a342a9618041a02143a8))).map Grid.toRows)
private def box36647_7_gram333_run40 : Option (Grid 11) := box36647_7_gram333_run40Rows.map Grid.ofRows
private theorem box36647_7_gram333_run40_eq : (box36647_7_gram333_run32.bind (run row36647Orientation.signs 8 0xa210a195a265659491542154a08395629542a342a9618041a02143a8)) = box36647_7_gram333_run40 := by decide +kernel

private def box36647_7_gram333_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram333_run40.bind (run row36647Orientation.signs 6 0xa210a195a265659491542154))).map Grid.toRows)
private def box36647_7_gram333_run48 : Option (Grid 11) := box36647_7_gram333_run48Rows.map Grid.ofRows
private theorem box36647_7_gram333_run48_eq : (box36647_7_gram333_run40.bind (run row36647Orientation.signs 6 0xa210a195a265659491542154)) = box36647_7_gram333_run48 := by decide +kernel

private theorem box36647_7_gram333_run : box36647_7_gram329_right.bind (run row36647Orientation.signs 54 0xa210a195a265659491542154a08395629542a342a9618041a02143a8429661949254915481542154a4929562a062a3424251405185a981a921a998549254915443725062a4526052a942a961425185a6429621767465a26565946194956486549254915471546154a4524251) = box36647_7_gram333_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0xa210a195a265659491542154a08395629542a342a9618041a02143a8429661949254915481542154a4929562a062a3424251405185a981a921a998549254915443725062a4526052a942a961425185a6429621767465a26565946194956486549254915471546154a4524251 box36647_7_gram333_run0_eq (run_from_eq row36647Orientation.signs 8 38 0xa210a195a265659491542154a08395629542a342a9618041a02143a8429661949254915481542154a4929562a062a3424251405185a981a921a998549254915443725062a4526052a942a961425185a6429621767465a26565946194 box36647_7_gram333_run8_eq (run_from_eq row36647Orientation.signs 8 30 0xa210a195a265659491542154a08395629542a342a9618041a02143a8429661949254915481542154a4929562a062a3424251405185a981a921a998549254915443725062a4526052a942a961 box36647_7_gram333_run16_eq (run_from_eq row36647Orientation.signs 8 22 0xa210a195a265659491542154a08395629542a342a9618041a02143a8429661949254915481542154a4929562a062a3424251405185a981a921a99854 box36647_7_gram333_run24_eq (run_from_eq row36647Orientation.signs 8 14 0xa210a195a265659491542154a08395629542a342a9618041a02143a8429661949254915481542154a4929562 box36647_7_gram333_run32_eq (run_from_eq row36647Orientation.signs 8 6 0xa210a195a265659491542154a08395629542a342a9618041a02143a8 box36647_7_gram333_run40_eq (box36647_7_gram333_run48_eq))))))

def box36647_7_gram333 : Tree 11 := .close 54 0xa210a195a265659491542154a08395629542a342a9618041a02143a8429661949254915481542154a4929562a062a3424251405185a981a921a998549254915443725062a4526052a942a961425185a6429621767465a26565946194956486549254915471546154a4524251
private theorem box36647_7_gram333_checked : box36647_7_gram333.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram329_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram333_run (by decide +kernel)

def box36647_7_gram329 : Tree 11 := .split 17 0x429692544296925442969254429692a1a964915485a682a6a4967496746586949564 4 5 (32928917759122) box36647_7_gram330 box36647_7_gram333
private theorem box36647_7_gram329_checked : box36647_7_gram329.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram328_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram329_run box36647_7_gram329_left_eq box36647_7_gram329_right_eq box36647_7_gram330_checked box36647_7_gram333_checked

private def box36647_7_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram328_right.bind (run row36647Orientation.signs 1 0x9564))).map Grid.toRows)
private def box36647_7_gram334_run0 : Option (Grid 11) := box36647_7_gram334_run0Rows.map Grid.ofRows
private theorem box36647_7_gram334_run0_eq : (box36647_7_gram328_right.bind (run row36647Orientation.signs 1 0x9564)) = box36647_7_gram334_run0 := by decide +kernel

private theorem box36647_7_gram334_run : box36647_7_gram328_right.bind (run row36647Orientation.signs 1 0x9564) = box36647_7_gram334_run0 :=
  box36647_7_gram334_run0_eq

private def box36647_7_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram334_run0 0 0 4 5 (32928917759122) false).map Grid.toRows)
private def box36647_7_gram334_left : Option (Grid 11) := box36647_7_gram334_leftRows.map Grid.ofRows
private theorem box36647_7_gram334_left_eq : splitChild? row36647Orientation.signs box36647_7_gram334_run0 0 0 4 5 (32928917759122) false = box36647_7_gram334_left := by decide +kernel

private def box36647_7_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram334_run0 0 0 4 5 (32928917759122) true).map Grid.toRows)
private def box36647_7_gram334_right : Option (Grid 11) := box36647_7_gram334_rightRows.map Grid.ofRows
private theorem box36647_7_gram334_right_eq : splitChild? row36647Orientation.signs box36647_7_gram334_run0 0 0 4 5 (32928917759122) true = box36647_7_gram334_right := by decide +kernel

private def box36647_7_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram334_left.bind (run row36647Orientation.signs 8 0x854085a940a8a495a084a9618041a021402181a94296a49591549562a4526152a961405150219864926491542154956264526152a0524251429621949264925491549562425142962194925442514296217692546152425142962176615292a161949154a9649564a451))).map Grid.toRows)
private def box36647_7_gram335_run0 : Option (Grid 11) := box36647_7_gram335_run0Rows.map Grid.ofRows
private theorem box36647_7_gram335_run0_eq : (box36647_7_gram334_left.bind (run row36647Orientation.signs 8 0x854085a940a8a495a084a9618041a021402181a94296a49591549562a4526152a961405150219864926491542154956264526152a0524251429621949264925491549562425142962194925442514296217692546152425142962176615292a161949154a9649564a451)) = box36647_7_gram335_run0 := by decide +kernel

private def box36647_7_gram335_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram335_run0.bind (run row36647Orientation.signs 8 0x854085a940a8a495a084a9618041a021402181a94296a49591549562a4526152a961405150219864926491542154956264526152a052425142962194926492549154956242514296219492544251429621769254615242514296))).map Grid.toRows)
private def box36647_7_gram335_run8 : Option (Grid 11) := box36647_7_gram335_run8Rows.map Grid.ofRows
private theorem box36647_7_gram335_run8_eq : (box36647_7_gram335_run0.bind (run row36647Orientation.signs 8 0x854085a940a8a495a084a9618041a021402181a94296a49591549562a4526152a961405150219864926491542154956264526152a052425142962194926492549154956242514296219492544251429621769254615242514296)) = box36647_7_gram335_run8 := by decide +kernel

private def box36647_7_gram335_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram335_run8.bind (run row36647Orientation.signs 8 0x854085a940a8a495a084a9618041a021402181a94296a49591549562a4526152a961405150219864926491542154956264526152a0524251429621949264925491549562425142962194))).map Grid.toRows)
private def box36647_7_gram335_run16 : Option (Grid 11) := box36647_7_gram335_run16Rows.map Grid.ofRows
private theorem box36647_7_gram335_run16_eq : (box36647_7_gram335_run8.bind (run row36647Orientation.signs 8 0x854085a940a8a495a084a9618041a021402181a94296a49591549562a4526152a961405150219864926491542154956264526152a0524251429621949264925491549562425142962194)) = box36647_7_gram335_run16 := by decide +kernel

private def box36647_7_gram335_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram335_run16.bind (run row36647Orientation.signs 8 0x854085a940a8a495a084a9618041a021402181a94296a49591549562a4526152a961405150219864926491542154956264526152a05242514296))).map Grid.toRows)
private def box36647_7_gram335_run24 : Option (Grid 11) := box36647_7_gram335_run24Rows.map Grid.ofRows
private theorem box36647_7_gram335_run24_eq : (box36647_7_gram335_run16.bind (run row36647Orientation.signs 8 0x854085a940a8a495a084a9618041a021402181a94296a49591549562a4526152a961405150219864926491542154956264526152a05242514296)) = box36647_7_gram335_run24 := by decide +kernel

private def box36647_7_gram335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram335_run24.bind (run row36647Orientation.signs 8 0x854085a940a8a495a084a9618041a021402181a94296a49591549562a4526152a9614051502198649264))).map Grid.toRows)
private def box36647_7_gram335_run32 : Option (Grid 11) := box36647_7_gram335_run32Rows.map Grid.ofRows
private theorem box36647_7_gram335_run32_eq : (box36647_7_gram335_run24.bind (run row36647Orientation.signs 8 0x854085a940a8a495a084a9618041a021402181a94296a49591549562a4526152a9614051502198649264)) = box36647_7_gram335_run32 := by decide +kernel

private def box36647_7_gram335_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram335_run32.bind (run row36647Orientation.signs 8 0x854085a940a8a495a084a9618041a021402181a94296a4959154))).map Grid.toRows)
private def box36647_7_gram335_run40 : Option (Grid 11) := box36647_7_gram335_run40Rows.map Grid.ofRows
private theorem box36647_7_gram335_run40_eq : (box36647_7_gram335_run32.bind (run row36647Orientation.signs 8 0x854085a940a8a495a084a9618041a021402181a94296a4959154)) = box36647_7_gram335_run40 := by decide +kernel

private def box36647_7_gram335_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram335_run40.bind (run row36647Orientation.signs 5 0x854085a940a8a495a084))).map Grid.toRows)
private def box36647_7_gram335_run48 : Option (Grid 11) := box36647_7_gram335_run48Rows.map Grid.ofRows
private theorem box36647_7_gram335_run48_eq : (box36647_7_gram335_run40.bind (run row36647Orientation.signs 5 0x854085a940a8a495a084)) = box36647_7_gram335_run48 := by decide +kernel

private theorem box36647_7_gram335_run : box36647_7_gram334_left.bind (run row36647Orientation.signs 53 0x854085a940a8a495a084a9618041a021402181a94296a49591549562a4526152a961405150219864926491542154956264526152a0524251429621949264925491549562425142962194925442514296217692546152425142962176615292a161949154a9649564a451) = box36647_7_gram335_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0x854085a940a8a495a084a9618041a021402181a94296a49591549562a4526152a961405150219864926491542154956264526152a0524251429621949264925491549562425142962194925442514296217692546152425142962176615292a161949154a9649564a451 box36647_7_gram335_run0_eq (run_from_eq row36647Orientation.signs 8 37 0x854085a940a8a495a084a9618041a021402181a94296a49591549562a4526152a961405150219864926491542154956264526152a052425142962194926492549154956242514296219492544251429621769254615242514296 box36647_7_gram335_run8_eq (run_from_eq row36647Orientation.signs 8 29 0x854085a940a8a495a084a9618041a021402181a94296a49591549562a4526152a961405150219864926491542154956264526152a0524251429621949264925491549562425142962194 box36647_7_gram335_run16_eq (run_from_eq row36647Orientation.signs 8 21 0x854085a940a8a495a084a9618041a021402181a94296a49591549562a4526152a961405150219864926491542154956264526152a05242514296 box36647_7_gram335_run24_eq (run_from_eq row36647Orientation.signs 8 13 0x854085a940a8a495a084a9618041a021402181a94296a49591549562a4526152a9614051502198649264 box36647_7_gram335_run32_eq (run_from_eq row36647Orientation.signs 8 5 0x854085a940a8a495a084a9618041a021402181a94296a4959154 box36647_7_gram335_run40_eq (box36647_7_gram335_run48_eq))))))

def box36647_7_gram335 : Tree 11 := .close 53 0x854085a940a8a495a084a9618041a021402181a94296a49591549562a4526152a961405150219864926491542154956264526152a0524251429621949264925491549562425142962194925442514296217692546152425142962176615292a161949154a9649564a451
private theorem box36647_7_gram335_checked : box36647_7_gram335.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram334_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram335_run (by decide +kernel)

private def box36647_7_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram334_right.bind (run row36647Orientation.signs 8 0x52414296926492542154425121944296925442514296925195649154))).map Grid.toRows)
private def box36647_7_gram336_run0 : Option (Grid 11) := box36647_7_gram336_run0Rows.map Grid.ofRows
private theorem box36647_7_gram336_run0_eq : (box36647_7_gram334_right.bind (run row36647Orientation.signs 8 0x52414296926492542154425121944296925442514296925195649154)) = box36647_7_gram336_run0 := by decide +kernel

private def box36647_7_gram336_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram336_run0.bind (run row36647Orientation.signs 6 0x524142969264925421544251))).map Grid.toRows)
private def box36647_7_gram336_run8 : Option (Grid 11) := box36647_7_gram336_run8Rows.map Grid.ofRows
private theorem box36647_7_gram336_run8_eq : (box36647_7_gram336_run0.bind (run row36647Orientation.signs 6 0x524142969264925421544251)) = box36647_7_gram336_run8 := by decide +kernel

private theorem box36647_7_gram336_run : box36647_7_gram334_right.bind (run row36647Orientation.signs 14 0x52414296926492542154425121944296925442514296925195649154) = box36647_7_gram336_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x52414296926492542154425121944296925442514296925195649154 box36647_7_gram336_run0_eq (box36647_7_gram336_run8_eq)

def box36647_7_gram336 : Tree 11 := .close 14 0x52414296926492542154425121944296925442514296925195649154
private theorem box36647_7_gram336_checked : box36647_7_gram336.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram334_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram336_run (by decide +kernel)

def box36647_7_gram334 : Tree 11 := .split 1 0x9564 4 5 (32928917759122) box36647_7_gram335 box36647_7_gram336
private theorem box36647_7_gram334_checked : box36647_7_gram334.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram328_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram334_run box36647_7_gram334_left_eq box36647_7_gram334_right_eq box36647_7_gram335_checked box36647_7_gram336_checked

def box36647_7_gram328 : Tree 11 := .split 1 0x4251 4 6 (-172313925735363) box36647_7_gram329 box36647_7_gram334
private theorem box36647_7_gram328_checked : box36647_7_gram328.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram298_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram328_run box36647_7_gram328_left_eq box36647_7_gram328_right_eq box36647_7_gram329_checked box36647_7_gram334_checked

def box36647_7_gram298 : Tree 11 := .split 5 0x927676a5a75221a5a265 4 5 (20257553397646) box36647_7_gram299 box36647_7_gram328
theorem box36647_7_gram298_checked : box36647_7_gram298.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram252_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram298_run box36647_7_gram298_left_eq box36647_7_gram298_right_eq box36647_7_gram299_checked box36647_7_gram328_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
