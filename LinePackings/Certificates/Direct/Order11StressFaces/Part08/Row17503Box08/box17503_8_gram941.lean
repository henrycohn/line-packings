module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_8_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram925_right.bind (run row17503Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box17503_8_gram941_run0 : Option (Grid 11) := box17503_8_gram941_run0Rows.map Grid.ofRows
private theorem box17503_8_gram941_run0_eq : (box17503_8_gram925_right.bind (run row17503Orientation.signs 2 0x51a4a041)) = box17503_8_gram941_run0 := by decide +kernel

private theorem box17503_8_gram941_run : box17503_8_gram925_right.bind (run row17503Orientation.signs 2 0x51a4a041) = box17503_8_gram941_run0 :=
  box17503_8_gram941_run0_eq

private def box17503_8_gram941_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram941_run0 0 0 8 10 (-71858036567558) false).map Grid.toRows)
private def box17503_8_gram941_left : Option (Grid 11) := box17503_8_gram941_leftRows.map Grid.ofRows
private theorem box17503_8_gram941_left_eq : splitChild? row17503Orientation.signs box17503_8_gram941_run0 0 0 8 10 (-71858036567558) false = box17503_8_gram941_left := by decide +kernel

private def box17503_8_gram941_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram941_run0 0 0 8 10 (-71858036567558) true).map Grid.toRows)
private def box17503_8_gram941_right : Option (Grid 11) := box17503_8_gram941_rightRows.map Grid.ofRows
private theorem box17503_8_gram941_right_eq : splitChild? row17503Orientation.signs box17503_8_gram941_run0 0 0 8 10 (-71858036567558) true = box17503_8_gram941_right := by decide +kernel

private theorem box17503_8_gram942_run : box17503_8_gram941_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram941_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram941_left

private def box17503_8_gram942_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram941_left 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram942_left : Option (Grid 11) := box17503_8_gram942_leftRows.map Grid.ofRows
private theorem box17503_8_gram942_left_eq : splitChild? row17503Orientation.signs box17503_8_gram941_left 0 0 1 8 (124662301298082) false = box17503_8_gram942_left := by decide +kernel

private def box17503_8_gram942_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram941_left 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram942_right : Option (Grid 11) := box17503_8_gram942_rightRows.map Grid.ofRows
private theorem box17503_8_gram942_right_eq : splitChild? row17503Orientation.signs box17503_8_gram941_left 0 0 1 8 (124662301298082) true = box17503_8_gram942_right := by decide +kernel

private def box17503_8_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram942_left.bind (run row17503Orientation.signs 8 0x90844081904184a09184408184a040a1a0818031))).map Grid.toRows)
private def box17503_8_gram943_run0 : Option (Grid 11) := box17503_8_gram943_run0Rows.map Grid.ofRows
private theorem box17503_8_gram943_run0_eq : (box17503_8_gram942_left.bind (run row17503Orientation.signs 8 0x90844081904184a09184408184a040a1a0818031)) = box17503_8_gram943_run0 := by decide +kernel

private def box17503_8_gram943_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram943_run0.bind (run row17503Orientation.signs 2 0x90844081))).map Grid.toRows)
private def box17503_8_gram943_run8 : Option (Grid 11) := box17503_8_gram943_run8Rows.map Grid.ofRows
private theorem box17503_8_gram943_run8_eq : (box17503_8_gram943_run0.bind (run row17503Orientation.signs 2 0x90844081)) = box17503_8_gram943_run8 := by decide +kernel

private theorem box17503_8_gram943_run : box17503_8_gram942_left.bind (run row17503Orientation.signs 10 0x90844081904184a09184408184a040a1a0818031) = box17503_8_gram943_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x90844081904184a09184408184a040a1a0818031 box17503_8_gram943_run0_eq (box17503_8_gram943_run8_eq)

private def box17503_8_gram943_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram943_run8 0 0 1 10 (134972278045933) false).map Grid.toRows)
private def box17503_8_gram943_left : Option (Grid 11) := box17503_8_gram943_leftRows.map Grid.ofRows
private theorem box17503_8_gram943_left_eq : splitChild? row17503Orientation.signs box17503_8_gram943_run8 0 0 1 10 (134972278045933) false = box17503_8_gram943_left := by decide +kernel

private def box17503_8_gram943_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram943_run8 0 0 1 10 (134972278045933) true).map Grid.toRows)
private def box17503_8_gram943_right : Option (Grid 11) := box17503_8_gram943_rightRows.map Grid.ofRows
private theorem box17503_8_gram943_right_eq : splitChild? row17503Orientation.signs box17503_8_gram943_run8 0 0 1 10 (134972278045933) true = box17503_8_gram943_right := by decide +kernel

private def box17503_8_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram943_left.bind (run row17503Orientation.signs 3 0xa25151a8a081))).map Grid.toRows)
private def box17503_8_gram944_run0 : Option (Grid 11) := box17503_8_gram944_run0Rows.map Grid.ofRows
private theorem box17503_8_gram944_run0_eq : (box17503_8_gram943_left.bind (run row17503Orientation.signs 3 0xa25151a8a081)) = box17503_8_gram944_run0 := by decide +kernel

private theorem box17503_8_gram944_run : box17503_8_gram943_left.bind (run row17503Orientation.signs 3 0xa25151a8a081) = box17503_8_gram944_run0 :=
  box17503_8_gram944_run0_eq

private def box17503_8_gram944_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram944_run0 0 0 8 10 (-84480884863233) false).map Grid.toRows)
private def box17503_8_gram944_left : Option (Grid 11) := box17503_8_gram944_leftRows.map Grid.ofRows
private theorem box17503_8_gram944_left_eq : splitChild? row17503Orientation.signs box17503_8_gram944_run0 0 0 8 10 (-84480884863233) false = box17503_8_gram944_left := by decide +kernel

private def box17503_8_gram944_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram944_run0 0 0 8 10 (-84480884863233) true).map Grid.toRows)
private def box17503_8_gram944_right : Option (Grid 11) := box17503_8_gram944_rightRows.map Grid.ofRows
private theorem box17503_8_gram944_right_eq : splitChild? row17503Orientation.signs box17503_8_gram944_run0 0 0 8 10 (-84480884863233) true = box17503_8_gram944_right := by decide +kernel

private def box17503_8_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram944_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928572859543978193814381873184a082a075a89184718387a154a14081a25184a053a851a887a3a381))).map Grid.toRows)
private def box17503_8_gram945_run0 : Option (Grid 11) := box17503_8_gram945_run0Rows.map Grid.ofRows
private theorem box17503_8_gram945_run0_eq : (box17503_8_gram944_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928572859543978193814381873184a082a075a89184718387a154a14081a25184a053a851a887a3a381)) = box17503_8_gram945_run0 := by decide +kernel

private def box17503_8_gram945_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram945_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928572859543978193814381873184a082a075a89184718387a1))).map Grid.toRows)
private def box17503_8_gram945_run8 : Option (Grid 11) := box17503_8_gram945_run8Rows.map Grid.ofRows
private theorem box17503_8_gram945_run8_eq : (box17503_8_gram945_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928572859543978193814381873184a082a075a89184718387a1)) = box17503_8_gram945_run8 := by decide +kernel

private def box17503_8_gram945_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram945_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592857285954397819381))).map Grid.toRows)
private def box17503_8_gram945_run16 : Option (Grid 11) := box17503_8_gram945_run16Rows.map Grid.ofRows
private theorem box17503_8_gram945_run16_eq : (box17503_8_gram945_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592857285954397819381)) = box17503_8_gram945_run16 := by decide +kernel

private def box17503_8_gram945_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram945_run16.bind (run row17503Orientation.signs 2 0x21a72197))).map Grid.toRows)
private def box17503_8_gram945_run24 : Option (Grid 11) := box17503_8_gram945_run24Rows.map Grid.ofRows
private theorem box17503_8_gram945_run24_eq : (box17503_8_gram945_run16.bind (run row17503Orientation.signs 2 0x21a72197)) = box17503_8_gram945_run24 := by decide +kernel

private theorem box17503_8_gram945_run : box17503_8_gram944_left.bind (run row17503Orientation.signs 26 0x21a7219772969276a285928572859543978193814381873184a082a075a89184718387a154a14081a25184a053a851a887a3a381) = box17503_8_gram945_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x21a7219772969276a285928572859543978193814381873184a082a075a89184718387a154a14081a25184a053a851a887a3a381 box17503_8_gram945_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x21a7219772969276a285928572859543978193814381873184a082a075a89184718387a1 box17503_8_gram945_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x21a7219772969276a28592857285954397819381 box17503_8_gram945_run16_eq (box17503_8_gram945_run24_eq)))

def box17503_8_gram945 : Tree 11 := .close 26 0x21a7219772969276a285928572859543978193814381873184a082a075a89184718387a154a14081a25184a053a851a887a3a381
private theorem box17503_8_gram945_checked : box17503_8_gram945.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram944_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram945_run (by decide +kernel)

private def box17503_8_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram944_right.bind (run row17503Orientation.signs 8 0xa94292a1a981a92142a021a04298a2859285408184a082a0958050a8a2859184a08184a082a0))).map Grid.toRows)
private def box17503_8_gram946_run0 : Option (Grid 11) := box17503_8_gram946_run0Rows.map Grid.ofRows
private theorem box17503_8_gram946_run0_eq : (box17503_8_gram944_right.bind (run row17503Orientation.signs 8 0xa94292a1a981a92142a021a04298a2859285408184a082a0958050a8a2859184a08184a082a0)) = box17503_8_gram946_run0 := by decide +kernel

private def box17503_8_gram946_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram946_run0.bind (run row17503Orientation.signs 8 0xa94292a1a981a92142a021a04298a2859285408184a0))).map Grid.toRows)
private def box17503_8_gram946_run8 : Option (Grid 11) := box17503_8_gram946_run8Rows.map Grid.ofRows
private theorem box17503_8_gram946_run8_eq : (box17503_8_gram946_run0.bind (run row17503Orientation.signs 8 0xa94292a1a981a92142a021a04298a2859285408184a0)) = box17503_8_gram946_run8 := by decide +kernel

private def box17503_8_gram946_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram946_run8.bind (run row17503Orientation.signs 3 0xa94292a1a981))).map Grid.toRows)
private def box17503_8_gram946_run16 : Option (Grid 11) := box17503_8_gram946_run16Rows.map Grid.ofRows
private theorem box17503_8_gram946_run16_eq : (box17503_8_gram946_run8.bind (run row17503Orientation.signs 3 0xa94292a1a981)) = box17503_8_gram946_run16 := by decide +kernel

private theorem box17503_8_gram946_run : box17503_8_gram944_right.bind (run row17503Orientation.signs 19 0xa94292a1a981a92142a021a04298a2859285408184a082a0958050a8a2859184a08184a082a0) = box17503_8_gram946_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa94292a1a981a92142a021a04298a2859285408184a082a0958050a8a2859184a08184a082a0 box17503_8_gram946_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa94292a1a981a92142a021a04298a2859285408184a0 box17503_8_gram946_run8_eq (box17503_8_gram946_run16_eq))

def box17503_8_gram946 : Tree 11 := .close 19 0xa94292a1a981a92142a021a04298a2859285408184a082a0958050a8a2859184a08184a082a0
private theorem box17503_8_gram946_checked : box17503_8_gram946.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram944_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram946_run (by decide +kernel)

def box17503_8_gram944 : Tree 11 := .split 3 0xa25151a8a081 8 10 (-84480884863233) box17503_8_gram945 box17503_8_gram946
private theorem box17503_8_gram944_checked : box17503_8_gram944.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram943_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram944_run box17503_8_gram944_left_eq box17503_8_gram944_right_eq box17503_8_gram945_checked box17503_8_gram946_checked

private def box17503_8_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram943_right.bind (run row17503Orientation.signs 8 0xa2515198918484a0958051a850a851a4a041))).map Grid.toRows)
private def box17503_8_gram947_run0 : Option (Grid 11) := box17503_8_gram947_run0Rows.map Grid.ofRows
private theorem box17503_8_gram947_run0_eq : (box17503_8_gram943_right.bind (run row17503Orientation.signs 8 0xa2515198918484a0958051a850a851a4a041)) = box17503_8_gram947_run0 := by decide +kernel

private def box17503_8_gram947_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram947_run0.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_8_gram947_run8 : Option (Grid 11) := box17503_8_gram947_run8Rows.map Grid.ofRows
private theorem box17503_8_gram947_run8_eq : (box17503_8_gram947_run0.bind (run row17503Orientation.signs 1 0xa251)) = box17503_8_gram947_run8 := by decide +kernel

private theorem box17503_8_gram947_run : box17503_8_gram943_right.bind (run row17503Orientation.signs 9 0xa2515198918484a0958051a850a851a4a041) = box17503_8_gram947_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa2515198918484a0958051a850a851a4a041 box17503_8_gram947_run0_eq (box17503_8_gram947_run8_eq)

private def box17503_8_gram947_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram947_run8 0 0 8 10 (-84480884863233) false).map Grid.toRows)
private def box17503_8_gram947_left : Option (Grid 11) := box17503_8_gram947_leftRows.map Grid.ofRows
private theorem box17503_8_gram947_left_eq : splitChild? row17503Orientation.signs box17503_8_gram947_run8 0 0 8 10 (-84480884863233) false = box17503_8_gram947_left := by decide +kernel

private def box17503_8_gram947_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram947_run8 0 0 8 10 (-84480884863233) true).map Grid.toRows)
private def box17503_8_gram947_right : Option (Grid 11) := box17503_8_gram947_rightRows.map Grid.ofRows
private theorem box17503_8_gram947_right_eq : splitChild? row17503Orientation.signs box17503_8_gram947_run8 0 0 8 10 (-84480884863233) true = box17503_8_gram947_right := by decide +kernel

private def box17503_8_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram947_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98121a0a285918484a082a0a25151a8))).map Grid.toRows)
private def box17503_8_gram948_run0 : Option (Grid 11) := box17503_8_gram948_run0Rows.map Grid.ofRows
private theorem box17503_8_gram948_run0_eq : (box17503_8_gram947_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98121a0a285918484a082a0a25151a8)) = box17503_8_gram948_run0 := by decide +kernel

private def box17503_8_gram948_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram948_run0.bind (run row17503Orientation.signs 4 0x809490a2905292a1))).map Grid.toRows)
private def box17503_8_gram948_run8 : Option (Grid 11) := box17503_8_gram948_run8Rows.map Grid.ofRows
private theorem box17503_8_gram948_run8_eq : (box17503_8_gram948_run0.bind (run row17503Orientation.signs 4 0x809490a2905292a1)) = box17503_8_gram948_run8 := by decide +kernel

private theorem box17503_8_gram948_run : box17503_8_gram947_left.bind (run row17503Orientation.signs 12 0x809490a2905292a1a98121a0a285918484a082a0a25151a8) = box17503_8_gram948_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x809490a2905292a1a98121a0a285918484a082a0a25151a8 box17503_8_gram948_run0_eq (box17503_8_gram948_run8_eq)

def box17503_8_gram948 : Tree 11 := .close 12 0x809490a2905292a1a98121a0a285918484a082a0a25151a8
private theorem box17503_8_gram948_checked : box17503_8_gram948.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram947_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram948_run (by decide +kernel)

private def box17503_8_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram947_right.bind (run row17503Orientation.signs 8 0x9052904292a1a981408142a021a04298a28592859184908484a082a0958050a8a2859084a081408184a082a0))).map Grid.toRows)
private def box17503_8_gram949_run0 : Option (Grid 11) := box17503_8_gram949_run0Rows.map Grid.ofRows
private theorem box17503_8_gram949_run0_eq : (box17503_8_gram947_right.bind (run row17503Orientation.signs 8 0x9052904292a1a981408142a021a04298a28592859184908484a082a0958050a8a2859084a081408184a082a0)) = box17503_8_gram949_run0 := by decide +kernel

private def box17503_8_gram949_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram949_run0.bind (run row17503Orientation.signs 8 0x9052904292a1a981408142a021a04298a28592859184908484a082a0))).map Grid.toRows)
private def box17503_8_gram949_run8 : Option (Grid 11) := box17503_8_gram949_run8Rows.map Grid.ofRows
private theorem box17503_8_gram949_run8_eq : (box17503_8_gram949_run0.bind (run row17503Orientation.signs 8 0x9052904292a1a981408142a021a04298a28592859184908484a082a0)) = box17503_8_gram949_run8 := by decide +kernel

private def box17503_8_gram949_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram949_run8.bind (run row17503Orientation.signs 6 0x9052904292a1a981408142a0))).map Grid.toRows)
private def box17503_8_gram949_run16 : Option (Grid 11) := box17503_8_gram949_run16Rows.map Grid.ofRows
private theorem box17503_8_gram949_run16_eq : (box17503_8_gram949_run8.bind (run row17503Orientation.signs 6 0x9052904292a1a981408142a0)) = box17503_8_gram949_run16 := by decide +kernel

private theorem box17503_8_gram949_run : box17503_8_gram947_right.bind (run row17503Orientation.signs 22 0x9052904292a1a981408142a021a04298a28592859184908484a082a0958050a8a2859084a081408184a082a0) = box17503_8_gram949_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x9052904292a1a981408142a021a04298a28592859184908484a082a0958050a8a2859084a081408184a082a0 box17503_8_gram949_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x9052904292a1a981408142a021a04298a28592859184908484a082a0 box17503_8_gram949_run8_eq (box17503_8_gram949_run16_eq))

def box17503_8_gram949 : Tree 11 := .close 22 0x9052904292a1a981408142a021a04298a28592859184908484a082a0958050a8a2859084a081408184a082a0
private theorem box17503_8_gram949_checked : box17503_8_gram949.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram947_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram949_run (by decide +kernel)

def box17503_8_gram947 : Tree 11 := .split 9 0xa2515198918484a0958051a850a851a4a041 8 10 (-84480884863233) box17503_8_gram948 box17503_8_gram949
private theorem box17503_8_gram947_checked : box17503_8_gram947.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram943_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram947_run box17503_8_gram947_left_eq box17503_8_gram947_right_eq box17503_8_gram948_checked box17503_8_gram949_checked

def box17503_8_gram943 : Tree 11 := .split 10 0x90844081904184a09184408184a040a1a0818031 1 10 (134972278045933) box17503_8_gram944 box17503_8_gram947
private theorem box17503_8_gram943_checked : box17503_8_gram943.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram942_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram943_run box17503_8_gram943_left_eq box17503_8_gram943_right_eq box17503_8_gram944_checked box17503_8_gram947_checked

private def box17503_8_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram942_right.bind (run row17503Orientation.signs 3 0x408184a18031))).map Grid.toRows)
private def box17503_8_gram950_run0 : Option (Grid 11) := box17503_8_gram950_run0Rows.map Grid.ofRows
private theorem box17503_8_gram950_run0_eq : (box17503_8_gram942_right.bind (run row17503Orientation.signs 3 0x408184a18031)) = box17503_8_gram950_run0 := by decide +kernel

private theorem box17503_8_gram950_run : box17503_8_gram942_right.bind (run row17503Orientation.signs 3 0x408184a18031) = box17503_8_gram950_run0 :=
  box17503_8_gram950_run0_eq

private def box17503_8_gram950_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram950_run0 0 0 1 10 (134972278045933) false).map Grid.toRows)
private def box17503_8_gram950_left : Option (Grid 11) := box17503_8_gram950_leftRows.map Grid.ofRows
private theorem box17503_8_gram950_left_eq : splitChild? row17503Orientation.signs box17503_8_gram950_run0 0 0 1 10 (134972278045933) false = box17503_8_gram950_left := by decide +kernel

private def box17503_8_gram950_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram950_run0 0 0 1 10 (134972278045933) true).map Grid.toRows)
private def box17503_8_gram950_right : Option (Grid 11) := box17503_8_gram950_rightRows.map Grid.ofRows
private theorem box17503_8_gram950_right_eq : splitChild? row17503Orientation.signs box17503_8_gram950_run0 0 0 1 10 (134972278045933) true = box17503_8_gram950_right := by decide +kernel

private def box17503_8_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram950_left.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_8_gram951_run0 : Option (Grid 11) := box17503_8_gram951_run0Rows.map Grid.ofRows
private theorem box17503_8_gram951_run0_eq : (box17503_8_gram950_left.bind (run row17503Orientation.signs 1 0xa041)) = box17503_8_gram951_run0 := by decide +kernel

private theorem box17503_8_gram951_run : box17503_8_gram950_left.bind (run row17503Orientation.signs 1 0xa041) = box17503_8_gram951_run0 :=
  box17503_8_gram951_run0_eq

private def box17503_8_gram951_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram951_run0 0 0 8 10 (-84480884863233) false).map Grid.toRows)
private def box17503_8_gram951_left : Option (Grid 11) := box17503_8_gram951_leftRows.map Grid.ofRows
private theorem box17503_8_gram951_left_eq : splitChild? row17503Orientation.signs box17503_8_gram951_run0 0 0 8 10 (-84480884863233) false = box17503_8_gram951_left := by decide +kernel

private def box17503_8_gram951_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram951_run0 0 0 8 10 (-84480884863233) true).map Grid.toRows)
private def box17503_8_gram951_right : Option (Grid 11) := box17503_8_gram951_rightRows.map Grid.ofRows
private theorem box17503_8_gram951_right_eq : splitChild? row17503Orientation.signs box17503_8_gram951_run0 0 0 8 10 (-84480884863233) true = box17503_8_gram951_right := by decide +kernel

private def box17503_8_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram951_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285904182a082a554a1a25153a851a884a1a381a081))).map Grid.toRows)
private def box17503_8_gram952_run0 : Option (Grid 11) := box17503_8_gram952_run0Rows.map Grid.ofRows
private theorem box17503_8_gram952_run0_eq : (box17503_8_gram951_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285904182a082a554a1a25153a851a884a1a381a081)) = box17503_8_gram952_run0 := by decide +kernel

private def box17503_8_gram952_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram952_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a285904182a0))).map Grid.toRows)
private def box17503_8_gram952_run8 : Option (Grid 11) := box17503_8_gram952_run8Rows.map Grid.ofRows
private theorem box17503_8_gram952_run8_eq : (box17503_8_gram952_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a285904182a0)) = box17503_8_gram952_run8 := by decide +kernel

private theorem box17503_8_gram952_run : box17503_8_gram951_left.bind (run row17503Orientation.signs 15 0xa28582a0a28582a0a285904182a082a554a1a25153a851a884a1a381a081) = box17503_8_gram952_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a0a285904182a082a554a1a25153a851a884a1a381a081 box17503_8_gram952_run0_eq (box17503_8_gram952_run8_eq)

private def box17503_8_gram952_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram952_run8 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram952_left : Option (Grid 11) := box17503_8_gram952_leftRows.map Grid.ofRows
private theorem box17503_8_gram952_left_eq : splitChild? row17503Orientation.signs box17503_8_gram952_run8 0 0 1 8 (136899671002453) false = box17503_8_gram952_left := by decide +kernel

private def box17503_8_gram952_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram952_run8 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram952_right : Option (Grid 11) := box17503_8_gram952_rightRows.map Grid.ofRows
private theorem box17503_8_gram952_right_eq : splitChild? row17503Orientation.signs box17503_8_gram952_run8 0 0 1 8 (136899671002453) true = box17503_8_gram952_right := by decide +kernel

private def box17503_8_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram952_left.bind (run row17503Orientation.signs 8 0x908490a2905292a1a981408184a021a050a891849083954384a193814381a08140818031))).map Grid.toRows)
private def box17503_8_gram953_run0 : Option (Grid 11) := box17503_8_gram953_run0Rows.map Grid.ofRows
private theorem box17503_8_gram953_run0_eq : (box17503_8_gram952_left.bind (run row17503Orientation.signs 8 0x908490a2905292a1a981408184a021a050a891849083954384a193814381a08140818031)) = box17503_8_gram953_run0 := by decide +kernel

private def box17503_8_gram953_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram953_run0.bind (run row17503Orientation.signs 8 0x908490a2905292a1a981408184a021a050a89184))).map Grid.toRows)
private def box17503_8_gram953_run8 : Option (Grid 11) := box17503_8_gram953_run8Rows.map Grid.ofRows
private theorem box17503_8_gram953_run8_eq : (box17503_8_gram953_run0.bind (run row17503Orientation.signs 8 0x908490a2905292a1a981408184a021a050a89184)) = box17503_8_gram953_run8 := by decide +kernel

private def box17503_8_gram953_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram953_run8.bind (run row17503Orientation.signs 2 0x908490a2))).map Grid.toRows)
private def box17503_8_gram953_run16 : Option (Grid 11) := box17503_8_gram953_run16Rows.map Grid.ofRows
private theorem box17503_8_gram953_run16_eq : (box17503_8_gram953_run8.bind (run row17503Orientation.signs 2 0x908490a2)) = box17503_8_gram953_run16 := by decide +kernel

private theorem box17503_8_gram953_run : box17503_8_gram952_left.bind (run row17503Orientation.signs 18 0x908490a2905292a1a981408184a021a050a891849083954384a193814381a08140818031) = box17503_8_gram953_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x908490a2905292a1a981408184a021a050a891849083954384a193814381a08140818031 box17503_8_gram953_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x908490a2905292a1a981408184a021a050a89184 box17503_8_gram953_run8_eq (box17503_8_gram953_run16_eq))

def box17503_8_gram953 : Tree 11 := .close 18 0x908490a2905292a1a981408184a021a050a891849083954384a193814381a08140818031
private theorem box17503_8_gram953_checked : box17503_8_gram953.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram952_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram953_run (by decide +kernel)

private def box17503_8_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram952_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a89184954384a193814381a081))).map Grid.toRows)
private def box17503_8_gram954_run0 : Option (Grid 11) := box17503_8_gram954_run0Rows.map Grid.ofRows
private theorem box17503_8_gram954_run0_eq : (box17503_8_gram952_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a89184954384a193814381a081)) = box17503_8_gram954_run0 := by decide +kernel

private def box17503_8_gram954_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram954_run0.bind (run row17503Orientation.signs 6 0x809490a2905292a1a9814081))).map Grid.toRows)
private def box17503_8_gram954_run8 : Option (Grid 11) := box17503_8_gram954_run8Rows.map Grid.ofRows
private theorem box17503_8_gram954_run8_eq : (box17503_8_gram954_run0.bind (run row17503Orientation.signs 6 0x809490a2905292a1a9814081)) = box17503_8_gram954_run8 := by decide +kernel

private theorem box17503_8_gram954_run : box17503_8_gram952_right.bind (run row17503Orientation.signs 14 0x809490a2905292a1a981408121a050a89184954384a193814381a081) = box17503_8_gram954_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x809490a2905292a1a981408121a050a89184954384a193814381a081 box17503_8_gram954_run0_eq (box17503_8_gram954_run8_eq)

def box17503_8_gram954 : Tree 11 := .close 14 0x809490a2905292a1a981408121a050a89184954384a193814381a081
private theorem box17503_8_gram954_checked : box17503_8_gram954.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram952_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram954_run (by decide +kernel)

def box17503_8_gram952 : Tree 11 := .split 15 0xa28582a0a28582a0a285904182a082a554a1a25153a851a884a1a381a081 1 8 (136899671002453) box17503_8_gram953 box17503_8_gram954
private theorem box17503_8_gram952_checked : box17503_8_gram952.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram951_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram952_run box17503_8_gram952_left_eq box17503_8_gram952_right_eq box17503_8_gram953_checked box17503_8_gram954_checked

private def box17503_8_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram951_right.bind (run row17503Orientation.signs 8 0xa285918482a0a28584a082a0a28582a054a1a251904153a851a8918484a140a1a381a081))).map Grid.toRows)
private def box17503_8_gram955_run0 : Option (Grid 11) := box17503_8_gram955_run0Rows.map Grid.ofRows
private theorem box17503_8_gram955_run0_eq : (box17503_8_gram951_right.bind (run row17503Orientation.signs 8 0xa285918482a0a28584a082a0a28582a054a1a251904153a851a8918484a140a1a381a081)) = box17503_8_gram955_run0 := by decide +kernel

private def box17503_8_gram955_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram955_run0.bind (run row17503Orientation.signs 8 0xa285918482a0a28584a082a0a28582a054a1a251))).map Grid.toRows)
private def box17503_8_gram955_run8 : Option (Grid 11) := box17503_8_gram955_run8Rows.map Grid.ofRows
private theorem box17503_8_gram955_run8_eq : (box17503_8_gram955_run0.bind (run row17503Orientation.signs 8 0xa285918482a0a28584a082a0a28582a054a1a251)) = box17503_8_gram955_run8 := by decide +kernel

private def box17503_8_gram955_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram955_run8.bind (run row17503Orientation.signs 2 0xa2859184))).map Grid.toRows)
private def box17503_8_gram955_run16 : Option (Grid 11) := box17503_8_gram955_run16Rows.map Grid.ofRows
private theorem box17503_8_gram955_run16_eq : (box17503_8_gram955_run8.bind (run row17503Orientation.signs 2 0xa2859184)) = box17503_8_gram955_run16 := by decide +kernel

private theorem box17503_8_gram955_run : box17503_8_gram951_right.bind (run row17503Orientation.signs 18 0xa285918482a0a28584a082a0a28582a054a1a251904153a851a8918484a140a1a381a081) = box17503_8_gram955_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa285918482a0a28584a082a0a28582a054a1a251904153a851a8918484a140a1a381a081 box17503_8_gram955_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa285918482a0a28584a082a0a28582a054a1a251 box17503_8_gram955_run8_eq (box17503_8_gram955_run16_eq))

private def box17503_8_gram955_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram955_run16 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram955_left : Option (Grid 11) := box17503_8_gram955_leftRows.map Grid.ofRows
private theorem box17503_8_gram955_left_eq : splitChild? row17503Orientation.signs box17503_8_gram955_run16 0 0 1 8 (136899671002453) false = box17503_8_gram955_left := by decide +kernel

private def box17503_8_gram955_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram955_run16 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram955_right : Option (Grid 11) := box17503_8_gram955_rightRows.map Grid.ofRows
private theorem box17503_8_gram955_right_eq : splitChild? row17503Orientation.signs box17503_8_gram955_run16 0 0 1 8 (136899671002453) true = box17503_8_gram955_right := by decide +kernel

private def box17503_8_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram955_left.bind (run row17503Orientation.signs 8 0x9054954350929582905254a192a1a98193814081a92184a082a021a0a92051a850a8928591849084954384a193814381a08140818031))).map Grid.toRows)
private def box17503_8_gram956_run0 : Option (Grid 11) := box17503_8_gram956_run0Rows.map Grid.ofRows
private theorem box17503_8_gram956_run0_eq : (box17503_8_gram955_left.bind (run row17503Orientation.signs 8 0x9054954350929582905254a192a1a98193814081a92184a082a021a0a92051a850a8928591849084954384a193814381a08140818031)) = box17503_8_gram956_run0 := by decide +kernel

private def box17503_8_gram956_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram956_run0.bind (run row17503Orientation.signs 8 0x9054954350929582905254a192a1a98193814081a92184a082a021a0a92051a850a892859184))).map Grid.toRows)
private def box17503_8_gram956_run8 : Option (Grid 11) := box17503_8_gram956_run8Rows.map Grid.ofRows
private theorem box17503_8_gram956_run8_eq : (box17503_8_gram956_run0.bind (run row17503Orientation.signs 8 0x9054954350929582905254a192a1a98193814081a92184a082a021a0a92051a850a892859184)) = box17503_8_gram956_run8 := by decide +kernel

private def box17503_8_gram956_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram956_run8.bind (run row17503Orientation.signs 8 0x9054954350929582905254a192a1a98193814081a921))).map Grid.toRows)
private def box17503_8_gram956_run16 : Option (Grid 11) := box17503_8_gram956_run16Rows.map Grid.ofRows
private theorem box17503_8_gram956_run16_eq : (box17503_8_gram956_run8.bind (run row17503Orientation.signs 8 0x9054954350929582905254a192a1a98193814081a921)) = box17503_8_gram956_run16 := by decide +kernel

private def box17503_8_gram956_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram956_run16.bind (run row17503Orientation.signs 3 0x905495435092))).map Grid.toRows)
private def box17503_8_gram956_run24 : Option (Grid 11) := box17503_8_gram956_run24Rows.map Grid.ofRows
private theorem box17503_8_gram956_run24_eq : (box17503_8_gram956_run16.bind (run row17503Orientation.signs 3 0x905495435092)) = box17503_8_gram956_run24 := by decide +kernel

private theorem box17503_8_gram956_run : box17503_8_gram955_left.bind (run row17503Orientation.signs 27 0x9054954350929582905254a192a1a98193814081a92184a082a021a0a92051a850a8928591849084954384a193814381a08140818031) = box17503_8_gram956_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x9054954350929582905254a192a1a98193814081a92184a082a021a0a92051a850a8928591849084954384a193814381a08140818031 box17503_8_gram956_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x9054954350929582905254a192a1a98193814081a92184a082a021a0a92051a850a892859184 box17503_8_gram956_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x9054954350929582905254a192a1a98193814081a921 box17503_8_gram956_run16_eq (box17503_8_gram956_run24_eq)))

def box17503_8_gram956 : Tree 11 := .close 27 0x9054954350929582905254a192a1a98193814081a92184a082a021a0a92051a850a8928591849084954384a193814381a08140818031
private theorem box17503_8_gram956_checked : box17503_8_gram956.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram955_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram956_run (by decide +kernel)

private def box17503_8_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram955_right.bind (run row17503Orientation.signs 8 0x809490a29052a98150a892859184954384a193814381a0818031))).map Grid.toRows)
private def box17503_8_gram957_run0 : Option (Grid 11) := box17503_8_gram957_run0Rows.map Grid.ofRows
private theorem box17503_8_gram957_run0_eq : (box17503_8_gram955_right.bind (run row17503Orientation.signs 8 0x809490a29052a98150a892859184954384a193814381a0818031)) = box17503_8_gram957_run0 := by decide +kernel

private def box17503_8_gram957_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram957_run0.bind (run row17503Orientation.signs 5 0x809490a29052a98150a8))).map Grid.toRows)
private def box17503_8_gram957_run8 : Option (Grid 11) := box17503_8_gram957_run8Rows.map Grid.ofRows
private theorem box17503_8_gram957_run8_eq : (box17503_8_gram957_run0.bind (run row17503Orientation.signs 5 0x809490a29052a98150a8)) = box17503_8_gram957_run8 := by decide +kernel

private theorem box17503_8_gram957_run : box17503_8_gram955_right.bind (run row17503Orientation.signs 13 0x809490a29052a98150a892859184954384a193814381a0818031) = box17503_8_gram957_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x809490a29052a98150a892859184954384a193814381a0818031 box17503_8_gram957_run0_eq (box17503_8_gram957_run8_eq)

def box17503_8_gram957 : Tree 11 := .close 13 0x809490a29052a98150a892859184954384a193814381a0818031
private theorem box17503_8_gram957_checked : box17503_8_gram957.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram955_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram957_run (by decide +kernel)

def box17503_8_gram955 : Tree 11 := .split 18 0xa285918482a0a28584a082a0a28582a054a1a251904153a851a8918484a140a1a381a081 1 8 (136899671002453) box17503_8_gram956 box17503_8_gram957
private theorem box17503_8_gram955_checked : box17503_8_gram955.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram951_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram955_run box17503_8_gram955_left_eq box17503_8_gram955_right_eq box17503_8_gram956_checked box17503_8_gram957_checked

def box17503_8_gram951 : Tree 11 := .split 1 0xa041 8 10 (-84480884863233) box17503_8_gram952 box17503_8_gram955
private theorem box17503_8_gram951_checked : box17503_8_gram951.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram950_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram951_run box17503_8_gram951_left_eq box17503_8_gram951_right_eq box17503_8_gram952_checked box17503_8_gram955_checked

private def box17503_8_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram950_right.bind (run row17503Orientation.signs 3 0xa03191a4a381))).map Grid.toRows)
private def box17503_8_gram958_run0 : Option (Grid 11) := box17503_8_gram958_run0Rows.map Grid.ofRows
private theorem box17503_8_gram958_run0_eq : (box17503_8_gram950_right.bind (run row17503Orientation.signs 3 0xa03191a4a381)) = box17503_8_gram958_run0 := by decide +kernel

private theorem box17503_8_gram958_run : box17503_8_gram950_right.bind (run row17503Orientation.signs 3 0xa03191a4a381) = box17503_8_gram958_run0 :=
  box17503_8_gram958_run0_eq

private def box17503_8_gram958_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram958_run0 0 0 8 10 (-84480884863233) false).map Grid.toRows)
private def box17503_8_gram958_left : Option (Grid 11) := box17503_8_gram958_leftRows.map Grid.ofRows
private theorem box17503_8_gram958_left_eq : splitChild? row17503Orientation.signs box17503_8_gram958_run0 0 0 8 10 (-84480884863233) false = box17503_8_gram958_left := by decide +kernel

private def box17503_8_gram958_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram958_run0 0 0 8 10 (-84480884863233) true).map Grid.toRows)
private def box17503_8_gram958_right : Option (Grid 11) := box17503_8_gram958_rightRows.map Grid.ofRows
private theorem box17503_8_gram958_right_eq : splitChild? row17503Orientation.signs box17503_8_gram958_run0 0 0 8 10 (-84480884863233) true = box17503_8_gram958_right := by decide +kernel

private def box17503_8_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram958_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285903182a054a19381a25153a891a851a884a1a081))).map Grid.toRows)
private def box17503_8_gram959_run0 : Option (Grid 11) := box17503_8_gram959_run0Rows.map Grid.ofRows
private theorem box17503_8_gram959_run0_eq : (box17503_8_gram958_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285903182a054a19381a25153a891a851a884a1a081)) = box17503_8_gram959_run0 := by decide +kernel

private def box17503_8_gram959_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram959_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a285903182a0))).map Grid.toRows)
private def box17503_8_gram959_run8 : Option (Grid 11) := box17503_8_gram959_run8Rows.map Grid.ofRows
private theorem box17503_8_gram959_run8_eq : (box17503_8_gram959_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a285903182a0)) = box17503_8_gram959_run8 := by decide +kernel

private theorem box17503_8_gram959_run : box17503_8_gram958_left.bind (run row17503Orientation.signs 15 0xa28582a0a28582a0a285903182a054a19381a25153a891a851a884a1a081) = box17503_8_gram959_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a0a285903182a054a19381a25153a891a851a884a1a081 box17503_8_gram959_run0_eq (box17503_8_gram959_run8_eq)

private def box17503_8_gram959_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram959_run8 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram959_left : Option (Grid 11) := box17503_8_gram959_leftRows.map Grid.ofRows
private theorem box17503_8_gram959_left_eq : splitChild? row17503Orientation.signs box17503_8_gram959_run8 0 0 1 8 (136899671002453) false = box17503_8_gram959_left := by decide +kernel

private def box17503_8_gram959_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram959_run8 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram959_right : Option (Grid 11) := box17503_8_gram959_rightRows.map Grid.ofRows
private theorem box17503_8_gram959_right_eq : splitChild? row17503Orientation.signs box17503_8_gram959_run8 0 0 1 8 (136899671002453) true = box17503_8_gram959_right := by decide +kernel

private def box17503_8_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram959_left.bind (run row17503Orientation.signs 8 0xa940a920a285905292a1a9819081408182a021a050a891849084954384a14381a0818031))).map Grid.toRows)
private def box17503_8_gram960_run0 : Option (Grid 11) := box17503_8_gram960_run0Rows.map Grid.ofRows
private theorem box17503_8_gram960_run0_eq : (box17503_8_gram959_left.bind (run row17503Orientation.signs 8 0xa940a920a285905292a1a9819081408182a021a050a891849084954384a14381a0818031)) = box17503_8_gram960_run0 := by decide +kernel

private def box17503_8_gram960_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram960_run0.bind (run row17503Orientation.signs 8 0xa940a920a285905292a1a9819081408182a021a0))).map Grid.toRows)
private def box17503_8_gram960_run8 : Option (Grid 11) := box17503_8_gram960_run8Rows.map Grid.ofRows
private theorem box17503_8_gram960_run8_eq : (box17503_8_gram960_run0.bind (run row17503Orientation.signs 8 0xa940a920a285905292a1a9819081408182a021a0)) = box17503_8_gram960_run8 := by decide +kernel

private def box17503_8_gram960_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram960_run8.bind (run row17503Orientation.signs 2 0xa940a920))).map Grid.toRows)
private def box17503_8_gram960_run16 : Option (Grid 11) := box17503_8_gram960_run16Rows.map Grid.ofRows
private theorem box17503_8_gram960_run16_eq : (box17503_8_gram960_run8.bind (run row17503Orientation.signs 2 0xa940a920)) = box17503_8_gram960_run16 := by decide +kernel

private theorem box17503_8_gram960_run : box17503_8_gram959_left.bind (run row17503Orientation.signs 18 0xa940a920a285905292a1a9819081408182a021a050a891849084954384a14381a0818031) = box17503_8_gram960_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa940a920a285905292a1a9819081408182a021a050a891849084954384a14381a0818031 box17503_8_gram960_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa940a920a285905292a1a9819081408182a021a0 box17503_8_gram960_run8_eq (box17503_8_gram960_run16_eq))

def box17503_8_gram960 : Tree 11 := .close 18 0xa940a920a285905292a1a9819081408182a021a050a891849084954384a14381a0818031
private theorem box17503_8_gram960_checked : box17503_8_gram960.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram959_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram960_run (by decide +kernel)

private def box17503_8_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram959_right.bind (run row17503Orientation.signs 8 0x90a29081a9419180a28591a2905292a182a021a091a850a89084a943954390a140a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_8_gram961_run0 : Option (Grid 11) := box17503_8_gram961_run0Rows.map Grid.ofRows
private theorem box17503_8_gram961_run0_eq : (box17503_8_gram959_right.bind (run row17503Orientation.signs 8 0x90a29081a9419180a28591a2905292a182a021a091a850a89084a943954390a140a1a981a38193814381a0818031)) = box17503_8_gram961_run0 := by decide +kernel

private def box17503_8_gram961_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram961_run0.bind (run row17503Orientation.signs 8 0x90a29081a9419180a28591a2905292a182a021a091a850a89084a9439543))).map Grid.toRows)
private def box17503_8_gram961_run8 : Option (Grid 11) := box17503_8_gram961_run8Rows.map Grid.ofRows
private theorem box17503_8_gram961_run8_eq : (box17503_8_gram961_run0.bind (run row17503Orientation.signs 8 0x90a29081a9419180a28591a2905292a182a021a091a850a89084a9439543)) = box17503_8_gram961_run8 := by decide +kernel

private def box17503_8_gram961_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram961_run8.bind (run row17503Orientation.signs 7 0x90a29081a9419180a28591a29052))).map Grid.toRows)
private def box17503_8_gram961_run16 : Option (Grid 11) := box17503_8_gram961_run16Rows.map Grid.ofRows
private theorem box17503_8_gram961_run16_eq : (box17503_8_gram961_run8.bind (run row17503Orientation.signs 7 0x90a29081a9419180a28591a29052)) = box17503_8_gram961_run16 := by decide +kernel

private theorem box17503_8_gram961_run : box17503_8_gram959_right.bind (run row17503Orientation.signs 23 0x90a29081a9419180a28591a2905292a182a021a091a850a89084a943954390a140a1a981a38193814381a0818031) = box17503_8_gram961_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x90a29081a9419180a28591a2905292a182a021a091a850a89084a943954390a140a1a981a38193814381a0818031 box17503_8_gram961_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x90a29081a9419180a28591a2905292a182a021a091a850a89084a9439543 box17503_8_gram961_run8_eq (box17503_8_gram961_run16_eq))

def box17503_8_gram961 : Tree 11 := .close 23 0x90a29081a9419180a28591a2905292a182a021a091a850a89084a943954390a140a1a981a38193814381a0818031
private theorem box17503_8_gram961_checked : box17503_8_gram961.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram959_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram961_run (by decide +kernel)

def box17503_8_gram959 : Tree 11 := .split 15 0xa28582a0a28582a0a285903182a054a19381a25153a891a851a884a1a081 1 8 (136899671002453) box17503_8_gram960 box17503_8_gram961
private theorem box17503_8_gram959_checked : box17503_8_gram959.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram958_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram959_run box17503_8_gram959_left_eq box17503_8_gram959_right_eq box17503_8_gram960_checked box17503_8_gram961_checked

private def box17503_8_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram958_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285904182a054a1a25153a851a8a081))).map Grid.toRows)
private def box17503_8_gram962_run0 : Option (Grid 11) := box17503_8_gram962_run0Rows.map Grid.ofRows
private theorem box17503_8_gram962_run0_eq : (box17503_8_gram958_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285904182a054a1a25153a851a8a081)) = box17503_8_gram962_run0 := by decide +kernel

private def box17503_8_gram962_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram962_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_8_gram962_run8 : Option (Grid 11) := box17503_8_gram962_run8Rows.map Grid.ofRows
private theorem box17503_8_gram962_run8_eq : (box17503_8_gram962_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_8_gram962_run8 := by decide +kernel

private theorem box17503_8_gram962_run : box17503_8_gram958_right.bind (run row17503Orientation.signs 12 0xa28582a0a28582a0a285904182a054a1a25153a851a8a081) = box17503_8_gram962_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a285904182a054a1a25153a851a8a081 box17503_8_gram962_run0_eq (box17503_8_gram962_run8_eq)

private def box17503_8_gram962_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram962_run8 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram962_left : Option (Grid 11) := box17503_8_gram962_leftRows.map Grid.ofRows
private theorem box17503_8_gram962_left_eq : splitChild? row17503Orientation.signs box17503_8_gram962_run8 0 0 1 8 (136899671002453) false = box17503_8_gram962_left := by decide +kernel

private def box17503_8_gram962_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram962_run8 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram962_right : Option (Grid 11) := box17503_8_gram962_rightRows.map Grid.ofRows
private theorem box17503_8_gram962_right_eq : splitChild? row17503Orientation.signs box17503_8_gram962_run8 0 0 1 8 (136899671002453) true = box17503_8_gram962_right := by decide +kernel

private def box17503_8_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram962_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a050a89184954384a193814381a0818031))).map Grid.toRows)
private def box17503_8_gram963_run0 : Option (Grid 11) := box17503_8_gram963_run0Rows.map Grid.ofRows
private theorem box17503_8_gram963_run0_eq : (box17503_8_gram962_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a050a89184954384a193814381a0818031)) = box17503_8_gram963_run0 := by decide +kernel

private def box17503_8_gram963_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram963_run0.bind (run row17503Orientation.signs 6 0x8094905292a1a981408121a0))).map Grid.toRows)
private def box17503_8_gram963_run8 : Option (Grid 11) := box17503_8_gram963_run8Rows.map Grid.ofRows
private theorem box17503_8_gram963_run8_eq : (box17503_8_gram963_run0.bind (run row17503Orientation.signs 6 0x8094905292a1a981408121a0)) = box17503_8_gram963_run8 := by decide +kernel

private theorem box17503_8_gram963_run : box17503_8_gram962_left.bind (run row17503Orientation.signs 14 0x8094905292a1a981408121a050a89184954384a193814381a0818031) = box17503_8_gram963_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x8094905292a1a981408121a050a89184954384a193814381a0818031 box17503_8_gram963_run0_eq (box17503_8_gram963_run8_eq)

def box17503_8_gram963 : Tree 11 := .close 14 0x8094905292a1a981408121a050a89184954384a193814381a0818031
private theorem box17503_8_gram963_checked : box17503_8_gram963.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram962_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram963_run (by decide +kernel)

private def box17503_8_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram962_right.bind (run row17503Orientation.signs 8 0xa84084104098905292a1a981408121a091a850a89184954384a193814381a0818031))).map Grid.toRows)
private def box17503_8_gram964_run0 : Option (Grid 11) := box17503_8_gram964_run0Rows.map Grid.ofRows
private theorem box17503_8_gram964_run0_eq : (box17503_8_gram962_right.bind (run row17503Orientation.signs 8 0xa84084104098905292a1a981408121a091a850a89184954384a193814381a0818031)) = box17503_8_gram964_run0 := by decide +kernel

private def box17503_8_gram964_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram964_run0.bind (run row17503Orientation.signs 8 0xa84084104098905292a1a981408121a091a8))).map Grid.toRows)
private def box17503_8_gram964_run8 : Option (Grid 11) := box17503_8_gram964_run8Rows.map Grid.ofRows
private theorem box17503_8_gram964_run8_eq : (box17503_8_gram964_run0.bind (run row17503Orientation.signs 8 0xa84084104098905292a1a981408121a091a8)) = box17503_8_gram964_run8 := by decide +kernel

private def box17503_8_gram964_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram964_run8.bind (run row17503Orientation.signs 1 0xa840))).map Grid.toRows)
private def box17503_8_gram964_run16 : Option (Grid 11) := box17503_8_gram964_run16Rows.map Grid.ofRows
private theorem box17503_8_gram964_run16_eq : (box17503_8_gram964_run8.bind (run row17503Orientation.signs 1 0xa840)) = box17503_8_gram964_run16 := by decide +kernel

private theorem box17503_8_gram964_run : box17503_8_gram962_right.bind (run row17503Orientation.signs 17 0xa84084104098905292a1a981408121a091a850a89184954384a193814381a0818031) = box17503_8_gram964_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa84084104098905292a1a981408121a091a850a89184954384a193814381a0818031 box17503_8_gram964_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa84084104098905292a1a981408121a091a8 box17503_8_gram964_run8_eq (box17503_8_gram964_run16_eq))

def box17503_8_gram964 : Tree 11 := .close 17 0xa84084104098905292a1a981408121a091a850a89184954384a193814381a0818031
private theorem box17503_8_gram964_checked : box17503_8_gram964.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram962_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram964_run (by decide +kernel)

def box17503_8_gram962 : Tree 11 := .split 12 0xa28582a0a28582a0a285904182a054a1a25153a851a8a081 1 8 (136899671002453) box17503_8_gram963 box17503_8_gram964
private theorem box17503_8_gram962_checked : box17503_8_gram962.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram958_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram962_run box17503_8_gram962_left_eq box17503_8_gram962_right_eq box17503_8_gram963_checked box17503_8_gram964_checked

def box17503_8_gram958 : Tree 11 := .split 3 0xa03191a4a381 8 10 (-84480884863233) box17503_8_gram959 box17503_8_gram962
private theorem box17503_8_gram958_checked : box17503_8_gram958.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram950_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram958_run box17503_8_gram958_left_eq box17503_8_gram958_right_eq box17503_8_gram959_checked box17503_8_gram962_checked

def box17503_8_gram950 : Tree 11 := .split 3 0x408184a18031 1 10 (134972278045933) box17503_8_gram951 box17503_8_gram958
private theorem box17503_8_gram950_checked : box17503_8_gram950.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram942_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram950_run box17503_8_gram950_left_eq box17503_8_gram950_right_eq box17503_8_gram951_checked box17503_8_gram958_checked

def box17503_8_gram942 : Tree 11 := .split 0 0x0 1 8 (124662301298082) box17503_8_gram943 box17503_8_gram950
private theorem box17503_8_gram942_checked : box17503_8_gram942.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram941_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram942_run box17503_8_gram942_left_eq box17503_8_gram942_right_eq box17503_8_gram943_checked box17503_8_gram950_checked

private theorem box17503_8_gram965_run : box17503_8_gram941_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram941_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram941_right

private def box17503_8_gram965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram941_right 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram965_left : Option (Grid 11) := box17503_8_gram965_leftRows.map Grid.ofRows
private theorem box17503_8_gram965_left_eq : splitChild? row17503Orientation.signs box17503_8_gram941_right 0 0 1 8 (124662301298082) false = box17503_8_gram965_left := by decide +kernel

private def box17503_8_gram965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram941_right 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram965_right : Option (Grid 11) := box17503_8_gram965_rightRows.map Grid.ofRows
private theorem box17503_8_gram965_right_eq : splitChild? row17503Orientation.signs box17503_8_gram941_right 0 0 1 8 (124662301298082) true = box17503_8_gram965_right := by decide +kernel

private def box17503_8_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram965_left.bind (run row17503Orientation.signs 8 0x938151a891845183904184a053a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram966_run0 : Option (Grid 11) := box17503_8_gram966_run0Rows.map Grid.ofRows
private theorem box17503_8_gram966_run0_eq : (box17503_8_gram965_left.bind (run row17503Orientation.signs 8 0x938151a891845183904184a053a8918484a140a1a381a0818031)) = box17503_8_gram966_run0 := by decide +kernel

private def box17503_8_gram966_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram966_run0.bind (run row17503Orientation.signs 5 0x938151a8918451839041))).map Grid.toRows)
private def box17503_8_gram966_run8 : Option (Grid 11) := box17503_8_gram966_run8Rows.map Grid.ofRows
private theorem box17503_8_gram966_run8_eq : (box17503_8_gram966_run0.bind (run row17503Orientation.signs 5 0x938151a8918451839041)) = box17503_8_gram966_run8 := by decide +kernel

private theorem box17503_8_gram966_run : box17503_8_gram965_left.bind (run row17503Orientation.signs 13 0x938151a891845183904184a053a8918484a140a1a381a0818031) = box17503_8_gram966_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x938151a891845183904184a053a8918484a140a1a381a0818031 box17503_8_gram966_run0_eq (box17503_8_gram966_run8_eq)

private def box17503_8_gram966_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram966_run8 0 0 1 10 (134972278045933) false).map Grid.toRows)
private def box17503_8_gram966_left : Option (Grid 11) := box17503_8_gram966_leftRows.map Grid.ofRows
private theorem box17503_8_gram966_left_eq : splitChild? row17503Orientation.signs box17503_8_gram966_run8 0 0 1 10 (134972278045933) false = box17503_8_gram966_left := by decide +kernel

private def box17503_8_gram966_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram966_run8 0 0 1 10 (134972278045933) true).map Grid.toRows)
private def box17503_8_gram966_right : Option (Grid 11) := box17503_8_gram966_rightRows.map Grid.ofRows
private theorem box17503_8_gram966_right_eq : splitChild? row17503Orientation.signs box17503_8_gram966_run8 0 0 1 10 (134972278045933) true = box17503_8_gram966_right := by decide +kernel

private def box17503_8_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram966_left.bind (run row17503Orientation.signs 8 0x9276728575a197818731923182a032a075a8a2859184718387a184a082a051a887a3a381a081a251))).map Grid.toRows)
private def box17503_8_gram967_run0 : Option (Grid 11) := box17503_8_gram967_run0Rows.map Grid.ofRows
private theorem box17503_8_gram967_run0_eq : (box17503_8_gram966_left.bind (run row17503Orientation.signs 8 0x9276728575a197818731923182a032a075a8a2859184718387a184a082a051a887a3a381a081a251)) = box17503_8_gram967_run0 := by decide +kernel

private def box17503_8_gram967_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram967_run0.bind (run row17503Orientation.signs 8 0x9276728575a197818731923182a032a075a8a28591847183))).map Grid.toRows)
private def box17503_8_gram967_run8 : Option (Grid 11) := box17503_8_gram967_run8Rows.map Grid.ofRows
private theorem box17503_8_gram967_run8_eq : (box17503_8_gram967_run0.bind (run row17503Orientation.signs 8 0x9276728575a197818731923182a032a075a8a28591847183)) = box17503_8_gram967_run8 := by decide +kernel

private def box17503_8_gram967_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram967_run8.bind (run row17503Orientation.signs 4 0x9276728575a19781))).map Grid.toRows)
private def box17503_8_gram967_run16 : Option (Grid 11) := box17503_8_gram967_run16Rows.map Grid.ofRows
private theorem box17503_8_gram967_run16_eq : (box17503_8_gram967_run8.bind (run row17503Orientation.signs 4 0x9276728575a19781)) = box17503_8_gram967_run16 := by decide +kernel

private theorem box17503_8_gram967_run : box17503_8_gram966_left.bind (run row17503Orientation.signs 20 0x9276728575a197818731923182a032a075a8a2859184718387a184a082a051a887a3a381a081a251) = box17503_8_gram967_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x9276728575a197818731923182a032a075a8a2859184718387a184a082a051a887a3a381a081a251 box17503_8_gram967_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x9276728575a197818731923182a032a075a8a28591847183 box17503_8_gram967_run8_eq (box17503_8_gram967_run16_eq))

def box17503_8_gram967 : Tree 11 := .close 20 0x9276728575a197818731923182a032a075a8a2859184718387a184a082a051a887a3a381a081a251
private theorem box17503_8_gram967_checked : box17503_8_gram967.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram966_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram967_run (by decide +kernel)

private def box17503_8_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram966_right.bind (run row17503Orientation.signs 8 0x80949052923121a09580324043104298a285923184a082a042a032a0a28590844381408184a082a0a31050a8a251a041))).map Grid.toRows)
private def box17503_8_gram968_run0 : Option (Grid 11) := box17503_8_gram968_run0Rows.map Grid.ofRows
private theorem box17503_8_gram968_run0_eq : (box17503_8_gram966_right.bind (run row17503Orientation.signs 8 0x80949052923121a09580324043104298a285923184a082a042a032a0a28590844381408184a082a0a31050a8a251a041)) = box17503_8_gram968_run0 := by decide +kernel

private def box17503_8_gram968_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram968_run0.bind (run row17503Orientation.signs 8 0x80949052923121a09580324043104298a285923184a082a042a032a0a2859084))).map Grid.toRows)
private def box17503_8_gram968_run8 : Option (Grid 11) := box17503_8_gram968_run8Rows.map Grid.ofRows
private theorem box17503_8_gram968_run8_eq : (box17503_8_gram968_run0.bind (run row17503Orientation.signs 8 0x80949052923121a09580324043104298a285923184a082a042a032a0a2859084)) = box17503_8_gram968_run8 := by decide +kernel

private def box17503_8_gram968_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram968_run8.bind (run row17503Orientation.signs 8 0x80949052923121a09580324043104298))).map Grid.toRows)
private def box17503_8_gram968_run16 : Option (Grid 11) := box17503_8_gram968_run16Rows.map Grid.ofRows
private theorem box17503_8_gram968_run16_eq : (box17503_8_gram968_run8.bind (run row17503Orientation.signs 8 0x80949052923121a09580324043104298)) = box17503_8_gram968_run16 := by decide +kernel

private theorem box17503_8_gram968_run : box17503_8_gram966_right.bind (run row17503Orientation.signs 24 0x80949052923121a09580324043104298a285923184a082a042a032a0a28590844381408184a082a0a31050a8a251a041) = box17503_8_gram968_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x80949052923121a09580324043104298a285923184a082a042a032a0a28590844381408184a082a0a31050a8a251a041 box17503_8_gram968_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x80949052923121a09580324043104298a285923184a082a042a032a0a2859084 box17503_8_gram968_run8_eq (box17503_8_gram968_run16_eq))

def box17503_8_gram968 : Tree 11 := .close 24 0x80949052923121a09580324043104298a285923184a082a042a032a0a28590844381408184a082a0a31050a8a251a041
private theorem box17503_8_gram968_checked : box17503_8_gram968.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram966_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram968_run (by decide +kernel)

def box17503_8_gram966 : Tree 11 := .split 13 0x938151a891845183904184a053a8918484a140a1a381a0818031 1 10 (134972278045933) box17503_8_gram967 box17503_8_gram968
private theorem box17503_8_gram966_checked : box17503_8_gram966.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram965_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram966_run box17503_8_gram966_left_eq box17503_8_gram966_right_eq box17503_8_gram967_checked box17503_8_gram968_checked

private def box17503_8_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram965_right.bind (run row17503Orientation.signs 4 0xa081a083a3818031))).map Grid.toRows)
private def box17503_8_gram969_run0 : Option (Grid 11) := box17503_8_gram969_run0Rows.map Grid.ofRows
private theorem box17503_8_gram969_run0_eq : (box17503_8_gram965_right.bind (run row17503Orientation.signs 4 0xa081a083a3818031)) = box17503_8_gram969_run0 := by decide +kernel

private theorem box17503_8_gram969_run : box17503_8_gram965_right.bind (run row17503Orientation.signs 4 0xa081a083a3818031) = box17503_8_gram969_run0 :=
  box17503_8_gram969_run0_eq

private def box17503_8_gram969_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram969_run0 0 0 1 10 (134972278045933) false).map Grid.toRows)
private def box17503_8_gram969_left : Option (Grid 11) := box17503_8_gram969_leftRows.map Grid.ofRows
private theorem box17503_8_gram969_left_eq : splitChild? row17503Orientation.signs box17503_8_gram969_run0 0 0 1 10 (134972278045933) false = box17503_8_gram969_left := by decide +kernel

private def box17503_8_gram969_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram969_run0 0 0 1 10 (134972278045933) true).map Grid.toRows)
private def box17503_8_gram969_right : Option (Grid 11) := box17503_8_gram969_rightRows.map Grid.ofRows
private theorem box17503_8_gram969_right_eq : splitChild? row17503Orientation.signs box17503_8_gram969_run0 0 0 1 10 (134972278045933) true = box17503_8_gram969_right := by decide +kernel

private def box17503_8_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram969_left.bind (run row17503Orientation.signs 8 0x21a4924342a132104298a28521a482a021a04298a28582a0a28582a0a28592a1a981938182a021a0a285918484a082a042a0a28582a0a2854381408184a082a0a25151a884a140a1a081))).map Grid.toRows)
private def box17503_8_gram970_run0 : Option (Grid 11) := box17503_8_gram970_run0Rows.map Grid.ofRows
private theorem box17503_8_gram970_run0_eq : (box17503_8_gram969_left.bind (run row17503Orientation.signs 8 0x21a4924342a132104298a28521a482a021a04298a28582a0a28582a0a28592a1a981938182a021a0a285918484a082a042a0a28582a0a2854381408184a082a0a25151a884a140a1a081)) = box17503_8_gram970_run0 := by decide +kernel

private def box17503_8_gram970_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram970_run0.bind (run row17503Orientation.signs 8 0x21a4924342a132104298a28521a482a021a04298a28582a0a28582a0a28592a1a981938182a021a0a285918484a082a042a0a28582a0a2854381))).map Grid.toRows)
private def box17503_8_gram970_run8 : Option (Grid 11) := box17503_8_gram970_run8Rows.map Grid.ofRows
private theorem box17503_8_gram970_run8_eq : (box17503_8_gram970_run0.bind (run row17503Orientation.signs 8 0x21a4924342a132104298a28521a482a021a04298a28582a0a28582a0a28592a1a981938182a021a0a285918484a082a042a0a28582a0a2854381)) = box17503_8_gram970_run8 := by decide +kernel

private def box17503_8_gram970_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram970_run8.bind (run row17503Orientation.signs 8 0x21a4924342a132104298a28521a482a021a04298a28582a0a28582a0a28592a1a981938182a021a0a285))).map Grid.toRows)
private def box17503_8_gram970_run16 : Option (Grid 11) := box17503_8_gram970_run16Rows.map Grid.ofRows
private theorem box17503_8_gram970_run16_eq : (box17503_8_gram970_run8.bind (run row17503Orientation.signs 8 0x21a4924342a132104298a28521a482a021a04298a28582a0a28582a0a28592a1a981938182a021a0a285)) = box17503_8_gram970_run16 := by decide +kernel

private def box17503_8_gram970_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram970_run16.bind (run row17503Orientation.signs 8 0x21a4924342a132104298a28521a482a021a04298a28582a0a285))).map Grid.toRows)
private def box17503_8_gram970_run24 : Option (Grid 11) := box17503_8_gram970_run24Rows.map Grid.ofRows
private theorem box17503_8_gram970_run24_eq : (box17503_8_gram970_run16.bind (run row17503Orientation.signs 8 0x21a4924342a132104298a28521a482a021a04298a28582a0a285)) = box17503_8_gram970_run24 := by decide +kernel

private def box17503_8_gram970_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram970_run24.bind (run row17503Orientation.signs 5 0x21a4924342a132104298))).map Grid.toRows)
private def box17503_8_gram970_run32 : Option (Grid 11) := box17503_8_gram970_run32Rows.map Grid.ofRows
private theorem box17503_8_gram970_run32_eq : (box17503_8_gram970_run24.bind (run row17503Orientation.signs 5 0x21a4924342a132104298)) = box17503_8_gram970_run32 := by decide +kernel

private theorem box17503_8_gram970_run : box17503_8_gram969_left.bind (run row17503Orientation.signs 37 0x21a4924342a132104298a28521a482a021a04298a28582a0a28582a0a28592a1a981938182a021a0a285918484a082a042a0a28582a0a2854381408184a082a0a25151a884a140a1a081) = box17503_8_gram970_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x21a4924342a132104298a28521a482a021a04298a28582a0a28582a0a28592a1a981938182a021a0a285918484a082a042a0a28582a0a2854381408184a082a0a25151a884a140a1a081 box17503_8_gram970_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x21a4924342a132104298a28521a482a021a04298a28582a0a28582a0a28592a1a981938182a021a0a285918484a082a042a0a28582a0a2854381 box17503_8_gram970_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x21a4924342a132104298a28521a482a021a04298a28582a0a28582a0a28592a1a981938182a021a0a285 box17503_8_gram970_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x21a4924342a132104298a28521a482a021a04298a28582a0a285 box17503_8_gram970_run24_eq (box17503_8_gram970_run32_eq))))

private def box17503_8_gram970_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram970_run32 0 0 8 10 (-59235188271883) false).map Grid.toRows)
private def box17503_8_gram970_left : Option (Grid 11) := box17503_8_gram970_leftRows.map Grid.ofRows
private theorem box17503_8_gram970_left_eq : splitChild? row17503Orientation.signs box17503_8_gram970_run32 0 0 8 10 (-59235188271883) false = box17503_8_gram970_left := by decide +kernel

private def box17503_8_gram970_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram970_run32 0 0 8 10 (-59235188271883) true).map Grid.toRows)
private def box17503_8_gram970_right : Option (Grid 11) := box17503_8_gram970_rightRows.map Grid.ofRows
private theorem box17503_8_gram970_right_eq : splitChild? row17503Orientation.signs box17503_8_gram970_run32 0 0 8 10 (-59235188271883) true = box17503_8_gram970_right := by decide +kernel

private def box17503_8_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram970_left.bind (run row17503Orientation.signs 8 0x80949062603292a1a981321091a421a4a98292a1a98182a021a04298a285918484a0))).map Grid.toRows)
private def box17503_8_gram971_run0 : Option (Grid 11) := box17503_8_gram971_run0Rows.map Grid.ofRows
private theorem box17503_8_gram971_run0_eq : (box17503_8_gram970_left.bind (run row17503Orientation.signs 8 0x80949062603292a1a981321091a421a4a98292a1a98182a021a04298a285918484a0)) = box17503_8_gram971_run0 := by decide +kernel

private def box17503_8_gram971_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram971_run0.bind (run row17503Orientation.signs 8 0x80949062603292a1a981321091a421a4a982))).map Grid.toRows)
private def box17503_8_gram971_run8 : Option (Grid 11) := box17503_8_gram971_run8Rows.map Grid.ofRows
private theorem box17503_8_gram971_run8_eq : (box17503_8_gram971_run0.bind (run row17503Orientation.signs 8 0x80949062603292a1a981321091a421a4a982)) = box17503_8_gram971_run8 := by decide +kernel

private def box17503_8_gram971_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram971_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_8_gram971_run16 : Option (Grid 11) := box17503_8_gram971_run16Rows.map Grid.ofRows
private theorem box17503_8_gram971_run16_eq : (box17503_8_gram971_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_8_gram971_run16 := by decide +kernel

private theorem box17503_8_gram971_run : box17503_8_gram970_left.bind (run row17503Orientation.signs 17 0x80949062603292a1a981321091a421a4a98292a1a98182a021a04298a285918484a0) = box17503_8_gram971_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x80949062603292a1a981321091a421a4a98292a1a98182a021a04298a285918484a0 box17503_8_gram971_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x80949062603292a1a981321091a421a4a982 box17503_8_gram971_run8_eq (box17503_8_gram971_run16_eq))

def box17503_8_gram971 : Tree 11 := .close 17 0x80949062603292a1a981321091a421a4a98292a1a98182a021a04298a285918484a0
private theorem box17503_8_gram971_checked : box17503_8_gram971.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram970_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram971_run (by decide +kernel)

private def box17503_8_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram970_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a482947183975395439582976287a175a154a192a172a142a1a98193814381a92184a082a021a075a853a851a84298a28591a487a3a98240a1a381a081a32184a082a03210))).map Grid.toRows)
private def box17503_8_gram972_run0 : Option (Grid 11) := box17503_8_gram972_run0Rows.map Grid.ofRows
private theorem box17503_8_gram972_run0_eq : (box17503_8_gram970_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a482947183975395439582976287a175a154a192a172a142a1a98193814381a92184a082a021a075a853a851a84298a28591a487a3a98240a1a381a081a32184a082a03210)) = box17503_8_gram972_run0 := by decide +kernel

private def box17503_8_gram972_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram972_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a482947183975395439582976287a175a154a192a172a142a1a98193814381a92184a082a021a075a853a851a84298a28591a487a3))).map Grid.toRows)
private def box17503_8_gram972_run8 : Option (Grid 11) := box17503_8_gram972_run8Rows.map Grid.ofRows
private theorem box17503_8_gram972_run8_eq : (box17503_8_gram972_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a482947183975395439582976287a175a154a192a172a142a1a98193814381a92184a082a021a075a853a851a84298a28591a487a3)) = box17503_8_gram972_run8 := by decide +kernel

private def box17503_8_gram972_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram972_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a482947183975395439582976287a175a154a192a172a142a1a98193814381a92184a082a0))).map Grid.toRows)
private def box17503_8_gram972_run16 : Option (Grid 11) := box17503_8_gram972_run16Rows.map Grid.ofRows
private theorem box17503_8_gram972_run16_eq : (box17503_8_gram972_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a482947183975395439582976287a175a154a192a172a142a1a98193814381a92184a082a0)) = box17503_8_gram972_run16 := by decide +kernel

private def box17503_8_gram972_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram972_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a482947183975395439582976287a175a154a192a1))).map Grid.toRows)
private def box17503_8_gram972_run24 : Option (Grid 11) := box17503_8_gram972_run24Rows.map Grid.ofRows
private theorem box17503_8_gram972_run24_eq : (box17503_8_gram972_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a482947183975395439582976287a175a154a192a1)) = box17503_8_gram972_run24 := by decide +kernel

private def box17503_8_gram972_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram972_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a482947183))).map Grid.toRows)
private def box17503_8_gram972_run32 : Option (Grid 11) := box17503_8_gram972_run32Rows.map Grid.ofRows
private theorem box17503_8_gram972_run32_eq : (box17503_8_gram972_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a482947183)) = box17503_8_gram972_run32 := by decide +kernel

private theorem box17503_8_gram972_run : box17503_8_gram970_right.bind (run row17503Orientation.signs 40 0x21a7219772969276a28591a482947183975395439582976287a175a154a192a172a142a1a98193814381a92184a082a021a075a853a851a84298a28591a487a3a98240a1a381a081a32184a082a03210) = box17503_8_gram972_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x21a7219772969276a28591a482947183975395439582976287a175a154a192a172a142a1a98193814381a92184a082a021a075a853a851a84298a28591a487a3a98240a1a381a081a32184a082a03210 box17503_8_gram972_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x21a7219772969276a28591a482947183975395439582976287a175a154a192a172a142a1a98193814381a92184a082a021a075a853a851a84298a28591a487a3 box17503_8_gram972_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x21a7219772969276a28591a482947183975395439582976287a175a154a192a172a142a1a98193814381a92184a082a0 box17503_8_gram972_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x21a7219772969276a28591a482947183975395439582976287a175a154a192a1 box17503_8_gram972_run24_eq (box17503_8_gram972_run32_eq))))

def box17503_8_gram972 : Tree 11 := .close 40 0x21a7219772969276a28591a482947183975395439582976287a175a154a192a172a142a1a98193814381a92184a082a021a075a853a851a84298a28591a487a3a98240a1a381a081a32184a082a03210
private theorem box17503_8_gram972_checked : box17503_8_gram972.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram970_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram972_run (by decide +kernel)

def box17503_8_gram970 : Tree 11 := .split 37 0x21a4924342a132104298a28521a482a021a04298a28582a0a28582a0a28592a1a981938182a021a0a285918484a082a042a0a28582a0a2854381408184a082a0a25151a884a140a1a081 8 10 (-59235188271883) box17503_8_gram971 box17503_8_gram972
private theorem box17503_8_gram970_checked : box17503_8_gram970.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram969_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram970_run box17503_8_gram970_left_eq box17503_8_gram970_right_eq box17503_8_gram971_checked box17503_8_gram972_checked

private def box17503_8_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram969_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28582a0a25151a891a451a4a041))).map Grid.toRows)
private def box17503_8_gram973_run0 : Option (Grid 11) := box17503_8_gram973_run0Rows.map Grid.ofRows
private theorem box17503_8_gram973_run0_eq : (box17503_8_gram969_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28582a0a25151a891a451a4a041)) = box17503_8_gram973_run0 := by decide +kernel

private def box17503_8_gram973_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram973_run0.bind (run row17503Orientation.signs 4 0x82a0a28582a0a285))).map Grid.toRows)
private def box17503_8_gram973_run8 : Option (Grid 11) := box17503_8_gram973_run8Rows.map Grid.ofRows
private theorem box17503_8_gram973_run8_eq : (box17503_8_gram973_run0.bind (run row17503Orientation.signs 4 0x82a0a28582a0a285)) = box17503_8_gram973_run8 := by decide +kernel

private theorem box17503_8_gram973_run : box17503_8_gram969_right.bind (run row17503Orientation.signs 12 0x82a0a28582a0a28582a0a28582a0a25151a891a451a4a041) = box17503_8_gram973_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x82a0a28582a0a28582a0a28582a0a25151a891a451a4a041 box17503_8_gram973_run0_eq (box17503_8_gram973_run8_eq)

private def box17503_8_gram973_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram973_run8 0 0 8 10 (-59235188271883) false).map Grid.toRows)
private def box17503_8_gram973_left : Option (Grid 11) := box17503_8_gram973_leftRows.map Grid.ofRows
private theorem box17503_8_gram973_left_eq : splitChild? row17503Orientation.signs box17503_8_gram973_run8 0 0 8 10 (-59235188271883) false = box17503_8_gram973_left := by decide +kernel

private def box17503_8_gram973_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram973_run8 0 0 8 10 (-59235188271883) true).map Grid.toRows)
private def box17503_8_gram973_right : Option (Grid 11) := box17503_8_gram973_rightRows.map Grid.ofRows
private theorem box17503_8_gram973_right_eq : splitChild? row17503Orientation.signs box17503_8_gram973_run8 0 0 8 10 (-59235188271883) true = box17503_8_gram973_right := by decide +kernel

private def box17503_8_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram973_left.bind (run row17503Orientation.signs 7 0x903154a1938153a851a8a285a381))).map Grid.toRows)
private def box17503_8_gram974_run0 : Option (Grid 11) := box17503_8_gram974_run0Rows.map Grid.ofRows
private theorem box17503_8_gram974_run0_eq : (box17503_8_gram973_left.bind (run row17503Orientation.signs 7 0x903154a1938153a851a8a285a381)) = box17503_8_gram974_run0 := by decide +kernel

private theorem box17503_8_gram974_run : box17503_8_gram973_left.bind (run row17503Orientation.signs 7 0x903154a1938153a851a8a285a381) = box17503_8_gram974_run0 :=
  box17503_8_gram974_run0_eq

private def box17503_8_gram974_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram974_run0 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram974_left : Option (Grid 11) := box17503_8_gram974_leftRows.map Grid.ofRows
private theorem box17503_8_gram974_left_eq : splitChild? row17503Orientation.signs box17503_8_gram974_run0 0 0 1 8 (136899671002453) false = box17503_8_gram974_left := by decide +kernel

private def box17503_8_gram974_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram974_run0 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram974_right : Option (Grid 11) := box17503_8_gram974_rightRows.map Grid.ofRows
private theorem box17503_8_gram974_right_eq : splitChild? row17503Orientation.signs box17503_8_gram974_run0 0 0 1 8 (136899671002453) true = box17503_8_gram974_right := by decide +kernel

private def box17503_8_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram974_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a050a89184954384a193814381a0818031))).map Grid.toRows)
private def box17503_8_gram975_run0 : Option (Grid 11) := box17503_8_gram975_run0Rows.map Grid.ofRows
private theorem box17503_8_gram975_run0_eq : (box17503_8_gram974_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a050a89184954384a193814381a0818031)) = box17503_8_gram975_run0 := by decide +kernel

private def box17503_8_gram975_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram975_run0.bind (run row17503Orientation.signs 6 0x8094905292a1a981408121a0))).map Grid.toRows)
private def box17503_8_gram975_run8 : Option (Grid 11) := box17503_8_gram975_run8Rows.map Grid.ofRows
private theorem box17503_8_gram975_run8_eq : (box17503_8_gram975_run0.bind (run row17503Orientation.signs 6 0x8094905292a1a981408121a0)) = box17503_8_gram975_run8 := by decide +kernel

private theorem box17503_8_gram975_run : box17503_8_gram974_left.bind (run row17503Orientation.signs 14 0x8094905292a1a981408121a050a89184954384a193814381a0818031) = box17503_8_gram975_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x8094905292a1a981408121a050a89184954384a193814381a0818031 box17503_8_gram975_run0_eq (box17503_8_gram975_run8_eq)

def box17503_8_gram975 : Tree 11 := .close 14 0x8094905292a1a981408121a050a89184954384a193814381a0818031
private theorem box17503_8_gram975_checked : box17503_8_gram975.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram974_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram975_run (by decide +kernel)

private def box17503_8_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram974_right.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a050a89184954384a193814381a0818031))).map Grid.toRows)
private def box17503_8_gram976_run0 : Option (Grid 11) := box17503_8_gram976_run0Rows.map Grid.ofRows
private theorem box17503_8_gram976_run0_eq : (box17503_8_gram974_right.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a050a89184954384a193814381a0818031)) = box17503_8_gram976_run0 := by decide +kernel

private def box17503_8_gram976_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram976_run0.bind (run row17503Orientation.signs 6 0x8094905292a1a981408121a0))).map Grid.toRows)
private def box17503_8_gram976_run8 : Option (Grid 11) := box17503_8_gram976_run8Rows.map Grid.ofRows
private theorem box17503_8_gram976_run8_eq : (box17503_8_gram976_run0.bind (run row17503Orientation.signs 6 0x8094905292a1a981408121a0)) = box17503_8_gram976_run8 := by decide +kernel

private theorem box17503_8_gram976_run : box17503_8_gram974_right.bind (run row17503Orientation.signs 14 0x8094905292a1a981408121a050a89184954384a193814381a0818031) = box17503_8_gram976_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x8094905292a1a981408121a050a89184954384a193814381a0818031 box17503_8_gram976_run0_eq (box17503_8_gram976_run8_eq)

def box17503_8_gram976 : Tree 11 := .close 14 0x8094905292a1a981408121a050a89184954384a193814381a0818031
private theorem box17503_8_gram976_checked : box17503_8_gram976.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram974_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram976_run (by decide +kernel)

def box17503_8_gram974 : Tree 11 := .split 7 0x903154a1938153a851a8a285a381 1 8 (136899671002453) box17503_8_gram975 box17503_8_gram976
private theorem box17503_8_gram974_checked : box17503_8_gram974.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram973_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram974_run box17503_8_gram974_left_eq box17503_8_gram974_right_eq box17503_8_gram975_checked box17503_8_gram976_checked

private def box17503_8_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram973_right.bind (run row17503Orientation.signs 8 0x80949062603292a140a1a981a021321091a421a4a98292a1a98121a04298a28592859184954354a193814381904184a082a042a053a851a8a28540a1a381a081))).map Grid.toRows)
private def box17503_8_gram977_run0 : Option (Grid 11) := box17503_8_gram977_run0Rows.map Grid.ofRows
private theorem box17503_8_gram977_run0_eq : (box17503_8_gram973_right.bind (run row17503Orientation.signs 8 0x80949062603292a140a1a981a021321091a421a4a98292a1a98121a04298a28592859184954354a193814381904184a082a042a053a851a8a28540a1a381a081)) = box17503_8_gram977_run0 := by decide +kernel

private def box17503_8_gram977_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram977_run0.bind (run row17503Orientation.signs 8 0x80949062603292a140a1a981a021321091a421a4a98292a1a98121a04298a28592859184954354a193814381904184a0))).map Grid.toRows)
private def box17503_8_gram977_run8 : Option (Grid 11) := box17503_8_gram977_run8Rows.map Grid.ofRows
private theorem box17503_8_gram977_run8_eq : (box17503_8_gram977_run0.bind (run row17503Orientation.signs 8 0x80949062603292a140a1a981a021321091a421a4a98292a1a98121a04298a28592859184954354a193814381904184a0)) = box17503_8_gram977_run8 := by decide +kernel

private def box17503_8_gram977_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram977_run8.bind (run row17503Orientation.signs 8 0x80949062603292a140a1a981a021321091a421a4a98292a1a98121a04298a285))).map Grid.toRows)
private def box17503_8_gram977_run16 : Option (Grid 11) := box17503_8_gram977_run16Rows.map Grid.ofRows
private theorem box17503_8_gram977_run16_eq : (box17503_8_gram977_run8.bind (run row17503Orientation.signs 8 0x80949062603292a140a1a981a021321091a421a4a98292a1a98121a04298a285)) = box17503_8_gram977_run16 := by decide +kernel

private def box17503_8_gram977_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram977_run16.bind (run row17503Orientation.signs 8 0x80949062603292a140a1a981a0213210))).map Grid.toRows)
private def box17503_8_gram977_run24 : Option (Grid 11) := box17503_8_gram977_run24Rows.map Grid.ofRows
private theorem box17503_8_gram977_run24_eq : (box17503_8_gram977_run16.bind (run row17503Orientation.signs 8 0x80949062603292a140a1a981a0213210)) = box17503_8_gram977_run24 := by decide +kernel

private theorem box17503_8_gram977_run : box17503_8_gram973_right.bind (run row17503Orientation.signs 32 0x80949062603292a140a1a981a021321091a421a4a98292a1a98121a04298a28592859184954354a193814381904184a082a042a053a851a8a28540a1a381a081) = box17503_8_gram977_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x80949062603292a140a1a981a021321091a421a4a98292a1a98121a04298a28592859184954354a193814381904184a082a042a053a851a8a28540a1a381a081 box17503_8_gram977_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x80949062603292a140a1a981a021321091a421a4a98292a1a98121a04298a28592859184954354a193814381904184a0 box17503_8_gram977_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x80949062603292a140a1a981a021321091a421a4a98292a1a98121a04298a285 box17503_8_gram977_run16_eq (box17503_8_gram977_run24_eq)))

def box17503_8_gram977 : Tree 11 := .close 32 0x80949062603292a140a1a981a021321091a421a4a98292a1a98121a04298a28592859184954354a193814381904184a082a042a053a851a8a28540a1a381a081
private theorem box17503_8_gram977_checked : box17503_8_gram977.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram973_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram977_run (by decide +kernel)

def box17503_8_gram973 : Tree 11 := .split 12 0x82a0a28582a0a28582a0a28582a0a25151a891a451a4a041 8 10 (-59235188271883) box17503_8_gram974 box17503_8_gram977
private theorem box17503_8_gram973_checked : box17503_8_gram973.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram969_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram973_run box17503_8_gram973_left_eq box17503_8_gram973_right_eq box17503_8_gram974_checked box17503_8_gram977_checked

def box17503_8_gram969 : Tree 11 := .split 4 0xa081a083a3818031 1 10 (134972278045933) box17503_8_gram970 box17503_8_gram973
private theorem box17503_8_gram969_checked : box17503_8_gram969.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram965_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram969_run box17503_8_gram969_left_eq box17503_8_gram969_right_eq box17503_8_gram970_checked box17503_8_gram973_checked

def box17503_8_gram965 : Tree 11 := .split 0 0x0 1 8 (124662301298082) box17503_8_gram966 box17503_8_gram969
private theorem box17503_8_gram965_checked : box17503_8_gram965.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram941_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram965_run box17503_8_gram965_left_eq box17503_8_gram965_right_eq box17503_8_gram966_checked box17503_8_gram969_checked

def box17503_8_gram941 : Tree 11 := .split 2 0x51a4a041 8 10 (-71858036567558) box17503_8_gram942 box17503_8_gram965
theorem box17503_8_gram941_checked : box17503_8_gram941.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram925_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram941_run box17503_8_gram941_left_eq box17503_8_gram941_right_eq box17503_8_gram942_checked box17503_8_gram965_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
