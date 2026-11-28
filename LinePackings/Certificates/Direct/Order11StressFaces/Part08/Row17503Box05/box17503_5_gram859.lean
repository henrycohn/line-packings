module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_5_gram859_run : box17503_5_gram858_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram858_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram858_left

private def box17503_5_gram859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram858_left 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram859_left : Option (Grid 11) := box17503_5_gram859_leftRows.map Grid.ofRows
private theorem box17503_5_gram859_left_eq : splitChild? row17503Orientation.signs box17503_5_gram858_left 0 0 1 8 (172069478299726) false = box17503_5_gram859_left := by decide +kernel

private def box17503_5_gram859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram858_left 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram859_right : Option (Grid 11) := box17503_5_gram859_rightRows.map Grid.ofRows
private theorem box17503_5_gram859_right_eq : splitChild? row17503Orientation.signs box17503_5_gram858_left 0 0 1 8 (172069478299726) true = box17503_5_gram859_right := by decide +kernel

private def box17503_5_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram859_left.bind (run row17503Orientation.signs 5 0x90319381918393818031))).map Grid.toRows)
private def box17503_5_gram860_run0 : Option (Grid 11) := box17503_5_gram860_run0Rows.map Grid.ofRows
private theorem box17503_5_gram860_run0_eq : (box17503_5_gram859_left.bind (run row17503Orientation.signs 5 0x90319381918393818031)) = box17503_5_gram860_run0 := by decide +kernel

private theorem box17503_5_gram860_run : box17503_5_gram859_left.bind (run row17503Orientation.signs 5 0x90319381918393818031) = box17503_5_gram860_run0 :=
  box17503_5_gram860_run0_eq

private def box17503_5_gram860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram860_run0 0 0 1 10 (132957403678015) false).map Grid.toRows)
private def box17503_5_gram860_left : Option (Grid 11) := box17503_5_gram860_leftRows.map Grid.ofRows
private theorem box17503_5_gram860_left_eq : splitChild? row17503Orientation.signs box17503_5_gram860_run0 0 0 1 10 (132957403678015) false = box17503_5_gram860_left := by decide +kernel

private def box17503_5_gram860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram860_run0 0 0 1 10 (132957403678015) true).map Grid.toRows)
private def box17503_5_gram860_right : Option (Grid 11) := box17503_5_gram860_rightRows.map Grid.ofRows
private theorem box17503_5_gram860_right_eq : splitChild? row17503Orientation.signs box17503_5_gram860_run0 0 0 1 10 (132957403678015) true = box17503_5_gram860_right := by decide +kernel

private theorem box17503_5_gram861_run : box17503_5_gram860_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram860_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram860_left

private def box17503_5_gram861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram860_left 0 0 8 10 (-81885787159369) false).map Grid.toRows)
private def box17503_5_gram861_left : Option (Grid 11) := box17503_5_gram861_leftRows.map Grid.ofRows
private theorem box17503_5_gram861_left_eq : splitChild? row17503Orientation.signs box17503_5_gram860_left 0 0 8 10 (-81885787159369) false = box17503_5_gram861_left := by decide +kernel

private def box17503_5_gram861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram860_left 0 0 8 10 (-81885787159369) true).map Grid.toRows)
private def box17503_5_gram861_right : Option (Grid 11) := box17503_5_gram861_rightRows.map Grid.ofRows
private theorem box17503_5_gram861_right_eq : splitChild? row17503Orientation.signs box17503_5_gram860_left 0 0 8 10 (-81885787159369) true = box17503_5_gram861_right := by decide +kernel

private def box17503_5_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram861_left.bind (run row17503Orientation.signs 8 0x53a8a37171a474a1745175a154a1a25175a891a851a884a1a381))).map Grid.toRows)
private def box17503_5_gram862_run0 : Option (Grid 11) := box17503_5_gram862_run0Rows.map Grid.ofRows
private theorem box17503_5_gram862_run0_eq : (box17503_5_gram861_left.bind (run row17503Orientation.signs 8 0x53a8a37171a474a1745175a154a1a25175a891a851a884a1a381)) = box17503_5_gram862_run0 := by decide +kernel

private def box17503_5_gram862_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram862_run0.bind (run row17503Orientation.signs 5 0x53a8a37171a474a17451))).map Grid.toRows)
private def box17503_5_gram862_run8 : Option (Grid 11) := box17503_5_gram862_run8Rows.map Grid.ofRows
private theorem box17503_5_gram862_run8_eq : (box17503_5_gram862_run0.bind (run row17503Orientation.signs 5 0x53a8a37171a474a17451)) = box17503_5_gram862_run8 := by decide +kernel

private theorem box17503_5_gram862_run : box17503_5_gram861_left.bind (run row17503Orientation.signs 13 0x53a8a37171a474a1745175a154a1a25175a891a851a884a1a381) = box17503_5_gram862_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x53a8a37171a474a1745175a154a1a25175a891a851a884a1a381 box17503_5_gram862_run0_eq (box17503_5_gram862_run8_eq)

private def box17503_5_gram862_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram862_run8 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram862_left : Option (Grid 11) := box17503_5_gram862_leftRows.map Grid.ofRows
private theorem box17503_5_gram862_left_eq : splitChild? row17503Orientation.signs box17503_5_gram862_run8 0 0 1 8 (159705755286427) false = box17503_5_gram862_left := by decide +kernel

private def box17503_5_gram862_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram862_run8 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram862_right : Option (Grid 11) := box17503_5_gram862_rightRows.map Grid.ofRows
private theorem box17503_5_gram862_right_eq : splitChild? row17503Orientation.signs box17503_5_gram862_run8 0 0 1 8 (159705755286427) true = box17503_5_gram862_right := by decide +kernel

private def box17503_5_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram862_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285a943a9819381438182a091849543504384a1a3814381a08140818031))).map Grid.toRows)
private def box17503_5_gram863_run0 : Option (Grid 11) := box17503_5_gram863_run0Rows.map Grid.ofRows
private theorem box17503_5_gram863_run0_eq : (box17503_5_gram862_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285a943a9819381438182a091849543504384a1a3814381a08140818031)) = box17503_5_gram863_run0 := by decide +kernel

private def box17503_5_gram863_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram863_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285a943a9819381438182a09184))).map Grid.toRows)
private def box17503_5_gram863_run8 : Option (Grid 11) := box17503_5_gram863_run8Rows.map Grid.ofRows
private theorem box17503_5_gram863_run8_eq : (box17503_5_gram863_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285a943a9819381438182a09184)) = box17503_5_gram863_run8 := by decide +kernel

private def box17503_5_gram863_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram863_run8.bind (run row17503Orientation.signs 4 0x809490a2905292a1))).map Grid.toRows)
private def box17503_5_gram863_run16 : Option (Grid 11) := box17503_5_gram863_run16Rows.map Grid.ofRows
private theorem box17503_5_gram863_run16_eq : (box17503_5_gram863_run8.bind (run row17503Orientation.signs 4 0x809490a2905292a1)) = box17503_5_gram863_run16 := by decide +kernel

private theorem box17503_5_gram863_run : box17503_5_gram862_left.bind (run row17503Orientation.signs 20 0x809490a2905292a121a0a285a943a9819381438182a091849543504384a1a3814381a08140818031) = box17503_5_gram863_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x809490a2905292a121a0a285a943a9819381438182a091849543504384a1a3814381a08140818031 box17503_5_gram863_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a2905292a121a0a285a943a9819381438182a09184 box17503_5_gram863_run8_eq (box17503_5_gram863_run16_eq))

def box17503_5_gram863 : Tree 11 := .close 20 0x809490a2905292a121a0a285a943a9819381438182a091849543504384a1a3814381a08140818031
private theorem box17503_5_gram863_checked : box17503_5_gram863.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram862_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram863_run (by decide +kernel)

private def box17503_5_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram862_right.bind (run row17503Orientation.signs 8 0x9052953292a190a19381502121a0a210321021a995a89276a985a285928597a491a4a94393814381725182a0215095a853a891a851a850a8a985a943954384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_5_gram864_run0 : Option (Grid 11) := box17503_5_gram864_run0Rows.map Grid.ofRows
private theorem box17503_5_gram864_run0_eq : (box17503_5_gram862_right.bind (run row17503Orientation.signs 8 0x9052953292a190a19381502121a0a210321021a995a89276a985a285928597a491a4a94393814381725182a0215095a853a891a851a850a8a985a943954384a1a981a38193814381a0818031)) = box17503_5_gram864_run0 := by decide +kernel

private def box17503_5_gram864_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram864_run0.bind (run row17503Orientation.signs 8 0x9052953292a190a19381502121a0a210321021a995a89276a985a285928597a491a4a94393814381725182a0215095a853a891a851a850a8a985a943))).map Grid.toRows)
private def box17503_5_gram864_run8 : Option (Grid 11) := box17503_5_gram864_run8Rows.map Grid.ofRows
private theorem box17503_5_gram864_run8_eq : (box17503_5_gram864_run0.bind (run row17503Orientation.signs 8 0x9052953292a190a19381502121a0a210321021a995a89276a985a285928597a491a4a94393814381725182a0215095a853a891a851a850a8a985a943)) = box17503_5_gram864_run8 := by decide +kernel

private def box17503_5_gram864_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram864_run8.bind (run row17503Orientation.signs 8 0x9052953292a190a19381502121a0a210321021a995a89276a985a285928597a491a4a94393814381725182a0))).map Grid.toRows)
private def box17503_5_gram864_run16 : Option (Grid 11) := box17503_5_gram864_run16Rows.map Grid.ofRows
private theorem box17503_5_gram864_run16_eq : (box17503_5_gram864_run8.bind (run row17503Orientation.signs 8 0x9052953292a190a19381502121a0a210321021a995a89276a985a285928597a491a4a94393814381725182a0)) = box17503_5_gram864_run16 := by decide +kernel

private def box17503_5_gram864_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram864_run16.bind (run row17503Orientation.signs 8 0x9052953292a190a19381502121a0a210321021a995a89276a985a285))).map Grid.toRows)
private def box17503_5_gram864_run24 : Option (Grid 11) := box17503_5_gram864_run24Rows.map Grid.ofRows
private theorem box17503_5_gram864_run24_eq : (box17503_5_gram864_run16.bind (run row17503Orientation.signs 8 0x9052953292a190a19381502121a0a210321021a995a89276a985a285)) = box17503_5_gram864_run24 := by decide +kernel

private def box17503_5_gram864_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram864_run24.bind (run row17503Orientation.signs 6 0x9052953292a190a193815021))).map Grid.toRows)
private def box17503_5_gram864_run32 : Option (Grid 11) := box17503_5_gram864_run32Rows.map Grid.ofRows
private theorem box17503_5_gram864_run32_eq : (box17503_5_gram864_run24.bind (run row17503Orientation.signs 6 0x9052953292a190a193815021)) = box17503_5_gram864_run32 := by decide +kernel

private theorem box17503_5_gram864_run : box17503_5_gram862_right.bind (run row17503Orientation.signs 38 0x9052953292a190a19381502121a0a210321021a995a89276a985a285928597a491a4a94393814381725182a0215095a853a891a851a850a8a985a943954384a1a981a38193814381a0818031) = box17503_5_gram864_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x9052953292a190a19381502121a0a210321021a995a89276a985a285928597a491a4a94393814381725182a0215095a853a891a851a850a8a985a943954384a1a981a38193814381a0818031 box17503_5_gram864_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x9052953292a190a19381502121a0a210321021a995a89276a985a285928597a491a4a94393814381725182a0215095a853a891a851a850a8a985a943 box17503_5_gram864_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x9052953292a190a19381502121a0a210321021a995a89276a985a285928597a491a4a94393814381725182a0 box17503_5_gram864_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x9052953292a190a19381502121a0a210321021a995a89276a985a285 box17503_5_gram864_run24_eq (box17503_5_gram864_run32_eq))))

def box17503_5_gram864 : Tree 11 := .close 38 0x9052953292a190a19381502121a0a210321021a995a89276a985a285928597a491a4a94393814381725182a0215095a853a891a851a850a8a985a943954384a1a981a38193814381a0818031
private theorem box17503_5_gram864_checked : box17503_5_gram864.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram862_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram864_run (by decide +kernel)

def box17503_5_gram862 : Tree 11 := .split 13 0x53a8a37171a474a1745175a154a1a25175a891a851a884a1a381 1 8 (159705755286427) box17503_5_gram863 box17503_5_gram864
private theorem box17503_5_gram862_checked : box17503_5_gram862.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram861_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram862_run box17503_5_gram862_left_eq box17503_5_gram862_right_eq box17503_5_gram863_checked box17503_5_gram864_checked

private def box17503_5_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram861_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a081a25151a8a083a381))).map Grid.toRows)
private def box17503_5_gram865_run0 : Option (Grid 11) := box17503_5_gram865_run0Rows.map Grid.ofRows
private theorem box17503_5_gram865_run0_eq : (box17503_5_gram861_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a081a25151a8a083a381)) = box17503_5_gram865_run0 := by decide +kernel

private def box17503_5_gram865_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram865_run0.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285))).map Grid.toRows)
private def box17503_5_gram865_run8 : Option (Grid 11) := box17503_5_gram865_run8Rows.map Grid.ofRows
private theorem box17503_5_gram865_run8_eq : (box17503_5_gram865_run0.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285)) = box17503_5_gram865_run8 := by decide +kernel

private theorem box17503_5_gram865_run : box17503_5_gram861_right.bind (run row17503Orientation.signs 13 0xa28582a0a28582a0a28582a0a28582a0a081a25151a8a083a381) = box17503_5_gram865_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa28582a0a28582a0a28582a0a28582a0a081a25151a8a083a381 box17503_5_gram865_run0_eq (box17503_5_gram865_run8_eq)

private def box17503_5_gram865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram865_run8 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram865_left : Option (Grid 11) := box17503_5_gram865_leftRows.map Grid.ofRows
private theorem box17503_5_gram865_left_eq : splitChild? row17503Orientation.signs box17503_5_gram865_run8 0 0 1 8 (159705755286427) false = box17503_5_gram865_left := by decide +kernel

private def box17503_5_gram865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram865_run8 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram865_right : Option (Grid 11) := box17503_5_gram865_rightRows.map Grid.ofRows
private theorem box17503_5_gram865_right_eq : splitChild? row17503Orientation.signs box17503_5_gram865_run8 0 0 1 8 (159705755286427) true = box17503_5_gram865_right := by decide +kernel

private def box17503_5_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram865_left.bind (run row17503Orientation.signs 8 0xa94242a1a241a92121a0a92021a991a84298a985a28592859084a943954354a1a98193814381408182a053a851a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram866_run0 : Option (Grid 11) := box17503_5_gram866_run0Rows.map Grid.ofRows
private theorem box17503_5_gram866_run0_eq : (box17503_5_gram865_left.bind (run row17503Orientation.signs 8 0xa94242a1a241a92121a0a92021a991a84298a985a28592859084a943954354a1a98193814381408182a053a851a8918484a1a381a0818031)) = box17503_5_gram866_run0 := by decide +kernel

private def box17503_5_gram866_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram866_run0.bind (run row17503Orientation.signs 8 0xa94242a1a241a92121a0a92021a991a84298a985a28592859084a943954354a1a981938143814081))).map Grid.toRows)
private def box17503_5_gram866_run8 : Option (Grid 11) := box17503_5_gram866_run8Rows.map Grid.ofRows
private theorem box17503_5_gram866_run8_eq : (box17503_5_gram866_run0.bind (run row17503Orientation.signs 8 0xa94242a1a241a92121a0a92021a991a84298a985a28592859084a943954354a1a981938143814081)) = box17503_5_gram866_run8 := by decide +kernel

private def box17503_5_gram866_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram866_run8.bind (run row17503Orientation.signs 8 0xa94242a1a241a92121a0a92021a991a84298a985a2859285))).map Grid.toRows)
private def box17503_5_gram866_run16 : Option (Grid 11) := box17503_5_gram866_run16Rows.map Grid.ofRows
private theorem box17503_5_gram866_run16_eq : (box17503_5_gram866_run8.bind (run row17503Orientation.signs 8 0xa94242a1a241a92121a0a92021a991a84298a985a2859285)) = box17503_5_gram866_run16 := by decide +kernel

private def box17503_5_gram866_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram866_run16.bind (run row17503Orientation.signs 4 0xa94242a1a241a921))).map Grid.toRows)
private def box17503_5_gram866_run24 : Option (Grid 11) := box17503_5_gram866_run24Rows.map Grid.ofRows
private theorem box17503_5_gram866_run24_eq : (box17503_5_gram866_run16.bind (run row17503Orientation.signs 4 0xa94242a1a241a921)) = box17503_5_gram866_run24 := by decide +kernel

private theorem box17503_5_gram866_run : box17503_5_gram865_left.bind (run row17503Orientation.signs 28 0xa94242a1a241a92121a0a92021a991a84298a985a28592859084a943954354a1a98193814381408182a053a851a8918484a1a381a0818031) = box17503_5_gram866_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa94242a1a241a92121a0a92021a991a84298a985a28592859084a943954354a1a98193814381408182a053a851a8918484a1a381a0818031 box17503_5_gram866_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa94242a1a241a92121a0a92021a991a84298a985a28592859084a943954354a1a981938143814081 box17503_5_gram866_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa94242a1a241a92121a0a92021a991a84298a985a2859285 box17503_5_gram866_run16_eq (box17503_5_gram866_run24_eq)))

def box17503_5_gram866 : Tree 11 := .close 28 0xa94242a1a241a92121a0a92021a991a84298a985a28592859084a943954354a1a98193814381408182a053a851a8918484a1a381a0818031
private theorem box17503_5_gram866_checked : box17503_5_gram866.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram865_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram866_run (by decide +kernel)

private def box17503_5_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram865_right.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954354a1938143814081a94182a053a891a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram867_run0 : Option (Grid 11) := box17503_5_gram867_run0Rows.map Grid.ofRows
private theorem box17503_5_gram867_run0_eq : (box17503_5_gram865_right.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954354a1938143814081a94182a053a891a851a850a8918484a1a381a0818031)) = box17503_5_gram867_run0 := by decide +kernel

private def box17503_5_gram867_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram867_run0.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954354a1938143814081a94182a053a8))).map Grid.toRows)
private def box17503_5_gram867_run8 : Option (Grid 11) := box17503_5_gram867_run8Rows.map Grid.ofRows
private theorem box17503_5_gram867_run8_eq : (box17503_5_gram867_run0.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954354a1938143814081a94182a053a8)) = box17503_5_gram867_run8 := by decide +kernel

private def box17503_5_gram867_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram867_run8.bind (run row17503Orientation.signs 6 0x809490a29052a2859285a943))).map Grid.toRows)
private def box17503_5_gram867_run16 : Option (Grid 11) := box17503_5_gram867_run16Rows.map Grid.ofRows
private theorem box17503_5_gram867_run16_eq : (box17503_5_gram867_run8.bind (run row17503Orientation.signs 6 0x809490a29052a2859285a943)) = box17503_5_gram867_run16 := by decide +kernel

private theorem box17503_5_gram867_run : box17503_5_gram865_right.bind (run row17503Orientation.signs 22 0x809490a29052a2859285a943954354a1938143814081a94182a053a891a851a850a8918484a1a381a0818031) = box17503_5_gram867_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809490a29052a2859285a943954354a1938143814081a94182a053a891a851a850a8918484a1a381a0818031 box17503_5_gram867_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a29052a2859285a943954354a1938143814081a94182a053a8 box17503_5_gram867_run8_eq (box17503_5_gram867_run16_eq))

def box17503_5_gram867 : Tree 11 := .close 22 0x809490a29052a2859285a943954354a1938143814081a94182a053a891a851a850a8918484a1a381a0818031
private theorem box17503_5_gram867_checked : box17503_5_gram867.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram865_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram867_run (by decide +kernel)

def box17503_5_gram865 : Tree 11 := .split 13 0xa28582a0a28582a0a28582a0a28582a0a081a25151a8a083a381 1 8 (159705755286427) box17503_5_gram866 box17503_5_gram867
private theorem box17503_5_gram865_checked : box17503_5_gram865.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram861_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram865_run box17503_5_gram865_left_eq box17503_5_gram865_right_eq box17503_5_gram866_checked box17503_5_gram867_checked

def box17503_5_gram861 : Tree 11 := .split 0 0x0 8 10 (-81885787159369) box17503_5_gram862 box17503_5_gram865
private theorem box17503_5_gram861_checked : box17503_5_gram861.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram860_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram861_run box17503_5_gram861_left_eq box17503_5_gram861_right_eq box17503_5_gram862_checked box17503_5_gram865_checked

private def box17503_5_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram860_right.bind (run row17503Orientation.signs 3 0x91a451a4a371))).map Grid.toRows)
private def box17503_5_gram868_run0 : Option (Grid 11) := box17503_5_gram868_run0Rows.map Grid.ofRows
private theorem box17503_5_gram868_run0_eq : (box17503_5_gram860_right.bind (run row17503Orientation.signs 3 0x91a451a4a371)) = box17503_5_gram868_run0 := by decide +kernel

private theorem box17503_5_gram868_run : box17503_5_gram860_right.bind (run row17503Orientation.signs 3 0x91a451a4a371) = box17503_5_gram868_run0 :=
  box17503_5_gram868_run0_eq

private def box17503_5_gram868_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram868_run0 0 0 8 10 (-81885787159369) false).map Grid.toRows)
private def box17503_5_gram868_left : Option (Grid 11) := box17503_5_gram868_leftRows.map Grid.ofRows
private theorem box17503_5_gram868_left_eq : splitChild? row17503Orientation.signs box17503_5_gram868_run0 0 0 8 10 (-81885787159369) false = box17503_5_gram868_left := by decide +kernel

private def box17503_5_gram868_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram868_run0 0 0 8 10 (-81885787159369) true).map Grid.toRows)
private def box17503_5_gram868_right : Option (Grid 11) := box17503_5_gram868_rightRows.map Grid.ofRows
private theorem box17503_5_gram868_right_eq : splitChild? row17503Orientation.signs box17503_5_gram868_run0 0 0 8 10 (-81885787159369) true = box17503_5_gram868_right := by decide +kernel

private def box17503_5_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram868_left.bind (run row17503Orientation.signs 5 0x54a153a891a851a884a1))).map Grid.toRows)
private def box17503_5_gram869_run0 : Option (Grid 11) := box17503_5_gram869_run0Rows.map Grid.ofRows
private theorem box17503_5_gram869_run0_eq : (box17503_5_gram868_left.bind (run row17503Orientation.signs 5 0x54a153a891a851a884a1)) = box17503_5_gram869_run0 := by decide +kernel

private theorem box17503_5_gram869_run : box17503_5_gram868_left.bind (run row17503Orientation.signs 5 0x54a153a891a851a884a1) = box17503_5_gram869_run0 :=
  box17503_5_gram869_run0_eq

private def box17503_5_gram869_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram869_run0 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram869_left : Option (Grid 11) := box17503_5_gram869_leftRows.map Grid.ofRows
private theorem box17503_5_gram869_left_eq : splitChild? row17503Orientation.signs box17503_5_gram869_run0 0 0 1 8 (159705755286427) false = box17503_5_gram869_left := by decide +kernel

private def box17503_5_gram869_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram869_run0 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram869_right : Option (Grid 11) := box17503_5_gram869_rightRows.map Grid.ofRows
private theorem box17503_5_gram869_right_eq : splitChild? row17503Orientation.signs box17503_5_gram869_run0 0 0 1 8 (159705755286427) true = box17503_5_gram869_right := by decide +kernel

private def box17503_5_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram869_left.bind (run row17503Orientation.signs 8 0xa21021a9a28591a4a94382a093a8a985a943954393814381a251a941215051a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram870_run0 : Option (Grid 11) := box17503_5_gram870_run0Rows.map Grid.ofRows
private theorem box17503_5_gram870_run0_eq : (box17503_5_gram869_left.bind (run row17503Orientation.signs 8 0xa21021a9a28591a4a94382a093a8a985a943954393814381a251a941215051a850a884a1a381a0818031)) = box17503_5_gram870_run0 := by decide +kernel

private def box17503_5_gram870_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram870_run0.bind (run row17503Orientation.signs 8 0xa21021a9a28591a4a94382a093a8a985a943954393814381a251))).map Grid.toRows)
private def box17503_5_gram870_run8 : Option (Grid 11) := box17503_5_gram870_run8Rows.map Grid.ofRows
private theorem box17503_5_gram870_run8_eq : (box17503_5_gram870_run0.bind (run row17503Orientation.signs 8 0xa21021a9a28591a4a94382a093a8a985a943954393814381a251)) = box17503_5_gram870_run8 := by decide +kernel

private def box17503_5_gram870_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram870_run8.bind (run row17503Orientation.signs 5 0xa21021a9a28591a4a943))).map Grid.toRows)
private def box17503_5_gram870_run16 : Option (Grid 11) := box17503_5_gram870_run16Rows.map Grid.ofRows
private theorem box17503_5_gram870_run16_eq : (box17503_5_gram870_run8.bind (run row17503Orientation.signs 5 0xa21021a9a28591a4a943)) = box17503_5_gram870_run16 := by decide +kernel

private theorem box17503_5_gram870_run : box17503_5_gram869_left.bind (run row17503Orientation.signs 21 0xa21021a9a28591a4a94382a093a8a985a943954393814381a251a941215051a850a884a1a381a0818031) = box17503_5_gram870_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa21021a9a28591a4a94382a093a8a985a943954393814381a251a941215051a850a884a1a381a0818031 box17503_5_gram870_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa21021a9a28591a4a94382a093a8a985a943954393814381a251 box17503_5_gram870_run8_eq (box17503_5_gram870_run16_eq))

def box17503_5_gram870 : Tree 11 := .close 21 0xa21021a9a28591a4a94382a093a8a985a943954393814381a251a941215051a850a884a1a381a0818031
private theorem box17503_5_gram870_checked : box17503_5_gram870.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram869_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram870_run (by decide +kernel)

private def box17503_5_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram869_right.bind (run row17503Orientation.signs 8 0x905292a1a251a941903121305198329591a4504392a19381a25195a85198a98591a4a94393814381408195a853a891a8a985954384a1a981a381938143818431))).map Grid.toRows)
private def box17503_5_gram871_run0 : Option (Grid 11) := box17503_5_gram871_run0Rows.map Grid.ofRows
private theorem box17503_5_gram871_run0_eq : (box17503_5_gram869_right.bind (run row17503Orientation.signs 8 0x905292a1a251a941903121305198329591a4504392a19381a25195a85198a98591a4a94393814381408195a853a891a8a985954384a1a981a381938143818431)) = box17503_5_gram871_run0 := by decide +kernel

private def box17503_5_gram871_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram871_run0.bind (run row17503Orientation.signs 8 0x905292a1a251a941903121305198329591a4504392a19381a25195a85198a98591a4a94393814381408195a853a891a8))).map Grid.toRows)
private def box17503_5_gram871_run8 : Option (Grid 11) := box17503_5_gram871_run8Rows.map Grid.ofRows
private theorem box17503_5_gram871_run8_eq : (box17503_5_gram871_run0.bind (run row17503Orientation.signs 8 0x905292a1a251a941903121305198329591a4504392a19381a25195a85198a98591a4a94393814381408195a853a891a8)) = box17503_5_gram871_run8 := by decide +kernel

private def box17503_5_gram871_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram871_run8.bind (run row17503Orientation.signs 8 0x905292a1a251a941903121305198329591a4504392a19381a25195a85198a985))).map Grid.toRows)
private def box17503_5_gram871_run16 : Option (Grid 11) := box17503_5_gram871_run16Rows.map Grid.ofRows
private theorem box17503_5_gram871_run16_eq : (box17503_5_gram871_run8.bind (run row17503Orientation.signs 8 0x905292a1a251a941903121305198329591a4504392a19381a25195a85198a985)) = box17503_5_gram871_run16 := by decide +kernel

private def box17503_5_gram871_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram871_run16.bind (run row17503Orientation.signs 8 0x905292a1a251a9419031213051983295))).map Grid.toRows)
private def box17503_5_gram871_run24 : Option (Grid 11) := box17503_5_gram871_run24Rows.map Grid.ofRows
private theorem box17503_5_gram871_run24_eq : (box17503_5_gram871_run16.bind (run row17503Orientation.signs 8 0x905292a1a251a9419031213051983295)) = box17503_5_gram871_run24 := by decide +kernel

private theorem box17503_5_gram871_run : box17503_5_gram869_right.bind (run row17503Orientation.signs 32 0x905292a1a251a941903121305198329591a4504392a19381a25195a85198a98591a4a94393814381408195a853a891a8a985954384a1a981a381938143818431) = box17503_5_gram871_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x905292a1a251a941903121305198329591a4504392a19381a25195a85198a98591a4a94393814381408195a853a891a8a985954384a1a981a381938143818431 box17503_5_gram871_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x905292a1a251a941903121305198329591a4504392a19381a25195a85198a98591a4a94393814381408195a853a891a8 box17503_5_gram871_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x905292a1a251a941903121305198329591a4504392a19381a25195a85198a985 box17503_5_gram871_run16_eq (box17503_5_gram871_run24_eq)))

def box17503_5_gram871 : Tree 11 := .close 32 0x905292a1a251a941903121305198329591a4504392a19381a25195a85198a98591a4a94393814381408195a853a891a8a985954384a1a981a381938143818431
private theorem box17503_5_gram871_checked : box17503_5_gram871.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram869_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram871_run (by decide +kernel)

def box17503_5_gram869 : Tree 11 := .split 5 0x54a153a891a851a884a1 1 8 (159705755286427) box17503_5_gram870 box17503_5_gram871
private theorem box17503_5_gram869_checked : box17503_5_gram869.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram868_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram869_run box17503_5_gram869_left_eq box17503_5_gram869_right_eq box17503_5_gram870_checked box17503_5_gram871_checked

private def box17503_5_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram868_right.bind (run row17503Orientation.signs 6 0x54a1a25153a891a851a884a1))).map Grid.toRows)
private def box17503_5_gram872_run0 : Option (Grid 11) := box17503_5_gram872_run0Rows.map Grid.ofRows
private theorem box17503_5_gram872_run0_eq : (box17503_5_gram868_right.bind (run row17503Orientation.signs 6 0x54a1a25153a891a851a884a1)) = box17503_5_gram872_run0 := by decide +kernel

private theorem box17503_5_gram872_run : box17503_5_gram868_right.bind (run row17503Orientation.signs 6 0x54a1a25153a891a851a884a1) = box17503_5_gram872_run0 :=
  box17503_5_gram872_run0_eq

private def box17503_5_gram872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram872_run0 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram872_left : Option (Grid 11) := box17503_5_gram872_leftRows.map Grid.ofRows
private theorem box17503_5_gram872_left_eq : splitChild? row17503Orientation.signs box17503_5_gram872_run0 0 0 1 8 (159705755286427) false = box17503_5_gram872_left := by decide +kernel

private def box17503_5_gram872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram872_run0 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram872_right : Option (Grid 11) := box17503_5_gram872_rightRows.map Grid.ofRows
private theorem box17503_5_gram872_right_eq : splitChild? row17503Orientation.signs box17503_5_gram872_run0 0 0 1 8 (159705755286427) true = box17503_5_gram872_right := by decide +kernel

private def box17503_5_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram872_left.bind (run row17503Orientation.signs 8 0x4098905292a121a021a9a28591a4a943438182a093a850a8a985a943954384a140a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_5_gram873_run0 : Option (Grid 11) := box17503_5_gram873_run0Rows.map Grid.ofRows
private theorem box17503_5_gram873_run0_eq : (box17503_5_gram872_left.bind (run row17503Orientation.signs 8 0x4098905292a121a021a9a28591a4a943438182a093a850a8a985a943954384a140a1a981a38193814381a0818031)) = box17503_5_gram873_run0 := by decide +kernel

private def box17503_5_gram873_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram873_run0.bind (run row17503Orientation.signs 8 0x4098905292a121a021a9a28591a4a943438182a093a850a8a985a9439543))).map Grid.toRows)
private def box17503_5_gram873_run8 : Option (Grid 11) := box17503_5_gram873_run8Rows.map Grid.ofRows
private theorem box17503_5_gram873_run8_eq : (box17503_5_gram873_run0.bind (run row17503Orientation.signs 8 0x4098905292a121a021a9a28591a4a943438182a093a850a8a985a9439543)) = box17503_5_gram873_run8 := by decide +kernel

private def box17503_5_gram873_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram873_run8.bind (run row17503Orientation.signs 7 0x4098905292a121a021a9a28591a4))).map Grid.toRows)
private def box17503_5_gram873_run16 : Option (Grid 11) := box17503_5_gram873_run16Rows.map Grid.ofRows
private theorem box17503_5_gram873_run16_eq : (box17503_5_gram873_run8.bind (run row17503Orientation.signs 7 0x4098905292a121a021a9a28591a4)) = box17503_5_gram873_run16 := by decide +kernel

private theorem box17503_5_gram873_run : box17503_5_gram872_left.bind (run row17503Orientation.signs 23 0x4098905292a121a021a9a28591a4a943438182a093a850a8a985a943954384a140a1a981a38193814381a0818031) = box17503_5_gram873_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x4098905292a121a021a9a28591a4a943438182a093a850a8a985a943954384a140a1a981a38193814381a0818031 box17503_5_gram873_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x4098905292a121a021a9a28591a4a943438182a093a850a8a985a9439543 box17503_5_gram873_run8_eq (box17503_5_gram873_run16_eq))

def box17503_5_gram873 : Tree 11 := .close 23 0x4098905292a121a021a9a28591a4a943438182a093a850a8a985a943954384a140a1a981a38193814381a0818031
private theorem box17503_5_gram873_checked : box17503_5_gram873.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram872_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram873_run (by decide +kernel)

private def box17503_5_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram872_right.bind (run row17503Orientation.signs 8 0x5420421021a950984098a28591a4a943905292a1903182a021a095a893a891a8a985a28591a4a943954354a14381425182a093a851a850a8a985a943954384a140a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_5_gram874_run0 : Option (Grid 11) := box17503_5_gram874_run0Rows.map Grid.ofRows
private theorem box17503_5_gram874_run0_eq : (box17503_5_gram872_right.bind (run row17503Orientation.signs 8 0x5420421021a950984098a28591a4a943905292a1903182a021a095a893a891a8a985a28591a4a943954354a14381425182a093a851a850a8a985a943954384a140a1a981a38193814381a0818031)) = box17503_5_gram874_run0 := by decide +kernel

private def box17503_5_gram874_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram874_run0.bind (run row17503Orientation.signs 8 0x5420421021a950984098a28591a4a943905292a1903182a021a095a893a891a8a985a28591a4a943954354a14381425182a093a851a850a8a985a9439543))).map Grid.toRows)
private def box17503_5_gram874_run8 : Option (Grid 11) := box17503_5_gram874_run8Rows.map Grid.ofRows
private theorem box17503_5_gram874_run8_eq : (box17503_5_gram874_run0.bind (run row17503Orientation.signs 8 0x5420421021a950984098a28591a4a943905292a1903182a021a095a893a891a8a985a28591a4a943954354a14381425182a093a851a850a8a985a9439543)) = box17503_5_gram874_run8 := by decide +kernel

private def box17503_5_gram874_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram874_run8.bind (run row17503Orientation.signs 8 0x5420421021a950984098a28591a4a943905292a1903182a021a095a893a891a8a985a28591a4a943954354a14381))).map Grid.toRows)
private def box17503_5_gram874_run16 : Option (Grid 11) := box17503_5_gram874_run16Rows.map Grid.ofRows
private theorem box17503_5_gram874_run16_eq : (box17503_5_gram874_run8.bind (run row17503Orientation.signs 8 0x5420421021a950984098a28591a4a943905292a1903182a021a095a893a891a8a985a28591a4a943954354a14381)) = box17503_5_gram874_run16 := by decide +kernel

private def box17503_5_gram874_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram874_run16.bind (run row17503Orientation.signs 8 0x5420421021a950984098a28591a4a943905292a1903182a021a095a893a8))).map Grid.toRows)
private def box17503_5_gram874_run24 : Option (Grid 11) := box17503_5_gram874_run24Rows.map Grid.ofRows
private theorem box17503_5_gram874_run24_eq : (box17503_5_gram874_run16.bind (run row17503Orientation.signs 8 0x5420421021a950984098a28591a4a943905292a1903182a021a095a893a8)) = box17503_5_gram874_run24 := by decide +kernel

private def box17503_5_gram874_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram874_run24.bind (run row17503Orientation.signs 7 0x5420421021a950984098a28591a4))).map Grid.toRows)
private def box17503_5_gram874_run32 : Option (Grid 11) := box17503_5_gram874_run32Rows.map Grid.ofRows
private theorem box17503_5_gram874_run32_eq : (box17503_5_gram874_run24.bind (run row17503Orientation.signs 7 0x5420421021a950984098a28591a4)) = box17503_5_gram874_run32 := by decide +kernel

private theorem box17503_5_gram874_run : box17503_5_gram872_right.bind (run row17503Orientation.signs 39 0x5420421021a950984098a28591a4a943905292a1903182a021a095a893a891a8a985a28591a4a943954354a14381425182a093a851a850a8a985a943954384a140a1a981a38193814381a0818031) = box17503_5_gram874_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x5420421021a950984098a28591a4a943905292a1903182a021a095a893a891a8a985a28591a4a943954354a14381425182a093a851a850a8a985a943954384a140a1a981a38193814381a0818031 box17503_5_gram874_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x5420421021a950984098a28591a4a943905292a1903182a021a095a893a891a8a985a28591a4a943954354a14381425182a093a851a850a8a985a9439543 box17503_5_gram874_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x5420421021a950984098a28591a4a943905292a1903182a021a095a893a891a8a985a28591a4a943954354a14381 box17503_5_gram874_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x5420421021a950984098a28591a4a943905292a1903182a021a095a893a8 box17503_5_gram874_run24_eq (box17503_5_gram874_run32_eq))))

def box17503_5_gram874 : Tree 11 := .close 39 0x5420421021a950984098a28591a4a943905292a1903182a021a095a893a891a8a985a28591a4a943954354a14381425182a093a851a850a8a985a943954384a140a1a981a38193814381a0818031
private theorem box17503_5_gram874_checked : box17503_5_gram874.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram872_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram874_run (by decide +kernel)

def box17503_5_gram872 : Tree 11 := .split 6 0x54a1a25153a891a851a884a1 1 8 (159705755286427) box17503_5_gram873 box17503_5_gram874
private theorem box17503_5_gram872_checked : box17503_5_gram872.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram868_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram872_run box17503_5_gram872_left_eq box17503_5_gram872_right_eq box17503_5_gram873_checked box17503_5_gram874_checked

def box17503_5_gram868 : Tree 11 := .split 3 0x91a451a4a371 8 10 (-81885787159369) box17503_5_gram869 box17503_5_gram872
private theorem box17503_5_gram868_checked : box17503_5_gram868.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram860_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram868_run box17503_5_gram868_left_eq box17503_5_gram868_right_eq box17503_5_gram869_checked box17503_5_gram872_checked

def box17503_5_gram860 : Tree 11 := .split 5 0x90319381918393818031 1 10 (132957403678015) box17503_5_gram861 box17503_5_gram868
private theorem box17503_5_gram860_checked : box17503_5_gram860.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram859_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram860_run box17503_5_gram860_left_eq box17503_5_gram860_right_eq box17503_5_gram861_checked box17503_5_gram868_checked

private def box17503_5_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram859_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box17503_5_gram875_run0 : Option (Grid 11) := box17503_5_gram875_run0Rows.map Grid.ofRows
private theorem box17503_5_gram875_run0_eq : (box17503_5_gram859_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_5_gram875_run0 := by decide +kernel

private theorem box17503_5_gram875_run : box17503_5_gram859_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_5_gram875_run0 :=
  box17503_5_gram875_run0_eq

private def box17503_5_gram875_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram875_run0 0 0 1 10 (132957403678015) false).map Grid.toRows)
private def box17503_5_gram875_left : Option (Grid 11) := box17503_5_gram875_leftRows.map Grid.ofRows
private theorem box17503_5_gram875_left_eq : splitChild? row17503Orientation.signs box17503_5_gram875_run0 0 0 1 10 (132957403678015) false = box17503_5_gram875_left := by decide +kernel

private def box17503_5_gram875_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram875_run0 0 0 1 10 (132957403678015) true).map Grid.toRows)
private def box17503_5_gram875_right : Option (Grid 11) := box17503_5_gram875_rightRows.map Grid.ofRows
private theorem box17503_5_gram875_right_eq : splitChild? row17503Orientation.signs box17503_5_gram875_run0 0 0 1 10 (132957403678015) true = box17503_5_gram875_right := by decide +kernel

private def box17503_5_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram875_left.bind (run row17503Orientation.signs 3 0x87a184a1a371))).map Grid.toRows)
private def box17503_5_gram876_run0 : Option (Grid 11) := box17503_5_gram876_run0Rows.map Grid.ofRows
private theorem box17503_5_gram876_run0_eq : (box17503_5_gram875_left.bind (run row17503Orientation.signs 3 0x87a184a1a371)) = box17503_5_gram876_run0 := by decide +kernel

private theorem box17503_5_gram876_run : box17503_5_gram875_left.bind (run row17503Orientation.signs 3 0x87a184a1a371) = box17503_5_gram876_run0 :=
  box17503_5_gram876_run0_eq

private def box17503_5_gram876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram876_run0 0 0 8 10 (-81885787159369) false).map Grid.toRows)
private def box17503_5_gram876_left : Option (Grid 11) := box17503_5_gram876_leftRows.map Grid.ofRows
private theorem box17503_5_gram876_left_eq : splitChild? row17503Orientation.signs box17503_5_gram876_run0 0 0 8 10 (-81885787159369) false = box17503_5_gram876_left := by decide +kernel

private def box17503_5_gram876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram876_run0 0 0 8 10 (-81885787159369) true).map Grid.toRows)
private def box17503_5_gram876_right : Option (Grid 11) := box17503_5_gram876_rightRows.map Grid.ofRows
private theorem box17503_5_gram876_right_eq : splitChild? row17503Orientation.signs box17503_5_gram876_run0 0 0 8 10 (-81885787159369) true = box17503_5_gram876_right := by decide +kernel

private def box17503_5_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram876_left.bind (run row17503Orientation.signs 8 0x321021a932a882a7a29772969276976292a1a2517251213051988295329595a853a8729697a192a1a3919381a94191a491a8a98575a195a8954354a193814381a251a94175a853a891a851a8))).map Grid.toRows)
private def box17503_5_gram877_run0 : Option (Grid 11) := box17503_5_gram877_run0Rows.map Grid.ofRows
private theorem box17503_5_gram877_run0_eq : (box17503_5_gram876_left.bind (run row17503Orientation.signs 8 0x321021a932a882a7a29772969276976292a1a2517251213051988295329595a853a8729697a192a1a3919381a94191a491a8a98575a195a8954354a193814381a251a94175a853a891a851a8)) = box17503_5_gram877_run0 := by decide +kernel

private def box17503_5_gram877_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram877_run0.bind (run row17503Orientation.signs 8 0x321021a932a882a7a29772969276976292a1a2517251213051988295329595a853a8729697a192a1a3919381a94191a491a8a98575a195a8954354a1))).map Grid.toRows)
private def box17503_5_gram877_run8 : Option (Grid 11) := box17503_5_gram877_run8Rows.map Grid.ofRows
private theorem box17503_5_gram877_run8_eq : (box17503_5_gram877_run0.bind (run row17503Orientation.signs 8 0x321021a932a882a7a29772969276976292a1a2517251213051988295329595a853a8729697a192a1a3919381a94191a491a8a98575a195a8954354a1)) = box17503_5_gram877_run8 := by decide +kernel

private def box17503_5_gram877_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram877_run8.bind (run row17503Orientation.signs 8 0x321021a932a882a7a29772969276976292a1a2517251213051988295329595a853a8729697a192a1a3919381))).map Grid.toRows)
private def box17503_5_gram877_run16 : Option (Grid 11) := box17503_5_gram877_run16Rows.map Grid.ofRows
private theorem box17503_5_gram877_run16_eq : (box17503_5_gram877_run8.bind (run row17503Orientation.signs 8 0x321021a932a882a7a29772969276976292a1a2517251213051988295329595a853a8729697a192a1a3919381)) = box17503_5_gram877_run16 := by decide +kernel

private def box17503_5_gram877_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram877_run16.bind (run row17503Orientation.signs 8 0x321021a932a882a7a29772969276976292a1a2517251213051988295))).map Grid.toRows)
private def box17503_5_gram877_run24 : Option (Grid 11) := box17503_5_gram877_run24Rows.map Grid.ofRows
private theorem box17503_5_gram877_run24_eq : (box17503_5_gram877_run16.bind (run row17503Orientation.signs 8 0x321021a932a882a7a29772969276976292a1a2517251213051988295)) = box17503_5_gram877_run24 := by decide +kernel

private def box17503_5_gram877_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram877_run24.bind (run row17503Orientation.signs 6 0x321021a932a882a7a2977296))).map Grid.toRows)
private def box17503_5_gram877_run32 : Option (Grid 11) := box17503_5_gram877_run32Rows.map Grid.ofRows
private theorem box17503_5_gram877_run32_eq : (box17503_5_gram877_run24.bind (run row17503Orientation.signs 6 0x321021a932a882a7a2977296)) = box17503_5_gram877_run32 := by decide +kernel

private theorem box17503_5_gram877_run : box17503_5_gram876_left.bind (run row17503Orientation.signs 38 0x321021a932a882a7a29772969276976292a1a2517251213051988295329595a853a8729697a192a1a3919381a94191a491a8a98575a195a8954354a193814381a251a94175a853a891a851a8) = box17503_5_gram877_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x321021a932a882a7a29772969276976292a1a2517251213051988295329595a853a8729697a192a1a3919381a94191a491a8a98575a195a8954354a193814381a251a94175a853a891a851a8 box17503_5_gram877_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x321021a932a882a7a29772969276976292a1a2517251213051988295329595a853a8729697a192a1a3919381a94191a491a8a98575a195a8954354a1 box17503_5_gram877_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x321021a932a882a7a29772969276976292a1a2517251213051988295329595a853a8729697a192a1a3919381 box17503_5_gram877_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x321021a932a882a7a29772969276976292a1a2517251213051988295 box17503_5_gram877_run24_eq (box17503_5_gram877_run32_eq))))

def box17503_5_gram877 : Tree 11 := .close 38 0x321021a932a882a7a29772969276976292a1a2517251213051988295329595a853a8729697a192a1a3919381a94191a491a8a98575a195a8954354a193814381a251a94175a853a891a851a8
private theorem box17503_5_gram877_checked : box17503_5_gram877.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram876_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram877_run (by decide +kernel)

private def box17503_5_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram876_right.bind (run row17503Orientation.signs 8 0x74a1745175a154a1a94175a853a891a851a8))).map Grid.toRows)
private def box17503_5_gram878_run0 : Option (Grid 11) := box17503_5_gram878_run0Rows.map Grid.ofRows
private theorem box17503_5_gram878_run0_eq : (box17503_5_gram876_right.bind (run row17503Orientation.signs 8 0x74a1745175a154a1a94175a853a891a851a8)) = box17503_5_gram878_run0 := by decide +kernel

private def box17503_5_gram878_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram878_run0.bind (run row17503Orientation.signs 1 0x74a1))).map Grid.toRows)
private def box17503_5_gram878_run8 : Option (Grid 11) := box17503_5_gram878_run8Rows.map Grid.ofRows
private theorem box17503_5_gram878_run8_eq : (box17503_5_gram878_run0.bind (run row17503Orientation.signs 1 0x74a1)) = box17503_5_gram878_run8 := by decide +kernel

private theorem box17503_5_gram878_run : box17503_5_gram876_right.bind (run row17503Orientation.signs 9 0x74a1745175a154a1a94175a853a891a851a8) = box17503_5_gram878_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x74a1745175a154a1a94175a853a891a851a8 box17503_5_gram878_run0_eq (box17503_5_gram878_run8_eq)

private def box17503_5_gram878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram878_run8 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram878_left : Option (Grid 11) := box17503_5_gram878_leftRows.map Grid.ofRows
private theorem box17503_5_gram878_left_eq : splitChild? row17503Orientation.signs box17503_5_gram878_run8 0 0 1 8 (184433201313025) false = box17503_5_gram878_left := by decide +kernel

private def box17503_5_gram878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram878_run8 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram878_right : Option (Grid 11) := box17503_5_gram878_rightRows.map Grid.ofRows
private theorem box17503_5_gram878_right_eq : splitChild? row17503Orientation.signs box17503_5_gram878_run8 0 0 1 8 (184433201313025) true = box17503_5_gram878_right := by decide +kernel

private def box17503_5_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram878_left.bind (run row17503Orientation.signs 8 0x9052953292a190a19381a251a941903121305120321021a995a89276a285928597a491a4a943725182a021a093a891a8a985a943954375a14381a251215093a851a850a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_5_gram879_run0 : Option (Grid 11) := box17503_5_gram879_run0Rows.map Grid.ofRows
private theorem box17503_5_gram879_run0_eq : (box17503_5_gram878_left.bind (run row17503Orientation.signs 8 0x9052953292a190a19381a251a941903121305120321021a995a89276a285928597a491a4a943725182a021a093a891a8a985a943954375a14381a251215093a851a850a884a1a3819381a0818031)) = box17503_5_gram879_run0 := by decide +kernel

private def box17503_5_gram879_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram879_run0.bind (run row17503Orientation.signs 8 0x9052953292a190a19381a251a941903121305120321021a995a89276a285928597a491a4a943725182a021a093a891a8a985a943954375a14381a2512150))).map Grid.toRows)
private def box17503_5_gram879_run8 : Option (Grid 11) := box17503_5_gram879_run8Rows.map Grid.ofRows
private theorem box17503_5_gram879_run8_eq : (box17503_5_gram879_run0.bind (run row17503Orientation.signs 8 0x9052953292a190a19381a251a941903121305120321021a995a89276a285928597a491a4a943725182a021a093a891a8a985a943954375a14381a2512150)) = box17503_5_gram879_run8 := by decide +kernel

private def box17503_5_gram879_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram879_run8.bind (run row17503Orientation.signs 8 0x9052953292a190a19381a251a941903121305120321021a995a89276a285928597a491a4a943725182a021a093a8))).map Grid.toRows)
private def box17503_5_gram879_run16 : Option (Grid 11) := box17503_5_gram879_run16Rows.map Grid.ofRows
private theorem box17503_5_gram879_run16_eq : (box17503_5_gram879_run8.bind (run row17503Orientation.signs 8 0x9052953292a190a19381a251a941903121305120321021a995a89276a285928597a491a4a943725182a021a093a8)) = box17503_5_gram879_run16 := by decide +kernel

private def box17503_5_gram879_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram879_run16.bind (run row17503Orientation.signs 8 0x9052953292a190a19381a251a941903121305120321021a995a89276a285))).map Grid.toRows)
private def box17503_5_gram879_run24 : Option (Grid 11) := box17503_5_gram879_run24Rows.map Grid.ofRows
private theorem box17503_5_gram879_run24_eq : (box17503_5_gram879_run16.bind (run row17503Orientation.signs 8 0x9052953292a190a19381a251a941903121305120321021a995a89276a285)) = box17503_5_gram879_run24 := by decide +kernel

private def box17503_5_gram879_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram879_run24.bind (run row17503Orientation.signs 7 0x9052953292a190a19381a251a941))).map Grid.toRows)
private def box17503_5_gram879_run32 : Option (Grid 11) := box17503_5_gram879_run32Rows.map Grid.ofRows
private theorem box17503_5_gram879_run32_eq : (box17503_5_gram879_run24.bind (run row17503Orientation.signs 7 0x9052953292a190a19381a251a941)) = box17503_5_gram879_run32 := by decide +kernel

private theorem box17503_5_gram879_run : box17503_5_gram878_left.bind (run row17503Orientation.signs 39 0x9052953292a190a19381a251a941903121305120321021a995a89276a285928597a491a4a943725182a021a093a891a8a985a943954375a14381a251215093a851a850a884a1a3819381a0818031) = box17503_5_gram879_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x9052953292a190a19381a251a941903121305120321021a995a89276a285928597a491a4a943725182a021a093a891a8a985a943954375a14381a251215093a851a850a884a1a3819381a0818031 box17503_5_gram879_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x9052953292a190a19381a251a941903121305120321021a995a89276a285928597a491a4a943725182a021a093a891a8a985a943954375a14381a2512150 box17503_5_gram879_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x9052953292a190a19381a251a941903121305120321021a995a89276a285928597a491a4a943725182a021a093a8 box17503_5_gram879_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x9052953292a190a19381a251a941903121305120321021a995a89276a285 box17503_5_gram879_run24_eq (box17503_5_gram879_run32_eq))))

def box17503_5_gram879 : Tree 11 := .close 39 0x9052953292a190a19381a251a941903121305120321021a995a89276a285928597a491a4a943725182a021a093a891a8a985a943954375a14381a251215093a851a850a884a1a3819381a0818031
private theorem box17503_5_gram879_checked : box17503_5_gram879.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram878_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram879_run (by decide +kernel)

private def box17503_5_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram878_right.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a1a271a251725190312130321063a993a8659851985098a69772963295905297a175a192a1a3919381a251a9419031215095a8519891a4a94195a891a8a98591a4a94195a853a891a851a850a8a985954350a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_5_gram880_run0 : Option (Grid 11) := box17503_5_gram880_run0Rows.map Grid.ofRows
private theorem box17503_5_gram880_run0_eq : (box17503_5_gram878_right.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a1a271a251725190312130321063a993a8659851985098a69772963295905297a175a192a1a3919381a251a9419031215095a8519891a4a94195a891a8a98591a4a94195a853a891a851a850a8a985954350a1a38193814381a08184318031)) = box17503_5_gram880_run0 := by decide +kernel

private def box17503_5_gram880_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram880_run0.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a1a271a251725190312130321063a993a8659851985098a69772963295905297a175a192a1a3919381a251a9419031215095a8519891a4a94195a891a8a98591a4a94195a853a891a851a850a8a985))).map Grid.toRows)
private def box17503_5_gram880_run8 : Option (Grid 11) := box17503_5_gram880_run8Rows.map Grid.ofRows
private theorem box17503_5_gram880_run8_eq : (box17503_5_gram880_run0.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a1a271a251725190312130321063a993a8659851985098a69772963295905297a175a192a1a3919381a251a9419031215095a8519891a4a94195a891a8a98591a4a94195a853a891a851a850a8a985)) = box17503_5_gram880_run8 := by decide +kernel

private def box17503_5_gram880_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram880_run8.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a1a271a251725190312130321063a993a8659851985098a69772963295905297a175a192a1a3919381a251a9419031215095a8519891a4a94195a891a8a985))).map Grid.toRows)
private def box17503_5_gram880_run16 : Option (Grid 11) := box17503_5_gram880_run16Rows.map Grid.ofRows
private theorem box17503_5_gram880_run16_eq : (box17503_5_gram880_run8.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a1a271a251725190312130321063a993a8659851985098a69772963295905297a175a192a1a3919381a251a9419031215095a8519891a4a94195a891a8a985)) = box17503_5_gram880_run16 := by decide +kernel

private def box17503_5_gram880_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram880_run16.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a1a271a251725190312130321063a993a8659851985098a69772963295905297a175a192a1a3919381a251a9419031))).map Grid.toRows)
private def box17503_5_gram880_run24 : Option (Grid 11) := box17503_5_gram880_run24Rows.map Grid.ofRows
private theorem box17503_5_gram880_run24_eq : (box17503_5_gram880_run16.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a1a271a251725190312130321063a993a8659851985098a69772963295905297a175a192a1a3919381a251a9419031)) = box17503_5_gram880_run24 := by decide +kernel

private def box17503_5_gram880_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram880_run24.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a1a271a251725190312130321063a993a8659851985098a697729632959052))).map Grid.toRows)
private def box17503_5_gram880_run32 : Option (Grid 11) := box17503_5_gram880_run32Rows.map Grid.ofRows
private theorem box17503_5_gram880_run32_eq : (box17503_5_gram880_run24.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a1a271a251725190312130321063a993a8659851985098a697729632959052)) = box17503_5_gram880_run32 := by decide +kernel

private def box17503_5_gram880_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram880_run32.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a1a271a251725190312130321063a9))).map Grid.toRows)
private def box17503_5_gram880_run40 : Option (Grid 11) := box17503_5_gram880_run40Rows.map Grid.ofRows
private theorem box17503_5_gram880_run40_eq : (box17503_5_gram880_run32.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a1a271a251725190312130321063a9)) = box17503_5_gram880_run40 := by decide +kernel

private def box17503_5_gram880_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram880_run40.bind (run row17503Orientation.signs 6 0x607370926092976290526052))).map Grid.toRows)
private def box17503_5_gram880_run48 : Option (Grid 11) := box17503_5_gram880_run48Rows.map Grid.ofRows
private theorem box17503_5_gram880_run48_eq : (box17503_5_gram880_run40.bind (run row17503Orientation.signs 6 0x607370926092976290526052)) = box17503_5_gram880_run48 := by decide +kernel

private theorem box17503_5_gram880_run : box17503_5_gram878_right.bind (run row17503Orientation.signs 54 0x60737092609297629052605292a1a271a251725190312130321063a993a8659851985098a69772963295905297a175a192a1a3919381a251a9419031215095a8519891a4a94195a891a8a98591a4a94195a853a891a851a850a8a985954350a1a38193814381a08184318031) = box17503_5_gram880_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x60737092609297629052605292a1a271a251725190312130321063a993a8659851985098a69772963295905297a175a192a1a3919381a251a9419031215095a8519891a4a94195a891a8a98591a4a94195a853a891a851a850a8a985954350a1a38193814381a08184318031 box17503_5_gram880_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x60737092609297629052605292a1a271a251725190312130321063a993a8659851985098a69772963295905297a175a192a1a3919381a251a9419031215095a8519891a4a94195a891a8a98591a4a94195a853a891a851a850a8a985 box17503_5_gram880_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x60737092609297629052605292a1a271a251725190312130321063a993a8659851985098a69772963295905297a175a192a1a3919381a251a9419031215095a8519891a4a94195a891a8a985 box17503_5_gram880_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x60737092609297629052605292a1a271a251725190312130321063a993a8659851985098a69772963295905297a175a192a1a3919381a251a9419031 box17503_5_gram880_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x60737092609297629052605292a1a271a251725190312130321063a993a8659851985098a697729632959052 box17503_5_gram880_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x60737092609297629052605292a1a271a251725190312130321063a9 box17503_5_gram880_run40_eq (box17503_5_gram880_run48_eq))))))

def box17503_5_gram880 : Tree 11 := .close 54 0x60737092609297629052605292a1a271a251725190312130321063a993a8659851985098a69772963295905297a175a192a1a3919381a251a9419031215095a8519891a4a94195a891a8a98591a4a94195a853a891a851a850a8a985954350a1a38193814381a08184318031
private theorem box17503_5_gram880_checked : box17503_5_gram880.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram878_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram880_run (by decide +kernel)

def box17503_5_gram878 : Tree 11 := .split 9 0x74a1745175a154a1a94175a853a891a851a8 1 8 (184433201313025) box17503_5_gram879 box17503_5_gram880
private theorem box17503_5_gram878_checked : box17503_5_gram878.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram876_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram878_run box17503_5_gram878_left_eq box17503_5_gram878_right_eq box17503_5_gram879_checked box17503_5_gram880_checked

def box17503_5_gram876 : Tree 11 := .split 3 0x87a184a1a371 8 10 (-81885787159369) box17503_5_gram877 box17503_5_gram878
private theorem box17503_5_gram876_checked : box17503_5_gram876.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram875_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram876_run box17503_5_gram876_left_eq box17503_5_gram876_right_eq box17503_5_gram877_checked box17503_5_gram878_checked

private def box17503_5_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram875_right.bind (run row17503Orientation.signs 8 0x95a89543504354a153a8519893814381a941a31091a891a451a484a140a1a081))).map Grid.toRows)
private def box17503_5_gram881_run0 : Option (Grid 11) := box17503_5_gram881_run0Rows.map Grid.ofRows
private theorem box17503_5_gram881_run0_eq : (box17503_5_gram875_right.bind (run row17503Orientation.signs 8 0x95a89543504354a153a8519893814381a941a31091a891a451a484a140a1a081)) = box17503_5_gram881_run0 := by decide +kernel

private def box17503_5_gram881_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram881_run0.bind (run row17503Orientation.signs 8 0x95a89543504354a153a8519893814381))).map Grid.toRows)
private def box17503_5_gram881_run8 : Option (Grid 11) := box17503_5_gram881_run8Rows.map Grid.ofRows
private theorem box17503_5_gram881_run8_eq : (box17503_5_gram881_run0.bind (run row17503Orientation.signs 8 0x95a89543504354a153a8519893814381)) = box17503_5_gram881_run8 := by decide +kernel

private theorem box17503_5_gram881_run : box17503_5_gram875_right.bind (run row17503Orientation.signs 16 0x95a89543504354a153a8519893814381a941a31091a891a451a484a140a1a081) = box17503_5_gram881_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x95a89543504354a153a8519893814381a941a31091a891a451a484a140a1a081 box17503_5_gram881_run0_eq (box17503_5_gram881_run8_eq)

private def box17503_5_gram881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram881_run8 0 0 8 10 (-81885787159369) false).map Grid.toRows)
private def box17503_5_gram881_left : Option (Grid 11) := box17503_5_gram881_leftRows.map Grid.ofRows
private theorem box17503_5_gram881_left_eq : splitChild? row17503Orientation.signs box17503_5_gram881_run8 0 0 8 10 (-81885787159369) false = box17503_5_gram881_left := by decide +kernel

private def box17503_5_gram881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram881_run8 0 0 8 10 (-81885787159369) true).map Grid.toRows)
private def box17503_5_gram881_right : Option (Grid 11) := box17503_5_gram881_rightRows.map Grid.ofRows
private theorem box17503_5_gram881_right_eq : splitChild? row17503Orientation.signs box17503_5_gram881_run8 0 0 8 10 (-81885787159369) true = box17503_5_gram881_right := by decide +kernel

private def box17503_5_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram881_left.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391903195a891a4a251a94191a850a8a985))).map Grid.toRows)
private def box17503_5_gram882_run0 : Option (Grid 11) := box17503_5_gram882_run0Rows.map Grid.ofRows
private theorem box17503_5_gram882_run0_eq : (box17503_5_gram881_left.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391903195a891a4a251a94191a850a8a985)) = box17503_5_gram882_run0 := by decide +kernel

private def box17503_5_gram882_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram882_run0.bind (run row17503Orientation.signs 5 0x931093a8905292a1a391))).map Grid.toRows)
private def box17503_5_gram882_run8 : Option (Grid 11) := box17503_5_gram882_run8Rows.map Grid.ofRows
private theorem box17503_5_gram882_run8_eq : (box17503_5_gram882_run0.bind (run row17503Orientation.signs 5 0x931093a8905292a1a391)) = box17503_5_gram882_run8 := by decide +kernel

private theorem box17503_5_gram882_run : box17503_5_gram881_left.bind (run row17503Orientation.signs 13 0x931093a8905292a1a391903195a891a4a251a94191a850a8a985) = box17503_5_gram882_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x931093a8905292a1a391903195a891a4a251a94191a850a8a985 box17503_5_gram882_run0_eq (box17503_5_gram882_run8_eq)

def box17503_5_gram882 : Tree 11 := .close 13 0x931093a8905292a1a391903195a891a4a251a94191a850a8a985
private theorem box17503_5_gram882_checked : box17503_5_gram882.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram881_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram882_run (by decide +kernel)

private def box17503_5_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram881_right.bind (run row17503Orientation.signs 8 0x31909130931093a8905292a1a391a941903195a893a891a4a251a94191a851a850a8a985))).map Grid.toRows)
private def box17503_5_gram883_run0 : Option (Grid 11) := box17503_5_gram883_run0Rows.map Grid.ofRows
private theorem box17503_5_gram883_run0_eq : (box17503_5_gram881_right.bind (run row17503Orientation.signs 8 0x31909130931093a8905292a1a391a941903195a893a891a4a251a94191a851a850a8a985)) = box17503_5_gram883_run0 := by decide +kernel

private def box17503_5_gram883_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram883_run0.bind (run row17503Orientation.signs 8 0x31909130931093a8905292a1a391a941903195a8))).map Grid.toRows)
private def box17503_5_gram883_run8 : Option (Grid 11) := box17503_5_gram883_run8Rows.map Grid.ofRows
private theorem box17503_5_gram883_run8_eq : (box17503_5_gram883_run0.bind (run row17503Orientation.signs 8 0x31909130931093a8905292a1a391a941903195a8)) = box17503_5_gram883_run8 := by decide +kernel

private def box17503_5_gram883_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram883_run8.bind (run row17503Orientation.signs 2 0x31909130))).map Grid.toRows)
private def box17503_5_gram883_run16 : Option (Grid 11) := box17503_5_gram883_run16Rows.map Grid.ofRows
private theorem box17503_5_gram883_run16_eq : (box17503_5_gram883_run8.bind (run row17503Orientation.signs 2 0x31909130)) = box17503_5_gram883_run16 := by decide +kernel

private theorem box17503_5_gram883_run : box17503_5_gram881_right.bind (run row17503Orientation.signs 18 0x31909130931093a8905292a1a391a941903195a893a891a4a251a94191a851a850a8a985) = box17503_5_gram883_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x31909130931093a8905292a1a391a941903195a893a891a4a251a94191a851a850a8a985 box17503_5_gram883_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x31909130931093a8905292a1a391a941903195a8 box17503_5_gram883_run8_eq (box17503_5_gram883_run16_eq))

def box17503_5_gram883 : Tree 11 := .close 18 0x31909130931093a8905292a1a391a941903195a893a891a4a251a94191a851a850a8a985
private theorem box17503_5_gram883_checked : box17503_5_gram883.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram881_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram883_run (by decide +kernel)

def box17503_5_gram881 : Tree 11 := .split 16 0x95a89543504354a153a8519893814381a941a31091a891a451a484a140a1a081 8 10 (-81885787159369) box17503_5_gram882 box17503_5_gram883
private theorem box17503_5_gram881_checked : box17503_5_gram881.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram875_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram881_run box17503_5_gram881_left_eq box17503_5_gram881_right_eq box17503_5_gram882_checked box17503_5_gram883_checked

def box17503_5_gram875 : Tree 11 := .split 2 0x84318031 1 10 (132957403678015) box17503_5_gram876 box17503_5_gram881
private theorem box17503_5_gram875_checked : box17503_5_gram875.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram859_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram875_run box17503_5_gram875_left_eq box17503_5_gram875_right_eq box17503_5_gram876_checked box17503_5_gram881_checked

def box17503_5_gram859 : Tree 11 := .split 0 0x0 1 8 (172069478299726) box17503_5_gram860 box17503_5_gram875
theorem box17503_5_gram859_checked : box17503_5_gram859.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram858_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram859_run box17503_5_gram859_left_eq box17503_5_gram859_right_eq box17503_5_gram860_checked box17503_5_gram875_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
