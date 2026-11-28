module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_6_gram858_run : box17503_6_gram857_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram857_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram857_left

private def box17503_6_gram858_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram857_left 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram858_left : Option (Grid 11) := box17503_6_gram858_leftRows.map Grid.ofRows
private theorem box17503_6_gram858_left_eq : splitChild? row17503Orientation.signs box17503_6_gram857_left 0 0 1 8 (172583114980650) false = box17503_6_gram858_left := by decide +kernel

private def box17503_6_gram858_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram857_left 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram858_right : Option (Grid 11) := box17503_6_gram858_rightRows.map Grid.ofRows
private theorem box17503_6_gram858_right_eq : splitChild? row17503Orientation.signs box17503_6_gram857_left 0 0 1 8 (172583114980650) true = box17503_6_gram858_right := by decide +kernel

private def box17503_6_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram858_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_6_gram859_run0 : Option (Grid 11) := box17503_6_gram859_run0Rows.map Grid.ofRows
private theorem box17503_6_gram859_run0_eq : (box17503_6_gram858_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_6_gram859_run0 := by decide +kernel

private theorem box17503_6_gram859_run : box17503_6_gram858_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_6_gram859_run0 :=
  box17503_6_gram859_run0_eq

private def box17503_6_gram859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram859_run0 0 0 1 10 (108188775249349) false).map Grid.toRows)
private def box17503_6_gram859_left : Option (Grid 11) := box17503_6_gram859_leftRows.map Grid.ofRows
private theorem box17503_6_gram859_left_eq : splitChild? row17503Orientation.signs box17503_6_gram859_run0 0 0 1 10 (108188775249349) false = box17503_6_gram859_left := by decide +kernel

private def box17503_6_gram859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram859_run0 0 0 1 10 (108188775249349) true).map Grid.toRows)
private def box17503_6_gram859_right : Option (Grid 11) := box17503_6_gram859_rightRows.map Grid.ofRows
private theorem box17503_6_gram859_right_eq : splitChild? row17503Orientation.signs box17503_6_gram859_run0 0 0 1 10 (108188775249349) true = box17503_6_gram859_right := by decide +kernel

private def box17503_6_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram859_left.bind (run row17503Orientation.signs 5 0x54a151a8a083a381a371))).map Grid.toRows)
private def box17503_6_gram860_run0 : Option (Grid 11) := box17503_6_gram860_run0Rows.map Grid.ofRows
private theorem box17503_6_gram860_run0_eq : (box17503_6_gram859_left.bind (run row17503Orientation.signs 5 0x54a151a8a083a381a371)) = box17503_6_gram860_run0 := by decide +kernel

private theorem box17503_6_gram860_run : box17503_6_gram859_left.bind (run row17503Orientation.signs 5 0x54a151a8a083a381a371) = box17503_6_gram860_run0 :=
  box17503_6_gram860_run0_eq

private def box17503_6_gram860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram860_run0 0 0 8 10 (-82749342637074) false).map Grid.toRows)
private def box17503_6_gram860_left : Option (Grid 11) := box17503_6_gram860_leftRows.map Grid.ofRows
private theorem box17503_6_gram860_left_eq : splitChild? row17503Orientation.signs box17503_6_gram860_run0 0 0 8 10 (-82749342637074) false = box17503_6_gram860_left := by decide +kernel

private def box17503_6_gram860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram860_run0 0 0 8 10 (-82749342637074) true).map Grid.toRows)
private def box17503_6_gram860_right : Option (Grid 11) := box17503_6_gram860_rightRows.map Grid.ofRows
private theorem box17503_6_gram860_right_eq : splitChild? row17503Orientation.signs box17503_6_gram860_run0 0 0 8 10 (-82749342637074) true = box17503_6_gram860_right := by decide +kernel

private def box17503_6_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram860_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9419031927691a272a121a09276a28572a1938182a021a0a28597a474a182a0a28571a4745182a075a154a1a981a25151a850a8918484a140a1a081))).map Grid.toRows)
private def box17503_6_gram861_run0 : Option (Grid 11) := box17503_6_gram861_run0Rows.map Grid.ofRows
private theorem box17503_6_gram861_run0_eq : (box17503_6_gram860_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9419031927691a272a121a09276a28572a1938182a021a0a28597a474a182a0a28571a4745182a075a154a1a981a25151a850a8918484a140a1a081)) = box17503_6_gram861_run0 := by decide +kernel

private def box17503_6_gram861_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram861_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9419031927691a272a121a09276a28572a1938182a021a0a28597a474a182a0a28571a4745182a075a154a1))).map Grid.toRows)
private def box17503_6_gram861_run8 : Option (Grid 11) := box17503_6_gram861_run8Rows.map Grid.ofRows
private theorem box17503_6_gram861_run8_eq : (box17503_6_gram861_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9419031927691a272a121a09276a28572a1938182a021a0a28597a474a182a0a28571a4745182a075a154a1)) = box17503_6_gram861_run8 := by decide +kernel

private def box17503_6_gram861_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram861_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9419031927691a272a121a09276a28572a1938182a021a0a28597a4))).map Grid.toRows)
private def box17503_6_gram861_run16 : Option (Grid 11) := box17503_6_gram861_run16Rows.map Grid.ofRows
private theorem box17503_6_gram861_run16_eq : (box17503_6_gram861_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9419031927691a272a121a09276a28572a1938182a021a0a28597a4)) = box17503_6_gram861_run16 := by decide +kernel

private def box17503_6_gram861_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram861_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9419031927691a272a121a0))).map Grid.toRows)
private def box17503_6_gram861_run24 : Option (Grid 11) := box17503_6_gram861_run24Rows.map Grid.ofRows
private theorem box17503_6_gram861_run24_eq : (box17503_6_gram861_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9419031927691a272a121a0)) = box17503_6_gram861_run24 := by decide +kernel

private def box17503_6_gram861_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram861_run24.bind (run row17503Orientation.signs 2 0x809490a2))).map Grid.toRows)
private def box17503_6_gram861_run32 : Option (Grid 11) := box17503_6_gram861_run32Rows.map Grid.ofRows
private theorem box17503_6_gram861_run32_eq : (box17503_6_gram861_run24.bind (run row17503Orientation.signs 2 0x809490a2)) = box17503_6_gram861_run32 := by decide +kernel

private theorem box17503_6_gram861_run : box17503_6_gram860_left.bind (run row17503Orientation.signs 34 0x809490a2905292a1a9419031927691a272a121a09276a28572a1938182a021a0a28597a474a182a0a28571a4745182a075a154a1a981a25151a850a8918484a140a1a081) = box17503_6_gram861_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x809490a2905292a1a9419031927691a272a121a09276a28572a1938182a021a0a28597a474a182a0a28571a4745182a075a154a1a981a25151a850a8918484a140a1a081 box17503_6_gram861_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x809490a2905292a1a9419031927691a272a121a09276a28572a1938182a021a0a28597a474a182a0a28571a4745182a075a154a1 box17503_6_gram861_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x809490a2905292a1a9419031927691a272a121a09276a28572a1938182a021a0a28597a4 box17503_6_gram861_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x809490a2905292a1a9419031927691a272a121a0 box17503_6_gram861_run24_eq (box17503_6_gram861_run32_eq))))

def box17503_6_gram861 : Tree 11 := .close 34 0x809490a2905292a1a9419031927691a272a121a09276a28572a1938182a021a0a28597a474a182a0a28571a4745182a075a154a1a981a25151a850a8918484a140a1a081
private theorem box17503_6_gram861_checked : box17503_6_gram861.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram860_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram861_run (by decide +kernel)

private def box17503_6_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram860_right.bind (run row17503Orientation.signs 8 0xa19491a2a92121a09276a2857285a974978182a0a08771a4918387a175a174a193817451a25175a851a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_6_gram862_run0 : Option (Grid 11) := box17503_6_gram862_run0Rows.map Grid.ofRows
private theorem box17503_6_gram862_run0_eq : (box17503_6_gram860_right.bind (run row17503Orientation.signs 8 0xa19491a2a92121a09276a2857285a974978182a0a08771a4918387a175a174a193817451a25175a851a8918487a384a1a381a081)) = box17503_6_gram862_run0 := by decide +kernel

private def box17503_6_gram862_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram862_run0.bind (run row17503Orientation.signs 8 0xa19491a2a92121a09276a2857285a974978182a0a08771a4918387a175a174a193817451))).map Grid.toRows)
private def box17503_6_gram862_run8 : Option (Grid 11) := box17503_6_gram862_run8Rows.map Grid.ofRows
private theorem box17503_6_gram862_run8_eq : (box17503_6_gram862_run0.bind (run row17503Orientation.signs 8 0xa19491a2a92121a09276a2857285a974978182a0a08771a4918387a175a174a193817451)) = box17503_6_gram862_run8 := by decide +kernel

private def box17503_6_gram862_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram862_run8.bind (run row17503Orientation.signs 8 0xa19491a2a92121a09276a2857285a974978182a0))).map Grid.toRows)
private def box17503_6_gram862_run16 : Option (Grid 11) := box17503_6_gram862_run16Rows.map Grid.ofRows
private theorem box17503_6_gram862_run16_eq : (box17503_6_gram862_run8.bind (run row17503Orientation.signs 8 0xa19491a2a92121a09276a2857285a974978182a0)) = box17503_6_gram862_run16 := by decide +kernel

private def box17503_6_gram862_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram862_run16.bind (run row17503Orientation.signs 2 0xa19491a2))).map Grid.toRows)
private def box17503_6_gram862_run24 : Option (Grid 11) := box17503_6_gram862_run24Rows.map Grid.ofRows
private theorem box17503_6_gram862_run24_eq : (box17503_6_gram862_run16.bind (run row17503Orientation.signs 2 0xa19491a2)) = box17503_6_gram862_run24 := by decide +kernel

private theorem box17503_6_gram862_run : box17503_6_gram860_right.bind (run row17503Orientation.signs 26 0xa19491a2a92121a09276a2857285a974978182a0a08771a4918387a175a174a193817451a25175a851a8918487a384a1a381a081) = box17503_6_gram862_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa19491a2a92121a09276a2857285a974978182a0a08771a4918387a175a174a193817451a25175a851a8918487a384a1a381a081 box17503_6_gram862_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa19491a2a92121a09276a2857285a974978182a0a08771a4918387a175a174a193817451 box17503_6_gram862_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa19491a2a92121a09276a2857285a974978182a0 box17503_6_gram862_run16_eq (box17503_6_gram862_run24_eq)))

def box17503_6_gram862 : Tree 11 := .close 26 0xa19491a2a92121a09276a2857285a974978182a0a08771a4918387a175a174a193817451a25175a851a8918487a384a1a381a081
private theorem box17503_6_gram862_checked : box17503_6_gram862.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram860_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram862_run (by decide +kernel)

def box17503_6_gram860 : Tree 11 := .split 5 0x54a151a8a083a381a371 8 10 (-82749342637074) box17503_6_gram861 box17503_6_gram862
private theorem box17503_6_gram860_checked : box17503_6_gram860.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram859_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram860_run box17503_6_gram860_left_eq box17503_6_gram860_right_eq box17503_6_gram861_checked box17503_6_gram862_checked

private def box17503_6_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram859_right.bind (run row17503Orientation.signs 3 0xa03151a4a381))).map Grid.toRows)
private def box17503_6_gram863_run0 : Option (Grid 11) := box17503_6_gram863_run0Rows.map Grid.ofRows
private theorem box17503_6_gram863_run0_eq : (box17503_6_gram859_right.bind (run row17503Orientation.signs 3 0xa03151a4a381)) = box17503_6_gram863_run0 := by decide +kernel

private theorem box17503_6_gram863_run : box17503_6_gram859_right.bind (run row17503Orientation.signs 3 0xa03151a4a381) = box17503_6_gram863_run0 :=
  box17503_6_gram863_run0_eq

private def box17503_6_gram863_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram863_run0 0 0 8 10 (-82749342637074) false).map Grid.toRows)
private def box17503_6_gram863_left : Option (Grid 11) := box17503_6_gram863_leftRows.map Grid.ofRows
private theorem box17503_6_gram863_left_eq : splitChild? row17503Orientation.signs box17503_6_gram863_run0 0 0 8 10 (-82749342637074) false = box17503_6_gram863_left := by decide +kernel

private def box17503_6_gram863_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram863_run0 0 0 8 10 (-82749342637074) true).map Grid.toRows)
private def box17503_6_gram863_right : Option (Grid 11) := box17503_6_gram863_rightRows.map Grid.ofRows
private theorem box17503_6_gram863_right_eq : splitChild? row17503Orientation.signs box17503_6_gram863_run0 0 0 8 10 (-82749342637074) true = box17503_6_gram863_right := by decide +kernel

private def box17503_6_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram863_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a087a575a1a081a251a03191a851a8a381))).map Grid.toRows)
private def box17503_6_gram864_run0 : Option (Grid 11) := box17503_6_gram864_run0Rows.map Grid.ofRows
private theorem box17503_6_gram864_run0_eq : (box17503_6_gram863_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a087a575a1a081a251a03191a851a8a381)) = box17503_6_gram864_run0 := by decide +kernel

private def box17503_6_gram864_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram864_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_6_gram864_run8 : Option (Grid 11) := box17503_6_gram864_run8Rows.map Grid.ofRows
private theorem box17503_6_gram864_run8_eq : (box17503_6_gram864_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_6_gram864_run8 := by decide +kernel

private theorem box17503_6_gram864_run : box17503_6_gram863_left.bind (run row17503Orientation.signs 14 0xa28582a0a28582a0a28582a087a575a1a081a251a03191a851a8a381) = box17503_6_gram864_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a28582a087a575a1a081a251a03191a851a8a381 box17503_6_gram864_run0_eq (box17503_6_gram864_run8_eq)

private def box17503_6_gram864_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram864_run8 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram864_left : Option (Grid 11) := box17503_6_gram864_leftRows.map Grid.ofRows
private theorem box17503_6_gram864_left_eq : splitChild? row17503Orientation.signs box17503_6_gram864_run8 0 0 1 8 (160261277774816) false = box17503_6_gram864_left := by decide +kernel

private def box17503_6_gram864_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram864_run8 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram864_right : Option (Grid 11) := box17503_6_gram864_rightRows.map Grid.ofRows
private theorem box17503_6_gram864_right_eq : splitChild? row17503Orientation.signs box17503_6_gram864_run8 0 0 1 8 (160261277774816) true = box17503_6_gram864_right := by decide +kernel

private def box17503_6_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram864_left.bind (run row17503Orientation.signs 8 0x21a772969276a28592859543976254a192a1a981978193814381725182a021a053a851a8918487a184a1a0818031))).map Grid.toRows)
private def box17503_6_gram865_run0 : Option (Grid 11) := box17503_6_gram865_run0Rows.map Grid.ofRows
private theorem box17503_6_gram865_run0_eq : (box17503_6_gram864_left.bind (run row17503Orientation.signs 8 0x21a772969276a28592859543976254a192a1a981978193814381725182a021a053a851a8918487a184a1a0818031)) = box17503_6_gram865_run0 := by decide +kernel

private def box17503_6_gram865_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram865_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28592859543976254a192a1a981978193814381725182a0))).map Grid.toRows)
private def box17503_6_gram865_run8 : Option (Grid 11) := box17503_6_gram865_run8Rows.map Grid.ofRows
private theorem box17503_6_gram865_run8_eq : (box17503_6_gram865_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28592859543976254a192a1a981978193814381725182a0)) = box17503_6_gram865_run8 := by decide +kernel

private def box17503_6_gram865_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram865_run8.bind (run row17503Orientation.signs 7 0x21a772969276a285928595439762))).map Grid.toRows)
private def box17503_6_gram865_run16 : Option (Grid 11) := box17503_6_gram865_run16Rows.map Grid.ofRows
private theorem box17503_6_gram865_run16_eq : (box17503_6_gram865_run8.bind (run row17503Orientation.signs 7 0x21a772969276a285928595439762)) = box17503_6_gram865_run16 := by decide +kernel

private theorem box17503_6_gram865_run : box17503_6_gram864_left.bind (run row17503Orientation.signs 23 0x21a772969276a28592859543976254a192a1a981978193814381725182a021a053a851a8918487a184a1a0818031) = box17503_6_gram865_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a772969276a28592859543976254a192a1a981978193814381725182a021a053a851a8918487a184a1a0818031 box17503_6_gram865_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a772969276a28592859543976254a192a1a981978193814381725182a0 box17503_6_gram865_run8_eq (box17503_6_gram865_run16_eq))

def box17503_6_gram865 : Tree 11 := .close 23 0x21a772969276a28592859543976254a192a1a981978193814381725182a021a053a851a8918487a184a1a0818031
private theorem box17503_6_gram865_checked : box17503_6_gram865.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram864_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram865_run (by decide +kernel)

private def box17503_6_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram864_right.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954354a1938143814081a941903182a053a891a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_6_gram866_run0 : Option (Grid 11) := box17503_6_gram866_run0Rows.map Grid.ofRows
private theorem box17503_6_gram866_run0_eq : (box17503_6_gram864_right.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954354a1938143814081a941903182a053a891a851a850a8918484a1a3819381a0818031)) = box17503_6_gram866_run0 := by decide +kernel

private def box17503_6_gram866_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram866_run0.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954354a1938143814081a941903182a053a891a8))).map Grid.toRows)
private def box17503_6_gram866_run8 : Option (Grid 11) := box17503_6_gram866_run8Rows.map Grid.ofRows
private theorem box17503_6_gram866_run8_eq : (box17503_6_gram866_run0.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954354a1938143814081a941903182a053a891a8)) = box17503_6_gram866_run8 := by decide +kernel

private def box17503_6_gram866_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram866_run8.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954354a1))).map Grid.toRows)
private def box17503_6_gram866_run16 : Option (Grid 11) := box17503_6_gram866_run16Rows.map Grid.ofRows
private theorem box17503_6_gram866_run16_eq : (box17503_6_gram866_run8.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954354a1)) = box17503_6_gram866_run16 := by decide +kernel

private theorem box17503_6_gram866_run : box17503_6_gram864_right.bind (run row17503Orientation.signs 24 0x809490a29052a2859285a943954354a1938143814081a941903182a053a891a851a850a8918484a1a3819381a0818031) = box17503_6_gram866_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x809490a29052a2859285a943954354a1938143814081a941903182a053a891a851a850a8918484a1a3819381a0818031 box17503_6_gram866_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x809490a29052a2859285a943954354a1938143814081a941903182a053a891a8 box17503_6_gram866_run8_eq (box17503_6_gram866_run16_eq))

def box17503_6_gram866 : Tree 11 := .close 24 0x809490a29052a2859285a943954354a1938143814081a941903182a053a891a851a850a8918484a1a3819381a0818031
private theorem box17503_6_gram866_checked : box17503_6_gram866.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram864_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram866_run (by decide +kernel)

def box17503_6_gram864 : Tree 11 := .split 14 0xa28582a0a28582a0a28582a087a575a1a081a251a03191a851a8a381 1 8 (160261277774816) box17503_6_gram865 box17503_6_gram866
private theorem box17503_6_gram864_checked : box17503_6_gram864.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram863_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram864_run box17503_6_gram864_left_eq box17503_6_gram864_right_eq box17503_6_gram865_checked box17503_6_gram866_checked

private def box17503_6_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram863_right.bind (run row17503Orientation.signs 8 0xa28582a0a28575a182a0a28571a49183745182a075a154a1a25153a851a884a1a081))).map Grid.toRows)
private def box17503_6_gram867_run0 : Option (Grid 11) := box17503_6_gram867_run0Rows.map Grid.ofRows
private theorem box17503_6_gram867_run0_eq : (box17503_6_gram863_right.bind (run row17503Orientation.signs 8 0xa28582a0a28575a182a0a28571a49183745182a075a154a1a25153a851a884a1a081)) = box17503_6_gram867_run0 := by decide +kernel

private def box17503_6_gram867_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram867_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28575a182a0a28571a491837451))).map Grid.toRows)
private def box17503_6_gram867_run8 : Option (Grid 11) := box17503_6_gram867_run8Rows.map Grid.ofRows
private theorem box17503_6_gram867_run8_eq : (box17503_6_gram867_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28575a182a0a28571a491837451)) = box17503_6_gram867_run8 := by decide +kernel

private def box17503_6_gram867_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram867_run8.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_6_gram867_run16 : Option (Grid 11) := box17503_6_gram867_run16Rows.map Grid.ofRows
private theorem box17503_6_gram867_run16_eq : (box17503_6_gram867_run8.bind (run row17503Orientation.signs 1 0xa285)) = box17503_6_gram867_run16 := by decide +kernel

private theorem box17503_6_gram867_run : box17503_6_gram863_right.bind (run row17503Orientation.signs 17 0xa28582a0a28575a182a0a28571a49183745182a075a154a1a25153a851a884a1a081) = box17503_6_gram867_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa28582a0a28575a182a0a28571a49183745182a075a154a1a25153a851a884a1a081 box17503_6_gram867_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28575a182a0a28571a491837451 box17503_6_gram867_run8_eq (box17503_6_gram867_run16_eq))

private def box17503_6_gram867_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram867_run16 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram867_left : Option (Grid 11) := box17503_6_gram867_leftRows.map Grid.ofRows
private theorem box17503_6_gram867_left_eq : splitChild? row17503Orientation.signs box17503_6_gram867_run16 0 0 1 8 (160261277774816) false = box17503_6_gram867_left := by decide +kernel

private def box17503_6_gram867_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram867_run16 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram867_right : Option (Grid 11) := box17503_6_gram867_rightRows.map Grid.ofRows
private theorem box17503_6_gram867_right_eq : splitChild? row17503Orientation.signs box17503_6_gram867_run16 0 0 1 8 (160261277774816) true = box17503_6_gram867_right := by decide +kernel

private def box17503_6_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram867_left.bind (run row17503Orientation.signs 8 0x8094905292a1a9814081903121a050a89184954384a193814381a0818031))).map Grid.toRows)
private def box17503_6_gram868_run0 : Option (Grid 11) := box17503_6_gram868_run0Rows.map Grid.ofRows
private theorem box17503_6_gram868_run0_eq : (box17503_6_gram867_left.bind (run row17503Orientation.signs 8 0x8094905292a1a9814081903121a050a89184954384a193814381a0818031)) = box17503_6_gram868_run0 := by decide +kernel

private def box17503_6_gram868_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram868_run0.bind (run row17503Orientation.signs 7 0x8094905292a1a9814081903121a0))).map Grid.toRows)
private def box17503_6_gram868_run8 : Option (Grid 11) := box17503_6_gram868_run8Rows.map Grid.ofRows
private theorem box17503_6_gram868_run8_eq : (box17503_6_gram868_run0.bind (run row17503Orientation.signs 7 0x8094905292a1a9814081903121a0)) = box17503_6_gram868_run8 := by decide +kernel

private theorem box17503_6_gram868_run : box17503_6_gram867_left.bind (run row17503Orientation.signs 15 0x8094905292a1a9814081903121a050a89184954384a193814381a0818031) = box17503_6_gram868_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x8094905292a1a9814081903121a050a89184954384a193814381a0818031 box17503_6_gram868_run0_eq (box17503_6_gram868_run8_eq)

def box17503_6_gram868 : Tree 11 := .close 15 0x8094905292a1a9814081903121a050a89184954384a193814381a0818031
private theorem box17503_6_gram868_checked : box17503_6_gram868.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram867_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram868_run (by decide +kernel)

private def box17503_6_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram867_right.bind (run row17503Orientation.signs 8 0xa92191a0a9402140a920429840989276a285928590849543905254a192a142a1a98193814381408172514251903182a021a053a891a851a850a89184954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_6_gram869_run0 : Option (Grid 11) := box17503_6_gram869_run0Rows.map Grid.ofRows
private theorem box17503_6_gram869_run0_eq : (box17503_6_gram867_right.bind (run row17503Orientation.signs 8 0xa92191a0a9402140a920429840989276a285928590849543905254a192a142a1a98193814381408172514251903182a021a053a891a851a850a89184954384a1a38193814381a0818031)) = box17503_6_gram869_run0 := by decide +kernel

private def box17503_6_gram869_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram869_run0.bind (run row17503Orientation.signs 8 0xa92191a0a9402140a920429840989276a285928590849543905254a192a142a1a98193814381408172514251903182a021a053a891a851a850a8))).map Grid.toRows)
private def box17503_6_gram869_run8 : Option (Grid 11) := box17503_6_gram869_run8Rows.map Grid.ofRows
private theorem box17503_6_gram869_run8_eq : (box17503_6_gram869_run0.bind (run row17503Orientation.signs 8 0xa92191a0a9402140a920429840989276a285928590849543905254a192a142a1a98193814381408172514251903182a021a053a891a851a850a8)) = box17503_6_gram869_run8 := by decide +kernel

private def box17503_6_gram869_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram869_run8.bind (run row17503Orientation.signs 8 0xa92191a0a9402140a920429840989276a285928590849543905254a192a142a1a9819381438140817251))).map Grid.toRows)
private def box17503_6_gram869_run16 : Option (Grid 11) := box17503_6_gram869_run16Rows.map Grid.ofRows
private theorem box17503_6_gram869_run16_eq : (box17503_6_gram869_run8.bind (run row17503Orientation.signs 8 0xa92191a0a9402140a920429840989276a285928590849543905254a192a142a1a9819381438140817251)) = box17503_6_gram869_run16 := by decide +kernel

private def box17503_6_gram869_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram869_run16.bind (run row17503Orientation.signs 8 0xa92191a0a9402140a920429840989276a2859285908495439052))).map Grid.toRows)
private def box17503_6_gram869_run24 : Option (Grid 11) := box17503_6_gram869_run24Rows.map Grid.ofRows
private theorem box17503_6_gram869_run24_eq : (box17503_6_gram869_run16.bind (run row17503Orientation.signs 8 0xa92191a0a9402140a920429840989276a2859285908495439052)) = box17503_6_gram869_run24 := by decide +kernel

private def box17503_6_gram869_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram869_run24.bind (run row17503Orientation.signs 5 0xa92191a0a9402140a920))).map Grid.toRows)
private def box17503_6_gram869_run32 : Option (Grid 11) := box17503_6_gram869_run32Rows.map Grid.ofRows
private theorem box17503_6_gram869_run32_eq : (box17503_6_gram869_run24.bind (run row17503Orientation.signs 5 0xa92191a0a9402140a920)) = box17503_6_gram869_run32 := by decide +kernel

private theorem box17503_6_gram869_run : box17503_6_gram867_right.bind (run row17503Orientation.signs 37 0xa92191a0a9402140a920429840989276a285928590849543905254a192a142a1a98193814381408172514251903182a021a053a891a851a850a89184954384a1a38193814381a0818031) = box17503_6_gram869_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa92191a0a9402140a920429840989276a285928590849543905254a192a142a1a98193814381408172514251903182a021a053a891a851a850a89184954384a1a38193814381a0818031 box17503_6_gram869_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa92191a0a9402140a920429840989276a285928590849543905254a192a142a1a98193814381408172514251903182a021a053a891a851a850a8 box17503_6_gram869_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa92191a0a9402140a920429840989276a285928590849543905254a192a142a1a9819381438140817251 box17503_6_gram869_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa92191a0a9402140a920429840989276a2859285908495439052 box17503_6_gram869_run24_eq (box17503_6_gram869_run32_eq))))

def box17503_6_gram869 : Tree 11 := .close 37 0xa92191a0a9402140a920429840989276a285928590849543905254a192a142a1a98193814381408172514251903182a021a053a891a851a850a89184954384a1a38193814381a0818031
private theorem box17503_6_gram869_checked : box17503_6_gram869.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram867_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram869_run (by decide +kernel)

def box17503_6_gram867 : Tree 11 := .split 17 0xa28582a0a28575a182a0a28571a49183745182a075a154a1a25153a851a884a1a081 1 8 (160261277774816) box17503_6_gram868 box17503_6_gram869
private theorem box17503_6_gram867_checked : box17503_6_gram867.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram863_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram867_run box17503_6_gram867_left_eq box17503_6_gram867_right_eq box17503_6_gram868_checked box17503_6_gram869_checked

def box17503_6_gram863 : Tree 11 := .split 3 0xa03151a4a381 8 10 (-82749342637074) box17503_6_gram864 box17503_6_gram867
private theorem box17503_6_gram863_checked : box17503_6_gram863.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram859_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram863_run box17503_6_gram863_left_eq box17503_6_gram863_right_eq box17503_6_gram864_checked box17503_6_gram867_checked

def box17503_6_gram859 : Tree 11 := .split 1 0x8031 1 10 (108188775249349) box17503_6_gram860 box17503_6_gram863
private theorem box17503_6_gram859_checked : box17503_6_gram859.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram858_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram859_run box17503_6_gram859_left_eq box17503_6_gram859_right_eq box17503_6_gram860_checked box17503_6_gram863_checked

private def box17503_6_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram858_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_6_gram870_run0 : Option (Grid 11) := box17503_6_gram870_run0Rows.map Grid.ofRows
private theorem box17503_6_gram870_run0_eq : (box17503_6_gram858_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_6_gram870_run0 := by decide +kernel

private theorem box17503_6_gram870_run : box17503_6_gram858_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_6_gram870_run0 :=
  box17503_6_gram870_run0_eq

private def box17503_6_gram870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram870_run0 0 0 1 10 (108188775249349) false).map Grid.toRows)
private def box17503_6_gram870_left : Option (Grid 11) := box17503_6_gram870_leftRows.map Grid.ofRows
private theorem box17503_6_gram870_left_eq : splitChild? row17503Orientation.signs box17503_6_gram870_run0 0 0 1 10 (108188775249349) false = box17503_6_gram870_left := by decide +kernel

private def box17503_6_gram870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram870_run0 0 0 1 10 (108188775249349) true).map Grid.toRows)
private def box17503_6_gram870_right : Option (Grid 11) := box17503_6_gram870_rightRows.map Grid.ofRows
private theorem box17503_6_gram870_right_eq : splitChild? row17503Orientation.signs box17503_6_gram870_run0 0 0 1 10 (108188775249349) true = box17503_6_gram870_right := by decide +kernel

private theorem box17503_6_gram871_run : box17503_6_gram870_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram870_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram870_left

private def box17503_6_gram871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram870_left 0 0 8 10 (-82749342637074) false).map Grid.toRows)
private def box17503_6_gram871_left : Option (Grid 11) := box17503_6_gram871_leftRows.map Grid.ofRows
private theorem box17503_6_gram871_left_eq : splitChild? row17503Orientation.signs box17503_6_gram870_left 0 0 8 10 (-82749342637074) false = box17503_6_gram871_left := by decide +kernel

private def box17503_6_gram871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram870_left 0 0 8 10 (-82749342637074) true).map Grid.toRows)
private def box17503_6_gram871_right : Option (Grid 11) := box17503_6_gram871_rightRows.map Grid.ofRows
private theorem box17503_6_gram871_right_eq : splitChild? row17503Orientation.signs box17503_6_gram870_left 0 0 8 10 (-82749342637074) true = box17503_6_gram871_right := by decide +kernel

private def box17503_6_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram871_left.bind (run row17503Orientation.signs 8 0x74a17451a041403175a154a1438175a851a884a1))).map Grid.toRows)
private def box17503_6_gram872_run0 : Option (Grid 11) := box17503_6_gram872_run0Rows.map Grid.ofRows
private theorem box17503_6_gram872_run0_eq : (box17503_6_gram871_left.bind (run row17503Orientation.signs 8 0x74a17451a041403175a154a1438175a851a884a1)) = box17503_6_gram872_run0 := by decide +kernel

private def box17503_6_gram872_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram872_run0.bind (run row17503Orientation.signs 2 0x74a17451))).map Grid.toRows)
private def box17503_6_gram872_run8 : Option (Grid 11) := box17503_6_gram872_run8Rows.map Grid.ofRows
private theorem box17503_6_gram872_run8_eq : (box17503_6_gram872_run0.bind (run row17503Orientation.signs 2 0x74a17451)) = box17503_6_gram872_run8 := by decide +kernel

private theorem box17503_6_gram872_run : box17503_6_gram871_left.bind (run row17503Orientation.signs 10 0x74a17451a041403175a154a1438175a851a884a1) = box17503_6_gram872_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x74a17451a041403175a154a1438175a851a884a1 box17503_6_gram872_run0_eq (box17503_6_gram872_run8_eq)

private def box17503_6_gram872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram872_run8 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram872_left : Option (Grid 11) := box17503_6_gram872_leftRows.map Grid.ofRows
private theorem box17503_6_gram872_left_eq : splitChild? row17503Orientation.signs box17503_6_gram872_run8 0 0 1 8 (184904952186484) false = box17503_6_gram872_left := by decide +kernel

private def box17503_6_gram872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram872_run8 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram872_right : Option (Grid 11) := box17503_6_gram872_rightRows.map Grid.ofRows
private theorem box17503_6_gram872_right_eq : splitChild? row17503Orientation.signs box17503_6_gram872_run8 0 0 1 8 (184904952186484) true = box17503_6_gram872_right := by decide +kernel

private def box17503_6_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram872_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49543976292a19381a2517251a94182a021a091a8a985954375a154a14381a251215053a851a850a89384918484a1a3814381a0818031))).map Grid.toRows)
private def box17503_6_gram873_run0 : Option (Grid 11) := box17503_6_gram873_run0Rows.map Grid.ofRows
private theorem box17503_6_gram873_run0_eq : (box17503_6_gram872_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49543976292a19381a2517251a94182a021a091a8a985954375a154a14381a251215053a851a850a89384918484a1a3814381a0818031)) = box17503_6_gram873_run0 := by decide +kernel

private def box17503_6_gram873_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram873_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49543976292a19381a2517251a94182a021a091a8a985954375a154a14381a251215053a851a8))).map Grid.toRows)
private def box17503_6_gram873_run8 : Option (Grid 11) := box17503_6_gram873_run8Rows.map Grid.ofRows
private theorem box17503_6_gram873_run8_eq : (box17503_6_gram873_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49543976292a19381a2517251a94182a021a091a8a985954375a154a14381a251215053a851a8)) = box17503_6_gram873_run8 := by decide +kernel

private def box17503_6_gram873_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram873_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49543976292a19381a2517251a94182a021a091a8a985))).map Grid.toRows)
private def box17503_6_gram873_run16 : Option (Grid 11) := box17503_6_gram873_run16Rows.map Grid.ofRows
private theorem box17503_6_gram873_run16_eq : (box17503_6_gram873_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49543976292a19381a2517251a94182a021a091a8a985)) = box17503_6_gram873_run16 := by decide +kernel

private def box17503_6_gram873_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram873_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49543976292a1))).map Grid.toRows)
private def box17503_6_gram873_run24 : Option (Grid 11) := box17503_6_gram873_run24Rows.map Grid.ofRows
private theorem box17503_6_gram873_run24_eq : (box17503_6_gram873_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49543976292a1)) = box17503_6_gram873_run24 := by decide +kernel

private def box17503_6_gram873_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram873_run24.bind (run row17503Orientation.signs 3 0x21a721977296))).map Grid.toRows)
private def box17503_6_gram873_run32 : Option (Grid 11) := box17503_6_gram873_run32Rows.map Grid.ofRows
private theorem box17503_6_gram873_run32_eq : (box17503_6_gram873_run24.bind (run row17503Orientation.signs 3 0x21a721977296)) = box17503_6_gram873_run32 := by decide +kernel

private theorem box17503_6_gram873_run : box17503_6_gram872_left.bind (run row17503Orientation.signs 35 0x21a7219772969276a285928597a491a49543976292a19381a2517251a94182a021a091a8a985954375a154a14381a251215053a851a850a89384918484a1a3814381a0818031) = box17503_6_gram873_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x21a7219772969276a285928597a491a49543976292a19381a2517251a94182a021a091a8a985954375a154a14381a251215053a851a850a89384918484a1a3814381a0818031 box17503_6_gram873_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x21a7219772969276a285928597a491a49543976292a19381a2517251a94182a021a091a8a985954375a154a14381a251215053a851a8 box17503_6_gram873_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x21a7219772969276a285928597a491a49543976292a19381a2517251a94182a021a091a8a985 box17503_6_gram873_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x21a7219772969276a285928597a491a49543976292a1 box17503_6_gram873_run24_eq (box17503_6_gram873_run32_eq))))

def box17503_6_gram873 : Tree 11 := .close 35 0x21a7219772969276a285928597a491a49543976292a19381a2517251a94182a021a091a8a985954375a154a14381a251215053a851a850a89384918484a1a3814381a0818031
private theorem box17503_6_gram873_checked : box17503_6_gram873.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram872_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram873_run (by decide +kernel)

private def box17503_6_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram872_right.bind (run row17503Orientation.signs 8 0x512021a9927697a491a4a2517251a94121a091a850a8a985954375a154a193814381a081a25153a891a851a8a083a3818031))).map Grid.toRows)
private def box17503_6_gram874_run0 : Option (Grid 11) := box17503_6_gram874_run0Rows.map Grid.ofRows
private theorem box17503_6_gram874_run0_eq : (box17503_6_gram872_right.bind (run row17503Orientation.signs 8 0x512021a9927697a491a4a2517251a94121a091a850a8a985954375a154a193814381a081a25153a891a851a8a083a3818031)) = box17503_6_gram874_run0 := by decide +kernel

private def box17503_6_gram874_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram874_run0.bind (run row17503Orientation.signs 8 0x512021a9927697a491a4a2517251a94121a091a850a8a985954375a154a193814381))).map Grid.toRows)
private def box17503_6_gram874_run8 : Option (Grid 11) := box17503_6_gram874_run8Rows.map Grid.ofRows
private theorem box17503_6_gram874_run8_eq : (box17503_6_gram874_run0.bind (run row17503Orientation.signs 8 0x512021a9927697a491a4a2517251a94121a091a850a8a985954375a154a193814381)) = box17503_6_gram874_run8 := by decide +kernel

private def box17503_6_gram874_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram874_run8.bind (run row17503Orientation.signs 8 0x512021a9927697a491a4a2517251a94121a0))).map Grid.toRows)
private def box17503_6_gram874_run16 : Option (Grid 11) := box17503_6_gram874_run16Rows.map Grid.ofRows
private theorem box17503_6_gram874_run16_eq : (box17503_6_gram874_run8.bind (run row17503Orientation.signs 8 0x512021a9927697a491a4a2517251a94121a0)) = box17503_6_gram874_run16 := by decide +kernel

private def box17503_6_gram874_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram874_run16.bind (run row17503Orientation.signs 1 0x5120))).map Grid.toRows)
private def box17503_6_gram874_run24 : Option (Grid 11) := box17503_6_gram874_run24Rows.map Grid.ofRows
private theorem box17503_6_gram874_run24_eq : (box17503_6_gram874_run16.bind (run row17503Orientation.signs 1 0x5120)) = box17503_6_gram874_run24 := by decide +kernel

private theorem box17503_6_gram874_run : box17503_6_gram872_right.bind (run row17503Orientation.signs 25 0x512021a9927697a491a4a2517251a94121a091a850a8a985954375a154a193814381a081a25153a891a851a8a083a3818031) = box17503_6_gram874_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x512021a9927697a491a4a2517251a94121a091a850a8a985954375a154a193814381a081a25153a891a851a8a083a3818031 box17503_6_gram874_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x512021a9927697a491a4a2517251a94121a091a850a8a985954375a154a193814381 box17503_6_gram874_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x512021a9927697a491a4a2517251a94121a0 box17503_6_gram874_run16_eq (box17503_6_gram874_run24_eq)))

def box17503_6_gram874 : Tree 11 := .close 25 0x512021a9927697a491a4a2517251a94121a091a850a8a985954375a154a193814381a081a25153a891a851a8a083a3818031
private theorem box17503_6_gram874_checked : box17503_6_gram874.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram872_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram874_run (by decide +kernel)

def box17503_6_gram872 : Tree 11 := .split 10 0x74a17451a041403175a154a1438175a851a884a1 1 8 (184904952186484) box17503_6_gram873 box17503_6_gram874
private theorem box17503_6_gram872_checked : box17503_6_gram872.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram871_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram872_run box17503_6_gram872_left_eq box17503_6_gram872_right_eq box17503_6_gram873_checked box17503_6_gram874_checked

private def box17503_6_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram871_right.bind (run row17503Orientation.signs 8 0x74a1745175a154a1a25191a851a8a083a381))).map Grid.toRows)
private def box17503_6_gram875_run0 : Option (Grid 11) := box17503_6_gram875_run0Rows.map Grid.ofRows
private theorem box17503_6_gram875_run0_eq : (box17503_6_gram871_right.bind (run row17503Orientation.signs 8 0x74a1745175a154a1a25191a851a8a083a381)) = box17503_6_gram875_run0 := by decide +kernel

private def box17503_6_gram875_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram875_run0.bind (run row17503Orientation.signs 1 0x74a1))).map Grid.toRows)
private def box17503_6_gram875_run8 : Option (Grid 11) := box17503_6_gram875_run8Rows.map Grid.ofRows
private theorem box17503_6_gram875_run8_eq : (box17503_6_gram875_run0.bind (run row17503Orientation.signs 1 0x74a1)) = box17503_6_gram875_run8 := by decide +kernel

private theorem box17503_6_gram875_run : box17503_6_gram871_right.bind (run row17503Orientation.signs 9 0x74a1745175a154a1a25191a851a8a083a381) = box17503_6_gram875_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x74a1745175a154a1a25191a851a8a083a381 box17503_6_gram875_run0_eq (box17503_6_gram875_run8_eq)

private def box17503_6_gram875_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram875_run8 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram875_left : Option (Grid 11) := box17503_6_gram875_leftRows.map Grid.ofRows
private theorem box17503_6_gram875_left_eq : splitChild? row17503Orientation.signs box17503_6_gram875_run8 0 0 1 8 (184904952186484) false = box17503_6_gram875_left := by decide +kernel

private def box17503_6_gram875_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram875_run8 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram875_right : Option (Grid 11) := box17503_6_gram875_rightRows.map Grid.ofRows
private theorem box17503_6_gram875_right_eq : splitChild? row17503Orientation.signs box17503_6_gram875_run8 0 0 1 8 (184904952186484) true = box17503_6_gram875_right := by decide +kernel

private def box17503_6_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram875_left.bind (run row17503Orientation.signs 8 0x9276928597a4725182a021a0a985954375a154a193814381a25153a851a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram876_run0 : Option (Grid 11) := box17503_6_gram876_run0Rows.map Grid.ofRows
private theorem box17503_6_gram876_run0_eq : (box17503_6_gram875_left.bind (run row17503Orientation.signs 8 0x9276928597a4725182a021a0a985954375a154a193814381a25153a851a8918484a1a381a0818031)) = box17503_6_gram876_run0 := by decide +kernel

private def box17503_6_gram876_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram876_run0.bind (run row17503Orientation.signs 8 0x9276928597a4725182a021a0a985954375a154a193814381))).map Grid.toRows)
private def box17503_6_gram876_run8 : Option (Grid 11) := box17503_6_gram876_run8Rows.map Grid.ofRows
private theorem box17503_6_gram876_run8_eq : (box17503_6_gram876_run0.bind (run row17503Orientation.signs 8 0x9276928597a4725182a021a0a985954375a154a193814381)) = box17503_6_gram876_run8 := by decide +kernel

private def box17503_6_gram876_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram876_run8.bind (run row17503Orientation.signs 4 0x9276928597a47251))).map Grid.toRows)
private def box17503_6_gram876_run16 : Option (Grid 11) := box17503_6_gram876_run16Rows.map Grid.ofRows
private theorem box17503_6_gram876_run16_eq : (box17503_6_gram876_run8.bind (run row17503Orientation.signs 4 0x9276928597a47251)) = box17503_6_gram876_run16 := by decide +kernel

private theorem box17503_6_gram876_run : box17503_6_gram875_left.bind (run row17503Orientation.signs 20 0x9276928597a4725182a021a0a985954375a154a193814381a25153a851a8918484a1a381a0818031) = box17503_6_gram876_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x9276928597a4725182a021a0a985954375a154a193814381a25153a851a8918484a1a381a0818031 box17503_6_gram876_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x9276928597a4725182a021a0a985954375a154a193814381 box17503_6_gram876_run8_eq (box17503_6_gram876_run16_eq))

def box17503_6_gram876 : Tree 11 := .close 20 0x9276928597a4725182a021a0a985954375a154a193814381a25153a851a8918484a1a381a0818031
private theorem box17503_6_gram876_checked : box17503_6_gram876.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram875_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram876_run (by decide +kernel)

private def box17503_6_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram875_right.bind (run row17503Orientation.signs 8 0x421021a94098927697a491a4905292a1a2517251425121a09276a985954397a154a193814381a2517251a941903121a053a891a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_6_gram877_run0 : Option (Grid 11) := box17503_6_gram877_run0Rows.map Grid.ofRows
private theorem box17503_6_gram877_run0_eq : (box17503_6_gram875_right.bind (run row17503Orientation.signs 8 0x421021a94098927697a491a4905292a1a2517251425121a09276a985954397a154a193814381a2517251a941903121a053a891a851a850a8918484a1a3819381a0818031)) = box17503_6_gram877_run0 := by decide +kernel

private def box17503_6_gram877_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram877_run0.bind (run row17503Orientation.signs 8 0x421021a94098927697a491a4905292a1a2517251425121a09276a985954397a154a193814381a2517251a941903121a053a891a8))).map Grid.toRows)
private def box17503_6_gram877_run8 : Option (Grid 11) := box17503_6_gram877_run8Rows.map Grid.ofRows
private theorem box17503_6_gram877_run8_eq : (box17503_6_gram877_run0.bind (run row17503Orientation.signs 8 0x421021a94098927697a491a4905292a1a2517251425121a09276a985954397a154a193814381a2517251a941903121a053a891a8)) = box17503_6_gram877_run8 := by decide +kernel

private def box17503_6_gram877_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram877_run8.bind (run row17503Orientation.signs 8 0x421021a94098927697a491a4905292a1a2517251425121a09276a985954397a154a19381))).map Grid.toRows)
private def box17503_6_gram877_run16 : Option (Grid 11) := box17503_6_gram877_run16Rows.map Grid.ofRows
private theorem box17503_6_gram877_run16_eq : (box17503_6_gram877_run8.bind (run row17503Orientation.signs 8 0x421021a94098927697a491a4905292a1a2517251425121a09276a985954397a154a19381)) = box17503_6_gram877_run16 := by decide +kernel

private def box17503_6_gram877_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram877_run16.bind (run row17503Orientation.signs 8 0x421021a94098927697a491a4905292a1a2517251))).map Grid.toRows)
private def box17503_6_gram877_run24 : Option (Grid 11) := box17503_6_gram877_run24Rows.map Grid.ofRows
private theorem box17503_6_gram877_run24_eq : (box17503_6_gram877_run16.bind (run row17503Orientation.signs 8 0x421021a94098927697a491a4905292a1a2517251)) = box17503_6_gram877_run24 := by decide +kernel

private def box17503_6_gram877_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram877_run24.bind (run row17503Orientation.signs 2 0x421021a9))).map Grid.toRows)
private def box17503_6_gram877_run32 : Option (Grid 11) := box17503_6_gram877_run32Rows.map Grid.ofRows
private theorem box17503_6_gram877_run32_eq : (box17503_6_gram877_run24.bind (run row17503Orientation.signs 2 0x421021a9)) = box17503_6_gram877_run32 := by decide +kernel

private theorem box17503_6_gram877_run : box17503_6_gram875_right.bind (run row17503Orientation.signs 34 0x421021a94098927697a491a4905292a1a2517251425121a09276a985954397a154a193814381a2517251a941903121a053a891a851a850a8918484a1a3819381a0818031) = box17503_6_gram877_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x421021a94098927697a491a4905292a1a2517251425121a09276a985954397a154a193814381a2517251a941903121a053a891a851a850a8918484a1a3819381a0818031 box17503_6_gram877_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x421021a94098927697a491a4905292a1a2517251425121a09276a985954397a154a193814381a2517251a941903121a053a891a8 box17503_6_gram877_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x421021a94098927697a491a4905292a1a2517251425121a09276a985954397a154a19381 box17503_6_gram877_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x421021a94098927697a491a4905292a1a2517251 box17503_6_gram877_run24_eq (box17503_6_gram877_run32_eq))))

def box17503_6_gram877 : Tree 11 := .close 34 0x421021a94098927697a491a4905292a1a2517251425121a09276a985954397a154a193814381a2517251a941903121a053a891a851a850a8918484a1a3819381a0818031
private theorem box17503_6_gram877_checked : box17503_6_gram877.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram875_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram877_run (by decide +kernel)

def box17503_6_gram875 : Tree 11 := .split 9 0x74a1745175a154a1a25191a851a8a083a381 1 8 (184904952186484) box17503_6_gram876 box17503_6_gram877
private theorem box17503_6_gram875_checked : box17503_6_gram875.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram871_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram875_run box17503_6_gram875_left_eq box17503_6_gram875_right_eq box17503_6_gram876_checked box17503_6_gram877_checked

def box17503_6_gram871 : Tree 11 := .split 0 0x0 8 10 (-82749342637074) box17503_6_gram872 box17503_6_gram875
private theorem box17503_6_gram871_checked : box17503_6_gram871.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram870_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram871_run box17503_6_gram871_left_eq box17503_6_gram871_right_eq box17503_6_gram872_checked box17503_6_gram875_checked

private def box17503_6_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram870_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_6_gram878_run0 : Option (Grid 11) := box17503_6_gram878_run0Rows.map Grid.ofRows
private theorem box17503_6_gram878_run0_eq : (box17503_6_gram870_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_6_gram878_run0 := by decide +kernel

private theorem box17503_6_gram878_run : box17503_6_gram870_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_6_gram878_run0 :=
  box17503_6_gram878_run0_eq

private def box17503_6_gram878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram878_run0 0 0 8 10 (-82749342637074) false).map Grid.toRows)
private def box17503_6_gram878_left : Option (Grid 11) := box17503_6_gram878_leftRows.map Grid.ofRows
private theorem box17503_6_gram878_left_eq : splitChild? row17503Orientation.signs box17503_6_gram878_run0 0 0 8 10 (-82749342637074) false = box17503_6_gram878_left := by decide +kernel

private def box17503_6_gram878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram878_run0 0 0 8 10 (-82749342637074) true).map Grid.toRows)
private def box17503_6_gram878_right : Option (Grid 11) := box17503_6_gram878_rightRows.map Grid.ofRows
private theorem box17503_6_gram878_right_eq : splitChild? row17503Orientation.signs box17503_6_gram878_run0 0 0 8 10 (-82749342637074) true = box17503_6_gram878_right := by decide +kernel

private def box17503_6_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram878_left.bind (run row17503Orientation.signs 8 0x53a874a1a37171a474a1745175a154a175a891a851a8))).map Grid.toRows)
private def box17503_6_gram879_run0 : Option (Grid 11) := box17503_6_gram879_run0Rows.map Grid.ofRows
private theorem box17503_6_gram879_run0_eq : (box17503_6_gram878_left.bind (run row17503Orientation.signs 8 0x53a874a1a37171a474a1745175a154a175a891a851a8)) = box17503_6_gram879_run0 := by decide +kernel

private def box17503_6_gram879_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram879_run0.bind (run row17503Orientation.signs 3 0x53a874a1a371))).map Grid.toRows)
private def box17503_6_gram879_run8 : Option (Grid 11) := box17503_6_gram879_run8Rows.map Grid.ofRows
private theorem box17503_6_gram879_run8_eq : (box17503_6_gram879_run0.bind (run row17503Orientation.signs 3 0x53a874a1a371)) = box17503_6_gram879_run8 := by decide +kernel

private theorem box17503_6_gram879_run : box17503_6_gram878_left.bind (run row17503Orientation.signs 11 0x53a874a1a37171a474a1745175a154a175a891a851a8) = box17503_6_gram879_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x53a874a1a37171a474a1745175a154a175a891a851a8 box17503_6_gram879_run0_eq (box17503_6_gram879_run8_eq)

private def box17503_6_gram879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram879_run8 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram879_left : Option (Grid 11) := box17503_6_gram879_leftRows.map Grid.ofRows
private theorem box17503_6_gram879_left_eq : splitChild? row17503Orientation.signs box17503_6_gram879_run8 0 0 1 8 (184904952186484) false = box17503_6_gram879_left := by decide +kernel

private def box17503_6_gram879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram879_run8 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram879_right : Option (Grid 11) := box17503_6_gram879_rightRows.map Grid.ofRows
private theorem box17503_6_gram879_right_eq : splitChild? row17503Orientation.signs box17503_6_gram879_run8 0 0 1 8 (184904952186484) true = box17503_6_gram879_right := by decide +kernel

private def box17503_6_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram879_left.bind (run row17503Orientation.signs 8 0x953292a1a2919381a2513251a94121305120a210321021a9927697a491a4a94392a19381a251725121a091a850a8a985954375a154a14381a081a25153a851a8a08384a1a38193818031))).map Grid.toRows)
private def box17503_6_gram880_run0 : Option (Grid 11) := box17503_6_gram880_run0Rows.map Grid.ofRows
private theorem box17503_6_gram880_run0_eq : (box17503_6_gram879_left.bind (run row17503Orientation.signs 8 0x953292a1a2919381a2513251a94121305120a210321021a9927697a491a4a94392a19381a251725121a091a850a8a985954375a154a14381a081a25153a851a8a08384a1a38193818031)) = box17503_6_gram880_run0 := by decide +kernel

private def box17503_6_gram880_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram880_run0.bind (run row17503Orientation.signs 8 0x953292a1a2919381a2513251a94121305120a210321021a9927697a491a4a94392a19381a251725121a091a850a8a985954375a154a14381a081))).map Grid.toRows)
private def box17503_6_gram880_run8 : Option (Grid 11) := box17503_6_gram880_run8Rows.map Grid.ofRows
private theorem box17503_6_gram880_run8_eq : (box17503_6_gram880_run0.bind (run row17503Orientation.signs 8 0x953292a1a2919381a2513251a94121305120a210321021a9927697a491a4a94392a19381a251725121a091a850a8a985954375a154a14381a081)) = box17503_6_gram880_run8 := by decide +kernel

private def box17503_6_gram880_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram880_run8.bind (run row17503Orientation.signs 8 0x953292a1a2919381a2513251a94121305120a210321021a9927697a491a4a94392a19381a251725121a0))).map Grid.toRows)
private def box17503_6_gram880_run16 : Option (Grid 11) := box17503_6_gram880_run16Rows.map Grid.ofRows
private theorem box17503_6_gram880_run16_eq : (box17503_6_gram880_run8.bind (run row17503Orientation.signs 8 0x953292a1a2919381a2513251a94121305120a210321021a9927697a491a4a94392a19381a251725121a0)) = box17503_6_gram880_run16 := by decide +kernel

private def box17503_6_gram880_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram880_run16.bind (run row17503Orientation.signs 8 0x953292a1a2919381a2513251a94121305120a210321021a99276))).map Grid.toRows)
private def box17503_6_gram880_run24 : Option (Grid 11) := box17503_6_gram880_run24Rows.map Grid.ofRows
private theorem box17503_6_gram880_run24_eq : (box17503_6_gram880_run16.bind (run row17503Orientation.signs 8 0x953292a1a2919381a2513251a94121305120a210321021a99276)) = box17503_6_gram880_run24 := by decide +kernel

private def box17503_6_gram880_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram880_run24.bind (run row17503Orientation.signs 5 0x953292a1a2919381a251))).map Grid.toRows)
private def box17503_6_gram880_run32 : Option (Grid 11) := box17503_6_gram880_run32Rows.map Grid.ofRows
private theorem box17503_6_gram880_run32_eq : (box17503_6_gram880_run24.bind (run row17503Orientation.signs 5 0x953292a1a2919381a251)) = box17503_6_gram880_run32 := by decide +kernel

private theorem box17503_6_gram880_run : box17503_6_gram879_left.bind (run row17503Orientation.signs 37 0x953292a1a2919381a2513251a94121305120a210321021a9927697a491a4a94392a19381a251725121a091a850a8a985954375a154a14381a081a25153a851a8a08384a1a38193818031) = box17503_6_gram880_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x953292a1a2919381a2513251a94121305120a210321021a9927697a491a4a94392a19381a251725121a091a850a8a985954375a154a14381a081a25153a851a8a08384a1a38193818031 box17503_6_gram880_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x953292a1a2919381a2513251a94121305120a210321021a9927697a491a4a94392a19381a251725121a091a850a8a985954375a154a14381a081 box17503_6_gram880_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x953292a1a2919381a2513251a94121305120a210321021a9927697a491a4a94392a19381a251725121a0 box17503_6_gram880_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x953292a1a2919381a2513251a94121305120a210321021a99276 box17503_6_gram880_run24_eq (box17503_6_gram880_run32_eq))))

def box17503_6_gram880 : Tree 11 := .close 37 0x953292a1a2919381a2513251a94121305120a210321021a9927697a491a4a94392a19381a251725121a091a850a8a985954375a154a14381a081a25153a851a8a08384a1a38193818031
private theorem box17503_6_gram880_checked : box17503_6_gram880.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram879_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram880_run (by decide +kernel)

private def box17503_6_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram879_right.bind (run row17503Orientation.signs 8 0xa271a25121305120321021a932a850987296927682a5905292a1a271a2517251215095a8519850987296905297a175a192a1a251a9419031215095a850a8519891a4a94195a891a8a985954354a193814381a94191a851a8504384a140a1a3814381a08184318031))).map Grid.toRows)
private def box17503_6_gram881_run0 : Option (Grid 11) := box17503_6_gram881_run0Rows.map Grid.ofRows
private theorem box17503_6_gram881_run0_eq : (box17503_6_gram879_right.bind (run row17503Orientation.signs 8 0xa271a25121305120321021a932a850987296927682a5905292a1a271a2517251215095a8519850987296905297a175a192a1a251a9419031215095a850a8519891a4a94195a891a8a985954354a193814381a94191a851a8504384a140a1a3814381a08184318031)) = box17503_6_gram881_run0 := by decide +kernel

private def box17503_6_gram881_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram881_run0.bind (run row17503Orientation.signs 8 0xa271a25121305120321021a932a850987296927682a5905292a1a271a2517251215095a8519850987296905297a175a192a1a251a9419031215095a850a8519891a4a94195a891a8a985954354a193814381a94191a851a8))).map Grid.toRows)
private def box17503_6_gram881_run8 : Option (Grid 11) := box17503_6_gram881_run8Rows.map Grid.ofRows
private theorem box17503_6_gram881_run8_eq : (box17503_6_gram881_run0.bind (run row17503Orientation.signs 8 0xa271a25121305120321021a932a850987296927682a5905292a1a271a2517251215095a8519850987296905297a175a192a1a251a9419031215095a850a8519891a4a94195a891a8a985954354a193814381a94191a851a8)) = box17503_6_gram881_run8 := by decide +kernel

private def box17503_6_gram881_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram881_run8.bind (run row17503Orientation.signs 8 0xa271a25121305120321021a932a850987296927682a5905292a1a271a2517251215095a8519850987296905297a175a192a1a251a9419031215095a850a8519891a4a94195a891a8))).map Grid.toRows)
private def box17503_6_gram881_run16 : Option (Grid 11) := box17503_6_gram881_run16Rows.map Grid.ofRows
private theorem box17503_6_gram881_run16_eq : (box17503_6_gram881_run8.bind (run row17503Orientation.signs 8 0xa271a25121305120321021a932a850987296927682a5905292a1a271a2517251215095a8519850987296905297a175a192a1a251a9419031215095a850a8519891a4a94195a891a8)) = box17503_6_gram881_run16 := by decide +kernel

private def box17503_6_gram881_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram881_run16.bind (run row17503Orientation.signs 8 0xa271a25121305120321021a932a850987296927682a5905292a1a271a2517251215095a8519850987296905297a175a192a1a251a9419031))).map Grid.toRows)
private def box17503_6_gram881_run24 : Option (Grid 11) := box17503_6_gram881_run24Rows.map Grid.ofRows
private theorem box17503_6_gram881_run24_eq : (box17503_6_gram881_run16.bind (run row17503Orientation.signs 8 0xa271a25121305120321021a932a850987296927682a5905292a1a271a2517251215095a8519850987296905297a175a192a1a251a9419031)) = box17503_6_gram881_run24 := by decide +kernel

private def box17503_6_gram881_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram881_run24.bind (run row17503Orientation.signs 8 0xa271a25121305120321021a932a850987296927682a5905292a1a271a2517251215095a851985098))).map Grid.toRows)
private def box17503_6_gram881_run32 : Option (Grid 11) := box17503_6_gram881_run32Rows.map Grid.ofRows
private theorem box17503_6_gram881_run32_eq : (box17503_6_gram881_run24.bind (run row17503Orientation.signs 8 0xa271a25121305120321021a932a850987296927682a5905292a1a271a2517251215095a851985098)) = box17503_6_gram881_run32 := by decide +kernel

private def box17503_6_gram881_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram881_run32.bind (run row17503Orientation.signs 8 0xa271a25121305120321021a932a850987296927682a59052))).map Grid.toRows)
private def box17503_6_gram881_run40 : Option (Grid 11) := box17503_6_gram881_run40Rows.map Grid.ofRows
private theorem box17503_6_gram881_run40_eq : (box17503_6_gram881_run32.bind (run row17503Orientation.signs 8 0xa271a25121305120321021a932a850987296927682a59052)) = box17503_6_gram881_run40 := by decide +kernel

private def box17503_6_gram881_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram881_run40.bind (run row17503Orientation.signs 4 0xa271a25121305120))).map Grid.toRows)
private def box17503_6_gram881_run48 : Option (Grid 11) := box17503_6_gram881_run48Rows.map Grid.ofRows
private theorem box17503_6_gram881_run48_eq : (box17503_6_gram881_run40.bind (run row17503Orientation.signs 4 0xa271a25121305120)) = box17503_6_gram881_run48 := by decide +kernel

private theorem box17503_6_gram881_run : box17503_6_gram879_right.bind (run row17503Orientation.signs 52 0xa271a25121305120321021a932a850987296927682a5905292a1a271a2517251215095a8519850987296905297a175a192a1a251a9419031215095a850a8519891a4a94195a891a8a985954354a193814381a94191a851a8504384a140a1a3814381a08184318031) = box17503_6_gram881_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0xa271a25121305120321021a932a850987296927682a5905292a1a271a2517251215095a8519850987296905297a175a192a1a251a9419031215095a850a8519891a4a94195a891a8a985954354a193814381a94191a851a8504384a140a1a3814381a08184318031 box17503_6_gram881_run0_eq (run_from_eq row17503Orientation.signs 8 36 0xa271a25121305120321021a932a850987296927682a5905292a1a271a2517251215095a8519850987296905297a175a192a1a251a9419031215095a850a8519891a4a94195a891a8a985954354a193814381a94191a851a8 box17503_6_gram881_run8_eq (run_from_eq row17503Orientation.signs 8 28 0xa271a25121305120321021a932a850987296927682a5905292a1a271a2517251215095a8519850987296905297a175a192a1a251a9419031215095a850a8519891a4a94195a891a8 box17503_6_gram881_run16_eq (run_from_eq row17503Orientation.signs 8 20 0xa271a25121305120321021a932a850987296927682a5905292a1a271a2517251215095a8519850987296905297a175a192a1a251a9419031 box17503_6_gram881_run24_eq (run_from_eq row17503Orientation.signs 8 12 0xa271a25121305120321021a932a850987296927682a5905292a1a271a2517251215095a851985098 box17503_6_gram881_run32_eq (run_from_eq row17503Orientation.signs 8 4 0xa271a25121305120321021a932a850987296927682a59052 box17503_6_gram881_run40_eq (box17503_6_gram881_run48_eq))))))

def box17503_6_gram881 : Tree 11 := .close 52 0xa271a25121305120321021a932a850987296927682a5905292a1a271a2517251215095a8519850987296905297a175a192a1a251a9419031215095a850a8519891a4a94195a891a8a985954354a193814381a94191a851a8504384a140a1a3814381a08184318031
private theorem box17503_6_gram881_checked : box17503_6_gram881.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram879_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram881_run (by decide +kernel)

def box17503_6_gram879 : Tree 11 := .split 11 0x53a874a1a37171a474a1745175a154a175a891a851a8 1 8 (184904952186484) box17503_6_gram880 box17503_6_gram881
private theorem box17503_6_gram879_checked : box17503_6_gram879.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram878_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram879_run box17503_6_gram879_left_eq box17503_6_gram879_right_eq box17503_6_gram880_checked box17503_6_gram881_checked

private def box17503_6_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram878_right.bind (run row17503Orientation.signs 7 0x71a474a1745175a154a191a851a8))).map Grid.toRows)
private def box17503_6_gram882_run0 : Option (Grid 11) := box17503_6_gram882_run0Rows.map Grid.ofRows
private theorem box17503_6_gram882_run0_eq : (box17503_6_gram878_right.bind (run row17503Orientation.signs 7 0x71a474a1745175a154a191a851a8)) = box17503_6_gram882_run0 := by decide +kernel

private theorem box17503_6_gram882_run : box17503_6_gram878_right.bind (run row17503Orientation.signs 7 0x71a474a1745175a154a191a851a8) = box17503_6_gram882_run0 :=
  box17503_6_gram882_run0_eq

private def box17503_6_gram882_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram882_run0 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram882_left : Option (Grid 11) := box17503_6_gram882_leftRows.map Grid.ofRows
private theorem box17503_6_gram882_left_eq : splitChild? row17503Orientation.signs box17503_6_gram882_run0 0 0 1 8 (184904952186484) false = box17503_6_gram882_left := by decide +kernel

private def box17503_6_gram882_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram882_run0 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram882_right : Option (Grid 11) := box17503_6_gram882_rightRows.map Grid.ofRows
private theorem box17503_6_gram882_right_eq : splitChild? row17503Orientation.signs box17503_6_gram882_run0 0 0 1 8 (184904952186484) true = box17503_6_gram882_right := by decide +kernel

private def box17503_6_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram882_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a491a4a943725182a021a093a8a985a943954375a154a193814381a251a941215053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram883_run0 : Option (Grid 11) := box17503_6_gram883_run0Rows.map Grid.ofRows
private theorem box17503_6_gram883_run0_eq : (box17503_6_gram882_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a491a4a943725182a021a093a8a985a943954375a154a193814381a251a941215053a851a850a8918484a1a381a0818031)) = box17503_6_gram883_run0 := by decide +kernel

private def box17503_6_gram883_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram883_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a491a4a943725182a021a093a8a985a943954375a154a193814381a251a9412150))).map Grid.toRows)
private def box17503_6_gram883_run8 : Option (Grid 11) := box17503_6_gram883_run8Rows.map Grid.ofRows
private theorem box17503_6_gram883_run8_eq : (box17503_6_gram883_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a491a4a943725182a021a093a8a985a943954375a154a193814381a251a9412150)) = box17503_6_gram883_run8 := by decide +kernel

private def box17503_6_gram883_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram883_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a491a4a943725182a021a093a8a985a943))).map Grid.toRows)
private def box17503_6_gram883_run16 : Option (Grid 11) := box17503_6_gram883_run16Rows.map Grid.ofRows
private theorem box17503_6_gram883_run16_eq : (box17503_6_gram883_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a491a4a943725182a021a093a8a985a943)) = box17503_6_gram883_run16 := by decide +kernel

private def box17503_6_gram883_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram883_run16.bind (run row17503Orientation.signs 5 0xa21021a99276a28597a4))).map Grid.toRows)
private def box17503_6_gram883_run24 : Option (Grid 11) := box17503_6_gram883_run24Rows.map Grid.ofRows
private theorem box17503_6_gram883_run24_eq : (box17503_6_gram883_run16.bind (run row17503Orientation.signs 5 0xa21021a99276a28597a4)) = box17503_6_gram883_run24 := by decide +kernel

private theorem box17503_6_gram883_run : box17503_6_gram882_left.bind (run row17503Orientation.signs 29 0xa21021a99276a28597a491a4a943725182a021a093a8a985a943954375a154a193814381a251a941215053a851a850a8918484a1a381a0818031) = box17503_6_gram883_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa21021a99276a28597a491a4a943725182a021a093a8a985a943954375a154a193814381a251a941215053a851a850a8918484a1a381a0818031 box17503_6_gram883_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa21021a99276a28597a491a4a943725182a021a093a8a985a943954375a154a193814381a251a9412150 box17503_6_gram883_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa21021a99276a28597a491a4a943725182a021a093a8a985a943 box17503_6_gram883_run16_eq (box17503_6_gram883_run24_eq)))

def box17503_6_gram883 : Tree 11 := .close 29 0xa21021a99276a28597a491a4a943725182a021a093a8a985a943954375a154a193814381a251a941215053a851a850a8918484a1a381a0818031
private theorem box17503_6_gram883_checked : box17503_6_gram883.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram882_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram883_run (by decide +kernel)

private def box17503_6_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram882_right.bind (run row17503Orientation.signs 8 0x421021a9409892764253905292a1a251725142512130321021a995a8927697a192a1a2517251a941903121a091a4a25121a091a8a985954375a154a193814381a081a251215053a851a850a8a08384a150a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram884_run0 : Option (Grid 11) := box17503_6_gram884_run0Rows.map Grid.ofRows
private theorem box17503_6_gram884_run0_eq : (box17503_6_gram882_right.bind (run row17503Orientation.signs 8 0x421021a9409892764253905292a1a251725142512130321021a995a8927697a192a1a2517251a941903121a091a4a25121a091a8a985954375a154a193814381a081a251215053a851a850a8a08384a150a1a381a0818031)) = box17503_6_gram884_run0 := by decide +kernel

private def box17503_6_gram884_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram884_run0.bind (run row17503Orientation.signs 8 0x421021a9409892764253905292a1a251725142512130321021a995a8927697a192a1a2517251a941903121a091a4a25121a091a8a985954375a154a193814381a081a251215053a8))).map Grid.toRows)
private def box17503_6_gram884_run8 : Option (Grid 11) := box17503_6_gram884_run8Rows.map Grid.ofRows
private theorem box17503_6_gram884_run8_eq : (box17503_6_gram884_run0.bind (run row17503Orientation.signs 8 0x421021a9409892764253905292a1a251725142512130321021a995a8927697a192a1a2517251a941903121a091a4a25121a091a8a985954375a154a193814381a081a251215053a8)) = box17503_6_gram884_run8 := by decide +kernel

private def box17503_6_gram884_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram884_run8.bind (run row17503Orientation.signs 8 0x421021a9409892764253905292a1a251725142512130321021a995a8927697a192a1a2517251a941903121a091a4a25121a091a8a9859543))).map Grid.toRows)
private def box17503_6_gram884_run16 : Option (Grid 11) := box17503_6_gram884_run16Rows.map Grid.ofRows
private theorem box17503_6_gram884_run16_eq : (box17503_6_gram884_run8.bind (run row17503Orientation.signs 8 0x421021a9409892764253905292a1a251725142512130321021a995a8927697a192a1a2517251a941903121a091a4a25121a091a8a9859543)) = box17503_6_gram884_run16 := by decide +kernel

private def box17503_6_gram884_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram884_run16.bind (run row17503Orientation.signs 8 0x421021a9409892764253905292a1a251725142512130321021a995a8927697a192a1a2517251a941))).map Grid.toRows)
private def box17503_6_gram884_run24 : Option (Grid 11) := box17503_6_gram884_run24Rows.map Grid.ofRows
private theorem box17503_6_gram884_run24_eq : (box17503_6_gram884_run16.bind (run row17503Orientation.signs 8 0x421021a9409892764253905292a1a251725142512130321021a995a8927697a192a1a2517251a941)) = box17503_6_gram884_run24 := by decide +kernel

private def box17503_6_gram884_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram884_run24.bind (run row17503Orientation.signs 8 0x421021a9409892764253905292a1a2517251425121303210))).map Grid.toRows)
private def box17503_6_gram884_run32 : Option (Grid 11) := box17503_6_gram884_run32Rows.map Grid.ofRows
private theorem box17503_6_gram884_run32_eq : (box17503_6_gram884_run24.bind (run row17503Orientation.signs 8 0x421021a9409892764253905292a1a2517251425121303210)) = box17503_6_gram884_run32 := by decide +kernel

private def box17503_6_gram884_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram884_run32.bind (run row17503Orientation.signs 4 0x421021a940989276))).map Grid.toRows)
private def box17503_6_gram884_run40 : Option (Grid 11) := box17503_6_gram884_run40Rows.map Grid.ofRows
private theorem box17503_6_gram884_run40_eq : (box17503_6_gram884_run32.bind (run row17503Orientation.signs 4 0x421021a940989276)) = box17503_6_gram884_run40 := by decide +kernel

private theorem box17503_6_gram884_run : box17503_6_gram882_right.bind (run row17503Orientation.signs 44 0x421021a9409892764253905292a1a251725142512130321021a995a8927697a192a1a2517251a941903121a091a4a25121a091a8a985954375a154a193814381a081a251215053a851a850a8a08384a150a1a381a0818031) = box17503_6_gram884_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x421021a9409892764253905292a1a251725142512130321021a995a8927697a192a1a2517251a941903121a091a4a25121a091a8a985954375a154a193814381a081a251215053a851a850a8a08384a150a1a381a0818031 box17503_6_gram884_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x421021a9409892764253905292a1a251725142512130321021a995a8927697a192a1a2517251a941903121a091a4a25121a091a8a985954375a154a193814381a081a251215053a8 box17503_6_gram884_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x421021a9409892764253905292a1a251725142512130321021a995a8927697a192a1a2517251a941903121a091a4a25121a091a8a9859543 box17503_6_gram884_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x421021a9409892764253905292a1a251725142512130321021a995a8927697a192a1a2517251a941 box17503_6_gram884_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x421021a9409892764253905292a1a2517251425121303210 box17503_6_gram884_run32_eq (box17503_6_gram884_run40_eq)))))

def box17503_6_gram884 : Tree 11 := .close 44 0x421021a9409892764253905292a1a251725142512130321021a995a8927697a192a1a2517251a941903121a091a4a25121a091a8a985954375a154a193814381a081a251215053a851a850a8a08384a150a1a381a0818031
private theorem box17503_6_gram884_checked : box17503_6_gram884.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram882_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram884_run (by decide +kernel)

def box17503_6_gram882 : Tree 11 := .split 7 0x71a474a1745175a154a191a851a8 1 8 (184904952186484) box17503_6_gram883 box17503_6_gram884
private theorem box17503_6_gram882_checked : box17503_6_gram882.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram878_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram882_run box17503_6_gram882_left_eq box17503_6_gram882_right_eq box17503_6_gram883_checked box17503_6_gram884_checked

def box17503_6_gram878 : Tree 11 := .split 2 0x91a451a4 8 10 (-82749342637074) box17503_6_gram879 box17503_6_gram882
private theorem box17503_6_gram878_checked : box17503_6_gram878.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram870_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram878_run box17503_6_gram878_left_eq box17503_6_gram878_right_eq box17503_6_gram879_checked box17503_6_gram882_checked

def box17503_6_gram870 : Tree 11 := .split 1 0x8431 1 10 (108188775249349) box17503_6_gram871 box17503_6_gram878
private theorem box17503_6_gram870_checked : box17503_6_gram870.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram858_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram870_run box17503_6_gram870_left_eq box17503_6_gram870_right_eq box17503_6_gram871_checked box17503_6_gram878_checked

def box17503_6_gram858 : Tree 11 := .split 0 0x0 1 8 (172583114980650) box17503_6_gram859 box17503_6_gram870
theorem box17503_6_gram858_checked : box17503_6_gram858.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram857_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram858_run box17503_6_gram858_left_eq box17503_6_gram858_right_eq box17503_6_gram859_checked box17503_6_gram870_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
